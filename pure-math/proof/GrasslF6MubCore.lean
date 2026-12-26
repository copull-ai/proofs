set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option autoImplicit false

/-!
SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai
Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs
No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application.

# Grassl F_6 = F_2 ⊗ F_3 MUB-6 Fourth-Basis & Nineteenth-State Impossibility (Perfect Lean 4.36.0 Congruent Proof)

Standalone zero-axiom, zero-import Lean 4.36.0 formalization of the analysis of mutually unbiased
bases in dimension 6 containing the Fourier matrix, which goes back to M. Grassl (2004), stated with
this file's own definitions over every `OrderedF6Field R` (an ordered field with a positive `mu`,
`mu^4 = 12`):
- Sections 1-7 (`grassl_48_completeness`): every vector of `(ComplexOver R)^6` unbiased to
  `{I_6, F_2 ⊗ F_3}` is a phase multiple of one of 48 explicit vectors; the converse direction is
  part of `grassl_48_unbiased_symH1_raw_iff`.
- Section 8 (`no_nineteenth_unbiased_vector_scaled_f6_orbit`, `no_fourth_mub_scaled_f6_orbit`): a
  triple of mutually unbiased bases `{I_6, H, K}` with `H` in the monomial + Gamma orbit of
  `F_2 ⊗ F_3` (the orbit contains `DFT_6`) admits no further unbiased vector, hence no fourth basis.
  The word kernels `grasslIsOrth64` and `grasslIsUnbiased64` decide orthogonality and unbiasedness
  of coded vectors (`grasslIsOrth64_iff_orth`, `grasslIsUnbiased64_iff_mub`).
- Section 9: such triples exist (`m2_hadamard_symH1_three_mub_raw` and its variants), so three
  bases are attained; unpacked coordinate forms of the main statements.
- Section 10 (`orderedF6Field_nonvacuous`, `no_fourth_mub_symH1_muQ`): non-vacuity. The totally
  ordered field `Q(sqrt 3)(sqrt(2 sqrt 3)) = Q(12^(1/4))` is constructed in this file without axioms
  and shown to be an `OrderedF6Field`; the fourth-basis theorem is instantiated at this model.
- Scope boundary: the result concerns the single Hadamard class of `F_2 ⊗ F_3` (equivalently
  `DFT_6`), not the two-parameter Fourier family, and it formalizes a known computer-assisted
  result; the general dimension-6 MUB problem remains open. No equivalence with other formal
  statements is proved in this file. The real numbers satisfy the `OrderedF6Field` hypotheses in
  classical mathematics, but no real-number instance is constructed here: the in-file model is
  `Q(12^(1/4))`.
-/

namespace GrasslF6Mub

/-! ## 1. Zero-Axiom Arithmetic, List Primitives, and Pure-Comparison `UInt64` Readback -/

theorem modSmall {x m : Nat} (h : x < m) : x % m = x := by
  cases x with
  | zero => rfl
  | succ x =>
    change (@ite _ (m ≤ x + 1) (Nat.decLe m (x + 1)) _ _) = _
    cases Nat.decLe m (x + 1) with
    | isTrue k => exact False.elim (Nat.not_le_of_gt h k)
    | isFalse _ => rfl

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

theorem natEq0_refl (a : Nat) : natEq0 a a = 0 := by
  unfold natEq0; rw [natBeq_refl]

theorem natEq0_of_eq {a b : Nat} (h : a = b) : natEq0 a b = 0 := by
  rw [h]; exact natEq0_refl b

theorem natBle_true : (a b : Nat) → Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => Nat.succ_le_succ (natBle_true a b h)

def natLeN (a b : Nat) : Nat := match Nat.ble a b with | true => 0 | false => 1

theorem natLeN_sound {a b : Nat} (h : natLeN a b = 0) : a ≤ b := by
  unfold natLeN at h
  cases hb : Nat.ble a b with
  | true => exact natBle_true a b hb
  | false => rw [hb] at h; exact Nat.noConfusion h

theorem natLtN_sound {a b : Nat} (h : natLeN (a + 1) b = 0) : a < b :=
  natLeN_sound h

def andN (a b : Nat) : Nat := match a with | 0 => b | _ + 1 => 1

theorem andN_sound {a b : Nat} (h : andN a b = 0) : a = 0 ∧ b = 0 := by
  unfold andN at h
  cases ha : a with
  | succ _ => rw [ha] at h; exact Nat.noConfusion h
  | zero => rw [ha] at h; exact ⟨rfl, h⟩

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

def W64 : Nat := 18446744073709551616

theorem u64_add_bound {a b : UInt64} {ma mb : Nat}
    (ha : a.toNat ≤ ma) (hb : b.toNat ≤ mb) (hlt : ma + mb < W64) :
    (a + b).toNat = a.toNat + b.toNat ∧ (a + b).toNat ≤ ma + mb :=
  have heq : (a + b).toNat = a.toNat + b.toNat :=
    modSmall (Nat.lt_of_le_of_lt (Nat.add_le_add ha hb) hlt)
  ⟨heq, by rw [heq]; exact Nat.add_le_add ha hb⟩

theorem u64_mul_bound {a b : UInt64} {ma mb : Nat}
    (ha : a.toNat ≤ ma) (hb : b.toNat ≤ mb) (hlt : ma * mb < W64) :
    (a * b).toNat = a.toNat * b.toNat ∧ (a * b).toNat ≤ ma * mb :=
  have hle : a.toNat * b.toNat ≤ ma * mb := Nat.mul_le_mul ha hb
  have heq : (a * b).toNat = a.toNat * b.toNat := modSmall (Nat.lt_of_le_of_lt hle hlt)
  ⟨heq, by rw [heq]; exact hle⟩

theorem u64_eq_of_toNat {a b : UInt64} (h : a.toNat = b.toNat) : a = b := by
  cases a with | ofBitVec ba =>
  cases b with | ofBitVec bb =>
  cases ba with | ofFin fa =>
  cases bb with | ofFin fb =>
  cases fa with | mk va _ =>
  cases fb with | mk vb _ =>
  change va = vb at h
  subst h
  rfl

theorem u64_ite_le {α : Type} (a b : UInt64) (t e : α) :
    (if a <= b then t else e) = @ite α (a ≤ b) (UInt64.decLe a b) t e := rfl

def u64Eq1 (a b : UInt64) : UInt64 :=
  if a <= b then if b <= a then 1 else 0 else 0

theorem u64Eq1_values (a b : UInt64) : u64Eq1 a b = 0 ∨ u64Eq1 a b = 1 := by
  unfold u64Eq1; rw [u64_ite_le, u64_ite_le]
  cases UInt64.decLe a b with
  | isFalse _ => exact Or.inl rfl
  | isTrue _ =>
    cases UInt64.decLe b a with
    | isFalse _ => exact Or.inl rfl
    | isTrue _ => exact Or.inr rfl

theorem u64Eq1_iff (a b : UInt64) : u64Eq1 a b = 1 ↔ a.toNat = b.toNat := by
  refine ⟨?_, fun h => ?_⟩
  · unfold u64Eq1; rw [u64_ite_le, u64_ite_le]
    cases UInt64.decLe a b with
    | isFalse _ =>
      intro h; exact False.elim (Nat.noConfusion (congrArg UInt64.toNat h))
    | isTrue h1 =>
      cases UInt64.decLe b a with
      | isFalse _ =>
        intro h; exact False.elim (Nat.noConfusion (congrArg UInt64.toNat h))
      | isTrue h2 =>
        intro _; exact Nat.le_antisymm h1 h2
  · have hab : a = b := u64_eq_of_toNat h
    rw [hab]; unfold u64Eq1; rw [u64_ite_le, u64_ite_le]
    cases UInt64.decLe b b with
    | isTrue _ => rfl
    | isFalse hnot => exact False.elim (hnot (Nat.le_refl b.toNat))

theorem bit64_mul_values {a b : UInt64}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) : (a * b) = 0 ∨ (a * b) = 1 := by
  cases ha with
  | inl h0 => rw [h0]; cases hb with | inl g0 => rw [g0]; exact Or.inl rfl | inr g1 => rw [g1]; exact Or.inl rfl
  | inr h1 => rw [h1]; cases hb with | inl g0 => rw [g0]; exact Or.inl rfl | inr g1 => rw [g1]; exact Or.inr rfl

theorem bit64_mul_one {a b : UInt64}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    a * b = 1 ↔ a = 1 ∧ b = 1 := by
  cases ha with
  | inl ha0 =>
    rw [ha0]
    cases hb with
    | inl hb0 => rw [hb0]; exact ⟨fun h => False.elim (Nat.noConfusion (congrArg UInt64.toNat h)), fun ⟨h, _⟩ => False.elim (Nat.noConfusion (congrArg UInt64.toNat h))⟩
    | inr hb1 => rw [hb1]; exact ⟨fun h => False.elim (Nat.noConfusion (congrArg UInt64.toNat h)), fun ⟨h, _⟩ => False.elim (Nat.noConfusion (congrArg UInt64.toNat h))⟩
  | inr ha1 =>
    cases hb with
    | inl hb0 => rw [ha1, hb0]; exact ⟨fun h => False.elim (Nat.noConfusion (congrArg UInt64.toNat h)), fun ⟨_, h⟩ => False.elim (Nat.noConfusion (congrArg UInt64.toNat h))⟩
    | inr hb1 => rw [ha1, hb1]; exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

def Mem {α : Type} (x : α) : List α → Prop
  | [] => False
  | y :: ys => x = y ∨ Mem x ys

def listAllN {α : Type} (p : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => match p x with | 0 => listAllN p xs | _ + 1 => 1

theorem listAllN_mem {α : Type} {p : α → Nat} :
    (xs : List α) → listAllN p xs = 0 → ∀ x, Mem x xs → p x = 0
  | [], _, _, hm => False.elim hm
  | y :: ys, hall, x, hm => by
    change (match p y with | 0 => listAllN p ys | _ + 1 => 1) = 0 at hall
    cases hpy : p y with
    | succ _ => rw [hpy] at hall; exact Nat.noConfusion hall
    | zero =>
      rw [hpy] at hall
      cases hm with
      | inl hxy => rw [hxy]; exact hpy
      | inr htail => exact listAllN_mem ys hall x htail

def listFilterN {α : Type} (p : α → Nat) : List α → List α
  | [] => []
  | x :: xs => match p x with | 0 => x :: listFilterN p xs | _ + 1 => listFilterN p xs

theorem mem_listFilterN {α : Type} {p : α → Nat} {x : α} (hp : p x = 0) :
    (xs : List α) → Mem x xs → Mem x (listFilterN p xs)
  | [], hm => False.elim hm
  | y :: ys, Or.inl hxy => by
    change Mem x (match p y with | 0 => y :: listFilterN p ys | _ + 1 => listFilterN p ys)
    rw [← hxy, hp]; exact Or.inl rfl
  | y :: ys, Or.inr htail => by
    change Mem x (match p y with | 0 => y :: listFilterN p ys | _ + 1 => listFilterN p ys)
    cases p y with
    | zero => exact Or.inr (mem_listFilterN hp ys htail)
    | succ _ => exact mem_listFilterN hp ys htail

/-! ## 2. Pillar M1: Type-Polymorphic Star-Ring MUB-3, 19th-Vector, and MUB-4 Structures -/

structure StarRingOps (R : Type) where
  zero : R
  add  : R → R → R
  mul  : R → R → R
  star : R → R
  eqv  : R → R → Prop

def normSqElem {R : Type} (ops : StarRingOps R) (x : R) : R := ops.mul (ops.star x) x

structure Vec6 (R : Type) where
  x0 : R
  x1 : R
  x2 : R
  x3 : R
  x4 : R
  x5 : R

def inner6 {R : Type} (ops : StarRingOps R) (u w : Vec6 R) : R :=
  ops.add (ops.add (ops.add (ops.add (ops.add
    (ops.add ops.zero (ops.mul (ops.star u.x0) w.x0))
    (ops.mul (ops.star u.x1) w.x1))
    (ops.mul (ops.star u.x2) w.x2))
    (ops.mul (ops.star u.x3) w.x3))
    (ops.mul (ops.star u.x4) w.x4))
    (ops.mul (ops.star u.x5) w.x5)

def scaleVec6 {R : Type} (ops : StarRingOps R) (s : R) (u : Vec6 R) : Vec6 R :=
  ⟨ops.mul s u.x0, ops.mul s u.x1, ops.mul s u.x2, ops.mul s u.x3, ops.mul s u.x4, ops.mul s u.x5⟩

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

def IsUnbiasedToMat {R : Type} (ops : StarRingOps R) (H : Mat6 R) (hadSq : R) (z : Vec6 R) : Prop :=
  ops.eqv (normSqElem ops (inner6 ops H.c0 z)) hadSq ∧
  ops.eqv (normSqElem ops (inner6 ops H.c1 z)) hadSq ∧
  ops.eqv (normSqElem ops (inner6 ops H.c2 z)) hadSq ∧
  ops.eqv (normSqElem ops (inner6 ops H.c3 z)) hadSq ∧
  ops.eqv (normSqElem ops (inner6 ops H.c4 z)) hadSq ∧
  ops.eqv (normSqElem ops (inner6 ops H.c5 z)) hadSq

def IsUnbiasedToPair {R : Type} (ops : StarRingOps R) (H : Mat6 R)
    (entrySq hadSq : R) (z : Vec6 R) : Prop :=
  HasFlatCoords ops entrySq z ∧ IsUnbiasedToMat ops H hadSq z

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

def IsCertifiedThreeMubSystem {R : Type} (ops : StarRingOps R)
    (H K : Mat6 R) (entrySq diagSq hadSq : R) : Prop :=
  HasFlatCoords ops entrySq H.c0 ∧ HasFlatCoords ops entrySq H.c1 ∧
  HasFlatCoords ops entrySq H.c2 ∧ HasFlatCoords ops entrySq H.c3 ∧
  HasFlatCoords ops entrySq H.c4 ∧ HasFlatCoords ops entrySq H.c5 ∧
  IsScaledUnitaryCols ops H diagSq ∧ IsScaledUnitaryCols ops K diagSq ∧
  IsUnbiasedToPair ops H entrySq hadSq K.c0 ∧ IsUnbiasedToPair ops H entrySq hadSq K.c1 ∧
  IsUnbiasedToPair ops H entrySq hadSq K.c2 ∧ IsUnbiasedToPair ops H entrySq hadSq K.c3 ∧
  IsUnbiasedToPair ops H entrySq hadSq K.c4 ∧ IsUnbiasedToPair ops H entrySq hadSq K.c5

def IsNineteenthUnbiasedState {R : Type} (ops : StarRingOps R)
    (H K : Mat6 R) (entrySq diagSq hadSq : R) (w : Vec6 R) : Prop :=
  IsCertifiedThreeMubSystem ops H K entrySq diagSq hadSq ∧
  IsUnbiasedToPair ops H entrySq hadSq w ∧
  IsUnbiasedToMat ops K hadSq w

def IsCertifiedFourMubSystem {R : Type} (ops : StarRingOps R)
    (H K L : Mat6 R) (entrySq diagSq hadSq : R) : Prop :=
  IsCertifiedThreeMubSystem ops H K entrySq diagSq hadSq ∧
  IsScaledUnitaryCols ops L diagSq ∧
  IsUnbiasedToPair ops H entrySq hadSq L.c0 ∧ IsUnbiasedToPair ops H entrySq hadSq L.c1 ∧
  IsUnbiasedToPair ops H entrySq hadSq L.c2 ∧ IsUnbiasedToPair ops H entrySq hadSq L.c3 ∧
  IsUnbiasedToPair ops H entrySq hadSq L.c4 ∧ IsUnbiasedToPair ops H entrySq hadSq L.c5 ∧
  IsUnbiasedToMat ops K hadSq L.c0 ∧ IsUnbiasedToMat ops K hadSq L.c1 ∧
  IsUnbiasedToMat ops K hadSq L.c2 ∧ IsUnbiasedToMat ops K hadSq L.c3 ∧
  IsUnbiasedToMat ops K hadSq L.c4 ∧ IsUnbiasedToMat ops K hadSq L.c5

theorem m1_no_four_mub_of_no_nineteenth {R : Type} {ops : StarRingOps R}
    {H K L : Mat6 R} {entrySq diagSq hadSq : R}
    (hno19 : ∀ w : Vec6 R, ¬ IsNineteenthUnbiasedState ops H K entrySq diagSq hadSq w) :
    ¬ IsCertifiedFourMubSystem ops H K L entrySq diagSq hadSq := fun h4 =>
  hno19 L.c0 ⟨h4.1, h4.2.2.1, h4.2.2.2.2.2.2.2.2.1⟩

/-! ## 3. Kronecker 4-Lane Packing Injectivity (Zero `Nat.div`) & Syntactic Ring `Z[mu, i]` -/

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

theorem packBias4_mono {a1 b1 c1 d1 a2 b2 c2 d2 : Nat}
    (ha : a1 ≤ a2) (hb : b1 ≤ b2) (hc : c1 ≤ c2) (hd : d1 ≤ d2) :
    packBias4 a1 b1 c1 d1 ≤ packBias4 a2 b2 c2 d2 :=
  Nat.add_le_add ha (Nat.mul_le_mul_left KBase
    (Nat.add_le_add hb (Nat.mul_le_mul_left KBase
      (Nat.add_le_add hc (Nat.mul_le_mul_left KBase hd)))))

theorem linComb_inj {M a1 q1 a2 q2 : Nat} (ha1 : a1 < M) (ha2 : a2 < M)
    (heq : a1 + M * q1 = a2 + M * q2) : a1 = a2 ∧ q1 = q2 := by
  have hq : q1 = q2 :=
    match Nat.lt_or_ge q1 q2 with
    | Or.inl hlt =>
      have hle1 : q1 + 1 ≤ q2 := hlt
      have hm : M * (q1 + 1) ≤ M * q2 := Nat.mul_le_mul_left M hle1
      have h1 : a1 + M * q1 < M + M * q1 := Nat.add_lt_add_right ha1 (M * q1)
      have h2 : M + M * q1 = M * (q1 + 1) := by rw [natMulAdd, Nat.mul_one, Nat.add_comm]
      have h3 : a1 + M * q1 < a2 + M * q2 :=
        Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.le_trans hm (Nat.le_add_left (M * q2) a2))
      False.elim (Nat.ne_of_lt h3 heq)
    | Or.inr hge =>
      match Nat.lt_or_ge q2 q1 with
      | Or.inl hlt2 =>
        have hle2 : q2 + 1 ≤ q1 := hlt2
        have hm : M * (q2 + 1) ≤ M * q1 := Nat.mul_le_mul_left M hle2
        have h1 : a2 + M * q2 < M + M * q2 := Nat.add_lt_add_right ha2 (M * q2)
        have h2 : M + M * q2 = M * (q2 + 1) := by rw [natMulAdd, Nat.mul_one, Nat.add_comm]
        have h3 : a2 + M * q2 < a1 + M * q1 :=
          Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.le_trans hm (Nat.le_add_left (M * q1) a1))
        False.elim (Nat.ne_of_lt h3 heq.symm)
      | Or.inr hge2 => Nat.le_antisymm hge2 hge
  rw [hq] at heq
  exact ⟨natAddRightCancel (M * q2) a1 a2 heq, hq⟩

theorem packBias4_inj {a1 b1 c1 d1 a2 b2 c2 d2 : Nat}
    (ha1 : a1 < KBase) (hb1 : b1 < KBase) (hc1 : c1 < KBase)
    (ha2 : a2 < KBase) (hb2 : b2 < KBase) (hc2 : c2 < KBase)
    (heq : packBias4 a1 b1 c1 d1 = packBias4 a2 b2 c2 d2) :
    a1 = a2 ∧ b1 = b2 ∧ c1 = c2 ∧ d1 = d2 :=
  have ⟨ea, eq1⟩ := linComb_inj ha1 ha2 heq
  have ⟨eb, eq2⟩ := linComb_inj hb1 hb2 eq1
  have ⟨ec, ed⟩  := linComb_inj hc1 hc2 eq2
  ⟨ea, eb, ec, ed⟩

structure DiffNat where
  pos : Nat
  neg : Nat

def diffEq (x y : DiffNat) : Prop := x.pos + y.neg = y.pos + x.neg

def diffEqN : DiffNat → DiffNat → Nat
  | ⟨ap, an⟩, ⟨bp, bn⟩ => natEq0 (ap + bn) (bp + an)

theorem diffEqN_sound : {x y : DiffNat} → diffEqN x y = 0 → diffEq x y
  | ⟨_, _⟩, ⟨_, _⟩, h => natEq0_sound h

def dZero : DiffNat := ⟨0, 0⟩
def dPos (n : Nat) : DiffNat := ⟨n, 0⟩
def dAddP : DiffNat → DiffNat → DiffNat | ⟨ap, an⟩, ⟨bp, bn⟩ => ⟨ap + bp, an + bn⟩
def dNegP : DiffNat → DiffNat | ⟨ap, an⟩ => ⟨an, ap⟩
def dScaleP (k : Nat) : DiffNat → DiffNat | ⟨ap, an⟩ => ⟨k * ap, k * an⟩
def dMulP : DiffNat → DiffNat → DiffNat | ⟨ap, an⟩, ⟨bp, bn⟩ => ⟨ap * bp + an * bn, ap * bn + an * bp⟩

structure MuRing where
  c0 : DiffNat
  c1 : DiffNat
  c2 : DiffNat
  c3 : DiffNat

def muZero : MuRing := ⟨dZero, dZero, dZero, dZero⟩
def muNat (n : Nat) : MuRing := ⟨dPos n, dZero, dZero, dZero⟩
def muEq (x y : MuRing) : Prop :=
  diffEq x.c0 y.c0 ∧ diffEq x.c1 y.c1 ∧ diffEq x.c2 y.c2 ∧ diffEq x.c3 y.c3

def muAddP : MuRing → MuRing → MuRing
  | ⟨a0,a1,a2,a3⟩, ⟨b0,b1,b2,b3⟩ => ⟨dAddP a0 b0, dAddP a1 b1, dAddP a2 b2, dAddP a3 b3⟩
def muNegP : MuRing → MuRing
  | ⟨a0,a1,a2,a3⟩ => ⟨dNegP a0, dNegP a1, dNegP a2, dNegP a3⟩
def muScaleP (k : Nat) : MuRing → MuRing
  | ⟨a0,a1,a2,a3⟩ => ⟨dScaleP k a0, dScaleP k a1, dScaleP k a2, dScaleP k a3⟩
def muMulP : MuRing → MuRing → MuRing
  | ⟨a0,a1,a2,a3⟩, ⟨b0,b1,b2,b3⟩ =>
    ⟨dAddP (dMulP a0 b0) (dScaleP 12 (dAddP (dAddP (dMulP a1 b3) (dMulP a2 b2)) (dMulP a3 b1))),
     dAddP (dAddP (dMulP a0 b1) (dMulP a1 b0)) (dScaleP 12 (dAddP (dMulP a2 b3) (dMulP a3 b2))),
     dAddP (dAddP (dAddP (dMulP a0 b2) (dMulP a1 b1)) (dMulP a2 b0)) (dScaleP 12 (dMulP a3 b3)),
     dAddP (dAddP (dMulP a0 b3) (dMulP a1 b2)) (dAddP (dMulP a2 b1) (dMulP a3 b0))⟩

def muEqN : MuRing → MuRing → Nat
  | ⟨a0,a1,a2,a3⟩, ⟨b0,b1,b2,b3⟩ =>
    match diffEqN a0 b0 with
    | 0 => match diffEqN a1 b1 with
      | 0 => match diffEqN a2 b2 with
        | 0 => diffEqN a3 b3
        | _ + 1 => 1
      | _ + 1 => 1
    | _ + 1 => 1

theorem muEqN_sound : {x y : MuRing} → muEqN x y = 0 → muEq x y
  | ⟨a0,a1,a2,a3⟩, ⟨b0,b1,b2,b3⟩, h => by
    change (match diffEqN a0 b0 with | 0 => _ | _ + 1 => 1) = 0 at h
    cases h0 : diffEqN a0 b0 with
    | succ _ => rw [h0] at h; exact Nat.noConfusion h
    | zero =>
      rw [h0] at h
      cases h1 : diffEqN a1 b1 with
      | succ _ => rw [h1] at h; exact Nat.noConfusion h
      | zero =>
        rw [h1] at h
        cases h2 : diffEqN a2 b2 with
        | succ _ => rw [h2] at h; exact Nat.noConfusion h
        | zero =>
          rw [h2] at h
          exact ⟨diffEqN_sound h0, diffEqN_sound h1, diffEqN_sound h2, diffEqN_sound h⟩

structure MuCplx where
  re : MuRing
  im : MuRing

def mcZero : MuCplx := ⟨muZero, muZero⟩
def mcNat (n : Nat) : MuCplx := ⟨muNat n, muZero⟩
def mcEq (z w : MuCplx) : Prop := muEq z.re w.re ∧ muEq z.im w.im
def mcAddP : MuCplx → MuCplx → MuCplx | ⟨ar, ai⟩, ⟨br, bi⟩ => ⟨muAddP ar br, muAddP ai bi⟩
def mcConjP : MuCplx → MuCplx | ⟨ar, ai⟩ => ⟨ar, muNegP ai⟩
def mcScaleP (k : Nat) : MuCplx → MuCplx | ⟨ar, ai⟩ => ⟨muScaleP k ar, muScaleP k ai⟩
def mcMulP : MuCplx → MuCplx → MuCplx
  | ⟨ar, ai⟩, ⟨br, bi⟩ =>
    ⟨muAddP (muMulP ar br) (muNegP (muMulP ai bi)),
     muAddP (muMulP ar bi) (muMulP ai br)⟩

def mcOps : StarRingOps MuCplx := ⟨mcZero, mcAddP, mcMulP, mcConjP, mcEq⟩

def mcEqN : MuCplx → MuCplx → Nat
  | ⟨ar, ai⟩, ⟨br, bi⟩ => match muEqN ar br with | 0 => muEqN ai bi | _ + 1 => 1

theorem mcEqN_sound : {z w : MuCplx} → mcEqN z w = 0 → mcEq z w
  | ⟨ar, ai⟩, ⟨br, bi⟩, h => by
    change (match muEqN ar br with | 0 => muEqN ai bi | _ + 1 => 1) = 0 at h
    cases hr : muEqN ar br with
    | succ _ => rw [hr] at h; exact Nat.noConfusion h
    | zero => rw [hr] at h; exact ⟨muEqN_sound hr, muEqN_sound h⟩

/-! ## 4. Factorized 5-Radical × 12-Phase Alphabet `Sym60` and Zero-Shift/Zero-Division M5 `UInt64` Kernels -/

inductive Rad5 where | r0 | r1 | r2 | r3 | r4
inductive Phase12 where | p0 | p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p11
structure Sym60 where (rad : Rad5) (ph : Phase12)
structure Code5 where (c1 c2 c3 c4 c5 : Sym60)
structure Lanes8 where (r0 r1 r2 r3 i0 i1 i2 i3 : Nat)

def radTag64 : Rad5 → UInt64 | .r0 => 0 | .r1 => 1 | .r2 => 2 | .r3 => 3 | .r4 => 4
def phaseTag64 : Phase12 → UInt64
  | .p0 => 0 | .p1 => 1 | .p2 => 2 | .p3 => 3 | .p4 => 4 | .p5 => 5
  | .p6 => 6 | .p7 => 7 | .p8 => 8 | .p9 => 9 | .p10 => 10 | .p11 => 11
def symTag64 (r : Rad5) (p : Phase12) : UInt64 := 12 * radTag64 r + phaseTag64 p

def tagRad64 (t : UInt64) : UInt64 :=
  if t < 12 then 0 else if t < 24 then 1 else if t < 36 then 2 else if t < 48 then 3 else 4

def tagPhase64 (t : UInt64) : UInt64 :=
  if t < 12 then t else if t < 24 then t - 12 else if t < 36 then t - 24 else if t < 48 then t - 36 else t - 48

def phaseDiff12_64 (pa pb : UInt64) : UInt64 :=
  if pa <= pb then pb - pa else (pb + 12) - pa

def iteLt64 (a b t e : UInt64) : UInt64 := if a < b then t else e

def radPhaseRe64 (ra rb dp : UInt64) : UInt64 :=
  iteLt64 ra 2 (
    iteLt64 ra 1 (
      iteLt64 rb 2 (
        iteLt64 rb 1 (
          (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x0040004000400048 (iteLt64 dp 2 0x0040004200400040 0x0040004000400044)) (iteLt64 dp 4 0x0040004000400040 (iteLt64 dp 5 0x004000400040003c 0x0040003e00400040))) (iteLt64 dp 9 (iteLt64 dp 7 0x0040004000400038 (iteLt64 dp 8 0x0040003e00400040 0x004000400040003c)) (iteLt64 dp 10 0x0040004000400040 (iteLt64 dp 11 0x0040004000400044 0x0040004200400040))))
        ) (
          (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x00400041003e003a (iteLt64 dp 2 0x0040003e00400044 0x004000410042003a)) (iteLt64 dp 4 0x0041003f00400042 (iteLt64 dp 5 0x0040004000440040 0x004100410040003e))) (iteLt64 dp 9 (iteLt64 dp 7 0x0040003f00420046 (iteLt64 dp 8 0x004000420040003c 0x0040003f003e0046)) (iteLt64 dp 10 0x003f00410040003e (iteLt64 dp 11 0x00400040003c0040 0x003f003f00400042))))
        )
      ) (
        iteLt64 rb 3 (
          (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x00400041003e003a (iteLt64 dp 2 0x003f003f00400042 0x00400040003c0040)) (iteLt64 dp 4 0x003f00410040003e (iteLt64 dp 5 0x0040003f003e0046 0x004000420040003c))) (iteLt64 dp 9 (iteLt64 dp 7 0x0040003f00420046 (iteLt64 dp 8 0x004100410040003e 0x0040004000440040)) (iteLt64 dp 10 0x0041003f00400042 (iteLt64 dp 11 0x004000410042003a 0x0040003e00400044))))
        ) (
          iteLt64 rb 4 (
            (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x00410042003a003c (iteLt64 dp 2 0x003f003e0042004c 0x0040004400400038)) (iteLt64 dp 4 0x0041003e003e004c (iteLt64 dp 5 0x003f00420046003c 0x00420040003c0040))) (iteLt64 dp 9 (iteLt64 dp 7 0x003f003e00460044 (iteLt64 dp 8 0x00410042003e0034 0x0040003c00400048)) (iteLt64 dp 10 0x003f004200420034 (iteLt64 dp 11 0x0041003e003a0044 0x003e004000440040))))
          ) (
            (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x00410042003a003c (iteLt64 dp 2 0x003e004000440040 0x0041003e003a0044)) (iteLt64 dp 4 0x003f004200420034 (iteLt64 dp 5 0x0040003c00400048 0x00410042003e0034))) (iteLt64 dp 9 (iteLt64 dp 7 0x003f003e00460044 (iteLt64 dp 8 0x00420040003c0040 0x003f00420046003c)) (iteLt64 dp 10 0x0041003e003e004c (iteLt64 dp 11 0x0040004400400038 0x003f003e0042004c))))
          )
        )
      )
    ) (
      iteLt64 rb 2 (
        iteLt64 rb 1 (
          (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x00400041003e003a (iteLt64 dp 2 0x003f003f00400042 0x00400040003c0040)) (iteLt64 dp 4 0x003f00410040003e (iteLt64 dp 5 0x0040003f003e0046 0x004000420040003c))) (iteLt64 dp 9 (iteLt64 dp 7 0x0040003f00420046 (iteLt64 dp 8 0x004100410040003e 0x0040004000440040)) (iteLt64 dp 10 0x0041003f00400042 (iteLt64 dp 11 0x004000410042003a 0x0040003e00400044))))
        ) (
          (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x0040004000400048 (iteLt64 dp 2 0x0040004200400040 0x0040004000400044)) (iteLt64 dp 4 0x0040004000400040 (iteLt64 dp 5 0x004000400040003c 0x0040003e00400040))) (iteLt64 dp 9 (iteLt64 dp 7 0x0040004000400038 (iteLt64 dp 8 0x0040003e00400040 0x004000400040003c)) (iteLt64 dp 10 0x0040004000400040 (iteLt64 dp 11 0x0040004000400044 0x0040004200400040))))
        )
      ) (
        iteLt64 rb 3 (
          (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x003f003e00460044 (iteLt64 dp 2 0x00420040003c0040 0x003f00420046003c)) (iteLt64 dp 4 0x0041003e003e004c (iteLt64 dp 5 0x0040004400400038 0x003f003e0042004c))) (iteLt64 dp 9 (iteLt64 dp 7 0x00410042003a003c (iteLt64 dp 8 0x003e004000440040 0x0041003e003a0044)) (iteLt64 dp 10 0x003f004200420034 (iteLt64 dp 11 0x0040003c00400048 0x00410042003e0034))))
        ) (
          iteLt64 rb 4 (
            (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x0040003f00420046 (iteLt64 dp 2 0x004000420040003c 0x0040003f003e0046)) (iteLt64 dp 4 0x003f00410040003e (iteLt64 dp 5 0x00400040003c0040 0x003f003f00400042))) (iteLt64 dp 9 (iteLt64 dp 7 0x00400041003e003a (iteLt64 dp 8 0x0040003e00400044 0x004000410042003a)) (iteLt64 dp 10 0x0041003f00400042 (iteLt64 dp 11 0x0040004000440040 0x004100410040003e))))
          ) (
            (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x003c0040004c0040 (iteLt64 dp 2 0x0043003d0034004e 0x003e00470046002e)) (iteLt64 dp 4 0x0040003a0040005c (iteLt64 dp 5 0x00420047003a002e 0x003d003d004c004e))) (iteLt64 dp 9 (iteLt64 dp 7 0x0044004000340040 (iteLt64 dp 8 0x003d0043004c0032 0x00420039003a0052)) (iteLt64 dp 10 0x0040004600400024 (iteLt64 dp 11 0x003e003900460052 0x0043004300340032))))
          )
        )
      )
    )
  ) (
    iteLt64 ra 3 (
      iteLt64 rb 2 (
        iteLt64 rb 1 (
          (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x00400041003e003a (iteLt64 dp 2 0x0040003e00400044 0x004000410042003a)) (iteLt64 dp 4 0x0041003f00400042 (iteLt64 dp 5 0x0040004000440040 0x004100410040003e))) (iteLt64 dp 9 (iteLt64 dp 7 0x0040003f00420046 (iteLt64 dp 8 0x004000420040003c 0x0040003f003e0046)) (iteLt64 dp 10 0x003f00410040003e (iteLt64 dp 11 0x00400040003c0040 0x003f003f00400042))))
        ) (
          (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x003f003e00460044 (iteLt64 dp 2 0x00410042003e0034 0x0040003c00400048)) (iteLt64 dp 4 0x003f004200420034 (iteLt64 dp 5 0x0041003e003a0044 0x003e004000440040))) (iteLt64 dp 9 (iteLt64 dp 7 0x00410042003a003c (iteLt64 dp 8 0x003f003e0042004c 0x0040004400400038)) (iteLt64 dp 10 0x0041003e003e004c (iteLt64 dp 11 0x003f00420046003c 0x00420040003c0040))))
        )
      ) (
        iteLt64 rb 3 (
          (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x0040004000400048 (iteLt64 dp 2 0x0040004200400040 0x0040004000400044)) (iteLt64 dp 4 0x0040004000400040 (iteLt64 dp 5 0x004000400040003c 0x0040003e00400040))) (iteLt64 dp 9 (iteLt64 dp 7 0x0040004000400038 (iteLt64 dp 8 0x0040003e00400040 0x004000400040003c)) (iteLt64 dp 10 0x0040004000400040 (iteLt64 dp 11 0x0040004000400044 0x0040004200400040))))
        ) (
          iteLt64 rb 4 (
            (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x003c0040004c0040 (iteLt64 dp 2 0x0043004300340032 0x003e003900460052)) (iteLt64 dp 4 0x0040004600400024 (iteLt64 dp 5 0x00420039003a0052 0x003d0043004c0032))) (iteLt64 dp 9 (iteLt64 dp 7 0x0044004000340040 (iteLt64 dp 8 0x003d003d004c004e 0x00420047003a002e)) (iteLt64 dp 10 0x0040003a0040005c (iteLt64 dp 11 0x003e00470046002e 0x0043003d0034004e))))
          ) (
            (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x0040003f00420046 (iteLt64 dp 2 0x004100410040003e 0x0040004000440040)) (iteLt64 dp 4 0x0041003f00400042 (iteLt64 dp 5 0x004000410042003a 0x0040003e00400044))) (iteLt64 dp 9 (iteLt64 dp 7 0x00400041003e003a (iteLt64 dp 8 0x003f003f00400042 0x00400040003c0040)) (iteLt64 dp 10 0x003f00410040003e (iteLt64 dp 11 0x0040003f003e0046 0x004000420040003c))))
          )
        )
      )
    ) (
      iteLt64 ra 4 (
        iteLt64 rb 2 (
          iteLt64 rb 1 (
            (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x00410042003a003c (iteLt64 dp 2 0x003e004000440040 0x0041003e003a0044)) (iteLt64 dp 4 0x003f004200420034 (iteLt64 dp 5 0x0040003c00400048 0x00410042003e0034))) (iteLt64 dp 9 (iteLt64 dp 7 0x003f003e00460044 (iteLt64 dp 8 0x00420040003c0040 0x003f00420046003c)) (iteLt64 dp 10 0x0041003e003e004c (iteLt64 dp 11 0x0040004400400038 0x003f003e0042004c))))
          ) (
            (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x0040003f00420046 (iteLt64 dp 2 0x004100410040003e 0x0040004000440040)) (iteLt64 dp 4 0x0041003f00400042 (iteLt64 dp 5 0x004000410042003a 0x0040003e00400044))) (iteLt64 dp 9 (iteLt64 dp 7 0x00400041003e003a (iteLt64 dp 8 0x003f003f00400042 0x00400040003c0040)) (iteLt64 dp 10 0x003f00410040003e (iteLt64 dp 11 0x0040003f003e0046 0x004000420040003c))))
          )
        ) (
          iteLt64 rb 3 (
            (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x003c0040004c0040 (iteLt64 dp 2 0x0043003d0034004e 0x003e00470046002e)) (iteLt64 dp 4 0x0040003a0040005c (iteLt64 dp 5 0x00420047003a002e 0x003d003d004c004e))) (iteLt64 dp 9 (iteLt64 dp 7 0x0044004000340040 (iteLt64 dp 8 0x003d0043004c0032 0x00420039003a0052)) (iteLt64 dp 10 0x0040004600400024 (iteLt64 dp 11 0x003e003900460052 0x0043004300340032))))
          ) (
            iteLt64 rb 4 (
              (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x0040004000400048 (iteLt64 dp 2 0x0040004200400040 0x0040004000400044)) (iteLt64 dp 4 0x0040004000400040 (iteLt64 dp 5 0x004000400040003c 0x0040003e00400040))) (iteLt64 dp 9 (iteLt64 dp 7 0x0040004000400038 (iteLt64 dp 8 0x0040003e00400040 0x004000400040003c)) (iteLt64 dp 10 0x0040004000400040 (iteLt64 dp 11 0x0040004000400044 0x0040004200400040))))
            ) (
              (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x0038004800580024 (iteLt64 dp 2 0x0044003200300070 0x0040005000400008)) (iteLt64 dp 4 0x003c003200500070 (iteLt64 dp 5 0x0048004800280024 0x0038004000600040))) (iteLt64 dp 9 (iteLt64 dp 7 0x004800380028005c (iteLt64 dp 8 0x003c004e00500010 0x0040003000400078)) (iteLt64 dp 10 0x0044004e00300010 (iteLt64 dp 11 0x003800380058005c 0x0048004000200040))))
            )
          )
        )
      ) (
        iteLt64 rb 2 (
          iteLt64 rb 1 (
            (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x00410042003a003c (iteLt64 dp 2 0x003f003e0042004c 0x0040004400400038)) (iteLt64 dp 4 0x0041003e003e004c (iteLt64 dp 5 0x003f00420046003c 0x00420040003c0040))) (iteLt64 dp 9 (iteLt64 dp 7 0x003f003e00460044 (iteLt64 dp 8 0x00410042003e0034 0x0040003c00400048)) (iteLt64 dp 10 0x003f004200420034 (iteLt64 dp 11 0x0041003e003a0044 0x003e004000440040))))
          ) (
            (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x003c0040004c0040 (iteLt64 dp 2 0x0043004300340032 0x003e003900460052)) (iteLt64 dp 4 0x0040004600400024 (iteLt64 dp 5 0x00420039003a0052 0x003d0043004c0032))) (iteLt64 dp 9 (iteLt64 dp 7 0x0044004000340040 (iteLt64 dp 8 0x003d003d004c004e 0x00420047003a002e)) (iteLt64 dp 10 0x0040003a0040005c (iteLt64 dp 11 0x003e00470046002e 0x0043003d0034004e))))
          )
        ) (
          iteLt64 rb 3 (
            (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x0040003f00420046 (iteLt64 dp 2 0x004000420040003c 0x0040003f003e0046)) (iteLt64 dp 4 0x003f00410040003e (iteLt64 dp 5 0x00400040003c0040 0x003f003f00400042))) (iteLt64 dp 9 (iteLt64 dp 7 0x00400041003e003a (iteLt64 dp 8 0x0040003e00400044 0x004000410042003a)) (iteLt64 dp 10 0x0041003f00400042 (iteLt64 dp 11 0x0040004000440040 0x004100410040003e))))
          ) (
            iteLt64 rb 4 (
              (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x0038004800580024 (iteLt64 dp 2 0x0048004000200040 0x003800380058005c)) (iteLt64 dp 4 0x0044004e00300010 (iteLt64 dp 5 0x0040003000400078 0x003c004e00500010))) (iteLt64 dp 9 (iteLt64 dp 7 0x004800380028005c (iteLt64 dp 8 0x0038004000600040 0x0048004800280024)) (iteLt64 dp 10 0x003c003200500070 (iteLt64 dp 11 0x0040005000400008 0x0044003200300070))))
            ) (
              (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x0040004000400048 (iteLt64 dp 2 0x0040004200400040 0x0040004000400044)) (iteLt64 dp 4 0x0040004000400040 (iteLt64 dp 5 0x004000400040003c 0x0040003e00400040))) (iteLt64 dp 9 (iteLt64 dp 7 0x0040004000400038 (iteLt64 dp 8 0x0040003e00400040 0x004000400040003c)) (iteLt64 dp 10 0x0040004000400040 (iteLt64 dp 11 0x0040004000400044 0x0040004200400040))))
            )
          )
        )
      )
    )
  )
def radPhaseIm64 (ra rb dp : UInt64) : UInt64 :=
  iteLt64 ra 2 (
    iteLt64 ra 1 (
      iteLt64 rb 2 (
        iteLt64 rb 1 (
          (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x0040004000400040 (iteLt64 dp 2 0x0040004000400044 0x0040004200400040)) (iteLt64 dp 4 0x0040004000400048 (iteLt64 dp 5 0x0040004200400040 0x0040004000400044))) (iteLt64 dp 9 (iteLt64 dp 7 0x0040004000400040 (iteLt64 dp 8 0x004000400040003c 0x0040003e00400040)) (iteLt64 dp 10 0x0040004000400038 (iteLt64 dp 11 0x0040003e00400040 0x004000400040003c))))
        ) (
          (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x003f00410040003e (iteLt64 dp 2 0x00400040003c0040 0x003f003f00400042)) (iteLt64 dp 4 0x00400041003e003a (iteLt64 dp 5 0x0040003e00400044 0x004000410042003a))) (iteLt64 dp 9 (iteLt64 dp 7 0x0041003f00400042 (iteLt64 dp 8 0x0040004000440040 0x004100410040003e)) (iteLt64 dp 10 0x0040003f00420046 (iteLt64 dp 11 0x004000420040003c 0x0040003f003e0046))))
        )
      ) (
        iteLt64 rb 3 (
          (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x0041003f00400042 (iteLt64 dp 2 0x004000410042003a 0x0040003e00400044)) (iteLt64 dp 4 0x00400041003e003a (iteLt64 dp 5 0x003f003f00400042 0x00400040003c0040))) (iteLt64 dp 9 (iteLt64 dp 7 0x003f00410040003e (iteLt64 dp 8 0x0040003f003e0046 0x004000420040003c)) (iteLt64 dp 10 0x0040003f00420046 (iteLt64 dp 11 0x004100410040003e 0x0040004000440040))))
        ) (
          iteLt64 rb 4 (
            (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x003f004200420034 (iteLt64 dp 2 0x0041003e003a0044 0x003e004000440040)) (iteLt64 dp 4 0x00410042003a003c (iteLt64 dp 5 0x003f003e0042004c 0x0040004400400038))) (iteLt64 dp 9 (iteLt64 dp 7 0x0041003e003e004c (iteLt64 dp 8 0x003f00420046003c 0x00420040003c0040)) (iteLt64 dp 10 0x003f003e00460044 (iteLt64 dp 11 0x00410042003e0034 0x0040003c00400048))))
          ) (
            (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x0041003e003e004c (iteLt64 dp 2 0x0040004400400038 0x003f003e0042004c)) (iteLt64 dp 4 0x00410042003a003c (iteLt64 dp 5 0x003e004000440040 0x0041003e003a0044))) (iteLt64 dp 9 (iteLt64 dp 7 0x003f004200420034 (iteLt64 dp 8 0x0040003c00400048 0x00410042003e0034)) (iteLt64 dp 10 0x003f003e00460044 (iteLt64 dp 11 0x00420040003c0040 0x003f00420046003c))))
          )
        )
      )
    ) (
      iteLt64 rb 2 (
        iteLt64 rb 1 (
          (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x0041003f00400042 (iteLt64 dp 2 0x004000410042003a 0x0040003e00400044)) (iteLt64 dp 4 0x00400041003e003a (iteLt64 dp 5 0x003f003f00400042 0x00400040003c0040))) (iteLt64 dp 9 (iteLt64 dp 7 0x003f00410040003e (iteLt64 dp 8 0x0040003f003e0046 0x004000420040003c)) (iteLt64 dp 10 0x0040003f00420046 (iteLt64 dp 11 0x004100410040003e 0x0040004000440040))))
        ) (
          (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x0040004000400040 (iteLt64 dp 2 0x0040004000400044 0x0040004200400040)) (iteLt64 dp 4 0x0040004000400048 (iteLt64 dp 5 0x0040004200400040 0x0040004000400044))) (iteLt64 dp 9 (iteLt64 dp 7 0x0040004000400040 (iteLt64 dp 8 0x004000400040003c 0x0040003e00400040)) (iteLt64 dp 10 0x0040004000400038 (iteLt64 dp 11 0x0040003e00400040 0x004000400040003c))))
        )
      ) (
        iteLt64 rb 3 (
          (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x003f004200420034 (iteLt64 dp 2 0x0040003c00400048 0x00410042003e0034)) (iteLt64 dp 4 0x003f003e00460044 (iteLt64 dp 5 0x00420040003c0040 0x003f00420046003c))) (iteLt64 dp 9 (iteLt64 dp 7 0x0041003e003e004c (iteLt64 dp 8 0x0040004400400038 0x003f003e0042004c)) (iteLt64 dp 10 0x00410042003a003c (iteLt64 dp 11 0x003e004000440040 0x0041003e003a0044))))
        ) (
          iteLt64 rb 4 (
            (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x0041003f00400042 (iteLt64 dp 2 0x0040004000440040 0x004100410040003e)) (iteLt64 dp 4 0x0040003f00420046 (iteLt64 dp 5 0x004000420040003c 0x0040003f003e0046))) (iteLt64 dp 9 (iteLt64 dp 7 0x003f00410040003e (iteLt64 dp 8 0x00400040003c0040 0x003f003f00400042)) (iteLt64 dp 10 0x00400041003e003a (iteLt64 dp 11 0x0040003e00400044 0x004000410042003a))))
          ) (
            (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x0040004600400024 (iteLt64 dp 2 0x003e003900460052 0x0043004300340032)) (iteLt64 dp 4 0x003c0040004c0040 (iteLt64 dp 5 0x0043003d0034004e 0x003e00470046002e))) (iteLt64 dp 9 (iteLt64 dp 7 0x0040003a0040005c (iteLt64 dp 8 0x00420047003a002e 0x003d003d004c004e)) (iteLt64 dp 10 0x0044004000340040 (iteLt64 dp 11 0x003d0043004c0032 0x00420039003a0052))))
          )
        )
      )
    )
  ) (
    iteLt64 ra 3 (
      iteLt64 rb 2 (
        iteLt64 rb 1 (
          (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x003f00410040003e (iteLt64 dp 2 0x00400040003c0040 0x003f003f00400042)) (iteLt64 dp 4 0x00400041003e003a (iteLt64 dp 5 0x0040003e00400044 0x004000410042003a))) (iteLt64 dp 9 (iteLt64 dp 7 0x0041003f00400042 (iteLt64 dp 8 0x0040004000440040 0x004100410040003e)) (iteLt64 dp 10 0x0040003f00420046 (iteLt64 dp 11 0x004000420040003c 0x0040003f003e0046))))
        ) (
          (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x0041003e003e004c (iteLt64 dp 2 0x003f00420046003c 0x00420040003c0040)) (iteLt64 dp 4 0x003f003e00460044 (iteLt64 dp 5 0x00410042003e0034 0x0040003c00400048))) (iteLt64 dp 9 (iteLt64 dp 7 0x003f004200420034 (iteLt64 dp 8 0x0041003e003a0044 0x003e004000440040)) (iteLt64 dp 10 0x00410042003a003c (iteLt64 dp 11 0x003f003e0042004c 0x0040004400400038))))
        )
      ) (
        iteLt64 rb 3 (
          (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x0040004000400040 (iteLt64 dp 2 0x0040004000400044 0x0040004200400040)) (iteLt64 dp 4 0x0040004000400048 (iteLt64 dp 5 0x0040004200400040 0x0040004000400044))) (iteLt64 dp 9 (iteLt64 dp 7 0x0040004000400040 (iteLt64 dp 8 0x004000400040003c 0x0040003e00400040)) (iteLt64 dp 10 0x0040004000400038 (iteLt64 dp 11 0x0040003e00400040 0x004000400040003c))))
        ) (
          iteLt64 rb 4 (
            (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x0040003a0040005c (iteLt64 dp 2 0x003e00470046002e 0x0043003d0034004e)) (iteLt64 dp 4 0x003c0040004c0040 (iteLt64 dp 5 0x0043004300340032 0x003e003900460052))) (iteLt64 dp 9 (iteLt64 dp 7 0x0040004600400024 (iteLt64 dp 8 0x00420039003a0052 0x003d0043004c0032)) (iteLt64 dp 10 0x0044004000340040 (iteLt64 dp 11 0x003d003d004c004e 0x00420047003a002e))))
          ) (
            (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x003f00410040003e (iteLt64 dp 2 0x0040003f003e0046 0x004000420040003c)) (iteLt64 dp 4 0x0040003f00420046 (iteLt64 dp 5 0x004100410040003e 0x0040004000440040))) (iteLt64 dp 9 (iteLt64 dp 7 0x0041003f00400042 (iteLt64 dp 8 0x004000410042003a 0x0040003e00400044)) (iteLt64 dp 10 0x00400041003e003a (iteLt64 dp 11 0x003f003f00400042 0x00400040003c0040))))
          )
        )
      )
    ) (
      iteLt64 ra 4 (
        iteLt64 rb 2 (
          iteLt64 rb 1 (
            (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x0041003e003e004c (iteLt64 dp 2 0x0040004400400038 0x003f003e0042004c)) (iteLt64 dp 4 0x00410042003a003c (iteLt64 dp 5 0x003e004000440040 0x0041003e003a0044))) (iteLt64 dp 9 (iteLt64 dp 7 0x003f004200420034 (iteLt64 dp 8 0x0040003c00400048 0x00410042003e0034)) (iteLt64 dp 10 0x003f003e00460044 (iteLt64 dp 11 0x00420040003c0040 0x003f00420046003c))))
          ) (
            (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x003f00410040003e (iteLt64 dp 2 0x0040003f003e0046 0x004000420040003c)) (iteLt64 dp 4 0x0040003f00420046 (iteLt64 dp 5 0x004100410040003e 0x0040004000440040))) (iteLt64 dp 9 (iteLt64 dp 7 0x0041003f00400042 (iteLt64 dp 8 0x004000410042003a 0x0040003e00400044)) (iteLt64 dp 10 0x00400041003e003a (iteLt64 dp 11 0x003f003f00400042 0x00400040003c0040))))
          )
        ) (
          iteLt64 rb 3 (
            (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x0040004600400024 (iteLt64 dp 2 0x003e003900460052 0x0043004300340032)) (iteLt64 dp 4 0x003c0040004c0040 (iteLt64 dp 5 0x0043003d0034004e 0x003e00470046002e))) (iteLt64 dp 9 (iteLt64 dp 7 0x0040003a0040005c (iteLt64 dp 8 0x00420047003a002e 0x003d003d004c004e)) (iteLt64 dp 10 0x0044004000340040 (iteLt64 dp 11 0x003d0043004c0032 0x00420039003a0052))))
          ) (
            iteLt64 rb 4 (
              (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x0040004000400040 (iteLt64 dp 2 0x0040004000400044 0x0040004200400040)) (iteLt64 dp 4 0x0040004000400048 (iteLt64 dp 5 0x0040004200400040 0x0040004000400044))) (iteLt64 dp 9 (iteLt64 dp 7 0x0040004000400040 (iteLt64 dp 8 0x004000400040003c 0x0040003e00400040)) (iteLt64 dp 10 0x0040004000400038 (iteLt64 dp 11 0x0040003e00400040 0x004000400040003c))))
            ) (
              (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x0044004e00300010 (iteLt64 dp 2 0x003800380058005c 0x0048004000200040)) (iteLt64 dp 4 0x0038004800580024 (iteLt64 dp 5 0x0044003200300070 0x0040005000400008))) (iteLt64 dp 9 (iteLt64 dp 7 0x003c003200500070 (iteLt64 dp 8 0x0048004800280024 0x0038004000600040)) (iteLt64 dp 10 0x004800380028005c (iteLt64 dp 11 0x003c004e00500010 0x0040003000400078))))
            )
          )
        )
      ) (
        iteLt64 rb 2 (
          iteLt64 rb 1 (
            (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x003f004200420034 (iteLt64 dp 2 0x0041003e003a0044 0x003e004000440040)) (iteLt64 dp 4 0x00410042003a003c (iteLt64 dp 5 0x003f003e0042004c 0x0040004400400038))) (iteLt64 dp 9 (iteLt64 dp 7 0x0041003e003e004c (iteLt64 dp 8 0x003f00420046003c 0x00420040003c0040)) (iteLt64 dp 10 0x003f003e00460044 (iteLt64 dp 11 0x00410042003e0034 0x0040003c00400048))))
          ) (
            (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x0040003a0040005c (iteLt64 dp 2 0x003e00470046002e 0x0043003d0034004e)) (iteLt64 dp 4 0x003c0040004c0040 (iteLt64 dp 5 0x0043004300340032 0x003e003900460052))) (iteLt64 dp 9 (iteLt64 dp 7 0x0040004600400024 (iteLt64 dp 8 0x00420039003a0052 0x003d0043004c0032)) (iteLt64 dp 10 0x0044004000340040 (iteLt64 dp 11 0x003d003d004c004e 0x00420047003a002e))))
          )
        ) (
          iteLt64 rb 3 (
            (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x0041003f00400042 (iteLt64 dp 2 0x0040004000440040 0x004100410040003e)) (iteLt64 dp 4 0x0040003f00420046 (iteLt64 dp 5 0x004000420040003c 0x0040003f003e0046))) (iteLt64 dp 9 (iteLt64 dp 7 0x003f00410040003e (iteLt64 dp 8 0x00400040003c0040 0x003f003f00400042)) (iteLt64 dp 10 0x00400041003e003a (iteLt64 dp 11 0x0040003e00400044 0x004000410042003a))))
          ) (
            iteLt64 rb 4 (
              (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x003c003200500070 (iteLt64 dp 2 0x0040005000400008 0x0044003200300070)) (iteLt64 dp 4 0x0038004800580024 (iteLt64 dp 5 0x0048004000200040 0x003800380058005c))) (iteLt64 dp 9 (iteLt64 dp 7 0x0044004e00300010 (iteLt64 dp 8 0x0040003000400078 0x003c004e00500010)) (iteLt64 dp 10 0x004800380028005c (iteLt64 dp 11 0x0038004000600040 0x0048004800280024))))
            ) (
              (iteLt64 dp 6 (iteLt64 dp 3 (iteLt64 dp 1 0x0040004000400040 (iteLt64 dp 2 0x0040004000400044 0x0040004200400040)) (iteLt64 dp 4 0x0040004000400048 (iteLt64 dp 5 0x0040004200400040 0x0040004000400044))) (iteLt64 dp 9 (iteLt64 dp 7 0x0040004000400040 (iteLt64 dp 8 0x004000400040003c 0x0040003e00400040)) (iteLt64 dp 10 0x0040004000400038 (iteLt64 dp 11 0x0040003e00400040 0x004000400040003c))))
            )
          )
        )
      )
    )
  )

def kroneckerPairRe64 (tx ty : UInt64) : UInt64 :=
  radPhaseRe64 (tagRad64 tx) (tagRad64 ty) (phaseDiff12_64 (tagPhase64 tx) (tagPhase64 ty))

def kroneckerPairIm64 (tx ty : UInt64) : UInt64 :=
  radPhaseIm64 (tagRad64 tx) (tagRad64 ty) (phaseDiff12_64 (tagPhase64 tx) (tagPhase64 ty))

def grasslInnerRe64 (u1 u2 u3 u4 u5 w1 w2 w3 w4 w5 : UInt64) : UInt64 :=
  ((((0x0040004000400048 + kroneckerPairRe64 u1 w1) + kroneckerPairRe64 u2 w2) +
    kroneckerPairRe64 u3 w3) + kroneckerPairRe64 u4 w4) + kroneckerPairRe64 u5 w5

def grasslInnerIm64 (u1 u2 u3 u4 u5 w1 w2 w3 w4 w5 : UInt64) : UInt64 :=
  ((((0x0040004000400040 + kroneckerPairIm64 u1 w1) + kroneckerPairIm64 u2 w2) +
    kroneckerPairIm64 u3 w3) + kroneckerPairIm64 u4 w4) + kroneckerPairIm64 u5 w5

/-- Pure-scalar 64-bit M5 orthogonality check (`<8 u, 8 w> == 0`). -/
def grasslIsOrth64 (u1 u2 u3 u4 u5 w1 w2 w3 w4 w5 : UInt64) : UInt64 :=
  u64Eq1 (grasslInnerRe64 u1 u2 u3 u4 u5 w1 w2 w3 w4 w5) 0x0180018001800180 *
  u64Eq1 (grasslInnerIm64 u1 u2 u3 u4 u5 w1 w2 w3 w4 w5) 0x0180018001800180

def divStepBase64 (base B w q s : UInt64) : UInt64 :=
  if base + B * (q + s) <= w then q + s else q

def divB10Base64 (base B w : UInt64) : UInt64 :=
  let q := divStepBase64 base B w 0 512
  let q := divStepBase64 base B w q 256
  let q := divStepBase64 base B w q 128
  let q := divStepBase64 base B w q 64
  let q := divStepBase64 base B w q 32
  let q := divStepBase64 base B w q 16
  let q := divStepBase64 base B w q 8
  let q := divStepBase64 base B w q 4
  let q := divStepBase64 base B w q 2
  divStepBase64 base B w q 1

def grasslUnbiasedPoly64 (r0 r1 r2 r3 i0 i1 i2 i3 : UInt64) : UInt64 :=
  u64Eq1 (589824 + (r0 * r3 + r1 * r2 + i0 * i3 + i1 * i2))
         (384 * (r0 + r3 + r1 + r2 + i0 + i3 + i1 + i2)) *
  (u64Eq1 (3833856 + ((r0 * r1 + i0 * i1) + 12 * (r2 * r3 + i2 * i3)))
          (384 * ((r0 + r1 + i0 + i1) + 12 * (r2 + r3 + i2 + i3))) *
   (u64Eq1 (4423680 + (2 * (r0 * r2 + i0 * i2) + (r1 * r1 + i1 * i1) + 12 * (r3 * r3 + i3 * i3)))
           (384 * (2 * (r0 + r2 + i0 + i2) + 2 * (r1 + i1) + 24 * (r3 + i3))) *
    u64Eq1 (10911744 + ((r0 * r0 + i0 * i0) + 12 * (2 * (r1 * r3 + i1 * i3) + r2 * r2 + i2 * i2)))
           (384 + 384 * (2 * (r0 + i0) + 24 * (r1 + r3 + i1 + i3 + r2 + i2)))))

/-- Zero-shift, zero-subtraction, zero-division 64-bit M5 unbiasedness check (`|<8 u, 8 w>|^2 == 24576`). -/
def grasslIsUnbiased64 (u1 u2 u3 u4 u5 w1 w2 w3 w4 w5 : UInt64) : UInt64 :=
  let re := grasslInnerRe64 u1 u2 u3 u4 u5 w1 w2 w3 w4 w5
  let r3 := divB10Base64 0 0x0001000000000000 re
  let b3 := 0x0001000000000000 * r3
  let r2 := divB10Base64 b3 0x0000000100000000 re
  let b2 := b3 + 0x0000000100000000 * r2
  let r1 := divB10Base64 b2 0x0000000000010000 re
  let b1 := b2 + 0x0000000000010000 * r1
  let r0 := divB10Base64 b1 1 re
  let im := grasslInnerIm64 u1 u2 u3 u4 u5 w1 w2 w3 w4 w5
  let i3 := divB10Base64 0 0x0001000000000000 im
  let c3 := 0x0001000000000000 * i3
  let i2 := divB10Base64 c3 0x0000000100000000 im
  let c2 := c3 + 0x0000000100000000 * i2
  let i1 := divB10Base64 c2 0x0000000000010000 im
  let c1 := c2 + 0x0000000000010000 * i1
  let i0 := divB10Base64 c1 1 im
  grasslUnbiasedPoly64 r0 r1 r2 r3 i0 i1 i2 i3

def repMc (r : Rad5) : MuCplx := Rad5.casesOn r
  (⟨⟨⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩)
  (⟨⟨⟨0, 6⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩⟩)
  (⟨⟨⟨0, 6⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩⟩)
  (⟨⟨⟨0, 4⟩, ⟨0, 6⟩, ⟨2, 0⟩, ⟨1, 0⟩⟩, ⟨⟨0, 12⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩⟩⟩)
  (⟨⟨⟨0, 4⟩, ⟨0, 6⟩, ⟨2, 0⟩, ⟨1, 0⟩⟩, ⟨⟨12, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩⟩⟩)
def zeta4Mc (p : Phase12) : MuCplx := Phase12.casesOn p
  (⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩)
  (⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩)
  (⟨⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩)
  (⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩)
  (⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩)
  (⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩)
  (⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩)
  (⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩)
  (⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩)
  (⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩)
  (⟨⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩)
  (⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩)
def symToMc (s : Sym60) : MuCplx := Rad5.casesOn s.rad
  (Phase12.casesOn s.ph (⟨⟨⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩, ⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩))
  (Phase12.casesOn s.ph (⟨⟨⟨0, 6⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩⟩) (⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨0, 6⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩⟩) (⟨⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩, ⟨⟨0, 6⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩, ⟨⟨0, 6⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩⟩) (⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨6, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩⟩) (⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩, ⟨⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩, ⟨⟨6, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩))
  (Phase12.casesOn s.ph (⟨⟨⟨0, 6⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩⟩) (⟨⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩, ⟨⟨0, 6⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩, ⟨⟨0, 6⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨6, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩⟩) (⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩⟩) (⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩, ⟨⟨6, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩, ⟨⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨0, 6⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩⟩) (⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩))
  (Phase12.casesOn s.ph (⟨⟨⟨0, 4⟩, ⟨0, 6⟩, ⟨2, 0⟩, ⟨1, 0⟩⟩, ⟨⟨0, 12⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩⟩⟩) (⟨⟨⟨12, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩⟩, ⟨⟨4, 0⟩, ⟨0, 6⟩, ⟨0, 2⟩, ⟨1, 0⟩⟩⟩) (⟨⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩) (⟨⟨⟨12, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩⟩, ⟨⟨0, 4⟩, ⟨0, 6⟩, ⟨2, 0⟩, ⟨1, 0⟩⟩⟩) (⟨⟨⟨0, 4⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩⟩, ⟨⟨12, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩⟩⟩) (⟨⟨⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨2, 0⟩⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨4, 0⟩, ⟨6, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩⟩, ⟨⟨12, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩⟩⟩) (⟨⟨⟨0, 12⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨1, 0⟩⟩, ⟨⟨0, 4⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩⟩⟩) (⟨⟨⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨2, 0⟩⟩⟩) (⟨⟨⟨0, 12⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩⟩, ⟨⟨4, 0⟩, ⟨6, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩⟩⟩) (⟨⟨⟨4, 0⟩, ⟨0, 6⟩, ⟨0, 2⟩, ⟨1, 0⟩⟩, ⟨⟨0, 12⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨1, 0⟩⟩⟩) (⟨⟨⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩, ⟨⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩⟩⟩))
  (Phase12.casesOn s.ph (⟨⟨⟨0, 4⟩, ⟨0, 6⟩, ⟨2, 0⟩, ⟨1, 0⟩⟩, ⟨⟨12, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩⟩⟩) (⟨⟨⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨4, 0⟩, ⟨0, 6⟩, ⟨0, 2⟩, ⟨1, 0⟩⟩, ⟨⟨12, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩⟩⟩) (⟨⟨⟨0, 12⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩⟩, ⟨⟨0, 4⟩, ⟨0, 6⟩, ⟨2, 0⟩, ⟨1, 0⟩⟩⟩) (⟨⟨⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩) (⟨⟨⟨0, 12⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨1, 0⟩⟩, ⟨⟨4, 0⟩, ⟨0, 6⟩, ⟨0, 2⟩, ⟨1, 0⟩⟩⟩) (⟨⟨⟨4, 0⟩, ⟨6, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩⟩, ⟨⟨0, 12⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩⟩⟩) (⟨⟨⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨2, 0⟩⟩, ⟨⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨0, 4⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩⟩, ⟨⟨0, 12⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨1, 0⟩⟩⟩) (⟨⟨⟨12, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩⟩, ⟨⟨4, 0⟩, ⟨6, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩⟩⟩) (⟨⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨2, 0⟩⟩⟩) (⟨⟨⟨12, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩⟩, ⟨⟨0, 4⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩⟩⟩))
def phaseDiff12 (pa pb : Phase12) : Phase12 := Phase12.casesOn pa
  (Phase12.casesOn pb Phase12.p0 Phase12.p1 Phase12.p2 Phase12.p3 Phase12.p4 Phase12.p5 Phase12.p6 Phase12.p7 Phase12.p8 Phase12.p9 Phase12.p10 Phase12.p11)
  (Phase12.casesOn pb Phase12.p11 Phase12.p0 Phase12.p1 Phase12.p2 Phase12.p3 Phase12.p4 Phase12.p5 Phase12.p6 Phase12.p7 Phase12.p8 Phase12.p9 Phase12.p10)
  (Phase12.casesOn pb Phase12.p10 Phase12.p11 Phase12.p0 Phase12.p1 Phase12.p2 Phase12.p3 Phase12.p4 Phase12.p5 Phase12.p6 Phase12.p7 Phase12.p8 Phase12.p9)
  (Phase12.casesOn pb Phase12.p9 Phase12.p10 Phase12.p11 Phase12.p0 Phase12.p1 Phase12.p2 Phase12.p3 Phase12.p4 Phase12.p5 Phase12.p6 Phase12.p7 Phase12.p8)
  (Phase12.casesOn pb Phase12.p8 Phase12.p9 Phase12.p10 Phase12.p11 Phase12.p0 Phase12.p1 Phase12.p2 Phase12.p3 Phase12.p4 Phase12.p5 Phase12.p6 Phase12.p7)
  (Phase12.casesOn pb Phase12.p7 Phase12.p8 Phase12.p9 Phase12.p10 Phase12.p11 Phase12.p0 Phase12.p1 Phase12.p2 Phase12.p3 Phase12.p4 Phase12.p5 Phase12.p6)
  (Phase12.casesOn pb Phase12.p6 Phase12.p7 Phase12.p8 Phase12.p9 Phase12.p10 Phase12.p11 Phase12.p0 Phase12.p1 Phase12.p2 Phase12.p3 Phase12.p4 Phase12.p5)
  (Phase12.casesOn pb Phase12.p5 Phase12.p6 Phase12.p7 Phase12.p8 Phase12.p9 Phase12.p10 Phase12.p11 Phase12.p0 Phase12.p1 Phase12.p2 Phase12.p3 Phase12.p4)
  (Phase12.casesOn pb Phase12.p4 Phase12.p5 Phase12.p6 Phase12.p7 Phase12.p8 Phase12.p9 Phase12.p10 Phase12.p11 Phase12.p0 Phase12.p1 Phase12.p2 Phase12.p3)
  (Phase12.casesOn pb Phase12.p3 Phase12.p4 Phase12.p5 Phase12.p6 Phase12.p7 Phase12.p8 Phase12.p9 Phase12.p10 Phase12.p11 Phase12.p0 Phase12.p1 Phase12.p2)
  (Phase12.casesOn pb Phase12.p2 Phase12.p3 Phase12.p4 Phase12.p5 Phase12.p6 Phase12.p7 Phase12.p8 Phase12.p9 Phase12.p10 Phase12.p11 Phase12.p0 Phase12.p1)
  (Phase12.casesOn pb Phase12.p1 Phase12.p2 Phase12.p3 Phase12.p4 Phase12.p5 Phase12.p6 Phase12.p7 Phase12.p8 Phase12.p9 Phase12.p10 Phase12.p11 Phase12.p0)
def radPhaseLanes8 (ra rb : Rad5) (dp : Phase12) : Lanes8 := Rad5.casesOn ra
  (Rad5.casesOn rb
    (Phase12.casesOn dp (Lanes8.mk 72 64 64 64 64 64 64 64) (Lanes8.mk 64 64 66 64 68 64 64 64) (Lanes8.mk 68 64 64 64 64 64 66 64) (Lanes8.mk 64 64 64 64 72 64 64 64) (Lanes8.mk 60 64 64 64 64 64 66 64) (Lanes8.mk 64 64 62 64 68 64 64 64) (Lanes8.mk 56 64 64 64 64 64 64 64) (Lanes8.mk 64 64 62 64 60 64 64 64) (Lanes8.mk 60 64 64 64 64 64 62 64) (Lanes8.mk 64 64 64 64 56 64 64 64) (Lanes8.mk 68 64 64 64 64 64 62 64) (Lanes8.mk 64 64 66 64 60 64 64 64))
    (Phase12.casesOn dp (Lanes8.mk 58 62 65 64 62 64 65 63) (Lanes8.mk 68 64 62 64 64 60 64 64) (Lanes8.mk 58 66 65 64 66 64 63 63) (Lanes8.mk 66 64 63 65 58 62 65 64) (Lanes8.mk 64 68 64 64 68 64 62 64) (Lanes8.mk 62 64 65 65 58 66 65 64) (Lanes8.mk 70 66 63 64 66 64 63 65) (Lanes8.mk 60 64 66 64 64 68 64 64) (Lanes8.mk 70 62 63 64 62 64 65 65) (Lanes8.mk 62 64 65 63 70 66 63 64) (Lanes8.mk 64 60 64 64 60 64 66 64) (Lanes8.mk 66 64 63 63 70 62 63 64))
    (Phase12.casesOn dp (Lanes8.mk 58 62 65 64 66 64 63 65) (Lanes8.mk 66 64 63 63 58 66 65 64) (Lanes8.mk 64 60 64 64 68 64 62 64) (Lanes8.mk 62 64 65 63 58 62 65 64) (Lanes8.mk 70 62 63 64 66 64 63 63) (Lanes8.mk 60 64 66 64 64 60 64 64) (Lanes8.mk 70 66 63 64 62 64 65 63) (Lanes8.mk 62 64 65 65 70 62 63 64) (Lanes8.mk 64 68 64 64 60 64 66 64) (Lanes8.mk 66 64 63 65 70 66 63 64) (Lanes8.mk 58 66 65 64 62 64 65 65) (Lanes8.mk 68 64 62 64 64 68 64 64))
    (Phase12.casesOn dp (Lanes8.mk 60 58 66 65 52 66 66 63) (Lanes8.mk 76 66 62 63 68 58 62 65) (Lanes8.mk 56 64 68 64 64 68 64 62) (Lanes8.mk 76 62 62 65 60 58 66 65) (Lanes8.mk 60 70 66 63 76 66 62 63) (Lanes8.mk 64 60 64 66 56 64 68 64) (Lanes8.mk 68 70 62 63 76 62 62 65) (Lanes8.mk 52 62 66 65 60 70 66 63) (Lanes8.mk 72 64 60 64 64 60 64 66) (Lanes8.mk 52 66 66 63 68 70 62 63) (Lanes8.mk 68 58 62 65 52 62 66 65) (Lanes8.mk 64 68 64 62 72 64 60 64))
    (Phase12.casesOn dp (Lanes8.mk 60 58 66 65 76 62 62 65) (Lanes8.mk 64 68 64 62 56 64 68 64) (Lanes8.mk 68 58 62 65 76 66 62 63) (Lanes8.mk 52 66 66 63 60 58 66 65) (Lanes8.mk 72 64 60 64 64 68 64 62) (Lanes8.mk 52 62 66 65 68 58 62 65) (Lanes8.mk 68 70 62 63 52 66 66 63) (Lanes8.mk 64 60 64 66 72 64 60 64) (Lanes8.mk 60 70 66 63 52 62 66 65) (Lanes8.mk 76 62 62 65 68 70 62 63) (Lanes8.mk 56 64 68 64 64 60 64 66) (Lanes8.mk 76 66 62 63 60 70 66 63)))
  (Rad5.casesOn rb
    (Phase12.casesOn dp (Lanes8.mk 58 62 65 64 66 64 63 65) (Lanes8.mk 66 64 63 63 58 66 65 64) (Lanes8.mk 64 60 64 64 68 64 62 64) (Lanes8.mk 62 64 65 63 58 62 65 64) (Lanes8.mk 70 62 63 64 66 64 63 63) (Lanes8.mk 60 64 66 64 64 60 64 64) (Lanes8.mk 70 66 63 64 62 64 65 63) (Lanes8.mk 62 64 65 65 70 62 63 64) (Lanes8.mk 64 68 64 64 60 64 66 64) (Lanes8.mk 66 64 63 65 70 66 63 64) (Lanes8.mk 58 66 65 64 62 64 65 65) (Lanes8.mk 68 64 62 64 64 68 64 64))
    (Phase12.casesOn dp (Lanes8.mk 72 64 64 64 64 64 64 64) (Lanes8.mk 64 64 66 64 68 64 64 64) (Lanes8.mk 68 64 64 64 64 64 66 64) (Lanes8.mk 64 64 64 64 72 64 64 64) (Lanes8.mk 60 64 64 64 64 64 66 64) (Lanes8.mk 64 64 62 64 68 64 64 64) (Lanes8.mk 56 64 64 64 64 64 64 64) (Lanes8.mk 64 64 62 64 60 64 64 64) (Lanes8.mk 60 64 64 64 64 64 62 64) (Lanes8.mk 64 64 64 64 56 64 64 64) (Lanes8.mk 68 64 64 64 64 64 62 64) (Lanes8.mk 64 64 66 64 60 64 64 64))
    (Phase12.casesOn dp (Lanes8.mk 68 70 62 63 52 66 66 63) (Lanes8.mk 64 60 64 66 72 64 60 64) (Lanes8.mk 60 70 66 63 52 62 66 65) (Lanes8.mk 76 62 62 65 68 70 62 63) (Lanes8.mk 56 64 68 64 64 60 64 66) (Lanes8.mk 76 66 62 63 60 70 66 63) (Lanes8.mk 60 58 66 65 76 62 62 65) (Lanes8.mk 64 68 64 62 56 64 68 64) (Lanes8.mk 68 58 62 65 76 66 62 63) (Lanes8.mk 52 66 66 63 60 58 66 65) (Lanes8.mk 72 64 60 64 64 68 64 62) (Lanes8.mk 52 62 66 65 68 58 62 65))
    (Phase12.casesOn dp (Lanes8.mk 70 66 63 64 66 64 63 65) (Lanes8.mk 60 64 66 64 64 68 64 64) (Lanes8.mk 70 62 63 64 62 64 65 65) (Lanes8.mk 62 64 65 63 70 66 63 64) (Lanes8.mk 64 60 64 64 60 64 66 64) (Lanes8.mk 66 64 63 63 70 62 63 64) (Lanes8.mk 58 62 65 64 62 64 65 63) (Lanes8.mk 68 64 62 64 64 60 64 64) (Lanes8.mk 58 66 65 64 66 64 63 63) (Lanes8.mk 66 64 63 65 58 62 65 64) (Lanes8.mk 64 68 64 64 68 64 62 64) (Lanes8.mk 62 64 65 65 58 66 65 64))
    (Phase12.casesOn dp (Lanes8.mk 64 76 64 60 36 64 70 64) (Lanes8.mk 78 52 61 67 82 70 57 62) (Lanes8.mk 46 70 71 62 50 52 67 67) (Lanes8.mk 92 64 58 64 64 76 64 60) (Lanes8.mk 46 58 71 66 78 52 61 67) (Lanes8.mk 78 76 61 61 46 70 71 62) (Lanes8.mk 64 52 64 68 92 64 58 64) (Lanes8.mk 50 76 67 61 46 58 71 66) (Lanes8.mk 82 58 57 66 78 76 61 61) (Lanes8.mk 36 64 70 64 64 52 64 68) (Lanes8.mk 82 70 57 62 50 76 67 61) (Lanes8.mk 50 52 67 67 82 58 57 66)))
  (Rad5.casesOn rb
    (Phase12.casesOn dp (Lanes8.mk 58 62 65 64 62 64 65 63) (Lanes8.mk 68 64 62 64 64 60 64 64) (Lanes8.mk 58 66 65 64 66 64 63 63) (Lanes8.mk 66 64 63 65 58 62 65 64) (Lanes8.mk 64 68 64 64 68 64 62 64) (Lanes8.mk 62 64 65 65 58 66 65 64) (Lanes8.mk 70 66 63 64 66 64 63 65) (Lanes8.mk 60 64 66 64 64 68 64 64) (Lanes8.mk 70 62 63 64 62 64 65 65) (Lanes8.mk 62 64 65 63 70 66 63 64) (Lanes8.mk 64 60 64 64 60 64 66 64) (Lanes8.mk 66 64 63 63 70 62 63 64))
    (Phase12.casesOn dp (Lanes8.mk 68 70 62 63 76 62 62 65) (Lanes8.mk 52 62 66 65 60 70 66 63) (Lanes8.mk 72 64 60 64 64 60 64 66) (Lanes8.mk 52 66 66 63 68 70 62 63) (Lanes8.mk 68 58 62 65 52 62 66 65) (Lanes8.mk 64 68 64 62 72 64 60 64) (Lanes8.mk 60 58 66 65 52 66 66 63) (Lanes8.mk 76 66 62 63 68 58 62 65) (Lanes8.mk 56 64 68 64 64 68 64 62) (Lanes8.mk 76 62 62 65 60 58 66 65) (Lanes8.mk 60 70 66 63 76 66 62 63) (Lanes8.mk 64 60 64 66 56 64 68 64))
    (Phase12.casesOn dp (Lanes8.mk 72 64 64 64 64 64 64 64) (Lanes8.mk 64 64 66 64 68 64 64 64) (Lanes8.mk 68 64 64 64 64 64 66 64) (Lanes8.mk 64 64 64 64 72 64 64 64) (Lanes8.mk 60 64 64 64 64 64 66 64) (Lanes8.mk 64 64 62 64 68 64 64 64) (Lanes8.mk 56 64 64 64 64 64 64 64) (Lanes8.mk 64 64 62 64 60 64 64 64) (Lanes8.mk 60 64 64 64 64 64 62 64) (Lanes8.mk 64 64 64 64 56 64 64 64) (Lanes8.mk 68 64 64 64 64 64 62 64) (Lanes8.mk 64 64 66 64 60 64 64 64))
    (Phase12.casesOn dp (Lanes8.mk 64 76 64 60 92 64 58 64) (Lanes8.mk 50 52 67 67 46 70 71 62) (Lanes8.mk 82 70 57 62 78 52 61 67) (Lanes8.mk 36 64 70 64 64 76 64 60) (Lanes8.mk 82 58 57 66 50 52 67 67) (Lanes8.mk 50 76 67 61 82 70 57 62) (Lanes8.mk 64 52 64 68 36 64 70 64) (Lanes8.mk 78 76 61 61 82 58 57 66) (Lanes8.mk 46 58 71 66 50 76 67 61) (Lanes8.mk 92 64 58 64 64 52 64 68) (Lanes8.mk 46 70 71 62 78 76 61 61) (Lanes8.mk 78 52 61 67 46 58 71 66))
    (Phase12.casesOn dp (Lanes8.mk 70 66 63 64 62 64 65 63) (Lanes8.mk 62 64 65 65 70 62 63 64) (Lanes8.mk 64 68 64 64 60 64 66 64) (Lanes8.mk 66 64 63 65 70 66 63 64) (Lanes8.mk 58 66 65 64 62 64 65 65) (Lanes8.mk 68 64 62 64 64 68 64 64) (Lanes8.mk 58 62 65 64 66 64 63 65) (Lanes8.mk 66 64 63 63 58 66 65 64) (Lanes8.mk 64 60 64 64 68 64 62 64) (Lanes8.mk 62 64 65 63 58 62 65 64) (Lanes8.mk 70 62 63 64 66 64 63 63) (Lanes8.mk 60 64 66 64 64 60 64 64)))
  (Rad5.casesOn rb
    (Phase12.casesOn dp (Lanes8.mk 60 58 66 65 76 62 62 65) (Lanes8.mk 64 68 64 62 56 64 68 64) (Lanes8.mk 68 58 62 65 76 66 62 63) (Lanes8.mk 52 66 66 63 60 58 66 65) (Lanes8.mk 72 64 60 64 64 68 64 62) (Lanes8.mk 52 62 66 65 68 58 62 65) (Lanes8.mk 68 70 62 63 52 66 66 63) (Lanes8.mk 64 60 64 66 72 64 60 64) (Lanes8.mk 60 70 66 63 52 62 66 65) (Lanes8.mk 76 62 62 65 68 70 62 63) (Lanes8.mk 56 64 68 64 64 60 64 66) (Lanes8.mk 76 66 62 63 60 70 66 63))
    (Phase12.casesOn dp (Lanes8.mk 70 66 63 64 62 64 65 63) (Lanes8.mk 62 64 65 65 70 62 63 64) (Lanes8.mk 64 68 64 64 60 64 66 64) (Lanes8.mk 66 64 63 65 70 66 63 64) (Lanes8.mk 58 66 65 64 62 64 65 65) (Lanes8.mk 68 64 62 64 64 68 64 64) (Lanes8.mk 58 62 65 64 66 64 63 65) (Lanes8.mk 66 64 63 63 58 66 65 64) (Lanes8.mk 64 60 64 64 68 64 62 64) (Lanes8.mk 62 64 65 63 58 62 65 64) (Lanes8.mk 70 62 63 64 66 64 63 63) (Lanes8.mk 60 64 66 64 64 60 64 64))
    (Phase12.casesOn dp (Lanes8.mk 64 76 64 60 36 64 70 64) (Lanes8.mk 78 52 61 67 82 70 57 62) (Lanes8.mk 46 70 71 62 50 52 67 67) (Lanes8.mk 92 64 58 64 64 76 64 60) (Lanes8.mk 46 58 71 66 78 52 61 67) (Lanes8.mk 78 76 61 61 46 70 71 62) (Lanes8.mk 64 52 64 68 92 64 58 64) (Lanes8.mk 50 76 67 61 46 58 71 66) (Lanes8.mk 82 58 57 66 78 76 61 61) (Lanes8.mk 36 64 70 64 64 52 64 68) (Lanes8.mk 82 70 57 62 50 76 67 61) (Lanes8.mk 50 52 67 67 82 58 57 66))
    (Phase12.casesOn dp (Lanes8.mk 72 64 64 64 64 64 64 64) (Lanes8.mk 64 64 66 64 68 64 64 64) (Lanes8.mk 68 64 64 64 64 64 66 64) (Lanes8.mk 64 64 64 64 72 64 64 64) (Lanes8.mk 60 64 64 64 64 64 66 64) (Lanes8.mk 64 64 62 64 68 64 64 64) (Lanes8.mk 56 64 64 64 64 64 64 64) (Lanes8.mk 64 64 62 64 60 64 64 64) (Lanes8.mk 60 64 64 64 64 64 62 64) (Lanes8.mk 64 64 64 64 56 64 64 64) (Lanes8.mk 68 64 64 64 64 64 62 64) (Lanes8.mk 64 64 66 64 60 64 64 64))
    (Phase12.casesOn dp (Lanes8.mk 36 88 72 56 16 48 78 68) (Lanes8.mk 112 48 50 68 92 88 56 56) (Lanes8.mk 8 64 80 64 64 32 64 72) (Lanes8.mk 112 80 50 60 36 88 72 56) (Lanes8.mk 36 40 72 72 112 48 50 68) (Lanes8.mk 64 96 64 56 8 64 80 64) (Lanes8.mk 92 40 56 72 112 80 50 60) (Lanes8.mk 16 80 78 60 36 40 72 72) (Lanes8.mk 120 64 48 64 64 96 64 56) (Lanes8.mk 16 48 78 68 92 40 56 72) (Lanes8.mk 92 88 56 56 16 80 78 60) (Lanes8.mk 64 32 64 72 120 64 48 64)))
  (Rad5.casesOn rb
    (Phase12.casesOn dp (Lanes8.mk 60 58 66 65 52 66 66 63) (Lanes8.mk 76 66 62 63 68 58 62 65) (Lanes8.mk 56 64 68 64 64 68 64 62) (Lanes8.mk 76 62 62 65 60 58 66 65) (Lanes8.mk 60 70 66 63 76 66 62 63) (Lanes8.mk 64 60 64 66 56 64 68 64) (Lanes8.mk 68 70 62 63 76 62 62 65) (Lanes8.mk 52 62 66 65 60 70 66 63) (Lanes8.mk 72 64 60 64 64 60 64 66) (Lanes8.mk 52 66 66 63 68 70 62 63) (Lanes8.mk 68 58 62 65 52 62 66 65) (Lanes8.mk 64 68 64 62 72 64 60 64))
    (Phase12.casesOn dp (Lanes8.mk 64 76 64 60 92 64 58 64) (Lanes8.mk 50 52 67 67 46 70 71 62) (Lanes8.mk 82 70 57 62 78 52 61 67) (Lanes8.mk 36 64 70 64 64 76 64 60) (Lanes8.mk 82 58 57 66 50 52 67 67) (Lanes8.mk 50 76 67 61 82 70 57 62) (Lanes8.mk 64 52 64 68 36 64 70 64) (Lanes8.mk 78 76 61 61 82 58 57 66) (Lanes8.mk 46 58 71 66 50 76 67 61) (Lanes8.mk 92 64 58 64 64 52 64 68) (Lanes8.mk 46 70 71 62 78 76 61 61) (Lanes8.mk 78 52 61 67 46 58 71 66))
    (Phase12.casesOn dp (Lanes8.mk 70 66 63 64 66 64 63 65) (Lanes8.mk 60 64 66 64 64 68 64 64) (Lanes8.mk 70 62 63 64 62 64 65 65) (Lanes8.mk 62 64 65 63 70 66 63 64) (Lanes8.mk 64 60 64 64 60 64 66 64) (Lanes8.mk 66 64 63 63 70 62 63 64) (Lanes8.mk 58 62 65 64 62 64 65 63) (Lanes8.mk 68 64 62 64 64 60 64 64) (Lanes8.mk 58 66 65 64 66 64 63 63) (Lanes8.mk 66 64 63 65 58 62 65 64) (Lanes8.mk 64 68 64 64 68 64 62 64) (Lanes8.mk 62 64 65 65 58 66 65 64))
    (Phase12.casesOn dp (Lanes8.mk 36 88 72 56 112 80 50 60) (Lanes8.mk 64 32 64 72 8 64 80 64) (Lanes8.mk 92 88 56 56 112 48 50 68) (Lanes8.mk 16 48 78 68 36 88 72 56) (Lanes8.mk 120 64 48 64 64 32 64 72) (Lanes8.mk 16 80 78 60 92 88 56 56) (Lanes8.mk 92 40 56 72 16 48 78 68) (Lanes8.mk 64 96 64 56 120 64 48 64) (Lanes8.mk 36 40 72 72 16 80 78 60) (Lanes8.mk 112 80 50 60 92 40 56 72) (Lanes8.mk 8 64 80 64 64 96 64 56) (Lanes8.mk 112 48 50 68 36 40 72 72))
    (Phase12.casesOn dp (Lanes8.mk 72 64 64 64 64 64 64 64) (Lanes8.mk 64 64 66 64 68 64 64 64) (Lanes8.mk 68 64 64 64 64 64 66 64) (Lanes8.mk 64 64 64 64 72 64 64 64) (Lanes8.mk 60 64 64 64 64 64 66 64) (Lanes8.mk 64 64 62 64 68 64 64 64) (Lanes8.mk 56 64 64 64 64 64 64 64) (Lanes8.mk 64 64 62 64 60 64 64 64) (Lanes8.mk 60 64 64 64 64 64 62 64) (Lanes8.mk 64 64 64 64 56 64 64 64) (Lanes8.mk 68 64 64 64 64 64 62 64) (Lanes8.mk 64 64 66 64 60 64 64 64)))
def fourSymH1Mc : Mat6 MuCplx := ⟨
  ⟨⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩,
  ⟨⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩⟩,
  ⟨⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩⟩,
  ⟨⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩,
  ⟨⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩⟩,
  ⟨⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩⟩⟩
def fourIsoKMc : Mat6 MuCplx := ⟨
  ⟨⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩,
  ⟨⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩,
  ⟨⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩,
  ⟨⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩,
  ⟨⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩,
  ⟨⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩⟩
def fourDft6Mc : Mat6 MuCplx := ⟨
  ⟨⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩,
  ⟨⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩⟩,
  ⟨⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩⟩,
  ⟨⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩,
  ⟨⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩⟩,
  ⟨⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩⟩⟩
def fourDftIsoKMc : Mat6 MuCplx := ⟨
  ⟨⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩,
  ⟨⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩,
  ⟨⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩,
  ⟨⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩,
  ⟨⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩,
  ⟨⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩⟩
def codes48 : List Code5 := [
  ⟨⟨.r3, .p0⟩, ⟨.r1, .p3⟩, ⟨.r3, .p5⟩, ⟨.r0, .p1⟩, ⟨.r1, .p0⟩⟩,
  ⟨⟨.r3, .p0⟩, ⟨.r1, .p3⟩, ⟨.r3, .p11⟩, ⟨.r0, .p7⟩, ⟨.r1, .p6⟩⟩,
  ⟨⟨.r4, .p0⟩, ⟨.r2, .p9⟩, ⟨.r4, .p7⟩, ⟨.r0, .p11⟩, ⟨.r2, .p0⟩⟩,
  ⟨⟨.r4, .p0⟩, ⟨.r2, .p9⟩, ⟨.r4, .p1⟩, ⟨.r0, .p5⟩, ⟨.r2, .p6⟩⟩,
  ⟨⟨.r0, .p8⟩, ⟨.r0, .p8⟩, ⟨.r0, .p9⟩, ⟨.r0, .p5⟩, ⟨.r0, .p5⟩⟩,
  ⟨⟨.r0, .p8⟩, ⟨.r0, .p8⟩, ⟨.r0, .p3⟩, ⟨.r0, .p11⟩, ⟨.r0, .p11⟩⟩,
  ⟨⟨.r0, .p8⟩, ⟨.r0, .p0⟩, ⟨.r0, .p9⟩, ⟨.r0, .p5⟩, ⟨.r0, .p9⟩⟩,
  ⟨⟨.r0, .p8⟩, ⟨.r0, .p0⟩, ⟨.r0, .p3⟩, ⟨.r0, .p11⟩, ⟨.r0, .p3⟩⟩,
  ⟨⟨.r0, .p4⟩, ⟨.r0, .p4⟩, ⟨.r0, .p9⟩, ⟨.r0, .p1⟩, ⟨.r0, .p1⟩⟩,
  ⟨⟨.r0, .p4⟩, ⟨.r0, .p4⟩, ⟨.r0, .p3⟩, ⟨.r0, .p7⟩, ⟨.r0, .p7⟩⟩,
  ⟨⟨.r0, .p4⟩, ⟨.r0, .p0⟩, ⟨.r0, .p9⟩, ⟨.r0, .p1⟩, ⟨.r0, .p9⟩⟩,
  ⟨⟨.r0, .p4⟩, ⟨.r0, .p0⟩, ⟨.r0, .p3⟩, ⟨.r0, .p7⟩, ⟨.r0, .p3⟩⟩,
  ⟨⟨.r2, .p5⟩, ⟨.r1, .p7⟩, ⟨.r0, .p9⟩, ⟨.r1, .p4⟩, ⟨.r2, .p2⟩⟩,
  ⟨⟨.r2, .p5⟩, ⟨.r1, .p7⟩, ⟨.r0, .p3⟩, ⟨.r1, .p10⟩, ⟨.r2, .p8⟩⟩,
  ⟨⟨.r2, .p5⟩, ⟨.r4, .p4⟩, ⟨.r4, .p7⟩, ⟨.r2, .p8⟩, ⟨.r0, .p3⟩⟩,
  ⟨⟨.r2, .p5⟩, ⟨.r4, .p4⟩, ⟨.r4, .p1⟩, ⟨.r2, .p2⟩, ⟨.r0, .p9⟩⟩,
  ⟨⟨.r1, .p7⟩, ⟨.r2, .p5⟩, ⟨.r0, .p9⟩, ⟨.r2, .p2⟩, ⟨.r1, .p4⟩⟩,
  ⟨⟨.r1, .p7⟩, ⟨.r2, .p5⟩, ⟨.r0, .p3⟩, ⟨.r2, .p8⟩, ⟨.r1, .p10⟩⟩,
  ⟨⟨.r1, .p7⟩, ⟨.r3, .p8⟩, ⟨.r3, .p5⟩, ⟨.r1, .p4⟩, ⟨.r0, .p9⟩⟩,
  ⟨⟨.r1, .p7⟩, ⟨.r3, .p8⟩, ⟨.r3, .p11⟩, ⟨.r1, .p10⟩, ⟨.r0, .p3⟩⟩,
  ⟨⟨.r4, .p8⟩, ⟨.r2, .p1⟩, ⟨.r4, .p7⟩, ⟨.r0, .p7⟩, ⟨.r2, .p4⟩⟩,
  ⟨⟨.r4, .p8⟩, ⟨.r2, .p1⟩, ⟨.r4, .p1⟩, ⟨.r0, .p1⟩, ⟨.r2, .p10⟩⟩,
  ⟨⟨.r3, .p4⟩, ⟨.r1, .p11⟩, ⟨.r3, .p5⟩, ⟨.r0, .p5⟩, ⟨.r1, .p8⟩⟩,
  ⟨⟨.r3, .p4⟩, ⟨.r1, .p11⟩, ⟨.r3, .p11⟩, ⟨.r0, .p11⟩, ⟨.r1, .p2⟩⟩,
  ⟨⟨.r2, .p1⟩, ⟨.r4, .p8⟩, ⟨.r4, .p7⟩, ⟨.r2, .p4⟩, ⟨.r0, .p7⟩⟩,
  ⟨⟨.r2, .p1⟩, ⟨.r4, .p8⟩, ⟨.r4, .p1⟩, ⟨.r2, .p10⟩, ⟨.r0, .p1⟩⟩,
  ⟨⟨.r2, .p1⟩, ⟨.r1, .p11⟩, ⟨.r0, .p9⟩, ⟨.r1, .p0⟩, ⟨.r2, .p6⟩⟩,
  ⟨⟨.r2, .p1⟩, ⟨.r1, .p11⟩, ⟨.r0, .p3⟩, ⟨.r1, .p6⟩, ⟨.r2, .p0⟩⟩,
  ⟨⟨.r1, .p11⟩, ⟨.r3, .p4⟩, ⟨.r3, .p5⟩, ⟨.r1, .p8⟩, ⟨.r0, .p5⟩⟩,
  ⟨⟨.r1, .p11⟩, ⟨.r3, .p4⟩, ⟨.r3, .p11⟩, ⟨.r1, .p2⟩, ⟨.r0, .p11⟩⟩,
  ⟨⟨.r1, .p11⟩, ⟨.r2, .p1⟩, ⟨.r0, .p9⟩, ⟨.r2, .p6⟩, ⟨.r1, .p0⟩⟩,
  ⟨⟨.r1, .p11⟩, ⟨.r2, .p1⟩, ⟨.r0, .p3⟩, ⟨.r2, .p0⟩, ⟨.r1, .p6⟩⟩,
  ⟨⟨.r1, .p3⟩, ⟨.r3, .p0⟩, ⟨.r3, .p5⟩, ⟨.r1, .p0⟩, ⟨.r0, .p1⟩⟩,
  ⟨⟨.r1, .p3⟩, ⟨.r3, .p0⟩, ⟨.r3, .p11⟩, ⟨.r1, .p6⟩, ⟨.r0, .p7⟩⟩,
  ⟨⟨.r1, .p3⟩, ⟨.r2, .p9⟩, ⟨.r0, .p9⟩, ⟨.r2, .p10⟩, ⟨.r1, .p8⟩⟩,
  ⟨⟨.r1, .p3⟩, ⟨.r2, .p9⟩, ⟨.r0, .p3⟩, ⟨.r2, .p4⟩, ⟨.r1, .p2⟩⟩,
  ⟨⟨.r2, .p9⟩, ⟨.r4, .p0⟩, ⟨.r4, .p7⟩, ⟨.r2, .p0⟩, ⟨.r0, .p11⟩⟩,
  ⟨⟨.r2, .p9⟩, ⟨.r4, .p0⟩, ⟨.r4, .p1⟩, ⟨.r2, .p6⟩, ⟨.r0, .p5⟩⟩,
  ⟨⟨.r2, .p9⟩, ⟨.r1, .p3⟩, ⟨.r0, .p9⟩, ⟨.r1, .p8⟩, ⟨.r2, .p10⟩⟩,
  ⟨⟨.r2, .p9⟩, ⟨.r1, .p3⟩, ⟨.r0, .p3⟩, ⟨.r1, .p2⟩, ⟨.r2, .p4⟩⟩,
  ⟨⟨.r3, .p8⟩, ⟨.r1, .p7⟩, ⟨.r3, .p5⟩, ⟨.r0, .p9⟩, ⟨.r1, .p4⟩⟩,
  ⟨⟨.r3, .p8⟩, ⟨.r1, .p7⟩, ⟨.r3, .p11⟩, ⟨.r0, .p3⟩, ⟨.r1, .p10⟩⟩,
  ⟨⟨.r4, .p4⟩, ⟨.r2, .p5⟩, ⟨.r4, .p7⟩, ⟨.r0, .p3⟩, ⟨.r2, .p8⟩⟩,
  ⟨⟨.r4, .p4⟩, ⟨.r2, .p5⟩, ⟨.r4, .p1⟩, ⟨.r0, .p9⟩, ⟨.r2, .p2⟩⟩,
  ⟨⟨.r0, .p0⟩, ⟨.r0, .p8⟩, ⟨.r0, .p9⟩, ⟨.r0, .p9⟩, ⟨.r0, .p5⟩⟩,
  ⟨⟨.r0, .p0⟩, ⟨.r0, .p8⟩, ⟨.r0, .p3⟩, ⟨.r0, .p3⟩, ⟨.r0, .p11⟩⟩,
  ⟨⟨.r0, .p0⟩, ⟨.r0, .p4⟩, ⟨.r0, .p9⟩, ⟨.r0, .p9⟩, ⟨.r0, .p1⟩⟩,
  ⟨⟨.r0, .p0⟩, ⟨.r0, .p4⟩, ⟨.r0, .p3⟩, ⟨.r0, .p3⟩, ⟨.r0, .p7⟩⟩
]

def codeToVec (c : Code5) : Vec6 MuCplx :=
  ⟨symToMc ⟨.r0, .p0⟩, symToMc c.c1, symToMc c.c2, symToMc c.c3, symToMc c.c4, symToMc c.c5⟩

/-! ## 5. Reflective Finite-Domain Quantifiers, Zero-Shift Unpacking, & 48-Root Obstruction -/

def allRad5 (p : Rad5 → Nat) : Nat :=
  andN (p .r0) (andN (p .r1) (andN (p .r2) (andN (p .r3) (p .r4))))

theorem allRad5_elim {p : Rad5 → Nat} (h : allRad5 p = 0) : (r : Rad5) → p r = 0 :=
  let ⟨e0, r1⟩ := andN_sound h; let ⟨e1, r2⟩ := andN_sound r1
  let ⟨e2, r3⟩ := andN_sound r2; let ⟨e3, e4⟩ := andN_sound r3
  fun r => match r with | .r0 => e0 | .r1 => e1 | .r2 => e2 | .r3 => e3 | .r4 => e4

def allPhase12 (p : Phase12 → Nat) : Nat :=
  andN (p .p0) (andN (p .p1) (andN (p .p2) (andN (p .p3) (andN (p .p4) (andN (p .p5)
    (andN (p .p6) (andN (p .p7) (andN (p .p8) (andN (p .p9) (andN (p .p10) (p .p11)))))))))))

theorem allPhase12_elim {p : Phase12 → Nat} (h : allPhase12 p = 0) : (x : Phase12) → p x = 0 :=
  let ⟨e0, r⟩ := andN_sound h; let ⟨e1, r⟩ := andN_sound r; let ⟨e2, r⟩ := andN_sound r
  let ⟨e3, r⟩ := andN_sound r; let ⟨e4, r⟩ := andN_sound r; let ⟨e5, r⟩ := andN_sound r
  let ⟨e6, r⟩ := andN_sound r; let ⟨e7, r⟩ := andN_sound r; let ⟨e8, r⟩ := andN_sound r
  let ⟨e9, r⟩ := andN_sound r; let ⟨e10, e11⟩ := andN_sound r
  fun x => match x with
    | .p0 => e0 | .p1 => e1 | .p2 => e2 | .p3 => e3 | .p4 => e4 | .p5 => e5
    | .p6 => e6 | .p7 => e7 | .p8 => e8 | .p9 => e9 | .p10 => e10 | .p11 => e11

def allRP60 (f : Rad5 → Phase12 → Nat) : Nat := allRad5 (fun r => allPhase12 (f r))

theorem allRP60_elim {f : Rad5 → Phase12 → Nat} (h : allRP60 f = 0) (r : Rad5) (p : Phase12) :
    f r p = 0 := allPhase12_elim (allRad5_elim h r) p

def allPP144 (f : Phase12 → Phase12 → Nat) : Nat := allPhase12 (fun pa => allPhase12 (f pa))

theorem allPP144_elim {f : Phase12 → Phase12 → Nat} (h : allPP144 f = 0) (pa pb : Phase12) :
    f pa pb = 0 := allPhase12_elim (allPhase12_elim h pa) pb

def allRP300 (f : Rad5 → Rad5 → Phase12 → Nat) : Nat := allRad5 (fun ra => allRP60 (f ra))

theorem allRP300_elim {f : Rad5 → Rad5 → Phase12 → Nat} (h : allRP300 f = 0)
    (ra rb : Rad5) (dp : Phase12) : f ra rb dp = 0 :=
  allRP60_elim (allRad5_elim h ra) rb dp

theorem tagRad_sym (r : Rad5) (p : Phase12) : tagRad64 (symTag64 r p) = radTag64 r :=
  u64_eq_of_toNat (natEq0_sound (allRP60_elim (f := fun r p => natEq0 (tagRad64 (symTag64 r p)).toNat (radTag64 r).toNat) rfl r p))

theorem tagPhase_sym (r : Rad5) (p : Phase12) : tagPhase64 (symTag64 r p) = phaseTag64 p :=
  u64_eq_of_toNat (natEq0_sound (allRP60_elim (f := fun r p => natEq0 (tagPhase64 (symTag64 r p)).toNat (phaseTag64 p).toNat) rfl r p))

theorem phaseDiff12_64_eq (pa pb : Phase12) :
    phaseDiff12_64 (phaseTag64 pa) (phaseTag64 pb) = phaseTag64 (phaseDiff12 pa pb) :=
  u64_eq_of_toNat (natEq0_sound (allPP144_elim (f := fun pa pb => natEq0 (phaseDiff12_64 (phaseTag64 pa) (phaseTag64 pb)).toNat (phaseTag64 (phaseDiff12 pa pb)).toNat) rfl pa pb))

def lanesRePack (L : Lanes8) : Nat := packBias4 L.r0 L.r1 L.r2 L.r3
def lanesImPack (L : Lanes8) : Nat := packBias4 L.i0 L.i1 L.i2 L.i3

theorem radPhaseRe64_toNat (ra rb : Rad5) (dp : Phase12) :
    (radPhaseRe64 (radTag64 ra) (radTag64 rb) (phaseTag64 dp)).toNat =
    lanesRePack (radPhaseLanes8 ra rb dp) :=
  natEq0_sound (allRP300_elim (f := fun ra rb dp => natEq0 (radPhaseRe64 (radTag64 ra) (radTag64 rb) (phaseTag64 dp)).toNat (lanesRePack (radPhaseLanes8 ra rb dp))) rfl ra rb dp)

theorem radPhaseIm64_toNat (ra rb : Rad5) (dp : Phase12) :
    (radPhaseIm64 (radTag64 ra) (radTag64 rb) (phaseTag64 dp)).toNat =
    lanesImPack (radPhaseLanes8 ra rb dp) :=
  natEq0_sound (allRP300_elim (f := fun ra rb dp => natEq0 (radPhaseIm64 (radTag64 ra) (radTag64 rb) (phaseTag64 dp)).toNat (lanesImPack (radPhaseLanes8 ra rb dp))) rfl ra rb dp)

def lanes8LeN (m : Nat) : Lanes8 → Nat
  | ⟨r0,r1,r2,r3,i0,i1,i2,i3⟩ =>
    andN (natLeN r0 m) (andN (natLeN r1 m) (andN (natLeN r2 m) (andN (natLeN r3 m)
      (andN (natLeN i0 m) (andN (natLeN i1 m) (andN (natLeN i2 m) (natLeN i3 m)))))))

theorem lanes8LeN_sound {m : Nat} : {L : Lanes8} → lanes8LeN m L = 0 →
    L.r0 ≤ m ∧ L.r1 ≤ m ∧ L.r2 ≤ m ∧ L.r3 ≤ m ∧
    L.i0 ≤ m ∧ L.i1 ≤ m ∧ L.i2 ≤ m ∧ L.i3 ≤ m
  | ⟨_,_,_,_,_,_,_,_⟩, h =>
    let ⟨e0, r⟩ := andN_sound h; let ⟨e1, r⟩ := andN_sound r
    let ⟨e2, r⟩ := andN_sound r; let ⟨e3, r⟩ := andN_sound r
    let ⟨e4, r⟩ := andN_sound r; let ⟨e5, r⟩ := andN_sound r
    let ⟨e6, e7⟩ := andN_sound r
    ⟨natLeN_sound e0, natLeN_sound e1, natLeN_sound e2, natLeN_sound e3,
     natLeN_sound e4, natLeN_sound e5, natLeN_sound e6, natLeN_sound e7⟩

theorem radPhase_lanes_le120 (ra rb : Rad5) (dp : Phase12) :
    let L := radPhaseLanes8 ra rb dp
    L.r0 ≤ 120 ∧ L.r1 ≤ 120 ∧ L.r2 ≤ 120 ∧ L.r3 ≤ 120 ∧
    L.i0 ≤ 120 ∧ L.i1 ≤ 120 ∧ L.i2 ≤ 120 ∧ L.i3 ≤ 120 :=
  lanes8LeN_sound (allRP300_elim (f := fun ra rb dp => lanes8LeN 120 (radPhaseLanes8 ra rb dp)) rfl ra rb dp)

theorem radPhaseRe_le (ra rb : Rad5) (dp : Phase12) :
    lanesRePack (radPhaseLanes8 ra rb dp) ≤ 0x0080008000800080 := by
  have hb := radPhase_lanes_le120 ra rb dp
  have c120 : 120 ≤ 128 := natLeN_sound rfl
  have hp : packBias4 128 128 128 128 = 0x0080008000800080 := natEq0_sound rfl
  rw [← hp]
  exact packBias4_mono (Nat.le_trans hb.1 c120) (Nat.le_trans hb.2.1 c120)
                       (Nat.le_trans hb.2.2.1 c120) (Nat.le_trans hb.2.2.2.1 c120)

theorem radPhaseIm_le (ra rb : Rad5) (dp : Phase12) :
    lanesImPack (radPhaseLanes8 ra rb dp) ≤ 0x0080008000800080 := by
  have hb := radPhase_lanes_le120 ra rb dp
  have c120 : 120 ≤ 128 := natLeN_sound rfl
  have hp : packBias4 128 128 128 128 = 0x0080008000800080 := natEq0_sound rfl
  rw [← hp]
  exact packBias4_mono (Nat.le_trans hb.2.2.2.2.1 c120) (Nat.le_trans hb.2.2.2.2.2.1 c120)
                       (Nat.le_trans hb.2.2.2.2.2.2.1 c120) (Nat.le_trans hb.2.2.2.2.2.2.2 c120)

def pairLanes8 : Sym60 → Sym60 → Lanes8
  | ⟨ra, pa⟩, ⟨rb, pb⟩ => radPhaseLanes8 ra rb (phaseDiff12 pa pb)

def addLanes8 : Lanes8 → Lanes8 → Lanes8
  | ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩, ⟨b0,b1,b2,b3,b4,b5,b6,b7⟩ =>
    ⟨a0+b0, a1+b1, a2+b2, a3+b3, a4+b4, a5+b5, a6+b6, a7+b7⟩

def pair0Lanes8 : Lanes8 := ⟨72, 64, 64, 64, 64, 64, 64, 64⟩

def innerLanes8 : Code5 → Code5 → Lanes8
  | ⟨u1,u2,u3,u4,u5⟩, ⟨w1,w2,w3,w4,w5⟩ =>
    addLanes8 (addLanes8 (addLanes8 (addLanes8 (addLanes8
      pair0Lanes8
      (pairLanes8 u1 w1)) (pairLanes8 u2 w2)) (pairLanes8 u3 w3)) (pairLanes8 u4 w4)) (pairLanes8 u5 w5)

theorem pairLanes8_le120 : (x y : Sym60) →
    let L := pairLanes8 x y
    L.r0 ≤ 120 ∧ L.r1 ≤ 120 ∧ L.r2 ≤ 120 ∧ L.r3 ≤ 120 ∧
    L.i0 ≤ 120 ∧ L.i1 ≤ 120 ∧ L.i2 ≤ 120 ∧ L.i3 ≤ 120
  | ⟨ra, pa⟩, ⟨rb, pb⟩ => radPhase_lanes_le120 ra rb (phaseDiff12 pa pb)

theorem sum5_le720 {x0 x1 x2 x3 x4 x5 : Nat}
    (h0 : x0 ≤ 120) (h1 : x1 ≤ 120) (h2 : x2 ≤ 120)
    (h3 : x3 ≤ 120) (h4 : x4 ≤ 120) (h5 : x5 ≤ 120) :
    (((((x0 + x1) + x2) + x3) + x4) + x5) ≤ 720 :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 h1) h2) h3) h4) h5

theorem innerLanes8_re_le720 : (u w : Code5) →
    let L := innerLanes8 u w
    L.r0 ≤ 720 ∧ L.r1 ≤ 720 ∧ L.r2 ≤ 720 ∧ L.r3 ≤ 720
  | ⟨u1,u2,u3,u4,u5⟩, ⟨w1,w2,w3,w4,w5⟩ =>
    let b1 := pairLanes8_le120 u1 w1; let b2 := pairLanes8_le120 u2 w2
    let b3 := pairLanes8_le120 u3 w3; let b4 := pairLanes8_le120 u4 w4
    let b5 := pairLanes8_le120 u5 w5
    let c72 : 72 ≤ 120 := natLeN_sound rfl
    let c64 : 64 ≤ 120 := natLeN_sound rfl
    ⟨sum5_le720 c72 b1.1 b2.1 b3.1 b4.1 b5.1,
     sum5_le720 c64 b1.2.1 b2.2.1 b3.2.1 b4.2.1 b5.2.1,
     sum5_le720 c64 b1.2.2.1 b2.2.2.1 b3.2.2.1 b4.2.2.1 b5.2.2.1,
     sum5_le720 c64 b1.2.2.2.1 b2.2.2.2.1 b3.2.2.2.1 b4.2.2.2.1 b5.2.2.2.1⟩

theorem innerLanes8_im_le720 : (u w : Code5) →
    let L := innerLanes8 u w
    L.i0 ≤ 720 ∧ L.i1 ≤ 720 ∧ L.i2 ≤ 720 ∧ L.i3 ≤ 720
  | ⟨u1,u2,u3,u4,u5⟩, ⟨w1,w2,w3,w4,w5⟩ =>
    let b1 := pairLanes8_le120 u1 w1; let b2 := pairLanes8_le120 u2 w2
    let b3 := pairLanes8_le120 u3 w3; let b4 := pairLanes8_le120 u4 w4
    let b5 := pairLanes8_le120 u5 w5
    let c64 : 64 ≤ 120 := natLeN_sound rfl
    ⟨sum5_le720 c64 b1.2.2.2.2.1 b2.2.2.2.2.1 b3.2.2.2.2.1 b4.2.2.2.2.1 b5.2.2.2.2.1,
     sum5_le720 c64 b1.2.2.2.2.2.1 b2.2.2.2.2.2.1 b3.2.2.2.2.2.1 b4.2.2.2.2.2.1 b5.2.2.2.2.2.1,
     sum5_le720 c64 b1.2.2.2.2.2.2.1 b2.2.2.2.2.2.2.1 b3.2.2.2.2.2.2.1 b4.2.2.2.2.2.2.1 b5.2.2.2.2.2.2.1,
     sum5_le720 c64 b1.2.2.2.2.2.2.2 b2.2.2.2.2.2.2.2 b3.2.2.2.2.2.2.2 b4.2.2.2.2.2.2.2 b5.2.2.2.2.2.2.2⟩

theorem innerLanes8_le720 (u w : Code5) :
    let L := innerLanes8 u w
    L.r0 ≤ 720 ∧ L.r1 ≤ 720 ∧ L.r2 ≤ 720 ∧ L.r3 ≤ 720 ∧
    L.i0 ≤ 720 ∧ L.i1 ≤ 720 ∧ L.i2 ≤ 720 ∧ L.i3 ≤ 720 :=
  let hr := innerLanes8_re_le720 u w
  let hi := innerLanes8_im_le720 u w
  ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2⟩

theorem kroneckerPairRe64_toNat : (x y : Sym60) →
    (kroneckerPairRe64 (symTag64 x.rad x.ph) (symTag64 y.rad y.ph)).toNat = lanesRePack (pairLanes8 x y)
  | ⟨ra, pa⟩, ⟨rb, pb⟩ => by
    unfold kroneckerPairRe64 pairLanes8; dsimp only
    rw [tagRad_sym, tagRad_sym, tagPhase_sym, tagPhase_sym, phaseDiff12_64_eq, radPhaseRe64_toNat]

theorem kroneckerPairIm64_toNat : (x y : Sym60) →
    (kroneckerPairIm64 (symTag64 x.rad x.ph) (symTag64 y.rad y.ph)).toNat = lanesImPack (pairLanes8 x y)
  | ⟨ra, pa⟩, ⟨rb, pb⟩ => by
    unfold kroneckerPairIm64 pairLanes8; dsimp only
    rw [tagRad_sym, tagRad_sym, tagPhase_sym, tagPhase_sym, phaseDiff12_64_eq, radPhaseIm64_toNat]

theorem lanesRePack_add : (a b : Lanes8) →
    lanesRePack a + lanesRePack b = lanesRePack (addLanes8 a b)
  | ⟨_,_,_,_,_,_,_,_⟩, ⟨_,_,_,_,_,_,_,_⟩ => packBias4_add _ _ _ _ _ _ _ _

theorem lanesImPack_add : (a b : Lanes8) →
    lanesImPack a + lanesImPack b = lanesImPack (addLanes8 a b)
  | ⟨_,_,_,_,_,_,_,_⟩, ⟨_,_,_,_,_,_,_,_⟩ => packBias4_add _ _ _ _ _ _ _ _

theorem grasslInnerRe64_toNat : (u w : Code5) →
    (grasslInnerRe64 (symTag64 u.c1.rad u.c1.ph) (symTag64 u.c2.rad u.c2.ph) (symTag64 u.c3.rad u.c3.ph) (symTag64 u.c4.rad u.c4.ph) (symTag64 u.c5.rad u.c5.ph)
                     (symTag64 w.c1.rad w.c1.ph) (symTag64 w.c2.rad w.c2.ph) (symTag64 w.c3.rad w.c3.ph) (symTag64 w.c4.rad w.c4.ph) (symTag64 w.c5.rad w.c5.ph)).toNat =
    lanesRePack (innerLanes8 u w)
  | ⟨u1,u2,u3,u4,u5⟩, ⟨w1,w2,w3,w4,w5⟩ => by
    have p1 := kroneckerPairRe64_toNat u1 w1; have p2 := kroneckerPairRe64_toNat u2 w2
    have p3 := kroneckerPairRe64_toNat u3 w3; have p4 := kroneckerPairRe64_toNat u4 w4
    have p5 := kroneckerPairRe64_toNat u5 w5
    have b0 : (0x0040004000400048 : UInt64).toNat ≤ 0x0080008000800080 := natLeN_sound rfl
    have b1 : (kroneckerPairRe64 (symTag64 u1.rad u1.ph) (symTag64 w1.rad w1.ph)).toNat ≤ 0x0080008000800080 := p1 ▸ radPhaseRe_le _ _ _
    have b2 : (kroneckerPairRe64 (symTag64 u2.rad u2.ph) (symTag64 w2.rad w2.ph)).toNat ≤ 0x0080008000800080 := p2 ▸ radPhaseRe_le _ _ _
    have b3 : (kroneckerPairRe64 (symTag64 u3.rad u3.ph) (symTag64 w3.rad w3.ph)).toNat ≤ 0x0080008000800080 := p3 ▸ radPhaseRe_le _ _ _
    have b4 : (kroneckerPairRe64 (symTag64 u4.rad u4.ph) (symTag64 w4.rad w4.ph)).toNat ≤ 0x0080008000800080 := p4 ▸ radPhaseRe_le _ _ _
    have b5 : (kroneckerPairRe64 (symTag64 u5.rad u5.ph) (symTag64 w5.rad w5.ph)).toNat ≤ 0x0080008000800080 := p5 ▸ radPhaseRe_le _ _ _
    have s1 := u64_add_bound b0 b1 (natLtN_sound rfl); have s2 := u64_add_bound s1.2 b2 (natLtN_sound rfl)
    have s3 := u64_add_bound s2.2 b3 (natLtN_sound rfl); have s4 := u64_add_bound s3.2 b4 (natLtN_sound rfl)
    have s5 := u64_add_bound s4.2 b5 (natLtN_sound rfl)
    unfold grasslInnerRe64 innerLanes8; dsimp only
    rw [s5.1, s4.1, s3.1, s2.1, s1.1, p1, p2, p3, p4, p5]
    have h0 : (0x0040004000400048 : UInt64).toNat = lanesRePack pair0Lanes8 := natEq0_sound rfl
    rw [h0, lanesRePack_add, lanesRePack_add, lanesRePack_add, lanesRePack_add, lanesRePack_add]

theorem grasslInnerIm64_toNat : (u w : Code5) →
    (grasslInnerIm64 (symTag64 u.c1.rad u.c1.ph) (symTag64 u.c2.rad u.c2.ph) (symTag64 u.c3.rad u.c3.ph) (symTag64 u.c4.rad u.c4.ph) (symTag64 u.c5.rad u.c5.ph)
                     (symTag64 w.c1.rad w.c1.ph) (symTag64 w.c2.rad w.c2.ph) (symTag64 w.c3.rad w.c3.ph) (symTag64 w.c4.rad w.c4.ph) (symTag64 w.c5.rad w.c5.ph)).toNat =
    lanesImPack (innerLanes8 u w)
  | ⟨u1,u2,u3,u4,u5⟩, ⟨w1,w2,w3,w4,w5⟩ => by
    have p1 := kroneckerPairIm64_toNat u1 w1; have p2 := kroneckerPairIm64_toNat u2 w2
    have p3 := kroneckerPairIm64_toNat u3 w3; have p4 := kroneckerPairIm64_toNat u4 w4
    have p5 := kroneckerPairIm64_toNat u5 w5
    have b0 : (0x0040004000400040 : UInt64).toNat ≤ 0x0080008000800080 := natLeN_sound rfl
    have b1 : (kroneckerPairIm64 (symTag64 u1.rad u1.ph) (symTag64 w1.rad w1.ph)).toNat ≤ 0x0080008000800080 := p1 ▸ radPhaseIm_le _ _ _
    have b2 : (kroneckerPairIm64 (symTag64 u2.rad u2.ph) (symTag64 w2.rad w2.ph)).toNat ≤ 0x0080008000800080 := p2 ▸ radPhaseIm_le _ _ _
    have b3 : (kroneckerPairIm64 (symTag64 u3.rad u3.ph) (symTag64 w3.rad w3.ph)).toNat ≤ 0x0080008000800080 := p3 ▸ radPhaseIm_le _ _ _
    have b4 : (kroneckerPairIm64 (symTag64 u4.rad u4.ph) (symTag64 w4.rad w4.ph)).toNat ≤ 0x0080008000800080 := p4 ▸ radPhaseIm_le _ _ _
    have b5 : (kroneckerPairIm64 (symTag64 u5.rad u5.ph) (symTag64 w5.rad w5.ph)).toNat ≤ 0x0080008000800080 := p5 ▸ radPhaseIm_le _ _ _
    have s1 := u64_add_bound b0 b1 (natLtN_sound rfl); have s2 := u64_add_bound s1.2 b2 (natLtN_sound rfl)
    have s3 := u64_add_bound s2.2 b3 (natLtN_sound rfl); have s4 := u64_add_bound s3.2 b4 (natLtN_sound rfl)
    have s5 := u64_add_bound s4.2 b5 (natLtN_sound rfl)
    unfold grasslInnerIm64 innerLanes8; dsimp only
    rw [s5.1, s4.1, s3.1, s2.1, s1.1, p1, p2, p3, p4, p5]
    have h0 : (0x0040004000400040 : UInt64).toNat = lanesImPack pair0Lanes8 := natEq0_sound rfl
    rw [h0, lanesImPack_add, lanesImPack_add, lanesImPack_add, lanesImPack_add, lanesImPack_add]

theorem divStepBase64_spec {base B w : UInt64} (q s : UInt64) {t rem : Nat}
    (hw : w.toNat = base.toNat + (B.toNat * t + rem))
    (hrem : rem < B.toNat)
    (hlo : q.toNat ≤ t)
    (hhi : t < q.toNat + (s.toNat + s.toNat))
    (ht720 : t ≤ 720)
    (hs512 : s.toNat ≤ 512)
    (hB : B.toNat ≤ 0x0001000000000000)
    (hbase : base.toNat ≤ 0x0400000000000000) :
    (divStepBase64 base B w q s).toNat ≤ t ∧
    t < (divStepBase64 base B w q s).toNat + s.toNat := by
  have hq720 : q.toNat ≤ 720 := Nat.le_trans hlo ht720
  have hqs_b := u64_add_bound hq720 hs512 (natLtN_sound rfl)
  have hbm_b := u64_mul_bound hB hqs_b.2 (natLtN_sound rfl)
  have hbs_b := u64_add_bound hbase hbm_b.2 (natLtN_sound rfl)
  have hlhs : (base + B * (q + s)).toNat = base.toNat + B.toNat * (q.toNat + s.toNat) := by
    rw [hbs_b.1, hbm_b.1, hqs_b.1]
  unfold divStepBase64; rw [u64_ite_le]
  cases UInt64.decLe (base + B * (q + s)) w with
  | isTrue hle =>
    have hle' : base.toNat + B.toNat * (q.toNat + s.toNat) ≤ base.toNat + (B.toNat * t + rem) := by
      have h1 : (base + B * (q + s)).toNat ≤ w.toNat := hle
      rw [hlhs, hw] at h1; exact h1
    cases Nat.lt_or_ge t (q.toNat + s.toNat) with
    | inr hge =>
      change (q + s).toNat ≤ t ∧ t < (q + s).toNat + s.toNat
      rw [hqs_b.1]
      exact ⟨hge, by rw [Nat.add_assoc]; exact hhi⟩
    | inl hlt =>
      have ht1 : t + 1 ≤ q.toNat + s.toNat := hlt
      have hm1 : B.toNat * (t + 1) ≤ B.toNat * (q.toNat + s.toNat) := Nat.mul_le_mul_left B.toNat ht1
      rw [natMulAdd B.toNat t 1, Nat.mul_one] at hm1
      have hgt : base.toNat + (B.toNat * t + rem) < base.toNat + B.toNat * (q.toNat + s.toNat) :=
        Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrem (B.toNat * t)) hm1) base.toNat
      exact False.elim (Nat.not_le_of_gt hgt hle')
  | isFalse hnot =>
    cases Nat.lt_or_ge t (q.toNat + s.toNat) with
    | inl hlt => exact ⟨hlo, hlt⟩
    | inr hge =>
      have hm1 : B.toNat * (q.toNat + s.toNat) ≤ B.toNat * t := Nat.mul_le_mul_left B.toNat hge
      have hle2 : (base + B * (q + s)).toNat ≤ w.toNat := by
        rw [hlhs, hw]
        exact Nat.add_le_add_left (Nat.le_trans hm1 (Nat.le_add_right (B.toNat * t) rem)) base.toNat
      exact False.elim (hnot hle2)

theorem divB10Base64_spec {base B w : UInt64} {t rem : Nat}
    (hw : w.toNat = base.toNat + (B.toNat * t + rem))
    (hrem : rem < B.toNat)
    (ht720 : t ≤ 720)
    (hB : B.toNat ≤ 0x0001000000000000)
    (hbase : base.toNat ≤ 0x0400000000000000) :
    (divB10Base64 base B w).toNat = t := by
  have ht1024 : t < (0 : UInt64).toNat + ((512 : UInt64).toNat + (512 : UInt64).toNat) :=
    Nat.lt_of_le_of_lt ht720 (natLtN_sound rfl)
  unfold divB10Base64
  have s1 := divStepBase64_spec 0 512 hw hrem (Nat.zero_le t) ht1024 ht720 (natLeN_sound rfl) hB hbase
  have s2 := divStepBase64_spec _ 256 hw hrem s1.1 s1.2 ht720 (natLeN_sound rfl) hB hbase
  have s3 := divStepBase64_spec _ 128 hw hrem s2.1 s2.2 ht720 (natLeN_sound rfl) hB hbase
  have s4 := divStepBase64_spec _ 64  hw hrem s3.1 s3.2 ht720 (natLeN_sound rfl) hB hbase
  have s5 := divStepBase64_spec _ 32  hw hrem s4.1 s4.2 ht720 (natLeN_sound rfl) hB hbase
  have s6 := divStepBase64_spec _ 16  hw hrem s5.1 s5.2 ht720 (natLeN_sound rfl) hB hbase
  have s7 := divStepBase64_spec _ 8   hw hrem s6.1 s6.2 ht720 (natLeN_sound rfl) hB hbase
  have s8 := divStepBase64_spec _ 4   hw hrem s7.1 s7.2 ht720 (natLeN_sound rfl) hB hbase
  have s9 := divStepBase64_spec _ 2   hw hrem s8.1 s8.2 ht720 (natLeN_sound rfl) hB hbase
  have s10 := divStepBase64_spec _ 1  hw hrem s9.1 s9.2 ht720 (natLeN_sound rfl) hB hbase
  exact Nat.le_antisymm s10.1 (Nat.le_of_lt_succ s10.2)

theorem packBias4_decomp {a0 a1 a2 : Nat} (a3 : Nat)
    (h0 : a0 ≤ 720) (h1 : a1 ≤ 720) (h2 : a2 ≤ 720) :
    let K1 : Nat := 0x0000000000010000
    let K2 : Nat := 0x0000000100000000
    let K3 : Nat := 0x0001000000000000
    (packBias4 a0 a1 a2 a3 = 0 + (K3 * a3 + (a0 + K1 * (a1 + K1 * a2))) ∧
     a0 + K1 * (a1 + K1 * a2) < K3) ∧
    (packBias4 a0 a1 a2 a3 = K3 * a3 + (K2 * a2 + (a0 + K1 * a1)) ∧
     a0 + K1 * a1 < K2) ∧
    (packBias4 a0 a1 a2 a3 = (K3 * a3 + K2 * a2) + (K1 * a1 + a0) ∧
     a0 < K1) ∧
    packBias4 a0 a1 a2 a3 = ((K3 * a3 + K2 * a2) + K1 * a1) + (1 * a0 + 0) := by
  dsimp only
  have mulAssoc : ∀ (x y z : Nat), x * (y * z) = (x * y) * z := fun x y z => by
    induction z with
    | zero => rfl
    | succ z ih =>
      change x * (y * z + y) = (x * y) * z + x * y
      rw [natMulAdd x (y * z) y, ih]
  have k2eq : KBase * KBase = 0x0000000100000000 := natEq0_sound rfl
  have k3eq : KBase * 0x0000000100000000 = 0x0001000000000000 := natEq0_sound rfl
  have e3 : packBias4 a0 a1 a2 a3 = 0 + (0x0001000000000000 * a3 + (a0 + KBase * (a1 + KBase * a2))) := by
    unfold packBias4
    rw [natMulAdd KBase a2 (KBase * a3), mulAssoc KBase KBase a3, k2eq,
        natMulAdd KBase a1 (KBase * a2 + 0x0000000100000000 * a3),
        natMulAdd KBase (KBase * a2) (0x0000000100000000 * a3),
        mulAssoc KBase 0x0000000100000000 a3, k3eq,
        ← Nat.add_assoc (KBase * a1) (KBase * (KBase * a2)) _,
        ← natMulAdd KBase a1 (KBase * a2),
        ← Nat.add_assoc a0 (KBase * (a1 + KBase * a2)) _,
        Nat.add_comm (a0 + KBase * (a1 + KBase * a2)) _, Nat.zero_add]
  have e2 : packBias4 a0 a1 a2 a3 = 0x0001000000000000 * a3 + (0x0000000100000000 * a2 + (a0 + KBase * a1)) := by
    rw [e3, Nat.zero_add, natMulAdd KBase a1 (KBase * a2), mulAssoc KBase KBase a2, k2eq,
        ← Nat.add_assoc a0 (KBase * a1) _, Nat.add_comm (a0 + KBase * a1) _]
  have e1 : packBias4 a0 a1 a2 a3 = (0x0001000000000000 * a3 + 0x0000000100000000 * a2) + (KBase * a1 + a0) := by
    rw [e2, ← Nat.add_assoc (0x0001000000000000 * a3) (0x0000000100000000 * a2) _, Nat.add_comm a0 (KBase * a1)]
  have e0 : packBias4 a0 a1 a2 a3 = ((0x0001000000000000 * a3 + 0x0000000100000000 * a2) + KBase * a1) + (1 * a0 + 0) := by
    rw [e1, ← Nat.add_assoc, Nat.one_mul, Nat.add_zero]
  have b2 : a0 + KBase * (a1 + KBase * a2) < 0x0001000000000000 :=
    Nat.lt_of_le_of_lt
      (Nat.add_le_add h0 (Nat.mul_le_mul_left KBase (Nat.add_le_add h1 (Nat.mul_le_mul_left KBase h2))))
      (natLtN_sound rfl)
  have b1 : a0 + KBase * a1 < 0x0000000100000000 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add h0 (Nat.mul_le_mul_left KBase h1)) (natLtN_sound rfl)
  have b0 : a0 < KBase := Nat.lt_of_le_of_lt h0 (natLtN_sound rfl)
  exact ⟨⟨e3, b2⟩, ⟨e2, b1⟩, ⟨e1, b0⟩, e0⟩

theorem unpack4_divB10_eq {w : UInt64} {a0 a1 a2 a3 : Nat}
    (hw : w.toNat = packBias4 a0 a1 a2 a3)
    (h0 : a0 ≤ 720) (h1 : a1 ≤ 720) (h2 : a2 ≤ 720) (h3 : a3 ≤ 720) :
    let r3 := divB10Base64 0 0x0001000000000000 w
    let b3 := 0x0001000000000000 * r3
    let r2 := divB10Base64 b3 0x0000000100000000 w
    let b2 := b3 + 0x0000000100000000 * r2
    let r1 := divB10Base64 b2 0x0000000000010000 w
    let b1 := b2 + 0x0000000000010000 * r1
    let r0 := divB10Base64 b1 1 w
    r0.toNat = a0 ∧ r1.toNat = a1 ∧ r2.toNat = a2 ∧ r3.toNat = a3 := by
  dsimp only
  have ⟨⟨e3, l3⟩, ⟨e2, l2⟩, ⟨e1, l1⟩, e0⟩ := packBias4_decomp a3 h0 h1 h2
  have cK0 : (0 : UInt64).toNat = 0 := rfl
  have cK3 : (0x0001000000000000 : UInt64).toNat = 0x0001000000000000 := natEq0_sound rfl
  have cK2 : (0x0000000100000000 : UInt64).toNat = 0x0000000100000000 := natEq0_sound rfl
  have cK1 : (0x0000000000010000 : UInt64).toNat = 0x0000000000010000 := natEq0_sound rfl
  have c1  : (1 : UInt64).toNat = 1 := rfl
  let r3 := divB10Base64 0 0x0001000000000000 w
  have hr3 : r3.toNat = a3 :=
    divB10Base64_spec (by rw [cK0, cK3, hw]; exact e3) (by rw [cK3]; exact l3) h3 (natLeN_sound rfl) (Nat.zero_le _)
  let b3 := 0x0001000000000000 * r3
  have hb3 := u64_mul_bound (natLeN_sound rfl : (0x0001000000000000 : UInt64).toNat ≤ 0x0001000000000000) (by rw [hr3]; exact h3) (natLtN_sound rfl)
  have hb3_eq : b3.toNat = 0x0001000000000000 * a3 := by rw [hb3.1, cK3, hr3]
  let r2 := divB10Base64 b3 0x0000000100000000 w
  have hr2 : r2.toNat = a2 :=
    divB10Base64_spec (by rw [hw, hb3_eq, cK2]; exact e2) (by rw [cK2]; exact l2) h2 (natLeN_sound rfl) (Nat.le_trans hb3.2 (natLeN_sound rfl))
  let b2 := b3 + 0x0000000100000000 * r2
  have hm2 := u64_mul_bound (natLeN_sound rfl : (0x0000000100000000 : UInt64).toNat ≤ 0x0000000100000000) (by rw [hr2]; exact h2) (natLtN_sound rfl)
  have hb2 := u64_add_bound hb3.2 hm2.2 (natLtN_sound rfl)
  have hb2_eq : b2.toNat = 0x0001000000000000 * a3 + 0x0000000100000000 * a2 := by
    rw [hb2.1, hb3_eq, hm2.1, cK2, hr2]
  let r1 := divB10Base64 b2 0x0000000000010000 w
  have hr1 : r1.toNat = a1 :=
    divB10Base64_spec (by rw [hw, hb2_eq, cK1]; exact e1) (by rw [cK1]; exact l1) h1 (natLeN_sound rfl) (Nat.le_trans hb2.2 (natLeN_sound rfl))
  let b1 := b2 + 0x0000000000010000 * r1
  have hm1 := u64_mul_bound (natLeN_sound rfl : (0x0000000000010000 : UInt64).toNat ≤ 0x0000000000010000) (by rw [hr1]; exact h1) (natLtN_sound rfl)
  have hb1 := u64_add_bound hb2.2 hm1.2 (natLtN_sound rfl)
  have hb1_eq : b1.toNat = (0x0001000000000000 * a3 + 0x0000000100000000 * a2) + 0x0000000000010000 * a1 := by
    rw [hb1.1, hb2_eq, hm1.1, cK1, hr1]
  let r0 := divB10Base64 b1 1 w
  have hr0 : r0.toNat = a0 :=
    divB10Base64_spec (by rw [hw, hb1_eq, c1]; exact e0) (natLtN_sound rfl : 0 < (1 : UInt64).toNat) h0
      (natLeN_sound rfl) (Nat.le_trans hb1.2 (natLeN_sound rfl))
  exact ⟨hr0, hr1, hr2, hr3⟩

def isOrthLanesN : Lanes8 → Nat
  | ⟨r0,r1,r2,r3,i0,i1,i2,i3⟩ =>
    andN (natEq0 r0 384) (andN (natEq0 r1 384) (andN (natEq0 r2 384) (andN (natEq0 r3 384)
      (andN (natEq0 i0 384) (andN (natEq0 i1 384) (andN (natEq0 i2 384) (natEq0 i3 384)))))))

def isMubLanesN : Lanes8 → Nat
  | ⟨r0,r1,r2,r3,i0,i1,i2,i3⟩ =>
    match natEq0 (589824 + (r0 * r3 + r1 * r2 + i0 * i3 + i1 * i2))
                 (384 * (r0 + r3 + r1 + r2 + i0 + i3 + i1 + i2)) with
    | 0 =>
      match natEq0 (3833856 + ((r0 * r1 + i0 * i1) + 12 * (r2 * r3 + i2 * i3)))
                   (384 * ((r0 + r1 + i0 + i1) + 12 * (r2 + r3 + i2 + i3))) with
      | 0 =>
        match natEq0 (4423680 + (2 * (r0 * r2 + i0 * i2) + (r1 * r1 + i1 * i1) + 12 * (r3 * r3 + i3 * i3)))
                     (384 * (2 * (r0 + r2 + i0 + i2) + 2 * (r1 + i1) + 24 * (r3 + i3))) with
        | 0 =>
          natEq0 (10911744 + ((r0 * r0 + i0 * i0) + 12 * (2 * (r1 * r3 + i1 * i3) + r2 * r2 + i2 * i2)))
                 (384 + 384 * (2 * (r0 + i0) + 24 * (r1 + r3 + i1 + i3 + r2 + i2)))
        | _ + 1 => 1
      | _ + 1 => 1
    | _ + 1 => 1

def isOrthCodeN (u w : Code5) : Nat := isOrthLanesN (innerLanes8 u w)
def isMubCodeN  (u w : Code5) : Nat := isMubLanesN (innerLanes8 u w)

theorem zeroBias_toNat : (0x0180018001800180 : UInt64).toNat = packBias4 384 384 384 384 := natEq0_sound rfl

theorem isOrthLanesN_eq : {L : Lanes8} → isOrthLanesN L = 0 →
    L.r0 = 384 ∧ L.r1 = 384 ∧ L.r2 = 384 ∧ L.r3 = 384 ∧
    L.i0 = 384 ∧ L.i1 = 384 ∧ L.i2 = 384 ∧ L.i3 = 384
  | ⟨_,_,_,_,_,_,_,_⟩, h =>
    let ⟨e0, r⟩ := andN_sound h; let ⟨e1, r⟩ := andN_sound r
    let ⟨e2, r⟩ := andN_sound r; let ⟨e3, r⟩ := andN_sound r
    let ⟨e4, r⟩ := andN_sound r; let ⟨e5, r⟩ := andN_sound r
    let ⟨e6, e7⟩ := andN_sound r
    ⟨natEq0_sound e0, natEq0_sound e1, natEq0_sound e2, natEq0_sound e3,
     natEq0_sound e4, natEq0_sound e5, natEq0_sound e6, natEq0_sound e7⟩

theorem grasslIsOrth64_of_lanes (u w : Code5)
    (h : isOrthCodeN u w = 0) :
    grasslIsOrth64 (symTag64 u.c1.rad u.c1.ph) (symTag64 u.c2.rad u.c2.ph) (symTag64 u.c3.rad u.c3.ph) (symTag64 u.c4.rad u.c4.ph) (symTag64 u.c5.rad u.c5.ph)
                   (symTag64 w.c1.rad w.c1.ph) (symTag64 w.c2.rad w.c2.ph) (symTag64 w.c3.rad w.c3.ph) (symTag64 w.c4.rad w.c4.ph) (symTag64 w.c5.rad w.c5.ph) = 1 := by
  have ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := isOrthLanesN_eq h
  have hre : (grasslInnerRe64 (symTag64 u.c1.rad u.c1.ph) (symTag64 u.c2.rad u.c2.ph) (symTag64 u.c3.rad u.c3.ph) (symTag64 u.c4.rad u.c4.ph) (symTag64 u.c5.rad u.c5.ph)
                              (symTag64 w.c1.rad w.c1.ph) (symTag64 w.c2.rad w.c2.ph) (symTag64 w.c3.rad w.c3.ph) (symTag64 w.c4.rad w.c4.ph) (symTag64 w.c5.rad w.c5.ph)).toNat =
             (0x0180018001800180 : UInt64).toNat := by
    rw [grasslInnerRe64_toNat, zeroBias_toNat]; unfold lanesRePack; rw [e0, e1, e2, e3]
  have him : (grasslInnerIm64 (symTag64 u.c1.rad u.c1.ph) (symTag64 u.c2.rad u.c2.ph) (symTag64 u.c3.rad u.c3.ph) (symTag64 u.c4.rad u.c4.ph) (symTag64 u.c5.rad u.c5.ph)
                              (symTag64 w.c1.rad w.c1.ph) (symTag64 w.c2.rad w.c2.ph) (symTag64 w.c3.rad w.c3.ph) (symTag64 w.c4.rad w.c4.ph) (symTag64 w.c5.rad w.c5.ph)).toNat =
             (0x0180018001800180 : UInt64).toNat := by
    rw [grasslInnerIm64_toNat, zeroBias_toNat]; unfold lanesImPack; rw [e4, e5, e6, e7]
  unfold grasslIsOrth64
  exact (bit64_mul_one (u64Eq1_values _ _) (u64Eq1_values _ _)).mpr
    ⟨(u64Eq1_iff _ _).mpr hre, (u64Eq1_iff _ _).mpr him⟩

-- Fast w-first 24-neighbor 3-clique obstruction across all 48 roots (2,304 MUB checks total):
def checkNoOrthEdge (xs : List Code5) (k1 : Code5) : Nat :=
  listAllN (fun k2 => match isOrthCodeN k1 k2 with | 0 => 1 | _ + 1 => 0) xs

def checkNoOrthTriangleAt (xs : List Code5) (k0 : Code5) : Nat :=
  let orth0 := listFilterN (isOrthCodeN k0) xs
  listAllN (checkNoOrthEdge orth0) orth0

def checkNoOrthTriangleForW (w : Code5) : Nat :=
  let ms := listFilterN (fun k => isMubCodeN k w) codes48
  listAllN (checkNoOrthTriangleAt ms) ms

theorem codes48_all_no_triple : listAllN checkNoOrthTriangleForW codes48 = 0 := rfl

theorem codes48_no_common_mub_to_orth_triple {w k0 k1 k2 : Code5}
    (hw : Mem w codes48) (hk0 : Mem k0 codes48) (hk1 : Mem k1 codes48) (hk2 : Mem k2 codes48)
    (hm0 : isMubCodeN k0 w = 0) (hm1 : isMubCodeN k1 w = 0) (hm2 : isMubCodeN k2 w = 0)
    (ho01 : isOrthCodeN k0 k1 = 0) (ho02 : isOrthCodeN k0 k2 = 0) (ho12 : isOrthCodeN k1 k2 = 0) : False := by
  have hw_ok := listAllN_mem codes48 codes48_all_no_triple w hw
  let ms := listFilterN (fun k => isMubCodeN k w) codes48
  have mk0 : Mem k0 ms := mem_listFilterN (p := fun k => isMubCodeN k w) hm0 codes48 hk0
  have mk1 : Mem k1 ms := mem_listFilterN (p := fun k => isMubCodeN k w) hm1 codes48 hk1
  have mk2 : Mem k2 ms := mem_listFilterN (p := fun k => isMubCodeN k w) hm2 codes48 hk2
  have hk0_ok := listAllN_mem ms hw_ok k0 mk0
  let orth0 := listFilterN (isOrthCodeN k0) ms
  have mo1 : Mem k1 orth0 := mem_listFilterN ho01 ms mk1
  have mo2 : Mem k2 orth0 := mem_listFilterN ho02 ms mk2
  have hk1_ok := listAllN_mem orth0 hk0_ok k1 mo1
  have hk2_ok := listAllN_mem orth0 hk1_ok k2 mo2
  rw [ho12] at hk2_ok
  exact Nat.noConfusion hk2_ok



/-! ## 6. Ordered Single-Radical Field `OrderedF6Field R` (`0 < mu`, `mu^4 = 12`) & `ComplexOver R` -/

def ringNat {R : Type} (z o : R) (add : R → R → R) : Nat → R
  | 0 => z
  | 1 => o
  | n + 2 => add (ringNat z o add (n + 1)) o

structure OrderedF6Field (R : Type) where
  zero : R
  one  : R
  add  : R → R → R
  neg  : R → R
  mul  : R → R → R
  inv  : R → R
  mu   : R
  Pos  : R → Prop
  add_assoc     : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm      : ∀ a b, add a b = add b a
  zero_add      : ∀ a, add zero a = a
  add_neg       : ∀ a, add a (neg a) = zero
  mul_assoc     : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm      : ∀ a b, mul a b = mul b a
  one_mul       : ∀ a, mul one a = a
  left_distrib  : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv       : ∀ {a}, a ≠ zero → mul a (inv a) = one
  pos_mu        : Pos mu
  mu_pow4       : mul (mul mu mu) (mul mu mu) = ringNat zero one add 12
  pos_one       : Pos one
  not_pos_zero  : ¬ Pos zero
  pos_add       : ∀ {a b}, Pos a → Pos b → Pos (add a b)
  pos_mul       : ∀ {a b}, Pos a → Pos b → Pos (mul a b)
  pos_sq        : ∀ {a}, a ≠ zero → Pos (mul a a)
  eq_zero_or_ne : ∀ a, a = zero ∨ a ≠ zero

def rNat {R : Type} (F : OrderedF6Field R) (n : Nat) : R := ringNat F.zero F.one F.add n
def rSub {R : Type} (F : OrderedF6Field R) (a b : R) : R := F.add a (F.neg b)
def rS2  {R : Type} (F : OrderedF6Field R) : R := F.mul F.mu F.mu

theorem cong2 {α β γ : Type} (f : α → β → γ) {a1 a2 : α} {b1 b2 : β}
    (ha : a1 = a2) (hb : b1 = b2) : f a1 b1 = f a2 b2 := by
  rw [ha, hb]

theorem rAdd_zero {R : Type} (F : OrderedF6Field R) (a : R) : F.add a F.zero = a :=
  (F.add_comm a F.zero).trans (F.zero_add a)

theorem rNeg_add {R : Type} (F : OrderedF6Field R) (a : R) : F.add (F.neg a) a = F.zero :=
  (F.add_comm (F.neg a) a).trans (F.add_neg a)

theorem rMul_one {R : Type} (F : OrderedF6Field R) (a : R) : F.mul a F.one = a :=
  (F.mul_comm a F.one).trans (F.one_mul a)

theorem rRight_distrib {R : Type} (F : OrderedF6Field R) (a b c : R) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm (F.add a b) c, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem rAdd_left_cancel {R : Type} (F : OrderedF6Field R) {a b c : R}
    (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, rNeg_add, F.zero_add, F.zero_add] at h1
  exact h1

theorem rAdd_right_cancel {R : Type} (F : OrderedF6Field R) {a b c : R}
    (h : F.add a c = F.add b c) : a = b := by
  rw [F.add_comm a c, F.add_comm b c] at h; exact rAdd_left_cancel F h

theorem rMul_zero {R : Type} (F : OrderedF6Field R) (a : R) : F.mul a F.zero = F.zero :=
  rAdd_left_cancel F (by rw [← F.left_distrib, F.zero_add, rAdd_zero])

theorem rZero_mul {R : Type} (F : OrderedF6Field R) (a : R) : F.mul F.zero a = F.zero :=
  (F.mul_comm F.zero a).trans (rMul_zero F a)

theorem rNeg_unique {R : Type} (F : OrderedF6Field R) {a b : R}
    (h : F.add a b = F.zero) : b = F.neg a :=
  rAdd_left_cancel F (h.trans (F.add_neg a).symm)

theorem rNeg_zero {R : Type} (F : OrderedF6Field R) : F.neg F.zero = F.zero :=
  (rNeg_unique F (F.zero_add F.zero)).symm

theorem rNeg_neg {R : Type} (F : OrderedF6Field R) (a : R) : F.neg (F.neg a) = a :=
  (rNeg_unique F (rNeg_add F a)).symm

theorem rNeg_add_distrib {R : Type} (F : OrderedF6Field R) (a b : R) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  symm; apply rNeg_unique F
  rw [F.add_assoc, ← F.add_assoc b (F.neg a) (F.neg b), F.add_comm b (F.neg a),
      F.add_assoc (F.neg a) b (F.neg b), F.add_neg, rAdd_zero, F.add_neg]

theorem rMul_neg {R : Type} (F : OrderedF6Field R) (a b : R) :
    F.mul a (F.neg b) = F.neg (F.mul a b) :=
  rNeg_unique F (by rw [← F.left_distrib, F.add_neg, rMul_zero])

theorem rNeg_mul {R : Type} (F : OrderedF6Field R) (a b : R) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm (F.neg a) b, rMul_neg, F.mul_comm]

theorem rNeg_mul_neg {R : Type} (F : OrderedF6Field R) (a b : R) :
    F.mul (F.neg a) (F.neg b) = F.mul a b := by
  rw [rNeg_mul, rMul_neg, rNeg_neg]

theorem rSub_eq_zero_iff {R : Type} (F : OrderedF6Field R) {a b : R} :
    rSub F a b = F.zero ↔ a = b :=
  ⟨fun h => rAdd_right_cancel F (by have h1 : F.add a (F.neg b) = F.zero := h; rw [h1, F.add_neg]),
   fun h => by unfold rSub; rw [h, F.add_neg]⟩

theorem rEq_or_ne {R : Type} (F : OrderedF6Field R) (a b : R) : a = b ∨ a ≠ b :=
  match F.eq_zero_or_ne (rSub F a b) with
  | Or.inl h => Or.inl ((rSub_eq_zero_iff F).mp h)
  | Or.inr h => Or.inr (fun heq => h ((rSub_eq_zero_iff F).mpr heq))

theorem rInv_mul {R : Type} (F : OrderedF6Field R) {a : R} (ha : a ≠ F.zero) :
    F.mul (F.inv a) a = F.one :=
  (F.mul_comm (F.inv a) a).trans (F.mul_inv ha)

theorem rMul_eq_zero {R : Type} (F : OrderedF6Field R) {a b : R}
    (h : F.mul a b = F.zero) : a = F.zero ∨ b = F.zero :=
  match F.eq_zero_or_ne a with
  | Or.inl ha => Or.inl ha
  | Or.inr ha => Or.inr (by
      have h1 := congrArg (F.mul (F.inv a)) h
      rw [← F.mul_assoc, rInv_mul F ha, F.one_mul, rMul_zero] at h1; exact h1)

theorem rMul_ne_zero {R : Type} (F : OrderedF6Field R) {a b : R}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := fun h =>
  match rMul_eq_zero F h with
  | Or.inl h1 => ha h1
  | Or.inr h2 => hb h2

theorem rMul_left_cancel {R : Type} (F : OrderedF6Field R) {a b c : R}
    (ha : a ≠ F.zero) (h : F.mul a b = F.mul a c) : b = c := by
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, ← F.mul_assoc, rInv_mul F ha, F.one_mul, F.one_mul] at h1; exact h1

theorem rMul_right_cancel {R : Type} (F : OrderedF6Field R) {a b c : R}
    (hc : c ≠ F.zero) (h : F.mul a c = F.mul b c) : a = b := by
  rw [F.mul_comm a c, F.mul_comm b c] at h; exact rMul_left_cancel F hc h

theorem rPos_ne_zero {R : Type} (F : OrderedF6Field R) {a : R} (ha : F.Pos a) : a ≠ F.zero :=
  fun h => F.not_pos_zero (h ▸ ha)

theorem rNot_pos_neg {R : Type} (F : OrderedF6Field R) {a : R} (ha : F.Pos a) : ¬ F.Pos (F.neg a) :=
  fun hna => F.not_pos_zero (F.add_neg a ▸ F.pos_add ha hna)

theorem rPos_add_sq {R : Type} (F : OrderedF6Field R) {p x : R} (hp : F.Pos p) :
    F.Pos (F.add p (F.mul x x)) :=
  match F.eq_zero_or_ne x with
  | Or.inl hx => by rw [hx, rMul_zero, rAdd_zero]; exact hp
  | Or.inr hx => F.pos_add hp (F.pos_sq hx)

theorem rSum_sq_eq_zero {R : Type} (F : OrderedF6Field R) {a b : R}
    (h : F.add (F.mul a a) (F.mul b b) = F.zero) : a = F.zero ∧ b = F.zero :=
  match F.eq_zero_or_ne a with
  | Or.inl ha =>
    match F.eq_zero_or_ne b with
    | Or.inl hb => ⟨ha, hb⟩
    | Or.inr hb => by
      rw [ha, rMul_zero, F.zero_add] at h
      exact False.elim (rPos_ne_zero F (F.pos_sq hb) h)
  | Or.inr ha => False.elim (rPos_ne_zero F (rPos_add_sq F (F.pos_sq ha)) h)

theorem rSq_eq_sq {R : Type} (F : OrderedF6Field R) {a b : R}
    (h : F.mul a a = F.mul b b) : a = b ∨ a = F.neg b := by
  have h0 : F.mul (rSub F a b) (F.add a b) = F.zero := by
    unfold rSub
    rw [rRight_distrib, F.left_distrib, F.left_distrib, rNeg_mul, rNeg_mul,
        F.mul_comm b a, h, F.add_assoc, ← F.add_assoc (F.mul a b),
        F.add_neg, F.zero_add, F.add_neg]
  match rMul_eq_zero F h0 with
  | Or.inl h1 => exact Or.inl ((rSub_eq_zero_iff F).mp h1)
  | Or.inr h2 => exact Or.inr (rNeg_unique F ((F.add_comm b a).trans h2))

theorem rSq_eq_sq_pos {R : Type} (F : OrderedF6Field R) {a b : R}
    (ha : F.Pos a) (hb : F.Pos b) (h : F.mul a a = F.mul b b) : a = b :=
  match rSq_eq_sq F h with
  | Or.inl hab => hab
  | Or.inr hanb => False.elim (rNot_pos_neg F hb (hanb ▸ ha))

theorem rPos_inv {R : Type} (F : OrderedF6Field R) {a : R} (ha : F.Pos a) : F.Pos (F.inv a) := by
  have hne := rPos_ne_zero F ha
  have hinv_ne : F.inv a ≠ F.zero := fun h0 =>
    rPos_ne_zero F F.pos_one ((F.mul_inv hne).symm.trans (by rw [h0, rMul_zero]))
  have hsq : F.Pos (F.mul (F.inv a) (F.inv a)) := F.pos_sq hinv_ne
  have hprod := F.pos_mul ha hsq
  rw [← F.mul_assoc, F.mul_inv hne, F.one_mul] at hprod
  exact hprod

theorem rNat_succ {R : Type} (F : OrderedF6Field R) :
    (n : Nat) → rNat F (n + 1) = F.add (rNat F n) F.one
  | 0 => (F.zero_add F.one).symm
  | _ + 1 => rfl

theorem rNat_add {R : Type} (F : OrderedF6Field R) (a : Nat) :
    (b : Nat) → rNat F (a + b) = F.add (rNat F a) (rNat F b)
  | 0 => (rAdd_zero F (rNat F a)).symm
  | b + 1 => by
    change rNat F ((a + b) + 1) = F.add (rNat F a) (rNat F (b + 1))
    rw [rNat_succ, rNat_succ, rNat_add F a b, F.add_assoc]

theorem rNat_mul {R : Type} (F : OrderedF6Field R) (a : Nat) :
    (b : Nat) → rNat F (a * b) = F.mul (rNat F a) (rNat F b)
  | 0 => (rMul_zero F (rNat F a)).symm
  | b + 1 => by
    have hmul : a * (b + 1) = a * b + a := rfl
    rw [hmul, rNat_add, rNat_succ, F.left_distrib, rMul_one, rNat_mul F a b]

theorem rNat_pos {R : Type} (F : OrderedF6Field R) :
    (n : Nat) → F.Pos (rNat F (n + 1))
  | 0 => F.pos_one
  | n + 1 => by rw [rNat_succ]; exact F.pos_add (rNat_pos F n) F.pos_one

theorem rNat_succ_ne_zero {R : Type} (F : OrderedF6Field R) (n : Nat) :
    rNat F (n + 1) ≠ F.zero := rPos_ne_zero F (rNat_pos F n)

theorem rNat_inj {R : Type} (F : OrderedF6Field R) :
    (a b : Nat) → rNat F a = rNat F b → a = b
  | 0, 0, _ => rfl
  | 0, k + 1, h => False.elim (rNat_succ_ne_zero F k h.symm)
  | a + 1, 0, h => False.elim (rNat_succ_ne_zero F a h)
  | a + 1, b + 1, h => by
    rw [rNat_succ, rNat_succ] at h
    exact congrArg Nat.succ (rNat_inj F a b (rAdd_right_cancel F h))

theorem rMul_left_comm {R : Type} (F : OrderedF6Field R) (a b c : R) :
    F.mul a (F.mul b c) = F.mul b (F.mul a c) := by
  rw [← F.mul_assoc, F.mul_comm a b, F.mul_assoc]

/-! ### `evalDiff` & `evalMu` Homomorphism (`Z[mu]/(mu^4 - 12) → R`) -/

def evalDiff {R : Type} (F : OrderedF6Field R) (x : DiffNat) : R :=
  rSub F (rNat F x.pos) (rNat F x.neg)

theorem evalDiff_congr {R : Type} (F : OrderedF6Field R) {x y : DiffNat}
    (h : diffEq x y) : evalDiff F x = evalDiff F y := by
  unfold evalDiff rSub
  have h1 : F.add (rNat F x.pos) (rNat F y.neg) = F.add (rNat F y.pos) (rNat F x.neg) := by
    rw [← rNat_add, ← rNat_add]; exact congrArg (rNat F) h
  have h2 := congrArg (fun t => F.add t (F.add (F.neg (rNat F x.neg)) (F.neg (rNat F y.neg)))) h1
  have tidy1 : ∀ a b c : R, F.add (F.add a b) (F.add (F.neg c) (F.neg b)) = F.add a (F.neg c) := fun a b c => by
    rw [F.add_assoc a b, F.add_comm (F.neg c) (F.neg b), ← F.add_assoc b (F.neg b), F.add_neg, F.zero_add]
  have tidy2 : ∀ a b c : R, F.add (F.add a b) (F.add (F.neg b) (F.neg c)) = F.add a (F.neg c) := fun a b c => by
    rw [F.add_assoc a b, ← F.add_assoc b (F.neg b), F.add_neg, F.zero_add]
  rw [tidy1, tidy2] at h2; exact h2

theorem evalDiff_eq_iff {R : Type} (F : OrderedF6Field R) {x y : DiffNat} :
    evalDiff F x = evalDiff F y ↔ diffEq x y := by
  refine ⟨fun h => ?_, evalDiff_congr F⟩
  unfold evalDiff rSub at h
  have h1 := congrArg (fun t => F.add t (F.add (rNat F x.neg) (rNat F y.neg))) h
  have tidyL : ∀ a b c : R, F.add (F.add a (F.neg b)) (F.add b c) = F.add a c := fun a b c => by
    rw [F.add_assoc a, ← F.add_assoc (F.neg b) b c, rNeg_add, F.zero_add]
  have tidyR : ∀ a b c : R, F.add (F.add a (F.neg c)) (F.add b c) = F.add a b := fun a b c => by
    rw [F.add_comm b c, tidyL]
  rw [tidyL, tidyR, ← rNat_add, ← rNat_add] at h1
  exact rNat_inj F _ _ h1

theorem evalDiff_zero {R : Type} (F : OrderedF6Field R) : evalDiff F dZero = F.zero := by
  unfold evalDiff dZero rSub rNat ringNat; rw [F.add_neg]

theorem evalDiff_dPos {R : Type} (F : OrderedF6Field R) (n : Nat) : evalDiff F (dPos n) = rNat F n := by
  unfold evalDiff dPos rSub; dsimp only
  change F.add (rNat F n) (F.neg F.zero) = rNat F n
  rw [rNeg_zero, rAdd_zero]

theorem evalDiff_dAddP {R : Type} (F : OrderedF6Field R) : (x y : DiffNat) →
    evalDiff F (dAddP x y) = F.add (evalDiff F x) (evalDiff F y)
  | ⟨ap, an⟩, ⟨bp, bn⟩ => by
    unfold evalDiff dAddP rSub; dsimp only
    rw [rNat_add, rNat_add, rNeg_add_distrib, F.add_assoc, F.add_assoc]
    apply congrArg (F.add (rNat F ap))
    rw [← F.add_assoc (rNat F bp), F.add_comm (rNat F bp) (F.neg (rNat F an)), F.add_assoc]

theorem evalDiff_dNegP {R : Type} (F : OrderedF6Field R) : (x : DiffNat) →
    evalDiff F (dNegP x) = F.neg (evalDiff F x)
  | ⟨ap, an⟩ => by unfold evalDiff dNegP rSub; dsimp only; rw [rNeg_add_distrib, rNeg_neg, F.add_comm]

theorem evalDiff_dScaleP {R : Type} (F : OrderedF6Field R) (k : Nat) : (x : DiffNat) →
    evalDiff F (dScaleP k x) = F.mul (rNat F k) (evalDiff F x)
  | ⟨ap, an⟩ => by unfold evalDiff dScaleP rSub; dsimp only; rw [rNat_mul, rNat_mul, F.left_distrib, rMul_neg]

theorem evalDiff_dMulP {R : Type} (F : OrderedF6Field R) : (x y : DiffNat) →
    evalDiff F (dMulP x y) = F.mul (evalDiff F x) (evalDiff F y)
  | ⟨ap, an⟩, ⟨bp, bn⟩ => by
    unfold evalDiff dMulP rSub; dsimp only
    rw [rNat_add, rNat_add, rNat_mul, rNat_mul, rNat_mul, rNat_mul,
        rNeg_add_distrib, rRight_distrib, F.left_distrib, F.left_distrib,
        rMul_neg, rNeg_mul, rNeg_mul_neg, F.add_assoc, F.add_assoc]
    apply congrArg (F.add (F.mul (rNat F ap) (rNat F bp)))
    rw [F.add_comm (F.mul (rNat F an) (rNat F bn)), F.add_assoc,
        F.add_comm (F.neg (F.mul (rNat F an) (rNat F bp))),
        ← F.add_assoc (F.neg (F.mul (rNat F ap) (rNat F bn)))]

theorem rAdd_swap4 {R : Type} (F : OrderedF6Field R) (a b c d : R) :
    F.add (F.add a b) (F.add c d) = F.add (F.add a c) (F.add b d) := by
  rw [F.add_assoc a b, F.add_assoc a c]; apply congrArg (F.add a)
  rw [← F.add_assoc b c d, F.add_comm b c, F.add_assoc c b d]

def evalMu {R : Type} (F : OrderedF6Field R) (x : MuRing) : R :=
  F.add (F.add (evalDiff F x.c0) (F.mul (evalDiff F x.c2) (rS2 F)))
        (F.mul (F.add (evalDiff F x.c1) (F.mul (evalDiff F x.c3) (rS2 F))) F.mu)

theorem evalMu_eq {R : Type} (F : OrderedF6Field R) {x y : MuRing} (h : muEq x y) :
    evalMu F x = evalMu F y := by
  unfold evalMu
  rw [evalDiff_congr F h.1, evalDiff_congr F h.2.1, evalDiff_congr F h.2.2.1, evalDiff_congr F h.2.2.2]

theorem evalMu_zero {R : Type} (F : OrderedF6Field R) : evalMu F muZero = F.zero := by
  unfold evalMu muZero
  rw [evalDiff_zero, rZero_mul, F.zero_add, rZero_mul, F.zero_add]

theorem evalMu_nat {R : Type} (F : OrderedF6Field R) (n : Nat) : evalMu F (muNat n) = rNat F n := by
  unfold evalMu muNat; dsimp only
  rw [evalDiff_dPos, evalDiff_zero, rZero_mul, rAdd_zero, F.zero_add, rZero_mul, rAdd_zero]

theorem evalMu_add {R : Type} (F : OrderedF6Field R) (x y : MuRing) :
    evalMu F (muAddP x y) = F.add (evalMu F x) (evalMu F y) := by
  cases x; cases y; unfold evalMu muAddP; dsimp only
  have pair_s2 : ∀ (p0 q0 p1 q1 : R),
      F.add (F.add p0 q0) (F.mul (F.add p1 q1) (rS2 F)) =
      F.add (F.add p0 (F.mul p1 (rS2 F))) (F.add q0 (F.mul q1 (rS2 F))) := fun p0 q0 p1 q1 => by
    rw [rRight_distrib F p1 q1 (rS2 F), rAdd_swap4 F]
  rw [evalDiff_dAddP, evalDiff_dAddP, evalDiff_dAddP, evalDiff_dAddP,
      pair_s2, pair_s2, rRight_distrib F _ _ F.mu, rAdd_swap4 F]

theorem evalMu_neg {R : Type} (F : OrderedF6Field R) (x : MuRing) :
    evalMu F (muNegP x) = F.neg (evalMu F x) := by
  cases x; unfold evalMu muNegP; dsimp only
  rw [evalDiff_dNegP, evalDiff_dNegP, evalDiff_dNegP, evalDiff_dNegP,
      rNeg_mul, rNeg_mul, ← rNeg_add_distrib, ← rNeg_add_distrib, rNeg_mul, ← rNeg_add_distrib]

theorem evalMu_scale {R : Type} (F : OrderedF6Field R) (k : Nat) (x : MuRing) :
    evalMu F (muScaleP k x) = F.mul (rNat F k) (evalMu F x) := by
  cases x; unfold evalMu muScaleP; dsimp only
  rw [evalDiff_dScaleP, evalDiff_dScaleP, evalDiff_dScaleP, evalDiff_dScaleP,
      F.mul_assoc, F.mul_assoc, ← F.left_distrib, ← F.left_distrib, F.mul_assoc, ← F.left_distrib]

/-! ### Sparse `Z[mu]/(mu^4 - 12)[x_0, ..., x_n]` Reflective Polynomial Normalizer (`SPoly` + `NExpr` + `DExpr`) -/

theorem natDiff_exists : (a b : Nat) → (∃ m, a = b + m) ∨ (∃ m, b = a + m)
  | 0, b => Or.inr ⟨b, (Nat.zero_add b).symm⟩
  | a + 1, 0 => Or.inl ⟨a + 1, (Nat.zero_add (a + 1)).symm⟩
  | a + 1, b + 1 =>
    match natDiff_exists a b with
    | Or.inl ⟨m, hm⟩ => Or.inl ⟨m, by rw [hm, Nat.succ_add]⟩
    | Or.inr ⟨m, hm⟩ => Or.inr ⟨m, by rw [hm, Nat.succ_add]⟩

def dIsZeroN : DiffNat → Nat
  | ⟨p, n⟩ => natEq0 p n

theorem dIsZeroN_ev {R : Type} (F : OrderedF6Field R) :
    {d : DiffNat} → dIsZeroN d = 0 → evalDiff F d = F.zero
  | ⟨p, n⟩, h => by
    have hd : diffEq ⟨p, n⟩ dZero := by
      unfold diffEq dZero; dsimp only; rw [Nat.add_zero, Nat.zero_add]; exact natEq0_sound h
    exact (evalDiff_congr F hd).trans (evalDiff_zero F)

def rPow {R : Type} (F : OrderedF6Field R) (x : R) : Nat → R
  | 0 => F.one
  | k + 1 => F.mul x (rPow F x k)

theorem rPow_add {R : Type} (F : OrderedF6Field R) (x : R) :
    (a b : Nat) → rPow F x (a + b) = F.mul (rPow F x a) (rPow F x b)
  | 0, b => by change rPow F x (0 + b) = F.mul F.one (rPow F x b); rw [Nat.zero_add, F.one_mul]
  | a + 1, b => by
    rw [Nat.succ_add]
    change F.mul x (rPow F x (a + b)) = F.mul (F.mul x (rPow F x a)) (rPow F x b)
    rw [rPow_add F x a b, F.mul_assoc]

theorem rPow_mu_add4 {R : Type} (F : OrderedF6Field R) (p : Nat) :
    rPow F F.mu (p + 4) = F.mul (rNat F 12) (rPow F F.mu p) := by
  rw [Nat.add_comm p 4, rPow_add F F.mu 4 p]
  have h4 : rPow F F.mu 4 = rNat F 12 := by
    change F.mul F.mu (F.mul F.mu (F.mul F.mu (F.mul F.mu F.one))) = rNat F 12
    rw [rMul_one, ← F.mul_assoc F.mu F.mu]
    exact F.mu_pow4
  rw [h4]

def mulMuOnce : Nat × DiffNat → Nat × DiffNat
  | (0, c) => (1, c)
  | (1, c) => (2, c)
  | (2, c) => (3, c)
  | (3, c) => (0, dScaleP 12 c)
  | (k + 4, c) => (k + 5, c)

theorem mulMuOnce_ev {R : Type} (F : OrderedF6Field R) :
    (rc : Nat × DiffNat) →
    F.mul (evalDiff F (mulMuOnce rc).2) (rPow F F.mu (mulMuOnce rc).1) =
    F.mul F.mu (F.mul (evalDiff F rc.2) (rPow F F.mu rc.1))
  | (0, c) => by change F.mul (evalDiff F c) (F.mul F.mu F.one) = F.mul F.mu (F.mul (evalDiff F c) F.one); rw [rMul_left_comm]
  | (1, c) => by change F.mul (evalDiff F c) (F.mul F.mu (rPow F F.mu 1)) = F.mul F.mu (F.mul (evalDiff F c) (rPow F F.mu 1)); rw [rMul_left_comm]
  | (2, c) => by change F.mul (evalDiff F c) (F.mul F.mu (rPow F F.mu 2)) = F.mul F.mu (F.mul (evalDiff F c) (rPow F F.mu 2)); rw [rMul_left_comm]
  | (3, c) => by
    change F.mul (evalDiff F (dScaleP 12 c)) F.one = F.mul F.mu (F.mul (evalDiff F c) (rPow F F.mu 3))
    rw [rMul_one, evalDiff_dScaleP,
        rMul_left_comm F F.mu (evalDiff F c) (rPow F F.mu 3), F.mul_comm (rNat F 12) (evalDiff F c)]
    have h4 : F.mul F.mu (rPow F F.mu 3) = rNat F 12 := by
      change rPow F F.mu (0 + 4) = rNat F 12; rw [rPow_mu_add4]; exact rMul_one F (rNat F 12)
    rw [h4]
  | (k + 4, c) => by
    change F.mul (evalDiff F c) (F.mul F.mu (rPow F F.mu (k + 4))) = F.mul F.mu (F.mul (evalDiff F c) (rPow F F.mu (k + 4)))
    rw [rMul_left_comm]

def reduceMu : Nat → DiffNat → Nat × DiffNat
  | 0, c => (0, c)
  | p + 1, c => mulMuOnce (reduceMu p c)

theorem reduceMu_ev {R : Type} (F : OrderedF6Field R) :
    (p : Nat) → (c : DiffNat) →
    F.mul (evalDiff F (reduceMu p c).2) (rPow F F.mu (reduceMu p c).1) =
    F.mul (evalDiff F c) (rPow F F.mu p)
  | 0, _ => rfl
  | p + 1, c => by
    change F.mul (evalDiff F (mulMuOnce (reduceMu p c)).2) (rPow F F.mu (mulMuOnce (reduceMu p c)).1) =
           F.mul (evalDiff F c) (F.mul F.mu (rPow F F.mu p))
    rw [mulMuOnce_ev, reduceMu_ev F p c, rMul_left_comm]

def mCons : Nat → List Nat → List Nat
  | 0, [] => []
  | 0, y :: ys => 0 :: y :: ys
  | e + 1, ys => (e + 1) :: ys

def mMul : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => mCons (x + y) (mMul xs ys)

def mVar : Nat → List Nat
  | 0 => [1]
  | i + 1 => 0 :: mVar i

def listHeadR {R : Type} (F : OrderedF6Field R) : List R → R
  | [] => F.zero
  | x :: _ => x

def listTailR {R : Type} : List R → List R
  | [] => []
  | _ :: xs => xs

def listNthR {R : Type} (F : OrderedF6Field R) : List R → Nat → R
  | [], _ => F.zero
  | x :: _, 0 => x
  | _ :: xs, i + 1 => listNthR F xs i

def evalMonom {R : Type} (F : OrderedF6Field R) : List R → List Nat → R
  | _, [] => F.one
  | env, e :: es => F.mul (rPow F (listHeadR F env) e) (evalMonom F (listTailR env) es)

theorem evalMonom_mCons {R : Type} (F : OrderedF6Field R) (env : List R) (e : Nat) (es : List Nat) :
    evalMonom F env (mCons e es) = F.mul (rPow F (listHeadR F env) e) (evalMonom F (listTailR env) es) := by
  cases e with
  | zero =>
    cases es with
    | nil => change F.one = F.mul F.one F.one; rw [F.one_mul]
    | cons _ _ => rfl
  | succ _ => rfl

theorem evalMonom_mul {R : Type} (F : OrderedF6Field R) :
    (m1 m2 : List Nat) → (env : List R) →
    evalMonom F env (mMul m1 m2) = F.mul (evalMonom F env m1) (evalMonom F env m2)
  | [], m2, env => (F.one_mul (evalMonom F env m2)).symm
  | a :: as, [], env => (rMul_one F (evalMonom F env (a :: as))).symm
  | a :: as, b :: bs, env => by
    change evalMonom F env (mCons (a + b) (mMul as bs)) =
           F.mul (F.mul (rPow F (listHeadR F env) a) (evalMonom F (listTailR env) as))
                 (F.mul (rPow F (listHeadR F env) b) (evalMonom F (listTailR env) bs))
    rw [evalMonom_mCons, rPow_add, evalMonom_mul F as bs (listTailR env),
        F.mul_assoc (rPow F (listHeadR F env) a),
        rMul_left_comm F (rPow F (listHeadR F env) b) (evalMonom F (listTailR env) as),
        ← F.mul_assoc]

theorem evalMonom_mVar {R : Type} (F : OrderedF6Field R) :
    (i : Nat) → (env : List R) → evalMonom F env (mVar i) = listNthR F env i
  | 0, [] => by change F.mul (F.mul F.zero F.one) F.one = F.zero; rw [rMul_one, rMul_one]
  | 0, x :: _ => by change F.mul (F.mul x F.one) F.one = x; rw [rMul_one, rMul_one]
  | i + 1, [] => by
    change F.mul F.one (evalMonom F [] (mVar i)) = F.zero
    rw [F.one_mul, evalMonom_mVar F i []]; rfl
  | i + 1, _ :: xs => by
    change F.mul F.one (evalMonom F xs (mVar i)) = listNthR F xs i
    rw [F.one_mul, evalMonom_mVar F i xs]

def natCmpN (a b : Nat) : Nat :=
  match Nat.beq a b with
  | true => 1
  | false => match Nat.ble a b with | true => 0 | false => 2

theorem natCmpN_eq (a b : Nat) (h : natCmpN a b = 1) : a = b := by
  unfold natCmpN at h
  cases hb : Nat.beq a b with
  | true => exact natBeq_true a b hb
  | false =>
    rw [hb] at h
    cases hl : Nat.ble a b with
    | true => rw [hl] at h; exact Nat.noConfusion h
    | false => rw [hl] at h; exact Nat.noConfusion (Nat.succ.inj h)

def listCmpN : List Nat → List Nat → Nat
  | [], [] => 1
  | [], _ :: _ => 0
  | _ :: _, [] => 2
  | x :: xs, y :: ys =>
    match natCmpN x y with
    | 0 => 0
    | 1 => listCmpN xs ys
    | c + 2 => c + 2

theorem listCmpN_eq : (xs ys : List Nat) → listCmpN xs ys = 1 → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion (Nat.succ.inj h)
  | x :: xs, y :: ys, h => by
    change (match natCmpN x y with | 0 => 0 | 1 => listCmpN xs ys | c + 2 => c + 2) = 1 at h
    cases hc : natCmpN x y with
    | zero => rw [hc] at h; exact Nat.noConfusion h
    | succ c1 =>
      cases c1 with
      | zero => rw [hc] at h; rw [natCmpN_eq x y hc, listCmpN_eq xs ys h]
      | succ c2 => rw [hc] at h; change c2 + 2 = 1 at h; exact Nat.noConfusion (Nat.succ.inj h)

structure STerm where
  mp   : Nat
  vars : List Nat
  coef : DiffNat

def sTermCmpN (a b : STerm) : Nat :=
  match listCmpN a.vars b.vars with
  | 0 => 0
  | 1 => natCmpN a.mp b.mp
  | c + 2 => c + 2

def sTermEval {R : Type} (F : OrderedF6Field R) (env : List R) (t : STerm) : R :=
  F.mul (evalDiff F t.coef) (F.mul (rPow F F.mu t.mp) (evalMonom F env t.vars))

def spEval {R : Type} (F : OrderedF6Field R) (env : List R) : List STerm → R
  | [] => F.zero
  | t :: ts => F.add (sTermEval F env t) (spEval F env ts)

def spInsert (t : STerm) : List STerm → List STerm
  | [] => match dIsZeroN t.coef with | 0 => [] | _ + 1 => [t]
  | s :: ss =>
    match sTermCmpN t s with
    | 0 =>
      match dIsZeroN t.coef with
      | 0 => s :: ss
      | _ + 1 => t :: s :: ss
    | 1 =>
      let c := dAddP t.coef s.coef
      match dIsZeroN c with
      | 0 => ss
      | _ + 1 => ⟨s.mp, s.vars, c⟩ :: ss
    | _ + 2 => s :: spInsert t ss

theorem spInsert_ev {R : Type} (F : OrderedF6Field R) (env : List R) (t : STerm) :
    (p : List STerm) → spEval F env (spInsert t p) = F.add (sTermEval F env t) (spEval F env p)
  | [] => by
    change spEval F env (match dIsZeroN t.coef with | 0 => [] | _ + 1 => [t]) = _
    cases hz : dIsZeroN t.coef with
    | zero => change F.zero = F.add (sTermEval F env t) F.zero; unfold sTermEval; rw [dIsZeroN_ev F hz, rZero_mul, F.zero_add]
    | succ _ => rfl
  | s :: ss => by
    change spEval F env (match sTermCmpN t s with
      | 0 => match dIsZeroN t.coef with | 0 => s :: ss | _ + 1 => t :: s :: ss
      | 1 => let c := dAddP t.coef s.coef; match dIsZeroN c with | 0 => ss | _ + 1 => ⟨s.mp, s.vars, c⟩ :: ss
      | _ + 2 => s :: spInsert t ss) = _
    cases hc : sTermCmpN t s with
    | zero =>
      cases hz : dIsZeroN t.coef with
      | zero =>
        change spEval F env (s :: ss) = F.add (sTermEval F env t) (spEval F env (s :: ss))
        unfold sTermEval; rw [dIsZeroN_ev F hz, rZero_mul, F.zero_add]
      | succ _ => rfl
    | succ c1 =>
      cases c1 with
      | zero =>
        have hvm : t.vars = s.vars ∧ t.mp = s.mp := by
          unfold sTermCmpN at hc
          cases hv : listCmpN t.vars s.vars with
          | zero => rw [hv] at hc; exact Nat.noConfusion hc
          | succ v1 =>
            cases v1 with
            | zero => rw [hv] at hc; exact ⟨listCmpN_eq _ _ hv, natCmpN_eq _ _ hc⟩
            | succ v2 => rw [hv] at hc; change v2 + 2 = 1 at hc; exact Nat.noConfusion (Nat.succ.inj hc)
        have hcomb : F.add (sTermEval F env t) (sTermEval F env s) =
            F.mul (evalDiff F (dAddP t.coef s.coef))
                  (F.mul (rPow F F.mu s.mp) (evalMonom F env s.vars)) := by
          unfold sTermEval; rw [hvm.1, hvm.2, ← rRight_distrib, ← evalDiff_dAddP]
        cases hzc : dIsZeroN (dAddP t.coef s.coef) with
        | zero =>
          dsimp only; rw [hzc]
          change spEval F env ss = F.add (sTermEval F env t) (F.add (sTermEval F env s) (spEval F env ss))
          rw [← F.add_assoc, hcomb, dIsZeroN_ev F hzc, rZero_mul, F.zero_add]
        | succ _ =>
          dsimp only; rw [hzc]
          change F.add (sTermEval F env ⟨s.mp, s.vars, dAddP t.coef s.coef⟩) (spEval F env ss) =
                 F.add (sTermEval F env t) (F.add (sTermEval F env s) (spEval F env ss))
          rw [← F.add_assoc, hcomb]; rfl
      | succ _ =>
        change F.add (sTermEval F env s) (spEval F env (spInsert t ss)) =
               F.add (sTermEval F env t) (F.add (sTermEval F env s) (spEval F env ss))
        rw [spInsert_ev F env t ss, ← F.add_assoc, ← F.add_assoc,
            F.add_comm (sTermEval F env s) (sTermEval F env t)]

def spAdd : List STerm → List STerm → List STerm
  | [], q => q
  | t :: ts, q => spInsert t (spAdd ts q)

theorem spAdd_ev {R : Type} (F : OrderedF6Field R) (env : List R) :
    (p q : List STerm) → spEval F env (spAdd p q) = F.add (spEval F env p) (spEval F env q)
  | [], q => (F.zero_add (spEval F env q)).symm
  | t :: ts, q => by
    change spEval F env (spInsert t (spAdd ts q)) = F.add (F.add (sTermEval F env t) (spEval F env ts)) (spEval F env q)
    rw [spInsert_ev, spAdd_ev F env ts q, F.add_assoc]

def spNeg : List STerm → List STerm
  | [] => []
  | t :: ts => ⟨t.mp, t.vars, dNegP t.coef⟩ :: spNeg ts

theorem spNeg_ev {R : Type} (F : OrderedF6Field R) (env : List R) :
    (p : List STerm) → spEval F env (spNeg p) = F.neg (spEval F env p)
  | [] => (rNeg_zero F).symm
  | t :: ts => by
    change F.add (F.mul (evalDiff F (dNegP t.coef)) (F.mul (rPow F F.mu t.mp) (evalMonom F env t.vars)))
                 (spEval F env (spNeg ts)) =
           F.neg (F.add (F.mul (evalDiff F t.coef) (F.mul (rPow F F.mu t.mp) (evalMonom F env t.vars)))
                        (spEval F env ts))
    rw [evalDiff_dNegP, rNeg_mul, spNeg_ev F env ts, rNeg_add_distrib]

def sTermMul (a b : STerm) : STerm :=
  let rc := reduceMu (a.mp + b.mp) (dMulP a.coef b.coef)
  ⟨rc.1, mMul a.vars b.vars, rc.2⟩

theorem sTermMul_ev {R : Type} (F : OrderedF6Field R) (env : List R) (a b : STerm) :
    sTermEval F env (sTermMul a b) = F.mul (sTermEval F env a) (sTermEval F env b) := by
  unfold sTermMul sTermEval; dsimp only
  rw [← F.mul_assoc, reduceMu_ev, evalDiff_dMulP, rPow_add, evalMonom_mul]
  let ca := evalDiff F a.coef; let cb := evalDiff F b.coef
  let ma := rPow F F.mu a.mp; let mb := rPow F F.mu b.mp
  let va := evalMonom F env a.vars; let vb := evalMonom F env b.vars
  rw [F.mul_assoc (F.mul ca cb)]
  change F.mul (F.mul ca cb) (F.mul (F.mul ma mb) (F.mul va vb)) =
         F.mul (F.mul ca (F.mul ma va)) (F.mul cb (F.mul mb vb))
  rw [F.mul_assoc ca cb, ← F.mul_assoc cb (F.mul ma mb) (F.mul va vb),
      rMul_left_comm F cb ma mb, F.mul_assoc ma (F.mul cb mb) (F.mul va vb),
      ← F.mul_assoc (F.mul cb mb) va vb, F.mul_comm (F.mul cb mb) va,
      F.mul_assoc va (F.mul cb mb) vb, F.mul_assoc cb mb vb,
      ← F.mul_assoc ma va, ← F.mul_assoc ca (F.mul ma va)]

def spMulTerm (t : STerm) : List STerm → List STerm
  | [] => []
  | s :: ss => spInsert (sTermMul t s) (spMulTerm t ss)

theorem spMulTerm_ev {R : Type} (F : OrderedF6Field R) (env : List R) (t : STerm) :
    (q : List STerm) → spEval F env (spMulTerm t q) = F.mul (sTermEval F env t) (spEval F env q)
  | [] => (rMul_zero F (sTermEval F env t)).symm
  | s :: ss => by
    change spEval F env (spInsert (sTermMul t s) (spMulTerm t ss)) =
           F.mul (sTermEval F env t) (F.add (sTermEval F env s) (spEval F env ss))
    rw [spInsert_ev, sTermMul_ev, spMulTerm_ev F env t ss, F.left_distrib]

def spMul : List STerm → List STerm → List STerm
  | [], _ => []
  | t :: ts, q => spAdd (spMulTerm t q) (spMul ts q)

theorem spMul_ev {R : Type} (F : OrderedF6Field R) (env : List R) :
    (p q : List STerm) → spEval F env (spMul p q) = F.mul (spEval F env p) (spEval F env q)
  | [], q => (rZero_mul F (spEval F env q)).symm
  | t :: ts, q => by
    change spEval F env (spAdd (spMulTerm t q) (spMul ts q)) =
           F.mul (F.add (sTermEval F env t) (spEval F env ts)) (spEval F env q)
    rw [spAdd_ev, spMulTerm_ev, spMul_ev F env ts q, rRight_distrib]

inductive SExpr where
  | nat (n : Nat)
  | mu
  | muCst (c : MuRing)
  | var (i : Nat)
  | add (a b : SExpr)
  | sub (a b : SExpr)
  | neg (a : SExpr)
  | mul (a b : SExpr)

def evalSExpr {R : Type} (F : OrderedF6Field R) (env : List R) : SExpr → R
  | .nat n => rNat F n
  | .mu => F.mu
  | .muCst c => evalMu F c
  | .var i => listNthR F env i
  | .add a b => F.add (evalSExpr F env a) (evalSExpr F env b)
  | .sub a b => rSub F (evalSExpr F env a) (evalSExpr F env b)
  | .neg a => F.neg (evalSExpr F env a)
  | .mul a b => F.mul (evalSExpr F env a) (evalSExpr F env b)

def spMuCst (c : MuRing) : List STerm :=
  spInsert ⟨0, [], c.c0⟩
    (spInsert ⟨1, [], c.c1⟩
      (spInsert ⟨2, [], c.c2⟩
        (spInsert ⟨3, [], c.c3⟩ [])))

theorem mu_layout_eq {R : Type} (F : OrderedF6Field R) (a0 a1 a2 a3 : R) :
    F.add (F.mul a0 (F.mul F.one F.one))
      (F.add (F.mul a1 (F.mul (F.mul F.mu F.one) F.one))
        (F.add (F.mul a2 (F.mul (F.mul F.mu (F.mul F.mu F.one)) F.one))
          (F.add (F.mul a3 (F.mul (F.mul F.mu (F.mul F.mu (F.mul F.mu F.one))) F.one)) F.zero))) =
    F.add (F.add a0 (F.mul a2 (rS2 F))) (F.mul (F.add a1 (F.mul a3 (rS2 F))) F.mu) := by
  unfold rS2
  rw [rAdd_zero, rMul_one, rMul_one, rMul_one, rMul_one, rMul_one, rMul_one,
      ← F.mul_assoc F.mu F.mu F.mu, ← F.mul_assoc a3 (F.mul F.mu F.mu) F.mu,
      ← F.add_assoc (F.mul a1 F.mu), F.add_comm (F.mul a1 F.mu) (F.mul a2 (F.mul F.mu F.mu)),
      F.add_assoc (F.mul a2 (F.mul F.mu F.mu)), ← F.add_assoc a0, ← rRight_distrib]

theorem spMuCst_ev {R : Type} (F : OrderedF6Field R) (env : List R) (c : MuRing) :
    spEval F env (spMuCst c) = evalMu F c := by
  unfold spMuCst
  rw [spInsert_ev, spInsert_ev, spInsert_ev, spInsert_ev]
  exact mu_layout_eq F (evalDiff F c.c0) (evalDiff F c.c1) (evalDiff F c.c2) (evalDiff F c.c3)

def compileSExpr : SExpr → List STerm
  | .nat 0 => []
  | .nat (n + 1) => [⟨0, [], dPos (n + 1)⟩]
  | .mu => [⟨1, [], dPos 1⟩]
  | .muCst c => spMuCst c
  | .var i => [⟨0, mVar i, dPos 1⟩]
  | .add a b => spAdd (compileSExpr a) (compileSExpr b)
  | .sub a b => spAdd (compileSExpr a) (spNeg (compileSExpr b))
  | .neg a => spNeg (compileSExpr a)
  | .mul a b => spMul (compileSExpr a) (compileSExpr b)

theorem compileSExpr_ev {R : Type} (F : OrderedF6Field R) (env : List R) :
    (e : SExpr) → spEval F env (compileSExpr e) = evalSExpr F env e
  | .nat 0 => rfl
  | .nat (n + 1) => by
    change F.add (F.mul (evalDiff F (dPos (n + 1))) (F.mul F.one F.one)) F.zero = rNat F (n + 1)
    rw [evalDiff_dPos, rMul_one, rMul_one, rAdd_zero]
  | .mu => by
    change F.add (F.mul (evalDiff F (dPos 1)) (F.mul (F.mul F.mu F.one) F.one)) F.zero = F.mu
    rw [evalDiff_dPos]; have h1 : rNat F 1 = F.one := rfl
    rw [h1, F.one_mul, rMul_one, rMul_one, rAdd_zero]
  | .muCst c => spMuCst_ev F env c
  | .var i => by
    change F.add (F.mul (evalDiff F (dPos 1)) (F.mul F.one (evalMonom F env (mVar i)))) F.zero = listNthR F env i
    rw [evalDiff_dPos]; have h1 : rNat F 1 = F.one := rfl
    rw [h1, F.one_mul, F.one_mul, rAdd_zero, evalMonom_mVar]
  | .add a b => by
    change spEval F env (spAdd (compileSExpr a) (compileSExpr b)) = F.add (evalSExpr F env a) (evalSExpr F env b)
    rw [spAdd_ev, compileSExpr_ev F env a, compileSExpr_ev F env b]
  | .sub a b => by
    change spEval F env (spAdd (compileSExpr a) (spNeg (compileSExpr b))) = F.add (evalSExpr F env a) (F.neg (evalSExpr F env b))
    rw [spAdd_ev, spNeg_ev, compileSExpr_ev F env a, compileSExpr_ev F env b]
  | .neg a => by
    change spEval F env (spNeg (compileSExpr a)) = F.neg (evalSExpr F env a)
    rw [spNeg_ev, compileSExpr_ev F env a]
  | .mul a b => by
    change spEval F env (spMul (compileSExpr a) (compileSExpr b)) = F.mul (evalSExpr F env a) (evalSExpr F env b)
    rw [spMul_ev, compileSExpr_ev F env a, compileSExpr_ev F env b]

def spIsNilN : List STerm → Nat
  | [] => 0
  | _ :: _ => 1

theorem spIsNilN_ev {R : Type} (F : OrderedF6Field R) (env : List R) :
    {p : List STerm} → spIsNilN p = 0 → spEval F env p = F.zero
  | [], _ => rfl
  | _ :: _, h => Nat.noConfusion h

theorem sPoly_eq {R : Type} (F : OrderedF6Field R) (env : List R) (e1 e2 : SExpr)
    (h : spIsNilN (compileSExpr (.sub e1 e2)) = 0) :
    evalSExpr F env e1 = evalSExpr F env e2 := by
  have h0 : evalSExpr F env (.sub e1 e2) = F.zero := by
    rw [← compileSExpr_ev F env (.sub e1 e2)]; exact spIsNilN_ev F env h
  exact (rSub_eq_zero_iff F).mp h0

/-! ### Reflective `NExpr` & `DExpr` Bridges (`UInt64 ↔ Nat ↔ DiffNat ↔ SExpr`) -/

inductive NExpr where
  | cst (n : Nat)
  | var (i : Nat)
  | add (a b : NExpr)
  | mul (a b : NExpr)

def listNthNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => listNthNat xs i

def evalNExpr (env : List Nat) : NExpr → Nat
  | .cst n => n
  | .var i => listNthNat env i
  | .add a b => evalNExpr env a + evalNExpr env b
  | .mul a b => evalNExpr env a * evalNExpr env b

def safeBoundNExpr (benv : List Nat) : NExpr → Nat
  | .cst n => n
  | .var i => listNthNat benv i
  | .add a b => safeBoundNExpr benv a + safeBoundNExpr benv b
  | .mul a b => (safeBoundNExpr benv a + safeBoundNExpr benv b) + safeBoundNExpr benv a * safeBoundNExpr benv b

def nExprToSExpr : NExpr → SExpr
  | .cst n => .nat n
  | .var i => .var i
  | .add a b => .add (nExprToSExpr a) (nExprToSExpr b)
  | .mul a b => .mul (nExprToSExpr a) (nExprToSExpr b)

def listNthU64Box : List UInt64 → Nat → UInt64 × Nat
  | [], _ => (0, 0)
  | x :: _, 0 => (x, 0)
  | _ :: xs, i + 1 => listNthU64Box xs i

def evalU64Box (uenv : List UInt64) : NExpr → UInt64 × Nat
  | .cst n => (UInt64.ofNat n, 0)
  | .var i => listNthU64Box uenv i
  | .add a b => ((evalU64Box uenv a).1 + (evalU64Box uenv b).1, 0)
  | .mul a b => ((evalU64Box uenv a).1 * (evalU64Box uenv b).1, 0)

theorem evalU64Box_toNat (uenv : List UInt64) (nenv benv : List Nat)
    (hval : ∀ i, (listNthU64Box uenv i).1.toNat = listNthNat nenv i)
    (hbnd : ∀ i, listNthNat nenv i ≤ listNthNat benv i) :
    (e : NExpr) → safeBoundNExpr benv e < W64 →
    (evalU64Box uenv e).1.toNat = evalNExpr nenv e ∧
    evalNExpr nenv e ≤ safeBoundNExpr benv e
  | .cst n, hlt => ⟨modSmall hlt, Nat.le_refl n⟩
  | .var i, _ => ⟨hval i, hbnd i⟩
  | .add a b, hlt => by
    have ha_lt : safeBoundNExpr benv a < W64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt
    have hb_lt : safeBoundNExpr benv b < W64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt
    have iha := evalU64Box_toNat uenv nenv benv hval hbnd a ha_lt
    have ihb := evalU64Box_toNat uenv nenv benv hval hbnd b hb_lt
    have hu := u64_add_bound (iha.1.symm ▸ iha.2) (ihb.1.symm ▸ ihb.2) hlt
    exact ⟨hu.1.trans (cong2 Nat.add iha.1 ihb.1), Nat.add_le_add iha.2 ihb.2⟩
  | .mul a b, hlt => by
    have hab_le : safeBoundNExpr benv a + safeBoundNExpr benv b ≤ safeBoundNExpr benv (.mul a b) :=
      Nat.le_add_right _ _
    have hmul_lt : safeBoundNExpr benv a * safeBoundNExpr benv b < W64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt
    have ha_lt : safeBoundNExpr benv a < W64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hab_le) hlt
    have hb_lt : safeBoundNExpr benv b < W64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hab_le) hlt
    have iha := evalU64Box_toNat uenv nenv benv hval hbnd a ha_lt
    have ihb := evalU64Box_toNat uenv nenv benv hval hbnd b hb_lt
    have hu := u64_mul_bound (iha.1.symm ▸ iha.2) (ihb.1.symm ▸ ihb.2) hmul_lt
    exact ⟨hu.1.trans (cong2 Nat.mul iha.1 ihb.1),
           Nat.le_trans (Nat.mul_le_mul iha.2 ihb.2) (Nat.le_add_left _ _)⟩

theorem u64Eq1_nExpr_iff (uenv : List UInt64) (nenv benv : List Nat)
    (hval : ∀ i, (listNthU64Box uenv i).1.toNat = listNthNat nenv i)
    (hbnd : ∀ i, listNthNat nenv i ≤ listNthNat benv i)
    (e1 e2 : NExpr)
    (hb1 : safeBoundNExpr benv e1 < W64)
    (hb2 : safeBoundNExpr benv e2 < W64) :
    u64Eq1 (evalU64Box uenv e1).1 (evalU64Box uenv e2).1 = 1 ↔
    evalNExpr nenv e1 = evalNExpr nenv e2 :=
  (u64Eq1_iff _ _).trans
    (by rw [(evalU64Box_toNat uenv nenv benv hval hbnd e1 hb1).1,
            (evalU64Box_toNat uenv nenv benv hval hbnd e2 hb2).1])

def mapRNat {R : Type} (F : OrderedF6Field R) : List Nat → List R
  | [] => []
  | x :: xs => rNat F x :: mapRNat F xs

theorem listNthR_mapRNat {R : Type} (F : OrderedF6Field R) :
    (env : List Nat) → (i : Nat) → listNthR F (mapRNat F env) i = rNat F (listNthNat env i)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => listNthR_mapRNat F xs i

theorem rNat_evalNExpr {R : Type} (F : OrderedF6Field R) (env : List Nat) :
    (e : NExpr) → rNat F (evalNExpr env e) = evalSExpr F (mapRNat F env) (nExprToSExpr e)
  | .cst _ => rfl
  | .var i => (listNthR_mapRNat F env i).symm
  | .add a b => (rNat_add F _ _).trans (cong2 F.add (rNat_evalNExpr F env a) (rNat_evalNExpr F env b))
  | .mul a b => (rNat_mul F _ _).trans (cong2 F.mul (rNat_evalNExpr F env a) (rNat_evalNExpr F env b))

inductive DExpr where
  | dvar (i : Nat)
  | bvar (i b : Nat)
  | add (a b : DExpr)
  | neg (a : DExpr)
  | scale (k : Nat) (a : DExpr)
  | mul (a b : DExpr)

def listNthDiff : List DiffNat → Nat → DiffNat
  | [], _ => dZero
  | x :: _, 0 => x
  | _ :: xs, i + 1 => listNthDiff xs i

def mapEvalDiff {R : Type} (F : OrderedF6Field R) : List DiffNat → List R
  | [] => []
  | x :: xs => evalDiff F x :: mapEvalDiff F xs

theorem listNthR_mapEvalDiff {R : Type} (F : OrderedF6Field R) :
    (env : List DiffNat) → (i : Nat) → listNthR F (mapEvalDiff F env) i = evalDiff F (listNthDiff env i)
  | [], _ => (evalDiff_zero F).symm
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => listNthR_mapEvalDiff F xs i

def evalDExprD (denv : List DiffNat) : DExpr → DiffNat
  | .dvar i => listNthDiff denv i
  | .bvar _ _ => dZero
  | .add a b => dAddP (evalDExprD denv a) (evalDExprD denv b)
  | .neg a => dNegP (evalDExprD denv a)
  | .scale k a => dScaleP k (evalDExprD denv a)
  | .mul a b => dMulP (evalDExprD denv a) (evalDExprD denv b)

def dExprToSExprD : DExpr → SExpr
  | .dvar i => .var i
  | .bvar _ _ => .nat 0
  | .add a b => .add (dExprToSExprD a) (dExprToSExprD b)
  | .neg a => .neg (dExprToSExprD a)
  | .scale k a => .mul (.nat k) (dExprToSExprD a)
  | .mul a b => .mul (dExprToSExprD a) (dExprToSExprD b)

theorem evalDiff_dExprD {R : Type} (F : OrderedF6Field R) (denv : List DiffNat) :
    (e : DExpr) → evalDiff F (evalDExprD denv e) = evalSExpr F (mapEvalDiff F denv) (dExprToSExprD e)
  | .dvar i => (listNthR_mapEvalDiff F denv i).symm
  | .bvar _ _ => evalDiff_zero F
  | .add a b => (evalDiff_dAddP F _ _).trans (cong2 F.add (evalDiff_dExprD F denv a) (evalDiff_dExprD F denv b))
  | .neg a => (evalDiff_dNegP F _).trans (congrArg F.neg (evalDiff_dExprD F denv a))
  | .scale k a => (evalDiff_dScaleP F k _).trans (cong2 F.mul rfl (evalDiff_dExprD F denv a))
  | .mul a b => (evalDiff_dMulP F _ _).trans (cong2 F.mul (evalDiff_dExprD F denv a) (evalDiff_dExprD F denv b))

def evalDExprN (nenv : List Nat) : DExpr → DiffNat
  | .dvar _ => dZero
  | .bvar i b => ⟨listNthNat nenv i, b⟩
  | .add a b => dAddP (evalDExprN nenv a) (evalDExprN nenv b)
  | .neg a => dNegP (evalDExprN nenv a)
  | .scale k a => dScaleP k (evalDExprN nenv a)
  | .mul a b => dMulP (evalDExprN nenv a) (evalDExprN nenv b)

def dExprToSExprN : DExpr → SExpr
  | .dvar _ => .nat 0
  | .bvar i b => .sub (.var i) (.nat b)
  | .add a b => .add (dExprToSExprN a) (dExprToSExprN b)
  | .neg a => .neg (dExprToSExprN a)
  | .scale k a => .mul (.nat k) (dExprToSExprN a)
  | .mul a b => .mul (dExprToSExprN a) (dExprToSExprN b)

theorem evalDiff_dExprN {R : Type} (F : OrderedF6Field R) (nenv : List Nat) :
    (e : DExpr) → evalDiff F (evalDExprN nenv e) = evalSExpr F (mapRNat F nenv) (dExprToSExprN e)
  | .dvar _ => evalDiff_zero F
  | .bvar i b => by
    change rSub F (rNat F (listNthNat nenv i)) (rNat F b) = rSub F (listNthR F (mapRNat F nenv) i) (rNat F b)
    rw [listNthR_mapRNat]
  | .add a b => (evalDiff_dAddP F _ _).trans (cong2 F.add (evalDiff_dExprN F nenv a) (evalDiff_dExprN F nenv b))
  | .neg a => (evalDiff_dNegP F _).trans (congrArg F.neg (evalDiff_dExprN F nenv a))
  | .scale k a => (evalDiff_dScaleP F k _).trans (cong2 F.mul rfl (evalDiff_dExprN F nenv a))
  | .mul a b => (evalDiff_dMulP F _ _).trans (cong2 F.mul (evalDiff_dExprN F nenv a) (evalDiff_dExprN F nenv b))

def muSExpr (s0 s1 s2 s3 : SExpr) : SExpr :=
  .add (.add s0 (.mul s2 (.mul .mu .mu))) (.mul (.add s1 (.mul s3 (.mul .mu .mu))) .mu)

theorem evalMu_eq_sExpr {R : Type} (F : OrderedF6Field R) (env : List R)
    (a0 a1 a2 a3 : R) (s0 s1 s2 s3 : SExpr)
    (h0 : a0 = evalSExpr F env s0) (h1 : a1 = evalSExpr F env s1)
    (h2 : a2 = evalSExpr F env s2) (h3 : a3 = evalSExpr F env s3) :
    F.add (F.add a0 (F.mul a2 (rS2 F))) (F.mul (F.add a1 (F.mul a3 (rS2 F))) F.mu) =
    evalSExpr F env (muSExpr s0 s1 s2 s3) := by
  rw [h0, h1, h2, h3]; rfl

theorem evalMu_mul {R : Type} (F : OrderedF6Field R) (x y : MuRing) :
    evalMu F (muMulP x y) = F.mul (evalMu F x) (evalMu F y) := by
  cases x with | mk a0 a1 a2 a3 =>
  cases y with | mk b0 b1 b2 b3 =>
  let denv : List DiffNat := [a0, a1, a2, a3, b0, b1, b2, b3]
  have hL : evalMu F (muMulP ⟨a0,a1,a2,a3⟩ ⟨b0,b1,b2,b3⟩) =
            evalSExpr F (mapEvalDiff F denv)
              (muSExpr (dExprToSExprD (.add (.mul (.dvar 0) (.dvar 4)) (.scale 12 (.add (.add (.mul (.dvar 1) (.dvar 7)) (.mul (.dvar 2) (.dvar 6))) (.mul (.dvar 3) (.dvar 5))))))
                       (dExprToSExprD (.add (.add (.mul (.dvar 0) (.dvar 5)) (.mul (.dvar 1) (.dvar 4))) (.scale 12 (.add (.mul (.dvar 2) (.dvar 7)) (.mul (.dvar 3) (.dvar 6))))))
                       (dExprToSExprD (.add (.add (.add (.mul (.dvar 0) (.dvar 6)) (.mul (.dvar 1) (.dvar 5))) (.mul (.dvar 2) (.dvar 4))) (.scale 12 (.mul (.dvar 3) (.dvar 7)))))
                       (dExprToSExprD (.add (.add (.mul (.dvar 0) (.dvar 7)) (.mul (.dvar 1) (.dvar 6))) (.add (.mul (.dvar 2) (.dvar 5)) (.mul (.dvar 3) (.dvar 4)))))) :=
    evalMu_eq_sExpr F (mapEvalDiff F denv) _ _ _ _ _ _ _ _
      (evalDiff_dExprD F denv (.add (.mul (.dvar 0) (.dvar 4)) (.scale 12 (.add (.add (.mul (.dvar 1) (.dvar 7)) (.mul (.dvar 2) (.dvar 6))) (.mul (.dvar 3) (.dvar 5))))))
      (evalDiff_dExprD F denv (.add (.add (.mul (.dvar 0) (.dvar 5)) (.mul (.dvar 1) (.dvar 4))) (.scale 12 (.add (.mul (.dvar 2) (.dvar 7)) (.mul (.dvar 3) (.dvar 6))))))
      (evalDiff_dExprD F denv (.add (.add (.add (.mul (.dvar 0) (.dvar 6)) (.mul (.dvar 1) (.dvar 5))) (.mul (.dvar 2) (.dvar 4))) (.scale 12 (.mul (.dvar 3) (.dvar 7)))))
      (evalDiff_dExprD F denv (.add (.add (.mul (.dvar 0) (.dvar 7)) (.mul (.dvar 1) (.dvar 6))) (.add (.mul (.dvar 2) (.dvar 5)) (.mul (.dvar 3) (.dvar 4)))))
  have hR : F.mul (evalMu F ⟨a0,a1,a2,a3⟩) (evalMu F ⟨b0,b1,b2,b3⟩) =
            evalSExpr F (mapEvalDiff F denv) (.mul (muSExpr (.var 0) (.var 1) (.var 2) (.var 3))
                                                   (muSExpr (.var 4) (.var 5) (.var 6) (.var 7))) :=
    cong2 F.mul (evalMu_eq_sExpr F (mapEvalDiff F denv) _ _ _ _ (.var 0) (.var 1) (.var 2) (.var 3) rfl rfl rfl rfl)
                (evalMu_eq_sExpr F (mapEvalDiff F denv) _ _ _ _ (.var 4) (.var 5) (.var 6) (.var 7) rfl rfl rfl rfl)
  rw [hL, hR]
  exact sPoly_eq F (mapEvalDiff F denv)
    (muSExpr (dExprToSExprD (.add (.mul (.dvar 0) (.dvar 4)) (.scale 12 (.add (.add (.mul (.dvar 1) (.dvar 7)) (.mul (.dvar 2) (.dvar 6))) (.mul (.dvar 3) (.dvar 5))))))
             (dExprToSExprD (.add (.add (.mul (.dvar 0) (.dvar 5)) (.mul (.dvar 1) (.dvar 4))) (.scale 12 (.add (.mul (.dvar 2) (.dvar 7)) (.mul (.dvar 3) (.dvar 6))))))
             (dExprToSExprD (.add (.add (.add (.mul (.dvar 0) (.dvar 6)) (.mul (.dvar 1) (.dvar 5))) (.mul (.dvar 2) (.dvar 4))) (.scale 12 (.mul (.dvar 3) (.dvar 7)))))
             (dExprToSExprD (.add (.add (.mul (.dvar 0) (.dvar 7)) (.mul (.dvar 1) (.dvar 6))) (.add (.mul (.dvar 2) (.dvar 5)) (.mul (.dvar 3) (.dvar 4))))))
    (.mul (muSExpr (.var 0) (.var 1) (.var 2) (.var 3))
          (muSExpr (.var 4) (.var 5) (.var 6) (.var 7))) rfl

/-! ### Exact Injectivity of `evalMu : Z[mu]/(mu^4 - 12) → R` (Zero-Banned-Lemma 3-State Mod-3 Descent) -/

theorem natAddMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, natMulAdd, Nat.mul_comm c a, Nat.mul_comm c b]

theorem natMulAssoc (a b : Nat) : (c : Nat) → (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    change (a * b) * c + a * b = a * (b * c + b)
    rw [natMulAssoc a b c, natMulAdd]

def step3 : Nat → Nat | 0 => 1 | 1 => 2 | _ + 2 => 0

def mod3 : Nat → Nat
  | 0 => 0
  | n + 1 => step3 (mod3 n)

def div3 : Nat → Nat
  | 0 => 0
  | n + 1 => match mod3 n with | 0 => div3 n | 1 => div3 n | _ + 2 => div3 n + 1

theorem mod3_lt3 : (n : Nat) → mod3 n = 0 ∨ mod3 n = 1 ∨ mod3 n = 2
  | 0 => Or.inl rfl
  | n + 1 =>
    match mod3_lt3 n with
    | Or.inl h0 => Or.inr (Or.inl (by change step3 (mod3 n) = 1; rw [h0]; rfl))
    | Or.inr (Or.inl h1) => Or.inr (Or.inr (by change step3 (mod3 n) = 2; rw [h1]; rfl))
    | Or.inr (Or.inr h2) => Or.inl (by change step3 (mod3 n) = 0; rw [h2]; rfl)

theorem div3_mod3_eq : (n : Nat) → 3 * div3 n + mod3 n = n
  | 0 => rfl
  | n + 1 => by
    have ih := div3_mod3_eq n
    change 3 * (match mod3 n with | 0 => div3 n | 1 => div3 n | _ + 2 => div3 n + 1) + step3 (mod3 n) = n + 1
    match mod3_lt3 n with
    | Or.inl h0 =>
      rw [h0] at ih ⊢; rw [Nat.add_zero] at ih; exact congrArg Nat.succ ih
    | Or.inr (Or.inl h1) =>
      rw [h1] at ih ⊢; exact congrArg Nat.succ ih
    | Or.inr (Or.inr h2) =>
      rw [h2] at ih ⊢
      change 3 * (div3 n + 1) + 0 = n + 1
      rw [Nat.add_zero, natMulAdd 3 (div3 n) 1]
      exact congrArg Nat.succ ih

theorem mod3_add (a : Nat) : (b : Nat) → mod3 (a + b) = mod3 (mod3 a + b)
  | 0 => by
    match mod3_lt3 a with
    | Or.inl h0 => rw [Nat.add_zero, Nat.add_zero, h0]; rfl
    | Or.inr (Or.inl h1) => rw [Nat.add_zero, Nat.add_zero, h1]; rfl
    | Or.inr (Or.inr h2) => rw [Nat.add_zero, Nat.add_zero, h2]; rfl
  | b + 1 => by
    change step3 (mod3 (a + b)) = step3 (mod3 (mod3 a + b))
    rw [mod3_add a b]

theorem mod3_mul_left (a : Nat) : (b : Nat) → mod3 (a * b) = mod3 (mod3 a * b)
  | 0 => rfl
  | b + 1 => by
    change mod3 (a * b + a) = mod3 (mod3 a * b + mod3 a)
    rw [mod3_add (a * b) a, mod3_mul_left a b, Nat.add_comm (mod3 (mod3 a * b)) a,
        mod3_add a (mod3 (mod3 a * b)), Nat.add_comm (mod3 a) (mod3 (mod3 a * b)),
        ← mod3_add (mod3 a * b) (mod3 a)]

theorem mod3_three_mul : (k : Nat) → mod3 (3 * k) = 0
  | 0 => rfl
  | k + 1 => by
    have h : 3 * (k + 1) = 3 * k + 3 := natMulAdd 3 k 1
    rw [h, mod3_add, mod3_three_mul k]; rfl

theorem mod3_sq_eq_zero (n : Nat) (h : mod3 (n * n) = 0) : mod3 n = 0 := by
  have hmul : mod3 (n * n) = mod3 (mod3 n * mod3 n) := by
    rw [mod3_mul_left n n, Nat.mul_comm (mod3 n) n, mod3_mul_left n (mod3 n), Nat.mul_comm]
  rw [hmul] at h
  match mod3_lt3 n with
  | Or.inl h0 => exact h0
  | Or.inr (Or.inl h1) => rw [h1] at h; exact Nat.noConfusion h
  | Or.inr (Or.inr h2) => rw [h2] at h; exact Nat.noConfusion h

theorem natMulLeftCancel3 : (a b : Nat) → 3 * a = 3 * b → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Nat.noConfusion h
  | _ + 1, 0, h => Nat.noConfusion h
  | a + 1, b + 1, h => by
    rw [natMulAdd 3 a 1, natMulAdd 3 b 1] at h
    exact congrArg Nat.succ (natMulLeftCancel3 a b (natAddRightCancel 3 _ _ h))

theorem sq_eq_three_sq_zero : (s p q : Nat) → p + q ≤ s → p * p = 3 * (q * q) → p = 0 ∧ q = 0
  | 0, p, q, hle, _ => by
    cases p with
    | zero => cases q with | zero => exact ⟨rfl, rfl⟩ | succ _ => exact False.elim (Nat.not_lt_zero _ hle)
    | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_trans (Nat.le_add_right _ _) hle)))
  | s + 1, p, q, hle, heq => by
    cases p with
    | zero =>
      cases q with
      | zero => exact ⟨rfl, rfl⟩
      | succ q1 =>
        have hpos : (q1 + 1) * (q1 + 1) = (q1 + 1) * q1 + q1 + 1 := rfl
        have hr : 3 * ((q1 + 1) * (q1 + 1)) = 3 * ((q1 + 1) * q1 + q1) + 3 := by
          rw [hpos, natMulAdd 3 ((q1 + 1) * q1 + q1) 1]
        rw [Nat.mul_zero, hr] at heq; exact Nat.noConfusion heq
    | succ p1 =>
      have hmp : mod3 ((p1 + 1) * (p1 + 1)) = 0 := by rw [heq]; exact mod3_three_mul (q * q)
      have hp0 : mod3 (p1 + 1) = 0 := mod3_sq_eq_zero (p1 + 1) hmp
      let kp := div3 (p1 + 1)
      have hpeq : p1 + 1 = 3 * kp := by have hd := div3_mod3_eq (p1 + 1); rw [hp0, Nat.add_zero] at hd; exact hd.symm
      have hkp_pos : 1 ≤ kp := by
        cases hkp : kp with
        | zero => rw [hkp] at hpeq; exact Nat.noConfusion hpeq
        | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
      have tri_sq : ∀ x : Nat, (3 * x) * (3 * x) = 3 * (3 * (x * x)) := fun x => by
        rw [natMulAssoc 3 x (3 * x), Nat.mul_comm x (3 * x), natMulAssoc 3 x x]
      have hqq : q * q = 3 * (kp * kp) := by
        have h9 : 3 * (3 * (kp * kp)) = 3 * (q * q) := by rw [← tri_sq kp, ← hpeq, heq]
        exact (natMulLeftCancel3 _ _ h9).symm
      have hq0 : mod3 q = 0 := mod3_sq_eq_zero q (by rw [hqq]; exact mod3_three_mul (kp * kp))
      let kq := div3 q
      have hqeq : q = 3 * kq := by have hd := div3_mod3_eq q; rw [hq0, Nat.add_zero] at hd; exact hd.symm
      have hkpkq : kp * kp = 3 * (kq * kq) := by
        have h9 : 3 * (3 * (kq * kq)) = 3 * (kp * kp) := by rw [← tri_sq kq, ← hqeq, hqq]
        exact (natMulLeftCancel3 _ _ h9).symm
      have hsmaller : kp + kq ≤ s := by
        have h3 : 3 * (kp + kq) ≤ s + 1 := by rw [natMulAdd, ← hpeq, ← hqeq]; exact hle
        have hlt : kp + kq < 3 * (kp + kq) := by
          let t := kp + kq
          have h1 : 1 ≤ t := Nat.le_trans hkp_pos (Nat.le_add_right kp kq)
          have h2 : t + 1 ≤ t + (t + t) := Nat.add_le_add_left (Nat.le_trans h1 (Nat.le_add_right t t)) t
          have h3eq : 3 * t = t + (t + t) := by
            have s2 : 2 * t = t + t := by rw [Nat.mul_comm 2 t]; change t * 1 + t = t + t; rw [Nat.mul_one]
            have s3 : 3 * t = 2 * t + t := by rw [Nat.mul_comm 3 t]; change t * 2 + t = 2 * t + t; rw [Nat.mul_comm t 2]
            rw [s3, s2, Nat.add_assoc]
          rw [h3eq]; exact h2
        exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt h3)
      have ⟨hk0, _⟩ := sq_eq_three_sq_zero s kp kq hsmaller hkpkq
      rw [hk0] at hkp_pos; exact False.elim (Nat.not_lt_zero 0 hkp_pos)

theorem diff_sq_eq_12_sq_zero {R : Type} (F : OrderedF6Field R) {a b : DiffNat}
    (h : F.mul (evalDiff F a) (evalDiff F a) = F.mul (rNat F 12) (F.mul (evalDiff F b) (evalDiff F b))) :
    diffEq a dZero ∧ diffEq b dZero := by
  have hd : diffEq (dMulP a a) (dScaleP 12 (dMulP b b)) := by
    apply (evalDiff_eq_iff F).mp
    rw [evalDiff_dMulP, evalDiff_dScaleP, evalDiff_dMulP]; exact h
  have expand_sq_diff : ∀ u m : Nat, (u + m) * (u + m) + u * u = m * m + ((u + m) * u + u * (u + m)) := fun u m => by
    rw [natMulAdd (u + m) u m, natAddMul u m m,
        Nat.add_assoc ((u + m) * u) (u * m + m * m) (u * u),
        Nat.add_comm (u * m) (m * m),
        Nat.add_assoc (m * m) (u * m) (u * u),
        ← natMulAdd u m u, Nat.add_comm m u,
        ← Nat.add_assoc ((u + m) * u) (m * m) (u * (u + m)),
        Nat.add_comm ((u + m) * u) (m * m),
        Nat.add_assoc (m * m)]
  have nat_abs_sq : ∀ x : DiffNat, ∃ m : Nat, (x.pos = x.neg + m ∨ x.neg = x.pos + m) ∧
      diffEq (dMulP x x) (dPos (m * m)) := fun ⟨xp, xn⟩ =>
    match natDiff_exists xp xn with
    | Or.inl ⟨m, hxp⟩ =>
      ⟨m, Or.inl hxp, by
        unfold diffEq dMulP dPos; dsimp only; rw [Nat.add_zero, hxp]; exact expand_sq_diff xn m⟩
    | Or.inr ⟨m, hxn⟩ =>
      ⟨m, Or.inr hxn, by
        unfold diffEq dMulP dPos; dsimp only; rw [Nat.add_zero, hxn, Nat.add_comm (xp * xp),
            Nat.add_comm (xp * (xp + m)) ((xp + m) * xp)]; exact expand_sq_diff xp m⟩
  let ⟨ma, hma_sign, hma_sq⟩ := nat_abs_sq a
  let ⟨mb, hmb_sign, hmb_sq⟩ := nat_abs_sq b
  have h12 : ma * ma = 3 * ((2 * mb) * (2 * mb)) := by
    have he1 : evalDiff F (dPos (ma * ma)) = evalDiff F (dScaleP 12 (dPos (mb * mb))) := by
      rw [← evalDiff_congr F hma_sq, evalDiff_congr F hd, evalDiff_dScaleP, evalDiff_dScaleP, evalDiff_congr F hmb_sq]
    have he2 : diffEq (dPos (ma * ma)) (dScaleP 12 (dPos (mb * mb))) := (evalDiff_eq_iff F).mp he1
    unfold diffEq dPos dScaleP at he2; dsimp only at he2
    have hz12 : 12 * 0 = 0 := rfl
    rw [hz12, Nat.add_zero, Nat.add_zero] at he2
    have h4 : 12 * (mb * mb) = 3 * ((2 * mb) * (2 * mb)) := by
      have s2 : (2 * mb) * (2 * mb) = 4 * (mb * mb) := by
        rw [natMulAssoc 2 mb (2 * mb), Nat.mul_comm mb (2 * mb), natMulAssoc 2 mb mb, ← natMulAssoc 2 2]
      rw [s2, ← natMulAssoc 3 4]
    rw [← h4]; exact he2
  have ⟨hma0, h2mb0⟩ := sq_eq_three_sq_zero (ma + 2 * mb) ma (2 * mb) (Nat.le_refl _) h12
  have hmb0 : mb = 0 := match mb with | 0 => rfl | _ + 1 => Nat.noConfusion h2mb0
  have ha0 : diffEq a dZero := by
    unfold diffEq dZero; dsimp only; rw [Nat.add_zero, Nat.zero_add]
    cases hma_sign with | inl h1 => rw [hma0, Nat.add_zero] at h1; exact h1 | inr h2 => rw [hma0, Nat.add_zero] at h2; exact h2.symm
  have hb0 : diffEq b dZero := by
    unfold diffEq dZero; dsimp only; rw [Nat.add_zero, Nat.zero_add]
    cases hmb_sign with | inl h1 => rw [hmb0, Nat.add_zero] at h1; exact h1 | inr h2 => rw [hmb0, Nat.add_zero] at h2; exact h2.symm
  exact ⟨ha0, hb0⟩

theorem muNormConj_identities {R : Type} (F : OrderedF6Field R) (x : MuRing) :
    let xConj : MuRing := ⟨x.c0, dNegP x.c1, x.c2, dNegP x.c3⟩
    let a0 := evalDiff F x.c0; let a1 := evalDiff F x.c1
    let a2 := evalDiff F x.c2; let a3 := evalDiff F x.c3
    evalDiff F (muMulP x xConj).c1 = F.zero ∧
    evalDiff F (muMulP x xConj).c3 = F.zero ∧
    evalDiff F (muMulP x xConj).c0 =
      rSub F (F.add (F.mul a0 a0) (F.mul (rNat F 12) (F.mul a2 a2))) (F.mul (rNat F 24) (F.mul a1 a3)) ∧
    evalDiff F (muMulP x xConj).c2 =
      rSub F (F.mul (rNat F 2) (F.mul a0 a2)) (F.add (F.mul a1 a1) (F.mul (rNat F 12) (F.mul a3 a3))) := by
  dsimp only
  let denv : List DiffNat := [x.c0, x.c1, x.c2, x.c3]
  exact ⟨(evalDiff_dExprD F denv (.add (.add (.mul (.dvar 0) (.neg (.dvar 1))) (.mul (.dvar 1) (.dvar 0))) (.scale 12 (.add (.mul (.dvar 2) (.neg (.dvar 3))) (.mul (.dvar 3) (.dvar 2)))))).trans
           (sPoly_eq F (mapEvalDiff F denv) (dExprToSExprD (.add (.add (.mul (.dvar 0) (.neg (.dvar 1))) (.mul (.dvar 1) (.dvar 0))) (.scale 12 (.add (.mul (.dvar 2) (.neg (.dvar 3))) (.mul (.dvar 3) (.dvar 2)))))) (.nat 0) rfl),
         (evalDiff_dExprD F denv (.add (.add (.mul (.dvar 0) (.neg (.dvar 3))) (.mul (.dvar 1) (.dvar 2))) (.add (.mul (.dvar 2) (.neg (.dvar 1))) (.mul (.dvar 3) (.dvar 0))))).trans
           (sPoly_eq F (mapEvalDiff F denv) (dExprToSExprD (.add (.add (.mul (.dvar 0) (.neg (.dvar 3))) (.mul (.dvar 1) (.dvar 2))) (.add (.mul (.dvar 2) (.neg (.dvar 1))) (.mul (.dvar 3) (.dvar 0))))) (.nat 0) rfl),
         (evalDiff_dExprD F denv (.add (.mul (.dvar 0) (.dvar 0)) (.scale 12 (.add (.add (.mul (.dvar 1) (.neg (.dvar 3))) (.mul (.dvar 2) (.dvar 2))) (.mul (.dvar 3) (.neg (.dvar 1))))))).trans
           (sPoly_eq F (mapEvalDiff F denv) (dExprToSExprD (.add (.mul (.dvar 0) (.dvar 0)) (.scale 12 (.add (.add (.mul (.dvar 1) (.neg (.dvar 3))) (.mul (.dvar 2) (.dvar 2))) (.mul (.dvar 3) (.neg (.dvar 1)))))))
             (.sub (.add (.mul (.var 0) (.var 0)) (.mul (.nat 12) (.mul (.var 2) (.var 2)))) (.mul (.nat 24) (.mul (.var 1) (.var 3)))) rfl),
         (evalDiff_dExprD F denv (.add (.add (.add (.mul (.dvar 0) (.dvar 2)) (.mul (.dvar 1) (.neg (.dvar 1)))) (.mul (.dvar 2) (.dvar 0))) (.scale 12 (.mul (.dvar 3) (.neg (.dvar 3)))))).trans
           (sPoly_eq F (mapEvalDiff F denv) (dExprToSExprD (.add (.add (.add (.mul (.dvar 0) (.dvar 2)) (.mul (.dvar 1) (.neg (.dvar 1)))) (.mul (.dvar 2) (.dvar 0))) (.scale 12 (.mul (.dvar 3) (.neg (.dvar 3))))))
             (.sub (.mul (.nat 2) (.mul (.var 0) (.var 2))) (.add (.mul (.var 1) (.var 1)) (.mul (.nat 12) (.mul (.var 3) (.var 3))))) rfl)⟩

theorem evalMu_eq_zero_iff {R : Type} (F : OrderedF6Field R) (x : MuRing) :
    evalMu F x = F.zero → muEq x muZero := fun hx => by
  let a0 := evalDiff F x.c0; let a1 := evalDiff F x.c1; let a2 := evalDiff F x.c2; let a3 := evalDiff F x.c3
  let xConj : MuRing := ⟨x.c0, dNegP x.c1, x.c2, dNegP x.c3⟩
  have hprod0 : evalMu F (muMulP x xConj) = F.zero := by rw [evalMu_mul, hx, rZero_mul]
  have ⟨hc1_0, hc3_0, hu_poly, hv_poly⟩ := muNormConj_identities F x
  let uDiff := (muMulP x xConj).c0
  let vDiff := (muMulP x xConj).c2
  have huv0 : F.add (evalDiff F uDiff) (F.mul (evalDiff F vDiff) (rS2 F)) = F.zero := by
    unfold evalMu at hprod0
    rw [hc1_0, hc3_0, rZero_mul, F.zero_add, rZero_mul, rAdd_zero] at hprod0
    exact hprod0
  have hu2_12v2 : F.mul (evalDiff F uDiff) (evalDiff F uDiff) =
                  F.mul (rNat F 12) (F.mul (evalDiff F vDiff) (evalDiff F vDiff)) := by
    have hmul_conj : F.mul (F.add (evalDiff F uDiff) (F.mul (evalDiff F vDiff) (rS2 F)))
                           (rSub F (evalDiff F uDiff) (F.mul (evalDiff F vDiff) (rS2 F))) = F.zero := by
      rw [huv0, rZero_mul]
    have hexp : F.mul (F.add (evalDiff F uDiff) (F.mul (evalDiff F vDiff) (rS2 F)))
                      (rSub F (evalDiff F uDiff) (F.mul (evalDiff F vDiff) (rS2 F))) =
                rSub F (F.mul (evalDiff F uDiff) (evalDiff F uDiff))
                       (F.mul (rNat F 12) (F.mul (evalDiff F vDiff) (evalDiff F vDiff))) :=
      sPoly_eq F [evalDiff F uDiff, evalDiff F vDiff]
        (.mul (.add (.var 0) (.mul (.var 1) (.mul .mu .mu)))
              (.sub (.var 0) (.mul (.var 1) (.mul .mu .mu))))
        (.sub (.mul (.var 0) (.var 0)) (.mul (.nat 12) (.mul (.var 1) (.var 1)))) rfl
    rw [hexp] at hmul_conj
    exact (rSub_eq_zero_iff F).mp hmul_conj
  have ⟨hu0_d, hv0_d⟩ := diff_sq_eq_12_sq_zero F hu2_12v2
  have huR : evalDiff F uDiff = F.zero := (evalDiff_congr F hu0_d).trans (evalDiff_zero F)
  have hvR : evalDiff F vDiff = F.zero := (evalDiff_congr F hv0_d).trans (evalDiff_zero F)
  let X := rSub F (F.mul a0 a0) (F.mul (rNat F 12) (F.mul a2 a2))
  let Y := F.mul (rS2 F) (rSub F (F.mul a1 a1) (F.mul (rNat F 12) (F.mul a3 a3)))
  have hXY : F.add (F.mul X X) (F.mul Y Y) = F.zero := by
    have hid := sPoly_eq F [a0, a1, a2, a3]
      (.add (.mul (.sub (.mul (.var 0) (.var 0)) (.mul (.nat 12) (.mul (.var 2) (.var 2))))
                  (.sub (.mul (.var 0) (.var 0)) (.mul (.nat 12) (.mul (.var 2) (.var 2)))))
            (.mul (.mul (.mul .mu .mu) (.sub (.mul (.var 1) (.var 1)) (.mul (.nat 12) (.mul (.var 3) (.var 3)))))
                  (.mul (.mul .mu .mu) (.sub (.mul (.var 1) (.var 1)) (.mul (.nat 12) (.mul (.var 3) (.var 3)))))))
      (.sub (.mul (.sub (.add (.mul (.var 0) (.var 0)) (.mul (.nat 12) (.mul (.var 2) (.var 2)))) (.mul (.nat 24) (.mul (.var 1) (.var 3))))
                  (.add (.add (.mul (.var 0) (.var 0)) (.mul (.nat 12) (.mul (.var 2) (.var 2)))) (.mul (.nat 24) (.mul (.var 1) (.var 3)))))
            (.mul (.nat 12)
                  (.mul (.sub (.mul (.nat 2) (.mul (.var 0) (.var 2))) (.add (.mul (.var 1) (.var 1)) (.mul (.nat 12) (.mul (.var 3) (.var 3)))))
                        (.add (.mul (.nat 2) (.mul (.var 0) (.var 2))) (.add (.mul (.var 1) (.var 1)) (.mul (.nat 12) (.mul (.var 3) (.var 3)))))))) rfl
    change F.add (F.mul X X) (F.mul Y Y) =
           rSub F (F.mul (evalSExpr F [a0, a1, a2, a3] (.sub (.add (.mul (.var 0) (.var 0)) (.mul (.nat 12) (.mul (.var 2) (.var 2)))) (.mul (.nat 24) (.mul (.var 1) (.var 3)))))
                         (evalSExpr F [a0, a1, a2, a3] (.add (.add (.mul (.var 0) (.var 0)) (.mul (.nat 12) (.mul (.var 2) (.var 2)))) (.mul (.nat 24) (.mul (.var 1) (.var 3))))))
                  (F.mul (rNat F 12)
                         (F.mul (evalSExpr F [a0, a1, a2, a3] (.sub (.mul (.nat 2) (.mul (.var 0) (.var 2))) (.add (.mul (.var 1) (.var 1)) (.mul (.nat 12) (.mul (.var 3) (.var 3))))))
                                (evalSExpr F [a0, a1, a2, a3] (.add (.mul (.nat 2) (.mul (.var 0) (.var 2))) (.add (.mul (.var 1) (.var 1)) (.mul (.nat 12) (.mul (.var 3) (.var 3)))))))) at hid
    have huE : evalSExpr F [a0, a1, a2, a3] (.sub (.add (.mul (.var 0) (.var 0)) (.mul (.nat 12) (.mul (.var 2) (.var 2)))) (.mul (.nat 24) (.mul (.var 1) (.var 3)))) = F.zero := hu_poly.symm.trans huR
    have hvE : evalSExpr F [a0, a1, a2, a3] (.sub (.mul (.nat 2) (.mul (.var 0) (.var 2))) (.add (.mul (.var 1) (.var 1)) (.mul (.nat 12) (.mul (.var 3) (.var 3))))) = F.zero := hv_poly.symm.trans hvR
    rw [huE, hvE, rZero_mul, rZero_mul, rMul_zero] at hid
    exact hid.trans (F.add_neg F.zero)
  have ⟨hX0, hY0⟩ := rSum_sq_eq_zero F hXY
  have hs2_ne : rS2 F ≠ F.zero := rPos_ne_zero F (F.pos_mul F.pos_mu F.pos_mu)
  have hY0' : rSub F (F.mul a1 a1) (F.mul (rNat F 12) (F.mul a3 a3)) = F.zero :=
    match rMul_eq_zero F hY0 with
    | Or.inl h1 => False.elim (hs2_ne h1)
    | Or.inr h2 => h2
  have ⟨hc0, hc2⟩ := diff_sq_eq_12_sq_zero F ((rSub_eq_zero_iff F).mp hX0)
  have ⟨hc1, hc3⟩ := diff_sq_eq_12_sq_zero F ((rSub_eq_zero_iff F).mp hY0')
  exact ⟨hc0, hc1, hc2, hc3⟩

theorem evalMu_inj {R : Type} (F : OrderedF6Field R) {x y : MuRing}
    (h : evalMu F x = evalMu F y) : muEq x y := by
  have h0 : evalMu F (muAddP x (muNegP y)) = F.zero := by
    rw [evalMu_add, evalMu_neg, h, F.add_neg]
  have hm := evalMu_eq_zero_iff F (muAddP x (muNegP y)) h0
  have hd : ∀ {a b : DiffNat}, diffEq (dAddP a (dNegP b)) dZero → diffEq a b := fun {a b} hz => by
    cases a with | mk ap an =>
    cases b with | mk bp bn =>
    unfold diffEq dAddP dNegP dZero at *; dsimp only at *
    rw [Nat.add_zero, Nat.zero_add, Nat.add_comm an bp] at hz; exact hz
  exact ⟨hd hm.1, hd hm.2.1, hd hm.2.2.1, hd hm.2.2.2⟩

/-! ### `ComplexOver R` (`K = R[i]/(i^2 + 1)`), `evalMc_inj`, & Bidirectional M6 `UInt64` Readback -/

structure ComplexOver (R : Type) where
  re : R
  im : R

theorem cExt {R : Type} {z w : ComplexOver R} (hr : z.re = w.re) (hi : z.im = w.im) : z = w := by
  cases z; cases w; dsimp only at hr hi; rw [hr, hi]

def cZero {R : Type} (F : OrderedF6Field R) : ComplexOver R := ⟨F.zero, F.zero⟩
def cOne  {R : Type} (F : OrderedF6Field R) : ComplexOver R := ⟨F.one, F.zero⟩
def cReal {R : Type} (F : OrderedF6Field R) (r : R) : ComplexOver R := ⟨r, F.zero⟩
def cAdd  {R : Type} (F : OrderedF6Field R) (z w : ComplexOver R) : ComplexOver R := ⟨F.add z.re w.re, F.add z.im w.im⟩
def cSub  {R : Type} (F : OrderedF6Field R) (z w : ComplexOver R) : ComplexOver R := ⟨rSub F z.re w.re, rSub F z.im w.im⟩
def cNeg  {R : Type} (F : OrderedF6Field R) (z : ComplexOver R) : ComplexOver R := ⟨F.neg z.re, F.neg z.im⟩
def cConj {R : Type} (F : OrderedF6Field R) (z : ComplexOver R) : ComplexOver R := ⟨z.re, F.neg z.im⟩
def cScale {R : Type} (F : OrderedF6Field R) (s : R) (z : ComplexOver R) : ComplexOver R := ⟨F.mul s z.re, F.mul s z.im⟩
def cMul  {R : Type} (F : OrderedF6Field R) (z w : ComplexOver R) : ComplexOver R :=
  ⟨rSub F (F.mul z.re w.re) (F.mul z.im w.im), F.add (F.mul z.re w.im) (F.mul z.im w.re)⟩
def cNormSq {R : Type} (F : OrderedF6Field R) (z : ComplexOver R) : R :=
  F.add (F.mul z.re z.re) (F.mul z.im z.im)
def cInv  {R : Type} (F : OrderedF6Field R) (z : ComplexOver R) : ComplexOver R :=
  cScale F (F.inv (cNormSq F z)) (cConj F z)

def complexOps {R : Type} (F : OrderedF6Field R) : StarRingOps (ComplexOver R) :=
  ⟨cZero F, cAdd F, cMul F, cConj F, Eq⟩

theorem cReal_inj {R : Type} (F : OrderedF6Field R) {a b : R} (h : cReal F a = cReal F b) : a = b :=
  congrArg ComplexOver.re h

theorem cZero_add {R : Type} (F : OrderedF6Field R) (z : ComplexOver R) : cAdd F (cZero F) z = z :=
  cExt (F.zero_add z.re) (F.zero_add z.im)

theorem cAdd_zero {R : Type} (F : OrderedF6Field R) (z : ComplexOver R) : cAdd F z (cZero F) = z :=
  cExt (rAdd_zero F z.re) (rAdd_zero F z.im)

theorem cAdd_comm {R : Type} (F : OrderedF6Field R) (z w : ComplexOver R) : cAdd F z w = cAdd F w z :=
  cExt (F.add_comm z.re w.re) (F.add_comm z.im w.im)

theorem cAdd_assoc {R : Type} (F : OrderedF6Field R) (a b c : ComplexOver R) :
    cAdd F (cAdd F a b) c = cAdd F a (cAdd F b c) :=
  cExt (F.add_assoc a.re b.re c.re) (F.add_assoc a.im b.im c.im)

theorem cAdd_swap4 {R : Type} (F : OrderedF6Field R) (a b c d : ComplexOver R) :
    cAdd F (cAdd F a b) (cAdd F c d) = cAdd F (cAdd F a c) (cAdd F b d) :=
  cExt (rAdd_swap4 F a.re b.re c.re d.re) (rAdd_swap4 F a.im b.im c.im d.im)

theorem cSub_eq_zero_iff {R : Type} (F : OrderedF6Field R) {z w : ComplexOver R} :
    cSub F z w = cZero F ↔ z = w :=
  ⟨fun h => cExt ((rSub_eq_zero_iff F).mp (congrArg ComplexOver.re h))
                 ((rSub_eq_zero_iff F).mp (congrArg ComplexOver.im h)),
   fun h => by rw [h]; exact cExt (F.add_neg w.re) (F.add_neg w.im)⟩

theorem cMul_zero {R : Type} (F : OrderedF6Field R) (z : ComplexOver R) : cMul F z (cZero F) = cZero F :=
  cExt (sPoly_eq F [z.re, z.im] (.sub (.mul (.var 0) (.nat 0)) (.mul (.var 1) (.nat 0))) (.nat 0) rfl)
       (sPoly_eq F [z.re, z.im] (.add (.mul (.var 0) (.nat 0)) (.mul (.var 1) (.nat 0))) (.nat 0) rfl)

theorem cZero_mul {R : Type} (F : OrderedF6Field R) (z : ComplexOver R) : cMul F (cZero F) z = cZero F :=
  cExt (sPoly_eq F [z.re, z.im] (.sub (.mul (.nat 0) (.var 0)) (.mul (.nat 0) (.var 1))) (.nat 0) rfl)
       (sPoly_eq F [z.re, z.im] (.add (.mul (.nat 0) (.var 1)) (.mul (.nat 0) (.var 0))) (.nat 0) rfl)

theorem cOne_mul {R : Type} (F : OrderedF6Field R) (z : ComplexOver R) : cMul F (cOne F) z = z :=
  cExt (sPoly_eq F [z.re, z.im] (.sub (.mul (.nat 1) (.var 0)) (.mul (.nat 0) (.var 1))) (.var 0) rfl)
       (sPoly_eq F [z.re, z.im] (.add (.mul (.nat 1) (.var 1)) (.mul (.nat 0) (.var 0))) (.var 1) rfl)

theorem cMul_one {R : Type} (F : OrderedF6Field R) (z : ComplexOver R) : cMul F z (cOne F) = z :=
  cExt (sPoly_eq F [z.re, z.im] (.sub (.mul (.var 0) (.nat 1)) (.mul (.var 1) (.nat 0))) (.var 0) rfl)
       (sPoly_eq F [z.re, z.im] (.add (.mul (.var 0) (.nat 0)) (.mul (.var 1) (.nat 1))) (.var 1) rfl)

theorem cMul_comm {R : Type} (F : OrderedF6Field R) (z w : ComplexOver R) : cMul F z w = cMul F w z :=
  cExt (sPoly_eq F [z.re, z.im, w.re, w.im]
         (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
         (.sub (.mul (.var 2) (.var 0)) (.mul (.var 3) (.var 1))) rfl)
       (sPoly_eq F [z.re, z.im, w.re, w.im]
         (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
         (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))) rfl)

theorem cMul_assoc {R : Type} (F : OrderedF6Field R) (a b c : ComplexOver R) :
    cMul F (cMul F a b) c = cMul F a (cMul F b c) :=
  cExt (sPoly_eq F [a.re, a.im, b.re, b.im, c.re, c.im]
         (.sub (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.var 4))
               (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))
         (.sub (.mul (.var 0) (.sub (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 5))))
               (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))) rfl)
       (sPoly_eq F [a.re, a.im, b.re, b.im, c.re, c.im]
         (.add (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.var 5))
               (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4)))
         (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))
               (.mul (.var 1) (.sub (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 5))))) rfl)

theorem cMul_left_comm {R : Type} (F : OrderedF6Field R) (a b c : ComplexOver R) :
    cMul F a (cMul F b c) = cMul F b (cMul F a c) := by
  rw [← cMul_assoc, cMul_comm F a b, cMul_assoc]

theorem cLeft_distrib {R : Type} (F : OrderedF6Field R) (a b c : ComplexOver R) :
    cMul F a (cAdd F b c) = cAdd F (cMul F a b) (cMul F a c) :=
  cExt (sPoly_eq F [a.re, a.im, b.re, b.im, c.re, c.im]
         (.sub (.mul (.var 0) (.add (.var 2) (.var 4))) (.mul (.var 1) (.add (.var 3) (.var 5))))
         (.add (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
               (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5)))) rfl)
       (sPoly_eq F [a.re, a.im, b.re, b.im, c.re, c.im]
         (.add (.mul (.var 0) (.add (.var 3) (.var 5))) (.mul (.var 1) (.add (.var 2) (.var 4))))
         (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
               (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))) rfl)

theorem cRight_distrib {R : Type} (F : OrderedF6Field R) (a b c : ComplexOver R) :
    cMul F (cAdd F a b) c = cAdd F (cMul F a c) (cMul F b c) := by
  rw [cMul_comm F (cAdd F a b) c, cLeft_distrib, cMul_comm F c a, cMul_comm F c b]

theorem cScale_eq_mul {R : Type} (F : OrderedF6Field R) (r : R) (z : ComplexOver R) :
    cScale F r z = cMul F (cReal F r) z :=
  cExt (sPoly_eq F [r, z.re, z.im] (.mul (.var 0) (.var 1))
         (.sub (.mul (.var 0) (.var 1)) (.mul (.nat 0) (.var 2))) rfl)
       (sPoly_eq F [r, z.re, z.im] (.mul (.var 0) (.var 2))
         (.add (.mul (.var 0) (.var 2)) (.mul (.nat 0) (.var 1))) rfl)

theorem cReal_mul {R : Type} (F : OrderedF6Field R) (a b : R) :
    cMul F (cReal F a) (cReal F b) = cReal F (F.mul a b) :=
  cExt (sPoly_eq F [a, b] (.sub (.mul (.var 0) (.var 1)) (.mul (.nat 0) (.nat 0))) (.mul (.var 0) (.var 1)) rfl)
       (sPoly_eq F [a, b] (.add (.mul (.var 0) (.nat 0)) (.mul (.nat 0) (.var 1))) (.nat 0) rfl)

theorem cConj_zero {R : Type} (F : OrderedF6Field R) : cConj F (cZero F) = cZero F :=
  cExt rfl (rNeg_zero F)

theorem cConj_real {R : Type} (F : OrderedF6Field R) (r : R) : cConj F (cReal F r) = cReal F r :=
  cExt rfl (rNeg_zero F)

theorem cConj_conj {R : Type} (F : OrderedF6Field R) (z : ComplexOver R) : cConj F (cConj F z) = z :=
  cExt rfl (rNeg_neg F z.im)

theorem cConj_add {R : Type} (F : OrderedF6Field R) (z w : ComplexOver R) :
    cConj F (cAdd F z w) = cAdd F (cConj F z) (cConj F w) :=
  cExt rfl (rNeg_add_distrib F z.im w.im)

theorem cConj_mul {R : Type} (F : OrderedF6Field R) (z w : ComplexOver R) :
    cConj F (cMul F z w) = cMul F (cConj F z) (cConj F w) :=
  cExt (sPoly_eq F [z.re, z.im, w.re, w.im]
         (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
         (.sub (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.neg (.var 3)))) rfl)
       (sPoly_eq F [z.re, z.im, w.re, w.im]
         (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))
         (.add (.mul (.var 0) (.neg (.var 3))) (.mul (.neg (.var 1)) (.var 2))) rfl)

theorem cNormSq_zero {R : Type} (F : OrderedF6Field R) : cNormSq F (cZero F) = F.zero := by
  unfold cNormSq cZero; dsimp only; rw [rMul_zero, F.zero_add]

theorem cNormSq_eq_zero_iff {R : Type} (F : OrderedF6Field R) {z : ComplexOver R} :
    cNormSq F z = F.zero ↔ z = cZero F :=
  ⟨fun h => let ⟨hr, hi⟩ := rSum_sq_eq_zero F h; cExt hr hi,
   fun h => by rw [h]; exact cNormSq_zero F⟩

theorem cNormSq_pos {R : Type} (F : OrderedF6Field R) {z : ComplexOver R} (hz : z ≠ cZero F) :
    F.Pos (cNormSq F z) :=
  match F.eq_zero_or_ne (cNormSq F z) with
  | Or.inl h0 => False.elim (hz ((cNormSq_eq_zero_iff F).mp h0))
  | Or.inr _ =>
    match F.eq_zero_or_ne z.re with
    | Or.inl hre =>
      match F.eq_zero_or_ne z.im with
      | Or.inl him => False.elim (hz (cExt hre him))
      | Or.inr him => by unfold cNormSq; rw [hre, rMul_zero, F.zero_add]; exact F.pos_sq him
    | Or.inr hre => rPos_add_sq F (F.pos_sq hre)

theorem cNormSq_conj {R : Type} (F : OrderedF6Field R) (z : ComplexOver R) :
    cNormSq F (cConj F z) = cNormSq F z :=
  sPoly_eq F [z.re, z.im]
    (.add (.mul (.var 0) (.var 0)) (.mul (.neg (.var 1)) (.neg (.var 1))))
    (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) rfl

theorem cNormSq_mul {R : Type} (F : OrderedF6Field R) (z w : ComplexOver R) :
    cNormSq F (cMul F z w) = F.mul (cNormSq F z) (cNormSq F w) :=
  sPoly_eq F [z.re, z.im, w.re, w.im]
    (.add (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
                (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))))
          (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
                (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))
    (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
          (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))) rfl

theorem cNormSq_eq_elem {R : Type} (F : OrderedF6Field R) (z : ComplexOver R) :
    normSqElem (complexOps F) z = cReal F (cNormSq F z) :=
  cExt (sPoly_eq F [z.re, z.im]
         (.sub (.mul (.var 0) (.var 0)) (.mul (.neg (.var 1)) (.var 1)))
         (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) rfl)
       (sPoly_eq F [z.re, z.im]
         (.add (.mul (.var 0) (.var 1)) (.mul (.neg (.var 1)) (.var 0)))
         (.nat 0) rfl)

theorem cMul_conj_self {R : Type} (F : OrderedF6Field R) (z : ComplexOver R) :
    cMul F z (cConj F z) = cReal F (cNormSq F z) := by
  rw [cMul_comm]; exact cNormSq_eq_elem F z

theorem cMul_inv {R : Type} (F : OrderedF6Field R) {z : ComplexOver R} (hz : z ≠ cZero F) :
    cMul F z (cInv F z) = cOne F := by
  unfold cInv; rw [cScale_eq_mul, cMul_left_comm F z (cReal F (F.inv (cNormSq F z))),
                   cMul_conj_self, cReal_mul, rInv_mul F (rPos_ne_zero F (cNormSq_pos F hz))]
  rfl

theorem cInv_mul {R : Type} (F : OrderedF6Field R) {z : ComplexOver R} (hz : z ≠ cZero F) :
    cMul F (cInv F z) z = cOne F :=
  (cMul_comm F (cInv F z) z).trans (cMul_inv F hz)

theorem cMul_eq_zero {R : Type} (F : OrderedF6Field R) {z w : ComplexOver R}
    (h : cMul F z w = cZero F) : z = cZero F ∨ w = cZero F := by
  have hn : F.mul (cNormSq F z) (cNormSq F w) = F.zero := by
    rw [← cNormSq_mul, h, cNormSq_zero]
  match rMul_eq_zero F hn with
  | Or.inl h1 => exact Or.inl ((cNormSq_eq_zero_iff F).mp h1)
  | Or.inr h2 => exact Or.inr ((cNormSq_eq_zero_iff F).mp h2)

def evalMc {R : Type} (F : OrderedF6Field R) (z : MuCplx) : ComplexOver R :=
  ⟨evalMu F z.re, evalMu F z.im⟩

theorem evalMc_zero {R : Type} (F : OrderedF6Field R) : evalMc F mcZero = cZero F :=
  cExt (evalMu_zero F) (evalMu_zero F)

theorem evalMc_nat {R : Type} (F : OrderedF6Field R) (n : Nat) : evalMc F (mcNat n) = cReal F (rNat F n) :=
  cExt (evalMu_nat F n) (evalMu_zero F)

theorem evalMc_add {R : Type} (F : OrderedF6Field R) (z w : MuCplx) :
    evalMc F (mcAddP z w) = cAdd F (evalMc F z) (evalMc F w) :=
  cExt (evalMu_add F z.re w.re) (evalMu_add F z.im w.im)

theorem evalMc_conj {R : Type} (F : OrderedF6Field R) (z : MuCplx) :
    evalMc F (mcConjP z) = cConj F (evalMc F z) :=
  cExt rfl (evalMu_neg F z.im)

theorem evalMc_scale {R : Type} (F : OrderedF6Field R) (k : Nat) (z : MuCplx) :
    evalMc F (mcScaleP k z) = cScale F (rNat F k) (evalMc F z) :=
  cExt (evalMu_scale F k z.re) (evalMu_scale F k z.im)

theorem evalMc_mul {R : Type} (F : OrderedF6Field R) (z w : MuCplx) :
    evalMc F (mcMulP z w) = cMul F (evalMc F z) (evalMc F w) := by
  cases z with | mk ar ai =>
  cases w with | mk br bi =>
  unfold evalMc mcMulP cMul rSub; dsimp only
  rw [evalMu_add, evalMu_neg, evalMu_mul, evalMu_mul, evalMu_add, evalMu_mul, evalMu_mul]

theorem evalMc_eq {R : Type} (F : OrderedF6Field R) {z w : MuCplx} (h : mcEq z w) :
    evalMc F z = evalMc F w :=
  cExt (evalMu_eq F h.1) (evalMu_eq F h.2)

theorem evalMc_inj {R : Type} (F : OrderedF6Field R) {z w : MuCplx}
    (h : evalMc F z = evalMc F w) : mcEq z w :=
  ⟨evalMu_inj F (congrArg ComplexOver.re h), evalMu_inj F (congrArg ComplexOver.im h)⟩

def evalVec6 {R : Type} (F : OrderedF6Field R) (v : Vec6 MuCplx) : Vec6 (ComplexOver R) :=
  ⟨evalMc F v.x0, evalMc F v.x1, evalMc F v.x2, evalMc F v.x3, evalMc F v.x4, evalMc F v.x5⟩

def evalMat6 {R : Type} (F : OrderedF6Field R) (M : Mat6 MuCplx) : Mat6 (ComplexOver R) :=
  ⟨evalVec6 F M.c0, evalVec6 F M.c1, evalVec6 F M.c2, evalVec6 F M.c3, evalVec6 F M.c4, evalVec6 F M.c5⟩

theorem evalMc_inner6 {R : Type} (F : OrderedF6Field R) (u w : Vec6 MuCplx) :
    inner6 (complexOps F) (evalVec6 F u) (evalVec6 F w) = evalMc F (inner6 mcOps u w) := by
  have term_ev : ∀ a b : MuCplx,
      cMul F (cConj F (evalMc F a)) (evalMc F b) = evalMc F (mcMulP (mcConjP a) b) := fun a b => by
    rw [evalMc_mul, evalMc_conj]
  unfold inner6 evalVec6 complexOps mcOps; dsimp only
  rw [term_ev, term_ev, term_ev, term_ev, term_ev, term_ev,
      ← evalMc_zero F, ← evalMc_add, ← evalMc_add, ← evalMc_add, ← evalMc_add, ← evalMc_add, ← evalMc_add]

theorem evalMc_normSqElem {R : Type} (F : OrderedF6Field R) (z : MuCplx) :
    normSqElem (complexOps F) (evalMc F z) = evalMc F (normSqElem mcOps z) := by
  unfold normSqElem complexOps mcOps; dsimp only; rw [evalMc_mul, evalMc_conj]

/-! ### Bidirectional M6 `UInt64 ↔ isMubCodeN ↔ Continuous Inner Product` Equivalence -/

def mubLhs3 : NExpr := .add (.cst 589824) (.add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.mul (.var 4) (.var 7))) (.mul (.var 5) (.var 6)))
def mubRhs3 : NExpr := .mul (.cst 384) (.add (.add (.add (.add (.add (.add (.add (.var 0) (.var 3)) (.var 1)) (.var 2)) (.var 4)) (.var 7)) (.var 5)) (.var 6))
def mubLhs1 : NExpr := .add (.cst 3833856) (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 4) (.var 5))) (.mul (.cst 12) (.add (.mul (.var 2) (.var 3)) (.mul (.var 6) (.var 7)))))
def mubRhs1 : NExpr := .mul (.cst 384) (.add (.add (.add (.add (.var 0) (.var 1)) (.var 4)) (.var 5)) (.mul (.cst 12) (.add (.add (.add (.var 2) (.var 3)) (.var 6)) (.var 7))))
def mubLhs2 : NExpr := .add (.cst 4423680) (.add (.add (.mul (.cst 2) (.add (.mul (.var 0) (.var 2)) (.mul (.var 4) (.var 6)))) (.add (.mul (.var 1) (.var 1)) (.mul (.var 5) (.var 5)))) (.mul (.cst 12) (.add (.mul (.var 3) (.var 3)) (.mul (.var 7) (.var 7)))))
def mubRhs2 : NExpr := .mul (.cst 384) (.add (.add (.mul (.cst 2) (.add (.add (.add (.var 0) (.var 2)) (.var 4)) (.var 6))) (.mul (.cst 2) (.add (.var 1) (.var 5)))) (.mul (.cst 24) (.add (.var 3) (.var 7))))
def mubLhs0 : NExpr := .add (.cst 10911744) (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 4))) (.mul (.cst 12) (.add (.add (.mul (.cst 2) (.add (.mul (.var 1) (.var 3)) (.mul (.var 5) (.var 7)))) (.mul (.var 2) (.var 2))) (.mul (.var 6) (.var 6)))))
def mubRhs0 : NExpr := .add (.cst 384) (.mul (.cst 384) (.add (.mul (.cst 2) (.add (.var 0) (.var 4))) (.mul (.cst 24) (.add (.add (.add (.add (.add (.var 1) (.var 3)) (.var 5)) (.var 7)) (.var 2)) (.var 6)))))

def benv720 : List Nat := [720, 720, 720, 720, 720, 720, 720, 720]

def lanesToList (L : Lanes8) : List Nat := [L.r0, L.r1, L.r2, L.r3, L.i0, L.i1, L.i2, L.i3]

theorem isMubLanesN_iff (L : Lanes8) :
    isMubLanesN L = 0 ↔
    (evalNExpr (lanesToList L) mubLhs3 = evalNExpr (lanesToList L) mubRhs3 ∧
     evalNExpr (lanesToList L) mubLhs1 = evalNExpr (lanesToList L) mubRhs1 ∧
     evalNExpr (lanesToList L) mubLhs2 = evalNExpr (lanesToList L) mubRhs2 ∧
     evalNExpr (lanesToList L) mubLhs0 = evalNExpr (lanesToList L) mubRhs0) := by
  cases L with | mk mr0 mr1 mr2 mr3 mi0 mi1 mi2 mi3 =>
  unfold lanesToList
  refine ⟨fun hm => ?_, fun ⟨e3, e1, e2, e0⟩ => ?_⟩
  · unfold isMubLanesN at hm
    change (match natEq0 (evalNExpr [mr0,mr1,mr2,mr3,mi0,mi1,mi2,mi3] mubLhs3) (evalNExpr [mr0,mr1,mr2,mr3,mi0,mi1,mi2,mi3] mubRhs3) with
      | 0 => match natEq0 (evalNExpr [mr0,mr1,mr2,mr3,mi0,mi1,mi2,mi3] mubLhs1) (evalNExpr [mr0,mr1,mr2,mr3,mi0,mi1,mi2,mi3] mubRhs1) with
        | 0 => match natEq0 (evalNExpr [mr0,mr1,mr2,mr3,mi0,mi1,mi2,mi3] mubLhs2) (evalNExpr [mr0,mr1,mr2,mr3,mi0,mi1,mi2,mi3] mubRhs2) with
          | 0 => natEq0 (evalNExpr [mr0,mr1,mr2,mr3,mi0,mi1,mi2,mi3] mubLhs0) (evalNExpr [mr0,mr1,mr2,mr3,mi0,mi1,mi2,mi3] mubRhs0)
          | _ + 1 => 1
        | _ + 1 => 1
      | _ + 1 => 1) = 0 at hm
    cases c3 : natEq0 (evalNExpr [mr0,mr1,mr2,mr3,mi0,mi1,mi2,mi3] mubLhs3) (evalNExpr [mr0,mr1,mr2,mr3,mi0,mi1,mi2,mi3] mubRhs3) with
    | succ _ => rw [c3] at hm; exact Nat.noConfusion hm
    | zero =>
      rw [c3] at hm
      cases c1 : natEq0 (evalNExpr [mr0,mr1,mr2,mr3,mi0,mi1,mi2,mi3] mubLhs1) (evalNExpr [mr0,mr1,mr2,mr3,mi0,mi1,mi2,mi3] mubRhs1) with
      | succ _ => rw [c1] at hm; exact Nat.noConfusion hm
      | zero =>
        rw [c1] at hm
        cases c2 : natEq0 (evalNExpr [mr0,mr1,mr2,mr3,mi0,mi1,mi2,mi3] mubLhs2) (evalNExpr [mr0,mr1,mr2,mr3,mi0,mi1,mi2,mi3] mubRhs2) with
        | succ _ => rw [c2] at hm; exact Nat.noConfusion hm
        | zero =>
          rw [c2] at hm
          exact ⟨natEq0_sound c3, natEq0_sound c1, natEq0_sound c2, natEq0_sound hm⟩
  · change (match natEq0 (evalNExpr [mr0,mr1,mr2,mr3,mi0,mi1,mi2,mi3] mubLhs3) (evalNExpr [mr0,mr1,mr2,mr3,mi0,mi1,mi2,mi3] mubRhs3) with
      | 0 => match natEq0 (evalNExpr [mr0,mr1,mr2,mr3,mi0,mi1,mi2,mi3] mubLhs1) (evalNExpr [mr0,mr1,mr2,mr3,mi0,mi1,mi2,mi3] mubRhs1) with
        | 0 => match natEq0 (evalNExpr [mr0,mr1,mr2,mr3,mi0,mi1,mi2,mi3] mubLhs2) (evalNExpr [mr0,mr1,mr2,mr3,mi0,mi1,mi2,mi3] mubRhs2) with
          | 0 => natEq0 (evalNExpr [mr0,mr1,mr2,mr3,mi0,mi1,mi2,mi3] mubLhs0) (evalNExpr [mr0,mr1,mr2,mr3,mi0,mi1,mi2,mi3] mubRhs0)
          | _ + 1 => 1
        | _ + 1 => 1
      | _ + 1 => 1) = 0
    rw [natEq0_of_eq e3, natEq0_of_eq e1, natEq0_of_eq e2, natEq0_of_eq e0]

theorem env8_spec {ur0 ur1 ur2 ur3 ui0 ui1 ui2 ui3 : UInt64} {L : Lanes8}
    (hr0 : ur0.toNat = L.r0) (hr1 : ur1.toNat = L.r1) (hr2 : ur2.toNat = L.r2) (hr3 : ur3.toNat = L.r3)
    (hi0 : ui0.toNat = L.i0) (hi1 : ui1.toNat = L.i1) (hi2 : ui2.toNat = L.i2) (hi3 : ui3.toNat = L.i3)
    (hb : L.r0 ≤ 720 ∧ L.r1 ≤ 720 ∧ L.r2 ≤ 720 ∧ L.r3 ≤ 720 ∧
          L.i0 ≤ 720 ∧ L.i1 ≤ 720 ∧ L.i2 ≤ 720 ∧ L.i3 ≤ 720) :
    let uenv : List UInt64 := [ur0, ur1, ur2, ur3, ui0, ui1, ui2, ui3]
    let nenv : List Nat := [L.r0, L.r1, L.r2, L.r3, L.i0, L.i1, L.i2, L.i3]
    (∀ i, (listNthU64Box uenv i).1.toNat = listNthNat nenv i) ∧
    (∀ i, listNthNat nenv i ≤ listNthNat benv720 i) := by
  dsimp only
  refine ⟨fun i => ?_, fun i => ?_⟩
  · match i with
    | 0 => exact hr0 | 1 => exact hr1 | 2 => exact hr2 | 3 => exact hr3
    | 4 => exact hi0 | 5 => exact hi1 | 6 => exact hi2 | 7 => exact hi3
    | _ + 8 => rfl
  · match i with
    | 0 => exact hb.1 | 1 => exact hb.2.1 | 2 => exact hb.2.2.1 | 3 => exact hb.2.2.2.1
    | 4 => exact hb.2.2.2.2.1 | 5 => exact hb.2.2.2.2.2.1 | 6 => exact hb.2.2.2.2.2.2.1 | 7 => exact hb.2.2.2.2.2.2.2
    | _ + 8 => exact Nat.zero_le 0

theorem grasslUnbiasedPoly64_iff {ur0 ur1 ur2 ur3 ui0 ui1 ui2 ui3 : UInt64} {L : Lanes8}
    (hr0 : ur0.toNat = L.r0) (hr1 : ur1.toNat = L.r1) (hr2 : ur2.toNat = L.r2) (hr3 : ur3.toNat = L.r3)
    (hi0 : ui0.toNat = L.i0) (hi1 : ui1.toNat = L.i1) (hi2 : ui2.toNat = L.i2) (hi3 : ui3.toNat = L.i3)
    (hb : L.r0 ≤ 720 ∧ L.r1 ≤ 720 ∧ L.r2 ≤ 720 ∧ L.r3 ≤ 720 ∧
          L.i0 ≤ 720 ∧ L.i1 ≤ 720 ∧ L.i2 ≤ 720 ∧ L.i3 ≤ 720) :
    grasslUnbiasedPoly64 ur0 ur1 ur2 ur3 ui0 ui1 ui2 ui3 = 1 ↔ isMubLanesN L = 0 := by
  have ⟨hval, hbnd⟩ := env8_spec hr0 hr1 hr2 hr3 hi0 hi1 hi2 hi3 hb
  let uenv : List UInt64 := [ur0, ur1, ur2, ur3, ui0, ui1, ui2, ui3]
  let nenv : List Nat := lanesToList L
  change u64Eq1 (evalU64Box uenv mubLhs3).1 (evalU64Box uenv mubRhs3).1 *
         (u64Eq1 (evalU64Box uenv mubLhs1).1 (evalU64Box uenv mubRhs1).1 *
          (u64Eq1 (evalU64Box uenv mubLhs2).1 (evalU64Box uenv mubRhs2).1 *
           u64Eq1 (evalU64Box uenv mubLhs0).1 (evalU64Box uenv mubRhs0).1)) = 1 ↔
         isMubLanesN L = 0
  have v3 := u64Eq1_values (evalU64Box uenv mubLhs3).1 (evalU64Box uenv mubRhs3).1
  have v1 := u64Eq1_values (evalU64Box uenv mubLhs1).1 (evalU64Box uenv mubRhs1).1
  have v2 := u64Eq1_values (evalU64Box uenv mubLhs2).1 (evalU64Box uenv mubRhs2).1
  have v0 := u64Eq1_values (evalU64Box uenv mubLhs0).1 (evalU64Box uenv mubRhs0).1
  have v20 := bit64_mul_values v2 v0
  have v120 := bit64_mul_values v1 v20
  have i3 := u64Eq1_nExpr_iff uenv nenv benv720 hval hbnd mubLhs3 mubRhs3 (natLtN_sound rfl) (natLtN_sound rfl)
  have i1 := u64Eq1_nExpr_iff uenv nenv benv720 hval hbnd mubLhs1 mubRhs1 (natLtN_sound rfl) (natLtN_sound rfl)
  have i2 := u64Eq1_nExpr_iff uenv nenv benv720 hval hbnd mubLhs2 mubRhs2 (natLtN_sound rfl) (natLtN_sound rfl)
  have i0 := u64Eq1_nExpr_iff uenv nenv benv720 hval hbnd mubLhs0 mubRhs0 (natLtN_sound rfl) (natLtN_sound rfl)
  have b3120 := bit64_mul_one v3 v120
  have b120  := bit64_mul_one v1 v20
  have b20   := bit64_mul_one v2 v0
  refine ⟨fun h => (isMubLanesN_iff L).mpr ?_, fun h => ?_⟩
  · have ⟨h3, h120⟩ := b3120.mp h
    have ⟨h1, h20⟩ := b120.mp h120
    have ⟨h2, h0⟩ := b20.mp h20
    exact ⟨i3.mp h3, i1.mp h1, i2.mp h2, i0.mp h0⟩
  · have ⟨e3, e1, e2, e0⟩ := (isMubLanesN_iff L).mp h
    exact b3120.mpr ⟨i3.mpr e3, b120.mpr ⟨i1.mpr e1, b20.mpr ⟨i2.mpr e2, i0.mpr e0⟩⟩⟩

theorem grasslIsUnbiased64_iff_code (u w : Code5) :
    grasslIsUnbiased64
      (symTag64 u.c1.rad u.c1.ph) (symTag64 u.c2.rad u.c2.ph) (symTag64 u.c3.rad u.c3.ph) (symTag64 u.c4.rad u.c4.ph) (symTag64 u.c5.rad u.c5.ph)
      (symTag64 w.c1.rad w.c1.ph) (symTag64 w.c2.rad w.c2.ph) (symTag64 w.c3.rad w.c3.ph) (symTag64 w.c4.rad w.c4.ph) (symTag64 w.c5.rad w.c5.ph) = 1 ↔
    isMubCodeN u w = 0 := by
  have hb := innerLanes8_le720 u w
  have ure := unpack4_divB10_eq (grasslInnerRe64_toNat u w) hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1
  have uim := unpack4_divB10_eq (grasslInnerIm64_toNat u w) hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2
  exact grasslUnbiasedPoly64_iff ure.1 ure.2.1 ure.2.2.1 ure.2.2.2 uim.1 uim.2.1 uim.2.2.1 uim.2.2.2 hb

/-! ### Continuous `embedCode F` ↔ `Lanes8` Bridge (`embedCode_orth_to_lanes` & `isMubCodeN_iff_mub`) -/

def lanesToMcBias (b : Nat) : Lanes8 → MuCplx
  | ⟨r0,r1,r2,r3,i0,i1,i2,i3⟩ =>
    ⟨⟨⟨r0, b⟩, ⟨r1, b⟩, ⟨r2, b⟩, ⟨r3, b⟩⟩,
     ⟨⟨i0, b⟩, ⟨i1, b⟩, ⟨i2, b⟩, ⟨i3, b⟩⟩⟩

theorem sym_factor4 (r : Rad5) (p : Phase12) :
    mcEqN (mcScaleP 4 (symToMc ⟨r, p⟩)) (mcMulP (repMc r) (zeta4Mc p)) = 0 :=
  allRP60_elim (f := fun r p => mcEqN (mcScaleP 4 (symToMc ⟨r, p⟩)) (mcMulP (repMc r) (zeta4Mc p))) rfl r p

theorem zeta4_conj_mul (pa pb : Phase12) :
    mcEqN (mcMulP (mcConjP (zeta4Mc pa)) (zeta4Mc pb))
          (mcScaleP 4 (zeta4Mc (phaseDiff12 pa pb))) = 0 :=
  allPP144_elim (f := fun pa pb => mcEqN (mcMulP (mcConjP (zeta4Mc pa)) (zeta4Mc pb)) (mcScaleP 4 (zeta4Mc (phaseDiff12 pa pb)))) rfl pa pb

theorem rep_zeta_lanes_eq (ra rb : Rad5) (dp : Phase12) :
    mcEq (mcMulP (mcMulP (mcConjP (repMc ra)) (repMc rb)) (zeta4Mc dp))
         (mcScaleP 32 (lanesToMcBias 64 (radPhaseLanes8 ra rb dp))) :=
  mcEqN_sound (allRP300_elim (f := fun ra rb dp =>
    mcEqN (mcMulP (mcMulP (mcConjP (repMc ra)) (repMc rb)) (zeta4Mc dp))
          (mcScaleP 32 (lanesToMcBias 64 (radPhaseLanes8 ra rb dp)))) rfl ra rb dp)

theorem symToMc_pair_eval {R : Type} (F : OrderedF6Field R) (x y : Sym60) :
    cMul F (cConj F (evalMc F (symToMc x))) (evalMc F (symToMc y)) =
    cScale F (rNat F 8) (evalMc F (lanesToMcBias 64 (pairLanes8 x y))) := by
  cases x with | mk ra pa =>
  cases y with | mk rb pb =>
  have hf1 : cScale F (rNat F 4) (evalMc F (symToMc ⟨ra, pa⟩)) =
             cMul F (evalMc F (repMc ra)) (evalMc F (zeta4Mc pa)) := by
    rw [← evalMc_scale, ← evalMc_mul]; exact evalMc_eq F (mcEqN_sound (sym_factor4 ra pa))
  have hf2 : cScale F (rNat F 4) (evalMc F (symToMc ⟨rb, pb⟩)) =
             cMul F (evalMc F (repMc rb)) (evalMc F (zeta4Mc pb)) := by
    rw [← evalMc_scale, ← evalMc_mul]; exact evalMc_eq F (mcEqN_sound (sym_factor4 rb pb))
  have hz : cMul F (cConj F (evalMc F (zeta4Mc pa))) (evalMc F (zeta4Mc pb)) =
            cScale F (rNat F 4) (evalMc F (zeta4Mc (phaseDiff12 pa pb))) := by
    rw [← evalMc_conj, ← evalMc_mul, ← evalMc_scale]
    exact evalMc_eq F (mcEqN_sound (zeta4_conj_mul pa pb))
  have hrp : cMul F (cMul F (cConj F (evalMc F (repMc ra))) (evalMc F (repMc rb)))
                    (evalMc F (zeta4Mc (phaseDiff12 pa pb))) =
             cScale F (rNat F 32) (evalMc F (lanesToMcBias 64 (radPhaseLanes8 ra rb (phaseDiff12 pa pb)))) := by
    rw [← evalMc_conj, ← evalMc_mul, ← evalMc_mul, ← evalMc_scale]
    exact evalMc_eq F (rep_zeta_lanes_eq ra rb (phaseDiff12 pa pb))
  have h16 : cScale F (rNat F 16) (cMul F (cConj F (evalMc F (symToMc ⟨ra, pa⟩))) (evalMc F (symToMc ⟨rb, pb⟩))) =
             cScale F (rNat F 16) (cScale F (rNat F 8) (evalMc F (lanesToMcBias 64 (pairLanes8 ⟨ra, pa⟩ ⟨rb, pb⟩)))) := by
    have lhs_step : cScale F (rNat F 16) (cMul F (cConj F (evalMc F (symToMc ⟨ra, pa⟩))) (evalMc F (symToMc ⟨rb, pb⟩))) =
        cMul F (cConj F (cScale F (rNat F 4) (evalMc F (symToMc ⟨ra, pa⟩))))
               (cScale F (rNat F 4) (evalMc F (symToMc ⟨rb, pb⟩))) := by
      rw [cScale_eq_mul, cScale_eq_mul F (rNat F 4), cScale_eq_mul F (rNat F 4),
          cConj_mul, cConj_real, cMul_assoc F (cReal F (rNat F 4)),
          cMul_left_comm F (cConj F (evalMc F (symToMc ⟨ra, pa⟩))) (cReal F (rNat F 4)),
          ← cMul_assoc F (cReal F (rNat F 4)) (cReal F (rNat F 4)), cReal_mul, ← rNat_mul]
    rw [lhs_step, hf1, hf2, cConj_mul,
        cMul_assoc F (cConj F (evalMc F (repMc ra))),
        cMul_left_comm F (cConj F (evalMc F (zeta4Mc pa))) (evalMc F (repMc rb)) (evalMc F (zeta4Mc pb)),
        hz, cScale_eq_mul F (rNat F 4),
        cMul_left_comm F (evalMc F (repMc rb)) (cReal F (rNat F 4)),
        ← cMul_assoc F (cConj F (evalMc F (repMc ra))) (cReal F (rNat F 4)),
        cMul_comm F (cConj F (evalMc F (repMc ra))) (cReal F (rNat F 4)),
        cMul_assoc F (cReal F (rNat F 4)), ← cMul_assoc F (cConj F (evalMc F (repMc ra))),
        hrp, cScale_eq_mul F (rNat F 32), ← cMul_assoc, cReal_mul, ← rNat_mul]
    unfold pairLanes8
    rw [cScale_eq_mul F (rNat F 16), cScale_eq_mul F (rNat F 8), ← cMul_assoc, cReal_mul, ← rNat_mul]
  have h16_ne : rNat F 16 ≠ F.zero := rNat_succ_ne_zero F 15
  exact cExt (rMul_left_cancel F h16_ne (congrArg ComplexOver.re h16))
             (rMul_left_cancel F h16_ne (congrArg ComplexOver.im h16))

theorem lanesToMcBias_add (b1 b2 : Nat) (L1 L2 : Lanes8) :
    mcAddP (lanesToMcBias b1 L1) (lanesToMcBias b2 L2) = lanesToMcBias (b1 + b2) (addLanes8 L1 L2) := by
  cases L1; cases L2; rfl

def embedCode {R : Type} (F : OrderedF6Field R) (c : Code5) : Vec6 (ComplexOver R) :=
  scaleVec6 (complexOps F) (cReal F (F.inv (rNat F 8))) (evalVec6 F (codeToVec c))

theorem embedCode_x0 {R : Type} (F : OrderedF6Field R) (c : Code5) :
    (embedCode F c).x0 = cOne F := by
  unfold embedCode scaleVec6 codeToVec evalVec6; dsimp only
  have h8 : evalMc F (symToMc ⟨.r0, .p0⟩) = cReal F (rNat F 8) := by
    change evalMc F (mcNat 8) = cReal F (rNat F 8); exact evalMc_nat F 8
  rw [h8]; change cMul F (cReal F (F.inv (rNat F 8))) (cReal F (rNat F 8)) = cOne F
  rw [cReal_mul, rInv_mul F (rNat_succ_ne_zero F 7)]; rfl

theorem inner6_scaleVec6 {R : Type} (F : OrderedF6Field R) (s1 s2 : ComplexOver R) (x y : Vec6 (ComplexOver R)) :
    inner6 (complexOps F) (scaleVec6 (complexOps F) s1 x) (scaleVec6 (complexOps F) s2 y) =
    cMul F (cMul F (cConj F s1) s2) (inner6 (complexOps F) x y) := by
  cases x with | mk x0 x1 x2 x3 x4 x5 =>
  cases y with | mk y0 y1 y2 y3 y4 y5 =>
  unfold inner6 scaleVec6 complexOps; dsimp only
  rw [cZero_add, cZero_add]
  have ht : ∀ A B : ComplexOver R,
      cMul F (cConj F (cMul F s1 A)) (cMul F s2 B) =
      cMul F (cMul F (cConj F s1) s2) (cMul F (cConj F A) B) := fun A B => by
    rw [cConj_mul, cMul_assoc F (cConj F s1), cMul_left_comm F (cConj F A) s2, ← cMul_assoc F (cConj F s1) s2]
  rw [ht x0 y0, ht x1 y1, ht x2 y2, ht x3 y3, ht x4 y4, ht x5 y5,
      ← cLeft_distrib, ← cLeft_distrib, ← cLeft_distrib, ← cLeft_distrib, ← cLeft_distrib]

theorem cScale8_inv8_sq_cancel {R : Type} (F : OrderedF6Field R) (Z : ComplexOver R) :
    cMul F (cReal F (rNat F 8))
      (cMul F (cReal F (F.mul (F.inv (rNat F 8)) (F.inv (rNat F 8))))
              (cMul F (cReal F (rNat F 8)) Z)) = Z := by
  rw [cMul_left_comm F (cReal F (F.mul (F.inv (rNat F 8)) (F.inv (rNat F 8)))) (cReal F (rNat F 8)),
      ← cMul_assoc F (cReal F (rNat F 8)) (cReal F (rNat F 8)), cReal_mul,
      ← cMul_assoc, cReal_mul]
  have h8ne := rNat_succ_ne_zero F 7
  have hone : F.mul (F.mul (rNat F 8) (rNat F 8)) (F.mul (F.inv (rNat F 8)) (F.inv (rNat F 8))) = F.one := by
    rw [F.mul_assoc (rNat F 8), ← F.mul_assoc (rNat F 8) (F.inv (rNat F 8)),
        F.mul_inv h8ne, F.one_mul, F.mul_inv h8ne]
  rw [hone]; exact cOne_mul F Z

theorem embedCode_inner_eq_lanes {R : Type} (F : OrderedF6Field R) (u w : Code5) :
    cScale F (rNat F 8) (inner6 (complexOps F) (embedCode F u) (embedCode F w)) =
    evalMc F (lanesToMcBias 384 (innerLanes8 u w)) := by
  cases u with | mk u1 u2 u3 u4 u5 =>
  cases w with | mk w1 w2 w3 w4 w5 =>
  unfold embedCode
  rw [inner6_scaleVec6, cConj_real, cReal_mul]
  unfold codeToVec evalVec6 inner6; dsimp only
  have h0 : (complexOps F).add (complexOps F).zero
              ((complexOps F).mul ((complexOps F).star (evalMc F (symToMc ⟨.r0, .p0⟩))) (evalMc F (symToMc ⟨.r0, .p0⟩))) =
            cScale F (rNat F 8) (evalMc F (lanesToMcBias 64 pair0Lanes8)) := by
    change cAdd F (cZero F) (cMul F (cConj F (evalMc F (symToMc ⟨.r0, .p0⟩))) (evalMc F (symToMc ⟨.r0, .p0⟩))) = _
    rw [cZero_add, symToMc_pair_eval]; rfl
  change cScale F (rNat F 8)
    (cMul F (cReal F (F.mul (F.inv (rNat F 8)) (F.inv (rNat F 8))))
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F
        ((complexOps F).add (complexOps F).zero
          ((complexOps F).mul ((complexOps F).star (evalMc F (symToMc ⟨.r0, .p0⟩))) (evalMc F (symToMc ⟨.r0, .p0⟩))))
        (cMul F (cConj F (evalMc F (symToMc u1))) (evalMc F (symToMc w1))))
        (cMul F (cConj F (evalMc F (symToMc u2))) (evalMc F (symToMc w2))))
        (cMul F (cConj F (evalMc F (symToMc u3))) (evalMc F (symToMc w3))))
        (cMul F (cConj F (evalMc F (symToMc u4))) (evalMc F (symToMc w4))))
        (cMul F (cConj F (evalMc F (symToMc u5))) (evalMc F (symToMc w5))))) = _
  rw [h0, symToMc_pair_eval F u1 w1, symToMc_pair_eval F u2 w2, symToMc_pair_eval F u3 w3,
      symToMc_pair_eval F u4 w4, symToMc_pair_eval F u5 w5,
      cScale_eq_mul F (rNat F 8), cScale_eq_mul F (rNat F 8), cScale_eq_mul F (rNat F 8),
      cScale_eq_mul F (rNat F 8), cScale_eq_mul F (rNat F 8), cScale_eq_mul F (rNat F 8),
      cScale_eq_mul F (rNat F 8),
      ← cLeft_distrib, ← cLeft_distrib, ← cLeft_distrib, ← cLeft_distrib, ← cLeft_distrib,
      ← evalMc_add, ← evalMc_add, ← evalMc_add, ← evalMc_add, ← evalMc_add,
      lanesToMcBias_add, lanesToMcBias_add, lanesToMcBias_add, lanesToMcBias_add, lanesToMcBias_add,
      cScale8_inv8_sq_cancel]
  rfl

theorem embedCode_orth_to_lanes {R : Type} (F : OrderedF6Field R) {u w : Code5}
    (h : IsOrthogonalPair (complexOps F) (embedCode F u) (embedCode F w)) :
    isOrthCodeN u w = 0 := by
  have h' : inner6 (complexOps F) (embedCode F u) (embedCode F w) = cZero F := h
  have h0 : evalMc F (lanesToMcBias 384 (innerLanes8 u w)) = evalMc F mcZero := by
    rw [← embedCode_inner_eq_lanes, h', cScale_eq_mul, cMul_zero, evalMc_zero]
  have hm := evalMc_inj F h0
  revert hm; unfold isOrthCodeN; generalize innerLanes8 u w = L
  cases L with | mk r0 r1 r2 r3 i0 i1 i2 i3 =>
  intro ⟨⟨e0, e1, e2, e3⟩, ⟨e4, e5, e6, e7⟩⟩
  unfold diffEq lanesToMcBias mcZero muZero dZero at *; dsimp only at *
  rw [Nat.add_zero, Nat.zero_add] at e0 e1 e2 e3 e4 e5 e6 e7
  unfold isOrthLanesN; rw [e0, e1, e2, e3, e4, e5, e6, e7]; rfl

def mubDExpr3 : DExpr :=
  .add (.add (.add (.mul (.bvar 0 384) (.bvar 3 384)) (.mul (.bvar 1 384) (.bvar 2 384)))
             (.add (.mul (.bvar 2 384) (.bvar 1 384)) (.mul (.bvar 3 384) (.bvar 0 384))))
       (.add (.add (.mul (.bvar 4 384) (.bvar 7 384)) (.mul (.bvar 5 384) (.bvar 6 384)))
             (.add (.mul (.bvar 6 384) (.bvar 5 384)) (.mul (.bvar 7 384) (.bvar 4 384))))

def mubDExpr1 : DExpr :=
  .add (.add (.add (.mul (.bvar 0 384) (.bvar 1 384)) (.mul (.bvar 1 384) (.bvar 0 384)))
             (.scale 12 (.add (.mul (.bvar 2 384) (.bvar 3 384)) (.mul (.bvar 3 384) (.bvar 2 384)))))
       (.add (.add (.mul (.bvar 4 384) (.bvar 5 384)) (.mul (.bvar 5 384) (.bvar 4 384)))
             (.scale 12 (.add (.mul (.bvar 6 384) (.bvar 7 384)) (.mul (.bvar 7 384) (.bvar 6 384)))))

def mubDExpr2 : DExpr :=
  .add (.add (.add (.add (.mul (.bvar 0 384) (.bvar 2 384)) (.mul (.bvar 1 384) (.bvar 1 384)))
                   (.mul (.bvar 2 384) (.bvar 0 384)))
             (.scale 12 (.mul (.bvar 3 384) (.bvar 3 384))))
       (.add (.add (.add (.mul (.bvar 4 384) (.bvar 6 384)) (.mul (.bvar 5 384) (.bvar 5 384)))
                   (.mul (.bvar 6 384) (.bvar 4 384)))
             (.scale 12 (.mul (.bvar 7 384) (.bvar 7 384))))

def mubDExpr0 : DExpr :=
  .add (.add (.mul (.bvar 0 384) (.bvar 0 384))
             (.scale 12 (.add (.add (.mul (.bvar 1 384) (.bvar 3 384)) (.mul (.bvar 2 384) (.bvar 2 384)))
                              (.mul (.bvar 3 384) (.bvar 1 384)))))
       (.add (.mul (.bvar 4 384) (.bvar 4 384))
             (.scale 12 (.add (.add (.mul (.bvar 5 384) (.bvar 7 384)) (.mul (.bvar 6 384) (.bvar 6 384)))
                              (.mul (.bvar 7 384) (.bvar 5 384)))))

theorem lanes8_normSq_poly_bridge {R : Type} (F : OrderedF6Field R) (L : Lanes8) :
    let Z := lanesToMcBias 384 L
    let N := muAddP (muMulP Z.re Z.re) (muMulP Z.im Z.im)
    let nenv : List Nat := [L.r0, L.r1, L.r2, L.r3, L.i0, L.i1, L.i2, L.i3]
    evalDiff F N.c3 = rSub F (rNat F (2 * evalNExpr nenv mubLhs3)) (rNat F (2 * evalNExpr nenv mubRhs3)) ∧
    evalDiff F N.c1 = rSub F (rNat F (2 * evalNExpr nenv mubLhs1)) (rNat F (2 * evalNExpr nenv mubRhs1)) ∧
    evalDiff F N.c2 = rSub F (rNat F (evalNExpr nenv mubLhs2)) (rNat F (evalNExpr nenv mubRhs2)) ∧
    rSub F (evalDiff F N.c0) (rNat F 384) = rSub F (rNat F (evalNExpr nenv mubLhs0)) (rNat F (evalNExpr nenv mubRhs0)) := by
  cases L with | mk r0 r1 r2 r3 i0 i1 i2 i3 =>
  dsimp only
  let nenv : List Nat := [r0, r1, r2, r3, i0, i1, i2, i3]
  have e3 : evalDiff F (evalDExprN nenv mubDExpr3) =
            rSub F (rNat F (evalNExpr nenv (.mul (.cst 2) mubLhs3))) (rNat F (evalNExpr nenv (.mul (.cst 2) mubRhs3))) := by
    rw [evalDiff_dExprN, rNat_evalNExpr, rNat_evalNExpr]
    exact sPoly_eq F (mapRNat F nenv) (dExprToSExprN mubDExpr3) (.sub (nExprToSExpr (.mul (.cst 2) mubLhs3)) (nExprToSExpr (.mul (.cst 2) mubRhs3))) rfl
  have e1 : evalDiff F (evalDExprN nenv mubDExpr1) =
            rSub F (rNat F (evalNExpr nenv (.mul (.cst 2) mubLhs1))) (rNat F (evalNExpr nenv (.mul (.cst 2) mubRhs1))) := by
    rw [evalDiff_dExprN, rNat_evalNExpr, rNat_evalNExpr]
    exact sPoly_eq F (mapRNat F nenv) (dExprToSExprN mubDExpr1) (.sub (nExprToSExpr (.mul (.cst 2) mubLhs1)) (nExprToSExpr (.mul (.cst 2) mubRhs1))) rfl
  have e2 : evalDiff F (evalDExprN nenv mubDExpr2) =
            rSub F (rNat F (evalNExpr nenv mubLhs2)) (rNat F (evalNExpr nenv mubRhs2)) := by
    rw [evalDiff_dExprN, rNat_evalNExpr, rNat_evalNExpr]
    exact sPoly_eq F (mapRNat F nenv) (dExprToSExprN mubDExpr2) (.sub (nExprToSExpr mubLhs2) (nExprToSExpr mubRhs2)) rfl
  have e0 : rSub F (evalDiff F (evalDExprN nenv mubDExpr0)) (rNat F 384) =
            rSub F (rNat F (evalNExpr nenv mubLhs0)) (rNat F (evalNExpr nenv mubRhs0)) := by
    rw [evalDiff_dExprN, rNat_evalNExpr, rNat_evalNExpr]
    exact sPoly_eq F (mapRNat F nenv) (.sub (dExprToSExprN mubDExpr0) (.nat 384)) (.sub (nExprToSExpr mubLhs0) (nExprToSExpr mubRhs0)) rfl
  exact ⟨e3, e1, e2, e0⟩

theorem natMulLeftCancel2 : (a b : Nat) → 2 * a = 2 * b → a = b
  | 0, 0, _ => rfl
  | 0, b + 1, h => by rw [natMulAdd 2 b 1] at h; exact Nat.noConfusion h
  | a + 1, 0, h => by rw [natMulAdd 2 a 1] at h; exact Nat.noConfusion h
  | a + 1, b + 1, h => by
    rw [natMulAdd 2 a 1, natMulAdd 2 b 1] at h
    exact congrArg Nat.succ (natMulLeftCancel2 a b (natAddRightCancel 2 _ _ h))

theorem embedCode_normSq_iff_lanes384 {R : Type} (F : OrderedF6Field R) (u w : Code5) :
    cNormSq F (inner6 (complexOps F) (embedCode F u) (embedCode F w)) = rNat F 6 ↔
    cNormSq F (evalMc F (lanesToMcBias 384 (innerLanes8 u w))) = rNat F 384 := by
  have hlhs : cNormSq F (evalMc F (lanesToMcBias 384 (innerLanes8 u w))) =
              F.mul (rNat F 64) (cNormSq F (inner6 (complexOps F) (embedCode F u) (embedCode F w))) := by
    rw [← embedCode_inner_eq_lanes, cScale_eq_mul, cNormSq_mul]
    have h8sq : cNormSq F (cReal F (rNat F 8)) = rNat F 64 := by
      unfold cNormSq cReal; dsimp only; rw [rMul_zero, rAdd_zero, ← rNat_mul]
    rw [h8sq]
  have h384 : rNat F 384 = F.mul (rNat F 64) (rNat F 6) := rNat_mul F 64 6
  rw [hlhs, h384]
  exact ⟨fun h => congrArg (F.mul (rNat F 64)) h,
         fun h => rMul_left_cancel F (rNat_succ_ne_zero F 63) h⟩

theorem isMubCodeN_iff_mub {R : Type} (F : OrderedF6Field R) (u w : Code5) :
    isMubCodeN u w = 0 ↔
    cNormSq F (inner6 (complexOps F) (embedCode F u) (embedCode F w)) = rNat F 6 := by
  have hscale64 := embedCode_normSq_iff_lanes384 F u w
  let L := innerLanes8 u w
  let Z := lanesToMcBias 384 L
  let N := muAddP (muMulP Z.re Z.re) (muMulP Z.im Z.im)
  have ⟨b3, b1, b2, b0⟩ := lanes8_normSq_poly_bridge F L
  have hcore :
      (evalNExpr [L.r0, L.r1, L.r2, L.r3, L.i0, L.i1, L.i2, L.i3] mubLhs3 = evalNExpr [L.r0, L.r1, L.r2, L.r3, L.i0, L.i1, L.i2, L.i3] mubRhs3 ∧
       evalNExpr [L.r0, L.r1, L.r2, L.r3, L.i0, L.i1, L.i2, L.i3] mubLhs1 = evalNExpr [L.r0, L.r1, L.r2, L.r3, L.i0, L.i1, L.i2, L.i3] mubRhs1 ∧
       evalNExpr [L.r0, L.r1, L.r2, L.r3, L.i0, L.i1, L.i2, L.i3] mubLhs2 = evalNExpr [L.r0, L.r1, L.r2, L.r3, L.i0, L.i1, L.i2, L.i3] mubRhs2 ∧
       evalNExpr [L.r0, L.r1, L.r2, L.r3, L.i0, L.i1, L.i2, L.i3] mubLhs0 = evalNExpr [L.r0, L.r1, L.r2, L.r3, L.i0, L.i1, L.i2, L.i3] mubRhs0) ↔
      cNormSq F (evalMc F Z) = rNat F 384 := by
    change _ ↔ F.add (F.mul (evalMu F Z.re) (evalMu F Z.re)) (F.mul (evalMu F Z.im) (evalMu F Z.im)) = rNat F 384
    rw [← evalMu_mul, ← evalMu_mul, ← evalMu_add]
    refine ⟨fun ⟨e3, e1, e2, e0⟩ => ?_, fun hN => ?_⟩
    · have hc3 : evalDiff F N.c3 = F.zero := b3.trans ((rSub_eq_zero_iff F).mpr (congrArg (fun t => rNat F (2 * t)) e3))
      have hc1 : evalDiff F N.c1 = F.zero := b1.trans ((rSub_eq_zero_iff F).mpr (congrArg (fun t => rNat F (2 * t)) e1))
      have hc2 : evalDiff F N.c2 = F.zero := b2.trans ((rSub_eq_zero_iff F).mpr (congrArg (rNat F) e2))
      have hc0 : evalDiff F N.c0 = rNat F 384 := (rSub_eq_zero_iff F).mp (b0.trans ((rSub_eq_zero_iff F).mpr (congrArg (rNat F) e0)))
      change evalMu F N = rNat F 384
      unfold evalMu
      rw [hc0, hc1, hc2, hc3, rZero_mul, rAdd_zero, F.zero_add, rZero_mul, rAdd_zero]
    · have hmu : evalMu F N = evalMu F (muNat 384) := hN.trans (evalMu_nat F 384).symm
      have ⟨d0, d1, d2, d3⟩ := evalMu_inj F hmu
      have r3_0 : rSub F (rNat F (2 * evalNExpr [L.r0, L.r1, L.r2, L.r3, L.i0, L.i1, L.i2, L.i3] mubLhs3))
                         (rNat F (2 * evalNExpr [L.r0, L.r1, L.r2, L.r3, L.i0, L.i1, L.i2, L.i3] mubRhs3)) = F.zero :=
        b3.symm.trans ((evalDiff_congr F d3).trans (evalDiff_zero F))
      have r1_0 : rSub F (rNat F (2 * evalNExpr [L.r0, L.r1, L.r2, L.r3, L.i0, L.i1, L.i2, L.i3] mubLhs1))
                         (rNat F (2 * evalNExpr [L.r0, L.r1, L.r2, L.r3, L.i0, L.i1, L.i2, L.i3] mubRhs1)) = F.zero :=
        b1.symm.trans ((evalDiff_congr F d1).trans (evalDiff_zero F))
      have r2_0 : rSub F (rNat F (evalNExpr [L.r0, L.r1, L.r2, L.r3, L.i0, L.i1, L.i2, L.i3] mubLhs2))
                         (rNat F (evalNExpr [L.r0, L.r1, L.r2, L.r3, L.i0, L.i1, L.i2, L.i3] mubRhs2)) = F.zero :=
        b2.symm.trans ((evalDiff_congr F d2).trans (evalDiff_zero F))
      have r0_0 : rSub F (rNat F (evalNExpr [L.r0, L.r1, L.r2, L.r3, L.i0, L.i1, L.i2, L.i3] mubLhs0))
                         (rNat F (evalNExpr [L.r0, L.r1, L.r2, L.r3, L.i0, L.i1, L.i2, L.i3] mubRhs0)) = F.zero :=
        b0.symm.trans ((rSub_eq_zero_iff F).mpr ((evalDiff_congr F d0).trans (evalDiff_dPos F 384)))
      exact ⟨natMulLeftCancel2 _ _ (rNat_inj F _ _ ((rSub_eq_zero_iff F).mp r3_0)),
             natMulLeftCancel2 _ _ (rNat_inj F _ _ ((rSub_eq_zero_iff F).mp r1_0)),
             rNat_inj F _ _ ((rSub_eq_zero_iff F).mp r2_0),
             rNat_inj F _ _ ((rSub_eq_zero_iff F).mp r0_0)⟩
  exact (isMubLanesN_iff L).trans (hcore.trans hscale64.symm)

/-! ### Pillar M2 Sharpness Witness (`{I_6, symH 1, isoK}`) & Full Monomial-Gamma Orbit (`InF6Orbit`) -/

def scaleMat6 {R : Type} (ops : StarRingOps R) (s : R) (M : Mat6 R) : Mat6 R :=
  ⟨scaleVec6 ops s M.c0, scaleVec6 ops s M.c1, scaleVec6 ops s M.c2,
   scaleVec6 ops s M.c3, scaleVec6 ops s M.c4, scaleVec6 ops s M.c5⟩

def symH1C {R : Type} (F : OrderedF6Field R) : Mat6 (ComplexOver R) :=
  scaleMat6 (complexOps F) (cReal F (F.inv (rNat F 4))) (evalMat6 F fourSymH1Mc)

def isoKC {R : Type} (F : OrderedF6Field R) : Mat6 (ComplexOver R) :=
  scaleMat6 (complexOps F) (cReal F (F.inv (rNat F 4))) (evalMat6 F fourIsoKMc)

def dft6C {R : Type} (F : OrderedF6Field R) : Mat6 (ComplexOver R) :=
  scaleMat6 (complexOps F) (cReal F (F.inv (rNat F 4))) (evalMat6 F fourDft6Mc)

def dftIsoKC {R : Type} (F : OrderedF6Field R) : Mat6 (ComplexOver R) :=
  scaleMat6 (complexOps F) (cReal F (F.inv (rNat F 4))) (evalMat6 F fourDftIsoKMc)

def flatMcN (sq : MuCplx) (v : Vec6 MuCplx) : Nat :=
  andN (mcEqN (normSqElem mcOps v.x0) sq) (andN (mcEqN (normSqElem mcOps v.x1) sq)
    (andN (mcEqN (normSqElem mcOps v.x2) sq) (andN (mcEqN (normSqElem mcOps v.x3) sq)
      (andN (mcEqN (normSqElem mcOps v.x4) sq) (mcEqN (normSqElem mcOps v.x5) sq)))))

theorem flatMcN_sound {sq : MuCplx} {v : Vec6 MuCplx} (h : flatMcN sq v = 0) : HasFlatCoords mcOps sq v :=
  let ⟨h0, r1⟩ := andN_sound h; let ⟨h1, r2⟩ := andN_sound r1
  let ⟨h2, r3⟩ := andN_sound r2; let ⟨h3, r4⟩ := andN_sound r3
  let ⟨h4, h5⟩ := andN_sound r4
  ⟨mcEqN_sound h0, mcEqN_sound h1, mcEqN_sound h2, mcEqN_sound h3, mcEqN_sound h4, mcEqN_sound h5⟩

def unbMatMcN (H : Mat6 MuCplx) (sq : MuCplx) (z : Vec6 MuCplx) : Nat :=
  andN (mcEqN (normSqElem mcOps (inner6 mcOps H.c0 z)) sq)
    (andN (mcEqN (normSqElem mcOps (inner6 mcOps H.c1 z)) sq)
      (andN (mcEqN (normSqElem mcOps (inner6 mcOps H.c2 z)) sq)
        (andN (mcEqN (normSqElem mcOps (inner6 mcOps H.c3 z)) sq)
          (andN (mcEqN (normSqElem mcOps (inner6 mcOps H.c4 z)) sq)
                (mcEqN (normSqElem mcOps (inner6 mcOps H.c5 z)) sq)))))

theorem unbMatMcN_sound {H : Mat6 MuCplx} {sq : MuCplx} {z : Vec6 MuCplx}
    (h : unbMatMcN H sq z = 0) : IsUnbiasedToMat mcOps H sq z :=
  let ⟨h0, r1⟩ := andN_sound h; let ⟨h1, r2⟩ := andN_sound r1
  let ⟨h2, r3⟩ := andN_sound r2; let ⟨h3, r4⟩ := andN_sound r3
  let ⟨h4, h5⟩ := andN_sound r4
  ⟨mcEqN_sound h0, mcEqN_sound h1, mcEqN_sound h2, mcEqN_sound h3, mcEqN_sound h4, mcEqN_sound h5⟩

def unitDiagMcN (H : Mat6 MuCplx) (dsq : MuCplx) : Nat :=
  andN (mcEqN (inner6 mcOps H.c0 H.c0) dsq) (andN (mcEqN (inner6 mcOps H.c1 H.c1) dsq)
  (andN (mcEqN (inner6 mcOps H.c2 H.c2) dsq) (andN (mcEqN (inner6 mcOps H.c3 H.c3) dsq)
  (andN (mcEqN (inner6 mcOps H.c4 H.c4) dsq) (mcEqN (inner6 mcOps H.c5 H.c5) dsq)))))

def unitOrthAMcN (H : Mat6 MuCplx) : Nat :=
  andN (mcEqN (inner6 mcOps H.c0 H.c1) mcZero) (andN (mcEqN (inner6 mcOps H.c0 H.c2) mcZero)
  (andN (mcEqN (inner6 mcOps H.c0 H.c3) mcZero) (andN (mcEqN (inner6 mcOps H.c0 H.c4) mcZero)
  (andN (mcEqN (inner6 mcOps H.c0 H.c5) mcZero) (andN (mcEqN (inner6 mcOps H.c1 H.c2) mcZero)
  (andN (mcEqN (inner6 mcOps H.c1 H.c3) mcZero) (mcEqN (inner6 mcOps H.c1 H.c4) mcZero)))))))

def unitOrthBMcN (H : Mat6 MuCplx) : Nat :=
  andN (mcEqN (inner6 mcOps H.c1 H.c5) mcZero) (andN (mcEqN (inner6 mcOps H.c2 H.c3) mcZero)
  (andN (mcEqN (inner6 mcOps H.c2 H.c4) mcZero) (andN (mcEqN (inner6 mcOps H.c2 H.c5) mcZero)
  (andN (mcEqN (inner6 mcOps H.c3 H.c4) mcZero) (andN (mcEqN (inner6 mcOps H.c3 H.c5) mcZero)
        (mcEqN (inner6 mcOps H.c4 H.c5) mcZero))))))

def unitColsMcN (H : Mat6 MuCplx) (dsq : MuCplx) : Nat :=
  andN (unitDiagMcN H dsq) (andN (unitOrthAMcN H) (unitOrthBMcN H))

theorem unitDiagMcN_sound {H : Mat6 MuCplx} {dsq : MuCplx} (h : unitDiagMcN H dsq = 0) :
    mcEq (inner6 mcOps H.c0 H.c0) dsq ∧ mcEq (inner6 mcOps H.c1 H.c1) dsq ∧
    mcEq (inner6 mcOps H.c2 H.c2) dsq ∧ mcEq (inner6 mcOps H.c3 H.c3) dsq ∧
    mcEq (inner6 mcOps H.c4 H.c4) dsq ∧ mcEq (inner6 mcOps H.c5 H.c5) dsq :=
  let ⟨d0, r⟩ := andN_sound h; let ⟨d1, r⟩ := andN_sound r; let ⟨d2, r⟩ := andN_sound r
  let ⟨d3, r⟩ := andN_sound r; let ⟨d4, d5⟩ := andN_sound r
  ⟨mcEqN_sound d0, mcEqN_sound d1, mcEqN_sound d2, mcEqN_sound d3, mcEqN_sound d4, mcEqN_sound d5⟩

theorem unitOrthAMcN_sound {H : Mat6 MuCplx} (h : unitOrthAMcN H = 0) :
    mcEq (inner6 mcOps H.c0 H.c1) mcZero ∧ mcEq (inner6 mcOps H.c0 H.c2) mcZero ∧
    mcEq (inner6 mcOps H.c0 H.c3) mcZero ∧ mcEq (inner6 mcOps H.c0 H.c4) mcZero ∧
    mcEq (inner6 mcOps H.c0 H.c5) mcZero ∧ mcEq (inner6 mcOps H.c1 H.c2) mcZero ∧
    mcEq (inner6 mcOps H.c1 H.c3) mcZero ∧ mcEq (inner6 mcOps H.c1 H.c4) mcZero :=
  let ⟨o0, r⟩ := andN_sound h; let ⟨o1, r⟩ := andN_sound r; let ⟨o2, r⟩ := andN_sound r
  let ⟨o3, r⟩ := andN_sound r; let ⟨o4, r⟩ := andN_sound r; let ⟨o5, r⟩ := andN_sound r
  let ⟨o6, o7⟩ := andN_sound r
  ⟨mcEqN_sound o0, mcEqN_sound o1, mcEqN_sound o2, mcEqN_sound o3,
   mcEqN_sound o4, mcEqN_sound o5, mcEqN_sound o6, mcEqN_sound o7⟩

theorem unitOrthBMcN_sound {H : Mat6 MuCplx} (h : unitOrthBMcN H = 0) :
    mcEq (inner6 mcOps H.c1 H.c5) mcZero ∧ mcEq (inner6 mcOps H.c2 H.c3) mcZero ∧
    mcEq (inner6 mcOps H.c2 H.c4) mcZero ∧ mcEq (inner6 mcOps H.c2 H.c5) mcZero ∧
    mcEq (inner6 mcOps H.c3 H.c4) mcZero ∧ mcEq (inner6 mcOps H.c3 H.c5) mcZero ∧
    mcEq (inner6 mcOps H.c4 H.c5) mcZero :=
  let ⟨o0, r⟩ := andN_sound h; let ⟨o1, r⟩ := andN_sound r; let ⟨o2, r⟩ := andN_sound r
  let ⟨o3, r⟩ := andN_sound r; let ⟨o4, r⟩ := andN_sound r; let ⟨o5, o6⟩ := andN_sound r
  ⟨mcEqN_sound o0, mcEqN_sound o1, mcEqN_sound o2, mcEqN_sound o3,
   mcEqN_sound o4, mcEqN_sound o5, mcEqN_sound o6⟩

theorem unitColsMcN_sound {H : Mat6 MuCplx} {dsq : MuCplx}
    (h : unitColsMcN H dsq = 0) : IsScaledUnitaryCols mcOps H dsq :=
  let ⟨hd, r⟩ := andN_sound h; let ⟨ha, hb⟩ := andN_sound r
  let d := unitDiagMcN_sound hd; let a := unitOrthAMcN_sound ha; let b := unitOrthBMcN_sound hb
  ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2,
   a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1, a.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2,
   b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2⟩

theorem s4_inv16_relations {R : Type} (F : OrderedF6Field R) :
    let s4 := cReal F (F.inv (rNat F 4))
    cMul F (cMul F (cConj F s4) s4) (cReal F (rNat F 16)) = cReal F F.one ∧
    cMul F (cMul F (cConj F s4) s4) (cReal F (rNat F 96)) = cReal F (rNat F 6) ∧
    F.mul (cNormSq F (cMul F (cConj F s4) s4)) (rNat F 1536) = rNat F 6 := by
  dsimp only
  let s4 := cReal F (F.inv (rNat F 4))
  have h4ne := rNat_succ_ne_zero F 3
  have h16ne := rNat_succ_ne_zero F 15
  have hs4_16 : cMul F (cMul F (cConj F s4) s4) (cReal F (rNat F 16)) = cReal F F.one := by
    rw [cConj_real, cReal_mul, cReal_mul]
    apply congrArg (cReal F)
    have h16 : rNat F 16 = F.mul (rNat F 4) (rNat F 4) := rNat_mul F 4 4
    rw [h16, F.mul_assoc (F.inv (rNat F 4)), ← F.mul_assoc (F.inv (rNat F 4)) (rNat F 4),
        rInv_mul F h4ne, F.one_mul, rInv_mul F h4ne]
  have hs4_96 : cMul F (cMul F (cConj F s4) s4) (cReal F (rNat F 96)) = cReal F (rNat F 6) := by
    have h96 : cReal F (rNat F 96) = cMul F (cReal F (rNat F 16)) (cReal F (rNat F 6)) := by
      rw [cReal_mul, ← rNat_mul]
    rw [h96, ← cMul_assoc, hs4_16, cReal_mul, F.one_mul]
  have hs4_1536 : F.mul (cNormSq F (cMul F (cConj F s4) s4)) (rNat F 1536) = rNat F 6 := by
    have hsq16 : cMul F (cConj F s4) s4 = cReal F (F.inv (rNat F 16)) := by
      have h1 : cMul F (cMul F (cConj F s4) s4) (cReal F (rNat F 16)) =
                cMul F (cReal F (F.inv (rNat F 16))) (cReal F (rNat F 16)) := by
        rw [hs4_16, cReal_mul, rInv_mul F h16ne]
      rw [cConj_real, cReal_mul] at h1 ⊢
      apply congrArg (cReal F)
      exact rMul_right_cancel F h16ne (cReal_inj F (by rw [← cReal_mul, h1, cReal_mul]))
    rw [hsq16]; unfold cNormSq cReal; dsimp only; rw [rMul_zero, rAdd_zero]
    have h1536 : rNat F 1536 = F.mul (rNat F 16) (F.mul (rNat F 16) (rNat F 6)) := by
      rw [← rNat_mul, ← rNat_mul]
    rw [h1536, F.mul_assoc (F.inv (rNat F 16)), ← F.mul_assoc (F.inv (rNat F 16)) (rNat F 16),
        rInv_mul F h16ne, F.one_mul, ← F.mul_assoc, rInv_mul F h16ne, F.one_mul]
  exact ⟨hs4_16, hs4_96, hs4_1536⟩

theorem lift_flat_s4 {R : Type} (F : OrderedF6Field R) (v : Vec6 MuCplx)
    (hv : flatMcN (mcNat 16) v = 0) :
    HasFlatCoords (complexOps F) (cReal F F.one)
      (scaleVec6 (complexOps F) (cReal F (F.inv (rNat F 4))) (evalVec6 F v)) := by
  let s4 := cReal F (F.inv (rNat F 4))
  have ⟨h0, h1, h2, h3, h4, h5⟩ := flatMcN_sound hv
  have hs4_16 := (s4_inv16_relations F).1
  have one_coord : ∀ z : MuCplx, mcEq (normSqElem mcOps z) (mcNat 16) →
      normSqElem (complexOps F) (cMul F s4 (evalMc F z)) = cReal F F.one := fun z hz => by
    unfold normSqElem; dsimp only [complexOps]
    rw [cConj_mul, cMul_assoc F (cConj F s4), cMul_left_comm F (cConj F (evalMc F z)) s4,
        ← cMul_assoc F (cConj F s4) s4]
    change cMul F (cMul F (cConj F s4) s4) (normSqElem (complexOps F) (evalMc F z)) = cReal F F.one
    rw [evalMc_normSqElem, evalMc_eq F hz, evalMc_nat, hs4_16]
  exact ⟨one_coord _ h0, one_coord _ h1, one_coord _ h2, one_coord _ h3, one_coord _ h4, one_coord _ h5⟩

theorem lift_unit_s4 {R : Type} (F : OrderedF6Field R) (M : Mat6 MuCplx)
    (hM : unitColsMcN M (mcNat 96) = 0) :
    IsScaledUnitaryCols (complexOps F)
      (scaleMat6 (complexOps F) (cReal F (F.inv (rNat F 4))) (evalMat6 F M)) (cReal F (rNat F 6)) := by
  let s4 := cReal F (F.inv (rNat F 4))
  have ⟨d0, d1, d2, d3, d4, d5, o01, o02, o03, o04, o05, o12, o13, o14, o15, o23, o24, o25, o34, o35, o45⟩ := unitColsMcN_sound hM
  have hs4_96 := (s4_inv16_relations F).2.1
  have diag_c : ∀ u : Vec6 MuCplx, mcEq (inner6 mcOps u u) (mcNat 96) →
      inner6 (complexOps F) (scaleVec6 (complexOps F) s4 (evalVec6 F u)) (scaleVec6 (complexOps F) s4 (evalVec6 F u)) =
      cReal F (rNat F 6) := fun u hu => by
    rw [inner6_scaleVec6, evalMc_inner6, evalMc_eq F hu, evalMc_nat, hs4_96]
  have orth_c : ∀ u w : Vec6 MuCplx, mcEq (inner6 mcOps u w) mcZero →
      IsOrthogonalPair (complexOps F) (scaleVec6 (complexOps F) s4 (evalVec6 F u)) (scaleVec6 (complexOps F) s4 (evalVec6 F w)) := fun u w ho => by
    change inner6 (complexOps F) (scaleVec6 (complexOps F) s4 (evalVec6 F u)) (scaleVec6 (complexOps F) s4 (evalVec6 F w)) = cZero F
    rw [inner6_scaleVec6, evalMc_inner6, evalMc_eq F ho, evalMc_zero, cMul_zero]
  exact ⟨diag_c _ d0, diag_c _ d1, diag_c _ d2, diag_c _ d3, diag_c _ d4, diag_c _ d5,
         orth_c _ _ o01, orth_c _ _ o02, orth_c _ _ o03, orth_c _ _ o04, orth_c _ _ o05,
         orth_c _ _ o12, orth_c _ _ o13, orth_c _ _ o14, orth_c _ _ o15,
         orth_c _ _ o23, orth_c _ _ o24, orth_c _ _ o25,
         orth_c _ _ o34, orth_c _ _ o35, orth_c _ _ o45⟩

theorem lift_unb_s4 {R : Type} (F : OrderedF6Field R) (H : Mat6 MuCplx) (z : Vec6 MuCplx)
    (hz : unbMatMcN H (mcNat 1536) z = 0) :
    IsUnbiasedToMat (complexOps F)
      (scaleMat6 (complexOps F) (cReal F (F.inv (rNat F 4))) (evalMat6 F H)) (cReal F (rNat F 6))
      (scaleVec6 (complexOps F) (cReal F (F.inv (rNat F 4))) (evalVec6 F z)) := by
  let s4 := cReal F (F.inv (rNat F 4))
  have ⟨u0, u1, u2, u3, u4, u5⟩ := unbMatMcN_sound hz
  have hs4_1536 := (s4_inv16_relations F).2.2
  have col_c : ∀ c : Vec6 MuCplx, mcEq (normSqElem mcOps (inner6 mcOps c z)) (mcNat 1536) →
      normSqElem (complexOps F) (inner6 (complexOps F) (scaleVec6 (complexOps F) s4 (evalVec6 F c))
                                                       (scaleVec6 (complexOps F) s4 (evalVec6 F z))) =
      cReal F (rNat F 6) := fun c hc => by
    rw [inner6_scaleVec6, cNormSq_eq_elem, cNormSq_mul, evalMc_inner6]
    have hns : cReal F (cNormSq F (evalMc F (inner6 mcOps c z))) = cReal F (rNat F 1536) := by
      rw [← cNormSq_eq_elem, evalMc_normSqElem, evalMc_eq F hc, evalMc_nat]
    rw [cReal_inj F hns, hs4_1536]
  exact ⟨col_c _ u0, col_c _ u1, col_c _ u2, col_c _ u3, col_c _ u4, col_c _ u5⟩

/-- **Pillar M2 Boundary Sharpness Theorem A (`symH 1 = F_2 ⊗ F_3`)**:
    `{I_6, symH 1, isoK}` forms an exact certified 3-MUB system over ANY `OrderedF6Field R`,
    establishing that dimension 6 admits a 3-MUB triplet through `symH 1 = F_2 ⊗ F_3` while
    forbidding any 19th unbiased state or 4th MUB. -/
theorem m2_isolated_triple_is_three_mub {R : Type} (F : OrderedF6Field R) :
    IsCertifiedThreeMubSystem (complexOps F) (symH1C F) (isoKC F)
      (cReal F F.one) (cReal F (rNat F 6)) (cReal F (rNat F 6)) :=
  ⟨lift_flat_s4 F fourSymH1Mc.c0 rfl, lift_flat_s4 F fourSymH1Mc.c1 rfl,
   lift_flat_s4 F fourSymH1Mc.c2 rfl, lift_flat_s4 F fourSymH1Mc.c3 rfl,
   lift_flat_s4 F fourSymH1Mc.c4 rfl, lift_flat_s4 F fourSymH1Mc.c5 rfl,
   lift_unit_s4 F fourSymH1Mc rfl, lift_unit_s4 F fourIsoKMc rfl,
   ⟨lift_flat_s4 F fourIsoKMc.c0 rfl, lift_unb_s4 F fourSymH1Mc fourIsoKMc.c0 rfl⟩,
   ⟨lift_flat_s4 F fourIsoKMc.c1 rfl, lift_unb_s4 F fourSymH1Mc fourIsoKMc.c1 rfl⟩,
   ⟨lift_flat_s4 F fourIsoKMc.c2 rfl, lift_unb_s4 F fourSymH1Mc fourIsoKMc.c2 rfl⟩,
   ⟨lift_flat_s4 F fourIsoKMc.c3 rfl, lift_unb_s4 F fourSymH1Mc fourIsoKMc.c3 rfl⟩,
   ⟨lift_flat_s4 F fourIsoKMc.c4 rfl, lift_unb_s4 F fourSymH1Mc fourIsoKMc.c4 rfl⟩,
   ⟨lift_flat_s4 F fourIsoKMc.c5 rfl, lift_unb_s4 F fourSymH1Mc fourIsoKMc.c5 rfl⟩⟩

/-- **Pillar M2 Boundary Sharpness Theorem B (`DFT-6`)**:
    `{I_6, DFT_6, dftIsoK}` forms an exact certified 3-MUB system over ANY `OrderedF6Field R`. -/
theorem m2_dft6_admits_three_mub {R : Type} (F : OrderedF6Field R) :
    IsCertifiedThreeMubSystem (complexOps F) (dft6C F) (dftIsoKC F)
      (cReal F F.one) (cReal F (rNat F 6)) (cReal F (rNat F 6)) :=
  ⟨lift_flat_s4 F fourDft6Mc.c0 rfl, lift_flat_s4 F fourDft6Mc.c1 rfl,
   lift_flat_s4 F fourDft6Mc.c2 rfl, lift_flat_s4 F fourDft6Mc.c3 rfl,
   lift_flat_s4 F fourDft6Mc.c4 rfl, lift_flat_s4 F fourDft6Mc.c5 rfl,
   lift_unit_s4 F fourDft6Mc rfl, lift_unit_s4 F fourDftIsoKMc rfl,
   ⟨lift_flat_s4 F fourDftIsoKMc.c0 rfl, lift_unb_s4 F fourDft6Mc fourDftIsoKMc.c0 rfl⟩,
   ⟨lift_flat_s4 F fourDftIsoKMc.c1 rfl, lift_unb_s4 F fourDft6Mc fourDftIsoKMc.c1 rfl⟩,
   ⟨lift_flat_s4 F fourDftIsoKMc.c2 rfl, lift_unb_s4 F fourDft6Mc fourDftIsoKMc.c2 rfl⟩,
   ⟨lift_flat_s4 F fourDftIsoKMc.c3 rfl, lift_unb_s4 F fourDft6Mc fourDftIsoKMc.c3 rfl⟩,
   ⟨lift_flat_s4 F fourDftIsoKMc.c4 rfl, lift_unb_s4 F fourDft6Mc fourDftIsoKMc.c4 rfl⟩,
   ⟨lift_flat_s4 F fourDftIsoKMc.c5 rfl, lift_unb_s4 F fourDft6Mc fourDftIsoKMc.c5 rfl⟩⟩

/-! ### Full Monomial & Gamma-Equivalence Orbit `InF6Orbit` + CRT Equivalence of `DFT-6` -/

inductive Fin6 where
  | f0 | f1 | f2 | f3 | f4 | f5

inductive GammaOp where
  | id | conj | trans | dagger

def fin6Eq (i j : Fin6) : Bool :=
  Fin6.casesOn i
    (Fin6.casesOn j true false false false false false)
    (Fin6.casesOn j false true false false false false)
    (Fin6.casesOn j false false true false false false)
    (Fin6.casesOn j false false false true false false)
    (Fin6.casesOn j false false false false true false)
    (Fin6.casesOn j false false false false false true)

theorem fin6Eq_refl : (i : Fin6) → fin6Eq i i = true
  | .f0 => rfl | .f1 => rfl | .f2 => rfl | .f3 => rfl | .f4 => rfl | .f5 => rfl

theorem fin6Eq_true : (i j : Fin6) → fin6Eq i j = true → i = j := by
  intro i j h; cases i <;> cases j <;> first | rfl | exact Bool.noConfusion h

def vecAt6 {α : Type} (v : Vec6 α) : Fin6 → α
  | .f0 => v.x0 | .f1 => v.x1 | .f2 => v.x2 | .f3 => v.x3 | .f4 => v.x4 | .f5 => v.x5

def vecOfFn6 {α : Type} (f : Fin6 → α) : Vec6 α :=
  ⟨f .f0, f .f1, f .f2, f .f3, f .f4, f .f5⟩

theorem vecAt6_vecOfFn6 {α : Type} (f : Fin6 → α) (k : Fin6) : vecAt6 (vecOfFn6 f) k = f k := by
  cases k <;> rfl

def matCol6 {α : Type} (M : Mat6 α) : Fin6 → Vec6 α
  | .f0 => M.c0 | .f1 => M.c1 | .f2 => M.c2 | .f3 => M.c3 | .f4 => M.c4 | .f5 => M.c5

def matAt6 {α : Type} (M : Mat6 α) (r c : Fin6) : α := vecAt6 (matCol6 M c) r

def IsPerm6 (fwd inv : Fin6 → Fin6) : Prop :=
  (∀ i, inv (fwd i) = i) ∧ (∀ i, fwd (inv i) = i)

def sum6C {R : Type} (F : OrderedF6Field R) (f : Fin6 → ComplexOver R) : ComplexOver R :=
  cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cZero F) (f .f0)) (f .f1)) (f .f2)) (f .f3)) (f .f4)) (f .f5)

theorem sum6C_congr {R : Type} (F : OrderedF6Field R) {f g : Fin6 → ComplexOver R}
    (h : ∀ i, f i = g i) : sum6C F f = sum6C F g := by
  unfold sum6C; rw [h .f0, h .f1, h .f2, h .f3, h .f4, h .f5]

theorem sum6C_add {R : Type} (F : OrderedF6Field R) (f g : Fin6 → ComplexOver R) :
    sum6C F (fun i => cAdd F (f i) (g i)) = cAdd F (sum6C F f) (sum6C F g) := by
  unfold sum6C; dsimp only; rw [cZero_add, cZero_add, cZero_add]
  symm
  rw [cAdd_swap4 F _ (f .f5) _ (g .f5), cAdd_swap4 F _ (f .f4) _ (g .f4), cAdd_swap4 F _ (f .f3) _ (g .f3),
      cAdd_swap4 F _ (f .f2) _ (g .f2), cAdd_swap4 F (f .f0) (f .f1) (g .f0) (g .f1)]

theorem sum6C_scale {R : Type} (F : OrderedF6Field R) (c : ComplexOver R) (f : Fin6 → ComplexOver R) :
    sum6C F (fun i => cMul F c (f i)) = cMul F c (sum6C F f) := by
  unfold sum6C; dsimp only; rw [cZero_add, cZero_add, ← cLeft_distrib, ← cLeft_distrib, ← cLeft_distrib, ← cLeft_distrib, ← cLeft_distrib]

theorem sum6C_conj {R : Type} (F : OrderedF6Field R) (f : Fin6 → ComplexOver R) :
    sum6C F (fun i => cConj F (f i)) = cConj F (sum6C F f) := by
  unfold sum6C; dsimp only; rw [cZero_add, cZero_add, ← cConj_add, ← cConj_add, ← cConj_add, ← cConj_add, ← cConj_add]

theorem sum6C_comm {R : Type} (F : OrderedF6Field R) (g : Fin6 → Fin6 → ComplexOver R) :
    sum6C F (fun i => sum6C F (fun k => g i k)) = sum6C F (fun k => sum6C F (fun i => g i k)) := by
  change cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cZero F) (sum6C F (g .f0))) (sum6C F (g .f1)))
                                (sum6C F (g .f2))) (sum6C F (g .f3))) (sum6C F (g .f4))) (sum6C F (g .f5)) =
         sum6C F (fun k => sum6C F (fun i => g i k))
  rw [cZero_add, ← sum6C_add, ← sum6C_add, ← sum6C_add, ← sum6C_add, ← sum6C_add]
  exact sum6C_congr F (fun k => by unfold sum6C; dsimp only; rw [cZero_add])

def delta6C {R : Type} (F : OrderedF6Field R) (i j : Fin6) (v : ComplexOver R) : ComplexOver R :=
  match fin6Eq i j with | true => v | false => cZero F

theorem sum6C_delta_right {R : Type} (F : OrderedF6Field R) (i : Fin6) (v : ComplexOver R) :
    sum6C F (fun k => delta6C F i k v) = v := by
  cases i
  · unfold sum6C delta6C fin6Eq; dsimp only; rw [cZero_add, cAdd_zero, cAdd_zero, cAdd_zero, cAdd_zero, cAdd_zero]
  · unfold sum6C delta6C fin6Eq; dsimp only; rw [cZero_add, cZero_add, cAdd_zero, cAdd_zero, cAdd_zero, cAdd_zero]
  · unfold sum6C delta6C fin6Eq; dsimp only; rw [cZero_add, cZero_add, cZero_add, cAdd_zero, cAdd_zero, cAdd_zero]
  · unfold sum6C delta6C fin6Eq; dsimp only; rw [cZero_add, cZero_add, cZero_add, cZero_add, cAdd_zero, cAdd_zero]
  · unfold sum6C delta6C fin6Eq; dsimp only; rw [cZero_add, cZero_add, cZero_add, cZero_add, cZero_add, cAdd_zero]
  · unfold sum6C delta6C fin6Eq; dsimp only; rw [cZero_add, cZero_add, cZero_add, cZero_add, cZero_add, cZero_add]

theorem sum6C_delta_left {R : Type} (F : OrderedF6Field R) (k : Fin6) (v : ComplexOver R) :
    sum6C F (fun i => delta6C F i k v) = v := by
  cases k
  · unfold sum6C delta6C fin6Eq; dsimp only; rw [cZero_add, cAdd_zero, cAdd_zero, cAdd_zero, cAdd_zero, cAdd_zero]
  · unfold sum6C delta6C fin6Eq; dsimp only; rw [cZero_add, cZero_add, cAdd_zero, cAdd_zero, cAdd_zero, cAdd_zero]
  · unfold sum6C delta6C fin6Eq; dsimp only; rw [cZero_add, cZero_add, cZero_add, cAdd_zero, cAdd_zero, cAdd_zero]
  · unfold sum6C delta6C fin6Eq; dsimp only; rw [cZero_add, cZero_add, cZero_add, cZero_add, cAdd_zero, cAdd_zero]
  · unfold sum6C delta6C fin6Eq; dsimp only; rw [cZero_add, cZero_add, cZero_add, cZero_add, cZero_add, cAdd_zero]
  · unfold sum6C delta6C fin6Eq; dsimp only; rw [cZero_add, cZero_add, cZero_add, cZero_add, cZero_add, cZero_add]

theorem sum6C_perm6 {R : Type} (F : OrderedF6Field R) {pf pi : Fin6 → Fin6} (hp : IsPerm6 pf pi)
    (f : Fin6 → ComplexOver R) :
    sum6C F (fun i => f (pf i)) = sum6C F f := by
  have hL : ∀ i : Fin6, f (pf i) = sum6C F (fun k => delta6C F (pf i) k (f k)) := fun i => by
    have hs : sum6C F (fun k => delta6C F (pf i) k (f k)) = sum6C F (fun k => delta6C F (pf i) k (f (pf i))) :=
      sum6C_congr F (fun k => by
        unfold delta6C
        cases hb : fin6Eq (pf i) k with
        | false => rfl
        | true => rw [fin6Eq_true _ _ hb])
    rw [hs, sum6C_delta_right]
  have hdp : ∀ i k : Fin6, delta6C F (pf i) k (f k) = delta6C F i (pi k) (f k) := fun i k => by
    unfold delta6C
    cases h1 : fin6Eq (pf i) k with
    | true =>
      have heq : i = pi k := by rw [← hp.1 i, fin6Eq_true _ _ h1]
      rw [heq, fin6Eq_refl]
    | false =>
      cases h2 : fin6Eq i (pi k) with
      | false => rfl
      | true =>
        have heq : pf i = k := by rw [fin6Eq_true _ _ h2, hp.2]
        rw [heq, fin6Eq_refl] at h1; exact Bool.noConfusion h1
  have step1 : sum6C F (fun i => f (pf i)) = sum6C F (fun i => sum6C F (fun k => delta6C F (pf i) k (f k))) :=
    sum6C_congr F hL
  have step2 : sum6C F (fun k => sum6C F (fun i => delta6C F (pf i) k (f k))) =
      sum6C F (fun k => sum6C F (fun i => delta6C F i (pi k) (f k))) :=
    sum6C_congr F (fun k => sum6C_congr F (fun i => hdp i k))
  have step3 : sum6C F (fun k => sum6C F (fun i => delta6C F i (pi k) (f k))) = sum6C F f :=
    sum6C_congr F (fun k => sum6C_delta_left F (pi k) (f k))
  rw [step1, sum6C_comm, step2, step3]

theorem symH1C_symm {R : Type} (F : OrderedF6Field R) (r c : Fin6) :
    matAt6 (symH1C F) r c = matAt6 (symH1C F) c r := by
  cases r <;> cases c <;> rfl

def gammaEntry {R : Type} (F : OrderedF6Field R) (g : GammaOp) (M : Mat6 (ComplexOver R)) (r c : Fin6) : ComplexOver R :=
  match g with
  | .id     => matAt6 M r c
  | .conj   => cConj F (matAt6 M r c)
  | .trans  => matAt6 M c r
  | .dagger => cConj F (matAt6 M c r)

/-- Full Monomial & Gamma-Equivalence Orbit of `symH 1 = F_2 ⊗ F_3` (which includes `DFT-6`):
    `H = D_1 · P_1 · (symH 1)^γ · P_2 · D_2` with `γ ∈ {id, conj, T, †}`, `P_1, P_2 ∈ S_6`, and unit-modulus diagonals `D_1, D_2`. -/
def InF6Orbit {R : Type} (F : OrderedF6Field R) (H : Mat6 (ComplexOver R)) : Prop :=
  ∃ (g : GammaOp) (p1f p1i p2f p2i : Fin6 → Fin6) (d1 d2 : Vec6 (ComplexOver R)),
    IsPerm6 p1f p1i ∧ IsPerm6 p2f p2i ∧
    HasFlatCoords (complexOps F) (cReal F F.one) d1 ∧
    HasFlatCoords (complexOps F) (cReal F F.one) d2 ∧
    ∀ r c : Fin6, matAt6 H r c =
      cMul F (vecAt6 d1 r) (cMul F (gammaEntry F g (symH1C F) (p1f r) (p2f c)) (vecAt6 d2 c))

def idFin6 (i : Fin6) : Fin6 := i

def crtRowFwd : Fin6 → Fin6
  | .f0 => .f0 | .f1 => .f4 | .f2 => .f2 | .f3 => .f3 | .f4 => .f1 | .f5 => .f5

def crtColFwd : Fin6 → Fin6
  | .f0 => .f0 | .f1 => .f5 | .f2 => .f1 | .f3 => .f3 | .f4 => .f2 | .f5 => .f4

def crtColInv : Fin6 → Fin6
  | .f0 => .f0 | .f1 => .f2 | .f2 => .f4 | .f3 => .f3 | .f4 => .f5 | .f5 => .f1

def unitOnesVec6 {R : Type} (F : OrderedF6Field R) : Vec6 (ComplexOver R) :=
  ⟨cOne F, cOne F, cOne F, cOne F, cOne F, cOne F⟩

theorem unitOnesVec6_flat {R : Type} (F : OrderedF6Field R) :
    HasFlatCoords (complexOps F) (cReal F F.one) (unitOnesVec6 F) := by
  have h1 : normSqElem (complexOps F) (cOne F) = cReal F F.one := by
    rw [cNormSq_eq_elem]; unfold cNormSq cOne; dsimp only; rw [F.one_mul, rMul_zero, rAdd_zero]
  exact ⟨h1, h1, h1, h1, h1, h1⟩

theorem symH1_in_f6_orbit {R : Type} (F : OrderedF6Field R) : InF6Orbit F (symH1C F) :=
  ⟨.id, idFin6, idFin6, idFin6, idFin6, unitOnesVec6 F, unitOnesVec6 F,
   ⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun _ => rfl, fun _ => rfl⟩,
   unitOnesVec6_flat F, unitOnesVec6_flat F,
   fun r c => by
     have hd1 : vecAt6 (unitOnesVec6 F) r = cOne F := by cases r <;> rfl
     have hd2 : vecAt6 (unitOnesVec6 F) c = cOne F := by cases c <;> rfl
     rw [hd1, hd2, cMul_one, cOne_mul]; rfl⟩

theorem fourDft6_crt_eq (r c : Fin6) :
    matAt6 fourDft6Mc r c = matAt6 fourSymH1Mc (crtRowFwd r) (crtColFwd c) := by
  cases r <;> cases c <;> rfl

theorem dft6_in_f6_orbit {R : Type} (F : OrderedF6Field R) : InF6Orbit F (dft6C F) :=
  ⟨.id, crtRowFwd, crtRowFwd, crtColFwd, crtColInv, unitOnesVec6 F, unitOnesVec6 F,
   ⟨fun i => by cases i <;> rfl, fun i => by cases i <;> rfl⟩,
   ⟨fun i => by cases i <;> rfl, fun i => by cases i <;> rfl⟩,
   unitOnesVec6_flat F, unitOnesVec6_flat F,
   fun r c => by
     have hd1 : vecAt6 (unitOnesVec6 F) r = cOne F := by cases r <;> rfl
     have hd2 : vecAt6 (unitOnesVec6 F) c = cOne F := by cases c <;> rfl
     rw [hd1, hd2, cMul_one, cOne_mul]
     have hscale : ∀ (M : Mat6 MuCplx) (i j : Fin6),
         matAt6 (scaleMat6 (complexOps F) (cReal F (F.inv (rNat F 4))) (evalMat6 F M)) i j =
         cMul F (cReal F (F.inv (rNat F 4))) (evalMc F (matAt6 M i j)) := fun M i j => by
       cases i <;> cases j <;> rfl
     unfold dft6C symH1C gammaEntry
     rw [hscale, hscale, fourDft6_crt_eq]⟩

theorem inner6_eq_sum6C {R : Type} (F : OrderedF6Field R) (u w : Vec6 (ComplexOver R)) :
    inner6 (complexOps F) u w = sum6C F (fun r => cMul F (cConj F (vecAt6 u r)) (vecAt6 w r)) := rfl

theorem flat_at6 {R : Type} (F : OrderedF6Field R) {d : R} {v : Vec6 (ComplexOver R)}
    (hf : HasFlatCoords (complexOps F) (cReal F d) v) (i : Fin6) : cNormSq F (vecAt6 v i) = d := by
  cases i
  · exact cReal_inj F ((cNormSq_eq_elem F _).symm.trans hf.1)
  · exact cReal_inj F ((cNormSq_eq_elem F _).symm.trans hf.2.1)
  · exact cReal_inj F ((cNormSq_eq_elem F _).symm.trans hf.2.2.1)
  · exact cReal_inj F ((cNormSq_eq_elem F _).symm.trans hf.2.2.2.1)
  · exact cReal_inj F ((cNormSq_eq_elem F _).symm.trans hf.2.2.2.2.1)
  · exact cReal_inj F ((cNormSq_eq_elem F _).symm.trans hf.2.2.2.2.2)

theorem unbiased_col_at6 {R : Type} (F : OrderedF6Field R) {H : Mat6 (ComplexOver R)} {d s : R} {u : Vec6 (ComplexOver R)}
    (hu : IsUnbiasedToPair (complexOps F) H (cReal F d) (cReal F s) u) (c : Fin6) :
    cNormSq F (inner6 (complexOps F) (matCol6 H c) u) = s := by
  cases c
  · exact cReal_inj F ((cNormSq_eq_elem F _).symm.trans hu.2.1)
  · exact cReal_inj F ((cNormSq_eq_elem F _).symm.trans hu.2.2.1)
  · exact cReal_inj F ((cNormSq_eq_elem F _).symm.trans hu.2.2.2.1)
  · exact cReal_inj F ((cNormSq_eq_elem F _).symm.trans hu.2.2.2.2.1)
  · exact cReal_inj F ((cNormSq_eq_elem F _).symm.trans hu.2.2.2.2.2.1)
  · exact cReal_inj F ((cNormSq_eq_elem F _).symm.trans hu.2.2.2.2.2.2)

def pullVec {R : Type} (F : OrderedF6Field R) (g : GammaOp) (p1i : Fin6 → Fin6)
    (d1 v : Vec6 (ComplexOver R)) : Vec6 (ComplexOver R) :=
  vecOfFn6 (fun k =>
    let raw := cMul F (cConj F (vecAt6 d1 (p1i k))) (vecAt6 v (p1i k))
    match g with
    | .id | .trans => raw
    | .conj | .dagger => cConj F raw)

theorem pullVec_at {R : Type} (F : OrderedF6Field R) (g : GammaOp) (p1i : Fin6 → Fin6)
    (d1 v : Vec6 (ComplexOver R)) (k : Fin6) :
    vecAt6 (pullVec F g p1i d1 v) k =
    match g with
    | .id => cMul F (cConj F (vecAt6 d1 (p1i k))) (vecAt6 v (p1i k))
    | .trans => cMul F (cConj F (vecAt6 d1 (p1i k))) (vecAt6 v (p1i k))
    | .conj => cConj F (cMul F (cConj F (vecAt6 d1 (p1i k))) (vecAt6 v (p1i k)))
    | .dagger => cConj F (cMul F (cConj F (vecAt6 d1 (p1i k))) (vecAt6 v (p1i k))) := by
  unfold pullVec; rw [vecAt6_vecOfFn6]



/-! ## 7. Universal Zero-Inversion Leaf Recovery & Modular 48-Root Continuous Completeness -/

def u64ToRad (x : UInt64) : Rad5 :=
  if x < 1 then .r0 else if x < 2 then .r1 else if x < 3 then .r2 else if x < 4 then .r3 else .r4

theorem u64ToRad_radTag64 (a : Rad5) : u64ToRad (radTag64 a) = a := by cases a <;> rfl

theorem radTag64_inj {a b : Rad5} (h : natEq0 (radTag64 a).toNat (radTag64 b).toNat = 0) : a = b := by
  rw [← u64ToRad_radTag64 a, ← u64ToRad_radTag64 b, u64_eq_of_toNat (natEq0_sound h)]

def u64ToPhase (x : UInt64) : Phase12 :=
  if x < 1 then .p0 else if x < 2 then .p1 else if x < 3 then .p2 else if x < 4 then .p3
  else if x < 5 then .p4 else if x < 6 then .p5 else if x < 7 then .p6 else if x < 8 then .p7
  else if x < 9 then .p8 else if x < 10 then .p9 else if x < 11 then .p10 else .p11

theorem u64ToPhase_phaseTag64 (a : Phase12) : u64ToPhase (phaseTag64 a) = a := by cases a <;> rfl

theorem phaseTag64_inj {a b : Phase12} (h : natEq0 (phaseTag64 a).toNat (phaseTag64 b).toNat = 0) : a = b := by
  rw [← u64ToPhase_phaseTag64 a, ← u64ToPhase_phaseTag64 b, u64_eq_of_toNat (natEq0_sound h)]

def symEqN (a b : Sym60) : Nat :=
  andN (natEq0 (radTag64 a.rad).toNat (radTag64 b.rad).toNat)
       (natEq0 (phaseTag64 a.ph).toNat (phaseTag64 b.ph).toNat)

theorem symEqN_sound {a b : Sym60} (h : symEqN a b = 0) : a = b := by
  cases a; cases b
  let ⟨hr, hp⟩ := andN_sound h
  dsimp only at hr hp
  rw [radTag64_inj hr, phaseTag64_inj hp]

def codeEqN (a b : Code5) : Nat :=
  andN (symEqN a.c1 b.c1) (andN (symEqN a.c2 b.c2)
    (andN (symEqN a.c3 b.c3) (andN (symEqN a.c4 b.c4) (symEqN a.c5 b.c5))))

theorem codeEqN_sound {a b : Code5} (h : codeEqN a b = 0) : a = b := by
  cases a; cases b
  let ⟨e1, r⟩ := andN_sound h; let ⟨e2, r⟩ := andN_sound r
  let ⟨e3, r⟩ := andN_sound r; let ⟨e4, e5⟩ := andN_sound r
  dsimp only at e1 e2 e3 e4 e5
  rw [symEqN_sound e1, symEqN_sound e2, symEqN_sound e3, symEqN_sound e4, symEqN_sound e5]

def memCodesN (c : Code5) : List Code5 → Nat
  | [] => 1
  | x :: xs => match codeEqN c x with | 0 => 0 | _ + 1 => memCodesN c xs

theorem memCodesN_sound {c : Code5} : {xs : List Code5} → memCodesN c xs = 0 → Mem c xs
  | [], h => False.elim (Nat.noConfusion h)
  | x :: xs, h => by
    change (match codeEqN c x with | 0 => 0 | _ + 1 => memCodesN c xs) = 0 at h
    cases he : codeEqN c x with
    | zero => exact Or.inl (codeEqN_sound he)
    | succ _ => rw [he] at h; exact Or.inr (memCodesN_sound h)

theorem rSub_self {R : Type} (F : OrderedF6Field R) (a : R) : rSub F a a = F.zero :=
  F.add_neg a

def mcMulR (r : MuRing) : MuCplx → MuCplx
  | ⟨zr, zi⟩ => ⟨muMulP r zr, muMulP r zi⟩

theorem evalMc_mulR {R : Type} (F : OrderedF6Field R) (r : MuRing) :
    (z : MuCplx) → evalMc F (mcMulR r z) = cScale F (evalMu F r) (evalMc F z)
  | ⟨zr, zi⟩ => cExt (evalMu_mul F r zr) (evalMu_mul F r zi)

def checkLeafMc (M0 M1 M2 T0 T1 T2 : MuRing) (A4 C4 : MuCplx) (code : Code5) : Nat :=
  match codeToVec code with
  | ⟨_, ux1, ux2, ux3, ux4, ux5⟩ =>
    let w02 : MuCplx := ⟨M0, T0⟩
    let m01_2 := muScaleP 2 (muMulP M0 M1)
    let m02_2 := muScaleP 2 (muMulP M0 M2)
    andN (mcEqN (mcMulR M0 ux3) (mcMulP w02 w02))
      (andN (mcEqN (mcMulR m01_2 ux1) (mcMulP (mcMulP ⟨M1, muNegP T1⟩ w02) (mcConjP A4)))
        (andN (mcEqN (mcMulR m01_2 ux4) (mcMulP (mcMulP ⟨M1, T1⟩ w02) (mcConjP A4)))
          (andN (mcEqN (mcMulR m02_2 ux2) (mcMulP (mcMulP ⟨M2, muNegP T2⟩ w02) C4))
                (mcEqN (mcMulR m02_2 ux5) (mcMulP (mcMulP ⟨M2, T2⟩ w02) C4)))))

theorem checkLeafMc_sound {M0 M1 M2 T0 T1 T2 : MuRing} {A4 C4 : MuCplx} {code : Code5}
    (h : checkLeafMc M0 M1 M2 T0 T1 T2 A4 C4 code = 0) :
    let u := codeToVec code
    let w02 : MuCplx := ⟨M0, T0⟩
    let m01_2 := muScaleP 2 (muMulP M0 M1)
    let m02_2 := muScaleP 2 (muMulP M0 M2)
    mcEq (mcMulR M0 u.x3) (mcMulP w02 w02) ∧
    mcEq (mcMulR m01_2 u.x1) (mcMulP (mcMulP ⟨M1, muNegP T1⟩ w02) (mcConjP A4)) ∧
    mcEq (mcMulR m01_2 u.x4) (mcMulP (mcMulP ⟨M1, T1⟩ w02) (mcConjP A4)) ∧
    mcEq (mcMulR m02_2 u.x2) (mcMulP (mcMulP ⟨M2, muNegP T2⟩ w02) C4) ∧
    mcEq (mcMulR m02_2 u.x5) (mcMulP (mcMulP ⟨M2, T2⟩ w02) C4) := by
  dsimp only
  unfold checkLeafMc at h
  generalize codeToVec code = u at h ⊢
  cases u
  let ⟨c0, r1⟩ := andN_sound h; let ⟨c1, r2⟩ := andN_sound r1
  let ⟨c2, r3⟩ := andN_sound r2; let ⟨c3, c4⟩ := andN_sound r3
  exact ⟨mcEqN_sound c0, mcEqN_sound c1, mcEqN_sound c2, mcEqN_sound c3, mcEqN_sound c4⟩

theorem cScale_cancel {R : Type} (F : OrderedF6Field R) {s : R} (hs : s ≠ F.zero)
    {z w : ComplexOver R} (h : cScale F s z = cScale F s w) : z = w :=
  cExt (rMul_left_cancel F hs (congrArg ComplexOver.re h))
       (rMul_left_cancel F hs (congrArg ComplexOver.im h))

theorem cScale_scale {R : Type} (F : OrderedF6Field R) (a b : R) (z : ComplexOver R) :
    cScale F a (cScale F b z) = cScale F (F.mul a b) z := by
  rw [cScale_eq_mul, cScale_eq_mul, ← cMul_assoc, cReal_mul, ← cScale_eq_mul]

theorem cMul_scale_lr {R : Type} (F : OrderedF6Field R) (a b : R) (z w : ComplexOver R) :
    cMul F (cScale F a z) (cScale F b w) = cScale F (F.mul a b) (cMul F z w) := by
  rw [cScale_eq_mul, cScale_eq_mul, cScale_eq_mul,
      cMul_assoc F (cReal F a), cMul_left_comm F z (cReal F b),
      ← cMul_assoc F (cReal F a) (cReal F b), cReal_mul]

theorem cScale8_inv8_cancel {R : Type} (F : OrderedF6Field R) (z : MuCplx) :
    cScale F (rNat F 8) (cMul F (cReal F (F.inv (rNat F 8))) (evalMc F z)) = evalMc F z := by
  rw [cScale_eq_mul, ← cMul_assoc, cReal_mul, F.mul_inv (rNat_succ_ne_zero F 7)]; exact cOne_mul F _

theorem recover_pair_from_wz {R : Type} (F : OrderedF6Field R)
    {x y w z : ComplexOver R} {m t : R}
    (hw : w = cAdd F x y) (hz : z = cSub F x y)
    (hmz : cScale F m z = cMul F ⟨F.zero, F.neg t⟩ w) :
    cScale F (F.mul (rNat F 2) m) x = cMul F ⟨m, F.neg t⟩ w ∧
    cScale F (F.mul (rNat F 2) m) y = cMul F ⟨m, t⟩ w := by
  have hx2 : cAdd F w z = cScale F (rNat F 2) x := by
    rw [hw, hz]
    exact cExt (sPoly_eq F [x.re, y.re] (.add (.add (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.mul (.nat 2) (.var 0)) rfl)
               (sPoly_eq F [x.im, y.im] (.add (.add (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.mul (.nat 2) (.var 0)) rfl)
  have hy2 : cSub F w z = cScale F (rNat F 2) y := by
    rw [hw, hz]
    exact cExt (sPoly_eq F [x.re, y.re] (.sub (.add (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.mul (.nat 2) (.var 1)) rfl)
               (sPoly_eq F [x.im, y.im] (.sub (.add (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) (.mul (.nat 2) (.var 1)) rfl)
  have h1 : cScale F (F.mul (rNat F 2) m) x = cAdd F (cScale F m w) (cScale F m z) := by
    rw [F.mul_comm (rNat F 2) m, ← cScale_scale, ← hx2, cScale_eq_mul, cLeft_distrib, ← cScale_eq_mul, ← cScale_eq_mul]
  have h2 : cScale F (F.mul (rNat F 2) m) y = cSub F (cScale F m w) (cScale F m z) := by
    rw [F.mul_comm (rNat F 2) m, ← cScale_scale, ← hy2]
    exact cExt (sPoly_eq F [m, w.re, z.re] (.mul (.var 0) (.sub (.var 1) (.var 2))) (.sub (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) rfl)
               (sPoly_eq F [m, w.im, z.im] (.mul (.var 0) (.sub (.var 1) (.var 2))) (.sub (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) rfl)
  rw [h1, h2, hmz]
  exact ⟨cExt (sPoly_eq F [m, t, w.re, w.im]
                (.add (.mul (.var 0) (.var 2)) (.sub (.mul (.nat 0) (.var 2)) (.mul (.neg (.var 1)) (.var 3))))
                (.sub (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.var 3))) rfl)
              (sPoly_eq F [m, t, w.re, w.im]
                (.add (.mul (.var 0) (.var 3)) (.add (.mul (.nat 0) (.var 3)) (.mul (.neg (.var 1)) (.var 2))))
                (.add (.mul (.var 0) (.var 3)) (.mul (.neg (.var 1)) (.var 2))) rfl),
         cExt (sPoly_eq F [m, t, w.re, w.im]
                (.sub (.mul (.var 0) (.var 2)) (.sub (.mul (.nat 0) (.var 2)) (.mul (.neg (.var 1)) (.var 3))))
                (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) rfl)
              (sPoly_eq F [m, t, w.re, w.im]
                (.sub (.mul (.var 0) (.var 3)) (.add (.mul (.nat 0) (.var 3)) (.mul (.neg (.var 1)) (.var 2))))
                (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) rfl)⟩

theorem recover_single_limb {R : Type} (F : OrderedF6Field R)
    {w0 vx w_j E : ComplexOver R} {ux SgnMc E4 : MuCplx} {m0 t0 mj sgnT : R} {M0 T0 Mj : MuRing}
    (hm0 : m0 ≠ F.zero) (hmj : mj ≠ F.zero)
    (hw0 : cScale F (rNat F 2) w0 = ⟨m0, t0⟩)
    (hM0 : evalMu F M0 = F.mul (rNat F 2) m0)
    (hT0 : evalMu F T0 = F.mul (rNat F 2) t0)
    (hMj : evalMu F Mj = F.mul (rNat F 2) mj)
    (hSgn : evalMc F SgnMc = cScale F (rNat F 2) ⟨mj, sgnT⟩)
    (hE4 : evalMc F E4 = cScale F (rNat F 4) E)
    (hvx : cScale F (F.mul (rNat F 2) mj) vx = cMul F ⟨mj, sgnT⟩ w_j)
    (hwj : cScale F m0 w_j = cMul F w0 E)
    (hmc : mcEq (mcMulR (muScaleP 2 (muMulP M0 Mj)) ux) (mcMulP (mcMulP SgnMc ⟨M0, T0⟩) E4)) :
    vx = cMul F (cReal F (F.inv (rNat F 8))) (evalMc F ux) := by
  apply cScale_cancel F (rMul_ne_zero F (rNat_succ_ne_zero F 63) (rMul_ne_zero F hm0 hmj))
  have w02_ev : evalMc F ⟨M0, T0⟩ = cScale F (rNat F 2) ⟨m0, t0⟩ := cExt hM0 hT0
  have hL : cScale F (F.mul (rNat F 64) (F.mul m0 mj)) vx =
            evalMc F (mcMulP (mcMulP SgnMc ⟨M0, T0⟩) E4) := by
    have h64 : F.mul (rNat F 64) (F.mul m0 mj) = F.mul (rNat F 16) (F.mul (F.mul (rNat F 2) m0) (F.mul (rNat F 2) mj)) :=
      sPoly_eq F [m0, mj] (.mul (.nat 64) (.mul (.var 0) (.var 1)))
        (.mul (.nat 16) (.mul (.mul (.nat 2) (.var 0)) (.mul (.nat 2) (.var 1)))) rfl
    rw [h64, ← cScale_scale, ← cScale_scale, hvx]
    have hmw : cScale F (F.mul (rNat F 2) m0) (cMul F ⟨mj, sgnT⟩ w_j) =
               cMul F ⟨mj, sgnT⟩ (cMul F ⟨m0, t0⟩ E) := by
      rw [cScale_eq_mul, cMul_left_comm F (cReal F (F.mul (rNat F 2) m0)) ⟨mj, sgnT⟩,
          ← cScale_eq_mul, ← cScale_scale, hwj,
          cScale_eq_mul F (rNat F 2), ← cMul_assoc F (cReal F (rNat F 2)), ← cScale_eq_mul F (rNat F 2), hw0]
    rw [hmw, evalMc_mul, evalMc_mul, hSgn, w02_ev, hE4, cMul_scale_lr, cMul_scale_lr,
        ← rNat_mul, ← rNat_mul, ← cMul_assoc]
  have hR : cScale F (F.mul (rNat F 64) (F.mul m0 mj)) (cMul F (cReal F (F.inv (rNat F 8))) (evalMc F ux)) =
            evalMc F (mcMulP (mcMulP SgnMc ⟨M0, T0⟩) E4) := by
    have h64 : F.mul (rNat F 64) (F.mul m0 mj) =
               F.mul (F.mul (rNat F 2) (F.mul (F.mul (rNat F 2) m0) (F.mul (rNat F 2) mj))) (rNat F 8) :=
      sPoly_eq F [m0, mj] (.mul (.nat 64) (.mul (.var 0) (.var 1)))
        (.mul (.mul (.nat 2) (.mul (.mul (.nat 2) (.var 0)) (.mul (.nat 2) (.var 1)))) (.nat 8)) rfl
    rw [h64, ← cScale_scale, cScale8_inv8_cancel, ← hM0, ← hMj, ← evalMu_mul, ← evalMu_scale, ← evalMc_mulR]
    exact evalMc_eq F hmc
  exact hL.trans hR.symm

theorem vec6_ext {α : Type} {a b : Vec6 α}
    (h0 : a.x0 = b.x0) (h1 : a.x1 = b.x1) (h2 : a.x2 = b.x2)
    (h3 : a.x3 = b.x3) (h4 : a.x4 = b.x4) (h5 : a.x5 = b.x5) : a = b := by
  cases a; cases b; dsimp only at *; subst h0 h1 h2 h3 h4 h5; rfl

theorem recover_x3_limb {R : Type} (F : OrderedF6Field R)
    {v0 v3 : ComplexOver R} {m0 t0 : R} {M0 T0 : MuRing} {code : Code5}
    (hm0 : m0 ≠ F.zero)
    (hw0 : cScale F (rNat F 2) (cAdd F v0 v3) = ⟨m0, t0⟩)
    (hp0 : cScale F (F.mul (rNat F 2) m0) v3 = cMul F ⟨m0, t0⟩ (cAdd F v0 v3))
    (hM0 : evalMu F M0 = F.mul (rNat F 2) m0)
    (hT0 : evalMu F T0 = F.mul (rNat F 2) t0)
    (hey0 : mcEq (mcMulR M0 (codeToVec code).x3) (mcMulP ⟨M0, T0⟩ ⟨M0, T0⟩)) :
    v3 = (embedCode F code).x3 := by
  have w02_ev : evalMc F ⟨M0, T0⟩ = cScale F (rNat F 2) ⟨m0, t0⟩ := cExt hM0 hT0
  apply cScale_cancel F (rMul_ne_zero F (rNat_succ_ne_zero F 15) hm0)
  have hL : cScale F (F.mul (rNat F 16) m0) v3 = evalMc F (mcMulP ⟨M0, T0⟩ ⟨M0, T0⟩) := by
    have h16 : F.mul (rNat F 16) m0 = F.mul (rNat F 8) (F.mul (rNat F 2) m0) :=
      sPoly_eq F [m0] (.mul (.nat 16) (.var 0)) (.mul (.nat 8) (.mul (.nat 2) (.var 0))) rfl
    have h8 : rNat F 8 = F.mul (rNat F 4) (rNat F 2) := rNat_mul F 4 2
    rw [h16, ← cScale_scale, hp0, h8, ← cScale_scale,
        cScale_eq_mul F (rNat F 2), cMul_left_comm F (cReal F (rNat F 2)) ⟨m0, t0⟩,
        ← cScale_eq_mul F (rNat F 2), hw0, evalMc_mul, w02_ev, cMul_scale_lr, ← rNat_mul]
  have hR : cScale F (F.mul (rNat F 16) m0) (embedCode F code).x3 = evalMc F (mcMulP ⟨M0, T0⟩ ⟨M0, T0⟩) := by
    have h16 : F.mul (rNat F 16) m0 = F.mul (F.mul (rNat F 2) m0) (rNat F 8) :=
      sPoly_eq F [m0] (.mul (.nat 16) (.var 0)) (.mul (.mul (.nat 2) (.var 0)) (.nat 8)) rfl
    unfold embedCode scaleVec6 evalVec6 complexOps; dsimp only
    rw [h16, ← cScale_scale, cScale8_inv8_cancel, ← hM0, ← evalMc_mulR, evalMc_eq F hey0]
  exact hL.trans hR.symm

theorem evalMc_pair_neg {R : Type} (F : OrderedF6Field R) {M T : MuRing} {m t : R}
    (hm : evalMu F M = F.mul (rNat F 2) m) (ht : evalMu F T = F.mul (rNat F 2) t) :
    evalMc F ⟨M, muNegP T⟩ = cScale F (rNat F 2) ⟨m, F.neg t⟩ :=
  cExt hm (((evalMu_neg F T).trans (congrArg F.neg ht)).trans (rMul_neg F (rNat F 2) t).symm)

theorem recover_vec_from_invariants {R : Type} (F : OrderedF6Field R)
    {v : Vec6 (ComplexOver R)} {m0 m1 m2 t0 t1 t2 : R} {A C : ComplexOver R}
    (hv0 : v.x0 = cOne F)
    (hm0 : m0 ≠ F.zero) (hm1 : m1 ≠ F.zero) (hm2 : m2 ≠ F.zero)
    (hw0 : cScale F (rNat F 2) (cAdd F v.x0 v.x3) = ⟨m0, t0⟩)
    (hw1 : cScale F m0 (cAdd F v.x1 v.x4) = cMul F (cAdd F v.x0 v.x3) (cConj F A))
    (hw2 : cScale F m0 (cAdd F v.x2 v.x5) = cMul F (cAdd F v.x0 v.x3) C)
    (hz0 : cScale F m0 (cSub F v.x0 v.x3) = cMul F ⟨F.zero, F.neg t0⟩ (cAdd F v.x0 v.x3))
    (hz1 : cScale F m1 (cSub F v.x1 v.x4) = cMul F ⟨F.zero, F.neg t1⟩ (cAdd F v.x1 v.x4))
    (hz2 : cScale F m2 (cSub F v.x2 v.x5) = cMul F ⟨F.zero, F.neg t2⟩ (cAdd F v.x2 v.x5))
    (M0 M1 M2 T0 T1 T2 : MuRing) (A4 C4 : MuCplx) (code : Code5)
    (hmem : Mem code codes48)
    (hM0 : evalMu F M0 = F.mul (rNat F 2) m0)
    (hM1 : evalMu F M1 = F.mul (rNat F 2) m1)
    (hM2 : evalMu F M2 = F.mul (rNat F 2) m2)
    (hT0 : evalMu F T0 = F.mul (rNat F 2) t0)
    (hT1 : evalMu F T1 = F.mul (rNat F 2) t1)
    (hT2 : evalMu F T2 = F.mul (rNat F 2) t2)
    (hA4 : evalMc F A4 = cScale F (rNat F 4) A)
    (hC4 : evalMc F C4 = cScale F (rNat F 4) C)
    (hchk : checkLeafMc M0 M1 M2 T0 T1 T2 A4 C4 code = 0) :
    ∃ c : Code5, Mem c codes48 ∧ v = embedCode F c := by
  have ⟨ey0, ex1, ey1, ex2, ey2⟩ := checkLeafMc_sound hchk
  have p0 := recover_pair_from_wz F rfl rfl hz0
  have p1 := recover_pair_from_wz F rfl rfl hz1
  have p2 := recover_pair_from_wz F rfl rfl hz2
  have hA4c : evalMc F (mcConjP A4) = cScale F (rNat F 4) (cConj F A) := by
    rw [evalMc_conj, hA4, cScale_eq_mul, cConj_mul, cConj_real, ← cScale_eq_mul]
  exact ⟨code, hmem,
    vec6_ext (hv0.trans (embedCode_x0 F code).symm)
             (recover_single_limb F hm0 hm1 hw0 hM0 hT0 hM1 (evalMc_pair_neg F hM1 hT1) hA4c p1.1 hw1 ex1)
             (recover_single_limb F hm0 hm2 hw0 hM0 hT0 hM2 (evalMc_pair_neg F hM2 hT2) hC4 p2.1 hw2 ex2)
             (recover_x3_limb F hm0 hw0 p0.2 hM0 hT0 ey0)
             (recover_single_limb F hm0 hm1 hw0 hM0 hT0 hM1 (cExt hM1 hT1 : evalMc F ⟨M1, T1⟩ = cScale F (rNat F 2) ⟨m1, t1⟩) hA4c p1.2 hw1 ey1)
             (recover_single_limb F hm0 hm2 hw0 hM0 hT0 hM2 (cExt hM2 hT2 : evalMc F ⟨M2, T2⟩ = cScale F (rNat F 2) ⟨m2, t2⟩) hC4 p2.2 hw2 ey2)⟩

/-! ### Cube Roots of Unity, Quadratic/Cubic Splitting, & Vieta 6-Permutation Theorem -/

def omega4Mc : MuCplx := ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩

def omegaC {R : Type} (F : OrderedF6Field R) : ComplexOver R :=
  cScale F (F.inv (rNat F 4)) (evalMc F omega4Mc)

def omega2C {R : Type} (F : OrderedF6Field R) : ComplexOver R := cConj F (omegaC F)

theorem four_scale_omegaC {R : Type} (F : OrderedF6Field R) :
    cScale F (rNat F 4) (omegaC F) = evalMc F omega4Mc := by
  unfold omegaC
  rw [cScale_eq_mul, cScale_eq_mul, ← cMul_assoc, cReal_mul, F.mul_inv (rNat_succ_ne_zero F 3)]
  exact cOne_mul F _

theorem four_scale_omega2C {R : Type} (F : OrderedF6Field R) :
    cScale F (rNat F 4) (omega2C F) = evalMc F (mcConjP omega4Mc) := by
  unfold omega2C
  rw [cScale_eq_mul, ← cConj_real F (rNat F 4), ← cConj_mul, ← cScale_eq_mul, four_scale_omegaC, evalMc_conj]

theorem four_omega_props {R : Type} (F : OrderedF6Field R) :
    cAdd F (cAdd F (cOne F) (omegaC F)) (omega2C F) = cZero F ∧
    cMul F (omegaC F) (omega2C F) = cOne F ∧
    cMul F (omegaC F) (omegaC F) = omega2C F ∧
    cMul F (omega2C F) (omega2C F) = omegaC F := by
  have h4ne := rNat_succ_ne_zero F 3
  have h16ne := rNat_succ_ne_zero F 15
  have hw1 := four_scale_omegaC F
  have hw2 := four_scale_omega2C F
  have s4_add : cScale F (rNat F 4) (cAdd F (cAdd F (cOne F) (omegaC F)) (omega2C F)) = cScale F (rNat F 4) (cZero F) := by
    have h0 : cScale F (rNat F 4) (cOne F) = evalMc F (mcNat 4) := by
      rw [cScale_eq_mul, cMul_one, evalMc_nat]
    rw [cScale_eq_mul, cLeft_distrib, cLeft_distrib, ← cScale_eq_mul, ← cScale_eq_mul, ← cScale_eq_mul,
        h0, hw1, hw2, ← evalMc_add, ← evalMc_add, cScale_eq_mul, cMul_zero, ← evalMc_zero]
    exact evalMc_eq F (mcEqN_sound rfl)
  have mul16 : ∀ (z w : ComplexOver R) (zm wm : MuCplx),
      cScale F (rNat F 4) z = evalMc F zm → cScale F (rNat F 4) w = evalMc F wm →
      cScale F (rNat F 16) (cMul F z w) = evalMc F (mcMulP zm wm) := fun z w zm wm hz hw => by
    have h16 : rNat F 16 = F.mul (rNat F 4) (rNat F 4) := rNat_mul F 4 4
    rw [h16, ← cMul_scale_lr, hz, hw, evalMc_mul]
  have p1 : cScale F (rNat F 16) (cMul F (omegaC F) (omega2C F)) = cScale F (rNat F 16) (cOne F) := by
    rw [mul16 _ _ _ _ hw1 hw2, cScale_eq_mul, cMul_one, ← evalMc_nat]; exact evalMc_eq F (mcEqN_sound rfl)
  have p2 : cScale F (rNat F 16) (cMul F (omegaC F) (omegaC F)) = cScale F (rNat F 16) (omega2C F) := by
    have h16 : cScale F (rNat F 16) (omega2C F) = evalMc F (mcScaleP 4 (mcConjP omega4Mc)) := by
      have hm : rNat F 16 = F.mul (rNat F 4) (rNat F 4) := rNat_mul F 4 4
      rw [hm, ← cScale_scale, hw2, evalMc_scale]
    rw [mul16 _ _ _ _ hw1 hw1, h16]; exact evalMc_eq F (mcEqN_sound rfl)
  have p3 : cScale F (rNat F 16) (cMul F (omega2C F) (omega2C F)) = cScale F (rNat F 16) (omegaC F) := by
    have h16 : cScale F (rNat F 16) (omegaC F) = evalMc F (mcScaleP 4 omega4Mc) := by
      have hm : rNat F 16 = F.mul (rNat F 4) (rNat F 4) := rNat_mul F 4 4
      rw [hm, ← cScale_scale, hw1, evalMc_scale]
    rw [mul16 _ _ _ _ hw2 hw2, h16]; exact evalMc_eq F (mcEqN_sound rfl)
  exact ⟨cScale_cancel F h4ne s4_add, cScale_cancel F h16ne p1,
         cScale_cancel F h16ne p2, cScale_cancel F h16ne p3⟩

theorem cQuad_factor {R : Type} (F : OrderedF6Field R) (x u v : ComplexOver R) :
    cMul F (cSub F x u) (cSub F x v) =
    cAdd F (cSub F (cMul F x x) (cMul F x (cAdd F u v))) (cMul F u v) :=
  cExt (sPoly_eq F [x.re, x.im, u.re, u.im, v.re, v.im]
         (.sub (.mul (.sub (.var 0) (.var 2)) (.sub (.var 0) (.var 4)))
               (.mul (.sub (.var 1) (.var 3)) (.sub (.var 1) (.var 5))))
         (.add (.sub (.sub (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                     (.sub (.mul (.var 0) (.add (.var 2) (.var 4))) (.mul (.var 1) (.add (.var 3) (.var 5)))))
               (.sub (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 5)))) rfl)
       (sPoly_eq F [x.re, x.im, u.re, u.im, v.re, v.im]
         (.add (.mul (.sub (.var 0) (.var 2)) (.sub (.var 1) (.var 5)))
               (.mul (.sub (.var 1) (.var 3)) (.sub (.var 0) (.var 4))))
         (.add (.sub (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))
                     (.add (.mul (.var 0) (.add (.var 3) (.var 5))) (.mul (.var 1) (.add (.var 2) (.var 4)))))
               (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) rfl)

theorem cDiff_cubes {R : Type} (F : OrderedF6Field R) (z m : ComplexOver R) :
    cMul F (cSub F z m) (cAdd F (cAdd F (cMul F z z) (cMul F z m)) (cMul F m m)) =
    cSub F (cMul F (cMul F z z) z) (cMul F (cMul F m m) m) :=
  cExt (sPoly_eq F [z.re, z.im, m.re, m.im]
         (.sub (.mul (.sub (.var 0) (.var 2))
                     (.add (.add (.sub (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                                 (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))))
                           (.sub (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))))
               (.mul (.sub (.var 1) (.var 3))
                     (.add (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))
                                 (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))
                           (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2))))))
         (.sub (.sub (.mul (.sub (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.var 0))
                     (.mul (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))) (.var 1)))
               (.sub (.mul (.sub (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))) (.var 2))
                     (.mul (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2))) (.var 3)))) rfl)
       (sPoly_eq F [z.re, z.im, m.re, m.im]
         (.add (.mul (.sub (.var 0) (.var 2))
                     (.add (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))
                                 (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))
                           (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))))
               (.mul (.sub (.var 1) (.var 3))
                     (.add (.add (.sub (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                                 (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))))
                           (.sub (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))))
         (.sub (.add (.mul (.sub (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.var 1))
                     (.mul (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))) (.var 0)))
               (.add (.mul (.sub (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))) (.var 3))
                     (.mul (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2))) (.var 2)))) rfl)

theorem omega_quad_sum {R : Type} (F : OrderedF6Field R) (x y : ComplexOver R) :
    cMul F (cSub F x (cMul F y (omegaC F))) (cSub F x (cMul F y (omega2C F))) =
    cAdd F (cAdd F (cMul F x x) (cMul F x y)) (cMul F y y) := by
  have ⟨hsum, hww2, _, _⟩ := four_omega_props F
  rw [cQuad_factor, ← cLeft_distrib F y (omegaC F) (omega2C F)]
  have hw_sum : cAdd F (omegaC F) (omega2C F) = cNeg F (cOne F) :=
    cExt (rNeg_unique F ((F.add_assoc F.one (omegaC F).re (omega2C F).re).symm.trans (congrArg ComplexOver.re hsum)))
         (rNeg_unique F ((F.add_assoc F.zero (omegaC F).im (omega2C F).im).symm.trans (congrArg ComplexOver.im hsum)))
  have hprod : cMul F (cMul F y (omegaC F)) (cMul F y (omega2C F)) = cMul F y y := by
    rw [cMul_assoc F y (omegaC F), cMul_left_comm F (omegaC F) y (omega2C F), hww2, cMul_one]
  rw [hw_sum, hprod]
  exact cExt (sPoly_eq F [x.re, x.im, y.re, y.im]
               (.add (.sub (.sub (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                           (.sub (.mul (.var 0) (.sub (.mul (.var 2) (.neg (.nat 1))) (.mul (.var 3) (.neg (.nat 0)))))
                                 (.mul (.var 1) (.add (.mul (.var 2) (.neg (.nat 0))) (.mul (.var 3) (.neg (.nat 1)))))))
                     (.sub (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))
               (.add (.add (.sub (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                           (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))))
                     (.sub (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))) rfl)
             (sPoly_eq F [x.re, x.im, y.re, y.im]
               (.add (.sub (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))
                           (.add (.mul (.var 0) (.add (.mul (.var 2) (.neg (.nat 0))) (.mul (.var 3) (.neg (.nat 1)))))
                                 (.mul (.var 1) (.sub (.mul (.var 2) (.neg (.nat 1))) (.mul (.var 3) (.neg (.nat 0)))))))
                     (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2))))
               (.add (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))
                           (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))
                     (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))) rfl)

theorem cube_eq_split {R : Type} (F : OrderedF6Field R) {Z M : ComplexOver R}
    (h : cMul F (cMul F Z Z) Z = cMul F (cMul F M M) M) :
    Z = M ∨ Z = cMul F M (omegaC F) ∨ Z = cMul F M (omega2C F) := by
  have hfac : cMul F (cMul F (cSub F Z M) (cSub F Z (cMul F M (omegaC F))))
                     (cSub F Z (cMul F M (omega2C F))) = cZero F := by
    rw [cMul_assoc, omega_quad_sum, cDiff_cubes]
    exact (cSub_eq_zero_iff F).mpr h
  match cMul_eq_zero F hfac with
  | Or.inr h3 => exact Or.inr (Or.inr ((cSub_eq_zero_iff F).mp h3))
  | Or.inl h12 =>
    match cMul_eq_zero F h12 with
    | Or.inl h1 => exact Or.inl ((cSub_eq_zero_iff F).mp h1)
    | Or.inr h2 => exact Or.inr (Or.inl ((cSub_eq_zero_iff F).mp h2))

theorem vieta_quad_and_cube {R : Type} (F : OrderedF6Field R) {A B C M : ComplexOver R}
    (hsum : cAdd F (cAdd F A B) C = cZero F)
    (h2 : cAdd F (cAdd F (cMul F A B) (cMul F B C)) (cMul F C A) = cZero F)
    (h3 : cMul F (cMul F A B) C = cMul F (cMul F M M) M) :
    cAdd F (cAdd F (cMul F B B) (cMul F B A)) (cMul F A A) = cZero F ∧
    cMul F (cMul F A A) A = cMul F (cMul F M M) M ∧
    C = cNeg F (cAdd F A B) := by
  have hC : C = cNeg F (cAdd F A B) :=
    cExt (rNeg_unique F (congrArg ComplexOver.re hsum))
         (rNeg_unique F (congrArg ComplexOver.im hsum))
  have hquad : cAdd F (cAdd F (cMul F B B) (cMul F B A)) (cMul F A A) = cZero F := by
    have hid : cAdd F (cAdd F (cMul F B B) (cMul F B A)) (cMul F A A) =
        cNeg F (cAdd F (cAdd F (cMul F A B) (cMul F B (cNeg F (cAdd F A B)))) (cMul F (cNeg F (cAdd F A B)) A)) :=
      cExt (sPoly_eq F [A.re, A.im, B.re, B.im]
             (.add (.add (.sub (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))
                         (.sub (.mul (.var 2) (.var 0)) (.mul (.var 3) (.var 1))))
                   (.sub (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))
             (.neg (.add (.add (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
                               (.sub (.mul (.var 2) (.neg (.add (.var 0) (.var 2)))) (.mul (.var 3) (.neg (.add (.var 1) (.var 3))))))
                         (.sub (.mul (.neg (.add (.var 0) (.var 2))) (.var 0)) (.mul (.neg (.add (.var 1) (.var 3))) (.var 1))))) rfl)
           (sPoly_eq F [A.re, A.im, B.re, B.im]
             (.add (.add (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))
                         (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))))
                   (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))))
             (.neg (.add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
                               (.add (.mul (.var 2) (.neg (.add (.var 1) (.var 3)))) (.mul (.var 3) (.neg (.add (.var 0) (.var 2))))))
                         (.add (.mul (.neg (.add (.var 0) (.var 2))) (.var 1)) (.mul (.neg (.add (.var 1) (.var 3))) (.var 0))))) rfl)
    rw [← hC, h2] at hid
    exact hid.trans (cExt (rNeg_zero F) (rNeg_zero F))
  have hAcube : cMul F (cMul F A A) A = cMul F (cMul F M M) M := by
    have hcub : cMul F (cMul F A A) A =
        cAdd F (cMul F A (cAdd F (cAdd F (cMul F B B) (cMul F B A)) (cMul F A A)))
               (cMul F (cMul F A B) (cNeg F (cAdd F A B))) :=
      cExt (sPoly_eq F [A.re, A.im, B.re, B.im]
             (.sub (.mul (.sub (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.var 0))
                   (.mul (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))) (.var 1)))
             (.add (.sub (.mul (.var 0)
                               (.add (.add (.sub (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))
                                           (.sub (.mul (.var 2) (.var 0)) (.mul (.var 3) (.var 1))))
                                     (.sub (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))))
                         (.mul (.var 1)
                               (.add (.add (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))
                                           (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))))
                                     (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))))))
                   (.sub (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.neg (.add (.var 0) (.var 2))))
                         (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.add (.var 1) (.var 3)))))) rfl)
           (sPoly_eq F [A.re, A.im, B.re, B.im]
             (.add (.mul (.sub (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.var 1))
                   (.mul (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))) (.var 0)))
             (.add (.add (.mul (.var 0)
                               (.add (.add (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))
                                           (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))))
                                     (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))))
                         (.mul (.var 1)
                               (.add (.add (.sub (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))
                                           (.sub (.mul (.var 2) (.var 0)) (.mul (.var 3) (.var 1))))
                                     (.sub (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))))
                   (.add (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.neg (.add (.var 1) (.var 3))))
                         (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.add (.var 0) (.var 2)))))) rfl)
    rw [hquad, cMul_zero, cZero_add, ← hC, h3] at hcub; exact hcub
  exact ⟨hquad, hAcube, hC⟩

theorem vieta_perm6 {R : Type} (F : OrderedF6Field R) {A B C M : ComplexOver R}
    (hsum : cAdd F (cAdd F A B) C = cZero F)
    (h2 : cAdd F (cAdd F (cMul F A B) (cMul F B C)) (cMul F C A) = cZero F)
    (h3 : cMul F (cMul F A B) C = cMul F (cMul F M M) M) :
    (A = M ∧ B = cMul F M (omegaC F) ∧ C = cMul F M (omega2C F)) ∨
    (A = M ∧ B = cMul F M (omega2C F) ∧ C = cMul F M (omegaC F)) ∨
    (A = cMul F M (omegaC F) ∧ B = M ∧ C = cMul F M (omega2C F)) ∨
    (A = cMul F M (omegaC F) ∧ B = cMul F M (omega2C F) ∧ C = M) ∨
    (A = cMul F M (omega2C F) ∧ B = M ∧ C = cMul F M (omegaC F)) ∨
    (A = cMul F M (omega2C F) ∧ B = cMul F M (omegaC F) ∧ C = M) := by
  have ⟨h1w, hww2, hwsq, hw2sq⟩ := four_omega_props F
  have ⟨hquad, hAcube, hC⟩ := vieta_quad_and_cube F hsum h2 h3
  have hBsplit : (B = cMul F A (omegaC F) ∧ C = cMul F A (omega2C F)) ∨
                 (B = cMul F A (omega2C F) ∧ C = cMul F A (omegaC F)) := by
    have hfacB : cMul F (cSub F B (cMul F A (omegaC F))) (cSub F B (cMul F A (omega2C F))) = cZero F := by
      rw [omega_quad_sum]; exact hquad
    have neg_1w : ∀ (x y : ComplexOver R), cAdd F (cAdd F (cOne F) x) y = cZero F → cNeg F (cAdd F A (cMul F A x)) = cMul F A y :=
      fun x y hxy => by
        have h0 : cMul F A (cAdd F (cAdd F (cOne F) x) y) = cZero F := by rw [hxy, cMul_zero]
        rw [cLeft_distrib, cLeft_distrib, cMul_one] at h0
        exact (cExt (rNeg_unique F (congrArg ComplexOver.re h0))
                    (rNeg_unique F (congrArg ComplexOver.im h0))).symm
    match cMul_eq_zero F hfacB with
    | Or.inl hb1 =>
      have eb := (cSub_eq_zero_iff F).mp hb1
      refine Or.inl ⟨eb, ?_⟩; rw [hC, eb]; exact neg_1w (omegaC F) (omega2C F) h1w
    | Or.inr hb2 =>
      have eb := (cSub_eq_zero_iff F).mp hb2
      refine Or.inr ⟨eb, ?_⟩
      have h1w' : cAdd F (cAdd F (cOne F) (omega2C F)) (omegaC F) = cZero F := by
        rw [cAdd_assoc, cAdd_comm F (omega2C F) (omegaC F), ← cAdd_assoc]; exact h1w
      rw [hC, eb]; exact neg_1w (omega2C F) (omegaC F) h1w'
  match cube_eq_split F hAcube with
  | Or.inl hA0 =>
    cases hBsplit with
    | inl hbc => rw [hA0] at hbc; exact Or.inl ⟨hA0, hbc.1, hbc.2⟩
    | inr hbc => rw [hA0] at hbc; exact Or.inr (Or.inl ⟨hA0, hbc.1, hbc.2⟩)
  | Or.inr (Or.inl hA1) =>
    cases hBsplit with
    | inl hbc =>
      rw [hA1, cMul_assoc, hwsq, cMul_assoc, hww2, cMul_one] at hbc
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hA1, hbc.1, hbc.2⟩)))
    | inr hbc =>
      rw [hA1, cMul_assoc, hww2, cMul_one, cMul_assoc, hwsq] at hbc
      exact Or.inr (Or.inr (Or.inl ⟨hA1, hbc.1, hbc.2⟩))
  | Or.inr (Or.inr hA2) =>
    cases hBsplit with
    | inl hbc =>
      rw [hA2, cMul_assoc, cMul_comm F (omega2C F) (omegaC F), hww2, cMul_one, cMul_assoc, hw2sq] at hbc
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hA2, hbc.1, hbc.2⟩))))
    | inr hbc =>
      rw [hA2, cMul_assoc, hw2sq, cMul_assoc, cMul_comm F (omega2C F) (omegaC F), hww2, cMul_one] at hbc
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hA2, hbc.1, hbc.2⟩))))

/-! ### Hadamard Parallelogram, Walsh–Hadamard 3-Root Cancellation, & Collinear Heron Reduction -/

theorem unit_hadamard_pair {R : Type} (F : OrderedF6Field R) {x y : ComplexOver R}
    (hx : cNormSq F x = F.one) (hy : cNormSq F y = F.one) :
    let w := cAdd F x y
    let z := cSub F x y
    let m := cNormSq F w
    let n := cNormSq F z
    let t := (cMul F w (cConj F z)).im
    n = rSub F (rNat F 4) m ∧
    cMul F w (cConj F z) = ⟨F.zero, t⟩ ∧
    F.mul t t = F.mul m (rSub F (rNat F 4) m) ∧
    cScale F m z = cMul F ⟨F.zero, F.neg t⟩ w := by
  let w := cAdd F x y; let z := cSub F x y
  let m := cNormSq F w; let n := cNormSq F z; let t := (cMul F w (cConj F z)).im
  have hmn : F.add m n = rNat F 4 := by
    have hid : F.add m n = F.mul (rNat F 2) (F.add (cNormSq F x) (cNormSq F y)) :=
      sPoly_eq F [x.re, x.im, y.re, y.im]
        (.add (.add (.mul (.add (.var 0) (.var 2)) (.add (.var 0) (.var 2)))
                    (.mul (.add (.var 1) (.var 3)) (.add (.var 1) (.var 3))))
              (.add (.mul (.sub (.var 0) (.var 2)) (.sub (.var 0) (.var 2)))
                    (.mul (.sub (.var 1) (.var 3)) (.sub (.var 1) (.var 3)))))
        (.mul (.nat 2) (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                             (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))) rfl
    rw [hx, hy] at hid
    exact hid.trans (sPoly_eq F [] (.mul (.nat 2) (.add (.nat 1) (.nat 1))) (.nat 4) rfl)
  have hn_eq : n = rSub F (rNat F 4) m := by
    rw [← hmn]; exact sPoly_eq F [m, n] (.var 1) (.sub (.add (.var 0) (.var 1)) (.var 0)) rfl
  have hwz_re : (cMul F w (cConj F z)).re = F.zero := by
    have hid : (cMul F w (cConj F z)).re = rSub F (cNormSq F x) (cNormSq F y) :=
      sPoly_eq F [x.re, x.im, y.re, y.im]
        (.sub (.mul (.add (.var 0) (.var 2)) (.sub (.var 0) (.var 2)))
              (.mul (.add (.var 1) (.var 3)) (.neg (.sub (.var 1) (.var 3)))))
        (.sub (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
              (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))) rfl
    rw [hx, hy] at hid; exact hid.trans (F.add_neg F.one)
  have hwz : cMul F w (cConj F z) = ⟨F.zero, t⟩ := cExt hwz_re rfl
  have htt : F.mul t t = F.mul m (rSub F (rNat F 4) m) := by
    have hns := cNormSq_mul F w (cConj F z)
    rw [hwz, cNormSq_conj] at hns
    have h0t : cNormSq F ⟨F.zero, t⟩ = F.mul t t := by
      unfold cNormSq; dsimp only; rw [rMul_zero, F.zero_add]
    rw [h0t] at hns
    change F.mul t t = F.mul m n at hns
    rw [hn_eq] at hns; exact hns
  have hmz : cScale F m z = cMul F ⟨F.zero, F.neg t⟩ w := by
    have hconj := congrArg (cConj F) hwz
    rw [cConj_mul, cConj_conj] at hconj
    have hmul := congrArg (cMul F w) hconj
    rw [← cMul_assoc, cMul_conj_self, ← cScale_eq_mul, cMul_comm F w (cConj F ⟨F.zero, t⟩)] at hmul
    exact hmul
  exact ⟨hn_eq, hwz, htt, hmz⟩

theorem w0_two_eq {R : Type} (F : OrderedF6Field R) {x y : ComplexOver R}
    (hx : x = cOne F) (hy : cNormSq F y = F.one) :
    let w := cAdd F x y
    let z := cSub F x y
    cScale F (rNat F 2) w = ⟨cNormSq F w, (cMul F w (cConj F z)).im⟩ := by
  rw [hx]
  have hre : F.mul (rNat F 2) (F.add F.one y.re) = cNormSq F (cAdd F (cOne F) y) := by
    have hid : cNormSq F (cAdd F (cOne F) y) = F.add (rSub F (cNormSq F y) F.one) (F.mul (rNat F 2) (F.add F.one y.re)) :=
      sPoly_eq F [y.re, y.im]
        (.add (.mul (.add (.nat 1) (.var 0)) (.add (.nat 1) (.var 0)))
              (.mul (.add (.nat 0) (.var 1)) (.add (.nat 0) (.var 1))))
        (.add (.sub (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.nat 1))
              (.mul (.nat 2) (.add (.nat 1) (.var 0)))) rfl
    rw [hy, rSub_self, F.zero_add] at hid; exact hid.symm
  have him : F.mul (rNat F 2) (F.add F.zero y.im) = (cMul F (cAdd F (cOne F) y) (cConj F (cSub F (cOne F) y))).im :=
    sPoly_eq F [y.re, y.im]
      (.mul (.nat 2) (.add (.nat 0) (.var 1)))
      (.add (.mul (.add (.nat 1) (.var 0)) (.neg (.sub (.nat 0) (.var 1))))
            (.mul (.add (.nat 0) (.var 1)) (.sub (.nat 1) (.var 0)))) rfl
  exact cExt hre him

theorem fourier3_triple_invariants {R : Type} (F : OrderedF6Field R) {u0 u1 u2 : ComplexOver R}
    (hc0 : cNormSq F (cAdd F (cAdd F (cScale F (rNat F 4) u0) (cScale F (rNat F 4) u1)) (cScale F (rNat F 4) u2)) = rNat F 96)
    (hc1 : cNormSq F (cAdd F (cAdd F (cScale F (rNat F 4) u0) (cMul F (evalMc F (mcConjP omega4Mc)) u1)) (cMul F (evalMc F omega4Mc) u2)) = rNat F 96)
    (hc2 : cNormSq F (cAdd F (cAdd F (cScale F (rNat F 4) u0) (cMul F (evalMc F omega4Mc) u1)) (cMul F (evalMc F (mcConjP omega4Mc)) u2)) = rNat F 96) :
    F.add (F.add (cNormSq F u0) (cNormSq F u1)) (cNormSq F u2) = rNat F 6 ∧
    cAdd F (cAdd F (cMul F u0 (cConj F u1)) (cMul F u1 (cConj F u2))) (cMul F u2 (cConj F u0)) = cZero F := by
  have hw_ev : evalMc F omega4Mc = ⟨F.neg (rNat F 2), rS2 F⟩ :=
    cExt (sPoly_eq F [] (.muCst omega4Mc.re) (.neg (.nat 2)) rfl)
         (sPoly_eq F [] (.muCst omega4Mc.im) (.mul .mu .mu) rfl)
  have hw2_ev : evalMc F (mcConjP omega4Mc) = ⟨F.neg (rNat F 2), F.neg (rS2 F)⟩ := by
    rw [evalMc_conj, hw_ev]; rfl
  rw [hw_ev, hw2_ev] at hc1 hc2
  let msum := F.add (F.add (cNormSq F u0) (cNormSq F u1)) (cNormSq F u2)
  let S := cAdd F (cAdd F (cMul F u0 (cConj F u1)) (cMul F u1 (cConj F u2))) (cMul F u2 (cConj F u0))
  let env6 : List R := [u0.re, u0.im, u1.re, u1.im, u2.re, u2.im]
  have h48 : F.mul (rNat F 48) msum = rNat F 288 := by
    have hid : F.mul (rNat F 48) msum =
        F.add (F.add (cNormSq F (cAdd F (cAdd F (cScale F (rNat F 4) u0) (cScale F (rNat F 4) u1)) (cScale F (rNat F 4) u2)))
                     (cNormSq F (cAdd F (cAdd F (cScale F (rNat F 4) u0) (cMul F ⟨F.neg (rNat F 2), F.neg (rS2 F)⟩ u1)) (cMul F ⟨F.neg (rNat F 2), rS2 F⟩ u2))))
              (cNormSq F (cAdd F (cAdd F (cScale F (rNat F 4) u0) (cMul F ⟨F.neg (rNat F 2), rS2 F⟩ u1)) (cMul F ⟨F.neg (rNat F 2), F.neg (rS2 F)⟩ u2))) :=
      sPoly_eq F env6
        (.mul (.nat 48) (.add (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                                    (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))
                              (.add (.mul (.var 4) (.var 4)) (.mul (.var 5) (.var 5)))))
        (.add (.add (.add (.mul (.add (.add (.mul (.nat 4) (.var 0)) (.mul (.nat 4) (.var 2))) (.mul (.nat 4) (.var 4)))
                                (.add (.add (.mul (.nat 4) (.var 0)) (.mul (.nat 4) (.var 2))) (.mul (.nat 4) (.var 4))))
                          (.mul (.add (.add (.mul (.nat 4) (.var 1)) (.mul (.nat 4) (.var 3))) (.mul (.nat 4) (.var 5)))
                                (.add (.add (.mul (.nat 4) (.var 1)) (.mul (.nat 4) (.var 3))) (.mul (.nat 4) (.var 5)))))
                    (.add (.mul (.add (.add (.mul (.nat 4) (.var 0)) (.sub (.mul (.neg (.nat 2)) (.var 2)) (.mul (.neg (.mul .mu .mu)) (.var 3))))
                                      (.sub (.mul (.neg (.nat 2)) (.var 4)) (.mul (.mul .mu .mu) (.var 5))))
                                (.add (.add (.mul (.nat 4) (.var 0)) (.sub (.mul (.neg (.nat 2)) (.var 2)) (.mul (.neg (.mul .mu .mu)) (.var 3))))
                                      (.sub (.mul (.neg (.nat 2)) (.var 4)) (.mul (.mul .mu .mu) (.var 5)))))
                          (.mul (.add (.add (.mul (.nat 4) (.var 1)) (.add (.mul (.neg (.nat 2)) (.var 3)) (.mul (.neg (.mul .mu .mu)) (.var 2))))
                                      (.add (.mul (.neg (.nat 2)) (.var 5)) (.mul (.mul .mu .mu) (.var 4))))
                                (.add (.add (.mul (.nat 4) (.var 1)) (.add (.mul (.neg (.nat 2)) (.var 3)) (.mul (.neg (.mul .mu .mu)) (.var 2))))
                                      (.add (.mul (.neg (.nat 2)) (.var 5)) (.mul (.mul .mu .mu) (.var 4)))))))
              (.add (.mul (.add (.add (.mul (.nat 4) (.var 0)) (.sub (.mul (.neg (.nat 2)) (.var 2)) (.mul (.mul .mu .mu) (.var 3))))
                                (.sub (.mul (.neg (.nat 2)) (.var 4)) (.mul (.neg (.mul .mu .mu)) (.var 5))))
                          (.add (.add (.mul (.nat 4) (.var 0)) (.sub (.mul (.neg (.nat 2)) (.var 2)) (.mul (.mul .mu .mu) (.var 3))))
                                (.sub (.mul (.neg (.nat 2)) (.var 4)) (.mul (.neg (.mul .mu .mu)) (.var 5)))))
                    (.mul (.add (.add (.mul (.nat 4) (.var 1)) (.add (.mul (.neg (.nat 2)) (.var 3)) (.mul (.mul .mu .mu) (.var 2))))
                                (.add (.mul (.neg (.nat 2)) (.var 5)) (.mul (.neg (.mul .mu .mu)) (.var 4))))
                          (.add (.add (.mul (.nat 4) (.var 1)) (.add (.mul (.neg (.nat 2)) (.var 3)) (.mul (.mul .mu .mu) (.var 2))))
                                (.add (.mul (.neg (.nat 2)) (.var 5)) (.mul (.neg (.mul .mu .mu)) (.var 4))))))) rfl
    rw [hc0, hc1, hc2, ← rNat_add, ← rNat_add] at hid; exact hid
  have hmsum : msum = rNat F 6 := by
    apply rMul_left_cancel F (rNat_succ_ne_zero F 47)
    rw [h48, ← rNat_mul]
  have hSr : F.mul (rNat F 32) S.re = F.zero := by
    have hid : F.mul (rNat F 32) S.re =
        rSub F (cNormSq F (cAdd F (cAdd F (cScale F (rNat F 4) u0) (cScale F (rNat F 4) u1)) (cScale F (rNat F 4) u2)))
               (F.mul (rNat F 16) msum) :=
      sPoly_eq F env6
        (.mul (.nat 32) (.add (.add (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.neg (.var 3))))
                                    (.sub (.mul (.var 2) (.var 4)) (.mul (.var 3) (.neg (.var 5)))))
                              (.sub (.mul (.var 4) (.var 0)) (.mul (.var 5) (.neg (.var 1))))))
        (.sub (.add (.mul (.add (.add (.mul (.nat 4) (.var 0)) (.mul (.nat 4) (.var 2))) (.mul (.nat 4) (.var 4)))
                          (.add (.add (.mul (.nat 4) (.var 0)) (.mul (.nat 4) (.var 2))) (.mul (.nat 4) (.var 4))))
                    (.mul (.add (.add (.mul (.nat 4) (.var 1)) (.mul (.nat 4) (.var 3))) (.mul (.nat 4) (.var 5)))
                          (.add (.add (.mul (.nat 4) (.var 1)) (.mul (.nat 4) (.var 3))) (.mul (.nat 4) (.var 5)))))
              (.mul (.nat 16) (.add (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                                          (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))
                                    (.add (.mul (.var 4) (.var 4)) (.mul (.var 5) (.var 5)))))) rfl
    rw [hc0, hmsum, ← rNat_mul, rSub_self] at hid; exact hid
  have hSi : F.mul (F.mul (rNat F 16) (rS2 F)) S.im = F.zero := by
    have hid : F.mul (F.mul (rNat F 16) (rS2 F)) S.im =
        rSub F (cNormSq F (cAdd F (cAdd F (cScale F (rNat F 4) u0) (cMul F ⟨F.neg (rNat F 2), rS2 F⟩ u1)) (cMul F ⟨F.neg (rNat F 2), F.neg (rS2 F)⟩ u2)))
               (cNormSq F (cAdd F (cAdd F (cScale F (rNat F 4) u0) (cMul F ⟨F.neg (rNat F 2), F.neg (rS2 F)⟩ u1)) (cMul F ⟨F.neg (rNat F 2), rS2 F⟩ u2))) :=
      sPoly_eq F env6
        (.mul (.mul (.nat 16) (.mul .mu .mu))
              (.add (.add (.add (.mul (.var 0) (.neg (.var 3))) (.mul (.var 1) (.var 2)))
                          (.add (.mul (.var 2) (.neg (.var 5))) (.mul (.var 3) (.var 4))))
                    (.add (.mul (.var 4) (.neg (.var 1))) (.mul (.var 5) (.var 0)))))
        (.sub (.add (.mul (.add (.add (.mul (.nat 4) (.var 0)) (.sub (.mul (.neg (.nat 2)) (.var 2)) (.mul (.mul .mu .mu) (.var 3))))
                                (.sub (.mul (.neg (.nat 2)) (.var 4)) (.mul (.neg (.mul .mu .mu)) (.var 5))))
                          (.add (.add (.mul (.nat 4) (.var 0)) (.sub (.mul (.neg (.nat 2)) (.var 2)) (.mul (.mul .mu .mu) (.var 3))))
                                (.sub (.mul (.neg (.nat 2)) (.var 4)) (.mul (.neg (.mul .mu .mu)) (.var 5)))))
                    (.mul (.add (.add (.mul (.nat 4) (.var 1)) (.add (.mul (.neg (.nat 2)) (.var 3)) (.mul (.mul .mu .mu) (.var 2))))
                                (.add (.mul (.neg (.nat 2)) (.var 5)) (.mul (.neg (.mul .mu .mu)) (.var 4))))
                          (.add (.add (.mul (.nat 4) (.var 1)) (.add (.mul (.neg (.nat 2)) (.var 3)) (.mul (.mul .mu .mu) (.var 2))))
                                (.add (.mul (.neg (.nat 2)) (.var 5)) (.mul (.neg (.mul .mu .mu)) (.var 4))))))
              (.add (.mul (.add (.add (.mul (.nat 4) (.var 0)) (.sub (.mul (.neg (.nat 2)) (.var 2)) (.mul (.neg (.mul .mu .mu)) (.var 3))))
                                (.sub (.mul (.neg (.nat 2)) (.var 4)) (.mul (.mul .mu .mu) (.var 5))))
                          (.add (.add (.mul (.nat 4) (.var 0)) (.sub (.mul (.neg (.nat 2)) (.var 2)) (.mul (.neg (.mul .mu .mu)) (.var 3))))
                                (.sub (.mul (.neg (.nat 2)) (.var 4)) (.mul (.mul .mu .mu) (.var 5)))))
                    (.mul (.add (.add (.mul (.nat 4) (.var 1)) (.add (.mul (.neg (.nat 2)) (.var 3)) (.mul (.neg (.mul .mu .mu)) (.var 2))))
                                (.add (.mul (.neg (.nat 2)) (.var 5)) (.mul (.mul .mu .mu) (.var 4))))
                          (.add (.add (.mul (.nat 4) (.var 1)) (.add (.mul (.neg (.nat 2)) (.var 3)) (.mul (.neg (.mul .mu .mu)) (.var 2))))
                                (.add (.mul (.neg (.nat 2)) (.var 5)) (.mul (.mul .mu .mu) (.var 4))))))) rfl
    rw [hc1, hc2, rSub_self] at hid; exact hid
  have hSr0 : S.re = F.zero :=
    rMul_left_cancel F (rNat_succ_ne_zero F 31) (hSr.trans (rMul_zero F (rNat F 32)).symm)
  have hSi0 : S.im = F.zero :=
    rMul_left_cancel F (rMul_ne_zero F (rNat_succ_ne_zero F 15) (rPos_ne_zero F (F.pos_mul F.pos_mu F.pos_mu)))
      (hSi.trans (rMul_zero F _).symm)
  exact ⟨hmsum, cExt hSr0 hSi0⟩

theorem pos_triple_of_hadamard {R : Type} (F : OrderedF6Field R)
    {w0 w1 w2 z0 z1 z2 : ComplexOver R}
    (hmn0 : cNormSq F z0 = rSub F (rNat F 4) (cNormSq F w0))
    (hmn1 : cNormSq F z1 = rSub F (rNat F 4) (cNormSq F w1))
    (hmn2 : cNormSq F z2 = rSub F (rNat F 4) (cNormSq F w2))
    (hmsum : F.add (F.add (cNormSq F w0) (cNormSq F w1)) (cNormSq F w2) = rNat F 6)
    (hS : cAdd F (cAdd F (cMul F w0 (cConj F w1)) (cMul F w1 (cConj F w2))) (cMul F w2 (cConj F w0)) = cZero F) :
    F.Pos (cNormSq F w0) ∧ F.Pos (cNormSq F w1) ∧ F.Pos (cNormSq F w2) := by
  have not_six : ∀ (w z : ComplexOver R), cNormSq F z = rSub F (rNat F 4) (cNormSq F w) → cNormSq F w ≠ rNat F 6 :=
    fun w z hmn h6 => by
      rw [h6] at hmn
      have hpos : F.Pos (F.add (rNat F 2) (cNormSq F z)) := by
        unfold cNormSq; rw [← F.add_assoc]; exact rPos_add_sq F (rPos_add_sq F (rNat_pos F 1))
      have h0 : F.add (rNat F 2) (cNormSq F z) = F.zero := by
        rw [hmn]; exact sPoly_eq F [] (.add (.nat 2) (.sub (.nat 4) (.nat 6))) (.nat 0) rfl
      exact rPos_ne_zero F hpos h0
  have ne_zero : ∀ (ua ub uc zb zc : ComplexOver R),
      cNormSq F zb = rSub F (rNat F 4) (cNormSq F ub) →
      cNormSq F zc = rSub F (rNat F 4) (cNormSq F uc) →
      F.add (F.add (cNormSq F ua) (cNormSq F ub)) (cNormSq F uc) = rNat F 6 →
      cAdd F (cAdd F (cMul F ua (cConj F ub)) (cMul F ub (cConj F uc))) (cMul F uc (cConj F ua)) = cZero F →
      ua ≠ cZero F := fun ua ub uc zb zc hnb hnc hsum hcyc hua0 => by
    rw [hua0, cZero_mul, cConj_zero, cMul_zero, cZero_add, cAdd_zero] at hcyc
    have hma0 : cNormSq F ua = F.zero := by rw [hua0]; exact cNormSq_zero F
    rw [hma0, F.zero_add] at hsum
    match cMul_eq_zero F hcyc with
    | Or.inl hub0 =>
      have hmb0 : cNormSq F ub = F.zero := by rw [hub0]; exact cNormSq_zero F
      rw [hmb0, F.zero_add] at hsum
      exact not_six uc zc hnc hsum
    | Or.inr hcuc0 =>
      have huc0 : uc = cZero F := by rw [← cConj_conj F uc, hcuc0, cConj_zero]
      have hmc0 : cNormSq F uc = F.zero := by rw [huc0]; exact cNormSq_zero F
      rw [hmc0, rAdd_zero] at hsum
      exact not_six ub zb hnb hsum
  have hsum120 : F.add (F.add (cNormSq F w1) (cNormSq F w2)) (cNormSq F w0) = rNat F 6 := by
    rw [F.add_comm _ (cNormSq F w0), ← F.add_assoc]; exact hmsum
  have hS120 : cAdd F (cAdd F (cMul F w1 (cConj F w2)) (cMul F w2 (cConj F w0))) (cMul F w0 (cConj F w1)) = cZero F := by
    rw [cAdd_comm F _ (cMul F w0 (cConj F w1)), ← cAdd_assoc]; exact hS
  have hsum201 : F.add (F.add (cNormSq F w2) (cNormSq F w0)) (cNormSq F w1) = rNat F 6 := by
    rw [F.add_comm _ (cNormSq F w1), ← F.add_assoc]; exact hsum120
  have hS201 : cAdd F (cAdd F (cMul F w2 (cConj F w0)) (cMul F w0 (cConj F w1))) (cMul F w1 (cConj F w2)) = cZero F := by
    rw [cAdd_comm F _ (cMul F w1 (cConj F w2)), ← cAdd_assoc]; exact hS120
  exact ⟨cNormSq_pos F (ne_zero w0 w1 w2 z1 z2 hmn1 hmn2 hmsum hS),
         cNormSq_pos F (ne_zero w1 w2 w0 z2 z0 hmn2 hmn0 hsum120 hS120),
         cNormSq_pos F (ne_zero w2 w0 w1 z0 z1 hmn0 hmn1 hsum201 hS201)⟩

theorem collinear_real_prods {R : Type} (F : OrderedF6Field R)
    {U0 U1 U2 : ComplexOver R} {m0 m1 m2 : R}
    (hn0 : cNormSq F U0 = F.mul m0 m1)
    (hn1 : cNormSq F U1 = F.mul m1 m2)
    (hn2 : cNormSq F U2 = F.mul m2 m0)
    (hS : cAdd F (cAdd F U0 U1) U2 = cZero F)
    (him01 : (cMul F U0 (cConj F U1)).im = F.zero) :
    let pA := (cMul F U0 (cConj F U2)).re
    let pB := (cMul F U1 (cConj F U2)).re
    F.add (F.add pA pB) (F.mul m2 m0) = F.zero ∧
    F.mul pA pA = F.mul (F.mul m0 m1) (F.mul m2 m0) ∧
    F.mul pB pB = F.mul (F.mul m1 m2) (F.mul m2 m0) := by
  have him21 : (cMul F U2 (cConj F U1)).im = F.zero := by
    have h1 := congrArg (fun t => cMul F t (cConj F U1)) hS
    rw [cZero_mul, cRight_distrib, cRight_distrib] at h1
    have hi := congrArg ComplexOver.im h1
    change F.add (F.add (cMul F U0 (cConj F U1)).im (cMul F U1 (cConj F U1)).im) (cMul F U2 (cConj F U1)).im = F.zero at hi
    have h11 : (cMul F U1 (cConj F U1)).im = F.zero := by rw [cMul_conj_self]; rfl
    rw [him01, h11, F.zero_add, F.zero_add] at hi; exact hi
  have him12 : (cMul F U1 (cConj F U2)).im = F.zero := by
    have hc : cConj F (cMul F U2 (cConj F U1)) = cMul F U1 (cConj F U2) := by
      rw [cConj_mul, cConj_conj, cMul_comm]
    have h0 := congrArg ComplexOver.im hc
    change F.neg (cMul F U2 (cConj F U1)).im = (cMul F U1 (cConj F U2)).im at h0
    rw [him21, rNeg_zero] at h0; exact h0.symm
  have hS_U2 := congrArg (fun t => cMul F t (cConj F U2)) hS
  rw [cZero_mul, cRight_distrib, cRight_distrib, cMul_conj_self, hn2] at hS_U2
  have him02 : (cMul F U0 (cConj F U2)).im = F.zero := by
    have hi := congrArg ComplexOver.im hS_U2
    change F.add (F.add (cMul F U0 (cConj F U2)).im (cMul F U1 (cConj F U2)).im) F.zero = F.zero at hi
    rw [him12, rAdd_zero, rAdd_zero] at hi; exact hi
  have hpA2 : F.mul (cMul F U0 (cConj F U2)).re (cMul F U0 (cConj F U2)).re = F.mul (F.mul m0 m1) (F.mul m2 m0) := by
    have hn := cNormSq_mul F U0 (cConj F U2)
    rw [cNormSq_conj, hn0, hn2] at hn
    unfold cNormSq at hn; rw [him02, rMul_zero, rAdd_zero] at hn; exact hn
  have hpB2 : F.mul (cMul F U1 (cConj F U2)).re (cMul F U1 (cConj F U2)).re = F.mul (F.mul m1 m2) (F.mul m2 m0) := by
    have hn := cNormSq_mul F U1 (cConj F U2)
    rw [cNormSq_conj, hn1, hn2] at hn
    unfold cNormSq at hn; rw [him12, rMul_zero, rAdd_zero] at hn; exact hn
  exact ⟨congrArg ComplexOver.re hS_U2, hpA2, hpB2⟩

theorem heron_24_of_collinear {R : Type} (F : OrderedF6Field R)
    {U0 U1 U2 : ComplexOver R} {m0 m1 m2 : R}
    (hm0 : F.Pos m0) (hm2 : F.Pos m2)
    (hmsum : F.add (F.add m0 m1) m2 = rNat F 6)
    (hn0 : cNormSq F U0 = F.mul m0 m1)
    (hn1 : cNormSq F U1 = F.mul m1 m2)
    (hn2 : cNormSq F U2 = F.mul m2 m0)
    (hS : cAdd F (cAdd F U0 U1) U2 = cZero F)
    (him01 : (cMul F U0 (cConj F U1)).im = F.zero) :
    F.mul (F.add (F.add (F.mul m0 m1) (F.mul m1 m2)) (F.mul m2 m0))
          (F.add (F.add (F.mul m0 m1) (F.mul m1 m2)) (F.mul m2 m0)) =
    F.mul (rNat F 24) (F.mul m0 (F.mul m1 m2)) := by
  let pA := (cMul F U0 (cConj F U2)).re
  let pB := (cMul F U1 (cConj F U2)).re
  have ⟨hp_sum, hpA2, hpB2⟩ := collinear_real_prods F hn0 hn1 hn2 hS him01
  have h2pApB : F.mul (rNat F 2) (F.mul pA pB) =
      F.mul (F.mul m2 m0) (rSub F (rSub F (F.mul m2 m0) (F.mul m0 m1)) (F.mul m1 m2)) := by
    have hsq : F.mul (F.add pA pB) (F.add pA pB) = F.mul (F.mul m2 m0) (F.mul m2 m0) := by
      have hneg : F.add pA pB = F.neg (F.mul m2 m0) :=
        rNeg_unique F ((F.add_comm (F.mul m2 m0) (F.add pA pB)).trans hp_sum)
      rw [hneg, rNeg_mul_neg]
    have hid : F.mul (rNat F 2) (F.mul pA pB) =
        rSub F (rSub F (F.mul (F.add pA pB) (F.add pA pB)) (F.mul pA pA)) (F.mul pB pB) :=
      sPoly_eq F [pA, pB]
        (.mul (.nat 2) (.mul (.var 0) (.var 1)))
        (.sub (.sub (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (.mul (.var 0) (.var 0)))
              (.mul (.var 1) (.var 1))) rfl
    rw [hsq, hpA2, hpB2] at hid
    exact hid.trans (sPoly_eq F [m0, m1, m2]
      (.sub (.sub (.mul (.mul (.var 2) (.var 0)) (.mul (.var 2) (.var 0)))
                  (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 0))))
            (.mul (.mul (.var 1) (.var 2)) (.mul (.var 2) (.var 0))))
      (.mul (.mul (.var 2) (.var 0))
            (.sub (.sub (.mul (.var 2) (.var 0)) (.mul (.var 0) (.var 1))) (.mul (.var 1) (.var 2)))) rfl)
  have hm20_ne : F.mul m2 m0 ≠ F.zero := rMul_ne_zero F (rPos_ne_zero F hm2) (rPos_ne_zero F hm0)
  have hsq2 : F.mul (F.mul (F.mul m2 m0) (F.mul m2 m0))
                    (F.mul (rSub F (rSub F (F.mul m2 m0) (F.mul m0 m1)) (F.mul m1 m2))
                           (rSub F (rSub F (F.mul m2 m0) (F.mul m0 m1)) (F.mul m1 m2))) =
              F.mul (F.mul (F.mul m2 m0) (F.mul m2 m0))
                    (F.mul (rNat F 4) (F.mul m0 (F.mul (F.mul m1 m1) m2))) := by
    have hL := congrArg (fun t => F.mul t t) h2pApB
    have hL_rew : F.mul (F.mul (rNat F 2) (F.mul pA pB)) (F.mul (rNat F 2) (F.mul pA pB)) =
                  F.mul (rNat F 4) (F.mul (F.mul pA pA) (F.mul pB pB)) :=
      sPoly_eq F [pA, pB]
        (.mul (.mul (.nat 2) (.mul (.var 0) (.var 1))) (.mul (.nat 2) (.mul (.var 0) (.var 1))))
        (.mul (.nat 4) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) rfl
    have hR_rew : F.mul (F.mul (F.mul m2 m0) (rSub F (rSub F (F.mul m2 m0) (F.mul m0 m1)) (F.mul m1 m2)))
                        (F.mul (F.mul m2 m0) (rSub F (rSub F (F.mul m2 m0) (F.mul m0 m1)) (F.mul m1 m2))) =
                  F.mul (F.mul (F.mul m2 m0) (F.mul m2 m0))
                        (F.mul (rSub F (rSub F (F.mul m2 m0) (F.mul m0 m1)) (F.mul m1 m2))
                               (rSub F (rSub F (F.mul m2 m0) (F.mul m0 m1)) (F.mul m1 m2))) :=
      sPoly_eq F [F.mul m2 m0, rSub F (rSub F (F.mul m2 m0) (F.mul m0 m1)) (F.mul m1 m2)]
        (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
        (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) rfl
    rw [hL_rew, hR_rew, hpA2, hpB2] at hL
    exact hL.symm.trans (sPoly_eq F [m0, m1, m2]
      (.mul (.nat 4) (.mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 0)))
                           (.mul (.mul (.var 1) (.var 2)) (.mul (.var 2) (.var 0)))))
      (.mul (.mul (.mul (.var 2) (.var 0)) (.mul (.var 2) (.var 0)))
            (.mul (.nat 4) (.mul (.var 0) (.mul (.mul (.var 1) (.var 1)) (.var 2))))) rfl)
  have hcore := rMul_left_cancel F (rMul_ne_zero F hm20_ne hm20_ne) hsq2
  have hsym : rSub F (F.mul (F.add (F.add (F.mul m0 m1) (F.mul m1 m2)) (F.mul m2 m0))
                            (F.add (F.add (F.mul m0 m1) (F.mul m1 m2)) (F.mul m2 m0)))
                     (F.mul (rNat F 4) (F.mul (F.add (F.add m0 m1) m2) (F.mul m0 (F.mul m1 m2)))) =
              rSub F (F.mul (rSub F (rSub F (F.mul m2 m0) (F.mul m0 m1)) (F.mul m1 m2))
                            (rSub F (rSub F (F.mul m2 m0) (F.mul m0 m1)) (F.mul m1 m2)))
                     (F.mul (rNat F 4) (F.mul m0 (F.mul (F.mul m1 m1) m2))) :=
    sPoly_eq F [m0, m1, m2]
      (.sub (.mul (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 2))) (.mul (.var 2) (.var 0)))
                  (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 2))) (.mul (.var 2) (.var 0))))
            (.mul (.nat 4) (.mul (.add (.add (.var 0) (.var 1)) (.var 2)) (.mul (.var 0) (.mul (.var 1) (.var 2))))))
      (.sub (.mul (.sub (.sub (.mul (.var 2) (.var 0)) (.mul (.var 0) (.var 1))) (.mul (.var 1) (.var 2)))
                  (.sub (.sub (.mul (.var 2) (.var 0)) (.mul (.var 0) (.var 1))) (.mul (.var 1) (.var 2))))
            (.mul (.nat 4) (.mul (.var 0) (.mul (.mul (.var 1) (.var 1)) (.var 2))))) rfl
  rw [hcore, rSub_self, hmsum] at hsym
  have h24 : F.mul (rNat F 4) (F.mul (rNat F 6) (F.mul m0 (F.mul m1 m2))) =
             F.mul (rNat F 24) (F.mul m0 (F.mul m1 m2)) := by
    rw [← F.mul_assoc, ← rNat_mul]
  rw [h24] at hsym
  exact (rSub_eq_zero_iff F).mp hsym

/-! ### Branch B Modular Edge, Cube-Root, & Sign Solvers (Zero Axiom, Zero Duplication) -/

def delta2Mr : MuRing := ⟨⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩
def rho1_4Mr : MuRing := ⟨⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩
def rho2_4Mr : MuRing := ⟨⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩
def magCa2Mr : MuRing := ⟨⟨0, 2⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩
def tbMagMr  : MuRing := ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩

def deltaR {R : Type} (F : OrderedF6Field R) : R := F.mul (F.inv (rNat F 2)) (evalMu F delta2Mr)
def rho1R  {R : Type} (F : OrderedF6Field R) : R := F.mul (F.inv (rNat F 4)) (evalMu F rho1_4Mr)
def rho2R  {R : Type} (F : OrderedF6Field R) : R := F.mul (F.inv (rNat F 4)) (evalMu F rho2_4Mr)
def magCaR {R : Type} (F : OrderedF6Field R) : R := F.mul (F.inv (rNat F 2)) (evalMu F magCa2Mr)
def tbMagR {R : Type} (F : OrderedF6Field R) : R := evalMu F tbMagMr

theorem two_mul_deltaR {R : Type} (F : OrderedF6Field R) :
    F.mul (rNat F 2) (deltaR F) = evalMu F delta2Mr := by
  unfold deltaR; rw [← F.mul_assoc, F.mul_inv (rNat_succ_ne_zero F 1), F.one_mul]

theorem four_mul_rho1R {R : Type} (F : OrderedF6Field R) :
    F.mul (rNat F 4) (rho1R F) = evalMu F rho1_4Mr := by
  unfold rho1R; rw [← F.mul_assoc, F.mul_inv (rNat_succ_ne_zero F 3), F.one_mul]

theorem four_mul_rho2R {R : Type} (F : OrderedF6Field R) :
    F.mul (rNat F 4) (rho2R F) = evalMu F rho2_4Mr := by
  unfold rho2R; rw [← F.mul_assoc, F.mul_inv (rNat_succ_ne_zero F 3), F.one_mul]

theorem two_mul_magCaR {R : Type} (F : OrderedF6Field R) :
    F.mul (rNat F 2) (magCaR F) = evalMu F magCa2Mr := by
  unfold magCaR; rw [← F.mul_assoc, F.mul_inv (rNat_succ_ne_zero F 1), F.one_mul]

theorem zero_sum_P_eq_delta {R : Type} (F : OrderedF6Field R) {da db dc : R}
    (hda : da = F.zero)
    (hsum : F.add (F.add da db) dc = F.zero)
    (hPsq : F.mul (F.add (F.neg (F.add (F.add (F.mul da db) (F.mul db dc)) (F.mul dc da))) (rNat F 12))
                  (F.add (F.neg (F.add (F.add (F.mul da db) (F.mul db dc)) (F.mul dc da))) (rNat F 12)) =
            F.mul (F.mul (rNat F 4) (rS2 F)) (F.mul (rNat F 4) (rS2 F))) :
    (db = F.neg (deltaR F) ∧ dc = deltaR F) ∨ (db = deltaR F ∧ dc = F.neg (deltaR F)) := by
  have hdc : dc = F.neg db := by
    rw [hda, F.zero_add] at hsum; exact rNeg_unique F hsum
  have hP_db2 : F.neg (F.add (F.add (F.mul da db) (F.mul db dc)) (F.mul dc da)) = F.mul db db := by
    rw [hda, hdc]
    exact sPoly_eq F [db] (.neg (.add (.add (.mul (.nat 0) (.var 0)) (.mul (.var 0) (.neg (.var 0)))) (.mul (.neg (.var 0)) (.nat 0))))
      (.mul (.var 0) (.var 0)) rfl
  rw [hP_db2] at hPsq
  have hposL : F.Pos (F.add (F.mul db db) (rNat F 12)) := by
    rw [F.add_comm]; exact rPos_add_sq F (rNat_pos F 11)
  have hposR : F.Pos (F.mul (rNat F 4) (rS2 F)) :=
    F.pos_mul (rNat_pos F 3) (F.pos_mul F.pos_mu F.pos_mu)
  have hlin := rSq_eq_sq_pos F hposL hposR hPsq
  have h4db2 : F.mul (F.mul (rNat F 2) db) (F.mul (rNat F 2) db) =
               F.mul (evalMu F delta2Mr) (evalMu F delta2Mr) := by
    have h1 : F.mul (rNat F 4) (F.mul db db) = F.mul (rNat F 4) (rSub F (F.mul (rNat F 4) (rS2 F)) (rNat F 12)) := by
      apply congrArg (F.mul (rNat F 4))
      have h2 := congrArg (fun t => rSub F t (rNat F 12)) hlin
      have h3 : rSub F (F.add (F.mul db db) (rNat F 12)) (rNat F 12) = F.mul db db :=
        sPoly_eq F [db] (.sub (.add (.mul (.var 0) (.var 0)) (.nat 12)) (.nat 12)) (.mul (.var 0) (.var 0)) rfl
      rw [h3] at h2; exact h2
    have hL4 : F.mul (F.mul (rNat F 2) db) (F.mul (rNat F 2) db) = F.mul (rNat F 4) (F.mul db db) :=
      sPoly_eq F [db] (.mul (.mul (.nat 2) (.var 0)) (.mul (.nat 2) (.var 0))) (.mul (.nat 4) (.mul (.var 0) (.var 0))) rfl
    have hR4 : F.mul (evalMu F delta2Mr) (evalMu F delta2Mr) =
               F.mul (rNat F 4) (rSub F (F.mul (rNat F 4) (rS2 F)) (rNat F 12)) :=
      sPoly_eq F [] (.mul (.muCst delta2Mr) (.muCst delta2Mr))
        (.mul (.nat 4) (.sub (.mul (.nat 4) (.mul .mu .mu)) (.nat 12))) rfl
    rw [hL4, hR4]; exact h1
  have h2ne := rNat_succ_ne_zero F 1
  match rSq_eq_sq F h4db2 with
  | Or.inl hp =>
    rw [← two_mul_deltaR F] at hp
    have hdb := rMul_left_cancel F h2ne hp
    refine Or.inr ⟨hdb, ?_⟩; rw [hdc, hdb]
  | Or.inr hn =>
    rw [← two_mul_deltaR F, ← rMul_neg] at hn
    have hdb := rMul_left_cancel F h2ne hn
    refine Or.inl ⟨hdb, ?_⟩; rw [hdc, hdb, rNeg_neg]

theorem heron_pair_to_PQ {R : Type} (F : OrderedF6Field R) {m0 m1 m2 : R}
    (hmsum : F.add (F.add m0 m1) m2 = rNat F 6)
    (hw_heron : F.mul (F.add (F.add (F.mul m0 m1) (F.mul m1 m2)) (F.mul m2 m0))
                      (F.add (F.add (F.mul m0 m1) (F.mul m1 m2)) (F.mul m2 m0)) =
                F.mul (rNat F 24) (F.mul m0 (F.mul m1 m2)))
    (hz_heron : F.mul (F.add (F.add (F.mul (rSub F (rNat F 4) m0) (rSub F (rNat F 4) m1))
                                    (F.mul (rSub F (rNat F 4) m1) (rSub F (rNat F 4) m2)))
                             (F.mul (rSub F (rNat F 4) m2) (rSub F (rNat F 4) m0)))
                      (F.add (F.add (F.mul (rSub F (rNat F 4) m0) (rSub F (rNat F 4) m1))
                                    (F.mul (rSub F (rNat F 4) m1) (rSub F (rNat F 4) m2)))
                             (F.mul (rSub F (rNat F 4) m2) (rSub F (rNat F 4) m0))) =
                F.mul (rNat F 24) (F.mul (rSub F (rNat F 4) m0)
                                         (F.mul (rSub F (rNat F 4) m1) (rSub F (rNat F 4) m2)))) :
    let d0 := rSub F m0 (rNat F 2)
    let d1 := rSub F m1 (rNat F 2)
    let d2 := rSub F m2 (rNat F 2)
    let P := F.neg (F.add (F.add (F.mul d0 d1) (F.mul d1 d2)) (F.mul d2 d0))
    F.add (F.add d0 d1) d2 = F.zero ∧
    F.mul d0 (F.mul d1 d2) = F.zero ∧
    F.mul (F.add P (rNat F 12)) (F.add P (rNat F 12)) =
      F.mul (F.mul (rNat F 4) (rS2 F)) (F.mul (rNat F 4) (rS2 F)) := by
  let d0 := rSub F m0 (rNat F 2)
  let d1 := rSub F m1 (rNat F 2)
  let d2 := rSub F m2 (rNat F 2)
  have hd_sum : F.add (F.add d0 d1) d2 = F.zero := by
    have hid : F.add (F.add d0 d1) d2 = rSub F (F.add (F.add m0 m1) m2) (rNat F 6) :=
      sPoly_eq F [m0, m1, m2]
        (.add (.add (.sub (.var 0) (.nat 2)) (.sub (.var 1) (.nat 2))) (.sub (.var 2) (.nat 2)))
        (.sub (.add (.add (.var 0) (.var 1)) (.var 2)) (.nat 6)) rfl
    rw [hmsum, rSub_self] at hid; exact hid
  have hd2_neg : d2 = F.neg (F.add d0 d1) := rNeg_unique F hd_sum
  have hm0_d : m0 = F.add (rNat F 2) d0 := sPoly_eq F [m0] (.var 0) (.add (.nat 2) (.sub (.var 0) (.nat 2))) rfl
  have hm1_d : m1 = F.add (rNat F 2) d1 := sPoly_eq F [m1] (.var 0) (.add (.nat 2) (.sub (.var 0) (.nat 2))) rfl
  have hm2_d : m2 = F.add (rNat F 2) d2 := sPoly_eq F [m2] (.var 0) (.add (.nat 2) (.sub (.var 0) (.nat 2))) rfl
  have hw0 := (rSub_eq_zero_iff F).mpr hw_heron
  have h48Q : F.mul (rNat F 48) (F.mul d0 (F.mul d1 d2)) = F.zero := by
    have hid : F.mul (rNat F 48) (F.mul d0 (F.mul d1 (F.neg (F.add d0 d1)))) =
        rSub F (rSub F (F.mul (rNat F 24) (F.mul (F.add (rNat F 2) d0) (F.mul (F.add (rNat F 2) d1) (F.add (rNat F 2) (F.neg (F.add d0 d1))))))
                       (F.mul (F.add (F.add (F.mul (F.add (rNat F 2) d0) (F.add (rNat F 2) d1))
                                            (F.mul (F.add (rNat F 2) d1) (F.add (rNat F 2) (F.neg (F.add d0 d1)))))
                                     (F.mul (F.add (rNat F 2) (F.neg (F.add d0 d1))) (F.add (rNat F 2) d0)))
                              (F.add (F.add (F.mul (F.add (rNat F 2) d0) (F.add (rNat F 2) d1))
                                            (F.mul (F.add (rNat F 2) d1) (F.add (rNat F 2) (F.neg (F.add d0 d1)))))
                                     (F.mul (F.add (rNat F 2) (F.neg (F.add d0 d1))) (F.add (rNat F 2) d0)))))
               (rSub F (F.mul (rNat F 24) (F.mul (rSub F (rNat F 4) (F.add (rNat F 2) d0))
                                                 (F.mul (rSub F (rNat F 4) (F.add (rNat F 2) d1)) (rSub F (rNat F 4) (F.add (rNat F 2) (F.neg (F.add d0 d1)))))))
                       (F.mul (F.add (F.add (F.mul (rSub F (rNat F 4) (F.add (rNat F 2) d0)) (rSub F (rNat F 4) (F.add (rNat F 2) d1)))
                                            (F.mul (rSub F (rNat F 4) (F.add (rNat F 2) d1)) (rSub F (rNat F 4) (F.add (rNat F 2) (F.neg (F.add d0 d1))))))
                                     (F.mul (rSub F (rNat F 4) (F.add (rNat F 2) (F.neg (F.add d0 d1)))) (rSub F (rNat F 4) (F.add (rNat F 2) d0))))
                              (F.add (F.add (F.mul (rSub F (rNat F 4) (F.add (rNat F 2) d0)) (rSub F (rNat F 4) (F.add (rNat F 2) d1)))
                                            (F.mul (rSub F (rNat F 4) (F.add (rNat F 2) d1)) (rSub F (rNat F 4) (F.add (rNat F 2) (F.neg (F.add d0 d1))))))
                                     (F.mul (rSub F (rNat F 4) (F.add (rNat F 2) (F.neg (F.add d0 d1)))) (rSub F (rNat F 4) (F.add (rNat F 2) d0)))))) :=
      sPoly_eq F [d0, d1]
        (.mul (.nat 48) (.mul (.var 0) (.mul (.var 1) (.neg (.add (.var 0) (.var 1))))))
        (.sub (.sub (.mul (.nat 24) (.mul (.add (.nat 2) (.var 0)) (.mul (.add (.nat 2) (.var 1)) (.add (.nat 2) (.neg (.add (.var 0) (.var 1)))))))
                    (.mul (.add (.add (.mul (.add (.nat 2) (.var 0)) (.add (.nat 2) (.var 1)))
                                      (.mul (.add (.nat 2) (.var 1)) (.add (.nat 2) (.neg (.add (.var 0) (.var 1))))))
                                (.mul (.add (.nat 2) (.neg (.add (.var 0) (.var 1)))) (.add (.nat 2) (.var 0))))
                          (.add (.add (.mul (.add (.nat 2) (.var 0)) (.add (.nat 2) (.var 1)))
                                      (.mul (.add (.nat 2) (.var 1)) (.add (.nat 2) (.neg (.add (.var 0) (.var 1))))))
                                (.mul (.add (.nat 2) (.neg (.add (.var 0) (.var 1)))) (.add (.nat 2) (.var 0))))))
              (.sub (.mul (.nat 24) (.mul (.sub (.nat 4) (.add (.nat 2) (.var 0)))
                                          (.mul (.sub (.nat 4) (.add (.nat 2) (.var 1))) (.sub (.nat 4) (.add (.nat 2) (.neg (.add (.var 0) (.var 1))))))))
                    (.mul (.add (.add (.mul (.sub (.nat 4) (.add (.nat 2) (.var 0))) (.sub (.nat 4) (.add (.nat 2) (.var 1))))
                                      (.mul (.sub (.nat 4) (.add (.nat 2) (.var 1))) (.sub (.nat 4) (.add (.nat 2) (.neg (.add (.var 0) (.var 1)))))))
                                (.mul (.sub (.nat 4) (.add (.nat 2) (.neg (.add (.var 0) (.var 1))))) (.sub (.nat 4) (.add (.nat 2) (.var 0)))))
                          (.add (.add (.mul (.sub (.nat 4) (.add (.nat 2) (.var 0))) (.sub (.nat 4) (.add (.nat 2) (.var 1))))
                                      (.mul (.sub (.nat 4) (.add (.nat 2) (.var 1))) (.sub (.nat 4) (.add (.nat 2) (.neg (.add (.var 0) (.var 1)))))))
                                (.mul (.sub (.nat 4) (.add (.nat 2) (.neg (.add (.var 0) (.var 1))))) (.sub (.nat 4) (.add (.nat 2) (.var 0)))))))) rfl
    rw [← hd2_neg, ← hm0_d, ← hm1_d, ← hm2_d, hw_heron, hz_heron, rSub_self, rSub_self, rSub_self] at hid
    exact hid
  have hQ0 : F.mul d0 (F.mul d1 d2) = F.zero :=
    rMul_left_cancel F (rNat_succ_ne_zero F 47) (h48Q.trans (rMul_zero F (rNat F 48)).symm)
  let P := F.neg (F.add (F.add (F.mul d0 d1) (F.mul d1 d2)) (F.mul d2 d0))
  have hPsq : F.mul (F.add P (rNat F 12)) (F.add P (rNat F 12)) =
              F.mul (F.mul (rNat F 4) (rS2 F)) (F.mul (rNat F 4) (rS2 F)) := by
    have hid : rSub F (F.mul (F.add (F.neg (F.add (F.add (F.mul d0 d1) (F.mul d1 (F.neg (F.add d0 d1)))) (F.mul (F.neg (F.add d0 d1)) d0))) (rNat F 12))
                             (F.add (F.neg (F.add (F.add (F.mul d0 d1) (F.mul d1 (F.neg (F.add d0 d1)))) (F.mul (F.neg (F.add d0 d1)) d0))) (rNat F 12)))
                      (F.mul (F.mul (rNat F 4) (rS2 F)) (F.mul (rNat F 4) (rS2 F))) =
        F.add (rSub F (F.mul (F.add (F.add (F.mul (F.add (rNat F 2) d0) (F.add (rNat F 2) d1))
                                           (F.mul (F.add (rNat F 2) d1) (F.add (rNat F 2) (F.neg (F.add d0 d1)))))
                                    (F.mul (F.add (rNat F 2) (F.neg (F.add d0 d1))) (F.add (rNat F 2) d0)))
                             (F.add (F.add (F.mul (F.add (rNat F 2) d0) (F.add (rNat F 2) d1))
                                           (F.mul (F.add (rNat F 2) d1) (F.add (rNat F 2) (F.neg (F.add d0 d1)))))
                                    (F.mul (F.add (rNat F 2) (F.neg (F.add d0 d1))) (F.add (rNat F 2) d0))))
                      (F.mul (rNat F 24) (F.mul (F.add (rNat F 2) d0) (F.mul (F.add (rNat F 2) d1) (F.add (rNat F 2) (F.neg (F.add d0 d1)))))))
              (F.mul (rNat F 24) (F.mul d0 (F.mul d1 (F.neg (F.add d0 d1))))) :=
      sPoly_eq F [d0, d1]
        (.sub (.mul (.add (.neg (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.neg (.add (.var 0) (.var 1)))))
                                      (.mul (.neg (.add (.var 0) (.var 1))) (.var 0)))) (.nat 12))
                    (.add (.neg (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.neg (.add (.var 0) (.var 1)))))
                                      (.mul (.neg (.add (.var 0) (.var 1))) (.var 0)))) (.nat 12)))
              (.mul (.mul (.nat 4) (.mul .mu .mu)) (.mul (.nat 4) (.mul .mu .mu))))
        (.add (.sub (.mul (.add (.add (.mul (.add (.nat 2) (.var 0)) (.add (.nat 2) (.var 1)))
                                      (.mul (.add (.nat 2) (.var 1)) (.add (.nat 2) (.neg (.add (.var 0) (.var 1))))))
                                (.mul (.add (.nat 2) (.neg (.add (.var 0) (.var 1)))) (.add (.nat 2) (.var 0))))
                          (.add (.add (.mul (.add (.nat 2) (.var 0)) (.add (.nat 2) (.var 1)))
                                      (.mul (.add (.nat 2) (.var 1)) (.add (.nat 2) (.neg (.add (.var 0) (.var 1))))))
                                (.mul (.add (.nat 2) (.neg (.add (.var 0) (.var 1)))) (.add (.nat 2) (.var 0)))))
                    (.mul (.nat 24) (.mul (.add (.nat 2) (.var 0)) (.mul (.add (.nat 2) (.var 1)) (.add (.nat 2) (.neg (.add (.var 0) (.var 1))))))))
              (.mul (.nat 24) (.mul (.var 0) (.mul (.var 1) (.neg (.add (.var 0) (.var 1))))))) rfl
    rw [← hd2_neg, ← hm0_d, ← hm1_d, ← hm2_d, hw0, hQ0, rMul_zero, rAdd_zero] at hid
    exact (rSub_eq_zero_iff F).mp hid
  exact ⟨hd_sum, hQ0, hPsq⟩

theorem branch_b_m_perm6 {R : Type} (F : OrderedF6Field R) {m0 m1 m2 : R}
    (hmsum : F.add (F.add m0 m1) m2 = rNat F 6)
    (hw_heron : F.mul (F.add (F.add (F.mul m0 m1) (F.mul m1 m2)) (F.mul m2 m0))
                      (F.add (F.add (F.mul m0 m1) (F.mul m1 m2)) (F.mul m2 m0)) =
                F.mul (rNat F 24) (F.mul m0 (F.mul m1 m2)))
    (hz_heron : F.mul (F.add (F.add (F.mul (rSub F (rNat F 4) m0) (rSub F (rNat F 4) m1))
                                    (F.mul (rSub F (rNat F 4) m1) (rSub F (rNat F 4) m2)))
                             (F.mul (rSub F (rNat F 4) m2) (rSub F (rNat F 4) m0)))
                      (F.add (F.add (F.mul (rSub F (rNat F 4) m0) (rSub F (rNat F 4) m1))
                                    (F.mul (rSub F (rNat F 4) m1) (rSub F (rNat F 4) m2)))
                             (F.mul (rSub F (rNat F 4) m2) (rSub F (rNat F 4) m0))) =
                F.mul (rNat F 24) (F.mul (rSub F (rNat F 4) m0)
                                         (F.mul (rSub F (rNat F 4) m1) (rSub F (rNat F 4) m2)))) :
    let mb := rSub F (rNat F 2) (deltaR F)
    let mc := F.add (rNat F 2) (deltaR F)
    (m0 = rNat F 2 ∧ m1 = mb ∧ m2 = mc) ∨
    (m0 = rNat F 2 ∧ m1 = mc ∧ m2 = mb) ∨
    (m1 = rNat F 2 ∧ m0 = mb ∧ m2 = mc) ∨
    (m1 = rNat F 2 ∧ m0 = mc ∧ m2 = mb) ∨
    (m2 = rNat F 2 ∧ m0 = mb ∧ m1 = mc) ∨
    (m2 = rNat F 2 ∧ m0 = mc ∧ m1 = mb) := by
  let d0 := rSub F m0 (rNat F 2)
  let d1 := rSub F m1 (rNat F 2)
  let d2 := rSub F m2 (rNat F 2)
  let P := F.neg (F.add (F.add (F.mul d0 d1) (F.mul d1 d2)) (F.mul d2 d0))
  have ⟨hd_sum, hQ0, hPsq⟩ := heron_pair_to_PQ F hmsum hw_heron hz_heron
  have hm0_d : m0 = F.add (rNat F 2) d0 := sPoly_eq F [m0] (.var 0) (.add (.nat 2) (.sub (.var 0) (.nat 2))) rfl
  have hm1_d : m1 = F.add (rNat F 2) d1 := sPoly_eq F [m1] (.var 0) (.add (.nat 2) (.sub (.var 0) (.nat 2))) rfl
  have hm2_d : m2 = F.add (rNat F 2) d2 := sPoly_eq F [m2] (.var 0) (.add (.nat 2) (.sub (.var 0) (.nat 2))) rfl
  have to_m : ∀ {m d : R}, m = F.add (rNat F 2) d →
      (d = F.zero → m = rNat F 2) ∧
      (d = F.neg (deltaR F) → m = rSub F (rNat F 2) (deltaR F)) ∧
      (d = deltaR F → m = F.add (rNat F 2) (deltaR F)) :=
    fun hm => ⟨fun h0 => by rw [hm, h0, rAdd_zero],
               fun hn => by rw [hm, hn]; rfl,
               fun hp => by rw [hm, hp]⟩
  match rMul_eq_zero F hQ0 with
  | Or.inl hd0 =>
    match zero_sum_P_eq_delta F hd0 hd_sum hPsq with
    | Or.inl ⟨h1, h2⟩ => exact Or.inl ⟨(to_m hm0_d).1 hd0, (to_m hm1_d).2.1 h1, (to_m hm2_d).2.2 h2⟩
    | Or.inr ⟨h1, h2⟩ => exact Or.inr (Or.inl ⟨(to_m hm0_d).1 hd0, (to_m hm1_d).2.2 h1, (to_m hm2_d).2.1 h2⟩)
  | Or.inr hd12 =>
    match rMul_eq_zero F hd12 with
    | Or.inl hd1 =>
      have hsum120 : F.add (F.add d1 d2) d0 = F.zero := by rw [F.add_comm _ d0, ← F.add_assoc]; exact hd_sum
      have hP120 : F.neg (F.add (F.add (F.mul d1 d2) (F.mul d2 d0)) (F.mul d0 d1)) = P := by
        unfold P; rw [F.add_comm _ (F.mul d0 d1), ← F.add_assoc]
      match zero_sum_P_eq_delta F hd1 hsum120 (hP120.symm ▸ hPsq) with
      | Or.inl ⟨h2, h0⟩ => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(to_m hm1_d).1 hd1, (to_m hm0_d).2.2 h0, (to_m hm2_d).2.1 h2⟩)))
      | Or.inr ⟨h2, h0⟩ => exact Or.inr (Or.inr (Or.inl ⟨(to_m hm1_d).1 hd1, (to_m hm0_d).2.1 h0, (to_m hm2_d).2.2 h2⟩))
    | Or.inr hd2 =>
      have hsum120 : F.add (F.add d1 d2) d0 = F.zero := by rw [F.add_comm _ d0, ← F.add_assoc]; exact hd_sum
      have hsum201 : F.add (F.add d2 d0) d1 = F.zero := by rw [F.add_comm _ d1, ← F.add_assoc]; exact hsum120
      have hP201 : F.neg (F.add (F.add (F.mul d2 d0) (F.mul d0 d1)) (F.mul d1 d2)) = P := by
        unfold P; rw [F.add_comm (F.add (F.mul d0 d1) (F.mul d1 d2)) (F.mul d2 d0), ← F.add_assoc]
      match zero_sum_P_eq_delta F hd2 hsum201 (hP201.symm ▸ hPsq) with
      | Or.inl ⟨h0, h1⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(to_m hm2_d).1 hd2, (to_m hm0_d).2.1 h0, (to_m hm1_d).2.2 h1⟩))))
      | Or.inr ⟨h0, h1⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(to_m hm2_d).1 hd2, (to_m hm0_d).2.2 h0, (to_m hm1_d).2.1 h1⟩))))

theorem branch_b_rho1_squares {R : Type} (F : OrderedF6Field R)
    {mb mc : R}
    (hmb : mb = rSub F (rNat F 2) (deltaR F))
    (hmc : mc = F.add (rNat F 2) (deltaR F)) :
    F.mul (F.mul (rho1R F) (rho1R F)) (F.mul (rNat F 2) mc) = F.mul (rNat F 2) mb ∧
    F.mul (F.mul (F.add F.one (rho1R F)) (F.add F.one (rho1R F))) (F.mul (rNat F 2) mc) = F.mul mb mc := by
  have h2mc : F.mul (rNat F 2) mc = F.add (rNat F 4) (evalMu F delta2Mr) := by
    rw [hmc, F.left_distrib, ← rNat_mul, two_mul_deltaR]
  have h2mb : F.mul (rNat F 2) mb = rSub F (rNat F 4) (evalMu F delta2Mr) := by
    rw [hmb]; unfold rSub; rw [F.left_distrib, ← rNat_mul, rMul_neg, two_mul_deltaR]
  refine ⟨?_, ?_⟩
  · apply rMul_left_cancel F (rNat_succ_ne_zero F 15)
    have h16 : F.mul (rNat F 16) (F.mul (F.mul (rho1R F) (rho1R F)) (F.mul (rNat F 2) mc)) =
               F.mul (F.mul (F.mul (rNat F 4) (rho1R F)) (F.mul (rNat F 4) (rho1R F))) (F.mul (rNat F 2) mc) :=
      sPoly_eq F [rho1R F, mc] (.mul (.nat 16) (.mul (.mul (.var 0) (.var 0)) (.mul (.nat 2) (.var 1))))
        (.mul (.mul (.mul (.nat 4) (.var 0)) (.mul (.nat 4) (.var 0))) (.mul (.nat 2) (.var 1))) rfl
    rw [h16, four_mul_rho1R, h2mc, h2mb]
    exact sPoly_eq F [] (.mul (.mul (.muCst rho1_4Mr) (.muCst rho1_4Mr)) (.add (.nat 4) (.muCst delta2Mr)))
      (.mul (.nat 16) (.sub (.nat 4) (.muCst delta2Mr))) rfl
  · apply rMul_left_cancel F (rNat_succ_ne_zero F 31)
    have h32L : F.mul (rNat F 32) (F.mul (F.mul (F.add F.one (rho1R F)) (F.add F.one (rho1R F))) (F.mul (rNat F 2) mc)) =
                F.mul (F.mul (F.add (rNat F 4) (F.mul (rNat F 4) (rho1R F)))
                             (F.add (rNat F 4) (F.mul (rNat F 4) (rho1R F))))
                      (F.mul (rNat F 2) (F.mul (rNat F 2) mc)) :=
      sPoly_eq F [rho1R F, mc]
        (.mul (.nat 32) (.mul (.mul (.add (.nat 1) (.var 0)) (.add (.nat 1) (.var 0))) (.mul (.nat 2) (.var 1))))
        (.mul (.mul (.add (.nat 4) (.mul (.nat 4) (.var 0))) (.add (.nat 4) (.mul (.nat 4) (.var 0))))
              (.mul (.nat 2) (.mul (.nat 2) (.var 1)))) rfl
    have h32R : F.mul (rNat F 32) (F.mul mb mc) =
                F.mul (rNat F 8) (F.mul (F.mul (rNat F 2) mb) (F.mul (rNat F 2) mc)) :=
      sPoly_eq F [mb, mc] (.mul (.nat 32) (.mul (.var 0) (.var 1)))
        (.mul (.nat 8) (.mul (.mul (.nat 2) (.var 0)) (.mul (.nat 2) (.var 1)))) rfl
    rw [h32L, h32R, four_mul_rho1R, h2mc, h2mb]
    exact sPoly_eq F []
      (.mul (.mul (.add (.nat 4) (.muCst rho1_4Mr)) (.add (.nat 4) (.muCst rho1_4Mr)))
            (.mul (.nat 2) (.add (.nat 4) (.muCst delta2Mr))))
      (.mul (.nat 8) (.mul (.sub (.nat 4) (.muCst delta2Mr)) (.add (.nat 4) (.muCst delta2Mr)))) rfl

theorem branch_b_solve_ratios {R : Type} (F : OrderedF6Field R)
    {ma mb mc : R} {Eab Ebc Eac : ComplexOver R}
    (hmc_pos : F.Pos mc)
    (hma : ma = rNat F 2)
    (hmb : mb = rSub F (rNat F 2) (deltaR F))
    (hmc : mc = F.add (rNat F 2) (deltaR F))
    (hNab : cNormSq F Eab = F.mul ma mb)
    (hNbc : cNormSq F Ebc = F.mul mb mc)
    (hNac : cNormSq F Eac = F.mul ma mc)
    (hEsum : cAdd F (cAdd F Eac Eab) Ebc = cZero F)
    (him_ab_ac : (cMul F Eab (cConj F Eac)).im = F.zero) :
    Eab = cScale F (rho1R F) Eac ∧ Ebc = cScale F (rho2R F) Eac := by
  have h2ne := rNat_succ_ne_zero F 1
  have h4ne := rNat_succ_ne_zero F 3
  have hmc_ne := rPos_ne_zero F hmc_pos
  have hNac_pos : F.Pos (cNormSq F Eac) := by rw [hNac, hma]; exact F.pos_mul (rNat_pos F 1) hmc_pos
  have hNac_ne := rPos_ne_zero F hNac_pos
  let r1 := F.mul (F.inv (cNormSq F Eac)) (cMul F Eab (cConj F Eac)).re
  let r2 := F.neg (F.add F.one r1)
  have hEab : Eab = cScale F r1 Eac := by
    apply cScale_cancel F hNac_ne
    have hL : cScale F (cNormSq F Eac) Eab = cScale F (cMul F Eab (cConj F Eac)).re Eac := by
      have hEac_norm : cReal F (cNormSq F Eac) = cMul F (cConj F Eac) Eac := (cNormSq_eq_elem F Eac).symm
      rw [cScale_eq_mul, cMul_comm F (cReal F (cNormSq F Eac)) Eab, hEac_norm, ← cMul_assoc, cScale_eq_mul]
      exact congrArg (fun t => cMul F t Eac) (cExt rfl him_ab_ac)
    have hR : cScale F (cNormSq F Eac) (cScale F r1 Eac) = cScale F (cMul F Eab (cConj F Eac)).re Eac := by
      unfold r1; rw [cScale_scale, ← F.mul_assoc, F.mul_inv hNac_ne, F.one_mul]
    exact hL.trans hR.symm
  have hEbc : Ebc = cScale F r2 Eac := by
    have h1 : Ebc = cNeg F (cAdd F Eac Eab) :=
      cExt (rNeg_unique F (congrArg ComplexOver.re hEsum)) (rNeg_unique F (congrArg ComplexOver.im hEsum))
    rw [h1, hEab]
    exact cExt (sPoly_eq F [r1, Eac.re] (.neg (.add (.var 1) (.mul (.var 0) (.var 1)))) (.mul (.neg (.add (.nat 1) (.var 0))) (.var 1)) rfl)
               (sPoly_eq F [r1, Eac.im] (.neg (.add (.var 1) (.mul (.var 0) (.var 1)))) (.mul (.neg (.add (.nat 1) (.var 0))) (.var 1)) rfl)
  have ⟨hR1, hR2⟩ := branch_b_rho1_squares F hmb hmc
  have hr1_sq : F.mul r1 r1 = F.mul (rho1R F) (rho1R F) := by
    have hL : F.mul (F.mul r1 r1) (F.mul (rNat F 2) mc) = F.mul (rNat F 2) mb := by
      have hn := hNab; rw [hEab, cScale_eq_mul, cNormSq_mul, hNac, hma] at hn
      have hc : cNormSq F (cReal F r1) = F.mul r1 r1 := by unfold cNormSq cReal; dsimp only; rw [rMul_zero, rAdd_zero]
      rw [hc] at hn; exact hn
    exact rMul_right_cancel F (rMul_ne_zero F h2ne hmc_ne) (hL.trans hR1.symm)
  have h1pr1_sq : F.mul (F.add F.one r1) (F.add F.one r1) =
                  F.mul (F.add F.one (rho1R F)) (F.add F.one (rho1R F)) := by
    have hL : F.mul (F.mul (F.add F.one r1) (F.add F.one r1)) (F.mul (rNat F 2) mc) = F.mul mb mc := by
      have hn := hNbc; rw [hEbc, cScale_eq_mul, cNormSq_mul, hNac, hma] at hn
      have hc : cNormSq F (cReal F r2) = F.mul (F.add F.one r1) (F.add F.one r1) := by
        unfold cNormSq cReal r2; dsimp only; rw [rMul_zero, rAdd_zero, rNeg_mul_neg]
      rw [hc] at hn; exact hn
    exact rMul_right_cancel F (rMul_ne_zero F h2ne hmc_ne) (hL.trans hR2.symm)
  have hr1_eq : r1 = rho1R F := by
    apply rMul_left_cancel F h2ne
    have hid : ∀ x : R, F.mul (rNat F 2) x = rSub F (rSub F (F.mul (F.add F.one x) (F.add F.one x)) (F.mul x x)) F.one := fun x =>
      sPoly_eq F [x] (.mul (.nat 2) (.var 0))
        (.sub (.sub (.mul (.add (.nat 1) (.var 0)) (.add (.nat 1) (.var 0))) (.mul (.var 0) (.var 0))) (.nat 1)) rfl
    rw [hid r1, hr1_sq, h1pr1_sq, ← hid (rho1R F)]
  have hr2_eq : r2 = rho2R F := by
    apply rMul_left_cancel F h4ne
    have hL : F.mul (rNat F 4) r2 = F.neg (F.add (rNat F 4) (F.mul (rNat F 4) r1)) :=
      sPoly_eq F [r1] (.mul (.nat 4) (.neg (.add (.nat 1) (.var 0)))) (.neg (.add (.nat 4) (.mul (.nat 4) (.var 0)))) rfl
    rw [hL, hr1_eq, four_mul_rho1R, four_mul_rho2R]
    exact sPoly_eq F [] (.neg (.add (.nat 4) (.muCst rho1_4Mr))) (.muCst rho2_4Mr) rfl
  rw [hr1_eq] at hEab; rw [hr2_eq] at hEbc
  exact ⟨hEab, hEbc⟩

theorem branch_b_solve_eac {R : Type} (F : OrderedF6Field R)
    {ma mb mc : R} {Eab Ebc Eac : ComplexOver R}
    (hma : ma = rNat F 2)
    (hmb : mb = rSub F (rNat F 2) (deltaR F))
    (hmc : mc = F.add (rNat F 2) (deltaR F))
    (hEab : Eab = cScale F (rho1R F) Eac)
    (hEbc : Ebc = cScale F (rho2R F) Eac)
    (hEprod : cMul F (cMul F Eac Eab) Ebc = cReal F (F.mul ma (F.mul mb mc))) :
    Eac = cScale F (magCaR F) (cOne F) ∨
    Eac = cScale F (magCaR F) (omegaC F) ∨
    Eac = cScale F (magCaR F) (omega2C F) := by
  have hrr_ne : F.mul (rho1R F) (rho2R F) ≠ F.zero := by
    intro h0
    have h16 : F.mul (evalMu F rho1_4Mr) (evalMu F rho2_4Mr) = F.zero := by
      rw [← four_mul_rho1R F, ← four_mul_rho2R F]
      have hid : F.mul (F.mul (rNat F 4) (rho1R F)) (F.mul (rNat F 4) (rho2R F)) =
                 F.mul (rNat F 16) (F.mul (rho1R F) (rho2R F)) :=
        sPoly_eq F [rho1R F, rho2R F] (.mul (.mul (.nat 4) (.var 0)) (.mul (.nat 4) (.var 1)))
          (.mul (.nat 16) (.mul (.var 0) (.var 1))) rfl
      rw [hid, h0, rMul_zero]
    rw [← evalMu_mul] at h16
    exact Nat.noConfusion (natEq0_of_eq ((evalMu_eq_zero_iff F _ h16).1))
  have hcube : cMul F (cMul F Eac Eac) Eac =
               cMul F (cMul F (cReal F (magCaR F)) (cReal F (magCaR F))) (cReal F (magCaR F)) := by
    apply cScale_cancel F hrr_ne
    have hL : cScale F (F.mul (rho1R F) (rho2R F)) (cMul F (cMul F Eac Eac) Eac) =
              cReal F (F.mul ma (F.mul mb mc)) := by
      rw [← hEprod, hEab, hEbc]
      exact cExt (sPoly_eq F [rho1R F, rho2R F, Eac.re, Eac.im]
                   (.mul (.mul (.var 0) (.var 1))
                         (.sub (.mul (.sub (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))) (.var 2))
                               (.mul (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2))) (.var 3))))
                   (.sub (.mul (.sub (.mul (.var 2) (.mul (.var 0) (.var 2))) (.mul (.var 3) (.mul (.var 0) (.var 3))))
                               (.mul (.var 1) (.var 2)))
                         (.mul (.add (.mul (.var 2) (.mul (.var 0) (.var 3))) (.mul (.var 3) (.mul (.var 0) (.var 2))))
                               (.mul (.var 1) (.var 3)))) rfl)
                 (sPoly_eq F [rho1R F, rho2R F, Eac.re, Eac.im]
                   (.mul (.mul (.var 0) (.var 1))
                         (.add (.mul (.sub (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))) (.var 3))
                               (.mul (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2))) (.var 2))))
                   (.add (.mul (.sub (.mul (.var 2) (.mul (.var 0) (.var 2))) (.mul (.var 3) (.mul (.var 0) (.var 3))))
                               (.mul (.var 1) (.var 3)))
                         (.mul (.add (.mul (.var 2) (.mul (.var 0) (.var 3))) (.mul (.var 3) (.mul (.var 0) (.var 2))))
                               (.mul (.var 1) (.var 2)))) rfl)
    have hR : cScale F (F.mul (rho1R F) (rho2R F))
                       (cMul F (cMul F (cReal F (magCaR F)) (cReal F (magCaR F))) (cReal F (magCaR F))) =
              cReal F (F.mul ma (F.mul mb mc)) := by
      rw [cReal_mul, cReal_mul, cScale_eq_mul, cReal_mul]
      apply congrArg (cReal F)
      apply rMul_left_cancel F (rNat_succ_ne_zero F 127)
      have h128L : F.mul (rNat F 128) (F.mul (F.mul (rho1R F) (rho2R F)) (F.mul (F.mul (magCaR F) (magCaR F)) (magCaR F))) =
                   F.mul (F.mul (F.mul (rNat F 4) (rho1R F)) (F.mul (rNat F 4) (rho2R F)))
                         (F.mul (F.mul (F.mul (rNat F 2) (magCaR F)) (F.mul (rNat F 2) (magCaR F)))
                                (F.mul (rNat F 2) (magCaR F))) :=
        sPoly_eq F [rho1R F, rho2R F, magCaR F]
          (.mul (.nat 128) (.mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 2) (.var 2)) (.var 2))))
          (.mul (.mul (.mul (.nat 4) (.var 0)) (.mul (.nat 4) (.var 1)))
                (.mul (.mul (.mul (.nat 2) (.var 2)) (.mul (.nat 2) (.var 2))) (.mul (.nat 2) (.var 2)))) rfl
      have h128R : F.mul (rNat F 128) (F.mul ma (F.mul mb mc)) =
                   F.mul (rNat F 32) (F.mul ma (F.mul (F.mul (rNat F 2) mb) (F.mul (rNat F 2) mc))) :=
        sPoly_eq F [ma, mb, mc] (.mul (.nat 128) (.mul (.var 0) (.mul (.var 1) (.var 2))))
          (.mul (.nat 32) (.mul (.var 0) (.mul (.mul (.nat 2) (.var 1)) (.mul (.nat 2) (.var 2))))) rfl
      have h2mc : F.mul (rNat F 2) mc = F.add (rNat F 4) (evalMu F delta2Mr) := by
        rw [hmc, F.left_distrib, ← rNat_mul, two_mul_deltaR]
      have h2mb : F.mul (rNat F 2) mb = rSub F (rNat F 4) (evalMu F delta2Mr) := by
        rw [hmb]; unfold rSub; rw [F.left_distrib, ← rNat_mul, rMul_neg, two_mul_deltaR]
      rw [h128L, h128R, four_mul_rho1R, four_mul_rho2R, two_mul_magCaR, hma, h2mb, h2mc]
      exact sPoly_eq F []
        (.mul (.mul (.muCst rho1_4Mr) (.muCst rho2_4Mr))
              (.mul (.mul (.muCst magCa2Mr) (.muCst magCa2Mr)) (.muCst magCa2Mr)))
        (.mul (.nat 32) (.mul (.nat 2) (.mul (.sub (.nat 4) (.muCst delta2Mr)) (.add (.nat 4) (.muCst delta2Mr))))) rfl
    exact hL.trans hR.symm
  rw [cScale_eq_mul, cScale_eq_mul, cScale_eq_mul, cMul_one]
  exact cube_eq_split F hcube

theorem branch_b_refute_ghost_signs {R : Type} (F : OrderedF6Field R)
    {ta tb tc : R}
    (hta_sq4 : F.mul ta ta = F.mul (rNat F 2) (rNat F 2))
    (htb_sq_m : F.mul tb tb = F.mul (tbMagR F) (tbMagR F))
    (htc_sq_m : F.mul tc tc = F.mul (tbMagR F) (tbMagR F))
    (hrel8 : F.add (F.add (F.mul (F.mul (evalMu F ⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (evalMu F rho1_4Mr)) (F.mul ta tb))
                          (F.mul (F.mul (F.mul (rNat F 2) (rNat F 2)) (evalMu F rho2_4Mr)) (F.mul tb tc)))
                   (F.mul (F.mul (rNat F 4) (evalMu F ⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩)) (F.mul tc ta)) = F.zero) :
    (ta = F.neg (rNat F 2) ∧ tb = tbMagR F ∧ tc = tbMagR F) ∨
    (ta = rNat F 2 ∧ tb = F.neg (tbMagR F) ∧ tc = F.neg (tbMagR F)) := by
  match rSq_eq_sq F hta_sq4, rSq_eq_sq F htb_sq_m, rSq_eq_sq F htc_sq_m with
  | Or.inr hta, Or.inl htb, Or.inl htc => exact Or.inl ⟨hta, htb, htc⟩
  | Or.inl hta, Or.inr htb, Or.inr htc => exact Or.inr ⟨hta, htb, htc⟩
  | Or.inr hta, Or.inl htb, Or.inr htc =>
    rw [hta, htb, htc] at hrel8
    have hbad : evalMu F ⟨⟨512, 0⟩, ⟨0, 0⟩, ⟨0, 128⟩, ⟨0, 0⟩⟩ = F.zero :=
      (sPoly_eq F [] (.muCst ⟨⟨512, 0⟩, ⟨0, 0⟩, ⟨0, 128⟩, ⟨0, 0⟩⟩)
        (.add (.add (.mul (.mul (.muCst ⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (.muCst rho1_4Mr)) (.mul (.neg (.nat 2)) (.muCst tbMagMr)))
                    (.mul (.mul (.mul (.nat 2) (.nat 2)) (.muCst rho2_4Mr)) (.mul (.muCst tbMagMr) (.neg (.muCst tbMagMr)))))
              (.mul (.mul (.nat 4) (.muCst ⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩)) (.mul (.neg (.muCst tbMagMr)) (.neg (.nat 2))))) rfl).trans hrel8
    exact False.elim (Nat.noConfusion ((evalMu_eq_zero_iff F _ hbad).1))
  | Or.inr hta, Or.inr htb, Or.inl htc =>
    rw [hta, htb, htc] at hrel8
    have hbad : evalMu F ⟨⟨128, 0⟩, ⟨256, 0⟩, ⟨0, 64⟩, ⟨0, 64⟩⟩ = F.zero :=
      (sPoly_eq F [] (.muCst ⟨⟨128, 0⟩, ⟨256, 0⟩, ⟨0, 64⟩, ⟨0, 64⟩⟩)
        (.add (.add (.mul (.mul (.muCst ⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (.muCst rho1_4Mr)) (.mul (.neg (.nat 2)) (.neg (.muCst tbMagMr))))
                    (.mul (.mul (.mul (.nat 2) (.nat 2)) (.muCst rho2_4Mr)) (.mul (.neg (.muCst tbMagMr)) (.muCst tbMagMr))))
              (.mul (.mul (.nat 4) (.muCst ⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩)) (.mul (.muCst tbMagMr) (.neg (.nat 2))))) rfl).trans hrel8
    exact False.elim (Nat.noConfusion ((evalMu_eq_zero_iff F _ hbad).1))
  | Or.inr hta, Or.inr htb, Or.inr htc =>
    rw [hta, htb, htc] at hrel8
    have hbad : evalMu F ⟨⟨0, 640⟩, ⟨0, 256⟩, ⟨192, 0⟩, ⟨64, 0⟩⟩ = F.zero :=
      (sPoly_eq F [] (.muCst ⟨⟨0, 640⟩, ⟨0, 256⟩, ⟨192, 0⟩, ⟨64, 0⟩⟩)
        (.add (.add (.mul (.mul (.muCst ⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (.muCst rho1_4Mr)) (.mul (.neg (.nat 2)) (.neg (.muCst tbMagMr))))
                    (.mul (.mul (.mul (.nat 2) (.nat 2)) (.muCst rho2_4Mr)) (.mul (.neg (.muCst tbMagMr)) (.neg (.muCst tbMagMr)))))
              (.mul (.mul (.nat 4) (.muCst ⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩)) (.mul (.neg (.muCst tbMagMr)) (.neg (.nat 2))))) rfl).trans hrel8
    exact False.elim (Nat.noConfusion ((evalMu_eq_zero_iff F _ hbad).1))
  | Or.inl hta, Or.inl htb, Or.inl htc =>
    rw [hta, htb, htc] at hrel8
    have hbad : evalMu F ⟨⟨0, 640⟩, ⟨0, 256⟩, ⟨192, 0⟩, ⟨64, 0⟩⟩ = F.zero :=
      (sPoly_eq F [] (.muCst ⟨⟨0, 640⟩, ⟨0, 256⟩, ⟨192, 0⟩, ⟨64, 0⟩⟩)
        (.add (.add (.mul (.mul (.muCst ⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (.muCst rho1_4Mr)) (.mul (.nat 2) (.muCst tbMagMr)))
                    (.mul (.mul (.mul (.nat 2) (.nat 2)) (.muCst rho2_4Mr)) (.mul (.muCst tbMagMr) (.muCst tbMagMr))))
              (.mul (.mul (.nat 4) (.muCst ⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩)) (.mul (.muCst tbMagMr) (.nat 2)))) rfl).trans hrel8
    exact False.elim (Nat.noConfusion ((evalMu_eq_zero_iff F _ hbad).1))
  | Or.inl hta, Or.inl htb, Or.inr htc =>
    rw [hta, htb, htc] at hrel8
    have hbad : evalMu F ⟨⟨128, 0⟩, ⟨256, 0⟩, ⟨0, 64⟩, ⟨0, 64⟩⟩ = F.zero :=
      (sPoly_eq F [] (.muCst ⟨⟨128, 0⟩, ⟨256, 0⟩, ⟨0, 64⟩, ⟨0, 64⟩⟩)
        (.add (.add (.mul (.mul (.muCst ⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (.muCst rho1_4Mr)) (.mul (.nat 2) (.muCst tbMagMr)))
                    (.mul (.mul (.mul (.nat 2) (.nat 2)) (.muCst rho2_4Mr)) (.mul (.muCst tbMagMr) (.neg (.muCst tbMagMr)))))
              (.mul (.mul (.nat 4) (.muCst ⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩)) (.mul (.neg (.muCst tbMagMr)) (.nat 2)))) rfl).trans hrel8
    exact False.elim (Nat.noConfusion ((evalMu_eq_zero_iff F _ hbad).1))
  | Or.inl hta, Or.inr htb, Or.inl htc =>
    rw [hta, htb, htc] at hrel8
    have hbad : evalMu F ⟨⟨512, 0⟩, ⟨0, 0⟩, ⟨0, 128⟩, ⟨0, 0⟩⟩ = F.zero :=
      (sPoly_eq F [] (.muCst ⟨⟨512, 0⟩, ⟨0, 0⟩, ⟨0, 128⟩, ⟨0, 0⟩⟩)
        (.add (.add (.mul (.mul (.muCst ⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (.muCst rho1_4Mr)) (.mul (.nat 2) (.neg (.muCst tbMagMr))))
                    (.mul (.mul (.mul (.nat 2) (.nat 2)) (.muCst rho2_4Mr)) (.mul (.neg (.muCst tbMagMr)) (.muCst tbMagMr))))
              (.mul (.mul (.nat 4) (.muCst ⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩)) (.mul (.muCst tbMagMr) (.nat 2)))) rfl).trans hrel8
    exact False.elim (Nat.noConfusion ((evalMu_eq_zero_iff F _ hbad).1))

theorem branch_b_solve_signs {R : Type} (F : OrderedF6Field R)
    {ma mb mc ta tb tc : R} {Eab Ebc Eac : ComplexOver R}
    (hmc_pos : F.Pos mc)
    (hma : ma = rNat F 2)
    (hmb : mb = rSub F (rNat F 2) (deltaR F))
    (hmc : mc = F.add (rNat F 2) (deltaR F))
    (hta2 : F.mul ta ta = F.mul ma (rSub F (rNat F 4) ma))
    (htb2 : F.mul tb tb = F.mul mb (rSub F (rNat F 4) mb))
    (htc2 : F.mul tc tc = F.mul mc (rSub F (rNat F 4) mc))
    (hNac : cNormSq F Eac = F.mul ma mc)
    (hEab : Eab = cScale F (rho1R F) Eac)
    (hEbc : Ebc = cScale F (rho2R F) Eac)
    (hlin : cAdd F (cAdd F (cScale F (F.mul mc (F.mul ta tb)) Eab)
                           (cScale F (F.mul ma (F.mul tb tc)) Ebc))
                   (cScale F (F.mul mb (F.mul tc ta)) Eac) = cZero F) :
    (ta = F.neg (rNat F 2) ∧ tb = tbMagR F ∧ tc = tbMagR F) ∨
    (ta = rNat F 2 ∧ tb = F.neg (tbMagR F) ∧ tc = F.neg (tbMagR F)) := by
  have h4ne := rNat_succ_ne_zero F 3
  have hNac_pos : F.Pos (cNormSq F Eac) := by rw [hNac, hma]; exact F.pos_mul (rNat_pos F 1) hmc_pos
  have hEac_ne : Eac ≠ cZero F := fun h0 => rPos_ne_zero F hNac_pos (by rw [h0]; exact cNormSq_zero F)
  have hta_sq4 : F.mul ta ta = F.mul (rNat F 2) (rNat F 2) := by
    rw [hta2, hma]; exact sPoly_eq F [] (.mul (.nat 2) (.sub (.nat 4) (.nat 2))) (.mul (.nat 2) (.nat 2)) rfl
  have htb_sq_m : F.mul tb tb = F.mul (tbMagR F) (tbMagR F) := by
    rw [htb2]; apply rMul_left_cancel F h4ne
    have h1 : F.mul (rNat F 4) (F.mul mb (rSub F (rNat F 4) mb)) =
              F.mul (F.mul (rNat F 2) mb) (rSub F (rNat F 8) (F.mul (rNat F 2) mb)) :=
      sPoly_eq F [mb] (.mul (.nat 4) (.mul (.var 0) (.sub (.nat 4) (.var 0))))
        (.mul (.mul (.nat 2) (.var 0)) (.sub (.nat 8) (.mul (.nat 2) (.var 0)))) rfl
    have h2mb : F.mul (rNat F 2) mb = rSub F (rNat F 4) (evalMu F delta2Mr) := by
      rw [hmb]; unfold rSub; rw [F.left_distrib, ← rNat_mul, rMul_neg, two_mul_deltaR]
    rw [h1, h2mb]
    exact sPoly_eq F []
      (.mul (.sub (.nat 4) (.muCst delta2Mr)) (.sub (.nat 8) (.sub (.nat 4) (.muCst delta2Mr))))
      (.mul (.nat 4) (.mul (.muCst tbMagMr) (.muCst tbMagMr))) rfl
  have htc_sq_m : F.mul tc tc = F.mul (tbMagR F) (tbMagR F) := by
    rw [htc2]; apply rMul_left_cancel F h4ne
    have h1 : F.mul (rNat F 4) (F.mul mc (rSub F (rNat F 4) mc)) =
              F.mul (F.mul (rNat F 2) mc) (rSub F (rNat F 8) (F.mul (rNat F 2) mc)) :=
      sPoly_eq F [mc] (.mul (.nat 4) (.mul (.var 0) (.sub (.nat 4) (.var 0))))
        (.mul (.mul (.nat 2) (.var 0)) (.sub (.nat 8) (.mul (.nat 2) (.var 0)))) rfl
    have h2mc : F.mul (rNat F 2) mc = F.add (rNat F 4) (evalMu F delta2Mr) := by
      rw [hmc, F.left_distrib, ← rNat_mul, two_mul_deltaR]
    rw [h1, h2mc]
    exact sPoly_eq F []
      (.mul (.add (.nat 4) (.muCst delta2Mr)) (.sub (.nat 8) (.add (.nat 4) (.muCst delta2Mr))))
      (.mul (.nat 4) (.mul (.muCst tbMagMr) (.muCst tbMagMr))) rfl
  have hrel0 : F.add (F.add (F.mul (F.mul mc (F.mul ta tb)) (rho1R F))
                            (F.mul (F.mul ma (F.mul tb tc)) (rho2R F)))
                     (F.mul mb (F.mul tc ta)) = F.zero := by
    rw [hEab, hEbc, cScale_scale, cScale_scale,
        cScale_eq_mul, cScale_eq_mul, cScale_eq_mul, ← cRight_distrib, ← cRight_distrib] at hlin
    have hcr : ∀ a b : R, cAdd F (cReal F a) (cReal F b) = cReal F (F.add a b) := fun a b =>
      cExt rfl (F.zero_add F.zero)
    rw [hcr, hcr] at hlin
    match cMul_eq_zero F hlin with
    | Or.inl hc => exact congrArg ComplexOver.re hc
    | Or.inr he => exact False.elim (hEac_ne he)
  have hrel8 : F.add (F.add (F.mul (F.mul (F.mul (rNat F 2) mc) (F.mul (rNat F 4) (rho1R F))) (F.mul ta tb))
                            (F.mul (F.mul (F.mul (rNat F 2) ma) (F.mul (rNat F 4) (rho2R F))) (F.mul tb tc)))
                     (F.mul (F.mul (rNat F 4) (F.mul (rNat F 2) mb)) (F.mul tc ta)) = F.zero := by
    have hid : F.add (F.add (F.mul (F.mul (F.mul (rNat F 2) mc) (F.mul (rNat F 4) (rho1R F))) (F.mul ta tb))
                            (F.mul (F.mul (F.mul (rNat F 2) ma) (F.mul (rNat F 4) (rho2R F))) (F.mul tb tc)))
                     (F.mul (F.mul (rNat F 4) (F.mul (rNat F 2) mb)) (F.mul tc ta)) =
               F.mul (rNat F 8) (F.add (F.add (F.mul (F.mul mc (F.mul ta tb)) (rho1R F))
                                              (F.mul (F.mul ma (F.mul tb tc)) (rho2R F)))
                                       (F.mul mb (F.mul tc ta))) :=
      sPoly_eq F [mc, rho1R F, ma, rho2R F, mb, ta, tb, tc]
        (.add (.add (.mul (.mul (.mul (.nat 2) (.var 0)) (.mul (.nat 4) (.var 1))) (.mul (.var 5) (.var 6)))
                    (.mul (.mul (.mul (.nat 2) (.var 2)) (.mul (.nat 4) (.var 3))) (.mul (.var 6) (.var 7))))
              (.mul (.mul (.nat 4) (.mul (.nat 2) (.var 4))) (.mul (.var 7) (.var 5))))
        (.mul (.nat 8) (.add (.add (.mul (.mul (.var 0) (.mul (.var 5) (.var 6))) (.var 1))
                                   (.mul (.mul (.var 2) (.mul (.var 6) (.var 7))) (.var 3)))
                             (.mul (.var 4) (.mul (.var 7) (.var 5))))) rfl
    rw [hrel0, rMul_zero] at hid; exact hid
  have h2mc : F.mul (rNat F 2) mc = evalMu F ⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ := by
    rw [hmc, F.left_distrib, ← rNat_mul, two_mul_deltaR]
    exact sPoly_eq F [] (.add (.nat 4) (.muCst delta2Mr)) (.muCst ⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) rfl
  have h2mb : F.mul (rNat F 2) mb = evalMu F ⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩ := by
    rw [hmb]; unfold rSub; rw [F.left_distrib, ← rNat_mul, rMul_neg, two_mul_deltaR]
    exact sPoly_eq F [] (.sub (.nat 4) (.muCst delta2Mr)) (.muCst ⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) rfl
  rw [h2mc, h2mb, hma, four_mul_rho1R, four_mul_rho2R] at hrel8
  exact branch_b_refute_ghost_signs F hta_sq4 htb_sq_m htc_sq_m hrel8

theorem branch_b_abstract_solve {R : Type} (F : OrderedF6Field R)
    {ma mb mc ta tb tc : R} {Eab Ebc Eac : ComplexOver R}
    (hmc_pos : F.Pos mc)
    (hma : ma = rNat F 2)
    (hmb : mb = rSub F (rNat F 2) (deltaR F))
    (hmc : mc = F.add (rNat F 2) (deltaR F))
    (hta2 : F.mul ta ta = F.mul ma (rSub F (rNat F 4) ma))
    (htb2 : F.mul tb tb = F.mul mb (rSub F (rNat F 4) mb))
    (htc2 : F.mul tc tc = F.mul mc (rSub F (rNat F 4) mc))
    (hNab : cNormSq F Eab = F.mul ma mb)
    (hNbc : cNormSq F Ebc = F.mul mb mc)
    (hNac : cNormSq F Eac = F.mul ma mc)
    (hEsum : cAdd F (cAdd F Eac Eab) Ebc = cZero F)
    (hEprod : cMul F (cMul F Eac Eab) Ebc = cReal F (F.mul ma (F.mul mb mc)))
    (him_ab_ac : (cMul F Eab (cConj F Eac)).im = F.zero)
    (hlin : cAdd F (cAdd F (cScale F (F.mul mc (F.mul ta tb)) Eab)
                           (cScale F (F.mul ma (F.mul tb tc)) Ebc))
                   (cScale F (F.mul mb (F.mul tc ta)) Eac) = cZero F) :
    Eab = cScale F (rho1R F) Eac ∧
    Ebc = cScale F (rho2R F) Eac ∧
    (Eac = cScale F (magCaR F) (cOne F) ∨
     Eac = cScale F (magCaR F) (omegaC F) ∨
     Eac = cScale F (magCaR F) (omega2C F)) ∧
    ((ta = F.neg (rNat F 2) ∧ tb = tbMagR F ∧ tc = tbMagR F) ∨
     (ta = rNat F 2 ∧ tb = F.neg (tbMagR F) ∧ tc = F.neg (tbMagR F))) := by
  have ⟨hEab, hEbc⟩ := branch_b_solve_ratios F hmc_pos hma hmb hmc hNab hNbc hNac hEsum him_ab_ac
  exact ⟨hEab, hEbc,
         branch_b_solve_eac F hma hmb hmc hEab hEbc hEprod,
         branch_b_solve_signs F hmc_pos hma hmb hmc hta2 htb2 htc2 hNac hEab hEbc hlin⟩

/-! ### Exact `MuRing` / `MuCplx` Evaluation Bridges & Modular Branch A / Branch B Completeness -/

theorem eval_branchB_M_T {R : Type} (F : OrderedF6Field R) :
    evalMu F (muNat 4) = F.mul (rNat F 2) (rNat F 2) ∧
    evalMu F ⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩ = F.mul (rNat F 2) (rSub F (rNat F 2) (deltaR F)) ∧
    evalMu F ⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ = F.mul (rNat F 2) (F.add (rNat F 2) (deltaR F)) ∧
    evalMu F (muNegP (muNat 4)) = F.mul (rNat F 2) (F.neg (rNat F 2)) ∧
    evalMu F (muScaleP 2 tbMagMr) = F.mul (rNat F 2) (tbMagR F) ∧
    evalMu F (muNegP (muScaleP 2 tbMagMr)) = F.mul (rNat F 2) (F.neg (tbMagR F)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [evalMu_nat, ← rNat_mul]
  · unfold rSub; rw [F.left_distrib, ← rNat_mul, rMul_neg, two_mul_deltaR]
    exact sPoly_eq F [] (.muCst ⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (.sub (.nat 4) (.muCst delta2Mr)) rfl
  · rw [F.left_distrib, ← rNat_mul, two_mul_deltaR]
    exact sPoly_eq F [] (.muCst ⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (.add (.nat 4) (.muCst delta2Mr)) rfl
  · rw [evalMu_neg, evalMu_nat]
    exact sPoly_eq F [] (.neg (.nat 4)) (.mul (.nat 2) (.neg (.nat 2))) rfl
  · exact evalMu_scale F 2 tbMagMr
  · rw [evalMu_neg, evalMu_scale, ← rMul_neg]; rfl

theorem eval_branchA_edges4 {R : Type} (F : OrderedF6Field R) :
    evalMc F (mcNat 8) = cScale F (rNat F 4) (cReal F (rNat F 2)) ∧
    evalMc F (mcScaleP 2 omega4Mc) = cScale F (rNat F 4) (cMul F (cReal F (rNat F 2)) (omegaC F)) ∧
    evalMc F (mcScaleP 2 (mcConjP omega4Mc)) = cScale F (rNat F 4) (cMul F (cReal F (rNat F 2)) (omega2C F)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [evalMc_nat, cScale_eq_mul, cReal_mul, ← rNat_mul]
  · rw [evalMc_scale, ← four_scale_omegaC, cScale_eq_mul, cScale_eq_mul, cScale_eq_mul,
        ← cMul_assoc, ← cMul_assoc, cReal_mul, cReal_mul, F.mul_comm (rNat F 2) (rNat F 4)]
  · rw [evalMc_scale, ← four_scale_omega2C, cScale_eq_mul, cScale_eq_mul, cScale_eq_mul,
        ← cMul_assoc, ← cMul_assoc, cReal_mul, cReal_mul, F.mul_comm (rNat F 2) (rNat F 4)]

theorem eval_branchB_edges4_kz0 {R : Type} (F : OrderedF6Field R)
    {Eac Eab Ebc : ComplexOver R}
    (hEac : Eac = cScale F (magCaR F) (cOne F))
    (hEab : Eab = cScale F (rho1R F) Eac)
    (hEbc : Ebc = cScale F (rho2R F) Eac) :
    evalMc F ⟨⟨⟨0, 4⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩ = cScale F (rNat F 4) Eac ∧
    evalMc F ⟨⟨⟨0, 4⟩, ⟨0, 4⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩ = cScale F (rNat F 4) Eab ∧
    evalMc F ⟨⟨⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩ = cScale F (rNat F 4) Ebc := by
  have h2ne := rNat_succ_ne_zero F 1
  have h4ne := rNat_succ_ne_zero F 3
  have heac : evalMc F ⟨⟨⟨0, 4⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩ = cScale F (rNat F 4) Eac := by
    apply cScale_cancel F h2ne
    have hR : cScale F (rNat F 2) (cScale F (rNat F 4) Eac) =
              cScale F (evalMu F magCa2Mr) (cScale F (rNat F 4) (cOne F)) := by
      rw [hEac, cScale_scale, cScale_scale, cScale_scale,
          F.mul_assoc, F.mul_comm (rNat F 4) (magCaR F), ← F.mul_assoc, two_mul_magCaR]
    have hz4 : cScale F (rNat F 4) (cOne F) =
               evalMc F (mcNat 4) :=
      by rw [cScale_eq_mul, cMul_one, evalMc_nat]
    rw [hR, hz4, ← evalMc_mulR, ← evalMc_scale]
    exact evalMc_eq F (mcEqN_sound rfl)
  have heab : evalMc F ⟨⟨⟨0, 4⟩, ⟨0, 4⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩ = cScale F (rNat F 4) Eab := by
    apply cScale_cancel F h4ne
    have hR : cScale F (rNat F 4) (cScale F (rNat F 4) Eab) =
              cScale F (evalMu F rho1_4Mr) (evalMc F ⟨⟨⟨0, 4⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) := by
      rw [heac, hEab, cScale_scale, cScale_scale, cScale_scale,
          F.mul_assoc, F.mul_comm (rNat F 4) (rho1R F), ← F.mul_assoc, four_mul_rho1R]
    rw [hR, ← evalMc_mulR, ← evalMc_scale]
    exact evalMc_eq F (mcEqN_sound rfl)
  have hebc : evalMc F ⟨⟨⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩ = cScale F (rNat F 4) Ebc := by
    apply cScale_cancel F h4ne
    have hR : cScale F (rNat F 4) (cScale F (rNat F 4) Ebc) =
              cScale F (evalMu F rho2_4Mr) (evalMc F ⟨⟨⟨0, 4⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) := by
      rw [heac, hEbc, cScale_scale, cScale_scale, cScale_scale,
          F.mul_assoc, F.mul_comm (rNat F 4) (rho2R F), ← F.mul_assoc, four_mul_rho2R]
    rw [hR, ← evalMc_mulR, ← evalMc_scale]
    exact evalMc_eq F (mcEqN_sound rfl)
  exact ⟨heac, heab, hebc⟩

theorem eval_branchB_edges4_kz1 {R : Type} (F : OrderedF6Field R)
    {Eac Eab Ebc : ComplexOver R}
    (hEac : Eac = cScale F (magCaR F) (omegaC F))
    (hEab : Eab = cScale F (rho1R F) Eac)
    (hEbc : Ebc = cScale F (rho2R F) Eac) :
    evalMc F ⟨⟨⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩⟩ = cScale F (rNat F 4) Eac ∧
    evalMc F ⟨⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩⟩ = cScale F (rNat F 4) Eab ∧
    evalMc F ⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 12⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩ = cScale F (rNat F 4) Ebc := by
  have h2ne := rNat_succ_ne_zero F 1
  have h4ne := rNat_succ_ne_zero F 3
  have heac : evalMc F ⟨⟨⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩⟩ = cScale F (rNat F 4) Eac := by
    apply cScale_cancel F h2ne
    have hR : cScale F (rNat F 2) (cScale F (rNat F 4) Eac) =
              cScale F (evalMu F magCa2Mr) (cScale F (rNat F 4) (omegaC F)) := by
      rw [hEac, cScale_scale, cScale_scale, cScale_scale,
          F.mul_assoc, F.mul_comm (rNat F 4) (magCaR F), ← F.mul_assoc, two_mul_magCaR]
    have hz4 : cScale F (rNat F 4) (omegaC F) =
               evalMc F omega4Mc :=
      four_scale_omegaC F
    rw [hR, hz4, ← evalMc_mulR, ← evalMc_scale]
    exact evalMc_eq F (mcEqN_sound rfl)
  have heab : evalMc F ⟨⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩⟩ = cScale F (rNat F 4) Eab := by
    apply cScale_cancel F h4ne
    have hR : cScale F (rNat F 4) (cScale F (rNat F 4) Eab) =
              cScale F (evalMu F rho1_4Mr) (evalMc F ⟨⟨⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩⟩) := by
      rw [heac, hEab, cScale_scale, cScale_scale, cScale_scale,
          F.mul_assoc, F.mul_comm (rNat F 4) (rho1R F), ← F.mul_assoc, four_mul_rho1R]
    rw [hR, ← evalMc_mulR, ← evalMc_scale]
    exact evalMc_eq F (mcEqN_sound rfl)
  have hebc : evalMc F ⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 12⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩ = cScale F (rNat F 4) Ebc := by
    apply cScale_cancel F h4ne
    have hR : cScale F (rNat F 4) (cScale F (rNat F 4) Ebc) =
              cScale F (evalMu F rho2_4Mr) (evalMc F ⟨⟨⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩⟩) := by
      rw [heac, hEbc, cScale_scale, cScale_scale, cScale_scale,
          F.mul_assoc, F.mul_comm (rNat F 4) (rho2R F), ← F.mul_assoc, four_mul_rho2R]
    rw [hR, ← evalMc_mulR, ← evalMc_scale]
    exact evalMc_eq F (mcEqN_sound rfl)
  exact ⟨heac, heab, hebc⟩

theorem eval_branchB_edges4_kz2 {R : Type} (F : OrderedF6Field R)
    {Eac Eab Ebc : ComplexOver R}
    (hEac : Eac = cScale F (magCaR F) (omega2C F))
    (hEab : Eab = cScale F (rho1R F) Eac)
    (hEbc : Ebc = cScale F (rho2R F) Eac) :
    evalMc F ⟨⟨⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩⟩ = cScale F (rNat F 4) Eac ∧
    evalMc F ⟨⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩⟩ = cScale F (rNat F 4) Eab ∧
    evalMc F ⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨12, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩⟩ = cScale F (rNat F 4) Ebc := by
  have h2ne := rNat_succ_ne_zero F 1
  have h4ne := rNat_succ_ne_zero F 3
  have heac : evalMc F ⟨⟨⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩⟩ = cScale F (rNat F 4) Eac := by
    apply cScale_cancel F h2ne
    have hR : cScale F (rNat F 2) (cScale F (rNat F 4) Eac) =
              cScale F (evalMu F magCa2Mr) (cScale F (rNat F 4) (omega2C F)) := by
      rw [hEac, cScale_scale, cScale_scale, cScale_scale,
          F.mul_assoc, F.mul_comm (rNat F 4) (magCaR F), ← F.mul_assoc, two_mul_magCaR]
    have hz4 : cScale F (rNat F 4) (omega2C F) =
               evalMc F (mcConjP omega4Mc) :=
      four_scale_omega2C F
    rw [hR, hz4, ← evalMc_mulR, ← evalMc_scale]
    exact evalMc_eq F (mcEqN_sound rfl)
  have heab : evalMc F ⟨⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩⟩ = cScale F (rNat F 4) Eab := by
    apply cScale_cancel F h4ne
    have hR : cScale F (rNat F 4) (cScale F (rNat F 4) Eab) =
              cScale F (evalMu F rho1_4Mr) (evalMc F ⟨⟨⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩⟩) := by
      rw [heac, hEab, cScale_scale, cScale_scale, cScale_scale,
          F.mul_assoc, F.mul_comm (rNat F 4) (rho1R F), ← F.mul_assoc, four_mul_rho1R]
    rw [hR, ← evalMc_mulR, ← evalMc_scale]
    exact evalMc_eq F (mcEqN_sound rfl)
  have hebc : evalMc F ⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨12, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩⟩ = cScale F (rNat F 4) Ebc := by
    apply cScale_cancel F h4ne
    have hR : cScale F (rNat F 4) (cScale F (rNat F 4) Ebc) =
              cScale F (evalMu F rho2_4Mr) (evalMc F ⟨⟨⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩⟩) := by
      rw [heac, hEbc, cScale_scale, cScale_scale, cScale_scale,
          F.mul_assoc, F.mul_comm (rNat F 4) (rho2R F), ← F.mul_assoc, four_mul_rho2R]
    rw [hR, ← evalMc_mulR, ← evalMc_scale]
    exact evalMc_eq F (mcEqN_sound rfl)
  exact ⟨heac, heab, hebc⟩

theorem branch_a_neg_leaves {R : Type} (F : OrderedF6Field R)
    {v : Vec6 (ComplexOver R)} {m0 m1 m2 t0 t1 t2 : R} {A B C : ComplexOver R}
    (hv0 : v.x0 = cOne F)
    (hm0_ne : m0 ≠ F.zero) (hm1_ne : m1 ≠ F.zero) (hm2_ne : m2 ≠ F.zero)
    (hw0 : cScale F (rNat F 2) (cAdd F v.x0 v.x3) = ⟨m0, t0⟩)
    (hw1 : cScale F m0 (cAdd F v.x1 v.x4) = cMul F (cAdd F v.x0 v.x3) (cConj F A))
    (hw2 : cScale F m0 (cAdd F v.x2 v.x5) = cMul F (cAdd F v.x0 v.x3) C)
    (hz0 : cScale F m0 (cSub F v.x0 v.x3) = cMul F ⟨F.zero, F.neg t0⟩ (cAdd F v.x0 v.x3))
    (hz1 : cScale F m1 (cSub F v.x1 v.x4) = cMul F ⟨F.zero, F.neg t1⟩ (cAdd F v.x1 v.x4))
    (hz2 : cScale F m2 (cSub F v.x2 v.x5) = cMul F ⟨F.zero, F.neg t2⟩ (cAdd F v.x2 v.x5))
    (hm0 : m0 = rNat F 2) (hm1 : m1 = rNat F 2) (hm2 : m2 = rNat F 2)
    (ht0 : t0 = F.neg (rNat F 2)) (ht1 : t1 = t0) (ht2 : t2 = t0)
    (hvieta :
      (A = cReal F (rNat F 2) ∧ B = cMul F (cReal F (rNat F 2)) (omegaC F) ∧ C = cMul F (cReal F (rNat F 2)) (omega2C F)) ∨
      (A = cReal F (rNat F 2) ∧ B = cMul F (cReal F (rNat F 2)) (omega2C F) ∧ C = cMul F (cReal F (rNat F 2)) (omegaC F)) ∨
      (A = cMul F (cReal F (rNat F 2)) (omegaC F) ∧ B = cReal F (rNat F 2) ∧ C = cMul F (cReal F (rNat F 2)) (omega2C F)) ∨
      (A = cMul F (cReal F (rNat F 2)) (omegaC F) ∧ B = cMul F (cReal F (rNat F 2)) (omega2C F) ∧ C = cReal F (rNat F 2)) ∨
      (A = cMul F (cReal F (rNat F 2)) (omega2C F) ∧ B = cReal F (rNat F 2) ∧ C = cMul F (cReal F (rNat F 2)) (omegaC F)) ∨
      (A = cMul F (cReal F (rNat F 2)) (omega2C F) ∧ B = cMul F (cReal F (rNat F 2)) (omegaC F) ∧ C = cReal F (rNat F 2))) :
    ∃ code : Code5, Mem code codes48 ∧ v = embedCode F code :=
  let hMT := eval_branchB_M_T F
  let heA := eval_branchA_edges4 F
  match hvieta with
  | Or.inl ⟨hA, _, hC⟩ => recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
      (muNat 4) (muNat 4) (muNat 4) (muNegP (muNat 4)) (muNegP (muNat 4)) (muNegP (muNat 4))
      (mcNat 8) (mcScaleP 2 (mcConjP omega4Mc)) (⟨⟨.r0, .p0⟩, ⟨.r0, .p8⟩, ⟨.r0, .p9⟩, ⟨.r0, .p9⟩, ⟨.r0, .p5⟩⟩) (memCodesN_sound rfl)
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm0.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm1.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm2.symm))
      (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) ht0.symm))
      (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) (ht1.trans ht0).symm))
      (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) (ht2.trans ht0).symm))
      (heA.1.trans (congrArg (cScale F (rNat F 4)) hA.symm))
      (heA.2.2.trans (congrArg (cScale F (rNat F 4)) hC.symm)) rfl
  | Or.inr (Or.inl ⟨hA, _, hC⟩) => recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
      (muNat 4) (muNat 4) (muNat 4) (muNegP (muNat 4)) (muNegP (muNat 4)) (muNegP (muNat 4))
      (mcNat 8) (mcScaleP 2 omega4Mc) (⟨⟨.r0, .p0⟩, ⟨.r0, .p4⟩, ⟨.r0, .p9⟩, ⟨.r0, .p9⟩, ⟨.r0, .p1⟩⟩) (memCodesN_sound rfl)
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm0.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm1.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm2.symm))
      (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) ht0.symm))
      (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) (ht1.trans ht0).symm))
      (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) (ht2.trans ht0).symm))
      (heA.1.trans (congrArg (cScale F (rNat F 4)) hA.symm))
      (heA.2.1.trans (congrArg (cScale F (rNat F 4)) hC.symm)) rfl
  | Or.inr (Or.inr (Or.inl ⟨hA, _, hC⟩)) => recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
      (muNat 4) (muNat 4) (muNat 4) (muNegP (muNat 4)) (muNegP (muNat 4)) (muNegP (muNat 4))
      (mcScaleP 2 omega4Mc) (mcScaleP 2 (mcConjP omega4Mc)) (⟨⟨.r0, .p8⟩, ⟨.r0, .p8⟩, ⟨.r0, .p9⟩, ⟨.r0, .p5⟩, ⟨.r0, .p5⟩⟩) (memCodesN_sound rfl)
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm0.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm1.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm2.symm))
      (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) ht0.symm))
      (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) (ht1.trans ht0).symm))
      (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) (ht2.trans ht0).symm))
      (heA.2.1.trans (congrArg (cScale F (rNat F 4)) hA.symm))
      (heA.2.2.trans (congrArg (cScale F (rNat F 4)) hC.symm)) rfl
  | Or.inr (Or.inr (Or.inr (Or.inl ⟨hA, _, hC⟩))) => recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
      (muNat 4) (muNat 4) (muNat 4) (muNegP (muNat 4)) (muNegP (muNat 4)) (muNegP (muNat 4))
      (mcScaleP 2 omega4Mc) (mcNat 8) (⟨⟨.r0, .p8⟩, ⟨.r0, .p0⟩, ⟨.r0, .p9⟩, ⟨.r0, .p5⟩, ⟨.r0, .p9⟩⟩) (memCodesN_sound rfl)
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm0.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm1.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm2.symm))
      (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) ht0.symm))
      (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) (ht1.trans ht0).symm))
      (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) (ht2.trans ht0).symm))
      (heA.2.1.trans (congrArg (cScale F (rNat F 4)) hA.symm))
      (heA.1.trans (congrArg (cScale F (rNat F 4)) hC.symm)) rfl
  | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hA, _, hC⟩)))) => recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
      (muNat 4) (muNat 4) (muNat 4) (muNegP (muNat 4)) (muNegP (muNat 4)) (muNegP (muNat 4))
      (mcScaleP 2 (mcConjP omega4Mc)) (mcScaleP 2 omega4Mc) (⟨⟨.r0, .p4⟩, ⟨.r0, .p4⟩, ⟨.r0, .p9⟩, ⟨.r0, .p1⟩, ⟨.r0, .p1⟩⟩) (memCodesN_sound rfl)
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm0.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm1.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm2.symm))
      (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) ht0.symm))
      (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) (ht1.trans ht0).symm))
      (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) (ht2.trans ht0).symm))
      (heA.2.2.trans (congrArg (cScale F (rNat F 4)) hA.symm))
      (heA.2.1.trans (congrArg (cScale F (rNat F 4)) hC.symm)) rfl
  | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hA, _, hC⟩)))) => recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
      (muNat 4) (muNat 4) (muNat 4) (muNegP (muNat 4)) (muNegP (muNat 4)) (muNegP (muNat 4))
      (mcScaleP 2 (mcConjP omega4Mc)) (mcNat 8) (⟨⟨.r0, .p4⟩, ⟨.r0, .p0⟩, ⟨.r0, .p9⟩, ⟨.r0, .p1⟩, ⟨.r0, .p9⟩⟩) (memCodesN_sound rfl)
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm0.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm1.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm2.symm))
      (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) ht0.symm))
      (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) (ht1.trans ht0).symm))
      (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) (ht2.trans ht0).symm))
      (heA.2.2.trans (congrArg (cScale F (rNat F 4)) hA.symm))
      (heA.1.trans (congrArg (cScale F (rNat F 4)) hC.symm)) rfl

theorem branch_a_pos_leaves {R : Type} (F : OrderedF6Field R)
    {v : Vec6 (ComplexOver R)} {m0 m1 m2 t0 t1 t2 : R} {A B C : ComplexOver R}
    (hv0 : v.x0 = cOne F)
    (hm0_ne : m0 ≠ F.zero) (hm1_ne : m1 ≠ F.zero) (hm2_ne : m2 ≠ F.zero)
    (hw0 : cScale F (rNat F 2) (cAdd F v.x0 v.x3) = ⟨m0, t0⟩)
    (hw1 : cScale F m0 (cAdd F v.x1 v.x4) = cMul F (cAdd F v.x0 v.x3) (cConj F A))
    (hw2 : cScale F m0 (cAdd F v.x2 v.x5) = cMul F (cAdd F v.x0 v.x3) C)
    (hz0 : cScale F m0 (cSub F v.x0 v.x3) = cMul F ⟨F.zero, F.neg t0⟩ (cAdd F v.x0 v.x3))
    (hz1 : cScale F m1 (cSub F v.x1 v.x4) = cMul F ⟨F.zero, F.neg t1⟩ (cAdd F v.x1 v.x4))
    (hz2 : cScale F m2 (cSub F v.x2 v.x5) = cMul F ⟨F.zero, F.neg t2⟩ (cAdd F v.x2 v.x5))
    (hm0 : m0 = rNat F 2) (hm1 : m1 = rNat F 2) (hm2 : m2 = rNat F 2)
    (ht0 : t0 = rNat F 2) (ht1 : t1 = t0) (ht2 : t2 = t0)
    (hvieta :
      (A = cReal F (rNat F 2) ∧ B = cMul F (cReal F (rNat F 2)) (omegaC F) ∧ C = cMul F (cReal F (rNat F 2)) (omega2C F)) ∨
      (A = cReal F (rNat F 2) ∧ B = cMul F (cReal F (rNat F 2)) (omega2C F) ∧ C = cMul F (cReal F (rNat F 2)) (omegaC F)) ∨
      (A = cMul F (cReal F (rNat F 2)) (omegaC F) ∧ B = cReal F (rNat F 2) ∧ C = cMul F (cReal F (rNat F 2)) (omega2C F)) ∨
      (A = cMul F (cReal F (rNat F 2)) (omegaC F) ∧ B = cMul F (cReal F (rNat F 2)) (omega2C F) ∧ C = cReal F (rNat F 2)) ∨
      (A = cMul F (cReal F (rNat F 2)) (omega2C F) ∧ B = cReal F (rNat F 2) ∧ C = cMul F (cReal F (rNat F 2)) (omegaC F)) ∨
      (A = cMul F (cReal F (rNat F 2)) (omega2C F) ∧ B = cMul F (cReal F (rNat F 2)) (omegaC F) ∧ C = cReal F (rNat F 2))) :
    ∃ code : Code5, Mem code codes48 ∧ v = embedCode F code :=
  let hMT := eval_branchB_M_T F
  let heA := eval_branchA_edges4 F
  match hvieta with
  | Or.inl ⟨hA, _, hC⟩ => recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
      (muNat 4) (muNat 4) (muNat 4) (muNat 4) (muNat 4) (muNat 4)
      (mcNat 8) (mcScaleP 2 (mcConjP omega4Mc)) (⟨⟨.r0, .p0⟩, ⟨.r0, .p8⟩, ⟨.r0, .p3⟩, ⟨.r0, .p3⟩, ⟨.r0, .p11⟩⟩) (memCodesN_sound rfl)
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm0.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm1.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm2.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) ht0.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) (ht1.trans ht0).symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) (ht2.trans ht0).symm))
      (heA.1.trans (congrArg (cScale F (rNat F 4)) hA.symm))
      (heA.2.2.trans (congrArg (cScale F (rNat F 4)) hC.symm)) rfl
  | Or.inr (Or.inl ⟨hA, _, hC⟩) => recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
      (muNat 4) (muNat 4) (muNat 4) (muNat 4) (muNat 4) (muNat 4)
      (mcNat 8) (mcScaleP 2 omega4Mc) (⟨⟨.r0, .p0⟩, ⟨.r0, .p4⟩, ⟨.r0, .p3⟩, ⟨.r0, .p3⟩, ⟨.r0, .p7⟩⟩) (memCodesN_sound rfl)
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm0.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm1.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm2.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) ht0.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) (ht1.trans ht0).symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) (ht2.trans ht0).symm))
      (heA.1.trans (congrArg (cScale F (rNat F 4)) hA.symm))
      (heA.2.1.trans (congrArg (cScale F (rNat F 4)) hC.symm)) rfl
  | Or.inr (Or.inr (Or.inl ⟨hA, _, hC⟩)) => recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
      (muNat 4) (muNat 4) (muNat 4) (muNat 4) (muNat 4) (muNat 4)
      (mcScaleP 2 omega4Mc) (mcScaleP 2 (mcConjP omega4Mc)) (⟨⟨.r0, .p8⟩, ⟨.r0, .p8⟩, ⟨.r0, .p3⟩, ⟨.r0, .p11⟩, ⟨.r0, .p11⟩⟩) (memCodesN_sound rfl)
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm0.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm1.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm2.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) ht0.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) (ht1.trans ht0).symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) (ht2.trans ht0).symm))
      (heA.2.1.trans (congrArg (cScale F (rNat F 4)) hA.symm))
      (heA.2.2.trans (congrArg (cScale F (rNat F 4)) hC.symm)) rfl
  | Or.inr (Or.inr (Or.inr (Or.inl ⟨hA, _, hC⟩))) => recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
      (muNat 4) (muNat 4) (muNat 4) (muNat 4) (muNat 4) (muNat 4)
      (mcScaleP 2 omega4Mc) (mcNat 8) (⟨⟨.r0, .p8⟩, ⟨.r0, .p0⟩, ⟨.r0, .p3⟩, ⟨.r0, .p11⟩, ⟨.r0, .p3⟩⟩) (memCodesN_sound rfl)
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm0.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm1.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm2.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) ht0.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) (ht1.trans ht0).symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) (ht2.trans ht0).symm))
      (heA.2.1.trans (congrArg (cScale F (rNat F 4)) hA.symm))
      (heA.1.trans (congrArg (cScale F (rNat F 4)) hC.symm)) rfl
  | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hA, _, hC⟩)))) => recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
      (muNat 4) (muNat 4) (muNat 4) (muNat 4) (muNat 4) (muNat 4)
      (mcScaleP 2 (mcConjP omega4Mc)) (mcScaleP 2 omega4Mc) (⟨⟨.r0, .p4⟩, ⟨.r0, .p4⟩, ⟨.r0, .p3⟩, ⟨.r0, .p7⟩, ⟨.r0, .p7⟩⟩) (memCodesN_sound rfl)
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm0.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm1.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm2.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) ht0.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) (ht1.trans ht0).symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) (ht2.trans ht0).symm))
      (heA.2.2.trans (congrArg (cScale F (rNat F 4)) hA.symm))
      (heA.2.1.trans (congrArg (cScale F (rNat F 4)) hC.symm)) rfl
  | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hA, _, hC⟩)))) => recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
      (muNat 4) (muNat 4) (muNat 4) (muNat 4) (muNat 4) (muNat 4)
      (mcScaleP 2 (mcConjP omega4Mc)) (mcNat 8) (⟨⟨.r0, .p4⟩, ⟨.r0, .p0⟩, ⟨.r0, .p3⟩, ⟨.r0, .p7⟩, ⟨.r0, .p3⟩⟩) (memCodesN_sound rfl)
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm0.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm1.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) hm2.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) ht0.symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) (ht1.trans ht0).symm))
      (hMT.1.trans (congrArg (F.mul (rNat F 2)) (ht2.trans ht0).symm))
      (heA.2.2.trans (congrArg (cScale F (rNat F 4)) hA.symm))
      (heA.1.trans (congrArg (cScale F (rNat F 4)) hC.symm)) rfl

theorem perm3_cAdd {R : Type} (F : OrderedF6Field R) (x0 x1 x2 : ComplexOver R) :
    cAdd F (cAdd F x0 x2) x1 = cAdd F (cAdd F x0 x1) x2 ∧
    cAdd F (cAdd F x1 x0) x2 = cAdd F (cAdd F x0 x1) x2 ∧
    cAdd F (cAdd F x1 x2) x0 = cAdd F (cAdd F x0 x1) x2 ∧
    cAdd F (cAdd F x2 x0) x1 = cAdd F (cAdd F x0 x1) x2 ∧
    cAdd F (cAdd F x2 x1) x0 = cAdd F (cAdd F x0 x1) x2 :=
  ⟨by rw [cAdd_assoc, cAdd_comm F x2 x1, ← cAdd_assoc],
   by rw [cAdd_comm F x1 x0],
   by rw [cAdd_comm F (cAdd F x1 x2) x0, ← cAdd_assoc],
   by rw [cAdd_assoc, cAdd_comm F x2 (cAdd F x0 x1)],
   by rw [cAdd_comm F x2 x1, cAdd_comm F (cAdd F x1 x2) x0, ← cAdd_assoc]⟩

theorem perm3_cMul {R : Type} (F : OrderedF6Field R) (x0 x1 x2 : ComplexOver R) :
    cMul F (cMul F x0 x2) x1 = cMul F (cMul F x0 x1) x2 ∧
    cMul F (cMul F x1 x0) x2 = cMul F (cMul F x0 x1) x2 ∧
    cMul F (cMul F x1 x2) x0 = cMul F (cMul F x0 x1) x2 ∧
    cMul F (cMul F x2 x0) x1 = cMul F (cMul F x0 x1) x2 ∧
    cMul F (cMul F x2 x1) x0 = cMul F (cMul F x0 x1) x2 :=
  ⟨by rw [cMul_assoc, cMul_comm F x2 x1, ← cMul_assoc],
   by rw [cMul_comm F x1 x0],
   by rw [cMul_comm F (cMul F x1 x2) x0, ← cMul_assoc],
   by rw [cMul_assoc, cMul_comm F x2 (cMul F x0 x1)],
   by rw [cMul_comm F x2 x1, cMul_comm F (cMul F x1 x2) x0, ← cMul_assoc]⟩

theorem perm3_rMul {R : Type} (F : OrderedF6Field R) (x0 x1 x2 : R) :
    F.mul (F.mul x0 x1) x2 = F.mul x0 (F.mul x1 x2) ∧
    F.mul (F.mul x0 x1) x2 = F.mul x0 (F.mul x2 x1) ∧
    F.mul (F.mul x0 x1) x2 = F.mul x1 (F.mul x0 x2) ∧
    F.mul (F.mul x0 x1) x2 = F.mul x1 (F.mul x2 x0) ∧
    F.mul (F.mul x0 x1) x2 = F.mul x2 (F.mul x0 x1) ∧
    F.mul (F.mul x0 x1) x2 = F.mul x2 (F.mul x1 x0) :=
  ⟨F.mul_assoc x0 x1 x2,
   by rw [F.mul_assoc, F.mul_comm x1 x2],
   by rw [F.mul_comm x0 x1, F.mul_assoc],
   by rw [F.mul_comm x0 x1, F.mul_assoc, F.mul_comm x0 x2],
   F.mul_comm (F.mul x0 x1) x2,
   by rw [F.mul_comm (F.mul x0 x1) x2, F.mul_comm x0 x1]⟩

theorem branch_b_arm0 {R : Type} (F : OrderedF6Field R)
    {v : Vec6 (ComplexOver R)} {m0 m1 m2 t0 t1 t2 : R} {A B C : ComplexOver R}
    (hv0 : v.x0 = cOne F)
    (hm0_ne : m0 ≠ F.zero) (hm1_ne : m1 ≠ F.zero) (hm2_ne : m2 ≠ F.zero)
    (hm2_pos : F.Pos m2)
    (hw0 : cScale F (rNat F 2) (cAdd F v.x0 v.x3) = ⟨m0, t0⟩)
    (hw1 : cScale F m0 (cAdd F v.x1 v.x4) = cMul F (cAdd F v.x0 v.x3) (cConj F A))
    (hw2 : cScale F m0 (cAdd F v.x2 v.x5) = cMul F (cAdd F v.x0 v.x3) C)
    (hz0 : cScale F m0 (cSub F v.x0 v.x3) = cMul F ⟨F.zero, F.neg t0⟩ (cAdd F v.x0 v.x3))
    (hz1 : cScale F m1 (cSub F v.x1 v.x4) = cMul F ⟨F.zero, F.neg t1⟩ (cAdd F v.x1 v.x4))
    (hz2 : cScale F m2 (cSub F v.x2 v.x5) = cMul F ⟨F.zero, F.neg t2⟩ (cAdd F v.x2 v.x5))
    (ht02 : F.mul t0 t0 = F.mul m0 (rSub F (rNat F 4) m0))
    (ht12 : F.mul t1 t1 = F.mul m1 (rSub F (rNat F 4) m1))
    (ht22 : F.mul t2 t2 = F.mul m2 (rSub F (rNat F 4) m2))
    (hN_A : cNormSq F A = F.mul m0 m1)
    (hN_B : cNormSq F B = F.mul m1 m2)
    (hN_C : cNormSq F C = F.mul m2 m0)
    (hABC_sum : cAdd F (cAdd F A B) C = cZero F)
    (hABC_prod : cMul F (cMul F A B) C = cReal F (F.mul (F.mul m0 m1) m2))
    (hABC_lin : cAdd F (cAdd F (cScale F (F.mul m2 (F.mul t0 t1)) A)
                               (cScale F (F.mul m0 (F.mul t1 t2)) B))
                       (cScale F (F.mul m1 (F.mul t2 t0)) C) = cZero F)
    (him_A_C : (cMul F A (cConj F C)).im = F.zero)
    (hma_eq : m0 = rNat F 2)
    (hmb_eq : m1 = rSub F (rNat F 2) (deltaR F))
    (hmc_eq : m2 = F.add (rNat F 2) (deltaR F)) :
    ∃ code : Code5, Mem code codes48 ∧ v = embedCode F code := by
  have hlin_p : cAdd F (cAdd F (cScale F (F.mul m2 (F.mul t0 t1)) A)
                               (cScale F (F.mul m0 (F.mul t1 t2)) B))
                       (cScale F (F.mul m1 (F.mul t2 t0)) C) = cZero F := by
    exact hABC_lin
  have ⟨hEab, hEbc, hkz, hsgn⟩ := branch_b_abstract_solve F hm2_pos hma_eq hmb_eq hmc_eq
    ht02 ht12 ht22 hN_A hN_B (hN_C.trans (F.mul_comm _ _))
    ((perm3_cAdd F A B C).2.2.2.1.trans hABC_sum) (((perm3_cMul F A B C).2.2.2.1.trans hABC_prod).trans (congrArg (cReal F) (perm3_rMul F m0 m1 m2).1)) him_A_C hlin_p
  have hMT := eval_branchB_M_T F
  have hM0 := hMT.1.trans (congrArg (F.mul (rNat F 2)) hma_eq.symm)
  have hM1 := hMT.2.1.trans (congrArg (F.mul (rNat F 2)) hmb_eq.symm)
  have hM2 := hMT.2.2.1.trans (congrArg (F.mul (rNat F 2)) hmc_eq.symm)
  exact match hkz with
  | Or.inl hEac =>
    let hedg := eval_branchB_edges4_kz0 F hEac hEab hEbc
    match hsgn with
    | Or.inl ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (muNat 4) (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (muNegP (muNat 4)) (muScaleP 2 tbMagMr) (muScaleP 2 tbMagMr)
        (⟨⟨⟨0, 4⟩, ⟨0, 4⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨0, 4⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨.r1, .p7⟩, ⟨.r2, .p5⟩, ⟨.r0, .p9⟩, ⟨.r2, .p2⟩, ⟨.r1, .p4⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        hedg.2.1 hedg.1 rfl
    | Or.inr ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (muNat 4) (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (muNat 4) (muNegP (muScaleP 2 tbMagMr)) (muNegP (muScaleP 2 tbMagMr))
        (⟨⟨⟨0, 4⟩, ⟨0, 4⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨0, 4⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨.r2, .p5⟩, ⟨.r1, .p7⟩, ⟨.r0, .p3⟩, ⟨.r1, .p10⟩, ⟨.r2, .p8⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        hedg.2.1 hedg.1 rfl
  | Or.inr (Or.inl hEac) =>
    let hedg := eval_branchB_edges4_kz1 F hEac hEab hEbc
    match hsgn with
    | Or.inl ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (muNat 4) (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (muNegP (muNat 4)) (muScaleP 2 tbMagMr) (muScaleP 2 tbMagMr)
        (⟨⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩⟩) (⟨⟨⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩⟩) (⟨⟨.r1, .p3⟩, ⟨.r2, .p9⟩, ⟨.r0, .p9⟩, ⟨.r2, .p10⟩, ⟨.r1, .p8⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        hedg.2.1 hedg.1 rfl
    | Or.inr ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (muNat 4) (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (muNat 4) (muNegP (muScaleP 2 tbMagMr)) (muNegP (muScaleP 2 tbMagMr))
        (⟨⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩⟩) (⟨⟨⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩⟩) (⟨⟨.r2, .p1⟩, ⟨.r1, .p11⟩, ⟨.r0, .p3⟩, ⟨.r1, .p6⟩, ⟨.r2, .p0⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        hedg.2.1 hedg.1 rfl
  | Or.inr (Or.inr hEac) =>
    let hedg := eval_branchB_edges4_kz2 F hEac hEab hEbc
    match hsgn with
    | Or.inl ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (muNat 4) (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (muNegP (muNat 4)) (muScaleP 2 tbMagMr) (muScaleP 2 tbMagMr)
        (⟨⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩⟩) (⟨⟨⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩⟩) (⟨⟨.r1, .p11⟩, ⟨.r2, .p1⟩, ⟨.r0, .p9⟩, ⟨.r2, .p6⟩, ⟨.r1, .p0⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        hedg.2.1 hedg.1 rfl
    | Or.inr ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (muNat 4) (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (muNat 4) (muNegP (muScaleP 2 tbMagMr)) (muNegP (muScaleP 2 tbMagMr))
        (⟨⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩⟩) (⟨⟨⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩⟩) (⟨⟨.r2, .p9⟩, ⟨.r1, .p3⟩, ⟨.r0, .p3⟩, ⟨.r1, .p2⟩, ⟨.r2, .p4⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        hedg.2.1 hedg.1 rfl

theorem branch_b_arm1 {R : Type} (F : OrderedF6Field R)
    {v : Vec6 (ComplexOver R)} {m0 m1 m2 t0 t1 t2 : R} {A B C : ComplexOver R}
    (hv0 : v.x0 = cOne F)
    (hm0_ne : m0 ≠ F.zero) (hm1_ne : m1 ≠ F.zero) (hm2_ne : m2 ≠ F.zero)
    (hm1_pos : F.Pos m1)
    (hw0 : cScale F (rNat F 2) (cAdd F v.x0 v.x3) = ⟨m0, t0⟩)
    (hw1 : cScale F m0 (cAdd F v.x1 v.x4) = cMul F (cAdd F v.x0 v.x3) (cConj F A))
    (hw2 : cScale F m0 (cAdd F v.x2 v.x5) = cMul F (cAdd F v.x0 v.x3) C)
    (hz0 : cScale F m0 (cSub F v.x0 v.x3) = cMul F ⟨F.zero, F.neg t0⟩ (cAdd F v.x0 v.x3))
    (hz1 : cScale F m1 (cSub F v.x1 v.x4) = cMul F ⟨F.zero, F.neg t1⟩ (cAdd F v.x1 v.x4))
    (hz2 : cScale F m2 (cSub F v.x2 v.x5) = cMul F ⟨F.zero, F.neg t2⟩ (cAdd F v.x2 v.x5))
    (ht02 : F.mul t0 t0 = F.mul m0 (rSub F (rNat F 4) m0))
    (ht12 : F.mul t1 t1 = F.mul m1 (rSub F (rNat F 4) m1))
    (ht22 : F.mul t2 t2 = F.mul m2 (rSub F (rNat F 4) m2))
    (hN_A : cNormSq F A = F.mul m0 m1)
    (hN_B : cNormSq F B = F.mul m1 m2)
    (hN_C : cNormSq F C = F.mul m2 m0)
    (hABC_sum : cAdd F (cAdd F A B) C = cZero F)
    (hABC_prod : cMul F (cMul F A B) C = cReal F (F.mul (F.mul m0 m1) m2))
    (hABC_lin : cAdd F (cAdd F (cScale F (F.mul m2 (F.mul t0 t1)) A)
                               (cScale F (F.mul m0 (F.mul t1 t2)) B))
                       (cScale F (F.mul m1 (F.mul t2 t0)) C) = cZero F)
    (him_C_A : (cMul F C (cConj F A)).im = F.zero)
    (hma_eq : m0 = rNat F 2)
    (hmb_eq : m2 = rSub F (rNat F 2) (deltaR F))
    (hmc_eq : m1 = F.add (rNat F 2) (deltaR F)) :
    ∃ code : Code5, Mem code codes48 ∧ v = embedCode F code := by
  have hlin_p : cAdd F (cAdd F (cScale F (F.mul m1 (F.mul t0 t2)) C)
                               (cScale F (F.mul m0 (F.mul t2 t1)) B))
                       (cScale F (F.mul m2 (F.mul t1 t0)) A) = cZero F := by
    rw [congrArg (fun x => cScale F (F.mul m1 x) C) (F.mul_comm t0 t2), congrArg (fun x => cScale F (F.mul m0 x) B) (F.mul_comm t2 t1), congrArg (fun x => cScale F (F.mul m2 x) A) (F.mul_comm t1 t0)]; exact ((perm3_cAdd F (cScale F (F.mul m2 (F.mul t0 t1)) A) (cScale F (F.mul m0 (F.mul t1 t2)) B) (cScale F (F.mul m1 (F.mul t2 t0)) C)).2.2.2.2.trans hABC_lin)
  have ⟨hEab, hEbc, hkz, hsgn⟩ := branch_b_abstract_solve F hm1_pos hma_eq hmb_eq hmc_eq
    ht02 ht22 ht12 (hN_C.trans (F.mul_comm _ _)) (hN_B.trans (F.mul_comm _ _)) hN_A
    ((perm3_cAdd F A B C).1.trans hABC_sum) (((perm3_cMul F A B C).1.trans hABC_prod).trans (congrArg (cReal F) (perm3_rMul F m0 m1 m2).2.1)) him_C_A hlin_p
  have hMT := eval_branchB_M_T F
  have hM0 := hMT.1.trans (congrArg (F.mul (rNat F 2)) hma_eq.symm)
  have hM1 := hMT.2.2.1.trans (congrArg (F.mul (rNat F 2)) hmc_eq.symm)
  have hM2 := hMT.2.1.trans (congrArg (F.mul (rNat F 2)) hmb_eq.symm)
  exact match hkz with
  | Or.inl hEac =>
    let hedg := eval_branchB_edges4_kz0 F hEac hEab hEbc
    match hsgn with
    | Or.inl ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (muNat 4) (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (muNegP (muNat 4)) (muScaleP 2 tbMagMr) (muScaleP 2 tbMagMr)
        (⟨⟨⟨0, 4⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨0, 4⟩, ⟨0, 4⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨.r2, .p5⟩, ⟨.r1, .p7⟩, ⟨.r0, .p9⟩, ⟨.r1, .p4⟩, ⟨.r2, .p2⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        hedg.1 hedg.2.1 rfl
    | Or.inr ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (muNat 4) (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (muNat 4) (muNegP (muScaleP 2 tbMagMr)) (muNegP (muScaleP 2 tbMagMr))
        (⟨⟨⟨0, 4⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨0, 4⟩, ⟨0, 4⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨.r1, .p7⟩, ⟨.r2, .p5⟩, ⟨.r0, .p3⟩, ⟨.r2, .p8⟩, ⟨.r1, .p10⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        hedg.1 hedg.2.1 rfl
  | Or.inr (Or.inl hEac) =>
    let hedg := eval_branchB_edges4_kz1 F hEac hEab hEbc
    match hsgn with
    | Or.inl ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (muNat 4) (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (muNegP (muNat 4)) (muScaleP 2 tbMagMr) (muScaleP 2 tbMagMr)
        (⟨⟨⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩⟩) (⟨⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩⟩) (⟨⟨.r2, .p1⟩, ⟨.r1, .p11⟩, ⟨.r0, .p9⟩, ⟨.r1, .p0⟩, ⟨.r2, .p6⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        hedg.1 hedg.2.1 rfl
    | Or.inr ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (muNat 4) (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (muNat 4) (muNegP (muScaleP 2 tbMagMr)) (muNegP (muScaleP 2 tbMagMr))
        (⟨⟨⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩⟩) (⟨⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩⟩) (⟨⟨.r1, .p3⟩, ⟨.r2, .p9⟩, ⟨.r0, .p3⟩, ⟨.r2, .p4⟩, ⟨.r1, .p2⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        hedg.1 hedg.2.1 rfl
  | Or.inr (Or.inr hEac) =>
    let hedg := eval_branchB_edges4_kz2 F hEac hEab hEbc
    match hsgn with
    | Or.inl ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (muNat 4) (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (muNegP (muNat 4)) (muScaleP 2 tbMagMr) (muScaleP 2 tbMagMr)
        (⟨⟨⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩⟩) (⟨⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩⟩) (⟨⟨.r2, .p9⟩, ⟨.r1, .p3⟩, ⟨.r0, .p9⟩, ⟨.r1, .p8⟩, ⟨.r2, .p10⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        hedg.1 hedg.2.1 rfl
    | Or.inr ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (muNat 4) (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (muNat 4) (muNegP (muScaleP 2 tbMagMr)) (muNegP (muScaleP 2 tbMagMr))
        (⟨⟨⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩⟩) (⟨⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩⟩) (⟨⟨.r1, .p11⟩, ⟨.r2, .p1⟩, ⟨.r0, .p3⟩, ⟨.r2, .p0⟩, ⟨.r1, .p6⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        hedg.1 hedg.2.1 rfl

theorem branch_b_arm2 {R : Type} (F : OrderedF6Field R)
    {v : Vec6 (ComplexOver R)} {m0 m1 m2 t0 t1 t2 : R} {A B C : ComplexOver R}
    (hv0 : v.x0 = cOne F)
    (hm0_ne : m0 ≠ F.zero) (hm1_ne : m1 ≠ F.zero) (hm2_ne : m2 ≠ F.zero)
    (hm2_pos : F.Pos m2)
    (hw0 : cScale F (rNat F 2) (cAdd F v.x0 v.x3) = ⟨m0, t0⟩)
    (hw1 : cScale F m0 (cAdd F v.x1 v.x4) = cMul F (cAdd F v.x0 v.x3) (cConj F A))
    (hw2 : cScale F m0 (cAdd F v.x2 v.x5) = cMul F (cAdd F v.x0 v.x3) C)
    (hz0 : cScale F m0 (cSub F v.x0 v.x3) = cMul F ⟨F.zero, F.neg t0⟩ (cAdd F v.x0 v.x3))
    (hz1 : cScale F m1 (cSub F v.x1 v.x4) = cMul F ⟨F.zero, F.neg t1⟩ (cAdd F v.x1 v.x4))
    (hz2 : cScale F m2 (cSub F v.x2 v.x5) = cMul F ⟨F.zero, F.neg t2⟩ (cAdd F v.x2 v.x5))
    (ht02 : F.mul t0 t0 = F.mul m0 (rSub F (rNat F 4) m0))
    (ht12 : F.mul t1 t1 = F.mul m1 (rSub F (rNat F 4) m1))
    (ht22 : F.mul t2 t2 = F.mul m2 (rSub F (rNat F 4) m2))
    (hN_A : cNormSq F A = F.mul m0 m1)
    (hN_B : cNormSq F B = F.mul m1 m2)
    (hN_C : cNormSq F C = F.mul m2 m0)
    (hABC_sum : cAdd F (cAdd F A B) C = cZero F)
    (hABC_prod : cMul F (cMul F A B) C = cReal F (F.mul (F.mul m0 m1) m2))
    (hABC_lin : cAdd F (cAdd F (cScale F (F.mul m2 (F.mul t0 t1)) A)
                               (cScale F (F.mul m0 (F.mul t1 t2)) B))
                       (cScale F (F.mul m1 (F.mul t2 t0)) C) = cZero F)
    (him_A_B : (cMul F A (cConj F B)).im = F.zero)
    (hma_eq : m1 = rNat F 2)
    (hmb_eq : m0 = rSub F (rNat F 2) (deltaR F))
    (hmc_eq : m2 = F.add (rNat F 2) (deltaR F)) :
    ∃ code : Code5, Mem code codes48 ∧ v = embedCode F code := by
  have hlin_p : cAdd F (cAdd F (cScale F (F.mul m2 (F.mul t1 t0)) A)
                               (cScale F (F.mul m1 (F.mul t0 t2)) C))
                       (cScale F (F.mul m0 (F.mul t2 t1)) B) = cZero F := by
    rw [congrArg (fun x => cScale F (F.mul m2 x) A) (F.mul_comm t1 t0), congrArg (fun x => cScale F (F.mul m1 x) C) (F.mul_comm t0 t2), congrArg (fun x => cScale F (F.mul m0 x) B) (F.mul_comm t2 t1)]; exact ((perm3_cAdd F (cScale F (F.mul m2 (F.mul t0 t1)) A) (cScale F (F.mul m0 (F.mul t1 t2)) B) (cScale F (F.mul m1 (F.mul t2 t0)) C)).1.trans hABC_lin)
  have ⟨hEab, hEbc, hkz, hsgn⟩ := branch_b_abstract_solve F hm2_pos hma_eq hmb_eq hmc_eq
    ht12 ht02 ht22 (hN_A.trans (F.mul_comm _ _)) (hN_C.trans (F.mul_comm _ _)) hN_B
    ((perm3_cAdd F A B C).2.1.trans hABC_sum) (((perm3_cMul F A B C).2.1.trans hABC_prod).trans (congrArg (cReal F) (perm3_rMul F m0 m1 m2).2.2.1)) him_A_B hlin_p
  have hMT := eval_branchB_M_T F
  have hM0 := hMT.2.1.trans (congrArg (F.mul (rNat F 2)) hmb_eq.symm)
  have hM1 := hMT.1.trans (congrArg (F.mul (rNat F 2)) hma_eq.symm)
  have hM2 := hMT.2.2.1.trans (congrArg (F.mul (rNat F 2)) hmc_eq.symm)
  exact match hkz with
  | Or.inl hEac =>
    let hedg := eval_branchB_edges4_kz0 F hEac hEab hEbc
    match hsgn with
    | Or.inl ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (muNat 4) (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (muScaleP 2 tbMagMr) (muNegP (muNat 4)) (muScaleP 2 tbMagMr)
        (⟨⟨⟨0, 4⟩, ⟨0, 4⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨.r2, .p5⟩, ⟨.r4, .p4⟩, ⟨.r4, .p1⟩, ⟨.r2, .p2⟩, ⟨.r0, .p9⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        hedg.2.1 hedg.2.2 rfl
    | Or.inr ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (muNat 4) (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (muNegP (muScaleP 2 tbMagMr)) (muNat 4) (muNegP (muScaleP 2 tbMagMr))
        (⟨⟨⟨0, 4⟩, ⟨0, 4⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨.r1, .p7⟩, ⟨.r3, .p8⟩, ⟨.r3, .p11⟩, ⟨.r1, .p10⟩, ⟨.r0, .p3⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        (hMT.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        hedg.2.1 hedg.2.2 rfl
  | Or.inr (Or.inl hEac) =>
    let hedg := eval_branchB_edges4_kz1 F hEac hEab hEbc
    match hsgn with
    | Or.inl ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (muNat 4) (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (muScaleP 2 tbMagMr) (muNegP (muNat 4)) (muScaleP 2 tbMagMr)
        (⟨⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩⟩) (⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 12⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨.r2, .p1⟩, ⟨.r4, .p8⟩, ⟨.r4, .p1⟩, ⟨.r2, .p10⟩, ⟨.r0, .p1⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        hedg.2.1 hedg.2.2 rfl
    | Or.inr ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (muNat 4) (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (muNegP (muScaleP 2 tbMagMr)) (muNat 4) (muNegP (muScaleP 2 tbMagMr))
        (⟨⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩⟩) (⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 12⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨.r1, .p3⟩, ⟨.r3, .p0⟩, ⟨.r3, .p11⟩, ⟨.r1, .p6⟩, ⟨.r0, .p7⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        (hMT.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        hedg.2.1 hedg.2.2 rfl
  | Or.inr (Or.inr hEac) =>
    let hedg := eval_branchB_edges4_kz2 F hEac hEab hEbc
    match hsgn with
    | Or.inl ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (muNat 4) (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (muScaleP 2 tbMagMr) (muNegP (muNat 4)) (muScaleP 2 tbMagMr)
        (⟨⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩⟩) (⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨12, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩⟩) (⟨⟨.r2, .p9⟩, ⟨.r4, .p0⟩, ⟨.r4, .p1⟩, ⟨.r2, .p6⟩, ⟨.r0, .p5⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        hedg.2.1 hedg.2.2 rfl
    | Or.inr ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (muNat 4) (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (muNegP (muScaleP 2 tbMagMr)) (muNat 4) (muNegP (muScaleP 2 tbMagMr))
        (⟨⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩⟩) (⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨12, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩⟩) (⟨⟨.r1, .p11⟩, ⟨.r3, .p4⟩, ⟨.r3, .p11⟩, ⟨.r1, .p2⟩, ⟨.r0, .p11⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        (hMT.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        hedg.2.1 hedg.2.2 rfl

theorem branch_b_arm3 {R : Type} (F : OrderedF6Field R)
    {v : Vec6 (ComplexOver R)} {m0 m1 m2 t0 t1 t2 : R} {A B C : ComplexOver R}
    (hv0 : v.x0 = cOne F)
    (hm0_ne : m0 ≠ F.zero) (hm1_ne : m1 ≠ F.zero) (hm2_ne : m2 ≠ F.zero)
    (hm0_pos : F.Pos m0)
    (hw0 : cScale F (rNat F 2) (cAdd F v.x0 v.x3) = ⟨m0, t0⟩)
    (hw1 : cScale F m0 (cAdd F v.x1 v.x4) = cMul F (cAdd F v.x0 v.x3) (cConj F A))
    (hw2 : cScale F m0 (cAdd F v.x2 v.x5) = cMul F (cAdd F v.x0 v.x3) C)
    (hz0 : cScale F m0 (cSub F v.x0 v.x3) = cMul F ⟨F.zero, F.neg t0⟩ (cAdd F v.x0 v.x3))
    (hz1 : cScale F m1 (cSub F v.x1 v.x4) = cMul F ⟨F.zero, F.neg t1⟩ (cAdd F v.x1 v.x4))
    (hz2 : cScale F m2 (cSub F v.x2 v.x5) = cMul F ⟨F.zero, F.neg t2⟩ (cAdd F v.x2 v.x5))
    (ht02 : F.mul t0 t0 = F.mul m0 (rSub F (rNat F 4) m0))
    (ht12 : F.mul t1 t1 = F.mul m1 (rSub F (rNat F 4) m1))
    (ht22 : F.mul t2 t2 = F.mul m2 (rSub F (rNat F 4) m2))
    (hN_A : cNormSq F A = F.mul m0 m1)
    (hN_B : cNormSq F B = F.mul m1 m2)
    (hN_C : cNormSq F C = F.mul m2 m0)
    (hABC_sum : cAdd F (cAdd F A B) C = cZero F)
    (hABC_prod : cMul F (cMul F A B) C = cReal F (F.mul (F.mul m0 m1) m2))
    (hABC_lin : cAdd F (cAdd F (cScale F (F.mul m2 (F.mul t0 t1)) A)
                               (cScale F (F.mul m0 (F.mul t1 t2)) B))
                       (cScale F (F.mul m1 (F.mul t2 t0)) C) = cZero F)
    (him_B_A : (cMul F B (cConj F A)).im = F.zero)
    (hma_eq : m1 = rNat F 2)
    (hmb_eq : m2 = rSub F (rNat F 2) (deltaR F))
    (hmc_eq : m0 = F.add (rNat F 2) (deltaR F)) :
    ∃ code : Code5, Mem code codes48 ∧ v = embedCode F code := by
  have hlin_p : cAdd F (cAdd F (cScale F (F.mul m0 (F.mul t1 t2)) B)
                               (cScale F (F.mul m1 (F.mul t2 t0)) C))
                       (cScale F (F.mul m2 (F.mul t0 t1)) A) = cZero F := by
    exact ((perm3_cAdd F (cScale F (F.mul m2 (F.mul t0 t1)) A) (cScale F (F.mul m0 (F.mul t1 t2)) B) (cScale F (F.mul m1 (F.mul t2 t0)) C)).2.2.1.trans hABC_lin)
  have ⟨hEab, hEbc, hkz, hsgn⟩ := branch_b_abstract_solve F hm0_pos hma_eq hmb_eq hmc_eq
    ht12 ht22 ht02 hN_B hN_C (hN_A.trans (F.mul_comm _ _))
    hABC_sum (hABC_prod.trans (congrArg (cReal F) (perm3_rMul F m0 m1 m2).2.2.2.1)) him_B_A hlin_p
  have hMT := eval_branchB_M_T F
  have hM0 := hMT.2.2.1.trans (congrArg (F.mul (rNat F 2)) hmc_eq.symm)
  have hM1 := hMT.1.trans (congrArg (F.mul (rNat F 2)) hma_eq.symm)
  have hM2 := hMT.2.1.trans (congrArg (F.mul (rNat F 2)) hmb_eq.symm)
  exact match hkz with
  | Or.inl hEac =>
    let hedg := eval_branchB_edges4_kz0 F hEac hEab hEbc
    match hsgn with
    | Or.inl ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (muNat 4) (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (muScaleP 2 tbMagMr) (muNegP (muNat 4)) (muScaleP 2 tbMagMr)
        (⟨⟨⟨0, 4⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨.r1, .p7⟩, ⟨.r3, .p8⟩, ⟨.r3, .p5⟩, ⟨.r1, .p4⟩, ⟨.r0, .p9⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        hedg.1 hedg.2.2 rfl
    | Or.inr ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (muNat 4) (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (muNegP (muScaleP 2 tbMagMr)) (muNat 4) (muNegP (muScaleP 2 tbMagMr))
        (⟨⟨⟨0, 4⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨.r2, .p5⟩, ⟨.r4, .p4⟩, ⟨.r4, .p7⟩, ⟨.r2, .p8⟩, ⟨.r0, .p3⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        (hMT.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        hedg.1 hedg.2.2 rfl
  | Or.inr (Or.inl hEac) =>
    let hedg := eval_branchB_edges4_kz1 F hEac hEab hEbc
    match hsgn with
    | Or.inl ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (muNat 4) (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (muScaleP 2 tbMagMr) (muNegP (muNat 4)) (muScaleP 2 tbMagMr)
        (⟨⟨⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩⟩) (⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 12⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨.r1, .p3⟩, ⟨.r3, .p0⟩, ⟨.r3, .p5⟩, ⟨.r1, .p0⟩, ⟨.r0, .p1⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        hedg.1 hedg.2.2 rfl
    | Or.inr ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (muNat 4) (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (muNegP (muScaleP 2 tbMagMr)) (muNat 4) (muNegP (muScaleP 2 tbMagMr))
        (⟨⟨⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩⟩) (⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 12⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨.r2, .p1⟩, ⟨.r4, .p8⟩, ⟨.r4, .p7⟩, ⟨.r2, .p4⟩, ⟨.r0, .p7⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        (hMT.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        hedg.1 hedg.2.2 rfl
  | Or.inr (Or.inr hEac) =>
    let hedg := eval_branchB_edges4_kz2 F hEac hEab hEbc
    match hsgn with
    | Or.inl ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (muNat 4) (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (muScaleP 2 tbMagMr) (muNegP (muNat 4)) (muScaleP 2 tbMagMr)
        (⟨⟨⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩⟩) (⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨12, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩⟩) (⟨⟨.r1, .p11⟩, ⟨.r3, .p4⟩, ⟨.r3, .p5⟩, ⟨.r1, .p8⟩, ⟨.r0, .p5⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        hedg.1 hedg.2.2 rfl
    | Or.inr ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (muNat 4) (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (muNegP (muScaleP 2 tbMagMr)) (muNat 4) (muNegP (muScaleP 2 tbMagMr))
        (⟨⟨⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩⟩) (⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨12, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩⟩) (⟨⟨.r2, .p9⟩, ⟨.r4, .p0⟩, ⟨.r4, .p7⟩, ⟨.r2, .p0⟩, ⟨.r0, .p11⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        (hMT.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        hedg.1 hedg.2.2 rfl

theorem branch_b_arm4 {R : Type} (F : OrderedF6Field R)
    {v : Vec6 (ComplexOver R)} {m0 m1 m2 t0 t1 t2 : R} {A B C : ComplexOver R}
    (hv0 : v.x0 = cOne F)
    (hm0_ne : m0 ≠ F.zero) (hm1_ne : m1 ≠ F.zero) (hm2_ne : m2 ≠ F.zero)
    (hm1_pos : F.Pos m1)
    (hw0 : cScale F (rNat F 2) (cAdd F v.x0 v.x3) = ⟨m0, t0⟩)
    (hw1 : cScale F m0 (cAdd F v.x1 v.x4) = cMul F (cAdd F v.x0 v.x3) (cConj F A))
    (hw2 : cScale F m0 (cAdd F v.x2 v.x5) = cMul F (cAdd F v.x0 v.x3) C)
    (hz0 : cScale F m0 (cSub F v.x0 v.x3) = cMul F ⟨F.zero, F.neg t0⟩ (cAdd F v.x0 v.x3))
    (hz1 : cScale F m1 (cSub F v.x1 v.x4) = cMul F ⟨F.zero, F.neg t1⟩ (cAdd F v.x1 v.x4))
    (hz2 : cScale F m2 (cSub F v.x2 v.x5) = cMul F ⟨F.zero, F.neg t2⟩ (cAdd F v.x2 v.x5))
    (ht02 : F.mul t0 t0 = F.mul m0 (rSub F (rNat F 4) m0))
    (ht12 : F.mul t1 t1 = F.mul m1 (rSub F (rNat F 4) m1))
    (ht22 : F.mul t2 t2 = F.mul m2 (rSub F (rNat F 4) m2))
    (hN_A : cNormSq F A = F.mul m0 m1)
    (hN_B : cNormSq F B = F.mul m1 m2)
    (hN_C : cNormSq F C = F.mul m2 m0)
    (hABC_sum : cAdd F (cAdd F A B) C = cZero F)
    (hABC_prod : cMul F (cMul F A B) C = cReal F (F.mul (F.mul m0 m1) m2))
    (hABC_lin : cAdd F (cAdd F (cScale F (F.mul m2 (F.mul t0 t1)) A)
                               (cScale F (F.mul m0 (F.mul t1 t2)) B))
                       (cScale F (F.mul m1 (F.mul t2 t0)) C) = cZero F)
    (him_C_B : (cMul F C (cConj F B)).im = F.zero)
    (hma_eq : m2 = rNat F 2)
    (hmb_eq : m0 = rSub F (rNat F 2) (deltaR F))
    (hmc_eq : m1 = F.add (rNat F 2) (deltaR F)) :
    ∃ code : Code5, Mem code codes48 ∧ v = embedCode F code := by
  have hlin_p : cAdd F (cAdd F (cScale F (F.mul m1 (F.mul t2 t0)) C)
                               (cScale F (F.mul m2 (F.mul t0 t1)) A))
                       (cScale F (F.mul m0 (F.mul t1 t2)) B) = cZero F := by
    exact ((perm3_cAdd F (cScale F (F.mul m2 (F.mul t0 t1)) A) (cScale F (F.mul m0 (F.mul t1 t2)) B) (cScale F (F.mul m1 (F.mul t2 t0)) C)).2.2.2.1.trans hABC_lin)
  have ⟨hEab, hEbc, hkz, hsgn⟩ := branch_b_abstract_solve F hm1_pos hma_eq hmb_eq hmc_eq
    ht22 ht02 ht12 hN_C hN_A (hN_B.trans (F.mul_comm _ _))
    ((perm3_cAdd F A B C).2.2.1.trans hABC_sum) (((perm3_cMul F A B C).2.2.1.trans hABC_prod).trans (congrArg (cReal F) (perm3_rMul F m0 m1 m2).2.2.2.2.1)) him_C_B hlin_p
  have hMT := eval_branchB_M_T F
  have hM0 := hMT.2.1.trans (congrArg (F.mul (rNat F 2)) hmb_eq.symm)
  have hM1 := hMT.2.2.1.trans (congrArg (F.mul (rNat F 2)) hmc_eq.symm)
  have hM2 := hMT.1.trans (congrArg (F.mul (rNat F 2)) hma_eq.symm)
  exact match hkz with
  | Or.inl hEac =>
    let hedg := eval_branchB_edges4_kz0 F hEac hEab hEbc
    match hsgn with
    | Or.inl ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (muNat 4) (muScaleP 2 tbMagMr) (muScaleP 2 tbMagMr) (muNegP (muNat 4))
        (⟨⟨⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨0, 4⟩, ⟨0, 4⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨.r4, .p4⟩, ⟨.r2, .p5⟩, ⟨.r4, .p1⟩, ⟨.r0, .p9⟩, ⟨.r2, .p2⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        hedg.2.2 hedg.2.1 rfl
    | Or.inr ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (muNat 4) (muNegP (muScaleP 2 tbMagMr)) (muNegP (muScaleP 2 tbMagMr)) (muNat 4)
        (⟨⟨⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨0, 4⟩, ⟨0, 4⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨.r3, .p8⟩, ⟨.r1, .p7⟩, ⟨.r3, .p11⟩, ⟨.r0, .p3⟩, ⟨.r1, .p10⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        (hMT.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        hedg.2.2 hedg.2.1 rfl
  | Or.inr (Or.inl hEac) =>
    let hedg := eval_branchB_edges4_kz1 F hEac hEab hEbc
    match hsgn with
    | Or.inl ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (muNat 4) (muScaleP 2 tbMagMr) (muScaleP 2 tbMagMr) (muNegP (muNat 4))
        (⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 12⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩⟩) (⟨⟨.r4, .p0⟩, ⟨.r2, .p9⟩, ⟨.r4, .p1⟩, ⟨.r0, .p5⟩, ⟨.r2, .p6⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        hedg.2.2 hedg.2.1 rfl
    | Or.inr ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (muNat 4) (muNegP (muScaleP 2 tbMagMr)) (muNegP (muScaleP 2 tbMagMr)) (muNat 4)
        (⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 12⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩⟩) (⟨⟨.r3, .p4⟩, ⟨.r1, .p11⟩, ⟨.r3, .p11⟩, ⟨.r0, .p11⟩, ⟨.r1, .p2⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        (hMT.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        hedg.2.2 hedg.2.1 rfl
  | Or.inr (Or.inr hEac) =>
    let hedg := eval_branchB_edges4_kz2 F hEac hEab hEbc
    match hsgn with
    | Or.inl ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (muNat 4) (muScaleP 2 tbMagMr) (muScaleP 2 tbMagMr) (muNegP (muNat 4))
        (⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨12, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩⟩) (⟨⟨.r4, .p8⟩, ⟨.r2, .p1⟩, ⟨.r4, .p1⟩, ⟨.r0, .p1⟩, ⟨.r2, .p10⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        hedg.2.2 hedg.2.1 rfl
    | Or.inr ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (muNat 4) (muNegP (muScaleP 2 tbMagMr)) (muNegP (muScaleP 2 tbMagMr)) (muNat 4)
        (⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨12, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩⟩) (⟨⟨.r3, .p0⟩, ⟨.r1, .p3⟩, ⟨.r3, .p11⟩, ⟨.r0, .p7⟩, ⟨.r1, .p6⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        (hMT.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        hedg.2.2 hedg.2.1 rfl

theorem branch_b_arm5 {R : Type} (F : OrderedF6Field R)
    {v : Vec6 (ComplexOver R)} {m0 m1 m2 t0 t1 t2 : R} {A B C : ComplexOver R}
    (hv0 : v.x0 = cOne F)
    (hm0_ne : m0 ≠ F.zero) (hm1_ne : m1 ≠ F.zero) (hm2_ne : m2 ≠ F.zero)
    (hm0_pos : F.Pos m0)
    (hw0 : cScale F (rNat F 2) (cAdd F v.x0 v.x3) = ⟨m0, t0⟩)
    (hw1 : cScale F m0 (cAdd F v.x1 v.x4) = cMul F (cAdd F v.x0 v.x3) (cConj F A))
    (hw2 : cScale F m0 (cAdd F v.x2 v.x5) = cMul F (cAdd F v.x0 v.x3) C)
    (hz0 : cScale F m0 (cSub F v.x0 v.x3) = cMul F ⟨F.zero, F.neg t0⟩ (cAdd F v.x0 v.x3))
    (hz1 : cScale F m1 (cSub F v.x1 v.x4) = cMul F ⟨F.zero, F.neg t1⟩ (cAdd F v.x1 v.x4))
    (hz2 : cScale F m2 (cSub F v.x2 v.x5) = cMul F ⟨F.zero, F.neg t2⟩ (cAdd F v.x2 v.x5))
    (ht02 : F.mul t0 t0 = F.mul m0 (rSub F (rNat F 4) m0))
    (ht12 : F.mul t1 t1 = F.mul m1 (rSub F (rNat F 4) m1))
    (ht22 : F.mul t2 t2 = F.mul m2 (rSub F (rNat F 4) m2))
    (hN_A : cNormSq F A = F.mul m0 m1)
    (hN_B : cNormSq F B = F.mul m1 m2)
    (hN_C : cNormSq F C = F.mul m2 m0)
    (hABC_sum : cAdd F (cAdd F A B) C = cZero F)
    (hABC_prod : cMul F (cMul F A B) C = cReal F (F.mul (F.mul m0 m1) m2))
    (hABC_lin : cAdd F (cAdd F (cScale F (F.mul m2 (F.mul t0 t1)) A)
                               (cScale F (F.mul m0 (F.mul t1 t2)) B))
                       (cScale F (F.mul m1 (F.mul t2 t0)) C) = cZero F)
    (him_B_C : (cMul F B (cConj F C)).im = F.zero)
    (hma_eq : m2 = rNat F 2)
    (hmb_eq : m1 = rSub F (rNat F 2) (deltaR F))
    (hmc_eq : m0 = F.add (rNat F 2) (deltaR F)) :
    ∃ code : Code5, Mem code codes48 ∧ v = embedCode F code := by
  have hlin_p : cAdd F (cAdd F (cScale F (F.mul m0 (F.mul t2 t1)) B)
                               (cScale F (F.mul m2 (F.mul t1 t0)) A))
                       (cScale F (F.mul m1 (F.mul t0 t2)) C) = cZero F := by
    rw [congrArg (fun x => cScale F (F.mul m0 x) B) (F.mul_comm t2 t1), congrArg (fun x => cScale F (F.mul m2 x) A) (F.mul_comm t1 t0), congrArg (fun x => cScale F (F.mul m1 x) C) (F.mul_comm t0 t2)]; exact ((perm3_cAdd F (cScale F (F.mul m2 (F.mul t0 t1)) A) (cScale F (F.mul m0 (F.mul t1 t2)) B) (cScale F (F.mul m1 (F.mul t2 t0)) C)).2.1.trans hABC_lin)
  have ⟨hEab, hEbc, hkz, hsgn⟩ := branch_b_abstract_solve F hm0_pos hma_eq hmb_eq hmc_eq
    ht22 ht12 ht02 (hN_B.trans (F.mul_comm _ _)) (hN_A.trans (F.mul_comm _ _)) hN_C
    ((perm3_cAdd F A B C).2.2.2.2.trans hABC_sum) (((perm3_cMul F A B C).2.2.2.2.trans hABC_prod).trans (congrArg (cReal F) (perm3_rMul F m0 m1 m2).2.2.2.2.2)) him_B_C hlin_p
  have hMT := eval_branchB_M_T F
  have hM0 := hMT.2.2.1.trans (congrArg (F.mul (rNat F 2)) hmc_eq.symm)
  have hM1 := hMT.2.1.trans (congrArg (F.mul (rNat F 2)) hmb_eq.symm)
  have hM2 := hMT.1.trans (congrArg (F.mul (rNat F 2)) hma_eq.symm)
  exact match hkz with
  | Or.inl hEac =>
    let hedg := eval_branchB_edges4_kz0 F hEac hEab hEbc
    match hsgn with
    | Or.inl ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (muNat 4) (muScaleP 2 tbMagMr) (muScaleP 2 tbMagMr) (muNegP (muNat 4))
        (⟨⟨⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨0, 4⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨.r3, .p8⟩, ⟨.r1, .p7⟩, ⟨.r3, .p5⟩, ⟨.r0, .p9⟩, ⟨.r1, .p4⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        hedg.2.2 hedg.1 rfl
    | Or.inr ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (muNat 4) (muNegP (muScaleP 2 tbMagMr)) (muNegP (muScaleP 2 tbMagMr)) (muNat 4)
        (⟨⟨⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨0, 4⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨.r4, .p4⟩, ⟨.r2, .p5⟩, ⟨.r4, .p7⟩, ⟨.r0, .p3⟩, ⟨.r2, .p8⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        (hMT.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        hedg.2.2 hedg.1 rfl
  | Or.inr (Or.inl hEac) =>
    let hedg := eval_branchB_edges4_kz1 F hEac hEab hEbc
    match hsgn with
    | Or.inl ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (muNat 4) (muScaleP 2 tbMagMr) (muScaleP 2 tbMagMr) (muNegP (muNat 4))
        (⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 12⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩⟩) (⟨⟨.r3, .p4⟩, ⟨.r1, .p11⟩, ⟨.r3, .p5⟩, ⟨.r0, .p5⟩, ⟨.r1, .p8⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        hedg.2.2 hedg.1 rfl
    | Or.inr ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (muNat 4) (muNegP (muScaleP 2 tbMagMr)) (muNegP (muScaleP 2 tbMagMr)) (muNat 4)
        (⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 12⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩⟩) (⟨⟨.r4, .p0⟩, ⟨.r2, .p9⟩, ⟨.r4, .p7⟩, ⟨.r0, .p11⟩, ⟨.r2, .p0⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        (hMT.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        hedg.2.2 hedg.1 rfl
  | Or.inr (Or.inr hEac) =>
    let hedg := eval_branchB_edges4_kz2 F hEac hEab hEbc
    match hsgn with
    | Or.inl ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (muNat 4) (muScaleP 2 tbMagMr) (muScaleP 2 tbMagMr) (muNegP (muNat 4))
        (⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨12, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩⟩) (⟨⟨.r3, .p0⟩, ⟨.r1, .p3⟩, ⟨.r3, .p5⟩, ⟨.r0, .p1⟩, ⟨.r1, .p0⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        (hMT.2.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        (hMT.2.2.2.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        hedg.2.2 hedg.1 rfl
    | Or.inr ⟨hta_eq, htb_eq, htc_eq⟩ =>
      recover_vec_from_invariants F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2
        (⟨⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩) (⟨⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩) (muNat 4) (muNegP (muScaleP 2 tbMagMr)) (muNegP (muScaleP 2 tbMagMr)) (muNat 4)
        (⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨12, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩⟩) (⟨⟨⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩⟩) (⟨⟨.r4, .p8⟩, ⟨.r2, .p1⟩, ⟨.r4, .p7⟩, ⟨.r0, .p7⟩, ⟨.r2, .p4⟩⟩) (memCodesN_sound rfl)
        hM0 hM1 hM2
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htc_eq.symm))
        (hMT.2.2.2.2.2.trans (congrArg (F.mul (rNat F 2)) htb_eq.symm))
        (hMT.1.trans (congrArg (F.mul (rNat F 2)) hta_eq.symm))
        hedg.2.2 hedg.1 rfl

theorem regroup6_cAdd {R : Type} (F : OrderedF6Field R) (a0 a1 a2 b0 b1 b2 : ComplexOver R) :
    cAdd F (cAdd F (cAdd F (cAdd F (cAdd F a0 a1) a2) b0) b1) b2 =
    cAdd F (cAdd F (cAdd F a0 b0) (cAdd F a1 b1)) (cAdd F a2 b2) :=
  cExt (sPoly_eq F [a0.re, a1.re, a2.re, b0.re, b1.re, b2.re]
         (.add (.add (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.var 5))
         (.add (.add (.add (.var 0) (.var 3)) (.add (.var 1) (.var 4))) (.add (.var 2) (.var 5))) rfl)
       (sPoly_eq F [a0.im, a1.im, a2.im, b0.im, b1.im, b2.im]
         (.add (.add (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.var 5))
         (.add (.add (.add (.var 0) (.var 3)) (.add (.var 1) (.var 4))) (.add (.var 2) (.var 5))) rfl)

theorem fourSymH1_conj_consts {R : Type} (F : OrderedF6Field R) :
    cConj F (evalMc F ⟨⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) = cReal F (rNat F 4) ∧
    cConj F (evalMc F ⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩) = cNeg F (cReal F (rNat F 4)) ∧
    cConj F (evalMc F ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩) = evalMc F (mcConjP omega4Mc) ∧
    cConj F (evalMc F ⟨⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩) = evalMc F omega4Mc ∧
    cConj F (evalMc F ⟨⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩) = cNeg F (evalMc F (mcConjP omega4Mc)) ∧
    cConj F (evalMc F ⟨⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩) = cNeg F (evalMc F omega4Mc) := by
  refine ⟨?_, ?_, (evalMc_conj F omega4Mc).symm, ?_, ?_, ?_⟩
  · rw [← evalMc_conj]; exact (evalMc_eq F (mcEqN_sound rfl)).trans (evalMc_nat F 4)
  · rw [← evalMc_conj, ← evalMc_nat]
    exact cExt (sPoly_eq F [] (.muCst (mcConjP ⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩).re) (.neg (.muCst (mcNat 4).re)) rfl)
               (sPoly_eq F [] (.muCst (mcConjP ⟨⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩).im) (.neg (.muCst (mcNat 4).im)) rfl)
  · rw [← evalMc_conj]; exact evalMc_eq F (mcEqN_sound rfl)
  · rw [← evalMc_conj]
    exact cExt (sPoly_eq F [] (.muCst (mcConjP ⟨⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩).re) (.neg (.muCst (mcConjP omega4Mc).re)) rfl)
               (sPoly_eq F [] (.muCst (mcConjP ⟨⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩⟩).im) (.neg (.muCst (mcConjP omega4Mc).im)) rfl)
  · rw [← evalMc_conj]
    exact cExt (sPoly_eq F [] (.muCst (mcConjP ⟨⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩).re) (.neg (.muCst omega4Mc.re)) rfl)
               (sPoly_eq F [] (.muCst (mcConjP ⟨⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩⟩).im) (.neg (.muCst omega4Mc.im)) rfl)

theorem fourSymH1_col_plus {R : Type} (F : OrderedF6Field R) (v : Vec6 (ComplexOver R)) :
    let w0 := cAdd F v.x0 v.x3; let w1 := cAdd F v.x1 v.x4; let w2 := cAdd F v.x2 v.x5
    inner6 (complexOps F) (matCol6 (evalMat6 F fourSymH1Mc) .f0) v =
      cAdd F (cAdd F (cScale F (rNat F 4) w0) (cScale F (rNat F 4) w1)) (cScale F (rNat F 4) w2) ∧
    inner6 (complexOps F) (matCol6 (evalMat6 F fourSymH1Mc) .f1) v =
      cAdd F (cAdd F (cScale F (rNat F 4) w0) (cMul F (evalMc F (mcConjP omega4Mc)) w1)) (cMul F (evalMc F omega4Mc) w2) ∧
    inner6 (complexOps F) (matCol6 (evalMat6 F fourSymH1Mc) .f2) v =
      cAdd F (cAdd F (cScale F (rNat F 4) w0) (cMul F (evalMc F omega4Mc) w1)) (cMul F (evalMc F (mcConjP omega4Mc)) w2) := by
  dsimp only
  let w0 := cAdd F v.x0 v.x3; let w1 := cAdd F v.x1 v.x4; let w2 := cAdd F v.x2 v.x5
  have ⟨hc4, _, hcw1, hcw2, _, _⟩ := fourSymH1_conj_consts F
  have lin_plus : ∀ (c0 c1 c2 : ComplexOver R),
      cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cZero F) (cMul F c0 v.x0)) (cMul F c1 v.x1)) (cMul F c2 v.x2))
                             (cMul F c0 v.x3)) (cMul F c1 v.x4)) (cMul F c2 v.x5) =
      cAdd F (cAdd F (cMul F c0 w0) (cMul F c1 w1)) (cMul F c2 w2) := fun c0 c1 c2 => by
    rw [cZero_add, regroup6_cAdd, ← cLeft_distrib, ← cLeft_distrib, ← cLeft_distrib]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [matCol6, evalMat6, evalVec6, fourSymH1Mc, inner6, complexOps]
    rw [hc4, cScale_eq_mul F (rNat F 4), cScale_eq_mul F (rNat F 4), cScale_eq_mul F (rNat F 4)]
    exact lin_plus (cReal F (rNat F 4)) (cReal F (rNat F 4)) (cReal F (rNat F 4))
  · dsimp only [matCol6, evalMat6, evalVec6, fourSymH1Mc, inner6, complexOps]
    rw [hc4, hcw1, hcw2, cScale_eq_mul F (rNat F 4)]
    exact lin_plus (cReal F (rNat F 4)) (evalMc F (mcConjP omega4Mc)) (evalMc F omega4Mc)
  · dsimp only [matCol6, evalMat6, evalVec6, fourSymH1Mc, inner6, complexOps]
    rw [hc4, hcw2, hcw1, cScale_eq_mul F (rNat F 4)]
    exact lin_plus (cReal F (rNat F 4)) (evalMc F omega4Mc) (evalMc F (mcConjP omega4Mc))

theorem fourSymH1_col_minus {R : Type} (F : OrderedF6Field R) (v : Vec6 (ComplexOver R)) :
    let z0 := cSub F v.x0 v.x3; let z1 := cSub F v.x1 v.x4; let z2 := cSub F v.x2 v.x5
    inner6 (complexOps F) (matCol6 (evalMat6 F fourSymH1Mc) .f3) v =
      cAdd F (cAdd F (cScale F (rNat F 4) z0) (cScale F (rNat F 4) z1)) (cScale F (rNat F 4) z2) ∧
    inner6 (complexOps F) (matCol6 (evalMat6 F fourSymH1Mc) .f4) v =
      cAdd F (cAdd F (cScale F (rNat F 4) z0) (cMul F (evalMc F (mcConjP omega4Mc)) z1)) (cMul F (evalMc F omega4Mc) z2) ∧
    inner6 (complexOps F) (matCol6 (evalMat6 F fourSymH1Mc) .f5) v =
      cAdd F (cAdd F (cScale F (rNat F 4) z0) (cMul F (evalMc F omega4Mc) z1)) (cMul F (evalMc F (mcConjP omega4Mc)) z2) := by
  dsimp only
  let z0 := cSub F v.x0 v.x3; let z1 := cSub F v.x1 v.x4; let z2 := cSub F v.x2 v.x5
  have ⟨hc4, hcm4, hcw1, hcw2, hcnw1, hcnw2⟩ := fourSymH1_conj_consts F
  have hneg_mul : ∀ (c x y : ComplexOver R),
      cAdd F (cMul F c x) (cMul F (cNeg F c) y) = cMul F c (cSub F x y) := fun c x y =>
    cExt (sPoly_eq F [c.re, c.im, x.re, x.im, y.re, y.im]
           (.add (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
                 (.sub (.mul (.neg (.var 0)) (.var 4)) (.mul (.neg (.var 1)) (.var 5))))
           (.sub (.mul (.var 0) (.sub (.var 2) (.var 4))) (.mul (.var 1) (.sub (.var 3) (.var 5)))) rfl)
         (sPoly_eq F [c.re, c.im, x.re, x.im, y.re, y.im]
           (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
                 (.add (.mul (.neg (.var 0)) (.var 5)) (.mul (.neg (.var 1)) (.var 4))))
           (.add (.mul (.var 0) (.sub (.var 3) (.var 5))) (.mul (.var 1) (.sub (.var 2) (.var 4)))) rfl)
  have lin_minus : ∀ (c0 c1 c2 d0 d1 d2 : ComplexOver R),
      d0 = cNeg F c0 → d1 = cNeg F c1 → d2 = cNeg F c2 →
      cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cZero F) (cMul F c0 v.x0)) (cMul F c1 v.x1)) (cMul F c2 v.x2))
                             (cMul F d0 v.x3)) (cMul F d1 v.x4)) (cMul F d2 v.x5) =
      cAdd F (cAdd F (cMul F c0 z0) (cMul F c1 z1)) (cMul F c2 z2) := fun c0 c1 c2 d0 d1 d2 hd0 hd1 hd2 => by
    rw [hd0, hd1, hd2, cZero_add, regroup6_cAdd, hneg_mul, hneg_mul, hneg_mul]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [matCol6, evalMat6, evalVec6, fourSymH1Mc, inner6, complexOps]
    rw [hc4, hcm4, cScale_eq_mul F (rNat F 4), cScale_eq_mul F (rNat F 4), cScale_eq_mul F (rNat F 4)]
    exact lin_minus (cReal F (rNat F 4)) (cReal F (rNat F 4)) (cReal F (rNat F 4)) _ _ _ rfl rfl rfl
  · dsimp only [matCol6, evalMat6, evalVec6, fourSymH1Mc, inner6, complexOps]
    rw [hc4, hcw1, hcw2, hcm4, hcnw1, hcnw2, cScale_eq_mul F (rNat F 4)]
    exact lin_minus (cReal F (rNat F 4)) (evalMc F (mcConjP omega4Mc)) (evalMc F omega4Mc) _ _ _ rfl rfl rfl
  · dsimp only [matCol6, evalMat6, evalVec6, fourSymH1Mc, inner6, complexOps]
    rw [hc4, hcw2, hcw1, hcm4, hcnw2, hcnw1, cScale_eq_mul F (rNat F 4)]
    exact lin_minus (cReal F (rNat F 4)) (evalMc F omega4Mc) (evalMc F (mcConjP omega4Mc)) _ _ _ rfl rfl rfl

theorem fourSymH1_col_decomp {R : Type} (F : OrderedF6Field R) (v : Vec6 (ComplexOver R)) :
    let w0 := cAdd F v.x0 v.x3; let w1 := cAdd F v.x1 v.x4; let w2 := cAdd F v.x2 v.x5
    let z0 := cSub F v.x0 v.x3; let z1 := cSub F v.x1 v.x4; let z2 := cSub F v.x2 v.x5
    inner6 (complexOps F) (matCol6 (evalMat6 F fourSymH1Mc) .f0) v =
      cAdd F (cAdd F (cScale F (rNat F 4) w0) (cScale F (rNat F 4) w1)) (cScale F (rNat F 4) w2) ∧
    inner6 (complexOps F) (matCol6 (evalMat6 F fourSymH1Mc) .f1) v =
      cAdd F (cAdd F (cScale F (rNat F 4) w0) (cMul F (evalMc F (mcConjP omega4Mc)) w1)) (cMul F (evalMc F omega4Mc) w2) ∧
    inner6 (complexOps F) (matCol6 (evalMat6 F fourSymH1Mc) .f2) v =
      cAdd F (cAdd F (cScale F (rNat F 4) w0) (cMul F (evalMc F omega4Mc) w1)) (cMul F (evalMc F (mcConjP omega4Mc)) w2) ∧
    inner6 (complexOps F) (matCol6 (evalMat6 F fourSymH1Mc) .f3) v =
      cAdd F (cAdd F (cScale F (rNat F 4) z0) (cScale F (rNat F 4) z1)) (cScale F (rNat F 4) z2) ∧
    inner6 (complexOps F) (matCol6 (evalMat6 F fourSymH1Mc) .f4) v =
      cAdd F (cAdd F (cScale F (rNat F 4) z0) (cMul F (evalMc F (mcConjP omega4Mc)) z1)) (cMul F (evalMc F omega4Mc) z2) ∧
    inner6 (complexOps F) (matCol6 (evalMat6 F fourSymH1Mc) .f5) v =
      cAdd F (cAdd F (cScale F (rNat F 4) z0) (cMul F (evalMc F omega4Mc) z1)) (cMul F (evalMc F (mcConjP omega4Mc)) z2) :=
  let hp := fourSymH1_col_plus F v
  let hm := fourSymH1_col_minus F v
  ⟨hp.1, hp.2.1, hp.2.2, hm.1, hm.2.1, hm.2.2⟩

theorem noncollinear_lin_zero {R : Type} (F : OrderedF6Field R)
    {A B C : ComplexOver R} {cA cB cC : R}
    (hsum : cAdd F (cAdd F A B) C = cZero F)
    (hlin : cAdd F (cAdd F (cScale F cA A) (cScale F cB B)) (cScale F cC C) = cZero F)
    (him_ne : (cMul F A (cConj F B)).im ≠ F.zero) :
    rSub F cA cC = F.zero ∧ rSub F cB cC = F.zero := by
  have hC_neg : C = cNeg F (cAdd F A B) :=
    cExt (rNeg_unique F (congrArg ComplexOver.re hsum))
         (rNeg_unique F (congrArg ComplexOver.im hsum))
  have hpq : cAdd F (cScale F (rSub F cA cC) A) (cScale F (rSub F cB cC) B) = cZero F := by
    have hid : cAdd F (cScale F (rSub F cA cC) A) (cScale F (rSub F cB cC) B) =
               cAdd F (cAdd F (cScale F cA A) (cScale F cB B)) (cScale F cC (cNeg F (cAdd F A B))) :=
      cExt (sPoly_eq F [cA, cB, cC, A.re, B.re]
             (.add (.mul (.sub (.var 0) (.var 2)) (.var 3)) (.mul (.sub (.var 1) (.var 2)) (.var 4)))
             (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.neg (.add (.var 3) (.var 4))))) rfl)
           (sPoly_eq F [cA, cB, cC, A.im, B.im]
             (.add (.mul (.sub (.var 0) (.var 2)) (.var 3)) (.mul (.sub (.var 1) (.var 2)) (.var 4)))
             (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.neg (.add (.var 3) (.var 4))))) rfl)
    rw [← hC_neg, hlin] at hid; exact hid
  refine ⟨?_, ?_⟩
  · have hm := congrArg (fun z => (cMul F z (cConj F B)).im) hpq
    rw [cZero_mul] at hm; dsimp only [cZero] at hm
    have hid : (cMul F (cAdd F (cScale F (rSub F cA cC) A) (cScale F (rSub F cB cC) B)) (cConj F B)).im =
               F.mul (rSub F cA cC) (cMul F A (cConj F B)).im :=
      sPoly_eq F [rSub F cA cC, rSub F cB cC, A.re, A.im, B.re, B.im]
        (.add (.mul (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 4))) (.neg (.var 5)))
              (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 5))) (.var 4)))
        (.mul (.var 0) (.add (.mul (.var 2) (.neg (.var 5))) (.mul (.var 3) (.var 4)))) rfl
    rw [hid] at hm
    match rMul_eq_zero F hm with
    | Or.inl h1 => exact h1
    | Or.inr h2 => exact False.elim (him_ne h2)
  · have hm := congrArg (fun z => (cMul F z (cConj F A)).im) hpq
    rw [cZero_mul] at hm; dsimp only [cZero] at hm
    have hid : (cMul F (cAdd F (cScale F (rSub F cA cC) A) (cScale F (rSub F cB cC) B)) (cConj F A)).im =
               F.neg (F.mul (rSub F cB cC) (cMul F A (cConj F B)).im) :=
      sPoly_eq F [rSub F cA cC, rSub F cB cC, A.re, A.im, B.re, B.im]
        (.add (.mul (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 4))) (.neg (.var 3)))
              (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 5))) (.var 2)))
        (.neg (.mul (.var 1) (.add (.mul (.var 2) (.neg (.var 5))) (.mul (.var 3) (.var 4))))) rfl
    rw [hid] at hm
    have hm' : F.mul (rSub F cB cC) (cMul F A (cConj F B)).im = F.zero := by
      have h1 := congrArg F.neg hm; rw [rNeg_neg, rNeg_zero] at h1; exact h1
    match rMul_eq_zero F hm' with
    | Or.inl h1 => exact h1
    | Or.inr h2 => exact False.elim (him_ne h2)

theorem eq_m_of_hadamard_ratio {R : Type} (F : OrderedF6Field R)
    {ma mb ta tb : R} (hma_ne : ma ≠ F.zero) (hmb_ne : mb ≠ F.zero)
    (hta : F.mul ta ta = F.mul ma (rSub F (rNat F 4) ma))
    (htb : F.mul tb tb = F.mul mb (rSub F (rNat F 4) mb))
    (hmt : F.mul ma tb = F.mul mb ta) : ma = mb := by
  have hsq := congrArg (fun x => F.mul x x) hmt
  have sq_prod : ∀ x y : R, F.mul (F.mul x y) (F.mul x y) = F.mul (F.mul x x) (F.mul y y) := fun x y =>
    sPoly_eq F [x, y] (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) rfl
  rw [sq_prod ma tb, sq_prod mb ta, hta, htb] at hsq
  have hdiff : F.mul (F.mul (rNat F 4) (F.mul ma mb)) (rSub F ma mb) = F.zero := by
    have hid : F.mul (F.mul (rNat F 4) (F.mul ma mb)) (rSub F ma mb) =
               rSub F (F.mul (F.mul ma ma) (F.mul mb (rSub F (rNat F 4) mb)))
                      (F.mul (F.mul mb mb) (F.mul ma (rSub F (rNat F 4) ma))) :=
      sPoly_eq F [ma, mb]
        (.mul (.mul (.nat 4) (.mul (.var 0) (.var 1))) (.sub (.var 0) (.var 1)))
        (.sub (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.sub (.nat 4) (.var 1))))
              (.mul (.mul (.var 1) (.var 1)) (.mul (.var 0) (.sub (.nat 4) (.var 0))))) rfl
    rw [hsq, rSub_self] at hid; exact hid
  match rMul_eq_zero F hdiff with
  | Or.inl hbad => exact False.elim (rMul_ne_zero F (rNat_succ_ne_zero F 3) (rMul_ne_zero F hma_ne hmb_ne) hbad)
  | Or.inr hsub => exact (rSub_eq_zero_iff F).mp hsub

theorem vieta_quad_of_norm4 {R : Type} (F : OrderedF6Field R)
    {A B C : ComplexOver R}
    (hsum : cAdd F (cAdd F A B) C = cZero F)
    (hNA : cNormSq F A = rNat F 4)
    (hNB : cNormSq F B = rNat F 4)
    (hNC : cNormSq F C = rNat F 4) :
    cAdd F (cAdd F (cMul F A B) (cMul F B C)) (cMul F C A) = cZero F := by
  have hconj := congrArg (cConj F) hsum
  rw [cConj_add, cConj_add, cConj_zero] at hconj
  have hmul := congrArg (fun z => cMul F z (cMul F (cMul F A B) C)) hconj
  rw [cZero_mul, cRight_distrib, cRight_distrib] at hmul
  have hAA : cMul F (cConj F A) A = cReal F (rNat F 4) := by rw [cMul_comm, cMul_conj_self, hNA]
  have hBB : cMul F (cConj F B) B = cReal F (rNat F 4) := by rw [cMul_comm, cMul_conj_self, hNB]
  have hCC : cMul F (cConj F C) C = cReal F (rNat F 4) := by rw [cMul_comm, cMul_conj_self, hNC]
  have tA : cMul F (cConj F A) (cMul F (cMul F A B) C) = cScale F (rNat F 4) (cMul F B C) := by
    rw [← cMul_assoc F (cConj F A) (cMul F A B) C, ← cMul_assoc F (cConj F A) A B, hAA, cMul_assoc, ← cScale_eq_mul]
  have tB : cMul F (cConj F B) (cMul F (cMul F A B) C) = cScale F (rNat F 4) (cMul F C A) := by
    rw [cMul_comm F A B, ← cMul_assoc F (cConj F B) (cMul F B A) C, ← cMul_assoc F (cConj F B) B A,
        hBB, cMul_assoc, cMul_comm F A C, ← cScale_eq_mul]
  have tC : cMul F (cConj F C) (cMul F (cMul F A B) C) = cScale F (rNat F 4) (cMul F A B) := by
    rw [cMul_comm F (cMul F A B) C, ← cMul_assoc F (cConj F C) C (cMul F A B), hCC, ← cScale_eq_mul]
  rw [tA, tB, tC] at hmul
  apply cScale_cancel F (rNat_succ_ne_zero F 3)
  have h0 : cScale F (rNat F 4) (cZero F) = cZero F := by rw [cScale_eq_mul, cMul_zero]
  rw [h0, cScale_eq_mul, cLeft_distrib, cLeft_distrib, ← cScale_eq_mul, ← cScale_eq_mul, ← cScale_eq_mul,
      ← (perm3_cAdd F _ _ _).2.2.1]
  exact hmul

theorem branch_a_complete {R : Type} (F : OrderedF6Field R)
    {v : Vec6 (ComplexOver R)} {m0 m1 m2 t0 t1 t2 : R} {A B C : ComplexOver R}
    (hv0 : v.x0 = cOne F)
    (hm0_ne : m0 ≠ F.zero) (hm1_ne : m1 ≠ F.zero) (hm2_ne : m2 ≠ F.zero)
    (ht0_ne : t0 ≠ F.zero) (ht2_ne : t2 ≠ F.zero)
    (hw0 : cScale F (rNat F 2) (cAdd F v.x0 v.x3) = ⟨m0, t0⟩)
    (hw1 : cScale F m0 (cAdd F v.x1 v.x4) = cMul F (cAdd F v.x0 v.x3) (cConj F A))
    (hw2 : cScale F m0 (cAdd F v.x2 v.x5) = cMul F (cAdd F v.x0 v.x3) C)
    (hz0 : cScale F m0 (cSub F v.x0 v.x3) = cMul F ⟨F.zero, F.neg t0⟩ (cAdd F v.x0 v.x3))
    (hz1 : cScale F m1 (cSub F v.x1 v.x4) = cMul F ⟨F.zero, F.neg t1⟩ (cAdd F v.x1 v.x4))
    (hz2 : cScale F m2 (cSub F v.x2 v.x5) = cMul F ⟨F.zero, F.neg t2⟩ (cAdd F v.x2 v.x5))
    (ht02 : F.mul t0 t0 = F.mul m0 (rSub F (rNat F 4) m0))
    (ht12 : F.mul t1 t1 = F.mul m1 (rSub F (rNat F 4) m1))
    (ht22 : F.mul t2 t2 = F.mul m2 (rSub F (rNat F 4) m2))
    (hmsum : F.add (F.add m0 m1) m2 = rNat F 6)
    (hN_A : cNormSq F A = F.mul m0 m1)
    (hN_B : cNormSq F B = F.mul m1 m2)
    (hN_C : cNormSq F C = F.mul m2 m0)
    (hABC_sum : cAdd F (cAdd F A B) C = cZero F)
    (hABC_prod : cMul F (cMul F A B) C = cReal F (F.mul (F.mul m0 m1) m2))
    (hABC_lin : cAdd F (cAdd F (cScale F (F.mul m2 (F.mul t0 t1)) A)
                               (cScale F (F.mul m0 (F.mul t1 t2)) B))
                       (cScale F (F.mul m1 (F.mul t2 t0)) C) = cZero F)
    (him_ne : (cMul F A (cConj F B)).im ≠ F.zero) :
    ∃ code : Code5, Mem code codes48 ∧ v = embedCode F code := by
  have ⟨hp0, hq0⟩ := noncollinear_lin_zero F hABC_sum hABC_lin him_ne
  have hm2t1 : F.mul m2 t1 = F.mul m1 t2 := by
    apply rMul_left_cancel F ht0_ne
    have h1 := (rSub_eq_zero_iff F).mp hp0
    rw [rMul_left_comm F t0 m2 t1, h1, ← F.mul_assoc m1 t2 t0, F.mul_comm (F.mul m1 t2) t0]
  have hm0t1 : F.mul m0 t1 = F.mul m1 t0 := by
    apply rMul_left_cancel F ht2_ne
    have h1 := (rSub_eq_zero_iff F).mp hq0
    have hid1 : F.mul t2 (F.mul m0 t1) = F.mul m0 (F.mul t1 t2) :=
      sPoly_eq F [m0, t1, t2] (.mul (.var 2) (.mul (.var 0) (.var 1))) (.mul (.var 0) (.mul (.var 1) (.var 2))) rfl
    exact (hid1.trans h1).trans (rMul_left_comm F m1 t2 t0)
  have hm01 := eq_m_of_hadamard_ratio F hm0_ne hm1_ne ht02 ht12 hm0t1
  have hm21 := eq_m_of_hadamard_ratio F hm2_ne hm1_ne ht22 ht12 hm2t1
  have hm1 : m1 = rNat F 2 := by
    apply rMul_left_cancel F (rNat_succ_ne_zero F 2)
    have hsum' := hmsum; rw [hm01, hm21] at hsum'
    have hid : F.mul (rNat F 3) m1 = F.add (F.add m1 m1) m1 :=
      sPoly_eq F [m1] (.mul (.nat 3) (.var 0)) (.add (.add (.var 0) (.var 0)) (.var 0)) rfl
    rw [hid, hsum', ← rNat_mul]
  have hm0 : m0 = rNat F 2 := hm01.trans hm1
  have hm2 : m2 = rNat F 2 := hm21.trans hm1
  have h2ne := rNat_succ_ne_zero F 1
  have ht1 : t1 = t0 := rMul_left_cancel F h2ne (by have h := hm0t1; rw [hm0, hm1] at h; exact h)
  have ht2 : t2 = t0 := (rMul_left_cancel F h2ne (by have h := hm2t1; rw [hm2, hm1] at h; exact h)).symm.trans ht1
  have ht0_sq4 : F.mul t0 t0 = F.mul (rNat F 2) (rNat F 2) := by
    have h := ht02; rw [hm0] at h; rw [h]
    exact sPoly_eq F [] (.mul (.nat 2) (.sub (.nat 4) (.nat 2))) (.mul (.nat 2) (.nat 2)) rfl
  have hABC_2 := vieta_quad_of_norm4 F hABC_sum
    (by rw [hN_A, hm0, hm1, ← rNat_mul]) (by rw [hN_B, hm1, hm2, ← rNat_mul]) (by rw [hN_C, hm2, hm0, ← rNat_mul])
  have hABC_8 : cMul F (cMul F A B) C =
                cMul F (cMul F (cReal F (rNat F 2)) (cReal F (rNat F 2))) (cReal F (rNat F 2)) := by
    rw [hABC_prod, hm0, hm1, hm2, cReal_mul, cReal_mul]
  have hvieta := vieta_perm6 F hABC_sum hABC_2 hABC_8
  exact match rSq_eq_sq F ht0_sq4 with
  | Or.inr ht0 => branch_a_neg_leaves F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2 hm0 hm1 hm2 ht0 ht1 ht2 hvieta
  | Or.inl ht0 => branch_a_pos_leaves F hv0 hm0_ne hm1_ne hm2_ne hw0 hw1 hw2 hz0 hz1 hz2 hm0 hm1 hm2 ht0 ht1 ht2 hvieta

theorem collinear_all_pairs_and_dual {R : Type} (F : OrderedF6Field R)
    {m0 m1 m2 t0 t1 t2 : R} {A B C A' B' : ComplexOver R}
    (hm0_ne : m0 ≠ F.zero) (hm1_ne : m1 ≠ F.zero) (hm2_ne : m2 ≠ F.zero)
    (hABC_sum : cAdd F (cAdd F A B) C = cZero F)
    (hrelA' : cScale F (F.mul m0 m1) A' = cScale F (F.mul t0 t1) A)
    (hrelB' : cScale F (F.mul m1 m2) B' = cScale F (F.mul t1 t2) B)
    (him_A_B : (cMul F A (cConj F B)).im = F.zero) :
    (cMul F B (cConj F A)).im = F.zero ∧
    (cMul F C (cConj F B)).im = F.zero ∧
    (cMul F B (cConj F C)).im = F.zero ∧
    (cMul F A (cConj F C)).im = F.zero ∧
    (cMul F C (cConj F A)).im = F.zero ∧
    (cMul F A' (cConj F B')).im = F.zero := by
  have sym_im : ∀ {X Y : ComplexOver R}, (cMul F X (cConj F Y)).im = F.zero → (cMul F Y (cConj F X)).im = F.zero :=
    fun {X Y} h => by
      have hc : cConj F (cMul F X (cConj F Y)) = cMul F Y (cConj F X) := by rw [cConj_mul, cConj_conj, cMul_comm]
      have hi := congrArg ComplexOver.im hc
      change F.neg (cMul F X (cConj F Y)).im = (cMul F Y (cConj F X)).im at hi
      rw [h, rNeg_zero] at hi; exact hi.symm
  have him_B_A := sym_im him_A_B
  have him_C_B : (cMul F C (cConj F B)).im = F.zero := by
    have h1 := congrArg (fun t => (cMul F t (cConj F B)).im) hABC_sum
    rw [cZero_mul] at h1; dsimp only [cZero] at h1; rw [cRight_distrib, cRight_distrib] at h1
    change F.add (F.add (cMul F A (cConj F B)).im (cMul F B (cConj F B)).im) (cMul F C (cConj F B)).im = F.zero at h1
    have hBB0 : (cMul F B (cConj F B)).im = F.zero := by rw [cMul_conj_self]; rfl
    rw [him_A_B, hBB0, F.zero_add, F.zero_add] at h1; exact h1
  have him_B_C := sym_im him_C_B
  have him_A_C : (cMul F A (cConj F C)).im = F.zero := by
    have h1 := congrArg (fun t => (cMul F t (cConj F C)).im) hABC_sum
    rw [cZero_mul] at h1; dsimp only [cZero] at h1; rw [cRight_distrib, cRight_distrib] at h1
    change F.add (F.add (cMul F A (cConj F C)).im (cMul F B (cConj F C)).im) (cMul F C (cConj F C)).im = F.zero at h1
    have hCC0 : (cMul F C (cConj F C)).im = F.zero := by rw [cMul_conj_self]; rfl
    rw [him_B_C, hCC0, rAdd_zero, rAdd_zero] at h1; exact h1
  have him_C_A := sym_im him_A_C
  have him_A'_B' : (cMul F A' (cConj F B')).im = F.zero := by
    have hm_ne := rMul_ne_zero F (rMul_ne_zero F hm0_ne hm1_ne) (rMul_ne_zero F hm1_ne hm2_ne)
    apply rMul_left_cancel F hm_ne
    have h1 : cScale F (F.mul (F.mul m0 m1) (F.mul m1 m2)) (cMul F A' (cConj F B')) =
              cMul F (cScale F (F.mul m0 m1) A') (cConj F (cScale F (F.mul m1 m2) B')) := by
      rw [cScale_eq_mul F (F.mul m1 m2), cConj_mul, cConj_real, ← cScale_eq_mul, cMul_scale_lr]
    rw [hrelA', hrelB', cScale_eq_mul F (F.mul t1 t2), cConj_mul, cConj_real, ← cScale_eq_mul, cMul_scale_lr] at h1
    have h2 := congrArg ComplexOver.im h1
    change F.mul (F.mul (F.mul m0 m1) (F.mul m1 m2)) (cMul F A' (cConj F B')).im =
           F.mul (F.mul (F.mul t0 t1) (F.mul t1 t2)) (cMul F A (cConj F B)).im at h2
    rw [him_A_B, rMul_zero, ← rMul_zero F (F.mul (F.mul m0 m1) (F.mul m1 m2))] at h2
    exact h2
  exact ⟨him_B_A, him_C_B, him_B_C, him_A_C, him_C_A, him_A'_B'⟩

theorem branch_b_complete {R : Type} (F : OrderedF6Field R)
    {v : Vec6 (ComplexOver R)} {m0 m1 m2 n0 n1 n2 t0 t1 t2 : R} {A B C A' B' C' : ComplexOver R}
    (hv0 : v.x0 = cOne F)
    (hm0_pos : F.Pos m0) (hm1_pos : F.Pos m1) (hm2_pos : F.Pos m2)
    (hn0_pos : F.Pos n0) (hn2_pos : F.Pos n2)
    (hn0_eq : n0 = rSub F (rNat F 4) m0)
    (hn1_eq : n1 = rSub F (rNat F 4) m1)
    (hn2_eq : n2 = rSub F (rNat F 4) m2)
    (hw0 : cScale F (rNat F 2) (cAdd F v.x0 v.x3) = ⟨m0, t0⟩)
    (hw1 : cScale F m0 (cAdd F v.x1 v.x4) = cMul F (cAdd F v.x0 v.x3) (cConj F A))
    (hw2 : cScale F m0 (cAdd F v.x2 v.x5) = cMul F (cAdd F v.x0 v.x3) C)
    (hz0 : cScale F m0 (cSub F v.x0 v.x3) = cMul F ⟨F.zero, F.neg t0⟩ (cAdd F v.x0 v.x3))
    (hz1 : cScale F m1 (cSub F v.x1 v.x4) = cMul F ⟨F.zero, F.neg t1⟩ (cAdd F v.x1 v.x4))
    (hz2 : cScale F m2 (cSub F v.x2 v.x5) = cMul F ⟨F.zero, F.neg t2⟩ (cAdd F v.x2 v.x5))
    (ht02 : F.mul t0 t0 = F.mul m0 (rSub F (rNat F 4) m0))
    (ht12 : F.mul t1 t1 = F.mul m1 (rSub F (rNat F 4) m1))
    (ht22 : F.mul t2 t2 = F.mul m2 (rSub F (rNat F 4) m2))
    (hmsum : F.add (F.add m0 m1) m2 = rNat F 6)
    (hnsum : F.add (F.add n0 n1) n2 = rNat F 6)
    (hN_A : cNormSq F A = F.mul m0 m1) (hN_B : cNormSq F B = F.mul m1 m2) (hN_C : cNormSq F C = F.mul m2 m0)
    (hN_A' : cNormSq F A' = F.mul n0 n1) (hN_B' : cNormSq F B' = F.mul n1 n2) (hN_C' : cNormSq F C' = F.mul n2 n0)
    (hrelA' : cScale F (F.mul m0 m1) A' = cScale F (F.mul t0 t1) A)
    (hrelB' : cScale F (F.mul m1 m2) B' = cScale F (F.mul t1 t2) B)
    (hABC_sum : cAdd F (cAdd F A B) C = cZero F)
    (hA'B'C'_sum : cAdd F (cAdd F A' B') C' = cZero F)
    (hABC_prod : cMul F (cMul F A B) C = cReal F (F.mul (F.mul m0 m1) m2))
    (hABC_lin : cAdd F (cAdd F (cScale F (F.mul m2 (F.mul t0 t1)) A)
                               (cScale F (F.mul m0 (F.mul t1 t2)) B))
                       (cScale F (F.mul m1 (F.mul t2 t0)) C) = cZero F)
    (him_A_B : (cMul F A (cConj F B)).im = F.zero) :
    ∃ code : Code5, Mem code codes48 ∧ v = embedCode F code := by
  have hm0_ne := rPos_ne_zero F hm0_pos
  have hm1_ne := rPos_ne_zero F hm1_pos
  have hm2_ne := rPos_ne_zero F hm2_pos
  have ⟨him_B_A, him_C_B, him_B_C, him_A_C, him_C_A, him_A'_B'⟩ :=
    collinear_all_pairs_and_dual F hm0_ne hm1_ne hm2_ne hABC_sum hrelA' hrelB' him_A_B
  have hw_heron := heron_24_of_collinear F hm0_pos hm2_pos hmsum hN_A hN_B hN_C hABC_sum him_A_B
  have hz_heron := heron_24_of_collinear F hn0_pos hn2_pos hnsum hN_A' hN_B' hN_C' hA'B'C'_sum him_A'_B'
  rw [hn0_eq, hn1_eq, hn2_eq] at hz_heron
  exact match branch_b_m_perm6 F hmsum hw_heron hz_heron with
  | Or.inl ⟨hma_eq, hmb_eq, hmc_eq⟩ =>
    branch_b_arm0 F hv0 hm0_ne hm1_ne hm2_ne hm2_pos hw0 hw1 hw2 hz0 hz1 hz2 ht02 ht12 ht22 hN_A hN_B hN_C hABC_sum hABC_prod hABC_lin him_A_C hma_eq hmb_eq hmc_eq
  | Or.inr (Or.inl ⟨hma_eq, hmc_eq, hmb_eq⟩) =>
    branch_b_arm1 F hv0 hm0_ne hm1_ne hm2_ne hm1_pos hw0 hw1 hw2 hz0 hz1 hz2 ht02 ht12 ht22 hN_A hN_B hN_C hABC_sum hABC_prod hABC_lin him_C_A hma_eq hmb_eq hmc_eq
  | Or.inr (Or.inr (Or.inl ⟨hma_eq, hmb_eq, hmc_eq⟩)) =>
    branch_b_arm2 F hv0 hm0_ne hm1_ne hm2_ne hm2_pos hw0 hw1 hw2 hz0 hz1 hz2 ht02 ht12 ht22 hN_A hN_B hN_C hABC_sum hABC_prod hABC_lin him_A_B hma_eq hmb_eq hmc_eq
  | Or.inr (Or.inr (Or.inr (Or.inl ⟨hma_eq, hmc_eq, hmb_eq⟩))) =>
    branch_b_arm3 F hv0 hm0_ne hm1_ne hm2_ne hm0_pos hw0 hw1 hw2 hz0 hz1 hz2 ht02 ht12 ht22 hN_A hN_B hN_C hABC_sum hABC_prod hABC_lin him_B_A hma_eq hmb_eq hmc_eq
  | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hma_eq, hmb_eq, hmc_eq⟩)))) =>
    branch_b_arm4 F hv0 hm0_ne hm1_ne hm2_ne hm1_pos hw0 hw1 hw2 hz0 hz1 hz2 ht02 ht12 ht22 hN_A hN_B hN_C hABC_sum hABC_prod hABC_lin him_C_B hma_eq hmb_eq hmc_eq
  | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hma_eq, hmc_eq, hmb_eq⟩)))) =>
    branch_b_arm5 F hv0 hm0_ne hm1_ne hm2_ne hm0_pos hw0 hw1 hw2 hz0 hz1 hz2 ht02 ht12 ht22 hN_A hN_B hN_C hABC_sum hABC_prod hABC_lin him_B_C hma_eq hmb_eq hmc_eq

/-! ### Master Theorem 1: Continuous 48-Root Completeness (`grassl_48_completeness`) -/

theorem edge_wz_scale_rel {R : Type} (F : OrderedF6Field R)
    {wj wk zj zk : ComplexOver R} {mj mk tj tk : R}
    (hj : cScale F mj zj = cMul F ⟨F.zero, F.neg tj⟩ wj)
    (hk : cScale F mk zk = cMul F ⟨F.zero, F.neg tk⟩ wk) :
    cScale F (F.mul mj mk) (cMul F zj (cConj F zk)) =
    cScale F (F.mul tj tk) (cMul F wj (cConj F wk)) := by
  have hL : cScale F (F.mul mj mk) (cMul F zj (cConj F zk)) =
            cMul F (cScale F mj zj) (cConj F (cScale F mk zk)) := by
    rw [cScale_eq_mul F mk, cConj_mul, cConj_real, ← cScale_eq_mul, cMul_scale_lr]
  rw [hL, hj, hk]
  exact cExt (sPoly_eq F [tj, tk, wj.re, wj.im, wk.re, wk.im]
               (.sub (.mul (.sub (.mul (.nat 0) (.var 2)) (.mul (.neg (.var 0)) (.var 3)))
                           (.sub (.mul (.nat 0) (.var 4)) (.mul (.neg (.var 1)) (.var 5))))
                     (.mul (.add (.mul (.nat 0) (.var 3)) (.mul (.neg (.var 0)) (.var 2)))
                           (.neg (.add (.mul (.nat 0) (.var 5)) (.mul (.neg (.var 1)) (.var 4))))))
               (.mul (.mul (.var 0) (.var 1)) (.sub (.mul (.var 2) (.var 4)) (.mul (.var 3) (.neg (.var 5))))) rfl)
             (sPoly_eq F [tj, tk, wj.re, wj.im, wk.re, wk.im]
               (.add (.mul (.sub (.mul (.nat 0) (.var 2)) (.mul (.neg (.var 0)) (.var 3)))
                           (.neg (.add (.mul (.nat 0) (.var 5)) (.mul (.neg (.var 1)) (.var 4)))))
                     (.mul (.add (.mul (.nat 0) (.var 3)) (.mul (.neg (.var 0)) (.var 2)))
                           (.sub (.mul (.nat 0) (.var 4)) (.mul (.neg (.var 1)) (.var 5)))))
               (.mul (.mul (.var 0) (.var 1)) (.add (.mul (.var 2) (.neg (.var 5))) (.mul (.var 3) (.var 4)))) rfl)

theorem scaled_col96_of_unbiased {R : Type} (F : OrderedF6Field R) {d : R} (hd : F.Pos d)
    {u v : Vec6 (ComplexOver R)}
    (hu : IsUnbiasedToPair (complexOps F) (symH1C F) (cReal F d) (cReal F (F.mul (rNat F 6) d)) u)
    (hu0_sq : cNormSq F u.x0 = d)
    (huv : u = scaleVec6 (complexOps F) u.x0 v) (c : Fin6) :
    cNormSq F (inner6 (complexOps F) (matCol6 (evalMat6 F fourSymH1Mc) c) v) = rNat F 96 := by
  have hd_ne := rPos_ne_zero F hd
  have hcol := unbiased_col_at6 F hu c
  have hmc : matCol6 (symH1C F) c =
             scaleVec6 (complexOps F) (cReal F (F.inv (rNat F 4))) (matCol6 (evalMat6 F fourSymH1Mc) c) := by
    cases c <;> rfl
  rw [hmc, huv, inner6_scaleVec6, cNormSq_mul, cConj_real] at hcol
  have hfac : cNormSq F (cMul F (cReal F (F.inv (rNat F 4))) u.x0) = F.mul (F.inv (rNat F 16)) d := by
    rw [cNormSq_mul, hu0_sq]
    apply congrArg (fun t => F.mul t d)
    unfold cNormSq cReal; dsimp only; rw [rMul_zero, rAdd_zero]
    apply rMul_left_cancel F (rNat_succ_ne_zero F 15)
    have h16 : rNat F 16 = F.mul (rNat F 4) (rNat F 4) := rNat_mul F 4 4
    rw [F.mul_inv (rNat_succ_ne_zero F 15), h16,
        F.mul_assoc (rNat F 4), ← F.mul_assoc (rNat F 4) (F.inv (rNat F 4)),
        F.mul_inv (rNat_succ_ne_zero F 3), F.one_mul, F.mul_inv (rNat_succ_ne_zero F 3)]
  rw [hfac] at hcol
  apply rMul_left_cancel F (rMul_ne_zero F (rPos_ne_zero F (rPos_inv F (rNat_pos F 15))) hd_ne)
  rw [hcol]
  have h96 : rNat F 96 = F.mul (rNat F 16) (rNat F 6) := rNat_mul F 16 6
  rw [h96, F.mul_comm (F.inv (rNat F 16)) d, F.mul_assoc d (F.inv (rNat F 16)),
      ← F.mul_assoc (F.inv (rNat F 16)) (rNat F 16) (rNat F 6),
      rInv_mul F (rNat_succ_ne_zero F 15), F.one_mul, F.mul_comm d (rNat F 6)]

theorem normalize_unbiased_symH1 {R : Type} (F : OrderedF6Field R) {d : R} (hd : F.Pos d)
    {u : Vec6 (ComplexOver R)}
    (hu : IsUnbiasedToPair (complexOps F) (symH1C F) (cReal F d) (cReal F (F.mul (rNat F 6) d)) u) :
    let v := scaleVec6 (complexOps F) (cInv F u.x0) u
    u = scaleVec6 (complexOps F) u.x0 v ∧
    v.x0 = cOne F ∧
    (∀ i : Fin6, cNormSq F (vecAt6 v i) = F.one) ∧
    (∀ c : Fin6, cNormSq F (inner6 (complexOps F) (matCol6 (evalMat6 F fourSymH1Mc) c) v) = rNat F 96) := by
  dsimp only
  have hd_ne := rPos_ne_zero F hd
  have hu0_sq : cNormSq F u.x0 = d := flat_at6 F hu.1 .f0
  have hu0_ne : u.x0 ≠ cZero F := fun h0 => hd_ne (by rw [← hu0_sq, h0]; exact cNormSq_zero F)
  let v := scaleVec6 (complexOps F) (cInv F u.x0) u
  have huv : u = scaleVec6 (complexOps F) u.x0 v := by
    have hmul : ∀ z : ComplexOver R, cMul F u.x0 (cMul F (cInv F u.x0) z) = z := fun z => by
      rw [← cMul_assoc, cMul_inv F hu0_ne, cOne_mul]
    cases u; unfold v scaleVec6; dsimp only [complexOps]; rw [hmul, hmul, hmul, hmul, hmul, hmul]
  have hinv_sq : cNormSq F (cInv F u.x0) = F.inv d := by
    have h1 : F.mul (cNormSq F u.x0) (cNormSq F (cInv F u.x0)) = F.one := by
      rw [← cNormSq_mul, cMul_inv F hu0_ne]; unfold cNormSq cOne; dsimp only; rw [F.one_mul, rMul_zero, rAdd_zero]
    rw [hu0_sq] at h1
    exact rMul_left_cancel F hd_ne (h1.trans (F.mul_inv hd_ne).symm)
  have hv_unit : ∀ i : Fin6, cNormSq F (vecAt6 v i) = F.one := fun i => by
    have hvi : vecAt6 v i = cMul F (cInv F u.x0) (vecAt6 u i) := by cases i <;> rfl
    rw [hvi, cNormSq_mul, hinv_sq, flat_at6 F hu.1 i, rInv_mul F hd_ne]
  exact ⟨huv, cInv_mul F hu0_ne, hv_unit, scaled_col96_of_unbiased F hd hu hu0_sq huv⟩

theorem abc_triple_prod_and_lin {R : Type} (F : OrderedF6Field R)
    (w0 w1 w2 z0 z1 z2 : ComplexOver R) {t0 t1 t2 : R}
    (hz0 : cScale F (cNormSq F w0) z0 = cMul F ⟨F.zero, F.neg t0⟩ w0)
    (hz1 : cScale F (cNormSq F w1) z1 = cMul F ⟨F.zero, F.neg t1⟩ w1)
    (hz2 : cScale F (cNormSq F w2) z2 = cMul F ⟨F.zero, F.neg t2⟩ w2)
    (hA'B'C'_sum : cAdd F (cAdd F (cMul F z0 (cConj F z1)) (cMul F z1 (cConj F z2))) (cMul F z2 (cConj F z0)) = cZero F) :
    let m0 := cNormSq F w0; let m1 := cNormSq F w1; let m2 := cNormSq F w2
    let A := cMul F w0 (cConj F w1); let B := cMul F w1 (cConj F w2); let C := cMul F w2 (cConj F w0)
    cMul F (cMul F A B) C = cReal F (F.mul (F.mul m0 m1) m2) ∧
    cAdd F (cAdd F (cScale F (F.mul m2 (F.mul t0 t1)) A)
                   (cScale F (F.mul m0 (F.mul t1 t2)) B))
           (cScale F (F.mul m1 (F.mul t2 t0)) C) = cZero F := by
  dsimp only
  let m0 := cNormSq F w0; let m1 := cNormSq F w1; let m2 := cNormSq F w2
  let A := cMul F w0 (cConj F w1); let B := cMul F w1 (cConj F w2); let C := cMul F w2 (cConj F w0)
  let A' := cMul F z0 (cConj F z1); let B' := cMul F z1 (cConj F z2); let C' := cMul F z2 (cConj F z0)
  have hprod : cMul F (cMul F A B) C = cReal F (F.mul (F.mul m0 m1) m2) :=
    cExt (sPoly_eq F [w0.re, w0.im, w1.re, w1.im, w2.re, w2.im]
           (.sub (.mul (.sub (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.neg (.var 3))))
                                   (.sub (.mul (.var 2) (.var 4)) (.mul (.var 3) (.neg (.var 5)))))
                             (.mul (.add (.mul (.var 0) (.neg (.var 3))) (.mul (.var 1) (.var 2)))
                                   (.add (.mul (.var 2) (.neg (.var 5))) (.mul (.var 3) (.var 4)))))
                       (.sub (.mul (.var 4) (.var 0)) (.mul (.var 5) (.neg (.var 1)))))
                 (.mul (.add (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.neg (.var 3))))
                                   (.add (.mul (.var 2) (.neg (.var 5))) (.mul (.var 3) (.var 4))))
                             (.mul (.add (.mul (.var 0) (.neg (.var 3))) (.mul (.var 1) (.var 2)))
                                   (.sub (.mul (.var 2) (.var 4)) (.mul (.var 3) (.neg (.var 5))))))
                       (.add (.mul (.var 4) (.neg (.var 1))) (.mul (.var 5) (.var 0)))))
           (.mul (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                       (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))
                 (.add (.mul (.var 4) (.var 4)) (.mul (.var 5) (.var 5)))) rfl)
         (sPoly_eq F [w0.re, w0.im, w1.re, w1.im, w2.re, w2.im]
           (.add (.mul (.sub (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.neg (.var 3))))
                                   (.sub (.mul (.var 2) (.var 4)) (.mul (.var 3) (.neg (.var 5)))))
                             (.mul (.add (.mul (.var 0) (.neg (.var 3))) (.mul (.var 1) (.var 2)))
                                   (.add (.mul (.var 2) (.neg (.var 5))) (.mul (.var 3) (.var 4)))))
                       (.add (.mul (.var 4) (.neg (.var 1))) (.mul (.var 5) (.var 0))))
                 (.mul (.add (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.neg (.var 3))))
                                   (.add (.mul (.var 2) (.neg (.var 5))) (.mul (.var 3) (.var 4))))
                             (.mul (.add (.mul (.var 0) (.neg (.var 3))) (.mul (.var 1) (.var 2)))
                                   (.sub (.mul (.var 2) (.var 4)) (.mul (.var 3) (.neg (.var 5))))))
                       (.sub (.mul (.var 4) (.var 0)) (.mul (.var 5) (.neg (.var 1))))))
           (.nat 0) rfl)
  have hrelA' := edge_wz_scale_rel F hz0 hz1
  have hrelB' := edge_wz_scale_rel F hz1 hz2
  have hrelC' := edge_wz_scale_rel F hz2 hz0
  have hlin : cAdd F (cAdd F (cScale F (F.mul m2 (F.mul t0 t1)) A)
                             (cScale F (F.mul m0 (F.mul t1 t2)) B))
                     (cScale F (F.mul m1 (F.mul t2 t0)) C) = cZero F := by
    have hs := congrArg (cScale F (F.mul m0 (F.mul m1 m2))) hA'B'C'_sum
    have h0 : cScale F (F.mul m0 (F.mul m1 m2)) (cZero F) = cZero F := by rw [cScale_eq_mul, cMul_zero]
    rw [h0, cScale_eq_mul, cLeft_distrib, cLeft_distrib, ← cScale_eq_mul, ← cScale_eq_mul, ← cScale_eq_mul] at hs
    have rA : cScale F (F.mul m0 (F.mul m1 m2)) A' = cScale F m2 (cScale F (F.mul m0 m1) A') := by
      rw [cScale_scale, F.mul_comm m2 (F.mul m0 m1), F.mul_assoc]
    have rB : cScale F (F.mul m0 (F.mul m1 m2)) B' = cScale F m0 (cScale F (F.mul m1 m2) B') :=
      (cScale_scale F m0 (F.mul m1 m2) B').symm
    have rC : cScale F (F.mul m0 (F.mul m1 m2)) C' = cScale F m1 (cScale F (F.mul m2 m0) C') := by
      rw [cScale_scale, F.mul_comm m2 m0, rMul_left_comm F m1 m0 m2]
    rw [rA, rB, rC, hrelA', hrelB', hrelC', cScale_scale, cScale_scale, cScale_scale] at hs
    exact hs
  exact ⟨hprod, hlin⟩

theorem sub4_inv_id {R : Type} (F : OrderedF6Field R) (x : R) :
    x = rSub F (rNat F 4) (rSub F (rNat F 4) x) :=
  sPoly_eq F [x] (.var 0) (.sub (.nat 4) (.sub (.nat 4) (.var 0))) rfl

theorem t_ne_zero_of_hadamard {R : Type} (F : OrderedF6Field R) {m n t : R}
    (hm : F.Pos m) (hn : F.Pos n) (hn_eq : n = rSub F (rNat F 4) m)
    (ht2 : F.mul t t = F.mul m (rSub F (rNat F 4) m)) : t ≠ F.zero := fun h0 =>
  rPos_ne_zero F (F.pos_mul hm hn) (by rw [hn_eq, ← ht2, h0, rMul_zero])

theorem grassl_48_solve_wz {R : Type} (F : OrderedF6Field R) {v : Vec6 (ComplexOver R)}
    {t0 t1 t2 : R}
    (hv0 : v.x0 = cOne F)
    (hn0_eq : cNormSq F (cSub F v.x0 v.x3) = rSub F (rNat F 4) (cNormSq F (cAdd F v.x0 v.x3)))
    (hn1_eq : cNormSq F (cSub F v.x1 v.x4) = rSub F (rNat F 4) (cNormSq F (cAdd F v.x1 v.x4)))
    (hn2_eq : cNormSq F (cSub F v.x2 v.x5) = rSub F (rNat F 4) (cNormSq F (cAdd F v.x2 v.x5)))
    (hw0 : cScale F (rNat F 2) (cAdd F v.x0 v.x3) = ⟨cNormSq F (cAdd F v.x0 v.x3), t0⟩)
    (hz0 : cScale F (cNormSq F (cAdd F v.x0 v.x3)) (cSub F v.x0 v.x3) = cMul F ⟨F.zero, F.neg t0⟩ (cAdd F v.x0 v.x3))
    (hz1 : cScale F (cNormSq F (cAdd F v.x1 v.x4)) (cSub F v.x1 v.x4) = cMul F ⟨F.zero, F.neg t1⟩ (cAdd F v.x1 v.x4))
    (hz2 : cScale F (cNormSq F (cAdd F v.x2 v.x5)) (cSub F v.x2 v.x5) = cMul F ⟨F.zero, F.neg t2⟩ (cAdd F v.x2 v.x5))
    (ht02 : F.mul t0 t0 = F.mul (cNormSq F (cAdd F v.x0 v.x3)) (rSub F (rNat F 4) (cNormSq F (cAdd F v.x0 v.x3))))
    (ht12 : F.mul t1 t1 = F.mul (cNormSq F (cAdd F v.x1 v.x4)) (rSub F (rNat F 4) (cNormSq F (cAdd F v.x1 v.x4))))
    (ht22 : F.mul t2 t2 = F.mul (cNormSq F (cAdd F v.x2 v.x5)) (rSub F (rNat F 4) (cNormSq F (cAdd F v.x2 v.x5))))
    (hmsum : F.add (F.add (cNormSq F (cAdd F v.x0 v.x3)) (cNormSq F (cAdd F v.x1 v.x4))) (cNormSq F (cAdd F v.x2 v.x5)) = rNat F 6)
    (hnsum : F.add (F.add (cNormSq F (cSub F v.x0 v.x3)) (cNormSq F (cSub F v.x1 v.x4))) (cNormSq F (cSub F v.x2 v.x5)) = rNat F 6)
    (hABC_sum : cAdd F (cAdd F (cMul F (cAdd F v.x0 v.x3) (cConj F (cAdd F v.x1 v.x4)))
                               (cMul F (cAdd F v.x1 v.x4) (cConj F (cAdd F v.x2 v.x5))))
                       (cMul F (cAdd F v.x2 v.x5) (cConj F (cAdd F v.x0 v.x3))) = cZero F)
    (hA'B'C'_sum : cAdd F (cAdd F (cMul F (cSub F v.x0 v.x3) (cConj F (cSub F v.x1 v.x4)))
                                  (cMul F (cSub F v.x1 v.x4) (cConj F (cSub F v.x2 v.x5))))
                          (cMul F (cSub F v.x2 v.x5) (cConj F (cSub F v.x0 v.x3))) = cZero F) :
    ∃ code : Code5, Mem code codes48 ∧ v = embedCode F code := by
  let w0 := cAdd F v.x0 v.x3; let w1 := cAdd F v.x1 v.x4; let w2 := cAdd F v.x2 v.x5
  let z0 := cSub F v.x0 v.x3; let z1 := cSub F v.x1 v.x4; let z2 := cSub F v.x2 v.x5
  let m0 := cNormSq F w0; let m1 := cNormSq F w1; let m2 := cNormSq F w2
  let n0 := cNormSq F z0; let n1 := cNormSq F z1; let n2 := cNormSq F z2
  let A := cMul F w0 (cConj F w1); let B := cMul F w1 (cConj F w2); let C := cMul F w2 (cConj F w0)
  have ⟨hm0_pos, hm1_pos, hm2_pos⟩ := pos_triple_of_hadamard F hn0_eq hn1_eq hn2_eq hmsum hABC_sum
  have ⟨hn0_pos, _, hn2_pos⟩ := pos_triple_of_hadamard F
    (hn0_eq ▸ sub4_inv_id F m0) (hn1_eq ▸ sub4_inv_id F m1) (hn2_eq ▸ sub4_inv_id F m2) hnsum hA'B'C'_sum
  have hw1 : cScale F m0 w1 = cMul F w0 (cConj F A) := by
    unfold A; rw [cConj_mul, cConj_conj, ← cMul_assoc, cMul_conj_self, ← cScale_eq_mul]
  have hw2 : cScale F m0 w2 = cMul F w0 C := by
    unfold C; rw [cMul_comm F w0, cMul_assoc, cMul_comm F (cConj F w0) w0, cMul_conj_self, cMul_comm F w2, ← cScale_eq_mul]
  have ⟨hABC_prod, hABC_lin⟩ := abc_triple_prod_and_lin F w0 w1 w2 z0 z1 z2 hz0 hz1 hz2 hA'B'C'_sum
  have hnorm_pair : ∀ x y : ComplexOver R, cNormSq F (cMul F x (cConj F y)) = F.mul (cNormSq F x) (cNormSq F y) :=
    fun x y => by rw [cNormSq_mul, cNormSq_conj]
  exact match rEq_or_ne F (cMul F A (cConj F B)).im F.zero with
  | Or.inr him_ne =>
    branch_a_complete F hv0 (rPos_ne_zero F hm0_pos) (rPos_ne_zero F hm1_pos) (rPos_ne_zero F hm2_pos)
      (t_ne_zero_of_hadamard F hm0_pos hn0_pos hn0_eq ht02) (t_ne_zero_of_hadamard F hm2_pos hn2_pos hn2_eq ht22)
      hw0 hw1 hw2 hz0 hz1 hz2 ht02 ht12 ht22 hmsum
      (hnorm_pair w0 w1) (hnorm_pair w1 w2) (hnorm_pair w2 w0)
      hABC_sum hABC_prod hABC_lin him_ne
  | Or.inl him_A_B =>
    branch_b_complete F hv0 hm0_pos hm1_pos hm2_pos hn0_pos hn2_pos hn0_eq hn1_eq hn2_eq
      hw0 hw1 hw2 hz0 hz1 hz2 ht02 ht12 ht22 hmsum hnsum
      (hnorm_pair w0 w1) (hnorm_pair w1 w2) (hnorm_pair w2 w0)
      (hnorm_pair z0 z1) (hnorm_pair z1 z2) (hnorm_pair z2 z0)
      (edge_wz_scale_rel F hz0 hz1) (edge_wz_scale_rel F hz1 hz2)
      hABC_sum hA'B'C'_sum hABC_prod hABC_lin him_A_B

/-- **Grassl 48-Root Continuous Completeness Theorem**:
    Over ANY ordered single-radical field `R` (`0 < mu`, `mu^4 = 12`), EVERY vector `u ∈ (ComplexOver R)^6`
    with flat coordinates `|u_k|^2 = d > 0` that is mutually unbiased to `symH 1 = F_2 ⊗ F_3`
    (`|<symH1_c, u>|^2 = 6 d`) is equal to `u.x0 · embedCode F code` for one of the **48 exact algebraic roots**
    in `codes48` (with zero trigonometric functions, zero `sqrt(2)` hypothesis, and zero interval approximations). -/
theorem grassl_48_completeness {R : Type} (F : OrderedF6Field R) {d : R} (hd : F.Pos d)
    {u : Vec6 (ComplexOver R)}
    (hu : IsUnbiasedToPair (complexOps F) (symH1C F) (cReal F d) (cReal F (F.mul (rNat F 6) d)) u) :
    ∃ code : Code5, Mem code codes48 ∧ u = scaleVec6 (complexOps F) u.x0 (embedCode F code) := by
  let v := scaleVec6 (complexOps F) (cInv F u.x0) u
  have ⟨huv, hv0, hv_unit, hv_col96⟩ := normalize_unbiased_symH1 F hd hu
  have ⟨hn0_eq, _, ht02, hz0⟩ := unit_hadamard_pair F (hv_unit .f0) (hv_unit .f3)
  have ⟨hn1_eq, _, ht12, hz1⟩ := unit_hadamard_pair F (hv_unit .f1) (hv_unit .f4)
  have ⟨hn2_eq, _, ht22, hz2⟩ := unit_hadamard_pair F (hv_unit .f2) (hv_unit .f5)
  have hw0 := w0_two_eq F hv0 (hv_unit .f3)
  have col_eq := fourSymH1_col_decomp F v
  have ⟨hmsum, hABC_sum⟩ :=
    fourier3_triple_invariants F (col_eq.1 ▸ hv_col96 .f0) (col_eq.2.1 ▸ hv_col96 .f1) (col_eq.2.2.1 ▸ hv_col96 .f2)
  have ⟨hnsum, hA'B'C'_sum⟩ :=
    fourier3_triple_invariants F (col_eq.2.2.2.1 ▸ hv_col96 .f3) (col_eq.2.2.2.2.1 ▸ hv_col96 .f4) (col_eq.2.2.2.2.2 ▸ hv_col96 .f5)
  let ⟨code, hmem, hveq⟩ := grassl_48_solve_wz F hv0 hn0_eq hn1_eq hn2_eq hw0 hz0 hz1 hz2
    ht02 ht12 ht22 hmsum hnsum hABC_sum hA'B'C'_sum
  exact ⟨code, hmem, huv.trans (congrArg (scaleVec6 (complexOps F) u.x0) hveq)⟩

/-! ## 8. Pillar M6 Bidirectional Word Truth (`↔`), Scaled Monomial-Gamma Orbit, & 19th-State / 4th-MUB Impossibility -/

/-- **Pillar M5/M6 Bidirectional Orthogonality Word-Kernel Exactness**:
    For ALL `60^5 × 60^5` code pairs `(u, w : Code5)`, the unboxed `UInt64` M5 scalar kernel
    `grasslIsOrth64` returns `1` if and only if `embedCode F u` and `embedCode F w` are orthogonal. -/
theorem grasslIsOrth64_iff_orth {R : Type} (F : OrderedF6Field R) (u w : Code5) :
    grasslIsOrth64 (symTag64 u.c1.rad u.c1.ph) (symTag64 u.c2.rad u.c2.ph) (symTag64 u.c3.rad u.c3.ph) (symTag64 u.c4.rad u.c4.ph) (symTag64 u.c5.rad u.c5.ph)
                   (symTag64 w.c1.rad w.c1.ph) (symTag64 w.c2.rad w.c2.ph) (symTag64 w.c3.rad w.c3.ph) (symTag64 w.c4.rad w.c4.ph) (symTag64 w.c5.rad w.c5.ph) = 1 ↔
    IsOrthogonalPair (complexOps F) (embedCode F u) (embedCode F w) := by
  refine ⟨fun h64 => ?_, fun horth => grasslIsOrth64_of_lanes u w (embedCode_orth_to_lanes F horth)⟩
  unfold grasslIsOrth64 at h64
  have ⟨hre1, him1⟩ := (bit64_mul_one (u64Eq1_values _ _) (u64Eq1_values _ _)).mp h64
  have hre_nat : lanesRePack (innerLanes8 u w) = packBias4 384 384 384 384 := by
    rw [← grasslInnerRe64_toNat, (u64Eq1_iff _ _).mp hre1, zeroBias_toNat]
  have him_nat : lanesImPack (innerLanes8 u w) = packBias4 384 384 384 384 := by
    rw [← grasslInnerIm64_toNat, (u64Eq1_iff _ _).mp him1, zeroBias_toNat]
  have hb := innerLanes8_le720 u w
  have ltK : ∀ {x : Nat}, x ≤ 720 → x < KBase := fun hx =>
    Nat.lt_of_le_of_lt hx (natLtN_sound rfl)
  have b384 : 384 < KBase := natLtN_sound rfl
  have ⟨e0, e1, e2, e3⟩ := packBias4_inj (ltK hb.1) (ltK hb.2.1) (ltK hb.2.2.1) b384 b384 b384 hre_nat
  have ⟨e4, e5, e6, e7⟩ := packBias4_inj (ltK hb.2.2.2.2.1) (ltK hb.2.2.2.2.2.1) (ltK hb.2.2.2.2.2.2.1) b384 b384 b384 him_nat
  change inner6 (complexOps F) (embedCode F u) (embedCode F w) = cZero F
  apply cScale_cancel F (rNat_succ_ne_zero F 7)
  have h0 : cScale F (rNat F 8) (cZero F) = evalMc F mcZero := by
    rw [cScale_eq_mul, cMul_zero, evalMc_zero]
  rw [h0, embedCode_inner_eq_lanes]
  apply evalMc_eq F
  generalize innerLanes8 u w = L at e0 e1 e2 e3 e4 e5 e6 e7 ⊢
  cases L with | mk r0 r1 r2 r3 i0 i1 i2 i3 =>
  unfold lanesToMcBias mcZero muZero dZero
  dsimp only at e0 e1 e2 e3 e4 e5 e6 e7
  rw [e0, e1, e2, e3, e4, e5, e6, e7]
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- **Pillar M5/M6 Bidirectional Unbiasedness Word-Kernel Exactness**:
    For ALL `60^5 × 60^5` code pairs `(u, w : Code5)`, the unboxed `UInt64` M5 scalar kernel
    `grasslIsUnbiased64` returns `1` if and only if `|⟨embedCode F u, embedCode F w⟩|^2 = 6`. -/
theorem grasslIsUnbiased64_iff_mub {R : Type} (F : OrderedF6Field R) (u w : Code5) :
    grasslIsUnbiased64 (symTag64 u.c1.rad u.c1.ph) (symTag64 u.c2.rad u.c2.ph) (symTag64 u.c3.rad u.c3.ph) (symTag64 u.c4.rad u.c4.ph) (symTag64 u.c5.rad u.c5.ph)
                       (symTag64 w.c1.rad w.c1.ph) (symTag64 w.c2.rad w.c2.ph) (symTag64 w.c3.rad w.c3.ph) (symTag64 w.c4.rad w.c4.ph) (symTag64 w.c5.rad w.c5.ph) = 1 ↔
    cNormSq F (inner6 (complexOps F) (embedCode F u) (embedCode F w)) = rNat F 6 :=
  (grasslIsUnbiased64_iff_code u w).trans (isMubCodeN_iff_mub F u w)

/-- **Scaled Monomial & Gamma-Equivalence Orbit `InScaledF6Orbit`**:
    Covers BOTH unnormalized Complex Hadamard normalization (`dH = 1`: `entrySq = 1, diagSq = 6, hadSq = 6`)
    AND true orthonormal Unitary MUB-6 normalization (`dH = 1/6`: `entrySq = 1/6, diagSq = 1, hadSq = 1/6`,
    for instance `s · (F_2 ⊗ F_3)` and `s · DFT_6` with `6 |s|^2 = 1`). -/
def InScaledF6Orbit {R : Type} (F : OrderedF6Field R) (dH : R) (H : Mat6 (ComplexOver R)) : Prop :=
  F.Pos dH ∧
  ∃ (g : GammaOp) (p1f p1i p2f p2i : Fin6 → Fin6) (d1 d2 : Vec6 (ComplexOver R)),
    IsPerm6 p1f p1i ∧ IsPerm6 p2f p2i ∧
    HasFlatCoords (complexOps F) (cReal F dH) d1 ∧
    HasFlatCoords (complexOps F) (cReal F F.one) d2 ∧
    ∀ r c : Fin6, matAt6 H r c =
      cMul F (vecAt6 d1 r) (cMul F (gammaEntry F g (symH1C F) (p1f r) (p2f c)) (vecAt6 d2 c))

theorem inScaledF6Orbit_of_inF6Orbit {R : Type} (F : OrderedF6Field R) {H : Mat6 (ComplexOver R)}
    (h : InF6Orbit F H) : InScaledF6Orbit F F.one H := ⟨F.pos_one, h⟩

theorem inScaledF6Orbit_scaleMat6 {R : Type} (F : OrderedF6Field R) {H : Mat6 (ComplexOver R)}
    {s : ComplexOver R} (hs_pos : F.Pos (cNormSq F s)) (hH : InF6Orbit F H) :
    InScaledF6Orbit F (cNormSq F s) (scaleMat6 (complexOps F) s H) := by
  let ⟨g, p1f, p1i, p2f, p2i, d1, d2, hp1, hp2, hd1, hd2, hHeq⟩ := hH
  refine ⟨hs_pos, g, p1f, p1i, p2f, p2i, scaleVec6 (complexOps F) s d1, d2, hp1, hp2, ?_, hd2, ?_⟩
  · have one_c : ∀ k : Fin6, normSqElem (complexOps F) (vecAt6 (scaleVec6 (complexOps F) s d1) k) =
                             cReal F (cNormSq F s) := fun k => by
      have hk : vecAt6 (scaleVec6 (complexOps F) s d1) k = cMul F s (vecAt6 d1 k) := by cases k <;> rfl
      rw [hk, cNormSq_eq_elem, cNormSq_mul, flat_at6 F hd1 k, rMul_one]
    exact ⟨one_c .f0, one_c .f1, one_c .f2, one_c .f3, one_c .f4, one_c .f5⟩
  · intro r c
    have hm : matAt6 (scaleMat6 (complexOps F) s H) r c = cMul F s (matAt6 H r c) := by
      cases r <;> cases c <;> rfl
    have hv : vecAt6 (scaleVec6 (complexOps F) s d1) r = cMul F s (vecAt6 d1 r) := by cases r <;> rfl
    rw [hm, hHeq r c, hv, cMul_assoc]

theorem pullVec_col_normSq {R : Type} (F : OrderedF6Field R) {H : Mat6 (ComplexOver R)}
    {g : GammaOp} {p1f p1i p2f p2i : Fin6 → Fin6} {d1 d2 v : Vec6 (ComplexOver R)} {dV s : R}
    (hp1 : IsPerm6 p1f p1i) (hp2 : IsPerm6 p2f p2i)
    (hd2 : HasFlatCoords (complexOps F) (cReal F F.one) d2)
    (hH : ∀ r c : Fin6, matAt6 H r c = cMul F (vecAt6 d1 r) (cMul F (gammaEntry F g (symH1C F) (p1f r) (p2f c)) (vecAt6 d2 c)))
    (hv : IsUnbiasedToPair (complexOps F) H (cReal F dV) (cReal F s) v) (j : Fin6) :
    normSqElem (complexOps F) (inner6 (complexOps F) (matCol6 (symH1C F) j) (pullVec F g p1i d1 v)) =
    cReal F s := by
  rw [cNormSq_eq_elem]; apply congrArg (cReal F)
  let c := p2i j
  have hHc := unbiased_col_at6 F hv c; rw [inner6_eq_sum6C] at hHc
  have hterm : ∀ r : Fin6,
      cMul F (cConj F (matAt6 H r c)) (vecAt6 v r) =
      cMul F (cConj F (vecAt6 d2 c))
        (cMul F (cConj F (gammaEntry F g (symH1C F) (p1f r) j))
                (cMul F (cConj F (vecAt6 d1 r)) (vecAt6 v r))) := fun r => by
    rw [hH r c, hp2.2, cConj_mul, cConj_mul, cMul_assoc F (cConj F (vecAt6 d1 r)),
        cMul_comm F (cConj F (gammaEntry F g (symH1C F) (p1f r) j)) (cConj F (vecAt6 d2 c)),
        cMul_assoc F (cConj F (vecAt6 d2 c)), cMul_left_comm F (cConj F (vecAt6 d1 r)) (cConj F (vecAt6 d2 c)),
        cMul_left_comm F (cConj F (vecAt6 d1 r)) (cConj F (gammaEntry F g (symH1C F) (p1f r) j))]
  have hsum1 : sum6C F (fun r => cMul F (cConj F (matAt6 H r c)) (vecAt6 v r)) =
      cMul F (cConj F (vecAt6 d2 c))
        (sum6C F (fun k => cMul F (cConj F (gammaEntry F g (symH1C F) k j))
                                  (cMul F (cConj F (vecAt6 d1 (p1i k))) (vecAt6 v (p1i k))))) := by
    rw [sum6C_congr F hterm, sum6C_scale]; apply congrArg (cMul F (cConj F (vecAt6 d2 c)))
    have hp := sum6C_perm6 F hp1 (fun k => cMul F (cConj F (gammaEntry F g (symH1C F) k j))
                                                  (cMul F (cConj F (vecAt6 d1 (p1i k))) (vecAt6 v (p1i k))))
    rw [← hp]; exact sum6C_congr F (fun r => by rw [hp1.1])
  change cNormSq F (sum6C F (fun r => cMul F (cConj F (matAt6 H r c)) (vecAt6 v r))) = _ at hHc
  rw [hsum1, cNormSq_mul, cNormSq_conj, flat_at6 F hd2 c, F.one_mul] at hHc
  rw [inner6_eq_sum6C]
  cases g
  · rw [sum6C_congr F (fun k => by rw [pullVec_at])]; exact hHc
  · have heq : sum6C F (fun k => cMul F (cConj F (gammaEntry F .conj (symH1C F) k j))
                                        (cMul F (cConj F (vecAt6 d1 (p1i k))) (vecAt6 v (p1i k)))) =
        cConj F (sum6C F (fun k => cMul F (cConj F (matAt6 (symH1C F) k j)) (vecAt6 (pullVec F .conj p1i d1 v) k))) := by
      rw [← sum6C_conj]; exact sum6C_congr F (fun k => by rw [pullVec_at]; unfold gammaEntry; rw [cConj_mul, cConj_conj, cConj_conj])
    rw [heq, cNormSq_conj] at hHc; exact hHc
  · have hsym : sum6C F (fun k => cMul F (cConj F (gammaEntry F .trans (symH1C F) k j))
                                         (cMul F (cConj F (vecAt6 d1 (p1i k))) (vecAt6 v (p1i k)))) =
        sum6C F (fun k => cMul F (cConj F (matAt6 (symH1C F) k j)) (vecAt6 (pullVec F .trans p1i d1 v) k)) :=
      sum6C_congr F (fun k => by rw [pullVec_at]; unfold gammaEntry; rw [symH1C_symm F j k])
    rw [hsym] at hHc; exact hHc
  · have heq : sum6C F (fun k => cMul F (cConj F (gammaEntry F .dagger (symH1C F) k j))
                                        (cMul F (cConj F (vecAt6 d1 (p1i k))) (vecAt6 v (p1i k)))) =
        cConj F (sum6C F (fun k => cMul F (cConj F (matAt6 (symH1C F) k j)) (vecAt6 (pullVec F .dagger p1i d1 v) k))) := by
      rw [← sum6C_conj]; exact sum6C_congr F (fun k => by rw [pullVec_at]; unfold gammaEntry; rw [symH1C_symm F j k, cConj_mul, cConj_conj, cConj_conj])
    rw [heq, cNormSq_conj] at hHc; exact hHc

theorem pullVec_scaled_unbiased {R : Type} (F : OrderedF6Field R) {H : Mat6 (ComplexOver R)}
    {g : GammaOp} {p1f p1i p2f p2i : Fin6 → Fin6} {d1 d2 v : Vec6 (ComplexOver R)} {dH dV s : R}
    (hp1 : IsPerm6 p1f p1i) (hp2 : IsPerm6 p2f p2i)
    (hd1 : HasFlatCoords (complexOps F) (cReal F dH) d1)
    (hd2 : HasFlatCoords (complexOps F) (cReal F F.one) d2)
    (hH : ∀ r c : Fin6, matAt6 H r c = cMul F (vecAt6 d1 r) (cMul F (gammaEntry F g (symH1C F) (p1f r) (p2f c)) (vecAt6 d2 c)))
    (hv : IsUnbiasedToPair (complexOps F) H (cReal F dV) (cReal F s) v) :
    IsUnbiasedToPair (complexOps F) (symH1C F) (cReal F (F.mul dH dV)) (cReal F s) (pullVec F g p1i d1 v) := by
  have hflat_k : ∀ k : Fin6, normSqElem (complexOps F) (vecAt6 (pullVec F g p1i d1 v) k) = cReal F (F.mul dH dV) := fun k => by
    rw [cNormSq_eq_elem]; apply congrArg (cReal F); rw [pullVec_at]
    have hraw : cNormSq F (cMul F (cConj F (vecAt6 d1 (p1i k))) (vecAt6 v (p1i k))) = F.mul dH dV := by
      rw [cNormSq_mul, cNormSq_conj, flat_at6 F hd1 (p1i k), flat_at6 F hv.1 (p1i k)]
    cases g <;> first | exact hraw | (rw [cNormSq_conj]; exact hraw)
  have hcol_j := pullVec_col_normSq F hp1 hp2 hd2 hH hv
  exact ⟨⟨hflat_k .f0, hflat_k .f1, hflat_k .f2, hflat_k .f3, hflat_k .f4, hflat_k .f5⟩,
         ⟨hcol_j .f0, hcol_j .f1, hcol_j .f2, hcol_j .f3, hcol_j .f4, hcol_j .f5⟩⟩

theorem pullVec_scaled_inner_normSq {R : Type} (F : OrderedF6Field R) (g : GammaOp)
    {p1f p1i : Fin6 → Fin6} (hp1 : IsPerm6 p1f p1i)
    {d1 u w : Vec6 (ComplexOver R)} {dH : R}
    (hd1 : HasFlatCoords (complexOps F) (cReal F dH) d1) :
    cNormSq F (inner6 (complexOps F) (pullVec F g p1i d1 u) (pullVec F g p1i d1 w)) =
    F.mul (F.mul dH dH) (cNormSq F (inner6 (complexOps F) u w)) := by
  have hraw_ip : sum6C F (fun k => cMul F (cConj F (cMul F (cConj F (vecAt6 d1 (p1i k))) (vecAt6 u (p1i k))))
                                          (cMul F (cConj F (vecAt6 d1 (p1i k))) (vecAt6 w (p1i k)))) =
      cMul F (cReal F dH) (inner6 (complexOps F) u w) := by
    have ht : ∀ k : Fin6,
        cMul F (cConj F (cMul F (cConj F (vecAt6 d1 (p1i k))) (vecAt6 u (p1i k))))
               (cMul F (cConj F (vecAt6 d1 (p1i k))) (vecAt6 w (p1i k))) =
        cMul F (cReal F dH) (cMul F (cConj F (vecAt6 u (p1i k))) (vecAt6 w (p1i k))) := fun k => by
      have hd1n : cMul F (cConj F (vecAt6 d1 (p1i k))) (vecAt6 d1 (p1i k)) = cReal F dH :=
        (cNormSq_eq_elem F _).trans (congrArg (cReal F) (flat_at6 F hd1 (p1i k)))
      rw [cConj_mul, cConj_conj, cMul_assoc F (vecAt6 d1 (p1i k)),
          cMul_left_comm F (cConj F (vecAt6 u (p1i k))) (cConj F (vecAt6 d1 (p1i k))),
          ← cMul_assoc F (vecAt6 d1 (p1i k)) (cConj F (vecAt6 d1 (p1i k))),
          cMul_comm F (vecAt6 d1 (p1i k)) (cConj F (vecAt6 d1 (p1i k))), hd1n]
    rw [sum6C_congr F ht, sum6C_scale, inner6_eq_sum6C]
    apply congrArg (cMul F (cReal F dH))
    have hp := sum6C_perm6 F hp1 (fun k => cMul F (cConj F (vecAt6 u (p1i k))) (vecAt6 w (p1i k)))
    rw [← hp]; exact sum6C_congr F (fun r => by rw [hp1.1])
  have hdH_sq : cNormSq F (cReal F dH) = F.mul dH dH := by
    unfold cNormSq cReal; dsimp only; rw [rMul_zero, rAdd_zero]
  rw [inner6_eq_sum6C]
  cases g
  · rw [sum6C_congr F (fun k => by rw [pullVec_at, pullVec_at]), hraw_ip, cNormSq_mul, hdH_sq]
  · have hc : sum6C F (fun k => cMul F (cConj F (vecAt6 (pullVec F .conj p1i d1 u) k)) (vecAt6 (pullVec F .conj p1i d1 w) k)) =
        cConj F (sum6C F (fun k => cMul F (cConj F (cMul F (cConj F (vecAt6 d1 (p1i k))) (vecAt6 u (p1i k))))
                                          (cMul F (cConj F (vecAt6 d1 (p1i k))) (vecAt6 w (p1i k))))) := by
      rw [← sum6C_conj]; exact sum6C_congr F (fun k => by rw [pullVec_at, pullVec_at]; dsimp only; rw [← cConj_mul])
    rw [hc, cNormSq_conj, hraw_ip, cNormSq_mul, hdH_sq]
  · rw [sum6C_congr F (fun k => by rw [pullVec_at, pullVec_at]), hraw_ip, cNormSq_mul, hdH_sq]
  · have hc : sum6C F (fun k => cMul F (cConj F (vecAt6 (pullVec F .dagger p1i d1 u) k)) (vecAt6 (pullVec F .dagger p1i d1 w) k)) =
        cConj F (sum6C F (fun k => cMul F (cConj F (cMul F (cConj F (vecAt6 d1 (p1i k))) (vecAt6 u (p1i k))))
                                          (cMul F (cConj F (vecAt6 d1 (p1i k))) (vecAt6 w (p1i k))))) := by
      rw [← sum6C_conj]; exact sum6C_congr F (fun k => by rw [pullVec_at, pullVec_at]; dsimp only; rw [← cConj_mul])
    rw [hc, cNormSq_conj, hraw_ip, cNormSq_mul, hdH_sq]

theorem pullVec_orth_to_code {R : Type} (F : OrderedF6Field R) (g : GammaOp)
    {p1f p1i : Fin6 → Fin6} (hp1 : IsPerm6 p1f p1i)
    {d1 u1 u2 : Vec6 (ComplexOver R)} {dH : R} {cu1 cu2 : Code5}
    (hd2H_ne : F.mul dH dH ≠ F.zero)
    (hd1 : HasFlatCoords (complexOps F) (cReal F dH) d1)
    (ho : IsOrthogonalPair (complexOps F) u1 u2)
    (hf1 : HasFlatCoords (complexOps F) (cReal F (F.mul dH dH)) (pullVec F g p1i d1 u1))
    (hf2 : HasFlatCoords (complexOps F) (cReal F (F.mul dH dH)) (pullVec F g p1i d1 u2))
    (he1 : pullVec F g p1i d1 u1 = scaleVec6 (complexOps F) (pullVec F g p1i d1 u1).x0 (embedCode F cu1))
    (he2 : pullVec F g p1i d1 u2 = scaleVec6 (complexOps F) (pullVec F g p1i d1 u2).x0 (embedCode F cu2)) :
    isOrthCodeN cu1 cu2 = 0 := by
  have ho' : inner6 (complexOps F) u1 u2 = cZero F := ho
  have hip0 : cNormSq F (inner6 (complexOps F) (pullVec F g p1i d1 u1) (pullVec F g p1i d1 u2)) = F.zero := by
    rw [pullVec_scaled_inner_normSq F g hp1 hd1, ho', cNormSq_zero, rMul_zero]
  have hf1_0 : cNormSq F (pullVec F g p1i d1 u1).x0 = F.mul dH dH := flat_at6 F hf1 .f0
  have hf2_0 : cNormSq F (pullVec F g p1i d1 u2).x0 = F.mul dH dH := flat_at6 F hf2 .f0
  rw [he1, he2, inner6_scaleVec6, cNormSq_mul, cNormSq_mul, cNormSq_conj, hf1_0, hf2_0] at hip0
  have hemb0 := rMul_left_cancel F (rMul_ne_zero F hd2H_ne hd2H_ne) (hip0.trans (rMul_zero F _).symm)
  exact embedCode_orth_to_lanes F ((cNormSq_eq_zero_iff F).mp hemb0)

theorem pullVec_mub_to_code {R : Type} (F : OrderedF6Field R) (g : GammaOp)
    {p1f p1i : Fin6 → Fin6} (hp1 : IsPerm6 p1f p1i)
    {d1 uk w : Vec6 (ComplexOver R)} {dH : R} {cuk cw : Code5}
    (hd2H_ne : F.mul dH dH ≠ F.zero)
    (hd1 : HasFlatCoords (complexOps F) (cReal F dH) d1)
    (hm : normSqElem (complexOps F) (inner6 (complexOps F) uk w) = cReal F (F.mul (rNat F 6) (F.mul dH dH)))
    (hfk : HasFlatCoords (complexOps F) (cReal F (F.mul dH dH)) (pullVec F g p1i d1 uk))
    (hfw : HasFlatCoords (complexOps F) (cReal F (F.mul dH dH)) (pullVec F g p1i d1 w))
    (hek : pullVec F g p1i d1 uk = scaleVec6 (complexOps F) (pullVec F g p1i d1 uk).x0 (embedCode F cuk))
    (hew : pullVec F g p1i d1 w = scaleVec6 (complexOps F) (pullVec F g p1i d1 w).x0 (embedCode F cw)) :
    isMubCodeN cuk cw = 0 := by
  have hm' : cNormSq F (inner6 (complexOps F) uk w) = F.mul (rNat F 6) (F.mul dH dH) :=
    cReal_inj F ((cNormSq_eq_elem F _).symm.trans hm)
  have hip := pullVec_scaled_inner_normSq F g hp1 hd1 (u := uk) (w := w)
  have hfk_0 : cNormSq F (pullVec F g p1i d1 uk).x0 = F.mul dH dH := flat_at6 F hfk .f0
  have hfw_0 : cNormSq F (pullVec F g p1i d1 w).x0 = F.mul dH dH := flat_at6 F hfw .f0
  rw [hm', hek, hew, inner6_scaleVec6, cNormSq_mul, cNormSq_mul, cNormSq_conj,
      hfk_0, hfw_0, rMul_left_comm F (F.mul dH dH) (rNat F 6) (F.mul dH dH), F.mul_comm (rNat F 6)] at hip
  exact (isMubCodeN_iff_mub F cuk cw).mpr (rMul_left_cancel F (rMul_ne_zero F hd2H_ne hd2H_ne) hip)

theorem no_nineteenth_to_orth_triple_scaled_f6_orbit {R : Type} (F : OrderedF6Field R)
    {dH : R} {H : Mat6 (ComplexOver R)} (hH : InScaledF6Orbit F dH H)
    {k0 k1 k2 w : Vec6 (ComplexOver R)}
    (hk0 : IsUnbiasedToPair (complexOps F) H (cReal F dH) (cReal F (F.mul (rNat F 6) (F.mul dH dH))) k0)
    (hk1 : IsUnbiasedToPair (complexOps F) H (cReal F dH) (cReal F (F.mul (rNat F 6) (F.mul dH dH))) k1)
    (hk2 : IsUnbiasedToPair (complexOps F) H (cReal F dH) (cReal F (F.mul (rNat F 6) (F.mul dH dH))) k2)
    (hw  : IsUnbiasedToPair (complexOps F) H (cReal F dH) (cReal F (F.mul (rNat F 6) (F.mul dH dH))) w)
    (ho01 : IsOrthogonalPair (complexOps F) k0 k1)
    (ho02 : IsOrthogonalPair (complexOps F) k0 k2)
    (ho12 : IsOrthogonalPair (complexOps F) k1 k2)
    (hm0 : normSqElem (complexOps F) (inner6 (complexOps F) k0 w) = cReal F (F.mul (rNat F 6) (F.mul dH dH)))
    (hm1 : normSqElem (complexOps F) (inner6 (complexOps F) k1 w) = cReal F (F.mul (rNat F 6) (F.mul dH dH)))
    (hm2 : normSqElem (complexOps F) (inner6 (complexOps F) k2 w) = cReal F (F.mul (rNat F 6) (F.mul dH dH))) :
    False := by
  let ⟨hdH, g, p1f, p1i, p2f, p2i, d1, d2, hp1, hp2, hd1, hd2, hH_eq⟩ := hH
  have hd2H_pos : F.Pos (F.mul dH dH) := F.pos_mul hdH hdH
  have hd2H_ne := rPos_ne_zero F hd2H_pos
  have upk0 := pullVec_scaled_unbiased F hp1 hp2 hd1 hd2 hH_eq hk0
  have upk1 := pullVec_scaled_unbiased F hp1 hp2 hd1 hd2 hH_eq hk1
  have upk2 := pullVec_scaled_unbiased F hp1 hp2 hd1 hd2 hH_eq hk2
  have upw  := pullVec_scaled_unbiased F hp1 hp2 hd1 hd2 hH_eq hw
  let ⟨c0, hmem0, ek0⟩ := grassl_48_completeness F hd2H_pos upk0
  let ⟨c1, hmem1, ek1⟩ := grassl_48_completeness F hd2H_pos upk1
  let ⟨c2, hmem2, ek2⟩ := grassl_48_completeness F hd2H_pos upk2
  let ⟨cw, hmemw, ew⟩  := grassl_48_completeness F hd2H_pos upw
  exact codes48_no_common_mub_to_orth_triple hmemw hmem0 hmem1 hmem2
    (pullVec_mub_to_code F g hp1 hd2H_ne hd1 hm0 upk0.1 upw.1 ek0 ew)
    (pullVec_mub_to_code F g hp1 hd2H_ne hd1 hm1 upk1.1 upw.1 ek1 ew)
    (pullVec_mub_to_code F g hp1 hd2H_ne hd1 hm2 upk2.1 upw.1 ek2 ew)
    (pullVec_orth_to_code F g hp1 hd2H_ne hd1 ho01 upk0.1 upk1.1 ek0 ek1)
    (pullVec_orth_to_code F g hp1 hd2H_ne hd1 ho02 upk0.1 upk2.1 ek0 ek2)
    (pullVec_orth_to_code F g hp1 hd2H_ne hd1 ho12 upk1.1 upk2.1 ek1 ek2)

/-- **Pillar M7 Master Theorem A — Nineteenth Unbiased Vector Impossibility across the Scaled `F_6` Orbit**:
    For ANY matrix `H` in `InScaledF6Orbit F dH H` (including `symH 1 = F_2 ⊗ F_3` and `DFT_6` at both
    Complex Hadamard scale `dH = 1` and unitary MUB scale `dH = 1/6`), NO 3-MUB triplet `{I_6, H, K}`
    admits even a single 19th vector `w` mutually unbiased to `{I_6, H, K}`. -/
theorem no_nineteenth_unbiased_vector_scaled_f6_orbit {R : Type} (F : OrderedF6Field R)
    {dH : R} {H K : Mat6 (ComplexOver R)} (hH : InScaledF6Orbit F dH H) (w : Vec6 (ComplexOver R)) :
    ¬ IsNineteenthUnbiasedState (complexOps F) H K
        (cReal F dH) (cReal F (F.mul (rNat F 6) dH)) (cReal F (F.mul (rNat F 6) (F.mul dH dH))) w := by
  intro ⟨h3, hw_pair, hw_K⟩
  have hK_unit := h3.2.2.2.2.2.2.2.1
  exact no_nineteenth_to_orth_triple_scaled_f6_orbit F hH
    h3.2.2.2.2.2.2.2.2.1 h3.2.2.2.2.2.2.2.2.2.1 h3.2.2.2.2.2.2.2.2.2.2.1 hw_pair
    hK_unit.2.2.2.2.2.2.1 hK_unit.2.2.2.2.2.2.2.1 hK_unit.2.2.2.2.2.2.2.2.2.2.2.1
    hw_K.1 hw_K.2.1 hw_K.2.2.1

/-- **Pillar M7 Master Theorem B — Fourth-MUB Quartet Impossibility across the Scaled `F_6` Orbit**:
    Stated for every positive scale `dH`, in particular `dH = 1` (complex Hadamard normalization, as in
    Grassl 2004) and `dH = 1/6` (orthonormal normalization `H/√6`, as in `OIerYangJZ/mub6-triples-lean`).
    In the notation of that project `F_2 ⊗ F_3` is the member `symH 1` (parameter `d = 1`) of the family
    addressed by its hypothesis `NoQuartetThroughFourierFamily` (see issue `#6918` of
    `google-deepmind/formal-conjectures`); the other members of that family are not covered here, and
    no formal bridge to those external statements is included in this file. -/
theorem no_fourth_mub_scaled_f6_orbit {R : Type} (F : OrderedF6Field R)
    {dH : R} {H K L : Mat6 (ComplexOver R)} (hH : InScaledF6Orbit F dH H) :
    ¬ IsCertifiedFourMubSystem (complexOps F) H K L
        (cReal F dH) (cReal F (F.mul (rNat F 6) dH)) (cReal F (F.mul (rNat F 6) (F.mul dH dH))) :=
  m1_no_four_mub_of_no_nineteenth (no_nineteenth_unbiased_vector_scaled_f6_orbit F hH)

theorem no_fourth_mub_f6_orbit {R : Type} (F : OrderedF6Field R)
    {H K L : Mat6 (ComplexOver R)} (hH : InF6Orbit F H) :
    ¬ IsCertifiedFourMubSystem (complexOps F) H K L
        (cReal F F.one) (cReal F (rNat F 6)) (cReal F (rNat F 6)) := by
  have h1 := no_fourth_mub_scaled_f6_orbit F (K := K) (L := L) (inScaledF6Orbit_of_inF6Orbit F hH)
  rw [F.one_mul, rMul_one] at h1
  exact h1

theorem no_fourth_mub_unitary_f6_orbit {R : Type} (F : OrderedF6Field R)
    {H K L : Mat6 (ComplexOver R)} {s : ComplexOver R}
    (hH : InF6Orbit F H) (hs : F.mul (rNat F 6) (cNormSq F s) = F.one) :
    ¬ IsCertifiedFourMubSystem (complexOps F) (scaleMat6 (complexOps F) s H) K L
        (cReal F (cNormSq F s)) (cOne F) (cReal F (cNormSq F s)) := by
  have hs_ne : s ≠ cZero F := fun h0 =>
    rPos_ne_zero F F.pos_one (by rw [← hs, h0, cNormSq_zero, rMul_zero])
  have h1 := no_fourth_mub_scaled_f6_orbit F (K := K) (L := L)
               (inScaledF6Orbit_scaleMat6 F (cNormSq_pos F hs_ne) hH)
  have h6s2 : F.mul (rNat F 6) (F.mul (cNormSq F s) (cNormSq F s)) = cNormSq F s := by
    rw [← F.mul_assoc, hs, F.one_mul]
  rw [hs, h6s2] at h1
  exact h1

/-- **Direct Corollary 1 (`symH 1 = F_2 ⊗ F_3` at Complex Hadamard scale `dH = 1`)**:
    `symH 1 = F_2 ⊗ F_3` cannot be extended to 4 MUBs `{I_6, symH 1, K, L}` in dimension 6. -/
theorem no_fourth_mub_symH1 {R : Type} (F : OrderedF6Field R) (K L : Mat6 (ComplexOver R)) :
    ¬ IsCertifiedFourMubSystem (complexOps F) (symH1C F) K L
        (cReal F F.one) (cReal F (rNat F 6)) (cReal F (rNat F 6)) :=
  no_fourth_mub_f6_orbit F (symH1_in_f6_orbit F)

/-- **Direct Corollary 2 (`DFT-6` at Complex Hadamard scale `dH = 1`)**:
    The 6-point DFT matrix `F_6` cannot be extended to 4 MUBs `{I_6, F_6, K, L}` in dimension 6. -/
theorem no_fourth_mub_dft6 {R : Type} (F : OrderedF6Field R) (K L : Mat6 (ComplexOver R)) :
    ¬ IsCertifiedFourMubSystem (complexOps F) (dft6C F) K L
        (cReal F F.one) (cReal F (rNat F 6)) (cReal F (rNat F 6)) :=
  no_fourth_mub_f6_orbit F (dft6_in_f6_orbit F)

/-- **Direct Corollary 3 (Orthonormal Unitary `(F_2 ⊗ F_3) / √6`; the member `d = 1` of the family in
    `NoQuartetThroughFourierFamily`)**:
    For ANY scalar `s` with `6 |s|^2 = 1` (classically `s = 1 / √6`), the orthonormal unitary basis
    `s · (symH 1)` (`entrySq = 1/6, diagSq = 1, hadSq = 1/6`) admits NO 4th orthonormal MUB in dimension 6. -/
theorem no_fourth_mub_unitary_symH1 {R : Type} (F : OrderedF6Field R)
    {s : ComplexOver R} (hs : F.mul (rNat F 6) (cNormSq F s) = F.one)
    (K L : Mat6 (ComplexOver R)) :
    ¬ IsCertifiedFourMubSystem (complexOps F) (scaleMat6 (complexOps F) s (symH1C F)) K L
        (cReal F (cNormSq F s)) (cOne F) (cReal F (cNormSq F s)) :=
  no_fourth_mub_unitary_f6_orbit F (symH1_in_f6_orbit F) hs

/-- **Direct Corollary 4 (Orthonormal Unitary `DFT_6 / √6`)**:
    For ANY scalar `s` with `6 |s|^2 = 1` (classically `s = 1 / √6`), the orthonormal 6-point Fourier basis
    `s · F_6` (`entrySq = 1/6, diagSq = 1, hadSq = 1/6`) admits NO 4th orthonormal MUB in dimension 6. -/
theorem no_fourth_mub_unitary_dft6 {R : Type} (F : OrderedF6Field R)
    {s : ComplexOver R} (hs : F.mul (rNat F 6) (cNormSq F s) = F.one)
    (K L : Mat6 (ComplexOver R)) :
    ¬ IsCertifiedFourMubSystem (complexOps F) (scaleMat6 (complexOps F) s (dft6C F)) K L
        (cReal F (cNormSq F s)) (cOne F) (cReal F (cNormSq F s)) :=
  no_fourth_mub_unitary_f6_orbit F (dft6_in_f6_orbit F) hs

/-! ## 9. Bidirectional 48-Root Classification (`↔`), Unitary M2 Sharpness, & Zero-Opacity Raw Upstream Theorems -/

theorem sym60_normSq_64 (s : Sym60) : mcEqN (normSqElem mcOps (symToMc s)) (mcNat 64) = 0 := by
  cases s with | mk r p => cases r <;> cases p <;> rfl

theorem embedCode_flat {R : Type} (F : OrderedF6Field R) (c : Code5) :
    HasFlatCoords (complexOps F) (cReal F F.one) (embedCode F c) := by
  let s8 := cReal F (F.inv (rNat F 8))
  have h8ne := rNat_succ_ne_zero F 7
  have hs8_64 : cMul F (cMul F (cConj F s8) s8) (cReal F (rNat F 64)) = cReal F F.one := by
    rw [cConj_real, cReal_mul, cReal_mul]
    apply congrArg (cReal F)
    have h64 : rNat F 64 = F.mul (rNat F 8) (rNat F 8) := rNat_mul F 8 8
    rw [h64, F.mul_assoc (F.inv (rNat F 8)), ← F.mul_assoc (F.inv (rNat F 8)) (rNat F 8),
        rInv_mul F h8ne, F.one_mul, rInv_mul F h8ne]
  have one_sym : ∀ s : Sym60,
      normSqElem (complexOps F) (cMul F s8 (evalMc F (symToMc s))) = cReal F F.one := fun s => by
    unfold normSqElem; dsimp only [complexOps]
    rw [cConj_mul, cMul_assoc F (cConj F s8), cMul_left_comm F (cConj F (evalMc F (symToMc s))) s8,
        ← cMul_assoc F (cConj F s8) s8]
    change cMul F (cMul F (cConj F s8) s8) (normSqElem (complexOps F) (evalMc F (symToMc s))) = cReal F F.one
    rw [evalMc_normSqElem, evalMc_eq F (mcEqN_sound (sym60_normSq_64 s)), evalMc_nat, hs8_64]
  exact ⟨one_sym ⟨.r0, .p0⟩, one_sym c.c1, one_sym c.c2, one_sym c.c3, one_sym c.c4, one_sym c.c5⟩

def vecMc2EqN (v4 v8 : Vec6 MuCplx) : Nat :=
  andN (mcEqN (mcScaleP 2 v4.x0) v8.x0) (andN (mcEqN (mcScaleP 2 v4.x1) v8.x1)
    (andN (mcEqN (mcScaleP 2 v4.x2) v8.x2) (andN (mcEqN (mcScaleP 2 v4.x3) v8.x3)
      (andN (mcEqN (mcScaleP 2 v4.x4) v8.x4) (mcEqN (mcScaleP 2 v4.x5) v8.x5)))))

theorem s4_mc_eq_s8_mc {R : Type} (F : OrderedF6Field R) {z4 z8 : MuCplx}
    (h : mcEqN (mcScaleP 2 z4) z8 = 0) :
    cMul F (cReal F (F.inv (rNat F 4))) (evalMc F z4) =
    cMul F (cReal F (F.inv (rNat F 8))) (evalMc F z8) := by
  have h8 : rNat F 8 ≠ F.zero := rNat_succ_ne_zero F 7
  have h4 : rNat F 4 ≠ F.zero := rNat_succ_ne_zero F 3
  apply cScale_cancel F h8
  rw [cScale_eq_mul, cScale_eq_mul, ← cMul_assoc, ← cMul_assoc, cReal_mul, cReal_mul]
  have h84 : F.mul (rNat F 8) (F.inv (rNat F 4)) = rNat F 2 := by
    have p : rNat F 8 = F.mul (rNat F 2) (rNat F 4) := rNat_mul F 2 4
    rw [p, F.mul_assoc, F.mul_inv h4, rMul_one]
  rw [h84, F.mul_inv h8, ← cScale_eq_mul, ← evalMc_scale]
  change evalMc F (mcScaleP 2 z4) = cMul F (cOne F) (evalMc F z8)
  rw [cOne_mul]
  exact evalMc_eq F (mcEqN_sound h)

theorem scaleVec6_s4_eq_embedCode {R : Type} (F : OrderedF6Field R) {v4 : Vec6 MuCplx} {c : Code5}
    (h : vecMc2EqN v4 (codeToVec c) = 0) :
    scaleVec6 (complexOps F) (cReal F (F.inv (rNat F 4))) (evalVec6 F v4) = embedCode F c := by
  let ⟨e0, r1⟩ := andN_sound h; let ⟨e1, r2⟩ := andN_sound r1
  let ⟨e2, r3⟩ := andN_sound r2; let ⟨e3, r4⟩ := andN_sound r3
  let ⟨e4, e5⟩ := andN_sound r4
  unfold embedCode scaleVec6 evalVec6; dsimp only [complexOps]
  rw [s4_mc_eq_s8_mc F e0, s4_mc_eq_s8_mc F e1, s4_mc_eq_s8_mc F e2,
      s4_mc_eq_s8_mc F e3, s4_mc_eq_s8_mc F e4, s4_mc_eq_s8_mc F e5]

def symH1Col0Code : Code5 := ⟨⟨.r0, .p0⟩, ⟨.r0, .p0⟩, ⟨.r0, .p0⟩, ⟨.r0, .p0⟩, ⟨.r0, .p0⟩⟩
def symH1Col1Code : Code5 := ⟨⟨.r0, .p4⟩, ⟨.r0, .p8⟩, ⟨.r0, .p0⟩, ⟨.r0, .p4⟩, ⟨.r0, .p8⟩⟩
def symH1Col2Code : Code5 := ⟨⟨.r0, .p8⟩, ⟨.r0, .p4⟩, ⟨.r0, .p0⟩, ⟨.r0, .p8⟩, ⟨.r0, .p4⟩⟩
def symH1Col3Code : Code5 := ⟨⟨.r0, .p0⟩, ⟨.r0, .p0⟩, ⟨.r0, .p6⟩, ⟨.r0, .p6⟩, ⟨.r0, .p6⟩⟩
def symH1Col4Code : Code5 := ⟨⟨.r0, .p4⟩, ⟨.r0, .p8⟩, ⟨.r0, .p6⟩, ⟨.r0, .p10⟩, ⟨.r0, .p2⟩⟩
def symH1Col5Code : Code5 := ⟨⟨.r0, .p8⟩, ⟨.r0, .p4⟩, ⟨.r0, .p6⟩, ⟨.r0, .p2⟩, ⟨.r0, .p10⟩⟩

def codeUnbSymH1N (c : Code5) : Nat :=
  andN (isMubCodeN symH1Col0Code c)
    (andN (isMubCodeN symH1Col1Code c)
      (andN (isMubCodeN symH1Col2Code c)
        (andN (isMubCodeN symH1Col3Code c)
          (andN (isMubCodeN symH1Col4Code c) (isMubCodeN symH1Col5Code c)))))

theorem codes48_all_unb_symH1N : listAllN codeUnbSymH1N codes48 = 0 := rfl

theorem embedCode_mem_unbiased_symH1 {R : Type} (F : OrderedF6Field R) {c : Code5}
    (hmem : Mem c codes48) :
    IsUnbiasedToPair (complexOps F) (symH1C F) (cReal F F.one) (cReal F (rNat F 6)) (embedCode F c) := by
  have hc := listAllN_mem codes48 codes48_all_unb_symH1N c hmem
  let ⟨m0, r1⟩ := andN_sound hc; let ⟨m1, r2⟩ := andN_sound r1
  let ⟨m2, r3⟩ := andN_sound r2; let ⟨m3, r4⟩ := andN_sound r3
  let ⟨m4, m5⟩ := andN_sound r4
  have col_mub : ∀ {v4 : Vec6 MuCplx} {cc : Code5},
      vecMc2EqN v4 (codeToVec cc) = 0 → isMubCodeN cc c = 0 →
      normSqElem (complexOps F) (inner6 (complexOps F)
        (scaleVec6 (complexOps F) (cReal F (F.inv (rNat F 4))) (evalVec6 F v4)) (embedCode F c)) =
      cReal F (rNat F 6) := fun heq hm => by
    rw [scaleVec6_s4_eq_embedCode F heq, cNormSq_eq_elem]
    exact congrArg (cReal F) ((isMubCodeN_iff_mub F _ c).mp hm)
  exact ⟨embedCode_flat F c,
         ⟨col_mub rfl m0, col_mub rfl m1, col_mub rfl m2,
          col_mub rfl m3, col_mub rfl m4, col_mub rfl m5⟩⟩

theorem scaleVec6_unbiased_pair {R : Type} (F : OrderedF6Field R)
    {H : Mat6 (ComplexOver R)} {v : Vec6 (ComplexOver R)} {a : ComplexOver R} {d0 s0 d : R}
    (ha : cNormSq F a = d)
    (hv : IsUnbiasedToPair (complexOps F) H (cReal F d0) (cReal F s0) v) :
    IsUnbiasedToPair (complexOps F) H (cReal F (F.mul d d0)) (cReal F (F.mul d s0))
      (scaleVec6 (complexOps F) a v) := by
  have hflat : ∀ k : Fin6, normSqElem (complexOps F) (vecAt6 (scaleVec6 (complexOps F) a v) k) =
      cReal F (F.mul d d0) := fun k => by
    have hk : vecAt6 (scaleVec6 (complexOps F) a v) k = cMul F a (vecAt6 v k) := by cases k <;> rfl
    rw [hk, cNormSq_eq_elem, cNormSq_mul, ha, flat_at6 F hv.1 k]
  have hcol : ∀ j : Fin6, normSqElem (complexOps F) (inner6 (complexOps F) (matCol6 H j) (scaleVec6 (complexOps F) a v)) =
      cReal F (F.mul d s0) := fun j => by
    have h1 : scaleVec6 (complexOps F) (cOne F) (matCol6 H j) = matCol6 H j := by
      cases matCol6 H j; unfold scaleVec6; dsimp only [complexOps]
      rw [cOne_mul, cOne_mul, cOne_mul, cOne_mul, cOne_mul, cOne_mul]
    have hip : inner6 (complexOps F) (matCol6 H j) (scaleVec6 (complexOps F) a v) =
               cMul F (cMul F (cConj F (cOne F)) a) (inner6 (complexOps F) (matCol6 H j) v) := by
      rw [← inner6_scaleVec6, h1]
    rw [cNormSq_eq_elem, hip, cNormSq_mul, cNormSq_mul]
    have hc1 : cNormSq F (cConj F (cOne F)) = F.one := by
      rw [cNormSq_conj]; unfold cNormSq cOne; dsimp only; rw [F.one_mul, rMul_zero, rAdd_zero]
    rw [hc1, F.one_mul, ha, unbiased_col_at6 F hv j]
  exact ⟨⟨hflat .f0, hflat .f1, hflat .f2, hflat .f3, hflat .f4, hflat .f5⟩,
         ⟨hcol .f0, hcol .f1, hcol .f2, hcol .f3, hcol .f4, hcol .f5⟩⟩

/-- **Exact Bidirectional (`↔`) Continuous 48-Root Classification for `symH 1 = F_2 ⊗ F_3`**:
    Over ANY `OrderedF6Field R` and at ANY positive scale `d > 0` (including `d = 1` Complex Hadamard
    and `d = 1/6` orthonormal MUB-6), a vector `u ∈ (ComplexOver R)^6` is mutually unbiased to
    `{I_6, symH 1}` if and only if `|u_0|^2 = d` and `u = u_0 • embedCode F code` for one of
    Grassl's 48 exact algebraic roots `code ∈ codes48`. -/
theorem grassl_48_unbiased_symH1_iff {R : Type} (F : OrderedF6Field R) {d : R} (hd : F.Pos d)
    (u : Vec6 (ComplexOver R)) :
    IsUnbiasedToPair (complexOps F) (symH1C F) (cReal F d) (cReal F (F.mul (rNat F 6) d)) u ↔
    (cNormSq F u.x0 = d ∧
     ∃ code : Code5, Mem code codes48 ∧ u = scaleVec6 (complexOps F) u.x0 (embedCode F code)) := by
  refine ⟨fun hu => ⟨flat_at6 F hu.1 .f0, grassl_48_completeness F hd hu⟩, ?_⟩
  intro ⟨hx0, code, hmem, hueq⟩
  have h1 := scaleVec6_unbiased_pair F hx0 (embedCode_mem_unbiased_symH1 F hmem)
  rw [rMul_one, F.mul_comm d (rNat F 6), ← hueq] at h1
  exact h1

def crtPermVec6 {A : Type} (u : Vec6 A) : Vec6 A :=
  ⟨u.x0, u.x4, u.x2, u.x3, u.x1, u.x5⟩

theorem crtPermVec6_invol {A : Type} (u : Vec6 A) : crtPermVec6 (crtPermVec6 u) = u := by
  cases u; rfl

theorem crtPermVec6_scaleVec6 {R : Type} (F : OrderedF6Field R) (s : ComplexOver R) (u : Vec6 (ComplexOver R)) :
    crtPermVec6 (scaleVec6 (complexOps F) s u) = scaleVec6 (complexOps F) s (crtPermVec6 u) := by
  cases u; rfl

theorem dft6C_entry_crt {R : Type} (F : OrderedF6Field R) (r c : Fin6) :
    matAt6 (dft6C F) r c = matAt6 (symH1C F) (crtRowFwd r) (crtColFwd c) := by
  have hscale : ∀ (M : Mat6 MuCplx) (i j : Fin6),
      matAt6 (scaleMat6 (complexOps F) (cReal F (F.inv (rNat F 4))) (evalMat6 F M)) i j =
      cMul F (cReal F (F.inv (rNat F 4))) (evalMc F (matAt6 M i j)) := fun M i j => by
    cases i <;> cases j <;> rfl
  unfold dft6C symH1C
  rw [hscale, hscale, fourDft6_crt_eq]

theorem unbiased_dft6_iff_crtPerm_symH1 {R : Type} (F : OrderedF6Field R) {d s : R}
    (u : Vec6 (ComplexOver R)) :
    IsUnbiasedToPair (complexOps F) (dft6C F) (cReal F d) (cReal F s) u ↔
    IsUnbiasedToPair (complexOps F) (symH1C F) (cReal F d) (cReal F s) (crtPermVec6 u) := by
  have hp_row : IsPerm6 crtRowFwd crtRowFwd := ⟨fun i => by cases i <;> rfl, fun i => by cases i <;> rfl⟩
  have hpat : ∀ (v : Vec6 (ComplexOver R)) (r : Fin6), vecAt6 (crtPermVec6 v) r = vecAt6 v (crtRowFwd r) :=
    fun v r => by cases v; cases r <;> rfl
  have hip : ∀ (c : Fin6) (v : Vec6 (ComplexOver R)),
      inner6 (complexOps F) (matCol6 (dft6C F) c) v =
      inner6 (complexOps F) (matCol6 (symH1C F) (crtColFwd c)) (crtPermVec6 v) := fun c v => by
    rw [inner6_eq_sum6C, inner6_eq_sum6C]
    change sum6C F (fun r => cMul F (cConj F (matAt6 (dft6C F) r c)) (vecAt6 v r)) =
           sum6C F (fun r => cMul F (cConj F (matAt6 (symH1C F) r (crtColFwd c))) (vecAt6 (crtPermVec6 v) r))
    have ht : ∀ r : Fin6,
        cMul F (cConj F (matAt6 (dft6C F) r c)) (vecAt6 v r) =
        cMul F (cConj F (matAt6 (symH1C F) (crtRowFwd r) (crtColFwd c)))
               (vecAt6 (crtPermVec6 v) (crtRowFwd r)) := fun r => by
      rw [dft6C_entry_crt, hpat, hp_row.1]
    rw [sum6C_congr F ht]
    exact sum6C_perm6 F hp_row (fun k => cMul F (cConj F (matAt6 (symH1C F) k (crtColFwd c))) (vecAt6 (crtPermVec6 v) k))
  refine ⟨fun hu => ?_, fun hs_u => ?_⟩
  · refine ⟨⟨hu.1.1, hu.1.2.2.2.2.1, hu.1.2.2.1, hu.1.2.2.2.1, hu.1.2.1, hu.1.2.2.2.2.2⟩, ?_⟩
    have hcol : ∀ j : Fin6, normSqElem (complexOps F) (inner6 (complexOps F) (matCol6 (symH1C F) j) (crtPermVec6 u)) =
        cReal F s := fun j => by
      have hj : crtColFwd (crtColInv j) = j := by cases j <;> rfl
      rw [← hj, ← hip (crtColInv j) u, cNormSq_eq_elem]
      exact congrArg (cReal F) (unbiased_col_at6 F hu (crtColInv j))
    exact ⟨hcol .f0, hcol .f1, hcol .f2, hcol .f3, hcol .f4, hcol .f5⟩
  · refine ⟨⟨hs_u.1.1, hs_u.1.2.2.2.2.1, hs_u.1.2.2.1, hs_u.1.2.2.2.1, hs_u.1.2.1, hs_u.1.2.2.2.2.2⟩, ?_⟩
    have hcol : ∀ c : Fin6, normSqElem (complexOps F) (inner6 (complexOps F) (matCol6 (dft6C F) c) u) =
        cReal F s := fun c => by
      rw [hip c u, cNormSq_eq_elem]
      exact congrArg (cReal F) (unbiased_col_at6 F hs_u (crtColFwd c))
    exact ⟨hcol .f0, hcol .f1, hcol .f2, hcol .f3, hcol .f4, hcol .f5⟩

/-- **Exact Bidirectional (`↔`) Continuous 48-Root Classification for `DFT-6`**:
    Over ANY `OrderedF6Field R` and at ANY positive scale `d > 0`, a vector `u ∈ (ComplexOver R)^6`
    is mutually unbiased to `{I_6, DFT_6}` if and only if `|u_0|^2 = d` and
    `u = u_0 • crtPermVec6 (embedCode F code)` for one of Grassl's 48 exact roots `code ∈ codes48`. -/
theorem grassl_48_unbiased_dft6_iff {R : Type} (F : OrderedF6Field R) {d : R} (hd : F.Pos d)
    (u : Vec6 (ComplexOver R)) :
    IsUnbiasedToPair (complexOps F) (dft6C F) (cReal F d) (cReal F (F.mul (rNat F 6) d)) u ↔
    (cNormSq F u.x0 = d ∧
     ∃ code : Code5, Mem code codes48 ∧ u = scaleVec6 (complexOps F) u.x0 (crtPermVec6 (embedCode F code))) := by
  refine (unbiased_dft6_iff_crtPerm_symH1 F u).trans ((grassl_48_unbiased_symH1_iff F hd (crtPermVec6 u)).trans ?_)
  have hx0 : (crtPermVec6 u).x0 = u.x0 := rfl
  rw [hx0]
  refine ⟨fun ⟨h0, code, hmem, heq⟩ => ⟨h0, code, hmem, ?_⟩,
          fun ⟨h0, code, hmem, heq⟩ => ⟨h0, code, hmem, ?_⟩⟩
  · have h2 := congrArg crtPermVec6 heq
    rw [crtPermVec6_invol, crtPermVec6_scaleVec6] at h2
    exact h2
  · have h2 := congrArg crtPermVec6 heq
    rw [crtPermVec6_scaleVec6, crtPermVec6_invol] at h2
    exact h2

theorem scaleMat6_unitary_cols {R : Type} (F : OrderedF6Field R)
    {M : Mat6 (ComplexOver R)} {s : ComplexOver R} {d0 : R}
    (hM : IsScaledUnitaryCols (complexOps F) M (cReal F d0)) :
    IsScaledUnitaryCols (complexOps F) (scaleMat6 (complexOps F) s M) (cReal F (F.mul (cNormSq F s) d0)) := by
  have hdiag : ∀ u : Vec6 (ComplexOver R), inner6 (complexOps F) u u = cReal F d0 →
      inner6 (complexOps F) (scaleVec6 (complexOps F) s u) (scaleVec6 (complexOps F) s u) =
      cReal F (F.mul (cNormSq F s) d0) := fun u hu => by
    rw [inner6_scaleVec6, hu]
    change cMul F (normSqElem (complexOps F) s) (cReal F d0) = _
    rw [cNormSq_eq_elem, cReal_mul]
  have horth : ∀ u w : Vec6 (ComplexOver R), IsOrthogonalPair (complexOps F) u w →
      IsOrthogonalPair (complexOps F) (scaleVec6 (complexOps F) s u) (scaleVec6 (complexOps F) s w) := fun u w ho => by
    have ho' : inner6 (complexOps F) u w = cZero F := ho
    change inner6 (complexOps F) (scaleVec6 (complexOps F) s u) (scaleVec6 (complexOps F) s w) = cZero F
    rw [inner6_scaleVec6, ho', cMul_zero]
  exact ⟨hdiag _ hM.1, hdiag _ hM.2.1, hdiag _ hM.2.2.1, hdiag _ hM.2.2.2.1, hdiag _ hM.2.2.2.2.1, hdiag _ hM.2.2.2.2.2.1,
         horth _ _ hM.2.2.2.2.2.2.1, horth _ _ hM.2.2.2.2.2.2.2.1, horth _ _ hM.2.2.2.2.2.2.2.2.1,
         horth _ _ hM.2.2.2.2.2.2.2.2.2.1, horth _ _ hM.2.2.2.2.2.2.2.2.2.2.1,
         horth _ _ hM.2.2.2.2.2.2.2.2.2.2.2.1, horth _ _ hM.2.2.2.2.2.2.2.2.2.2.2.2.1,
         horth _ _ hM.2.2.2.2.2.2.2.2.2.2.2.2.2.1, horth _ _ hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         horth _ _ hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, horth _ _ hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         horth _ _ hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, horth _ _ hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         horth _ _ hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, horth _ _ hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem scaleMat6_three_mub {R : Type} (F : OrderedF6Field R)
    {H K : Mat6 (ComplexOver R)} {s : ComplexOver R}
    (hs : F.mul (rNat F 6) (cNormSq F s) = F.one)
    (h3 : IsCertifiedThreeMubSystem (complexOps F) H K (cReal F F.one) (cReal F (rNat F 6)) (cReal F (rNat F 6))) :
    IsCertifiedThreeMubSystem (complexOps F)
      (scaleMat6 (complexOps F) s H) (scaleMat6 (complexOps F) s K)
      (cReal F (cNormSq F s)) (cOne F) (cReal F (cNormSq F s)) := by
  have hs6 : F.mul (cNormSq F s) (rNat F 6) = F.one := (F.mul_comm (cNormSq F s) (rNat F 6)).trans hs
  have hflat1 : ∀ v : Vec6 (ComplexOver R), HasFlatCoords (complexOps F) (cReal F F.one) v →
      HasFlatCoords (complexOps F) (cReal F (cNormSq F s)) (scaleVec6 (complexOps F) s v) := fun v hv => by
    have hc : ∀ k : Fin6, normSqElem (complexOps F) (vecAt6 (scaleVec6 (complexOps F) s v) k) =
        cReal F (cNormSq F s) := fun k => by
      have hk : vecAt6 (scaleVec6 (complexOps F) s v) k = cMul F s (vecAt6 v k) := by cases k <;> rfl
      rw [hk, cNormSq_eq_elem, cNormSq_mul, flat_at6 F hv k, rMul_one]
    exact ⟨hc .f0, hc .f1, hc .f2, hc .f3, hc .f4, hc .f5⟩
  have hunb1 : ∀ v : Vec6 (ComplexOver R),
      IsUnbiasedToPair (complexOps F) H (cReal F F.one) (cReal F (rNat F 6)) v →
      IsUnbiasedToPair (complexOps F) (scaleMat6 (complexOps F) s H)
        (cReal F (cNormSq F s)) (cReal F (cNormSq F s)) (scaleVec6 (complexOps F) s v) := fun v hv => by
    have hcol : ∀ j : Fin6,
        normSqElem (complexOps F) (inner6 (complexOps F) (matCol6 (scaleMat6 (complexOps F) s H) j) (scaleVec6 (complexOps F) s v)) =
        cReal F (cNormSq F s) := fun j => by
      have hj : matCol6 (scaleMat6 (complexOps F) s H) j = scaleVec6 (complexOps F) s (matCol6 H j) := by
        cases j <;> rfl
      rw [hj, inner6_scaleVec6, cNormSq_eq_elem, cNormSq_mul, cNormSq_mul, cNormSq_conj,
          unbiased_col_at6 F hv j, F.mul_assoc (cNormSq F s) (cNormSq F s) (rNat F 6), hs6, rMul_one]
    exact ⟨hflat1 v hv.1, ⟨hcol .f0, hcol .f1, hcol .f2, hcol .f3, hcol .f4, hcol .f5⟩⟩
  have huH := scaleMat6_unitary_cols F (s := s) h3.2.2.2.2.2.2.1
  have huK := scaleMat6_unitary_cols F (s := s) h3.2.2.2.2.2.2.2.1
  rw [hs6] at huH huK
  exact ⟨hflat1 _ h3.1, hflat1 _ h3.2.1, hflat1 _ h3.2.2.1,
         hflat1 _ h3.2.2.2.1, hflat1 _ h3.2.2.2.2.1, hflat1 _ h3.2.2.2.2.2.1,
         huH, huK,
         hunb1 _ h3.2.2.2.2.2.2.2.2.1, hunb1 _ h3.2.2.2.2.2.2.2.2.2.1,
         hunb1 _ h3.2.2.2.2.2.2.2.2.2.2.1, hunb1 _ h3.2.2.2.2.2.2.2.2.2.2.2.1,
         hunb1 _ h3.2.2.2.2.2.2.2.2.2.2.2.2.1, hunb1 _ h3.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- **Pillar M2 Boundary Sharpness Theorem C (Orthonormal Unitary `(F_2 ⊗ F_3) / √6`)**:
    For ANY `s` with `6 |s|^2 = 1`, `{I_6, s · symH 1, s · isoK}` is an exact certified orthonormal
    3-MUB triplet (`entrySq = |s|^2 = 1/6, diagSq = 1, hadSq = |s|^2 = 1/6`). -/
theorem m2_unitary_symH1_admits_three_mub {R : Type} (F : OrderedF6Field R)
    {s : ComplexOver R} (hs : F.mul (rNat F 6) (cNormSq F s) = F.one) :
    IsCertifiedThreeMubSystem (complexOps F)
      (scaleMat6 (complexOps F) s (symH1C F)) (scaleMat6 (complexOps F) s (isoKC F))
      (cReal F (cNormSq F s)) (cOne F) (cReal F (cNormSq F s)) :=
  scaleMat6_three_mub F hs (m2_isolated_triple_is_three_mub F)

/-- **Pillar M2 Boundary Sharpness Theorem D (Orthonormal Unitary `DFT_6 / √6`)**:
    For ANY `s` with `6 |s|^2 = 1`, `{I_6, s · DFT_6, s · dftIsoK}` is an exact certified orthonormal
    3-MUB triplet (`entrySq = |s|^2 = 1/6, diagSq = 1, hadSq = |s|^2 = 1/6`). -/
theorem m2_unitary_dft6_admits_three_mub {R : Type} (F : OrderedF6Field R)
    {s : ComplexOver R} (hs : F.mul (rNat F 6) (cNormSq F s) = F.one) :
    IsCertifiedThreeMubSystem (complexOps F)
      (scaleMat6 (complexOps F) s (dft6C F)) (scaleMat6 (complexOps F) s (dftIsoKC F))
      (cReal F (cNormSq F s)) (cOne F) (cReal F (cNormSq F s)) :=
  scaleMat6_three_mub F hs (m2_dft6_admits_three_mub F)

theorem no_nineteenth_unbiased_vector_f6_orbit {R : Type} (F : OrderedF6Field R)
    {H K : Mat6 (ComplexOver R)} (hH : InF6Orbit F H) (w : Vec6 (ComplexOver R)) :
    ¬ IsNineteenthUnbiasedState (complexOps F) H K
        (cReal F F.one) (cReal F (rNat F 6)) (cReal F (rNat F 6)) w := by
  have h1 := no_nineteenth_unbiased_vector_scaled_f6_orbit F (K := K) (inScaledF6Orbit_of_inF6Orbit F hH) w
  rw [F.one_mul, rMul_one] at h1
  exact h1

theorem no_nineteenth_unbiased_vector_unitary_f6_orbit {R : Type} (F : OrderedF6Field R)
    {H K : Mat6 (ComplexOver R)} {s : ComplexOver R}
    (hH : InF6Orbit F H) (hs : F.mul (rNat F 6) (cNormSq F s) = F.one)
    (w : Vec6 (ComplexOver R)) :
    ¬ IsNineteenthUnbiasedState (complexOps F) (scaleMat6 (complexOps F) s H) K
        (cReal F (cNormSq F s)) (cOne F) (cReal F (cNormSq F s)) w := by
  have hs_ne : s ≠ cZero F := fun h0 =>
    rPos_ne_zero F F.pos_one (by rw [← hs, h0, cNormSq_zero, rMul_zero])
  have h1 := no_nineteenth_unbiased_vector_scaled_f6_orbit F (K := K)
               (inScaledF6Orbit_scaleMat6 F (cNormSq_pos F hs_ne) hH) w
  have h6s2 : F.mul (rNat F 6) (F.mul (cNormSq F s) (cNormSq F s)) = cNormSq F s := by
    rw [← F.mul_assoc, hs, F.one_mul]
  rw [hs, h6s2] at h1
  exact h1

theorem no_nineteenth_unbiased_vector_symH1 {R : Type} (F : OrderedF6Field R)
    (K : Mat6 (ComplexOver R)) (w : Vec6 (ComplexOver R)) :
    ¬ IsNineteenthUnbiasedState (complexOps F) (symH1C F) K
        (cReal F F.one) (cReal F (rNat F 6)) (cReal F (rNat F 6)) w :=
  no_nineteenth_unbiased_vector_f6_orbit F (symH1_in_f6_orbit F) w

theorem no_nineteenth_unbiased_vector_dft6 {R : Type} (F : OrderedF6Field R)
    (K : Mat6 (ComplexOver R)) (w : Vec6 (ComplexOver R)) :
    ¬ IsNineteenthUnbiasedState (complexOps F) (dft6C F) K
        (cReal F F.one) (cReal F (rNat F 6)) (cReal F (rNat F 6)) w :=
  no_nineteenth_unbiased_vector_f6_orbit F (dft6_in_f6_orbit F) w

theorem no_nineteenth_unbiased_vector_unitary_symH1 {R : Type} (F : OrderedF6Field R)
    {s : ComplexOver R} (hs : F.mul (rNat F 6) (cNormSq F s) = F.one)
    (K : Mat6 (ComplexOver R)) (w : Vec6 (ComplexOver R)) :
    ¬ IsNineteenthUnbiasedState (complexOps F) (scaleMat6 (complexOps F) s (symH1C F)) K
        (cReal F (cNormSq F s)) (cOne F) (cReal F (cNormSq F s)) w :=
  no_nineteenth_unbiased_vector_unitary_f6_orbit F (symH1_in_f6_orbit F) hs w

theorem no_nineteenth_unbiased_vector_unitary_dft6 {R : Type} (F : OrderedF6Field R)
    {s : ComplexOver R} (hs : F.mul (rNat F 6) (cNormSq F s) = F.one)
    (K : Mat6 (ComplexOver R)) (w : Vec6 (ComplexOver R)) :
    ¬ IsNineteenthUnbiasedState (complexOps F) (scaleMat6 (complexOps F) s (dft6C F)) K
        (cReal F (cNormSq F s)) (cOne F) (cReal F (cNormSq F s)) w :=
  no_nineteenth_unbiased_vector_unitary_f6_orbit F (dft6_in_f6_orbit F) hs w

/-! ### Zero-Opacity Unpacked Raw Coordinate & Inner-Product Upstream Theorems -/

theorem rawInner6_eq {R : Type} (F : OrderedF6Field R) (u v : Vec6 (ComplexOver R)) :
    cAdd F (cAdd F (cAdd F (cAdd F (cAdd F
      (cMul F (cConj F u.x0) v.x0) (cMul F (cConj F u.x1) v.x1))
      (cMul F (cConj F u.x2) v.x2)) (cMul F (cConj F u.x3) v.x3))
      (cMul F (cConj F u.x4) v.x4)) (cMul F (cConj F u.x5) v.x5) =
    inner6 (complexOps F) u v := by
  unfold inner6 complexOps; dsimp only
  rw [cZero_add]

theorem rawNormSq_to_elem {R : Type} (F : OrderedF6Field R) {z : ComplexOver R} {d : R}
    (h : cNormSq F z = d) : normSqElem (complexOps F) z = cReal F d :=
  (cNormSq_eq_elem F z).trans (congrArg (cReal F) h)

theorem rawInnerNormSq_to_elem {R : Type} (F : OrderedF6Field R) {u v : Vec6 (ComplexOver R)} {s : R}
    (h : cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F
      (cMul F (cConj F u.x0) v.x0) (cMul F (cConj F u.x1) v.x1))
      (cMul F (cConj F u.x2) v.x2)) (cMul F (cConj F u.x3) v.x3))
      (cMul F (cConj F u.x4) v.x4)) (cMul F (cConj F u.x5) v.x5)) = s) :
    normSqElem (complexOps F) (inner6 (complexOps F) u v) = cReal F s := by
  rw [← rawInner6_eq]; exact rawNormSq_to_elem F h

theorem rawOrth_to_pair {R : Type} (F : OrderedF6Field R) {u v : Vec6 (ComplexOver R)}
    (h : cAdd F (cAdd F (cAdd F (cAdd F (cAdd F
      (cMul F (cConj F u.x0) v.x0) (cMul F (cConj F u.x1) v.x1))
      (cMul F (cConj F u.x2) v.x2)) (cMul F (cConj F u.x3) v.x3))
      (cMul F (cConj F u.x4) v.x4)) (cMul F (cConj F u.x5) v.x5) = ⟨F.zero, F.zero⟩) :
    IsOrthogonalPair (complexOps F) u v :=
  (rawInner6_eq F u v).symm.trans h

theorem mkUnbiasedFromRawFn {R : Type} (F : OrderedF6Field R)
    {H : Mat6 (ComplexOver R)} {v : Vec6 (ComplexOver R)} {d s : R}
    (hf : ∀ r : Fin6, cNormSq F (vecAt6 v r) = d)
    (hu : ∀ i : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F
      (cMul F (cConj F (matCol6 H i).x0) v.x0) (cMul F (cConj F (matCol6 H i).x1) v.x1))
      (cMul F (cConj F (matCol6 H i).x2) v.x2)) (cMul F (cConj F (matCol6 H i).x3) v.x3))
      (cMul F (cConj F (matCol6 H i).x4) v.x4)) (cMul F (cConj F (matCol6 H i).x5) v.x5)) = s) :
    IsUnbiasedToPair (complexOps F) H (cReal F d) (cReal F s) v :=
  ⟨⟨rawNormSq_to_elem F (hf .f0), rawNormSq_to_elem F (hf .f1), rawNormSq_to_elem F (hf .f2),
    rawNormSq_to_elem F (hf .f3), rawNormSq_to_elem F (hf .f4), rawNormSq_to_elem F (hf .f5)⟩,
   ⟨rawInnerNormSq_to_elem F (hu .f0), rawInnerNormSq_to_elem F (hu .f1), rawInnerNormSq_to_elem F (hu .f2),
    rawInnerNormSq_to_elem F (hu .f3), rawInnerNormSq_to_elem F (hu .f4), rawInnerNormSq_to_elem F (hu .f5)⟩⟩
theorem rawInnerNormSq_to_scaled {R : Type} (F : OrderedF6Field R) {u v : Vec6 (ComplexOver R)} {s t : R}
    (hst : t = s)
    (h : cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F
      (cMul F (cConj F u.x0) v.x0) (cMul F (cConj F u.x1) v.x1))
      (cMul F (cConj F u.x2) v.x2)) (cMul F (cConj F u.x3) v.x3))
      (cMul F (cConj F u.x4) v.x4)) (cMul F (cConj F u.x5) v.x5)) = s) :
    normSqElem (complexOps F) (inner6 (complexOps F) u v) = cReal F t := by
  rw [hst]; exact rawInnerNormSq_to_elem F h

theorem mkUnbiasedFromRaw6_scaled {R : Type} (F : OrderedF6Field R)
    {H : Mat6 (ComplexOver R)} {v : Vec6 (ComplexOver R)} {d s t : R}
    (hst : t = s)
    (hf : cNormSq F v.x0 = d ∧ cNormSq F v.x1 = d ∧ cNormSq F v.x2 = d ∧
          cNormSq F v.x3 = d ∧ cNormSq F v.x4 = d ∧ cNormSq F v.x5 = d)
    (hu : cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F
            (cMul F (cConj F H.c0.x0) v.x0) (cMul F (cConj F H.c0.x1) v.x1))
            (cMul F (cConj F H.c0.x2) v.x2)) (cMul F (cConj F H.c0.x3) v.x3))
            (cMul F (cConj F H.c0.x4) v.x4)) (cMul F (cConj F H.c0.x5) v.x5)) = s ∧
          cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F
            (cMul F (cConj F H.c1.x0) v.x0) (cMul F (cConj F H.c1.x1) v.x1))
            (cMul F (cConj F H.c1.x2) v.x2)) (cMul F (cConj F H.c1.x3) v.x3))
            (cMul F (cConj F H.c1.x4) v.x4)) (cMul F (cConj F H.c1.x5) v.x5)) = s ∧
          cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F
            (cMul F (cConj F H.c2.x0) v.x0) (cMul F (cConj F H.c2.x1) v.x1))
            (cMul F (cConj F H.c2.x2) v.x2)) (cMul F (cConj F H.c2.x3) v.x3))
            (cMul F (cConj F H.c2.x4) v.x4)) (cMul F (cConj F H.c2.x5) v.x5)) = s ∧
          cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F
            (cMul F (cConj F H.c3.x0) v.x0) (cMul F (cConj F H.c3.x1) v.x1))
            (cMul F (cConj F H.c3.x2) v.x2)) (cMul F (cConj F H.c3.x3) v.x3))
            (cMul F (cConj F H.c3.x4) v.x4)) (cMul F (cConj F H.c3.x5) v.x5)) = s ∧
          cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F
            (cMul F (cConj F H.c4.x0) v.x0) (cMul F (cConj F H.c4.x1) v.x1))
            (cMul F (cConj F H.c4.x2) v.x2)) (cMul F (cConj F H.c4.x3) v.x3))
            (cMul F (cConj F H.c4.x4) v.x4)) (cMul F (cConj F H.c4.x5) v.x5)) = s ∧
          cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F
            (cMul F (cConj F H.c5.x0) v.x0) (cMul F (cConj F H.c5.x1) v.x1))
            (cMul F (cConj F H.c5.x2) v.x2)) (cMul F (cConj F H.c5.x3) v.x3))
            (cMul F (cConj F H.c5.x4) v.x4)) (cMul F (cConj F H.c5.x5) v.x5)) = s) :
    IsUnbiasedToPair (complexOps F) H (cReal F d) (cReal F t) v := by
  rw [hst]
  exact ⟨⟨rawNormSq_to_elem F hf.1, rawNormSq_to_elem F hf.2.1, rawNormSq_to_elem F hf.2.2.1,
          rawNormSq_to_elem F hf.2.2.2.1, rawNormSq_to_elem F hf.2.2.2.2.1, rawNormSq_to_elem F hf.2.2.2.2.2⟩,
         ⟨rawInnerNormSq_to_elem F hu.1, rawInnerNormSq_to_elem F hu.2.1, rawInnerNormSq_to_elem F hu.2.2.1,
          rawInnerNormSq_to_elem F hu.2.2.2.1, rawInnerNormSq_to_elem F hu.2.2.2.2.1, rawInnerNormSq_to_elem F hu.2.2.2.2.2⟩⟩

theorem mkUnbiasedFromRawFn_scaled {R : Type} (F : OrderedF6Field R)
    {H : Mat6 (ComplexOver R)} {v : Vec6 (ComplexOver R)} {d s t : R}
    (hst : t = s)
    (hf : ∀ r : Fin6, cNormSq F (vecAt6 v r) = d)
    (hu : ∀ i : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F
      (cMul F (cConj F (matCol6 H i).x0) v.x0) (cMul F (cConj F (matCol6 H i).x1) v.x1))
      (cMul F (cConj F (matCol6 H i).x2) v.x2)) (cMul F (cConj F (matCol6 H i).x3) v.x3))
      (cMul F (cConj F (matCol6 H i).x4) v.x4)) (cMul F (cConj F (matCol6 H i).x5) v.x5)) = s) :
    IsUnbiasedToPair (complexOps F) H (cReal F d) (cReal F t) v := by
  rw [hst]; exact mkUnbiasedFromRawFn F hf hu

theorem rawUnbiased6_iff_pair {R : Type} (F : OrderedF6Field R)
    (H : Mat6 (ComplexOver R)) (u : Vec6 (ComplexOver R)) (d s : R) :
    ((cNormSq F u.x0 = d ∧ cNormSq F u.x1 = d ∧ cNormSq F u.x2 = d ∧
      cNormSq F u.x3 = d ∧ cNormSq F u.x4 = d ∧ cNormSq F u.x5 = d) ∧
     (cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F
        (cMul F (cConj F H.c0.x0) u.x0) (cMul F (cConj F H.c0.x1) u.x1))
        (cMul F (cConj F H.c0.x2) u.x2)) (cMul F (cConj F H.c0.x3) u.x3))
        (cMul F (cConj F H.c0.x4) u.x4)) (cMul F (cConj F H.c0.x5) u.x5)) = s ∧
      cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F
        (cMul F (cConj F H.c1.x0) u.x0) (cMul F (cConj F H.c1.x1) u.x1))
        (cMul F (cConj F H.c1.x2) u.x2)) (cMul F (cConj F H.c1.x3) u.x3))
        (cMul F (cConj F H.c1.x4) u.x4)) (cMul F (cConj F H.c1.x5) u.x5)) = s ∧
      cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F
        (cMul F (cConj F H.c2.x0) u.x0) (cMul F (cConj F H.c2.x1) u.x1))
        (cMul F (cConj F H.c2.x2) u.x2)) (cMul F (cConj F H.c2.x3) u.x3))
        (cMul F (cConj F H.c2.x4) u.x4)) (cMul F (cConj F H.c2.x5) u.x5)) = s ∧
      cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F
        (cMul F (cConj F H.c3.x0) u.x0) (cMul F (cConj F H.c3.x1) u.x1))
        (cMul F (cConj F H.c3.x2) u.x2)) (cMul F (cConj F H.c3.x3) u.x3))
        (cMul F (cConj F H.c3.x4) u.x4)) (cMul F (cConj F H.c3.x5) u.x5)) = s ∧
      cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F
        (cMul F (cConj F H.c4.x0) u.x0) (cMul F (cConj F H.c4.x1) u.x1))
        (cMul F (cConj F H.c4.x2) u.x2)) (cMul F (cConj F H.c4.x3) u.x3))
        (cMul F (cConj F H.c4.x4) u.x4)) (cMul F (cConj F H.c4.x5) u.x5)) = s ∧
      cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F
        (cMul F (cConj F H.c5.x0) u.x0) (cMul F (cConj F H.c5.x1) u.x1))
        (cMul F (cConj F H.c5.x2) u.x2)) (cMul F (cConj F H.c5.x3) u.x3))
        (cMul F (cConj F H.c5.x4) u.x4)) (cMul F (cConj F H.c5.x5) u.x5)) = s)) ↔
    IsUnbiasedToPair (complexOps F) H (cReal F d) (cReal F s) u := by
  refine ⟨fun h => mkUnbiasedFromRaw6_scaled F rfl h.1 h.2, fun hp => ?_⟩
  have col_eq : ∀ j : Fin6,
      cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F
        (cMul F (cConj F (matCol6 H j).x0) u.x0) (cMul F (cConj F (matCol6 H j).x1) u.x1))
        (cMul F (cConj F (matCol6 H j).x2) u.x2)) (cMul F (cConj F (matCol6 H j).x3) u.x3))
        (cMul F (cConj F (matCol6 H j).x4) u.x4)) (cMul F (cConj F (matCol6 H j).x5) u.x5)) = s := fun j => by
    rw [rawInner6_eq]; exact unbiased_col_at6 F hp j
  exact ⟨⟨flat_at6 F hp.1 .f0, flat_at6 F hp.1 .f1, flat_at6 F hp.1 .f2,
          flat_at6 F hp.1 .f3, flat_at6 F hp.1 .f4, flat_at6 F hp.1 .f5⟩,
         ⟨col_eq .f0, col_eq .f1, col_eq .f2, col_eq .f3, col_eq .f4, col_eq .f5⟩⟩

theorem unbiased_scaleMat6_unitary_iff {R : Type} (F : OrderedF6Field R)
    (H : Mat6 (ComplexOver R)) {s : ComplexOver R}
    (hs : F.mul (rNat F 6) (cNormSq F s) = F.one) (u : Vec6 (ComplexOver R)) :
    IsUnbiasedToPair (complexOps F) (scaleMat6 (complexOps F) s H)
      (cReal F (cNormSq F s)) (cReal F (cNormSq F s)) u ↔
    IsUnbiasedToPair (complexOps F) H
      (cReal F (cNormSq F s)) (cReal F (F.mul (rNat F 6) (cNormSq F s))) u := by
  have hs_sq_ne : cNormSq F s ≠ F.zero := fun h0 =>
    rPos_ne_zero F F.pos_one (by rw [← hs, h0, rMul_zero])
  have hu1 : scaleVec6 (complexOps F) (cOne F) u = u := by
    cases u; unfold scaleVec6; dsimp only [complexOps]
    rw [cOne_mul, cOne_mul, cOne_mul, cOne_mul, cOne_mul, cOne_mul]
  have hcol_scale : ∀ j : Fin6,
      cNormSq F (inner6 (complexOps F) (matCol6 (scaleMat6 (complexOps F) s H) j) u) =
      F.mul (cNormSq F s) (cNormSq F (inner6 (complexOps F) (matCol6 H j) u)) := fun j => by
    have hj : matCol6 (scaleMat6 (complexOps F) s H) j = scaleVec6 (complexOps F) s (matCol6 H j) := by
      cases j <;> rfl
    have hip : inner6 (complexOps F) (matCol6 (scaleMat6 (complexOps F) s H) j) u =
               cMul F (cMul F (cConj F s) (cOne F)) (inner6 (complexOps F) (matCol6 H j) u) := by
      rw [hj, ← inner6_scaleVec6, hu1]
    rw [hip, cMul_one, cNormSq_mul, cNormSq_conj]
  refine ⟨fun hL => ⟨hL.1, ?_⟩, fun hR => ⟨hR.1, ?_⟩⟩
  · have hc : ∀ j : Fin6, normSqElem (complexOps F) (inner6 (complexOps F) (matCol6 H j) u) =
        cReal F (F.mul (rNat F 6) (cNormSq F s)) := fun j => by
      have h1 := unbiased_col_at6 F hL j
      rw [hcol_scale j] at h1
      have h2 : F.mul (cNormSq F s) (cNormSq F (inner6 (complexOps F) (matCol6 H j) u)) =
                F.mul (cNormSq F s) F.one := h1.trans (rMul_one F (cNormSq F s)).symm
      rw [cNormSq_eq_elem, rMul_left_cancel F hs_sq_ne h2, hs]
    exact ⟨hc .f0, hc .f1, hc .f2, hc .f3, hc .f4, hc .f5⟩
  · have hc : ∀ j : Fin6,
        normSqElem (complexOps F) (inner6 (complexOps F) (matCol6 (scaleMat6 (complexOps F) s H) j) u) =
        cReal F (cNormSq F s) := fun j => by
      have h1 := unbiased_col_at6 F hR j
      rw [cNormSq_eq_elem, hcol_scale j, h1, hs, rMul_one]
    exact ⟨hc .f0, hc .f1, hc .f2, hc .f3, hc .f4, hc .f5⟩

/-- **Zero-Opacity Unpacked Bidirectional (`↔`) 48-Root Classification for `symH 1 = F_2 ⊗ F_3`** (`d > 0`). -/
theorem grassl_48_unbiased_symH1_raw_iff {R : Type} (F : OrderedF6Field R) {d : R} (hd : F.Pos d)
    (u : Vec6 (ComplexOver R)) :
    ((cNormSq F u.x0 = d ∧ cNormSq F u.x1 = d ∧ cNormSq F u.x2 = d ∧ cNormSq F u.x3 = d ∧ cNormSq F u.x4 = d ∧ cNormSq F u.x5 = d) ∧
     (cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c0.x0) u.x0) (cMul F (cConj F (symH1C F).c0.x1) u.x1)) (cMul F (cConj F (symH1C F).c0.x2) u.x2)) (cMul F (cConj F (symH1C F).c0.x3) u.x3)) (cMul F (cConj F (symH1C F).c0.x4) u.x4)) (cMul F (cConj F (symH1C F).c0.x5) u.x5)) = (F.mul (rNat F 6) d) ∧
      cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c1.x0) u.x0) (cMul F (cConj F (symH1C F).c1.x1) u.x1)) (cMul F (cConj F (symH1C F).c1.x2) u.x2)) (cMul F (cConj F (symH1C F).c1.x3) u.x3)) (cMul F (cConj F (symH1C F).c1.x4) u.x4)) (cMul F (cConj F (symH1C F).c1.x5) u.x5)) = (F.mul (rNat F 6) d) ∧
      cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c2.x0) u.x0) (cMul F (cConj F (symH1C F).c2.x1) u.x1)) (cMul F (cConj F (symH1C F).c2.x2) u.x2)) (cMul F (cConj F (symH1C F).c2.x3) u.x3)) (cMul F (cConj F (symH1C F).c2.x4) u.x4)) (cMul F (cConj F (symH1C F).c2.x5) u.x5)) = (F.mul (rNat F 6) d) ∧
      cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c3.x0) u.x0) (cMul F (cConj F (symH1C F).c3.x1) u.x1)) (cMul F (cConj F (symH1C F).c3.x2) u.x2)) (cMul F (cConj F (symH1C F).c3.x3) u.x3)) (cMul F (cConj F (symH1C F).c3.x4) u.x4)) (cMul F (cConj F (symH1C F).c3.x5) u.x5)) = (F.mul (rNat F 6) d) ∧
      cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c4.x0) u.x0) (cMul F (cConj F (symH1C F).c4.x1) u.x1)) (cMul F (cConj F (symH1C F).c4.x2) u.x2)) (cMul F (cConj F (symH1C F).c4.x3) u.x3)) (cMul F (cConj F (symH1C F).c4.x4) u.x4)) (cMul F (cConj F (symH1C F).c4.x5) u.x5)) = (F.mul (rNat F 6) d) ∧
      cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c5.x0) u.x0) (cMul F (cConj F (symH1C F).c5.x1) u.x1)) (cMul F (cConj F (symH1C F).c5.x2) u.x2)) (cMul F (cConj F (symH1C F).c5.x3) u.x3)) (cMul F (cConj F (symH1C F).c5.x4) u.x4)) (cMul F (cConj F (symH1C F).c5.x5) u.x5)) = (F.mul (rNat F 6) d))) ↔
    (cNormSq F u.x0 = d ∧
     ∃ code : Code5, Mem code codes48 ∧ u = scaleVec6 (complexOps F) u.x0 (embedCode F code)) := by
  exact (rawUnbiased6_iff_pair F (symH1C F) u d (F.mul (rNat F 6) d)).trans (grassl_48_unbiased_symH1_iff F hd u)

/-- **Zero-Opacity Unpacked Bidirectional (`↔`) 48-Root Classification for `DFT-6`** (`d > 0`). -/
theorem grassl_48_unbiased_dft6_raw_iff {R : Type} (F : OrderedF6Field R) {d : R} (hd : F.Pos d)
    (u : Vec6 (ComplexOver R)) :
    ((cNormSq F u.x0 = d ∧ cNormSq F u.x1 = d ∧ cNormSq F u.x2 = d ∧ cNormSq F u.x3 = d ∧ cNormSq F u.x4 = d ∧ cNormSq F u.x5 = d) ∧
     (cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c0.x0) u.x0) (cMul F (cConj F (dft6C F).c0.x1) u.x1)) (cMul F (cConj F (dft6C F).c0.x2) u.x2)) (cMul F (cConj F (dft6C F).c0.x3) u.x3)) (cMul F (cConj F (dft6C F).c0.x4) u.x4)) (cMul F (cConj F (dft6C F).c0.x5) u.x5)) = (F.mul (rNat F 6) d) ∧
      cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c1.x0) u.x0) (cMul F (cConj F (dft6C F).c1.x1) u.x1)) (cMul F (cConj F (dft6C F).c1.x2) u.x2)) (cMul F (cConj F (dft6C F).c1.x3) u.x3)) (cMul F (cConj F (dft6C F).c1.x4) u.x4)) (cMul F (cConj F (dft6C F).c1.x5) u.x5)) = (F.mul (rNat F 6) d) ∧
      cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c2.x0) u.x0) (cMul F (cConj F (dft6C F).c2.x1) u.x1)) (cMul F (cConj F (dft6C F).c2.x2) u.x2)) (cMul F (cConj F (dft6C F).c2.x3) u.x3)) (cMul F (cConj F (dft6C F).c2.x4) u.x4)) (cMul F (cConj F (dft6C F).c2.x5) u.x5)) = (F.mul (rNat F 6) d) ∧
      cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c3.x0) u.x0) (cMul F (cConj F (dft6C F).c3.x1) u.x1)) (cMul F (cConj F (dft6C F).c3.x2) u.x2)) (cMul F (cConj F (dft6C F).c3.x3) u.x3)) (cMul F (cConj F (dft6C F).c3.x4) u.x4)) (cMul F (cConj F (dft6C F).c3.x5) u.x5)) = (F.mul (rNat F 6) d) ∧
      cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c4.x0) u.x0) (cMul F (cConj F (dft6C F).c4.x1) u.x1)) (cMul F (cConj F (dft6C F).c4.x2) u.x2)) (cMul F (cConj F (dft6C F).c4.x3) u.x3)) (cMul F (cConj F (dft6C F).c4.x4) u.x4)) (cMul F (cConj F (dft6C F).c4.x5) u.x5)) = (F.mul (rNat F 6) d) ∧
      cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c5.x0) u.x0) (cMul F (cConj F (dft6C F).c5.x1) u.x1)) (cMul F (cConj F (dft6C F).c5.x2) u.x2)) (cMul F (cConj F (dft6C F).c5.x3) u.x3)) (cMul F (cConj F (dft6C F).c5.x4) u.x4)) (cMul F (cConj F (dft6C F).c5.x5) u.x5)) = (F.mul (rNat F 6) d))) ↔
    (cNormSq F u.x0 = d ∧
     ∃ code : Code5, Mem code codes48 ∧ u = scaleVec6 (complexOps F) u.x0 (crtPermVec6 (embedCode F code))) := by
  exact (rawUnbiased6_iff_pair F (dft6C F) u d (F.mul (rNat F 6) d)).trans (grassl_48_unbiased_dft6_iff F hd u)

/-- **Zero-Opacity Orthonormal Unitary (`6 |s|^2 = 1`) Bidirectional (`↔`) 48-Root Classification for `(F_2 ⊗ F_3) / √6`**. -/
theorem grassl_48_unbiased_unitary_symH1_raw_iff {R : Type} (F : OrderedF6Field R) {s : ComplexOver R} (hs : F.mul (rNat F 6) (cNormSq F s) = F.one)
    (u : Vec6 (ComplexOver R)) :
    ((cNormSq F u.x0 = (cNormSq F s) ∧ cNormSq F u.x1 = (cNormSq F s) ∧ cNormSq F u.x2 = (cNormSq F s) ∧ cNormSq F u.x3 = (cNormSq F s) ∧ cNormSq F u.x4 = (cNormSq F s) ∧ cNormSq F u.x5 = (cNormSq F s)) ∧
     (cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x0) u.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x1) u.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x2) u.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x3) u.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x4) u.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x5) u.x5)) = (cNormSq F s) ∧
      cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x0) u.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x1) u.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x2) u.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x3) u.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x4) u.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x5) u.x5)) = (cNormSq F s) ∧
      cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x0) u.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x1) u.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x2) u.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x3) u.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x4) u.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x5) u.x5)) = (cNormSq F s) ∧
      cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x0) u.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x1) u.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x2) u.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x3) u.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x4) u.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x5) u.x5)) = (cNormSq F s) ∧
      cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x0) u.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x1) u.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x2) u.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x3) u.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x4) u.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x5) u.x5)) = (cNormSq F s) ∧
      cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x0) u.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x1) u.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x2) u.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x3) u.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x4) u.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x5) u.x5)) = (cNormSq F s))) ↔
    (cNormSq F u.x0 = (cNormSq F s) ∧
     ∃ code : Code5, Mem code codes48 ∧ u = scaleVec6 (complexOps F) u.x0 (embedCode F code)) := by
  have hs_ne : s ≠ cZero F := fun h0 =>
    rPos_ne_zero F F.pos_one (by rw [← hs, h0, cNormSq_zero, rMul_zero])
  exact (rawUnbiased6_iff_pair F (scaleMat6 (complexOps F) s (symH1C F)) u (cNormSq F s) (cNormSq F s)).trans
    ((unbiased_scaleMat6_unitary_iff F (symH1C F) hs u).trans (grassl_48_unbiased_symH1_iff F (cNormSq_pos F hs_ne) u))

/-- **Zero-Opacity Orthonormal Unitary (`6 |s|^2 = 1`) Bidirectional (`↔`) 48-Root Classification for `DFT_6 / √6`**. -/
theorem grassl_48_unbiased_unitary_dft6_raw_iff {R : Type} (F : OrderedF6Field R) {s : ComplexOver R} (hs : F.mul (rNat F 6) (cNormSq F s) = F.one)
    (u : Vec6 (ComplexOver R)) :
    ((cNormSq F u.x0 = (cNormSq F s) ∧ cNormSq F u.x1 = (cNormSq F s) ∧ cNormSq F u.x2 = (cNormSq F s) ∧ cNormSq F u.x3 = (cNormSq F s) ∧ cNormSq F u.x4 = (cNormSq F s) ∧ cNormSq F u.x5 = (cNormSq F s)) ∧
     (cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x0) u.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x1) u.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x2) u.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x3) u.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x4) u.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x5) u.x5)) = (cNormSq F s) ∧
      cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x0) u.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x1) u.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x2) u.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x3) u.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x4) u.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x5) u.x5)) = (cNormSq F s) ∧
      cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x0) u.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x1) u.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x2) u.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x3) u.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x4) u.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x5) u.x5)) = (cNormSq F s) ∧
      cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x0) u.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x1) u.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x2) u.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x3) u.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x4) u.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x5) u.x5)) = (cNormSq F s) ∧
      cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x0) u.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x1) u.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x2) u.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x3) u.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x4) u.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x5) u.x5)) = (cNormSq F s) ∧
      cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x0) u.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x1) u.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x2) u.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x3) u.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x4) u.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x5) u.x5)) = (cNormSq F s))) ↔
    (cNormSq F u.x0 = (cNormSq F s) ∧
     ∃ code : Code5, Mem code codes48 ∧ u = scaleVec6 (complexOps F) u.x0 (crtPermVec6 (embedCode F code))) := by
  have hs_ne : s ≠ cZero F := fun h0 =>
    rPos_ne_zero F F.pos_one (by rw [← hs, h0, cNormSq_zero, rMul_zero])
  exact (rawUnbiased6_iff_pair F (scaleMat6 (complexOps F) s (dft6C F)) u (cNormSq F s) (cNormSq F s)).trans
    ((unbiased_scaleMat6_unitary_iff F (dft6C F) hs u).trans (grassl_48_unbiased_dft6_iff F (cNormSq_pos F hs_ne) u))

/-- **Zero-Opacity Unpacked 2-MUB Certification (`{I_6, symH 1}`, Hadamard scale `dH = 1`)**: Certifies all 57 raw Complex Hadamard & flat-coordinate equations of `symH 1 = F_2 ⊗ F_3`. -/
theorem m2_hadamard_symH1_two_mub_raw {R : Type} (F : OrderedF6Field R) :
    ((cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c0.x0) (symH1C F).c0.x0) (cMul F (cConj F (symH1C F).c0.x1) (symH1C F).c0.x1)) (cMul F (cConj F (symH1C F).c0.x2) (symH1C F).c0.x2)) (cMul F (cConj F (symH1C F).c0.x3) (symH1C F).c0.x3)) (cMul F (cConj F (symH1C F).c0.x4) (symH1C F).c0.x4)) (cMul F (cConj F (symH1C F).c0.x5) (symH1C F).c0.x5) = ⟨(rNat F 6), F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c1.x0) (symH1C F).c1.x0) (cMul F (cConj F (symH1C F).c1.x1) (symH1C F).c1.x1)) (cMul F (cConj F (symH1C F).c1.x2) (symH1C F).c1.x2)) (cMul F (cConj F (symH1C F).c1.x3) (symH1C F).c1.x3)) (cMul F (cConj F (symH1C F).c1.x4) (symH1C F).c1.x4)) (cMul F (cConj F (symH1C F).c1.x5) (symH1C F).c1.x5) = ⟨(rNat F 6), F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c2.x0) (symH1C F).c2.x0) (cMul F (cConj F (symH1C F).c2.x1) (symH1C F).c2.x1)) (cMul F (cConj F (symH1C F).c2.x2) (symH1C F).c2.x2)) (cMul F (cConj F (symH1C F).c2.x3) (symH1C F).c2.x3)) (cMul F (cConj F (symH1C F).c2.x4) (symH1C F).c2.x4)) (cMul F (cConj F (symH1C F).c2.x5) (symH1C F).c2.x5) = ⟨(rNat F 6), F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c3.x0) (symH1C F).c3.x0) (cMul F (cConj F (symH1C F).c3.x1) (symH1C F).c3.x1)) (cMul F (cConj F (symH1C F).c3.x2) (symH1C F).c3.x2)) (cMul F (cConj F (symH1C F).c3.x3) (symH1C F).c3.x3)) (cMul F (cConj F (symH1C F).c3.x4) (symH1C F).c3.x4)) (cMul F (cConj F (symH1C F).c3.x5) (symH1C F).c3.x5) = ⟨(rNat F 6), F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c4.x0) (symH1C F).c4.x0) (cMul F (cConj F (symH1C F).c4.x1) (symH1C F).c4.x1)) (cMul F (cConj F (symH1C F).c4.x2) (symH1C F).c4.x2)) (cMul F (cConj F (symH1C F).c4.x3) (symH1C F).c4.x3)) (cMul F (cConj F (symH1C F).c4.x4) (symH1C F).c4.x4)) (cMul F (cConj F (symH1C F).c4.x5) (symH1C F).c4.x5) = ⟨(rNat F 6), F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c5.x0) (symH1C F).c5.x0) (cMul F (cConj F (symH1C F).c5.x1) (symH1C F).c5.x1)) (cMul F (cConj F (symH1C F).c5.x2) (symH1C F).c5.x2)) (cMul F (cConj F (symH1C F).c5.x3) (symH1C F).c5.x3)) (cMul F (cConj F (symH1C F).c5.x4) (symH1C F).c5.x4)) (cMul F (cConj F (symH1C F).c5.x5) (symH1C F).c5.x5) = ⟨(rNat F 6), F.zero⟩)) ∧
    ((cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c0.x0) (symH1C F).c1.x0) (cMul F (cConj F (symH1C F).c0.x1) (symH1C F).c1.x1)) (cMul F (cConj F (symH1C F).c0.x2) (symH1C F).c1.x2)) (cMul F (cConj F (symH1C F).c0.x3) (symH1C F).c1.x3)) (cMul F (cConj F (symH1C F).c0.x4) (symH1C F).c1.x4)) (cMul F (cConj F (symH1C F).c0.x5) (symH1C F).c1.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c0.x0) (symH1C F).c2.x0) (cMul F (cConj F (symH1C F).c0.x1) (symH1C F).c2.x1)) (cMul F (cConj F (symH1C F).c0.x2) (symH1C F).c2.x2)) (cMul F (cConj F (symH1C F).c0.x3) (symH1C F).c2.x3)) (cMul F (cConj F (symH1C F).c0.x4) (symH1C F).c2.x4)) (cMul F (cConj F (symH1C F).c0.x5) (symH1C F).c2.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c0.x0) (symH1C F).c3.x0) (cMul F (cConj F (symH1C F).c0.x1) (symH1C F).c3.x1)) (cMul F (cConj F (symH1C F).c0.x2) (symH1C F).c3.x2)) (cMul F (cConj F (symH1C F).c0.x3) (symH1C F).c3.x3)) (cMul F (cConj F (symH1C F).c0.x4) (symH1C F).c3.x4)) (cMul F (cConj F (symH1C F).c0.x5) (symH1C F).c3.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c0.x0) (symH1C F).c4.x0) (cMul F (cConj F (symH1C F).c0.x1) (symH1C F).c4.x1)) (cMul F (cConj F (symH1C F).c0.x2) (symH1C F).c4.x2)) (cMul F (cConj F (symH1C F).c0.x3) (symH1C F).c4.x3)) (cMul F (cConj F (symH1C F).c0.x4) (symH1C F).c4.x4)) (cMul F (cConj F (symH1C F).c0.x5) (symH1C F).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c0.x0) (symH1C F).c5.x0) (cMul F (cConj F (symH1C F).c0.x1) (symH1C F).c5.x1)) (cMul F (cConj F (symH1C F).c0.x2) (symH1C F).c5.x2)) (cMul F (cConj F (symH1C F).c0.x3) (symH1C F).c5.x3)) (cMul F (cConj F (symH1C F).c0.x4) (symH1C F).c5.x4)) (cMul F (cConj F (symH1C F).c0.x5) (symH1C F).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c1.x0) (symH1C F).c2.x0) (cMul F (cConj F (symH1C F).c1.x1) (symH1C F).c2.x1)) (cMul F (cConj F (symH1C F).c1.x2) (symH1C F).c2.x2)) (cMul F (cConj F (symH1C F).c1.x3) (symH1C F).c2.x3)) (cMul F (cConj F (symH1C F).c1.x4) (symH1C F).c2.x4)) (cMul F (cConj F (symH1C F).c1.x5) (symH1C F).c2.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c1.x0) (symH1C F).c3.x0) (cMul F (cConj F (symH1C F).c1.x1) (symH1C F).c3.x1)) (cMul F (cConj F (symH1C F).c1.x2) (symH1C F).c3.x2)) (cMul F (cConj F (symH1C F).c1.x3) (symH1C F).c3.x3)) (cMul F (cConj F (symH1C F).c1.x4) (symH1C F).c3.x4)) (cMul F (cConj F (symH1C F).c1.x5) (symH1C F).c3.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c1.x0) (symH1C F).c4.x0) (cMul F (cConj F (symH1C F).c1.x1) (symH1C F).c4.x1)) (cMul F (cConj F (symH1C F).c1.x2) (symH1C F).c4.x2)) (cMul F (cConj F (symH1C F).c1.x3) (symH1C F).c4.x3)) (cMul F (cConj F (symH1C F).c1.x4) (symH1C F).c4.x4)) (cMul F (cConj F (symH1C F).c1.x5) (symH1C F).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c1.x0) (symH1C F).c5.x0) (cMul F (cConj F (symH1C F).c1.x1) (symH1C F).c5.x1)) (cMul F (cConj F (symH1C F).c1.x2) (symH1C F).c5.x2)) (cMul F (cConj F (symH1C F).c1.x3) (symH1C F).c5.x3)) (cMul F (cConj F (symH1C F).c1.x4) (symH1C F).c5.x4)) (cMul F (cConj F (symH1C F).c1.x5) (symH1C F).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c2.x0) (symH1C F).c3.x0) (cMul F (cConj F (symH1C F).c2.x1) (symH1C F).c3.x1)) (cMul F (cConj F (symH1C F).c2.x2) (symH1C F).c3.x2)) (cMul F (cConj F (symH1C F).c2.x3) (symH1C F).c3.x3)) (cMul F (cConj F (symH1C F).c2.x4) (symH1C F).c3.x4)) (cMul F (cConj F (symH1C F).c2.x5) (symH1C F).c3.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c2.x0) (symH1C F).c4.x0) (cMul F (cConj F (symH1C F).c2.x1) (symH1C F).c4.x1)) (cMul F (cConj F (symH1C F).c2.x2) (symH1C F).c4.x2)) (cMul F (cConj F (symH1C F).c2.x3) (symH1C F).c4.x3)) (cMul F (cConj F (symH1C F).c2.x4) (symH1C F).c4.x4)) (cMul F (cConj F (symH1C F).c2.x5) (symH1C F).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c2.x0) (symH1C F).c5.x0) (cMul F (cConj F (symH1C F).c2.x1) (symH1C F).c5.x1)) (cMul F (cConj F (symH1C F).c2.x2) (symH1C F).c5.x2)) (cMul F (cConj F (symH1C F).c2.x3) (symH1C F).c5.x3)) (cMul F (cConj F (symH1C F).c2.x4) (symH1C F).c5.x4)) (cMul F (cConj F (symH1C F).c2.x5) (symH1C F).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c3.x0) (symH1C F).c4.x0) (cMul F (cConj F (symH1C F).c3.x1) (symH1C F).c4.x1)) (cMul F (cConj F (symH1C F).c3.x2) (symH1C F).c4.x2)) (cMul F (cConj F (symH1C F).c3.x3) (symH1C F).c4.x3)) (cMul F (cConj F (symH1C F).c3.x4) (symH1C F).c4.x4)) (cMul F (cConj F (symH1C F).c3.x5) (symH1C F).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c3.x0) (symH1C F).c5.x0) (cMul F (cConj F (symH1C F).c3.x1) (symH1C F).c5.x1)) (cMul F (cConj F (symH1C F).c3.x2) (symH1C F).c5.x2)) (cMul F (cConj F (symH1C F).c3.x3) (symH1C F).c5.x3)) (cMul F (cConj F (symH1C F).c3.x4) (symH1C F).c5.x4)) (cMul F (cConj F (symH1C F).c3.x5) (symH1C F).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c4.x0) (symH1C F).c5.x0) (cMul F (cConj F (symH1C F).c4.x1) (symH1C F).c5.x1)) (cMul F (cConj F (symH1C F).c4.x2) (symH1C F).c5.x2)) (cMul F (cConj F (symH1C F).c4.x3) (symH1C F).c5.x3)) (cMul F (cConj F (symH1C F).c4.x4) (symH1C F).c5.x4)) (cMul F (cConj F (symH1C F).c4.x5) (symH1C F).c5.x5) = ⟨F.zero, F.zero⟩)) ∧
    ((cNormSq F (symH1C F).c0.x0 = F.one ∧ cNormSq F (symH1C F).c0.x1 = F.one ∧ cNormSq F (symH1C F).c0.x2 = F.one ∧ cNormSq F (symH1C F).c0.x3 = F.one ∧ cNormSq F (symH1C F).c0.x4 = F.one ∧ cNormSq F (symH1C F).c0.x5 = F.one) ∧
      (cNormSq F (symH1C F).c1.x0 = F.one ∧ cNormSq F (symH1C F).c1.x1 = F.one ∧ cNormSq F (symH1C F).c1.x2 = F.one ∧ cNormSq F (symH1C F).c1.x3 = F.one ∧ cNormSq F (symH1C F).c1.x4 = F.one ∧ cNormSq F (symH1C F).c1.x5 = F.one) ∧
      (cNormSq F (symH1C F).c2.x0 = F.one ∧ cNormSq F (symH1C F).c2.x1 = F.one ∧ cNormSq F (symH1C F).c2.x2 = F.one ∧ cNormSq F (symH1C F).c2.x3 = F.one ∧ cNormSq F (symH1C F).c2.x4 = F.one ∧ cNormSq F (symH1C F).c2.x5 = F.one) ∧
      (cNormSq F (symH1C F).c3.x0 = F.one ∧ cNormSq F (symH1C F).c3.x1 = F.one ∧ cNormSq F (symH1C F).c3.x2 = F.one ∧ cNormSq F (symH1C F).c3.x3 = F.one ∧ cNormSq F (symH1C F).c3.x4 = F.one ∧ cNormSq F (symH1C F).c3.x5 = F.one) ∧
      (cNormSq F (symH1C F).c4.x0 = F.one ∧ cNormSq F (symH1C F).c4.x1 = F.one ∧ cNormSq F (symH1C F).c4.x2 = F.one ∧ cNormSq F (symH1C F).c4.x3 = F.one ∧ cNormSq F (symH1C F).c4.x4 = F.one ∧ cNormSq F (symH1C F).c4.x5 = F.one) ∧
      (cNormSq F (symH1C F).c5.x0 = F.one ∧ cNormSq F (symH1C F).c5.x1 = F.one ∧ cNormSq F (symH1C F).c5.x2 = F.one ∧ cNormSq F (symH1C F).c5.x3 = F.one ∧ cNormSq F (symH1C F).c5.x4 = F.one ∧ cNormSq F (symH1C F).c5.x5 = F.one)) := by
  have h3 := m2_isolated_triple_is_three_mub F
  have hHu := h3.2.2.2.2.2.2.1
  have mkF : ∀ {v : Vec6 (ComplexOver R)}, HasFlatCoords (complexOps F) (cReal F F.one) v →
      (cNormSq F v.x0 = F.one ∧ cNormSq F v.x1 = F.one ∧ cNormSq F v.x2 = F.one ∧
       cNormSq F v.x3 = F.one ∧ cNormSq F v.x4 = F.one ∧ cNormSq F v.x5 = F.one) :=
    fun hv => ⟨flat_at6 F hv .f0, flat_at6 F hv .f1, flat_at6 F hv .f2,
               flat_at6 F hv .f3, flat_at6 F hv .f4, flat_at6 F hv .f5⟩
  exact ⟨⟨(rawInner6_eq F _ _).trans hHu.1, (rawInner6_eq F _ _).trans hHu.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.1⟩,
         ⟨(rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
         ⟨mkF h3.1, mkF h3.2.1, mkF h3.2.2.1, mkF h3.2.2.2.1, mkF h3.2.2.2.2.1, mkF h3.2.2.2.2.2.1⟩⟩

/-- **Zero-Opacity Unpacked 2-MUB Certification (`{I_6, DFT_6}`, Hadamard scale `dH = 1`)**: Certifies all 57 raw Complex Hadamard & flat-coordinate equations of `DFT-6`. -/
theorem m2_hadamard_dft6_two_mub_raw {R : Type} (F : OrderedF6Field R) :
    ((cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c0.x0) (dft6C F).c0.x0) (cMul F (cConj F (dft6C F).c0.x1) (dft6C F).c0.x1)) (cMul F (cConj F (dft6C F).c0.x2) (dft6C F).c0.x2)) (cMul F (cConj F (dft6C F).c0.x3) (dft6C F).c0.x3)) (cMul F (cConj F (dft6C F).c0.x4) (dft6C F).c0.x4)) (cMul F (cConj F (dft6C F).c0.x5) (dft6C F).c0.x5) = ⟨(rNat F 6), F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c1.x0) (dft6C F).c1.x0) (cMul F (cConj F (dft6C F).c1.x1) (dft6C F).c1.x1)) (cMul F (cConj F (dft6C F).c1.x2) (dft6C F).c1.x2)) (cMul F (cConj F (dft6C F).c1.x3) (dft6C F).c1.x3)) (cMul F (cConj F (dft6C F).c1.x4) (dft6C F).c1.x4)) (cMul F (cConj F (dft6C F).c1.x5) (dft6C F).c1.x5) = ⟨(rNat F 6), F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c2.x0) (dft6C F).c2.x0) (cMul F (cConj F (dft6C F).c2.x1) (dft6C F).c2.x1)) (cMul F (cConj F (dft6C F).c2.x2) (dft6C F).c2.x2)) (cMul F (cConj F (dft6C F).c2.x3) (dft6C F).c2.x3)) (cMul F (cConj F (dft6C F).c2.x4) (dft6C F).c2.x4)) (cMul F (cConj F (dft6C F).c2.x5) (dft6C F).c2.x5) = ⟨(rNat F 6), F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c3.x0) (dft6C F).c3.x0) (cMul F (cConj F (dft6C F).c3.x1) (dft6C F).c3.x1)) (cMul F (cConj F (dft6C F).c3.x2) (dft6C F).c3.x2)) (cMul F (cConj F (dft6C F).c3.x3) (dft6C F).c3.x3)) (cMul F (cConj F (dft6C F).c3.x4) (dft6C F).c3.x4)) (cMul F (cConj F (dft6C F).c3.x5) (dft6C F).c3.x5) = ⟨(rNat F 6), F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c4.x0) (dft6C F).c4.x0) (cMul F (cConj F (dft6C F).c4.x1) (dft6C F).c4.x1)) (cMul F (cConj F (dft6C F).c4.x2) (dft6C F).c4.x2)) (cMul F (cConj F (dft6C F).c4.x3) (dft6C F).c4.x3)) (cMul F (cConj F (dft6C F).c4.x4) (dft6C F).c4.x4)) (cMul F (cConj F (dft6C F).c4.x5) (dft6C F).c4.x5) = ⟨(rNat F 6), F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c5.x0) (dft6C F).c5.x0) (cMul F (cConj F (dft6C F).c5.x1) (dft6C F).c5.x1)) (cMul F (cConj F (dft6C F).c5.x2) (dft6C F).c5.x2)) (cMul F (cConj F (dft6C F).c5.x3) (dft6C F).c5.x3)) (cMul F (cConj F (dft6C F).c5.x4) (dft6C F).c5.x4)) (cMul F (cConj F (dft6C F).c5.x5) (dft6C F).c5.x5) = ⟨(rNat F 6), F.zero⟩)) ∧
    ((cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c0.x0) (dft6C F).c1.x0) (cMul F (cConj F (dft6C F).c0.x1) (dft6C F).c1.x1)) (cMul F (cConj F (dft6C F).c0.x2) (dft6C F).c1.x2)) (cMul F (cConj F (dft6C F).c0.x3) (dft6C F).c1.x3)) (cMul F (cConj F (dft6C F).c0.x4) (dft6C F).c1.x4)) (cMul F (cConj F (dft6C F).c0.x5) (dft6C F).c1.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c0.x0) (dft6C F).c2.x0) (cMul F (cConj F (dft6C F).c0.x1) (dft6C F).c2.x1)) (cMul F (cConj F (dft6C F).c0.x2) (dft6C F).c2.x2)) (cMul F (cConj F (dft6C F).c0.x3) (dft6C F).c2.x3)) (cMul F (cConj F (dft6C F).c0.x4) (dft6C F).c2.x4)) (cMul F (cConj F (dft6C F).c0.x5) (dft6C F).c2.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c0.x0) (dft6C F).c3.x0) (cMul F (cConj F (dft6C F).c0.x1) (dft6C F).c3.x1)) (cMul F (cConj F (dft6C F).c0.x2) (dft6C F).c3.x2)) (cMul F (cConj F (dft6C F).c0.x3) (dft6C F).c3.x3)) (cMul F (cConj F (dft6C F).c0.x4) (dft6C F).c3.x4)) (cMul F (cConj F (dft6C F).c0.x5) (dft6C F).c3.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c0.x0) (dft6C F).c4.x0) (cMul F (cConj F (dft6C F).c0.x1) (dft6C F).c4.x1)) (cMul F (cConj F (dft6C F).c0.x2) (dft6C F).c4.x2)) (cMul F (cConj F (dft6C F).c0.x3) (dft6C F).c4.x3)) (cMul F (cConj F (dft6C F).c0.x4) (dft6C F).c4.x4)) (cMul F (cConj F (dft6C F).c0.x5) (dft6C F).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c0.x0) (dft6C F).c5.x0) (cMul F (cConj F (dft6C F).c0.x1) (dft6C F).c5.x1)) (cMul F (cConj F (dft6C F).c0.x2) (dft6C F).c5.x2)) (cMul F (cConj F (dft6C F).c0.x3) (dft6C F).c5.x3)) (cMul F (cConj F (dft6C F).c0.x4) (dft6C F).c5.x4)) (cMul F (cConj F (dft6C F).c0.x5) (dft6C F).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c1.x0) (dft6C F).c2.x0) (cMul F (cConj F (dft6C F).c1.x1) (dft6C F).c2.x1)) (cMul F (cConj F (dft6C F).c1.x2) (dft6C F).c2.x2)) (cMul F (cConj F (dft6C F).c1.x3) (dft6C F).c2.x3)) (cMul F (cConj F (dft6C F).c1.x4) (dft6C F).c2.x4)) (cMul F (cConj F (dft6C F).c1.x5) (dft6C F).c2.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c1.x0) (dft6C F).c3.x0) (cMul F (cConj F (dft6C F).c1.x1) (dft6C F).c3.x1)) (cMul F (cConj F (dft6C F).c1.x2) (dft6C F).c3.x2)) (cMul F (cConj F (dft6C F).c1.x3) (dft6C F).c3.x3)) (cMul F (cConj F (dft6C F).c1.x4) (dft6C F).c3.x4)) (cMul F (cConj F (dft6C F).c1.x5) (dft6C F).c3.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c1.x0) (dft6C F).c4.x0) (cMul F (cConj F (dft6C F).c1.x1) (dft6C F).c4.x1)) (cMul F (cConj F (dft6C F).c1.x2) (dft6C F).c4.x2)) (cMul F (cConj F (dft6C F).c1.x3) (dft6C F).c4.x3)) (cMul F (cConj F (dft6C F).c1.x4) (dft6C F).c4.x4)) (cMul F (cConj F (dft6C F).c1.x5) (dft6C F).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c1.x0) (dft6C F).c5.x0) (cMul F (cConj F (dft6C F).c1.x1) (dft6C F).c5.x1)) (cMul F (cConj F (dft6C F).c1.x2) (dft6C F).c5.x2)) (cMul F (cConj F (dft6C F).c1.x3) (dft6C F).c5.x3)) (cMul F (cConj F (dft6C F).c1.x4) (dft6C F).c5.x4)) (cMul F (cConj F (dft6C F).c1.x5) (dft6C F).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c2.x0) (dft6C F).c3.x0) (cMul F (cConj F (dft6C F).c2.x1) (dft6C F).c3.x1)) (cMul F (cConj F (dft6C F).c2.x2) (dft6C F).c3.x2)) (cMul F (cConj F (dft6C F).c2.x3) (dft6C F).c3.x3)) (cMul F (cConj F (dft6C F).c2.x4) (dft6C F).c3.x4)) (cMul F (cConj F (dft6C F).c2.x5) (dft6C F).c3.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c2.x0) (dft6C F).c4.x0) (cMul F (cConj F (dft6C F).c2.x1) (dft6C F).c4.x1)) (cMul F (cConj F (dft6C F).c2.x2) (dft6C F).c4.x2)) (cMul F (cConj F (dft6C F).c2.x3) (dft6C F).c4.x3)) (cMul F (cConj F (dft6C F).c2.x4) (dft6C F).c4.x4)) (cMul F (cConj F (dft6C F).c2.x5) (dft6C F).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c2.x0) (dft6C F).c5.x0) (cMul F (cConj F (dft6C F).c2.x1) (dft6C F).c5.x1)) (cMul F (cConj F (dft6C F).c2.x2) (dft6C F).c5.x2)) (cMul F (cConj F (dft6C F).c2.x3) (dft6C F).c5.x3)) (cMul F (cConj F (dft6C F).c2.x4) (dft6C F).c5.x4)) (cMul F (cConj F (dft6C F).c2.x5) (dft6C F).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c3.x0) (dft6C F).c4.x0) (cMul F (cConj F (dft6C F).c3.x1) (dft6C F).c4.x1)) (cMul F (cConj F (dft6C F).c3.x2) (dft6C F).c4.x2)) (cMul F (cConj F (dft6C F).c3.x3) (dft6C F).c4.x3)) (cMul F (cConj F (dft6C F).c3.x4) (dft6C F).c4.x4)) (cMul F (cConj F (dft6C F).c3.x5) (dft6C F).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c3.x0) (dft6C F).c5.x0) (cMul F (cConj F (dft6C F).c3.x1) (dft6C F).c5.x1)) (cMul F (cConj F (dft6C F).c3.x2) (dft6C F).c5.x2)) (cMul F (cConj F (dft6C F).c3.x3) (dft6C F).c5.x3)) (cMul F (cConj F (dft6C F).c3.x4) (dft6C F).c5.x4)) (cMul F (cConj F (dft6C F).c3.x5) (dft6C F).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c4.x0) (dft6C F).c5.x0) (cMul F (cConj F (dft6C F).c4.x1) (dft6C F).c5.x1)) (cMul F (cConj F (dft6C F).c4.x2) (dft6C F).c5.x2)) (cMul F (cConj F (dft6C F).c4.x3) (dft6C F).c5.x3)) (cMul F (cConj F (dft6C F).c4.x4) (dft6C F).c5.x4)) (cMul F (cConj F (dft6C F).c4.x5) (dft6C F).c5.x5) = ⟨F.zero, F.zero⟩)) ∧
    ((cNormSq F (dft6C F).c0.x0 = F.one ∧ cNormSq F (dft6C F).c0.x1 = F.one ∧ cNormSq F (dft6C F).c0.x2 = F.one ∧ cNormSq F (dft6C F).c0.x3 = F.one ∧ cNormSq F (dft6C F).c0.x4 = F.one ∧ cNormSq F (dft6C F).c0.x5 = F.one) ∧
      (cNormSq F (dft6C F).c1.x0 = F.one ∧ cNormSq F (dft6C F).c1.x1 = F.one ∧ cNormSq F (dft6C F).c1.x2 = F.one ∧ cNormSq F (dft6C F).c1.x3 = F.one ∧ cNormSq F (dft6C F).c1.x4 = F.one ∧ cNormSq F (dft6C F).c1.x5 = F.one) ∧
      (cNormSq F (dft6C F).c2.x0 = F.one ∧ cNormSq F (dft6C F).c2.x1 = F.one ∧ cNormSq F (dft6C F).c2.x2 = F.one ∧ cNormSq F (dft6C F).c2.x3 = F.one ∧ cNormSq F (dft6C F).c2.x4 = F.one ∧ cNormSq F (dft6C F).c2.x5 = F.one) ∧
      (cNormSq F (dft6C F).c3.x0 = F.one ∧ cNormSq F (dft6C F).c3.x1 = F.one ∧ cNormSq F (dft6C F).c3.x2 = F.one ∧ cNormSq F (dft6C F).c3.x3 = F.one ∧ cNormSq F (dft6C F).c3.x4 = F.one ∧ cNormSq F (dft6C F).c3.x5 = F.one) ∧
      (cNormSq F (dft6C F).c4.x0 = F.one ∧ cNormSq F (dft6C F).c4.x1 = F.one ∧ cNormSq F (dft6C F).c4.x2 = F.one ∧ cNormSq F (dft6C F).c4.x3 = F.one ∧ cNormSq F (dft6C F).c4.x4 = F.one ∧ cNormSq F (dft6C F).c4.x5 = F.one) ∧
      (cNormSq F (dft6C F).c5.x0 = F.one ∧ cNormSq F (dft6C F).c5.x1 = F.one ∧ cNormSq F (dft6C F).c5.x2 = F.one ∧ cNormSq F (dft6C F).c5.x3 = F.one ∧ cNormSq F (dft6C F).c5.x4 = F.one ∧ cNormSq F (dft6C F).c5.x5 = F.one)) := by
  have h3 := m2_dft6_admits_three_mub F
  have hHu := h3.2.2.2.2.2.2.1
  have mkF : ∀ {v : Vec6 (ComplexOver R)}, HasFlatCoords (complexOps F) (cReal F F.one) v →
      (cNormSq F v.x0 = F.one ∧ cNormSq F v.x1 = F.one ∧ cNormSq F v.x2 = F.one ∧
       cNormSq F v.x3 = F.one ∧ cNormSq F v.x4 = F.one ∧ cNormSq F v.x5 = F.one) :=
    fun hv => ⟨flat_at6 F hv .f0, flat_at6 F hv .f1, flat_at6 F hv .f2,
               flat_at6 F hv .f3, flat_at6 F hv .f4, flat_at6 F hv .f5⟩
  exact ⟨⟨(rawInner6_eq F _ _).trans hHu.1, (rawInner6_eq F _ _).trans hHu.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.1⟩,
         ⟨(rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
         ⟨mkF h3.1, mkF h3.2.1, mkF h3.2.2.1, mkF h3.2.2.2.1, mkF h3.2.2.2.2.1, mkF h3.2.2.2.2.2.1⟩⟩

/-- **Zero-Opacity Unpacked Orthonormal Unitary 2-MUB Certification (`{I_6, s · symH 1}`, `6 |s|^2 = 1`)**: Certifies all 57 raw unitary & unbiasedness equations of `(F_2 ⊗ F_3) / √6`. -/
theorem m2_unitary_symH1_two_mub_raw {R : Type} (F : OrderedF6Field R)
    {s : ComplexOver R} (hs : F.mul (rNat F 6) (cNormSq F s) = F.one) :
    ((cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x0) (scaleMat6 (complexOps F) s (symH1C F)).c0.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x1) (scaleMat6 (complexOps F) s (symH1C F)).c0.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x2) (scaleMat6 (complexOps F) s (symH1C F)).c0.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x3) (scaleMat6 (complexOps F) s (symH1C F)).c0.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x4) (scaleMat6 (complexOps F) s (symH1C F)).c0.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x5) (scaleMat6 (complexOps F) s (symH1C F)).c0.x5) = ⟨F.one, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x0) (scaleMat6 (complexOps F) s (symH1C F)).c1.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x1) (scaleMat6 (complexOps F) s (symH1C F)).c1.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x2) (scaleMat6 (complexOps F) s (symH1C F)).c1.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x3) (scaleMat6 (complexOps F) s (symH1C F)).c1.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x4) (scaleMat6 (complexOps F) s (symH1C F)).c1.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x5) (scaleMat6 (complexOps F) s (symH1C F)).c1.x5) = ⟨F.one, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x0) (scaleMat6 (complexOps F) s (symH1C F)).c2.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x1) (scaleMat6 (complexOps F) s (symH1C F)).c2.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x2) (scaleMat6 (complexOps F) s (symH1C F)).c2.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x3) (scaleMat6 (complexOps F) s (symH1C F)).c2.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x4) (scaleMat6 (complexOps F) s (symH1C F)).c2.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x5) (scaleMat6 (complexOps F) s (symH1C F)).c2.x5) = ⟨F.one, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x0) (scaleMat6 (complexOps F) s (symH1C F)).c3.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x1) (scaleMat6 (complexOps F) s (symH1C F)).c3.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x2) (scaleMat6 (complexOps F) s (symH1C F)).c3.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x3) (scaleMat6 (complexOps F) s (symH1C F)).c3.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x4) (scaleMat6 (complexOps F) s (symH1C F)).c3.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x5) (scaleMat6 (complexOps F) s (symH1C F)).c3.x5) = ⟨F.one, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x0) (scaleMat6 (complexOps F) s (symH1C F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x1) (scaleMat6 (complexOps F) s (symH1C F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x2) (scaleMat6 (complexOps F) s (symH1C F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x3) (scaleMat6 (complexOps F) s (symH1C F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x4) (scaleMat6 (complexOps F) s (symH1C F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x5) (scaleMat6 (complexOps F) s (symH1C F)).c4.x5) = ⟨F.one, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x0) (scaleMat6 (complexOps F) s (symH1C F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x1) (scaleMat6 (complexOps F) s (symH1C F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x2) (scaleMat6 (complexOps F) s (symH1C F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x3) (scaleMat6 (complexOps F) s (symH1C F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x4) (scaleMat6 (complexOps F) s (symH1C F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x5) (scaleMat6 (complexOps F) s (symH1C F)).c5.x5) = ⟨F.one, F.zero⟩)) ∧
    ((cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x0) (scaleMat6 (complexOps F) s (symH1C F)).c1.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x1) (scaleMat6 (complexOps F) s (symH1C F)).c1.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x2) (scaleMat6 (complexOps F) s (symH1C F)).c1.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x3) (scaleMat6 (complexOps F) s (symH1C F)).c1.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x4) (scaleMat6 (complexOps F) s (symH1C F)).c1.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x5) (scaleMat6 (complexOps F) s (symH1C F)).c1.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x0) (scaleMat6 (complexOps F) s (symH1C F)).c2.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x1) (scaleMat6 (complexOps F) s (symH1C F)).c2.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x2) (scaleMat6 (complexOps F) s (symH1C F)).c2.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x3) (scaleMat6 (complexOps F) s (symH1C F)).c2.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x4) (scaleMat6 (complexOps F) s (symH1C F)).c2.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x5) (scaleMat6 (complexOps F) s (symH1C F)).c2.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x0) (scaleMat6 (complexOps F) s (symH1C F)).c3.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x1) (scaleMat6 (complexOps F) s (symH1C F)).c3.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x2) (scaleMat6 (complexOps F) s (symH1C F)).c3.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x3) (scaleMat6 (complexOps F) s (symH1C F)).c3.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x4) (scaleMat6 (complexOps F) s (symH1C F)).c3.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x5) (scaleMat6 (complexOps F) s (symH1C F)).c3.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x0) (scaleMat6 (complexOps F) s (symH1C F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x1) (scaleMat6 (complexOps F) s (symH1C F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x2) (scaleMat6 (complexOps F) s (symH1C F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x3) (scaleMat6 (complexOps F) s (symH1C F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x4) (scaleMat6 (complexOps F) s (symH1C F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x5) (scaleMat6 (complexOps F) s (symH1C F)).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x0) (scaleMat6 (complexOps F) s (symH1C F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x1) (scaleMat6 (complexOps F) s (symH1C F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x2) (scaleMat6 (complexOps F) s (symH1C F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x3) (scaleMat6 (complexOps F) s (symH1C F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x4) (scaleMat6 (complexOps F) s (symH1C F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x5) (scaleMat6 (complexOps F) s (symH1C F)).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x0) (scaleMat6 (complexOps F) s (symH1C F)).c2.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x1) (scaleMat6 (complexOps F) s (symH1C F)).c2.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x2) (scaleMat6 (complexOps F) s (symH1C F)).c2.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x3) (scaleMat6 (complexOps F) s (symH1C F)).c2.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x4) (scaleMat6 (complexOps F) s (symH1C F)).c2.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x5) (scaleMat6 (complexOps F) s (symH1C F)).c2.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x0) (scaleMat6 (complexOps F) s (symH1C F)).c3.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x1) (scaleMat6 (complexOps F) s (symH1C F)).c3.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x2) (scaleMat6 (complexOps F) s (symH1C F)).c3.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x3) (scaleMat6 (complexOps F) s (symH1C F)).c3.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x4) (scaleMat6 (complexOps F) s (symH1C F)).c3.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x5) (scaleMat6 (complexOps F) s (symH1C F)).c3.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x0) (scaleMat6 (complexOps F) s (symH1C F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x1) (scaleMat6 (complexOps F) s (symH1C F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x2) (scaleMat6 (complexOps F) s (symH1C F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x3) (scaleMat6 (complexOps F) s (symH1C F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x4) (scaleMat6 (complexOps F) s (symH1C F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x5) (scaleMat6 (complexOps F) s (symH1C F)).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x0) (scaleMat6 (complexOps F) s (symH1C F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x1) (scaleMat6 (complexOps F) s (symH1C F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x2) (scaleMat6 (complexOps F) s (symH1C F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x3) (scaleMat6 (complexOps F) s (symH1C F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x4) (scaleMat6 (complexOps F) s (symH1C F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x5) (scaleMat6 (complexOps F) s (symH1C F)).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x0) (scaleMat6 (complexOps F) s (symH1C F)).c3.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x1) (scaleMat6 (complexOps F) s (symH1C F)).c3.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x2) (scaleMat6 (complexOps F) s (symH1C F)).c3.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x3) (scaleMat6 (complexOps F) s (symH1C F)).c3.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x4) (scaleMat6 (complexOps F) s (symH1C F)).c3.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x5) (scaleMat6 (complexOps F) s (symH1C F)).c3.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x0) (scaleMat6 (complexOps F) s (symH1C F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x1) (scaleMat6 (complexOps F) s (symH1C F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x2) (scaleMat6 (complexOps F) s (symH1C F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x3) (scaleMat6 (complexOps F) s (symH1C F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x4) (scaleMat6 (complexOps F) s (symH1C F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x5) (scaleMat6 (complexOps F) s (symH1C F)).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x0) (scaleMat6 (complexOps F) s (symH1C F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x1) (scaleMat6 (complexOps F) s (symH1C F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x2) (scaleMat6 (complexOps F) s (symH1C F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x3) (scaleMat6 (complexOps F) s (symH1C F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x4) (scaleMat6 (complexOps F) s (symH1C F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x5) (scaleMat6 (complexOps F) s (symH1C F)).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x0) (scaleMat6 (complexOps F) s (symH1C F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x1) (scaleMat6 (complexOps F) s (symH1C F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x2) (scaleMat6 (complexOps F) s (symH1C F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x3) (scaleMat6 (complexOps F) s (symH1C F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x4) (scaleMat6 (complexOps F) s (symH1C F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x5) (scaleMat6 (complexOps F) s (symH1C F)).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x0) (scaleMat6 (complexOps F) s (symH1C F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x1) (scaleMat6 (complexOps F) s (symH1C F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x2) (scaleMat6 (complexOps F) s (symH1C F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x3) (scaleMat6 (complexOps F) s (symH1C F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x4) (scaleMat6 (complexOps F) s (symH1C F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x5) (scaleMat6 (complexOps F) s (symH1C F)).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x0) (scaleMat6 (complexOps F) s (symH1C F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x1) (scaleMat6 (complexOps F) s (symH1C F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x2) (scaleMat6 (complexOps F) s (symH1C F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x3) (scaleMat6 (complexOps F) s (symH1C F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x4) (scaleMat6 (complexOps F) s (symH1C F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x5) (scaleMat6 (complexOps F) s (symH1C F)).c5.x5) = ⟨F.zero, F.zero⟩)) ∧
    ((cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c0.x0 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c0.x1 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c0.x2 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c0.x3 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c0.x4 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c0.x5 = (cNormSq F s)) ∧
      (cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c1.x0 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c1.x1 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c1.x2 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c1.x3 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c1.x4 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c1.x5 = (cNormSq F s)) ∧
      (cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c2.x0 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c2.x1 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c2.x2 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c2.x3 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c2.x4 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c2.x5 = (cNormSq F s)) ∧
      (cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c3.x0 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c3.x1 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c3.x2 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c3.x3 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c3.x4 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c3.x5 = (cNormSq F s)) ∧
      (cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c4.x0 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c4.x1 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c4.x2 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c4.x3 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c4.x4 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c4.x5 = (cNormSq F s)) ∧
      (cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c5.x0 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c5.x1 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c5.x2 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c5.x3 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c5.x4 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (symH1C F)).c5.x5 = (cNormSq F s))) := by
  have h3 := m2_unitary_symH1_admits_three_mub F hs
  have hHu := h3.2.2.2.2.2.2.1
  have mkF : ∀ {v : Vec6 (ComplexOver R)}, HasFlatCoords (complexOps F) (cReal F (cNormSq F s)) v →
      (cNormSq F v.x0 = (cNormSq F s) ∧ cNormSq F v.x1 = (cNormSq F s) ∧ cNormSq F v.x2 = (cNormSq F s) ∧
       cNormSq F v.x3 = (cNormSq F s) ∧ cNormSq F v.x4 = (cNormSq F s) ∧ cNormSq F v.x5 = (cNormSq F s)) :=
    fun hv => ⟨flat_at6 F hv .f0, flat_at6 F hv .f1, flat_at6 F hv .f2,
               flat_at6 F hv .f3, flat_at6 F hv .f4, flat_at6 F hv .f5⟩
  exact ⟨⟨(rawInner6_eq F _ _).trans hHu.1, (rawInner6_eq F _ _).trans hHu.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.1⟩,
         ⟨(rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
         ⟨mkF h3.1, mkF h3.2.1, mkF h3.2.2.1, mkF h3.2.2.2.1, mkF h3.2.2.2.2.1, mkF h3.2.2.2.2.2.1⟩⟩

/-- **Zero-Opacity Unpacked Orthonormal Unitary 2-MUB Certification (`{I_6, s · DFT_6}`, `6 |s|^2 = 1`)**: Certifies all 57 raw unitary & unbiasedness equations of `DFT_6 / √6`. -/
theorem m2_unitary_dft6_two_mub_raw {R : Type} (F : OrderedF6Field R)
    {s : ComplexOver R} (hs : F.mul (rNat F 6) (cNormSq F s) = F.one) :
    ((cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x0) (scaleMat6 (complexOps F) s (dft6C F)).c0.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x1) (scaleMat6 (complexOps F) s (dft6C F)).c0.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x2) (scaleMat6 (complexOps F) s (dft6C F)).c0.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x3) (scaleMat6 (complexOps F) s (dft6C F)).c0.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x4) (scaleMat6 (complexOps F) s (dft6C F)).c0.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x5) (scaleMat6 (complexOps F) s (dft6C F)).c0.x5) = ⟨F.one, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x0) (scaleMat6 (complexOps F) s (dft6C F)).c1.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x1) (scaleMat6 (complexOps F) s (dft6C F)).c1.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x2) (scaleMat6 (complexOps F) s (dft6C F)).c1.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x3) (scaleMat6 (complexOps F) s (dft6C F)).c1.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x4) (scaleMat6 (complexOps F) s (dft6C F)).c1.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x5) (scaleMat6 (complexOps F) s (dft6C F)).c1.x5) = ⟨F.one, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x0) (scaleMat6 (complexOps F) s (dft6C F)).c2.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x1) (scaleMat6 (complexOps F) s (dft6C F)).c2.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x2) (scaleMat6 (complexOps F) s (dft6C F)).c2.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x3) (scaleMat6 (complexOps F) s (dft6C F)).c2.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x4) (scaleMat6 (complexOps F) s (dft6C F)).c2.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x5) (scaleMat6 (complexOps F) s (dft6C F)).c2.x5) = ⟨F.one, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x0) (scaleMat6 (complexOps F) s (dft6C F)).c3.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x1) (scaleMat6 (complexOps F) s (dft6C F)).c3.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x2) (scaleMat6 (complexOps F) s (dft6C F)).c3.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x3) (scaleMat6 (complexOps F) s (dft6C F)).c3.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x4) (scaleMat6 (complexOps F) s (dft6C F)).c3.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x5) (scaleMat6 (complexOps F) s (dft6C F)).c3.x5) = ⟨F.one, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x0) (scaleMat6 (complexOps F) s (dft6C F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x1) (scaleMat6 (complexOps F) s (dft6C F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x2) (scaleMat6 (complexOps F) s (dft6C F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x3) (scaleMat6 (complexOps F) s (dft6C F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x4) (scaleMat6 (complexOps F) s (dft6C F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x5) (scaleMat6 (complexOps F) s (dft6C F)).c4.x5) = ⟨F.one, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x0) (scaleMat6 (complexOps F) s (dft6C F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x1) (scaleMat6 (complexOps F) s (dft6C F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x2) (scaleMat6 (complexOps F) s (dft6C F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x3) (scaleMat6 (complexOps F) s (dft6C F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x4) (scaleMat6 (complexOps F) s (dft6C F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x5) (scaleMat6 (complexOps F) s (dft6C F)).c5.x5) = ⟨F.one, F.zero⟩)) ∧
    ((cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x0) (scaleMat6 (complexOps F) s (dft6C F)).c1.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x1) (scaleMat6 (complexOps F) s (dft6C F)).c1.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x2) (scaleMat6 (complexOps F) s (dft6C F)).c1.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x3) (scaleMat6 (complexOps F) s (dft6C F)).c1.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x4) (scaleMat6 (complexOps F) s (dft6C F)).c1.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x5) (scaleMat6 (complexOps F) s (dft6C F)).c1.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x0) (scaleMat6 (complexOps F) s (dft6C F)).c2.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x1) (scaleMat6 (complexOps F) s (dft6C F)).c2.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x2) (scaleMat6 (complexOps F) s (dft6C F)).c2.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x3) (scaleMat6 (complexOps F) s (dft6C F)).c2.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x4) (scaleMat6 (complexOps F) s (dft6C F)).c2.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x5) (scaleMat6 (complexOps F) s (dft6C F)).c2.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x0) (scaleMat6 (complexOps F) s (dft6C F)).c3.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x1) (scaleMat6 (complexOps F) s (dft6C F)).c3.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x2) (scaleMat6 (complexOps F) s (dft6C F)).c3.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x3) (scaleMat6 (complexOps F) s (dft6C F)).c3.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x4) (scaleMat6 (complexOps F) s (dft6C F)).c3.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x5) (scaleMat6 (complexOps F) s (dft6C F)).c3.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x0) (scaleMat6 (complexOps F) s (dft6C F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x1) (scaleMat6 (complexOps F) s (dft6C F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x2) (scaleMat6 (complexOps F) s (dft6C F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x3) (scaleMat6 (complexOps F) s (dft6C F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x4) (scaleMat6 (complexOps F) s (dft6C F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x5) (scaleMat6 (complexOps F) s (dft6C F)).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x0) (scaleMat6 (complexOps F) s (dft6C F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x1) (scaleMat6 (complexOps F) s (dft6C F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x2) (scaleMat6 (complexOps F) s (dft6C F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x3) (scaleMat6 (complexOps F) s (dft6C F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x4) (scaleMat6 (complexOps F) s (dft6C F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x5) (scaleMat6 (complexOps F) s (dft6C F)).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x0) (scaleMat6 (complexOps F) s (dft6C F)).c2.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x1) (scaleMat6 (complexOps F) s (dft6C F)).c2.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x2) (scaleMat6 (complexOps F) s (dft6C F)).c2.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x3) (scaleMat6 (complexOps F) s (dft6C F)).c2.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x4) (scaleMat6 (complexOps F) s (dft6C F)).c2.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x5) (scaleMat6 (complexOps F) s (dft6C F)).c2.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x0) (scaleMat6 (complexOps F) s (dft6C F)).c3.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x1) (scaleMat6 (complexOps F) s (dft6C F)).c3.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x2) (scaleMat6 (complexOps F) s (dft6C F)).c3.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x3) (scaleMat6 (complexOps F) s (dft6C F)).c3.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x4) (scaleMat6 (complexOps F) s (dft6C F)).c3.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x5) (scaleMat6 (complexOps F) s (dft6C F)).c3.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x0) (scaleMat6 (complexOps F) s (dft6C F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x1) (scaleMat6 (complexOps F) s (dft6C F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x2) (scaleMat6 (complexOps F) s (dft6C F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x3) (scaleMat6 (complexOps F) s (dft6C F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x4) (scaleMat6 (complexOps F) s (dft6C F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x5) (scaleMat6 (complexOps F) s (dft6C F)).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x0) (scaleMat6 (complexOps F) s (dft6C F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x1) (scaleMat6 (complexOps F) s (dft6C F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x2) (scaleMat6 (complexOps F) s (dft6C F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x3) (scaleMat6 (complexOps F) s (dft6C F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x4) (scaleMat6 (complexOps F) s (dft6C F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x5) (scaleMat6 (complexOps F) s (dft6C F)).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x0) (scaleMat6 (complexOps F) s (dft6C F)).c3.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x1) (scaleMat6 (complexOps F) s (dft6C F)).c3.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x2) (scaleMat6 (complexOps F) s (dft6C F)).c3.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x3) (scaleMat6 (complexOps F) s (dft6C F)).c3.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x4) (scaleMat6 (complexOps F) s (dft6C F)).c3.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x5) (scaleMat6 (complexOps F) s (dft6C F)).c3.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x0) (scaleMat6 (complexOps F) s (dft6C F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x1) (scaleMat6 (complexOps F) s (dft6C F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x2) (scaleMat6 (complexOps F) s (dft6C F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x3) (scaleMat6 (complexOps F) s (dft6C F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x4) (scaleMat6 (complexOps F) s (dft6C F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x5) (scaleMat6 (complexOps F) s (dft6C F)).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x0) (scaleMat6 (complexOps F) s (dft6C F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x1) (scaleMat6 (complexOps F) s (dft6C F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x2) (scaleMat6 (complexOps F) s (dft6C F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x3) (scaleMat6 (complexOps F) s (dft6C F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x4) (scaleMat6 (complexOps F) s (dft6C F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x5) (scaleMat6 (complexOps F) s (dft6C F)).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x0) (scaleMat6 (complexOps F) s (dft6C F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x1) (scaleMat6 (complexOps F) s (dft6C F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x2) (scaleMat6 (complexOps F) s (dft6C F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x3) (scaleMat6 (complexOps F) s (dft6C F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x4) (scaleMat6 (complexOps F) s (dft6C F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x5) (scaleMat6 (complexOps F) s (dft6C F)).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x0) (scaleMat6 (complexOps F) s (dft6C F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x1) (scaleMat6 (complexOps F) s (dft6C F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x2) (scaleMat6 (complexOps F) s (dft6C F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x3) (scaleMat6 (complexOps F) s (dft6C F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x4) (scaleMat6 (complexOps F) s (dft6C F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x5) (scaleMat6 (complexOps F) s (dft6C F)).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x0) (scaleMat6 (complexOps F) s (dft6C F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x1) (scaleMat6 (complexOps F) s (dft6C F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x2) (scaleMat6 (complexOps F) s (dft6C F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x3) (scaleMat6 (complexOps F) s (dft6C F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x4) (scaleMat6 (complexOps F) s (dft6C F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x5) (scaleMat6 (complexOps F) s (dft6C F)).c5.x5) = ⟨F.zero, F.zero⟩)) ∧
    ((cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c0.x0 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c0.x1 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c0.x2 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c0.x3 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c0.x4 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c0.x5 = (cNormSq F s)) ∧
      (cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c1.x0 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c1.x1 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c1.x2 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c1.x3 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c1.x4 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c1.x5 = (cNormSq F s)) ∧
      (cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c2.x0 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c2.x1 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c2.x2 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c2.x3 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c2.x4 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c2.x5 = (cNormSq F s)) ∧
      (cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c3.x0 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c3.x1 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c3.x2 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c3.x3 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c3.x4 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c3.x5 = (cNormSq F s)) ∧
      (cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c4.x0 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c4.x1 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c4.x2 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c4.x3 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c4.x4 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c4.x5 = (cNormSq F s)) ∧
      (cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c5.x0 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c5.x1 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c5.x2 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c5.x3 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c5.x4 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dft6C F)).c5.x5 = (cNormSq F s))) := by
  have h3 := m2_unitary_dft6_admits_three_mub F hs
  have hHu := h3.2.2.2.2.2.2.1
  have mkF : ∀ {v : Vec6 (ComplexOver R)}, HasFlatCoords (complexOps F) (cReal F (cNormSq F s)) v →
      (cNormSq F v.x0 = (cNormSq F s) ∧ cNormSq F v.x1 = (cNormSq F s) ∧ cNormSq F v.x2 = (cNormSq F s) ∧
       cNormSq F v.x3 = (cNormSq F s) ∧ cNormSq F v.x4 = (cNormSq F s) ∧ cNormSq F v.x5 = (cNormSq F s)) :=
    fun hv => ⟨flat_at6 F hv .f0, flat_at6 F hv .f1, flat_at6 F hv .f2,
               flat_at6 F hv .f3, flat_at6 F hv .f4, flat_at6 F hv .f5⟩
  exact ⟨⟨(rawInner6_eq F _ _).trans hHu.1, (rawInner6_eq F _ _).trans hHu.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.1⟩,
         ⟨(rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hHu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
         ⟨mkF h3.1, mkF h3.2.1, mkF h3.2.2.1, mkF h3.2.2.2.1, mkF h3.2.2.2.2.1, mkF h3.2.2.2.2.2.1⟩⟩

/-- **Zero-Opacity Unpacked M2 Sharpness Witness (`{I_6, symH 1, isoK}`, Hadamard scale `dH = 1`)**: Constructively certifies all 93 unpacked coordinate & inner-product equations of a 3-MUB triplet. -/
theorem m2_hadamard_symH1_three_mub_raw {R : Type} (F : OrderedF6Field R) :
    ((cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (isoKC F).c0.x0) (isoKC F).c0.x0) (cMul F (cConj F (isoKC F).c0.x1) (isoKC F).c0.x1)) (cMul F (cConj F (isoKC F).c0.x2) (isoKC F).c0.x2)) (cMul F (cConj F (isoKC F).c0.x3) (isoKC F).c0.x3)) (cMul F (cConj F (isoKC F).c0.x4) (isoKC F).c0.x4)) (cMul F (cConj F (isoKC F).c0.x5) (isoKC F).c0.x5) = ⟨(rNat F 6), F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (isoKC F).c1.x0) (isoKC F).c1.x0) (cMul F (cConj F (isoKC F).c1.x1) (isoKC F).c1.x1)) (cMul F (cConj F (isoKC F).c1.x2) (isoKC F).c1.x2)) (cMul F (cConj F (isoKC F).c1.x3) (isoKC F).c1.x3)) (cMul F (cConj F (isoKC F).c1.x4) (isoKC F).c1.x4)) (cMul F (cConj F (isoKC F).c1.x5) (isoKC F).c1.x5) = ⟨(rNat F 6), F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (isoKC F).c2.x0) (isoKC F).c2.x0) (cMul F (cConj F (isoKC F).c2.x1) (isoKC F).c2.x1)) (cMul F (cConj F (isoKC F).c2.x2) (isoKC F).c2.x2)) (cMul F (cConj F (isoKC F).c2.x3) (isoKC F).c2.x3)) (cMul F (cConj F (isoKC F).c2.x4) (isoKC F).c2.x4)) (cMul F (cConj F (isoKC F).c2.x5) (isoKC F).c2.x5) = ⟨(rNat F 6), F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (isoKC F).c3.x0) (isoKC F).c3.x0) (cMul F (cConj F (isoKC F).c3.x1) (isoKC F).c3.x1)) (cMul F (cConj F (isoKC F).c3.x2) (isoKC F).c3.x2)) (cMul F (cConj F (isoKC F).c3.x3) (isoKC F).c3.x3)) (cMul F (cConj F (isoKC F).c3.x4) (isoKC F).c3.x4)) (cMul F (cConj F (isoKC F).c3.x5) (isoKC F).c3.x5) = ⟨(rNat F 6), F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (isoKC F).c4.x0) (isoKC F).c4.x0) (cMul F (cConj F (isoKC F).c4.x1) (isoKC F).c4.x1)) (cMul F (cConj F (isoKC F).c4.x2) (isoKC F).c4.x2)) (cMul F (cConj F (isoKC F).c4.x3) (isoKC F).c4.x3)) (cMul F (cConj F (isoKC F).c4.x4) (isoKC F).c4.x4)) (cMul F (cConj F (isoKC F).c4.x5) (isoKC F).c4.x5) = ⟨(rNat F 6), F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (isoKC F).c5.x0) (isoKC F).c5.x0) (cMul F (cConj F (isoKC F).c5.x1) (isoKC F).c5.x1)) (cMul F (cConj F (isoKC F).c5.x2) (isoKC F).c5.x2)) (cMul F (cConj F (isoKC F).c5.x3) (isoKC F).c5.x3)) (cMul F (cConj F (isoKC F).c5.x4) (isoKC F).c5.x4)) (cMul F (cConj F (isoKC F).c5.x5) (isoKC F).c5.x5) = ⟨(rNat F 6), F.zero⟩)) ∧
    ((cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (isoKC F).c0.x0) (isoKC F).c1.x0) (cMul F (cConj F (isoKC F).c0.x1) (isoKC F).c1.x1)) (cMul F (cConj F (isoKC F).c0.x2) (isoKC F).c1.x2)) (cMul F (cConj F (isoKC F).c0.x3) (isoKC F).c1.x3)) (cMul F (cConj F (isoKC F).c0.x4) (isoKC F).c1.x4)) (cMul F (cConj F (isoKC F).c0.x5) (isoKC F).c1.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (isoKC F).c0.x0) (isoKC F).c2.x0) (cMul F (cConj F (isoKC F).c0.x1) (isoKC F).c2.x1)) (cMul F (cConj F (isoKC F).c0.x2) (isoKC F).c2.x2)) (cMul F (cConj F (isoKC F).c0.x3) (isoKC F).c2.x3)) (cMul F (cConj F (isoKC F).c0.x4) (isoKC F).c2.x4)) (cMul F (cConj F (isoKC F).c0.x5) (isoKC F).c2.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (isoKC F).c0.x0) (isoKC F).c3.x0) (cMul F (cConj F (isoKC F).c0.x1) (isoKC F).c3.x1)) (cMul F (cConj F (isoKC F).c0.x2) (isoKC F).c3.x2)) (cMul F (cConj F (isoKC F).c0.x3) (isoKC F).c3.x3)) (cMul F (cConj F (isoKC F).c0.x4) (isoKC F).c3.x4)) (cMul F (cConj F (isoKC F).c0.x5) (isoKC F).c3.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (isoKC F).c0.x0) (isoKC F).c4.x0) (cMul F (cConj F (isoKC F).c0.x1) (isoKC F).c4.x1)) (cMul F (cConj F (isoKC F).c0.x2) (isoKC F).c4.x2)) (cMul F (cConj F (isoKC F).c0.x3) (isoKC F).c4.x3)) (cMul F (cConj F (isoKC F).c0.x4) (isoKC F).c4.x4)) (cMul F (cConj F (isoKC F).c0.x5) (isoKC F).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (isoKC F).c0.x0) (isoKC F).c5.x0) (cMul F (cConj F (isoKC F).c0.x1) (isoKC F).c5.x1)) (cMul F (cConj F (isoKC F).c0.x2) (isoKC F).c5.x2)) (cMul F (cConj F (isoKC F).c0.x3) (isoKC F).c5.x3)) (cMul F (cConj F (isoKC F).c0.x4) (isoKC F).c5.x4)) (cMul F (cConj F (isoKC F).c0.x5) (isoKC F).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (isoKC F).c1.x0) (isoKC F).c2.x0) (cMul F (cConj F (isoKC F).c1.x1) (isoKC F).c2.x1)) (cMul F (cConj F (isoKC F).c1.x2) (isoKC F).c2.x2)) (cMul F (cConj F (isoKC F).c1.x3) (isoKC F).c2.x3)) (cMul F (cConj F (isoKC F).c1.x4) (isoKC F).c2.x4)) (cMul F (cConj F (isoKC F).c1.x5) (isoKC F).c2.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (isoKC F).c1.x0) (isoKC F).c3.x0) (cMul F (cConj F (isoKC F).c1.x1) (isoKC F).c3.x1)) (cMul F (cConj F (isoKC F).c1.x2) (isoKC F).c3.x2)) (cMul F (cConj F (isoKC F).c1.x3) (isoKC F).c3.x3)) (cMul F (cConj F (isoKC F).c1.x4) (isoKC F).c3.x4)) (cMul F (cConj F (isoKC F).c1.x5) (isoKC F).c3.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (isoKC F).c1.x0) (isoKC F).c4.x0) (cMul F (cConj F (isoKC F).c1.x1) (isoKC F).c4.x1)) (cMul F (cConj F (isoKC F).c1.x2) (isoKC F).c4.x2)) (cMul F (cConj F (isoKC F).c1.x3) (isoKC F).c4.x3)) (cMul F (cConj F (isoKC F).c1.x4) (isoKC F).c4.x4)) (cMul F (cConj F (isoKC F).c1.x5) (isoKC F).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (isoKC F).c1.x0) (isoKC F).c5.x0) (cMul F (cConj F (isoKC F).c1.x1) (isoKC F).c5.x1)) (cMul F (cConj F (isoKC F).c1.x2) (isoKC F).c5.x2)) (cMul F (cConj F (isoKC F).c1.x3) (isoKC F).c5.x3)) (cMul F (cConj F (isoKC F).c1.x4) (isoKC F).c5.x4)) (cMul F (cConj F (isoKC F).c1.x5) (isoKC F).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (isoKC F).c2.x0) (isoKC F).c3.x0) (cMul F (cConj F (isoKC F).c2.x1) (isoKC F).c3.x1)) (cMul F (cConj F (isoKC F).c2.x2) (isoKC F).c3.x2)) (cMul F (cConj F (isoKC F).c2.x3) (isoKC F).c3.x3)) (cMul F (cConj F (isoKC F).c2.x4) (isoKC F).c3.x4)) (cMul F (cConj F (isoKC F).c2.x5) (isoKC F).c3.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (isoKC F).c2.x0) (isoKC F).c4.x0) (cMul F (cConj F (isoKC F).c2.x1) (isoKC F).c4.x1)) (cMul F (cConj F (isoKC F).c2.x2) (isoKC F).c4.x2)) (cMul F (cConj F (isoKC F).c2.x3) (isoKC F).c4.x3)) (cMul F (cConj F (isoKC F).c2.x4) (isoKC F).c4.x4)) (cMul F (cConj F (isoKC F).c2.x5) (isoKC F).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (isoKC F).c2.x0) (isoKC F).c5.x0) (cMul F (cConj F (isoKC F).c2.x1) (isoKC F).c5.x1)) (cMul F (cConj F (isoKC F).c2.x2) (isoKC F).c5.x2)) (cMul F (cConj F (isoKC F).c2.x3) (isoKC F).c5.x3)) (cMul F (cConj F (isoKC F).c2.x4) (isoKC F).c5.x4)) (cMul F (cConj F (isoKC F).c2.x5) (isoKC F).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (isoKC F).c3.x0) (isoKC F).c4.x0) (cMul F (cConj F (isoKC F).c3.x1) (isoKC F).c4.x1)) (cMul F (cConj F (isoKC F).c3.x2) (isoKC F).c4.x2)) (cMul F (cConj F (isoKC F).c3.x3) (isoKC F).c4.x3)) (cMul F (cConj F (isoKC F).c3.x4) (isoKC F).c4.x4)) (cMul F (cConj F (isoKC F).c3.x5) (isoKC F).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (isoKC F).c3.x0) (isoKC F).c5.x0) (cMul F (cConj F (isoKC F).c3.x1) (isoKC F).c5.x1)) (cMul F (cConj F (isoKC F).c3.x2) (isoKC F).c5.x2)) (cMul F (cConj F (isoKC F).c3.x3) (isoKC F).c5.x3)) (cMul F (cConj F (isoKC F).c3.x4) (isoKC F).c5.x4)) (cMul F (cConj F (isoKC F).c3.x5) (isoKC F).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (isoKC F).c4.x0) (isoKC F).c5.x0) (cMul F (cConj F (isoKC F).c4.x1) (isoKC F).c5.x1)) (cMul F (cConj F (isoKC F).c4.x2) (isoKC F).c5.x2)) (cMul F (cConj F (isoKC F).c4.x3) (isoKC F).c5.x3)) (cMul F (cConj F (isoKC F).c4.x4) (isoKC F).c5.x4)) (cMul F (cConj F (isoKC F).c4.x5) (isoKC F).c5.x5) = ⟨F.zero, F.zero⟩)) ∧
    (((cNormSq F (isoKC F).c0.x0 = F.one ∧ cNormSq F (isoKC F).c0.x1 = F.one ∧ cNormSq F (isoKC F).c0.x2 = F.one ∧ cNormSq F (isoKC F).c0.x3 = F.one ∧ cNormSq F (isoKC F).c0.x4 = F.one ∧ cNormSq F (isoKC F).c0.x5 = F.one) ∧
       (cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c0.x0) (isoKC F).c0.x0) (cMul F (cConj F (symH1C F).c0.x1) (isoKC F).c0.x1)) (cMul F (cConj F (symH1C F).c0.x2) (isoKC F).c0.x2)) (cMul F (cConj F (symH1C F).c0.x3) (isoKC F).c0.x3)) (cMul F (cConj F (symH1C F).c0.x4) (isoKC F).c0.x4)) (cMul F (cConj F (symH1C F).c0.x5) (isoKC F).c0.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c1.x0) (isoKC F).c0.x0) (cMul F (cConj F (symH1C F).c1.x1) (isoKC F).c0.x1)) (cMul F (cConj F (symH1C F).c1.x2) (isoKC F).c0.x2)) (cMul F (cConj F (symH1C F).c1.x3) (isoKC F).c0.x3)) (cMul F (cConj F (symH1C F).c1.x4) (isoKC F).c0.x4)) (cMul F (cConj F (symH1C F).c1.x5) (isoKC F).c0.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c2.x0) (isoKC F).c0.x0) (cMul F (cConj F (symH1C F).c2.x1) (isoKC F).c0.x1)) (cMul F (cConj F (symH1C F).c2.x2) (isoKC F).c0.x2)) (cMul F (cConj F (symH1C F).c2.x3) (isoKC F).c0.x3)) (cMul F (cConj F (symH1C F).c2.x4) (isoKC F).c0.x4)) (cMul F (cConj F (symH1C F).c2.x5) (isoKC F).c0.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c3.x0) (isoKC F).c0.x0) (cMul F (cConj F (symH1C F).c3.x1) (isoKC F).c0.x1)) (cMul F (cConj F (symH1C F).c3.x2) (isoKC F).c0.x2)) (cMul F (cConj F (symH1C F).c3.x3) (isoKC F).c0.x3)) (cMul F (cConj F (symH1C F).c3.x4) (isoKC F).c0.x4)) (cMul F (cConj F (symH1C F).c3.x5) (isoKC F).c0.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c4.x0) (isoKC F).c0.x0) (cMul F (cConj F (symH1C F).c4.x1) (isoKC F).c0.x1)) (cMul F (cConj F (symH1C F).c4.x2) (isoKC F).c0.x2)) (cMul F (cConj F (symH1C F).c4.x3) (isoKC F).c0.x3)) (cMul F (cConj F (symH1C F).c4.x4) (isoKC F).c0.x4)) (cMul F (cConj F (symH1C F).c4.x5) (isoKC F).c0.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c5.x0) (isoKC F).c0.x0) (cMul F (cConj F (symH1C F).c5.x1) (isoKC F).c0.x1)) (cMul F (cConj F (symH1C F).c5.x2) (isoKC F).c0.x2)) (cMul F (cConj F (symH1C F).c5.x3) (isoKC F).c0.x3)) (cMul F (cConj F (symH1C F).c5.x4) (isoKC F).c0.x4)) (cMul F (cConj F (symH1C F).c5.x5) (isoKC F).c0.x5)) = (rNat F 6))) ∧
      ((cNormSq F (isoKC F).c1.x0 = F.one ∧ cNormSq F (isoKC F).c1.x1 = F.one ∧ cNormSq F (isoKC F).c1.x2 = F.one ∧ cNormSq F (isoKC F).c1.x3 = F.one ∧ cNormSq F (isoKC F).c1.x4 = F.one ∧ cNormSq F (isoKC F).c1.x5 = F.one) ∧
       (cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c0.x0) (isoKC F).c1.x0) (cMul F (cConj F (symH1C F).c0.x1) (isoKC F).c1.x1)) (cMul F (cConj F (symH1C F).c0.x2) (isoKC F).c1.x2)) (cMul F (cConj F (symH1C F).c0.x3) (isoKC F).c1.x3)) (cMul F (cConj F (symH1C F).c0.x4) (isoKC F).c1.x4)) (cMul F (cConj F (symH1C F).c0.x5) (isoKC F).c1.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c1.x0) (isoKC F).c1.x0) (cMul F (cConj F (symH1C F).c1.x1) (isoKC F).c1.x1)) (cMul F (cConj F (symH1C F).c1.x2) (isoKC F).c1.x2)) (cMul F (cConj F (symH1C F).c1.x3) (isoKC F).c1.x3)) (cMul F (cConj F (symH1C F).c1.x4) (isoKC F).c1.x4)) (cMul F (cConj F (symH1C F).c1.x5) (isoKC F).c1.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c2.x0) (isoKC F).c1.x0) (cMul F (cConj F (symH1C F).c2.x1) (isoKC F).c1.x1)) (cMul F (cConj F (symH1C F).c2.x2) (isoKC F).c1.x2)) (cMul F (cConj F (symH1C F).c2.x3) (isoKC F).c1.x3)) (cMul F (cConj F (symH1C F).c2.x4) (isoKC F).c1.x4)) (cMul F (cConj F (symH1C F).c2.x5) (isoKC F).c1.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c3.x0) (isoKC F).c1.x0) (cMul F (cConj F (symH1C F).c3.x1) (isoKC F).c1.x1)) (cMul F (cConj F (symH1C F).c3.x2) (isoKC F).c1.x2)) (cMul F (cConj F (symH1C F).c3.x3) (isoKC F).c1.x3)) (cMul F (cConj F (symH1C F).c3.x4) (isoKC F).c1.x4)) (cMul F (cConj F (symH1C F).c3.x5) (isoKC F).c1.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c4.x0) (isoKC F).c1.x0) (cMul F (cConj F (symH1C F).c4.x1) (isoKC F).c1.x1)) (cMul F (cConj F (symH1C F).c4.x2) (isoKC F).c1.x2)) (cMul F (cConj F (symH1C F).c4.x3) (isoKC F).c1.x3)) (cMul F (cConj F (symH1C F).c4.x4) (isoKC F).c1.x4)) (cMul F (cConj F (symH1C F).c4.x5) (isoKC F).c1.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c5.x0) (isoKC F).c1.x0) (cMul F (cConj F (symH1C F).c5.x1) (isoKC F).c1.x1)) (cMul F (cConj F (symH1C F).c5.x2) (isoKC F).c1.x2)) (cMul F (cConj F (symH1C F).c5.x3) (isoKC F).c1.x3)) (cMul F (cConj F (symH1C F).c5.x4) (isoKC F).c1.x4)) (cMul F (cConj F (symH1C F).c5.x5) (isoKC F).c1.x5)) = (rNat F 6))) ∧
      ((cNormSq F (isoKC F).c2.x0 = F.one ∧ cNormSq F (isoKC F).c2.x1 = F.one ∧ cNormSq F (isoKC F).c2.x2 = F.one ∧ cNormSq F (isoKC F).c2.x3 = F.one ∧ cNormSq F (isoKC F).c2.x4 = F.one ∧ cNormSq F (isoKC F).c2.x5 = F.one) ∧
       (cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c0.x0) (isoKC F).c2.x0) (cMul F (cConj F (symH1C F).c0.x1) (isoKC F).c2.x1)) (cMul F (cConj F (symH1C F).c0.x2) (isoKC F).c2.x2)) (cMul F (cConj F (symH1C F).c0.x3) (isoKC F).c2.x3)) (cMul F (cConj F (symH1C F).c0.x4) (isoKC F).c2.x4)) (cMul F (cConj F (symH1C F).c0.x5) (isoKC F).c2.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c1.x0) (isoKC F).c2.x0) (cMul F (cConj F (symH1C F).c1.x1) (isoKC F).c2.x1)) (cMul F (cConj F (symH1C F).c1.x2) (isoKC F).c2.x2)) (cMul F (cConj F (symH1C F).c1.x3) (isoKC F).c2.x3)) (cMul F (cConj F (symH1C F).c1.x4) (isoKC F).c2.x4)) (cMul F (cConj F (symH1C F).c1.x5) (isoKC F).c2.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c2.x0) (isoKC F).c2.x0) (cMul F (cConj F (symH1C F).c2.x1) (isoKC F).c2.x1)) (cMul F (cConj F (symH1C F).c2.x2) (isoKC F).c2.x2)) (cMul F (cConj F (symH1C F).c2.x3) (isoKC F).c2.x3)) (cMul F (cConj F (symH1C F).c2.x4) (isoKC F).c2.x4)) (cMul F (cConj F (symH1C F).c2.x5) (isoKC F).c2.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c3.x0) (isoKC F).c2.x0) (cMul F (cConj F (symH1C F).c3.x1) (isoKC F).c2.x1)) (cMul F (cConj F (symH1C F).c3.x2) (isoKC F).c2.x2)) (cMul F (cConj F (symH1C F).c3.x3) (isoKC F).c2.x3)) (cMul F (cConj F (symH1C F).c3.x4) (isoKC F).c2.x4)) (cMul F (cConj F (symH1C F).c3.x5) (isoKC F).c2.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c4.x0) (isoKC F).c2.x0) (cMul F (cConj F (symH1C F).c4.x1) (isoKC F).c2.x1)) (cMul F (cConj F (symH1C F).c4.x2) (isoKC F).c2.x2)) (cMul F (cConj F (symH1C F).c4.x3) (isoKC F).c2.x3)) (cMul F (cConj F (symH1C F).c4.x4) (isoKC F).c2.x4)) (cMul F (cConj F (symH1C F).c4.x5) (isoKC F).c2.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c5.x0) (isoKC F).c2.x0) (cMul F (cConj F (symH1C F).c5.x1) (isoKC F).c2.x1)) (cMul F (cConj F (symH1C F).c5.x2) (isoKC F).c2.x2)) (cMul F (cConj F (symH1C F).c5.x3) (isoKC F).c2.x3)) (cMul F (cConj F (symH1C F).c5.x4) (isoKC F).c2.x4)) (cMul F (cConj F (symH1C F).c5.x5) (isoKC F).c2.x5)) = (rNat F 6))) ∧
      ((cNormSq F (isoKC F).c3.x0 = F.one ∧ cNormSq F (isoKC F).c3.x1 = F.one ∧ cNormSq F (isoKC F).c3.x2 = F.one ∧ cNormSq F (isoKC F).c3.x3 = F.one ∧ cNormSq F (isoKC F).c3.x4 = F.one ∧ cNormSq F (isoKC F).c3.x5 = F.one) ∧
       (cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c0.x0) (isoKC F).c3.x0) (cMul F (cConj F (symH1C F).c0.x1) (isoKC F).c3.x1)) (cMul F (cConj F (symH1C F).c0.x2) (isoKC F).c3.x2)) (cMul F (cConj F (symH1C F).c0.x3) (isoKC F).c3.x3)) (cMul F (cConj F (symH1C F).c0.x4) (isoKC F).c3.x4)) (cMul F (cConj F (symH1C F).c0.x5) (isoKC F).c3.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c1.x0) (isoKC F).c3.x0) (cMul F (cConj F (symH1C F).c1.x1) (isoKC F).c3.x1)) (cMul F (cConj F (symH1C F).c1.x2) (isoKC F).c3.x2)) (cMul F (cConj F (symH1C F).c1.x3) (isoKC F).c3.x3)) (cMul F (cConj F (symH1C F).c1.x4) (isoKC F).c3.x4)) (cMul F (cConj F (symH1C F).c1.x5) (isoKC F).c3.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c2.x0) (isoKC F).c3.x0) (cMul F (cConj F (symH1C F).c2.x1) (isoKC F).c3.x1)) (cMul F (cConj F (symH1C F).c2.x2) (isoKC F).c3.x2)) (cMul F (cConj F (symH1C F).c2.x3) (isoKC F).c3.x3)) (cMul F (cConj F (symH1C F).c2.x4) (isoKC F).c3.x4)) (cMul F (cConj F (symH1C F).c2.x5) (isoKC F).c3.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c3.x0) (isoKC F).c3.x0) (cMul F (cConj F (symH1C F).c3.x1) (isoKC F).c3.x1)) (cMul F (cConj F (symH1C F).c3.x2) (isoKC F).c3.x2)) (cMul F (cConj F (symH1C F).c3.x3) (isoKC F).c3.x3)) (cMul F (cConj F (symH1C F).c3.x4) (isoKC F).c3.x4)) (cMul F (cConj F (symH1C F).c3.x5) (isoKC F).c3.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c4.x0) (isoKC F).c3.x0) (cMul F (cConj F (symH1C F).c4.x1) (isoKC F).c3.x1)) (cMul F (cConj F (symH1C F).c4.x2) (isoKC F).c3.x2)) (cMul F (cConj F (symH1C F).c4.x3) (isoKC F).c3.x3)) (cMul F (cConj F (symH1C F).c4.x4) (isoKC F).c3.x4)) (cMul F (cConj F (symH1C F).c4.x5) (isoKC F).c3.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c5.x0) (isoKC F).c3.x0) (cMul F (cConj F (symH1C F).c5.x1) (isoKC F).c3.x1)) (cMul F (cConj F (symH1C F).c5.x2) (isoKC F).c3.x2)) (cMul F (cConj F (symH1C F).c5.x3) (isoKC F).c3.x3)) (cMul F (cConj F (symH1C F).c5.x4) (isoKC F).c3.x4)) (cMul F (cConj F (symH1C F).c5.x5) (isoKC F).c3.x5)) = (rNat F 6))) ∧
      ((cNormSq F (isoKC F).c4.x0 = F.one ∧ cNormSq F (isoKC F).c4.x1 = F.one ∧ cNormSq F (isoKC F).c4.x2 = F.one ∧ cNormSq F (isoKC F).c4.x3 = F.one ∧ cNormSq F (isoKC F).c4.x4 = F.one ∧ cNormSq F (isoKC F).c4.x5 = F.one) ∧
       (cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c0.x0) (isoKC F).c4.x0) (cMul F (cConj F (symH1C F).c0.x1) (isoKC F).c4.x1)) (cMul F (cConj F (symH1C F).c0.x2) (isoKC F).c4.x2)) (cMul F (cConj F (symH1C F).c0.x3) (isoKC F).c4.x3)) (cMul F (cConj F (symH1C F).c0.x4) (isoKC F).c4.x4)) (cMul F (cConj F (symH1C F).c0.x5) (isoKC F).c4.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c1.x0) (isoKC F).c4.x0) (cMul F (cConj F (symH1C F).c1.x1) (isoKC F).c4.x1)) (cMul F (cConj F (symH1C F).c1.x2) (isoKC F).c4.x2)) (cMul F (cConj F (symH1C F).c1.x3) (isoKC F).c4.x3)) (cMul F (cConj F (symH1C F).c1.x4) (isoKC F).c4.x4)) (cMul F (cConj F (symH1C F).c1.x5) (isoKC F).c4.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c2.x0) (isoKC F).c4.x0) (cMul F (cConj F (symH1C F).c2.x1) (isoKC F).c4.x1)) (cMul F (cConj F (symH1C F).c2.x2) (isoKC F).c4.x2)) (cMul F (cConj F (symH1C F).c2.x3) (isoKC F).c4.x3)) (cMul F (cConj F (symH1C F).c2.x4) (isoKC F).c4.x4)) (cMul F (cConj F (symH1C F).c2.x5) (isoKC F).c4.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c3.x0) (isoKC F).c4.x0) (cMul F (cConj F (symH1C F).c3.x1) (isoKC F).c4.x1)) (cMul F (cConj F (symH1C F).c3.x2) (isoKC F).c4.x2)) (cMul F (cConj F (symH1C F).c3.x3) (isoKC F).c4.x3)) (cMul F (cConj F (symH1C F).c3.x4) (isoKC F).c4.x4)) (cMul F (cConj F (symH1C F).c3.x5) (isoKC F).c4.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c4.x0) (isoKC F).c4.x0) (cMul F (cConj F (symH1C F).c4.x1) (isoKC F).c4.x1)) (cMul F (cConj F (symH1C F).c4.x2) (isoKC F).c4.x2)) (cMul F (cConj F (symH1C F).c4.x3) (isoKC F).c4.x3)) (cMul F (cConj F (symH1C F).c4.x4) (isoKC F).c4.x4)) (cMul F (cConj F (symH1C F).c4.x5) (isoKC F).c4.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c5.x0) (isoKC F).c4.x0) (cMul F (cConj F (symH1C F).c5.x1) (isoKC F).c4.x1)) (cMul F (cConj F (symH1C F).c5.x2) (isoKC F).c4.x2)) (cMul F (cConj F (symH1C F).c5.x3) (isoKC F).c4.x3)) (cMul F (cConj F (symH1C F).c5.x4) (isoKC F).c4.x4)) (cMul F (cConj F (symH1C F).c5.x5) (isoKC F).c4.x5)) = (rNat F 6))) ∧
      ((cNormSq F (isoKC F).c5.x0 = F.one ∧ cNormSq F (isoKC F).c5.x1 = F.one ∧ cNormSq F (isoKC F).c5.x2 = F.one ∧ cNormSq F (isoKC F).c5.x3 = F.one ∧ cNormSq F (isoKC F).c5.x4 = F.one ∧ cNormSq F (isoKC F).c5.x5 = F.one) ∧
       (cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c0.x0) (isoKC F).c5.x0) (cMul F (cConj F (symH1C F).c0.x1) (isoKC F).c5.x1)) (cMul F (cConj F (symH1C F).c0.x2) (isoKC F).c5.x2)) (cMul F (cConj F (symH1C F).c0.x3) (isoKC F).c5.x3)) (cMul F (cConj F (symH1C F).c0.x4) (isoKC F).c5.x4)) (cMul F (cConj F (symH1C F).c0.x5) (isoKC F).c5.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c1.x0) (isoKC F).c5.x0) (cMul F (cConj F (symH1C F).c1.x1) (isoKC F).c5.x1)) (cMul F (cConj F (symH1C F).c1.x2) (isoKC F).c5.x2)) (cMul F (cConj F (symH1C F).c1.x3) (isoKC F).c5.x3)) (cMul F (cConj F (symH1C F).c1.x4) (isoKC F).c5.x4)) (cMul F (cConj F (symH1C F).c1.x5) (isoKC F).c5.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c2.x0) (isoKC F).c5.x0) (cMul F (cConj F (symH1C F).c2.x1) (isoKC F).c5.x1)) (cMul F (cConj F (symH1C F).c2.x2) (isoKC F).c5.x2)) (cMul F (cConj F (symH1C F).c2.x3) (isoKC F).c5.x3)) (cMul F (cConj F (symH1C F).c2.x4) (isoKC F).c5.x4)) (cMul F (cConj F (symH1C F).c2.x5) (isoKC F).c5.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c3.x0) (isoKC F).c5.x0) (cMul F (cConj F (symH1C F).c3.x1) (isoKC F).c5.x1)) (cMul F (cConj F (symH1C F).c3.x2) (isoKC F).c5.x2)) (cMul F (cConj F (symH1C F).c3.x3) (isoKC F).c5.x3)) (cMul F (cConj F (symH1C F).c3.x4) (isoKC F).c5.x4)) (cMul F (cConj F (symH1C F).c3.x5) (isoKC F).c5.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c4.x0) (isoKC F).c5.x0) (cMul F (cConj F (symH1C F).c4.x1) (isoKC F).c5.x1)) (cMul F (cConj F (symH1C F).c4.x2) (isoKC F).c5.x2)) (cMul F (cConj F (symH1C F).c4.x3) (isoKC F).c5.x3)) (cMul F (cConj F (symH1C F).c4.x4) (isoKC F).c5.x4)) (cMul F (cConj F (symH1C F).c4.x5) (isoKC F).c5.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (symH1C F).c5.x0) (isoKC F).c5.x0) (cMul F (cConj F (symH1C F).c5.x1) (isoKC F).c5.x1)) (cMul F (cConj F (symH1C F).c5.x2) (isoKC F).c5.x2)) (cMul F (cConj F (symH1C F).c5.x3) (isoKC F).c5.x3)) (cMul F (cConj F (symH1C F).c5.x4) (isoKC F).c5.x4)) (cMul F (cConj F (symH1C F).c5.x5) (isoKC F).c5.x5)) = (rNat F 6)))) := by
  have h3 := m2_isolated_triple_is_three_mub F
  have hKu := h3.2.2.2.2.2.2.2.1
  exact ⟨⟨(rawInner6_eq F _ _).trans hKu.1, (rawInner6_eq F _ _).trans hKu.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.1⟩,
         ⟨(rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
         ⟨(rawUnbiased6_iff_pair F (symH1C F) _ F.one (rNat F 6)).mpr h3.2.2.2.2.2.2.2.2.1,
          (rawUnbiased6_iff_pair F (symH1C F) _ F.one (rNat F 6)).mpr h3.2.2.2.2.2.2.2.2.2.1,
          (rawUnbiased6_iff_pair F (symH1C F) _ F.one (rNat F 6)).mpr h3.2.2.2.2.2.2.2.2.2.2.1,
          (rawUnbiased6_iff_pair F (symH1C F) _ F.one (rNat F 6)).mpr h3.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawUnbiased6_iff_pair F (symH1C F) _ F.one (rNat F 6)).mpr h3.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawUnbiased6_iff_pair F (symH1C F) _ F.one (rNat F 6)).mpr h3.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

/-- **Zero-Opacity Unpacked M2 Sharpness Witness (`{I_6, DFT_6, dftIsoK}`, Hadamard scale `dH = 1`)**: Constructively certifies all 93 unpacked coordinate & inner-product equations of a 3-MUB triplet. -/
theorem m2_hadamard_dft6_three_mub_raw {R : Type} (F : OrderedF6Field R) :
    ((cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dftIsoKC F).c0.x0) (dftIsoKC F).c0.x0) (cMul F (cConj F (dftIsoKC F).c0.x1) (dftIsoKC F).c0.x1)) (cMul F (cConj F (dftIsoKC F).c0.x2) (dftIsoKC F).c0.x2)) (cMul F (cConj F (dftIsoKC F).c0.x3) (dftIsoKC F).c0.x3)) (cMul F (cConj F (dftIsoKC F).c0.x4) (dftIsoKC F).c0.x4)) (cMul F (cConj F (dftIsoKC F).c0.x5) (dftIsoKC F).c0.x5) = ⟨(rNat F 6), F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dftIsoKC F).c1.x0) (dftIsoKC F).c1.x0) (cMul F (cConj F (dftIsoKC F).c1.x1) (dftIsoKC F).c1.x1)) (cMul F (cConj F (dftIsoKC F).c1.x2) (dftIsoKC F).c1.x2)) (cMul F (cConj F (dftIsoKC F).c1.x3) (dftIsoKC F).c1.x3)) (cMul F (cConj F (dftIsoKC F).c1.x4) (dftIsoKC F).c1.x4)) (cMul F (cConj F (dftIsoKC F).c1.x5) (dftIsoKC F).c1.x5) = ⟨(rNat F 6), F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dftIsoKC F).c2.x0) (dftIsoKC F).c2.x0) (cMul F (cConj F (dftIsoKC F).c2.x1) (dftIsoKC F).c2.x1)) (cMul F (cConj F (dftIsoKC F).c2.x2) (dftIsoKC F).c2.x2)) (cMul F (cConj F (dftIsoKC F).c2.x3) (dftIsoKC F).c2.x3)) (cMul F (cConj F (dftIsoKC F).c2.x4) (dftIsoKC F).c2.x4)) (cMul F (cConj F (dftIsoKC F).c2.x5) (dftIsoKC F).c2.x5) = ⟨(rNat F 6), F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dftIsoKC F).c3.x0) (dftIsoKC F).c3.x0) (cMul F (cConj F (dftIsoKC F).c3.x1) (dftIsoKC F).c3.x1)) (cMul F (cConj F (dftIsoKC F).c3.x2) (dftIsoKC F).c3.x2)) (cMul F (cConj F (dftIsoKC F).c3.x3) (dftIsoKC F).c3.x3)) (cMul F (cConj F (dftIsoKC F).c3.x4) (dftIsoKC F).c3.x4)) (cMul F (cConj F (dftIsoKC F).c3.x5) (dftIsoKC F).c3.x5) = ⟨(rNat F 6), F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dftIsoKC F).c4.x0) (dftIsoKC F).c4.x0) (cMul F (cConj F (dftIsoKC F).c4.x1) (dftIsoKC F).c4.x1)) (cMul F (cConj F (dftIsoKC F).c4.x2) (dftIsoKC F).c4.x2)) (cMul F (cConj F (dftIsoKC F).c4.x3) (dftIsoKC F).c4.x3)) (cMul F (cConj F (dftIsoKC F).c4.x4) (dftIsoKC F).c4.x4)) (cMul F (cConj F (dftIsoKC F).c4.x5) (dftIsoKC F).c4.x5) = ⟨(rNat F 6), F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dftIsoKC F).c5.x0) (dftIsoKC F).c5.x0) (cMul F (cConj F (dftIsoKC F).c5.x1) (dftIsoKC F).c5.x1)) (cMul F (cConj F (dftIsoKC F).c5.x2) (dftIsoKC F).c5.x2)) (cMul F (cConj F (dftIsoKC F).c5.x3) (dftIsoKC F).c5.x3)) (cMul F (cConj F (dftIsoKC F).c5.x4) (dftIsoKC F).c5.x4)) (cMul F (cConj F (dftIsoKC F).c5.x5) (dftIsoKC F).c5.x5) = ⟨(rNat F 6), F.zero⟩)) ∧
    ((cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dftIsoKC F).c0.x0) (dftIsoKC F).c1.x0) (cMul F (cConj F (dftIsoKC F).c0.x1) (dftIsoKC F).c1.x1)) (cMul F (cConj F (dftIsoKC F).c0.x2) (dftIsoKC F).c1.x2)) (cMul F (cConj F (dftIsoKC F).c0.x3) (dftIsoKC F).c1.x3)) (cMul F (cConj F (dftIsoKC F).c0.x4) (dftIsoKC F).c1.x4)) (cMul F (cConj F (dftIsoKC F).c0.x5) (dftIsoKC F).c1.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dftIsoKC F).c0.x0) (dftIsoKC F).c2.x0) (cMul F (cConj F (dftIsoKC F).c0.x1) (dftIsoKC F).c2.x1)) (cMul F (cConj F (dftIsoKC F).c0.x2) (dftIsoKC F).c2.x2)) (cMul F (cConj F (dftIsoKC F).c0.x3) (dftIsoKC F).c2.x3)) (cMul F (cConj F (dftIsoKC F).c0.x4) (dftIsoKC F).c2.x4)) (cMul F (cConj F (dftIsoKC F).c0.x5) (dftIsoKC F).c2.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dftIsoKC F).c0.x0) (dftIsoKC F).c3.x0) (cMul F (cConj F (dftIsoKC F).c0.x1) (dftIsoKC F).c3.x1)) (cMul F (cConj F (dftIsoKC F).c0.x2) (dftIsoKC F).c3.x2)) (cMul F (cConj F (dftIsoKC F).c0.x3) (dftIsoKC F).c3.x3)) (cMul F (cConj F (dftIsoKC F).c0.x4) (dftIsoKC F).c3.x4)) (cMul F (cConj F (dftIsoKC F).c0.x5) (dftIsoKC F).c3.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dftIsoKC F).c0.x0) (dftIsoKC F).c4.x0) (cMul F (cConj F (dftIsoKC F).c0.x1) (dftIsoKC F).c4.x1)) (cMul F (cConj F (dftIsoKC F).c0.x2) (dftIsoKC F).c4.x2)) (cMul F (cConj F (dftIsoKC F).c0.x3) (dftIsoKC F).c4.x3)) (cMul F (cConj F (dftIsoKC F).c0.x4) (dftIsoKC F).c4.x4)) (cMul F (cConj F (dftIsoKC F).c0.x5) (dftIsoKC F).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dftIsoKC F).c0.x0) (dftIsoKC F).c5.x0) (cMul F (cConj F (dftIsoKC F).c0.x1) (dftIsoKC F).c5.x1)) (cMul F (cConj F (dftIsoKC F).c0.x2) (dftIsoKC F).c5.x2)) (cMul F (cConj F (dftIsoKC F).c0.x3) (dftIsoKC F).c5.x3)) (cMul F (cConj F (dftIsoKC F).c0.x4) (dftIsoKC F).c5.x4)) (cMul F (cConj F (dftIsoKC F).c0.x5) (dftIsoKC F).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dftIsoKC F).c1.x0) (dftIsoKC F).c2.x0) (cMul F (cConj F (dftIsoKC F).c1.x1) (dftIsoKC F).c2.x1)) (cMul F (cConj F (dftIsoKC F).c1.x2) (dftIsoKC F).c2.x2)) (cMul F (cConj F (dftIsoKC F).c1.x3) (dftIsoKC F).c2.x3)) (cMul F (cConj F (dftIsoKC F).c1.x4) (dftIsoKC F).c2.x4)) (cMul F (cConj F (dftIsoKC F).c1.x5) (dftIsoKC F).c2.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dftIsoKC F).c1.x0) (dftIsoKC F).c3.x0) (cMul F (cConj F (dftIsoKC F).c1.x1) (dftIsoKC F).c3.x1)) (cMul F (cConj F (dftIsoKC F).c1.x2) (dftIsoKC F).c3.x2)) (cMul F (cConj F (dftIsoKC F).c1.x3) (dftIsoKC F).c3.x3)) (cMul F (cConj F (dftIsoKC F).c1.x4) (dftIsoKC F).c3.x4)) (cMul F (cConj F (dftIsoKC F).c1.x5) (dftIsoKC F).c3.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dftIsoKC F).c1.x0) (dftIsoKC F).c4.x0) (cMul F (cConj F (dftIsoKC F).c1.x1) (dftIsoKC F).c4.x1)) (cMul F (cConj F (dftIsoKC F).c1.x2) (dftIsoKC F).c4.x2)) (cMul F (cConj F (dftIsoKC F).c1.x3) (dftIsoKC F).c4.x3)) (cMul F (cConj F (dftIsoKC F).c1.x4) (dftIsoKC F).c4.x4)) (cMul F (cConj F (dftIsoKC F).c1.x5) (dftIsoKC F).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dftIsoKC F).c1.x0) (dftIsoKC F).c5.x0) (cMul F (cConj F (dftIsoKC F).c1.x1) (dftIsoKC F).c5.x1)) (cMul F (cConj F (dftIsoKC F).c1.x2) (dftIsoKC F).c5.x2)) (cMul F (cConj F (dftIsoKC F).c1.x3) (dftIsoKC F).c5.x3)) (cMul F (cConj F (dftIsoKC F).c1.x4) (dftIsoKC F).c5.x4)) (cMul F (cConj F (dftIsoKC F).c1.x5) (dftIsoKC F).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dftIsoKC F).c2.x0) (dftIsoKC F).c3.x0) (cMul F (cConj F (dftIsoKC F).c2.x1) (dftIsoKC F).c3.x1)) (cMul F (cConj F (dftIsoKC F).c2.x2) (dftIsoKC F).c3.x2)) (cMul F (cConj F (dftIsoKC F).c2.x3) (dftIsoKC F).c3.x3)) (cMul F (cConj F (dftIsoKC F).c2.x4) (dftIsoKC F).c3.x4)) (cMul F (cConj F (dftIsoKC F).c2.x5) (dftIsoKC F).c3.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dftIsoKC F).c2.x0) (dftIsoKC F).c4.x0) (cMul F (cConj F (dftIsoKC F).c2.x1) (dftIsoKC F).c4.x1)) (cMul F (cConj F (dftIsoKC F).c2.x2) (dftIsoKC F).c4.x2)) (cMul F (cConj F (dftIsoKC F).c2.x3) (dftIsoKC F).c4.x3)) (cMul F (cConj F (dftIsoKC F).c2.x4) (dftIsoKC F).c4.x4)) (cMul F (cConj F (dftIsoKC F).c2.x5) (dftIsoKC F).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dftIsoKC F).c2.x0) (dftIsoKC F).c5.x0) (cMul F (cConj F (dftIsoKC F).c2.x1) (dftIsoKC F).c5.x1)) (cMul F (cConj F (dftIsoKC F).c2.x2) (dftIsoKC F).c5.x2)) (cMul F (cConj F (dftIsoKC F).c2.x3) (dftIsoKC F).c5.x3)) (cMul F (cConj F (dftIsoKC F).c2.x4) (dftIsoKC F).c5.x4)) (cMul F (cConj F (dftIsoKC F).c2.x5) (dftIsoKC F).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dftIsoKC F).c3.x0) (dftIsoKC F).c4.x0) (cMul F (cConj F (dftIsoKC F).c3.x1) (dftIsoKC F).c4.x1)) (cMul F (cConj F (dftIsoKC F).c3.x2) (dftIsoKC F).c4.x2)) (cMul F (cConj F (dftIsoKC F).c3.x3) (dftIsoKC F).c4.x3)) (cMul F (cConj F (dftIsoKC F).c3.x4) (dftIsoKC F).c4.x4)) (cMul F (cConj F (dftIsoKC F).c3.x5) (dftIsoKC F).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dftIsoKC F).c3.x0) (dftIsoKC F).c5.x0) (cMul F (cConj F (dftIsoKC F).c3.x1) (dftIsoKC F).c5.x1)) (cMul F (cConj F (dftIsoKC F).c3.x2) (dftIsoKC F).c5.x2)) (cMul F (cConj F (dftIsoKC F).c3.x3) (dftIsoKC F).c5.x3)) (cMul F (cConj F (dftIsoKC F).c3.x4) (dftIsoKC F).c5.x4)) (cMul F (cConj F (dftIsoKC F).c3.x5) (dftIsoKC F).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dftIsoKC F).c4.x0) (dftIsoKC F).c5.x0) (cMul F (cConj F (dftIsoKC F).c4.x1) (dftIsoKC F).c5.x1)) (cMul F (cConj F (dftIsoKC F).c4.x2) (dftIsoKC F).c5.x2)) (cMul F (cConj F (dftIsoKC F).c4.x3) (dftIsoKC F).c5.x3)) (cMul F (cConj F (dftIsoKC F).c4.x4) (dftIsoKC F).c5.x4)) (cMul F (cConj F (dftIsoKC F).c4.x5) (dftIsoKC F).c5.x5) = ⟨F.zero, F.zero⟩)) ∧
    (((cNormSq F (dftIsoKC F).c0.x0 = F.one ∧ cNormSq F (dftIsoKC F).c0.x1 = F.one ∧ cNormSq F (dftIsoKC F).c0.x2 = F.one ∧ cNormSq F (dftIsoKC F).c0.x3 = F.one ∧ cNormSq F (dftIsoKC F).c0.x4 = F.one ∧ cNormSq F (dftIsoKC F).c0.x5 = F.one) ∧
       (cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c0.x0) (dftIsoKC F).c0.x0) (cMul F (cConj F (dft6C F).c0.x1) (dftIsoKC F).c0.x1)) (cMul F (cConj F (dft6C F).c0.x2) (dftIsoKC F).c0.x2)) (cMul F (cConj F (dft6C F).c0.x3) (dftIsoKC F).c0.x3)) (cMul F (cConj F (dft6C F).c0.x4) (dftIsoKC F).c0.x4)) (cMul F (cConj F (dft6C F).c0.x5) (dftIsoKC F).c0.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c1.x0) (dftIsoKC F).c0.x0) (cMul F (cConj F (dft6C F).c1.x1) (dftIsoKC F).c0.x1)) (cMul F (cConj F (dft6C F).c1.x2) (dftIsoKC F).c0.x2)) (cMul F (cConj F (dft6C F).c1.x3) (dftIsoKC F).c0.x3)) (cMul F (cConj F (dft6C F).c1.x4) (dftIsoKC F).c0.x4)) (cMul F (cConj F (dft6C F).c1.x5) (dftIsoKC F).c0.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c2.x0) (dftIsoKC F).c0.x0) (cMul F (cConj F (dft6C F).c2.x1) (dftIsoKC F).c0.x1)) (cMul F (cConj F (dft6C F).c2.x2) (dftIsoKC F).c0.x2)) (cMul F (cConj F (dft6C F).c2.x3) (dftIsoKC F).c0.x3)) (cMul F (cConj F (dft6C F).c2.x4) (dftIsoKC F).c0.x4)) (cMul F (cConj F (dft6C F).c2.x5) (dftIsoKC F).c0.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c3.x0) (dftIsoKC F).c0.x0) (cMul F (cConj F (dft6C F).c3.x1) (dftIsoKC F).c0.x1)) (cMul F (cConj F (dft6C F).c3.x2) (dftIsoKC F).c0.x2)) (cMul F (cConj F (dft6C F).c3.x3) (dftIsoKC F).c0.x3)) (cMul F (cConj F (dft6C F).c3.x4) (dftIsoKC F).c0.x4)) (cMul F (cConj F (dft6C F).c3.x5) (dftIsoKC F).c0.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c4.x0) (dftIsoKC F).c0.x0) (cMul F (cConj F (dft6C F).c4.x1) (dftIsoKC F).c0.x1)) (cMul F (cConj F (dft6C F).c4.x2) (dftIsoKC F).c0.x2)) (cMul F (cConj F (dft6C F).c4.x3) (dftIsoKC F).c0.x3)) (cMul F (cConj F (dft6C F).c4.x4) (dftIsoKC F).c0.x4)) (cMul F (cConj F (dft6C F).c4.x5) (dftIsoKC F).c0.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c5.x0) (dftIsoKC F).c0.x0) (cMul F (cConj F (dft6C F).c5.x1) (dftIsoKC F).c0.x1)) (cMul F (cConj F (dft6C F).c5.x2) (dftIsoKC F).c0.x2)) (cMul F (cConj F (dft6C F).c5.x3) (dftIsoKC F).c0.x3)) (cMul F (cConj F (dft6C F).c5.x4) (dftIsoKC F).c0.x4)) (cMul F (cConj F (dft6C F).c5.x5) (dftIsoKC F).c0.x5)) = (rNat F 6))) ∧
      ((cNormSq F (dftIsoKC F).c1.x0 = F.one ∧ cNormSq F (dftIsoKC F).c1.x1 = F.one ∧ cNormSq F (dftIsoKC F).c1.x2 = F.one ∧ cNormSq F (dftIsoKC F).c1.x3 = F.one ∧ cNormSq F (dftIsoKC F).c1.x4 = F.one ∧ cNormSq F (dftIsoKC F).c1.x5 = F.one) ∧
       (cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c0.x0) (dftIsoKC F).c1.x0) (cMul F (cConj F (dft6C F).c0.x1) (dftIsoKC F).c1.x1)) (cMul F (cConj F (dft6C F).c0.x2) (dftIsoKC F).c1.x2)) (cMul F (cConj F (dft6C F).c0.x3) (dftIsoKC F).c1.x3)) (cMul F (cConj F (dft6C F).c0.x4) (dftIsoKC F).c1.x4)) (cMul F (cConj F (dft6C F).c0.x5) (dftIsoKC F).c1.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c1.x0) (dftIsoKC F).c1.x0) (cMul F (cConj F (dft6C F).c1.x1) (dftIsoKC F).c1.x1)) (cMul F (cConj F (dft6C F).c1.x2) (dftIsoKC F).c1.x2)) (cMul F (cConj F (dft6C F).c1.x3) (dftIsoKC F).c1.x3)) (cMul F (cConj F (dft6C F).c1.x4) (dftIsoKC F).c1.x4)) (cMul F (cConj F (dft6C F).c1.x5) (dftIsoKC F).c1.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c2.x0) (dftIsoKC F).c1.x0) (cMul F (cConj F (dft6C F).c2.x1) (dftIsoKC F).c1.x1)) (cMul F (cConj F (dft6C F).c2.x2) (dftIsoKC F).c1.x2)) (cMul F (cConj F (dft6C F).c2.x3) (dftIsoKC F).c1.x3)) (cMul F (cConj F (dft6C F).c2.x4) (dftIsoKC F).c1.x4)) (cMul F (cConj F (dft6C F).c2.x5) (dftIsoKC F).c1.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c3.x0) (dftIsoKC F).c1.x0) (cMul F (cConj F (dft6C F).c3.x1) (dftIsoKC F).c1.x1)) (cMul F (cConj F (dft6C F).c3.x2) (dftIsoKC F).c1.x2)) (cMul F (cConj F (dft6C F).c3.x3) (dftIsoKC F).c1.x3)) (cMul F (cConj F (dft6C F).c3.x4) (dftIsoKC F).c1.x4)) (cMul F (cConj F (dft6C F).c3.x5) (dftIsoKC F).c1.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c4.x0) (dftIsoKC F).c1.x0) (cMul F (cConj F (dft6C F).c4.x1) (dftIsoKC F).c1.x1)) (cMul F (cConj F (dft6C F).c4.x2) (dftIsoKC F).c1.x2)) (cMul F (cConj F (dft6C F).c4.x3) (dftIsoKC F).c1.x3)) (cMul F (cConj F (dft6C F).c4.x4) (dftIsoKC F).c1.x4)) (cMul F (cConj F (dft6C F).c4.x5) (dftIsoKC F).c1.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c5.x0) (dftIsoKC F).c1.x0) (cMul F (cConj F (dft6C F).c5.x1) (dftIsoKC F).c1.x1)) (cMul F (cConj F (dft6C F).c5.x2) (dftIsoKC F).c1.x2)) (cMul F (cConj F (dft6C F).c5.x3) (dftIsoKC F).c1.x3)) (cMul F (cConj F (dft6C F).c5.x4) (dftIsoKC F).c1.x4)) (cMul F (cConj F (dft6C F).c5.x5) (dftIsoKC F).c1.x5)) = (rNat F 6))) ∧
      ((cNormSq F (dftIsoKC F).c2.x0 = F.one ∧ cNormSq F (dftIsoKC F).c2.x1 = F.one ∧ cNormSq F (dftIsoKC F).c2.x2 = F.one ∧ cNormSq F (dftIsoKC F).c2.x3 = F.one ∧ cNormSq F (dftIsoKC F).c2.x4 = F.one ∧ cNormSq F (dftIsoKC F).c2.x5 = F.one) ∧
       (cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c0.x0) (dftIsoKC F).c2.x0) (cMul F (cConj F (dft6C F).c0.x1) (dftIsoKC F).c2.x1)) (cMul F (cConj F (dft6C F).c0.x2) (dftIsoKC F).c2.x2)) (cMul F (cConj F (dft6C F).c0.x3) (dftIsoKC F).c2.x3)) (cMul F (cConj F (dft6C F).c0.x4) (dftIsoKC F).c2.x4)) (cMul F (cConj F (dft6C F).c0.x5) (dftIsoKC F).c2.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c1.x0) (dftIsoKC F).c2.x0) (cMul F (cConj F (dft6C F).c1.x1) (dftIsoKC F).c2.x1)) (cMul F (cConj F (dft6C F).c1.x2) (dftIsoKC F).c2.x2)) (cMul F (cConj F (dft6C F).c1.x3) (dftIsoKC F).c2.x3)) (cMul F (cConj F (dft6C F).c1.x4) (dftIsoKC F).c2.x4)) (cMul F (cConj F (dft6C F).c1.x5) (dftIsoKC F).c2.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c2.x0) (dftIsoKC F).c2.x0) (cMul F (cConj F (dft6C F).c2.x1) (dftIsoKC F).c2.x1)) (cMul F (cConj F (dft6C F).c2.x2) (dftIsoKC F).c2.x2)) (cMul F (cConj F (dft6C F).c2.x3) (dftIsoKC F).c2.x3)) (cMul F (cConj F (dft6C F).c2.x4) (dftIsoKC F).c2.x4)) (cMul F (cConj F (dft6C F).c2.x5) (dftIsoKC F).c2.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c3.x0) (dftIsoKC F).c2.x0) (cMul F (cConj F (dft6C F).c3.x1) (dftIsoKC F).c2.x1)) (cMul F (cConj F (dft6C F).c3.x2) (dftIsoKC F).c2.x2)) (cMul F (cConj F (dft6C F).c3.x3) (dftIsoKC F).c2.x3)) (cMul F (cConj F (dft6C F).c3.x4) (dftIsoKC F).c2.x4)) (cMul F (cConj F (dft6C F).c3.x5) (dftIsoKC F).c2.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c4.x0) (dftIsoKC F).c2.x0) (cMul F (cConj F (dft6C F).c4.x1) (dftIsoKC F).c2.x1)) (cMul F (cConj F (dft6C F).c4.x2) (dftIsoKC F).c2.x2)) (cMul F (cConj F (dft6C F).c4.x3) (dftIsoKC F).c2.x3)) (cMul F (cConj F (dft6C F).c4.x4) (dftIsoKC F).c2.x4)) (cMul F (cConj F (dft6C F).c4.x5) (dftIsoKC F).c2.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c5.x0) (dftIsoKC F).c2.x0) (cMul F (cConj F (dft6C F).c5.x1) (dftIsoKC F).c2.x1)) (cMul F (cConj F (dft6C F).c5.x2) (dftIsoKC F).c2.x2)) (cMul F (cConj F (dft6C F).c5.x3) (dftIsoKC F).c2.x3)) (cMul F (cConj F (dft6C F).c5.x4) (dftIsoKC F).c2.x4)) (cMul F (cConj F (dft6C F).c5.x5) (dftIsoKC F).c2.x5)) = (rNat F 6))) ∧
      ((cNormSq F (dftIsoKC F).c3.x0 = F.one ∧ cNormSq F (dftIsoKC F).c3.x1 = F.one ∧ cNormSq F (dftIsoKC F).c3.x2 = F.one ∧ cNormSq F (dftIsoKC F).c3.x3 = F.one ∧ cNormSq F (dftIsoKC F).c3.x4 = F.one ∧ cNormSq F (dftIsoKC F).c3.x5 = F.one) ∧
       (cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c0.x0) (dftIsoKC F).c3.x0) (cMul F (cConj F (dft6C F).c0.x1) (dftIsoKC F).c3.x1)) (cMul F (cConj F (dft6C F).c0.x2) (dftIsoKC F).c3.x2)) (cMul F (cConj F (dft6C F).c0.x3) (dftIsoKC F).c3.x3)) (cMul F (cConj F (dft6C F).c0.x4) (dftIsoKC F).c3.x4)) (cMul F (cConj F (dft6C F).c0.x5) (dftIsoKC F).c3.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c1.x0) (dftIsoKC F).c3.x0) (cMul F (cConj F (dft6C F).c1.x1) (dftIsoKC F).c3.x1)) (cMul F (cConj F (dft6C F).c1.x2) (dftIsoKC F).c3.x2)) (cMul F (cConj F (dft6C F).c1.x3) (dftIsoKC F).c3.x3)) (cMul F (cConj F (dft6C F).c1.x4) (dftIsoKC F).c3.x4)) (cMul F (cConj F (dft6C F).c1.x5) (dftIsoKC F).c3.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c2.x0) (dftIsoKC F).c3.x0) (cMul F (cConj F (dft6C F).c2.x1) (dftIsoKC F).c3.x1)) (cMul F (cConj F (dft6C F).c2.x2) (dftIsoKC F).c3.x2)) (cMul F (cConj F (dft6C F).c2.x3) (dftIsoKC F).c3.x3)) (cMul F (cConj F (dft6C F).c2.x4) (dftIsoKC F).c3.x4)) (cMul F (cConj F (dft6C F).c2.x5) (dftIsoKC F).c3.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c3.x0) (dftIsoKC F).c3.x0) (cMul F (cConj F (dft6C F).c3.x1) (dftIsoKC F).c3.x1)) (cMul F (cConj F (dft6C F).c3.x2) (dftIsoKC F).c3.x2)) (cMul F (cConj F (dft6C F).c3.x3) (dftIsoKC F).c3.x3)) (cMul F (cConj F (dft6C F).c3.x4) (dftIsoKC F).c3.x4)) (cMul F (cConj F (dft6C F).c3.x5) (dftIsoKC F).c3.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c4.x0) (dftIsoKC F).c3.x0) (cMul F (cConj F (dft6C F).c4.x1) (dftIsoKC F).c3.x1)) (cMul F (cConj F (dft6C F).c4.x2) (dftIsoKC F).c3.x2)) (cMul F (cConj F (dft6C F).c4.x3) (dftIsoKC F).c3.x3)) (cMul F (cConj F (dft6C F).c4.x4) (dftIsoKC F).c3.x4)) (cMul F (cConj F (dft6C F).c4.x5) (dftIsoKC F).c3.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c5.x0) (dftIsoKC F).c3.x0) (cMul F (cConj F (dft6C F).c5.x1) (dftIsoKC F).c3.x1)) (cMul F (cConj F (dft6C F).c5.x2) (dftIsoKC F).c3.x2)) (cMul F (cConj F (dft6C F).c5.x3) (dftIsoKC F).c3.x3)) (cMul F (cConj F (dft6C F).c5.x4) (dftIsoKC F).c3.x4)) (cMul F (cConj F (dft6C F).c5.x5) (dftIsoKC F).c3.x5)) = (rNat F 6))) ∧
      ((cNormSq F (dftIsoKC F).c4.x0 = F.one ∧ cNormSq F (dftIsoKC F).c4.x1 = F.one ∧ cNormSq F (dftIsoKC F).c4.x2 = F.one ∧ cNormSq F (dftIsoKC F).c4.x3 = F.one ∧ cNormSq F (dftIsoKC F).c4.x4 = F.one ∧ cNormSq F (dftIsoKC F).c4.x5 = F.one) ∧
       (cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c0.x0) (dftIsoKC F).c4.x0) (cMul F (cConj F (dft6C F).c0.x1) (dftIsoKC F).c4.x1)) (cMul F (cConj F (dft6C F).c0.x2) (dftIsoKC F).c4.x2)) (cMul F (cConj F (dft6C F).c0.x3) (dftIsoKC F).c4.x3)) (cMul F (cConj F (dft6C F).c0.x4) (dftIsoKC F).c4.x4)) (cMul F (cConj F (dft6C F).c0.x5) (dftIsoKC F).c4.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c1.x0) (dftIsoKC F).c4.x0) (cMul F (cConj F (dft6C F).c1.x1) (dftIsoKC F).c4.x1)) (cMul F (cConj F (dft6C F).c1.x2) (dftIsoKC F).c4.x2)) (cMul F (cConj F (dft6C F).c1.x3) (dftIsoKC F).c4.x3)) (cMul F (cConj F (dft6C F).c1.x4) (dftIsoKC F).c4.x4)) (cMul F (cConj F (dft6C F).c1.x5) (dftIsoKC F).c4.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c2.x0) (dftIsoKC F).c4.x0) (cMul F (cConj F (dft6C F).c2.x1) (dftIsoKC F).c4.x1)) (cMul F (cConj F (dft6C F).c2.x2) (dftIsoKC F).c4.x2)) (cMul F (cConj F (dft6C F).c2.x3) (dftIsoKC F).c4.x3)) (cMul F (cConj F (dft6C F).c2.x4) (dftIsoKC F).c4.x4)) (cMul F (cConj F (dft6C F).c2.x5) (dftIsoKC F).c4.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c3.x0) (dftIsoKC F).c4.x0) (cMul F (cConj F (dft6C F).c3.x1) (dftIsoKC F).c4.x1)) (cMul F (cConj F (dft6C F).c3.x2) (dftIsoKC F).c4.x2)) (cMul F (cConj F (dft6C F).c3.x3) (dftIsoKC F).c4.x3)) (cMul F (cConj F (dft6C F).c3.x4) (dftIsoKC F).c4.x4)) (cMul F (cConj F (dft6C F).c3.x5) (dftIsoKC F).c4.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c4.x0) (dftIsoKC F).c4.x0) (cMul F (cConj F (dft6C F).c4.x1) (dftIsoKC F).c4.x1)) (cMul F (cConj F (dft6C F).c4.x2) (dftIsoKC F).c4.x2)) (cMul F (cConj F (dft6C F).c4.x3) (dftIsoKC F).c4.x3)) (cMul F (cConj F (dft6C F).c4.x4) (dftIsoKC F).c4.x4)) (cMul F (cConj F (dft6C F).c4.x5) (dftIsoKC F).c4.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c5.x0) (dftIsoKC F).c4.x0) (cMul F (cConj F (dft6C F).c5.x1) (dftIsoKC F).c4.x1)) (cMul F (cConj F (dft6C F).c5.x2) (dftIsoKC F).c4.x2)) (cMul F (cConj F (dft6C F).c5.x3) (dftIsoKC F).c4.x3)) (cMul F (cConj F (dft6C F).c5.x4) (dftIsoKC F).c4.x4)) (cMul F (cConj F (dft6C F).c5.x5) (dftIsoKC F).c4.x5)) = (rNat F 6))) ∧
      ((cNormSq F (dftIsoKC F).c5.x0 = F.one ∧ cNormSq F (dftIsoKC F).c5.x1 = F.one ∧ cNormSq F (dftIsoKC F).c5.x2 = F.one ∧ cNormSq F (dftIsoKC F).c5.x3 = F.one ∧ cNormSq F (dftIsoKC F).c5.x4 = F.one ∧ cNormSq F (dftIsoKC F).c5.x5 = F.one) ∧
       (cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c0.x0) (dftIsoKC F).c5.x0) (cMul F (cConj F (dft6C F).c0.x1) (dftIsoKC F).c5.x1)) (cMul F (cConj F (dft6C F).c0.x2) (dftIsoKC F).c5.x2)) (cMul F (cConj F (dft6C F).c0.x3) (dftIsoKC F).c5.x3)) (cMul F (cConj F (dft6C F).c0.x4) (dftIsoKC F).c5.x4)) (cMul F (cConj F (dft6C F).c0.x5) (dftIsoKC F).c5.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c1.x0) (dftIsoKC F).c5.x0) (cMul F (cConj F (dft6C F).c1.x1) (dftIsoKC F).c5.x1)) (cMul F (cConj F (dft6C F).c1.x2) (dftIsoKC F).c5.x2)) (cMul F (cConj F (dft6C F).c1.x3) (dftIsoKC F).c5.x3)) (cMul F (cConj F (dft6C F).c1.x4) (dftIsoKC F).c5.x4)) (cMul F (cConj F (dft6C F).c1.x5) (dftIsoKC F).c5.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c2.x0) (dftIsoKC F).c5.x0) (cMul F (cConj F (dft6C F).c2.x1) (dftIsoKC F).c5.x1)) (cMul F (cConj F (dft6C F).c2.x2) (dftIsoKC F).c5.x2)) (cMul F (cConj F (dft6C F).c2.x3) (dftIsoKC F).c5.x3)) (cMul F (cConj F (dft6C F).c2.x4) (dftIsoKC F).c5.x4)) (cMul F (cConj F (dft6C F).c2.x5) (dftIsoKC F).c5.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c3.x0) (dftIsoKC F).c5.x0) (cMul F (cConj F (dft6C F).c3.x1) (dftIsoKC F).c5.x1)) (cMul F (cConj F (dft6C F).c3.x2) (dftIsoKC F).c5.x2)) (cMul F (cConj F (dft6C F).c3.x3) (dftIsoKC F).c5.x3)) (cMul F (cConj F (dft6C F).c3.x4) (dftIsoKC F).c5.x4)) (cMul F (cConj F (dft6C F).c3.x5) (dftIsoKC F).c5.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c4.x0) (dftIsoKC F).c5.x0) (cMul F (cConj F (dft6C F).c4.x1) (dftIsoKC F).c5.x1)) (cMul F (cConj F (dft6C F).c4.x2) (dftIsoKC F).c5.x2)) (cMul F (cConj F (dft6C F).c4.x3) (dftIsoKC F).c5.x3)) (cMul F (cConj F (dft6C F).c4.x4) (dftIsoKC F).c5.x4)) (cMul F (cConj F (dft6C F).c4.x5) (dftIsoKC F).c5.x5)) = (rNat F 6) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (dft6C F).c5.x0) (dftIsoKC F).c5.x0) (cMul F (cConj F (dft6C F).c5.x1) (dftIsoKC F).c5.x1)) (cMul F (cConj F (dft6C F).c5.x2) (dftIsoKC F).c5.x2)) (cMul F (cConj F (dft6C F).c5.x3) (dftIsoKC F).c5.x3)) (cMul F (cConj F (dft6C F).c5.x4) (dftIsoKC F).c5.x4)) (cMul F (cConj F (dft6C F).c5.x5) (dftIsoKC F).c5.x5)) = (rNat F 6)))) := by
  have h3 := m2_dft6_admits_three_mub F
  have hKu := h3.2.2.2.2.2.2.2.1
  exact ⟨⟨(rawInner6_eq F _ _).trans hKu.1, (rawInner6_eq F _ _).trans hKu.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.1⟩,
         ⟨(rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
         ⟨(rawUnbiased6_iff_pair F (dft6C F) _ F.one (rNat F 6)).mpr h3.2.2.2.2.2.2.2.2.1,
          (rawUnbiased6_iff_pair F (dft6C F) _ F.one (rNat F 6)).mpr h3.2.2.2.2.2.2.2.2.2.1,
          (rawUnbiased6_iff_pair F (dft6C F) _ F.one (rNat F 6)).mpr h3.2.2.2.2.2.2.2.2.2.2.1,
          (rawUnbiased6_iff_pair F (dft6C F) _ F.one (rNat F 6)).mpr h3.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawUnbiased6_iff_pair F (dft6C F) _ F.one (rNat F 6)).mpr h3.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawUnbiased6_iff_pair F (dft6C F) _ F.one (rNat F 6)).mpr h3.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

/-- **Zero-Opacity Unpacked Orthonormal Unitary M2 Sharpness Witness (`{I_6, s · symH 1, s · isoK}`, `6 |s|^2 = 1`)**: Constructively certifies all 93 unpacked coordinate & inner-product equations of an orthonormal 3-MUB triplet. -/
theorem m2_unitary_symH1_three_mub_raw {R : Type} (F : OrderedF6Field R)
    {s : ComplexOver R} (hs : F.mul (rNat F 6) (cNormSq F s) = F.one) :
    ((cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x0) (scaleMat6 (complexOps F) s (isoKC F)).c0.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x1) (scaleMat6 (complexOps F) s (isoKC F)).c0.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x2) (scaleMat6 (complexOps F) s (isoKC F)).c0.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x3) (scaleMat6 (complexOps F) s (isoKC F)).c0.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x4) (scaleMat6 (complexOps F) s (isoKC F)).c0.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x5) (scaleMat6 (complexOps F) s (isoKC F)).c0.x5) = ⟨F.one, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x0) (scaleMat6 (complexOps F) s (isoKC F)).c1.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x1) (scaleMat6 (complexOps F) s (isoKC F)).c1.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x2) (scaleMat6 (complexOps F) s (isoKC F)).c1.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x3) (scaleMat6 (complexOps F) s (isoKC F)).c1.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x4) (scaleMat6 (complexOps F) s (isoKC F)).c1.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x5) (scaleMat6 (complexOps F) s (isoKC F)).c1.x5) = ⟨F.one, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c2.x0) (scaleMat6 (complexOps F) s (isoKC F)).c2.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c2.x1) (scaleMat6 (complexOps F) s (isoKC F)).c2.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c2.x2) (scaleMat6 (complexOps F) s (isoKC F)).c2.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c2.x3) (scaleMat6 (complexOps F) s (isoKC F)).c2.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c2.x4) (scaleMat6 (complexOps F) s (isoKC F)).c2.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c2.x5) (scaleMat6 (complexOps F) s (isoKC F)).c2.x5) = ⟨F.one, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c3.x0) (scaleMat6 (complexOps F) s (isoKC F)).c3.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c3.x1) (scaleMat6 (complexOps F) s (isoKC F)).c3.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c3.x2) (scaleMat6 (complexOps F) s (isoKC F)).c3.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c3.x3) (scaleMat6 (complexOps F) s (isoKC F)).c3.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c3.x4) (scaleMat6 (complexOps F) s (isoKC F)).c3.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c3.x5) (scaleMat6 (complexOps F) s (isoKC F)).c3.x5) = ⟨F.one, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c4.x0) (scaleMat6 (complexOps F) s (isoKC F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c4.x1) (scaleMat6 (complexOps F) s (isoKC F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c4.x2) (scaleMat6 (complexOps F) s (isoKC F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c4.x3) (scaleMat6 (complexOps F) s (isoKC F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c4.x4) (scaleMat6 (complexOps F) s (isoKC F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c4.x5) (scaleMat6 (complexOps F) s (isoKC F)).c4.x5) = ⟨F.one, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c5.x0) (scaleMat6 (complexOps F) s (isoKC F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c5.x1) (scaleMat6 (complexOps F) s (isoKC F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c5.x2) (scaleMat6 (complexOps F) s (isoKC F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c5.x3) (scaleMat6 (complexOps F) s (isoKC F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c5.x4) (scaleMat6 (complexOps F) s (isoKC F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c5.x5) (scaleMat6 (complexOps F) s (isoKC F)).c5.x5) = ⟨F.one, F.zero⟩)) ∧
    ((cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x0) (scaleMat6 (complexOps F) s (isoKC F)).c1.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x1) (scaleMat6 (complexOps F) s (isoKC F)).c1.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x2) (scaleMat6 (complexOps F) s (isoKC F)).c1.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x3) (scaleMat6 (complexOps F) s (isoKC F)).c1.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x4) (scaleMat6 (complexOps F) s (isoKC F)).c1.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x5) (scaleMat6 (complexOps F) s (isoKC F)).c1.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x0) (scaleMat6 (complexOps F) s (isoKC F)).c2.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x1) (scaleMat6 (complexOps F) s (isoKC F)).c2.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x2) (scaleMat6 (complexOps F) s (isoKC F)).c2.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x3) (scaleMat6 (complexOps F) s (isoKC F)).c2.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x4) (scaleMat6 (complexOps F) s (isoKC F)).c2.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x5) (scaleMat6 (complexOps F) s (isoKC F)).c2.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x0) (scaleMat6 (complexOps F) s (isoKC F)).c3.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x1) (scaleMat6 (complexOps F) s (isoKC F)).c3.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x2) (scaleMat6 (complexOps F) s (isoKC F)).c3.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x3) (scaleMat6 (complexOps F) s (isoKC F)).c3.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x4) (scaleMat6 (complexOps F) s (isoKC F)).c3.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x5) (scaleMat6 (complexOps F) s (isoKC F)).c3.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x0) (scaleMat6 (complexOps F) s (isoKC F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x1) (scaleMat6 (complexOps F) s (isoKC F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x2) (scaleMat6 (complexOps F) s (isoKC F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x3) (scaleMat6 (complexOps F) s (isoKC F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x4) (scaleMat6 (complexOps F) s (isoKC F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x5) (scaleMat6 (complexOps F) s (isoKC F)).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x0) (scaleMat6 (complexOps F) s (isoKC F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x1) (scaleMat6 (complexOps F) s (isoKC F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x2) (scaleMat6 (complexOps F) s (isoKC F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x3) (scaleMat6 (complexOps F) s (isoKC F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x4) (scaleMat6 (complexOps F) s (isoKC F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c0.x5) (scaleMat6 (complexOps F) s (isoKC F)).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x0) (scaleMat6 (complexOps F) s (isoKC F)).c2.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x1) (scaleMat6 (complexOps F) s (isoKC F)).c2.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x2) (scaleMat6 (complexOps F) s (isoKC F)).c2.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x3) (scaleMat6 (complexOps F) s (isoKC F)).c2.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x4) (scaleMat6 (complexOps F) s (isoKC F)).c2.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x5) (scaleMat6 (complexOps F) s (isoKC F)).c2.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x0) (scaleMat6 (complexOps F) s (isoKC F)).c3.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x1) (scaleMat6 (complexOps F) s (isoKC F)).c3.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x2) (scaleMat6 (complexOps F) s (isoKC F)).c3.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x3) (scaleMat6 (complexOps F) s (isoKC F)).c3.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x4) (scaleMat6 (complexOps F) s (isoKC F)).c3.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x5) (scaleMat6 (complexOps F) s (isoKC F)).c3.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x0) (scaleMat6 (complexOps F) s (isoKC F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x1) (scaleMat6 (complexOps F) s (isoKC F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x2) (scaleMat6 (complexOps F) s (isoKC F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x3) (scaleMat6 (complexOps F) s (isoKC F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x4) (scaleMat6 (complexOps F) s (isoKC F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x5) (scaleMat6 (complexOps F) s (isoKC F)).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x0) (scaleMat6 (complexOps F) s (isoKC F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x1) (scaleMat6 (complexOps F) s (isoKC F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x2) (scaleMat6 (complexOps F) s (isoKC F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x3) (scaleMat6 (complexOps F) s (isoKC F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x4) (scaleMat6 (complexOps F) s (isoKC F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c1.x5) (scaleMat6 (complexOps F) s (isoKC F)).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c2.x0) (scaleMat6 (complexOps F) s (isoKC F)).c3.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c2.x1) (scaleMat6 (complexOps F) s (isoKC F)).c3.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c2.x2) (scaleMat6 (complexOps F) s (isoKC F)).c3.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c2.x3) (scaleMat6 (complexOps F) s (isoKC F)).c3.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c2.x4) (scaleMat6 (complexOps F) s (isoKC F)).c3.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c2.x5) (scaleMat6 (complexOps F) s (isoKC F)).c3.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c2.x0) (scaleMat6 (complexOps F) s (isoKC F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c2.x1) (scaleMat6 (complexOps F) s (isoKC F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c2.x2) (scaleMat6 (complexOps F) s (isoKC F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c2.x3) (scaleMat6 (complexOps F) s (isoKC F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c2.x4) (scaleMat6 (complexOps F) s (isoKC F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c2.x5) (scaleMat6 (complexOps F) s (isoKC F)).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c2.x0) (scaleMat6 (complexOps F) s (isoKC F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c2.x1) (scaleMat6 (complexOps F) s (isoKC F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c2.x2) (scaleMat6 (complexOps F) s (isoKC F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c2.x3) (scaleMat6 (complexOps F) s (isoKC F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c2.x4) (scaleMat6 (complexOps F) s (isoKC F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c2.x5) (scaleMat6 (complexOps F) s (isoKC F)).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c3.x0) (scaleMat6 (complexOps F) s (isoKC F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c3.x1) (scaleMat6 (complexOps F) s (isoKC F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c3.x2) (scaleMat6 (complexOps F) s (isoKC F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c3.x3) (scaleMat6 (complexOps F) s (isoKC F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c3.x4) (scaleMat6 (complexOps F) s (isoKC F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c3.x5) (scaleMat6 (complexOps F) s (isoKC F)).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c3.x0) (scaleMat6 (complexOps F) s (isoKC F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c3.x1) (scaleMat6 (complexOps F) s (isoKC F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c3.x2) (scaleMat6 (complexOps F) s (isoKC F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c3.x3) (scaleMat6 (complexOps F) s (isoKC F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c3.x4) (scaleMat6 (complexOps F) s (isoKC F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c3.x5) (scaleMat6 (complexOps F) s (isoKC F)).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c4.x0) (scaleMat6 (complexOps F) s (isoKC F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c4.x1) (scaleMat6 (complexOps F) s (isoKC F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c4.x2) (scaleMat6 (complexOps F) s (isoKC F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c4.x3) (scaleMat6 (complexOps F) s (isoKC F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c4.x4) (scaleMat6 (complexOps F) s (isoKC F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (isoKC F)).c4.x5) (scaleMat6 (complexOps F) s (isoKC F)).c5.x5) = ⟨F.zero, F.zero⟩)) ∧
    (((cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c0.x0 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c0.x1 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c0.x2 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c0.x3 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c0.x4 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c0.x5 = (cNormSq F s)) ∧
       (cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x0) (scaleMat6 (complexOps F) s (isoKC F)).c0.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x1) (scaleMat6 (complexOps F) s (isoKC F)).c0.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x2) (scaleMat6 (complexOps F) s (isoKC F)).c0.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x3) (scaleMat6 (complexOps F) s (isoKC F)).c0.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x4) (scaleMat6 (complexOps F) s (isoKC F)).c0.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x5) (scaleMat6 (complexOps F) s (isoKC F)).c0.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x0) (scaleMat6 (complexOps F) s (isoKC F)).c0.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x1) (scaleMat6 (complexOps F) s (isoKC F)).c0.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x2) (scaleMat6 (complexOps F) s (isoKC F)).c0.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x3) (scaleMat6 (complexOps F) s (isoKC F)).c0.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x4) (scaleMat6 (complexOps F) s (isoKC F)).c0.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x5) (scaleMat6 (complexOps F) s (isoKC F)).c0.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x0) (scaleMat6 (complexOps F) s (isoKC F)).c0.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x1) (scaleMat6 (complexOps F) s (isoKC F)).c0.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x2) (scaleMat6 (complexOps F) s (isoKC F)).c0.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x3) (scaleMat6 (complexOps F) s (isoKC F)).c0.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x4) (scaleMat6 (complexOps F) s (isoKC F)).c0.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x5) (scaleMat6 (complexOps F) s (isoKC F)).c0.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x0) (scaleMat6 (complexOps F) s (isoKC F)).c0.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x1) (scaleMat6 (complexOps F) s (isoKC F)).c0.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x2) (scaleMat6 (complexOps F) s (isoKC F)).c0.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x3) (scaleMat6 (complexOps F) s (isoKC F)).c0.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x4) (scaleMat6 (complexOps F) s (isoKC F)).c0.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x5) (scaleMat6 (complexOps F) s (isoKC F)).c0.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x0) (scaleMat6 (complexOps F) s (isoKC F)).c0.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x1) (scaleMat6 (complexOps F) s (isoKC F)).c0.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x2) (scaleMat6 (complexOps F) s (isoKC F)).c0.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x3) (scaleMat6 (complexOps F) s (isoKC F)).c0.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x4) (scaleMat6 (complexOps F) s (isoKC F)).c0.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x5) (scaleMat6 (complexOps F) s (isoKC F)).c0.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x0) (scaleMat6 (complexOps F) s (isoKC F)).c0.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x1) (scaleMat6 (complexOps F) s (isoKC F)).c0.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x2) (scaleMat6 (complexOps F) s (isoKC F)).c0.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x3) (scaleMat6 (complexOps F) s (isoKC F)).c0.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x4) (scaleMat6 (complexOps F) s (isoKC F)).c0.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x5) (scaleMat6 (complexOps F) s (isoKC F)).c0.x5)) = (cNormSq F s))) ∧
      ((cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c1.x0 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c1.x1 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c1.x2 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c1.x3 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c1.x4 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c1.x5 = (cNormSq F s)) ∧
       (cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x0) (scaleMat6 (complexOps F) s (isoKC F)).c1.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x1) (scaleMat6 (complexOps F) s (isoKC F)).c1.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x2) (scaleMat6 (complexOps F) s (isoKC F)).c1.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x3) (scaleMat6 (complexOps F) s (isoKC F)).c1.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x4) (scaleMat6 (complexOps F) s (isoKC F)).c1.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x5) (scaleMat6 (complexOps F) s (isoKC F)).c1.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x0) (scaleMat6 (complexOps F) s (isoKC F)).c1.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x1) (scaleMat6 (complexOps F) s (isoKC F)).c1.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x2) (scaleMat6 (complexOps F) s (isoKC F)).c1.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x3) (scaleMat6 (complexOps F) s (isoKC F)).c1.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x4) (scaleMat6 (complexOps F) s (isoKC F)).c1.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x5) (scaleMat6 (complexOps F) s (isoKC F)).c1.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x0) (scaleMat6 (complexOps F) s (isoKC F)).c1.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x1) (scaleMat6 (complexOps F) s (isoKC F)).c1.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x2) (scaleMat6 (complexOps F) s (isoKC F)).c1.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x3) (scaleMat6 (complexOps F) s (isoKC F)).c1.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x4) (scaleMat6 (complexOps F) s (isoKC F)).c1.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x5) (scaleMat6 (complexOps F) s (isoKC F)).c1.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x0) (scaleMat6 (complexOps F) s (isoKC F)).c1.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x1) (scaleMat6 (complexOps F) s (isoKC F)).c1.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x2) (scaleMat6 (complexOps F) s (isoKC F)).c1.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x3) (scaleMat6 (complexOps F) s (isoKC F)).c1.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x4) (scaleMat6 (complexOps F) s (isoKC F)).c1.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x5) (scaleMat6 (complexOps F) s (isoKC F)).c1.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x0) (scaleMat6 (complexOps F) s (isoKC F)).c1.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x1) (scaleMat6 (complexOps F) s (isoKC F)).c1.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x2) (scaleMat6 (complexOps F) s (isoKC F)).c1.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x3) (scaleMat6 (complexOps F) s (isoKC F)).c1.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x4) (scaleMat6 (complexOps F) s (isoKC F)).c1.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x5) (scaleMat6 (complexOps F) s (isoKC F)).c1.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x0) (scaleMat6 (complexOps F) s (isoKC F)).c1.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x1) (scaleMat6 (complexOps F) s (isoKC F)).c1.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x2) (scaleMat6 (complexOps F) s (isoKC F)).c1.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x3) (scaleMat6 (complexOps F) s (isoKC F)).c1.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x4) (scaleMat6 (complexOps F) s (isoKC F)).c1.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x5) (scaleMat6 (complexOps F) s (isoKC F)).c1.x5)) = (cNormSq F s))) ∧
      ((cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c2.x0 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c2.x1 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c2.x2 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c2.x3 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c2.x4 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c2.x5 = (cNormSq F s)) ∧
       (cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x0) (scaleMat6 (complexOps F) s (isoKC F)).c2.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x1) (scaleMat6 (complexOps F) s (isoKC F)).c2.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x2) (scaleMat6 (complexOps F) s (isoKC F)).c2.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x3) (scaleMat6 (complexOps F) s (isoKC F)).c2.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x4) (scaleMat6 (complexOps F) s (isoKC F)).c2.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x5) (scaleMat6 (complexOps F) s (isoKC F)).c2.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x0) (scaleMat6 (complexOps F) s (isoKC F)).c2.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x1) (scaleMat6 (complexOps F) s (isoKC F)).c2.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x2) (scaleMat6 (complexOps F) s (isoKC F)).c2.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x3) (scaleMat6 (complexOps F) s (isoKC F)).c2.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x4) (scaleMat6 (complexOps F) s (isoKC F)).c2.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x5) (scaleMat6 (complexOps F) s (isoKC F)).c2.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x0) (scaleMat6 (complexOps F) s (isoKC F)).c2.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x1) (scaleMat6 (complexOps F) s (isoKC F)).c2.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x2) (scaleMat6 (complexOps F) s (isoKC F)).c2.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x3) (scaleMat6 (complexOps F) s (isoKC F)).c2.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x4) (scaleMat6 (complexOps F) s (isoKC F)).c2.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x5) (scaleMat6 (complexOps F) s (isoKC F)).c2.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x0) (scaleMat6 (complexOps F) s (isoKC F)).c2.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x1) (scaleMat6 (complexOps F) s (isoKC F)).c2.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x2) (scaleMat6 (complexOps F) s (isoKC F)).c2.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x3) (scaleMat6 (complexOps F) s (isoKC F)).c2.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x4) (scaleMat6 (complexOps F) s (isoKC F)).c2.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x5) (scaleMat6 (complexOps F) s (isoKC F)).c2.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x0) (scaleMat6 (complexOps F) s (isoKC F)).c2.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x1) (scaleMat6 (complexOps F) s (isoKC F)).c2.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x2) (scaleMat6 (complexOps F) s (isoKC F)).c2.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x3) (scaleMat6 (complexOps F) s (isoKC F)).c2.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x4) (scaleMat6 (complexOps F) s (isoKC F)).c2.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x5) (scaleMat6 (complexOps F) s (isoKC F)).c2.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x0) (scaleMat6 (complexOps F) s (isoKC F)).c2.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x1) (scaleMat6 (complexOps F) s (isoKC F)).c2.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x2) (scaleMat6 (complexOps F) s (isoKC F)).c2.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x3) (scaleMat6 (complexOps F) s (isoKC F)).c2.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x4) (scaleMat6 (complexOps F) s (isoKC F)).c2.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x5) (scaleMat6 (complexOps F) s (isoKC F)).c2.x5)) = (cNormSq F s))) ∧
      ((cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c3.x0 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c3.x1 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c3.x2 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c3.x3 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c3.x4 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c3.x5 = (cNormSq F s)) ∧
       (cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x0) (scaleMat6 (complexOps F) s (isoKC F)).c3.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x1) (scaleMat6 (complexOps F) s (isoKC F)).c3.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x2) (scaleMat6 (complexOps F) s (isoKC F)).c3.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x3) (scaleMat6 (complexOps F) s (isoKC F)).c3.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x4) (scaleMat6 (complexOps F) s (isoKC F)).c3.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x5) (scaleMat6 (complexOps F) s (isoKC F)).c3.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x0) (scaleMat6 (complexOps F) s (isoKC F)).c3.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x1) (scaleMat6 (complexOps F) s (isoKC F)).c3.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x2) (scaleMat6 (complexOps F) s (isoKC F)).c3.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x3) (scaleMat6 (complexOps F) s (isoKC F)).c3.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x4) (scaleMat6 (complexOps F) s (isoKC F)).c3.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x5) (scaleMat6 (complexOps F) s (isoKC F)).c3.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x0) (scaleMat6 (complexOps F) s (isoKC F)).c3.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x1) (scaleMat6 (complexOps F) s (isoKC F)).c3.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x2) (scaleMat6 (complexOps F) s (isoKC F)).c3.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x3) (scaleMat6 (complexOps F) s (isoKC F)).c3.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x4) (scaleMat6 (complexOps F) s (isoKC F)).c3.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x5) (scaleMat6 (complexOps F) s (isoKC F)).c3.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x0) (scaleMat6 (complexOps F) s (isoKC F)).c3.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x1) (scaleMat6 (complexOps F) s (isoKC F)).c3.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x2) (scaleMat6 (complexOps F) s (isoKC F)).c3.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x3) (scaleMat6 (complexOps F) s (isoKC F)).c3.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x4) (scaleMat6 (complexOps F) s (isoKC F)).c3.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x5) (scaleMat6 (complexOps F) s (isoKC F)).c3.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x0) (scaleMat6 (complexOps F) s (isoKC F)).c3.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x1) (scaleMat6 (complexOps F) s (isoKC F)).c3.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x2) (scaleMat6 (complexOps F) s (isoKC F)).c3.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x3) (scaleMat6 (complexOps F) s (isoKC F)).c3.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x4) (scaleMat6 (complexOps F) s (isoKC F)).c3.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x5) (scaleMat6 (complexOps F) s (isoKC F)).c3.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x0) (scaleMat6 (complexOps F) s (isoKC F)).c3.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x1) (scaleMat6 (complexOps F) s (isoKC F)).c3.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x2) (scaleMat6 (complexOps F) s (isoKC F)).c3.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x3) (scaleMat6 (complexOps F) s (isoKC F)).c3.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x4) (scaleMat6 (complexOps F) s (isoKC F)).c3.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x5) (scaleMat6 (complexOps F) s (isoKC F)).c3.x5)) = (cNormSq F s))) ∧
      ((cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c4.x0 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c4.x1 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c4.x2 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c4.x3 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c4.x4 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c4.x5 = (cNormSq F s)) ∧
       (cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x0) (scaleMat6 (complexOps F) s (isoKC F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x1) (scaleMat6 (complexOps F) s (isoKC F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x2) (scaleMat6 (complexOps F) s (isoKC F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x3) (scaleMat6 (complexOps F) s (isoKC F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x4) (scaleMat6 (complexOps F) s (isoKC F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x5) (scaleMat6 (complexOps F) s (isoKC F)).c4.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x0) (scaleMat6 (complexOps F) s (isoKC F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x1) (scaleMat6 (complexOps F) s (isoKC F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x2) (scaleMat6 (complexOps F) s (isoKC F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x3) (scaleMat6 (complexOps F) s (isoKC F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x4) (scaleMat6 (complexOps F) s (isoKC F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x5) (scaleMat6 (complexOps F) s (isoKC F)).c4.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x0) (scaleMat6 (complexOps F) s (isoKC F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x1) (scaleMat6 (complexOps F) s (isoKC F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x2) (scaleMat6 (complexOps F) s (isoKC F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x3) (scaleMat6 (complexOps F) s (isoKC F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x4) (scaleMat6 (complexOps F) s (isoKC F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x5) (scaleMat6 (complexOps F) s (isoKC F)).c4.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x0) (scaleMat6 (complexOps F) s (isoKC F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x1) (scaleMat6 (complexOps F) s (isoKC F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x2) (scaleMat6 (complexOps F) s (isoKC F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x3) (scaleMat6 (complexOps F) s (isoKC F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x4) (scaleMat6 (complexOps F) s (isoKC F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x5) (scaleMat6 (complexOps F) s (isoKC F)).c4.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x0) (scaleMat6 (complexOps F) s (isoKC F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x1) (scaleMat6 (complexOps F) s (isoKC F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x2) (scaleMat6 (complexOps F) s (isoKC F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x3) (scaleMat6 (complexOps F) s (isoKC F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x4) (scaleMat6 (complexOps F) s (isoKC F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x5) (scaleMat6 (complexOps F) s (isoKC F)).c4.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x0) (scaleMat6 (complexOps F) s (isoKC F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x1) (scaleMat6 (complexOps F) s (isoKC F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x2) (scaleMat6 (complexOps F) s (isoKC F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x3) (scaleMat6 (complexOps F) s (isoKC F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x4) (scaleMat6 (complexOps F) s (isoKC F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x5) (scaleMat6 (complexOps F) s (isoKC F)).c4.x5)) = (cNormSq F s))) ∧
      ((cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c5.x0 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c5.x1 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c5.x2 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c5.x3 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c5.x4 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (isoKC F)).c5.x5 = (cNormSq F s)) ∧
       (cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x0) (scaleMat6 (complexOps F) s (isoKC F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x1) (scaleMat6 (complexOps F) s (isoKC F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x2) (scaleMat6 (complexOps F) s (isoKC F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x3) (scaleMat6 (complexOps F) s (isoKC F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x4) (scaleMat6 (complexOps F) s (isoKC F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c0.x5) (scaleMat6 (complexOps F) s (isoKC F)).c5.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x0) (scaleMat6 (complexOps F) s (isoKC F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x1) (scaleMat6 (complexOps F) s (isoKC F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x2) (scaleMat6 (complexOps F) s (isoKC F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x3) (scaleMat6 (complexOps F) s (isoKC F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x4) (scaleMat6 (complexOps F) s (isoKC F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c1.x5) (scaleMat6 (complexOps F) s (isoKC F)).c5.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x0) (scaleMat6 (complexOps F) s (isoKC F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x1) (scaleMat6 (complexOps F) s (isoKC F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x2) (scaleMat6 (complexOps F) s (isoKC F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x3) (scaleMat6 (complexOps F) s (isoKC F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x4) (scaleMat6 (complexOps F) s (isoKC F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c2.x5) (scaleMat6 (complexOps F) s (isoKC F)).c5.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x0) (scaleMat6 (complexOps F) s (isoKC F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x1) (scaleMat6 (complexOps F) s (isoKC F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x2) (scaleMat6 (complexOps F) s (isoKC F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x3) (scaleMat6 (complexOps F) s (isoKC F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x4) (scaleMat6 (complexOps F) s (isoKC F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c3.x5) (scaleMat6 (complexOps F) s (isoKC F)).c5.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x0) (scaleMat6 (complexOps F) s (isoKC F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x1) (scaleMat6 (complexOps F) s (isoKC F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x2) (scaleMat6 (complexOps F) s (isoKC F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x3) (scaleMat6 (complexOps F) s (isoKC F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x4) (scaleMat6 (complexOps F) s (isoKC F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c4.x5) (scaleMat6 (complexOps F) s (isoKC F)).c5.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x0) (scaleMat6 (complexOps F) s (isoKC F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x1) (scaleMat6 (complexOps F) s (isoKC F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x2) (scaleMat6 (complexOps F) s (isoKC F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x3) (scaleMat6 (complexOps F) s (isoKC F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x4) (scaleMat6 (complexOps F) s (isoKC F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (symH1C F)).c5.x5) (scaleMat6 (complexOps F) s (isoKC F)).c5.x5)) = (cNormSq F s)))) := by
  have h3 := m2_unitary_symH1_admits_three_mub F hs
  have hKu := h3.2.2.2.2.2.2.2.1
  exact ⟨⟨(rawInner6_eq F _ _).trans hKu.1, (rawInner6_eq F _ _).trans hKu.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.1⟩,
         ⟨(rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
         ⟨(rawUnbiased6_iff_pair F (scaleMat6 (complexOps F) s (symH1C F)) _ (cNormSq F s) (cNormSq F s)).mpr h3.2.2.2.2.2.2.2.2.1,
          (rawUnbiased6_iff_pair F (scaleMat6 (complexOps F) s (symH1C F)) _ (cNormSq F s) (cNormSq F s)).mpr h3.2.2.2.2.2.2.2.2.2.1,
          (rawUnbiased6_iff_pair F (scaleMat6 (complexOps F) s (symH1C F)) _ (cNormSq F s) (cNormSq F s)).mpr h3.2.2.2.2.2.2.2.2.2.2.1,
          (rawUnbiased6_iff_pair F (scaleMat6 (complexOps F) s (symH1C F)) _ (cNormSq F s) (cNormSq F s)).mpr h3.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawUnbiased6_iff_pair F (scaleMat6 (complexOps F) s (symH1C F)) _ (cNormSq F s) (cNormSq F s)).mpr h3.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawUnbiased6_iff_pair F (scaleMat6 (complexOps F) s (symH1C F)) _ (cNormSq F s) (cNormSq F s)).mpr h3.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

/-- **Zero-Opacity Unpacked Orthonormal Unitary M2 Sharpness Witness (`{I_6, s · DFT_6, s · dftIsoK}`, `6 |s|^2 = 1`)**: Constructively certifies all 93 unpacked coordinate & inner-product equations of an orthonormal 3-MUB triplet. -/
theorem m2_unitary_dft6_three_mub_raw {R : Type} (F : OrderedF6Field R)
    {s : ComplexOver R} (hs : F.mul (rNat F 6) (cNormSq F s) = F.one) :
    ((cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x5) = ⟨F.one, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x5) = ⟨F.one, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x5) = ⟨F.one, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x5) = ⟨F.one, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x5) = ⟨F.one, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x5) = ⟨F.one, F.zero⟩)) ∧
    ((cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x5) = ⟨F.zero, F.zero⟩) ∧
      (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x5) = ⟨F.zero, F.zero⟩)) ∧
    (((cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x0 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x1 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x2 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x3 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x4 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x5 = (cNormSq F s)) ∧
       (cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c0.x5)) = (cNormSq F s))) ∧
      ((cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x0 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x1 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x2 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x3 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x4 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x5 = (cNormSq F s)) ∧
       (cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c1.x5)) = (cNormSq F s))) ∧
      ((cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x0 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x1 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x2 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x3 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x4 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x5 = (cNormSq F s)) ∧
       (cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c2.x5)) = (cNormSq F s))) ∧
      ((cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x0 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x1 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x2 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x3 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x4 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x5 = (cNormSq F s)) ∧
       (cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c3.x5)) = (cNormSq F s))) ∧
      ((cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x0 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x1 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x2 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x3 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x4 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x5 = (cNormSq F s)) ∧
       (cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c4.x5)) = (cNormSq F s))) ∧
      ((cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x0 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x1 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x2 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x3 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x4 = (cNormSq F s) ∧ cNormSq F (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x5 = (cNormSq F s)) ∧
       (cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c0.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c1.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c2.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c3.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c4.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x5)) = (cNormSq F s) ∧
        cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x0) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x0) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x1) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x1)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x2) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x2)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x3) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x3)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x4) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x4)) (cMul F (cConj F (scaleMat6 (complexOps F) s (dft6C F)).c5.x5) (scaleMat6 (complexOps F) s (dftIsoKC F)).c5.x5)) = (cNormSq F s)))) := by
  have h3 := m2_unitary_dft6_admits_three_mub F hs
  have hKu := h3.2.2.2.2.2.2.2.1
  exact ⟨⟨(rawInner6_eq F _ _).trans hKu.1, (rawInner6_eq F _ _).trans hKu.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.1⟩,
         ⟨(rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawInner6_eq F _ _).trans hKu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
         ⟨(rawUnbiased6_iff_pair F (scaleMat6 (complexOps F) s (dft6C F)) _ (cNormSq F s) (cNormSq F s)).mpr h3.2.2.2.2.2.2.2.2.1,
          (rawUnbiased6_iff_pair F (scaleMat6 (complexOps F) s (dft6C F)) _ (cNormSq F s) (cNormSq F s)).mpr h3.2.2.2.2.2.2.2.2.2.1,
          (rawUnbiased6_iff_pair F (scaleMat6 (complexOps F) s (dft6C F)) _ (cNormSq F s) (cNormSq F s)).mpr h3.2.2.2.2.2.2.2.2.2.2.1,
          (rawUnbiased6_iff_pair F (scaleMat6 (complexOps F) s (dft6C F)) _ (cNormSq F s) (cNormSq F s)).mpr h3.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawUnbiased6_iff_pair F (scaleMat6 (complexOps F) s (dft6C F)) _ (cNormSq F s) (cNormSq F s)).mpr h3.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (rawUnbiased6_iff_pair F (scaleMat6 (complexOps F) s (dft6C F)) _ (cNormSq F s) (cNormSq F s)).mpr h3.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

/-- **Zero-Opacity Unpacked 19th-State Impossibility (`(F_2 ⊗ F_3) / √6`)**: Direct coordinate & inner-product statement (`0` custom predicate wrappers) proving that for `6 |s|^2 = 1`, no orthonormal 3-MUB triplet `{I_6, s · symH 1, K}` admits a 19th mutually unbiased state `w`. -/
theorem no_nineteenth_state_unitary_symH1_raw {R : Type} (F : OrderedF6Field R)
    {s : ComplexOver R} (hs : F.mul (rNat F 6) (cNormSq F s) = F.one)
    (K : Mat6 (ComplexOver R)) (w : Vec6 (ComplexOver R)) :
    ¬ ((∀ i : Fin6, cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K i).x0) (matCol6 K i).x0) (cMul F (cConj F (matCol6 K i).x1) (matCol6 K i).x1)) (cMul F (cConj F (matCol6 K i).x2) (matCol6 K i).x2)) (cMul F (cConj F (matCol6 K i).x3) (matCol6 K i).x3)) (cMul F (cConj F (matCol6 K i).x4) (matCol6 K i).x4)) (cMul F (cConj F (matCol6 K i).x5) (matCol6 K i).x5) = ⟨F.one, F.zero⟩) ∧
       (∀ i j : Fin6, i ≠ j → cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K i).x0) (matCol6 K j).x0) (cMul F (cConj F (matCol6 K i).x1) (matCol6 K j).x1)) (cMul F (cConj F (matCol6 K i).x2) (matCol6 K j).x2)) (cMul F (cConj F (matCol6 K i).x3) (matCol6 K j).x3)) (cMul F (cConj F (matCol6 K i).x4) (matCol6 K j).x4)) (cMul F (cConj F (matCol6 K i).x5) (matCol6 K j).x5) = ⟨F.zero, F.zero⟩) ∧
       (∀ r j : Fin6, cNormSq F (vecAt6 (matCol6 K j) r) = (cNormSq F s)) ∧
       (∀ i j : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (symH1C F)) i).x0) (matCol6 K j).x0) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (symH1C F)) i).x1) (matCol6 K j).x1)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (symH1C F)) i).x2) (matCol6 K j).x2)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (symH1C F)) i).x3) (matCol6 K j).x3)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (symH1C F)) i).x4) (matCol6 K j).x4)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (symH1C F)) i).x5) (matCol6 K j).x5)) = (cNormSq F s)) ∧
       (∀ r : Fin6, cNormSq F (vecAt6 w r) = (cNormSq F s)) ∧
       (∀ i : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (symH1C F)) i).x0) w.x0) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (symH1C F)) i).x1) w.x1)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (symH1C F)) i).x2) w.x2)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (symH1C F)) i).x3) w.x3)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (symH1C F)) i).x4) w.x4)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (symH1C F)) i).x5) w.x5)) = (cNormSq F s)) ∧
       (∀ j : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K j).x0) w.x0) (cMul F (cConj F (matCol6 K j).x1) w.x1)) (cMul F (cConj F (matCol6 K j).x2) w.x2)) (cMul F (cConj F (matCol6 K j).x3) w.x3)) (cMul F (cConj F (matCol6 K j).x4) w.x4)) (cMul F (cConj F (matCol6 K j).x5) w.x5)) = (cNormSq F s))) := by
  intro h
  have hs_ne : s ≠ cZero F := fun h0 =>
    rPos_ne_zero F F.pos_one (by rw [← hs, h0, cNormSq_zero, rMul_zero])
  have hOrb := inScaledF6Orbit_scaleMat6 F (cNormSq_pos F hs_ne) (symH1_in_f6_orbit F)
  have hhad : F.mul (rNat F 6) (F.mul (cNormSq F s) (cNormSq F s)) = cNormSq F s := by
    rw [← F.mul_assoc, hs, F.one_mul]
  exact no_nineteenth_to_orth_triple_scaled_f6_orbit F hOrb
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.1 r .f0) (fun i => h.2.2.2.1 i .f0))
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.1 r .f1) (fun i => h.2.2.2.1 i .f1))
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.1 r .f2) (fun i => h.2.2.2.1 i .f2))
    (mkUnbiasedFromRawFn_scaled F hhad h.2.2.2.2.1 h.2.2.2.2.2.1)
    (rawOrth_to_pair F (h.2.1 .f0 .f1 Fin6.noConfusion))
    (rawOrth_to_pair F (h.2.1 .f0 .f2 Fin6.noConfusion))
    (rawOrth_to_pair F (h.2.1 .f1 .f2 Fin6.noConfusion))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2 .f0))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2 .f1))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2 .f2))

/-- **Zero-Opacity Unpacked 19th-State Impossibility (`DFT_6 / √6`)**: Direct coordinate & inner-product statement (`0` custom predicate wrappers) proving that for `6 |s|^2 = 1`, no orthonormal 3-MUB triplet `{I_6, s · DFT_6, K}` admits a 19th mutually unbiased state `w`. -/
theorem no_nineteenth_state_unitary_dft6_raw {R : Type} (F : OrderedF6Field R)
    {s : ComplexOver R} (hs : F.mul (rNat F 6) (cNormSq F s) = F.one)
    (K : Mat6 (ComplexOver R)) (w : Vec6 (ComplexOver R)) :
    ¬ ((∀ i : Fin6, cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K i).x0) (matCol6 K i).x0) (cMul F (cConj F (matCol6 K i).x1) (matCol6 K i).x1)) (cMul F (cConj F (matCol6 K i).x2) (matCol6 K i).x2)) (cMul F (cConj F (matCol6 K i).x3) (matCol6 K i).x3)) (cMul F (cConj F (matCol6 K i).x4) (matCol6 K i).x4)) (cMul F (cConj F (matCol6 K i).x5) (matCol6 K i).x5) = ⟨F.one, F.zero⟩) ∧
       (∀ i j : Fin6, i ≠ j → cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K i).x0) (matCol6 K j).x0) (cMul F (cConj F (matCol6 K i).x1) (matCol6 K j).x1)) (cMul F (cConj F (matCol6 K i).x2) (matCol6 K j).x2)) (cMul F (cConj F (matCol6 K i).x3) (matCol6 K j).x3)) (cMul F (cConj F (matCol6 K i).x4) (matCol6 K j).x4)) (cMul F (cConj F (matCol6 K i).x5) (matCol6 K j).x5) = ⟨F.zero, F.zero⟩) ∧
       (∀ r j : Fin6, cNormSq F (vecAt6 (matCol6 K j) r) = (cNormSq F s)) ∧
       (∀ i j : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (dft6C F)) i).x0) (matCol6 K j).x0) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (dft6C F)) i).x1) (matCol6 K j).x1)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (dft6C F)) i).x2) (matCol6 K j).x2)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (dft6C F)) i).x3) (matCol6 K j).x3)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (dft6C F)) i).x4) (matCol6 K j).x4)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (dft6C F)) i).x5) (matCol6 K j).x5)) = (cNormSq F s)) ∧
       (∀ r : Fin6, cNormSq F (vecAt6 w r) = (cNormSq F s)) ∧
       (∀ i : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (dft6C F)) i).x0) w.x0) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (dft6C F)) i).x1) w.x1)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (dft6C F)) i).x2) w.x2)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (dft6C F)) i).x3) w.x3)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (dft6C F)) i).x4) w.x4)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (dft6C F)) i).x5) w.x5)) = (cNormSq F s)) ∧
       (∀ j : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K j).x0) w.x0) (cMul F (cConj F (matCol6 K j).x1) w.x1)) (cMul F (cConj F (matCol6 K j).x2) w.x2)) (cMul F (cConj F (matCol6 K j).x3) w.x3)) (cMul F (cConj F (matCol6 K j).x4) w.x4)) (cMul F (cConj F (matCol6 K j).x5) w.x5)) = (cNormSq F s))) := by
  intro h
  have hs_ne : s ≠ cZero F := fun h0 =>
    rPos_ne_zero F F.pos_one (by rw [← hs, h0, cNormSq_zero, rMul_zero])
  have hOrb := inScaledF6Orbit_scaleMat6 F (cNormSq_pos F hs_ne) (dft6_in_f6_orbit F)
  have hhad : F.mul (rNat F 6) (F.mul (cNormSq F s) (cNormSq F s)) = cNormSq F s := by
    rw [← F.mul_assoc, hs, F.one_mul]
  exact no_nineteenth_to_orth_triple_scaled_f6_orbit F hOrb
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.1 r .f0) (fun i => h.2.2.2.1 i .f0))
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.1 r .f1) (fun i => h.2.2.2.1 i .f1))
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.1 r .f2) (fun i => h.2.2.2.1 i .f2))
    (mkUnbiasedFromRawFn_scaled F hhad h.2.2.2.2.1 h.2.2.2.2.2.1)
    (rawOrth_to_pair F (h.2.1 .f0 .f1 Fin6.noConfusion))
    (rawOrth_to_pair F (h.2.1 .f0 .f2 Fin6.noConfusion))
    (rawOrth_to_pair F (h.2.1 .f1 .f2 Fin6.noConfusion))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2 .f0))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2 .f1))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2 .f2))

/-- **Zero-Opacity Unpacked 19th-State Impossibility (`symH 1 = F_2 ⊗ F_3`, Hadamard scale `dH = 1`)**: Direct coordinate & inner-product statement (`0` custom predicate wrappers). -/
theorem no_nineteenth_state_hadamard_symH1_raw {R : Type} (F : OrderedF6Field R)
    (K : Mat6 (ComplexOver R)) (w : Vec6 (ComplexOver R)) :
    ¬ ((∀ i : Fin6, cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K i).x0) (matCol6 K i).x0) (cMul F (cConj F (matCol6 K i).x1) (matCol6 K i).x1)) (cMul F (cConj F (matCol6 K i).x2) (matCol6 K i).x2)) (cMul F (cConj F (matCol6 K i).x3) (matCol6 K i).x3)) (cMul F (cConj F (matCol6 K i).x4) (matCol6 K i).x4)) (cMul F (cConj F (matCol6 K i).x5) (matCol6 K i).x5) = ⟨(rNat F 6), F.zero⟩) ∧
       (∀ i j : Fin6, i ≠ j → cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K i).x0) (matCol6 K j).x0) (cMul F (cConj F (matCol6 K i).x1) (matCol6 K j).x1)) (cMul F (cConj F (matCol6 K i).x2) (matCol6 K j).x2)) (cMul F (cConj F (matCol6 K i).x3) (matCol6 K j).x3)) (cMul F (cConj F (matCol6 K i).x4) (matCol6 K j).x4)) (cMul F (cConj F (matCol6 K i).x5) (matCol6 K j).x5) = ⟨F.zero, F.zero⟩) ∧
       (∀ r j : Fin6, cNormSq F (vecAt6 (matCol6 K j) r) = F.one) ∧
       (∀ i j : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 (symH1C F) i).x0) (matCol6 K j).x0) (cMul F (cConj F (matCol6 (symH1C F) i).x1) (matCol6 K j).x1)) (cMul F (cConj F (matCol6 (symH1C F) i).x2) (matCol6 K j).x2)) (cMul F (cConj F (matCol6 (symH1C F) i).x3) (matCol6 K j).x3)) (cMul F (cConj F (matCol6 (symH1C F) i).x4) (matCol6 K j).x4)) (cMul F (cConj F (matCol6 (symH1C F) i).x5) (matCol6 K j).x5)) = (rNat F 6)) ∧
       (∀ r : Fin6, cNormSq F (vecAt6 w r) = F.one) ∧
       (∀ i : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 (symH1C F) i).x0) w.x0) (cMul F (cConj F (matCol6 (symH1C F) i).x1) w.x1)) (cMul F (cConj F (matCol6 (symH1C F) i).x2) w.x2)) (cMul F (cConj F (matCol6 (symH1C F) i).x3) w.x3)) (cMul F (cConj F (matCol6 (symH1C F) i).x4) w.x4)) (cMul F (cConj F (matCol6 (symH1C F) i).x5) w.x5)) = (rNat F 6)) ∧
       (∀ j : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K j).x0) w.x0) (cMul F (cConj F (matCol6 K j).x1) w.x1)) (cMul F (cConj F (matCol6 K j).x2) w.x2)) (cMul F (cConj F (matCol6 K j).x3) w.x3)) (cMul F (cConj F (matCol6 K j).x4) w.x4)) (cMul F (cConj F (matCol6 K j).x5) w.x5)) = (rNat F 6))) := by
  intro h
  have hOrb := inScaledF6Orbit_of_inF6Orbit F (symH1_in_f6_orbit F)
  have hhad : F.mul (rNat F 6) (F.mul F.one F.one) = rNat F 6 := by
    rw [F.one_mul, rMul_one]
  exact no_nineteenth_to_orth_triple_scaled_f6_orbit F hOrb
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.1 r .f0) (fun i => h.2.2.2.1 i .f0))
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.1 r .f1) (fun i => h.2.2.2.1 i .f1))
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.1 r .f2) (fun i => h.2.2.2.1 i .f2))
    (mkUnbiasedFromRawFn_scaled F hhad h.2.2.2.2.1 h.2.2.2.2.2.1)
    (rawOrth_to_pair F (h.2.1 .f0 .f1 Fin6.noConfusion))
    (rawOrth_to_pair F (h.2.1 .f0 .f2 Fin6.noConfusion))
    (rawOrth_to_pair F (h.2.1 .f1 .f2 Fin6.noConfusion))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2 .f0))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2 .f1))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2 .f2))

/-- **Zero-Opacity Unpacked 19th-State Impossibility (`DFT-6`, Hadamard scale `dH = 1`)**: Direct coordinate & inner-product statement (`0` custom predicate wrappers). -/
theorem no_nineteenth_state_hadamard_dft6_raw {R : Type} (F : OrderedF6Field R)
    (K : Mat6 (ComplexOver R)) (w : Vec6 (ComplexOver R)) :
    ¬ ((∀ i : Fin6, cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K i).x0) (matCol6 K i).x0) (cMul F (cConj F (matCol6 K i).x1) (matCol6 K i).x1)) (cMul F (cConj F (matCol6 K i).x2) (matCol6 K i).x2)) (cMul F (cConj F (matCol6 K i).x3) (matCol6 K i).x3)) (cMul F (cConj F (matCol6 K i).x4) (matCol6 K i).x4)) (cMul F (cConj F (matCol6 K i).x5) (matCol6 K i).x5) = ⟨(rNat F 6), F.zero⟩) ∧
       (∀ i j : Fin6, i ≠ j → cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K i).x0) (matCol6 K j).x0) (cMul F (cConj F (matCol6 K i).x1) (matCol6 K j).x1)) (cMul F (cConj F (matCol6 K i).x2) (matCol6 K j).x2)) (cMul F (cConj F (matCol6 K i).x3) (matCol6 K j).x3)) (cMul F (cConj F (matCol6 K i).x4) (matCol6 K j).x4)) (cMul F (cConj F (matCol6 K i).x5) (matCol6 K j).x5) = ⟨F.zero, F.zero⟩) ∧
       (∀ r j : Fin6, cNormSq F (vecAt6 (matCol6 K j) r) = F.one) ∧
       (∀ i j : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 (dft6C F) i).x0) (matCol6 K j).x0) (cMul F (cConj F (matCol6 (dft6C F) i).x1) (matCol6 K j).x1)) (cMul F (cConj F (matCol6 (dft6C F) i).x2) (matCol6 K j).x2)) (cMul F (cConj F (matCol6 (dft6C F) i).x3) (matCol6 K j).x3)) (cMul F (cConj F (matCol6 (dft6C F) i).x4) (matCol6 K j).x4)) (cMul F (cConj F (matCol6 (dft6C F) i).x5) (matCol6 K j).x5)) = (rNat F 6)) ∧
       (∀ r : Fin6, cNormSq F (vecAt6 w r) = F.one) ∧
       (∀ i : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 (dft6C F) i).x0) w.x0) (cMul F (cConj F (matCol6 (dft6C F) i).x1) w.x1)) (cMul F (cConj F (matCol6 (dft6C F) i).x2) w.x2)) (cMul F (cConj F (matCol6 (dft6C F) i).x3) w.x3)) (cMul F (cConj F (matCol6 (dft6C F) i).x4) w.x4)) (cMul F (cConj F (matCol6 (dft6C F) i).x5) w.x5)) = (rNat F 6)) ∧
       (∀ j : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K j).x0) w.x0) (cMul F (cConj F (matCol6 K j).x1) w.x1)) (cMul F (cConj F (matCol6 K j).x2) w.x2)) (cMul F (cConj F (matCol6 K j).x3) w.x3)) (cMul F (cConj F (matCol6 K j).x4) w.x4)) (cMul F (cConj F (matCol6 K j).x5) w.x5)) = (rNat F 6))) := by
  intro h
  have hOrb := inScaledF6Orbit_of_inF6Orbit F (dft6_in_f6_orbit F)
  have hhad : F.mul (rNat F 6) (F.mul F.one F.one) = rNat F 6 := by
    rw [F.one_mul, rMul_one]
  exact no_nineteenth_to_orth_triple_scaled_f6_orbit F hOrb
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.1 r .f0) (fun i => h.2.2.2.1 i .f0))
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.1 r .f1) (fun i => h.2.2.2.1 i .f1))
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.1 r .f2) (fun i => h.2.2.2.1 i .f2))
    (mkUnbiasedFromRawFn_scaled F hhad h.2.2.2.2.1 h.2.2.2.2.2.1)
    (rawOrth_to_pair F (h.2.1 .f0 .f1 Fin6.noConfusion))
    (rawOrth_to_pair F (h.2.1 .f0 .f2 Fin6.noConfusion))
    (rawOrth_to_pair F (h.2.1 .f1 .f2 Fin6.noConfusion))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2 .f0))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2 .f1))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2 .f2))

/-- **Zero-Opacity Unpacked Full Scaled `Γ`-Monomial Orbit 19th-State Impossibility**: Covers every matrix `H` monomial-`Γ`-equivalent to `symH 1 = F_2 ⊗ F_3` (or `DFT_6`) at ANY positive scale `dH > 0`. -/
theorem no_nineteenth_state_scaled_f6_orbit_raw {R : Type} (F : OrderedF6Field R)
    {dH : R} {H : Mat6 (ComplexOver R)} (hdH : F.Pos dH)
    (g : GammaOp) (p1f p1i p2f p2i : Fin6 → Fin6) (d1 d2 : Vec6 (ComplexOver R))
    (hH_orb : (∀ i : Fin6, p1i (p1f i) = i) ∧ (∀ i : Fin6, p1f (p1i i) = i) ∧
      (∀ i : Fin6, p2i (p2f i) = i) ∧ (∀ i : Fin6, p2f (p2i i) = i) ∧
      (∀ r : Fin6, cNormSq F (vecAt6 d1 r) = dH) ∧
      (∀ c : Fin6, cNormSq F (vecAt6 d2 c) = F.one) ∧
      ∀ r c : Fin6, matAt6 H r c =
        cMul F (vecAt6 d1 r) (cMul F (gammaEntry F g (symH1C F) (p1f r) (p2f c)) (vecAt6 d2 c)))
    (K : Mat6 (ComplexOver R)) (w : Vec6 (ComplexOver R)) :
    ¬ ((∀ i : Fin6, cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K i).x0) (matCol6 K i).x0) (cMul F (cConj F (matCol6 K i).x1) (matCol6 K i).x1)) (cMul F (cConj F (matCol6 K i).x2) (matCol6 K i).x2)) (cMul F (cConj F (matCol6 K i).x3) (matCol6 K i).x3)) (cMul F (cConj F (matCol6 K i).x4) (matCol6 K i).x4)) (cMul F (cConj F (matCol6 K i).x5) (matCol6 K i).x5) = ⟨(F.mul (rNat F 6) dH), F.zero⟩) ∧
       (∀ i j : Fin6, i ≠ j → cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K i).x0) (matCol6 K j).x0) (cMul F (cConj F (matCol6 K i).x1) (matCol6 K j).x1)) (cMul F (cConj F (matCol6 K i).x2) (matCol6 K j).x2)) (cMul F (cConj F (matCol6 K i).x3) (matCol6 K j).x3)) (cMul F (cConj F (matCol6 K i).x4) (matCol6 K j).x4)) (cMul F (cConj F (matCol6 K i).x5) (matCol6 K j).x5) = ⟨F.zero, F.zero⟩) ∧
       (∀ r j : Fin6, cNormSq F (vecAt6 (matCol6 K j) r) = dH) ∧
       (∀ i j : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 (H) i).x0) (matCol6 K j).x0) (cMul F (cConj F (matCol6 (H) i).x1) (matCol6 K j).x1)) (cMul F (cConj F (matCol6 (H) i).x2) (matCol6 K j).x2)) (cMul F (cConj F (matCol6 (H) i).x3) (matCol6 K j).x3)) (cMul F (cConj F (matCol6 (H) i).x4) (matCol6 K j).x4)) (cMul F (cConj F (matCol6 (H) i).x5) (matCol6 K j).x5)) = (F.mul (rNat F 6) (F.mul dH dH))) ∧
       (∀ r : Fin6, cNormSq F (vecAt6 w r) = dH) ∧
       (∀ i : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 (H) i).x0) w.x0) (cMul F (cConj F (matCol6 (H) i).x1) w.x1)) (cMul F (cConj F (matCol6 (H) i).x2) w.x2)) (cMul F (cConj F (matCol6 (H) i).x3) w.x3)) (cMul F (cConj F (matCol6 (H) i).x4) w.x4)) (cMul F (cConj F (matCol6 (H) i).x5) w.x5)) = (F.mul (rNat F 6) (F.mul dH dH))) ∧
       (∀ j : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K j).x0) w.x0) (cMul F (cConj F (matCol6 K j).x1) w.x1)) (cMul F (cConj F (matCol6 K j).x2) w.x2)) (cMul F (cConj F (matCol6 K j).x3) w.x3)) (cMul F (cConj F (matCol6 K j).x4) w.x4)) (cMul F (cConj F (matCol6 K j).x5) w.x5)) = (F.mul (rNat F 6) (F.mul dH dH)))) := by
  intro h
  have hOrb : InScaledF6Orbit F dH H :=
    ⟨hdH, g, p1f, p1i, p2f, p2i, d1, d2, ⟨hH_orb.1, hH_orb.2.1⟩, ⟨hH_orb.2.2.1, hH_orb.2.2.2.1⟩,
     ⟨rawNormSq_to_elem F (hH_orb.2.2.2.2.1 .f0), rawNormSq_to_elem F (hH_orb.2.2.2.2.1 .f1),
      rawNormSq_to_elem F (hH_orb.2.2.2.2.1 .f2), rawNormSq_to_elem F (hH_orb.2.2.2.2.1 .f3),
      rawNormSq_to_elem F (hH_orb.2.2.2.2.1 .f4), rawNormSq_to_elem F (hH_orb.2.2.2.2.1 .f5)⟩,
     ⟨rawNormSq_to_elem F (hH_orb.2.2.2.2.2.1 .f0), rawNormSq_to_elem F (hH_orb.2.2.2.2.2.1 .f1),
      rawNormSq_to_elem F (hH_orb.2.2.2.2.2.1 .f2), rawNormSq_to_elem F (hH_orb.2.2.2.2.2.1 .f3),
      rawNormSq_to_elem F (hH_orb.2.2.2.2.2.1 .f4), rawNormSq_to_elem F (hH_orb.2.2.2.2.2.1 .f5)⟩,
     hH_orb.2.2.2.2.2.2⟩
  have hhad : F.mul (rNat F 6) (F.mul dH dH) = F.mul (rNat F 6) (F.mul dH dH) := rfl
  exact no_nineteenth_to_orth_triple_scaled_f6_orbit F hOrb
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.1 r .f0) (fun i => h.2.2.2.1 i .f0))
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.1 r .f1) (fun i => h.2.2.2.1 i .f1))
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.1 r .f2) (fun i => h.2.2.2.1 i .f2))
    (mkUnbiasedFromRawFn_scaled F hhad h.2.2.2.2.1 h.2.2.2.2.2.1)
    (rawOrth_to_pair F (h.2.1 .f0 .f1 Fin6.noConfusion))
    (rawOrth_to_pair F (h.2.1 .f0 .f2 Fin6.noConfusion))
    (rawOrth_to_pair F (h.2.1 .f1 .f2 Fin6.noConfusion))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2 .f0))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2 .f1))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2 .f2))

/-- **Zero-Opacity Unpacked Statement for Comparison (`OIerYangJZ/mub6-triples-lean`: member `d = 1` of the family in `NoQuartetThroughFourierFamily`; issue `#6918`; no formal bridge is included)**: `Fin6` coordinate & inner-product statement proving that for `6 |s|^2 = 1`, `{I_6, s · (F_2 ⊗ F_3)}` admits NO 4-MUB extension `{I_6, s · (F_2 ⊗ F_3), K, L}`. -/
theorem no_quartet_unitary_symH1_raw {R : Type} (F : OrderedF6Field R)
    {s : ComplexOver R} (hs : F.mul (rNat F 6) (cNormSq F s) = F.one)
    (K L : Mat6 (ComplexOver R)) :
    ¬ ((∀ i : Fin6, cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K i).x0) (matCol6 K i).x0) (cMul F (cConj F (matCol6 K i).x1) (matCol6 K i).x1)) (cMul F (cConj F (matCol6 K i).x2) (matCol6 K i).x2)) (cMul F (cConj F (matCol6 K i).x3) (matCol6 K i).x3)) (cMul F (cConj F (matCol6 K i).x4) (matCol6 K i).x4)) (cMul F (cConj F (matCol6 K i).x5) (matCol6 K i).x5) = ⟨F.one, F.zero⟩) ∧
       (∀ i j : Fin6, i ≠ j → cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K i).x0) (matCol6 K j).x0) (cMul F (cConj F (matCol6 K i).x1) (matCol6 K j).x1)) (cMul F (cConj F (matCol6 K i).x2) (matCol6 K j).x2)) (cMul F (cConj F (matCol6 K i).x3) (matCol6 K j).x3)) (cMul F (cConj F (matCol6 K i).x4) (matCol6 K j).x4)) (cMul F (cConj F (matCol6 K i).x5) (matCol6 K j).x5) = ⟨F.zero, F.zero⟩) ∧
       (∀ i : Fin6, cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 L i).x0) (matCol6 L i).x0) (cMul F (cConj F (matCol6 L i).x1) (matCol6 L i).x1)) (cMul F (cConj F (matCol6 L i).x2) (matCol6 L i).x2)) (cMul F (cConj F (matCol6 L i).x3) (matCol6 L i).x3)) (cMul F (cConj F (matCol6 L i).x4) (matCol6 L i).x4)) (cMul F (cConj F (matCol6 L i).x5) (matCol6 L i).x5) = ⟨F.one, F.zero⟩) ∧
       (∀ i j : Fin6, i ≠ j → cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 L i).x0) (matCol6 L j).x0) (cMul F (cConj F (matCol6 L i).x1) (matCol6 L j).x1)) (cMul F (cConj F (matCol6 L i).x2) (matCol6 L j).x2)) (cMul F (cConj F (matCol6 L i).x3) (matCol6 L j).x3)) (cMul F (cConj F (matCol6 L i).x4) (matCol6 L j).x4)) (cMul F (cConj F (matCol6 L i).x5) (matCol6 L j).x5) = ⟨F.zero, F.zero⟩) ∧
       (∀ r j : Fin6, cNormSq F (vecAt6 (matCol6 K j) r) = (cNormSq F s)) ∧
       (∀ r j : Fin6, cNormSq F (vecAt6 (matCol6 L j) r) = (cNormSq F s)) ∧
       (∀ i j : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (symH1C F)) i).x0) (matCol6 K j).x0) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (symH1C F)) i).x1) (matCol6 K j).x1)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (symH1C F)) i).x2) (matCol6 K j).x2)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (symH1C F)) i).x3) (matCol6 K j).x3)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (symH1C F)) i).x4) (matCol6 K j).x4)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (symH1C F)) i).x5) (matCol6 K j).x5)) = (cNormSq F s)) ∧
       (∀ i j : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (symH1C F)) i).x0) (matCol6 L j).x0) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (symH1C F)) i).x1) (matCol6 L j).x1)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (symH1C F)) i).x2) (matCol6 L j).x2)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (symH1C F)) i).x3) (matCol6 L j).x3)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (symH1C F)) i).x4) (matCol6 L j).x4)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (symH1C F)) i).x5) (matCol6 L j).x5)) = (cNormSq F s)) ∧
       (∀ i j : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K i).x0) (matCol6 L j).x0) (cMul F (cConj F (matCol6 K i).x1) (matCol6 L j).x1)) (cMul F (cConj F (matCol6 K i).x2) (matCol6 L j).x2)) (cMul F (cConj F (matCol6 K i).x3) (matCol6 L j).x3)) (cMul F (cConj F (matCol6 K i).x4) (matCol6 L j).x4)) (cMul F (cConj F (matCol6 K i).x5) (matCol6 L j).x5)) = (cNormSq F s))) := by
  intro h
  have hs_ne : s ≠ cZero F := fun h0 =>
    rPos_ne_zero F F.pos_one (by rw [← hs, h0, cNormSq_zero, rMul_zero])
  have hOrb := inScaledF6Orbit_scaleMat6 F (cNormSq_pos F hs_ne) (symH1_in_f6_orbit F)
  have hhad : F.mul (rNat F 6) (F.mul (cNormSq F s) (cNormSq F s)) = cNormSq F s := by
    rw [← F.mul_assoc, hs, F.one_mul]
  exact no_nineteenth_to_orth_triple_scaled_f6_orbit F hOrb
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.2.2.1 r .f0) (fun i => h.2.2.2.2.2.2.1 i .f0))
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.2.2.1 r .f1) (fun i => h.2.2.2.2.2.2.1 i .f1))
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.2.2.1 r .f2) (fun i => h.2.2.2.2.2.2.1 i .f2))
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.2.2.2.1 r .f0) (fun i => h.2.2.2.2.2.2.2.1 i .f0))
    (rawOrth_to_pair F (h.2.1 .f0 .f1 Fin6.noConfusion))
    (rawOrth_to_pair F (h.2.1 .f0 .f2 Fin6.noConfusion))
    (rawOrth_to_pair F (h.2.1 .f1 .f2 Fin6.noConfusion))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2.2.2 .f0 .f0))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2.2.2 .f1 .f0))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2.2.2 .f2 .f0))

/-- **Zero-Opacity Upstream Target (Orthonormal 6-Point Fourier Basis `DFT_6 / √6`)**: Unpacked `Fin6` coordinate & inner-product statement proving that for `6 |s|^2 = 1`, `{I_6, s · DFT_6}` admits NO 4-MUB extension `{I_6, s · DFT_6, K, L}`. -/
theorem no_quartet_unitary_dft6_raw {R : Type} (F : OrderedF6Field R)
    {s : ComplexOver R} (hs : F.mul (rNat F 6) (cNormSq F s) = F.one)
    (K L : Mat6 (ComplexOver R)) :
    ¬ ((∀ i : Fin6, cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K i).x0) (matCol6 K i).x0) (cMul F (cConj F (matCol6 K i).x1) (matCol6 K i).x1)) (cMul F (cConj F (matCol6 K i).x2) (matCol6 K i).x2)) (cMul F (cConj F (matCol6 K i).x3) (matCol6 K i).x3)) (cMul F (cConj F (matCol6 K i).x4) (matCol6 K i).x4)) (cMul F (cConj F (matCol6 K i).x5) (matCol6 K i).x5) = ⟨F.one, F.zero⟩) ∧
       (∀ i j : Fin6, i ≠ j → cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K i).x0) (matCol6 K j).x0) (cMul F (cConj F (matCol6 K i).x1) (matCol6 K j).x1)) (cMul F (cConj F (matCol6 K i).x2) (matCol6 K j).x2)) (cMul F (cConj F (matCol6 K i).x3) (matCol6 K j).x3)) (cMul F (cConj F (matCol6 K i).x4) (matCol6 K j).x4)) (cMul F (cConj F (matCol6 K i).x5) (matCol6 K j).x5) = ⟨F.zero, F.zero⟩) ∧
       (∀ i : Fin6, cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 L i).x0) (matCol6 L i).x0) (cMul F (cConj F (matCol6 L i).x1) (matCol6 L i).x1)) (cMul F (cConj F (matCol6 L i).x2) (matCol6 L i).x2)) (cMul F (cConj F (matCol6 L i).x3) (matCol6 L i).x3)) (cMul F (cConj F (matCol6 L i).x4) (matCol6 L i).x4)) (cMul F (cConj F (matCol6 L i).x5) (matCol6 L i).x5) = ⟨F.one, F.zero⟩) ∧
       (∀ i j : Fin6, i ≠ j → cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 L i).x0) (matCol6 L j).x0) (cMul F (cConj F (matCol6 L i).x1) (matCol6 L j).x1)) (cMul F (cConj F (matCol6 L i).x2) (matCol6 L j).x2)) (cMul F (cConj F (matCol6 L i).x3) (matCol6 L j).x3)) (cMul F (cConj F (matCol6 L i).x4) (matCol6 L j).x4)) (cMul F (cConj F (matCol6 L i).x5) (matCol6 L j).x5) = ⟨F.zero, F.zero⟩) ∧
       (∀ r j : Fin6, cNormSq F (vecAt6 (matCol6 K j) r) = (cNormSq F s)) ∧
       (∀ r j : Fin6, cNormSq F (vecAt6 (matCol6 L j) r) = (cNormSq F s)) ∧
       (∀ i j : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (dft6C F)) i).x0) (matCol6 K j).x0) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (dft6C F)) i).x1) (matCol6 K j).x1)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (dft6C F)) i).x2) (matCol6 K j).x2)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (dft6C F)) i).x3) (matCol6 K j).x3)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (dft6C F)) i).x4) (matCol6 K j).x4)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (dft6C F)) i).x5) (matCol6 K j).x5)) = (cNormSq F s)) ∧
       (∀ i j : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (dft6C F)) i).x0) (matCol6 L j).x0) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (dft6C F)) i).x1) (matCol6 L j).x1)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (dft6C F)) i).x2) (matCol6 L j).x2)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (dft6C F)) i).x3) (matCol6 L j).x3)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (dft6C F)) i).x4) (matCol6 L j).x4)) (cMul F (cConj F (matCol6 (scaleMat6 (complexOps F) s (dft6C F)) i).x5) (matCol6 L j).x5)) = (cNormSq F s)) ∧
       (∀ i j : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K i).x0) (matCol6 L j).x0) (cMul F (cConj F (matCol6 K i).x1) (matCol6 L j).x1)) (cMul F (cConj F (matCol6 K i).x2) (matCol6 L j).x2)) (cMul F (cConj F (matCol6 K i).x3) (matCol6 L j).x3)) (cMul F (cConj F (matCol6 K i).x4) (matCol6 L j).x4)) (cMul F (cConj F (matCol6 K i).x5) (matCol6 L j).x5)) = (cNormSq F s))) := by
  intro h
  have hs_ne : s ≠ cZero F := fun h0 =>
    rPos_ne_zero F F.pos_one (by rw [← hs, h0, cNormSq_zero, rMul_zero])
  have hOrb := inScaledF6Orbit_scaleMat6 F (cNormSq_pos F hs_ne) (dft6_in_f6_orbit F)
  have hhad : F.mul (rNat F 6) (F.mul (cNormSq F s) (cNormSq F s)) = cNormSq F s := by
    rw [← F.mul_assoc, hs, F.one_mul]
  exact no_nineteenth_to_orth_triple_scaled_f6_orbit F hOrb
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.2.2.1 r .f0) (fun i => h.2.2.2.2.2.2.1 i .f0))
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.2.2.1 r .f1) (fun i => h.2.2.2.2.2.2.1 i .f1))
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.2.2.1 r .f2) (fun i => h.2.2.2.2.2.2.1 i .f2))
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.2.2.2.1 r .f0) (fun i => h.2.2.2.2.2.2.2.1 i .f0))
    (rawOrth_to_pair F (h.2.1 .f0 .f1 Fin6.noConfusion))
    (rawOrth_to_pair F (h.2.1 .f0 .f2 Fin6.noConfusion))
    (rawOrth_to_pair F (h.2.1 .f1 .f2 Fin6.noConfusion))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2.2.2 .f0 .f0))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2.2.2 .f1 .f0))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2.2.2 .f2 .f0))

/-- **Zero-Opacity Unpacked Grassl (2004) Quartet Impossibility (`symH 1 = F_2 ⊗ F_3`, Hadamard scale `dH = 1`)**. -/
theorem no_quartet_hadamard_symH1_raw {R : Type} (F : OrderedF6Field R)
    (K L : Mat6 (ComplexOver R)) :
    ¬ ((∀ i : Fin6, cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K i).x0) (matCol6 K i).x0) (cMul F (cConj F (matCol6 K i).x1) (matCol6 K i).x1)) (cMul F (cConj F (matCol6 K i).x2) (matCol6 K i).x2)) (cMul F (cConj F (matCol6 K i).x3) (matCol6 K i).x3)) (cMul F (cConj F (matCol6 K i).x4) (matCol6 K i).x4)) (cMul F (cConj F (matCol6 K i).x5) (matCol6 K i).x5) = ⟨(rNat F 6), F.zero⟩) ∧
       (∀ i j : Fin6, i ≠ j → cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K i).x0) (matCol6 K j).x0) (cMul F (cConj F (matCol6 K i).x1) (matCol6 K j).x1)) (cMul F (cConj F (matCol6 K i).x2) (matCol6 K j).x2)) (cMul F (cConj F (matCol6 K i).x3) (matCol6 K j).x3)) (cMul F (cConj F (matCol6 K i).x4) (matCol6 K j).x4)) (cMul F (cConj F (matCol6 K i).x5) (matCol6 K j).x5) = ⟨F.zero, F.zero⟩) ∧
       (∀ i : Fin6, cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 L i).x0) (matCol6 L i).x0) (cMul F (cConj F (matCol6 L i).x1) (matCol6 L i).x1)) (cMul F (cConj F (matCol6 L i).x2) (matCol6 L i).x2)) (cMul F (cConj F (matCol6 L i).x3) (matCol6 L i).x3)) (cMul F (cConj F (matCol6 L i).x4) (matCol6 L i).x4)) (cMul F (cConj F (matCol6 L i).x5) (matCol6 L i).x5) = ⟨(rNat F 6), F.zero⟩) ∧
       (∀ i j : Fin6, i ≠ j → cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 L i).x0) (matCol6 L j).x0) (cMul F (cConj F (matCol6 L i).x1) (matCol6 L j).x1)) (cMul F (cConj F (matCol6 L i).x2) (matCol6 L j).x2)) (cMul F (cConj F (matCol6 L i).x3) (matCol6 L j).x3)) (cMul F (cConj F (matCol6 L i).x4) (matCol6 L j).x4)) (cMul F (cConj F (matCol6 L i).x5) (matCol6 L j).x5) = ⟨F.zero, F.zero⟩) ∧
       (∀ r j : Fin6, cNormSq F (vecAt6 (matCol6 K j) r) = F.one) ∧
       (∀ r j : Fin6, cNormSq F (vecAt6 (matCol6 L j) r) = F.one) ∧
       (∀ i j : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 (symH1C F) i).x0) (matCol6 K j).x0) (cMul F (cConj F (matCol6 (symH1C F) i).x1) (matCol6 K j).x1)) (cMul F (cConj F (matCol6 (symH1C F) i).x2) (matCol6 K j).x2)) (cMul F (cConj F (matCol6 (symH1C F) i).x3) (matCol6 K j).x3)) (cMul F (cConj F (matCol6 (symH1C F) i).x4) (matCol6 K j).x4)) (cMul F (cConj F (matCol6 (symH1C F) i).x5) (matCol6 K j).x5)) = (rNat F 6)) ∧
       (∀ i j : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 (symH1C F) i).x0) (matCol6 L j).x0) (cMul F (cConj F (matCol6 (symH1C F) i).x1) (matCol6 L j).x1)) (cMul F (cConj F (matCol6 (symH1C F) i).x2) (matCol6 L j).x2)) (cMul F (cConj F (matCol6 (symH1C F) i).x3) (matCol6 L j).x3)) (cMul F (cConj F (matCol6 (symH1C F) i).x4) (matCol6 L j).x4)) (cMul F (cConj F (matCol6 (symH1C F) i).x5) (matCol6 L j).x5)) = (rNat F 6)) ∧
       (∀ i j : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K i).x0) (matCol6 L j).x0) (cMul F (cConj F (matCol6 K i).x1) (matCol6 L j).x1)) (cMul F (cConj F (matCol6 K i).x2) (matCol6 L j).x2)) (cMul F (cConj F (matCol6 K i).x3) (matCol6 L j).x3)) (cMul F (cConj F (matCol6 K i).x4) (matCol6 L j).x4)) (cMul F (cConj F (matCol6 K i).x5) (matCol6 L j).x5)) = (rNat F 6))) := by
  intro h
  have hOrb := inScaledF6Orbit_of_inF6Orbit F (symH1_in_f6_orbit F)
  have hhad : F.mul (rNat F 6) (F.mul F.one F.one) = rNat F 6 := by
    rw [F.one_mul, rMul_one]
  exact no_nineteenth_to_orth_triple_scaled_f6_orbit F hOrb
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.2.2.1 r .f0) (fun i => h.2.2.2.2.2.2.1 i .f0))
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.2.2.1 r .f1) (fun i => h.2.2.2.2.2.2.1 i .f1))
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.2.2.1 r .f2) (fun i => h.2.2.2.2.2.2.1 i .f2))
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.2.2.2.1 r .f0) (fun i => h.2.2.2.2.2.2.2.1 i .f0))
    (rawOrth_to_pair F (h.2.1 .f0 .f1 Fin6.noConfusion))
    (rawOrth_to_pair F (h.2.1 .f0 .f2 Fin6.noConfusion))
    (rawOrth_to_pair F (h.2.1 .f1 .f2 Fin6.noConfusion))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2.2.2 .f0 .f0))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2.2.2 .f1 .f0))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2.2.2 .f2 .f0))

/-- **Zero-Opacity Unpacked Grassl (2004) Quartet Impossibility (`DFT-6`, Hadamard scale `dH = 1`)**. -/
theorem no_quartet_hadamard_dft6_raw {R : Type} (F : OrderedF6Field R)
    (K L : Mat6 (ComplexOver R)) :
    ¬ ((∀ i : Fin6, cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K i).x0) (matCol6 K i).x0) (cMul F (cConj F (matCol6 K i).x1) (matCol6 K i).x1)) (cMul F (cConj F (matCol6 K i).x2) (matCol6 K i).x2)) (cMul F (cConj F (matCol6 K i).x3) (matCol6 K i).x3)) (cMul F (cConj F (matCol6 K i).x4) (matCol6 K i).x4)) (cMul F (cConj F (matCol6 K i).x5) (matCol6 K i).x5) = ⟨(rNat F 6), F.zero⟩) ∧
       (∀ i j : Fin6, i ≠ j → cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K i).x0) (matCol6 K j).x0) (cMul F (cConj F (matCol6 K i).x1) (matCol6 K j).x1)) (cMul F (cConj F (matCol6 K i).x2) (matCol6 K j).x2)) (cMul F (cConj F (matCol6 K i).x3) (matCol6 K j).x3)) (cMul F (cConj F (matCol6 K i).x4) (matCol6 K j).x4)) (cMul F (cConj F (matCol6 K i).x5) (matCol6 K j).x5) = ⟨F.zero, F.zero⟩) ∧
       (∀ i : Fin6, cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 L i).x0) (matCol6 L i).x0) (cMul F (cConj F (matCol6 L i).x1) (matCol6 L i).x1)) (cMul F (cConj F (matCol6 L i).x2) (matCol6 L i).x2)) (cMul F (cConj F (matCol6 L i).x3) (matCol6 L i).x3)) (cMul F (cConj F (matCol6 L i).x4) (matCol6 L i).x4)) (cMul F (cConj F (matCol6 L i).x5) (matCol6 L i).x5) = ⟨(rNat F 6), F.zero⟩) ∧
       (∀ i j : Fin6, i ≠ j → cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 L i).x0) (matCol6 L j).x0) (cMul F (cConj F (matCol6 L i).x1) (matCol6 L j).x1)) (cMul F (cConj F (matCol6 L i).x2) (matCol6 L j).x2)) (cMul F (cConj F (matCol6 L i).x3) (matCol6 L j).x3)) (cMul F (cConj F (matCol6 L i).x4) (matCol6 L j).x4)) (cMul F (cConj F (matCol6 L i).x5) (matCol6 L j).x5) = ⟨F.zero, F.zero⟩) ∧
       (∀ r j : Fin6, cNormSq F (vecAt6 (matCol6 K j) r) = F.one) ∧
       (∀ r j : Fin6, cNormSq F (vecAt6 (matCol6 L j) r) = F.one) ∧
       (∀ i j : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 (dft6C F) i).x0) (matCol6 K j).x0) (cMul F (cConj F (matCol6 (dft6C F) i).x1) (matCol6 K j).x1)) (cMul F (cConj F (matCol6 (dft6C F) i).x2) (matCol6 K j).x2)) (cMul F (cConj F (matCol6 (dft6C F) i).x3) (matCol6 K j).x3)) (cMul F (cConj F (matCol6 (dft6C F) i).x4) (matCol6 K j).x4)) (cMul F (cConj F (matCol6 (dft6C F) i).x5) (matCol6 K j).x5)) = (rNat F 6)) ∧
       (∀ i j : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 (dft6C F) i).x0) (matCol6 L j).x0) (cMul F (cConj F (matCol6 (dft6C F) i).x1) (matCol6 L j).x1)) (cMul F (cConj F (matCol6 (dft6C F) i).x2) (matCol6 L j).x2)) (cMul F (cConj F (matCol6 (dft6C F) i).x3) (matCol6 L j).x3)) (cMul F (cConj F (matCol6 (dft6C F) i).x4) (matCol6 L j).x4)) (cMul F (cConj F (matCol6 (dft6C F) i).x5) (matCol6 L j).x5)) = (rNat F 6)) ∧
       (∀ i j : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K i).x0) (matCol6 L j).x0) (cMul F (cConj F (matCol6 K i).x1) (matCol6 L j).x1)) (cMul F (cConj F (matCol6 K i).x2) (matCol6 L j).x2)) (cMul F (cConj F (matCol6 K i).x3) (matCol6 L j).x3)) (cMul F (cConj F (matCol6 K i).x4) (matCol6 L j).x4)) (cMul F (cConj F (matCol6 K i).x5) (matCol6 L j).x5)) = (rNat F 6))) := by
  intro h
  have hOrb := inScaledF6Orbit_of_inF6Orbit F (dft6_in_f6_orbit F)
  have hhad : F.mul (rNat F 6) (F.mul F.one F.one) = rNat F 6 := by
    rw [F.one_mul, rMul_one]
  exact no_nineteenth_to_orth_triple_scaled_f6_orbit F hOrb
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.2.2.1 r .f0) (fun i => h.2.2.2.2.2.2.1 i .f0))
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.2.2.1 r .f1) (fun i => h.2.2.2.2.2.2.1 i .f1))
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.2.2.1 r .f2) (fun i => h.2.2.2.2.2.2.1 i .f2))
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.2.2.2.1 r .f0) (fun i => h.2.2.2.2.2.2.2.1 i .f0))
    (rawOrth_to_pair F (h.2.1 .f0 .f1 Fin6.noConfusion))
    (rawOrth_to_pair F (h.2.1 .f0 .f2 Fin6.noConfusion))
    (rawOrth_to_pair F (h.2.1 .f1 .f2 Fin6.noConfusion))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2.2.2 .f0 .f0))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2.2.2 .f1 .f0))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2.2.2 .f2 .f0))

/-- **Zero-Opacity Unpacked Full Scaled `Γ`-Monomial Orbit Quartet Impossibility**: Covers every matrix `H` monomial-`Γ`-equivalent to `symH 1 = F_2 ⊗ F_3` (or `DFT_6`) at ANY positive scale `dH > 0`. -/
theorem no_quartet_scaled_f6_orbit_raw {R : Type} (F : OrderedF6Field R)
    {dH : R} {H : Mat6 (ComplexOver R)} (hdH : F.Pos dH)
    (g : GammaOp) (p1f p1i p2f p2i : Fin6 → Fin6) (d1 d2 : Vec6 (ComplexOver R))
    (hH_orb : (∀ i : Fin6, p1i (p1f i) = i) ∧ (∀ i : Fin6, p1f (p1i i) = i) ∧
      (∀ i : Fin6, p2i (p2f i) = i) ∧ (∀ i : Fin6, p2f (p2i i) = i) ∧
      (∀ r : Fin6, cNormSq F (vecAt6 d1 r) = dH) ∧
      (∀ c : Fin6, cNormSq F (vecAt6 d2 c) = F.one) ∧
      ∀ r c : Fin6, matAt6 H r c =
        cMul F (vecAt6 d1 r) (cMul F (gammaEntry F g (symH1C F) (p1f r) (p2f c)) (vecAt6 d2 c)))
    (K L : Mat6 (ComplexOver R)) :
    ¬ ((∀ i : Fin6, cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K i).x0) (matCol6 K i).x0) (cMul F (cConj F (matCol6 K i).x1) (matCol6 K i).x1)) (cMul F (cConj F (matCol6 K i).x2) (matCol6 K i).x2)) (cMul F (cConj F (matCol6 K i).x3) (matCol6 K i).x3)) (cMul F (cConj F (matCol6 K i).x4) (matCol6 K i).x4)) (cMul F (cConj F (matCol6 K i).x5) (matCol6 K i).x5) = ⟨(F.mul (rNat F 6) dH), F.zero⟩) ∧
       (∀ i j : Fin6, i ≠ j → cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K i).x0) (matCol6 K j).x0) (cMul F (cConj F (matCol6 K i).x1) (matCol6 K j).x1)) (cMul F (cConj F (matCol6 K i).x2) (matCol6 K j).x2)) (cMul F (cConj F (matCol6 K i).x3) (matCol6 K j).x3)) (cMul F (cConj F (matCol6 K i).x4) (matCol6 K j).x4)) (cMul F (cConj F (matCol6 K i).x5) (matCol6 K j).x5) = ⟨F.zero, F.zero⟩) ∧
       (∀ i : Fin6, cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 L i).x0) (matCol6 L i).x0) (cMul F (cConj F (matCol6 L i).x1) (matCol6 L i).x1)) (cMul F (cConj F (matCol6 L i).x2) (matCol6 L i).x2)) (cMul F (cConj F (matCol6 L i).x3) (matCol6 L i).x3)) (cMul F (cConj F (matCol6 L i).x4) (matCol6 L i).x4)) (cMul F (cConj F (matCol6 L i).x5) (matCol6 L i).x5) = ⟨(F.mul (rNat F 6) dH), F.zero⟩) ∧
       (∀ i j : Fin6, i ≠ j → cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 L i).x0) (matCol6 L j).x0) (cMul F (cConj F (matCol6 L i).x1) (matCol6 L j).x1)) (cMul F (cConj F (matCol6 L i).x2) (matCol6 L j).x2)) (cMul F (cConj F (matCol6 L i).x3) (matCol6 L j).x3)) (cMul F (cConj F (matCol6 L i).x4) (matCol6 L j).x4)) (cMul F (cConj F (matCol6 L i).x5) (matCol6 L j).x5) = ⟨F.zero, F.zero⟩) ∧
       (∀ r j : Fin6, cNormSq F (vecAt6 (matCol6 K j) r) = dH) ∧
       (∀ r j : Fin6, cNormSq F (vecAt6 (matCol6 L j) r) = dH) ∧
       (∀ i j : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 (H) i).x0) (matCol6 K j).x0) (cMul F (cConj F (matCol6 (H) i).x1) (matCol6 K j).x1)) (cMul F (cConj F (matCol6 (H) i).x2) (matCol6 K j).x2)) (cMul F (cConj F (matCol6 (H) i).x3) (matCol6 K j).x3)) (cMul F (cConj F (matCol6 (H) i).x4) (matCol6 K j).x4)) (cMul F (cConj F (matCol6 (H) i).x5) (matCol6 K j).x5)) = (F.mul (rNat F 6) (F.mul dH dH))) ∧
       (∀ i j : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 (H) i).x0) (matCol6 L j).x0) (cMul F (cConj F (matCol6 (H) i).x1) (matCol6 L j).x1)) (cMul F (cConj F (matCol6 (H) i).x2) (matCol6 L j).x2)) (cMul F (cConj F (matCol6 (H) i).x3) (matCol6 L j).x3)) (cMul F (cConj F (matCol6 (H) i).x4) (matCol6 L j).x4)) (cMul F (cConj F (matCol6 (H) i).x5) (matCol6 L j).x5)) = (F.mul (rNat F 6) (F.mul dH dH))) ∧
       (∀ i j : Fin6, cNormSq F (cAdd F (cAdd F (cAdd F (cAdd F (cAdd F (cMul F (cConj F (matCol6 K i).x0) (matCol6 L j).x0) (cMul F (cConj F (matCol6 K i).x1) (matCol6 L j).x1)) (cMul F (cConj F (matCol6 K i).x2) (matCol6 L j).x2)) (cMul F (cConj F (matCol6 K i).x3) (matCol6 L j).x3)) (cMul F (cConj F (matCol6 K i).x4) (matCol6 L j).x4)) (cMul F (cConj F (matCol6 K i).x5) (matCol6 L j).x5)) = (F.mul (rNat F 6) (F.mul dH dH)))) := by
  intro h
  have hOrb : InScaledF6Orbit F dH H :=
    ⟨hdH, g, p1f, p1i, p2f, p2i, d1, d2, ⟨hH_orb.1, hH_orb.2.1⟩, ⟨hH_orb.2.2.1, hH_orb.2.2.2.1⟩,
     ⟨rawNormSq_to_elem F (hH_orb.2.2.2.2.1 .f0), rawNormSq_to_elem F (hH_orb.2.2.2.2.1 .f1),
      rawNormSq_to_elem F (hH_orb.2.2.2.2.1 .f2), rawNormSq_to_elem F (hH_orb.2.2.2.2.1 .f3),
      rawNormSq_to_elem F (hH_orb.2.2.2.2.1 .f4), rawNormSq_to_elem F (hH_orb.2.2.2.2.1 .f5)⟩,
     ⟨rawNormSq_to_elem F (hH_orb.2.2.2.2.2.1 .f0), rawNormSq_to_elem F (hH_orb.2.2.2.2.2.1 .f1),
      rawNormSq_to_elem F (hH_orb.2.2.2.2.2.1 .f2), rawNormSq_to_elem F (hH_orb.2.2.2.2.2.1 .f3),
      rawNormSq_to_elem F (hH_orb.2.2.2.2.2.1 .f4), rawNormSq_to_elem F (hH_orb.2.2.2.2.2.1 .f5)⟩,
     hH_orb.2.2.2.2.2.2⟩
  have hhad : F.mul (rNat F 6) (F.mul dH dH) = F.mul (rNat F 6) (F.mul dH dH) := rfl
  exact no_nineteenth_to_orth_triple_scaled_f6_orbit F hOrb
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.2.2.1 r .f0) (fun i => h.2.2.2.2.2.2.1 i .f0))
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.2.2.1 r .f1) (fun i => h.2.2.2.2.2.2.1 i .f1))
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.2.2.1 r .f2) (fun i => h.2.2.2.2.2.2.1 i .f2))
    (mkUnbiasedFromRawFn_scaled F hhad (fun r => h.2.2.2.2.2.1 r .f0) (fun i => h.2.2.2.2.2.2.2.1 i .f0))
    (rawOrth_to_pair F (h.2.1 .f0 .f1 Fin6.noConfusion))
    (rawOrth_to_pair F (h.2.1 .f0 .f2 Fin6.noConfusion))
    (rawOrth_to_pair F (h.2.1 .f1 .f2 Fin6.noConfusion))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2.2.2 .f0 .f0))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2.2.2 .f1 .f0))
    (rawInnerNormSq_to_scaled F hhad (h.2.2.2.2.2.2.2.2 .f2 .f0))

/-! ## 10. Non-Vacuity of `OrderedF6Field`: the Explicit Totally Ordered Field `Q(sqrt 3)(sqrt(2 sqrt 3))` -/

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

theorem nat_add_sub_of_le : {a b : Nat} → a ≤ b → a + (b - a) = b
  | 0, b, _ => (Nat.zero_add (b - 0)).trans (Nat.sub_zero b)
  | a + 1, 0, h => False.elim (Nat.not_succ_le_zero a h)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ]
    change (a + 1) + (b - a) = b + 1
    rw [Nat.add_comm a 1, Nat.add_assoc 1 a (b - a),
        nat_add_sub_of_le (Nat.le_of_succ_le_succ h), Nat.add_comm 1 b]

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


/-- In `K(sqrt e1)` an element of negative norm is not a square. -/
theorem quad_negnorm_nonsquare {K : Type} (F : OrdField K) (e1 : K)
    (h1 : ∀ a b : K, F.mul a a = F.mul e1 (F.mul b b) → b = F.zero)
    (e2 : K × K) (hneg : F.Pos (F.neg (qdNorm (ofOps F) e1 e2))) (X Y : K × K)
    (h : qdMul (ofOps F) e1 X X = qdMul (ofOps F) e1 e2 (qdMul (ofOps F) e1 Y Y)) :
    Y = (F.zero, F.zero) := by
  have hN : F.mul (qdNorm (ofOps F) e1 X) (qdNorm (ofOps F) e1 X) =
      F.mul (qdNorm (ofOps F) e1 e2)
        (F.mul (qdNorm (ofOps F) e1 Y) (qdNorm (ofOps F) e1 Y)) := by
    rw [← qdNorm_mul, h, qdNorm_mul, qdNorm_mul]
  cases ofEq_zero_or_ne F (qdNorm (ofOps F) e1 Y) with
  | inl h0 => exact qdNorm_eq_zero F e1 h1 h0
  | inr hne =>
    have hpos : F.Pos (F.neg (F.mul (qdNorm (ofOps F) e1 X) (qdNorm (ofOps F) e1 X))) := by
      rw [hN, ← ofNeg_mul]
      exact F.pos_mul hneg (ofPos_sq F hne)
    cases ofEq_zero_or_ne F (qdNorm (ofOps F) e1 X) with
    | inl hx0 =>
      rw [hx0, ofMul_zero, ofNeg_zero] at hpos
      exact False.elim (F.not_pos_zero hpos)
    | inr hxne => exact False.elim (ofNot_pos_neg F (ofPos_sq F hxne) hpos)

/-- A pure multiple `q sqrt e` of the adjoined root has negative norm `-e q^2`. -/
theorem qdNegNorm_pos_of_pure {K : Type} (F : OrdField K) (e q : K) (he : F.Pos e)
    (hq : q ≠ F.zero) : F.Pos (F.neg (qdNorm (ofOps F) e (F.zero, q))) := by
  show F.Pos (F.neg (F.add (F.mul F.zero F.zero) (F.neg (F.mul e (F.mul q q)))))
  rw [ofMul_zero, F.zero_add, ofNeg_neg]
  exact F.pos_mul he (ofPos_sq F hq)

/-- `q sqrt e` is positive when `q` is. -/
theorem qdPos_pure {K : Type} (F : OrdField K) (e q : K) (he : F.Pos e) (hq : F.Pos q) :
    qdPos F e (F.zero, q) :=
  Or.inr ⟨qdNegNorm_pos_of_pure F e q he (ofPos_ne_zero F hq), hq⟩

/-! ### The explicit field `Q(sqrt 3)(sqrt(2 sqrt 3))` and the non-vacuity theorem -/

theorem qcNat_pos (k : Nat) : qcPos (qcNat (k + 1)) :=
  qPos_congr (qEqv_symm (qNorm_eqv ⟨k + 1, 0, 0⟩)) (Nat.succ_pos k)

theorem qc_three_nonsquare (a b : Qc) (h : qcMul a a = qcMul (qcNat 3) (qcMul b b)) : b = qcZero :=
  qc_nonsquare 3 1 (by decide) (by decide) a b h

/-- `Q(sqrt 3)` as pairs `a + b sqrt 3` of canonical rationals, ordered with `sqrt 3 > 0`. -/
def fieldQ3 : OrdField (Qc × Qc) :=
  quadExt qcField (qcNat 3) (qcNat_pos 2) qc_three_nonsquare

/-- `Q(sqrt 3)(mu)` with `mu^2 = 2 sqrt 3` and `mu > 0`, as pairs `p + q mu` over `Q(sqrt 3)`. -/
def fieldQmu : OrdField ((Qc × Qc) × (Qc × Qc)) :=
  quadExt fieldQ3 (qcZero, qcNat 2) (qdPos_pure qcField (qcNat 3) (qcNat 2) (qcNat_pos 2) (qcNat_pos 1))
    (quad_negnorm_nonsquare qcField (qcNat 3) qc_three_nonsquare (qcZero, qcNat 2)
      (qdNegNorm_pos_of_pure qcField (qcNat 3) (qcNat 2) (qcNat_pos 2)
        (ofPos_ne_zero qcField (qcNat_pos 1))))

/-- Any totally ordered field with a positive fourth root of `12` is an `OrderedF6Field`. -/
def f6OfOrd {K : Type} (F : OrdField K) (mu : K) (hmu : F.Pos mu)
    (h4 : F.mul (F.mul mu mu) (F.mul mu mu) = ofNat F 12) : OrderedF6Field K where
  zero := F.zero
  one := F.one
  add := F.add
  neg := F.neg
  mul := F.mul
  inv := F.inv
  mu := mu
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
  pos_mu := hmu
  mu_pow4 := h4
  pos_one := F.pos_one
  not_pos_zero := F.not_pos_zero
  pos_add := fun ha hb => F.pos_add ha hb
  pos_mul := fun ha hb => F.pos_mul ha hb
  pos_sq := fun h => ofPos_sq F h
  eq_zero_or_ne := ofEq_zero_or_ne F

abbrev MuQ : Type := (Qc × Qc) × (Qc × Qc)

/-- The explicit model: `mu = ((0, 0), (1, 0))`, the positive root of `mu^2 = 2 sqrt 3`. -/
def f6FieldQ : OrderedF6Field MuQ :=
  f6OfOrd fieldQmu ((qcZero, qcZero), (qcOne, qcZero))
    (qdPos_pure fieldQ3 (qcZero, qcNat 2)
      (qcOne, qcZero)
      (qdPos_pure qcField (qcNat 3) (qcNat 2) (qcNat_pos 2) (qcNat_pos 1))
      fieldQ3.pos_one)
    rfl

/-- **Non-vacuity.** The hypotheses of `OrderedF6Field` are satisfied by the explicit field
    `Q(sqrt 3)(sqrt(2 sqrt 3)) = Q(12^(1/4))`, constructed above without any axiom. -/
theorem orderedF6Field_nonvacuous : Nonempty (OrderedF6Field MuQ) := ⟨f6FieldQ⟩

/-- The explicit model is a genuinely (totally) ordered field. -/
theorem f6FieldQ_trichotomy (a : MuQ) :
    a = f6FieldQ.zero ∨ f6FieldQ.Pos a ∨ f6FieldQ.Pos (f6FieldQ.neg a) :=
  fieldQmu.trichotomy a

/-- **Fourth-basis impossibility over the explicit field `Q(12^(1/4))`.** With the field
    instantiated by the axiom-free model `f6FieldQ`, no matrices `K`, `L` over `Q(12^(1/4))(i)`
    complete `{I_6, F_2 ⊗ F_3}` to four mutually unbiased bases (Hadamard scale `dH = 1`). -/
theorem no_fourth_mub_symH1_muQ (K L : Mat6 (ComplexOver MuQ)) :
    ¬ IsCertifiedFourMubSystem (complexOps f6FieldQ) (symH1C f6FieldQ) K L
        (cReal f6FieldQ f6FieldQ.one) (cReal f6FieldQ (rNat f6FieldQ 6))
        (cReal f6FieldQ (rNat f6FieldQ 6)) :=
  no_fourth_mub_symH1 f6FieldQ K L

end GrasslF6Mub
