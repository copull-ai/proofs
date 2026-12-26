set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option autoImplicit false

/-!
SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai
Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs
No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application.

# Quartic Randomized-vs-Quantum Query Separation: Discrete Lemma Core (Zero-Axiom Lean 4.36.0 + Unboxed C99 Kernels)

Clean-room, zero-import, zero-axiom Lean 4.36.0 formalization of discrete, algebraic,
combinatorial, and exact finite-Markov-tree lemmas used in the argument of Family 284
(Sections 2, 3.2, 4.1, 4.2, and 6.3), together with one self-contained query-complexity theorem
(Pillar 6):
1. **M1 Polymorphic Complementary Tournament Drift** (`CommSemiringOps`, `m1_polymorphic_tournament_drift`).
2. **Pillar 1 — Outward-Pointer Unique Winner, Topological Circuit Soundness, Integer Walsh–Hadamard Forrelation**:
   `winner_unique`, `nonunique_without_pointers`, `transcript_soundness_iff`, `forrelation_promise_disjoint`,
   `forrelation_wht_witness_separation`.
3. **Pillar 2 — Tournament Drift & Dominant-Candidate Markov Miss Bound (Prop. 3.2)**:
   `tournament_drift_exact`, `tournament_drift_le_half`, `tournament_expected_weight_decay`,
   `tournament_dominant_miss_bound`.
4. **Pillar 3 — Capped Adaptive Direct-Product Supermartingale & Classical Margin (Lemma 4.1, Prop. 4.2)**:
   `bellmanVal_iff_single_bound`, `adaptive_direct_product_bound`, `adaptive_direct_product_power`,
   `classical_distinguishing_lt_third`, `address_suppression_all_q`.
5. **Pillar 4 — Universal `j`-Dimensional Huang Signed-Cube Identity (Lemma 6.3)**: `huang_sq_eq_dim_id`.
6. **Pillar 5 (M5/M6/M7) — Unboxed Zero-Runtime-Call `UInt64` C99 Scalar Kernels**:
   `forrelationBothCheck64_always_false`, `m7_forrelation_wht_check64_sound`,
   `classicalMarginCheck64_always_true`, `driftIdentity4Check64_always_true`,
   `m7_markov_decay_horizon64_sound`.
7. **Pillar 6 — Exact Decision-Tree Cost of Unique Search (Classical Linear Query Lower Bound)**:
   `search_tree_correct_weight_le`, `search_bellmanVal_eq`, `search_two_thirds_iff`,
   `search_randomized_query_lower_bound` (a bounded-error randomized decision tree for `n`-bit
   unique search makes at least `n / 3` queries).

## Honest Scope Boundary
This file is a lemma core, not a formalization of the separation theorem: it defines neither the
separating function nor the complexity measures `R(f)` and `Q(f)`, and it does not state the
quartic separation. Continuous Hilbert-space quantum amplitude amplification (Lemma 3.1),
real-simplex Yao minimax, the imported Bansal–Sinha analytic lower bound on `R(P_{k,m})`
(Lemma 2.1(1)), and real-valued spectral operator-norm inequalities (Lemmas 6.1–6.2) lie outside
this discrete zero-axiom scope. The `UInt64` kernels of Pillar 5 are checkers: their soundness
theorems assume that the word inputs equal the mathematical quantities without overflow.
Pillar 6 is the textbook classical lower bound for search, proved here end to end with the
decision-tree machinery of Pillar 3; the matching quantum upper bound is not formalized.
-/

namespace OpenAiQuarticQuery

/-! ## 1. Zero-Axiom Natural Arithmetic, Ranges, `DInt`, and `QNat` -/

theorem congr2 {α β γ : Type} (f : α → β → γ) {a1 a2 : α} {b1 b2 : β}
    (h1 : a1 = a2) (h2 : b1 = b2) : f a1 b1 = f a2 b2 := h1 ▸ h2 ▸ rfl

def condVal {α : Type} (b : Bool) (t e : α) : α :=
  match b with | true => t | false => e

theorem modSmall {x m : Nat} (h : x < m) : x % m = x := by
  cases x with
  | zero => rfl
  | succ x =>
    change (if m ≤ x + 1 then _ else _) = _
    split
    next k => exact False.elim (Nat.not_le_of_gt h k)
    next => rfl

def natEq (a b : Nat) : Bool :=
  if a < b then false else if b < a then false else true

theorem natEq_refl (a : Nat) : natEq a a = true := by
  unfold natEq; rw [ite_eq_right (Nat.lt_irrefl a), ite_eq_right (Nat.lt_irrefl a)]

theorem natEq_true {a b : Nat} (h : natEq a b = true) : a = b := by
  unfold natEq at h
  cases Nat.lt_or_ge a b with
  | inl hlt => rw [ite_eq_left hlt] at h; exact Bool.noConfusion h
  | inr hge =>
    rw [ite_eq_right (Nat.not_lt_of_ge hge)] at h
    cases Nat.lt_or_ge b a with
    | inl hlt2 => rw [ite_eq_left hlt2] at h; exact Bool.noConfusion h
    | inr hge2 => exact Nat.le_antisymm hge2 hge

theorem natEq_false_of_ne {a b : Nat} (h : a ≠ b) : natEq a b = false := by
  unfold natEq
  cases Nat.lt_or_ge a b with
  | inl hlt => rw [ite_eq_left hlt]
  | inr hge =>
    rw [ite_eq_right (Nat.not_lt_of_ge hge)]
    cases Nat.lt_or_ge b a with
    | inl hlt2 => rw [ite_eq_left hlt2]
    | inr hge2 => exact False.elim (h (Nat.le_antisymm hge2 hge))

theorem natEq_of_eq {a b : Nat} (h : a = b) : natEq a b = true := h ▸ natEq_refl a
theorem natEq_false {a b : Nat} (h : natEq a b = false) : a ≠ b :=
  fun heq => Bool.noConfusion ((natEq_of_eq heq).symm.trans h)

def boolEq (a b : Bool) : Bool :=
  match a with
  | false => match b with | false => true | true => false
  | true  => match b with | false => false | true => true

def natSubRev : Nat → Nat → Nat
  | 0, a => a
  | b + 1, a =>
    match a with
    | 0 => 0
    | a' + 1 => natSubRev b a'

def natSub (a b : Nat) : Nat := natSubRev b a

theorem natSub_add_cancel : (b a : Nat) → b ≤ a → natSub a b + b = a
  | 0, _, _ => rfl
  | b + 1, 0, h => False.elim (Nat.not_lt_of_ge h (Nat.succ_pos b))
  | b + 1, a + 1, h => congrArg Nat.succ (natSub_add_cancel b a (Nat.le_of_succ_le_succ h))

theorem natSub_add_right (a : Nat) : (b : Nat) → natSub (a + b) b = a
  | 0 => rfl
  | b + 1 => natSub_add_right a b

theorem natSub_add_left (a b : Nat) : natSub (a + b) a = b :=
  (Nat.add_comm a b) ▸ natSub_add_right b a

theorem natAddRightCancel : (c a b : Nat) → a + c = b + c → a = b
  | 0, _, _, h => h
  | c + 1, a, b, h => natAddRightCancel c a b (Nat.succ.inj h)

theorem natLeOfAddLeAddRight : (c a b : Nat) → a + c ≤ b + c → a ≤ b
  | 0, _, _, h => h
  | c + 1, a, b, h => natLeOfAddLeAddRight c a b (Nat.le_of_succ_le_succ h)

theorem natLeOfAddLeAddLeft (c a b : Nat) (h : c + a ≤ c + b) : a ≤ b :=
  natLeOfAddLeAddRight c a b (by rw [Nat.add_comm a c, Nat.add_comm b c]; exact h)

theorem natAddMul (a b : Nat) : (c : Nat) → (a + b) * c = a * c + b * c
  | 0 => rfl
  | c + 1 => (congrArg (· + (a + b)) (natAddMul a b c)).trans (Nat.add_add_add_comm (a * c) (b * c) a b)

theorem natMulAssoc (a b : Nat) : (c : Nat) → (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 => (congrArg (· + a * b) (natMulAssoc a b c)).trans (Nat.mul_add a (b * c) b).symm

theorem mulLeftComm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← natMulAssoc, Nat.mul_comm a b, natMulAssoc]
theorem mulRightComm (a b c : Nat) : a * b * c = a * c * b := by
  rw [natMulAssoc, Nat.mul_comm b c, ← natMulAssoc]
theorem mul4Comm (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [natMulAssoc, mulLeftComm b c d, ← natMulAssoc]

def natMax (a b : Nat) : Nat := if a < b then b else a

theorem natMax_le_left (a b : Nat) : a ≤ natMax a b := by
  unfold natMax; cases Nat.lt_or_ge a b with
  | inl hlt => rw [ite_eq_left hlt]; exact Nat.le_of_lt hlt
  | inr hge => rw [ite_eq_right (Nat.not_lt_of_ge hge)]; exact Nat.le_refl a
theorem natMax_le_right (a b : Nat) : b ≤ natMax a b := by
  unfold natMax; cases Nat.lt_or_ge a b with
  | inl hlt => rw [ite_eq_left hlt]; exact Nat.le_refl b
  | inr hge => rw [ite_eq_right (Nat.not_lt_of_ge hge)]; exact hge
theorem natMax_cases (a b : Nat) : natMax a b = a ∨ natMax a b = b := by
  unfold natMax; cases Nat.lt_or_ge a b with
  | inl hlt => rw [ite_eq_left hlt]; exact Or.inr rfl
  | inr hge => rw [ite_eq_right (Nat.not_lt_of_ge hge)]; exact Or.inl rfl

def natPow (a : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => natPow a k * a

theorem natPow_pos {a : Nat} (ha : 0 < a) : (k : Nat) → 0 < natPow a k
  | 0 => Nat.succ_pos 0
  | k + 1 => Nat.mul_pos (natPow_pos ha k) ha
theorem natPow_add (a m : Nat) : (n : Nat) → natPow a (m + n) = natPow a m * natPow a n
  | 0 => (Nat.mul_one (natPow a m)).symm
  | n + 1 => (congrArg (· * a) (natPow_add a m n)).trans (natMulAssoc (natPow a m) (natPow a n) a)

def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n
def prodRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => prodRange n f * f n
def maxRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => natMax (maxRange n f) (f n)

theorem sumRange_congr : (n : Nat) → {f g : Nat → Nat} →
    (∀ i, i < n → f i = g i) → sumRange n f = sumRange n g
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => congr2 Nat.add (sumRange_congr n fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))
theorem sumRange_mul_left (c : Nat) : (n : Nat) → (f : Nat → Nat) →
    c * sumRange n f = sumRange n (fun i => c * f i)
  | 0, _ => rfl
  | n + 1, f => (Nat.mul_add c (sumRange n f) (f n)).trans (congrArg (· + c * f n) (sumRange_mul_left c n f))
theorem term_le_sumRange : (n : Nat) → (f : Nat → Nat) → (k : Nat) → k < n → f k ≤ sumRange n f
  | 0, _, _, hk => False.elim (Nat.not_lt_zero _ hk)
  | n + 1, f, k, hk => by
    cases Nat.lt_or_ge k n with
    | inl hlt => exact Nat.le_trans (term_le_sumRange n f k hlt) (Nat.le_add_right _ _)
    | inr hge => rw [Nat.le_antisymm (Nat.le_of_succ_le_succ hk) hge]; exact Nat.le_add_left _ _
theorem sumRange_const (c : Nat) : (n : Nat) → sumRange n (fun _ => c) = n * c
  | 0 => (Nat.zero_mul c).symm
  | n + 1 => (congrArg (· + c) (sumRange_const c n)).trans (Nat.succ_mul n c).symm

theorem maxRange_le : (n : Nat) → (f : Nat → Nat) → (k : Nat) → k < n → f k ≤ maxRange n f
  | 0, _, _, hk => False.elim (Nat.not_lt_zero _ hk)
  | n + 1, f, k, hk => by
    cases Nat.lt_or_ge k n with
    | inl hlt => exact Nat.le_trans (maxRange_le n f k hlt) (natMax_le_left _ _)
    | inr hge => rw [Nat.le_antisymm (Nat.le_of_succ_le_succ hk) hge]; exact natMax_le_right _ _
theorem maxRange_attained : (n : Nat) → (f : Nat → Nat) →
    maxRange n f = 0 ∨ ∃ k, k < n ∧ maxRange n f = f k
  | 0, _ => Or.inl rfl
  | n + 1, f => by
    cases natMax_cases (maxRange n f) (f n) with
    | inr hfn => exact Or.inr ⟨n, Nat.lt_succ_self n, hfn⟩
    | inl hprev =>
      match maxRange_attained n f with
      | Or.inl hz => exact Or.inl (hprev.trans hz)
      | Or.inr ⟨k, hk, hfk⟩ => exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, hprev.trans hfk⟩

theorem prodRange_congr : (n : Nat) → {f g : Nat → Nat} →
    (∀ i, i < n → f i = g i) → prodRange n f = prodRange n g
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => congr2 Nat.mul (prodRange_congr n fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))
theorem prodRange_le : (n : Nat) → {f g : Nat → Nat} →
    (∀ i, i < n → f i ≤ g i) → prodRange n f ≤ prodRange n g
  | 0, _, _, _ => Nat.le_refl 1
  | n + 1, _, _, h => Nat.mul_le_mul (prodRange_le n fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))
theorem prodRange_const (c : Nat) : (n : Nat) → prodRange n (fun _ => c) = natPow c n
  | 0 => rfl
  | n + 1 => congrArg (· * c) (prodRange_const c n)

theorem prodRange_update_add : (n : Nat) → (h : Nat) → h < n →
    (f : Nat → Nat) → (v0 v1 : Nat) →
    prodRange n (fun j => condVal (natEq j h) v0 (f j)) +
    prodRange n (fun j => condVal (natEq j h) v1 (f j)) =
    prodRange n (fun j => condVal (natEq j h) (v0 + v1) (f j))
  | 0, _, hh, _, _, _ => False.elim (Nat.not_lt_zero _ hh)
  | n + 1, h, hh, f, v0, v1 => by
    dsimp only [prodRange]
    cases Nat.lt_or_ge h n with
    | inl hlt =>
      rw [natEq_false_of_ne (Nat.ne_of_gt hlt)]
      dsimp only [condVal]
      rw [← natAddMul _ _ (f n)]
      exact congrArg (· * f n) (prodRange_update_add n h hlt f v0 v1)
    | inr hge =>
      have heq : h = n := Nat.le_antisymm (Nat.le_of_succ_le_succ hh) hge
      rw [heq, natEq_refl n]
      have hpref : ∀ v, prodRange n (fun j => condVal (natEq j n) v (f j)) = prodRange n f :=
        fun _ => prodRange_congr n fun j hj => by rw [natEq_false_of_ne (Nat.ne_of_lt hj)]; rfl
      rw [hpref v0, hpref v1, hpref (v0 + v1)]
      exact (Nat.mul_add (prodRange n f) v0 v1).symm

/-! ### Exact Difference-Pair Signed Integers (`DInt`) -/

structure DInt where
  pos : Nat
  neg : Nat

def dZero : DInt := ⟨0, 0⟩
def dOne : DInt := ⟨1, 0⟩
def dOfNat (n : Nat) : DInt := ⟨n, 0⟩
def dAdd (a b : DInt) : DInt := ⟨a.pos + b.pos, a.neg + b.neg⟩
def dNeg (a : DInt) : DInt := ⟨a.neg, a.pos⟩
def dMul (a b : DInt) : DInt :=
  ⟨a.pos * b.pos + a.neg * b.neg, a.pos * b.neg + a.neg * b.pos⟩
def dEq (a b : DInt) : Prop := a.pos + b.neg = b.pos + a.neg
def dGeNat (a : DInt) (m : Nat) : Prop := a.neg + m ≤ a.pos
def dAbsLeNat (a : DInt) (m : Nat) : Prop := a.pos ≤ a.neg + m ∧ a.neg ≤ a.pos + m

theorem dEq_trans {a b c : DInt} (h1 : dEq a b) (h2 : dEq b c) : dEq a c := by
  have hsum : (a.pos + b.neg) + (b.pos + c.neg) = (b.pos + a.neg) + (c.pos + b.neg) :=
    congr2 Nat.add h1 h2
  rw [Nat.add_comm b.pos c.neg, Nat.add_add_add_comm a.pos b.neg c.neg b.pos,
      Nat.add_comm b.pos a.neg, Nat.add_add_add_comm a.neg b.pos c.pos b.neg,
      Nat.add_comm a.neg c.pos, Nat.add_comm b.pos b.neg] at hsum
  exact natAddRightCancel (b.neg + b.pos) (a.pos + c.neg) (c.pos + a.neg) hsum

theorem dAdd_congr {a1 a2 b1 b2 : DInt} (h1 : dEq a1 a2) (h2 : dEq b1 b2) :
    dEq (dAdd a1 b1) (dAdd a2 b2) := by
  change (a1.pos + b1.pos) + (a2.neg + b2.neg) = (a2.pos + b2.pos) + (a1.neg + b1.neg)
  rw [Nat.add_add_add_comm a1.pos b1.pos a2.neg b2.neg, Nat.add_add_add_comm a2.pos b2.pos a1.neg b1.neg]
  exact congr2 Nat.add h1 h2

theorem dAdd_neg_cancel (a : DInt) : dEq (dAdd a (dNeg a)) dZero := by
  change (a.pos + a.neg) + 0 = 0 + (a.neg + a.pos); rw [Nat.add_zero, Nat.zero_add, Nat.add_comm]

theorem dAdd_zero_right (a : DInt) : dEq (dAdd a dZero) a := by
  change (a.pos + 0) + a.neg = a.pos + (a.neg + 0); rw [Nat.add_zero, Nat.add_zero]

def dSumRange : Nat → (Nat → DInt) → DInt
  | 0, _ => dZero
  | n + 1, f => dAdd (dSumRange n f) (f n)

theorem dSumRange_congr : (n : Nat) → {f g : Nat → DInt} →
    (∀ i, i < n → dEq (f i) (g i)) → dEq (dSumRange n f) (dSumRange n g)
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => dAdd_congr (dSumRange_congr n fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

theorem dSumRange_split (a : Nat) : (b : Nat) → (f : Nat → DInt) →
    dEq (dSumRange (a + b) f) (dAdd (dSumRange a f) (dSumRange b (fun j => f (a + j))))
  | 0, f => (dAdd_zero_right (dSumRange a f)).symm
  | b + 1, f =>
    dEq_trans (dAdd_congr (dSumRange_split a b f) rfl)
      (congr2 Nat.add (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _).symm)

theorem dSumRange_zero : (n : Nat) → {f : Nat → DInt} →
    (∀ i, i < n → dEq (f i) dZero) → dEq (dSumRange n f) dZero
  | 0, _, _ => rfl
  | n + 1, _, h => dAdd_congr (dSumRange_zero n fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

theorem dSumRange_single : (n : Nat) → (k : Nat) → k < n → (f : Nat → DInt) →
    (∀ i, i < n → i ≠ k → dEq (f i) dZero) → dEq (dSumRange n f) (f k)
  | 0, _, hk, _, _ => False.elim (Nat.not_lt_zero _ hk)
  | n + 1, k, hk, f, hz => by
    cases Nat.lt_or_ge k n with
    | inl hlt =>
      exact dEq_trans
        (dAdd_congr (dSumRange_single n k hlt f fun i hi => hz i (Nat.lt_succ_of_lt hi))
                    (hz n (Nat.lt_succ_self n) (Nat.ne_of_gt hlt)))
        (dAdd_zero_right (f k))
    | inr hge =>
      rw [Nat.le_antisymm (Nat.le_of_succ_le_succ hk) hge]
      exact dEq_trans
        (dAdd_congr (dSumRange_zero n fun i hi => hz i (Nat.lt_succ_of_lt hi)
          (Nat.le_antisymm (Nat.le_of_succ_le_succ hk) hge ▸ Nat.ne_of_lt hi)) rfl)
        (by change (0 + _) + _ = _ + (0 + _); rw [Nat.zero_add, Nat.zero_add])

/-! ### Exact Positive-Denominator Rationals (`QNat`) -/

structure QNat where
  num : Nat
  den : Nat

def qZero : QNat := ⟨0, 1⟩
def qOne : QNat := ⟨1, 1⟩
def qOfNat (n : Nat) : QNat := ⟨n, 1⟩
def qPos (x : QNat) : Prop := 0 < x.den
def qLe (x y : QNat) : Prop := x.num * y.den ≤ y.num * x.den
def qAdd (x y : QNat) : QNat := ⟨x.num * y.den + y.num * x.den, x.den * y.den⟩
def qMulNat (k : Nat) (x : QNat) : QNat := ⟨k * x.num, x.den⟩
def qDivNat (x : QNat) (d : Nat) : QNat := ⟨x.num, x.den * d⟩

def qSumRange : Nat → (Nat → QNat) → QNat
  | 0, _ => qZero
  | n + 1, f => qAdd (qSumRange n f) (f n)

theorem qLe_trans {x y z : QNat} (hy : qPos y) (h1 : qLe x y) (h2 : qLe y z) : qLe x z := by
  apply Nat.le_of_mul_le_mul_right _ hy
  rw [mulRightComm x.num z.den y.den, mulRightComm z.num x.den y.den]
  exact Nat.le_trans (Nat.mul_le_mul_right z.den h1)
    ((mulRightComm y.num x.den z.den) ▸ Nat.mul_le_mul_right x.den h2)

theorem qPos_qSumRange : (n : Nat) → {f : Nat → QNat} →
    (∀ i, i < n → qPos (f i)) → qPos (qSumRange n f)
  | 0, _, _ => Nat.succ_pos 0
  | n + 1, _, h =>
    Nat.mul_pos (qPos_qSumRange n fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

theorem qAdd_le_qAdd {x1 y1 x2 y2 : QNat} (h1 : qLe x1 y1) (h2 : qLe x2 y2) :
    qLe (qAdd x1 x2) (qAdd y1 y2) := by
  change (x1.num * x2.den + x2.num * x1.den) * (y1.den * y2.den) ≤
         (y1.num * y2.den + y2.num * y1.den) * (x1.den * x2.den)
  rw [natAddMul, natAddMul,
      mul4Comm x1.num x2.den y1.den y2.den,
      Nat.mul_comm y1.den y2.den, mul4Comm x2.num x1.den y2.den y1.den,
      mul4Comm y1.num y2.den x1.den x2.den, Nat.mul_comm y2.den x2.den,
      Nat.mul_comm x1.den x2.den, mul4Comm y2.num y1.den x2.den x1.den,
      Nat.mul_comm y1.den x1.den]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_right _ h2)

theorem qMulNat_le_qMulNat (k : Nat) {x y : QNat} (h : qLe x y) :
    qLe (qMulNat k x) (qMulNat k y) := by
  change (k * x.num) * y.den ≤ (k * y.num) * x.den; rw [natMulAssoc, natMulAssoc]; exact Nat.mul_le_mul_left k h
theorem qMulNat_qSumRange (k : Nat) : (n : Nat) → (f : Nat → QNat) →
    qMulNat k (qSumRange n f) = qSumRange n (fun i => qMulNat k (f i))
  | 0, _ => rfl
  | n + 1, f => by
    dsimp only [qSumRange]; rw [← qMulNat_qSumRange k n f]
    exact congr2 QNat.mk ((Nat.mul_add k _ _).trans (congr2 Nat.add (natMulAssoc k _ _).symm (natMulAssoc k _ _).symm)) rfl
theorem qSumRange_le : (n : Nat) → {f g : Nat → QNat} →
    (∀ i, i < n → qLe (f i) (g i)) → qLe (qSumRange n f) (qSumRange n g)
  | 0, _, _, _ => Nat.le_refl _
  | n + 1, _, _, h => qAdd_le_qAdd (qSumRange_le n fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))
theorem qSumRange_ofNat : (n : Nat) → (f : Nat → Nat) →
    qSumRange n (fun i => qOfNat (f i)) = qOfNat (sumRange n f)
  | 0, _ => rfl
  | n + 1, f => by
    dsimp only [qSumRange, sumRange]; rw [qSumRange_ofNat n f]
    exact congr2 QNat.mk (congr2 Nat.add (Nat.mul_one _) (Nat.mul_one _)) rfl
theorem qMulNat_qMulNat (a b : Nat) (x : QNat) : qMulNat a (qMulNat b x) = qMulNat (a * b) x :=
  congr2 QNat.mk (natMulAssoc a b x.num).symm rfl
theorem qLe_qDivNat_iff {x : QNat} {d : Nat} {y : QNat} : qLe (qDivNat x d) y ↔ qLe x (qMulNat d y) := by
  change x.num * y.den ≤ y.num * (x.den * d) ↔ x.num * y.den ≤ (d * y.num) * x.den
  rw [Nat.mul_comm x.den d, ← natMulAssoc y.num d x.den, Nat.mul_comm y.num d]

/-! ## 2. Pillar M1: Type-Polymorphic Complementary Tournament Quadratic Drift Law -/

structure CommSemiringOps (R : Type) where
  zero : R
  add  : R → R → R
  mul  : R → R → R
  eqv  : R → R → Prop
  eqv_refl  : ∀ x, eqv x x
  eqv_symm  : ∀ {x y}, eqv x y → eqv y x
  eqv_trans : ∀ {x y z}, eqv x y → eqv y z → eqv x z
  add_congr : ∀ {x1 x2 y1 y2}, eqv x1 x2 → eqv y1 y2 → eqv (add x1 y1) (add x2 y2)
  mul_congr : ∀ {x1 x2 y1 y2}, eqv x1 x2 → eqv y1 y2 → eqv (mul x1 y1) (mul x2 y2)
  add_zero  : ∀ x, eqv (add x zero) x
  add_comm  : ∀ x y, eqv (add x y) (add y x)
  add_assoc : ∀ x y z, eqv (add (add x y) z) (add x (add y z))
  mul_zero  : ∀ x, eqv (mul x zero) zero
  mul_comm  : ∀ x y, eqv (mul x y) (mul y x)
  mul_assoc : ∀ x y z, eqv (mul (mul x y) z) (mul x (mul y z))
  mul_add   : ∀ x y z, eqv (mul x (add y z)) (add (mul x y) (mul x z))

def sumRangeR {R : Type} (S : CommSemiringOps R) : Nat → (Nat → R) → R
  | 0, _ => S.zero
  | n + 1, f => S.add (sumRangeR S n f) (f n)

theorem sumRangeR_congr {R : Type} (S : CommSemiringOps R) :
    (n : Nat) → {f g : Nat → R} →
    (∀ i, i < n → S.eqv (f i) (g i)) → S.eqv (sumRangeR S n f) (sumRangeR S n g)
  | 0, _, _, _ => S.eqv_refl S.zero
  | n + 1, _, _, h =>
    S.add_congr (sumRangeR_congr S n fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

theorem sumRangeR_add {R : Type} (S : CommSemiringOps R) :
    (n : Nat) → (f g : Nat → R) →
    S.eqv (sumRangeR S n (fun i => S.add (f i) (g i)))
          (S.add (sumRangeR S n f) (sumRangeR S n g))
  | 0, _, _ => S.eqv_symm (S.add_zero S.zero)
  | n + 1, f, g =>
    let a := sumRangeR S n f; let b := sumRangeR S n g; let c := f n; let d := g n
    S.eqv_trans (S.add_congr (sumRangeR_add S n f g) (S.eqv_refl _))
      (S.eqv_trans (S.add_assoc a b (S.add c d))
        (S.eqv_trans
          (S.add_congr (S.eqv_refl a)
            (S.eqv_trans (S.eqv_symm (S.add_assoc b c d))
              (S.eqv_trans (S.add_congr (S.add_comm b c) (S.eqv_refl d)) (S.add_assoc c b d))))
          (S.eqv_symm (S.add_assoc a c (S.add b d)))))

theorem sumRangeR_mul_left {R : Type} (S : CommSemiringOps R) (c : R) :
    (n : Nat) → (f : Nat → R) →
    S.eqv (S.mul c (sumRangeR S n f)) (sumRangeR S n (fun i => S.mul c (f i)))
  | 0, _ => S.mul_zero c
  | n + 1, f =>
    S.eqv_trans (S.mul_add c (sumRangeR S n f) (f n))
                (S.add_congr (sumRangeR_mul_left S c n f) (S.eqv_refl _))

theorem sumRangeR_swap {R : Type} (S : CommSemiringOps R) :
    (m n : Nat) → (f : Nat → Nat → R) →
    S.eqv (sumRangeR S m (fun i => sumRangeR S n (fun j => f i j)))
          (sumRangeR S n (fun j => sumRangeR S m (fun i => f i j)))
  | 0, n, _ => by
    induction n with
    | zero => exact S.eqv_refl S.zero
    | succ _ ih => exact S.eqv_trans ih (S.eqv_symm (S.add_zero _))
  | m + 1, n, f =>
    S.eqv_trans (S.add_congr (sumRangeR_swap S m n f) (S.eqv_refl _))
                (S.eqv_symm (sumRangeR_add S n _ _))

theorem sumRangeR_zero {R : Type} (S : CommSemiringOps R) :
    (n : Nat) → {f : Nat → R} →
    (∀ i, i < n → S.eqv (f i) S.zero) → S.eqv (sumRangeR S n f) S.zero
  | 0, _, _ => S.eqv_refl S.zero
  | n + 1, _, h =>
    S.eqv_trans (S.add_congr (sumRangeR_zero S n fun i hi => h i (Nat.lt_succ_of_lt hi))
                             (h n (Nat.lt_succ_self n)))
                (S.add_zero S.zero)

theorem sumRangeR_single_diag {R : Type} (S : CommSemiringOps R)
    (m : Nat) (g : Nat → R) (p : Nat) (hp : p < m) :
    S.eqv (sumRangeR S m (fun i => condVal (natEq i p) (g i) S.zero)) (g p) := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero _ hp)
  | succ k ih =>
    dsimp only [sumRangeR]
    cases Nat.lt_or_ge p k with
    | inl hlt =>
      rw [natEq_false_of_ne (Nat.ne_of_gt hlt)]
      exact S.eqv_trans (S.add_zero _) (ih hlt)
    | inr hge =>
      rw [Nat.le_antisymm (Nat.le_of_succ_le_succ hp) hge, natEq_refl k]
      have hz := sumRangeR_zero S k (f := fun i => condVal (natEq i k) (g i) S.zero)
        fun i hi => by rw [natEq_false_of_ne (Nat.ne_of_lt hi)]; exact S.eqv_refl S.zero
      exact S.eqv_trans (S.add_congr hz (S.eqv_refl (g k)))
        (S.eqv_trans (S.add_comm S.zero (g k)) (S.add_zero (g k)))

/-- M1 Universal Law: Over ANY commutative semiring `R`, for ANY `m`, weights `w`, and
    complementary matrix `a`, `2 * ∑_{p,i} w_p w_i a_{ip} + D * ∑_i w_i^2 = D * (∑_i w_i)^2`. -/
theorem m1_polymorphic_tournament_drift {R : Type} (S : CommSemiringOps R)
    (m : Nat) (D : R) (w : Nat → R) (a : Nat → Nat → R)
    (hdiag : ∀ i, i < m → S.eqv (a i i) S.zero)
    (hcomp : ∀ i j, i < m → j < m → i ≠ j → S.eqv (S.add (a i j) (a j i)) D) :
    let Q := sumRangeR S m (fun p => sumRangeR S m (fun i => S.mul (S.mul (w p) (w i)) (a i p)))
    let W := sumRangeR S m w
    let W2 := sumRangeR S m (fun i => S.mul (w i) (w i))
    S.eqv (S.add (S.add Q Q) (S.mul D W2)) (S.mul D (S.mul W W)) := by
  intro Q W W2
  let F (g : Nat → Nat → R) : R := sumRangeR S m fun p => sumRangeR S m fun i => g p i
  have hF_congr : ∀ {g1 g2}, (∀ p i, p < m → i < m → S.eqv (g1 p i) (g2 p i)) → S.eqv (F g1) (F g2) :=
    fun h => sumRangeR_congr S m fun p hp => sumRangeR_congr S m fun i hi => h p i hp hi
  have hF_add : ∀ g1 g2, S.eqv (S.add (F g1) (F g2)) (F fun p i => S.add (g1 p i) (g2 p i)) :=
    fun g1 g2 => S.eqv_trans (S.eqv_symm (sumRangeR_add S m _ _))
      (sumRangeR_congr S m fun _ _ => S.eqv_symm (sumRangeR_add S m _ _))
  have hQswap : S.eqv Q (F fun p i => S.mul (S.mul (w p) (w i)) (a p i)) :=
    S.eqv_trans (sumRangeR_swap S m m _)
      (hF_congr fun p i _ _ => S.mul_congr (S.mul_comm (w i) (w p)) (S.eqv_refl _))
  have h2Q : S.eqv (S.add Q Q) (F fun p i => S.mul (S.mul (w p) (w i)) (S.add (a i p) (a p i))) :=
    S.eqv_trans (S.add_congr (S.eqv_refl Q) hQswap)
      (S.eqv_trans (hF_add _ _) (hF_congr fun p i _ _ => S.eqv_symm (S.mul_add _ _ _)))
  have hDW2 : S.eqv (S.mul D W2)
      (F fun p i => condVal (natEq i p) (S.mul (S.mul (w p) (w i)) D) S.zero) :=
    S.eqv_trans (sumRangeR_mul_left S D m _)
      (sumRangeR_congr S m fun p hp =>
        S.eqv_trans (S.mul_comm D _)
          (S.eqv_symm (sumRangeR_single_diag S m (fun i => S.mul (S.mul (w p) (w i)) D) p hp)))
  have hLHS : S.eqv (S.add (S.add Q Q) (S.mul D W2)) (F fun p i => S.mul (S.mul (w p) (w i)) D) :=
    S.eqv_trans (S.add_congr h2Q hDW2)
      (S.eqv_trans (hF_add _ _)
        (hF_congr fun p i hp hi => by
          cases hEq : natEq i p with
          | true =>
            have hzero : S.eqv (S.mul (S.mul (w p) (w i)) (S.add (a i p) (a p i))) S.zero := by
              rw [natEq_true hEq]
              exact S.eqv_trans (S.mul_congr (S.eqv_refl _)
                (S.eqv_trans (S.add_congr (hdiag p hp) (hdiag p hp)) (S.add_zero S.zero))) (S.mul_zero _)
            exact S.eqv_trans (S.add_congr hzero (S.eqv_refl _))
              (S.eqv_trans (S.add_comm S.zero _) (S.add_zero _))
          | false =>
            exact S.eqv_trans (S.add_zero _) (S.mul_congr (S.eqv_refl _) (hcomp i p hi hp (natEq_false hEq)))))
  have hRHS : S.eqv (S.mul D (S.mul W W)) (F fun p i => S.mul (S.mul (w p) (w i)) D) :=
    have hWW : S.eqv (S.mul W W) (F fun p i => S.mul (w p) (w i)) :=
      S.eqv_trans (sumRangeR_mul_left S W m w)
        (sumRangeR_congr S m fun p _ => S.eqv_trans (S.mul_comm W (w p)) (sumRangeR_mul_left S (w p) m w))
    S.eqv_trans (S.eqv_trans (S.mul_congr (S.eqv_refl D) hWW) (sumRangeR_mul_left S D m _))
      (sumRangeR_congr S m fun p _ =>
        S.eqv_trans (sumRangeR_mul_left S D m _) (sumRangeR_congr S m fun i _ => S.mul_comm D _))
  exact S.eqv_trans hLHS (S.eqv_symm hRHS)

def natSemiring : CommSemiringOps Nat where
  zero := 0; add := Nat.add; mul := Nat.mul; eqv := Eq
  eqv_refl := fun _ => rfl; eqv_symm := Eq.symm; eqv_trans := Eq.trans
  add_congr := fun h1 h2 => congr2 Nat.add h1 h2
  mul_congr := fun h1 h2 => congr2 Nat.mul h1 h2
  add_zero := fun _ => rfl; add_comm := Nat.add_comm; add_assoc := Nat.add_assoc
  mul_zero := fun _ => rfl; mul_comm := Nat.mul_comm; mul_assoc := natMulAssoc; mul_add := Nat.mul_add

theorem sumRangeR_nat_eq : (n : Nat) → (f : Nat → Nat) → sumRangeR natSemiring n f = sumRange n f
  | 0, _ => rfl
  | n + 1, f => congrArg (· + f n) (sumRangeR_nat_eq n f)

/-! ## 3. Pillar 1: Outward-Pointer Unique Winner, Topological Circuit Soundness, and Integer Forrelation -/

def IsPointerWinner (m : Nat) (X : Nat → Nat → Bool) (ptr : Nat → Nat → Nat) (i : Nat) : Prop :=
  i < m ∧
  (∀ pos, pos < m → X i pos = true) ∧
  (∀ j, j < m → j ≠ i → ptr i j < m ∧ X j (ptr i j) = false)

theorem winner_unique (m : Nat) (X : Nat → Nat → Bool) (ptr : Nat → Nat → Nat)
    {i j : Nat} (hi : IsPointerWinner m X ptr i) (hj : IsPointerWinner m X ptr j) : i = j := by
  have hno : ∀ {a b}, IsPointerWinner m X ptr a → IsPointerWinner m X ptr b → a < b → False :=
    fun ha hb hlt =>
      let hp := ha.2.2 _ hb.1 (Nat.ne_of_gt hlt)
      Bool.noConfusion ((hb.2.1 _ hp.1).symm.trans hp.2)
  cases Nat.lt_or_ge i j with
  | inl hlt => exact False.elim (hno hi hj hlt)
  | inr hge =>
    cases Nat.lt_or_ge j i with
    | inl hlt2 => exact False.elim (hno hj hi hlt2)
    | inr hge2 => exact Nat.le_antisymm hge2 hge

theorem nonunique_without_pointers :
    ∃ (X : Nat → Nat → Bool),
      (∀ pos, pos < 2 → X 0 pos = true) ∧
      (∀ pos, pos < 2 → X 1 pos = true) ∧
      (0 : Nat) ≠ 1 :=
  ⟨fun _ _ => true, fun _ _ => rfl, fun _ _ => rfl, fun h => Nat.noConfusion h⟩

inductive WireRef where
  | inp (idx : Nat) : WireRef
  | gate (idx : Nat) : WireRef

structure Gate where
  op : Bool → Bool → Bool
  in1 : WireRef
  in2 : WireRef

def IsTopological (S : Nat) (circ : Nat → Gate) : Prop :=
  ∀ g, g < S →
    (match (circ g).in1 with | WireRef.inp _ => True | WireRef.gate k => k < g) ∧
    (match (circ g).in2 with | WireRef.inp _ => True | WireRef.gate k => k < g)

def readWire (inp : Nat → Bool) (tr : Nat → Bool) : WireRef → Bool
  | WireRef.inp k => inp k
  | WireRef.gate k => tr k

theorem readWire_eq {inp tr1 tr2 : Nat → Bool} {w : WireRef} {g : Nat}
    (hw : match w with | WireRef.inp _ => True | WireRef.gate k => k < g)
    (h : ∀ k, k < g → tr1 k = tr2 k) :
    readWire inp tr1 w = readWire inp tr2 w := by
  cases w with
  | inp _ => rfl
  | gate k => exact h k hw

def evalGateAt (circ : Nat → Gate) (inp : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, g =>
    (circ g).op
      (readWire inp (evalGateAt circ inp fuel) (circ g).in1)
      (readWire inp (evalGateAt circ inp fuel) (circ g).in2)

theorem evalGateAt_stable (S : Nat) (circ : Nat → Gate) (inp : Nat → Bool)
    (htopo : IsTopological S circ) :
    (fuel1 : Nat) → (fuel2 : Nat) → (g : Nat) →
    g < S → g < fuel1 → g < fuel2 →
    evalGateAt circ inp fuel1 g = evalGateAt circ inp fuel2 g
  | 0, _, _, _, h1, _ => False.elim (Nat.not_lt_zero _ h1)
  | f1 + 1, fuel2, g, hgS, h1, h2 =>
    match fuel2, h2 with
    | 0, h2 => False.elim (Nat.not_lt_zero _ h2)
    | f2 + 1, h2 =>
      let step := fun k (hk : k < g) =>
        evalGateAt_stable S circ inp htopo f1 f2 k (Nat.lt_trans hk hgS)
          (Nat.lt_of_lt_of_le hk (Nat.le_of_succ_le_succ h1))
          (Nat.lt_of_lt_of_le hk (Nat.le_of_succ_le_succ h2))
      congr2 (circ g).op (readWire_eq (htopo g hgS).1 step) (readWire_eq (htopo g hgS).2 step)

def trueCircuitEval (S : Nat) (circ : Nat → Gate) (inp : Nat → Bool) (g : Nat) : Bool :=
  evalGateAt circ inp S g

def LocalGateTestsPass (S : Nat) (circ : Nat → Gate) (inp : Nat → Bool) (tr : Nat → Bool) : Prop :=
  ∀ g, g < S → tr g = (circ g).op (readWire inp tr (circ g).in1) (readWire inp tr (circ g).in2)

theorem transcript_soundness_iff (S : Nat) (circ : Nat → Gate) (inp tr : Nat → Bool)
    (htopo : IsTopological S circ) :
    LocalGateTestsPass S circ inp tr ↔ (∀ g, g < S → tr g = trueCircuitEval S circ inp g) := by
  constructor
  · intro hpass
    let rec hind : (bound : Nat) → ∀ g, g < bound → g < S → tr g = trueCircuitEval S circ inp g
      | 0, _, hlt, _ => False.elim (Nat.not_lt_zero _ hlt)
      | b + 1, g, hgb, hgS => by
        unfold trueCircuitEval
        rw [hpass g hgS, evalGateAt_stable S circ inp htopo S (g + 1) g hgS hgS (Nat.lt_succ_self g)]
        have step : ∀ k, k < g → tr k = evalGateAt circ inp g k := fun k hk =>
          (hind b k (Nat.lt_of_lt_of_le hk (Nat.le_of_succ_le_succ hgb)) (Nat.lt_trans hk hgS)).trans
            (evalGateAt_stable S circ inp htopo S g k (Nat.lt_trans hk hgS) (Nat.lt_trans hk hgS) hk)
        exact congr2 (circ g).op (readWire_eq (htopo g hgS).1 step) (readWire_eq (htopo g hgS).2 step)
    exact fun g hgS => hind S g hgS hgS
  · intro heq g hgS
    rw [heq g hgS]
    unfold trueCircuitEval
    rw [evalGateAt_stable S circ inp htopo S (g + 1) g hgS hgS (Nat.lt_succ_self g)]
    have step : ∀ k, k < g → evalGateAt circ inp g k = tr k := fun k hk =>
      (evalGateAt_stable S circ inp htopo g S k (Nat.lt_trans hk hgS) hk (Nat.lt_trans hk hgS)).trans
        (heq k (Nat.lt_trans hk hgS)).symm
    exact congr2 (circ g).op (readWire_eq (htopo g hgS).1 step) (readWire_eq (htopo g hgS).2 step)

def forrelationDen (k q : Nat) : Nat :=
  natPow 4 q * natPow (natPow 2 q) (natSub k 1)

def ForrelationYes (k q : Nat) (N : DInt) : Prop :=
  dGeNat (dMul (dOfNat (natPow 2 (5 * k))) N) (forrelationDen k q)

def ForrelationNo (k q : Nat) (N : DInt) : Prop :=
  dAbsLeNat (dMul (dOfNat (natPow 2 (5 * k + 1))) N) (forrelationDen k q)

theorem forrelation_promise_disjoint (k q : Nat) (N : DInt) :
    ¬ (ForrelationYes k q N ∧ ForrelationNo k q N) := by
  intro ⟨hyes, hno⟩
  let P := natPow 2 (5 * k); let M := forrelationDen k q
  have hyes' : P * N.neg + M ≤ P * N.pos := by
    change (P * N.neg + 0 * N.pos) + M ≤ P * N.pos + 0 * N.neg at hyes
    rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero] at hyes; exact hyes
  have hno1 : (P * 2) * N.pos ≤ (P * 2) * N.neg + M := by
    have h := hno.1
    change (P * 2) * N.pos + 0 * N.neg ≤ ((P * 2) * N.neg + 0 * N.pos) + M at h
    rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero] at h; exact h
  have hdouble := Nat.mul_le_mul_left 2 hyes'
  rw [Nat.mul_add, ← natMulAssoc 2 P N.neg, ← natMulAssoc 2 P N.pos, Nat.mul_comm 2 P, Nat.two_mul] at hdouble
  have hMM : M + M ≤ M := natLeOfAddLeAddLeft ((P * 2) * N.neg) _ _ (Nat.le_trans hdouble hno1)
  exact Nat.not_le_of_gt
    (Nat.mul_pos (natPow_pos (Nat.succ_pos 3) q) (natPow_pos (natPow_pos (Nat.succ_pos 1) q) (natSub k 1)))
    (natLeOfAddLeAddLeft M M 0 hMM)

def dNegOne : DInt := ⟨0, 1⟩

def signDInt (b : Bool) : DInt :=
  match b with | false => dOne | true => dNegOne

/-- Exact integer Walsh–Hadamard butterfly transform on length `2^d` (`m = 4^q` at `d = 2q`). -/
def whtInt : Nat → (Nat → DInt) → (Nat → DInt)
  | 0, v => v
  | d + 1, v =>
    let half := natPow 2 d
    let lo := whtInt d (fun i => v i)
    let hi := whtInt d (fun i => v (half + i))
    fun idx =>
      if idx < half then dAdd (lo idx) (hi idx)
      else dAdd (lo (natSub idx half)) (dNeg (hi (natSub idx half)))

def applySigns (z : Nat → Bool) (v : Nat → DInt) (i : Nat) : DInt :=
  dMul (signDInt (z i)) (v i)

/-- Exact integer `k`-fold Forrelation vector and numerator `N = z_0^T W D_{z_1} W ... 1` (`m = 4^q`). -/
def forrelationVec (q : Nat) : Nat → (Nat → Nat → Bool) → (Nat → DInt)
  | 0, _ => fun _ => dOne
  | 1, z => fun i => signDInt (z 0 i)
  | k + 2, z => applySigns (z (k + 1)) (whtInt (2 * q) (forrelationVec q (k + 1) z))

def forrelationNum (k q : Nat) (z : Nat → Nat → Bool) : DInt :=
  dSumRange (natPow 4 q) (forrelationVec q k z)

def forrBentCorr : Nat → Nat → Bool :=
  fun _ i => natEq i 3

def forrBentOrth : Nat → Nat → Bool
  | 0, i => natEq i 3
  | _, i => match i with | 0 => false | _ => true

/-- Concrete Walsh–Hadamard Forrelation promise disjointness across all truth-table families `z`
    and explicit 2-qubit bent-function witness separation (`forrelationNum = +8` vs `0`). -/
theorem forrelation_wht_witness_separation (k q : Nat) (z : Nat → Nat → Bool) :
    ¬ (ForrelationYes k q (forrelationNum k q z) ∧ ForrelationNo k q (forrelationNum k q z)) ∧
    dEq (forrelationNum 2 1 forrBentCorr) (dOfNat 8) ∧
    ForrelationYes 2 1 (forrelationNum 2 1 forrBentCorr) ∧
    dEq (forrelationNum 2 1 forrBentOrth) dZero ∧
    ForrelationNo 2 1 (forrelationNum 2 1 forrBentOrth) :=
  ⟨forrelation_promise_disjoint k q (forrelationNum k q z),
   rfl,
   Nat.le_add_right 4104 8184,
   rfl,
   ⟨Nat.le_add_right 16384 8, Nat.le_add_right 16384 8⟩⟩

/-! ## 4. Pillar 2: Universal Probabilistic-Comparison Tournament Drift & Markov Miss Bound (Prop. 3.2) -/

def IsComplementaryMatrix (m D : Nat) (a : Nat → Nat → Nat) : Prop :=
  (∀ i, i < m → a i i = 0) ∧
  (∀ i j, i < m → j < m → i ≠ j → a i j + a j i = D)

def stepWeight (a : Nat → Nat → Nat) (p : Nat) (w : Nat → Nat) : Nat → Nat :=
  fun i => w i * a i p

theorem tournament_drift_exact (m D : Nat) (a : Nat → Nat → Nat) (w : Nat → Nat)
    (hcomp : IsComplementaryMatrix m D a) :
    2 * sumRange m (fun p => sumRange m (fun i => w p * w i * a i p)) +
    D * sumRange m (fun i => w i * w i) =
    D * (sumRange m w * sumRange m w) := by
  have hm1 := m1_polymorphic_tournament_drift natSemiring m D w a hcomp.1 hcomp.2
  have hQeq : sumRangeR natSemiring m (fun p => sumRangeR natSemiring m fun i => w p * w i * a i p) =
              sumRange m (fun p => sumRange m fun i => w p * w i * a i p) := by
    rw [sumRangeR_nat_eq]; exact sumRange_congr m fun p _ => sumRangeR_nat_eq m _
  change (sumRangeR natSemiring m (fun p => sumRangeR natSemiring m fun i => w p * w i * a i p) +
          sumRangeR natSemiring m (fun p => sumRangeR natSemiring m fun i => w p * w i * a i p)) +
         D * sumRangeR natSemiring m (fun i => w i * w i) =
         D * (sumRangeR natSemiring m w * sumRangeR natSemiring m w) at hm1
  rw [hQeq, sumRangeR_nat_eq, sumRangeR_nat_eq] at hm1
  rw [Nat.two_mul]; exact hm1

theorem tournament_drift_le_half (m D : Nat) (a : Nat → Nat → Nat) (w : Nat → Nat)
    (hcomp : IsComplementaryMatrix m D a) :
    2 * sumRange m (fun p => w p * sumRange m (stepWeight a p w)) ≤
    D * (sumRange m w * sumRange m w) := by
  have hrewrite : sumRange m (fun p => w p * sumRange m (stepWeight a p w)) =
                  sumRange m (fun p => sumRange m fun i => w p * w i * a i p) :=
    sumRange_congr m fun p _ => by
      rw [sumRange_mul_left (w p) m (stepWeight a p w)]
      exact sumRange_congr m fun i _ => (natMulAssoc (w p) (w i) (a i p)).symm
  rw [hrewrite, ← tournament_drift_exact m D a w hcomp]
  exact Nat.le_add_right _ _

def expFinalWeight (a : Nat → Nat → Nat) (m D : Nat) : Nat → (Nat → Nat) → QNat
  | 0, w => qOfNat (sumRange m w)
  | T + 1, w =>
    match sumRange m w with
    | 0 => qZero
    | W' + 1 =>
      qDivNat (qSumRange m (fun p => qMulNat (w p) (expFinalWeight a m D T (stepWeight a p w))))
              ((W' + 1) * D)

theorem expFinalWeight_pos (a : Nat → Nat → Nat) (m D : Nat) (hD : 0 < D) :
    (T : Nat) → (w : Nat → Nat) → qPos (expFinalWeight a m D T w)
  | 0, _ => Nat.succ_pos 0
  | T + 1, w => by
    dsimp only [expFinalWeight]
    cases sumRange m w with
    | zero => exact Nat.succ_pos 0
    | succ W' =>
      exact Nat.mul_pos
        (qPos_qSumRange m fun p _ => expFinalWeight_pos a m D hD T (stepWeight a p w))
        (Nat.mul_pos (Nat.succ_pos W') hD)

theorem tournament_expected_weight_decay (m D : Nat) (hD : 0 < D) (a : Nat → Nat → Nat)
    (hcomp : IsComplementaryMatrix m D a) :
    (T : Nat) → (w : Nat → Nat) →
    qLe (qMulNat (natPow 2 T) (expFinalWeight a m D T w)) (qOfNat (sumRange m w))
  | 0, w => by
    change (1 * sumRange m w) * 1 ≤ sumRange m w * 1
    rw [Nat.one_mul]; exact Nat.le_refl _
  | T + 1, w => by
    dsimp only [expFinalWeight]
    cases hW : sumRange m w with
    | zero =>
      change (natPow 2 (T + 1) * 0) * 1 ≤ 0 * 1
      rw [Nat.mul_zero]; exact Nat.le_refl 0
    | succ W' =>
      dsimp only
      rw [show natPow 2 (T + 1) = 2 * natPow 2 T from Nat.mul_comm (natPow 2 T) 2]
      have hcomm : qMulNat (2 * natPow 2 T)
          (qDivNat (qSumRange m fun p => qMulNat (w p) (expFinalWeight a m D T (stepWeight a p w))) ((W' + 1) * D)) =
          qDivNat (qMulNat (2 * natPow 2 T)
            (qSumRange m fun p => qMulNat (w p) (expFinalWeight a m D T (stepWeight a p w)))) ((W' + 1) * D) := rfl
      rw [hcomm]
      apply qLe_qDivNat_iff.2
      rw [← qMulNat_qMulNat 2 (natPow 2 T), qMulNat_qSumRange (natPow 2 T) m]
      have hsum_le :
          qLe (qSumRange m fun p => qMulNat (natPow 2 T) (qMulNat (w p) (expFinalWeight a m D T (stepWeight a p w))))
              (qSumRange m fun p => qOfNat (w p * sumRange m (stepWeight a p w))) :=
        qSumRange_le m fun p _ => by
          rw [qMulNat_qMulNat, Nat.mul_comm (natPow 2 T) (w p), ← qMulNat_qMulNat]
          exact qMulNat_le_qMulNat (w p) (tournament_expected_weight_decay m D hD a hcomp T (stepWeight a p w))
      have hmul2 := qMulNat_le_qMulNat 2 hsum_le
      rw [qSumRange_ofNat m fun p => w p * sumRange m (stepWeight a p w)] at hmul2
      have hfinal : qLe (qMulNat 2 (qOfNat (sumRange m fun p => w p * sumRange m (stepWeight a p w))))
                        (qMulNat ((W' + 1) * D) (qOfNat (W' + 1))) := by
        change (2 * sumRange m fun p => w p * sumRange m (stepWeight a p w)) * 1 ≤ (((W' + 1) * D) * (W' + 1)) * 1
        rw [Nat.mul_one, Nat.mul_one, Nat.mul_comm (W' + 1) D, natMulAssoc D (W' + 1) (W' + 1), ← hW]
        exact tournament_drift_le_half m D a w hcomp
      exact qLe_trans (y := qMulNat 2 (qOfNat (sumRange m fun p => w p * sumRange m (stepWeight a p w))))
        (Nat.succ_pos 0) hmul2 hfinal

def missProb (a : Nat → Nat → Nat) (m iStar : Nat) : Nat → (Nat → Nat) → QNat
  | 0, _ => qOne
  | T + 1, w =>
    match sumRange m w with
    | 0 => qOne
    | W' + 1 =>
      qDivNat
        (qSumRange m (fun p =>
          condVal (natEq p iStar) qZero
                  (qMulNat (w p) (missProb a m iStar T (stepWeight a p w)))))
        (W' + 1)

theorem missProb_pos (a : Nat → Nat → Nat) (m iStar : Nat) :
    (T : Nat) → (w : Nat → Nat) → qPos (missProb a m iStar T w)
  | 0, _ => Nat.succ_pos 0
  | T + 1, w => by
    dsimp only [missProb]
    cases sumRange m w with
    | zero => exact Nat.succ_pos 0
    | succ W' =>
      exact Nat.mul_pos
        (qPos_qSumRange m fun p _ => by
          cases natEq p iStar with
          | true => exact Nat.succ_pos 0
          | false => exact missProb_pos a m iStar T (stepWeight a p w))
        (Nat.succ_pos W')

theorem nat_bernoulli_lower (D e : Nat) (he : e ≤ D) :
    (T : Nat) → T * e ≤ D →
    natPow D T * natSub D (T * e) ≤ D * natPow (natSub D e) T
  | 0, _ => by
    change 1 * natSub D (0 * e) ≤ D * 1
    rw [Nat.zero_mul, Nat.one_mul, Nat.mul_one]; exact Nat.le_refl D
  | T + 1, hTe => by
    have hTe_prev : T * e ≤ D := Nat.le_trans (Nat.le_add_right _ e) (Nat.succ_mul T e ▸ hTe)
    have hstep1 := Nat.mul_le_mul_right (natSub D e) (nat_bernoulli_lower D e he T hTe_prev)
    rw [natMulAssoc D (natPow (natSub D e) T) (natSub D e)] at hstep1
    have hcore : D * natSub D ((T + 1) * e) ≤ natSub D (T * e) * natSub D e := by
      let A := natSub D ((T + 1) * e); let B := natSub D (T * e); let C := natSub D e
      have hA : A + (T + 1) * e = D := natSub_add_cancel ((T + 1) * e) D hTe
      have hB : B + T * e = D := natSub_add_cancel (T * e) D hTe_prev
      have hC : C + e = D := natSub_add_cancel e D he
      have hBA : B = A + e := natAddRightCancel (T * e) B (A + e)
        (by rw [hB, Nat.add_assoc, Nat.add_comm e (T * e), ← Nat.succ_mul T e]; exact hA.symm)
      have hAC : A ≤ C := by
        have heq := natAddRightCancel e (A + T * e) C
          (by rw [Nat.add_assoc, ← Nat.succ_mul T e]; exact hA.trans hC.symm)
        rw [← heq]; exact Nat.le_add_right A (T * e)
      change D * A ≤ B * C
      rw [← hC, hBA, natAddMul C e A, natAddMul A e C, Nat.mul_comm C A]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left e hAC) (A * C)
    change (natPow D T * D) * natSub D ((T + 1) * e) ≤ _
    rw [natMulAssoc (natPow D T) D]
    exact Nat.le_trans (Nat.mul_le_mul_left (natPow D T) hcore)
      ((natMulAssoc (natPow D T) _ _).symm ▸ hstep1)

theorem missProb_mul_dominant_le_expWeight (m D e iStar : Nat) (hiStar : iStar < m)
    (a : Nat → Nat → Nat)
    (hdom : ∀ j, j < m → j ≠ iStar → natSub D e ≤ a iStar j) :
    (T : Nat) → (w : Nat → Nat) →
    qLe (qMulNat (w iStar * natPow (natSub D e) T) (missProb a m iStar T w))
        (qMulNat (natPow D T) (expFinalWeight a m D T w))
  | 0, w => by
    change ((w iStar * 1) * 1) * 1 ≤ (1 * sumRange m w) * 1
    rw [Nat.mul_one, Nat.mul_one, Nat.mul_one, Nat.one_mul, Nat.mul_one]
    exact term_le_sumRange m w iStar hiStar
  | T + 1, w => by
    dsimp only [missProb, expFinalWeight]
    cases hW : sumRange m w with
    | zero =>
      have hw0 : w iStar = 0 := Nat.eq_zero_of_le_zero (hW ▸ term_le_sumRange m w iStar hiStar)
      rw [hw0]
      change ((0 * natPow (natSub D e) (T + 1)) * 1) * 1 ≤ (natPow D (T + 1) * 0) * 1
      rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.zero_le _
    | succ W' =>
      let W := W' + 1; let c := natSub D e
      let A := qMulNat (w iStar * natPow c (T + 1))
        (qSumRange m fun p => condVal (natEq p iStar) qZero
          (qMulNat (w p) (missProb a m iStar T (stepWeight a p w))))
      let B := qMulNat (natPow D T)
        (qSumRange m fun p => qMulNat (w p) (expFinalWeight a m D T (stepWeight a p w)))
      have hsum : qLe A B := by
        dsimp only [A, B]
        rw [qMulNat_qSumRange, qMulNat_qSumRange]
        refine qSumRange_le m fun p hp => ?_
        cases hEq : natEq p iStar with
        | true =>
          change ((w iStar * natPow c (T + 1)) * 0) * _ ≤ _
          rw [Nat.mul_zero, Nat.zero_mul]; exact Nat.zero_le _
        | false =>
          have hih_p := qMulNat_le_qMulNat (w p)
            (missProb_mul_dominant_le_expWeight m D e iStar hiStar a hdom T (stepWeight a p w))
          rw [qMulNat_qMulNat, qMulNat_qMulNat] at hih_p
          have hcoef : (w iStar * natPow c (T + 1)) * w p ≤ w p * (stepWeight a p w iStar * natPow c T) := by
            change (w iStar * (natPow c T * c)) * w p ≤ w p * ((w iStar * a iStar p) * natPow c T)
            rw [Nat.mul_comm _ (w p), Nat.mul_comm (natPow c T) c, ← natMulAssoc (w iStar) c (natPow c T)]
            exact Nat.mul_le_mul_left (w p) (Nat.mul_le_mul_right (natPow c T)
              (Nat.mul_le_mul_left (w iStar) (hdom p hp (natEq_false hEq))))
          have hmono : qLe (qMulNat ((w iStar * natPow c (T + 1)) * w p) (missProb a m iStar T (stepWeight a p w)))
                           (qMulNat (w p * (stepWeight a p w iStar * natPow c T)) (missProb a m iStar T (stepWeight a p w))) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoef)
          dsimp only [condVal]
          rw [qMulNat_qMulNat, qMulNat_qMulNat, Nat.mul_comm (natPow D T) (w p)]
          exact qLe_trans (y := qMulNat (w p * (stepWeight a p w iStar * natPow c T)) (missProb a m iStar T (stepWeight a p w)))
            (missProb_pos a m iStar T (stepWeight a p w)) hmono hih_p
      have hRHS_eq : qMulNat (natPow D (T + 1))
          (qSumRange m fun p => qMulNat (w p) (expFinalWeight a m D T (stepWeight a p w))) = qMulNat D B := by
        dsimp only [B]; change qMulNat (natPow D T * D) _ = _
        rw [Nat.mul_comm (natPow D T) D, ← qMulNat_qMulNat]
      change qLe (qDivNat A W) (qDivNat (qMulNat (natPow D (T + 1)) _) (W * D))
      rw [hRHS_eq]
      change A.num * (B.den * (W * D)) ≤ (D * B.num) * (A.den * W)
      rw [← natMulAssoc A.num B.den (W * D), Nat.mul_comm D B.num,
          mul4Comm B.num D A.den W, Nat.mul_comm D W]
      exact Nat.mul_le_mul_right (W * D) hsum

theorem tournament_dominant_miss_bound (m T D e iStar : Nat)
    (hD : 0 < D) (hiStar : iStar < m) (he : e ≤ D) (hTe : 2 * (T * e) ≤ D)
    (a : Nat → Nat → Nat)
    (hcomp : IsComplementaryMatrix m D a)
    (hdom : ∀ j, j < m → j ≠ iStar → natSub D e ≤ a iStar j) :
    qLe (qMulNat (natPow 2 T) (missProb a m iStar T (fun _ => 1))) (qOfNat (2 * m)) := by
  let w0 : Nat → Nat := fun _ => 1
  let MP := missProb a m iStar T w0; let EW := expFinalWeight a m D T w0
  have hTe1 : T * e ≤ D := Nat.le_trans (Nat.two_mul (T * e) ▸ Nat.le_add_right _ _) hTe
  have h2sub : D ≤ 2 * natSub D (T * e) := by
    have hle : D + 2 * (T * e) ≤ 2 * natSub D (T * e) + 2 * (T * e) := by
      rw [← Nat.mul_add 2, natSub_add_cancel (T * e) D hTe1, Nat.two_mul D]
      exact Nat.add_le_add_left hTe D
    exact natLeOfAddLeAddRight (2 * (T * e)) _ _ hle
  have hstep1 : natPow D T * D ≤ 2 * (D * natPow (natSub D e) T) :=
    Nat.le_trans (Nat.mul_le_mul_left (natPow D T) h2sub)
      (mulLeftComm (natPow D T) 2 (natSub D (T * e)) ▸
        Nat.mul_le_mul_left 2 (nat_bernoulli_lower D e he T hTe1))
  have hmarkov : natPow (natSub D e) T * MP.num * EW.den ≤ natPow D T * EW.num * MP.den := by
    have h := missProb_mul_dominant_le_expWeight m D e iStar hiStar a hdom T w0
    change (1 * natPow (natSub D e) T * MP.num) * EW.den ≤ (natPow D T * EW.num) * MP.den at h
    rw [Nat.one_mul] at h; exact h
  have hdecay : natPow 2 T * EW.num ≤ m * EW.den := by
    have h := tournament_expected_weight_decay m D hD a hcomp T w0
    change (natPow 2 T * EW.num) * 1 ≤ sumRange m w0 * EW.den at h
    rw [Nat.mul_one, sumRange_const 1 m, Nat.mul_one] at h; exact h
  change (natPow 2 T * MP.num) * 1 ≤ (2 * m) * MP.den
  rw [Nat.mul_one]
  apply Nat.le_of_mul_le_mul_right _
    (Nat.mul_pos (Nat.mul_pos (natPow_pos hD T) hD) (expFinalWeight_pos a m D hD T w0))
  have hl1 := Nat.mul_le_mul_left (natPow 2 T * MP.num) (Nat.mul_le_mul_right EW.den hstep1)
  have hl2 : (natPow 2 T * MP.num) * ((2 * (D * natPow (natSub D e) T)) * EW.den) =
             (2 * D * natPow 2 T) * (natPow (natSub D e) T * MP.num * EW.den) := by
    rw [← natMulAssoc 2 D, mul4Comm (natPow 2 T) MP.num (2 * D * natPow (natSub D e) T) EW.den,
        ← natMulAssoc (natPow 2 T) (2 * D), Nat.mul_comm (natPow 2 T) (2 * D),
        natMulAssoc (2 * D * natPow 2 T), ← natMulAssoc (natPow (natSub D e) T) MP.num EW.den]
  have hl4 : (2 * D * natPow 2 T) * (natPow D T * EW.num * MP.den) =
             (2 * D * natPow D T * MP.den) * (natPow 2 T * EW.num) := by
    rw [mulRightComm (natPow D T) EW.num MP.den, mul4Comm, ← natMulAssoc (2 * D)]
  have hl6 : (2 * D * natPow D T * MP.den) * (m * EW.den) =
             (2 * m * MP.den) * ((natPow D T * D) * EW.den) := by
    rw [natMulAssoc 2 D (natPow D T), Nat.mul_comm D (natPow D T),
        mulRightComm 2 (natPow D T * D) MP.den,
        mul4Comm (2 * MP.den) (natPow D T * D) m EW.den, mulRightComm 2 MP.den m]
  exact Nat.le_trans hl1 (hl2 ▸ Nat.le_trans (Nat.mul_le_mul_left _ hmarkov)
    (hl4 ▸ (hl6 ▸ Nat.mul_le_mul_left _ hdecay)))

/-! ## 5. Pillar 3: Universal Capped Adaptive Direct-Product Supermartingale (Lemma 4.1) & Classical Margin (Prop. 4.2) -/

def maskAnd (m1 m2 : Nat → Bool) (u : Nat) : Bool :=
  match m1 u with
  | false => false
  | true => m2 u

def boolNot (b : Bool) : Bool :=
  match b with
  | false => true
  | true => false

def maskWeight (dom : Nat) (w : Nat → Nat) (mask : Nat → Bool) : Nat :=
  sumRange dom (fun u => match mask u with | false => 0 | true => w u)

def bellmanVal (dom numQ : Nat) (w : Nat → Nat) (qb : Nat → Nat → Bool)
    (tgt : Nat → Bool) : Nat → (Nat → Bool) → Nat
  | 0, mask =>
    natMax (maskWeight dom w (maskAnd mask (fun u => boolNot (tgt u))))
           (maskWeight dom w (maskAnd mask tgt))
  | b + 1, mask =>
    natMax (bellmanVal dom numQ w qb tgt b mask)
           (maxRange numQ (fun q =>
             bellmanVal dom numQ w qb tgt b (maskAnd mask (fun u => boolNot (qb u q))) +
             bellmanVal dom numQ w qb tgt b (maskAnd mask (fun u => qb u q))))

theorem bellmanVal_zero_le (dom numQ : Nat) (w : Nat → Nat) (qb : Nat → Nat → Bool)
    (tgt : Nat → Bool) : (b : Nat) → (mask : Nat → Bool) →
    bellmanVal dom numQ w qb tgt 0 mask ≤ bellmanVal dom numQ w qb tgt b mask
  | 0, _ => Nat.le_refl _
  | b + 1, mask => Nat.le_trans (bellmanVal_zero_le dom numQ w qb tgt b mask) (natMax_le_left _ _)

theorem maskWeight_boolEq_false (dom : Nat) (w : Nat → Nat) (mask tgt : Nat → Bool) :
    maskWeight dom w (maskAnd mask (fun u => boolEq (tgt u) false)) =
    maskWeight dom w (maskAnd mask (fun u => boolNot (tgt u))) :=
  sumRange_congr dom fun u _ => by unfold maskAnd boolEq boolNot; cases mask u <;> cases tgt u <;> rfl

theorem maskWeight_boolEq_true (dom : Nat) (w : Nat → Nat) (mask tgt : Nat → Bool) :
    maskWeight dom w (maskAnd mask (fun u => boolEq (tgt u) true)) =
    maskWeight dom w (maskAnd mask tgt) :=
  sumRange_congr dom fun u _ => by unfold maskAnd boolEq; dsimp only; cases mask u <;> cases tgt u <;> rfl

theorem bellmanVal_leaf (dom numQ : Nat) (w : Nat → Nat) (qb : Nat → Nat → Bool)
    (tgt : Nat → Bool) (b : Nat) (mask : Nat → Bool) (g : Bool) :
    maskWeight dom w (maskAnd mask (fun u => boolEq (tgt u) g)) ≤
    bellmanVal dom numQ w qb tgt b mask :=
  Nat.le_trans
    (match g with
     | false => (maskWeight_boolEq_false dom w mask tgt).symm ▸ natMax_le_left _ _
     | true => (maskWeight_boolEq_true dom w mask tgt).symm ▸ natMax_le_right _ _)
    (bellmanVal_zero_le dom numQ w qb tgt b mask)

theorem bellmanVal_split (dom numQ : Nat) (w : Nat → Nat) (qb : Nat → Nat → Bool)
    (tgt : Nat → Bool) (b : Nat) (mask : Nat → Bool) {q : Nat} (hq : q < numQ) :
    bellmanVal dom numQ w qb tgt b (maskAnd mask (fun u => boolNot (qb u q))) +
    bellmanVal dom numQ w qb tgt b (maskAnd mask (fun u => qb u q)) ≤
    bellmanVal dom numQ w qb tgt (b + 1) mask :=
  Nat.le_trans (maxRange_le numQ (fun q' =>
    bellmanVal dom numQ w qb tgt b (maskAnd mask fun u => boolNot (qb u q')) +
    bellmanVal dom numQ w qb tgt b (maskAnd mask fun u => qb u q')) q hq) (natMax_le_right _ _)

inductive SingleTree where
  | leaf (g : Bool) : SingleTree
  | query (q : Nat) (onFalse : SingleTree) (onTrue : SingleTree) : SingleTree

def SingleWithin (numQ : Nat) : Nat → SingleTree → Prop
  | _, SingleTree.leaf _ => True
  | 0, SingleTree.query _ _ _ => False
  | b + 1, SingleTree.query q t0 t1 => q < numQ ∧ SingleWithin numQ b t0 ∧ SingleWithin numQ b t1

def singleCorrectWeight (dom : Nat) (w : Nat → Nat) (qb : Nat → Nat → Bool)
    (tgt : Nat → Bool) : (Nat → Bool) → SingleTree → Nat
  | mask, SingleTree.leaf g =>
    maskWeight dom w (maskAnd mask (fun u => boolEq (tgt u) g))
  | mask, SingleTree.query q t0 t1 =>
    singleCorrectWeight dom w qb tgt (maskAnd mask (fun u => boolNot (qb u q))) t0 +
    singleCorrectWeight dom w qb tgt (maskAnd mask (fun u => qb u q)) t1

theorem singleWithin_mono (numQ : Nat) : (s : SingleTree) → (k : Nat) →
    SingleWithin numQ k s → SingleWithin numQ (k + 1) s
  | SingleTree.leaf _, _, _ => True.intro
  | SingleTree.query _ _ _, 0, hf => False.elim hf
  | SingleTree.query _ s0 s1, k + 1, ⟨hq, h0, h1⟩ =>
    ⟨hq, singleWithin_mono numQ s0 k h0, singleWithin_mono numQ s1 k h1⟩

theorem singleCorrectWeight_le_bellman (dom numQ : Nat) (w : Nat → Nat) (qb : Nat → Nat → Bool)
    (tgt : Nat → Bool) : (b : Nat) → (t : SingleTree) → (mask : Nat → Bool) →
    SingleWithin numQ b t →
    singleCorrectWeight dom w qb tgt mask t ≤ bellmanVal dom numQ w qb tgt b mask
  | b, SingleTree.leaf g, mask, _ => bellmanVal_leaf dom numQ w qb tgt b mask g
  | 0, SingleTree.query _ _ _, _, h => False.elim h
  | b + 1, SingleTree.query _ t0 t1, mask, ⟨hq, h0, h1⟩ =>
    Nat.le_trans
      (Nat.add_le_add (singleCorrectWeight_le_bellman dom numQ w qb tgt b t0 _ h0)
                      (singleCorrectWeight_le_bellman dom numQ w qb tgt b t1 _ h1))
      (bellmanVal_split dom numQ w qb tgt b mask hq)

theorem bellmanVal_attained_by_tree (dom numQ : Nat) (w : Nat → Nat) (qb : Nat → Nat → Bool)
    (tgt : Nat → Bool) : (b : Nat) → (mask : Nat → Bool) →
    ∃ t : SingleTree, SingleWithin numQ b t ∧
      singleCorrectWeight dom w qb tgt mask t = bellmanVal dom numQ w qb tgt b mask
  | 0, mask => by
    dsimp only [bellmanVal]
    cases natMax_cases
      (maskWeight dom w (maskAnd mask fun u => boolNot (tgt u)))
      (maskWeight dom w (maskAnd mask tgt)) with
    | inl h0 => exact ⟨SingleTree.leaf false, True.intro, (maskWeight_boolEq_false dom w mask tgt).trans h0.symm⟩
    | inr h1 => exact ⟨SingleTree.leaf true, True.intro, (maskWeight_boolEq_true dom w mask tgt).trans h1.symm⟩
  | b + 1, mask => by
    let f : Nat → Nat := fun q =>
      bellmanVal dom numQ w qb tgt b (maskAnd mask fun u => boolNot (qb u q)) +
      bellmanVal dom numQ w qb tgt b (maskAnd mask fun u => qb u q)
    dsimp only [bellmanVal]
    cases natMax_cases (bellmanVal dom numQ w qb tgt b mask) (maxRange numQ f) with
    | inl hprev =>
      match bellmanVal_attained_by_tree dom numQ w qb tgt b mask with
      | ⟨t, hw, heq⟩ => exact ⟨t, singleWithin_mono numQ t b hw, heq.trans hprev.symm⟩
    | inr hmax =>
      match maxRange_attained numQ f with
      | Or.inl hz =>
        have hzero : natMax (bellmanVal dom numQ w qb tgt b mask) (maxRange numQ f) = 0 := hmax.trans hz
        have hbeq0 : bellmanVal dom numQ w qb tgt b mask = 0 :=
          Nat.eq_zero_of_le_zero (hzero ▸ natMax_le_left _ _)
        match bellmanVal_attained_by_tree dom numQ w qb tgt b mask with
        | ⟨t, hw, heq⟩ => exact ⟨t, singleWithin_mono numQ t b hw, heq.trans (hbeq0.trans hzero.symm)⟩
      | Or.inr ⟨q, hq, hfq⟩ =>
        match bellmanVal_attained_by_tree dom numQ w qb tgt b (maskAnd mask fun u => boolNot (qb u q)),
              bellmanVal_attained_by_tree dom numQ w qb tgt b (maskAnd mask fun u => qb u q) with
        | ⟨t0, hw0, heq0⟩, ⟨t1, hw1, heq1⟩ =>
          exact ⟨SingleTree.query q t0 t1, ⟨hq, hw0, hw1⟩,
            (congr2 Nat.add heq0 heq1).trans (hfq.symm.trans hmax.symm)⟩

theorem bellmanVal_iff_single_bound (dom numQ L B : Nat) (w : Nat → Nat)
    (qb : Nat → Nat → Bool) (tgt : Nat → Bool) (mask : Nat → Bool) :
    (∀ t : SingleTree, SingleWithin numQ L t → singleCorrectWeight dom w qb tgt mask t ≤ B) ↔
    bellmanVal dom numQ w qb tgt L mask ≤ B :=
  ⟨fun hall => match bellmanVal_attained_by_tree dom numQ w qb tgt L mask with
               | ⟨t, hw, heq⟩ => heq ▸ hall t hw,
   fun hB t hw => Nat.le_trans (singleCorrectWeight_le_bellman dom numQ w qb tgt L t mask hw) hB⟩

inductive AdaptiveTree where
  | leaf (guess : Nat → Bool) : AdaptiveTree
  | query (coord : Nat) (qidx : Nat) (onFalse : AdaptiveTree) (onTrue : AdaptiveTree) : AdaptiveTree

def decBudget (bud : Nat → Nat) (h : Nat) (j : Nat) : Nat :=
  condVal (natEq j h) (natSub (bud j) 1) (bud j)

def updateMask (masks : Nat → Nat → Bool) (h : Nat) (m' : Nat → Bool) (j : Nat) : Nat → Bool :=
  condVal (natEq j h) m' (masks j)

def WithinBudgets (r : Nat) (numQ : Nat → Nat) : (Nat → Nat) → AdaptiveTree → Prop
  | _, AdaptiveTree.leaf _ => True
  | bud, AdaptiveTree.query h q t0 t1 =>
    h < r ∧ q < numQ h ∧ 0 < bud h ∧
    WithinBudgets r numQ (decBudget bud h) t0 ∧
    WithinBudgets r numQ (decBudget bud h) t1

def treeCorrectWeight (r : Nat) (dom : Nat → Nat) (w : Nat → Nat → Nat)
    (qb : Nat → Nat → Nat → Bool) (tgt : Nat → Nat → Bool) :
    (Nat → Nat → Bool) → AdaptiveTree → Nat
  | masks, AdaptiveTree.leaf g =>
    prodRange r (fun h =>
      maskWeight (dom h) (w h) (maskAnd (masks h) (fun u => boolEq (tgt h u) (g h))))
  | masks, AdaptiveTree.query h q t0 t1 =>
    treeCorrectWeight r dom w qb tgt
      (updateMask masks h (maskAnd (masks h) (fun u => boolNot (qb h u q)))) t0 +
    treeCorrectWeight r dom w qb tgt
      (updateMask masks h (maskAnd (masks h) (fun u => qb h u q))) t1

theorem adaptive_direct_product_bound (r : Nat) (dom numQ : Nat → Nat)
    (w : Nat → Nat → Nat) (qb : Nat → Nat → Nat → Bool) (tgt : Nat → Nat → Bool) :
    (t : AdaptiveTree) → (bud : Nat → Nat) → (masks : Nat → Nat → Bool) →
    WithinBudgets r numQ bud t →
    treeCorrectWeight r dom w qb tgt masks t ≤
    prodRange r (fun h => bellmanVal (dom h) (numQ h) (w h) (qb h) (tgt h) (bud h) (masks h))
  | AdaptiveTree.leaf g, bud, masks, _ =>
    prodRange_le r fun h _ => bellmanVal_leaf (dom h) (numQ h) (w h) (qb h) (tgt h) (bud h) (masks h) (g h)
  | AdaptiveTree.query h q t0 t1, bud, masks, ⟨hhr, hq, hpos, hw0, hw1⟩ => by
    let m0 := maskAnd (masks h) fun u => boolNot (qb h u q)
    let m1 := maskAnd (masks h) fun u => qb h u q
    let baseF : Nat → Nat := fun j => bellmanVal (dom j) (numQ j) (w j) (qb j) (tgt j) (bud j) (masks j)
    let b' := natSub (bud h) 1
    let v0 := bellmanVal (dom h) (numQ h) (w h) (qb h) (tgt h) b' m0
    let v1 := bellmanVal (dom h) (numQ h) (w h) (qb h) (tgt h) b' m1
    have hcongr : ∀ m',
        prodRange r (fun j => bellmanVal (dom j) (numQ j) (w j) (qb j) (tgt j)
                                         (decBudget bud h j) (updateMask masks h m' j)) =
        prodRange r (fun j => condVal (natEq j h) (bellmanVal (dom h) (numQ h) (w h) (qb h) (tgt h) b' m') (baseF j)) :=
      fun m' => prodRange_congr r fun j _ => by
        unfold decBudget updateMask
        cases hEq : natEq j h with
        | true => cases natEq_true hEq; rfl
        | false => rfl
    have ih0 := hcongr m0 ▸ adaptive_direct_product_bound r dom numQ w qb tgt t0 (decBudget bud h) (updateMask masks h m0) hw0
    have ih1 := hcongr m1 ▸ adaptive_direct_product_bound r dom numQ w qb tgt t1 (decBudget bud h) (updateMask masks h m1) hw1
    have hsum := Nat.add_le_add ih0 ih1
    rw [prodRange_update_add r h hhr baseF v0 v1] at hsum
    have hsplit : v0 + v1 ≤ baseF h := by
      have hs := bellmanVal_split (dom h) (numQ h) (w h) (qb h) (tgt h) b' (masks h) hq
      rw [natSub_add_cancel 1 (bud h) hpos] at hs; exact hs
    exact Nat.le_trans hsum (prodRange_le r fun j _ => by
      cases hEq : natEq j h with
      | true => rw [natEq_true hEq]; exact hsplit
      | false => exact Nat.le_refl _)

theorem adaptive_direct_product_power (r L B : Nat) (dom numQ : Nat → Nat)
    (w : Nat → Nat → Nat) (qb : Nat → Nat → Nat → Bool) (tgt : Nat → Nat → Bool)
    (masks : Nat → Nat → Bool) (t : AdaptiveTree)
    (hsingle : ∀ h, h < r → ∀ st : SingleTree, SingleWithin (numQ h) L st →
      singleCorrectWeight (dom h) (w h) (qb h) (tgt h) (masks h) st ≤ B)
    (hw : WithinBudgets r numQ (fun _ => L) t) :
    treeCorrectWeight r dom w qb tgt masks t ≤ natPow B r :=
  Nat.le_trans (adaptive_direct_product_bound r dom numQ w qb tgt t (fun _ => L) masks hw)
    (prodRange_const B r ▸ prodRange_le r fun h hh =>
      (bellmanVal_iff_single_bound (dom h) (numQ h) L B (w h) (qb h) (tgt h) (masks h)).1 (hsingle h hh))

theorem classical_distinguishing_lt_third (m L G r : Nat)
    (hm : 0 < m) (hL : 0 < L) (hLm : L ≤ m)
    (hG : 100 * G ≤ m * L)
    (hr : 100 * G * natPow 2 r ≤ natPow 3 r) :
    12 * G * L * natPow 3 r + 3 * G * m * natPow 3 r + 3 * G * (m * m) * L * natPow 2 r <
    (m * m) * L * natPow 3 r := by
  let p2 := natPow 2 r; let p3 := natPow 3 r; let D0 := (m * m) * L * p3
  have hdenPos : 0 < D0 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hm hm) hL) (natPow_pos (Nat.succ_pos 2) r)
  have hre : ∀ k a b, 100 * (k * G * a * b) = k * ((100 * G) * a * b) := fun k a b => by
    rw [← natMulAssoc 100, ← natMulAssoc 100, mulLeftComm 100 k G, natMulAssoc k, natMulAssoc k]
  have ht1 : 100 * (12 * G * L * p3) ≤ 12 * D0 := by
    rw [hre 12 L p3]
    exact Nat.mul_le_mul_left 12 (Nat.mul_le_mul_right p3
      (Nat.mul_le_mul_right L (Nat.le_trans hG (Nat.mul_le_mul_left m hLm))))
  have ht2 : 100 * (3 * G * m * p3) ≤ 3 * D0 := by
    rw [hre 3 m p3]
    exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right p3
      ((mulRightComm m L m) ▸ Nat.mul_le_mul_right m hG))
  have ht3 : 100 * (3 * G * (m * m) * L * p2) ≤ 3 * D0 := by
    have hre3 : 100 * (3 * G * (m * m) * L * p2) = 3 * ((100 * G * p2) * ((m * m) * L)) := by
      rw [natMulAssoc (3 * G) (m * m) L, hre 3 ((m * m) * L) p2, mulRightComm (100 * G) ((m * m) * L) p2]
    rw [hre3]
    exact Nat.mul_le_mul_left 3 (by change _ ≤ (m * m) * L * p3; rw [Nat.mul_comm ((m * m) * L) p3]; exact Nat.mul_le_mul_right _ hr)
  have hsum100 : 100 * (12 * G * L * p3 + 3 * G * m * p3 + 3 * G * (m * m) * L * p2) ≤ 18 * D0 := by
    rw [Nat.mul_add 100, Nat.mul_add 100,
        show 18 * D0 = 12 * D0 + 3 * D0 + 3 * D0 from (natAddMul 15 3 D0).trans (congrArg (· + 3 * D0) (natAddMul 12 3 D0))]
    exact Nat.add_le_add (Nat.add_le_add ht1 ht2) ht3
  have hltFull := Nat.lt_of_le_of_lt hsum100 (Nat.mul_lt_mul_of_pos_right (by decide : 18 < 100) hdenPos)
  cases Nat.lt_or_ge (12 * G * L * p3 + 3 * G * m * p3 + 3 * G * (m * m) * L * p2) D0 with
  | inl hlt => exact hlt
  | inr hge => exact False.elim (Nat.not_le_of_gt hltFull (Nat.mul_le_mul_left 100 hge))

theorem address_suppression_all_q : (q : Nat) →
    natPow 4 (2 * q) * natPow 2 (40 * q) ≤ natPow 3 (40 * q)
  | 0 => Nat.le_refl 1
  | q + 1 => by
    have hbase : 16 * natPow 2 40 ≤ natPow 3 40 := by
      have h1 : 16 * natPow 2 20 ≤ natPow 3 20 := by decide
      have hsq := Nat.mul_le_mul h1 h1
      rw [← natPow_add 3 20 20] at hsq
      have hle : 16 * natPow 2 40 ≤ (16 * natPow 2 20) * (16 * natPow 2 20) := by
        rw [natPow_add 2 20 20, ← natMulAssoc 16 (natPow 2 20) (natPow 2 20)]
        exact Nat.mul_le_mul_left _ (Nat.one_mul (natPow 2 20) ▸ Nat.mul_le_mul_right _ (by decide : 1 ≤ 16))
      exact Nat.le_trans hle hsq
    rw [Nat.mul_add 2 q 1, natPow_add 4 (2 * q) 2,
        Nat.mul_add 40 q 1, Nat.mul_one, natPow_add 2 (40 * q) 40, natPow_add 3 (40 * q) 40,
        mul4Comm (natPow 4 (2 * q)) (natPow 4 2) (natPow 2 (40 * q)) (natPow 2 40)]
    exact Nat.mul_le_mul (address_suppression_all_q q) hbase

/-! ## 6. Pillar 4: Universal `j`-Dimensional Huang Signed-Cube Identity `(H'_j)^2 = j * I` (Lemma 6.3) -/

def huangEntry : Nat → Nat → Nat → DInt
  | 0, _, _ => dZero
  | j + 1, x, y =>
    if x < natPow 2 j then
      if y < natPow 2 j then huangEntry j x y
      else condVal (natEq x (natSub y (natPow 2 j))) dOne dZero
    else
      if y < natPow 2 j then
        condVal (natEq (natSub x (natPow 2 j)) y) dOne dZero
      else dNeg (huangEntry j (natSub x (natPow 2 j)) (natSub y (natPow 2 j)))

theorem huang_quad_tl (j x y : Nat) (hx : x < natPow 2 j) (hy : y < natPow 2 j) :
    huangEntry (j + 1) x y = huangEntry j x y := by dsimp only [huangEntry]; rw [ite_eq_left hx, ite_eq_left hy]
theorem huang_quad_tr (j x y : Nat) (hx : x < natPow 2 j) :
    huangEntry (j + 1) x (natPow 2 j + y) = condVal (natEq x y) dOne dZero := by
  dsimp only [huangEntry]; rw [ite_eq_left hx, ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)), natSub_add_left]
theorem huang_quad_bl (j x y : Nat) (hy : y < natPow 2 j) :
    huangEntry (j + 1) (natPow 2 j + x) y = condVal (natEq x y) dOne dZero := by
  dsimp only [huangEntry]; rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)), ite_eq_left hy, natSub_add_left]
theorem huang_quad_br (j x y : Nat) :
    huangEntry (j + 1) (natPow 2 j + x) (natPow 2 j + y) = dNeg (huangEntry j x y) := by
  dsimp only [huangEntry]
  rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)),
      ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)), natSub_add_left, natSub_add_left]

theorem dSumRange_delta_left (n k : Nat) (hk : k < n) (g : Nat → DInt) :
    dEq (dSumRange n (fun y => dMul (condVal (natEq k y) dOne dZero) (g y))) (g k) := by
  have h := dSumRange_single n k hk (fun y => dMul (condVal (natEq k y) dOne dZero) (g y))
    fun y _ hne => by
      rw [natEq_false_of_ne (fun hky => hne hky.symm)]
      change (0 * (g y).pos + 0 * (g y).neg) + 0 = 0 + (0 * (g y).neg + 0 * (g y).pos)
      rw [Nat.zero_mul, Nat.zero_mul]
  rw [natEq_refl k] at h
  change _ + (1 * (g k).neg + 0 * (g k).pos) = (1 * (g k).pos + 0 * (g k).neg) + _ at h
  rw [Nat.one_mul, Nat.one_mul, Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero] at h; exact h

theorem dSumRange_delta_right (n k : Nat) (hk : k < n) (f : Nat → DInt) :
    dEq (dSumRange n (fun y => dMul (f y) (condVal (natEq y k) dOne dZero))) (f k) := by
  have h := dSumRange_single n k hk (fun y => dMul (f y) (condVal (natEq y k) dOne dZero))
    fun y _ hne => by rw [natEq_false_of_ne hne]; rfl
  rw [natEq_refl k] at h
  change _ + ((f k).pos * 0 + (f k).neg * 1) = ((f k).pos * 1 + (f k).neg * 0) + _ at h
  rw [Nat.mul_one, Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at h; exact h

theorem sub_half_spec {x half : Nat} (hge : half ≤ x) (hlt : x < half + half) :
    half + natSub x half = x ∧ natSub x half < half :=
  have heq : half + natSub x half = x := (Nat.add_comm _ _).trans (natSub_add_cancel half x hge)
  ⟨heq, natLeOfAddLeAddLeft half (natSub x half + 1) half (by rw [← Nat.add_assoc, heq]; exact hlt)⟩

theorem huang_sq_eq_dim_id : (j : Nat) → (x z : Nat) →
    x < natPow 2 j → z < natPow 2 j →
    dEq (dSumRange (natPow 2 j) (fun y => dMul (huangEntry j x y) (huangEntry j y z)))
        (condVal (natEq x z) (dOfNat j) dZero)
  | 0, x, z, hx, hz => by
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hx),
        Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hz)]; rfl
  | j + 1, x, z, hx, hz => by
    let half := natPow 2 j
    have hpow : natPow 2 (j + 1) = half + half := Nat.mul_two half
    rw [hpow]
    let fl (y : Nat) := dMul (huangEntry (j + 1) x y) (huangEntry (j + 1) y z)
    let fr (y : Nat) := dMul (huangEntry (j + 1) x (half + y)) (huangEntry (j + 1) (half + y) z)
    have hsplit := dSumRange_split half half fl
    cases Nat.lt_or_ge x half with
    | inl hxl =>
      cases Nat.lt_or_ge z half with
      | inl hzl =>
        have hp1 := dEq_trans
          (dSumRange_congr half (f := fl) fun y hy => by dsimp only [fl]; rw [huang_quad_tl j x y hxl hy, huang_quad_tl j y z hy hzl]; rfl)
          (huang_sq_eq_dim_id j x z hxl hzl)
        have hp2 := dEq_trans
          (dSumRange_congr half (f := fr) fun y _ => by dsimp only [fr]; rw [huang_quad_tr j x y hxl, huang_quad_bl j y z hzl]; rfl)
          (dSumRange_delta_left half x hxl fun y => condVal (natEq y z) dOne dZero)
        have hcomb := dEq_trans hsplit (dAdd_congr hp1 hp2)
        cases hEq : natEq x z <;> (rw [hEq] at hcomb; exact hcomb)
      | inr hzr =>
        let z' := natSub z half
        have ⟨hz'eq, hz'lt⟩ := sub_half_spec hzr (hpow ▸ hz)
        rw [natEq_false_of_ne fun (hxz : x = z) => Nat.not_le_of_gt hxl (hxz ▸ hzr)]
        have hp1 := dEq_trans
          (dSumRange_congr half (f := fl) fun y hy => by dsimp only [fl]; rw [huang_quad_tl j x y hxl hy, ← hz'eq, huang_quad_tr j y z' hy]; rfl)
          (dSumRange_delta_right half z' hz'lt fun y => huangEntry j x y)
        have hp2 := dEq_trans
          (dSumRange_congr half (f := fr) fun y _ => by dsimp only [fr]; rw [huang_quad_tr j x y hxl, ← hz'eq, huang_quad_br j y z']; rfl)
          (dSumRange_delta_left half x hxl fun y => dNeg (huangEntry j y z'))
        exact dEq_trans (dEq_trans hsplit (dAdd_congr hp1 hp2)) (dAdd_neg_cancel (huangEntry j x z'))
    | inr hxr =>
      let x' := natSub x half
      have ⟨hx'eq, hx'lt⟩ := sub_half_spec hxr (hpow ▸ hx)
      cases Nat.lt_or_ge z half with
      | inl hzl =>
        rw [natEq_false_of_ne fun (hxz : x = z) => Nat.not_le_of_gt hzl (hxz ▸ hxr)]
        have hp1 := dEq_trans
          (dSumRange_congr half (f := fl) fun y hy => by dsimp only [fl]; rw [← hx'eq, huang_quad_bl j x' y hy, huang_quad_tl j y z hy hzl]; rfl)
          (dSumRange_delta_left half x' hx'lt fun y => huangEntry j y z)
        have hp2 := dEq_trans
          (dSumRange_congr half (f := fr) fun y _ => by dsimp only [fr]; rw [← hx'eq, huang_quad_br j x' y, huang_quad_bl j y z hzl]; rfl)
          (dSumRange_delta_right half z hzl fun y => dNeg (huangEntry j x' y))
        exact dEq_trans (dEq_trans hsplit (dAdd_congr hp1 hp2)) (dAdd_neg_cancel (huangEntry j x' z))
      | inr hzr =>
        let z' := natSub z half
        have ⟨hz'eq, hz'lt⟩ := sub_half_spec hzr (hpow ▸ hz)
        have hEqShift : natEq x z = natEq x' z' := by
          cases h1 : natEq x' z' with
          | true => exact natEq_of_eq (hx'eq.symm.trans ((congrArg (Nat.add half) (natEq_true h1)).trans hz'eq))
          | false => exact natEq_false_of_ne fun hxz =>
              natEq_false h1 (natAddRightCancel half x' z' ((Nat.add_comm x' half).trans
                ((hx'eq.trans (hxz.trans hz'eq.symm)).trans (Nat.add_comm half z'))))
        rw [hEqShift]
        have hp1 := dEq_trans
          (dSumRange_congr half (f := fl) fun y hy => by dsimp only [fl]; rw [← hx'eq, ← hz'eq, huang_quad_bl j x' y hy, huang_quad_tr j y z' hy]; rfl)
          (dSumRange_delta_left half x' hx'lt fun y => condVal (natEq y z') dOne dZero)
        have hp2 := dEq_trans
          (dSumRange_congr half (f := fr) fun y _ => by
            dsimp only [fr]; rw [← hx'eq, ← hz'eq, huang_quad_br j x' y, huang_quad_br j y z']
            exact congr2 Nat.add (Nat.add_comm _ _) (Nat.add_comm _ _))
          (huang_sq_eq_dim_id j x' z' hx'lt hz'lt)
        have hcomb := dEq_trans hsplit (dAdd_congr hp1 hp2)
        cases hEq : natEq x' z' with
        | true => rw [hEq] at hcomb; exact dEq_trans hcomb (congr2 Nat.add (Nat.add_comm 1 j) rfl)
        | false => rw [hEq] at hcomb; exact hcomb

/-! ## 7. Pillar 5 (M5/M6/M7): Unboxed Zero-Runtime-Call `UInt64` C99 Scalar Kernels & Soundness Bridges -/

def W64 : Nat := 18446744073709551616

def u64Eq (x y : UInt64) : Bool :=
  if x < y then false else if y < x then false else true

def u64Le (x y : UInt64) : Bool :=
  if y < x then false else true

def u64Lt (x y : UInt64) : Bool :=
  if x < y then true else false

theorem u64_add_chain {a b : UInt64} {m n : Nat}
    (ha : a.toNat = m) (hb : b.toNat = n) (hlt : m + n < W64) : (a + b).toNat = m + n :=
  (modSmall (by change a.toNat + b.toNat < W64; rw [ha, hb]; exact hlt)).trans (congr2 Nat.add ha hb)
theorem u64_mul_chain {a b : UInt64} {m n : Nat}
    (ha : a.toNat = m) (hb : b.toNat = n) (hlt : m * n < W64) : (a * b).toNat = m * n :=
  (modSmall (by change a.toNat * b.toNat < W64; rw [ha, hb]; exact hlt)).trans (congr2 Nat.mul ha hb)
theorem lt_W64_add_l {a b : Nat} (h : a + b < W64) : a < W64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h
theorem lt_W64_add_r {a b : Nat} (h : a + b < W64) : b < W64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h
theorem lt_W64_mul_l {a b : Nat} (hb : 0 < b) (h : a * b < W64) : a < W64 :=
  Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right a hb) h
theorem u64_add4_chain {a b c d : UInt64} {na nb nc nd : Nat}
    (ha : a.toNat = na) (hb : b.toNat = nb) (hc : c.toNat = nc) (hd : d.toNat = nd)
    (hlt : na + nb + nc + nd < W64) : (a + b + c + d).toNat = na + nb + nc + nd :=
  let h3 := lt_W64_add_l hlt
  u64_add_chain (u64_add_chain (u64_add_chain ha hb (lt_W64_add_l h3)) hc h3) hd hlt

theorem u64Eq_of_toNat {x y : UInt64} (h : x.toNat = y.toNat) : u64Eq x y = true := by
  unfold u64Eq
  have h1 : ¬ (x < y) := fun (hlt : x.toNat < y.toNat) => Nat.lt_irrefl y.toNat (h ▸ hlt)
  have h2 : ¬ (y < x) := fun (hlt : y.toNat < x.toNat) => Nat.lt_irrefl x.toNat (h.symm ▸ hlt)
  rw [ite_eq_right h1, ite_eq_right h2]

theorem u64Le_iff_toNat (x y : UInt64) : u64Le x y = true ↔ x.toNat ≤ y.toNat := by
  unfold u64Le
  cases Nat.lt_or_ge y.toNat x.toNat with
  | inl hlt =>
    have hyx : y < x := hlt
    rw [ite_eq_left hyx]
    exact ⟨fun h => Bool.noConfusion h, fun hle => False.elim (Nat.not_le_of_gt hlt hle)⟩
  | inr hge =>
    have hnyx : ¬ (y < x) := Nat.not_lt_of_ge hge
    rw [ite_eq_right hnyx]
    exact ⟨fun _ => hge, fun _ => rfl⟩

theorem u64Lt_iff_toNat (x y : UInt64) : u64Lt x y = true ↔ x.toNat < y.toNat := by
  unfold u64Lt
  cases Nat.lt_or_ge x.toNat y.toNat with
  | inl hlt =>
    have hxy : x < y := hlt
    rw [ite_eq_left hxy]
    exact ⟨fun _ => hlt, fun _ => rfl⟩
  | inr hge =>
    have hnxy : ¬ (x < y) := Nat.not_lt_of_ge hge
    rw [ite_eq_right hnxy]
    exact ⟨fun h => Bool.noConfusion h, fun hlt => False.elim (Nat.not_le_of_gt hlt hge)⟩

def driftIdentity4Check64 (w0 w1 w2 w3 a01 a10 a02 a20 a03 a30 a12 a21 a13 a31 a23 a32 d : UInt64) : Bool :=
  let sumQ :=
    w0 * w1 * (a01 + a10) +
    w0 * w2 * (a02 + a20) +
    w0 * w3 * (a03 + a30) +
    w1 * w2 * (a12 + a21) +
    w1 * w3 * (a13 + a31) +
    w2 * w3 * (a23 + a32)
  let twoQ := sumQ + sumQ
  let sumSq := w0 * w0 + w1 * w1 + w2 * w2 + w3 * w3
  let lhs := twoQ + d * sumSq
  let wSum := w0 + w1 + w2 + w3
  let rhs := d * (wSum * wSum)
  u64Eq lhs rhs

def forrelationBothCheck64 (nPos nNeg mDen pow5k : UInt64) : Bool :=
  let pPos := pow5k * nPos
  let pNeg := pow5k * nNeg
  let yesCond := u64Le (pNeg + mDen) pPos
  let p2Pos := pPos + pPos
  let p2Neg := pNeg + pNeg
  let noCond1 := u64Le p2Pos (p2Neg + mDen)
  let noCond2 := u64Le p2Neg (p2Pos + mDen)
  match yesCond with
  | false => false
  | true =>
    match noCond1 with
    | false => false
    | true => noCond2

def classicalMarginCheck64 (m L G pow2r pow3r : UInt64) : Bool :=
  let m2 := m * m
  let t1 := 12 * G * L * pow3r
  let t2 := 3 * G * m * pow3r
  let t3 := 3 * G * m2 * L * pow2r
  let lhs := t1 + t2 + t3
  let rhs := m2 * L * pow3r
  u64Lt lhs rhs

theorem forrelationBothCheck64_always_false (nPos nNeg mDen pow5k : UInt64)
    (hMpos : 0 < mDen.toNat)
    (hbPos : 2 * (pow5k.toNat * nPos.toNat) + mDen.toNat < W64)
    (hbNeg : 2 * (pow5k.toNat * nNeg.toNat) + mDen.toNat < W64) :
    forrelationBothCheck64 nPos nNeg mDen pow5k = false := by
  have hbPos2 : pow5k.toNat * nPos.toNat + pow5k.toNat * nPos.toNat < W64 :=
    Nat.two_mul _ ▸ lt_W64_add_l hbPos
  have hbNeg2 : pow5k.toNat * nNeg.toNat + pow5k.toNat * nNeg.toNat < W64 :=
    Nat.two_mul _ ▸ lt_W64_add_l hbNeg
  have hpPos : (pow5k * nPos).toNat = pow5k.toNat * nPos.toNat := modSmall (lt_W64_add_l hbPos2)
  have hpNeg : (pow5k * nNeg).toNat = pow5k.toNat * nNeg.toNat := modSmall (lt_W64_add_l hbNeg2)
  have h2P := u64_add_chain hpPos hpPos hbPos2
  have h2N := u64_add_chain hpNeg hpNeg hbNeg2
  have hNM := u64_add_chain hpNeg rfl (Nat.lt_of_le_of_lt (Nat.add_le_add_right
    (Nat.two_mul _ ▸ Nat.le_add_right _ _) mDen.toNat) hbNeg)
  have h2NM := u64_add_chain h2N rfl (Nat.two_mul _ ▸ hbNeg)
  unfold forrelationBothCheck64; dsimp only
  cases hyes : u64Le (pow5k * nNeg + mDen) (pow5k * nPos) with
  | false => rfl
  | true =>
    cases hno1 : u64Le (pow5k * nPos + pow5k * nPos) (pow5k * nNeg + pow5k * nNeg + mDen) with
    | false => rfl
    | true =>
      have hY := (u64Le_iff_toNat _ _).1 hyes
      have hN := (u64Le_iff_toNat _ _).1 hno1
      rw [hNM, hpPos] at hY; rw [h2P, h2NM] at hN
      have hdouble := Nat.mul_le_mul_left 2 hY
      rw [Nat.mul_add, Nat.two_mul, Nat.two_mul, Nat.two_mul] at hdouble
      have hMM := natLeOfAddLeAddLeft (pow5k.toNat * nNeg.toNat + pow5k.toNat * nNeg.toNat) _ _
        (Nat.le_trans hdouble hN)
      exact False.elim (Nat.not_le_of_gt hMpos (natLeOfAddLeAddLeft mDen.toNat mDen.toNat 0 hMM))

/-- Direct M4 -> M5 -> M7 Soundness Bridge from concrete Walsh–Hadamard `forrelationNum k q z`
    and `forrelationDen k q` to the unboxed `UInt64` C99 scalar kernel `forrelationBothCheck64`. -/
theorem m7_forrelation_wht_check64_sound
    (k q : Nat) (z : Nat → Nat → Bool) (nPos nNeg mDen pow5k : UInt64)
    (hPos : nPos.toNat = (forrelationNum k q z).pos)
    (hNeg : nNeg.toNat = (forrelationNum k q z).neg)
    (hDen : mDen.toNat = forrelationDen k q)
    (hPow : pow5k.toNat = natPow 2 (5 * k))
    (hbPos : 2 * (natPow 2 (5 * k) * (forrelationNum k q z).pos) + forrelationDen k q < W64)
    (hbNeg : 2 * (natPow 2 (5 * k) * (forrelationNum k q z).neg) + forrelationDen k q < W64) :
    forrelationBothCheck64 nPos nNeg mDen pow5k = false :=
  have hDenPos : 0 < mDen.toNat :=
    hDen.symm ▸ Nat.mul_pos (natPow_pos (Nat.succ_pos 3) q)
      (natPow_pos (natPow_pos (Nat.succ_pos 1) q) (natSub k 1))
  forrelationBothCheck64_always_false nPos nNeg mDen pow5k hDenPos
    (hPow.symm ▸ hPos.symm ▸ hDen.symm ▸ hbPos)
    (hPow.symm ▸ hNeg.symm ▸ hDen.symm ▸ hbNeg)

theorem classicalMarginCheck64_always_true (m L G pow2r pow3r : UInt64) (r : Nat)
    (hm : 0 < m.toNat) (hL : 0 < L.toNat) (hLm : L.toNat ≤ m.toNat)
    (hG : 100 * G.toNat ≤ m.toNat * L.toNat)
    (hp2 : pow2r.toNat = natPow 2 r) (hp3 : pow3r.toNat = natPow 3 r)
    (hr : 100 * G.toNat * natPow 2 r ≤ natPow 3 r)
    (h12G : 12 * G.toNat < W64)
    (hDenBound : (m.toNat * m.toNat) * L.toNat * natPow 3 r < W64) :
    classicalMarginCheck64 m L G pow2r pow3r = true := by
  have hm4 := classical_distinguishing_lt_third m.toNat L.toNat G.toNat r hm hL hLm hG hr
  have hSumLtW := Nat.lt_trans hm4 hDenBound
  have hp3pos := natPow_pos (Nat.succ_pos 2) r
  have hp2pos := natPow_pos (Nat.succ_pos 1) r
  have hm2L_lt := lt_W64_mul_l hp3pos hDenBound
  have ht12_lt := lt_W64_add_l hSumLtW
  have h12GLp3_lt := lt_W64_add_l ht12_lt
  have h3Gmp3_lt := lt_W64_add_r ht12_lt
  have h3Gm2Lp2_lt := lt_W64_add_r hSumLtW
  have h3Gm2L_lt := lt_W64_mul_l hp2pos h3Gm2Lp2_lt
  have hm2 : (m * m).toNat = m.toNat * m.toNat := modSmall (lt_W64_mul_l hL hm2L_lt)
  have e12G := u64_mul_chain (a := 12) (b := G) rfl rfl h12G
  have e3G := u64_mul_chain (a := 3) (b := G) rfl rfl
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right G.toNat (by decide : 3 ≤ 12)) h12G)
  have et1 := u64_mul_chain (u64_mul_chain e12G rfl (lt_W64_mul_l hp3pos h12GLp3_lt)) hp3 h12GLp3_lt
  have et2 := u64_mul_chain (u64_mul_chain e3G rfl (lt_W64_mul_l hp3pos h3Gmp3_lt)) hp3 h3Gmp3_lt
  have et3 := u64_mul_chain (u64_mul_chain (u64_mul_chain e3G hm2 (lt_W64_mul_l hL h3Gm2L_lt)) rfl h3Gm2L_lt) hp2 h3Gm2Lp2_lt
  have elhs := u64_add_chain (u64_add_chain et1 et2 ht12_lt) et3 hSumLtW
  have erhs := u64_mul_chain (u64_mul_chain hm2 rfl hm2L_lt) hp3 hDenBound
  unfold classicalMarginCheck64; dsimp only
  apply (u64Lt_iff_toNat _ _).2
  rw [elhs, erhs]; exact hm4

theorem driftIdentity4Check64_always_true
    (w0 w1 w2 w3 a01 a10 a02 a20 a03 a30 a12 a21 a13 a31 a23 a32 d : UInt64)
    (h01 : a01.toNat + a10.toNat = d.toNat)
    (h02 : a02.toNat + a20.toNat = d.toNat)
    (h03 : a03.toNat + a30.toNat = d.toNat)
    (h12 : a12.toNat + a21.toNat = d.toNat)
    (h13 : a13.toNat + a31.toNat = d.toNat)
    (h23 : a23.toNat + a32.toNat = d.toNat)
    (hd : 0 < d.toNat)
    (hBound : d.toNat * ((w0.toNat + w1.toNat + w2.toNat + w3.toNat) *
                         (w0.toNat + w1.toNat + w2.toNat + w3.toNat)) < W64) :
    driftIdentity4Check64 w0 w1 w2 w3 a01 a10 a02 a20 a03 a30 a12 a21 a13 a31 a23 a32 d = true := by
  let S := w0.toNat + w1.toNat + w2.toNat + w3.toNat
  let D := d.toNat
  let sumQNat :=
    w0.toNat * w1.toNat * D + w0.toNat * w2.toNat * D + w0.toNat * w3.toNat * D +
    w1.toNat * w2.toNat * D + w1.toNat * w3.toNat * D + w2.toNat * w3.toNat * D
  let sumSqNat := w0.toNat * w0.toNat + w1.toNat * w1.toNat + w2.toNat * w2.toNat + w3.toNat * w3.toNat
  let w : Nat → Nat := fun | 0 => w0.toNat | 1 => w1.toNat | 2 => w2.toNat | _ => w3.toNat
  let a : Nat → Nat → Nat := fun i p => if p < i then D else 0
  have hcomp : IsComplementaryMatrix 4 D a :=
    ⟨fun i _ => ite_eq_right (Nat.lt_irrefl i), fun i j _ _ hne => by
      dsimp only [a]
      cases Nat.lt_or_ge j i with
      | inl hlt => rw [ite_eq_left hlt, ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt hlt)), Nat.add_zero]
      | inr hge => rw [ite_eq_right (Nat.not_lt_of_ge hge), ite_eq_left (Nat.lt_of_le_of_ne hge hne), Nat.zero_add]⟩
  have hAlg : (sumQNat + sumQNat) + D * sumSqNat = D * (S * S) := by
    have htd := tournament_drift_exact 4 D a w hcomp
    have hQ : sumRange 4 (fun p => sumRange 4 fun i => w p * w i * a i p) = sumQNat := by
      change ((((0 + (0 + w0.toNat * w0.toNat * 0 + w0.toNat * w1.toNat * D + w0.toNat * w2.toNat * D + w0.toNat * w3.toNat * D)) +
                (0 + w1.toNat * w0.toNat * 0 + w1.toNat * w1.toNat * 0 + w1.toNat * w2.toNat * D + w1.toNat * w3.toNat * D)) +
                (0 + w2.toNat * w0.toNat * 0 + w2.toNat * w1.toNat * 0 + w2.toNat * w2.toNat * 0 + w2.toNat * w3.toNat * D)) +
                (0 + w3.toNat * w0.toNat * 0 + w3.toNat * w1.toNat * 0 + w3.toNat * w2.toNat * 0 + w3.toNat * w3.toNat * 0)) = _
      (repeat rw [Nat.mul_zero]); (repeat rw [Nat.zero_add]); rw [Nat.add_zero, ← Nat.add_assoc]
    have hW : sumRange 4 w = S := by change 0 + w0.toNat + w1.toNat + w2.toNat + w3.toNat = S; rw [Nat.zero_add]
    have hW2 : sumRange 4 (fun i => w i * w i) = sumSqNat := by
      change 0 + w0.toNat * w0.toNat + w1.toNat * w1.toNat + w2.toNat * w2.toNat + w3.toNat * w3.toNat = _; rw [Nat.zero_add]
    rw [hQ, hW, hW2, Nat.two_mul] at htd; exact htd
  have hS2_lt : S * S < W64 := lt_W64_mul_l hd (Nat.mul_comm D (S * S) ▸ hBound)
  have hS_lt : S < W64 := match S, hS2_lt with | 0, _ => Nat.succ_pos _ | S' + 1, h => lt_W64_mul_l (Nat.succ_pos S') h
  have hQtotal := lt_W64_add_l (hAlg.symm ▸ hBound); have hSqtotal := lt_W64_add_r (hAlg.symm ▸ hBound)
  have hSumQ_lt := lt_W64_add_l hQtotal; have hSq_lt := lt_W64_mul_l hd (Nat.mul_comm D _ ▸ hSqtotal)
  have pair : ∀ {wi wj aij aji : UInt64}, aij.toNat + aji.toNat = D → wi.toNat * wj.toNat * D < W64 →
      (wi * wj * (aij + aji)).toNat = wi.toNat * wj.toNat * D := fun hsum hlt =>
    u64_mul_chain (u64_mul_chain rfl rfl (lt_W64_mul_l hd hlt))
      ((u64_add_chain rfl rfl (hsum.symm ▸ d.toBitVec.isLt)).trans hsum) hlt
  have p5_lt := lt_W64_add_l hSumQ_lt; have p4_lt := lt_W64_add_l p5_lt
  have p3_lt := lt_W64_add_l p4_lt; have p2_lt := lt_W64_add_l p3_lt
  have e_sumQ := u64_add_chain (u64_add_chain (u64_add_chain (u64_add_chain (u64_add_chain
    (pair h01 (lt_W64_add_l p2_lt)) (pair h02 (lt_W64_add_r p2_lt)) p2_lt)
    (pair h03 (lt_W64_add_r p3_lt)) p3_lt) (pair h12 (lt_W64_add_r p4_lt)) p4_lt)
    (pair h13 (lt_W64_add_r p5_lt)) p5_lt) (pair h23 (lt_W64_add_r hSumQ_lt)) hSumQ_lt
  have sq3_lt := lt_W64_add_l hSq_lt; have sq2_lt := lt_W64_add_l sq3_lt
  have e_dSq := u64_mul_chain rfl
    (u64_add4_chain (u64_mul_chain rfl rfl (lt_W64_add_l sq2_lt)) (u64_mul_chain rfl rfl (lt_W64_add_r sq2_lt))
      (u64_mul_chain rfl rfl (lt_W64_add_r sq3_lt)) (u64_mul_chain rfl rfl (lt_W64_add_r hSq_lt)) hSq_lt) hSqtotal
  have e_ws4 := u64_add4_chain (a := w0) (b := w1) (c := w2) (d := w3) rfl rfl rfl rfl hS_lt
  have e_rhs := u64_mul_chain rfl (u64_mul_chain e_ws4 e_ws4 hS2_lt) hBound
  have e_lhs := u64_add_chain (u64_add_chain e_sumQ e_sumQ hQtotal) e_dSq (hAlg.symm ▸ hBound)
  unfold driftIdentity4Check64; dsimp only
  exact u64Eq_of_toNat ((e_lhs.trans hAlg).trans e_rhs.symm)

/-! ### Multi-Round M3 -> M4 -> M7 Unboxed `UInt64` Horizon Kernel & Non-Overflow Bridge -/

def scalePow2Word64 (pow2T64 acc : UInt64) : UInt64 :=
  pow2T64 * acc

def verifyMarkovDecayHorizon64 (pow2T64 num64 den64 w064 : UInt64) : UInt64 :=
  if w064 * den64 < scalePow2Word64 pow2T64 num64 then 0 else 1

theorem m7_markov_decay_horizon64_sound
    (m D T : Nat) (hD : 0 < D) (a : Nat → Nat → Nat) (hcomp : IsComplementaryMatrix m D a)
    (w : Nat → Nat) (pow2T64 num64 den64 w064 : UInt64)
    (hPow : pow2T64.toNat = natPow 2 T)
    (hNum : num64.toNat = (expFinalWeight a m D T w).num)
    (hDen : den64.toNat = (expFinalWeight a m D T w).den)
    (hW0  : w064.toNat = sumRange m w)
    (hCap : w064.toNat * den64.toNat < W64) :
    (scalePow2Word64 pow2T64 num64).toNat = natPow 2 T * (expFinalWeight a m D T w).num ∧
    verifyMarkovDecayHorizon64 pow2T64 num64 den64 w064 = 1 := by
  have hm4 : natPow 2 T * (expFinalWeight a m D T w).num ≤ sumRange m w * (expFinalWeight a m D T w).den := by
    have h := tournament_expected_weight_decay m D hD a hcomp T w
    change (natPow 2 T * (expFinalWeight a m D T w).num) * 1 ≤ sumRange m w * (expFinalWeight a m D T w).den at h
    rw [Nat.mul_one] at h; exact h
  have hExact : (scalePow2Word64 pow2T64 num64).toNat = natPow 2 T * (expFinalWeight a m D T w).num :=
    u64_mul_chain hPow hNum (Nat.lt_of_le_of_lt hm4 (hW0 ▸ hDen ▸ hCap))
  refine ⟨hExact, ?_⟩
  unfold verifyMarkovDecayHorizon64
  have hNotLt : ¬ (w064 * den64 < scalePow2Word64 pow2T64 num64) :=
    fun (hlt : (w064 * den64).toNat < (scalePow2Word64 pow2T64 num64).toNat) =>
      Nat.not_le_of_gt (by rw [u64_mul_chain rfl rfl hCap, hW0, hDen, hExact] at hlt; exact hlt) hm4
  exact ite_eq_right hNotLt

/-! ## 8. Pillar 6: Exact Decision-Tree Cost of Unique Search (Classical Linear Query Lower Bound) -/

theorem sumRange_add_fn : (n : Nat) → (f g : Nat → Nat) →
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g
  | 0, _, _ => rfl
  | n + 1, f, g => (congrArg (· + (f n + g n)) (sumRange_add_fn n f g)).trans
      (Nat.add_add_add_comm (sumRange n f) (sumRange n g) (f n) (g n))

theorem sumRange_mono : (n : Nat) → {f g : Nat → Nat} →
    (∀ i, i < n → f i ≤ g i) → sumRange n f ≤ sumRange n g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, _, _, h =>
    Nat.add_le_add (sumRange_mono n fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

theorem sumRange_swap : (m n : Nat) → (f : Nat → Nat → Nat) →
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j))
  | 0, n, _ => ((sumRange_const 0 n).trans (Nat.mul_zero n)).symm
  | m + 1, n, f => (congrArg (· + sumRange n (fun j => f m j)) (sumRange_swap m n f)).trans
      (sumRange_add_fn n (fun j => sumRange m (fun i => f i j)) (fun j => f m j)).symm

/-- Bit `q` of input `u`: inputs `u < n` are the one-hot strings `e_u`, input `u = n` is the
    all-zero string. -/
def searchBit (u q : Nat) : Bool := natEq u q

/-- `OR` of the input: `true` exactly on the one-hot strings `u ≠ n`. -/
def searchTgt (n u : Nat) : Bool := boolNot (natEq u n)

/-- Hard distribution: weight `n` on the all-zero string and weight `1` on each one-hot string. -/
def searchW (n u : Nat) : Nat := condVal (natEq u n) n 1

def hotCount (n : Nat) (m : Nat → Bool) : Nat := sumRange n (fun u => condVal (m u) 1 0)

def zeroWeight (n : Nat) (m : Nat → Bool) : Nat := condVal (m n) n 0

theorem searchLeafTrue (n : Nat) (m : Nat → Bool) :
    maskWeight (n + 1) (searchW n) (maskAnd m (fun u => boolEq (searchTgt n u) true)) = hotCount n m := by
  dsimp only [maskWeight, sumRange]
  refine (congr2 Nat.add (sumRange_congr n fun u hu => ?_) ?_).trans (Nat.add_zero (hotCount n m))
  · dsimp only [maskAnd, searchTgt, searchW]
    rw [natEq_false_of_ne (Nat.ne_of_lt hu)]
    cases m u <;> rfl
  · dsimp only [maskAnd, searchTgt]
    rw [natEq_refl n]
    cases m n <;> rfl

theorem searchLeafFalse (n : Nat) (m : Nat → Bool) :
    maskWeight (n + 1) (searchW n) (maskAnd m (fun u => boolEq (searchTgt n u) false)) = zeroWeight n m := by
  dsimp only [maskWeight, sumRange]
  refine (congr2 Nat.add ((sumRange_congr n fun u hu => ?_).trans
    ((sumRange_const 0 n).trans (Nat.mul_zero n))) ?_).trans (Nat.zero_add (zeroWeight n m))
  · dsimp only [maskAnd, searchTgt]
    rw [natEq_false_of_ne (Nat.ne_of_lt hu)]
    cases m u <;> rfl
  · dsimp only [maskAnd, searchTgt, searchW, zeroWeight]
    rw [natEq_refl n]
    cases m n <;> rfl

theorem zeroWeight_branch0 {n q : Nat} (hq : q < n) (m : Nat → Bool) :
    zeroWeight n (maskAnd m (fun u => boolNot (searchBit u q))) = zeroWeight n m := by
  dsimp only [zeroWeight, maskAnd, searchBit]
  rw [natEq_false_of_ne (Nat.ne_of_gt hq)]
  cases m n <;> rfl

theorem zeroWeight_branch1 {n q : Nat} (hq : q < n) (m : Nat → Bool) :
    zeroWeight n (maskAnd m (fun u => searchBit u q)) = 0 := by
  dsimp only [zeroWeight, maskAnd, searchBit]
  rw [natEq_false_of_ne (Nat.ne_of_gt hq)]
  cases m n <;> rfl

theorem hotCount_split (n q : Nat) (m : Nat → Bool) :
    hotCount n (maskAnd m (fun u => boolNot (searchBit u q))) +
    hotCount n (maskAnd m (fun u => searchBit u q)) = hotCount n m :=
  (sumRange_add_fn n _ _).symm.trans (sumRange_congr n fun u _ => by
    dsimp only [maskAnd]
    cases m u <;> cases searchBit u q <;> rfl)

theorem hotCount_branch1 {n q : Nat} (hq : q < n) (m : Nat → Bool) :
    hotCount n (maskAnd m (fun u => searchBit u q)) = condVal (m q) 1 0 := by
  have h1 : hotCount n (maskAnd m (fun u => searchBit u q)) =
      sumRange n (fun u => condVal (natEq u q) (condVal (m u) 1 0) 0) :=
    sumRange_congr n fun u _ => by
      dsimp only [maskAnd, searchBit]
      cases m u <;> cases natEq u q <;> rfl
  have h2 : sumRangeR natSemiring n (fun u => condVal (natEq u q) (condVal (m u) 1 0) 0) =
      condVal (m q) 1 0 :=
    sumRangeR_single_diag natSemiring n (fun u => condVal (m u) 1 0) q hq
  exact h1.trans ((sumRangeR_nat_eq n _).symm.trans h2)

theorem condVal_le_one (b : Bool) : condVal b 1 0 ≤ 1 := by
  cases b
  · exact Nat.zero_le 1
  · exact Nat.le_refl 1

/-- Invariant of every decision tree with at most `b` queries on a sub-population `m`:
    the correct weight is at most the total weight, and it is either at most the number of
    one-hot strings left, or at most the all-zero weight plus the number of queries. -/
theorem search_tree_invariant (n : Nat) : (b : Nat) → (t : SingleTree) → (m : Nat → Bool) →
    SingleWithin n b t →
    singleCorrectWeight (n + 1) (searchW n) searchBit (searchTgt n) m t ≤ hotCount n m + zeroWeight n m ∧
    (singleCorrectWeight (n + 1) (searchW n) searchBit (searchTgt n) m t ≤ hotCount n m ∨
     singleCorrectWeight (n + 1) (searchW n) searchBit (searchTgt n) m t ≤ zeroWeight n m + b)
  | b, SingleTree.leaf g, m, _ => by
    cases g with
    | false =>
      have h : singleCorrectWeight (n + 1) (searchW n) searchBit (searchTgt n) m (SingleTree.leaf false) =
          zeroWeight n m := searchLeafFalse n m
      rw [h]
      exact ⟨Nat.le_add_left _ _, Or.inr (Nat.le_add_right _ _)⟩
    | true =>
      have h : singleCorrectWeight (n + 1) (searchW n) searchBit (searchTgt n) m (SingleTree.leaf true) =
          hotCount n m := searchLeafTrue n m
      rw [h]
      exact ⟨Nat.le_add_right _ _, Or.inl (Nat.le_refl _)⟩
  | 0, SingleTree.query _ _ _, _, h => False.elim h
  | b + 1, SingleTree.query q t0 t1, m, ⟨hq, h0, h1⟩ => by
    have i0 := search_tree_invariant n b t0 (maskAnd m (fun u => boolNot (searchBit u q))) h0
    have i1 := search_tree_invariant n b t1 (maskAnd m (fun u => searchBit u q)) h1
    rw [zeroWeight_branch0 hq m] at i0
    rw [zeroWeight_branch1 hq m] at i1
    have hsplit := hotCount_split n q m
    have hH1 : hotCount n (maskAnd m (fun u => searchBit u q)) ≤ 1 :=
      (hotCount_branch1 hq m).symm ▸ condVal_le_one (m q)
    refine ⟨?_, ?_⟩
    · exact Nat.le_trans (Nat.add_le_add i0.1 i1.1)
        (Nat.le_of_eq ((Nat.add_right_comm _ _ _).trans (congrArg (· + zeroWeight n m) hsplit)))
    · cases i0.2 with
      | inl hA => exact Or.inl (hsplit ▸ Nat.add_le_add hA i1.1)
      | inr hB => exact Or.inr (Nat.le_trans (Nat.add_le_add hB i1.1) (Nat.add_le_add_left hH1 _))

theorem hotCount_full (n : Nat) : hotCount n (fun _ => true) = n :=
  (sumRange_const 1 n).trans (Nat.mul_one n)

/-- **Distributional decision-tree bound for unique search.** Under the hard distribution
    (weight `n` on the all-zero string, weight `1` on each of the `n` one-hot strings), every
    decision tree with at most `L` queries is correct on weight at most `n + L` out of `2 n`. -/
theorem search_tree_correct_weight_le (n L : Nat) (t : SingleTree) (ht : SingleWithin n L t) :
    singleCorrectWeight (n + 1) (searchW n) searchBit (searchTgt n) (fun _ => true) t ≤ n + L := by
  have h := (search_tree_invariant n L t (fun _ => true) ht).2
  rw [hotCount_full] at h
  cases h with
  | inl hA => exact Nat.le_trans hA (Nat.le_add_right n L)
  | inr hB => exact hB

/-- Query positions `k - 1, ..., 0` in turn; answer `true` at the first hit and `false` otherwise. -/
def searchChain : Nat → SingleTree
  | 0 => SingleTree.leaf false
  | k + 1 => SingleTree.query k (searchChain k) (SingleTree.leaf true)

theorem singleWithin_leaf (numQ b : Nat) (g : Bool) : SingleWithin numQ b (SingleTree.leaf g) := by
  cases b <;> exact True.intro

theorem searchChain_within (n : Nat) : (k : Nat) → k ≤ n → SingleWithin n k (searchChain k)
  | 0, _ => True.intro
  | k + 1, h => ⟨h, searchChain_within n k (Nat.le_of_succ_le h), singleWithin_leaf n k true⟩

theorem maskAnd_true {m c : Nat → Bool} {u : Nat} (h1 : m u = true) (h2 : c u = true) :
    maskAnd m c u = true := by
  unfold maskAnd
  rw [h1]
  exact h2

theorem searchChain_weight (n : Nat) : (k : Nat) → k ≤ n → (m : Nat → Bool) → m n = true →
    (∀ u, u < k → m u = true) →
    singleCorrectWeight (n + 1) (searchW n) searchBit (searchTgt n) m (searchChain k) = n + k
  | 0, _, m, hn, _ => by
    have h : singleCorrectWeight (n + 1) (searchW n) searchBit (searchTgt n) m (searchChain 0) =
        zeroWeight n m := searchLeafFalse n m
    exact h.trans (congrArg (fun b => condVal b n 0) hn)
  | k + 1, hk, m, hn, hall => by
    have hq : k < n := hk
    have ih := searchChain_weight n k (Nat.le_of_succ_le hk)
      (maskAnd m (fun u => boolNot (searchBit u k)))
      (maskAnd_true hn (congrArg boolNot (natEq_false_of_ne (Nat.ne_of_gt hq))))
      (fun u hu => maskAnd_true (hall u (Nat.lt_succ_of_lt hu))
        (congrArg boolNot (natEq_false_of_ne (Nat.ne_of_lt hu))))
    have h1 : singleCorrectWeight (n + 1) (searchW n) searchBit (searchTgt n)
        (maskAnd m (fun u => searchBit u k)) (SingleTree.leaf true) = 1 :=
      ((searchLeafTrue n (maskAnd m (fun u => searchBit u k))).trans (hotCount_branch1 hq m)).trans
        (congrArg (fun b => condVal b 1 0) (hall k (Nat.lt_succ_self k)))
    show _ = (n + k) + 1
    exact congr2 Nat.add ih h1

theorem search_bellmanVal_le (n L : Nat) :
    bellmanVal (n + 1) n (searchW n) searchBit (searchTgt n) L (fun _ => true) ≤ n + L :=
  (bellmanVal_iff_single_bound (n + 1) n L (n + L) (searchW n) searchBit (searchTgt n) (fun _ => true)).1
    (fun t ht => search_tree_correct_weight_le n L t ht)

/-- **Exact optimal value (sharpness).** With `L ≤ n` queries the best decision tree is correct on
    weight exactly `n + L`: the bound of `search_tree_correct_weight_le` is attained by `searchChain L`. -/
theorem search_bellmanVal_eq (n L : Nat) (hL : L ≤ n) :
    bellmanVal (n + 1) n (searchW n) searchBit (searchTgt n) L (fun _ => true) = n + L :=
  Nat.le_antisymm (search_bellmanVal_le n L)
    (searchChain_weight n L hL (fun _ => true) rfl (fun _ _ => rfl) ▸
      singleCorrectWeight_le_bellman (n + 1) n (searchW n) searchBit (searchTgt n) L (searchChain L)
        (fun _ => true) (searchChain_within n L hL))

theorem two_thirds_arith (n L : Nat) : 2 * (n + n) ≤ 3 * (n + L) ↔ n ≤ 3 * L := by
  have e1 : 2 * (n + n) = (n + n + n) + n := (Nat.two_mul (n + n)).trans (Nat.add_assoc (n + n) n n).symm
  have e2 : 3 * (n + L) = (n + n + n) + 3 * L := by
    rw [Nat.mul_add, Nat.succ_mul 2 n, Nat.two_mul]
  rw [e1, e2]
  exact ⟨fun h => natLeOfAddLeAddLeft (n + n + n) n (3 * L) h, fun h => Nat.add_le_add_left h (n + n + n)⟩

/-- **Two-thirds threshold (necessary and sufficient).** For `L ≤ n`, some decision tree with `L`
    queries is correct on at least `2/3` of the total weight `2 n` exactly when `n ≤ 3 L`. -/
theorem search_two_thirds_iff (n L : Nat) (hL : L ≤ n) :
    2 * (n + n) ≤ 3 * bellmanVal (n + 1) n (searchW n) searchBit (searchTgt n) L (fun _ => true) ↔
    n ≤ 3 * L := by
  rw [search_bellmanVal_eq n L hL]
  exact two_thirds_arith n L

/-- The answer of a decision tree on input `u`. -/
def singleRun (qb : Nat → Nat → Bool) (u : Nat) : SingleTree → Bool
  | SingleTree.leaf g => g
  | SingleTree.query q t0 t1 => condVal (qb u q) (singleRun qb u t1) (singleRun qb u t0)

theorem boolWeight_eq (c : Bool) (x : Nat) :
    (match c with | false => 0 | true => x) = x * condVal c 1 0 := by
  cases c
  · rfl
  · exact (Nat.mul_one x).symm

/-- The correct weight of a tree is the weight of the inputs on which its answer is correct. -/
theorem singleCorrectWeight_eq_run (dom : Nat) (w : Nat → Nat) (qb : Nat → Nat → Bool)
    (tgt : Nat → Bool) : (t : SingleTree) → (mask : Nat → Bool) →
    singleCorrectWeight dom w qb tgt mask t =
    maskWeight dom w (maskAnd mask (fun u => boolEq (tgt u) (singleRun qb u t)))
  | SingleTree.leaf _, _ => rfl
  | SingleTree.query q t0 t1, mask =>
    (congr2 Nat.add
      (singleCorrectWeight_eq_run dom w qb tgt t0 (maskAnd mask (fun u => boolNot (qb u q))))
      (singleCorrectWeight_eq_run dom w qb tgt t1 (maskAnd mask (fun u => qb u q)))).trans
    ((sumRange_add_fn dom _ _).symm.trans (sumRange_congr dom fun u _ => by
      dsimp only [maskAnd, boolNot, singleRun, condVal]
      cases mask u <;> cases qb u q <;> first | rfl | exact Nat.zero_add _))

/-- Averaging identity behind the easy direction of Yao's principle: the total correct weight of
    `k` trees equals the weighted number of (tree, input) pairs answered correctly. -/
theorem mixture_correct_weight (dom : Nat) (w : Nat → Nat) (qb : Nat → Nat → Bool)
    (tgt : Nat → Bool) (k : Nat) (ts : Nat → SingleTree) :
    sumRange k (fun i => singleCorrectWeight dom w qb tgt (fun _ => true) (ts i)) =
    sumRange dom (fun u => w u *
      sumRange k (fun i => condVal (boolEq (tgt u) (singleRun qb u (ts i))) 1 0)) :=
  (sumRange_congr k fun i _ =>
    (singleCorrectWeight_eq_run dom w qb tgt (ts i) (fun _ => true)).trans
      (sumRange_congr dom fun u _ =>
        boolWeight_eq (boolEq (tgt u) (singleRun qb u (ts i))) (w u))).trans
  ((sumRange_swap k dom _).trans (sumRange_congr dom fun u _ => (sumRange_mul_left (w u) k _).symm))

theorem searchW_total (n : Nat) : sumRange (n + 1) (searchW n) = n + n :=
  congr2 Nat.add
    ((sumRange_congr n fun _ hu =>
        congrArg (fun b => condVal b n 1) (natEq_false_of_ne (Nat.ne_of_lt hu))).trans
      ((sumRange_const 1 n).trans (Nat.mul_one n)))
    (congrArg (fun b => condVal b n 1) (natEq_refl n))

/-- **Randomized query lower bound for unique search (classical side of the Grover separation).**
    Let a randomized algorithm be a uniform mixture of `k` deterministic decision trees (repetition
    allowed), each with at most `L` queries to an `n`-bit input promised to be all-zero or one-hot.
    If on every such input at least `2/3` of the trees decide `OR` correctly, then `n ≤ 3 L`. -/
theorem search_randomized_query_lower_bound (n L k : Nat) (hk : 0 < k) (ts : Nat → SingleTree)
    (hdepth : ∀ i, i < k → SingleWithin n L (ts i))
    (hcorrect : ∀ u, u < n + 1 →
      2 * k ≤ 3 * sumRange k (fun i => condVal (boolEq (searchTgt n u) (singleRun searchBit u (ts i))) 1 0)) :
    n ≤ 3 * L := by
  have hup : sumRange k (fun i =>
      singleCorrectWeight (n + 1) (searchW n) searchBit (searchTgt n) (fun _ => true) (ts i)) ≤ k * (n + L) :=
    Nat.le_trans (sumRange_mono k fun i hi => search_tree_correct_weight_le n L (ts i) (hdepth i hi))
      (Nat.le_of_eq (sumRange_const (n + L) k))
  have hlow : (2 * k) * (n + n) ≤ 3 * sumRange k (fun i =>
      singleCorrectWeight (n + 1) (searchW n) searchBit (searchTgt n) (fun _ => true) (ts i)) := by
    rw [mixture_correct_weight, sumRange_mul_left 3, ← searchW_total n, sumRange_mul_left (2 * k)]
    exact sumRange_mono (n + 1) fun u hu => by
      rw [Nat.mul_comm (2 * k) (searchW n u), ← mulLeftComm (searchW n u) 3]
      exact Nat.mul_le_mul_left (searchW n u) (hcorrect u hu)
  have h := Nat.le_trans hlow (Nat.mul_le_mul_left 3 hup)
  rw [Nat.mul_comm 2 k, natMulAssoc k 2 (n + n), mulLeftComm 3 k (n + L)] at h
  exact (two_thirds_arith n L).1 (Nat.le_of_mul_le_mul_left h hk)

end OpenAiQuarticQuery
