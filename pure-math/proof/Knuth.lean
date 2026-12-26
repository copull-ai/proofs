set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option autoImplicit false

/-
Copyright (c) 2026 Natsuki Yamaguchi
Canonical website: https://copull.ai
Canonical repository: https://github.com/copull-ai/proofs
SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application.

# Complete Necessary and Sufficient Classification of Knuth's Directed 3D Torus Problem (2026).
Proves that for every modulus `m ≥ 2`, the directed 3D torus `(Z / m Z)³` decomposes into three
arc-disjoint directed Hamiltonian cycles if and only if `3 ≤ m`:
  - `m = 2`: impossibility (`cube_hamiltonian_arc_decomposition_impossible_m2`),
  - odd `m = 2k + 1 ≥ 3`: explicit layer-fiber odometer construction,
  - even `m = 2k ≥ 4`: explicit low-layer odd-sign staircase + Kempe splice odometer construction,
  - division-free unboxed `UInt64` router kernel `torusStep64` with soundness for all `3 ≤ m < 2^20`.

Status: the classification is a solved problem and earlier formal proofs of its three parts exist
(see the repository README for references). This file is an independent zero-import, zero-axiom
formalization that states the result with its own definitions (`IsDirectedHamiltonianCycle`,
`HasThreeHamiltonianCycles`); no equivalence with other formal statements is proved here.
-/

namespace Crystal.KnuthCycles

/-! ## 0. Zero-Axiom Natural-Number & Modular Arithmetic Micro-Library -/

private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.mul_succ, ih, Nat.mul_succ, Nat.mul_succ, Nat.add_assoc, Nat.add_assoc]
    exact congrArg (a * c + ·) (by rw [← Nat.add_assoc (b * c) a b, Nat.add_comm (b * c) a, Nat.add_assoc])

private theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ, Nat.mul_add]

private theorem nat_add_left_cancel {a b c : Nat} (h : a + b = a + c) : b = c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ a ih => rw [Nat.succ_add, Nat.succ_add] at h; exact ih (Nat.succ.inj h)

private theorem nat_add_right_cancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  rw [Nat.add_comm a c, Nat.add_comm b c] at h
  exact nat_add_left_cancel h

private theorem nat_le_of_add_le_add_left {a b c : Nat} (h : a + b ≤ a + c) : b ≤ c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ a ih => rw [Nat.succ_add, Nat.succ_add] at h; exact ih (Nat.le_of_succ_le_succ h)

private theorem nat_le_of_add_le_add_right {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  rw [Nat.add_comm a c, Nat.add_comm b c] at h
  exact nat_le_of_add_le_add_left h

private theorem nat_add_le_add_left {a b : Nat} (h : a ≤ b) (c : Nat) : c + a ≤ c + b := by
  induction c with
  | zero => rw [Nat.zero_add, Nat.zero_add]; exact h
  | succ c ih => rw [Nat.succ_add, Nat.succ_add]; exact Nat.succ_le_succ ih

private theorem nat_add_le_add_right {a b : Nat} (h : a ≤ b) (c : Nat) : a + c ≤ b + c := by
  rw [Nat.add_comm a c, Nat.add_comm b c]; exact nat_add_le_add_left h c

private theorem nat_add_lt_add_left {a b : Nat} (h : a < b) (c : Nat) : c + a < c + b := by
  have h1 := nat_add_le_add_left h c
  rw [Nat.add_succ] at h1
  exact h1

private theorem nat_add_lt_add_right {a b : Nat} (h : a < b) (c : Nat) : a + c < b + c := by
  rw [Nat.add_comm a c, Nat.add_comm b c]; exact nat_add_lt_add_left h c

private theorem nat_mul_le_mul_right {a b : Nat} (h : a ≤ b) (c : Nat) : a * c ≤ b * c := by
  induction c with
  | zero => exact Nat.le_refl 0
  | succ c ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    exact Nat.le_trans (nat_add_le_add_right ih a) (nat_add_le_add_left h (b * c))

private theorem nat_mul_lt_mul_right {a b c : Nat} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  have h1 : (a + 1) * c ≤ b * c := nat_mul_le_mul_right h c
  rw [nat_add_mul, Nat.one_mul] at h1
  exact Nat.lt_of_lt_of_le (nat_add_lt_add_left hc (a * c)) h1

private theorem nat_add_sub_cancel (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, Nat.succ_sub_succ]; exact ih

private theorem nat_succ_sub {m b : Nat} (h : b ≤ m) : m + 1 - b = (m - b) + 1 := by
  induction b generalizing m with
  | zero => rfl
  | succ k ihk =>
    cases m with
    | zero => exact False.elim (Nat.not_lt_zero k h)
    | succ m' => rw [Nat.succ_sub_succ, Nat.succ_sub_succ]; exact ihk (Nat.le_of_succ_le_succ h)

private theorem nat_sub_add_cancel {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  induction h with
  | refl =>
    have hs : b - b = 0 := by
      induction b with
      | zero => rfl
      | succ k ih => rw [Nat.succ_sub_succ]; exact ih
    rw [hs, Nat.zero_add]
  | @step m hbm ih => rw [nat_succ_sub hbm, Nat.succ_add, ih]

private theorem nat_sub_self (a : Nat) : a - a = 0 := by
  have h := nat_add_sub_cancel 0 a
  rw [Nat.zero_add] at h
  exact h

private theorem nat_sub_eq_of_eq_add {a b c : Nat} (h : a = b + c) : a - c = b := by
  rw [h, nat_add_sub_cancel]

private theorem nat_add_sub_assoc {a b c : Nat} (h : c ≤ b) : a + b - c = a + (b - c) :=
  nat_sub_eq_of_eq_add (by rw [Nat.add_assoc, nat_sub_add_cancel h])

private theorem nat_sub_lt_of_lt {a b c : Nat} (hle : b ≤ a) (hlt : a < b + c) : a - b < c := by
  have h1 : (a - b) + 1 + b ≤ c + b := by
    rw [Nat.add_assoc, Nat.add_comm 1 b, ← Nat.add_assoc, nat_sub_add_cancel hle, Nat.add_comm c b]
    exact hlt
  exact nat_le_of_add_le_add_right h1

private theorem nat_lt_sub_of_add_lt {a b c : Nat} (h : a + b < c) : a < c - b := by
  have hle : b ≤ c := Nat.le_trans (Nat.le_add_left b a) (Nat.le_of_lt h)
  have h1 : (a + 1) + b ≤ (c - b) + b := by
    rw [nat_sub_add_cancel hle, Nat.add_assoc, Nat.add_comm 1 b, ← Nat.add_assoc]
    exact h
  exact nat_le_of_add_le_add_right h1

private theorem nat_sub_le_sub_right {a b : Nat} (h : a ≤ b) (c : Nat) : a - c ≤ b - c := by
  induction c with
  | zero => exact h
  | succ c ih => exact Nat.pred_le_pred ih

private theorem nat_le_sub_of_add_le {a b c : Nat} (h : a + b ≤ c) : a ≤ c - b := by
  have h1 := nat_sub_le_sub_right h b
  rw [nat_add_sub_cancel] at h1
  exact h1

private theorem iteTrue0 {α : Type} {p : Prop} [Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := by
  cases ‹Decidable p› with
  | isTrue _ => rfl
  | isFalse hnp => exact False.elim (hnp hp)

private theorem iteFalse0 {α : Type} {p : Prop} [Decidable p] {a b : α} (hnp : ¬ p) :
    (if p then a else b) = b := by
  cases ‹Decidable p› with
  | isTrue hp => exact False.elim (hnp hp)
  | isFalse _ => rfl

private theorem modSmall {x m : Nat} (h : x < m) : x % m = x := by
  cases x with
  | zero => rfl
  | succ x =>
    change (if m ≤ x + 1 then _ else _) = _
    split
    next k => exact False.elim (Nat.not_le_of_gt h k)
    next => rfl

private theorem nat_sub_1_lt {m : Nat} (hm : 0 < m) : m - 1 < m := by
  cases m with
  | zero => exact False.elim (Nat.not_lt_zero 0 hm)
  | succ m' => exact Nat.lt_succ_self m'

private theorem nat_sub_2_lt {m : Nat} (hm : 0 < m) : m - 2 < m :=
  Nat.lt_of_le_of_lt (Nat.sub_le (m - 1) 1) (nat_sub_1_lt hm)

private theorem nat_sub_2_add_1 {m : Nat} (hm : 2 ≤ m) : m - 2 + 1 = m - 1 := by
  have h1 : m - 2 + 1 + 1 = m - 1 + 1 := by
    rw [Nat.add_assoc, nat_sub_add_cancel hm, nat_sub_add_cancel (Nat.lt_of_lt_of_le (by decide) hm)]
  exact Nat.succ.inj h1

private theorem nat_sub_3_add_2 {m : Nat} (hm : 3 ≤ m) : m - 3 + 2 = m - 1 := by
  have h1 : m - 3 + 2 + 1 = m - 1 + 1 := by
    rw [Nat.add_assoc, nat_sub_add_cancel hm, nat_sub_add_cancel (Nat.lt_of_lt_of_le (by decide) hm)]
  exact Nat.succ.inj h1

private theorem modCore_go_fuel (y : Nat) (hy : 0 < y) :
    ∀ (f1 f2 x : Nat) (h1 : x < f1) (h2 : x < f2),
      Nat.modCore.go y hy f1 x h1 = Nat.modCore.go y hy f2 x h2
  | 0, _, _, h1, _ => False.elim (Nat.not_lt_zero _ h1)
  | _, 0, _, _, h2 => False.elim (Nat.not_lt_zero _ h2)
  | f1 + 1, f2 + 1, x, h1, h2 => by
    unfold Nat.modCore.go
    split
    · exact modCore_go_fuel y hy f1 f2 (x - y) _ _
    · rfl

private theorem modCore_go_eq_mod (y : Nat) (hy : 0 < y) (f x : Nat) (h : x < f) :
    Nat.modCore.go y hy f x h = x % y := by
  cases x with
  | zero =>
    cases f with
    | zero => exact False.elim (Nat.not_lt_zero 0 h)
    | succ f =>
      unfold Nat.modCore.go
      split
      · next hle => exact False.elim (Nat.not_le_of_gt hy hle)
      · rfl
  | succ z =>
    change Nat.modCore.go y hy f (z + 1) h = if y ≤ z + 1 then Nat.modCore (z + 1) y else z + 1
    split
    · next hle =>
      unfold Nat.modCore
      split
      · exact modCore_go_fuel y hy f (z + 2) (z + 1) h (Nat.lt_succ_self _)
      · next hno => exact False.elim (hno hy)
    · next hno =>
      cases f with
      | zero => exact False.elim (Nat.not_lt_zero _ h)
      | succ f =>
        unfold Nat.modCore.go
        split
        · next hle => exact False.elim (hno hle)
        · rfl

private theorem modStep {x m : Nat} (hm : 0 < m) (h : m ≤ x) : x % m = (x - m) % m := by
  cases x with
  | zero => exact False.elim (Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le hm h))
  | succ x =>
    have hL : (x + 1) % m = Nat.modCore (x + 1) m := by
      change (if m ≤ x + 1 then Nat.modCore (x + 1) m else x + 1) = _
      split
      · rfl
      · next hno => exact False.elim (hno h)
    rw [hL]
    unfold Nat.modCore
    split
    · unfold Nat.modCore.go
      split
      · exact modCore_go_eq_mod m hm (x + 1) (x + 1 - m) _
      · next hno => exact False.elim (hno h)
    · next hno => exact False.elim (hno hm)

private theorem mod_add_right (a m : Nat) (hm : 0 < m) : (a + m) % m = a % m := by
  rw [modStep hm (Nat.le_add_left m a), nat_add_sub_cancel]

private theorem mod_add_left (a m : Nat) (hm : 0 < m) : (m + a) % m = a % m := by
  rw [Nat.add_comm, mod_add_right a m hm]

private theorem mod_self_zero (m : Nat) (hm : 0 < m) : m % m = 0 := by
  rw [modStep hm (Nat.le_refl m), nat_sub_self]; rfl

private theorem mod_lt_of_pos (x m : Nat) (hm : 0 < m) : x % m < m := by
  induction x using Nat.strongRecOn with
  | ind n ih =>
    cases Nat.lt_or_ge n m with
    | inl hlt => rw [modSmall hlt]; exact hlt
    | inr hge =>
      rw [modStep hm hge]
      have hsub : n - m < n := by
        cases m with
        | zero => exact False.elim (Nat.not_lt_zero 0 hm)
        | succ m' =>
          cases n with
          | zero => exact False.elim (Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le hm hge))
          | succ n' => rw [Nat.succ_sub_succ]; exact Nat.lt_of_le_of_lt (Nat.sub_le n' m') (Nat.lt_succ_self n')
      exact ih (n - m) hsub

private theorem mod_add_mod_left (a b m : Nat) (hm : 0 < m) : (a % m + b) % m = (a + b) % m := by
  induction a using Nat.strongRecOn with
  | ind n ih =>
    cases Nat.lt_or_ge n m with
    | inl hlt => rw [modSmall hlt]
    | inr hge =>
      have hsub : n - m < n := by
        cases m with
        | zero => exact False.elim (Nat.not_lt_zero 0 hm)
        | succ m' =>
          cases n with
          | zero => exact False.elim (Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le hm hge))
          | succ n' => rw [Nat.succ_sub_succ]; exact Nat.lt_of_le_of_lt (Nat.sub_le n' m') (Nat.lt_succ_self n')
      rw [modStep hm hge, ih (n - m) hsub]
      have h2 : n + b = (n - m + b) + m := by
        rw [Nat.add_assoc, Nat.add_comm b m, ← Nat.add_assoc, nat_sub_add_cancel hge]
      rw [h2, mod_add_right _ m hm]

private theorem mod_add_mod_right (a b m : Nat) (hm : 0 < m) : (a + b % m) % m = (a + b) % m := by
  rw [Nat.add_comm a (b % m), mod_add_mod_left b a m hm, Nat.add_comm]

private theorem mod_mul_add (k a m : Nat) (hm : 0 < m) : (k * m + a) % m = a % m := by
  induction k with
  | zero => rw [Nat.zero_mul, Nat.zero_add]
  | succ k ih => rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm m a, ← Nat.add_assoc, mod_add_right _ m hm, ih]

private theorem mod_mul_zero (k m : Nat) (hm : 0 < m) : (k * m) % m = 0 := by
  have h := mod_mul_add k 0 m hm
  rw [Nat.add_zero] at h
  exact h

private theorem inc_mod_eq {m x : Nat} (hx : x < m) :
    (x + 1) % m = if x + 1 = m then 0 else x + 1 := by
  cases Nat.decEq (x + 1) m with
  | isTrue heq =>
    rw [iteTrue0 heq, heq]
    exact mod_self_zero m (Nat.lt_of_le_of_lt (Nat.zero_le x) hx)
  | isFalse hne =>
    rw [iteFalse0 hne]
    exact modSmall (Nat.lt_of_le_of_ne hx hne)

private theorem splitBoth {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => exact False.elim (Bool.noConfusion h)
  | true => exact ⟨rfl, h⟩

/-! ## 1. Baseline `m = 2` Binary Cube (`{0,1}³`) Definitions & Distilled Pure-Scalar Refutation -/

inductive Coord3 : Type where
  | c0 | c1 | c2

/-- The 8 vertices `000 .. 111` of the 3-dimensional binary cube `(ZMod 2)³`. -/
inductive Vertex2 : Type where
  | v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7

/-- Coordinate flip `bumpAt b v` toggling coordinate `b ∈ {c0, c1, c2}` in `(ZMod 2)³`. -/
def bumpAt : Coord3 → Vertex2 → Vertex2
  | .c0, .v0 => .v4 | .c0, .v1 => .v5 | .c0, .v2 => .v6 | .c0, .v3 => .v7
  | .c0, .v4 => .v0 | .c0, .v5 => .v1 | .c0, .v6 => .v2 | .c0, .v7 => .v3
  | .c1, .v0 => .v2 | .c1, .v1 => .v3 | .c1, .v2 => .v0 | .c1, .v3 => .v1
  | .c1, .v4 => .v6 | .c1, .v5 => .v7 | .c1, .v6 => .v4 | .c1, .v7 => .v5
  | .c2, .v0 => .v1 | .c2, .v1 => .v0 | .c2, .v2 => .v3 | .c2, .v3 => .v2
  | .c2, .v4 => .v5 | .c2, .v5 => .v4 | .c2, .v6 => .v7 | .c2, .v7 => .v6

def iterPerm (σ : Vertex2 → Vertex2) : Nat → Vertex2 → Vertex2
  | 0, v => v
  | k + 1, v => iterPerm σ k (σ v)

def IsDirectedHamiltonianCycle2 (σ : Vertex2 → Vertex2) : Prop :=
  (∀ v : Vertex2, ∃ b : Coord3, σ v = bumpAt b v) ∧
  iterPerm σ 8 .v0 = .v0 ∧
  (∀ w : Vertex2, ∃ k : Nat, k < 8 ∧ iterPerm σ k .v0 = w)

def HasHamiltonianArcDecomposition2 : Prop :=
  ∃ σ0 σ1 σ2 : Vertex2 → Vertex2,
    IsDirectedHamiltonianCycle2 σ0 ∧
    IsDirectedHamiltonianCycle2 σ1 ∧
    IsDirectedHamiltonianCycle2 σ2 ∧
    (∀ v : Vertex2, ∀ b : Coord3,
      σ0 v = bumpAt b v ∨ σ1 v = bumpAt b v ∨ σ2 v = bumpAt b v) ∧
    (∀ v : Vertex2, σ0 v ≠ σ1 v ∧ σ0 v ≠ σ2 v ∧ σ1 v ≠ σ2 v)

private inductive Fin4 : Type where
  | q0 | q1 | q2 | q3

private inductive Der4 : Type where
  | p0 | p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8

private def eVert : Fin4 → Vertex2
  | .q0 => .v0 | .q1 => .v3 | .q2 => .v5 | .q3 => .v6

private def oVert : Fin4 → Vertex2
  | .q0 => .v7 | .q1 => .v4 | .q2 => .v2 | .q3 => .v1

private def vIdx : Vertex2 → Fin4
  | .v0 => .q0 | .v3 => .q1 | .v5 => .q2 | .v6 => .q3
  | .v7 => .q0 | .v4 => .q1 | .v2 => .q2 | .v1 => .q3

private def vPar : Vertex2 → Bool
  | .v0 => false | .v3 => false | .v5 => false | .v6 => false
  | .v7 => true  | .v4 => true  | .v2 => true  | .v1 => true

private def applyDer : Der4 → Fin4 → Fin4
  | .p0, .q0 => .q1 | .p0, .q1 => .q0 | .p0, .q2 => .q3 | .p0, .q3 => .q2
  | .p1, .q0 => .q1 | .p1, .q1 => .q2 | .p1, .q2 => .q3 | .p1, .q3 => .q0
  | .p2, .q0 => .q1 | .p2, .q1 => .q3 | .p2, .q2 => .q0 | .p2, .q3 => .q2
  | .p3, .q0 => .q2 | .p3, .q1 => .q0 | .p3, .q2 => .q3 | .p3, .q3 => .q1
  | .p4, .q0 => .q2 | .p4, .q1 => .q3 | .p4, .q2 => .q0 | .p4, .q3 => .q1
  | .p5, .q0 => .q2 | .p5, .q1 => .q3 | .p5, .q2 => .q1 | .p5, .q3 => .q0
  | .p6, .q0 => .q3 | .p6, .q1 => .q0 | .p6, .q2 => .q1 | .p6, .q3 => .q2
  | .p7, .q0 => .q3 | .p7, .q1 => .q2 | .p7, .q2 => .q0 | .p7, .q3 => .q1
  | .p8, .q0 => .q3 | .p8, .q1 => .q2 | .p8, .q2 => .q1 | .p8, .q3 => .q0

private def derOdd : Der4 → Bool
  | .p0 => false | .p1 => true  | .p2 => true
  | .p3 => true  | .p4 => false | .p5 => true
  | .p6 => true  | .p7 => true  | .p8 => false

private def beq4 : Fin4 → Fin4 → Bool
  | .q0, .q0 => true | .q1, .q1 => true | .q2, .q2 => true | .q3, .q3 => true
  | _, _ => false

private def xorB : Bool → Bool → Bool
  | false, b => b
  | true, false => true
  | true, true => false

private def findDer4 (a0 a1 a2 a3 : Fin4) : Der4 :=
  match a0, a1, a2, a3 with
  | .q1, .q0, .q3, .q2 => .p0
  | .q1, .q2, .q3, .q0 => .p1
  | .q1, .q3, .q0, .q2 => .p2
  | .q2, .q0, .q3, .q1 => .p3
  | .q2, .q3, .q0, .q1 => .p4
  | .q2, .q3, .q1, .q0 => .p5
  | .q3, .q0, .q1, .q2 => .p6
  | .q3, .q2, .q0, .q1 => .p7
  | _, _, _, _ => .p8

private def is4CycB (dE dO : Der4) : Bool :=
  let g (q : Fin4) := applyDer dO (applyDer dE q)
  let x1 := g .q0
  let x2 := g x1
  let x3 := g x2
  let x4 := g x3
  beq4 x4 .q0 && (!beq4 x1 .q0) && (!beq4 x2 .q0) && (!beq4 x3 .q0)

private def disjDerB (d0 d1 d2 : Der4) : Bool :=
  (!beq4 (applyDer d0 .q0) (applyDer d1 .q0)) &&
  (!beq4 (applyDer d0 .q1) (applyDer d1 .q1)) &&
  (!beq4 (applyDer d0 .q2) (applyDer d1 .q2)) &&
  (!beq4 (applyDer d0 .q3) (applyDer d1 .q3)) &&
  (!beq4 (applyDer d0 .q0) (applyDer d2 .q0)) &&
  (!beq4 (applyDer d0 .q1) (applyDer d2 .q1)) &&
  (!beq4 (applyDer d0 .q2) (applyDer d2 .q2)) &&
  (!beq4 (applyDer d0 .q3) (applyDer d2 .q3)) &&
  (!beq4 (applyDer d1 .q0) (applyDer d2 .q0)) &&
  (!beq4 (applyDer d1 .q1) (applyDer d2 .q1)) &&
  (!beq4 (applyDer d1 .q2) (applyDer d2 .q2)) &&
  (!beq4 (applyDer d1 .q3) (applyDer d2 .q3))

private def chkFindDer (a0 a1 a2 a3 : Fin4) : Bool :=
  let valid :=
    (!beq4 a0 .q0) && (!beq4 a1 .q1) && (!beq4 a2 .q2) && (!beq4 a3 .q3) &&
    (!beq4 a0 a1) && (!beq4 a0 a2) && (!beq4 a0 a3) &&
    (!beq4 a1 a2) && (!beq4 a1 a3) && (!beq4 a2 a3)
  let d := findDer4 a0 a1 a2 a3
  !valid || (beq4 (applyDer d .q0) a0 && beq4 (applyDer d .q1) a1 &&
             beq4 (applyDer d .q2) a2 && beq4 (applyDer d .q3) a3)

private def chkCov4 (x1 x2 x3 : Fin4) : Bool :=
  !((beq4 .q1 x1 || beq4 .q1 x2 || beq4 .q1 x3) &&
    (beq4 .q2 x1 || beq4 .q2 x2 || beq4 .q2 x3) &&
    (beq4 .q3 x1 || beq4 .q3 x2 || beq4 .q3 x3)) ||
  ((!beq4 x1 .q0) && (!beq4 x2 .q0) && (!beq4 x3 .q0))

private theorem of_allDer {P : Der4 → Bool}
    (h : P .p0 && P .p1 && P .p2 && P .p3 && P .p4 && P .p5 && P .p6 && P .p7 && P .p8 = true)
    (d : Der4) : P d = true := by
  have ⟨h, h8⟩ := splitBoth h; have ⟨h, h7⟩ := splitBoth h
  have ⟨h, h6⟩ := splitBoth h; have ⟨h, h5⟩ := splitBoth h
  have ⟨h, h4⟩ := splitBoth h; have ⟨h, h3⟩ := splitBoth h
  have ⟨h, h2⟩ := splitBoth h; have ⟨h0, h1⟩ := splitBoth h
  cases d <;> assumption

private theorem of_allFin4 {P : Fin4 → Bool}
    (h : P .q0 && P .q1 && P .q2 && P .q3 = true) (q : Fin4) : P q = true := by
  have ⟨h, h3⟩ := splitBoth h; have ⟨h, h2⟩ := splitBoth h
  have ⟨h0, h1⟩ := splitBoth h; cases q <;> assumption

private theorem eq_of_beq4 {a b : Fin4} (h : beq4 a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact nomatch h

private theorem fin4_ne {a b : Fin4} (hb : beq4 a b = false) : a ≠ b := fun h => by
  subst h; cases a <;> exact nomatch hb

private theorem beq4_false_of_ne {a b : Fin4} (h : a ≠ b) : beq4 a b = false := by
  cases a <;> cases b <;> first | rfl | exact False.elim (h rfl)

private theorem beq4_self (q : Fin4) : beq4 q q = true := by cases q <;> rfl

private theorem bump_eVert (a : Coord3) (q : Fin4) :
    vPar (bumpAt a (eVert q)) = true ∧ vIdx (bumpAt a (eVert q)) ≠ q := by
  cases a <;> cases q <;> exact ⟨rfl, fin4_ne rfl⟩

private theorem bump_oVert (a : Coord3) (q : Fin4) :
    vPar (bumpAt a (oVert q)) = false ∧ vIdx (bumpAt a (oVert q)) ≠ q := by
  cases a <;> cases q <;> exact ⟨rfl, fin4_ne rfl⟩

private theorem eVert_vIdx {v : Vertex2} (h : vPar v = false) : eVert (vIdx v) = v := by
  cases v <;> first | rfl | exact nomatch h

private theorem oVert_vIdx {v : Vertex2} (h : vPar v = true) : oVert (vIdx v) = v := by
  cases v <;> first | rfl | exact nomatch h

private theorem eVert_inj {a b : Fin4} (h : eVert a = eVert b) : a = b := by
  have h1 := congrArg vIdx h
  cases a <;> cases b <;> first | rfl | exact False.elim (fin4_ne rfl h1)

private theorem oVert_inj {a b : Fin4} (h : oVert a = oVert b) : a = b := by
  have h1 := congrArg vIdx h
  cases a <;> cases b <;> first | rfl | exact False.elim (fin4_ne rfl h1)

private theorem iterPerm_add (f : Vertex2 → Vertex2) : ∀ m n x,
    iterPerm f (m + n) x = iterPerm f n (iterPerm f m x)
  | 0, _, _ => by rw [Nat.zero_add]; rfl
  | m + 1, n, x => by
    rw [Nat.succ_add]
    change iterPerm f (m + n) (f x) = iterPerm f n (iterPerm f m (f x))
    exact iterPerm_add f m n (f x)

private theorem ham2_inj {f : Vertex2 → Vertex2} (hf : IsDirectedHamiltonianCycle2 f)
    {u v : Vertex2} (h : f u = f v) : u = v := by
  have h8 : ∀ w, iterPerm f 8 w = w := fun w => by
    rcases hf.2.2 w with ⟨k, _, rfl⟩
    rw [← iterPerm_add, Nat.add_comm k 8, iterPerm_add, hf.2.1]
  rw [← h8 u, ← h8 v]
  change iterPerm f 7 (f u) = iterPerm f 7 (f v)
  rw [h]

private theorem findDer4_spec {a0 a1 a2 a3 : Fin4}
    (h0 : a0 ≠ .q0) (h1 : a1 ≠ .q1) (h2 : a2 ≠ .q2) (h3 : a3 ≠ .q3)
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3) :
    let d := findDer4 a0 a1 a2 a3
    applyDer d .q0 = a0 ∧ applyDer d .q1 = a1 ∧ applyDer d .q2 = a2 ∧ applyDer d .q3 = a3 := by
  let f3 (x0 x1 x2 : Fin4) := chkFindDer x0 x1 x2 .q0 && chkFindDer x0 x1 x2 .q1 && chkFindDer x0 x1 x2 .q2 && chkFindDer x0 x1 x2 .q3
  let f2 (x0 x1 : Fin4) := f3 x0 x1 .q0 && f3 x0 x1 .q1 && f3 x0 x1 .q2 && f3 x0 x1 .q3
  let f1 (x0 : Fin4) := f2 x0 .q0 && f2 x0 .q1 && f2 x0 .q2 && f2 x0 .q3
  have hall : chkFindDer a0 a1 a2 a3 = true :=
    of_allFin4 (of_allFin4 (of_allFin4 (of_allFin4 (rfl : f1 .q0 && f1 .q1 && f1 .q2 && f1 .q3 = true) a0) a1) a2) a3
  unfold chkFindDer at hall
  rw [beq4_false_of_ne h0, beq4_false_of_ne h1, beq4_false_of_ne h2, beq4_false_of_ne h3,
      beq4_false_of_ne h01, beq4_false_of_ne h02, beq4_false_of_ne h03,
      beq4_false_of_ne h12, beq4_false_of_ne h13, beq4_false_of_ne h23] at hall
  dsimp only at hall
  have ⟨h, e3⟩ := splitBoth hall; have ⟨h, e2⟩ := splitBoth h
  have ⟨e0, e1⟩ := splitBoth h
  exact ⟨eq_of_beq4 e0, eq_of_beq4 e1, eq_of_beq4 e2, eq_of_beq4 e3⟩

private theorem der_comp_odd (dE dO : Der4) (h : is4CycB dE dO = true) :
    xorB (derOdd dE) (derOdd dO) = true := by
  let p (a b : Der4) := !is4CycB a b || xorB (derOdd a) (derOdd b)
  let f1 (a : Der4) := p a .p0 && p a .p1 && p a .p2 && p a .p3 && p a .p4 && p a .p5 && p a .p6 && p a .p7 && p a .p8
  have hall : p dE dO = true :=
    of_allDer (of_allDer (rfl : f1 .p0 && f1 .p1 && f1 .p2 && f1 .p3 && f1 .p4 && f1 .p5 && f1 .p6 && f1 .p7 && f1 .p8 = true) dE) dO
  dsimp only [p] at hall; rw [h] at hall; exact hall

private theorem der_disj_even (d0 d1 d2 : Der4) (h : disjDerB d0 d1 d2 = true) :
    xorB (derOdd d0) (xorB (derOdd d1) (derOdd d2)) = false := by
  let p (a b c : Der4) := !disjDerB a b c || !xorB (derOdd a) (xorB (derOdd b) (derOdd c))
  let f2 (a b : Der4) := p a b .p0 && p a b .p1 && p a b .p2 && p a b .p3 && p a b .p4 && p a b .p5 && p a b .p6 && p a b .p7 && p a b .p8
  let f1 (a : Der4) := f2 a .p0 && f2 a .p1 && f2 a .p2 && f2 a .p3 && f2 a .p4 && f2 a .p5 && f2 a .p6 && f2 a .p7 && f2 a .p8
  have hall : p d0 d1 d2 = true :=
    of_allDer (of_allDer (of_allDer (rfl : f1 .p0 && f1 .p1 && f1 .p2 && f1 .p3 && f1 .p4 && f1 .p5 && f1 .p6 && f1 .p7 && f1 .p8 = true) d0) d1) d2
  dsimp only [p] at hall; rw [h] at hall
  cases hx : xorB (derOdd d0) (xorB (derOdd d1) (derOdd d2)) with
  | false => rfl
  | true => rw [hx] at hall; exact nomatch hall

private theorem or3_beq4_true {q x1 x2 x3 : Fin4} (h : q = x1 ∨ q = x2 ∨ q = x3) :
    (beq4 q x1 || beq4 q x2 || beq4 q x3) = true := by
  rcases h with rfl | rfl | rfl
  · rw [beq4_self]; rfl
  · rw [beq4_self]; cases beq4 q x1 <;> rfl
  · rw [beq4_self]; cases beq4 q x1 <;> cases beq4 q x2 <;> rfl

private theorem cover4_neq_q0 {x1 x2 x3 : Fin4}
    (h1 : .q1 = x1 ∨ .q1 = x2 ∨ .q1 = x3)
    (h2 : .q2 = x1 ∨ .q2 = x2 ∨ .q2 = x3)
    (h3 : .q3 = x1 ∨ .q3 = x2 ∨ .q3 = x3) :
    (!beq4 x1 .q0) && (!beq4 x2 .q0) && (!beq4 x3 .q0) = true := by
  let f2 (a b : Fin4) := chkCov4 a b .q0 && chkCov4 a b .q1 && chkCov4 a b .q2 && chkCov4 a b .q3
  let f1 (a : Fin4) := f2 a .q0 && f2 a .q1 && f2 a .q2 && f2 a .q3
  have hall : chkCov4 x1 x2 x3 = true :=
    of_allFin4 (of_allFin4 (of_allFin4 (rfl : f1 .q0 && f1 .q1 && f1 .q2 && f1 .q3 = true) x1) x2) x3
  unfold chkCov4 at hall
  rw [or3_beq4_true h1, or3_beq4_true h2, or3_beq4_true h3] at hall
  exact hall

private theorem extract_der_maps {f : Vertex2 → Vertex2} (hf : IsDirectedHamiltonianCycle2 f) :
    ∃ dE dO : Der4,
      (∀ q : Fin4, f (eVert q) = oVert (applyDer dE q)) ∧
      (∀ q : Fin4, f (oVert q) = eVert (applyDer dO q)) := by
  have he_prop : ∀ q : Fin4, f (eVert q) = oVert (vIdx (f (eVert q))) ∧ vIdx (f (eVert q)) ≠ q := by
    intro q; rcases hf.1 (eVert q) with ⟨a, ha⟩
    have ⟨hp, hne⟩ := bump_eVert a q; rw [← ha] at hp hne; exact ⟨(oVert_vIdx hp).symm, hne⟩
  have ho_prop : ∀ q : Fin4, f (oVert q) = eVert (vIdx (f (oVert q))) ∧ vIdx (f (oVert q)) ≠ q := by
    intro q; rcases hf.1 (oVert q) with ⟨a, ha⟩
    have ⟨hp, hne⟩ := bump_oVert a q; rw [← ha] at hp hne; exact ⟨(eVert_vIdx hp).symm, hne⟩
  have he_inj : ∀ a b : Fin4, a ≠ b → vIdx (f (eVert a)) ≠ vIdx (f (eVert b)) := fun a b hab h =>
    hab (eVert_inj (ham2_inj hf (by rw [(he_prop a).1, (he_prop b).1, h])))
  have ho_inj : ∀ a b : Fin4, a ≠ b → vIdx (f (oVert a)) ≠ vIdx (f (oVert b)) := fun a b hab h =>
    hab (oVert_inj (ham2_inj hf (by rw [(ho_prop a).1, (ho_prop b).1, h])))
  let dE := findDer4 (vIdx (f (eVert .q0))) (vIdx (f (eVert .q1))) (vIdx (f (eVert .q2))) (vIdx (f (eVert .q3)))
  let dO := findDer4 (vIdx (f (oVert .q0))) (vIdx (f (oVert .q1))) (vIdx (f (oVert .q2))) (vIdx (f (oVert .q3)))
  have hdE := findDer4_spec (he_prop .q0).2 (he_prop .q1).2 (he_prop .q2).2 (he_prop .q3).2
    (he_inj .q0 .q1 (fin4_ne rfl)) (he_inj .q0 .q2 (fin4_ne rfl)) (he_inj .q0 .q3 (fin4_ne rfl))
    (he_inj .q1 .q2 (fin4_ne rfl)) (he_inj .q1 .q3 (fin4_ne rfl)) (he_inj .q2 .q3 (fin4_ne rfl))
  have hdO := findDer4_spec (ho_prop .q0).2 (ho_prop .q1).2 (ho_prop .q2).2 (ho_prop .q3).2
    (ho_inj .q0 .q1 (fin4_ne rfl)) (ho_inj .q0 .q2 (fin4_ne rfl)) (ho_inj .q0 .q3 (fin4_ne rfl))
    (ho_inj .q1 .q2 (fin4_ne rfl)) (ho_inj .q1 .q3 (fin4_ne rfl)) (ho_inj .q2 .q3 (fin4_ne rfl))
  refine ⟨dE, dO, fun q => ?_, fun q => ?_⟩
  · cases q
    · rw [hdE.1]; exact (he_prop .q0).1
    · rw [hdE.2.1]; exact (he_prop .q1).1
    · rw [hdE.2.2.1]; exact (he_prop .q2).1
    · rw [hdE.2.2.2]; exact (he_prop .q3).1
  · cases q
    · rw [hdO.1]; exact (ho_prop .q0).1
    · rw [hdO.2.1]; exact (ho_prop .q1).1
    · rw [hdO.2.2.1]; exact (ho_prop .q2).1
    · rw [hdO.2.2.2]; exact (ho_prop .q3).1

private theorem extract_der_odd {f : Vertex2 → Vertex2} (hf : IsDirectedHamiltonianCycle2 f)
    {dE dO : Der4} (hfe : ∀ q, f (eVert q) = oVert (applyDer dE q))
    (hfo : ∀ q, f (oVert q) = eVert (applyDer dO q)) :
    xorB (derOdd dE) (derOdd dO) = true := by
  apply der_comp_odd dE dO
  let g (q : Fin4) := applyDer dO (applyDer dE q)
  have hit1 : iterPerm f 1 .v0 = oVert (applyDer dE .q0) := hfe .q0
  have hit2 : iterPerm f 2 .v0 = eVert (g .q0) := by change f (iterPerm f 1 .v0) = _; rw [hit1, hfo]
  have hit3 : iterPerm f 3 .v0 = oVert (applyDer dE (g .q0)) := by change f (iterPerm f 2 .v0) = _; rw [hit2, hfe]
  have hit4 : iterPerm f 4 .v0 = eVert (g (g .q0)) := by change f (iterPerm f 3 .v0) = _; rw [hit3, hfo]
  have hit5 : iterPerm f 5 .v0 = oVert (applyDer dE (g (g .q0))) := by change f (iterPerm f 4 .v0) = _; rw [hit4, hfe]
  have hit6 : iterPerm f 6 .v0 = eVert (g (g (g .q0))) := by change f (iterPerm f 5 .v0) = _; rw [hit5, hfo]
  have hit7 : iterPerm f 7 .v0 = oVert (applyDer dE (g (g (g .q0)))) := by change f (iterPerm f 6 .v0) = _; rw [hit6, hfe]
  have hit8 : iterPerm f 8 .v0 = eVert (g (g (g (g .q0)))) := by change f (iterPerm f 7 .v0) = _; rw [hit7, hfo]
  have hx4 : g (g (g (g .q0))) = .q0 := eVert_inj (by rw [← hit8, hf.2.1]; rfl)
  have hcov : ∀ q : Fin4, q ≠ .q0 → q = g .q0 ∨ q = g (g .q0) ∨ q = g (g (g .q0)) := by
    intro q hq
    rcases hf.2.2 (eVert q) with ⟨k, hk, hkeq⟩
    have ho_ne : ∀ a : Fin4, oVert a ≠ eVert q := fun a h => by
      have hp := congrArg vPar h; cases a <;> cases q <;> exact nomatch hp
    cases k with
    | zero => exact False.elim (hq (eVert_inj hkeq.symm))
    | succ k => cases k with
    | zero => rw [hit1] at hkeq; exact False.elim (ho_ne _ hkeq)
    | succ k => cases k with
    | zero => rw [hit2] at hkeq; exact Or.inl (eVert_inj hkeq.symm)
    | succ k => cases k with
    | zero => rw [hit3] at hkeq; exact False.elim (ho_ne _ hkeq)
    | succ k => cases k with
    | zero => rw [hit4] at hkeq; exact Or.inr (Or.inl (eVert_inj hkeq.symm))
    | succ k => cases k with
    | zero => rw [hit5] at hkeq; exact False.elim (ho_ne _ hkeq)
    | succ k => cases k with
    | zero => rw [hit6] at hkeq; exact Or.inr (Or.inr (eVert_inj hkeq.symm))
    | succ k => cases k with
    | zero => rw [hit7] at hkeq; exact False.elim (ho_ne _ hkeq)
    | succ k =>
      exact False.elim (Nat.not_lt_zero k
        (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
        (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))))))))
  have hneq := cover4_neq_q0 (hcov .q1 (fin4_ne rfl)) (hcov .q2 (fin4_ne rfl)) (hcov .q3 (fin4_ne rfl))
  unfold is4CycB
  change beq4 (g (g (g (g .q0)))) .q0 && (!beq4 (g .q0) .q0) && (!beq4 (g (g .q0)) .q0) && (!beq4 (g (g (g .q0))) .q0) = true
  rw [hx4]; exact hneq

private theorem xor_cancel_3 {a0 a1 a2 b0 b1 b2 : Bool}
    (h0 : xorB a0 b0 = true) (h1 : xorB a1 b1 = true) (h2 : xorB a2 b2 = true)
    (ha : xorB a0 (xorB a1 a2) = false) (hb : xorB b0 (xorB b1 b2) = false) : False := by
  have h : ∀ x y z : Bool, xorB (xorB x y) z = xorB x (xorB y z) := fun x y z => by
    cases x <;> cases y <;> cases z <;> rfl
  have hc : ∀ x y : Bool, xorB x y = xorB y x := fun x y => by cases x <;> cases y <;> rfl
  have hl : xorB (xorB a0 b0) (xorB (xorB a1 b1) (xorB a2 b2)) = true := by rw [h0, h1, h2]; rfl
  have hr : xorB (xorB a0 b0) (xorB (xorB a1 b1) (xorB a2 b2)) =
      xorB (xorB a0 (xorB a1 a2)) (xorB b0 (xorB b1 b2)) := by
    rw [h a0 b0, ← h b0 (xorB a1 b1), hc b0 (xorB a1 b1), h (xorB a1 b1) b0, h a1 b1,
        ← h b1 b0, hc b1 b0, h b0 b1, ← h b1 a2, hc b1 a2, h a2 b1, ← h b0 a2, hc b0 a2,
        h a2 b0, ← h a1 a2, ← h a0 (xorB a1 a2)]
  rw [hr, ha, hb] at hl; exact nomatch hl

private theorem disj_of_maps {v : Fin4 → Vertex2} {f0 f1 f2 : Vertex2 → Vertex2}
    {d0 d1 d2 : Der4} {w : Fin4 → Vertex2}
    (hdisj : ∀ u : Vertex2, f0 u ≠ f1 u ∧ f0 u ≠ f2 u ∧ f1 u ≠ f2 u)
    (hf0 : ∀ q, f0 (v q) = w (applyDer d0 q))
    (hf1 : ∀ q, f1 (v q) = w (applyDer d1 q))
    (hf2 : ∀ q, f2 (v q) = w (applyDer d2 q)) :
    disjDerB d0 d1 d2 = true := by
  have ne01 : ∀ q, beq4 (applyDer d0 q) (applyDer d1 q) = false := fun q =>
    beq4_false_of_ne (fun h => (hdisj (v q)).1 (by rw [hf0, hf1, h]))
  have ne02 : ∀ q, beq4 (applyDer d0 q) (applyDer d2 q) = false := fun q =>
    beq4_false_of_ne (fun h => (hdisj (v q)).2.1 (by rw [hf0, hf2, h]))
  have ne12 : ∀ q, beq4 (applyDer d1 q) (applyDer d2 q) = false := fun q =>
    beq4_false_of_ne (fun h => (hdisj (v q)).2.2 (by rw [hf1, hf2, h]))
  unfold disjDerB
  rw [ne01 .q0, ne01 .q1, ne01 .q2, ne01 .q3, ne02 .q0, ne02 .q1, ne02 .q2, ne02 .q3,
      ne12 .q0, ne12 .q1, ne12 .q2, ne12 .q3]
  rfl

/-- Knuth's directed 3D torus Hamiltonian arc-decomposition problem (2026), `m = 2`:
    the binary cube `{0, 1}³` has no decomposition into three arc-disjoint directed Hamiltonian
    8-cycles (sign-product parity obstruction on the bipartite 4-vertex halves). -/
theorem cube_hamiltonian_arc_decomposition_impossible_m2 : ¬ HasHamiltonianArcDecomposition2 := by
  rintro ⟨f0, f1, f2, h0, h1, h2, _, hdisj⟩
  rcases extract_der_maps h0 with ⟨dE0, dO0, hfe0, hfo0⟩
  rcases extract_der_maps h1 with ⟨dE1, dO1, hfe1, hfo1⟩
  rcases extract_der_maps h2 with ⟨dE2, dO2, hfe2, hfo2⟩
  exact xor_cancel_3 (extract_der_odd h0 hfe0 hfo0) (extract_der_odd h1 hfe1 hfo1) (extract_der_odd h2 hfe2 hfo2)
    (der_disj_even dE0 dE1 dE2 (disj_of_maps hdisj hfe0 hfe1 hfe2))
    (der_disj_even dO0 dO1 dO2 (disj_of_maps hdisj hfo0 hfo1 hfo2))

/-! ## 2. General Directed 3D Torus `(Z / m Z)³` & Polymorphic Odometer / Segment Engine -/

structure TorusV where
  i : Nat
  j : Nat
  k : Nat

def InTorus (m : Nat) (v : TorusV) : Prop :=
  v.i < m ∧ v.j < m ∧ v.k < m

def bumpTorus (m : Nat) : Coord3 → TorusV → TorusV
  | .c0, ⟨i, j, k⟩ => ⟨(i + 1) % m, j, k⟩
  | .c1, ⟨i, j, k⟩ => ⟨i, (j + 1) % m, k⟩
  | .c2, ⟨i, j, k⟩ => ⟨i, j, (k + 1) % m⟩

def iterN {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iterN f n (f x)

def IsDirectedHamiltonianCycle (m : Nat) (f : TorusV → TorusV) : Prop :=
  (∀ v : TorusV, InTorus m v → ∃ a : Coord3, f v = bumpTorus m a v) ∧
  iterN f (m * m * m) ⟨0, 0, 0⟩ = ⟨0, 0, 0⟩ ∧
  (∀ w : TorusV, InTorus m w → ∃ t : Nat, t < m * m * m ∧ iterN f t ⟨0, 0, 0⟩ = w)

def HasThreeHamiltonianCycles (m : Nat) : Prop :=
  ∃ f0 f1 f2 : TorusV → TorusV,
    IsDirectedHamiltonianCycle m f0 ∧
    IsDirectedHamiltonianCycle m f1 ∧
    IsDirectedHamiltonianCycle m f2 ∧
    (∀ v : TorusV, InTorus m v → ∀ a : Coord3,
      f0 v = bumpTorus m a v ∨ f1 v = bumpTorus m a v ∨ f2 v = bumpTorus m a v) ∧
    (∀ v : TorusV, InTorus m v → f0 v ≠ f1 v ∧ f0 v ≠ f2 v ∧ f1 v ≠ f2 v)

private theorem iterN_add {α : Type} (f : α → α) : ∀ (a b : Nat) (x : α),
    iterN f (a + b) x = iterN f b (iterN f a x)
  | 0, b, x => by rw [Nat.zero_add]; rfl
  | a + 1, b, x => by rw [Nat.succ_add]; exact iterN_add f a b (f x)

private theorem iterN_mul {α : Type} (f : α → α) : ∀ (a b : Nat) (x : α),
    iterN (iterN f a) b x = iterN f (b * a) x
  | a, 0, x => by rw [Nat.zero_mul]; rfl
  | a, b + 1, x => by
    change iterN (iterN f a) b (iterN f a x) = iterN f ((b + 1) * a) x
    rw [iterN_mul f a b (iterN f a x), Nat.succ_mul, Nat.add_comm (b * a) a, iterN_add]

private theorem nat_eq_of_beq : ∀ {a b : Nat}, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | _ + 1, _ + 1, h => congrArg Nat.succ (nat_eq_of_beq h)

private theorem nat_le_of_ble : ∀ {a b : Nat}, Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, _ + 1, h => Nat.succ_le_succ (nat_le_of_ble h)

private theorem iterN_1 {α : Type} (f : α → α) (x : α) : iterN f 1 x = f x := rfl
private theorem iterN_2 {α : Type} (f : α → α) (x : α) : iterN f 2 x = f (f x) := rfl
private theorem iterN_3 {α : Type} (f : α → α) (x : α) : iterN f 3 x = f (f (f x)) := rfl
private theorem iterN_succ_right {α : Type} (f : α → α) : ∀ (n : Nat) (x : α), iterN f (n + 1) x = f (iterN f n x)
  | 0, _ => rfl
  | n + 1, x => iterN_succ_right f n (f x)

/-- Polymorphic orbit-segment certificate `Seg R a b d P`: starting at `a`, `R^d a = b` and every
    `x` satisfying `P x` is visited at some step `t < d`. -/
private def Seg {α : Type} (R : α → α) (a b : α) (d : Nat) (P : α → Prop) : Prop :=
  iterN R d a = b ∧ ∀ x : α, P x → ∃ t : Nat, t < d ∧ iterN R t a = x

private theorem Seg.single {α : Type} {R : α → α} (a : α) :
    Seg R a (R a) 1 (fun x => x = a) :=
  ⟨rfl, fun _ hx => ⟨0, Nat.lt_succ_self 0, hx.symm⟩⟩

private theorem Seg.of_eq {α : Type} {R : α → α} {a b : α} (h : R a = b) :
    Seg R a b 1 (fun x => x = a) := by
  rw [← h]; exact Seg.single a

private theorem Seg.trans {α : Type} {R : α → α} {a b c : α} {d1 d2 : Nat} {P1 P2 : α → Prop}
    (h1 : Seg R a b d1 P1) (h2 : Seg R b c d2 P2) :
    Seg R a c (d1 + d2) (fun x => P1 x ∨ P2 x) :=
  ⟨by rw [iterN_add, h1.1, h2.1], fun x hx =>
    match hx with
    | Or.inl hx1 =>
      let ⟨t, ht, htx⟩ := h1.2 x hx1
      ⟨t, Nat.lt_of_lt_of_le ht (Nat.le_add_right d1 d2), htx⟩
    | Or.inr hx2 =>
      let ⟨t, ht, htx⟩ := h2.2 x hx2
      ⟨d1 + t, nat_add_lt_add_left ht d1, by rw [iterN_add, h1.1, htx]⟩⟩

private theorem Seg.weaken {α : Type} {R : α → α} {a b : α} {d : Nat} {P Q : α → Prop}
    (h : Seg R a b d P) (himp : ∀ x, Q x → P x) : Seg R a b d Q :=
  ⟨h.1, fun x hx => h.2 x (himp x hx)⟩

private theorem Seg.castLen {α : Type} {R : α → α} {a b : α} {d1 d2 : Nat} {P : α → Prop}
    (heq : d1 = d2) (h : Seg R a b d1 P) : Seg R a b d2 P := by
  subst heq; exact h

private theorem Seg.chain {α : Type} {R : α → α} (p : Nat → α) (stepLen : Nat) (Q : Nat → α → Prop) :
    ∀ n : Nat, (∀ r : Nat, r < n → Seg R (p r) (p (r + 1)) stepLen (Q r)) →
      Seg R (p 0) (p n) (n * stepLen) (fun x => ∃ r : Nat, r < n ∧ Q r x)
  | 0, _ => ⟨by rw [Nat.zero_mul]; rfl, fun _ ⟨_, h, _⟩ => False.elim (Nat.not_lt_zero _ h)⟩
  | n + 1, hall => by
    have hprev := Seg.chain p stepLen Q n (fun r hr => hall r (Nat.lt_succ_of_lt hr))
    have hlast := hall n (Nat.lt_succ_self n)
    have htr := Seg.trans hprev hlast
    rw [Nat.succ_mul]
    exact Seg.weaken htr fun x ⟨r, hr, hrx⟩ =>
      match Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hr) with
      | Or.inl he => Or.inr (by rw [← he]; exact hrx)
      | Or.inr hlt => Or.inl ⟨r, hlt, hrx⟩

private theorem cycle_reorigin {α : Type} {R : α → α} {p0 o : α} {N : Nat} {D : α → Prop}
    (hseg : Seg R p0 p0 N D) (ho : D o) :
    iterN R N o = o ∧ ∀ x : α, D x → ∃ q : Nat, q < N ∧ iterN R q o = x := by
  rcases hseg.2 o ho with ⟨q0, hq0, hq0_eq⟩
  have hper : iterN R N o = o := by
    rw [← hq0_eq, ← iterN_add, Nat.add_comm q0 N, iterN_add, hseg.1]
  refine ⟨hper, fun x hx => ?_⟩
  rcases hseg.2 x hx with ⟨q, hq, hq_eq⟩
  cases Nat.lt_or_ge q q0 with
  | inl hlt =>
    refine ⟨q + N - q0, ?_, ?_⟩
    · have hle : q0 ≤ q + N := Nat.le_trans (Nat.le_of_lt hq0) (Nat.le_add_left N q)
      exact nat_sub_lt_of_lt hle (nat_add_lt_add_right hlt N)
    · have hle : q0 ≤ q + N := Nat.le_trans (Nat.le_of_lt hq0) (Nat.le_add_left N q)
      rw [← hq0_eq, ← iterN_add, Nat.add_comm q0 (q + N - q0), nat_sub_add_cancel hle,
          Nat.add_comm q N, iterN_add, hseg.1, hq_eq]
  | inr hge =>
    refine ⟨q - q0, ?_, ?_⟩
    · exact Nat.lt_of_le_of_lt (Nat.sub_le q q0) hq
    · rw [← hq0_eq, ← iterN_add, Nat.add_comm q0 (q - q0), nat_sub_add_cancel hge, hq_eq]

private theorem bumpTorus_inTorus {m : Nat} (hm : 0 < m) (a : Coord3) {v : TorusV} (hv : InTorus m v) :
    InTorus m (bumpTorus m a v) := by
  cases v with | mk i j k =>
  cases a
  · exact ⟨mod_lt_of_pos _ m hm, hv.2.1, hv.2.2⟩
  · exact ⟨hv.1, mod_lt_of_pos _ m hm, hv.2.2⟩
  · exact ⟨hv.1, hv.2.1, mod_lt_of_pos _ m hm⟩

private def layerSum (m : Nat) (v : TorusV) : Nat :=
  (v.i + v.j + v.k) % m

private theorem layerSum_bump {m : Nat} (hm : 0 < m) (a : Coord3) (v : TorusV) :
    layerSum m (bumpTorus m a v) = (layerSum m v + 1) % m := by
  cases v with | mk i j k =>
  unfold layerSum bumpTorus
  cases a
  · dsimp only
    rw [Nat.add_assoc ((i + 1) % m) j k, mod_add_mod_left (i + 1) (j + k) m hm,
        Nat.add_assoc i 1 (j + k), Nat.add_comm 1 (j + k), ← Nat.add_assoc i (j + k) 1,
        ← Nat.add_assoc i j k, ← mod_add_mod_left (i + j + k) 1 m hm]
  · dsimp only
    rw [Nat.add_assoc i ((j + 1) % m) k, Nat.add_comm i _, Nat.add_assoc ((j + 1) % m) k i,
        mod_add_mod_left (j + 1) (k + i) m hm, Nat.add_assoc j 1 (k + i), Nat.add_comm 1 (k + i),
        ← Nat.add_assoc j (k + i) 1, Nat.add_comm k i, ← Nat.add_assoc j i k, Nat.add_comm j i,
        ← mod_add_mod_left (i + j + k) 1 m hm]
  · dsimp only
    rw [mod_add_mod_right (i + j) (k + 1) m hm, ← Nat.add_assoc (i + j) k 1,
        ← mod_add_mod_left (i + j + k) 1 m hm]

private theorem iterN_inTorus {m : Nat} (hm : 0 < m) {f : TorusV → TorusV}
    (hf : ∀ v, InTorus m v → ∃ a : Coord3, f v = bumpTorus m a v) :
    ∀ (n : Nat) {v : TorusV}, InTorus m v →
      InTorus m (iterN f n v) ∧ layerSum m (iterN f n v) = (layerSum m v + n) % m
  | 0, v, hv => ⟨hv, by rw [Nat.add_zero]; exact (modSmall (mod_lt_of_pos _ m hm)).symm⟩
  | n + 1, v, hv => by
    rcases hf v hv with ⟨a, ha⟩
    have hv1 : InTorus m (f v) := by rw [ha]; exact bumpTorus_inTorus hm a hv
    have hs1 : layerSum m (f v) = (layerSum m v + 1) % m := by rw [ha]; exact layerSum_bump hm a v
    have ⟨hin, hls⟩ := iterN_inTorus hm hf n hv1
    refine ⟨hin, ?_⟩
    change layerSum m (iterN f n (f v)) = _
    rw [hls, hs1, mod_add_mod_left _ n m hm, Nat.add_assoc, Nat.add_comm 1 n]

private def InSq (m : Nat) (p : Nat × Nat) : Prop := p.1 < m ∧ p.2 < m

private def liftS0 (m : Nat) (p : Nat × Nat) : TorusV :=
  ⟨p.1, p.2, (m + m - (p.1 + p.2)) % m⟩

private theorem liftS0_inTorus {m : Nat} (hm : 0 < m) {p : Nat × Nat} (hp : InSq m p) :
    InTorus m (liftS0 m p) :=
  ⟨hp.1, hp.2, mod_lt_of_pos _ m hm⟩

private theorem liftS0_layerSum {m : Nat} (hm : 0 < m) {p : Nat × Nat} (hp : InSq m p) :
    layerSum m (liftS0 m p) = 0 := by
  unfold layerSum liftS0; dsimp only
  have hle : p.1 + p.2 ≤ m + m := Nat.le_of_lt (Nat.lt_trans (nat_add_lt_add_right hp.1 p.2) (nat_add_lt_add_left hp.2 m))
  rw [mod_add_mod_right (p.1 + p.2) _ m hm, Nat.add_comm (p.1 + p.2), nat_sub_add_cancel hle]
  have h2m : m + m = 2 * m := by rw [Nat.succ_mul, Nat.one_mul]
  rw [h2m]; exact mod_mul_zero 2 m hm

private theorem liftS0_proj_eq {m : Nat} (hm : 0 < m) {v : TorusV} (hv : InTorus m v)
    (hs : layerSum m v = 0) : liftS0 m (v.i, v.j) = v := by
  cases v with | mk i j k =>
  unfold liftS0; dsimp only
  have hk : (m + m - (i + j)) % m = k := by
    have hle : i + j ≤ m + m := Nat.le_of_lt (Nat.lt_trans (nat_add_lt_add_right hv.1 j) (nat_add_lt_add_left hv.2.1 m))
    have hsum : (i + j + k) % m = 0 := hs
    have h1 : (m + m - (i + j)) % m = ((m + m - (i + j)) + (i + j + k)) % m := by
      rw [← mod_add_mod_right _ (i + j + k) m hm, hsum, Nat.add_zero]
    rw [h1, ← Nat.add_assoc, nat_sub_add_cancel hle]
    have h2m : m + m = 2 * m := by rw [Nat.succ_mul, Nat.one_mul]
    rw [h2m, mod_mul_add 2 k m hm, modSmall hv.2.2]
  rw [hk]

/-- Master M1 First-Return Lifting Theorem:
    Any vertex step `f` on `V_m` with a layer right-inverse `inv` whose `m`-step return map on
    `S_0` matches `R : Nat × Nat → Nat × Nat` admitting a full `m²`-cycle segment `Seg R p0 p0 (m*m) (InSq m)`
    is a directed Hamiltonian cycle on `(Z / m Z)³`. -/
private theorem hamCycle_of_return_map {m : Nat} (hm : 0 < m)
    {f inv : TorusV → TorusV} {R : Nat × Nat → Nat × Nat} {p0 : Nat × Nat}
    (hf : ∀ v, InTorus m v → ∃ a : Coord3, f v = bumpTorus m a v)
    (hinv_in : ∀ v, InTorus m v → InTorus m (inv v))
    (hinv_eq : ∀ v, InTorus m v → f (inv v) = v)
    (hret : ∀ p, InSq m p → iterN f m (liftS0 m p) = liftS0 m (R p))
    (hR_in : ∀ p, InSq m p → InSq m (R p))
    (hseg : Seg R p0 p0 (m * m) (InSq m)) :
    IsDirectedHamiltonianCycle m f := by
  have h00 : InSq m (0, 0) := ⟨hm, hm⟩
  have ⟨hRper, hRsurj⟩ := cycle_reorigin hseg h00
  have hlift_iter : ∀ n p, InSq m p → iterN (iterN f m) n (liftS0 m p) = liftS0 m (iterN R n p) := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro p hp
      change iterN (iterN f m) n (iterN f m (liftS0 m p)) = liftS0 m (iterN R n (R p))
      rw [hret p hp, ih (R p) (hR_in p hp)]
  have hlift0 : liftS0 m (0, 0) = ⟨0, 0, 0⟩ := by
    unfold liftS0; dsimp only
    have h2m : m + m = 2 * m := by rw [Nat.succ_mul, Nat.one_mul]
    rw [Nat.add_zero, Nat.sub_zero, h2m, mod_mul_zero 2 m hm]
  have hclosed : iterN f (m * m * m) ⟨0, 0, 0⟩ = ⟨0, 0, 0⟩ := by
    rw [← hlift0, ← iterN_mul f m (m * m), hlift_iter (m * m) (0, 0) h00, hRper]
  have hinv_iter : ∀ (r : Nat) (w : TorusV), InTorus m w →
      InTorus m (iterN inv r w) ∧ iterN f r (iterN inv r w) = w := by
    intro r; induction r with
    | zero => intro w hw; exact ⟨hw, rfl⟩
    | succ r ih =>
      intro w hw
      have hw1 : InTorus m (inv w) := hinv_in w hw
      have ⟨hin, heq⟩ := ih (inv w) hw1
      refine ⟨hin, ?_⟩
      have hstep1 : iterN f (r + 1) (iterN inv r (inv w)) = f (iterN f r (iterN inv r (inv w))) := by
        rw [iterN_add]; rfl
      rw [show iterN inv (r + 1) w = iterN inv r (inv w) from rfl, hstep1, heq, hinv_eq w hw]
  refine ⟨hf, hclosed, fun w hw => ?_⟩
  let r := layerSum m w
  have hr : r < m := mod_lt_of_pos _ m hm
  let u := iterN inv r w
  have ⟨hu_in, hu_eq⟩ := hinv_iter r w hw
  have hu_ls : layerSum m u = 0 := by
    have ⟨_, hls⟩ := iterN_inTorus hm hf r hu_in
    rw [hu_eq] at hls
    have hlu : layerSum m u < m := mod_lt_of_pos _ m hm
    cases Nat.lt_or_ge (layerSum m u + r) m with
    | inl hlt =>
      rw [modSmall hlt] at hls
      have h0 : layerSum m u + r = 0 + r := by rw [Nat.zero_add]; exact hls.symm
      exact nat_add_right_cancel h0
    | inr hge =>
      have hsub : layerSum m u + r - m < m :=
        nat_sub_lt_of_lt hge (Nat.lt_trans (nat_add_lt_add_right hlu r) (nat_add_lt_add_left hr m))
      rw [modStep hm hge, modSmall hsub] at hls
      have h1 : layerSum m u + r = r + m := by
        have := nat_sub_add_cancel hge; rw [hls.symm] at this; exact this.symm
      have h2 : layerSum m u = m := nat_add_right_cancel (by rw [Nat.add_comm r m] at h1; exact h1)
      rw [h2] at hlu
      exact False.elim (Nat.lt_irrefl m hlu)
  have hu_lift : liftS0 m (u.i, u.j) = u := liftS0_proj_eq hm hu_in hu_ls
  rcases hRsurj (u.i, u.j) ⟨hu_in.1, hu_in.2.1⟩ with ⟨q, hq, hq_eq⟩
  refine ⟨q * m + r, ?_, ?_⟩
  · have hq1 : q + 1 ≤ m * m := hq
    have hmul : (q + 1) * m ≤ m * m * m := nat_mul_le_mul_right hq1 m
    rw [nat_add_mul, Nat.one_mul] at hmul
    exact Nat.lt_of_lt_of_le (nat_add_lt_add_left hr (q * m)) hmul
  · rw [iterN_add, ← iterN_mul f m q, ← hlift0, hlift_iter q (0, 0) h00, hq_eq, hu_lift, hu_eq]

/-- Permutation code `0..5` in `S_3` mapped to `Coord3` for color `c`:
    `0=(0,1,2), 1=(0,2,1), 2=(1,0,2), 3=(1,2,0), 4=(2,0,1), 5=(2,1,0)`. -/
private def permStep (m : Nat) (p : Nat) (c : Coord3) (v : TorusV) : TorusV :=
  match p with
  | 0 => match c with | .c0 => bumpTorus m .c0 v | .c1 => bumpTorus m .c1 v | .c2 => bumpTorus m .c2 v
  | 1 => match c with | .c0 => bumpTorus m .c0 v | .c1 => bumpTorus m .c2 v | .c2 => bumpTorus m .c1 v
  | 2 => match c with | .c0 => bumpTorus m .c1 v | .c1 => bumpTorus m .c0 v | .c2 => bumpTorus m .c2 v
  | 3 => match c with | .c0 => bumpTorus m .c1 v | .c1 => bumpTorus m .c2 v | .c2 => bumpTorus m .c0 v
  | 4 => match c with | .c0 => bumpTorus m .c2 v | .c1 => bumpTorus m .c0 v | .c2 => bumpTorus m .c1 v
  | _ => match c with | .c0 => bumpTorus m .c2 v | .c1 => bumpTorus m .c1 v | .c2 => bumpTorus m .c0 v

private theorem bumpTorus_ne {m : Nat} (hm : 2 ≤ m) {v : TorusV} (hv : InTorus m v) :
    bumpTorus m .c0 v ≠ bumpTorus m .c1 v ∧
    bumpTorus m .c0 v ≠ bumpTorus m .c2 v ∧
    bumpTorus m .c1 v ≠ bumpTorus m .c2 v := by
  have inc_ne : ∀ {x : Nat}, x < m → (x + 1) % m ≠ x := by
    intro x hx heq
    rw [inc_mod_eq hx] at heq
    cases Nat.decEq (x + 1) m with
    | isTrue h1 =>
      rw [iteTrue0 h1] at heq
      rw [← heq, Nat.zero_add] at h1
      exact Nat.not_lt_zero 0 (Nat.lt_of_succ_lt_succ (by rw [← h1] at hm; exact hm))
    | isFalse h1 =>
      rw [iteFalse0 h1] at heq
      exact Nat.ne_of_gt (Nat.lt_succ_self x) heq
  cases v with | mk i j k =>
  refine ⟨fun h => inc_ne hv.1 ?_, fun h => inc_ne hv.1 ?_, fun h => inc_ne hv.2.1 ?_⟩
  · exact congrArg TorusV.i h
  · exact congrArg TorusV.i h
  · exact congrArg TorusV.j h

private theorem hasThree_of_perm {m : Nat} (hm : 2 ≤ m) (rule : TorusV → Nat)
    (h0 : IsDirectedHamiltonianCycle m (fun v => permStep m (rule v) .c0 v))
    (h1 : IsDirectedHamiltonianCycle m (fun v => permStep m (rule v) .c1 v))
    (h2 : IsDirectedHamiltonianCycle m (fun v => permStep m (rule v) .c2 v)) :
    HasThreeHamiltonianCycles m := by
  refine ⟨fun v => permStep m (rule v) .c0 v, fun v => permStep m (rule v) .c1 v,
          fun v => permStep m (rule v) .c2 v, h0, h1, h2, ?_, ?_⟩
  · intro v _ a
    dsimp only
    cases rule v with
    | zero => cases a <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
    | succ p => cases p with
    | zero => cases a <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
    | succ p => cases p with
    | zero => cases a <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
    | succ p => cases p with
    | zero => cases a <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
    | succ p => cases p with
    | zero => cases a <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
    | succ _ => cases a <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  · intro v hv
    have ⟨h01, h02, h12⟩ := bumpTorus_ne hm hv
    dsimp only
    cases rule v with
    | zero => exact ⟨h01, h02, h12⟩
    | succ p => cases p with
    | zero => exact ⟨h02, h01, h12.symm⟩
    | succ p => cases p with
    | zero => exact ⟨h01.symm, h12, h02⟩
    | succ p => cases p with
    | zero => exact ⟨h12, h01.symm, h02.symm⟩
    | succ p => cases p with
    | zero => exact ⟨h02.symm, h12.symm, h01⟩
    | succ _ => exact ⟨h12.symm, h02.symm, h01.symm⟩

private theorem permStep_is_bump (m : Nat) (p : Nat) (c : Coord3) (v : TorusV) :
    ∃ a : Coord3, permStep m p c v = bumpTorus m a v := by
  cases p with
  | zero => cases c with | c0 => exact ⟨.c0, rfl⟩ | c1 => exact ⟨.c1, rfl⟩ | c2 => exact ⟨.c2, rfl⟩
  | succ p => cases p with
  | zero => cases c with | c0 => exact ⟨.c0, rfl⟩ | c1 => exact ⟨.c2, rfl⟩ | c2 => exact ⟨.c1, rfl⟩
  | succ p => cases p with
  | zero => cases c with | c0 => exact ⟨.c1, rfl⟩ | c1 => exact ⟨.c0, rfl⟩ | c2 => exact ⟨.c2, rfl⟩
  | succ p => cases p with
  | zero => cases c with | c0 => exact ⟨.c1, rfl⟩ | c1 => exact ⟨.c2, rfl⟩ | c2 => exact ⟨.c0, rfl⟩
  | succ p => cases p with
  | zero => cases c with | c0 => exact ⟨.c2, rfl⟩ | c1 => exact ⟨.c0, rfl⟩ | c2 => exact ⟨.c1, rfl⟩
  | succ _ => cases c with | c0 => exact ⟨.c2, rfl⟩ | c1 => exact ⟨.c1, rfl⟩ | c2 => exact ⟨.c0, rfl⟩

/-! ### Bridge `HasThreeHamiltonianCycles 2 → False` -/

private theorem torus_impossible_m2 : ¬ HasThreeHamiltonianCycles 2 := by
  rintro ⟨f0, f1, f2, h0, h1, h2, hcov, hdisj⟩
  apply cube_hamiltonian_arc_decomposition_impossible_m2
  let v2T : Vertex2 → TorusV
    | .v0 => ⟨0, 0, 0⟩ | .v1 => ⟨0, 0, 1⟩ | .v2 => ⟨0, 1, 0⟩ | .v3 => ⟨0, 1, 1⟩
    | .v4 => ⟨1, 0, 0⟩ | .v5 => ⟨1, 0, 1⟩ | .v6 => ⟨1, 1, 0⟩ | .v7 => ⟨1, 1, 1⟩
  let t2V : TorusV → Vertex2 := fun v =>
    match v.i, v.j, v.k with
    | 0, 0, 0 => .v0 | 0, 0, _ => .v1 | 0, _, 0 => .v2 | 0, _, _ => .v3
    | _, 0, 0 => .v4 | _, 0, _ => .v5 | _, _, 0 => .v6 | _, _, _ => .v7
  have hv_in : ∀ v : Vertex2, InTorus 2 (v2T v) := fun v => by
    cases v <;> exact ⟨by decide, by decide, by decide⟩
  have hrt : ∀ v : Vertex2, t2V (v2T v) = v := fun v => by cases v <;> rfl
  have hbc : ∀ a : Coord3, ∀ v : Vertex2, bumpTorus 2 a (v2T v) = v2T (bumpAt a v) := fun a v => by
    cases a <;> cases v <;> rfl
  let liftC : (TorusV → TorusV) → (Vertex2 → Vertex2) := fun f v => t2V (f (v2T v))
  have lift_step : ∀ {f : TorusV → TorusV}, (∀ v, InTorus 2 v → ∃ a, f v = bumpTorus 2 a v) →
      ∀ v : Vertex2, v2T (liftC f v) = f (v2T v) := by
    intro f hf v
    rcases hf (v2T v) (hv_in v) with ⟨a, ha⟩
    change v2T (t2V (f (v2T v))) = _
    rw [ha, hbc, hrt]
  have lift_ham : ∀ {f : TorusV → TorusV}, IsDirectedHamiltonianCycle 2 f →
      IsDirectedHamiltonianCycle2 (liftC f) := by
    intro f hf
    have hiter : ∀ k v, v2T (iterPerm (liftC f) k v) = iterN f k (v2T v) := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih => intro v; change v2T (iterPerm (liftC f) k (liftC f v)) = iterN f k (f (v2T v)); rw [ih, lift_step hf.1]
    refine ⟨fun v => ?_, ?_, fun w => ?_⟩
    · rcases hf.1 (v2T v) (hv_in v) with ⟨a, ha⟩
      exact ⟨a, by change t2V (f (v2T v)) = _; rw [ha, hbc, hrt]⟩
    · have h8 := hiter 8 .v0
      change v2T (iterPerm (liftC f) 8 .v0) = iterN f (2 * 2 * 2) ⟨0, 0, 0⟩ at h8
      rw [hf.2.1] at h8
      have := congrArg t2V h8
      rw [hrt] at this; exact this
    · rcases hf.2.2 (v2T w) (hv_in w) with ⟨t, ht, hteq⟩
      refine ⟨t, ht, ?_⟩
      have h := hiter t .v0
      change v2T (iterPerm (liftC f) t .v0) = iterN f t ⟨0, 0, 0⟩ at h
      rw [hteq] at h
      have := congrArg t2V h
      rw [hrt, hrt] at this; exact this
  refine ⟨liftC f0, liftC f1, liftC f2, lift_ham h0, lift_ham h1, lift_ham h2, ?_, ?_⟩
  · intro v b
    rcases hcov (v2T v) (hv_in v) b with h | h | h
    · exact Or.inl (by change t2V (f0 (v2T v)) = _; rw [h, hbc, hrt])
    · exact Or.inr (Or.inl (by change t2V (f1 (v2T v)) = _; rw [h, hbc, hrt]))
    · exact Or.inr (Or.inr (by change t2V (f2 (v2T v)) = _; rw [h, hbc, hrt]))
  · intro v
    have hd := hdisj (v2T v) (hv_in v)
    refine ⟨fun h => hd.1 ?_, fun h => hd.2.1 ?_, fun h => hd.2.2 ?_⟩
    · rw [← lift_step h0.1, ← lift_step h1.1, h]
    · rw [← lift_step h0.1, ← lift_step h2.1, h]
    · rw [← lift_step h1.1, ← lift_step h2.1, h]

/-! ## 3. Odd Moduli `m = 2k + 1 ≥ 3`: Layer-Fiber Odometer Construction -/

private def oddPerm (m : Nat) (v : TorusV) : Nat :=
  let s := layerSum m v
  if s = 0 then 0
  else if s = m - 1 then (if v.i = 0 then 3 else 5)
  else (if v.i = m - 1 then 2 else 4)

private def oddStep (m : Nat) (c : Coord3) (v : TorusV) : TorusV :=
  permStep m (oddPerm m v) c v

private def decMod (m x : Nat) : Nat :=
  if x = 0 then m - 1 else x - 1

private theorem decMod_lt {m x : Nat} (hm : 0 < m) (hx : x < m) : decMod m x < m := by
  unfold decMod
  cases Nat.decEq x 0 with
  | isTrue h0 =>
    rw [iteTrue0 h0]
    cases m with
    | zero => exact False.elim (Nat.not_lt_zero 0 hm)
    | succ m' => exact Nat.lt_succ_self m'
  | isFalse h0 =>
    rw [iteFalse0 h0]
    cases x with
    | zero => exact False.elim (h0 rfl)
    | succ x' => exact Nat.lt_trans (Nat.lt_succ_self x') hx

private theorem inc_decMod {m x : Nat} (hm : 0 < m) (hx : x < m) :
    (decMod m x + 1) % m = x := by
  unfold decMod
  cases Nat.decEq x 0 with
  | isTrue h0 =>
    rw [iteTrue0 h0, h0, nat_sub_add_cancel hm, mod_self_zero m hm]
  | isFalse h0 =>
    rw [iteFalse0 h0]
    cases x with
    | zero => exact False.elim (h0 rfl)
    | succ x' => exact modSmall hx

private def unbumpTorus (m : Nat) : Coord3 → TorusV → TorusV
  | .c0, ⟨i, j, k⟩ => ⟨decMod m i, j, k⟩
  | .c1, ⟨i, j, k⟩ => ⟨i, decMod m j, k⟩
  | .c2, ⟨i, j, k⟩ => ⟨i, j, decMod m k⟩

private theorem unbump_inTorus {m : Nat} (hm : 0 < m) (a : Coord3) {v : TorusV} (hv : InTorus m v) :
    InTorus m (unbumpTorus m a v) := by
  cases v with | mk i j k =>
  cases a
  · exact ⟨decMod_lt hm hv.1, hv.2.1, hv.2.2⟩
  · exact ⟨hv.1, decMod_lt hm hv.2.1, hv.2.2⟩
  · exact ⟨hv.1, hv.2.1, decMod_lt hm hv.2.2⟩

private theorem bump_unbump {m : Nat} (hm : 0 < m) (a : Coord3) {v : TorusV} (hv : InTorus m v) :
    bumpTorus m a (unbumpTorus m a v) = v := by
  cases v with | mk i j k =>
  cases a
  · exact congrArg (fun x => TorusV.mk x j k) (inc_decMod hm hv.1)
  · exact congrArg (fun x => TorusV.mk i x k) (inc_decMod hm hv.2.1)
  · exact congrArg (fun x => TorusV.mk i j x) (inc_decMod hm hv.2.2)

private theorem layerSum_unbump {m : Nat} (hm : 0 < m) (a : Coord3) {v : TorusV} (hv : InTorus m v) :
    layerSum m (unbumpTorus m a v) = decMod m (layerSum m v) := by
  have hb := layerSum_bump hm a (unbumpTorus m a v)
  rw [bump_unbump hm a hv] at hb
  have hu : layerSum m (unbumpTorus m a v) < m := mod_lt_of_pos _ m hm
  have hv_s : layerSum m v < m := mod_lt_of_pos _ m hm
  have h1 : (decMod m (layerSum m v) + 1) % m = (layerSum m (unbumpTorus m a v) + 1) % m :=
    (inc_decMod hm hv_s).trans hb
  rw [inc_mod_eq (decMod_lt hm hv_s), inc_mod_eq hu] at h1
  cases Nat.decEq (decMod m (layerSum m v) + 1) m with
  | isTrue hA =>
    rw [iteTrue0 hA] at h1
    cases Nat.decEq (layerSum m (unbumpTorus m a v) + 1) m with
    | isTrue hB => exact nat_add_right_cancel (hB.trans hA.symm)
    | isFalse hB => rw [iteFalse0 hB] at h1; exact False.elim (Nat.noConfusion h1)
  | isFalse hA =>
    rw [iteFalse0 hA] at h1
    cases Nat.decEq (layerSum m (unbumpTorus m a v) + 1) m with
    | isTrue hB => rw [iteTrue0 hB] at h1; exact False.elim (Nat.noConfusion h1)
    | isFalse hB => rw [iteFalse0 hB] at h1; exact (Nat.succ.inj h1).symm

private def oddInv (m : Nat) (c : Coord3) (v : TorusV) : TorusV :=
  let sp := decMod m (layerSum m v)
  if sp = 0 then
    match c with | .c0 => unbumpTorus m .c0 v | .c1 => unbumpTorus m .c1 v | .c2 => unbumpTorus m .c2 v
  else if sp = m - 1 then
    match c with
    | .c2 => unbumpTorus m .c0 v
    | .c0 => if v.i = 0 then unbumpTorus m .c1 v else unbumpTorus m .c2 v
    | .c1 => if v.i = 0 then unbumpTorus m .c2 v else unbumpTorus m .c1 v
  else
    match c with
    | .c1 => unbumpTorus m .c0 v
    | .c0 => if v.i = m - 1 then unbumpTorus m .c1 v else unbumpTorus m .c2 v
    | .c2 => if v.i = m - 1 then unbumpTorus m .c2 v else unbumpTorus m .c1 v

private theorem oddInv_in {m : Nat} (hm : 0 < m) (c : Coord3) {v : TorusV} (hv : InTorus m v) :
    InTorus m (oddInv m c v) := by
  unfold oddInv; dsimp only
  split
  · cases c <;> exact unbump_inTorus hm _ hv
  · split
    · cases c
      · dsimp only; split <;> exact unbump_inTorus hm _ hv
      · dsimp only; split <;> exact unbump_inTorus hm _ hv
      · exact unbump_inTorus hm _ hv
    · cases c
      · dsimp only; split <;> exact unbump_inTorus hm _ hv
      · exact unbump_inTorus hm _ hv
      · dsimp only; split <;> exact unbump_inTorus hm _ hv

private theorem oddStep_oddInv {m : Nat} (hm : 0 < m) (c : Coord3) {v : TorusV} (hv : InTorus m v) :
    oddStep m c (oddInv m c v) = v := by
  unfold oddInv; dsimp only
  cases Nat.decEq (decMod m (layerSum m v)) 0 with
  | isTrue h0 =>
    rw [iteTrue0 h0]
    cases c <;> (
      unfold oddStep oddPerm; dsimp only
      rw [layerSum_unbump hm _ hv, h0, iteTrue0 rfl]
      unfold permStep; dsimp only
      exact bump_unbump hm _ hv)
  | isFalse h0 =>
    rw [iteFalse0 h0]
    cases Nat.decEq (decMod m (layerSum m v)) (m - 1) with
    | isTrue hm1 =>
      rw [iteTrue0 hm1]
      have hm1_ne0 : m - 1 ≠ 0 := by rw [← hm1]; exact h0
      cases c
      · dsimp only
        cases Nat.decEq v.i 0 with
        | isTrue hi =>
          rw [iteTrue0 hi]; unfold oddStep oddPerm; dsimp only
          rw [layerSum_unbump hm .c1 hv, hm1, iteFalse0 hm1_ne0, iteTrue0 rfl]
          have hui : (unbumpTorus m .c1 v).i = 0 := by cases v; exact hi
          rw [iteTrue0 hui]; exact bump_unbump hm .c1 hv
        | isFalse hi =>
          rw [iteFalse0 hi]; unfold oddStep oddPerm; dsimp only
          rw [layerSum_unbump hm .c2 hv, hm1, iteFalse0 hm1_ne0, iteTrue0 rfl]
          have hui : (unbumpTorus m .c2 v).i ≠ 0 := by cases v; exact hi
          rw [iteFalse0 hui]; exact bump_unbump hm .c2 hv
      · dsimp only
        cases Nat.decEq v.i 0 with
        | isTrue hi =>
          rw [iteTrue0 hi]; unfold oddStep oddPerm; dsimp only
          rw [layerSum_unbump hm .c2 hv, hm1, iteFalse0 hm1_ne0, iteTrue0 rfl]
          have hui : (unbumpTorus m .c2 v).i = 0 := by cases v; exact hi
          rw [iteTrue0 hui]; exact bump_unbump hm .c2 hv
        | isFalse hi =>
          rw [iteFalse0 hi]; unfold oddStep oddPerm; dsimp only
          rw [layerSum_unbump hm .c1 hv, hm1, iteFalse0 hm1_ne0, iteTrue0 rfl]
          have hui : (unbumpTorus m .c1 v).i ≠ 0 := by cases v; exact hi
          rw [iteFalse0 hui]; exact bump_unbump hm .c1 hv
      · dsimp only; unfold oddStep oddPerm; dsimp only
        rw [layerSum_unbump hm .c0 hv, hm1, iteFalse0 hm1_ne0, iteTrue0 rfl]
        cases Nat.decEq (unbumpTorus m .c0 v).i 0 with
        | isTrue hi => rw [iteTrue0 hi]; exact bump_unbump hm .c0 hv
        | isFalse hi => rw [iteFalse0 hi]; exact bump_unbump hm .c0 hv
    | isFalse hm1 =>
      rw [iteFalse0 hm1]
      cases c
      · dsimp only
        cases Nat.decEq v.i (m - 1) with
        | isTrue hi =>
          rw [iteTrue0 hi]; unfold oddStep oddPerm; dsimp only
          rw [layerSum_unbump hm .c1 hv, iteFalse0 h0, iteFalse0 hm1]
          have hui : (unbumpTorus m .c1 v).i = m - 1 := by cases v; exact hi
          rw [iteTrue0 hui]; exact bump_unbump hm .c1 hv
        | isFalse hi =>
          rw [iteFalse0 hi]; unfold oddStep oddPerm; dsimp only
          rw [layerSum_unbump hm .c2 hv, iteFalse0 h0, iteFalse0 hm1]
          have hui : (unbumpTorus m .c2 v).i ≠ m - 1 := by cases v; exact hi
          rw [iteFalse0 hui]; exact bump_unbump hm .c2 hv
      · dsimp only; unfold oddStep oddPerm; dsimp only
        rw [layerSum_unbump hm .c0 hv, iteFalse0 h0, iteFalse0 hm1]
        cases Nat.decEq (unbumpTorus m .c0 v).i (m - 1) with
        | isTrue hi => rw [iteTrue0 hi]; exact bump_unbump hm .c0 hv
        | isFalse hi => rw [iteFalse0 hi]; exact bump_unbump hm .c0 hv
      · dsimp only
        cases Nat.decEq v.i (m - 1) with
        | isTrue hi =>
          rw [iteTrue0 hi]; unfold oddStep oddPerm; dsimp only
          rw [layerSum_unbump hm .c2 hv, iteFalse0 h0, iteFalse0 hm1]
          have hui : (unbumpTorus m .c2 v).i = m - 1 := by cases v; exact hi
          rw [iteTrue0 hui]; exact bump_unbump hm .c2 hv
        | isFalse hi =>
          rw [iteFalse0 hi]; unfold oddStep oddPerm; dsimp only
          rw [layerSum_unbump hm .c1 hv, iteFalse0 h0, iteFalse0 hm1]
          have hui : (unbumpTorus m .c1 v).i ≠ m - 1 := by cases v; exact hi
          rw [iteFalse0 hui]; exact bump_unbump hm .c1 hv

/-- Iterating a constant-axis bump `n` times along axis `a` adds `n` to that coordinate mod `m`. -/
private theorem iterN_bump_const {m : Nat} (hm : 0 < m) (a : Coord3) :
    ∀ (n : Nat) (v : TorusV), InTorus m v →
      iterN (bumpTorus m a) n v =
        match a with
        | .c0 => ⟨(v.i + n) % m, v.j, v.k⟩
        | .c1 => ⟨v.i, (v.j + n) % m, v.k⟩
        | .c2 => ⟨v.i, v.j, (v.k + n) % m⟩
  | 0, ⟨i, j, k⟩, hv => by
    cases a
    · dsimp only [iterN]; rw [Nat.add_zero, modSmall hv.1]
    · dsimp only [iterN]; rw [Nat.add_zero, modSmall hv.2.1]
    · dsimp only [iterN]; rw [Nat.add_zero, modSmall hv.2.2]
  | n + 1, ⟨i, j, k⟩, hv => by
    have hv1 := bumpTorus_inTorus hm a hv
    have ih := iterN_bump_const hm a n (bumpTorus m a ⟨i, j, k⟩) hv1
    change iterN (bumpTorus m a) n (bumpTorus m a ⟨i, j, k⟩) = _
    rw [ih]
    cases a
    · dsimp only [bumpTorus]; rw [mod_add_mod_left _ n m hm, Nat.add_assoc, Nat.add_comm 1 n]
    · dsimp only [bumpTorus]; rw [mod_add_mod_left _ n m hm, Nat.add_assoc, Nat.add_comm 1 n]
    · dsimp only [bumpTorus]; rw [mod_add_mod_left _ n m hm, Nat.add_assoc, Nat.add_comm 1 n]

private theorem odd_mid_const {m : Nat} (hm : 3 ≤ m) (c a : Coord3) (n : Nat)
    (v : TorusV) (hv : InTorus m v) (hs : layerSum m v = 1) (hn : n ≤ m - 2)
    (hmatch : ∀ u, InTorus m u → 0 < layerSum m u → layerSum m u < m - 1 →
      (a = .c0 → True) → (a ≠ .c0 → u.i = v.i) → oddStep m c u = bumpTorus m a u) :
    iterN (oddStep m c) n v = iterN (bumpTorus m a) n v := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hgo : ∀ r : Nat, r ≤ n →
      iterN (oddStep m c) r v = iterN (bumpTorus m a) r v := by
    intro r; induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      have hrn : r < n := hr
      have ih' := ih (Nat.le_of_lt hrn)
      have hstep_l : iterN (oddStep m c) (r + 1) v = oddStep m c (iterN (oddStep m c) r v) := by
        rw [iterN_add]; rfl
      have hstep_r : iterN (bumpTorus m a) (r + 1) v = bumpTorus m a (iterN (bumpTorus m a) r v) := by
        rw [iterN_add]; rfl
      rw [hstep_l, hstep_r, ih']
      let u := iterN (bumpTorus m a) r v
      have ⟨hu_in, hu_ls⟩ := iterN_inTorus hm0 (fun x _ => ⟨a, rfl⟩) r hv
      have hr1lt : 1 + r < m - 1 := by
        have h1 : 1 + r < 1 + (m - 2) := nat_add_lt_add_left (Nat.lt_of_lt_of_le hrn hn) 1
        have h2 : 1 + (m - 2) = m - 1 := by
          have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
          have := nat_add_sub_assoc (a := 1) hm2
          have hsub : m - 2 + 1 = m - 1 := by
            cases m with
            | zero => exact False.elim (Nat.not_lt_zero 0 hm0)
            | succ m' => cases m' with
              | zero => exact False.elim (Nat.not_lt_zero 0 (Nat.lt_of_succ_lt_succ hm2))
              | succ m'' => rfl
          rw [Nat.add_comm 1 (m - 2), hsub]
        rw [h2] at h1; exact h1
      have h1r_lt_m : 1 + r < m := Nat.lt_of_lt_of_le hr1lt (Nat.sub_le m 1)
      have hls_eq : layerSum m u = 1 + r := by rw [hu_ls, hs, modSmall h1r_lt_m]
      have hpos : 0 < layerSum m u := by rw [hls_eq, Nat.add_comm]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_add_left 1 r)
      have hltm1 : layerSum m u < m - 1 := by rw [hls_eq]; exact hr1lt
      have hui : a ≠ .c0 → u.i = v.i := by
        intro hne
        have hc := iterN_bump_const hm0 a r v hv
        change (iterN (bumpTorus m a) r v).i = v.i
        rw [hc]
        cases a with
        | c0 => exact False.elim (hne rfl)
        | c1 => rfl
        | c2 => rfl
      exact hmatch u hu_in hpos hltm1 (fun _ => trivial) hui
  exact hgo n (Nat.le_refl n)

private def oddR0 (m : Nat) (p : Nat × Nat) : Nat × Nat :=
  if p.1 = m - 2 then (m - 1, (p.2 + (m - 2)) % m)
  else if p.1 = m - 1 then (0, (p.2 + 1) % m)
  else (p.1 + 1, p.2)

private def oddR1 (m : Nat) (p : Nat × Nat) : Nat × Nat :=
  if p.1 = 2 then (0, (p.2 + 1) % m)
  else ((p.1 + (m - 2)) % m, (p.2 + 2) % m)

private def oddR2 (m : Nat) (p : Nat × Nat) : Nat × Nat :=
  if p.1 = m - 1 then (0, p.2)
  else (p.1 + 1, (p.2 + (m - 2)) % m)

private theorem oddR0_in {m : Nat} (hm : 3 ≤ m) {p : Nat × Nat} (hp : InSq m p) : InSq m (oddR0 m p) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  unfold oddR0
  cases Nat.decEq p.1 (m - 2) with
  | isTrue h1 => rw [iteTrue0 h1]; exact ⟨by cases m with | zero => nomatch hm0 | succ m' => exact Nat.lt_succ_self m', mod_lt_of_pos _ m hm0⟩
  | isFalse h1 =>
    rw [iteFalse0 h1]
    cases Nat.decEq p.1 (m - 1) with
    | isTrue h2 => rw [iteTrue0 h2]; exact ⟨hm0, mod_lt_of_pos _ m hm0⟩
    | isFalse h2 =>
      rw [iteFalse0 h2]
      have hlt : p.1 + 1 < m := by
        cases Nat.eq_or_lt_of_le hp.1 with
        | inl he => exact False.elim (h2 (nat_sub_eq_of_eq_add he.symm).symm)
        | inr hlt => exact hlt
      exact ⟨hlt, hp.2⟩

private theorem oddR1_in {m : Nat} (hm : 3 ≤ m) (p : Nat × Nat) : InSq m (oddR1 m p) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  unfold oddR1
  cases Nat.decEq p.1 2 with
  | isTrue h => rw [iteTrue0 h]; exact ⟨hm0, mod_lt_of_pos _ m hm0⟩
  | isFalse h => rw [iteFalse0 h]; exact ⟨mod_lt_of_pos _ m hm0, mod_lt_of_pos _ m hm0⟩

private theorem oddR2_in {m : Nat} (hm : 3 ≤ m) {p : Nat × Nat} (hp : InSq m p) : InSq m (oddR2 m p) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  unfold oddR2
  cases Nat.decEq p.1 (m - 1) with
  | isTrue h => rw [iteTrue0 h]; exact ⟨hm0, hp.2⟩
  | isFalse h =>
    rw [iteFalse0 h]
    have hlt : p.1 + 1 < m := by
      cases Nat.eq_or_lt_of_le hp.1 with
      | inl he => exact False.elim (h (nat_sub_eq_of_eq_add he.symm).symm)
      | inr hlt => exact hlt
    exact ⟨hlt, mod_lt_of_pos _ m hm0⟩

private theorem odd_ret_setup {m : Nat} (hm : 3 ≤ m) (c : Coord3) {p : Nat × Nat} (hp : InSq m p) :
    let v0 := liftS0 m p
    let v1 := bumpTorus m c v0
    InTorus m v1 ∧ layerSum m v1 = 1 ∧
    iterN (oddStep m c) m v0 = oddStep m c (iterN (oddStep m c) (m - 2) v1) ∧
    layerSum m (iterN (oddStep m c) (m - 2) v1) = m - 1 ∧
    InTorus m (iterN (oddStep m c) m v0) ∧ layerSum m (iterN (oddStep m c) m v0) = 0 := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  let v0 := liftS0 m p
  have hv0_in : InTorus m v0 := liftS0_inTorus hm0 hp
  have hv0_ls : layerSum m v0 = 0 := liftS0_layerSum hm0 hp
  have hstep0 : oddStep m c v0 = bumpTorus m c v0 := by
    unfold oddStep oddPerm; rw [hv0_ls, iteTrue0 rfl]; cases c <;> rfl
  let v1 := bumpTorus m c v0
  have hv1_in : InTorus m v1 := bumpTorus_inTorus hm0 c hv0_in
  have hv1_ls : layerSum m v1 = 1 := by
    rw [layerSum_bump hm0 c v0, hv0_ls, Nat.zero_add, modSmall (Nat.lt_of_lt_of_le (by decide) hm)]
  have hsplit : m = 1 + (m - 2) + 1 := by
    rw [Nat.add_comm 1 (m - 2), Nat.add_assoc, nat_sub_add_cancel hm2]
  have hstep_decomp : iterN (oddStep m c) m v0 = oddStep m c (iterN (oddStep m c) (m - 2) v1) := by
    have h1 : iterN (oddStep m c) m v0 = iterN (oddStep m c) (1 + (m - 2) + 1) v0 :=
      congrArg (fun n => iterN (oddStep m c) n v0) hsplit
    rw [h1, iterN_add (oddStep m c) (1 + (m - 2)) 1 v0, iterN_add (oddStep m c) 1 (m - 2) v0,
        iterN_1, iterN_1, hstep0]
  have hlast_ls : layerSum m (iterN (oddStep m c) (m - 2) v1) = m - 1 := by
    have ⟨_, hls⟩ := iterN_inTorus hm0 (fun x _ => permStep_is_bump m (oddPerm m x) c x) (m - 2) hv1_in
    rw [hv1_ls, Nat.add_comm 1 (m - 2), nat_sub_2_add_1 hm2, modSmall (nat_sub_1_lt hm0)] at hls
    exact hls
  have ⟨hin_tot, hls_tot⟩ := iterN_inTorus hm0 (fun v _ => permStep_is_bump m (oddPerm m v) c v) m hv0_in
  rw [hv0_ls, Nat.zero_add, mod_self_zero m hm0] at hls_tot
  exact ⟨hv1_in, hv1_ls, hstep_decomp, hlast_ls, hin_tot, hls_tot⟩

private theorem odd_ret_c0 {m : Nat} (hm : 3 ≤ m) {p : Nat × Nat} (hp : InSq m p) :
    iterN (oddStep m .c0) m (liftS0 m p) = liftS0 m (oddR0 m p) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm1_ne0 : m - 1 ≠ 0 := Nat.ne_of_gt (nat_le_sub_of_add_le (b := 1) hm2)
  have ⟨hv1_in, hv1_ls, hstep_decomp, hlast_ls, hin_tot, hls_tot⟩ := odd_ret_setup hm .c0 hp
  rw [← liftS0_proj_eq hm0 hin_tot hls_tot]
  let v1 := bumpTorus m .c0 (liftS0 m p)
  have hv1_i : v1.i = (p.1 + 1) % m := rfl
  have hv1_j : v1.j = p.2 := rfl
  cases Nat.decEq p.1 (m - 2) with
  | isTrue hp1 =>
    have hi1 : v1.i = m - 1 := by rw [hv1_i, hp1, nat_sub_2_add_1 hm2, modSmall (nat_sub_1_lt hm0)]
    have hmid := odd_mid_const hm .c0 .c1 (m - 2) v1 hv1_in hv1_ls (Nat.le_refl _) (by
      intro u _ hpos hlt _ hui
      unfold oddStep oddPerm
      rw [iteFalse0 (Nat.ne_of_gt hpos), iteFalse0 (Nat.ne_of_lt hlt), iteTrue0 ((hui (fun h => Coord3.noConfusion h)).trans hi1)]; rfl)
    have hmid_val : iterN (oddStep m .c0) (m - 2) v1 = ⟨v1.i, (v1.j + (m - 2)) % m, v1.k⟩ :=
      hmid.trans (iterN_bump_const hm0 .c1 (m - 2) v1 hv1_in)
    rw [hmid_val] at hlast_ls
    rw [hstep_decomp, hmid_val]; unfold oddStep oddPerm
    rw [hlast_ls, iteFalse0 hm1_ne0, iteTrue0 rfl, hi1, iteFalse0 hm1_ne0]
    unfold oddR0; rw [iteTrue0 hp1]; rfl
  | isFalse hp1 =>
    have hi1_ne : v1.i ≠ m - 1 := by
      rw [hv1_i, inc_mod_eq hp.1]
      cases Nat.decEq (p.1 + 1) m with
      | isTrue h => rw [iteTrue0 h]; exact hm1_ne0.symm
      | isFalse h => rw [iteFalse0 h]; intro heq; apply hp1; rw [← nat_sub_2_add_1 hm2] at heq; exact Nat.succ.inj heq
    have hmid := odd_mid_const hm .c0 .c2 (m - 2) v1 hv1_in hv1_ls (Nat.le_refl _) (by
      intro u _ hpos hlt _ hui
      unfold oddStep oddPerm
      rw [iteFalse0 (Nat.ne_of_gt hpos), iteFalse0 (Nat.ne_of_lt hlt), iteFalse0 (by rw [hui (fun h => Coord3.noConfusion h)]; exact hi1_ne)]; rfl)
    have hmid_val : iterN (oddStep m .c0) (m - 2) v1 = ⟨v1.i, v1.j, (v1.k + (m - 2)) % m⟩ :=
      hmid.trans (iterN_bump_const hm0 .c2 (m - 2) v1 hv1_in)
    rw [hmid_val] at hlast_ls
    rw [hstep_decomp, hmid_val]; unfold oddStep oddPerm
    rw [hlast_ls, iteFalse0 hm1_ne0, iteTrue0 rfl]
    unfold oddR0; rw [iteFalse0 hp1]
    cases Nat.decEq p.1 (m - 1) with
    | isTrue hp2 =>
      have hi1_0 : v1.i = 0 := by rw [hv1_i, hp2, nat_sub_add_cancel hm0, mod_self_zero m hm0]
      rw [iteTrue0 hi1_0, iteTrue0 hp2]; dsimp only [permStep, bumpTorus]; rw [hi1_0, hv1_j]; rfl
    | isFalse hp2 =>
      have hp1_lt : p.1 + 1 < m := Nat.lt_of_le_of_ne hp.1 (fun h => hp2 (nat_sub_eq_of_eq_add h.symm).symm)
      have hi1_eq : v1.i = p.1 + 1 := by rw [hv1_i, modSmall hp1_lt]
      rw [iteFalse0 (by rw [hi1_eq]; exact Nat.noConfusion), iteFalse0 hp2]
      dsimp only [permStep, bumpTorus]; rw [hi1_eq, hv1_j]; rfl

private theorem odd_ret_c1 {m : Nat} (hm : 3 ≤ m) {p : Nat × Nat} (hp : InSq m p) :
    iterN (oddStep m .c1) m (liftS0 m p) = liftS0 m (oddR1 m p) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm1_ne0 : m - 1 ≠ 0 := Nat.ne_of_gt (nat_le_sub_of_add_le (b := 1) hm2)
  have ⟨hv1_in, hv1_ls, hstep_decomp, hlast_ls, hin_tot, hls_tot⟩ := odd_ret_setup hm .c1 hp
  rw [← liftS0_proj_eq hm0 hin_tot hls_tot]
  let v1 := bumpTorus m .c1 (liftS0 m p)
  have hmid := odd_mid_const hm .c1 .c0 (m - 2) v1 hv1_in hv1_ls (Nat.le_refl _) (by
    intro u _ hpos hlt _ _
    unfold oddStep oddPerm; rw [iteFalse0 (Nat.ne_of_gt hpos), iteFalse0 (Nat.ne_of_lt hlt)]
    cases Nat.decEq u.i (m - 1) with | isTrue h => rw [iteTrue0 h]; rfl | isFalse h => rw [iteFalse0 h]; rfl)
  have hmid_val : iterN (oddStep m .c1) (m - 2) v1 = ⟨(p.1 + (m - 2)) % m, (p.2 + 1) % m, v1.k⟩ :=
    hmid.trans (iterN_bump_const hm0 .c0 (m - 2) v1 hv1_in)
  rw [hmid_val] at hlast_ls
  rw [hstep_decomp, hmid_val]; unfold oddStep oddPerm
  rw [hlast_ls, iteFalse0 hm1_ne0, iteTrue0 rfl]
  have hmod_zero_iff : (p.1 + (m - 2)) % m = 0 ↔ p.1 = 2 := by
    constructor
    · intro hz
      cases Nat.lt_or_ge p.1 2 with
      | inl hlt =>
        have hsum_lt : p.1 + (m - 2) < m := by
          have := nat_add_lt_add_right hlt (m - 2)
          rw [Nat.add_comm 2 (m - 2), nat_sub_add_cancel hm2] at this; exact this
        rw [modSmall hsum_lt] at hz
        have hle : m - 2 ≤ 0 := by rw [← hz]; exact Nat.le_add_left _ _
        exact False.elim (Nat.not_lt_zero 0 (Nat.le_trans (nat_le_sub_of_add_le (by rw [Nat.add_comm]; exact hm)) hle))
      | inr hge =>
        have hsum_ge : m ≤ p.1 + (m - 2) := by
          have := nat_add_le_add_right hge (m - 2)
          rw [Nat.add_comm 2 (m - 2), nat_sub_add_cancel hm2] at this; exact this
        have hsub_lt : p.1 + (m - 2) - m < m :=
          nat_sub_lt_of_lt hsum_ge (Nat.lt_trans (nat_add_lt_add_right hp.1 _) (nat_add_lt_add_left (nat_sub_2_lt hm0) m))
        rw [modStep hm0 hsum_ge, modSmall hsub_lt] at hz
        have heq : p.1 + (m - 2) = m := by have h := nat_sub_add_cancel hsum_ge; rw [hz, Nat.zero_add] at h; exact h.symm
        exact nat_add_right_cancel (by rw [heq, Nat.add_comm 2 (m - 2), nat_sub_add_cancel hm2])
    · intro hp2; rw [hp2, Nat.add_comm 2 (m - 2), nat_sub_add_cancel hm2, mod_self_zero m hm0]
  unfold oddR1
  cases Nat.decEq p.1 2 with
  | isTrue hp2 =>
    have hi0 : (p.1 + (m - 2)) % m = 0 := hmod_zero_iff.2 hp2
    rw [iteTrue0 hi0, iteTrue0 hp2]; dsimp only [permStep, bumpTorus]; rw [hi0]; rfl
  | isFalse hp2 =>
    rw [iteFalse0 (fun h => hp2 (hmod_zero_iff.1 h)), iteFalse0 hp2]; dsimp only [permStep, bumpTorus]
    rw [mod_add_mod_left (p.2 + 1) 1 m hm0, Nat.add_assoc]; rfl

private theorem odd_ret_c2 {m : Nat} (hm : 3 ≤ m) {p : Nat × Nat} (hp : InSq m p) :
    iterN (oddStep m .c2) m (liftS0 m p) = liftS0 m (oddR2 m p) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm1_ne0 : m - 1 ≠ 0 := Nat.ne_of_gt (nat_le_sub_of_add_le (b := 1) hm2)
  have ⟨hv1_in, hv1_ls, hstep_decomp, hlast_ls, hin_tot, hls_tot⟩ := odd_ret_setup hm .c2 hp
  rw [← liftS0_proj_eq hm0 hin_tot hls_tot]
  let v1 := bumpTorus m .c2 (liftS0 m p)
  cases Nat.decEq p.1 (m - 1) with
  | isTrue hpm1 =>
    have hmid := odd_mid_const hm .c2 .c2 (m - 2) v1 hv1_in hv1_ls (Nat.le_refl _) (by
      intro u _ hpos hlt _ hui
      unfold oddStep oddPerm
      rw [iteFalse0 (Nat.ne_of_gt hpos), iteFalse0 (Nat.ne_of_lt hlt), iteTrue0 ((hui (fun h => Coord3.noConfusion h)).trans hpm1)]; rfl)
    have hmid_val : iterN (oddStep m .c2) (m - 2) v1 = ⟨p.1, p.2, (v1.k + (m - 2)) % m⟩ :=
      hmid.trans (iterN_bump_const hm0 .c2 (m - 2) v1 hv1_in)
    rw [hmid_val] at hlast_ls
    rw [hstep_decomp, hmid_val]; unfold oddStep oddPerm
    rw [hlast_ls, iteFalse0 hm1_ne0, iteTrue0 rfl]; unfold oddR2; rw [iteTrue0 hpm1]
    cases Nat.decEq p.1 0 with
    | isTrue h0 => rw [iteTrue0 h0]; dsimp only [permStep, bumpTorus]; rw [hpm1, nat_sub_add_cancel hm0, mod_self_zero m hm0]; rfl
    | isFalse h0 => rw [iteFalse0 h0]; dsimp only [permStep, bumpTorus]; rw [hpm1, nat_sub_add_cancel hm0, mod_self_zero m hm0]; rfl
  | isFalse hpm1 =>
    have hmid := odd_mid_const hm .c2 .c1 (m - 2) v1 hv1_in hv1_ls (Nat.le_refl _) (by
      intro u _ hpos hlt _ hui
      unfold oddStep oddPerm
      rw [iteFalse0 (Nat.ne_of_gt hpos), iteFalse0 (Nat.ne_of_lt hlt), iteFalse0 (by rw [hui (fun h => Coord3.noConfusion h)]; exact hpm1)]; rfl)
    have hmid_val : iterN (oddStep m .c2) (m - 2) v1 = ⟨p.1, (p.2 + (m - 2)) % m, v1.k⟩ :=
      hmid.trans (iterN_bump_const hm0 .c1 (m - 2) v1 hv1_in)
    rw [hmid_val] at hlast_ls
    rw [hstep_decomp, hmid_val]; unfold oddStep oddPerm
    rw [hlast_ls, iteFalse0 hm1_ne0, iteTrue0 rfl]; unfold oddR2; rw [iteFalse0 hpm1]
    have hp1_lt : p.1 + 1 < m := Nat.lt_of_le_of_ne hp.1 (fun h => hpm1 (nat_sub_eq_of_eq_add h.symm).symm)
    cases Nat.decEq p.1 0 with
    | isTrue h0 => rw [iteTrue0 h0]; dsimp only [permStep, bumpTorus]; rw [modSmall hp1_lt]; rfl
    | isFalse h0 => rw [iteFalse0 h0]; dsimp only [permStep, bumpTorus]; rw [modSmall hp1_lt]; rfl

/-- Skew-product odometer `Seg` lemma: if `R` steps `(0, y)` through `m` distinct columns
    and returns to `(0, (y + d) % m)` with `d` coprime to `m` (specifically `d = m - 1` or `d = 2` for odd `m`),
    we get a full `m²`-cycle covering `InSq m`. -/
private theorem oddR0_seg {k : Nat} (hk : 1 ≤ k) :
    Seg (oddR0 (2 * k + 1)) (0, 0) (0, 0) ((2 * k + 1) * (2 * k + 1)) (InSq (2 * k + 1)) := by
  let m := 2 * k + 1
  have hm0 : 0 < m := Nat.zero_lt_succ _
  have hm3 : 3 ≤ m := by
    have : 2 * 1 ≤ 2 * k := by rw [Nat.mul_comm 2 1, Nat.mul_comm 2 k]; exact nat_mul_le_mul_right hk 2
    exact Nat.succ_le_succ this
  have hcol : ∀ (y : Nat), y < m →
      Seg (oddR0 m) (0, y) (0, (y + (m - 1)) % m) m (fun p => p.1 < m ∧ p.2 = if p.1 = m - 1 then (y + (m - 2)) % m else y) := by
    intro y hy
    have hrun : ∀ n : Nat, n ≤ m - 2 →
        Seg (oddR0 m) (0, y) (n, y) n (fun p => p.1 < n ∧ p.2 = y) := by
      intro n; induction n with
      | zero => intro _; exact ⟨rfl, fun _ h => False.elim (Nat.not_lt_zero _ h.1)⟩
      | succ n ih =>
        intro hn
        have hprev := ih (Nat.le_of_lt hn)
        have hne1 : n ≠ m - 2 := Nat.ne_of_lt hn
        have hne2 : n ≠ m - 1 := by
          have hm2_le : m - 2 ≤ m - 1 := by rw [← nat_sub_2_add_1 (Nat.le_trans (by decide) hm3)]; exact Nat.le_succ (m - 2)
          exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hn hm2_le)
        have hstep : oddR0 m (n, y) = (n + 1, y) := by
          unfold oddR0; rw [iteFalse0 hne1, iteFalse0 hne2]
        have h1 : Seg (oddR0 m) (n, y) (n + 1, y) 1 (fun p => p = (n, y)) := by
          rw [← hstep]; exact Seg.single (n, y)
        exact Seg.weaken (Seg.trans hprev h1) fun p ⟨hp1, hp2⟩ =>
          match Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hp1) with
          | Or.inl he => Or.inr (by cases p; dsimp only at he hp2; rw [he, hp2])
          | Or.inr hlt => Or.inl ⟨hlt, hp2⟩
    have hm2_step : oddR0 m (m - 2, y) = (m - 1, (y + (m - 2)) % m) := by
      unfold oddR0; rw [iteTrue0 rfl]
    have hm2_eq : m - 2 + 1 = m - 1 := nat_sub_2_add_1 (Nat.le_trans (by decide) hm3)
    have hm1_ne : m - 1 ≠ m - 2 := by rw [← hm2_eq]; exact Nat.ne_of_gt (Nat.lt_succ_self _)
    have hm1_step : oddR0 m (m - 1, (y + (m - 2)) % m) = (0, (y + (m - 1)) % m) := by
      unfold oddR0; rw [iteFalse0 hm1_ne, iteTrue0 rfl]
      dsimp only
      rw [mod_add_mod_left _ 1 m hm0, Nat.add_assoc, hm2_eq]
    have hs1 : Seg (oddR0 m) (m - 2, y) (m - 1, (y + (m - 2)) % m) 1 (fun p => p = (m - 2, y)) := by
      rw [← hm2_step]; exact Seg.single _
    have hs2 : Seg (oddR0 m) (m - 1, (y + (m - 2)) % m) (0, (y + (m - 1)) % m) 1 (fun p => p = (m - 1, (y + (m - 2)) % m)) := by
      rw [← hm1_step]; exact Seg.single _
    have hB := Seg.trans (Seg.trans (hrun (m - 2) (Nat.le_refl _)) hs1) hs2
    have hlen : m - 2 + 1 + 1 = m := by
      rw [Nat.add_assoc]; exact nat_sub_add_cancel (Nat.le_trans (by decide) hm3)
    refine Seg.weaken (Seg.castLen hlen hB) fun p ⟨hp1, hp2⟩ => ?_
    cases Nat.decEq p.1 (m - 1) with
    | isTrue h =>
      rw [iteTrue0 h] at hp2
      exact Or.inr (by cases p; dsimp only at h hp2; rw [h, hp2])
    | isFalse h =>
      rw [iteFalse0 h] at hp2
      cases Nat.decEq p.1 (m - 2) with
      | isTrue h2 => exact Or.inl (Or.inr (by cases p; dsimp only at h2 hp2; rw [h2, hp2]))
      | isFalse h2 =>
        have hlt : p.1 < m - 2 := by
          have hp_le : p.1 ≤ m - 1 := nat_le_sub_of_add_le hp1
          have hp_lt1 : p.1 < m - 1 := Nat.lt_of_le_of_ne hp_le h
          rw [← hm2_eq] at hp_lt1
          exact Nat.lt_of_le_of_ne (Nat.le_of_succ_le_succ hp_lt1) h2
        exact Or.inl (Or.inl ⟨hlt, hp2⟩)
  -- Chain m times! Start at (0, 0), step y -> (y + (m - 1)) % m = (m - r) % m
  let yr : Nat → Nat := fun r => (r * (m - 1)) % m
  have hyr_step : ∀ r, (yr r + (m - 1)) % m = yr (r + 1) := by
    intro r; unfold yr; rw [mod_add_mod_left _ (m - 1) m hm0, Nat.succ_mul]
  have hch := Seg.chain (fun r => (0, yr r)) m
    (fun r p => p.1 < m ∧ p.2 = if p.1 = m - 1 then (yr r + (m - 2)) % m else yr r)
    m (fun r _ => by
      have h := hcol (yr r) (mod_lt_of_pos _ m hm0)
      rw [hyr_step r] at h; exact h)
  have hyr0 : yr 0 = 0 := by unfold yr; rw [Nat.zero_mul]; rfl
  have hyrm : yr m = 0 := by unfold yr; rw [Nat.mul_comm]; exact mod_mul_zero (m - 1) m hm0
  rw [hyr0, hyrm] at hch
  refine Seg.weaken hch fun p ⟨hp1, hp2⟩ => ?_
  -- For any y0 < m, r = (m - y0) % m has yr r = y0!
  have hyr_hit : ∀ y0 : Nat, y0 < m → ∃ r : Nat, r < m ∧ yr r = y0 := by
    intro y0 hy0
    let r := (m - y0) % m
    refine ⟨r, mod_lt_of_pos _ m hm0, ?_⟩
    unfold yr
    have hmul : ∀ a : Nat, (a * (m - 1) + a) % m = 0 := by
      intro a
      have h1 : a * (m - 1) + a = a * m := by
        rw [← Nat.mul_succ]; exact congrArg (a * ·) (nat_sub_add_cancel hm0)
      rw [h1]; exact mod_mul_zero a m hm0
    have h1 : (r * (m - 1)) % m = (r * (m - 1) + r + y0) % m := by
      have hr_add : (r + y0) % m = 0 := by
        unfold r
        rw [mod_add_mod_left _ y0 m hm0, nat_sub_add_cancel (Nat.le_of_lt hy0), mod_self_zero m hm0]
      rw [Nat.add_assoc, ← mod_add_mod_right _ (r + y0) m hm0, hr_add, Nat.add_zero]
    rw [h1, ← mod_add_mod_left _ y0 m hm0, hmul r, Nat.zero_add, modSmall hy0]
  cases Nat.decEq p.1 (m - 1) with
  | isTrue h =>
    rcases hyr_hit ((p.2 + 2) % m) (mod_lt_of_pos _ m hm0) with ⟨r, hr, hry⟩
    refine ⟨r, hr, hp1, ?_⟩
    rw [iteTrue0 h, hry, mod_add_mod_left _ (m - 2) m hm0, Nat.add_assoc,
        Nat.add_comm 2 (m - 2), nat_sub_add_cancel (Nat.le_trans (by decide) hm3),
        mod_add_right _ m hm0, modSmall hp2]
  | isFalse h =>
    rcases hyr_hit p.2 hp2 with ⟨r, hr, hry⟩
    exact ⟨r, hr, hp1, by rw [iteFalse0 h, hry]⟩

private theorem oddR1_seg {k : Nat} (hk : 1 ≤ k) :
    Seg (oddR1 (2 * k + 1)) (0, 0) (0, 0) ((2 * k + 1) * (2 * k + 1)) (InSq (2 * k + 1)) := by
  let m := 2 * k + 1
  have hm0 : 0 < m := Nat.zero_lt_succ _
  have hm3 : 3 ≤ m := by
    have : 2 * 1 ≤ 2 * k := by rw [Nat.mul_comm 2 1, Nat.mul_comm 2 k]; exact nat_mul_le_mul_right hk 2
    exact Nat.succ_le_succ this
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm3
  -- Starting from (0, y), stepping m times:
  -- after t steps (0 <= t < m), x_t = (t * (m - 2)) % m, y_t = (y + 2 * t) % m!
  -- Notice x_t = 2 iff t = m - 1!
  let xt : Nat → Nat := fun t => (t * (m - 2)) % m
  have hxt_step : ∀ t, (xt t + (m - 2)) % m = xt (t + 1) := by
    intro t; unfold xt; rw [mod_add_mod_left _ (m - 2) m hm0, Nat.succ_mul]
  have hxt_2 : ∀ t, t < m → (xt t = 2 ↔ t = m - 1) := by
    intro t ht
    -- Note 2 * (m - t) ≡ t * (m - 2) (mod m) because t*(m-2) + 2*t = t*m!
    have hsum : ∀ a, (a * (m - 2) + 2 * a) % m = 0 := by
      intro a
      have h1 : a * (m - 2) + 2 * a = a * m := by
        rw [Nat.mul_comm 2 a, ← Nat.mul_add, nat_sub_add_cancel hm2]
      rw [h1]; exact mod_mul_zero a m hm0
    constructor
    · intro h2
      have h0 : (2 + 2 * t) % m = 0 := by
        have hx : (xt t + 2 * t) % m = 0 := by
          unfold xt; rw [mod_add_mod_left _ (2 * t) m hm0]; exact hsum t
        rw [h2] at hx; exact hx
      have h2t : 2 + 2 * t = 2 * (t + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      rw [h2t] at h0
      have hle : t + 1 ≤ m := ht
      cases Nat.eq_or_lt_of_le hle with
      | inl he => exact (nat_sub_eq_of_eq_add he.symm).symm
      | inr hlt =>
        have hlt2m : 2 * (t + 1) < m + m := by
          have hmul := nat_mul_lt_mul_right hlt (by decide : 0 < 2)
          rw [Nat.mul_comm (t + 1) 2, Nat.mul_comm m 2] at hmul
          have h2m : 2 * m = m + m := by rw [Nat.succ_mul, Nat.one_mul]
          rw [h2m] at hmul; exact hmul
        cases Nat.lt_or_ge (2 * (t + 1)) m with
        | inl hsm =>
          rw [modSmall hsm] at h0
          rw [Nat.mul_succ] at h0; exact False.elim (Nat.noConfusion h0)
        | inr hge =>
          have hsub_lt : 2 * (t + 1) - m < m := nat_sub_lt_of_lt hge hlt2m
          rw [modStep hm0 hge, modSmall hsub_lt] at h0
          have heq : 2 * (t + 1) = m := by have h := nat_sub_add_cancel hge; rw [h0, Nat.zero_add] at h; exact h.symm
          have hpar : ∀ a b : Nat, 2 * a ≠ 2 * b + 1 := by
            intro a; induction a with
            | zero => intro b h; exact Nat.noConfusion h
            | succ a ih =>
              intro b h; cases b with
              | zero => rw [Nat.mul_succ] at h; exact Nat.noConfusion (Nat.succ.inj h)
              | succ b => rw [Nat.mul_succ, Nat.mul_succ] at h; exact ih b (Nat.succ.inj (Nat.succ.inj h))
          exact False.elim (hpar (t + 1) k heq)
    · intro htm1; rw [htm1]; unfold xt
      have h2 : (m - 1) * (m - 2) = (m - 3) * m + 2 := by
        have hmul : (m - 1) * (m - 2) + 2 * (m - 1) = (m - 1) * m := by
          rw [Nat.mul_comm 2 (m - 1), ← Nat.mul_add, nat_sub_add_cancel hm2]
        have hrhs : ((m - 3) * m + 2) + 2 * (m - 1) = (m - 1) * m := by
          have h2m1 : 2 + 2 * (m - 1) = 2 * m := by
            rw [Nat.add_comm 2, ← Nat.mul_succ]; exact congrArg (2 * ·) (nat_sub_add_cancel hm0)
          rw [Nat.add_assoc, h2m1, ← nat_add_mul, nat_sub_3_add_2 hm3]
        exact nat_add_right_cancel (hmul.trans hrhs.symm)
      rw [h2, mod_mul_add (m - 3) 2 m hm0, modSmall (Nat.lt_of_lt_of_le (by decide) hm3)]
  have hcol : ∀ y : Nat, y < m →
      Seg (oddR1 m) (0, y) (0, (y + (m - 1)) % m) m
        (fun p => ∃ t : Nat, t < m ∧ p = (xt t, (y + 2 * t) % m)) := by
    intro y hy
    have hrun : ∀ n : Nat, n ≤ m - 1 →
        Seg (oddR1 m) (0, y) (xt n, (y + 2 * n) % m) n
          (fun p => ∃ t : Nat, t < n ∧ p = (xt t, (y + 2 * t) % m)) := by
      intro n; induction n with
      | zero =>
        intro _
        have hxt0 : xt 0 = 0 := by unfold xt; rw [Nat.zero_mul]; rfl
        exact ⟨by change (0, y) = _; rw [hxt0, Nat.mul_zero, Nat.add_zero, modSmall hy],
          fun _ ⟨_, h, _⟩ => False.elim (Nat.not_lt_zero _ h)⟩
      | succ n ih =>
        intro hn
        have hprev := ih (Nat.le_of_lt hn)
        have hne2 : xt n ≠ 2 := fun h =>
          Nat.ne_of_lt hn ((hxt_2 n (Nat.lt_of_lt_of_le hn (Nat.sub_le m 1))).1 h)
        have hstep : oddR1 m (xt n, (y + 2 * n) % m) = (xt (n + 1), (y + 2 * (n + 1)) % m) := by
          unfold oddR1; rw [iteFalse0 hne2]
          dsimp only
          rw [hxt_step n, mod_add_mod_left _ 2 m hm0, Nat.add_assoc, ← Nat.mul_succ]
        have h1 : Seg (oddR1 m) (xt n, (y + 2 * n) % m) (xt (n + 1), (y + 2 * (n + 1)) % m) 1
            (fun p => p = (xt n, (y + 2 * n) % m)) := by rw [← hstep]; exact Seg.single _
        exact Seg.weaken (Seg.trans hprev h1) fun p ⟨t, ht, hpt⟩ =>
          match Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ ht) with
          | Or.inl he => Or.inr (by rw [hpt, he])
          | Or.inr hlt => Or.inl ⟨t, hlt, hpt⟩
    have hm1_lt : m - 1 < m := nat_sub_1_lt hm0
    have hlast_step : oddR1 m (xt (m - 1), (y + 2 * (m - 1)) % m) = (0, (y + (m - 1)) % m) := by
      unfold oddR1; rw [iteTrue0 ((hxt_2 (m - 1) hm1_lt).2 rfl)]
      dsimp only
      rw [mod_add_mod_left _ 1 m hm0, Nat.add_assoc]
      have h1 : 2 * (m - 1) + 1 = m + (m - 1) := by
        rw [Nat.succ_mul, Nat.one_mul, Nat.add_assoc, nat_sub_add_cancel hm0, Nat.add_comm (m - 1) m]
      rw [h1, ← Nat.add_assoc, Nat.add_comm y m, Nat.add_assoc, mod_add_left _ m hm0]
    have hsl : Seg (oddR1 m) (xt (m - 1), (y + 2 * (m - 1)) % m) (0, (y + (m - 1)) % m) 1
        (fun p => p = (xt (m - 1), (y + 2 * (m - 1)) % m)) := by
      rw [← hlast_step]; exact Seg.single _
    have htr := Seg.trans (hrun (m - 1) (Nat.le_refl _)) hsl
    refine Seg.weaken (Seg.castLen (nat_sub_add_cancel hm0) htr) fun p ⟨t, ht, hpt⟩ => ?_
    cases Nat.eq_or_lt_of_le (nat_le_sub_of_add_le (b := 1) ht) with
    | inl he => exact Or.inr (by rw [hpt, he])
    | inr hlt => exact Or.inl ⟨t, hlt, hpt⟩
  let yr : Nat → Nat := fun r => (r * (m - 1)) % m
  have hyr_step : ∀ r, (yr r + (m - 1)) % m = yr (r + 1) := by
    intro r; unfold yr; rw [mod_add_mod_left _ (m - 1) m hm0, Nat.succ_mul]
  have hch := Seg.chain (fun r => (0, yr r)) m
    (fun r p => ∃ t : Nat, t < m ∧ p = (xt t, (yr r + 2 * t) % m))
    m (fun r _ => by have h := hcol (yr r) (mod_lt_of_pos _ m hm0); rw [hyr_step r] at h; exact h)
  have hyr0 : yr 0 = 0 := by unfold yr; rw [Nat.zero_mul]; rfl
  have hyrm : yr m = 0 := by unfold yr; rw [Nat.mul_comm]; exact mod_mul_zero (m - 1) m hm0
  rw [hyr0, hyrm] at hch
  refine Seg.weaken hch fun p ⟨hp1, hp2⟩ => ?_
  -- Find t < m with xt t = p.1! Since m = 2*k + 1, k * (m - 2) ≡ (m - 2*k) * ... actually (-2)⁻¹ = k mod (2k+1)!!
  -- Check: (k * (2k - 1)) = k*(2k+1) - 2k ≡ 1 (mod 2k+1)!! So t = (k * p.1) % m has xt t = p.1!!
  have hinv2 : (k * (m - 2)) % m = 1 := by
    have h1 : k * (m - 2) + 2 * k = k * m := by
      rw [Nat.mul_comm 2 k, ← Nat.mul_add, nat_sub_add_cancel hm2]
    have h2 : k * (m - 2) = (k - 1) * m + 1 := by
      have h3 : ((k - 1) * m + 1) + 2 * k = k * m := by
        rw [Nat.add_assoc, Nat.add_comm 1 (2 * k)]
        change (k - 1) * m + m = k * m
        rw [← Nat.succ_mul]; exact congrArg (· * m) (nat_sub_add_cancel hk)
      exact nat_add_right_cancel (h1.trans h3.symm)
    rw [h2, mod_mul_add (k - 1) 1 m hm0, modSmall (Nat.lt_of_lt_of_le (by decide) hm3)]
  let t := (k * p.1) % m
  have ht_lt : t < m := mod_lt_of_pos _ m hm0
  have hxt_t : xt t = p.1 := by
    unfold xt t
    have hmod_mul : ∀ a b, ((a % m) * b) % m = (a * b) % m := by
      intro a b; induction b with
      | zero => rfl
      | succ b ih => rw [Nat.mul_succ, Nat.mul_succ, ← mod_add_mod_left _ (a % m) m hm0, ih, mod_add_mod_left _ _ m hm0, mod_add_mod_right _ a m hm0]
    rw [hmod_mul, nat_mul_assoc, Nat.mul_comm p.1 (m - 2), ← nat_mul_assoc, ← hmod_mul, hinv2, Nat.one_mul, modSmall hp1]
  -- Now find r < m with (yr r + 2 * t) % m = p.2!
  -- Notice yr r = (r * (m - 1)) % m, so for y0 = (p.2 + m - (2 * t) % m) % m, r = (m - y0) % m gives yr r = y0!
  let y0 := (p.2 + (m - (2 * t) % m)) % m
  have hy0_lt : y0 < m := mod_lt_of_pos _ m hm0
  let r := (m - y0) % m
  have hr_lt : r < m := mod_lt_of_pos _ m hm0
  have hyr_r : yr r = y0 := by
    unfold yr r
    have hmul : (r * (m - 1) + r) % m = 0 := by
      have h1 : r * (m - 1) + r = r * m := by
        rw [← Nat.mul_succ]; exact congrArg (r * ·) (nat_sub_add_cancel hm0)
      rw [h1]; exact mod_mul_zero r m hm0
    have hr_add : ((m - y0) % m + y0) % m = 0 := by
      rw [mod_add_mod_left _ y0 m hm0, nat_sub_add_cancel (Nat.le_of_lt hy0_lt), mod_self_zero m hm0]
    have h1 : (((m - y0) % m) * (m - 1)) % m = (((m - y0) % m) * (m - 1) + (m - y0) % m + y0) % m := by
      rw [Nat.add_assoc, ← mod_add_mod_right _ ((m - y0) % m + y0) m hm0, hr_add, Nat.add_zero]
    rw [h1, ← mod_add_mod_left _ y0 m hm0, hmul, Nat.zero_add, modSmall hy0_lt]
  refine ⟨r, hr_lt, t, ht_lt, ?_⟩
  have hy_eq : (yr r + 2 * t) % m = p.2 := by
    rw [hyr_r]; unfold y0
    rw [mod_add_mod_left _ (2 * t) m hm0, ← mod_add_mod_right _ (2 * t) m hm0, Nat.add_assoc,
        nat_sub_add_cancel (Nat.le_of_lt (mod_lt_of_pos (2 * t) m hm0)), mod_add_right _ m hm0, modSmall hp2]
  cases p; dsimp only at hxt_t hy_eq; rw [hxt_t, hy_eq]

private theorem oddR2_seg {k : Nat} (hk : 1 ≤ k) :
    Seg (oddR2 (2 * k + 1)) (0, 0) (0, 0) ((2 * k + 1) * (2 * k + 1)) (InSq (2 * k + 1)) := by
  let m := 2 * k + 1
  have hm0 : 0 < m := Nat.zero_lt_succ _
  have hm3 : 3 ≤ m := by
    have : 2 * 1 ≤ 2 * k := by rw [Nat.mul_comm 2 1, Nat.mul_comm 2 k]; exact nat_mul_le_mul_right hk 2
    exact Nat.succ_le_succ this
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm3
  have hcol : ∀ y : Nat, y < m →
      Seg (oddR2 m) (0, y) (0, (y + 2) % m) m
        (fun p => p.1 < m ∧ p.2 = (y + p.1 * (m - 2)) % m) := by
    intro y hy
    have hrun : ∀ n : Nat, n ≤ m - 1 →
        Seg (oddR2 m) (0, y) (n, (y + n * (m - 2)) % m) n
          (fun p => p.1 < n ∧ p.2 = (y + p.1 * (m - 2)) % m) := by
      intro n; induction n with
      | zero =>
        intro _; exact ⟨by change (0, y) = _; rw [Nat.zero_mul, Nat.add_zero, modSmall hy],
          fun _ h => False.elim (Nat.not_lt_zero _ h.1)⟩
      | succ n ih =>
        intro hn
        have hprev := ih (Nat.le_of_lt hn)
        have hne : n ≠ m - 1 := Nat.ne_of_lt hn
        have hstep : oddR2 m (n, (y + n * (m - 2)) % m) = (n + 1, (y + (n + 1) * (m - 2)) % m) := by
          unfold oddR2; rw [iteFalse0 hne]; dsimp only
          rw [mod_add_mod_left _ (m - 2) m hm0, Nat.add_assoc, ← Nat.succ_mul]
        have h1 : Seg (oddR2 m) (n, (y + n * (m - 2)) % m) (n + 1, (y + (n + 1) * (m - 2)) % m) 1
            (fun p => p = (n, (y + n * (m - 2)) % m)) := by rw [← hstep]; exact Seg.single _
        exact Seg.weaken (Seg.trans hprev h1) fun p ⟨hp1, hp2⟩ =>
          match Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hp1) with
          | Or.inl he => Or.inr (by cases p; dsimp only at he hp2; rw [hp2, he])
          | Or.inr hlt => Or.inl ⟨hlt, hp2⟩
    have hm1_mod : ((m - 1) * (m - 2)) % m = 2 := by
      have hmul : (m - 1) * (m - 2) + 2 * (m - 1) = (m - 1) * m := by
        rw [Nat.mul_comm 2 (m - 1), ← Nat.mul_add, nat_sub_add_cancel hm2]
      have hrhs : ((m - 3) * m + 2) + 2 * (m - 1) = (m - 1) * m := by
        have h2m1 : 2 + 2 * (m - 1) = 2 * m := by
          rw [Nat.add_comm 2, ← Nat.mul_succ]; exact congrArg (2 * ·) (nat_sub_add_cancel hm0)
        rw [Nat.add_assoc, h2m1, ← nat_add_mul, nat_sub_3_add_2 hm3]
      rw [nat_add_right_cancel (hmul.trans hrhs.symm), mod_mul_add (m - 3) 2 m hm0,
          modSmall (Nat.lt_of_lt_of_le (by decide) hm3)]
    have hlast_step : oddR2 m (m - 1, (y + (m - 1) * (m - 2)) % m) = (0, (y + 2) % m) := by
      unfold oddR2; rw [iteTrue0 rfl]; dsimp only
      rw [← mod_add_mod_right y _ m hm0, hm1_mod]
    have hsl : Seg (oddR2 m) (m - 1, (y + (m - 1) * (m - 2)) % m) (0, (y + 2) % m) 1
        (fun p => p = (m - 1, (y + (m - 1) * (m - 2)) % m)) := by
      rw [← hlast_step]; exact Seg.single _
    have htr := Seg.trans (hrun (m - 1) (Nat.le_refl _)) hsl
    refine Seg.weaken (Seg.castLen (nat_sub_add_cancel hm0) htr) fun p ⟨hp1, hp2⟩ => ?_
    cases Nat.eq_or_lt_of_le (nat_le_sub_of_add_le (b := 1) hp1) with
    | inl he => exact Or.inr (by cases p; dsimp only at he hp2; rw [hp2, he])
    | inr hlt => exact Or.inl ⟨hlt, hp2⟩
  -- Chain m times with yr r = (2 * r) % m! Since m = 2*k+1 is odd, 2 * (k + 1) = m + 1 ≡ 1 (mod m)!
  let yr : Nat → Nat := fun r => (2 * r) % m
  have hyr_step : ∀ r, (yr r + 2) % m = yr (r + 1) := by
    intro r; unfold yr; rw [mod_add_mod_left _ 2 m hm0, ← Nat.mul_succ]
  have hch := Seg.chain (fun r => (0, yr r)) m
    (fun r p => p.1 < m ∧ p.2 = (yr r + p.1 * (m - 2)) % m)
    m (fun r _ => by have h := hcol (yr r) (mod_lt_of_pos _ m hm0); rw [hyr_step r] at h; exact h)
  have hyr0 : yr 0 = 0 := rfl
  have hyrm : yr m = 0 := by unfold yr; exact mod_mul_zero 2 m hm0
  rw [hyr0, hyrm] at hch
  refine Seg.weaken hch fun p ⟨hp1, hp2⟩ => ?_
  -- Solve (2 * r + p.1 * (m - 2)) % m = p.2 -> 2 * r ≡ p.2 + 2 * p.1 (mod m), so r = ((k + 1) * (p.2 + 2 * p.1)) % m!
  let target := (p.2 + 2 * p.1) % m
  let r := ((k + 1) * target) % m
  refine ⟨r, mod_lt_of_pos _ m hm0, hp1, ?_⟩
  have h2r : yr r = target := by
    unfold yr r
    have hmod_mul_r : ∀ a b, (a * (b % m)) % m = (a * b) % m := by
      intro a b; rw [Nat.mul_comm a (b % m), Nat.mul_comm a b]
      induction a with
      | zero => rfl
      | succ a ih => rw [Nat.mul_succ, Nat.mul_succ, ← mod_add_mod_left _ (b % m) m hm0, ih, mod_add_mod_left _ _ m hm0, mod_add_mod_right _ b m hm0]
    rw [hmod_mul_r, ← nat_mul_assoc]
    have h2k1 : 2 * (k + 1) = m + 1 := by rw [Nat.mul_succ]
    rw [h2k1, nat_add_mul, Nat.one_mul, Nat.mul_comm m target, mod_mul_add target target m hm0]
    exact modSmall (mod_lt_of_pos _ m hm0)
  rw [h2r]; unfold target
  rw [mod_add_mod_left _ (p.1 * (m - 2)) m hm0, Nat.add_assoc]
  have hcancel : 2 * p.1 + p.1 * (m - 2) = p.1 * m := by
    rw [Nat.mul_comm 2 p.1, ← Nat.mul_add, Nat.add_comm 2 (m - 2), nat_sub_add_cancel hm2]
  rw [hcancel, Nat.add_comm p.2 (p.1 * m), mod_mul_add p.1 p.2 m hm0, modSmall hp2]

private theorem odd_step_cycles {k : Nat} (hk : 1 ≤ k) :
    IsDirectedHamiltonianCycle (2 * k + 1) (oddStep (2 * k + 1) .c0) ∧
    IsDirectedHamiltonianCycle (2 * k + 1) (oddStep (2 * k + 1) .c1) ∧
    IsDirectedHamiltonianCycle (2 * k + 1) (oddStep (2 * k + 1) .c2) := by
  let m := 2 * k + 1
  have hm0 : 0 < m := Nat.zero_lt_succ _
  have hm3 : 3 ≤ m := Nat.succ_le_succ (by rw [Nat.mul_comm 2 k]; exact nat_mul_le_mul_right hk 2)
  exact ⟨hamCycle_of_return_map hm0 (fun v _ => permStep_is_bump m (oddPerm m v) .c0 v)
      (fun _ hv => oddInv_in hm0 .c0 hv) (fun _ hv => oddStep_oddInv hm0 .c0 hv)
      (fun _ hp => odd_ret_c0 hm3 hp) (fun _ hp => oddR0_in hm3 hp) (oddR0_seg hk),
    hamCycle_of_return_map hm0 (fun v _ => permStep_is_bump m (oddPerm m v) .c1 v)
      (fun _ hv => oddInv_in hm0 .c1 hv) (fun _ hv => oddStep_oddInv hm0 .c1 hv)
      (fun _ hp => odd_ret_c1 hm3 hp) (fun p _ => oddR1_in hm3 p) (oddR1_seg hk),
    hamCycle_of_return_map hm0 (fun v _ => permStep_is_bump m (oddPerm m v) .c2 v)
      (fun _ hv => oddInv_in hm0 .c2 hv) (fun _ hv => oddStep_oddInv hm0 .c2 hv)
      (fun _ hp => odd_ret_c2 hm3 hp) (fun _ hp => oddR2_in hm3 hp) (oddR2_seg hk)⟩

theorem odd_torus_three_hamiltonian_cycles (k : Nat) (hk : 1 ≤ k) :
    HasThreeHamiltonianCycles (2 * k + 1) := by
  have hm3 : 3 ≤ 2 * k + 1 := Nat.succ_le_succ (by rw [Nat.mul_comm 2 k]; exact nat_mul_le_mul_right hk 2)
  have ⟨hc0, hc1, hc2⟩ := odd_step_cycles hk
  exact hasThree_of_perm (Nat.le_trans (by decide) hm3) (oddPerm (2 * k + 1)) hc0 hc1 hc2


/-! ## 4. Even Moduli `m = 2k ≥ 4`: Odd-Sign Layer `L*` & Kempe Splice Construction -/

private theorem nat_pos_of_ne_zero {x : Nat} (h : x ≠ 0) : 0 < x := by
  cases x with
  | zero => exact False.elim (h rfl)
  | succ _ => exact Nat.zero_lt_succ _

private theorem nat_lt_sub1_of_ne {x m : Nat} (hx : x < m) (hne : x ≠ m - 1) : x < m - 1 := by
  have hle : x ≤ m - 1 := nat_le_sub_of_add_le (b := 1) hx
  cases Nat.eq_or_lt_of_le hle with
  | inl he => exact False.elim (hne he)
  | inr hlt => exact hlt

private theorem nat_sub_1_ne_0 {m : Nat} (hm : 2 ≤ m) : m - 1 ≠ 0 := by
  cases m with
  | zero => exact False.elim (Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le (by decide) hm))
  | succ m' => cases m' with
    | zero => exact False.elim (Nat.not_lt_zero 0 (Nat.lt_of_succ_lt_succ hm))
    | succ _ => exact Nat.noConfusion

private theorem nat_sub_2_lt_sub_1 {m : Nat} (hm : 2 ≤ m) : m - 2 < m - 1 := by
  rw [← nat_sub_2_add_1 hm]; exact Nat.lt_succ_self _

private theorem nat_sub_1_ne_sub_2 {m : Nat} (hm : 2 ≤ m) : m - 1 ≠ m - 2 :=
  Nat.ne_of_gt (nat_sub_2_lt_sub_1 hm)

private theorem nat_sub_2_ne_0 {m : Nat} (hm : 3 ≤ m) : m - 2 ≠ 0 := by
  have h : 1 ≤ m - 2 := nat_le_sub_of_add_le (by rw [Nat.add_comm]; exact hm)
  exact Nat.ne_of_gt h

private theorem nat_sub_3_lt_sub_2 {m : Nat} (hm : 3 ≤ m) : m - 3 < m - 2 := by
  have h1 : m - 3 + 1 = m - 2 := by
    have h2 : m - 3 + 1 + 1 = m - 2 + 1 := by
      rw [Nat.add_assoc, nat_sub_3_add_2 hm, nat_sub_2_add_1 (Nat.le_trans (by decide) hm)]
    exact Nat.succ.inj h2
  rw [← h1]; exact Nat.lt_succ_self _

private theorem nat_sub1_eq_sub2_iff {x m : Nat} (hm : 2 ≤ m) (hx : 0 < x) :
    x - 1 = m - 2 ↔ x = m - 1 := by
  constructor
  · intro h
    have h1 := congrArg (· + 1) h
    rw [nat_sub_add_cancel hx, nat_sub_2_add_1 hm] at h1
    exact h1
  · intro h; rw [h]; exact nat_sub_eq_of_eq_add (nat_sub_2_add_1 hm).symm

private theorem nat_sub1_ne_sub1 {x m : Nat} (hx : x < m) (h0 : 0 < x) : x - 1 ≠ m - 1 := by
  intro h
  have hm0 : 0 < m := Nat.lt_of_lt_of_le h0 (Nat.le_of_lt hx)
  have h1 := congrArg (· + 1) h
  rw [nat_sub_add_cancel h0, nat_sub_add_cancel hm0] at h1
  rw [h1] at hx; exact Nat.lt_irrefl m hx

private theorem nat_sub1_add_eq_iff {x y m : Nat} (hm : 2 ≤ m) (hx : 0 < x) :
    x - 1 + y = m - 2 ↔ x + y = m - 1 := by
  constructor
  · intro h
    have h1 := congrArg (· + 1) h
    rw [Nat.add_assoc, Nat.add_comm y 1, ← Nat.add_assoc, nat_sub_add_cancel hx, nat_sub_2_add_1 hm] at h1
    exact h1
  · intro h
    have h1 : x - 1 + y + 1 = m - 2 + 1 := by
      rw [Nat.add_assoc, Nat.add_comm y 1, ← Nat.add_assoc, nat_sub_add_cancel hx, nat_sub_2_add_1 hm]; exact h
    exact Nat.succ.inj h1

private theorem nat_add_sub1_eq_iff {x y m : Nat} (hm : 2 ≤ m) (hy : 0 < y) :
    x + (y - 1) = m - 2 ↔ x + y = m - 1 := by
  rw [Nat.add_comm x (y - 1), Nat.add_comm x y]; exact nat_sub1_add_eq_iff hm hy

private theorem decMod_pos {m x : Nat} (hx : 0 < x) : decMod m x = x - 1 := by
  unfold decMod; rw [iteFalse0 (Nat.ne_of_gt hx)]

private theorem inc_mod_of_ne {x m : Nat} (hx : x < m) (hne : x ≠ m - 1) :
    (x + 1) % m = x + 1 := by
  rw [inc_mod_eq hx, iteFalse0 (fun h => hne (nat_sub_eq_of_eq_add h.symm).symm)]

private theorem inc_mod_top {m : Nat} (hm : 0 < m) : (m - 1 + 1) % m = 0 := by
  rw [nat_sub_add_cancel hm, mod_self_zero m hm]

private theorem liftS0_k_eq_1 {m i j : Nat} (hm : 3 ≤ m) (hi : i < m) (hj : j < m) :
    (liftS0 m (i, j)).k = 1 ↔ i + j = m - 1 := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have h1lt : 1 < m := Nat.lt_of_lt_of_le (by decide) hm
  unfold liftS0; dsimp only
  have hle : i + j ≤ m + m := Nat.le_of_lt (Nat.lt_trans (nat_add_lt_add_right hi j) (nat_add_lt_add_left hj m))
  constructor
  · intro hk
    have hsum : (i + j + 1) % m = 0 := by
      rw [← hk, mod_add_mod_right (i + j) _ m hm0, Nat.add_comm (i + j), nat_sub_add_cancel hle]
      have h2m : m + m = 2 * m := by rw [Nat.succ_mul, Nat.one_mul]
      rw [h2m]; exact mod_mul_zero 2 m hm0
    have hlt2m : i + j + 1 < m + m := by
      have h1 : i + 1 ≤ m := hi
      have := Nat.lt_of_le_of_lt (nat_add_le_add_right h1 j) (nat_add_lt_add_left hj m)
      rw [Nat.add_assoc, Nat.add_comm 1 j, ← Nat.add_assoc] at this; exact this
    cases Nat.lt_or_ge (i + j + 1) m with
    | inl hlt => rw [modSmall hlt] at hsum; exact False.elim (Nat.noConfusion hsum)
    | inr hge =>
      have hsub : i + j + 1 - m < m := nat_sub_lt_of_lt hge hlt2m
      rw [modStep hm0 hge, modSmall hsub] at hsum
      have heq : i + j + 1 = m := by have h := nat_sub_add_cancel hge; rw [hsum, Nat.zero_add] at h; exact h.symm
      exact (nat_sub_eq_of_eq_add heq.symm).symm
  · intro heq
    rw [heq, nat_add_sub_assoc (Nat.sub_le m 1)]
    have h1 : m - (m - 1) = 1 := nat_sub_eq_of_eq_add (by rw [Nat.add_comm 1 (m - 1), nat_sub_add_cancel hm0])
    rw [h1, mod_add_left 1 m hm0, modSmall h1lt]

private theorem liftS0_k_eq_2 {m i j : Nat} (hm : 4 ≤ m) (hi : i < m) (hj : j < m) :
    (liftS0 m (i, j)).k = 2 ↔ i + j = m - 2 ∨ (i = m - 1 ∧ j = m - 1) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have h2lt : 2 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hadd2 : ∀ a b : Nat, (a + 1) + (b + 1) = a + b + 2 := fun a b => by
    rw [Nat.add_assoc a 1 (b + 1), Nat.add_comm 1 (b + 1), ← Nat.add_assoc a (b + 1) 1,
        ← Nat.add_assoc a b 1, Nat.add_assoc (a + b) 1 1]
  unfold liftS0; dsimp only
  have hle : i + j ≤ m + m := Nat.le_of_lt (Nat.lt_trans (nat_add_lt_add_right hi j) (nat_add_lt_add_left hj m))
  constructor
  · intro hk
    have hsum : (i + j + 2) % m = 0 := by
      rw [← hk, mod_add_mod_right (i + j) _ m hm0, Nat.add_comm (i + j), nat_sub_add_cancel hle]
      have h2m : m + m = 2 * m := by rw [Nat.succ_mul, Nat.one_mul]
      rw [h2m]; exact mod_mul_zero 2 m hm0
    have hle2m : i + j + 2 ≤ m + m := by
      rw [← hadd2]; exact Nat.le_trans (nat_add_le_add_right hi (j + 1)) (nat_add_le_add_left hj m)
    cases Nat.eq_or_lt_of_le hle2m with
    | inl h2m =>
      refine Or.inr ⟨?_, ?_⟩
      · cases Nat.decEq i (m - 1) with
        | isTrue h => exact h
        | isFalse h =>
          have hi1 : i + 1 < m := Nat.lt_of_le_of_ne hi (fun h' => h (nat_sub_eq_of_eq_add h'.symm).symm)
          have hlt : i + j + 2 < m + m := by
            rw [← hadd2]; exact Nat.lt_of_lt_of_le (nat_add_lt_add_right hi1 (j + 1)) (nat_add_le_add_left hj m)
          rw [h2m] at hlt; exact False.elim (Nat.lt_irrefl _ hlt)
      · cases Nat.decEq j (m - 1) with
        | isTrue h => exact h
        | isFalse h =>
          have hj1 : j + 1 < m := Nat.lt_of_le_of_ne hj (fun h' => h (nat_sub_eq_of_eq_add h'.symm).symm)
          have hlt : i + j + 2 < m + m := by
            rw [← hadd2]; exact Nat.lt_of_le_of_lt (nat_add_le_add_right hi (j + 1)) (nat_add_lt_add_left hj1 m)
          rw [h2m] at hlt; exact False.elim (Nat.lt_irrefl _ hlt)
    | inr hlt2m =>
      cases Nat.lt_or_ge (i + j + 2) m with
      | inl hlt => rw [modSmall hlt] at hsum; exact False.elim (Nat.noConfusion hsum)
      | inr hge =>
        have hsub : i + j + 2 - m < m := nat_sub_lt_of_lt hge hlt2m
        rw [modStep hm0 hge, modSmall hsub] at hsum
        have heq : i + j + 2 = m := by have h := nat_sub_add_cancel hge; rw [hsum, Nat.zero_add] at h; exact h.symm
        exact Or.inl (nat_sub_eq_of_eq_add heq.symm).symm
  · intro h
    rcases h with heq | ⟨hi1, hj1⟩
    · rw [heq, nat_add_sub_assoc (Nat.sub_le m 2)]
      have h1 : m - (m - 2) = 2 := nat_sub_eq_of_eq_add (by rw [Nat.add_comm 2 (m - 2), nat_sub_add_cancel hm2])
      rw [h1, mod_add_left 2 m hm0, modSmall h2lt]
    · rw [hi1, hj1]
      have hsum : m + m = (m - 1 + (m - 1)) + 2 := by
        rw [← hadd2 (m - 1) (m - 1), nat_sub_add_cancel hm0]
      have hsub : m + m - (m - 1 + (m - 1)) = 2 := by
        rw [Nat.add_comm (m - 1 + (m - 1)) 2] at hsum
        exact nat_sub_eq_of_eq_add hsum
      rw [hsub, modSmall h2lt]

/-- Odd-sign bijective layer-0 permutation `L*(m, i, j)` for all `m ≥ 4`:
    `0=(0,1,2), 1=(0,2,1), 2=(1,0,2), 3=(1,2,0), 4=(2,0,1), 5=(2,1,0)`. -/
private def lStarPerm (m i j : Nat) : Nat :=
  if i = m - 1 then
    if j = 0 then 4 else if j = m - 1 then 5 else 1
  else if j = m - 1 then
    if i = 0 then 3 else if i = m - 2 then 4 else 5
  else if i + j = m - 2 then
    if i = m - 2 then 3 else 2
  else 0

private theorem ite_sat {P : Prop} [d : Decidable P] {α : Type} {a b : α} {Q : α → Prop}
    (h1 : P → Q a) (h2 : ¬ P → Q b) : Q (if P then a else b) := by
  cases d with
  | isTrue h => exact h1 h
  | isFalse h => exact h2 h

private def invLStar (m : Nat) (c : Coord3) (v : TorusV) : TorusV :=
  match c with
  | .c0 =>
    if v.i = m - 1 then
      if v.j = 0 then unbumpTorus m .c2 v
      else if v.j = m - 1 then unbumpTorus m .c2 v
      else unbumpTorus m .c0 v
    else if v.j = m - 1 then
      if v.i = 0 then unbumpTorus m .c1 v else unbumpTorus m .c2 v
    else if v.i = 0 then
      if v.j = 0 then unbumpTorus m .c1 v else unbumpTorus m .c0 v
    else if v.i + v.j = m - 1 then unbumpTorus m .c1 v
    else unbumpTorus m .c0 v
  | .c1 =>
    if v.i = m - 1 then
      if v.j = 0 then unbumpTorus m .c1 v
      else if v.j = m - 1 then unbumpTorus m .c0 v
      else unbumpTorus m .c2 v
    else if v.i = 0 then
      if v.j = 0 then unbumpTorus m .c0 v
      else if v.j = m - 1 then unbumpTorus m .c2 v
      else unbumpTorus m .c1 v
    else if v.i + v.j = m - 1 then unbumpTorus m .c0 v
    else if v.j = 0 then
      if v.i = m - 2 then unbumpTorus m .c2 v else unbumpTorus m .c1 v
    else unbumpTorus m .c1 v
  | .c2 =>
    if v.i = m - 1 then
      if v.j = 0 then unbumpTorus m .c0 v else unbumpTorus m .c1 v
    else if v.j = m - 1 then unbumpTorus m .c0 v
    else if v.j = 0 then
      if v.i = m - 2 then unbumpTorus m .c1 v else unbumpTorus m .c2 v
    else unbumpTorus m .c2 v

private theorem invLStar_unbump_prop {m : Nat} (c : Coord3) (v : TorusV) {Q : TorusV → Prop}
    (h : ∀ a : Coord3, Q (unbumpTorus m a v)) : Q (invLStar m c v) := by
  unfold invLStar
  cases c <;> dsimp only
  · exact ite_sat (fun _ => ite_sat (fun _ => h _) (fun _ => ite_sat (fun _ => h _) (fun _ => h _)))
      (fun _ => ite_sat (fun _ => ite_sat (fun _ => h _) (fun _ => h _))
        (fun _ => ite_sat (fun _ => ite_sat (fun _ => h _) (fun _ => h _))
          (fun _ => ite_sat (fun _ => h _) (fun _ => h _))))
  · exact ite_sat (fun _ => ite_sat (fun _ => h _) (fun _ => ite_sat (fun _ => h _) (fun _ => h _)))
      (fun _ => ite_sat (fun _ => ite_sat (fun _ => h _) (fun _ => ite_sat (fun _ => h _) (fun _ => h _)))
        (fun _ => ite_sat (fun _ => h _)
          (fun _ => ite_sat (fun _ => ite_sat (fun _ => h _) (fun _ => h _)) (fun _ => h _))))
  · exact ite_sat (fun _ => ite_sat (fun _ => h _) (fun _ => h _))
      (fun _ => ite_sat (fun _ => h _)
        (fun _ => ite_sat (fun _ => ite_sat (fun _ => h _) (fun _ => h _)) (fun _ => h _)))

private theorem invLStar_in {m : Nat} (hm : 0 < m) (c : Coord3) {v : TorusV} (hv : InTorus m v) :
    InTorus m (invLStar m c v) :=
  invLStar_unbump_prop c v (fun a => unbump_inTorus hm a hv)

private theorem layerSum_invLStar {m : Nat} (hm : 0 < m) (c : Coord3) {v : TorusV} (hv : InTorus m v) :
    layerSum m (invLStar m c v) = decMod m (layerSum m v) :=
  invLStar_unbump_prop (Q := fun u => layerSum m u = decMod m (layerSum m v)) c v (fun a => layerSum_unbump hm a hv)

private theorem lStar_inv_c0_lo {m i j k : Nat} (hm : 4 ≤ m) (hv : InTorus m ⟨i, j, k⟩)
    (him : i ≠ m - 1) (hjm : j ≠ m - 1) :
    let u := invLStar m .c0 ⟨i, j, k⟩
    permStep m (lStarPerm m u.i u.j) .c0 u = ⟨i, j, k⟩ := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  unfold invLStar; dsimp only; rw [iteFalse0 him, iteFalse0 hjm]
  cases Nat.decEq i 0 with
  | isTrue hi0 =>
    rw [iteTrue0 hi0]
    cases Nat.decEq j 0 with
    | isTrue hj0 =>
      rw [iteTrue0 hj0]
      have hp : lStarPerm m i (decMod m j) = 3 := by
        unfold lStarPerm decMod; rw [iteTrue0 hj0, iteFalse0 him, iteTrue0 rfl, iteTrue0 hi0]
      change permStep m (lStarPerm m i (decMod m j)) .c0 (unbumpTorus m .c1 ⟨i, j, k⟩) = ⟨i, j, k⟩
      rw [hp]; exact bump_unbump hm0 .c1 hv
    | isFalse hj0 =>
      rw [iteFalse0 hj0]
      have hp : lStarPerm m (decMod m i) j = 1 := by
        unfold lStarPerm decMod; rw [iteTrue0 hi0, iteTrue0 rfl, iteFalse0 hj0, iteFalse0 hjm]
      change permStep m (lStarPerm m (decMod m i) j) .c0 (unbumpTorus m .c0 ⟨i, j, k⟩) = ⟨i, j, k⟩
      rw [hp]; exact bump_unbump hm0 .c0 hv
  | isFalse hi0 =>
    rw [iteFalse0 hi0]
    have hip : 0 < i := nat_pos_of_ne_zero hi0
    cases Nat.decEq (i + j) (m - 1) with
    | isTrue hij =>
      rw [iteTrue0 hij]
      have hj0 : 0 < j := by
        cases j with | zero => rw [Nat.add_zero] at hij; exact False.elim (him hij) | succ _ => exact Nat.zero_lt_succ _
      have hp : lStarPerm m i (decMod m j) = if i = m - 2 then 3 else 2 := by
        unfold lStarPerm
        rw [decMod_pos hj0, iteFalse0 him, iteFalse0 (nat_sub1_ne_sub1 hv.2.1 hj0),
            iteTrue0 ((nat_add_sub1_eq_iff hm2 hj0).2 hij)]
      change permStep m (lStarPerm m i (decMod m j)) .c0 (unbumpTorus m .c1 ⟨i, j, k⟩) = ⟨i, j, k⟩
      rw [hp]; cases Nat.decEq i (m - 2) with
      | isTrue h => rw [iteTrue0 h]; exact bump_unbump hm0 .c1 hv
      | isFalse h => rw [iteFalse0 h]; exact bump_unbump hm0 .c1 hv
    | isFalse hij =>
      rw [iteFalse0 hij]
      have hdiag : i - 1 + j ≠ m - 2 := fun hd => hij ((nat_sub1_add_eq_iff hm2 hip).1 hd)
      have hp : lStarPerm m (decMod m i) j = 0 := by
        unfold lStarPerm; rw [decMod_pos hip, iteFalse0 (nat_sub1_ne_sub1 hv.1 hip), iteFalse0 hjm, iteFalse0 hdiag]
      change permStep m (lStarPerm m (decMod m i) j) .c0 (unbumpTorus m .c0 ⟨i, j, k⟩) = ⟨i, j, k⟩
      rw [hp]; exact bump_unbump hm0 .c0 hv

private theorem lStar_inv_c0 {m : Nat} (hm : 4 ≤ m) {v : TorusV} (hv : InTorus m v) :
    let u := invLStar m .c0 v
    permStep m (lStarPerm m u.i u.j) .c0 u = v := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  cases v with | mk i j k =>
  cases Nat.decEq i (m - 1) with
  | isTrue him =>
    unfold invLStar; dsimp only; rw [iteTrue0 him]
    cases Nat.decEq j 0 with
    | isTrue hj0 =>
      rw [iteTrue0 hj0]
      have hp : lStarPerm m i j = 4 := by unfold lStarPerm; rw [iteTrue0 him, iteTrue0 hj0]
      change permStep m (lStarPerm m i j) .c0 (unbumpTorus m .c2 ⟨i, j, k⟩) = ⟨i, j, k⟩
      rw [hp]; exact bump_unbump hm0 .c2 hv
    | isFalse hj0 =>
      rw [iteFalse0 hj0]
      cases Nat.decEq j (m - 1) with
      | isTrue hjm =>
        rw [iteTrue0 hjm]
        have hp : lStarPerm m i j = 5 := by unfold lStarPerm; rw [iteTrue0 him, iteFalse0 hj0, iteTrue0 hjm]
        change permStep m (lStarPerm m i j) .c0 (unbumpTorus m .c2 ⟨i, j, k⟩) = ⟨i, j, k⟩
        rw [hp]; exact bump_unbump hm0 .c2 hv
      | isFalse hjm =>
        rw [iteFalse0 hjm]
        have hip : 0 < i := by rw [him]; exact nat_pos_of_ne_zero (nat_sub_1_ne_0 hm2)
        have hdiag : i - 1 + j ≠ m - 2 := fun hd =>
          hj0 (nat_add_left_cancel (a := i) (by rw [Nat.add_zero]; exact ((nat_sub1_add_eq_iff hm2 hip).1 hd).trans him.symm))
        have hp : lStarPerm m (decMod m i) j = 0 := by
          unfold lStarPerm; rw [decMod_pos hip, iteFalse0 (nat_sub1_ne_sub1 hv.1 hip), iteFalse0 hjm, iteFalse0 hdiag]
        change permStep m (lStarPerm m (decMod m i) j) .c0 (unbumpTorus m .c0 ⟨i, j, k⟩) = ⟨i, j, k⟩
        rw [hp]; exact bump_unbump hm0 .c0 hv
  | isFalse him =>
    cases Nat.decEq j (m - 1) with
    | isFalse hjm => exact lStar_inv_c0_lo hm hv him hjm
    | isTrue hjm =>
      unfold invLStar; dsimp only; rw [iteFalse0 him, iteTrue0 hjm]
      cases Nat.decEq i 0 with
      | isTrue hi0 =>
        rw [iteTrue0 hi0]
        have hjp : 0 < j := by rw [hjm]; exact nat_pos_of_ne_zero (nat_sub_1_ne_0 hm2)
        have hp : lStarPerm m i (decMod m j) = 2 := by
          unfold lStarPerm
          rw [decMod_pos hjp, iteFalse0 him, iteFalse0 (nat_sub1_ne_sub1 hv.2.1 hjp),
              iteTrue0 ((nat_add_sub1_eq_iff hm2 hjp).2 (by rw [hi0, Nat.zero_add, hjm])),
              iteFalse0 (by rw [hi0]; exact (nat_sub_2_ne_0 (Nat.le_trans (by decide) hm)).symm)]
        change permStep m (lStarPerm m i (decMod m j)) .c0 (unbumpTorus m .c1 ⟨i, j, k⟩) = ⟨i, j, k⟩
        rw [hp]; exact bump_unbump hm0 .c1 hv
      | isFalse hi0 =>
        rw [iteFalse0 hi0]
        have hp : lStarPerm m i j = if i = m - 2 then 4 else 5 := by
          unfold lStarPerm; rw [iteFalse0 him, iteTrue0 hjm, iteFalse0 hi0]
        change permStep m (lStarPerm m i j) .c0 (unbumpTorus m .c2 ⟨i, j, k⟩) = ⟨i, j, k⟩
        rw [hp]; cases Nat.decEq i (m - 2) with
        | isTrue h => rw [iteTrue0 h]; exact bump_unbump hm0 .c2 hv
        | isFalse h => rw [iteFalse0 h]; exact bump_unbump hm0 .c2 hv

private theorem lStar_inv_c1_mid {m i j k : Nat} (hm : 4 ≤ m) (hv : InTorus m ⟨i, j, k⟩)
    (him : i ≠ m - 1) (hi0 : i ≠ 0) :
    let u := invLStar m .c1 ⟨i, j, k⟩
    permStep m (lStarPerm m u.i u.j) .c1 u = ⟨i, j, k⟩ := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hip : 0 < i := nat_pos_of_ne_zero hi0
  unfold invLStar; dsimp only; rw [iteFalse0 him, iteFalse0 hi0]
  cases Nat.decEq (i + j) (m - 1) with
  | isTrue hij =>
    rw [iteTrue0 hij]
    have hjm : j ≠ m - 1 := fun h => hi0 (nat_add_right_cancel (b := 0) (c := j) (by rw [Nat.zero_add, hij, h]))
    have hne2 : i - 1 ≠ m - 2 := fun h => him ((nat_sub1_eq_sub2_iff hm2 hip).1 h)
    have hp : lStarPerm m (decMod m i) j = 2 := by
      unfold lStarPerm; rw [decMod_pos hip, iteFalse0 (nat_sub1_ne_sub1 hv.1 hip), iteFalse0 hjm,
          iteTrue0 ((nat_sub1_add_eq_iff hm2 hip).2 hij), iteFalse0 hne2]
    change permStep m (lStarPerm m (decMod m i) j) .c1 (unbumpTorus m .c0 ⟨i, j, k⟩) = ⟨i, j, k⟩
    rw [hp]; exact bump_unbump hm0 .c0 hv
  | isFalse hij =>
    rw [iteFalse0 hij]
    cases Nat.decEq j 0 with
    | isTrue hj0 =>
      rw [iteTrue0 hj0]
      cases Nat.decEq i (m - 2) with
      | isTrue hi2 =>
        rw [iteTrue0 hi2]
        have hp : lStarPerm m i j = 3 := by
          unfold lStarPerm; rw [iteFalse0 him, iteFalse0 (by rw [hj0]; exact (nat_sub_1_ne_0 hm2).symm),
              iteTrue0 (by rw [hi2, hj0, Nat.add_zero]), iteTrue0 hi2]
        change permStep m (lStarPerm m i j) .c1 (unbumpTorus m .c2 ⟨i, j, k⟩) = ⟨i, j, k⟩
        rw [hp]; exact bump_unbump hm0 .c2 hv
      | isFalse hi2 =>
        rw [iteFalse0 hi2]
        have hp : lStarPerm m i (decMod m j) = 5 := by
          unfold lStarPerm decMod; rw [iteTrue0 hj0, iteFalse0 him, iteTrue0 rfl, iteFalse0 hi0, iteFalse0 hi2]
        change permStep m (lStarPerm m i (decMod m j)) .c1 (unbumpTorus m .c1 ⟨i, j, k⟩) = ⟨i, j, k⟩
        rw [hp]; exact bump_unbump hm0 .c1 hv
    | isFalse hj0 =>
      rw [iteFalse0 hj0]
      have hjp : 0 < j := nat_pos_of_ne_zero hj0
      have hdiag : i + (j - 1) ≠ m - 2 := fun hd => hij ((nat_add_sub1_eq_iff hm2 hjp).1 hd)
      have hp : lStarPerm m i (decMod m j) = 0 := by
        unfold lStarPerm; rw [decMod_pos hjp, iteFalse0 him, iteFalse0 (nat_sub1_ne_sub1 hv.2.1 hjp), iteFalse0 hdiag]
      change permStep m (lStarPerm m i (decMod m j)) .c1 (unbumpTorus m .c1 ⟨i, j, k⟩) = ⟨i, j, k⟩
      rw [hp]; exact bump_unbump hm0 .c1 hv

private theorem lStar_inv_c1 {m : Nat} (hm : 4 ≤ m) {v : TorusV} (hv : InTorus m v) :
    let u := invLStar m .c1 v
    permStep m (lStarPerm m u.i u.j) .c1 u = v := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  cases v with | mk i j k =>
  cases Nat.decEq i (m - 1) with
  | isTrue him =>
    unfold invLStar; dsimp only; rw [iteTrue0 him]
    cases Nat.decEq j 0 with
    | isTrue hj0 =>
      rw [iteTrue0 hj0]
      have hp : lStarPerm m i (decMod m j) = 5 := by
        unfold lStarPerm decMod; rw [iteTrue0 hj0, iteTrue0 him, iteFalse0 (nat_sub_1_ne_0 hm2), iteTrue0 rfl]
      change permStep m (lStarPerm m i (decMod m j)) .c1 (unbumpTorus m .c1 ⟨i, j, k⟩) = ⟨i, j, k⟩
      rw [hp]; exact bump_unbump hm0 .c1 hv
    | isFalse hj0 =>
      rw [iteFalse0 hj0]
      cases Nat.decEq j (m - 1) with
      | isTrue hjm =>
        rw [iteTrue0 hjm]
        have hip : 0 < i := by rw [him]; exact nat_pos_of_ne_zero (nat_sub_1_ne_0 hm2)
        have heq : i - 1 = m - 2 := (nat_sub1_eq_sub2_iff hm2 hip).2 him
        have hp : lStarPerm m (decMod m i) j = 4 := by
          unfold lStarPerm; rw [decMod_pos hip, heq, iteFalse0 (nat_sub_1_ne_sub_2 hm2).symm, iteTrue0 hjm,
              iteFalse0 (nat_sub_2_ne_0 (Nat.le_trans (by decide) hm)), iteTrue0 rfl]
        change permStep m (lStarPerm m (decMod m i) j) .c1 (unbumpTorus m .c0 ⟨i, j, k⟩) = ⟨i, j, k⟩
        rw [hp]; exact bump_unbump hm0 .c0 hv
      | isFalse hjm =>
        rw [iteFalse0 hjm]
        have hp : lStarPerm m i j = 1 := by unfold lStarPerm; rw [iteTrue0 him, iteFalse0 hj0, iteFalse0 hjm]
        change permStep m (lStarPerm m i j) .c1 (unbumpTorus m .c2 ⟨i, j, k⟩) = ⟨i, j, k⟩
        rw [hp]; exact bump_unbump hm0 .c2 hv
  | isFalse him =>
    cases Nat.decEq i 0 with
    | isFalse hi0 => exact lStar_inv_c1_mid hm hv him hi0
    | isTrue hi0 =>
      unfold invLStar; dsimp only; rw [iteFalse0 him, iteTrue0 hi0]
      cases Nat.decEq j 0 with
      | isTrue hj0 =>
        rw [iteTrue0 hj0]
        have hp : lStarPerm m (decMod m i) j = 4 := by unfold lStarPerm decMod; rw [iteTrue0 hi0, iteTrue0 rfl, iteTrue0 hj0]
        change permStep m (lStarPerm m (decMod m i) j) .c1 (unbumpTorus m .c0 ⟨i, j, k⟩) = ⟨i, j, k⟩
        rw [hp]; exact bump_unbump hm0 .c0 hv
      | isFalse hj0 =>
        rw [iteFalse0 hj0]
        cases Nat.decEq j (m - 1) with
        | isTrue hjm =>
          rw [iteTrue0 hjm]
          have hp : lStarPerm m i j = 3 := by unfold lStarPerm; rw [iteFalse0 him, iteTrue0 hjm, iteTrue0 hi0]
          change permStep m (lStarPerm m i j) .c1 (unbumpTorus m .c2 ⟨i, j, k⟩) = ⟨i, j, k⟩
          rw [hp]; exact bump_unbump hm0 .c2 hv
        | isFalse hjm =>
          rw [iteFalse0 hjm]
          have hjp : 0 < j := nat_pos_of_ne_zero hj0
          have hdiag : i + (j - 1) ≠ m - 2 := fun hd =>
            hjm ((nat_sub1_eq_sub2_iff hm2 hjp).1 (by rw [hi0, Nat.zero_add] at hd; exact hd))
          have hp : lStarPerm m i (decMod m j) = 0 := by
            unfold lStarPerm; rw [decMod_pos hjp, iteFalse0 him, iteFalse0 (nat_sub1_ne_sub1 hv.2.1 hjp), iteFalse0 hdiag]
          change permStep m (lStarPerm m i (decMod m j)) .c1 (unbumpTorus m .c1 ⟨i, j, k⟩) = ⟨i, j, k⟩
          rw [hp]; exact bump_unbump hm0 .c1 hv

private theorem lStar_inv_c2_lo {m i j k : Nat} (hm : 4 ≤ m) (hv : InTorus m ⟨i, j, k⟩)
    (him : i ≠ m - 1) (hjm : j ≠ m - 1) :
    let u := invLStar m .c2 ⟨i, j, k⟩
    permStep m (lStarPerm m u.i u.j) .c2 u = ⟨i, j, k⟩ := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  unfold invLStar; dsimp only; rw [iteFalse0 him, iteFalse0 hjm]
  cases Nat.decEq j 0 with
  | isTrue hj0 =>
    rw [iteTrue0 hj0]
    cases Nat.decEq i (m - 2) with
    | isTrue hi2 =>
      rw [iteTrue0 hi2]
      have hp : lStarPerm m i (decMod m j) = 4 := by
        unfold lStarPerm decMod; rw [iteTrue0 hj0, iteFalse0 him, iteTrue0 rfl,
            iteFalse0 (by rw [hi2]; exact nat_sub_2_ne_0 (Nat.le_trans (by decide) hm)), iteTrue0 hi2]
      change permStep m (lStarPerm m i (decMod m j)) .c2 (unbumpTorus m .c1 ⟨i, j, k⟩) = ⟨i, j, k⟩
      rw [hp]; exact bump_unbump hm0 .c1 hv
    | isFalse hi2 =>
      rw [iteFalse0 hi2]
      have hp : lStarPerm m i j = 0 := by
        unfold lStarPerm; rw [iteFalse0 him, iteFalse0 hjm, iteFalse0 (by rw [hj0, Nat.add_zero]; exact hi2)]
      change permStep m (lStarPerm m i j) .c2 (unbumpTorus m .c2 ⟨i, j, k⟩) = ⟨i, j, k⟩
      rw [hp]; exact bump_unbump hm0 .c2 hv
  | isFalse hj0 =>
    rw [iteFalse0 hj0]
    have hp : lStarPerm m i j = if i + j = m - 2 then 2 else 0 := by
      unfold lStarPerm; rw [iteFalse0 him, iteFalse0 hjm]
      cases Nat.decEq (i + j) (m - 2) with
      | isTrue hd =>
        have hne2 : i ≠ m - 2 := fun h => hj0 (nat_add_left_cancel (a := i) (by rw [Nat.add_zero, hd, h]))
        rw [iteTrue0 hd, iteTrue0 hd, iteFalse0 hne2]
      | isFalse hd => rw [iteFalse0 hd, iteFalse0 hd]
    change permStep m (lStarPerm m i j) .c2 (unbumpTorus m .c2 ⟨i, j, k⟩) = ⟨i, j, k⟩
    rw [hp]; cases Nat.decEq (i + j) (m - 2) with
    | isTrue hd => rw [iteTrue0 hd]; exact bump_unbump hm0 .c2 hv
    | isFalse hd => rw [iteFalse0 hd]; exact bump_unbump hm0 .c2 hv

private theorem lStar_inv_c2 {m : Nat} (hm : 4 ≤ m) {v : TorusV} (hv : InTorus m v) :
    let u := invLStar m .c2 v
    permStep m (lStarPerm m u.i u.j) .c2 u = v := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  cases v with | mk i j k =>
  cases Nat.decEq i (m - 1) with
  | isTrue him =>
    unfold invLStar; dsimp only; rw [iteTrue0 him]
    cases Nat.decEq j 0 with
    | isTrue hj0 =>
      rw [iteTrue0 hj0]
      have hip : 0 < i := by rw [him]; exact nat_pos_of_ne_zero (nat_sub_1_ne_0 hm2)
      have heq : i - 1 = m - 2 := (nat_sub1_eq_sub2_iff hm2 hip).2 him
      have hp : lStarPerm m (decMod m i) j = 3 := by
        unfold lStarPerm; rw [decMod_pos hip, heq, iteFalse0 (nat_sub_1_ne_sub_2 hm2).symm,
            iteFalse0 (by rw [hj0]; exact (nat_sub_1_ne_0 hm2).symm),
            iteTrue0 (by rw [hj0, Nat.add_zero]), iteTrue0 rfl]
      change permStep m (lStarPerm m (decMod m i) j) .c2 (unbumpTorus m .c0 ⟨i, j, k⟩) = ⟨i, j, k⟩
      rw [hp]; exact bump_unbump hm0 .c0 hv
    | isFalse hj0 =>
      rw [iteFalse0 hj0]
      have hjp : 0 < j := nat_pos_of_ne_zero hj0
      have hp : lStarPerm m i (decMod m j) = if j - 1 = 0 then 4 else 1 := by
        unfold lStarPerm; rw [decMod_pos hjp, iteTrue0 him, iteFalse0 (nat_sub1_ne_sub1 hv.2.1 hjp)]
      change permStep m (lStarPerm m i (decMod m j)) .c2 (unbumpTorus m .c1 ⟨i, j, k⟩) = ⟨i, j, k⟩
      rw [hp]; cases Nat.decEq (j - 1) 0 with
      | isTrue h => rw [iteTrue0 h]; exact bump_unbump hm0 .c1 hv
      | isFalse h => rw [iteFalse0 h]; exact bump_unbump hm0 .c1 hv
  | isFalse him =>
    cases Nat.decEq j (m - 1) with
    | isFalse hjm => exact lStar_inv_c2_lo hm hv him hjm
    | isTrue hjm =>
      unfold invLStar; dsimp only; rw [iteFalse0 him, iteTrue0 hjm]
      cases Nat.decEq i 0 with
      | isTrue hi0 =>
        have hp : lStarPerm m (decMod m i) j = 5 := by
          unfold lStarPerm decMod; rw [iteTrue0 hi0, iteTrue0 rfl, iteFalse0 (by rw [hjm]; exact nat_sub_1_ne_0 hm2), iteTrue0 hjm]
        change permStep m (lStarPerm m (decMod m i) j) .c2 (unbumpTorus m .c0 ⟨i, j, k⟩) = ⟨i, j, k⟩
        rw [hp]; exact bump_unbump hm0 .c0 hv
      | isFalse hi0 =>
        have hip : 0 < i := nat_pos_of_ne_zero hi0
        have hne2 : i - 1 ≠ m - 2 := fun h => him ((nat_sub1_eq_sub2_iff hm2 hip).1 h)
        have hp : lStarPerm m (decMod m i) j = if i - 1 = 0 then 3 else 5 := by
          unfold lStarPerm; rw [decMod_pos hip, iteFalse0 (nat_sub1_ne_sub1 hv.1 hip), iteTrue0 hjm]
          cases Nat.decEq (i - 1) 0 with
          | isTrue h => rw [iteTrue0 h, iteTrue0 h]
          | isFalse h => rw [iteFalse0 h, iteFalse0 h, iteFalse0 hne2]
        change permStep m (lStarPerm m (decMod m i) j) .c2 (unbumpTorus m .c0 ⟨i, j, k⟩) = ⟨i, j, k⟩
        rw [hp]; cases Nat.decEq (i - 1) 0 with
        | isTrue h => rw [iteTrue0 h]; exact bump_unbump hm0 .c0 hv
        | isFalse h => rw [iteFalse0 h]; exact bump_unbump hm0 .c0 hv

/-! ### Small Even Modulus `m = 4` -/

private def even4Perm (m : Nat) (v : TorusV) : Nat :=
  let s := layerSum m v
  if s = 0 then lStarPerm m v.i v.j
  else if s = 1 then 3
  else 4

private def even4Step (c : Coord3) (v : TorusV) : TorusV :=
  permStep 4 (even4Perm 4 v) c v

private def even4Inv (c : Coord3) (v : TorusV) : TorusV :=
  let sp := decMod 4 (layerSum 4 v)
  if sp = 0 then invLStar 4 c v
  else if sp = 1 then
    match c with | .c0 => unbumpTorus 4 .c1 v | .c1 => unbumpTorus 4 .c2 v | .c2 => unbumpTorus 4 .c0 v
  else
    match c with | .c0 => unbumpTorus 4 .c2 v | .c1 => unbumpTorus 4 .c0 v | .c2 => unbumpTorus 4 .c1 v

private theorem even4Inv_in (c : Coord3) {v : TorusV} (hv : InTorus 4 v) : InTorus 4 (even4Inv c v) := by
  have hm0 : 0 < 4 := by decide
  unfold even4Inv; dsimp only
  split
  · exact invLStar_in hm0 c hv
  · split <;> (cases c <;> exact unbump_inTorus hm0 _ hv)

private theorem even4Step_inv (c : Coord3) {v : TorusV} (hv : InTorus 4 v) :
    even4Step c (even4Inv c v) = v := by
  have hm0 : 0 < 4 := by decide
  have hm4 : 4 ≤ 4 := Nat.le_refl 4
  unfold even4Inv; dsimp only
  cases Nat.decEq (decMod 4 (layerSum 4 v)) 0 with
  | isTrue h0 =>
    rw [iteTrue0 h0]
    unfold even4Step even4Perm; dsimp only
    rw [layerSum_invLStar hm0 c hv, h0, iteTrue0 rfl]
    cases c
    · exact lStar_inv_c0 hm4 hv
    · exact lStar_inv_c1 hm4 hv
    · exact lStar_inv_c2 hm4 hv
  | isFalse h0 =>
    rw [iteFalse0 h0]
    cases Nat.decEq (decMod 4 (layerSum 4 v)) 1 with
    | isTrue h1 =>
      rw [iteTrue0 h1]
      cases c <;> (unfold even4Step even4Perm; dsimp only; rw [layerSum_unbump hm0 _ hv, h1, iteFalse0 (by decide), iteTrue0 rfl]; dsimp only [permStep]; exact bump_unbump hm0 _ hv)
    | isFalse h1 =>
      rw [iteFalse0 h1]
      cases c <;> (unfold even4Step even4Perm; dsimp only; rw [layerSum_unbump hm0 _ hv, iteFalse0 h0, iteFalse0 h1]; dsimp only [permStep]; exact bump_unbump hm0 _ hv)

private def even4Tbl (c : Coord3) (p : Nat × Nat) : Nat × Nat :=
  match c, p.1, p.2 with
  | .c0, 0, 0 => (1, 1) | .c0, 0, 1 => (1, 2) | .c0, 0, 2 => (0, 0) | .c0, 0, _ => (0, 1)
  | .c0, 1, 0 => (2, 1) | .c0, 1, 1 => (1, 3) | .c0, 1, 2 => (2, 3) | .c0, 1, _ => (1, 0)
  | .c0, 2, 0 => (2, 2) | .c0, 2, 1 => (3, 2) | .c0, 2, 2 => (3, 3) | .c0, 2, _ => (2, 0)
  | .c0, _, 0 => (3, 1) | .c0, _, 1 => (0, 2) | .c0, _, 2 => (0, 3) | .c0, _, _ => (3, 0)
  | .c1, 0, 0 => (2, 1) | .c1, 0, 1 => (2, 2) | .c1, 0, 2 => (3, 2) | .c1, 0, _ => (2, 3)
  | .c1, 1, 0 => (3, 1) | .c1, 1, 1 => (0, 1) | .c1, 1, 2 => (3, 3) | .c1, 1, _ => (3, 0)
  | .c1, 2, 0 => (0, 0) | .c1, 2, 1 => (0, 2) | .c1, 2, 2 => (0, 3) | .c1, 2, _ => (1, 3)
  | .c1, _, 0 => (2, 0) | .c1, _, 1 => (1, 1) | .c1, _, 2 => (1, 2) | .c1, _, _ => (1, 0)
  | .c2, 0, 0 => (1, 2) | .c2, 0, 1 => (1, 3) | .c2, 0, 2 => (1, 0) | .c2, 0, _ => (2, 1)
  | .c2, 1, 0 => (2, 2) | .c2, 1, 1 => (2, 3) | .c2, 1, 2 => (2, 0) | .c2, 1, _ => (3, 1)
  | .c2, 2, 0 => (0, 2) | .c2, 2, 1 => (3, 3) | .c2, 2, 2 => (3, 0) | .c2, 2, _ => (3, 2)
  | .c2, _, 0 => (0, 3) | .c2, _, 1 => (0, 0) | .c2, _, 2 => (0, 1) | .c2, _, _ => (1, 1)

private def idx4 (c : Coord3) (i j : Nat) : Nat :=
  match c, i, j with
  | .c0, 0, 0 => 0  | .c0, 0, 1 => 7  | .c0, 0, 2 => 15 | .c0, 0, _ => 6
  | .c0, 1, 0 => 3  | .c0, 1, 1 => 1  | .c0, 1, 2 => 8  | .c0, 1, _ => 2
  | .c0, 2, 0 => 10 | .c0, 2, 1 => 4  | .c0, 2, 2 => 11 | .c0, 2, _ => 9
  | .c0, _, 0 => 13 | .c0, _, 1 => 14 | .c0, _, 2 => 5  | .c0, _, _ => 12
  | .c1, 0, 0 => 0  | .c1, 0, 1 => 9  | .c1, 0, 2 => 2  | .c1, 0, _ => 11
  | .c1, 1, 0 => 6  | .c1, 1, 1 => 8  | .c1, 1, 2 => 4  | .c1, 1, _ => 13
  | .c1, 2, 0 => 15 | .c1, 2, 1 => 1  | .c1, 2, 2 => 10 | .c1, 2, _ => 12
  | .c1, _, 0 => 14 | .c1, _, 1 => 7  | .c1, _, 2 => 3  | .c1, _, _ => 5
  | .c2, 0, 0 => 0  | .c2, 0, 1 => 13 | .c2, 0, 2 => 3  | .c2, 0, _ => 7
  | .c2, 1, 0 => 4  | .c2, 1, 1 => 10 | .c2, 1, 2 => 1  | .c2, 1, _ => 14
  | .c2, 2, 0 => 2  | .c2, 2, 1 => 8  | .c2, 2, 2 => 5  | .c2, 2, _ => 11
  | .c2, _, 0 => 6  | .c2, _, 1 => 15 | .c2, _, 2 => 12 | .c2, _, _ => 9

private theorem lt4_cases {x : Nat} (hx : x < 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  cases x with | zero => exact Or.inl rfl | succ x =>
  cases x with | zero => exact Or.inr (Or.inl rfl) | succ x =>
  cases x with | zero => exact Or.inr (Or.inr (Or.inl rfl)) | succ x =>
  cases x with | zero => exact Or.inr (Or.inr (Or.inr rfl)) | succ x =>
    exact False.elim (Nat.not_lt_zero x (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hx)))))

private theorem even4_ret_eq (c : Coord3) {p : Nat × Nat} (hp : InSq 4 p) :
    iterN (even4Step c) 4 (liftS0 4 p) = liftS0 4 (even4Tbl c p) := by
  let chk (cc : Coord3) (i j : Nat) : Bool :=
    let u := iterN (even4Step cc) 4 (liftS0 4 (i, j))
    let w := liftS0 4 (even4Tbl cc (i, j))
    Nat.beq u.i w.i && Nat.beq u.j w.j && Nat.beq u.k w.k
  let row (cc : Coord3) (i : Nat) : Bool := chk cc i 0 && chk cc i 1 && chk cc i 2 && chk cc i 3
  let col (cc : Coord3) : Bool := row cc 0 && row cc 1 && row cc 2 && row cc 3
  have hall : col .c0 && col .c1 && col .c2 = true := rfl
  have hcol : col c = true := by
    have h01 := (splitBoth hall).1; have h2 := (splitBoth hall).2
    cases c with | c0 => exact (splitBoth h01).1 | c1 => exact (splitBoth h01).2 | c2 => exact h2
  cases p with | mk i j =>
  have hrow : row c i = true := by
    have h012 := (splitBoth hcol).1; have h3 := (splitBoth hcol).2
    have h01 := (splitBoth h012).1; have h2 := (splitBoth h012).2
    rcases lt4_cases hp.1 with rfl | rfl | rfl | rfl
    · exact (splitBoth h01).1
    · exact (splitBoth h01).2
    · exact h2
    · exact h3
  have hchk : chk c i j = true := by
    have h012 := (splitBoth hrow).1; have h3 := (splitBoth hrow).2
    have h01 := (splitBoth h012).1; have h2 := (splitBoth h012).2
    rcases lt4_cases hp.2 with rfl | rfl | rfl | rfl
    · exact (splitBoth h01).1
    · exact (splitBoth h01).2
    · exact h2
    · exact h3
  have h12 := (splitBoth hchk).1; have hk := nat_eq_of_beq (splitBoth hchk).2
  have hi := nat_eq_of_beq (splitBoth h12).1; have hj := nat_eq_of_beq (splitBoth h12).2
  cases hu : iterN (even4Step c) 4 (liftS0 4 (i, j)) with
  | mk ui uj uk =>
    cases hw : liftS0 4 (even4Tbl c (i, j)) with
    | mk wi wj wk =>
      rw [hu, hw] at hi hj hk; dsimp only at hi hj hk; rw [hi, hj, hk]

private theorem even4Tbl_in (c : Coord3) {p : Nat × Nat} (hp : InSq 4 p) : InSq 4 (even4Tbl c p) := by
  let chk (cc : Coord3) (i j : Nat) : Bool :=
    let q := even4Tbl cc (i, j)
    Nat.ble (q.1 + 1) 4 && Nat.ble (q.2 + 1) 4
  let row (cc : Coord3) (i : Nat) : Bool := chk cc i 0 && chk cc i 1 && chk cc i 2 && chk cc i 3
  let col (cc : Coord3) : Bool := row cc 0 && row cc 1 && row cc 2 && row cc 3
  have hall : col .c0 && col .c1 && col .c2 = true := rfl
  have hcol : col c = true := by
    have h01 := (splitBoth hall).1; have h2 := (splitBoth hall).2
    cases c with | c0 => exact (splitBoth h01).1 | c1 => exact (splitBoth h01).2 | c2 => exact h2
  cases p with | mk i j =>
  have hrow : row c i = true := by
    have h012 := (splitBoth hcol).1; have h3 := (splitBoth hcol).2
    have h01 := (splitBoth h012).1; have h2 := (splitBoth h012).2
    rcases lt4_cases hp.1 with rfl | rfl | rfl | rfl
    · exact (splitBoth h01).1
    · exact (splitBoth h01).2
    · exact h2
    · exact h3
  have hchk : chk c i j = true := by
    have h012 := (splitBoth hrow).1; have h3 := (splitBoth hrow).2
    have h01 := (splitBoth h012).1; have h2 := (splitBoth h012).2
    rcases lt4_cases hp.2 with rfl | rfl | rfl | rfl
    · exact (splitBoth h01).1
    · exact (splitBoth h01).2
    · exact h2
    · exact h3
  exact ⟨nat_le_of_ble (splitBoth hchk).1, nat_le_of_ble (splitBoth hchk).2⟩

private theorem even4_seg (c : Coord3) : Seg (even4Tbl c) (0, 0) (0, 0) (4 * 4) (InSq 4) := by
  let chk (cc : Coord3) (i j : Nat) : Bool :=
    let t := idx4 cc i j
    let q := iterN (even4Tbl cc) t (0, 0)
    Nat.ble (t + 1) 16 && Nat.beq q.1 i && Nat.beq q.2 j
  let row (cc : Coord3) (i : Nat) : Bool := chk cc i 0 && chk cc i 1 && chk cc i 2 && chk cc i 3
  let col (cc : Coord3) : Bool := row cc 0 && row cc 1 && row cc 2 && row cc 3
  have hall : col .c0 && col .c1 && col .c2 = true := rfl
  have hcol : col c = true := by
    have h01 := (splitBoth hall).1; have h2 := (splitBoth hall).2
    cases c with | c0 => exact (splitBoth h01).1 | c1 => exact (splitBoth h01).2 | c2 => exact h2
  refine ⟨by cases c <;> rfl, fun p hp => ?_⟩
  cases p with | mk i j =>
  have hrow : row c i = true := by
    have h012 := (splitBoth hcol).1; have h3 := (splitBoth hcol).2
    have h01 := (splitBoth h012).1; have h2 := (splitBoth h012).2
    rcases lt4_cases hp.1 with rfl | rfl | rfl | rfl
    · exact (splitBoth h01).1
    · exact (splitBoth h01).2
    · exact h2
    · exact h3
  have hchk : chk c i j = true := by
    have h012 := (splitBoth hrow).1; have h3 := (splitBoth hrow).2
    have h01 := (splitBoth h012).1; have h2 := (splitBoth h012).2
    rcases lt4_cases hp.2 with rfl | rfl | rfl | rfl
    · exact (splitBoth h01).1
    · exact (splitBoth h01).2
    · exact h2
    · exact h3
  have h12 := (splitBoth hchk).1; have hq2 := nat_eq_of_beq (splitBoth hchk).2
  have hlt := nat_le_of_ble (splitBoth h12).1; have hq1 := nat_eq_of_beq (splitBoth h12).2
  refine ⟨idx4 c i j, hlt, ?_⟩
  cases hq : iterN (even4Tbl c) (idx4 c i j) (0, 0) with
  | mk a b => rw [hq] at hq1 hq2; dsimp only at hq1 hq2; rw [hq1, hq2]

private theorem even4_cycle (c : Coord3) : IsDirectedHamiltonianCycle 4 (even4Step c) :=
  hamCycle_of_return_map (by decide) (fun v _ => permStep_is_bump 4 (even4Perm 4 v) c v)
    (fun _ hv => even4Inv_in c hv) (fun _ hv => even4Step_inv c hv)
    (fun _ hp => even4_ret_eq c hp) (fun _ hp => even4Tbl_in c hp) (even4_seg c)

private theorem even4_cycles : HasThreeHamiltonianCycles 4 :=
  hasThree_of_perm (by decide) (even4Perm 4) (even4_cycle .c0) (even4_cycle .c1) (even4_cycle .c2)

/-! ### Uniform Even Rule (`m = 2k ≥ 6`): `L*` + 4 Kempe Swaps (`s = 1..4`) + Constant Bulk (`s ≥ 5`) -/

private def even6Perm (m : Nat) (v : TorusV) : Nat :=
  let s := layerSum m v
  if s = 0 then lStarPerm m v.i v.j
  else if s = 1 then (if v.k = 2 then 1 else 3)
  else if s = 2 then (if v.i = m - 2 then 1 else 0)
  else if s = 3 then (if v.j = m - 2 then 5 else 0)
  else if s = 4 then (if v.i = 0 then 1 else 0)
  else 0

private def even6Step (m : Nat) (c : Coord3) (v : TorusV) : TorusV :=
  permStep m (even6Perm m v) c v

private def even6Inv (m : Nat) (c : Coord3) (v : TorusV) : TorusV :=
  let sp := decMod m (layerSum m v)
  if sp = 0 then invLStar m c v
  else if sp = 1 then
    match c with
    | .c1 => unbumpTorus m .c2 v
    | .c0 => if v.k = 2 then unbumpTorus m .c0 v else unbumpTorus m .c1 v
    | .c2 => if v.k = 2 then unbumpTorus m .c1 v else unbumpTorus m .c0 v
  else if sp = 2 then
    match c with
    | .c0 => unbumpTorus m .c0 v
    | .c1 => if v.i = m - 2 then unbumpTorus m .c2 v else unbumpTorus m .c1 v
    | .c2 => if v.i = m - 2 then unbumpTorus m .c1 v else unbumpTorus m .c2 v
  else if sp = 3 then
    match c with
    | .c1 => unbumpTorus m .c1 v
    | .c0 => if v.j = m - 2 then unbumpTorus m .c2 v else unbumpTorus m .c0 v
    | .c2 => if v.j = m - 2 then unbumpTorus m .c0 v else unbumpTorus m .c2 v
  else if sp = 4 then
    match c with
    | .c0 => unbumpTorus m .c0 v
    | .c1 => if v.i = 0 then unbumpTorus m .c2 v else unbumpTorus m .c1 v
    | .c2 => if v.i = 0 then unbumpTorus m .c1 v else unbumpTorus m .c2 v
  else unbumpTorus m c v

private theorem even6Inv_in {m : Nat} (hm : 0 < m) (c : Coord3) {v : TorusV} (hv : InTorus m v) :
    InTorus m (even6Inv m c v) := by
  unfold even6Inv; dsimp only
  cases Nat.decEq (decMod m (layerSum m v)) 0 with
  | isTrue h0 => rw [iteTrue0 h0]; exact invLStar_in hm c hv
  | isFalse h0 =>
    rw [iteFalse0 h0]
    cases Nat.decEq (decMod m (layerSum m v)) 1 with
    | isTrue h1 =>
      rw [iteTrue0 h1]; cases c <;> dsimp only
      · split <;> exact unbump_inTorus hm _ hv
      · exact unbump_inTorus hm _ hv
      · split <;> exact unbump_inTorus hm _ hv
    | isFalse h1 =>
      rw [iteFalse0 h1]
      cases Nat.decEq (decMod m (layerSum m v)) 2 with
      | isTrue h2 =>
        rw [iteTrue0 h2]; cases c <;> dsimp only
        · exact unbump_inTorus hm _ hv
        · split <;> exact unbump_inTorus hm _ hv
        · split <;> exact unbump_inTorus hm _ hv
      | isFalse h2 =>
        rw [iteFalse0 h2]
        cases Nat.decEq (decMod m (layerSum m v)) 3 with
        | isTrue h3 =>
          rw [iteTrue0 h3]; cases c <;> dsimp only
          · split <;> exact unbump_inTorus hm _ hv
          · exact unbump_inTorus hm _ hv
          · split <;> exact unbump_inTorus hm _ hv
        | isFalse h3 =>
          rw [iteFalse0 h3]
          cases Nat.decEq (decMod m (layerSum m v)) 4 with
          | isTrue h4 =>
            rw [iteTrue0 h4]; cases c <;> dsimp only
            · exact unbump_inTorus hm _ hv
            · split <;> exact unbump_inTorus hm _ hv
            · split <;> exact unbump_inTorus hm _ hv
          | isFalse h4 => rw [iteFalse0 h4]; exact unbump_inTorus hm c hv

private theorem even6Step_inv_s1 {m : Nat} (hm : 6 ≤ m) (c : Coord3) {v : TorusV} (hv : InTorus m v)
    (h1 : decMod m (layerSum m v) = 1) :
    even6Step m c (even6Inv m c v) = v := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  unfold even6Inv; dsimp only
  rw [iteFalse0 (by rw [h1]; exact Nat.noConfusion), iteTrue0 h1]
  cases c
  · dsimp only
    cases Nat.decEq v.k 2 with
    | isTrue hk =>
      rw [iteTrue0 hk]; unfold even6Step even6Perm; dsimp only
      rw [layerSum_unbump hm0 .c0 hv, h1, iteFalse0 (by decide), iteTrue0 rfl]
      have huk : (unbumpTorus m .c0 v).k = 2 := by cases v; exact hk
      rw [iteTrue0 huk]; dsimp only [permStep]; exact bump_unbump hm0 .c0 hv
    | isFalse hk =>
      rw [iteFalse0 hk]; unfold even6Step even6Perm; dsimp only
      rw [layerSum_unbump hm0 .c1 hv, h1, iteFalse0 (by decide), iteTrue0 rfl]
      have huk : (unbumpTorus m .c1 v).k ≠ 2 := by cases v; exact hk
      rw [iteFalse0 huk]; dsimp only [permStep]; exact bump_unbump hm0 .c1 hv
  · dsimp only; unfold even6Step even6Perm; dsimp only
    rw [layerSum_unbump hm0 .c2 hv, h1, iteFalse0 (by decide), iteTrue0 rfl]
    cases Nat.decEq (unbumpTorus m .c2 v).k 2 with
    | isTrue hk => rw [iteTrue0 hk]; dsimp only [permStep]; exact bump_unbump hm0 .c2 hv
    | isFalse hk => rw [iteFalse0 hk]; dsimp only [permStep]; exact bump_unbump hm0 .c2 hv
  · dsimp only
    cases Nat.decEq v.k 2 with
    | isTrue hk =>
      rw [iteTrue0 hk]; unfold even6Step even6Perm; dsimp only
      rw [layerSum_unbump hm0 .c1 hv, h1, iteFalse0 (by decide), iteTrue0 rfl]
      have huk : (unbumpTorus m .c1 v).k = 2 := by cases v; exact hk
      rw [iteTrue0 huk]; dsimp only [permStep]; exact bump_unbump hm0 .c1 hv
    | isFalse hk =>
      rw [iteFalse0 hk]; unfold even6Step even6Perm; dsimp only
      rw [layerSum_unbump hm0 .c0 hv, h1, iteFalse0 (by decide), iteTrue0 rfl]
      have huk : (unbumpTorus m .c0 v).k ≠ 2 := by cases v; exact hk
      rw [iteFalse0 huk]; dsimp only [permStep]; exact bump_unbump hm0 .c0 hv

private theorem even6_step_s0 {m : Nat} (c : Coord3) {v : TorusV} (hs : layerSum m v = 0) :
    even6Step m c v = permStep m (lStarPerm m v.i v.j) c v := by
  unfold even6Step even6Perm; dsimp only; rw [hs, iteTrue0 rfl]

private theorem even6_step_s1 {m : Nat} (c : Coord3) {v : TorusV} (hs : layerSum m v = 1) :
    even6Step m c v = permStep m (if v.k = 2 then 1 else 3) c v := by
  unfold even6Step even6Perm; dsimp only; rw [hs, iteFalse0 (by decide), iteTrue0 rfl]

private theorem even6_step_s2 {m : Nat} (c : Coord3) {v : TorusV} (hs : layerSum m v = 2) :
    even6Step m c v = permStep m (if v.i = m - 2 then 1 else 0) c v := by
  unfold even6Step even6Perm; dsimp only
  rw [hs, iteFalse0 (by decide), iteFalse0 (by decide), iteTrue0 rfl]

private theorem even6_step_s3 {m : Nat} (c : Coord3) {v : TorusV} (hs : layerSum m v = 3) :
    even6Step m c v = permStep m (if v.j = m - 2 then 5 else 0) c v := by
  unfold even6Step even6Perm; dsimp only
  rw [hs, iteFalse0 (by decide), iteFalse0 (by decide), iteFalse0 (by decide), iteTrue0 rfl]

private theorem even6_step_s4 {m : Nat} (c : Coord3) {v : TorusV} (hs : layerSum m v = 4) :
    even6Step m c v = permStep m (if v.i = 0 then 1 else 0) c v := by
  unfold even6Step even6Perm; dsimp only
  rw [hs, iteFalse0 (by decide), iteFalse0 (by decide), iteFalse0 (by decide), iteFalse0 (by decide), iteTrue0 rfl]

private theorem even6Step_inv_s2 {m : Nat} (hm : 6 ≤ m) (c : Coord3) {v : TorusV} (hv : InTorus m v)
    (h2 : decMod m (layerSum m v) = 2) : even6Step m c (even6Inv m c v) = v := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hls : ∀ a : Coord3, layerSum m (unbumpTorus m a v) = 2 := fun a => (layerSum_unbump hm0 a hv).trans h2
  unfold even6Inv; dsimp only
  rw [iteFalse0 (by rw [h2]; decide), iteFalse0 (by rw [h2]; decide), iteTrue0 h2]
  cases c
  · dsimp only; rw [even6_step_s2 .c0 (hls .c0)]
    cases Nat.decEq (unbumpTorus m .c0 v).i (m - 2) with
    | isTrue h => rw [iteTrue0 h]; exact bump_unbump hm0 .c0 hv
    | isFalse h => rw [iteFalse0 h]; exact bump_unbump hm0 .c0 hv
  · dsimp only
    cases Nat.decEq v.i (m - 2) with
    | isTrue hi =>
      rw [iteTrue0 hi, even6_step_s2 .c1 (hls .c2), iteTrue0 (show (unbumpTorus m .c2 v).i = m - 2 from by cases v; exact hi)]
      exact bump_unbump hm0 .c2 hv
    | isFalse hi =>
      rw [iteFalse0 hi, even6_step_s2 .c1 (hls .c1), iteFalse0 (show (unbumpTorus m .c1 v).i ≠ m - 2 from by cases v; exact hi)]
      exact bump_unbump hm0 .c1 hv
  · dsimp only
    cases Nat.decEq v.i (m - 2) with
    | isTrue hi =>
      rw [iteTrue0 hi, even6_step_s2 .c2 (hls .c1), iteTrue0 (show (unbumpTorus m .c1 v).i = m - 2 from by cases v; exact hi)]
      exact bump_unbump hm0 .c1 hv
    | isFalse hi =>
      rw [iteFalse0 hi, even6_step_s2 .c2 (hls .c2), iteFalse0 (show (unbumpTorus m .c2 v).i ≠ m - 2 from by cases v; exact hi)]
      exact bump_unbump hm0 .c2 hv

private theorem even6Step_inv_s3 {m : Nat} (hm : 6 ≤ m) (c : Coord3) {v : TorusV} (hv : InTorus m v)
    (h3 : decMod m (layerSum m v) = 3) : even6Step m c (even6Inv m c v) = v := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hls : ∀ a : Coord3, layerSum m (unbumpTorus m a v) = 3 := fun a => (layerSum_unbump hm0 a hv).trans h3
  unfold even6Inv; dsimp only
  rw [iteFalse0 (by rw [h3]; decide), iteFalse0 (by rw [h3]; decide), iteFalse0 (by rw [h3]; decide), iteTrue0 h3]
  cases c
  · dsimp only
    cases Nat.decEq v.j (m - 2) with
    | isTrue hj =>
      rw [iteTrue0 hj, even6_step_s3 .c0 (hls .c2), iteTrue0 (show (unbumpTorus m .c2 v).j = m - 2 from by cases v; exact hj)]
      exact bump_unbump hm0 .c2 hv
    | isFalse hj =>
      rw [iteFalse0 hj, even6_step_s3 .c0 (hls .c0), iteFalse0 (show (unbumpTorus m .c0 v).j ≠ m - 2 from by cases v; exact hj)]
      exact bump_unbump hm0 .c0 hv
  · dsimp only; rw [even6_step_s3 .c1 (hls .c1)]
    cases Nat.decEq (unbumpTorus m .c1 v).j (m - 2) with
    | isTrue h => rw [iteTrue0 h]; exact bump_unbump hm0 .c1 hv
    | isFalse h => rw [iteFalse0 h]; exact bump_unbump hm0 .c1 hv
  · dsimp only
    cases Nat.decEq v.j (m - 2) with
    | isTrue hj =>
      rw [iteTrue0 hj, even6_step_s3 .c2 (hls .c0), iteTrue0 (show (unbumpTorus m .c0 v).j = m - 2 from by cases v; exact hj)]
      exact bump_unbump hm0 .c0 hv
    | isFalse hj =>
      rw [iteFalse0 hj, even6_step_s3 .c2 (hls .c2), iteFalse0 (show (unbumpTorus m .c2 v).j ≠ m - 2 from by cases v; exact hj)]
      exact bump_unbump hm0 .c2 hv

private theorem even6Step_inv_s4 {m : Nat} (hm : 6 ≤ m) (c : Coord3) {v : TorusV} (hv : InTorus m v)
    (h4 : decMod m (layerSum m v) = 4) : even6Step m c (even6Inv m c v) = v := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hls : ∀ a : Coord3, layerSum m (unbumpTorus m a v) = 4 := fun a => (layerSum_unbump hm0 a hv).trans h4
  unfold even6Inv; dsimp only
  rw [iteFalse0 (by rw [h4]; decide), iteFalse0 (by rw [h4]; decide), iteFalse0 (by rw [h4]; decide),
      iteFalse0 (by rw [h4]; decide), iteTrue0 h4]
  cases c
  · dsimp only; rw [even6_step_s4 .c0 (hls .c0)]
    cases Nat.decEq (unbumpTorus m .c0 v).i 0 with
    | isTrue h => rw [iteTrue0 h]; exact bump_unbump hm0 .c0 hv
    | isFalse h => rw [iteFalse0 h]; exact bump_unbump hm0 .c0 hv
  · dsimp only
    cases Nat.decEq v.i 0 with
    | isTrue hi =>
      rw [iteTrue0 hi, even6_step_s4 .c1 (hls .c2), iteTrue0 (show (unbumpTorus m .c2 v).i = 0 from by cases v; exact hi)]
      exact bump_unbump hm0 .c2 hv
    | isFalse hi =>
      rw [iteFalse0 hi, even6_step_s4 .c1 (hls .c1), iteFalse0 (show (unbumpTorus m .c1 v).i ≠ 0 from by cases v; exact hi)]
      exact bump_unbump hm0 .c1 hv
  · dsimp only
    cases Nat.decEq v.i 0 with
    | isTrue hi =>
      rw [iteTrue0 hi, even6_step_s4 .c2 (hls .c1), iteTrue0 (show (unbumpTorus m .c1 v).i = 0 from by cases v; exact hi)]
      exact bump_unbump hm0 .c1 hv
    | isFalse hi =>
      rw [iteFalse0 hi, even6_step_s4 .c2 (hls .c2), iteFalse0 (show (unbumpTorus m .c2 v).i ≠ 0 from by cases v; exact hi)]
      exact bump_unbump hm0 .c2 hv

private theorem even6Step_inv {m : Nat} (hm : 6 ≤ m) (c : Coord3) {v : TorusV} (hv : InTorus m v) :
    even6Step m c (even6Inv m c v) = v := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm4 : 4 ≤ m := Nat.le_trans (by decide) hm
  cases Nat.decEq (decMod m (layerSum m v)) 0 with
  | isTrue h0 =>
    unfold even6Inv; dsimp only; rw [iteTrue0 h0]
    unfold even6Step even6Perm; dsimp only
    rw [layerSum_invLStar hm0 c hv, h0, iteTrue0 rfl]
    cases c
    · exact lStar_inv_c0 hm4 hv
    · exact lStar_inv_c1 hm4 hv
    · exact lStar_inv_c2 hm4 hv
  | isFalse h0 =>
    cases Nat.decEq (decMod m (layerSum m v)) 1 with
    | isTrue h1 => exact even6Step_inv_s1 hm c hv h1
    | isFalse h1 =>
      cases Nat.decEq (decMod m (layerSum m v)) 2 with
      | isTrue h2 => exact even6Step_inv_s2 hm c hv h2
      | isFalse h2 =>
        cases Nat.decEq (decMod m (layerSum m v)) 3 with
        | isTrue h3 => exact even6Step_inv_s3 hm c hv h3
        | isFalse h3 =>
          cases Nat.decEq (decMod m (layerSum m v)) 4 with
          | isTrue h4 => exact even6Step_inv_s4 hm c hv h4
          | isFalse h4 =>
            unfold even6Inv; dsimp only
            rw [iteFalse0 h0, iteFalse0 h1, iteFalse0 h2, iteFalse0 h3, iteFalse0 h4]
            unfold even6Step even6Perm; dsimp only
            rw [layerSum_unbump hm0 c hv, iteFalse0 h0, iteFalse0 h1, iteFalse0 h2, iteFalse0 h3, iteFalse0 h4]
            cases c <;> (dsimp only [permStep]; exact bump_unbump hm0 _ hv)

private theorem even6_tail_const {m : Nat} (hm : 6 ≤ m) (c : Coord3) (n : Nat)
    (v : TorusV) (hv : InTorus m v) (hs : layerSum m v = 5) (hn : n ≤ m - 5) :
    iterN (even6Step m c) n v = iterN (bumpTorus m c) n v := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hgo : ∀ r : Nat, r ≤ n → iterN (even6Step m c) r v = iterN (bumpTorus m c) r v := by
    intro r; induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      have hrn : r < n := hr
      have hstep_l : iterN (even6Step m c) (r + 1) v = even6Step m c (iterN (even6Step m c) r v) := by
        rw [iterN_add]; rfl
      have hstep_r : iterN (bumpTorus m c) (r + 1) v = bumpTorus m c (iterN (bumpTorus m c) r v) := by
        rw [iterN_add]; rfl
      rw [hstep_l, hstep_r, ih (Nat.le_of_lt hrn)]
      have ⟨_, hu_ls⟩ := iterN_inTorus hm0 (fun x _ => ⟨c, rfl⟩) r hv
      have h5r : 5 + r < m := by
        have h1 : 5 + r < 5 + (m - 5) := nat_add_lt_add_left (Nat.lt_of_lt_of_le hrn hn) 5
        rw [Nat.add_comm 5 (m - 5), nat_sub_add_cancel (Nat.le_trans (by decide) hm)] at h1; exact h1
      have hls : layerSum m (iterN (bumpTorus m c) r v) = 5 + r := by rw [hu_ls, hs, modSmall h5r]
      have hge5 : 5 ≤ 5 + r := Nat.le_add_right 5 r
      unfold even6Step even6Perm; dsimp only
      rw [hls,
          iteFalse0 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hge5)),
          iteFalse0 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hge5)),
          iteFalse0 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hge5)),
          iteFalse0 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hge5)),
          iteFalse0 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hge5))]
      cases c <;> rfl
  exact hgo n (Nat.le_refl n)

/-! ### Small Even Case `m = 6`, Color 2 Index Table -/

private def idx6c2 (i j : Nat) : Nat :=
  match i, j with
  | 0, 0 => 0  | 0, 1 => 11 | 0, 2 => 30 | 0, 3 => 24 | 0, 4 => 17 | 0, _ => 20
  | 1, 0 => 1  | 1, 1 => 12 | 1, 2 => 31 | 1, 3 => 25 | 1, 4 => 7  | 1, _ => 8
  | 2, 0 => 2  | 2, 1 => 13 | 2, 2 => 32 | 2, 3 => 26 | 2, 4 => 18 | 2, _ => 21
  | 3, 0 => 3  | 3, 1 => 14 | 3, 2 => 33 | 3, 3 => 34 | 3, 4 => 27 | 3, _ => 9
  | 4, 0 => 22 | 4, 1 => 4  | 4, 2 => 15 | 4, 3 => 5  | 4, 4 => 19 | 4, _ => 28
  | _, 0 => 29 | _, 1 => 23 | _, 2 => 16 | _, 3 => 6  | _, 4 => 35 | _, _ => 10


/-! ### Miracle B Return Maps `even6R0`, `even6R1`, `even6R2` (`m ≥ 6`) -/

private theorem nat_sub_k_add {m a b : Nat} (hm : a + b ≤ m) :
    m - (a + b) + b = m - a := by
  have h1 : m - (a + b) + b + a = m - a + a := by
    rw [Nat.add_assoc, Nat.add_comm b a, nat_sub_add_cancel hm,
        nat_sub_add_cancel (Nat.le_trans (Nat.le_add_right a b) hm)]
  exact nat_add_right_cancel h1

private theorem nat_sub_lt_self {m a : Nat} (ha : 0 < a) (hm : a ≤ m) : m - a < m := by
  have h2 : m - a + 0 < m - a + a := nat_add_lt_add_left ha (m - a)
  rw [Nat.add_zero, nat_sub_add_cancel hm] at h2
  exact h2

private theorem mod_sub_add_sub {a b m : Nat} (hm : 0 < m) (ha : a ≤ m) (hb : b ≤ m)
    (hab : a + b ≤ m) (hpos : 0 < a + b) :
    ((m - a) + (m - b)) % m = m - (a + b) := by
  have h1 : m - a + (m - b) = m + (m - (a + b)) := by
    have h2 : (m - a + (m - b)) + (a + b) = (m + (m - (a + b))) + (a + b) := by
      rw [Nat.add_assoc m (m - (a + b)) (a + b), nat_sub_add_cancel hab]
      rw [Nat.add_assoc (m - a) (m - b) (a + b), Nat.add_comm a b, ← Nat.add_assoc (m - b) b a,
          nat_sub_add_cancel hb, Nat.add_comm m a, ← Nat.add_assoc (m - a) a m, nat_sub_add_cancel ha]
    exact nat_add_right_cancel h2
  rw [h1, mod_add_left _ m hm, modSmall (nat_sub_lt_self hpos hab)]

/-- Clean non-expanding 5-step decomposition of `iterN (even6Step m c) m (liftS0 m p)`. -/
private theorem even6_ret_from_v2 {m : Nat} (hm : 6 ≤ m) (c : Coord3) {p q r : Nat × Nat} (hp : InSq m p)
    (hv2_proj : let v2 := iterN (even6Step m c) 2 (liftS0 m p); (v2.i, v2.j) = q)
    (htail_proj : ∀ v2 : TorusV, InTorus m v2 → layerSum m v2 = 2 → (v2.i, v2.j) = q →
      let vf := iterN (bumpTorus m c) (m - 5) (iterN (even6Step m c) 3 v2)
      (vf.i, vf.j) = r) :
    iterN (even6Step m c) m (liftS0 m p) = liftS0 m r := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hbm : ∀ v, InTorus m v → ∃ a : Coord3, even6Step m c v = bumpTorus m a v :=
    fun v _ => permStep_is_bump m (even6Perm m v) c v
  have hv0_in := liftS0_inTorus hm0 hp
  have hv0_ls := liftS0_layerSum hm0 hp
  have ⟨hv2_in, hv2_ls⟩ := iterN_inTorus hm0 hbm 2 hv0_in
  rw [hv0_ls, Nat.zero_add, modSmall (Nat.lt_of_lt_of_le (by decide) hm)] at hv2_ls
  have ⟨hv5_in, hv5_ls⟩ := iterN_inTorus hm0 hbm 5 hv0_in
  rw [hv0_ls, Nat.zero_add, modSmall (Nat.lt_of_lt_of_le (by decide) hm)] at hv5_ls
  have ⟨hfm_in, hfm_ls⟩ := iterN_inTorus hm0 hbm m hv0_in
  rw [hv0_ls, Nat.zero_add, mod_self_zero m hm0] at hfm_ls
  have hsplit : m = 5 + (m - 5) := by
    rw [Nat.add_comm, nat_sub_add_cancel (Nat.le_trans (by decide) hm)]
  have htot : iterN (even6Step m c) m (liftS0 m p) =
      iterN (bumpTorus m c) (m - 5) (iterN (even6Step m c) 3 (iterN (even6Step m c) 2 (liftS0 m p))) := by
    have h1 : iterN (even6Step m c) m (liftS0 m p) = iterN (even6Step m c) (5 + (m - 5)) (liftS0 m p) :=
      congrArg (fun n => iterN (even6Step m c) n (liftS0 m p)) hsplit
    rw [h1, iterN_add (even6Step m c) 5 (m - 5) (liftS0 m p),
        even6_tail_const hm c (m - 5) _ hv5_in hv5_ls (Nat.le_refl _)]
    have h23 : (5 : Nat) = 2 + 3 := rfl
    rw [h23, iterN_add (even6Step m c) 2 3 (liftS0 m p)]
  have hpr := htail_proj _ hv2_in hv2_ls hv2_proj
  rw [← liftS0_proj_eq hm0 hfm_in hfm_ls, htot]
  exact congrArg (liftS0 m) hpr

private def even6V2_c0 (m : Nat) (p : Nat × Nat) : Nat × Nat :=
  let i := p.1; let j := p.2
  if i = m - 1 ∧ j = 0 then (0, 0)
  else if j = m - 1 then (if i = 0 then (0, 1) else (i, 0))
  else ((i + 1) % m, (j + 1) % m)

private def even6V2_c1 (m : Nat) (p : Nat × Nat) : Nat × Nat :=
  let i := p.1; let j := p.2
  if i = 0 then
    if j = m - 2 then (1 % m, j) else if j = m - 1 then (0, j) else (0, (j + 1) % m)
  else if i = m - 2 then
    if j = 0 then (i, 0) else if j = m - 1 then ((i + 1) % m, j) else (i, (j + 1) % m)
  else if i = m - 1 then
    if j = 0 then ((i + 1) % m, 0) else if j = m - 1 then (i, (j + 1) % m) else (i, j)
  else if i + j = m - 2 then ((i + 1) % m, j)
  else (i, (j + 1) % m)

private def even6V2_c2 (m : Nat) (p : Nat × Nat) : Nat × Nat :=
  let i := p.1; let j := p.2
  if 0 < i ∧ i < m - 1 ∧ i + j = m - 1 then (i, (j + 1) % m)
  else if (i = m - 2 ∧ (j = 0 ∨ j = m - 1)) ∨ i = m - 1 then ((i + 1) % m, (j + 1) % m)
  else if j = m - 1 then ((i + 2) % m, j)
  else ((i + 1) % m, j)

private def even6R0 (m : Nat) (p : Nat × Nat) : Nat × Nat :=
  let i := p.1; let j := p.2
  if j = m - 3 then ((i + (m - 2)) % m, m - 2)
  else if j = m - 1 then (if i = 0 then (m - 2, 1) else ((i + (m - 2)) % m, 0))
  else if i = m - 1 ∧ j = 0 then (m - 2, 0)
  else ((i + (m - 1)) % m, (j + 1) % m)

private def even6R1 (m : Nat) (p : Nat × Nat) : Nat × Nat :=
  let i := p.1; let j := p.2
  if i = 0 then
    if j = m - 2 then (1, m - 4) else if j = m - 1 then (0, m - 4) else (0, (j + (m - 2)) % m)
  else if i = m - 2 then
    if j = 0 then (m - 2, m - 3) else if j = m - 1 then (m - 1, m - 3) else (m - 2, (j + (m - 2)) % m)
  else if i = m - 1 then
    if j = 0 then (0, m - 3) else if j = m - 1 then (m - 1, m - 2) else (m - 1, (j + (m - 2)) % m)
  else if i + j = m - 2 then
    if i = m - 3 then (m - 2, m - 2) else (i + 1, (j + (m - 2)) % m)
  else (i, (j + (m - 1)) % m)

private def even6Tail_c2 (m : Nat) (q : Nat × Nat) : Nat × Nat :=
  let i2 := q.1; let j2 := q.2
  let j3 := if i2 = m - 2 then (j2 + 1) % m else j2
  let i4 := if j3 = m - 2 then (i2 + 1) % m else i2
  let j5 := if i4 = 0 then (j3 + 1) % m else j3
  (i4, j5)

private def even6R2 (m : Nat) (p : Nat × Nat) : Nat × Nat :=
  even6Tail_c2 m (even6V2_c2 m p)

private theorem even6_v2_helper {m : Nat} (hm : 6 ≤ m) (c a0 : Coord3) {p : Nat × Nat} (hp : InSq m p)
    (h0 : permStep m (lStarPerm m p.1 p.2) c (liftS0 m p) = bumpTorus m a0 (liftS0 m p)) :
    let v1 := bumpTorus m a0 (liftS0 m p)
    iterN (even6Step m c) 2 (liftS0 m p) = permStep m (if v1.k = 2 then 1 else 3) c v1 := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hv0_ls : layerSum m (liftS0 m p) = 0 := liftS0_layerSum hm0 hp
  have hv1_eq : even6Step m c (liftS0 m p) = bumpTorus m a0 (liftS0 m p) := by
    rw [even6_step_s0 c hv0_ls]; exact h0
  have hv1_ls : layerSum m (bumpTorus m a0 (liftS0 m p)) = 1 := by
    rw [layerSum_bump hm0 a0, hv0_ls, Nat.zero_add, modSmall (Nat.lt_of_lt_of_le (by decide) hm)]
  rw [iterN_2, hv1_eq, even6_step_s1 c hv1_ls]

private theorem hk1_inc_iff {m i j : Nat} (hm : 6 ≤ m) (hi : i < m) (hj : j < m) :
    ((liftS0 m (i, j)).k + 1) % m = 2 ↔ i + j = m - 1 := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hklt : (liftS0 m (i, j)).k < m := mod_lt_of_pos _ m hm0
  have h1 := liftS0_k_eq_1 (Nat.le_trans (by decide) hm) hi hj
  refine Iff.trans ?_ h1
  rw [inc_mod_eq hklt]
  cases Nat.decEq ((liftS0 m (i, j)).k + 1) m with
  | isTrue h =>
    rw [iteTrue0 h]
    exact ⟨fun h0 => False.elim (Nat.noConfusion h0), fun he => by
      rw [he] at h; exact False.elim (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hm) h)⟩
  | isFalse h =>
    rw [iteFalse0 h]
    exact ⟨fun h2 => Nat.succ.inj h2, fun he => by rw [he]⟩

private theorem even6_v2_c0_im1 {m i j : Nat} (hm : 6 ≤ m) (hp : InSq m (i, j)) (him : i = m - 1) :
    let v2 := iterN (even6Step m .c0) 2 (liftS0 m (i, j))
    (v2.i, v2.j) = even6V2_c0 m (i, j) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hk2 := liftS0_k_eq_2 (Nat.le_trans (by decide) hm) hp.1 hp.2
  have hk1 := hk1_inc_iff hm hp.1 hp.2
  dsimp only; unfold even6V2_c0; dsimp only
  cases Nat.decEq j 0 with
  | isTrue hj0 =>
    have hp0 : lStarPerm m i j = 4 := by unfold lStarPerm; rw [iteTrue0 him, iteTrue0 hj0]
    rw [even6_v2_helper hm .c0 .c2 hp (by rw [hp0]; rfl)]
    have hk_eq : (bumpTorus m .c2 (liftS0 m (i, j))).k = 2 := hk1.2 (by rw [him, hj0, Nat.add_zero])
    rw [iteTrue0 hk_eq, iteTrue0 ⟨him, hj0⟩]
    dsimp only [permStep, bumpTorus, liftS0]; rw [him, inc_mod_top hm0, hj0]; rfl
  | isFalse hj0 =>
    rw [iteFalse0 (fun h => hj0 h.2)]
    cases Nat.decEq j (m - 1) with
    | isTrue hjm =>
      have hp0 : lStarPerm m i j = 5 := by unfold lStarPerm; rw [iteTrue0 him, iteFalse0 hj0, iteTrue0 hjm]
      rw [even6_v2_helper hm .c0 .c2 hp (by rw [hp0]; rfl)]
      have hne : (bumpTorus m .c2 (liftS0 m (i, j))).k ≠ 2 := by
        intro h2; have hij := hk1.1 h2; rw [him, hjm] at hij
        have hle : m - 1 + 1 ≤ m - 1 + (m - 1) := nat_add_le_add_left (nat_pos_of_ne_zero (nat_sub_1_ne_0 hm2)) (m - 1)
        rw [hij, nat_sub_add_cancel hm0] at hle; exact Nat.not_le_of_gt (nat_sub_1_lt hm0) hle
      rw [iteFalse0 hne, iteTrue0 hjm, iteFalse0 (by rw [him]; exact nat_sub_1_ne_0 hm2)]
      dsimp only [permStep, bumpTorus, liftS0]; rw [hjm, inc_mod_top hm0]; rfl
    | isFalse hjm =>
      have hp0 : lStarPerm m i j = 1 := by unfold lStarPerm; rw [iteTrue0 him, iteFalse0 hj0, iteFalse0 hjm]
      rw [even6_v2_helper hm .c0 .c0 hp (by rw [hp0]; rfl)]
      have hne : (bumpTorus m .c0 (liftS0 m (i, j))).k ≠ 2 := by
        intro h2; rcases hk2.1 h2 with hij | ⟨_, hj'⟩
        · rw [him] at hij; exact Nat.not_le_of_gt (nat_sub_2_lt_sub_1 hm2) (by rw [← hij]; exact Nat.le_add_right _ _)
        · exact hjm hj'
      rw [iteFalse0 hne, iteFalse0 hjm]; rfl

private theorem even6_v2_c0_eq {m : Nat} (hm : 6 ≤ m) {p : Nat × Nat} (hp : InSq m p) :
    let v2 := iterN (even6Step m .c0) 2 (liftS0 m p)
    (v2.i, v2.j) = even6V2_c0 m p := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  cases p with | mk i j =>
  cases Nat.decEq i (m - 1) with
  | isTrue him => exact even6_v2_c0_im1 hm hp him
  | isFalse him =>
    have hk2 := liftS0_k_eq_2 (Nat.le_trans (by decide) hm) hp.1 hp.2
    have hk1 := hk1_inc_iff hm hp.1 hp.2
    dsimp only; unfold even6V2_c0; dsimp only; rw [iteFalse0 (fun h => him h.1)]
    cases Nat.decEq j (m - 1) with
    | isTrue hjm =>
      rw [iteTrue0 hjm]
      cases Nat.decEq i 0 with
      | isTrue hi0 =>
        have hp0 : lStarPerm m i j = 3 := by unfold lStarPerm; rw [iteFalse0 him, iteTrue0 hjm, iteTrue0 hi0]
        rw [even6_v2_helper hm .c0 .c1 hp (by rw [hp0]; rfl)]
        have hne : (bumpTorus m .c1 (liftS0 m (i, j))).k ≠ 2 := by
          intro h2; rcases hk2.1 h2 with hij | ⟨hi', _⟩
          · rw [hi0, hjm, Nat.zero_add] at hij; exact nat_sub_1_ne_sub_2 hm2 hij
          · exact him hi'
        rw [iteFalse0 hne, iteTrue0 hi0]; dsimp only [permStep, bumpTorus, liftS0]
        rw [hi0, hjm, inc_mod_top hm0, modSmall (Nat.lt_of_lt_of_le (by decide) hm)]; rfl
      | isFalse hi0 =>
        have hp0 : permStep m (lStarPerm m i j) .c0 (liftS0 m (i, j)) = bumpTorus m .c2 (liftS0 m (i, j)) := by
          unfold lStarPerm; rw [iteFalse0 him, iteTrue0 hjm, iteFalse0 hi0]
          cases Nat.decEq i (m - 2) with | isTrue h => rw [iteTrue0 h]; rfl | isFalse h => rw [iteFalse0 h]; rfl
        rw [even6_v2_helper hm .c0 .c2 hp hp0]
        have hne : (bumpTorus m .c2 (liftS0 m (i, j))).k ≠ 2 := by
          intro h2; have hij := hk1.1 h2; rw [hjm] at hij
          exact hi0 (nat_add_right_cancel (by rw [Nat.zero_add]; exact hij))
        rw [iteFalse0 hne, iteFalse0 hi0]; dsimp only [permStep, bumpTorus, liftS0]; rw [hjm, inc_mod_top hm0]; rfl
    | isFalse hjm =>
      rw [iteFalse0 hjm]
      cases Nat.decEq (i + j) (m - 2) with
      | isTrue hd =>
        have hp0 : permStep m (lStarPerm m i j) .c0 (liftS0 m (i, j)) = bumpTorus m .c1 (liftS0 m (i, j)) := by
          unfold lStarPerm; rw [iteFalse0 him, iteFalse0 hjm, iteTrue0 hd]
          cases Nat.decEq i (m - 2) with | isTrue h => rw [iteTrue0 h]; rfl | isFalse h => rw [iteFalse0 h]; rfl
        have hk_eq : (bumpTorus m .c1 (liftS0 m (i, j))).k = 2 := hk2.2 (Or.inl hd)
        rw [even6_v2_helper hm .c0 .c1 hp hp0, iteTrue0 hk_eq]; rfl
      | isFalse hd =>
        have hp0 : lStarPerm m i j = 0 := by unfold lStarPerm; rw [iteFalse0 him, iteFalse0 hjm, iteFalse0 hd]
        rw [even6_v2_helper hm .c0 .c0 hp (by rw [hp0]; rfl)]
        have hne : (bumpTorus m .c0 (liftS0 m (i, j))).k ≠ 2 := fun h2 =>
          match hk2.1 h2 with | Or.inl h => hd h | Or.inr ⟨h, _⟩ => him h
        rw [iteFalse0 hne]; rfl

private theorem even6_v2_c1_eq {m : Nat} (hm : 6 ≤ m) {p : Nat × Nat} (hp : InSq m p) :
    let v2 := iterN (even6Step m .c1) 2 (liftS0 m p)
    (v2.i, v2.j) = even6V2_c1 m p := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  cases p with | mk i j =>
  dsimp only
  have hv0_ls : layerSum m (liftS0 m (i, j)) = 0 := liftS0_layerSum hm0 hp
  have hv1_ls : layerSum m (even6Step m .c1 (liftS0 m (i, j))) = 1 := by
    rcases permStep_is_bump m (even6Perm m (liftS0 m (i, j))) .c1 (liftS0 m (i, j)) with ⟨a, ha⟩
    rw [even6Step, ha, layerSum_bump hm0 a, hv0_ls, Nat.zero_add, modSmall (Nat.lt_of_lt_of_le (by decide) hm)]
  rw [iterN_2, even6_step_s1 .c1 hv1_ls, even6_step_s0 .c1 hv0_ls]
  have hs1_ij : ∀ u : TorusV, ((permStep m (if u.k = 2 then 1 else 3) .c1 u).i,
      (permStep m (if u.k = 2 then 1 else 3) .c1 u).j) = (u.i, u.j) := fun u => by
    cases Nat.decEq u.k 2 with | isTrue h => rw [iteTrue0 h]; rfl | isFalse h => rw [iteFalse0 h]; rfl
  rw [hs1_ij]; dsimp only [liftS0]; unfold even6V2_c1; dsimp only
  cases Nat.decEq i 0 with
  | isTrue hi0 =>
    rw [iteTrue0 hi0]
    have hnem1 : i ≠ m - 1 := by rw [hi0]; exact (nat_sub_1_ne_0 hm2).symm
    cases Nat.decEq j (m - 2) with
    | isTrue hj2 =>
      have hp0 : lStarPerm m i j = 2 := by
        unfold lStarPerm; rw [iteFalse0 hnem1, iteFalse0 (by rw [hj2]; exact (nat_sub_1_ne_sub_2 hm2).symm),
            iteTrue0 (by rw [hi0, Nat.zero_add, hj2]), iteFalse0 (by rw [hi0]; exact (nat_sub_2_ne_0 hm3).symm)]
      rw [hp0, iteTrue0 hj2]; dsimp only [permStep, bumpTorus]; rw [hi0]; rfl
    | isFalse hj2 =>
      rw [iteFalse0 hj2]
      cases Nat.decEq j (m - 1) with
      | isTrue hjm =>
        have hp0 : lStarPerm m i j = 3 := by unfold lStarPerm; rw [iteFalse0 hnem1, iteTrue0 hjm, iteTrue0 hi0]
        rw [hp0, iteTrue0 hjm]; dsimp only [permStep, bumpTorus]; rw [hi0]; rfl
      | isFalse hjm =>
        have hp0 : lStarPerm m i j = 0 := by
          unfold lStarPerm; rw [iteFalse0 hnem1, iteFalse0 hjm, iteFalse0 (by rw [hi0, Nat.zero_add]; exact hj2)]
        rw [hp0, iteFalse0 hjm]; dsimp only [permStep, bumpTorus]; rw [hi0]; rfl
  | isFalse hi0 =>
    rw [iteFalse0 hi0]
    cases Nat.decEq i (m - 2) with
    | isTrue hi2 =>
      rw [iteTrue0 hi2]
      have hnem1 : i ≠ m - 1 := by rw [hi2]; exact (nat_sub_1_ne_sub_2 hm2).symm
      cases Nat.decEq j 0 with
      | isTrue hj0 =>
        have hp0 : lStarPerm m i j = 3 := by
          unfold lStarPerm; rw [iteFalse0 hnem1, iteFalse0 (by rw [hj0]; exact (nat_sub_1_ne_0 hm2).symm),
              iteTrue0 (by rw [hi2, hj0, Nat.add_zero]), iteTrue0 hi2]
        rw [hp0, iteTrue0 hj0]; dsimp only [permStep, bumpTorus]; rw [hj0]; rfl
      | isFalse hj0 =>
        rw [iteFalse0 hj0]
        cases Nat.decEq j (m - 1) with
        | isTrue hjm =>
          have hp0 : lStarPerm m i j = 4 := by unfold lStarPerm; rw [iteFalse0 hnem1, iteTrue0 hjm, iteFalse0 hi0, iteTrue0 hi2]
          rw [hp0, iteTrue0 hjm]; rfl
        | isFalse hjm =>
          have hp0 : lStarPerm m i j = 0 := by
            unfold lStarPerm; rw [iteFalse0 hnem1, iteFalse0 hjm,
                iteFalse0 (fun h => hj0 (nat_add_left_cancel (a := i) (by rw [Nat.add_zero, h, hi2])))]
          rw [hp0, iteFalse0 hjm]; rfl
    | isFalse hi2 =>
      rw [iteFalse0 hi2]
      cases Nat.decEq i (m - 1) with
      | isTrue him =>
        rw [iteTrue0 him]
        cases Nat.decEq j 0 with
        | isTrue hj0 =>
          have hp0 : lStarPerm m i j = 4 := by unfold lStarPerm; rw [iteTrue0 him, iteTrue0 hj0]
          rw [hp0, iteTrue0 hj0]; dsimp only [permStep, bumpTorus]; rw [hj0]; rfl
        | isFalse hj0 =>
          rw [iteFalse0 hj0]
          cases Nat.decEq j (m - 1) with
          | isTrue hjm =>
            have hp0 : lStarPerm m i j = 5 := by unfold lStarPerm; rw [iteTrue0 him, iteFalse0 hj0, iteTrue0 hjm]
            rw [hp0, iteTrue0 hjm]; rfl
          | isFalse hjm =>
            have hp0 : lStarPerm m i j = 1 := by unfold lStarPerm; rw [iteTrue0 him, iteFalse0 hj0, iteFalse0 hjm]
            rw [hp0, iteFalse0 hjm]; rfl
      | isFalse him =>
        rw [iteFalse0 him]
        cases Nat.decEq j (m - 1) with
        | isTrue hjm =>
          have hne : i + j ≠ m - 2 := fun h =>
            Nat.not_le_of_gt (nat_sub_2_lt_sub_1 hm2) (by rw [← h, hjm]; exact Nat.le_add_left _ _)
          have hp0 : lStarPerm m i j = 5 := by unfold lStarPerm; rw [iteFalse0 him, iteTrue0 hjm, iteFalse0 hi0, iteFalse0 hi2]
          rw [hp0, iteFalse0 hne]; rfl
        | isFalse hjm =>
          cases Nat.decEq (i + j) (m - 2) with
          | isTrue hd =>
            have hp0 : lStarPerm m i j = 2 := by unfold lStarPerm; rw [iteFalse0 him, iteFalse0 hjm, iteTrue0 hd, iteFalse0 hi2]
            rw [hp0, iteTrue0 hd]; rfl
          | isFalse hd =>
            have hp0 : lStarPerm m i j = 0 := by unfold lStarPerm; rw [iteFalse0 him, iteFalse0 hjm, iteFalse0 hd]
            rw [hp0, iteFalse0 hd]; rfl

private theorem even6_v2_c2_im1 {m i j : Nat} (hm : 6 ≤ m) (hp : InSq m (i, j)) (him : i = m - 1) :
    let v2 := iterN (even6Step m .c2) 2 (liftS0 m (i, j))
    (v2.i, v2.j) = even6V2_c2 m (i, j) := by
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hk2 := liftS0_k_eq_2 (Nat.le_trans (by decide) hm) hp.1 hp.2
  dsimp only; unfold even6V2_c2; dsimp only
  rw [iteFalse0 (fun h => Nat.lt_irrefl _ (by rw [him] at h; exact h.2.1)), iteTrue0 (Or.inr him)]
  cases Nat.decEq j 0 with
  | isTrue hj0 =>
    have hp0 : lStarPerm m i j = 4 := by unfold lStarPerm; rw [iteTrue0 him, iteTrue0 hj0]
    rw [even6_v2_helper hm .c2 .c1 hp (by rw [hp0]; rfl)]
    have hne : (bumpTorus m .c1 (liftS0 m (i, j))).k ≠ 2 := by
      intro h2; rcases hk2.1 h2 with hij | ⟨_, hjm⟩
      · rw [him, hj0, Nat.add_zero] at hij; exact nat_sub_1_ne_sub_2 hm2 hij
      · rw [hj0] at hjm; exact nat_sub_1_ne_0 hm2 hjm.symm
    rw [iteFalse0 hne]; rfl
  | isFalse hj0 =>
    cases Nat.decEq j (m - 1) with
    | isTrue hjm =>
      have hp0 : lStarPerm m i j = 5 := by unfold lStarPerm; rw [iteTrue0 him, iteFalse0 hj0, iteTrue0 hjm]
      have hk_eq : (bumpTorus m .c0 (liftS0 m (i, j))).k = 2 := hk2.2 (Or.inr ⟨him, hjm⟩)
      rw [even6_v2_helper hm .c2 .c0 hp (by rw [hp0]; rfl), iteTrue0 hk_eq]; rfl
    | isFalse hjm =>
      have hp0 : lStarPerm m i j = 1 := by unfold lStarPerm; rw [iteTrue0 him, iteFalse0 hj0, iteFalse0 hjm]
      rw [even6_v2_helper hm .c2 .c1 hp (by rw [hp0]; rfl)]
      have hne : (bumpTorus m .c1 (liftS0 m (i, j))).k ≠ 2 := by
        intro h2; rcases hk2.1 h2 with hij | ⟨_, hj'⟩
        · rw [him] at hij; exact Nat.not_le_of_gt (nat_sub_2_lt_sub_1 hm2) (by rw [← hij]; exact Nat.le_add_right _ _)
        · exact hjm hj'
      rw [iteFalse0 hne]; rfl

private theorem even6_v2_c2_jm1 {m i j : Nat} (hm : 6 ≤ m) (hp : InSq m (i, j))
    (him : i ≠ m - 1) (hjm : j = m - 1) :
    let v2 := iterN (even6Step m .c2) 2 (liftS0 m (i, j))
    (v2.i, v2.j) = even6V2_c2 m (i, j) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hk2 := liftS0_k_eq_2 (Nat.le_trans (by decide) hm) hp.1 hp.2
  dsimp only; unfold even6V2_c2; dsimp only
  have hne1 : ¬ (0 < i ∧ i < m - 1 ∧ i + j = m - 1) := by
    rintro ⟨hi0, _, hij⟩; rw [hjm] at hij
    have : i = 0 := nat_add_right_cancel (by rw [Nat.zero_add]; exact hij)
    rw [this] at hi0; exact Nat.lt_irrefl 0 hi0
  rw [iteFalse0 hne1]
  cases Nat.decEq i (m - 2) with
  | isTrue hi2 =>
    have hp0 : lStarPerm m i j = 4 := by
      unfold lStarPerm; rw [iteFalse0 him, iteTrue0 hjm, iteFalse0 (by rw [hi2]; exact nat_sub_2_ne_0 hm3), iteTrue0 hi2]
    rw [even6_v2_helper hm .c2 .c1 hp (by rw [hp0]; rfl)]
    have hne : (bumpTorus m .c1 (liftS0 m (i, j))).k ≠ 2 := by
      intro h2; rcases hk2.1 h2 with hij | ⟨hi', _⟩
      · rw [hjm] at hij; exact Nat.not_le_of_gt (nat_sub_2_lt_sub_1 hm2) (by rw [← hij]; exact Nat.le_add_left _ _)
      · exact him hi'
    rw [iteFalse0 hne, iteTrue0 (Or.inl ⟨hi2, Or.inr hjm⟩)]; rfl
  | isFalse hi2 =>
    have hne2 : ¬ ((i = m - 2 ∧ (j = 0 ∨ j = m - 1)) ∨ i = m - 1) := by rintro (⟨h, _⟩ | h); exact hi2 h; exact him h
    have hp0 : permStep m (lStarPerm m i j) .c2 (liftS0 m (i, j)) = bumpTorus m .c0 (liftS0 m (i, j)) := by
      unfold lStarPerm; rw [iteFalse0 him, iteTrue0 hjm]
      cases Nat.decEq i 0 with | isTrue h => rw [iteTrue0 h]; rfl | isFalse h => rw [iteFalse0 h, iteFalse0 hi2]; rfl
    rw [even6_v2_helper hm .c2 .c0 hp hp0]
    have hne : (bumpTorus m .c0 (liftS0 m (i, j))).k ≠ 2 := by
      intro h2; rcases hk2.1 h2 with hij | ⟨hi', _⟩
      · rw [hjm] at hij; exact Nat.not_le_of_gt (nat_sub_2_lt_sub_1 hm2) (by rw [← hij]; exact Nat.le_add_left _ _)
      · exact him hi'
    rw [iteFalse0 hne, iteFalse0 hne2, iteTrue0 hjm]; dsimp only [permStep, bumpTorus, liftS0]
    rw [mod_add_mod_left (i + 1) 1 m hm0, Nat.add_assoc]; rfl

private theorem even6_v2_c2_eq {m : Nat} (hm : 6 ≤ m) {p : Nat × Nat} (hp : InSq m p) :
    let v2 := iterN (even6Step m .c2) 2 (liftS0 m p)
    (v2.i, v2.j) = even6V2_c2 m p := by
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  cases p with | mk i j =>
  cases Nat.decEq i (m - 1) with
  | isTrue him => exact even6_v2_c2_im1 hm hp him
  | isFalse him =>
    cases Nat.decEq j (m - 1) with
    | isTrue hjm => exact even6_v2_c2_jm1 hm hp him hjm
    | isFalse hjm =>
      have hk2 := liftS0_k_eq_2 (Nat.le_trans (by decide) hm) hp.1 hp.2
      have hk1 := hk1_inc_iff hm hp.1 hp.2
      dsimp only; unfold even6V2_c2; dsimp only
      cases Nat.decEq (i + j) (m - 2) with
      | isTrue hd =>
        rw [iteFalse0 (fun h => nat_sub_1_ne_sub_2 hm2 (h.2.2.symm.trans hd))]
        cases Nat.decEq i (m - 2) with
        | isTrue hi2 =>
          have hj0 : j = 0 := nat_add_left_cancel (a := i) (by rw [Nat.add_zero, hd, hi2])
          have hp0 : lStarPerm m i j = 3 := by unfold lStarPerm; rw [iteFalse0 him, iteFalse0 hjm, iteTrue0 hd, iteTrue0 hi2]
          have hk_eq : (bumpTorus m .c0 (liftS0 m (i, j))).k = 2 := hk2.2 (Or.inl hd)
          rw [even6_v2_helper hm .c2 .c0 hp (by rw [hp0]; rfl), iteTrue0 hk_eq, iteTrue0 (Or.inl ⟨hi2, Or.inl hj0⟩)]; rfl
        | isFalse hi2 =>
          have hne2 : ¬ ((i = m - 2 ∧ (j = 0 ∨ j = m - 1)) ∨ i = m - 1) := by rintro (⟨h, _⟩ | h); exact hi2 h; exact him h
          have hp0 : lStarPerm m i j = 2 := by unfold lStarPerm; rw [iteFalse0 him, iteFalse0 hjm, iteTrue0 hd, iteFalse0 hi2]
          have hne : (bumpTorus m .c2 (liftS0 m (i, j))).k ≠ 2 := fun h2 => nat_sub_1_ne_sub_2 hm2 ((hk1.1 h2).symm.trans hd)
          rw [even6_v2_helper hm .c2 .c2 hp (by rw [hp0]; rfl), iteFalse0 hne, iteFalse0 hne2, iteFalse0 hjm]; rfl
      | isFalse hd =>
        have hp0 : lStarPerm m i j = 0 := by unfold lStarPerm; rw [iteFalse0 him, iteFalse0 hjm, iteFalse0 hd]
        rw [even6_v2_helper hm .c2 .c2 hp (by rw [hp0]; rfl)]
        have hne2 : ¬ ((i = m - 2 ∧ (j = 0 ∨ j = m - 1)) ∨ i = m - 1) := by
          rintro (⟨hi2, hj0 | hj'⟩ | h); exact hd (by rw [hi2, hj0, Nat.add_zero]); exact hjm hj'; exact him h
        cases Nat.decEq (i + j) (m - 1) with
        | isTrue hij =>
          have hi0 : 0 < i := by cases i with | zero => rw [Nat.zero_add] at hij; exact False.elim (hjm hij) | succ _ => exact Nat.zero_lt_succ _
          have hk_eq : (bumpTorus m .c2 (liftS0 m (i, j))).k = 2 := hk1.2 hij
          rw [iteTrue0 hk_eq, iteTrue0 ⟨hi0, nat_lt_sub1_of_ne hp.1 him, hij⟩]; rfl
        | isFalse hij =>
          have hne : (bumpTorus m .c2 (liftS0 m (i, j))).k ≠ 2 := fun h2 => hij (hk1.1 h2)
          rw [iteFalse0 hne, iteFalse0 (fun h => hij h.2.2), iteFalse0 hne2, iteFalse0 hjm]; rfl

private theorem even6_tail_c0_proj {m : Nat} (hm : 6 ≤ m) (v2 : TorusV) (hv2_in : InTorus m v2)
    (hv2_ls : layerSum m v2 = 2) :
    let vf := iterN (bumpTorus m .c0) (m - 5) (iterN (even6Step m .c0) 3 v2)
    (vf.i, vf.j) = if v2.j = m - 2 then ((v2.i + (m - 3)) % m, m - 2) else ((v2.i + (m - 2)) % m, v2.j) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm5 : 5 ≤ m := Nat.le_trans (by decide) hm
  have hs2 : even6Step m .c0 v2 = bumpTorus m .c0 v2 := by
    rw [even6_step_s2 .c0 hv2_ls]; cases Nat.decEq v2.i (m - 2) with
    | isTrue h => rw [iteTrue0 h]; rfl
    | isFalse h => rw [iteFalse0 h]; rfl
  let v3 := bumpTorus m .c0 v2
  have hv3_in : InTorus m v3 := bumpTorus_inTorus hm0 .c0 hv2_in
  have hv3_ls : layerSum m v3 = 3 := by
    rw [layerSum_bump hm0 .c0, hv2_ls, modSmall (Nat.lt_of_lt_of_le (by decide) hm)]
  have h25 : 2 + (m - 5) = m - 3 := by
    have : 2 + (m - 5) = m - (3 + 2) + 2 := by rw [Nat.add_comm]
    rw [this]; exact nat_sub_k_add hm5
  have h35 : 3 + (m - 5) = m - 2 := by
    have : 3 + (m - 5) = m - (2 + 3) + 3 := by rw [Nat.add_comm]
    rw [this]; exact nat_sub_k_add hm5
  have hs4 : ∀ u : TorusV, layerSum m u = 4 → even6Step m .c0 u = bumpTorus m .c0 u := fun u hu => by
    rw [even6_step_s4 .c0 hu]; cases Nat.decEq u.i 0 with
    | isTrue h => rw [iteTrue0 h]; rfl
    | isFalse h => rw [iteFalse0 h]; rfl
  dsimp only; rw [iterN_3, hs2]
  cases Nat.decEq v2.j (m - 2) with
  | isTrue hj =>
    have hs3 : even6Step m .c0 v3 = bumpTorus m .c2 v3 := by
      rw [even6_step_s3 .c0 hv3_ls, iteTrue0 (show v3.j = m - 2 from by cases v2; exact hj)]; rfl
    have hv4_in := bumpTorus_inTorus hm0 .c2 hv3_in
    have hv4_ls : layerSum m (bumpTorus m .c2 v3) = 4 := by
      rw [layerSum_bump hm0 .c2, hv3_ls, modSmall (Nat.lt_of_lt_of_le (by decide) hm)]
    rw [hs3, hs4 _ hv4_ls, iterN_bump_const hm0 .c0 (m - 5) _ (bumpTorus_inTorus hm0 .c0 hv4_in), iteTrue0 hj]
    dsimp only [v3, bumpTorus]
    rw [mod_add_mod_left _ (m - 5) m hm0, Nat.add_assoc _ 1 (m - 5), mod_add_mod_left _ (1 + (m - 5)) m hm0,
        Nat.add_assoc, show 1 + (1 + (m - 5)) = 2 + (m - 5) from by rw [← Nat.add_assoc], h25, hj]
  | isFalse hj =>
    have hs3 : even6Step m .c0 v3 = bumpTorus m .c0 v3 := by
      rw [even6_step_s3 .c0 hv3_ls, iteFalse0 (show v3.j ≠ m - 2 from by cases v2; exact hj)]; rfl
    have hv4_in := bumpTorus_inTorus hm0 .c0 hv3_in
    have hv4_ls : layerSum m (bumpTorus m .c0 v3) = 4 := by
      rw [layerSum_bump hm0 .c0, hv3_ls, modSmall (Nat.lt_of_lt_of_le (by decide) hm)]
    rw [hs3, hs4 _ hv4_ls, iterN_bump_const hm0 .c0 (m - 5) _ (bumpTorus_inTorus hm0 .c0 hv4_in), iteFalse0 hj]
    dsimp only [v3, bumpTorus]
    rw [mod_add_mod_left _ (m - 5) m hm0, Nat.add_assoc _ 1 (m - 5), mod_add_mod_left _ (1 + (m - 5)) m hm0,
        Nat.add_assoc _ 1 (1 + (m - 5)), mod_add_mod_left _ (1 + (1 + (m - 5))) m hm0, Nat.add_assoc,
        show 1 + (1 + (1 + (m - 5))) = 3 + (m - 5) from by rw [← Nat.add_assoc, ← Nat.add_assoc], h35]

private theorem even6_ret_c0_proj {m i j : Nat} (hm : 6 ≤ m) (hp : InSq m (i, j)) :
    let q := even6V2_c0 m (i, j)
    (if q.2 = m - 2 then ((q.1 + (m - 3)) % m, m - 2) else ((q.1 + (m - 2)) % m, q.2)) = even6R0 m (i, j) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hm31 : m - 3 + 1 = m - 2 := nat_sub_k_add (a := 2) (b := 1) hm3
  unfold even6R0; dsimp only
  cases Nat.decEq j (m - 3) with
  | isTrue hj3 =>
    have hne0 : j ≠ 0 := by rw [hj3]; exact Nat.ne_of_gt (nat_le_sub_of_add_le (by rw [Nat.add_comm]; exact Nat.le_trans (by decide) hm))
    have hnem1 : j ≠ m - 1 := by rw [hj3]; exact Nat.ne_of_lt (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2))
    have hq : even6V2_c0 m (i, j) = ((i + 1) % m, (j + 1) % m) := by
      unfold even6V2_c0; dsimp only; rw [iteFalse0 (fun h => hne0 h.2), iteFalse0 hnem1]
    rw [hq, iteTrue0 hj3]; dsimp only
    rw [iteTrue0 (by rw [hj3, hm31, modSmall (nat_sub_2_lt hm0)]),
        mod_add_mod_left (i + 1) (m - 3) m hm0, Nat.add_assoc, Nat.add_comm 1 (m - 3), hm31]
  | isFalse hj3 =>
    rw [iteFalse0 hj3]
    cases Nat.decEq j (m - 1) with
    | isTrue hjm =>
      rw [iteTrue0 hjm]
      cases Nat.decEq i 0 with
      | isTrue hi0 =>
        have hq : even6V2_c0 m (i, j) = (0, 1) := by
          unfold even6V2_c0; dsimp only
          rw [iteFalse0 (fun h => nat_sub_1_ne_0 hm2 (hjm.symm.trans h.2)), iteTrue0 hjm, iteTrue0 hi0]
        rw [hq, iteTrue0 hi0]; dsimp only
        rw [iteFalse0 (Nat.ne_of_lt (nat_lt_sub_of_add_lt (Nat.lt_of_lt_of_le (by decide) hm))),
            Nat.zero_add, modSmall (nat_sub_2_lt hm0)]
      | isFalse hi0 =>
        have hq : even6V2_c0 m (i, j) = (i, 0) := by
          unfold even6V2_c0; dsimp only
          rw [iteFalse0 (fun h => nat_sub_1_ne_0 hm2 (hjm.symm.trans h.2)), iteTrue0 hjm, iteFalse0 hi0]
        rw [hq, iteFalse0 hi0]; dsimp only; rw [iteFalse0 (nat_sub_2_ne_0 hm3).symm]
    | isFalse hjm =>
      rw [iteFalse0 hjm]
      have hne_j1 : (j + 1) % m ≠ m - 2 := by
        rw [inc_mod_of_ne hp.2 hjm]; intro heq; apply hj3; rw [← hm31] at heq; exact Nat.succ.inj heq
      cases Nat.decEq i (m - 1) with
      | isTrue him =>
        cases Nat.decEq j 0 with
        | isTrue hj0 =>
          have hq : even6V2_c0 m (i, j) = (0, 0) := by unfold even6V2_c0; dsimp only; rw [iteTrue0 ⟨him, hj0⟩]
          rw [hq]; dsimp only; rw [iteFalse0 (nat_sub_2_ne_0 hm3).symm, iteTrue0 ⟨him, hj0⟩, Nat.zero_add, modSmall (nat_sub_2_lt hm0)]
        | isFalse hj0 =>
          have hq : even6V2_c0 m (i, j) = ((i + 1) % m, (j + 1) % m) := by
            unfold even6V2_c0; dsimp only; rw [iteFalse0 (fun h => hj0 h.2), iteFalse0 hjm]
          rw [hq]; dsimp only; rw [iteFalse0 hne_j1, iteFalse0 (fun h => hj0 h.2),
              mod_add_mod_left (i + 1) (m - 2) m hm0, Nat.add_assoc, Nat.add_comm 1 (m - 2), nat_sub_2_add_1 hm2]
      | isFalse him =>
        have hq : even6V2_c0 m (i, j) = ((i + 1) % m, (j + 1) % m) := by
          unfold even6V2_c0; dsimp only; rw [iteFalse0 (fun h => him h.1), iteFalse0 hjm]
        rw [hq]; dsimp only; rw [iteFalse0 hne_j1, iteFalse0 (fun h => him h.1),
            mod_add_mod_left (i + 1) (m - 2) m hm0, Nat.add_assoc, Nat.add_comm 1 (m - 2), nat_sub_2_add_1 hm2]

private theorem even6_ret_c0 {m : Nat} (hm : 6 ≤ m) {p : Nat × Nat} (hp : InSq m p) :
    iterN (even6Step m .c0) m (liftS0 m p) = liftS0 m (even6R0 m p) := by
  refine even6_ret_from_v2 hm .c0 hp (even6_v2_c0_eq hm hp) fun v2 hv2_in hv2_ls hv2_eq => ?_
  dsimp only
  have hv2_i : v2.i = (even6V2_c0 m p).1 := congrArg Prod.fst hv2_eq
  have hv2_j : v2.j = (even6V2_c0 m p).2 := congrArg Prod.snd hv2_eq
  rw [even6_tail_c0_proj hm v2 hv2_in hv2_ls, hv2_i, hv2_j]
  cases p with | mk i j => exact even6_ret_c0_proj hm hp

private theorem mod_inc_inc_sub5 {m x : Nat} (hm : 6 ≤ m) :
    (((x + 1) % m + 1) % m + (m - 5)) % m = (x + (m - 3)) % m := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have h25 : 2 + (m - 5) = m - 3 := by
    rw [Nat.add_comm]; exact nat_sub_k_add (a := 3) (b := 2) (Nat.le_trans (by decide) hm)
  rw [mod_add_mod_left _ (m - 5) m hm0, Nat.add_assoc _ 1 (m - 5), mod_add_mod_left _ (1 + (m - 5)) m hm0,
      Nat.add_assoc, show 1 + (1 + (m - 5)) = 2 + (m - 5) from by rw [← Nat.add_assoc], h25]

private theorem even6_tail_c1_proj {m : Nat} (hm : 6 ≤ m) (v2 : TorusV) (hv2_in : InTorus m v2)
    (hv2_ls : layerSum m v2 = 2) :
    let vf := iterN (bumpTorus m .c1) (m - 5) (iterN (even6Step m .c1) 3 v2)
    (vf.i, vf.j) = (v2.i, if v2.i = m - 2 ∨ v2.i = 0 then (v2.j + (m - 3)) % m else (v2.j + (m - 2)) % m) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hm5 : 5 ≤ m := Nat.le_trans (by decide) hm
  have hs3 : ∀ u : TorusV, layerSum m u = 3 → even6Step m .c1 u = bumpTorus m .c1 u := fun u hu => by
    rw [even6_step_s3 .c1 hu]; cases Nat.decEq u.j (m - 2) with
    | isTrue h => rw [iteTrue0 h]; rfl
    | isFalse h => rw [iteFalse0 h]; rfl
  dsimp only; rw [iterN_3]
  cases Nat.decEq v2.i (m - 2) with
  | isTrue hi2 =>
    have hs2 : even6Step m .c1 v2 = bumpTorus m .c2 v2 := by rw [even6_step_s2 .c1 hv2_ls, iteTrue0 hi2]; rfl
    have hv3_in := bumpTorus_inTorus hm0 .c2 hv2_in
    have hv3_ls : layerSum m (bumpTorus m .c2 v2) = 3 := by rw [layerSum_bump hm0 .c2, hv2_ls, modSmall (Nat.lt_of_lt_of_le (by decide) hm)]
    have hv4_in := bumpTorus_inTorus hm0 .c1 hv3_in
    have hv4_ls : layerSum m (bumpTorus m .c1 (bumpTorus m .c2 v2)) = 4 := by rw [layerSum_bump hm0 .c1, hv3_ls, modSmall (Nat.lt_of_lt_of_le (by decide) hm)]
    have hs4 : even6Step m .c1 (bumpTorus m .c1 (bumpTorus m .c2 v2)) = bumpTorus m .c1 (bumpTorus m .c1 (bumpTorus m .c2 v2)) := by
      rw [even6_step_s4 .c1 hv4_ls, iteFalse0 (show (bumpTorus m .c1 (bumpTorus m .c2 v2)).i ≠ 0 from by cases v2; dsimp only [bumpTorus] at hi2 ⊢; rw [hi2]; exact nat_sub_2_ne_0 hm3)]; rfl
    rw [hs2, hs3 _ hv3_ls, hs4, iterN_bump_const hm0 .c1 (m - 5) _ (bumpTorus_inTorus hm0 .c1 hv4_in), iteTrue0 (Or.inl hi2)]
    dsimp only [bumpTorus]; rw [mod_inc_inc_sub5 hm]
  | isFalse hi2 =>
    have hs2 : even6Step m .c1 v2 = bumpTorus m .c1 v2 := by rw [even6_step_s2 .c1 hv2_ls, iteFalse0 hi2]; rfl
    have hv3_in := bumpTorus_inTorus hm0 .c1 hv2_in
    have hv3_ls : layerSum m (bumpTorus m .c1 v2) = 3 := by rw [layerSum_bump hm0 .c1, hv2_ls, modSmall (Nat.lt_of_lt_of_le (by decide) hm)]
    have hv4_in := bumpTorus_inTorus hm0 .c1 hv3_in
    have hv4_ls : layerSum m (bumpTorus m .c1 (bumpTorus m .c1 v2)) = 4 := by rw [layerSum_bump hm0 .c1, hv3_ls, modSmall (Nat.lt_of_lt_of_le (by decide) hm)]
    cases Nat.decEq v2.i 0 with
    | isTrue hi0 =>
      have hs4 : even6Step m .c1 (bumpTorus m .c1 (bumpTorus m .c1 v2)) = bumpTorus m .c2 (bumpTorus m .c1 (bumpTorus m .c1 v2)) := by
        rw [even6_step_s4 .c1 hv4_ls, iteTrue0 (show (bumpTorus m .c1 (bumpTorus m .c1 v2)).i = 0 from by cases v2; exact hi0)]; rfl
      rw [hs2, hs3 _ hv3_ls, hs4, iterN_bump_const hm0 .c1 (m - 5) _ (bumpTorus_inTorus hm0 .c2 hv4_in), iteTrue0 (Or.inr hi0)]
      dsimp only [bumpTorus]; rw [mod_inc_inc_sub5 hm]
    | isFalse hi0 =>
      have hs4 : even6Step m .c1 (bumpTorus m .c1 (bumpTorus m .c1 v2)) = bumpTorus m .c1 (bumpTorus m .c1 (bumpTorus m .c1 v2)) := by
        rw [even6_step_s4 .c1 hv4_ls, iteFalse0 (show (bumpTorus m .c1 (bumpTorus m .c1 v2)).i ≠ 0 from by cases v2; exact hi0)]; rfl
      rw [hs2, hs3 _ hv3_ls, hs4, iterN_bump_const hm0 .c1 (m - 5) _ (bumpTorus_inTorus hm0 .c1 hv4_in), iteFalse0 (fun h => h.elim hi2 hi0)]
      dsimp only [bumpTorus]
      rw [mod_inc_inc_sub5 hm, mod_add_mod_left (v2.j + 1) (m - 3) m hm0, Nat.add_assoc,
          Nat.add_comm 1 (m - 3), nat_sub_k_add (a := 2) (b := 1) hm3]

private theorem even6_ret_c1_hi {m i j : Nat} (hm : 6 ≤ m) (hp : InSq m (i, j))
    (hi0 : i ≠ 0) (hi2 : i ≠ m - 2) :
    let q := even6V2_c1 m (i, j)
    (q.1, if q.1 = m - 2 ∨ q.1 = 0 then (q.2 + (m - 3)) % m else (q.2 + (m - 2)) % m) = even6R1 m (i, j) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have h1m3 : 1 + (m - 3) = m - 2 := by rw [Nat.add_comm]; exact nat_sub_k_add (a := 2) (b := 1) hm3
  have h1m2 : 1 + (m - 2) = m - 1 := by rw [Nat.add_comm]; exact nat_sub_2_add_1 hm2
  unfold even6V2_c1 even6R1; dsimp only; rw [iteFalse0 hi0, iteFalse0 hi2, iteFalse0 hi0, iteFalse0 hi2]
  cases Nat.decEq i (m - 1) with
  | isTrue him =>
    rw [iteTrue0 him, iteTrue0 him]
    cases Nat.decEq j 0 with
    | isTrue hj0 =>
      rw [iteTrue0 hj0, iteTrue0 hj0]; dsimp only
      rw [him, inc_mod_top hm0, iteTrue0 (Or.inr rfl), Nat.zero_add,
          modSmall (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt hm0))]
    | isFalse hj0 =>
      rw [iteFalse0 hj0, iteFalse0 hj0]
      cases Nat.decEq j (m - 1) with
      | isTrue hjm =>
        rw [iteTrue0 hjm, iteTrue0 hjm]; dsimp only
        rw [iteFalse0 (fun h => h.elim hi2 hi0), him, hjm, inc_mod_top hm0, Nat.zero_add, modSmall (nat_sub_2_lt hm0)]
      | isFalse hjm =>
        rw [iteFalse0 hjm, iteFalse0 hjm]; dsimp only; rw [iteFalse0 (fun h => h.elim hi2 hi0), him]
  | isFalse him =>
    rw [iteFalse0 him, iteFalse0 him]
    cases Nat.decEq (i + j) (m - 2) with
    | isTrue hd =>
      rw [iteTrue0 hd, iteTrue0 hd]; dsimp only; rw [inc_mod_of_ne hp.1 him]
      cases Nat.decEq i (m - 3) with
      | isTrue hi3 =>
        have h1 : m - 3 + 1 = m - 2 := by rw [Nat.add_comm]; exact h1m3
        have hj1 : j = 1 := by rw [hi3] at hd; exact nat_add_left_cancel (hd.trans h1.symm)
        rw [iteTrue0 hi3, hi3, h1, iteTrue0 (Or.inl rfl), hj1, h1m3, modSmall (nat_sub_2_lt hm0)]
      | isFalse hi3 =>
        have hi1_ne2 : i + 1 ≠ m - 2 := fun h => hi3 (Nat.succ.inj (h.trans (nat_sub_k_add (a := 2) (b := 1) hm3).symm))
        rw [iteFalse0 hi3, iteFalse0 (fun h => h.elim hi1_ne2 Nat.noConfusion)]
    | isFalse hd =>
      rw [iteFalse0 hd, iteFalse0 hd]; dsimp only
      rw [iteFalse0 (fun h => h.elim hi2 hi0), mod_add_mod_left (j + 1) (m - 2) m hm0, Nat.add_assoc, h1m2]

private theorem even6_ret_c1 {m : Nat} (hm : 6 ≤ m) {p : Nat × Nat} (hp : InSq m p) :
    iterN (even6Step m .c1) m (liftS0 m p) = liftS0 m (even6R1 m p) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hm4 : 4 ≤ m := Nat.le_trans (by decide) hm
  refine even6_ret_from_v2 hm .c1 hp (even6_v2_c1_eq hm hp) fun v2 hv2_in hv2_ls hv2_eq => ?_
  dsimp only
  have hv2_i : v2.i = (even6V2_c1 m p).1 := congrArg Prod.fst hv2_eq
  have hv2_j : v2.j = (even6V2_c1 m p).2 := congrArg Prod.snd hv2_eq
  rw [even6_tail_c1_proj hm v2 hv2_in hv2_ls, hv2_i, hv2_j]
  have h1m3 : 1 + (m - 3) = m - 2 := by rw [Nat.add_comm]; exact nat_sub_k_add (a := 2) (b := 1) hm3
  cases p with | mk i j =>
  cases Nat.decEq i 0 with
  | isTrue hi0 =>
    unfold even6V2_c1 even6R1; dsimp only; rw [iteTrue0 hi0, iteTrue0 hi0]
    cases Nat.decEq j (m - 2) with
    | isTrue hj2 =>
      rw [iteTrue0 hj2, iteTrue0 hj2]; dsimp only
      rw [modSmall (Nat.lt_of_lt_of_le (by decide) hm)]
      have h1ne : ¬ (1 = m - 2 ∨ 1 = 0) := by
        rintro (h | h); exact Nat.ne_of_lt (nat_lt_sub_of_add_lt (Nat.lt_of_lt_of_le (by decide) hm)) h; exact Nat.noConfusion h
      rw [iteFalse0 h1ne, hj2, mod_sub_add_sub hm0 hm2 hm2 hm4 (by decide)]
    | isFalse hj2 =>
      rw [iteFalse0 hj2, iteFalse0 hj2]
      cases Nat.decEq j (m - 1) with
      | isTrue hjm =>
        rw [iteTrue0 hjm, iteTrue0 hjm]; dsimp only
        rw [iteTrue0 (Or.inr rfl), hjm, mod_sub_add_sub hm0 hm0 hm3 hm4 (by decide)]
      | isFalse hjm =>
        rw [iteFalse0 hjm, iteFalse0 hjm]; dsimp only
        rw [iteTrue0 (Or.inr rfl), mod_add_mod_left (j + 1) (m - 3) m hm0, Nat.add_assoc, h1m3]
  | isFalse hi0 =>
    cases Nat.decEq i (m - 2) with
    | isFalse hi2 => exact even6_ret_c1_hi hm hp hi0 hi2
    | isTrue hi2 =>
      unfold even6V2_c1 even6R1; dsimp only; rw [iteFalse0 hi0, iteFalse0 hi0, iteTrue0 hi2, iteTrue0 hi2]
      cases Nat.decEq j 0 with
      | isTrue hj0 =>
        rw [iteTrue0 hj0, iteTrue0 hj0]; dsimp only
        rw [iteTrue0 (Or.inl hi2), hi2, Nat.zero_add, modSmall (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt hm0))]
      | isFalse hj0 =>
        rw [iteFalse0 hj0, iteFalse0 hj0]
        cases Nat.decEq j (m - 1) with
        | isTrue hjm =>
          rw [iteTrue0 hjm, iteTrue0 hjm]; dsimp only
          have hi1 : (i + 1) % m = m - 1 := by rw [hi2, nat_sub_2_add_1 hm2, modSmall (nat_sub_1_lt hm0)]
          rw [hi1, iteFalse0 (fun h => h.elim (nat_sub_1_ne_sub_2 hm2) (nat_sub_1_ne_0 hm2)), hjm, mod_sub_add_sub hm0 hm0 hm2 hm3 (by decide)]
        | isFalse hjm =>
          rw [iteFalse0 hjm, iteFalse0 hjm]; dsimp only
          rw [iteTrue0 (Or.inl hi2), hi2, mod_add_mod_left (j + 1) (m - 3) m hm0, Nat.add_assoc, h1m3]

private theorem even6_tail_c2_proj {m : Nat} (hm : 6 ≤ m) (v2 : TorusV) (hv2_in : InTorus m v2)
    (hv2_ls : layerSum m v2 = 2) :
    let vf := iterN (bumpTorus m .c2) (m - 5) (iterN (even6Step m .c2) 3 v2)
    (vf.i, vf.j) = even6Tail_c2 m (v2.i, v2.j) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hbm : ∀ v, InTorus m v → ∃ a : Coord3, even6Step m .c2 v = bumpTorus m a v :=
    fun v _ => permStep_is_bump m (even6Perm m v) .c2 v
  have ⟨hv3_in, hv3_ls⟩ := iterN_inTorus hm0 hbm 1 hv2_in
  rw [hv2_ls, modSmall (Nat.lt_of_lt_of_le (by decide) hm)] at hv3_ls
  have ⟨hv4_in, hv4_ls⟩ := iterN_inTorus hm0 hbm 2 hv2_in
  rw [hv2_ls, modSmall (Nat.lt_of_lt_of_le (by decide) hm)] at hv4_ls
  have ⟨hv5_in, _⟩ := iterN_inTorus hm0 hbm 3 hv2_in
  dsimp only
  rw [iterN_bump_const hm0 .c2 (m - 5) _ hv5_in]
  dsimp only
  rw [iterN_succ_right (even6Step m .c2) 2 v2, even6_step_s4 .c2 hv4_ls]
  have hs4_ij : ∀ u : TorusV,
      ((permStep m (if u.i = 0 then 1 else 0) .c2 u).i, (permStep m (if u.i = 0 then 1 else 0) .c2 u).j) =
      (u.i, if u.i = 0 then (u.j + 1) % m else u.j) := fun u => by
    cases Nat.decEq u.i 0 with
    | isTrue h => rw [iteTrue0 h, iteTrue0 h]; rfl
    | isFalse h => rw [iteFalse0 h, iteFalse0 h]; rfl
  rw [hs4_ij]
  rw [iterN_succ_right (even6Step m .c2) 1 v2, even6_step_s3 .c2 hv3_ls]
  have hs3_i : ∀ u : TorusV, (permStep m (if u.j = m - 2 then 5 else 0) .c2 u).i =
      if u.j = m - 2 then (u.i + 1) % m else u.i := fun u => by
    cases Nat.decEq u.j (m - 2) with
    | isTrue h => rw [iteTrue0 h, iteTrue0 h]; rfl
    | isFalse h => rw [iteFalse0 h, iteFalse0 h]; rfl
  have hs3_j : ∀ u : TorusV, (permStep m (if u.j = m - 2 then 5 else 0) .c2 u).j = u.j := fun u => by
    cases Nat.decEq u.j (m - 2) with
    | isTrue h => rw [iteTrue0 h]; rfl
    | isFalse h => rw [iteFalse0 h]; rfl
  rw [hs3_i, hs3_j, iterN_1, even6_step_s2 .c2 hv2_ls]
  have hs2_i : (permStep m (if v2.i = m - 2 then 1 else 0) .c2 v2).i = v2.i := by
    cases Nat.decEq v2.i (m - 2) with
    | isTrue h => rw [iteTrue0 h]; rfl
    | isFalse h => rw [iteFalse0 h]; rfl
  have hs2_j : (permStep m (if v2.i = m - 2 then 1 else 0) .c2 v2).j =
      if v2.i = m - 2 then (v2.j + 1) % m else v2.j := by
    cases Nat.decEq v2.i (m - 2) with
    | isTrue h => rw [iteTrue0 h, iteTrue0 h]; rfl
    | isFalse h => rw [iteFalse0 h, iteFalse0 h]; rfl
  rw [hs2_i, hs2_j]; rfl

private theorem even6_ret_c2 {m : Nat} (hm : 6 ≤ m) {p : Nat × Nat} (hp : InSq m p) :
    iterN (even6Step m .c2) m (liftS0 m p) = liftS0 m (even6R2 m p) :=
  even6_ret_from_v2 hm .c2 hp (even6_v2_c2_eq hm hp) fun v2 hv2_in hv2_ls hv2_eq => by
    dsimp only; rw [even6_tail_c2_proj hm v2 hv2_in hv2_ls, hv2_eq]; rfl

private theorem even6R0_in {m : Nat} (hm : 6 ≤ m) (p : Nat × Nat) : InSq m (even6R0 m p) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have h1lt : 1 < m := Nat.lt_of_lt_of_le (by decide) hm
  unfold even6R0; dsimp only
  exact ite_sat (fun _ => ⟨mod_lt_of_pos _ m hm0, nat_sub_2_lt hm0⟩) fun _ =>
    ite_sat (fun _ => ite_sat (fun _ => ⟨nat_sub_2_lt hm0, h1lt⟩) (fun _ => ⟨mod_lt_of_pos _ m hm0, hm0⟩)) fun _ =>
      ite_sat (fun _ => ⟨nat_sub_2_lt hm0, hm0⟩) (fun _ => ⟨mod_lt_of_pos _ m hm0, mod_lt_of_pos _ m hm0⟩)

private theorem even6R1_in {m : Nat} (hm : 6 ≤ m) {p : Nat × Nat} (hp : InSq m p) : InSq m (even6R1 m p) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have h1lt : 1 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm4lt : m - 4 < m := nat_sub_lt_self (by decide) (Nat.le_trans (by decide) hm)
  have hm3lt : m - 3 < m := nat_sub_lt_self (by decide) (Nat.le_trans (by decide) hm)
  unfold even6R1; dsimp only
  exact ite_sat (fun _ => ite_sat (fun _ => ⟨h1lt, hm4lt⟩) (fun _ => ite_sat (fun _ => ⟨hm0, hm4lt⟩) (fun _ => ⟨hm0, mod_lt_of_pos _ m hm0⟩))) fun _ =>
    ite_sat (fun _ => ite_sat (fun _ => ⟨nat_sub_2_lt hm0, hm3lt⟩) (fun _ => ite_sat (fun _ => ⟨nat_sub_1_lt hm0, hm3lt⟩) (fun _ => ⟨nat_sub_2_lt hm0, mod_lt_of_pos _ m hm0⟩))) fun _ =>
      ite_sat (fun _ => ite_sat (fun _ => ⟨hm0, hm3lt⟩) (fun _ => ite_sat (fun _ => ⟨nat_sub_1_lt hm0, nat_sub_2_lt hm0⟩) (fun _ => ⟨nat_sub_1_lt hm0, mod_lt_of_pos _ m hm0⟩))) fun hne =>
        ite_sat (fun _ => ite_sat (fun _ => ⟨nat_sub_2_lt hm0, nat_sub_2_lt hm0⟩)
          (fun _ => ⟨Nat.lt_of_le_of_ne hp.1 (fun h => hne (nat_sub_eq_of_eq_add h.symm).symm), mod_lt_of_pos _ m hm0⟩))
          (fun _ => ⟨hp.1, mod_lt_of_pos _ m hm0⟩)

private theorem even6Tail_c2_in {m : Nat} (hm : 0 < m) {q : Nat × Nat} (hq : InSq m q) :
    InSq m (even6Tail_c2 m q) := by
  cases q with | mk x y =>
  unfold even6Tail_c2; dsimp only
  have h1 : ∀ a b : Nat, a < m → b < m →
      let i4 := if b = m - 2 then (a + 1) % m else a
      i4 < m ∧ (if i4 = 0 then (b + 1) % m else b) < m := by
    intro a b ha hb
    have hi4 : (if b = m - 2 then (a + 1) % m else a) < m := by
      cases Nat.decEq b (m - 2) with
      | isTrue h => rw [iteTrue0 h]; exact mod_lt_of_pos _ m hm
      | isFalse h => rw [iteFalse0 h]; exact ha
    refine ⟨hi4, ?_⟩
    cases Nat.decEq (if b = m - 2 then (a + 1) % m else a) 0 with
    | isTrue h => rw [iteTrue0 h]; exact mod_lt_of_pos _ m hm
    | isFalse h => rw [iteFalse0 h]; exact hb
  cases Nat.decEq x (m - 2) with
  | isTrue h => rw [iteTrue0 h]; exact h1 x ((y + 1) % m) hq.1 (mod_lt_of_pos _ m hm)
  | isFalse h => rw [iteFalse0 h]; exact h1 x y hq.1 hq.2

private theorem even6R2_in {m : Nat} (hm : 6 ≤ m) {p : Nat × Nat} (hp : InSq m p) : InSq m (even6R2 m p) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  apply even6Tail_c2_in hm0
  unfold even6V2_c2; dsimp only
  split
  · exact ⟨hp.1, mod_lt_of_pos _ m hm0⟩
  · split
    · exact ⟨mod_lt_of_pos _ m hm0, mod_lt_of_pos _ m hm0⟩
    · split
      · exact ⟨mod_lt_of_pos _ m hm0, hp.2⟩
      · exact ⟨mod_lt_of_pos _ m hm0, hp.2⟩


/-! ### Even Return-Map Cycle Segments: Color 0 & Color 1 (`m = 2k ≥ 6`) -/

private theorem nat_mul_add_one (a b : Nat) : a * b + a = a * (b + 1) := by
  rw [Nat.mul_add, Nat.mul_one]

private theorem nat_add_one_mul (a b : Nat) : a * b + b = (a + 1) * b := by
  rw [nat_add_mul, Nat.one_mul]

private theorem nat_two_mul_ge {a k : Nat} (h : a ≤ k) : 2 * a ≤ 2 * k := by
  rw [Nat.mul_comm 2 a, Nat.mul_comm 2 k]; exact nat_mul_le_mul_right h 2

private theorem nat_le_sub_of_lt_sub {x a m : Nat} (h : x < m - a) (ha : a + 1 ≤ m) :
    x ≤ m - (a + 1) := by
  have h1 : x + 1 + a ≤ m := by
    have := nat_add_le_add_right h a
    rw [nat_sub_add_cancel (Nat.le_trans (Nat.le_add_right a 1) ha)] at this; exact this
  rw [Nat.add_assoc, Nat.add_comm 1 a] at h1
  exact nat_le_sub_of_add_le h1

private theorem nat_le_sub_1 {q k : Nat} (hq : q < k) : q ≤ k - 1 :=
  nat_le_sub_of_add_le (b := 1) hq

private theorem nat_sub_sub_cancel {a b : Nat} (h : b ≤ a) : a - (a - b) = b :=
  nat_sub_eq_of_eq_add (by rw [Nat.add_comm]; exact (nat_sub_add_cancel h).symm)

private theorem nat_m1_sq_add_m {m : Nat} (hm : 0 < m) : (m - 1) * (m - 1) + m = (m - 1) * m + 1 := by
  have hm_eq : m = (m - 1) + 1 := (nat_sub_add_cancel hm).symm
  have h3 : (m - 1) * (m - 1) + (m - 1) = (m - 1) * m := by rw [nat_mul_add_one (m - 1) (m - 1), nat_sub_add_cancel hm]
  calc (m - 1) * (m - 1) + m = (m - 1) * (m - 1) + ((m - 1) + 1) := congrArg ((m - 1) * (m - 1) + ·) hm_eq
    _ = (m - 1) * (m - 1) + (m - 1) + 1 := (Nat.add_assoc _ _ _).symm
    _ = (m - 1) * m + 1 := congrArg (· + 1) h3

private theorem nat_two_k_sub2 {k : Nat} (hk : 1 ≤ k) : 2 * k - 2 = 2 * (k - 1) :=
  nat_sub_eq_of_eq_add (show 2 * k = 2 * (k - 1) + 2 from by rw [nat_mul_add_one 2 (k - 1), nat_sub_add_cancel hk])

private theorem nat_two_k_sub1 {k : Nat} (hk : 1 ≤ k) : 2 * k - 1 = 2 * (k - 1) + 1 :=
  nat_sub_eq_of_eq_add (show 2 * k = 2 * (k - 1) + 1 + 1 from by rw [Nat.add_assoc, nat_mul_add_one 2 (k - 1), nat_sub_add_cancel hk])

private theorem nat_even_half_or {x m k : Nat} (hk : m = 2 * k) (hx : x < m) :
    (∃ r, r < k ∧ x = 2 * r) ∨ (∃ r, r < k ∧ x = 2 * r + 1) := by
  have hgo : ∀ n : Nat, (∃ r, n = 2 * r) ∨ (∃ r, n = 2 * r + 1) := by
    intro n; induction n with
    | zero => exact Or.inl ⟨0, rfl⟩
    | succ n ih =>
      rcases ih with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact Or.inr ⟨r, rfl⟩
      · exact Or.inl ⟨r + 1, by rw [Nat.mul_succ]⟩
  have hlt2 : ∀ {a b : Nat}, 2 * a < 2 * b → a < b := fun {a b} h => by
    cases Nat.lt_or_ge a b with
    | inl hlt => exact hlt
    | inr hge => exact False.elim (Nat.not_le_of_gt h (nat_two_mul_ge hge))
  rcases hgo x with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [hk] at hx; exact Or.inl ⟨r, hlt2 hx, rfl⟩
  · rw [hk] at hx
    exact Or.inr ⟨r, hlt2 (Nat.lt_trans (Nat.lt_succ_self _) hx), rfl⟩

private theorem nat_two_k_sub4 {k : Nat} (hk : 2 ≤ k) : 2 * k - 4 = 2 * (k - 2) :=
  nat_sub_eq_of_eq_add (show 2 * k = 2 * (k - 2) + 4 from by
    rw [show (4 : Nat) = 2 * 2 from rfl, ← Nat.mul_add, nat_sub_add_cancel hk])

private theorem nat_two_k_sub3 {k : Nat} (hk : 2 ≤ k) : 2 * k - 3 = 2 * (k - 2) + 1 :=
  nat_sub_eq_of_eq_add (show 2 * k = 2 * (k - 2) + 1 + 3 from by
    rw [Nat.add_assoc, show (1 : Nat) + 3 = 2 * 2 from rfl, ← Nat.mul_add, nat_sub_add_cancel hk])

private theorem nat_sub2_2r {k r : Nat} (hk : 1 ≤ k) (hr : r ≤ k - 1) :
    2 * k - 2 - 2 * r = 2 * (k - 1 - r) := by
  rw [nat_two_k_sub2 hk]
  exact nat_sub_eq_of_eq_add (show 2 * (k - 1) = 2 * (k - 1 - r) + 2 * r from by rw [← Nat.mul_add, nat_sub_add_cancel hr])

private theorem nat_sub3_2r {k r : Nat} (hk : 2 ≤ k) (hr : r ≤ k - 2) :
    2 * k - 3 - 2 * r = 2 * (k - 2 - r) + 1 := by
  rw [nat_two_k_sub3 hk]
  exact nat_sub_eq_of_eq_add (show 2 * (k - 2) + 1 = 2 * (k - 2 - r) + 1 + 2 * r from by
    rw [Nat.add_assoc, Nat.add_comm 1 (2 * r), ← Nat.add_assoc, ← Nat.mul_add, nat_sub_add_cancel hr])

private theorem nat_sub4_2r {k r : Nat} (hk : 2 ≤ k) (hr : r ≤ k - 2) :
    2 * k - 4 - 2 * r = 2 * (k - 2 - r) := by
  rw [nat_two_k_sub4 hk]
  exact nat_sub_eq_of_eq_add (show 2 * (k - 2) = 2 * (k - 2 - r) + 2 * r from by rw [← Nat.mul_add, nat_sub_add_cancel hr])

private theorem even6R0_diag_run {m : Nat} (hm : 6 ≤ m) (x0 y0 : Nat) (hx0 : x0 < m)
    (hy0_ok : y0 = 0 → x0 ≠ m - 1) :
    ∀ n : Nat, y0 + n ≤ m - 3 →
      Seg (even6R0 m) (x0, y0) ((x0 + n * (m - 1)) % m, y0 + n) n
        (fun p => y0 ≤ p.2 ∧ p.2 < y0 + n ∧ p.1 = (x0 + (p.2 - y0) * (m - 1)) % m) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  intro n; induction n with
  | zero =>
    intro _
    exact ⟨by rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero, modSmall hx0]; rfl,
           fun _ ⟨h1, h2, _⟩ => False.elim (Nat.not_lt_zero _ (nat_sub_lt_of_lt h1 (by rw [Nat.add_zero] at h2; rw [Nat.add_zero]; exact h2)))⟩
  | succ n ih =>
    intro hn
    have hlt3 : y0 + n < m - 3 := hn
    have hprev := ih (Nat.le_of_lt hlt3)
    have hne3 : y0 + n ≠ m - 3 := Nat.ne_of_lt hlt3
    have hnem1 : y0 + n ≠ m - 1 := Nat.ne_of_lt (Nat.lt_trans hlt3 (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2)))
    have hne_corner : ¬ ((x0 + n * (m - 1)) % m = m - 1 ∧ y0 + n = 0) := by
      rintro ⟨hx, hy⟩
      have hy0' : y0 = 0 := Nat.le_antisymm (by rw [← hy]; exact Nat.le_add_right y0 n) (Nat.zero_le _)
      have hn0 : n = 0 := Nat.le_antisymm (by rw [← hy]; exact Nat.le_add_left n y0) (Nat.zero_le _)
      rw [hn0, Nat.zero_mul, Nat.add_zero, modSmall hx0] at hx
      exact hy0_ok hy0' hx
    have hstep : even6R0 m ((x0 + n * (m - 1)) % m, y0 + n) = ((x0 + (n + 1) * (m - 1)) % m, y0 + (n + 1)) := by
      unfold even6R0; dsimp only
      rw [iteFalse0 hne3, iteFalse0 hnem1, iteFalse0 hne_corner,
          mod_add_mod_left _ (m - 1) m hm0, Nat.add_assoc, nat_add_one_mul n (m - 1),
          inc_mod_of_ne (Nat.lt_trans hlt3 (nat_sub_lt_self (by decide) hm3)) hnem1, Nat.add_assoc]
    refine Seg.weaken (Seg.trans hprev (Seg.of_eq hstep)) fun p ⟨hp1, hp2, hp3⟩ => ?_
    cases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ (by rw [← Nat.add_assoc] at hp2; exact hp2)) with
    | inl he =>
      exact Or.inr (by
        cases p with | mk px py =>
        dsimp only at he hp3
        have hsub : py - y0 = n := by rw [he, Nat.add_comm y0 n, nat_add_sub_cancel]
        rw [hp3, hsub, he])
    | inr hlt => exact Or.inl ⟨hp1, hlt, hp3⟩

private theorem mod_mul_m1_add {x t m : Nat} (hm : 0 < m) (hx : x < m) :
    ((x + t * (m - 1)) % m + t) % m = x := by
  rw [mod_add_mod_left _ t m hm, Nat.add_assoc]
  have htm : t * (m - 1) + t = t * m := by rw [nat_mul_add_one t (m - 1), nat_sub_add_cancel hm]
  rw [htm, Nat.add_comm x (t * m), mod_mul_add t x m hm, modSmall hx]

private theorem mod_eq_of_sum_mod {x y d m : Nat} (hm : 0 < m) (hx : x < m)
    (hsum : (x + y) % m = d) : x = (d + y * (m - 1)) % m := by
  have h1 : (x + y * m) % m = x := by rw [Nat.add_comm, mod_mul_add y x m hm, modSmall hx]
  have hym : y * m = y + y * (m - 1) := by
    rw [Nat.add_comm, nat_mul_add_one y (m - 1), nat_sub_add_cancel hm]
  rw [← h1, hym, ← Nat.add_assoc, ← mod_add_mod_left (x + y) (y * (m - 1)) m hm, hsum]

private theorem even6R0_hop_tail {m i : Nat} (hm : 6 ≤ m) (hi0 : 0 < i) (him : i < m - 1) :
    Seg (even6R0 m) ((i + (m - 3) * (m - 1)) % m, m - 3) ((i + (m - 2)) % m, 0) 3
      (fun p => p = ((i + (m - 3) * (m - 1)) % m, m - 3) ∨ p = ((i + 1) % m, m - 2) ∨ p = (i, m - 1)) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hi_lt : i < m := Nat.lt_trans him (nat_sub_1_lt hm0)
  have hstep1 : even6R0 m ((i + (m - 3) * (m - 1)) % m, m - 3) = ((i + 1) % m, m - 2) := by
    unfold even6R0; dsimp only; rw [iteTrue0 rfl, mod_add_mod_left _ (m - 2) m hm0, Nat.add_assoc]
    have hc : (m - 3) * (m - 1) + (m - 2) = (m - 3) * m + 1 := by
      have h1 : m - 2 = (m - 3) + 1 := (nat_sub_k_add (a := 2) (b := 1) hm3).symm
      rw [h1, ← Nat.add_assoc, nat_mul_add_one (m - 3) (m - 1), nat_sub_add_cancel hm0]
    rw [hc, ← Nat.add_assoc, Nat.add_comm i ((m - 3) * m), Nat.add_assoc, mod_mul_add (m - 3) (i + 1) m hm0]
  have hstep2 : even6R0 m ((i + 1) % m, m - 2) = (i, m - 1) := by
    unfold even6R0; dsimp only
    rw [iteFalse0 (Nat.ne_of_gt (nat_sub_3_lt_sub_2 hm3)), iteFalse0 (Nat.ne_of_lt (nat_sub_2_lt_sub_1 hm2)),
        iteFalse0 (fun h => nat_sub_2_ne_0 hm3 h.2), mod_add_mod_left (i + 1) (m - 1) m hm0,
        Nat.add_assoc, Nat.add_comm 1 (m - 1), nat_sub_add_cancel hm0, mod_add_right i m hm0, modSmall hi_lt,
        nat_sub_2_add_1 hm2, modSmall (nat_sub_1_lt hm0)]
  have hstep3 : even6R0 m (i, m - 1) = ((i + (m - 2)) % m, 0) := by
    unfold even6R0; dsimp only
    rw [iteFalse0 (Nat.ne_of_gt (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2))),
        iteTrue0 rfl, iteFalse0 (Nat.ne_of_gt hi0)]
  refine Seg.weaken (Seg.trans (Seg.of_eq hstep1) (Seg.trans (Seg.of_eq hstep2) (Seg.of_eq hstep3))) fun _ h => h

private theorem even6R0_hop {m : Nat} (hm : 6 ≤ m) {i : Nat} (hi0 : 0 < i) (him : i < m - 1) :
    Seg (even6R0 m) (i, 0) ((i + (m - 2)) % m, 0) m
      (fun p => InSq m p ∧ ((p.2 ≤ m - 3 ∧ (p.1 + p.2) % m = i) ∨
        ((p.2 = m - 2 ∨ p.2 = m - 1) ∧ (p.1 + p.2) % m = (i + (m - 1)) % m))) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hi_lt : i < m := Nat.lt_trans him (nat_sub_1_lt hm0)
  have hrun := even6R0_diag_run hm i 0 hi_lt (fun _ => Nat.ne_of_lt him) (m - 3) (by rw [Nat.zero_add]; exact Nat.le_refl _)
  rw [Nat.zero_add] at hrun
  refine Seg.weaken (Seg.castLen (nat_sub_add_cancel hm3) (Seg.trans hrun (even6R0_hop_tail hm hi0 him))) fun p ⟨hp_in, hcase⟩ => ?_
  cases p with | mk px py =>
  dsimp only [InSq] at hp_in; dsimp only at hcase
  rcases hcase with ⟨hy3, hsum⟩ | ⟨hy21, hsum⟩
  · cases Nat.eq_or_lt_of_le hy3 with
    | inl he =>
      have hpx := mod_eq_of_sum_mod hm0 hp_in.1 hsum
      rw [he] at hpx; exact Or.inr (Or.inl (by rw [hpx, he]))
    | inr hlt => exact Or.inl ⟨Nat.zero_le _, hlt, by rw [Nat.sub_zero]; exact mod_eq_of_sum_mod hm0 hp_in.1 hsum⟩
  · rcases hy21 with hy2 | hy1
    · refine Or.inr (Or.inr (Or.inl ?_))
      have hpx : px = (i + 1) % m := by
        rw [mod_eq_of_sum_mod hm0 hp_in.1 hsum, hy2, mod_add_mod_left _ ((m - 2) * (m - 1)) m hm0, Nat.add_assoc]
        have hc2 : ((m - 1) + (m - 2) * (m - 1)) % m = 1 := by
          have h2 : (m - 1) + (m - 2) * (m - 1) + m = (m - 1) * m + 1 := by
            have h3 : (m - 1) + (m - 2) * (m - 1) = (m - 1) * (m - 1) := by
              rw [Nat.add_comm, nat_add_one_mul (m - 2) (m - 1), nat_sub_2_add_1 hm2]
            rw [h3]; exact nat_m1_sq_add_m hm0
          rw [← mod_add_right _ m hm0, h2, mod_mul_add (m - 1) 1 m hm0, modSmall (Nat.lt_of_lt_of_le (by decide) hm)]
        rw [← mod_add_mod_right i _ m hm0, hc2]
      rw [hpx, hy2]
    · refine Or.inr (Or.inr (Or.inr ?_))
      have hpx : px = i := by
        rw [mod_eq_of_sum_mod hm0 hp_in.1 hsum, hy1, mod_add_mod_left _ ((m - 1) * (m - 1)) m hm0, Nat.add_assoc]
        have hc : (m - 1) + (m - 1) * (m - 1) = m * (m - 1) := by
          rw [Nat.add_comm, nat_add_one_mul (m - 1) (m - 1), nat_sub_add_cancel hm0]
        rw [hc, Nat.add_comm i (m * (m - 1)), Nat.mul_comm m (m - 1), mod_mul_add (m - 1) i m hm0, modSmall hi_lt]
      rw [hpx, hy1]

private theorem even6R0_hop_special_A {m : Nat} (hm : 6 ≤ m) :
    Seg (even6R0 m) (0, 0) (m - 2, 1) m
      (fun p => InSq m p ∧
        ((p.2 ≤ m - 3 ∧ (p.1 + p.2) % m = 0) ∨
         ((p.2 = m - 2 ∨ p.2 = m - 1) ∧ (p.1 + p.2) % m = m - 1))) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have h1lt : 1 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hrunA := even6R0_diag_run hm 0 0 hm0 (fun _ => (nat_sub_1_ne_0 hm2).symm) (m - 3) (by rw [Nat.zero_add]; exact Nat.le_refl _)
  rw [Nat.zero_add, Nat.zero_add] at hrunA
  have hA1 : even6R0 m (((m - 3) * (m - 1)) % m, m - 3) = (1, m - 2) := by
    unfold even6R0; dsimp only; rw [iteTrue0 rfl, mod_add_mod_left _ (m - 2) m hm0]
    have hc : (m - 3) * (m - 1) + (m - 2) = (m - 3) * m + 1 := by
      have h1 : m - 2 = (m - 3) + 1 := (nat_sub_k_add (a := 2) (b := 1) hm3).symm
      rw [h1, ← Nat.add_assoc, nat_mul_add_one (m - 3) (m - 1), nat_sub_add_cancel hm0]
    rw [hc, mod_mul_add (m - 3) 1 m hm0, modSmall h1lt]
  have hA2 : even6R0 m (1, m - 2) = (0, m - 1) := by
    unfold even6R0; dsimp only
    rw [iteFalse0 (Nat.ne_of_gt (nat_sub_3_lt_sub_2 hm3)), iteFalse0 (Nat.ne_of_lt (nat_sub_2_lt_sub_1 hm2)),
        iteFalse0 (fun h => nat_sub_2_ne_0 hm3 h.2), Nat.add_comm 1 (m - 1), nat_sub_add_cancel hm0,
        mod_self_zero m hm0, nat_sub_2_add_1 hm2, modSmall (nat_sub_1_lt hm0)]
  have hA3 : even6R0 m (0, m - 1) = (m - 2, 1) := by
    unfold even6R0; dsimp only
    rw [iteFalse0 (Nat.ne_of_gt (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2))), iteTrue0 rfl, iteTrue0 rfl]
  have htr := Seg.trans (Seg.trans (Seg.trans hrunA (Seg.of_eq hA1)) (Seg.of_eq hA2)) (Seg.of_eq hA3)
  have hlen : m - 3 + 1 + 1 + 1 = m := by rw [Nat.add_assoc, Nat.add_assoc, nat_sub_add_cancel hm3]
  refine Seg.weaken (Seg.castLen hlen htr) fun p ⟨hp_in, hcase⟩ => ?_
  cases p with | mk px py =>
  dsimp only [InSq] at hp_in; dsimp only at hcase
  rcases hcase with ⟨hy3, hsum0⟩ | ⟨hy21, h1⟩
  · cases Nat.eq_or_lt_of_le hy3 with
    | inl he =>
      have hpx := mod_eq_of_sum_mod hm0 hp_in.1 hsum0
      rw [he, Nat.zero_add] at hpx; exact Or.inl (Or.inl (Or.inr (by rw [hpx, he])))
    | inr hlt => exact Or.inl (Or.inl (Or.inl ⟨Nat.zero_le _, hlt, by rw [Nat.sub_zero]; exact mod_eq_of_sum_mod hm0 hp_in.1 hsum0⟩))
  · rcases hy21 with hy2 | hy1
    · refine Or.inl (Or.inr ?_)
      have hpx : px = 1 := by
        rw [mod_eq_of_sum_mod hm0 hp_in.1 h1, hy2]
        have h3 : m - 1 + (m - 2) * (m - 1) + m = (m - 1) * m + 1 := by
          have h4 : m - 1 + (m - 2) * (m - 1) = (m - 1) * (m - 1) := by
            rw [Nat.add_comm, nat_add_one_mul (m - 2) (m - 1), nat_sub_2_add_1 hm2]
          rw [h4]; exact nat_m1_sq_add_m hm0
        rw [← mod_add_right _ m hm0, h3, mod_mul_add (m - 1) 1 m hm0, modSmall h1lt]
      rw [hpx, hy2]
    · refine Or.inr ?_
      have hpx : px = 0 := by
        rw [hy1] at h1
        cases Nat.lt_or_ge (px + (m - 1)) m with
        | inl hlt => rw [modSmall hlt] at h1; exact nat_add_right_cancel (by rw [Nat.zero_add]; exact h1)
        | inr hge =>
          have hsub : px + (m - 1) - m < m :=
            nat_sub_lt_of_lt hge (Nat.lt_trans (nat_add_lt_add_right hp_in.1 _) (nat_add_lt_add_left (nat_sub_1_lt hm0) m))
          rw [modStep hm0 hge, modSmall hsub] at h1
          have heq : px + (m - 1) = m + (m - 1) := by have := nat_sub_add_cancel hge; rw [h1, Nat.add_comm] at this; exact this.symm
          have hpxm : px = m := nat_add_right_cancel heq
          rw [hpxm] at hp_in; exact False.elim (Nat.lt_irrefl m hp_in.1)
      rw [hpx, hy1]

private theorem even6R0_hop_special_B {m : Nat} (hm : 6 ≤ m) :
    Seg (even6R0 m) (m - 2, 1) (m - 3, 0) (m - 1)
      (fun p => InSq m p ∧
        ((1 ≤ p.2 ∧ p.2 ≤ m - 3 ∧ (p.1 + p.2) % m = m - 1) ∨
         ((p.2 = m - 2 ∨ p.2 = m - 1) ∧ (p.1 + p.2) % m = m - 2))) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hm4 : 4 ≤ m := Nat.le_trans (by decide) hm
  have h2lt : 2 < m := Nat.lt_of_lt_of_le (by decide) hm
  have h1m4 : 1 + (m - 4) = m - 3 := by rw [Nat.add_comm]; exact nat_sub_k_add (a := 3) (b := 1) hm4
  have hrunB := even6R0_diag_run hm (m - 2) 1 (nat_sub_2_lt hm0) (fun h => False.elim (Nat.noConfusion h)) (m - 4) (Nat.le_of_eq h1m4)
  have hm2_end : (m - 2 + (m - 4) * (m - 1)) % m = 2 := by
    have hc : m - 2 + (m - 4) * (m - 1) = (m - 4) * m + 2 := by
      have h2 : m - 2 = 2 + (m - 4) := by rw [Nat.add_comm]; exact (nat_sub_k_add (a := 2) (b := 2) hm4).symm
      rw [h2, Nat.add_assoc, Nat.add_comm (m - 4), nat_mul_add_one (m - 4) (m - 1), nat_sub_add_cancel hm0, Nat.add_comm]
    rw [hc, mod_mul_add (m - 4) 2 m hm0, modSmall h2lt]
  rw [h1m4, hm2_end] at hrunB
  have hB1 : even6R0 m (2, m - 3) = (0, m - 2) := by
    unfold even6R0; dsimp only; rw [iteTrue0 rfl, Nat.add_comm 2 (m - 2), nat_sub_add_cancel hm2, mod_self_zero m hm0]
  have hB2 : even6R0 m (0, m - 2) = (m - 1, m - 1) := by
    unfold even6R0; dsimp only
    rw [iteFalse0 (Nat.ne_of_gt (nat_sub_3_lt_sub_2 hm3)), iteFalse0 (Nat.ne_of_lt (nat_sub_2_lt_sub_1 hm2)),
        iteFalse0 (fun h => nat_sub_2_ne_0 hm3 h.2), Nat.zero_add, modSmall (nat_sub_1_lt hm0),
        nat_sub_2_add_1 hm2, modSmall (nat_sub_1_lt hm0)]
  have hB3 : even6R0 m (m - 1, m - 1) = (m - 3, 0) := by
    unfold even6R0; dsimp only
    rw [iteFalse0 (Nat.ne_of_gt (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2))),
        iteTrue0 rfl, iteFalse0 (nat_sub_1_ne_0 hm2), mod_sub_add_sub hm0 hm0 hm2 hm3 (by decide)]
  have htr := Seg.trans (Seg.trans (Seg.trans hrunB (Seg.of_eq hB1)) (Seg.of_eq hB2)) (Seg.of_eq hB3)
  have hlen : m - 4 + 1 + 1 + 1 = m - 1 := by
    have : m - 4 + 1 + 1 + 1 = m - (1 + 3) + 3 := by rw [Nat.add_assoc, Nat.add_assoc]
    rw [this]; exact nat_sub_k_add (a := 1) (b := 3) hm4
  refine Seg.weaken (Seg.castLen hlen htr) fun p ⟨hp_in, hcase⟩ => ?_
  cases p with | mk px py =>
  dsimp only [InSq] at hp_in; dsimp only at hcase
  rcases hcase with ⟨hy1, hy3, hsum1⟩ | ⟨hy21, h2⟩
  · cases Nat.eq_or_lt_of_le hy3 with
    | inl he =>
      refine Or.inl (Or.inl (Or.inr ?_))
      have hpx : px = 2 := by
        rw [mod_eq_of_sum_mod hm0 hp_in.1 hsum1, he]
        have hc : m - 1 + (m - 3) * (m - 1) = (m - 3) * m + 2 := by
          have : m - 1 + (m - 3) * (m - 1) = (m - 2) * (m - 1) := by
            rw [Nat.add_comm, nat_add_one_mul (m - 3) (m - 1), nat_sub_k_add (a := 2) (b := 1) hm3]
          rw [this]
          have hmul : (m - 2) * (m - 1) + (m - 2) = (m - 2) * m := by rw [nat_mul_add_one (m - 2) (m - 1), nat_sub_add_cancel hm0]
          have hsub : (m - 2) * m = (m - 3) * m + m := by rw [nat_add_one_mul (m - 3) m, nat_sub_k_add (a := 2) (b := 1) hm3]
          exact nat_add_right_cancel (by rw [hmul, hsub, Nat.add_assoc, Nat.add_comm 2 (m - 2), nat_sub_add_cancel hm2])
        rw [hc, mod_mul_add (m - 3) 2 m hm0, modSmall h2lt]
      rw [hpx, he]
    | inr hlt =>
      refine Or.inl (Or.inl (Or.inl ⟨hy1, hlt, ?_⟩))
      rw [mod_eq_of_sum_mod hm0 hp_in.1 hsum1]
      have h1 : m - 2 + (py - 1) * (m - 1) + 1 = m - 1 + (py - 1) * (m - 1) := by
        rw [Nat.add_assoc, Nat.add_comm _ 1, ← Nat.add_assoc, nat_sub_2_add_1 hm2]
      have h2' : m - 1 + py * (m - 1) = m - 1 + (py - 1) * (m - 1) + (m - 1) := by
        rw [Nat.add_assoc, nat_add_one_mul (py - 1) (m - 1), nat_sub_add_cancel hy1]
      have h3 : (m - 1 + (py - 1) * (m - 1) + (m - 1)) % m = (m - 2 + (py - 1) * (m - 1)) % m := by
        rw [← h1, Nat.add_assoc (m - 2 + (py - 1) * (m - 1)) 1 (m - 1), Nat.add_comm 1 (m - 1),
            nat_sub_add_cancel hm0, mod_add_right _ m hm0]
      rw [h2', h3]
  · rcases hy21 with hy2 | hy1
    · refine Or.inl (Or.inr ?_)
      have hpx : px = 0 := by
        rw [hy2] at h2
        cases Nat.lt_or_ge (px + (m - 2)) m with
        | inl hlt => rw [modSmall hlt] at h2; exact nat_add_right_cancel (by rw [Nat.zero_add]; exact h2)
        | inr hge =>
          have hsub : px + (m - 2) - m < m :=
            nat_sub_lt_of_lt hge (Nat.lt_trans (nat_add_lt_add_right hp_in.1 _) (nat_add_lt_add_left (nat_sub_2_lt hm0) m))
          rw [modStep hm0 hge, modSmall hsub] at h2
          have heq : px + (m - 2) = (m - 2) + m := by have := nat_sub_add_cancel hge; rw [h2] at this; exact this.symm
          have hpxm : px = m := nat_add_right_cancel (by rw [Nat.add_comm (m - 2) m] at heq; exact heq)
          rw [hpxm] at hp_in; exact False.elim (Nat.lt_irrefl m hp_in.1)
      rw [hpx, hy2]
    · refine Or.inr ?_
      have hpx : px = m - 1 := by
        rw [hy1] at h2
        cases Nat.decEq px 0 with
        | isTrue hp0 => rw [hp0, Nat.zero_add, modSmall (nat_sub_1_lt hm0)] at h2; exact False.elim (nat_sub_1_ne_sub_2 hm2 h2)
        | isFalse hp0 =>
          have hge : m ≤ px + (m - 1) := by
            have := nat_add_le_add_right (nat_pos_of_ne_zero hp0) (m - 1)
            rw [Nat.add_comm 1 (m - 1), nat_sub_add_cancel hm0] at this; exact this
          have hsub : px + (m - 1) - m < m :=
            nat_sub_lt_of_lt hge (Nat.lt_trans (nat_add_lt_add_right hp_in.1 _) (nat_add_lt_add_left (nat_sub_1_lt hm0) m))
          rw [modStep hm0 hge, modSmall hsub] at h2
          have heq : px + (m - 1) = (m - 2) + m := by have := nat_sub_add_cancel hge; rw [h2] at this; exact this.symm
          have heq2 : px + (m - 1) = (m - 1) + (m - 1) := by
            have hm_eq : m = (m - 1) + 1 := (nat_sub_add_cancel hm0).symm
            calc px + (m - 1) = (m - 2) + m := heq
              _ = (m - 2) + ((m - 1) + 1) := congrArg ((m - 2) + ·) hm_eq
              _ = (m - 1) + ((m - 2) + 1) := by rw [Nat.add_comm (m - 1) 1, ← Nat.add_assoc, Nat.add_comm (m - 2 + 1) (m - 1)]
              _ = (m - 1) + (m - 1) := congrArg ((m - 1) + ·) (nat_sub_2_add_1 hm2)
          exact nat_add_right_cancel heq2
      rw [hpx, hy1]

private theorem even6R0_hop_special {m : Nat} (hm : 6 ≤ m) :
    Seg (even6R0 m) (0, 0) (m - 3, 0) (2 * m - 1)
      (fun p => InSq m p ∧
        ((p.2 ≤ m - 3 ∧ (p.1 + p.2) % m = 0) ∨
         (1 ≤ p.2 ∧ p.2 ≤ m - 3 ∧ (p.1 + p.2) % m = m - 1) ∨
         ((p.2 = m - 2 ∨ p.2 = m - 1) ∧ ((p.1 + p.2) % m = m - 1 ∨ (p.1 + p.2) % m = m - 2)))) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hlen : m + (m - 1) = 2 * m - 1 := by
    rw [← nat_add_sub_assoc hm0, show m + m = 2 * m from by rw [Nat.succ_mul, Nat.one_mul]]
  refine Seg.weaken (Seg.castLen hlen (Seg.trans (even6R0_hop_special_A hm) (even6R0_hop_special_B hm))) fun p ⟨hp_in, hc⟩ => ?_
  rcases hc with h | h | ⟨hy21, h1 | h2⟩
  · exact Or.inl ⟨hp_in, Or.inl h⟩
  · exact Or.inr ⟨hp_in, Or.inl h⟩
  · exact Or.inl ⟨hp_in, Or.inr ⟨hy21, h1⟩⟩
  · exact Or.inr ⟨hp_in, Or.inr ⟨hy21, h2⟩⟩

private theorem even6R0_chain_even {k : Nat} (hk : 3 ≤ k) :
    let m := 2 * k
    Seg (even6R0 m) (m - 2, 0) (0, 0) ((k - 1) * m)
      (fun p => ∃ r, r < k - 1 ∧ InSq m p ∧ ((p.2 ≤ m - 3 ∧ (p.1 + p.2) % m = m - 2 - 2 * r) ∨
        ((p.2 = m - 2 ∨ p.2 = m - 1) ∧ (p.1 + p.2) % m = (m - 2 - 2 * r + (m - 1)) % m))) := by
  let m := 2 * k
  have hm : 6 ≤ m := nat_two_mul_ge hk
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hk1 : 1 ≤ k := Nat.le_trans (by decide) hk
  let pe (r : Nat) : Nat × Nat := (m - 2 - 2 * r, 0)
  have hch := Seg.chain pe m
    (fun r p => InSq m p ∧ ((p.2 ≤ m - 3 ∧ (p.1 + p.2) % m = m - 2 - 2 * r) ∨
      ((p.2 = m - 2 ∨ p.2 = m - 1) ∧ (p.1 + p.2) % m = (m - 2 - 2 * r + (m - 1)) % m)))
    (k - 1) (fun r hr => by
      have hpos : 0 < m - 2 - 2 * r := by
        rw [nat_sub2_2r hk1 (Nat.le_of_lt hr)]
        cases h : k - 1 - r with
        | zero => have := nat_sub_add_cancel (Nat.le_of_lt hr); rw [h, Nat.zero_add] at this; exact False.elim (Nat.ne_of_lt hr this)
        | succ _ => rw [Nat.mul_succ]; exact Nat.zero_lt_succ _
      have hlt : m - 2 - 2 * r < m - 1 := Nat.lt_of_le_of_lt (Nat.sub_le (m - 2) (2 * r)) (nat_sub_2_lt_sub_1 hm2)
      have hhop := even6R0_hop hm hpos hlt
      have hnext : ((m - 2 - 2 * r) + (m - 2)) % m = m - 2 - 2 * (r + 1) := by
        rw [nat_sub2_2r hk1 (Nat.le_of_lt hr), nat_sub2_2r hk1 hr]
        have hsub1 : k - 1 - (r + 1) + 1 = k - 1 - r :=
          nat_add_right_cancel (by rw [Nat.add_assoc, Nat.add_comm 1 r, nat_sub_add_cancel hr, nat_sub_add_cancel (Nat.le_of_lt hr)])
        have hsum : 2 * (k - 1 - r) + (m - 2) = m + 2 * (k - 1 - (r + 1)) := by
          rw [← hsub1, ← nat_mul_add_one 2, Nat.add_assoc, Nat.add_comm 2 (m - 2), nat_sub_add_cancel hm2, Nat.add_comm]
        rw [hsum, mod_add_left _ m hm0, modSmall (by rw [← nat_sub2_2r hk1 hr]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (nat_sub_2_lt hm0))]
      rw [hnext] at hhop; exact hhop)
  have hpe0 : pe 0 = (m - 2, 0) := by unfold pe; rw [Nat.mul_zero, Nat.sub_zero]
  have hpek : pe (k - 1) = (0, 0) := by unfold pe; rw [nat_sub2_2r hk1 (Nat.le_refl _), nat_sub_self, Nat.mul_zero]
  rw [hpe0, hpek] at hch; exact hch

private theorem even6R0_chain_odd {k : Nat} (hk : 3 ≤ k) :
    let m := 2 * k
    Seg (even6R0 m) (m - 3, 0) (m - 1, 0) ((k - 1) * m)
      (fun p => ∃ r, r < k - 1 ∧ InSq m p ∧ ((p.2 ≤ m - 3 ∧ (p.1 + p.2) % m = m - 3 - 2 * r) ∨
        ((p.2 = m - 2 ∨ p.2 = m - 1) ∧ (p.1 + p.2) % m = (m - 3 - 2 * r + (m - 1)) % m))) := by
  let m := 2 * k
  have hm : 6 ≤ m := nat_two_mul_ge hk
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hk2 : 2 ≤ k := Nat.le_trans (by decide) hk
  let po (r : Nat) : Nat × Nat := if r = k - 1 then (m - 1, 0) else (m - 3 - 2 * r, 0)
  have hch := Seg.chain po m
    (fun r p => InSq m p ∧ ((p.2 ≤ m - 3 ∧ (p.1 + p.2) % m = m - 3 - 2 * r) ∨
      ((p.2 = m - 2 ∨ p.2 = m - 1) ∧ (p.1 + p.2) % m = (m - 3 - 2 * r + (m - 1)) % m)))
    (k - 1) (fun r hr => by
      have hr2 : r ≤ k - 2 := nat_le_sub_of_lt_sub hr hk2
      have hpos : 0 < m - 3 - 2 * r := by rw [nat_sub3_2r hk2 hr2]; exact Nat.zero_lt_succ _
      have hlt : m - 3 - 2 * r < m - 1 :=
        Nat.lt_of_le_of_lt (Nat.sub_le (m - 3) (2 * r)) (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2))
      have hhop := even6R0_hop hm hpos hlt
      have hpo_r : po r = (m - 3 - 2 * r, 0) := by unfold po; rw [iteFalse0 (Nat.ne_of_lt hr)]
      rw [hpo_r]
      cases Nat.decEq (r + 1) (k - 1) with
      | isTrue hlast =>
        rw [show po (r + 1) = (m - 1, 0) from by unfold po; rw [iteTrue0 hlast]]
        have hval1 : m - 3 - 2 * r = 1 := by
          rw [nat_sub3_2r hk2 hr2, Nat.succ.inj (hlast.trans (nat_sub_2_add_1 hk2).symm), nat_sub_self, Nat.mul_zero, Nat.zero_add]
        have hnext : (m - 3 - 2 * r + (m - 2)) % m = m - 1 := by
          rw [hval1, Nat.add_comm 1 (m - 2), nat_sub_2_add_1 hm2, modSmall (nat_sub_1_lt hm0)]
        rw [hnext] at hhop; exact hhop
      | isFalse hlast =>
        have hr1 : r + 1 < k - 1 := Nat.lt_of_le_of_ne hr hlast
        have hr1_le : r + 1 ≤ k - 2 := nat_le_sub_of_lt_sub hr1 hk2
        rw [show po (r + 1) = (m - 3 - 2 * (r + 1), 0) from by unfold po; rw [iteFalse0 hlast]]
        have hnext : (m - 3 - 2 * r + (m - 2)) % m = m - 3 - 2 * (r + 1) := by
          rw [nat_sub3_2r hk2 hr2, nat_sub3_2r hk2 hr1_le]
          have hsub1 : k - 2 - (r + 1) + 1 = k - 2 - r :=
            nat_add_right_cancel (by rw [Nat.add_assoc, Nat.add_comm 1 r, nat_sub_add_cancel hr1_le, nat_sub_add_cancel hr2])
          have hsum : (2 * (k - 2 - r) + 1) + (m - 2) = m + (2 * (k - 2 - (r + 1)) + 1) := by
            rw [← hsub1, ← nat_mul_add_one 2, Nat.add_assoc (2 * (k - 2 - (r + 1))) 2 1,
                Nat.add_comm 2 1, ← Nat.add_assoc, Nat.add_assoc _ 2 (m - 2),
                Nat.add_comm 2 (m - 2), nat_sub_add_cancel hm2, Nat.add_comm]
          rw [hsum, mod_add_left _ m hm0, modSmall (by rw [← nat_sub3_2r hk2 hr1_le]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (nat_sub_lt_self (by decide) hm3))]
        rw [hnext] at hhop; exact hhop)
  have hpo0 : po 0 = (m - 3, 0) := by
    unfold po; rw [iteFalse0 (Nat.ne_of_lt (nat_le_sub_of_add_le (by rw [Nat.add_comm]; exact hk2))), Nat.mul_zero, Nat.sub_zero]
  have hpok : po (k - 1) = (m - 1, 0) := by unfold po; rw [iteTrue0 rfl]
  rw [hpo0, hpok] at hch; exact hch

private theorem even6R0_d_hit {k d : Nat} (hk : 3 ≤ k) (hd0 : d ≠ 0) (hdm : d < 2 * k - 1) :
    (∃ r, r < k - 1 ∧ 2 * k - 2 - 2 * r = d) ∨ (∃ r, r < k - 1 ∧ 2 * k - 3 - 2 * r = d) := by
  have hk1 : 1 ≤ k := Nat.le_trans (by decide) hk
  have hk2 : 2 ≤ k := Nat.le_trans (by decide) hk
  have hm0 : 0 < 2 * k := Nat.lt_of_lt_of_le (by decide) (nat_two_mul_ge hk)
  rcases nat_even_half_or (m := 2 * k) (k := k) rfl (Nat.lt_trans hdm (nat_sub_1_lt hm0)) with ⟨q, hq, hdq⟩ | ⟨q, hq, hdq⟩
  · have hq0 : 0 < q := by cases q with | zero => rw [Nat.mul_zero] at hdq; exact False.elim (hd0 hdq) | succ _ => exact Nat.zero_lt_succ _
    have hqle : q ≤ k - 1 := nat_le_sub_1 hq
    have hr : k - 1 - q < k - 1 := nat_sub_lt_self hq0 hqle
    exact Or.inl ⟨k - 1 - q, hr, by rw [nat_sub2_2r hk1 (Nat.le_of_lt hr), nat_sub_sub_cancel hqle, hdq]⟩
  · have hqlt : q < k - 1 := by
      cases Nat.eq_or_lt_of_le (nat_le_sub_1 hq) with
      | inl he => rw [he, ← nat_two_k_sub1 hk1] at hdq; rw [hdq] at hdm; exact False.elim (Nat.lt_irrefl _ hdm)
      | inr hlt => exact hlt
    have hqle : q ≤ k - 2 := nat_le_sub_of_lt_sub hqlt hk2
    have hr : k - 2 - q < k - 1 := Nat.lt_of_le_of_lt (Nat.sub_le (k - 2) q) (nat_sub_2_lt_sub_1 hk2)
    exact Or.inr ⟨k - 2 - q, hr, by rw [nat_sub3_2r hk2 (Nat.sub_le _ _), nat_sub_sub_cancel hqle, hdq]⟩

private theorem even6R0_seg {k : Nat} (hk : 3 ≤ k) :
    Seg (even6R0 (2 * k)) (2 * k - 1, 0) (2 * k - 1, 0) ((2 * k) * (2 * k)) (InSq (2 * k)) := by
  let m := 2 * k
  have hm : 6 ≤ m := nat_two_mul_ge hk
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hk1 : 1 ≤ k := Nat.le_trans (by decide) hk
  have hs0 : Seg (even6R0 m) (m - 1, 0) (m - 2, 0) 1 (fun p => p = (m - 1, 0)) := Seg.of_eq (by
    unfold even6R0; dsimp only
    rw [iteFalse0 (Nat.ne_of_gt (nat_le_sub_of_add_le (by rw [Nat.add_comm]; exact Nat.le_trans (by decide) hm))).symm,
        iteFalse0 (nat_sub_1_ne_0 hm2).symm, iteTrue0 ⟨rfl, rfl⟩])
  have htr := Seg.trans (Seg.trans (Seg.trans hs0 (even6R0_chain_even hk)) (even6R0_hop_special hm)) (even6R0_chain_odd hk)
  have hlen : 1 + (k - 1) * m + (2 * m - 1) + (k - 1) * m = m * m := by
    have h2m_pos : 1 ≤ 2 * m := Nat.le_trans (by decide : 1 ≤ 6) (Nat.le_trans hm (by rw [Nat.succ_mul, Nat.one_mul]; exact Nat.le_add_right m m))
    have h1 : 1 + (k - 1) * m + (2 * m - 1) = (k - 1) * m + 2 * m := by
      rw [Nat.add_assoc, Nat.add_comm ((k - 1) * m) (2 * m - 1), ← Nat.add_assoc,
          Nat.add_comm 1 (2 * m - 1), nat_sub_add_cancel h2m_pos, Nat.add_comm]
    rw [h1, Nat.add_assoc, Nat.add_comm (2 * m) ((k - 1) * m), ← Nat.add_assoc, ← nat_add_mul, ← nat_add_mul]
    have h2 : k - 1 + (k - 1) + 2 = 2 * k := by
      rw [Nat.add_assoc, show (2 : Nat) = 1 + 1 from rfl, ← Nat.add_assoc (k - 1) 1 1, nat_sub_add_cancel hk1,
          Nat.add_comm k 1, ← Nat.add_assoc, nat_sub_add_cancel hk1, show k + k = 2 * k from by rw [Nat.succ_mul, Nat.one_mul]]
    rw [h2]
  refine Seg.weaken (Seg.castLen hlen htr) fun p hp => ?_
  let d := (p.1 + p.2) % m
  have hd : d < m := mod_lt_of_pos _ m hm0
  cases Nat.lt_or_ge p.2 (m - 2) with
  | inl hy3_lt =>
    have hy3 : p.2 ≤ m - 3 := nat_le_sub_of_lt_sub hy3_lt hm3
    cases Nat.decEq d 0 with
    | isTrue hd0 => exact Or.inl (Or.inr ⟨hp, Or.inl ⟨hy3, hd0⟩⟩)
    | isFalse hd0 =>
      cases Nat.decEq d (m - 1) with
      | isTrue hdm =>
        cases Nat.decEq p.2 0 with
        | isTrue hy0 =>
          have hpx : p.1 = m - 1 := by unfold d at hdm; rw [hy0, Nat.add_zero, modSmall hp.1] at hdm; exact hdm
          exact Or.inl (Or.inl (Or.inl (by cases p; dsimp only at hpx hy0; rw [hpx, hy0])))
        | isFalse hy0 => exact Or.inl (Or.inr ⟨hp, Or.inr (Or.inl ⟨nat_pos_of_ne_zero hy0, hy3, hdm⟩)⟩)
      | isFalse hdm =>
        rcases even6R0_d_hit hk hd0 (nat_lt_sub1_of_ne hd hdm) with ⟨r, hr, hval⟩ | ⟨r, hr, hval⟩
        · exact Or.inl (Or.inl (Or.inr ⟨r, hr, hp, Or.inl ⟨hy3, by rw [hval]⟩⟩))
        · exact Or.inr ⟨r, hr, hp, Or.inl ⟨hy3, by rw [hval]⟩⟩
  | inr hy2_ge =>
    have hy21 : p.2 = m - 2 ∨ p.2 = m - 1 := by
      cases Nat.eq_or_lt_of_le hy2_ge with
      | inl he => exact Or.inl he.symm
      | inr hlt => exact Or.inr (Nat.le_antisymm (nat_le_sub_of_add_le hp.2) (by rw [← nat_sub_2_add_1 hm2]; exact hlt))
    cases Nat.decEq d (m - 1) with
    | isTrue hdm => exact Or.inl (Or.inr ⟨hp, Or.inr (Or.inr ⟨hy21, Or.inl hdm⟩)⟩)
    | isFalse hdm =>
      cases Nat.decEq d (m - 2) with
      | isTrue hdm2 => exact Or.inl (Or.inr ⟨hp, Or.inr (Or.inr ⟨hy21, Or.inr hdm2⟩)⟩)
      | isFalse hdm2 =>
        have hd_lt : d < m - 2 := Nat.lt_of_le_of_ne (nat_le_sub_of_lt_sub (nat_lt_sub1_of_ne hd hdm) hm2) hdm2
        have hd1_mod : (d + 1 + (m - 1)) % m = d := by
          rw [Nat.add_assoc, Nat.add_comm 1 (m - 1), nat_sub_add_cancel hm0, mod_add_right d m hm0, modSmall hd]
        have hd1_lt : d + 1 < m - 1 := by rw [← nat_sub_2_add_1 hm2]; exact nat_add_lt_add_right hd_lt 1
        rcases even6R0_d_hit hk Nat.noConfusion hd1_lt with ⟨r, hr, hval⟩ | ⟨r, hr, hval⟩
        · exact Or.inl (Or.inl (Or.inr ⟨r, hr, hp, Or.inr ⟨hy21, by rw [hval, hd1_mod]⟩⟩))
        · exact Or.inr ⟨r, hr, hp, Or.inr ⟨hy21, by rw [hval, hd1_mod]⟩⟩

private theorem even6R1_step2_run {m : Nat} (hm : 6 ≤ m) (col j0 : Nat) (hj0 : j0 < m)
    (hstep : ∀ y : Nat, 2 ≤ y → y ≤ j0 → even6R1 m (col, y) = (col, (y + (m - 2)) % m)) :
    ∀ n : Nat, 2 * n ≤ j0 →
      Seg (even6R1 m) (col, j0) (col, j0 - 2 * n) n
        (fun p => p.1 = col ∧ ∃ r, r < n ∧ p.2 = j0 - 2 * r) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  intro n; induction n with
  | zero => intro _; exact ⟨by rw [Nat.mul_zero, Nat.sub_zero]; rfl, fun _ ⟨_, _, h, _⟩ => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    intro hn
    have hn_le : 2 * n ≤ j0 := Nat.le_trans (by rw [Nat.mul_succ]; exact Nat.le_add_right _ 2) hn
    have hprev := ih hn_le
    have hge2 : 2 ≤ j0 - 2 * n := nat_le_sub_of_add_le (by rw [Nat.add_comm]; exact hn)
    have hle_j0 : j0 - 2 * n ≤ j0 := Nat.sub_le j0 (2 * n)
    have hcur := hstep (j0 - 2 * n) hge2 hle_j0
    have hmod : (j0 - 2 * n + (m - 2)) % m = j0 - 2 * (n + 1) := by
      have hsub2 : j0 - 2 * (n + 1) + 2 = j0 - 2 * n := by
        have h1 : j0 - 2 * (n + 1) + 2 + 2 * n = j0 - 2 * n + 2 * n := by
          rw [Nat.add_assoc, Nat.add_comm 2 (2 * n), nat_mul_add_one 2 n, nat_sub_add_cancel hn, nat_sub_add_cancel hn_le]
        exact nat_add_right_cancel h1
      rw [← hsub2, Nat.add_assoc, Nat.add_comm 2 (m - 2), nat_sub_add_cancel hm2,
          mod_add_right _ m hm0, modSmall (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj0)]
    rw [hmod] at hcur
    refine Seg.weaken (Seg.trans hprev (Seg.of_eq hcur)) fun p ⟨hc, r, hr, hpr⟩ => ?_
    cases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hr) with
    | inl he => exact Or.inr (by cases p; dsimp only at hc hpr; rw [hc, hpr, he])
    | inr hlt => exact Or.inl ⟨hc, r, hlt, hpr⟩

private theorem even6R1_y_cov {k y : Nat} (hk : 3 ≤ k) (hy : y < 2 * k) :
    y = 0 ∨ y = 1 ∨ y = 2 * k - 1 ∨
    (∃ r, r < k - 1 ∧ y = 2 * k - 2 - 2 * r) ∨ (∃ r, r < k - 2 ∧ y = 2 * k - 3 - 2 * r) := by
  have hk1 : 1 ≤ k := Nat.le_trans (by decide) hk
  have hk2 : 2 ≤ k := Nat.le_trans (by decide) hk
  rcases nat_even_half_or (m := 2 * k) (k := k) rfl hy with ⟨q, hq, hpy⟩ | ⟨q, hq, hpy⟩
  · cases Nat.decEq y 0 with
    | isTrue h0 => exact Or.inl h0
    | isFalse h0 =>
      have hq0 : 0 < q := by cases q with | zero => rw [Nat.mul_zero] at hpy; exact False.elim (h0 hpy) | succ _ => exact Nat.zero_lt_succ _
      have hqle : q ≤ k - 1 := nat_le_sub_1 hq
      have hr : k - 1 - q < k - 1 := nat_sub_lt_self hq0 hqle
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k - 1 - q, hr, by rw [nat_sub2_2r hk1 (Nat.le_of_lt hr), nat_sub_sub_cancel hqle, hpy]⟩)))
  · cases Nat.decEq y (2 * k - 1) with
    | isTrue h => exact Or.inr (Or.inr (Or.inl h))
    | isFalse h =>
      cases Nat.decEq y 1 with
      | isTrue h1 => exact Or.inr (Or.inl h1)
      | isFalse h1 =>
        have hq0 : 0 < q := by cases q with | zero => rw [Nat.mul_zero, Nat.zero_add] at hpy; exact False.elim (h1 hpy) | succ _ => exact Nat.zero_lt_succ _
        have hqle : q ≤ k - 2 := by
          cases Nat.eq_or_lt_of_le (nat_le_sub_1 hq) with
          | inl he => rw [he, ← nat_two_k_sub1 hk1] at hpy; exact False.elim (h hpy)
          | inr hlt => exact nat_le_sub_of_lt_sub hlt hk2
        have hr : k - 2 - q < k - 2 := nat_sub_lt_self hq0 hqle
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k - 2 - q, hr, by rw [nat_sub3_2r hk2 (Nat.le_of_lt hr), nat_sub_sub_cancel hqle, hpy]⟩)))

private theorem even6R1_col0 {k : Nat} (hk : 3 ≤ k) :
    let m := 2 * k
    Seg (even6R1 m) (0, m - 3) (1, m - 4) m (fun p => p.1 = 0 ∧ p.2 < m) := by
  let m := 2 * k
  have hm : 6 ≤ m := nat_two_mul_ge hk
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hm4 : 4 ≤ m := Nat.le_trans (by decide) hm
  have hk2 : 2 ≤ k := Nat.le_trans (by decide) hk
  have hrunO := even6R1_step2_run hm 0 (m - 3) (nat_sub_lt_self (by decide) hm3)
    (fun y _ hyle => by
      unfold even6R1; dsimp only; rw [iteTrue0 rfl,
          iteFalse0 (Nat.ne_of_lt (Nat.lt_of_le_of_lt hyle (nat_sub_3_lt_sub_2 hm3))),
          iteFalse0 (Nat.ne_of_lt (Nat.lt_of_le_of_lt hyle (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2))))])
    (k - 2) (by rw [nat_two_k_sub3 hk2]; exact Nat.le_add_right _ 1)
  rw [show m - 3 - 2 * (k - 2) = 1 from by rw [nat_two_k_sub3 hk2, Nat.add_comm, nat_add_sub_cancel]] at hrunO
  have hs1 : even6R1 m (0, 1) = (0, m - 1) := by
    unfold even6R1; dsimp only; rw [iteTrue0 rfl,
      iteFalse0 (Nat.ne_of_lt (nat_lt_sub_of_add_lt (Nat.lt_of_lt_of_le (by decide) hm))),
      iteFalse0 (Nat.ne_of_lt (nat_lt_sub_of_add_lt (Nat.lt_of_lt_of_le (by decide) hm))),
      Nat.add_comm 1 (m - 2), nat_sub_2_add_1 hm2, modSmall (nat_sub_1_lt hm0)]
  have hs2 : even6R1 m (0, m - 1) = (0, m - 4) := by
    unfold even6R1; dsimp only; rw [iteTrue0 rfl, iteFalse0 (nat_sub_1_ne_sub_2 hm2), iteTrue0 rfl]
  have hrunE := even6R1_step2_run hm 0 (m - 4) (nat_sub_lt_self (by decide) hm4)
    (fun y _ hyle => by
      have h43 : m - 4 < m - 3 := by rw [← nat_sub_k_add (a := 3) (b := 1) hm4]; exact Nat.lt_succ_self _
      unfold even6R1; dsimp only; rw [iteTrue0 rfl,
          iteFalse0 (Nat.ne_of_lt (Nat.lt_of_le_of_lt hyle (Nat.lt_trans h43 (nat_sub_3_lt_sub_2 hm3)))),
          iteFalse0 (Nat.ne_of_lt (Nat.lt_of_le_of_lt hyle (Nat.lt_trans h43 (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2)))))])
    (k - 2) (Nat.le_of_eq (nat_two_k_sub4 hk2).symm)
  rw [show m - 4 - 2 * (k - 2) = 0 from by rw [nat_two_k_sub4 hk2, nat_sub_self]] at hrunE
  have hs3 : even6R1 m (0, 0) = (0, m - 2) := by
    unfold even6R1; dsimp only; rw [iteTrue0 rfl, iteFalse0 (nat_sub_2_ne_0 hm3).symm,
      iteFalse0 (nat_sub_1_ne_0 hm2).symm, Nat.zero_add, modSmall (nat_sub_2_lt hm0)]
  have hs4 : even6R1 m (0, m - 2) = (1, m - 4) := by unfold even6R1; dsimp only; rw [iteTrue0 rfl, iteTrue0 rfl]
  have htr := Seg.trans (Seg.trans (Seg.trans (Seg.trans (Seg.trans hrunO
    (Seg.of_eq hs1)) (Seg.of_eq hs2)) hrunE) (Seg.of_eq hs3)) (Seg.of_eq hs4)
  have hlen : k - 2 + 1 + 1 + (k - 2) + 1 + 1 = m := by
    have h1 : k - 2 + 1 + 1 = k := by rw [Nat.add_assoc, nat_sub_add_cancel hk2]
    rw [h1, Nat.add_assoc k (k - 2) 1, Nat.add_assoc k (k - 2 + 1) 1, h1, show k + k = 2 * k from by rw [Nat.succ_mul, Nat.one_mul]]
  refine Seg.weaken (Seg.castLen hlen htr) fun p ⟨hp1, hp2⟩ => ?_
  cases p with | mk px py =>
  dsimp only at hp1 hp2
  rcases even6R1_y_cov hk hp2 with h0 | h1 | hm1 | ⟨r, hr, hval⟩ | ⟨r, hr, hval⟩
  · exact Or.inl (Or.inr (by rw [hp1, h0]))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by rw [hp1, h1])))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (by rw [hp1, hm1]))))
  · cases r with
    | zero => rw [Nat.mul_zero, Nat.sub_zero] at hval; exact Or.inr (by rw [hp1, hval])
    | succ r =>
      have hr2 : r < k - 2 := by rw [← nat_sub_2_add_1 hk2] at hr; exact Nat.lt_of_succ_lt_succ hr
      have hsub : m - 2 - 2 * (r + 1) = m - 4 - 2 * r := by
        rw [nat_sub2_2r (Nat.le_trans (by decide) hk) (Nat.le_of_lt hr), nat_sub4_2r hk2 (Nat.le_of_lt hr2)]
        have : k - 1 - (r + 1) = k - 2 - r :=
          nat_add_right_cancel (c := r + 1) (by rw [nat_sub_add_cancel (Nat.le_of_lt hr), ← Nat.add_assoc, nat_sub_add_cancel (Nat.le_of_lt hr2), nat_sub_2_add_1 hk2])
        rw [this]
      rw [hsub] at hval; exact Or.inl (Or.inl (Or.inr ⟨hp1, r, hr2, hval⟩))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hp1, r, hr, hval⟩))))

private theorem even6R1_col_mid_run {m i : Nat} (hm : 6 ≤ m) (hi0 : 0 < i) (hi3 : i ≤ m - 3) :
    Seg (even6R1 m) (i, m - 3 - i) (i, m - 2 - i) (m - 1)
      (fun p => p.1 = i ∧ ∃ t, t < m - 1 ∧ p.2 = (m - 3 - i + t * (m - 1)) % m) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hine0 : i ≠ 0 := Nat.ne_of_gt hi0
  have hine2 : i ≠ m - 2 := Nat.ne_of_lt (Nat.lt_of_le_of_lt hi3 (nat_sub_3_lt_sub_2 hm3))
  have hinem1 : i ≠ m - 1 := Nat.ne_of_lt (Nat.lt_of_le_of_lt hi3 (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2)))
  have hj0_lt : m - 3 - i < m := Nat.lt_of_le_of_lt (Nat.sub_le (m - 3) i) (nat_sub_lt_self (by decide) hm3)
  have hrun : ∀ n : Nat, n ≤ m - 1 →
      Seg (even6R1 m) (i, m - 3 - i) (i, (m - 3 - i + n * (m - 1)) % m) n
        (fun p => p.1 = i ∧ ∃ t, t < n ∧ p.2 = (m - 3 - i + t * (m - 1)) % m) := by
    intro n; induction n with
    | zero => intro _; exact ⟨by rw [Nat.zero_mul, Nat.add_zero, modSmall hj0_lt]; rfl, fun _ ⟨_, _, h, _⟩ => False.elim (Nat.not_lt_zero _ h)⟩
    | succ n ih =>
      intro hn
      have hlt : n < m - 1 := hn
      have hprev := ih (Nat.le_of_lt hlt)
      have hne_diag : i + (m - 3 - i + n * (m - 1)) % m ≠ m - 2 := by
        intro hd
        have h1 : (i + (m - 3 - i + n * (m - 1)) % m + n) % m = m - 3 := by
          rw [Nat.add_assoc, ← mod_add_mod_right i _ m hm0, mod_mul_m1_add hm0 hj0_lt,
              Nat.add_comm i, nat_sub_add_cancel hi3, modSmall (nat_sub_lt_self (by decide) hm3)]
        rw [hd] at h1
        have hadd : (m - 2 + n + 2) % m = (m - 3 + 2) % m := by rw [← mod_add_mod_left (m - 2 + n) 2 m hm0, h1]
        rw [Nat.add_assoc, Nat.add_comm n 2, ← Nat.add_assoc, nat_sub_add_cancel hm2, mod_add_left n m hm0,
            modSmall (Nat.lt_trans hlt (nat_sub_1_lt hm0)), nat_sub_3_add_2 hm3, modSmall (nat_sub_1_lt hm0)] at hadd
        exact Nat.ne_of_lt hlt hadd
      have hstep : even6R1 m (i, (m - 3 - i + n * (m - 1)) % m) = (i, (m - 3 - i + (n + 1) * (m - 1)) % m) := by
        unfold even6R1; dsimp only
        rw [iteFalse0 hine0, iteFalse0 hine2, iteFalse0 hinem1, iteFalse0 hne_diag,
            mod_add_mod_left _ (m - 1) m hm0, Nat.add_assoc, nat_add_one_mul n (m - 1)]
      refine Seg.weaken (Seg.trans hprev (Seg.of_eq hstep)) fun p ⟨hc, t, ht, hpt⟩ => ?_
      cases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ ht) with
      | inl he => exact Or.inr (by cases p; dsimp only at hc hpt; rw [hc, hpt, he])
      | inr hlt' => exact Or.inl ⟨hc, t, hlt', hpt⟩
  have hfull := hrun (m - 1) (Nat.le_refl _)
  have hend : (m - 3 - i + (m - 1) * (m - 1)) % m = m - 2 - i := by
    have h1 : m - 3 - i + 1 = m - 2 - i := nat_add_right_cancel (by
      rw [Nat.add_assoc, Nat.add_comm 1 i, ← Nat.add_assoc, nat_sub_add_cancel hi3,
          nat_sub_add_cancel (Nat.le_trans hi3 (Nat.le_of_lt (nat_sub_3_lt_sub_2 hm3)))]
      exact nat_sub_k_add (a := 2) (b := 1) hm3)
    rw [← mod_add_right _ m hm0, Nat.add_assoc, nat_m1_sq_add_m hm0, ← Nat.add_assoc,
        Nat.add_comm _ ((m - 1) * m), Nat.add_assoc, mod_mul_add (m - 1) _ m hm0, h1,
        modSmall (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (nat_sub_2_lt hm0))]
  rw [hend] at hfull; exact hfull

private theorem even6R1_col_mid {m : Nat} (hm : 6 ≤ m) {i : Nat} (hi0 : 0 < i) (hi3 : i ≤ m - 3) :
    Seg (even6R1 m) (i, m - 3 - i)
      (if i = m - 3 then (m - 2, m - 2) else (i + 1, m - 3 - (i + 1))) m
      (fun p => p.1 = i ∧ p.2 < m) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hine0 : i ≠ 0 := Nat.ne_of_gt hi0
  have hine2 : i ≠ m - 2 := Nat.ne_of_lt (Nat.lt_of_le_of_lt hi3 (nat_sub_3_lt_sub_2 hm3))
  have hinem1 : i ≠ m - 1 := Nat.ne_of_lt (Nat.lt_of_le_of_lt hi3 (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2)))
  have hj0_lt : m - 3 - i < m := Nat.lt_of_le_of_lt (Nat.sub_le (m - 3) i) (nat_sub_lt_self (by decide) hm3)
  have hdiag : i + (m - 2 - i) = m - 2 := by
    rw [Nat.add_comm]; exact nat_sub_add_cancel (Nat.le_trans hi3 (Nat.le_of_lt (nat_sub_3_lt_sub_2 hm3)))
  have hlast : even6R1 m (i, m - 2 - i) = if i = m - 3 then (m - 2, m - 2) else (i + 1, m - 3 - (i + 1)) := by
    unfold even6R1; dsimp only; rw [iteFalse0 hine0, iteFalse0 hine2, iteFalse0 hinem1, iteTrue0 hdiag]
    cases Nat.decEq i (m - 3) with
    | isTrue h => rw [iteTrue0 h, iteTrue0 h]
    | isFalse h =>
      rw [iteFalse0 h, iteFalse0 h]
      have hsub : m - 3 - (i + 1) + 2 = m - 2 - i := nat_add_right_cancel (by
        have ha : m - 3 - (i + 1) + 2 + i = m - 3 - (i + 1) + (i + 1) + 1 := by
          rw [Nat.add_assoc, Nat.add_comm 2 i, show i + 2 = (i + 1) + 1 from rfl, ← Nat.add_assoc]
        rw [ha, nat_sub_add_cancel (Nat.lt_of_le_of_ne hi3 h),
            nat_sub_add_cancel (Nat.le_trans hi3 (Nat.le_of_lt (nat_sub_3_lt_sub_2 hm3)))]
        exact nat_sub_k_add (a := 2) (b := 1) hm3)
      rw [← hsub, Nat.add_assoc, Nat.add_comm 2 (m - 2), nat_sub_add_cancel hm2, mod_add_right _ m hm0,
          modSmall (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (nat_sub_lt_self (by decide) hm3))]
  refine Seg.weaken (Seg.castLen (nat_sub_add_cancel hm0) (Seg.trans (even6R1_col_mid_run hm hi0 hi3) (Seg.of_eq hlast))) fun p ⟨hp1, hp2⟩ => ?_
  let t := (m - 3 - i + (m - p.2)) % m
  have ht_lt : t < m := mod_lt_of_pos _ m hm0
  have hval : (m - 3 - i + t * (m - 1)) % m = p.2 := by
    have hpt : (p.2 + t) % m = m - 3 - i := by
      unfold t; rw [mod_add_mod_right p.2 _ m hm0, Nat.add_comm (m - 3 - i), ← Nat.add_assoc,
        Nat.add_comm p.2 (m - p.2), nat_sub_add_cancel (Nat.le_of_lt hp2), mod_add_left _ m hm0, modSmall hj0_lt]
    exact (mod_eq_of_sum_mod hm0 (mod_lt_of_pos _ m hm0) (mod_mul_m1_add hm0 hj0_lt)).trans (mod_eq_of_sum_mod hm0 hp2 hpt).symm
  cases Nat.decEq t (m - 1) with
  | isTrue htm =>
    have hend : (m - 3 - i + (m - 1) * (m - 1)) % m = m - 2 - i := by
      have h1 : m - 3 - i + 1 = m - 2 - i := nat_add_right_cancel (by
        rw [Nat.add_assoc, Nat.add_comm 1 i, ← Nat.add_assoc, nat_sub_add_cancel hi3,
            nat_sub_add_cancel (Nat.le_trans hi3 (Nat.le_of_lt (nat_sub_3_lt_sub_2 hm3)))]
        exact nat_sub_k_add (a := 2) (b := 1) hm3)
      rw [← mod_add_right _ m hm0, Nat.add_assoc, nat_m1_sq_add_m hm0, ← Nat.add_assoc,
          Nat.add_comm _ ((m - 1) * m), Nat.add_assoc, mod_mul_add (m - 1) _ m hm0, h1,
          modSmall (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (nat_sub_2_lt hm0))]
    rw [htm, hend] at hval; exact Or.inr (by cases p; dsimp only at hp1 hval; rw [hp1, ← hval])
  | isFalse htm => exact Or.inl ⟨hp1, t, nat_lt_sub1_of_ne ht_lt htm, hval.symm⟩

private theorem even6R1_col_m2 {k : Nat} (hk : 3 ≤ k) :
    let m := 2 * k
    Seg (even6R1 m) (m - 2, m - 2) (m - 1, m - 3) m (fun p => p.1 = m - 2 ∧ p.2 < m) := by
  let m := 2 * k
  have hm : 6 ≤ m := nat_two_mul_ge hk
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hk1 : 1 ≤ k := Nat.le_trans (by decide) hk
  have hk2 : 2 ≤ k := Nat.le_trans (by decide) hk
  have hrunE := even6R1_step2_run hm (m - 2) (m - 2) (nat_sub_2_lt hm0)
    (fun y hy2 hyle => by
      unfold even6R1; dsimp only; rw [iteFalse0 (nat_sub_2_ne_0 hm3), iteTrue0 rfl,
        iteFalse0 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hy2)),
        iteFalse0 (Nat.ne_of_lt (Nat.lt_of_le_of_lt hyle (nat_sub_2_lt_sub_1 hm2)))])
    (k - 1) (Nat.le_of_eq (nat_two_k_sub2 hk1).symm)
  rw [show m - 2 - 2 * (k - 1) = 0 from by rw [nat_two_k_sub2 hk1, nat_sub_self]] at hrunE
  have hs1 : even6R1 m (m - 2, 0) = (m - 2, m - 3) := by
    unfold even6R1; dsimp only; rw [iteFalse0 (nat_sub_2_ne_0 hm3), iteTrue0 rfl, iteTrue0 rfl]
  have hrunO := even6R1_step2_run hm (m - 2) (m - 3) (nat_sub_lt_self (by decide) hm3)
    (fun y hy2 hyle => by
      unfold even6R1; dsimp only; rw [iteFalse0 (nat_sub_2_ne_0 hm3), iteTrue0 rfl,
        iteFalse0 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hy2)),
        iteFalse0 (Nat.ne_of_lt (Nat.lt_of_le_of_lt hyle (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2))))])
    (k - 2) (by rw [nat_two_k_sub3 hk2]; exact Nat.le_add_right _ 1)
  rw [show m - 3 - 2 * (k - 2) = 1 from by rw [nat_two_k_sub3 hk2, Nat.add_comm, nat_add_sub_cancel]] at hrunO
  have hs2 : even6R1 m (m - 2, 1) = (m - 2, m - 1) := by
    unfold even6R1; dsimp only; rw [iteFalse0 (nat_sub_2_ne_0 hm3), iteTrue0 rfl,
      iteFalse0 (by decide), iteFalse0 (Nat.ne_of_lt (nat_lt_sub_of_add_lt (Nat.lt_of_lt_of_le (by decide) hm))),
      Nat.add_comm 1 (m - 2), nat_sub_2_add_1 hm2, modSmall (nat_sub_1_lt hm0)]
  have hs3 : even6R1 m (m - 2, m - 1) = (m - 1, m - 3) := by
    unfold even6R1; dsimp only; rw [iteFalse0 (nat_sub_2_ne_0 hm3), iteTrue0 rfl, iteFalse0 (nat_sub_1_ne_0 hm2), iteTrue0 rfl]
  have htr := Seg.trans (Seg.trans (Seg.trans (Seg.trans hrunE (Seg.of_eq hs1)) hrunO) (Seg.of_eq hs2)) (Seg.of_eq hs3)
  have hlen : k - 1 + 1 + (k - 2) + 1 + 1 = m := by
    rw [nat_sub_add_cancel hk1, Nat.add_assoc k (k - 2) 1, Nat.add_assoc k (k - 2 + 1) 1,
        show k - 2 + 1 + 1 = k from by rw [Nat.add_assoc, nat_sub_add_cancel hk2],
        show k + k = 2 * k from by rw [Nat.succ_mul, Nat.one_mul]]
  refine Seg.weaken (Seg.castLen hlen htr) fun p ⟨hp1, hp2⟩ => ?_
  cases p with | mk px py =>
  dsimp only at hp1 hp2
  rcases even6R1_y_cov hk hp2 with h0 | h1 | hm1 | ⟨r, hr, hval⟩ | ⟨r, hr, hval⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inr (by rw [hp1, h0]))))
  · exact Or.inl (Or.inr (by rw [hp1, h1]))
  · exact Or.inr (by rw [hp1, hm1])
  · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hp1, r, hr, hval⟩)))
  · exact Or.inl (Or.inl (Or.inr ⟨hp1, r, hr, hval⟩))

private theorem even6R1_col_m1 {k : Nat} (hk : 3 ≤ k) :
    let m := 2 * k
    Seg (even6R1 m) (m - 1, m - 3) (0, m - 3) m (fun p => p.1 = m - 1 ∧ p.2 < m) := by
  let m := 2 * k
  have hm : 6 ≤ m := nat_two_mul_ge hk
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hk1 : 1 ≤ k := Nat.le_trans (by decide) hk
  have hk2 : 2 ≤ k := Nat.le_trans (by decide) hk
  have hrunO := even6R1_step2_run hm (m - 1) (m - 3) (nat_sub_lt_self (by decide) hm3)
    (fun y hy2 hyle => by
      unfold even6R1; dsimp only; rw [iteFalse0 (nat_sub_1_ne_0 hm2), iteFalse0 (nat_sub_1_ne_sub_2 hm2), iteTrue0 rfl,
        iteFalse0 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hy2)),
        iteFalse0 (Nat.ne_of_lt (Nat.lt_of_le_of_lt hyle (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2))))])
    (k - 2) (by rw [nat_two_k_sub3 hk2]; exact Nat.le_add_right _ 1)
  rw [show m - 3 - 2 * (k - 2) = 1 from by rw [nat_two_k_sub3 hk2, Nat.add_comm, nat_add_sub_cancel]] at hrunO
  have hs1 : even6R1 m (m - 1, 1) = (m - 1, m - 1) := by
    unfold even6R1; dsimp only; rw [iteFalse0 (nat_sub_1_ne_0 hm2), iteFalse0 (nat_sub_1_ne_sub_2 hm2), iteTrue0 rfl,
      iteFalse0 (by decide), iteFalse0 (Nat.ne_of_lt (nat_lt_sub_of_add_lt (Nat.lt_of_lt_of_le (by decide) hm))),
      Nat.add_comm 1 (m - 2), nat_sub_2_add_1 hm2, modSmall (nat_sub_1_lt hm0)]
  have hs2 : even6R1 m (m - 1, m - 1) = (m - 1, m - 2) := by
    unfold even6R1; dsimp only; rw [iteFalse0 (nat_sub_1_ne_0 hm2), iteFalse0 (nat_sub_1_ne_sub_2 hm2), iteTrue0 rfl,
      iteFalse0 (nat_sub_1_ne_0 hm2), iteTrue0 rfl]
  have hrunE := even6R1_step2_run hm (m - 1) (m - 2) (nat_sub_2_lt hm0)
    (fun y hy2 hyle => by
      unfold even6R1; dsimp only; rw [iteFalse0 (nat_sub_1_ne_0 hm2), iteFalse0 (nat_sub_1_ne_sub_2 hm2), iteTrue0 rfl,
        iteFalse0 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hy2)),
        iteFalse0 (Nat.ne_of_lt (Nat.lt_of_le_of_lt hyle (nat_sub_2_lt_sub_1 hm2)))])
    (k - 1) (Nat.le_of_eq (nat_two_k_sub2 hk1).symm)
  rw [show m - 2 - 2 * (k - 1) = 0 from by rw [nat_two_k_sub2 hk1, nat_sub_self]] at hrunE
  have hs3 : even6R1 m (m - 1, 0) = (0, m - 3) := by
    unfold even6R1; dsimp only; rw [iteFalse0 (nat_sub_1_ne_0 hm2), iteFalse0 (nat_sub_1_ne_sub_2 hm2), iteTrue0 rfl, iteTrue0 rfl]
  have htr := Seg.trans (Seg.trans (Seg.trans (Seg.trans hrunO (Seg.of_eq hs1)) (Seg.of_eq hs2)) hrunE) (Seg.of_eq hs3)
  have hlen : k - 2 + 1 + 1 + (k - 1) + 1 = m := by
    rw [show k - 2 + 1 + 1 = k from by rw [Nat.add_assoc, nat_sub_add_cancel hk2],
        Nat.add_assoc k (k - 1) 1, nat_sub_add_cancel hk1, show k + k = 2 * k from by rw [Nat.succ_mul, Nat.one_mul]]
  refine Seg.weaken (Seg.castLen hlen htr) fun p ⟨hp1, hp2⟩ => ?_
  cases p with | mk px py =>
  dsimp only at hp1 hp2
  rcases even6R1_y_cov hk hp2 with h0 | h1 | hm1 | ⟨r, hr, hval⟩ | ⟨r, hr, hval⟩
  · exact Or.inr (by rw [hp1, h0])
  · exact Or.inl (Or.inl (Or.inl (Or.inr (by rw [hp1, h1]))))
  · exact Or.inl (Or.inl (Or.inr (by rw [hp1, hm1])))
  · exact Or.inl (Or.inr ⟨hp1, r, hr, hval⟩)
  · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hp1, r, hr, hval⟩)))

private theorem even6R1_seg {k : Nat} (hk : 3 ≤ k) :
    Seg (even6R1 (2 * k)) (0, 2 * k - 3) (0, 2 * k - 3) ((2 * k) * (2 * k)) (InSq (2 * k)) := by
  let m := 2 * k
  have hm : 6 ≤ m := nat_two_mul_ge hk
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  let pm (r : Nat) : Nat × Nat := if r = m - 3 then (m - 2, m - 2) else (r + 1, m - 3 - (r + 1))
  have hchM := Seg.chain pm m (fun r p => p.1 = r + 1 ∧ p.2 < m) (m - 3) (fun r hr => by
    have hpm_r : pm r = (r + 1, m - 3 - (r + 1)) := by unfold pm; rw [iteFalse0 (Nat.ne_of_lt hr)]
    have hcol := even6R1_col_mid hm (Nat.zero_lt_succ r) hr
    rw [hpm_r]
    cases Nat.decEq (r + 1) (m - 3) with
    | isTrue h => rw [iteTrue0 h] at hcol; unfold pm; rw [iteTrue0 h]; exact hcol
    | isFalse h => rw [iteFalse0 h] at hcol; unfold pm; rw [iteFalse0 h]; exact hcol)
  have hpm0 : pm 0 = (1, m - 4) := by
    unfold pm
    have hne : 0 ≠ m - 3 := Nat.ne_of_lt (nat_le_sub_of_add_le (by rw [Nat.add_comm]; exact Nat.le_trans (by decide) hm))
    rw [iteFalse0 hne, Nat.zero_add]
    have : m - 3 - 1 = m - 4 := nat_sub_eq_of_eq_add (nat_sub_k_add (a := 3) (b := 1) (Nat.le_trans (by decide) hm)).symm
    rw [this]
  have hpm_end : pm (m - 3) = (m - 2, m - 2) := by unfold pm; rw [iteTrue0 rfl]
  rw [hpm0, hpm_end] at hchM
  have htr := Seg.trans (Seg.trans (Seg.trans (even6R1_col0 hk) hchM) (even6R1_col_m2 hk)) (even6R1_col_m1 hk)
  have hlen : m + (m - 3) * m + m + m = m * m := by
    have h1 : m + (m - 3) * m + m + m = (1 + (m - 3) + 1 + 1) * m := by
      rw [nat_add_mul, nat_add_mul, nat_add_mul, Nat.one_mul]
    rw [h1, Nat.add_comm 1 (m - 3), Nat.add_assoc (m - 3) 1 1, Nat.add_assoc (m - 3) 2 1, nat_sub_add_cancel hm3]
  refine Seg.weaken (Seg.castLen hlen htr) fun p hp => ?_
  cases Nat.decEq p.1 0 with
  | isTrue h0 => exact Or.inl (Or.inl (Or.inl ⟨h0, hp.2⟩))
  | isFalse h0 =>
    cases Nat.decEq p.1 (m - 2) with
    | isTrue h2 => exact Or.inl (Or.inr ⟨h2, hp.2⟩)
    | isFalse h2 =>
      cases Nat.decEq p.1 (m - 1) with
      | isTrue h1 => exact Or.inr ⟨h1, hp.2⟩
      | isFalse h1 =>
        have hlt2 : p.1 < m - 2 := Nat.lt_of_le_of_ne (nat_le_sub_of_lt_sub (nat_lt_sub1_of_ne hp.1 h1) hm2) h2
        have hle3 : p.1 ≤ m - 3 := nat_le_sub_of_lt_sub hlt2 hm3
        have hpos : 0 < p.1 := nat_pos_of_ne_zero h0
        exact Or.inl (Or.inl (Or.inr ⟨p.1 - 1, nat_sub_lt_of_lt hpos (by rw [Nat.add_comm]; exact Nat.lt_of_le_of_lt hle3 (Nat.lt_succ_self _)),
          (nat_sub_add_cancel hpos).symm, hp.2⟩))


/-! ### Even Return-Map Cycle Segment: Color 2 (`m = 2k ≥ 8`) & Complete Even Theorem -/

private theorem nat_sub_lt_sub_of_gt {m a b : Nat} (hab : b < a) (ha : a ≤ m) : m - a < m - b := by
  have h1 : m - a + a = m - b + b := (nat_sub_add_cancel ha).trans (nat_sub_add_cancel (Nat.le_trans (Nat.le_of_lt hab) ha)).symm
  have h2 : m - a + b < m - b + b := by rw [← h1]; exact nat_add_lt_add_left hab (m - a)
  have h3 : m - a + 1 + b ≤ m - b + b := by
    rw [Nat.add_assoc, Nat.add_comm 1 b, ← Nat.add_assoc]; exact h2
  exact nat_le_of_add_le_add_right h3

private theorem nat_lt_of_add_lt_add_left {k a b : Nat} (h : k + a < k + b) : a < b :=
  nat_le_of_add_le_add_left (a := k) (b := a + 1) (c := b) (by rw [← Nat.add_assoc]; exact h)

private theorem add_swap_r (a b c : Nat) : a + b + c = a + c + b := by
  rw [Nat.add_assoc, Nat.add_comm b c, ← Nat.add_assoc]

private theorem even6R2_bulk {m i j : Nat} (hm : 8 ≤ m) (hi : i < m - 3) (hj : j ≤ m - 3)
    (hdiag : i + j ≠ m - 1) : even6R2 m (i, j) = (i + 1, j) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hi_ne2 : i ≠ m - 2 := Nat.ne_of_lt (Nat.lt_trans hi (nat_sub_3_lt_sub_2 hm3))
  have hi_ne1 : i ≠ m - 1 := Nat.ne_of_lt (Nat.lt_trans hi (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2)))
  have hj_ne1 : j ≠ m - 1 := Nat.ne_of_lt (Nat.lt_of_le_of_lt hj (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2)))
  have hj_ne2 : j ≠ m - 2 := Nat.ne_of_lt (Nat.lt_of_le_of_lt hj (nat_sub_3_lt_sub_2 hm3))
  have hi_lt : i < m := Nat.lt_trans hi (nat_sub_lt_self (by decide) hm3)
  have hi1_ne2 : i + 1 ≠ m - 2 := by
    intro h; have h1 : m - 3 + 1 = m - 2 := nat_sub_k_add (a := 2) (b := 1) hm3
    exact Nat.ne_of_lt hi (Nat.succ.inj (h.trans h1.symm))
  have hv2 : even6V2_c2 m (i, j) = (i + 1, j) := by
    unfold even6V2_c2; dsimp only
    rw [iteFalse0 (fun h => hdiag h.2.2), iteFalse0 (fun h => h.elim (fun h' => hi_ne2 h'.1) hi_ne1),
        iteFalse0 hj_ne1, inc_mod_of_ne hi_lt hi_ne1]
  unfold even6R2; rw [hv2]; unfold even6Tail_c2; dsimp only
  rw [iteFalse0 hi1_ne2, iteFalse0 hj_ne2, iteFalse0 Nat.noConfusion]

private theorem even6R2_diag {m i j : Nat} (hm : 8 ≤ m) (hj2 : 2 ≤ j) (hj4 : j ≤ m - 4)
    (hdiag : i + j = m - 1) : even6R2 m (i, j) = (i, j + 1) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hm4 : 4 ≤ m := Nat.le_trans (by decide) hm
  have hi_ge3 : 3 ≤ i := by
    have h1 : 3 + (m - 4) = m - 1 := by rw [Nat.add_comm]; exact nat_sub_k_add (a := 1) (b := 3) hm4
    have h2 : 3 + j ≤ i + j := by rw [hdiag, ← h1]; exact nat_add_le_add_left hj4 3
    exact nat_le_of_add_le_add_right h2
  have hi_le3 : i ≤ m - 3 := by
    have h1 : m - 3 + 2 = m - 1 := nat_sub_3_add_2 hm3
    have h2 : i + 2 ≤ m - 3 + 2 := by rw [h1, ← hdiag]; exact nat_add_le_add_left hj2 i
    exact nat_le_of_add_le_add_right h2
  have hj_lt1 : j < m - 1 := Nat.lt_of_le_of_lt hj4 (nat_sub_lt_sub_of_gt (by decide) hm4)
  have hj1_lt2 : j + 1 < m - 2 := by
    have h1 : m - 4 + 1 = m - 3 := nat_sub_k_add (a := 3) (b := 1) hm4
    exact Nat.lt_of_le_of_lt (by rw [← h1]; exact nat_add_le_add_right hj4 1) (nat_sub_3_lt_sub_2 hm3)
  have hv2 : even6V2_c2 m (i, j) = (i, j + 1) := by
    unfold even6V2_c2; dsimp only
    rw [iteTrue0 ⟨Nat.lt_of_lt_of_le (by decide) hi_ge3, Nat.lt_of_le_of_lt hi_le3 (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2)), hdiag⟩,
        inc_mod_of_ne (Nat.lt_trans hj_lt1 (nat_sub_1_lt hm0)) (Nat.ne_of_lt hj_lt1)]
  unfold even6R2; rw [hv2]; unfold even6Tail_c2; dsimp only
  rw [iteFalse0 (Nat.ne_of_lt (Nat.lt_of_le_of_lt hi_le3 (nat_sub_3_lt_sub_2 hm3))),
      iteFalse0 (Nat.ne_of_lt hj1_lt2), iteFalse0 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hi_ge3))]

private theorem even6R2_col_m3 {m j : Nat} (hm : 8 ≤ m) (hj : j ≤ m - 4) (hj2 : j ≠ 2) :
    even6R2 m (m - 3, j) = (m - 2, j + 1) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hm4 : 4 ≤ m := Nat.le_trans (by decide) hm
  have hdiag : m - 3 + j ≠ m - 1 := fun h => hj2 (nat_add_left_cancel (h.trans (nat_sub_3_add_2 hm3).symm))
  have hj_lt1 : j < m - 1 := Nat.lt_of_le_of_lt hj (nat_sub_lt_sub_of_gt (by decide) hm4)
  have hj1_lt2 : j + 1 < m - 2 := by
    have h1 : m - 4 + 1 = m - 3 := nat_sub_k_add (a := 3) (b := 1) hm4
    exact Nat.lt_of_le_of_lt (by rw [← h1]; exact nat_add_le_add_right hj 1) (nat_sub_3_lt_sub_2 hm3)
  have hv2 : even6V2_c2 m (m - 3, j) = (m - 2, j) := by
    unfold even6V2_c2; dsimp only
    rw [iteFalse0 (fun h => hdiag h.2.2),
        iteFalse0 (fun h => h.elim (fun h' => Nat.ne_of_lt (nat_sub_3_lt_sub_2 hm3) h'.1)
          (Nat.ne_of_lt (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2)))),
        iteFalse0 (Nat.ne_of_lt hj_lt1),
        inc_mod_of_ne (nat_sub_lt_self (by decide) hm3) (Nat.ne_of_lt (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2))),
        nat_sub_k_add (a := 2) (b := 1) hm3]
  unfold even6R2; rw [hv2]; unfold even6Tail_c2; dsimp only
  rw [iteTrue0 rfl, inc_mod_of_ne (Nat.lt_trans hj_lt1 (nat_sub_1_lt hm0)) (Nat.ne_of_lt hj_lt1),
      iteFalse0 (Nat.ne_of_lt hj1_lt2), iteFalse0 (nat_sub_2_ne_0 hm3)]

private theorem even6R2_col_m2_ge2 {m j : Nat} (hm : 8 ≤ m) (hj2 : 2 ≤ j) (hj3 : j ≤ m - 3) :
    even6R2 m (m - 2, j) = (m - 1, j) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hdiag : m - 2 + j ≠ m - 1 := by
    intro h
    have h1 : m - 2 + 2 ≤ m - 2 + j := nat_add_le_add_left hj2 (m - 2)
    rw [h, nat_sub_add_cancel hm2] at h1
    exact Nat.not_le_of_gt (nat_sub_1_lt hm0) h1
  have hj_ne0 : j ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hj2)
  have hj_ne2 : j ≠ m - 2 := Nat.ne_of_lt (Nat.lt_of_le_of_lt hj3 (nat_sub_3_lt_sub_2 hm3))
  have hj_ne1 : j ≠ m - 1 := Nat.ne_of_lt (Nat.lt_of_le_of_lt hj3 (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2)))
  have hv2 : even6V2_c2 m (m - 2, j) = (m - 1, j) := by
    unfold even6V2_c2; dsimp only
    rw [iteFalse0 (fun h => hdiag h.2.2),
        iteFalse0 (fun h => h.elim (fun h' => h'.2.elim hj_ne0 hj_ne1) (nat_sub_1_ne_sub_2 hm2).symm),
        iteFalse0 hj_ne1, inc_mod_of_ne (nat_sub_2_lt hm0) (nat_sub_1_ne_sub_2 hm2).symm, nat_sub_2_add_1 hm2]
  unfold even6R2; rw [hv2]; unfold even6Tail_c2; dsimp only
  rw [iteFalse0 (nat_sub_1_ne_sub_2 hm2), iteFalse0 hj_ne2, iteFalse0 (nat_sub_1_ne_0 hm2)]

private theorem even6R2_col_m1 {m j : Nat} (hm : 8 ≤ m) (hj : j ≤ m - 4) :
    even6R2 m (m - 1, j) = (0, j + 2) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hm4 : 4 ≤ m := Nat.le_trans (by decide) hm
  have hj_lt1 : j < m - 1 := Nat.lt_of_le_of_lt hj (nat_sub_lt_sub_of_gt (by decide) hm4)
  have hj1_lt2 : j + 1 < m - 2 := by
    have h1 : m - 4 + 1 = m - 3 := nat_sub_k_add (a := 3) (b := 1) hm4
    exact Nat.lt_of_le_of_lt (by rw [← h1]; exact nat_add_le_add_right hj 1) (nat_sub_3_lt_sub_2 hm3)
  have hv2 : even6V2_c2 m (m - 1, j) = (0, j + 1) := by
    unfold even6V2_c2; dsimp only
    rw [iteFalse0 (fun h => Nat.lt_irrefl _ h.2.1), iteTrue0 (Or.inr rfl),
        inc_mod_top hm0, inc_mod_of_ne (Nat.lt_trans hj_lt1 (nat_sub_1_lt hm0)) (Nat.ne_of_lt hj_lt1)]
  unfold even6R2; rw [hv2]; unfold even6Tail_c2; dsimp only
  rw [iteFalse0 (nat_sub_2_ne_0 hm3).symm, iteFalse0 (Nat.ne_of_lt hj1_lt2), iteTrue0 rfl,
      inc_mod_of_ne (Nat.lt_trans hj1_lt2 (nat_sub_2_lt hm0)) (Nat.ne_of_lt (Nat.lt_trans hj1_lt2 (nat_sub_2_lt_sub_1 hm2)))]

private theorem even6R2_row_m2_step2 {m i : Nat} (hm : 8 ≤ m) (hi : i < m - 3) (hi1 : i ≠ 1) :
    even6R2 m (i, m - 2) = (i + 2, m - 2) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hdiag : i + (m - 2) ≠ m - 1 := fun h => hi1 (nat_add_right_cancel (h.trans (by rw [Nat.add_comm 1 (m - 2)]; exact (nat_sub_2_add_1 hm2).symm)))
  have hi_ne2 : i ≠ m - 2 := Nat.ne_of_lt (Nat.lt_trans hi (nat_sub_3_lt_sub_2 hm3))
  have hi_ne1 : i ≠ m - 1 := Nat.ne_of_lt (Nat.lt_trans hi (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2)))
  have hi1_lt2 : i + 1 < m - 2 := by rw [← nat_sub_k_add (a := 2) (b := 1) hm3]; exact nat_add_lt_add_right hi 1
  have hv2 : even6V2_c2 m (i, m - 2) = (i + 1, m - 2) := by
    unfold even6V2_c2; dsimp only
    rw [iteFalse0 (fun h => hdiag h.2.2), iteFalse0 (fun h => h.elim (fun h' => hi_ne2 h'.1) hi_ne1),
        iteFalse0 (nat_sub_1_ne_sub_2 hm2).symm, inc_mod_of_ne (Nat.lt_trans hi (nat_sub_lt_self (by decide) hm3)) hi_ne1]
  unfold even6R2; rw [hv2]; unfold even6Tail_c2; dsimp only
  rw [iteFalse0 (Nat.ne_of_lt hi1_lt2), iteTrue0 rfl,
      inc_mod_of_ne (Nat.lt_trans hi1_lt2 (nat_sub_2_lt hm0)) (Nat.ne_of_lt (Nat.lt_trans hi1_lt2 (nat_sub_2_lt_sub_1 hm2))),
      iteFalse0 Nat.noConfusion]

private theorem even6R2_row_m1_step2 {m i : Nat} (hm : 8 ≤ m) (hi : i < m - 2) (hi4 : i ≠ m - 4) :
    even6R2 m (i, m - 1) = (i + 2, m - 1) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hm4 : 4 ≤ m := Nat.le_trans (by decide) hm
  have hdiag : ¬ (0 < i ∧ i < m - 1 ∧ i + (m - 1) = m - 1) := by
    rintro ⟨h0, _, heq⟩
    have : i = 0 := nat_add_right_cancel (by rw [Nat.zero_add]; exact heq)
    rw [this] at h0; exact Nat.lt_irrefl 0 h0
  have hi2_lt : i + 2 < m := by
    have := nat_add_lt_add_right hi 2; rw [nat_sub_add_cancel hm2] at this; exact this
  have hi2_ne2 : i + 2 ≠ m - 2 := fun h => hi4 (nat_add_right_cancel (h.trans (nat_sub_k_add (a := 2) (b := 2) hm4).symm))
  have hv2 : even6V2_c2 m (i, m - 1) = (i + 2, m - 1) := by
    unfold even6V2_c2; dsimp only
    rw [iteFalse0 hdiag, iteFalse0 (fun h => h.elim (fun h' => Nat.ne_of_lt hi h'.1) (Nat.ne_of_lt (Nat.lt_trans hi (nat_sub_2_lt_sub_1 hm2)))),
        iteTrue0 rfl, modSmall hi2_lt]
  unfold even6R2; rw [hv2]; unfold even6Tail_c2; dsimp only
  rw [iteFalse0 hi2_ne2, iteFalse0 (nat_sub_1_ne_sub_2 hm2), iteFalse0 Nat.noConfusion]

private theorem even6R2_horiz_run {m : Nat} (hm : 8 ≤ m) (j i0 : Nat) (hj : j ≤ m - 3) :
    ∀ n : Nat, i0 + n ≤ m - 3 → (∀ t, t < n → i0 + t + j ≠ m - 1) →
      Seg (even6R2 m) (i0, j) (i0 + n, j) n (fun p => p.2 = j ∧ i0 ≤ p.1 ∧ p.1 < i0 + n) := by
  intro n; induction n with
  | zero => intro _ _; exact ⟨by rw [Nat.add_zero]; rfl, fun _ ⟨_, h1, h2⟩ => False.elim (Nat.not_lt_zero _ (nat_sub_lt_of_lt h1 (by rw [Nat.add_zero] at h2; rw [Nat.add_zero]; exact h2)))⟩
  | succ n ih =>
    intro hn hnd
    have hlt3 : i0 + n < m - 3 := hn
    have hprev := ih (Nat.le_of_lt hlt3) (fun t ht => hnd t (Nat.lt_succ_of_lt ht))
    have hst := even6R2_bulk hm hlt3 hj (hnd n (Nat.lt_succ_self n))
    have h1 : Seg (even6R2 m) (i0 + n, j) (i0 + (n + 1), j) 1 (fun p => p = (i0 + n, j)) := by
      rw [← Nat.add_assoc]; exact Seg.of_eq hst
    refine Seg.weaken (Seg.trans hprev h1) fun p ⟨hpj, hp1, hp2⟩ => ?_
    cases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ (by rw [← Nat.add_assoc] at hp2; exact hp2)) with
    | inl he => exact Or.inr (by cases p; dsimp only at hpj he; rw [he, hpj])
    | inr hlt => exact Or.inl ⟨hpj, hp1, hlt⟩

/-- Exact visited set of the `j`-th Color-2 section hop `(0, j) → (0, j')` for even `m = 2k ≥ 8`. -/
private def hop2Cov (m j : Nat) (p : Nat × Nat) : Prop :=
  if j = 0 then (p.2 = 0 ∧ p.1 < m - 2) ∨ p = (m - 2, 1) ∨ p = (m - 2, 3) ∨ p = (m - 1, 3)
  else if j = 1 then (p.2 = 1 ∧ p.1 < m - 2) ∨ p = (m - 2, 2) ∨ p = (m - 1, 2)
  else if j ≤ m - 6 then
    (p.2 = j ∧ p.1 ≤ m - 1 - j) ∨ (p.2 = j + 1 ∧ m - 1 - j ≤ p.1 ∧ p.1 < m - 2) ∨
    p = (m - 2, j + 2) ∨ p = (m - 1, j + 2)
  else if j = m - 5 then
    (p.2 = m - 5 ∧ p.1 ≤ 4) ∨ (p.2 = m - 4 ∧ 4 ≤ p.1 ∧ p.1 < m - 2) ∨
    p = (m - 2, m - 3) ∨ p = (m - 1, m - 3) ∨ p = (1, m - 2) ∨
    (p.2 = m - 1 ∧ ∃ r, 2 * r + 1 < m ∧ p.1 = 2 * r + 1)
  else if j = m - 4 then
    (p.2 = m - 4 ∧ p.1 ≤ 3) ∨ (p.2 = m - 3 ∧ 3 ≤ p.1 ∧ p.1 < m - 2) ∨ p = (m - 1, m - 2)
  else if j = m - 3 then
    (p.2 = m - 3 ∧ p.1 ≤ 2) ∨ (p.2 = m - 2 ∧ ∃ r, 2 * r + 3 < m - 2 ∧ p.1 = 2 * r + 3) ∨
    p = (m - 2, m - 1) ∨ p = (m - 1, 0)
  else if j = m - 2 then
    p.2 = m - 2 ∧ ∃ r, 2 * r < m ∧ p.1 = 2 * r
  else
    (p.2 = m - 1 ∧ ∃ r, 2 * r < m - 2 ∧ p.1 = 2 * r) ∨ p = (m - 2, 0) ∨ p = (m - 1, 1)

private theorem hop2Cov_0_eq (m : Nat) (p : Nat × Nat) :
    hop2Cov m 0 p = ((p.2 = 0 ∧ p.1 < m - 2) ∨ p = (m - 2, 1) ∨ p = (m - 2, 3) ∨ p = (m - 1, 3)) := by
  unfold hop2Cov; rw [iteTrue0 rfl]

private theorem hop2Cov_1_eq (m : Nat) (p : Nat × Nat) :
    hop2Cov m 1 p = ((p.2 = 1 ∧ p.1 < m - 2) ∨ p = (m - 2, 2) ∨ p = (m - 1, 2)) := by
  unfold hop2Cov; rw [iteFalse0 (by decide), iteTrue0 rfl]

private theorem hop2Cov_mid_eq {m j : Nat} (hj2 : 2 ≤ j) (hj6 : j ≤ m - 6) (p : Nat × Nat) :
    hop2Cov m j p = ((p.2 = j ∧ p.1 ≤ m - 1 - j) ∨ (p.2 = j + 1 ∧ m - 1 - j ≤ p.1 ∧ p.1 < m - 2) ∨
      p = (m - 2, j + 2) ∨ p = (m - 1, j + 2)) := by
  unfold hop2Cov
  rw [iteFalse0 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hj2)),
      iteFalse0 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hj2)), iteTrue0 hj6]

private theorem hop2Cov_m5_eq {m : Nat} (hm : 8 ≤ m) (p : Nat × Nat) :
    hop2Cov m (m - 5) p = ((p.2 = m - 5 ∧ p.1 ≤ 4) ∨ (p.2 = m - 4 ∧ 4 ≤ p.1 ∧ p.1 < m - 2) ∨
      p = (m - 2, m - 3) ∨ p = (m - 1, m - 3) ∨ p = (1, m - 2) ∨
      (p.2 = m - 1 ∧ ∃ r, 2 * r + 1 < m ∧ p.1 = 2 * r + 1)) := by
  unfold hop2Cov
  rw [iteFalse0 (Nat.ne_of_gt (nat_le_sub_of_add_le (Nat.le_trans (by decide) hm))),
      iteFalse0 (Nat.ne_of_gt (nat_lt_sub_of_add_lt (Nat.lt_of_lt_of_le (by decide) hm))),
      iteFalse0 (Nat.not_le_of_gt (nat_sub_lt_sub_of_gt (by decide) (Nat.le_trans (by decide) hm))), iteTrue0 rfl]

private theorem hop2Cov_m4_eq {m : Nat} (hm : 8 ≤ m) (p : Nat × Nat) :
    hop2Cov m (m - 4) p = ((p.2 = m - 4 ∧ p.1 ≤ 3) ∨ (p.2 = m - 3 ∧ 3 ≤ p.1 ∧ p.1 < m - 2) ∨ p = (m - 1, m - 2)) := by
  unfold hop2Cov
  rw [iteFalse0 (Nat.ne_of_gt (nat_le_sub_of_add_le (Nat.le_trans (by decide) hm))),
      iteFalse0 (Nat.ne_of_gt (nat_lt_sub_of_add_lt (Nat.lt_of_lt_of_le (by decide) hm))),
      iteFalse0 (Nat.not_le_of_gt (nat_sub_lt_sub_of_gt (by decide) (Nat.le_trans (by decide) hm))),
      iteFalse0 (Nat.ne_of_gt (nat_sub_lt_sub_of_gt (by decide) (Nat.le_trans (by decide) hm))), iteTrue0 rfl]

private theorem hop2Cov_m3_eq {m : Nat} (hm : 8 ≤ m) (p : Nat × Nat) :
    hop2Cov m (m - 3) p = ((p.2 = m - 3 ∧ p.1 ≤ 2) ∨ (p.2 = m - 2 ∧ ∃ r, 2 * r + 3 < m - 2 ∧ p.1 = 2 * r + 3) ∨
      p = (m - 2, m - 1) ∨ p = (m - 1, 0)) := by
  unfold hop2Cov
  rw [iteFalse0 (Nat.ne_of_gt (nat_le_sub_of_add_le (Nat.le_trans (by decide) hm))),
      iteFalse0 (Nat.ne_of_gt (nat_lt_sub_of_add_lt (Nat.lt_of_lt_of_le (by decide) hm))),
      iteFalse0 (Nat.not_le_of_gt (nat_sub_lt_sub_of_gt (by decide) (Nat.le_trans (by decide) hm))),
      iteFalse0 (Nat.ne_of_gt (nat_sub_lt_sub_of_gt (by decide) (Nat.le_trans (by decide) hm))),
      iteFalse0 (Nat.ne_of_gt (nat_sub_lt_sub_of_gt (by decide) (Nat.le_trans (by decide) hm))), iteTrue0 rfl]

private theorem hop2Cov_m2_eq {m : Nat} (hm : 8 ≤ m) (p : Nat × Nat) :
    hop2Cov m (m - 2) p = (p.2 = m - 2 ∧ ∃ r, 2 * r < m ∧ p.1 = 2 * r) := by
  unfold hop2Cov
  rw [iteFalse0 (nat_sub_2_ne_0 (Nat.le_trans (by decide) hm)),
      iteFalse0 (Nat.ne_of_gt (nat_lt_sub_of_add_lt (Nat.lt_of_lt_of_le (by decide) hm))),
      iteFalse0 (Nat.not_le_of_gt (nat_sub_lt_sub_of_gt (by decide) (Nat.le_trans (by decide) hm))),
      iteFalse0 (Nat.ne_of_gt (nat_sub_lt_sub_of_gt (by decide) (Nat.le_trans (by decide) hm))),
      iteFalse0 (Nat.ne_of_gt (nat_sub_lt_sub_of_gt (by decide) (Nat.le_trans (by decide) hm))),
      iteFalse0 (Nat.ne_of_gt (nat_sub_3_lt_sub_2 (Nat.le_trans (by decide) hm))), iteTrue0 rfl]

private theorem hop2Cov_m1_eq {m : Nat} (hm : 8 ≤ m) (p : Nat × Nat) :
    hop2Cov m (m - 1) p = ((p.2 = m - 1 ∧ ∃ r, 2 * r < m - 2 ∧ p.1 = 2 * r) ∨ p = (m - 2, 0) ∨ p = (m - 1, 1)) := by
  unfold hop2Cov
  rw [iteFalse0 (nat_sub_1_ne_0 (Nat.le_trans (by decide) hm)),
      iteFalse0 (Nat.ne_of_gt (nat_lt_sub_of_add_lt (Nat.lt_of_lt_of_le (by decide) hm))),
      iteFalse0 (Nat.not_le_of_gt (nat_sub_lt_sub_of_gt (by decide) (Nat.le_trans (by decide) hm))),
      iteFalse0 (Nat.ne_of_gt (nat_sub_lt_sub_of_gt (by decide) (Nat.le_trans (by decide) hm))),
      iteFalse0 (Nat.ne_of_gt (nat_sub_lt_sub_of_gt (by decide) (Nat.le_trans (by decide) hm))),
      iteFalse0 (Nat.ne_of_gt (Nat.lt_trans (nat_sub_3_lt_sub_2 (Nat.le_trans (by decide) hm))
        (nat_sub_2_lt_sub_1 (Nat.le_trans (by decide) hm)))),
      iteFalse0 (nat_sub_1_ne_sub_2 (Nat.le_trans (by decide) hm))]

private theorem seg_step2_inc {f : Nat × Nat → Nat × Nat} (row x0 : Nat) :
    ∀ n : Nat, (∀ t, t < n → f (x0 + 2 * t, row) = (x0 + 2 * t + 2, row)) →
      Seg f (x0, row) (x0 + 2 * n, row) n (fun p => p.2 = row ∧ ∃ r, r < n ∧ p.1 = x0 + 2 * r)
  | 0, _ => ⟨by rw [Nat.mul_zero, Nat.add_zero]; rfl, fun _ ⟨_, _, h, _⟩ => False.elim (Nat.not_lt_zero _ h)⟩
  | n + 1, hstep => by
    have hprev := seg_step2_inc row x0 n (fun t ht => hstep t (Nat.lt_succ_of_lt ht))
    have hcur := hstep n (Nat.lt_succ_self n)
    rw [show x0 + 2 * n + 2 = x0 + 2 * (n + 1) from by rw [Nat.mul_succ, Nat.add_assoc]] at hcur
    refine Seg.weaken (Seg.trans hprev (Seg.of_eq hcur)) fun p ⟨hp2, r, hr, hpr⟩ => ?_
    cases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hr) with
    | inl he => exact Or.inr (by cases p; dsimp only at hp2 hpr; rw [hpr, he, hp2])
    | inr hlt => exact Or.inl ⟨hp2, r, hlt, hpr⟩

private theorem nat_even_ne_odd {a b : Nat} : 2 * a ≠ 2 * b + 1 := by
  intro h
  have hmod := congrArg (· % 2) h
  rw [Nat.mul_comm 2 a, mod_mul_zero a 2 (by decide), Nat.mul_comm 2 b, mod_mul_add b 1 2 (by decide)] at hmod
  exact Nat.noConfusion hmod

private theorem even6R2_pt_m1_m3 {m : Nat} (hm : 8 ≤ m) : even6R2 m (m - 1, m - 3) = (1, m - 2) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hv2 : even6V2_c2 m (m - 1, m - 3) = (0, m - 2) := by
    unfold even6V2_c2; dsimp only
    rw [iteFalse0 (fun h => Nat.lt_irrefl _ h.2.1), iteTrue0 (Or.inr rfl), inc_mod_top hm0,
        inc_mod_of_ne (nat_sub_lt_self (by decide) hm3) (Nat.ne_of_lt (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2))),
        nat_sub_k_add (a := 2) (b := 1) hm3]
  unfold even6R2; rw [hv2]; unfold even6Tail_c2; dsimp only
  rw [iteFalse0 (nat_sub_2_ne_0 hm3).symm, iteTrue0 rfl, Nat.zero_add,
      modSmall (Nat.lt_of_lt_of_le (by decide) hm), iteFalse0 (by decide)]

private theorem even6R2_pt_1_m2 {m : Nat} (hm : 8 ≤ m) : even6R2 m (1, m - 2) = (1, m - 1) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have h1_lt2 : 1 < m - 2 := nat_lt_sub_of_add_lt (Nat.lt_of_lt_of_le (by decide : 1 + 2 < 8) hm)
  have hv2 : even6V2_c2 m (1, m - 2) = (1, m - 1) := by
    unfold even6V2_c2; dsimp only
    rw [iteTrue0 ⟨by decide, Nat.lt_trans h1_lt2 (nat_sub_2_lt_sub_1 hm2), by rw [Nat.add_comm]; exact nat_sub_2_add_1 hm2⟩,
        inc_mod_of_ne (nat_sub_2_lt hm0) (nat_sub_1_ne_sub_2 hm2).symm, nat_sub_2_add_1 hm2]
  unfold even6R2; rw [hv2]; unfold even6Tail_c2; dsimp only
  rw [iteFalse0 (Nat.ne_of_lt h1_lt2), iteFalse0 (nat_sub_1_ne_sub_2 hm2), iteFalse0 (by decide : (1 : Nat) ≠ 0)]

private theorem even6R2_pt_m1_m1 {m : Nat} (hm : 8 ≤ m) : even6R2 m (m - 1, m - 1) = (0, 1) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hv2 : even6V2_c2 m (m - 1, m - 1) = (0, 0) := by
    unfold even6V2_c2; dsimp only; rw [iteFalse0 (fun h => Nat.lt_irrefl _ h.2.1), iteTrue0 (Or.inr rfl), inc_mod_top hm0]
  unfold even6R2; rw [hv2]; unfold even6Tail_c2; dsimp only
  rw [iteFalse0 (nat_sub_2_ne_0 hm3).symm, iteFalse0 (nat_sub_2_ne_0 hm3).symm, iteTrue0 rfl, modSmall (Nat.lt_of_lt_of_le (by decide) hm)]

private theorem even6R2_pt_m3_m3 {m : Nat} (hm : 8 ≤ m) : even6R2 m (m - 3, m - 3) = (m - 1, m - 2) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hv2 : even6V2_c2 m (m - 3, m - 3) = (m - 2, m - 3) := by
    have hdiag : m - 3 + (m - 3) ≠ m - 1 := by
      intro h; have h1 : m - 3 + 3 ≤ m - 3 + (m - 3) := nat_add_le_add_left (nat_le_sub_of_add_le (Nat.le_trans (by decide) hm)) _
      rw [h, nat_sub_add_cancel hm3] at h1; exact Nat.not_le_of_gt (nat_sub_1_lt hm0) h1
    unfold even6V2_c2; dsimp only
    rw [iteFalse0 (fun h => hdiag h.2.2),
        iteFalse0 (fun h => h.elim (fun h' => Nat.ne_of_lt (nat_sub_3_lt_sub_2 hm3) h'.1)
          (Nat.ne_of_lt (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2)))),
        iteFalse0 (Nat.ne_of_lt (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2))),
        inc_mod_of_ne (nat_sub_lt_self (by decide) hm3) (Nat.ne_of_lt (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2))),
        nat_sub_k_add (a := 2) (b := 1) hm3]
  unfold even6R2; rw [hv2]; unfold even6Tail_c2; dsimp only
  rw [iteTrue0 rfl, inc_mod_of_ne (nat_sub_lt_self (by decide) hm3) (Nat.ne_of_lt (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2))),
      nat_sub_k_add (a := 2) (b := 1) hm3, iteTrue0 rfl,
      inc_mod_of_ne (nat_sub_2_lt hm0) (nat_sub_1_ne_sub_2 hm2).symm, nat_sub_2_add_1 hm2, iteFalse0 (nat_sub_1_ne_0 hm2)]

private theorem even6R2_pt_m1_m2 {m : Nat} (hm : 8 ≤ m) : even6R2 m (m - 1, m - 2) = (0, 0) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hv2 : even6V2_c2 m (m - 1, m - 2) = (0, m - 1) := by
    unfold even6V2_c2; dsimp only
    rw [iteFalse0 (fun h => Nat.lt_irrefl _ h.2.1), iteTrue0 (Or.inr rfl), inc_mod_top hm0,
        inc_mod_of_ne (nat_sub_2_lt hm0) (nat_sub_1_ne_sub_2 hm2).symm, nat_sub_2_add_1 hm2]
  unfold even6R2; rw [hv2]; unfold even6Tail_c2; dsimp only
  rw [iteFalse0 (nat_sub_2_ne_0 hm3).symm, iteFalse0 (nat_sub_1_ne_sub_2 hm2), iteTrue0 rfl, inc_mod_top hm0]

private theorem even6R2_pt_2_m3 {m : Nat} (hm : 8 ≤ m) : even6R2 m (2, m - 3) = (3, m - 2) := by
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have h2_lt2 : 2 < m - 2 := nat_lt_sub_of_add_lt (Nat.lt_of_lt_of_le (by decide : 2 + 2 < 8) hm)
  have hv2 : even6V2_c2 m (2, m - 3) = (2, m - 2) := by
    unfold even6V2_c2; dsimp only
    rw [iteTrue0 ⟨by decide, Nat.lt_trans h2_lt2 (nat_sub_2_lt_sub_1 hm2), by rw [Nat.add_comm]; exact nat_sub_3_add_2 hm3⟩,
        inc_mod_of_ne (nat_sub_lt_self (by decide) hm3) (Nat.ne_of_lt (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2))),
        nat_sub_k_add (a := 2) (b := 1) hm3]
  unfold even6R2; rw [hv2]; unfold even6Tail_c2; dsimp only
  rw [iteFalse0 (Nat.ne_of_lt h2_lt2), iteTrue0 rfl, modSmall (Nat.lt_of_lt_of_le (by decide : 2 + 1 < 8) hm),
      iteFalse0 (by decide : (3 : Nat) ≠ 0)]

private theorem even6R2_pt_m3_m2 {m : Nat} (hm : 8 ≤ m) : even6R2 m (m - 3, m - 2) = (m - 2, m - 1) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hv2 : even6V2_c2 m (m - 3, m - 2) = (m - 2, m - 2) := by
    have hdiag : m - 3 + (m - 2) ≠ m - 1 := by
      intro h; have h1 : m - 3 + 3 ≤ m - 3 + (m - 2) := nat_add_le_add_left (nat_le_sub_of_add_le (Nat.le_trans (by decide) hm)) _
      rw [h, nat_sub_add_cancel hm3] at h1; exact Nat.not_le_of_gt (nat_sub_1_lt hm0) h1
    unfold even6V2_c2; dsimp only
    rw [iteFalse0 (fun h => hdiag h.2.2),
        iteFalse0 (fun h => h.elim (fun h' => Nat.ne_of_lt (nat_sub_3_lt_sub_2 hm3) h'.1)
          (Nat.ne_of_lt (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2)))),
        iteFalse0 (nat_sub_1_ne_sub_2 hm2).symm,
        inc_mod_of_ne (nat_sub_lt_self (by decide) hm3) (Nat.ne_of_lt (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2))),
        nat_sub_k_add (a := 2) (b := 1) hm3]
  unfold even6R2; rw [hv2]; unfold even6Tail_c2; dsimp only
  rw [iteTrue0 rfl, inc_mod_of_ne (nat_sub_2_lt hm0) (nat_sub_1_ne_sub_2 hm2).symm, nat_sub_2_add_1 hm2,
      iteFalse0 (nat_sub_1_ne_sub_2 hm2), iteFalse0 (nat_sub_2_ne_0 hm3)]

private theorem even6R2_pt_m2_m1 {m : Nat} (hm : 8 ≤ m) : even6R2 m (m - 2, m - 1) = (m - 1, 0) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hv2 : even6V2_c2 m (m - 2, m - 1) = (m - 1, 0) := by
    have hdiag : ¬ (0 < m - 2 ∧ m - 2 < m - 1 ∧ m - 2 + (m - 1) = m - 1) := by
      rintro ⟨_, _, h⟩; exact nat_sub_2_ne_0 hm3 (nat_add_right_cancel (by rw [Nat.zero_add]; exact h))
    unfold even6V2_c2; dsimp only
    rw [iteFalse0 hdiag, iteTrue0 (Or.inl ⟨rfl, Or.inr rfl⟩),
        inc_mod_of_ne (nat_sub_2_lt hm0) (nat_sub_1_ne_sub_2 hm2).symm, nat_sub_2_add_1 hm2, inc_mod_top hm0]
  unfold even6R2; rw [hv2]; unfold even6Tail_c2; dsimp only
  rw [iteFalse0 (nat_sub_1_ne_sub_2 hm2), iteFalse0 (nat_sub_2_ne_0 hm3).symm, iteFalse0 (nat_sub_1_ne_0 hm2)]

private theorem even6R2_pt_m2_m2 {m : Nat} (hm : 8 ≤ m) : even6R2 m (m - 2, m - 2) = (0, m - 1) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hv2 : even6V2_c2 m (m - 2, m - 2) = (m - 1, m - 2) := by
    have hdiag : m - 2 + (m - 2) ≠ m - 1 := by
      intro h; have h1 : m - 2 + 2 ≤ m - 2 + (m - 2) := nat_add_le_add_left (nat_le_sub_of_add_le (Nat.le_trans (by decide) hm)) _
      rw [h, nat_sub_add_cancel hm2] at h1; exact Nat.not_le_of_gt (nat_sub_1_lt hm0) h1
    unfold even6V2_c2; dsimp only
    rw [iteFalse0 (fun h => hdiag h.2.2),
        iteFalse0 (fun h => h.elim (fun h' => h'.2.elim (nat_sub_2_ne_0 hm3) (nat_sub_1_ne_sub_2 hm2).symm) (nat_sub_1_ne_sub_2 hm2).symm),
        iteFalse0 (nat_sub_1_ne_sub_2 hm2).symm, inc_mod_of_ne (nat_sub_2_lt hm0) (nat_sub_1_ne_sub_2 hm2).symm, nat_sub_2_add_1 hm2]
  unfold even6R2; rw [hv2]; unfold even6Tail_c2; dsimp only
  rw [iteFalse0 (nat_sub_1_ne_sub_2 hm2), iteTrue0 rfl, inc_mod_top hm0, iteTrue0 rfl,
      inc_mod_of_ne (nat_sub_2_lt hm0) (nat_sub_1_ne_sub_2 hm2).symm, nat_sub_2_add_1 hm2]

private theorem even6R2_pt_m4_m1 {m : Nat} (hm : 8 ≤ m) : even6R2 m (m - 4, m - 1) = (m - 2, 0) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hm4 : 4 ≤ m := Nat.le_trans (by decide) hm
  have hv2 : even6V2_c2 m (m - 4, m - 1) = (m - 2, m - 1) := by
    have hdiag : ¬ (0 < m - 4 ∧ m - 4 < m - 1 ∧ m - 4 + (m - 1) = m - 1) := by
      rintro ⟨h0, _, h⟩; have : m - 4 = 0 := nat_add_right_cancel (by rw [Nat.zero_add]; exact h)
      rw [this] at h0; exact Nat.lt_irrefl 0 h0
    unfold even6V2_c2; dsimp only
    rw [iteFalse0 hdiag,
        iteFalse0 (fun h => h.elim (fun h' => Nat.ne_of_lt (nat_sub_lt_sub_of_gt (by decide) hm4) h'.1)
          (Nat.ne_of_lt (nat_sub_lt_sub_of_gt (by decide) hm4))),
        iteTrue0 rfl, nat_sub_k_add (a := 2) (b := 2) hm4, modSmall (nat_sub_2_lt hm0)]
  unfold even6R2; rw [hv2]; unfold even6Tail_c2; dsimp only
  rw [iteTrue0 rfl, inc_mod_top hm0, iteFalse0 (nat_sub_2_ne_0 hm3).symm, iteFalse0 (nat_sub_2_ne_0 hm3)]

private theorem even6R2_pt_m2_0 {m : Nat} (hm : 8 ≤ m) : even6R2 m (m - 2, 0) = (m - 1, 1) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hv2 : even6V2_c2 m (m - 2, 0) = (m - 1, 1) := by
    unfold even6V2_c2; dsimp only
    rw [iteFalse0 (fun h => nat_sub_1_ne_sub_2 hm2 (by rw [Nat.add_zero] at h; exact h.2.2.symm)),
        iteTrue0 (Or.inl ⟨rfl, Or.inl rfl⟩), inc_mod_of_ne (nat_sub_2_lt hm0) (nat_sub_1_ne_sub_2 hm2).symm,
        nat_sub_2_add_1 hm2, modSmall (Nat.lt_of_lt_of_le (by decide) hm)]
  unfold even6R2; rw [hv2]; unfold even6Tail_c2; dsimp only
  rw [iteFalse0 (nat_sub_1_ne_sub_2 hm2), iteFalse0 (Nat.ne_of_lt (nat_lt_sub_of_add_lt (Nat.lt_of_lt_of_le (by decide) hm))),
      iteFalse0 (nat_sub_1_ne_0 hm2)]

private theorem hop2_0 {m : Nat} (hm : 8 ≤ m) :
    Seg (even6R2 m) (0, 0) (0, 5) (m + 1) (hop2Cov m 0) := by
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hrun := even6R2_horiz_run hm 0 0 (Nat.zero_le _) (m - 3)
    (by rw [Nat.zero_add]; exact Nat.le_refl _) (fun t ht => by
      rw [Nat.zero_add, Nat.add_zero]; exact Nat.ne_of_lt (Nat.lt_trans ht (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2))))
  rw [Nat.zero_add] at hrun
  have hs1 : even6R2 m (m - 3, 0) = (m - 2, 1) := even6R2_col_m3 hm (Nat.zero_le _) (by decide)
  have hs2 : even6R2 m (m - 2, 1) = (m - 2, 3) := by
    have hv2 : even6V2_c2 m (m - 2, 1) = (m - 2, 2) := by
      unfold even6V2_c2; dsimp only
      rw [iteTrue0 ⟨nat_pos_of_ne_zero (nat_sub_2_ne_0 hm3), nat_sub_2_lt_sub_1 hm2, nat_sub_2_add_1 hm2⟩,
          modSmall (Nat.lt_of_lt_of_le (by decide) hm)]
    unfold even6R2; rw [hv2]; unfold even6Tail_c2; dsimp only
    rw [iteTrue0 rfl, modSmall (Nat.lt_of_lt_of_le (by decide) hm),
        iteFalse0 (Nat.ne_of_lt (nat_lt_sub_of_add_lt (Nat.lt_of_lt_of_le (by decide) hm))),
        iteFalse0 (nat_sub_2_ne_0 hm3)]
  have hs3 : even6R2 m (m - 2, 3) = (m - 1, 3) := even6R2_col_m2_ge2 hm (by decide) (nat_le_sub_of_add_le (Nat.le_trans (by decide) hm))
  have hs4 : even6R2 m (m - 1, 3) = (0, 5) := even6R2_col_m1 hm (nat_le_sub_of_add_le (Nat.le_trans (by decide) hm))
  have htr := Seg.trans (Seg.trans (Seg.trans (Seg.trans hrun (Seg.of_eq hs1)) (Seg.of_eq hs2)) (Seg.of_eq hs3)) (Seg.of_eq hs4)
  have hlen : m - 3 + 1 + 1 + 1 + 1 = m + 1 := by
    rw [Nat.add_assoc (m - 3) 1 1, Nat.add_assoc (m - 3) 2 1, nat_sub_add_cancel hm3]
  refine Seg.weaken (Seg.castLen hlen htr) fun p hp => ?_
  rw [hop2Cov_0_eq] at hp
  rcases hp with ⟨hp2, hp1⟩ | h | h | h
  · cases Nat.eq_or_lt_of_le (nat_le_sub_of_lt_sub hp1 hm3) with
    | inl he => exact Or.inl (Or.inl (Or.inl (Or.inr (by cases p; dsimp only at hp2 he; rw [he, hp2]))))
    | inr hlt => exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hp2, Nat.zero_le _, hlt⟩)))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

private theorem hop2_1 {m : Nat} (hm : 8 ≤ m) :
    Seg (even6R2 m) (0, 1) (0, 4) m (hop2Cov m 1) := by
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hm4 : 4 ≤ m := Nat.le_trans (by decide) hm
  have h1le4 : 1 ≤ m - 4 := nat_le_sub_of_add_le (Nat.le_trans (by decide) hm)
  have h1le3 : 1 ≤ m - 3 := Nat.le_trans h1le4 (Nat.le_of_lt (nat_sub_lt_sub_of_gt (by decide) hm4))
  have hrun := even6R2_horiz_run hm 1 0 h1le3 (m - 3)
    (by rw [Nat.zero_add]; exact Nat.le_refl _) (fun t ht => by
      rw [Nat.zero_add]
      have h1 : t + 1 < m - 2 := by rw [← nat_sub_k_add (a := 2) (b := 1) hm3]; exact nat_add_lt_add_right ht 1
      exact Nat.ne_of_lt (Nat.lt_trans h1 (nat_sub_2_lt_sub_1 hm2)))
  rw [Nat.zero_add] at hrun
  have hs1 : even6R2 m (m - 3, 1) = (m - 2, 2) := even6R2_col_m3 hm h1le4 (by decide)
  have hs2 : even6R2 m (m - 2, 2) = (m - 1, 2) := even6R2_col_m2_ge2 hm (Nat.le_refl 2) (nat_le_sub_of_add_le (Nat.le_trans (by decide) hm))
  have hs3 : even6R2 m (m - 1, 2) = (0, 4) := even6R2_col_m1 hm (nat_le_sub_of_add_le (Nat.le_trans (by decide) hm))
  have htr := Seg.trans (Seg.trans (Seg.trans hrun (Seg.of_eq hs1)) (Seg.of_eq hs2)) (Seg.of_eq hs3)
  have hlen : m - 3 + 1 + 1 + 1 = m := by rw [Nat.add_assoc, Nat.add_assoc, nat_sub_add_cancel hm3]
  refine Seg.weaken (Seg.castLen hlen htr) fun p hp => ?_
  rw [hop2Cov_1_eq] at hp
  rcases hp with ⟨hp2, hp1⟩ | h | h
  · cases Nat.eq_or_lt_of_le (nat_le_sub_of_lt_sub hp1 hm3) with
    | inl he => exact Or.inl (Or.inl (Or.inr (by cases p; dsimp only at hp2 he; rw [he, hp2])))
    | inr hlt => exact Or.inl (Or.inl (Or.inl ⟨hp2, Nat.zero_le _, hlt⟩))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

private theorem hop2_mid_runs {m j : Nat} (hm : 8 ≤ m) (hj2 : 2 ≤ j) (hj6 : j ≤ m - 6) :
    Seg (even6R2 m) (0, j) (m - 3, j + 1) (m - 2)
      (fun p => (p.2 = j ∧ p.1 ≤ m - 1 - j) ∨ (p.2 = j + 1 ∧ m - 1 - j ≤ p.1 ∧ p.1 < m - 3)) := by
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hm4 : 4 ≤ m := Nat.le_trans (by decide) hm
  have hm6 : 6 ≤ m := Nat.le_trans (by decide) hm
  have hj_le4 : j ≤ m - 4 := Nat.le_trans hj6 (Nat.le_of_lt (nat_sub_lt_sub_of_gt (by decide) hm6))
  have hj_le3 : j ≤ m - 3 := Nat.le_trans hj_le4 (Nat.le_of_lt (nat_sub_lt_sub_of_gt (by decide) hm4))
  have hj1_le3 : j + 1 ≤ m - 3 := nat_le_sub_of_add_le (by
    have := nat_add_le_add_right hj6 6; rw [nat_sub_add_cancel hm6] at this
    exact Nat.le_trans (by rw [Nat.add_assoc]; exact nat_add_le_add_left (by decide : 4 ≤ 6) j) this)
  have hdiag_eq : m - 1 - j + j = m - 1 :=
    nat_sub_add_cancel (Nat.le_trans hj_le3 (Nat.le_of_lt (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2))))
  have hdj : m - 1 - j ≤ m - 3 := nat_le_of_add_le_add_right (c := 2) (by
    calc m - 1 - j + 2 ≤ m - 1 - j + j := nat_add_le_add_left hj2 (m - 1 - j)
      _ = m - 3 + 2 := hdiag_eq.trans (nat_sub_3_add_2 hm3).symm)
  have hrun1 := even6R2_horiz_run hm j 0 hj_le3 (m - 1 - j) (by rw [Nat.zero_add]; exact hdj) (fun t ht => by
    rw [Nat.zero_add]; have := nat_add_lt_add_right ht j; rw [hdiag_eq] at this; exact Nat.ne_of_lt this)
  rw [Nat.zero_add] at hrun1
  have hs_diag : even6R2 m (m - 1 - j, j) = (m - 1 - j, j + 1) := even6R2_diag hm hj2 hj_le4 hdiag_eq
  have hlen2 : m - 1 - j + (j - 2) = m - 3 := nat_add_right_cancel (by
    rw [Nat.add_assoc, nat_sub_add_cancel hj2, hdiag_eq, nat_sub_3_add_2 hm3])
  have hrun2 := even6R2_horiz_run hm (j + 1) (m - 1 - j) hj1_le3 (j - 2) (Nat.le_of_eq hlen2) (fun t _ => by
    have hgt : m - 1 < m - 1 - j + t + (j + 1) := by
      have h1 : m - 1 - j + 0 + (j + 1) = m - 1 + 1 := by rw [Nat.add_zero, ← Nat.add_assoc, hdiag_eq]
      exact Nat.lt_of_lt_of_le (by rw [h1]; exact Nat.lt_succ_self _) (nat_add_le_add_right (nat_add_le_add_left (Nat.zero_le t) _) _)
    exact Nat.ne_of_gt hgt)
  rw [hlen2] at hrun2
  have hlen : m - 1 - j + 1 + (j - 2) = m - 2 := by
    rw [Nat.add_assoc (m - 1 - j) 1 (j - 2), Nat.add_comm 1 (j - 2), ← Nat.add_assoc, hlen2, nat_sub_k_add (a := 2) (b := 1) hm3]
  refine Seg.weaken (Seg.castLen hlen (Seg.trans (Seg.trans hrun1 (Seg.of_eq hs_diag)) hrun2)) fun p hp => ?_
  rcases hp with ⟨hp2, hp1⟩ | ⟨hp2, hp1_lo, hp1_hi⟩
  · cases Nat.eq_or_lt_of_le hp1 with
    | inl he => exact Or.inl (Or.inr (by cases p; dsimp only at hp2 he; rw [he, hp2]))
    | inr hlt => exact Or.inl (Or.inl ⟨hp2, Nat.zero_le _, hlt⟩)
  · exact Or.inr ⟨hp2, hp1_lo, hp1_hi⟩

private theorem hop2_mid {m j : Nat} (hm : 8 ≤ m) (hj2 : 2 ≤ j) (hj6 : j ≤ m - 6) :
    Seg (even6R2 m) (0, j) (0, j + 4) (m + 1) (hop2Cov m j) := by
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hm4 : 4 ≤ m := Nat.le_trans (by decide) hm
  have hm6 : 6 ≤ m := Nat.le_trans (by decide) hm
  have hj1_le4 : j + 1 ≤ m - 4 := nat_le_sub_of_add_le (by
    have := nat_add_le_add_right hj6 6; rw [nat_sub_add_cancel hm6] at this
    exact Nat.le_trans (by rw [Nat.add_assoc]; exact nat_add_le_add_left (by decide : 5 ≤ 6) j) this)
  have hj2_le4 : j + 2 ≤ m - 4 := nat_le_sub_of_add_le (by
    have := nat_add_le_add_right hj6 6; rw [nat_sub_add_cancel hm6] at this; rw [Nat.add_assoc]; exact this)
  have hj2_le3 : j + 2 ≤ m - 3 := Nat.le_trans hj2_le4 (Nat.le_of_lt (nat_sub_lt_sub_of_gt (by decide) hm4))
  have hs3 : even6R2 m (m - 3, j + 1) = (m - 2, j + 2) := even6R2_col_m3 hm hj1_le4 (Nat.ne_of_gt (nat_add_le_add_right hj2 1))
  have hs4 : even6R2 m (m - 2, j + 2) = (m - 1, j + 2) := even6R2_col_m2_ge2 hm (Nat.le_trans hj2 (Nat.le_add_right j 2)) hj2_le3
  have hs5 : even6R2 m (m - 1, j + 2) = (0, j + 4) := even6R2_col_m1 hm hj2_le4
  have htr := Seg.trans (Seg.trans (Seg.trans (hop2_mid_runs hm hj2 hj6) (Seg.of_eq hs3)) (Seg.of_eq hs4)) (Seg.of_eq hs5)
  have hlen : m - 2 + 1 + 1 + 1 = m + 1 := by rw [Nat.add_assoc (m - 2) 1 1, nat_sub_add_cancel (Nat.le_trans (by decide) hm)]
  refine Seg.weaken (Seg.castLen hlen htr) fun p hp => ?_
  rw [hop2Cov_mid_eq hj2 hj6] at hp
  rcases hp with h | ⟨hp2, hp1_lo, hp1_hi⟩ | h | h
  · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
  · cases Nat.eq_or_lt_of_le (nat_le_sub_of_lt_sub hp1_hi hm3) with
    | inl he => exact Or.inl (Or.inl (Or.inr (by cases p; dsimp only at hp2 he; rw [he, hp2])))
    | inr hlt => exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hp2, hp1_lo, hlt⟩)))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

private theorem hop2_m5_runs {m : Nat} (hm : 8 ≤ m) :
    Seg (even6R2 m) (0, m - 5) (m - 3, m - 4) (m - 2)
      (fun p => (p.2 = m - 5 ∧ p.1 ≤ 4) ∨ (p.2 = m - 4 ∧ 4 ≤ p.1 ∧ p.1 < m - 3)) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm4 : 4 ≤ m := Nat.le_trans (by decide) hm
  have hm5 : 5 ≤ m := Nat.le_trans (by decide) hm
  have hm54 : m - 5 + 1 = m - 4 := nat_sub_k_add (a := 4) (b := 1) hm5
  have hrun1 := even6R2_horiz_run hm (m - 5) 0 (Nat.le_of_lt (nat_sub_lt_sub_of_gt (by decide) hm5)) 4
    (by rw [Nat.zero_add]; exact nat_le_sub_of_add_le (Nat.le_trans (by decide) hm)) (fun t ht => by
      rw [Nat.zero_add]; intro h
      have h1 : t + (m - 5) < 4 + (m - 5) := nat_add_lt_add_right ht (m - 5)
      rw [h, Nat.add_comm 4 (m - 5), nat_sub_k_add (a := 1) (b := 4) hm5] at h1; exact Nat.lt_irrefl _ h1)
  rw [Nat.zero_add] at hrun1
  have hs_diag : even6R2 m (4, m - 5) = (4, m - 4) := by
    have heq := even6R2_diag hm (nat_le_sub_of_add_le (Nat.le_trans (by decide) hm))
      (Nat.le_of_lt (nat_sub_lt_sub_of_gt (by decide) hm5)) (by rw [Nat.add_comm]; exact nat_sub_k_add (a := 1) (b := 4) hm5)
    rw [hm54] at heq; exact heq
  have h4m7 : 4 + (m - 7) = m - 3 := by rw [Nat.add_comm]; exact nat_sub_k_add (a := 3) (b := 4) (Nat.le_trans (by decide) hm)
  have hrun2 := even6R2_horiz_run hm (m - 4) 4 (Nat.le_of_lt (nat_sub_lt_sub_of_gt (by decide) hm4)) (m - 7)
    (Nat.le_of_eq h4m7) (fun t _ => by
      have hgt : m - 1 < 4 + t + (m - 4) := Nat.lt_of_lt_of_le (nat_sub_1_lt hm0) (by
        calc m = 4 + (m - 4) := by rw [Nat.add_comm]; exact (nat_sub_add_cancel hm4).symm
          _ ≤ 4 + (m - 4) + t := Nat.le_add_right _ t
          _ = 4 + t + (m - 4) := add_swap_r 4 (m - 4) t)
      exact Nat.ne_of_gt hgt)
  rw [h4m7] at hrun2
  have hlen : 4 + 1 + (m - 7) = m - 2 := by rw [Nat.add_comm 5 (m - 7)]; exact nat_sub_k_add (a := 2) (b := 5) (Nat.le_trans (by decide) hm)
  refine Seg.weaken (Seg.castLen hlen (Seg.trans (Seg.trans hrun1 (Seg.of_eq hs_diag)) hrun2)) fun p hp => ?_
  rcases hp with ⟨hp2, hp1⟩ | ⟨hp2, hp1_lo, hp1_hi⟩
  · cases Nat.eq_or_lt_of_le hp1 with
    | inl he => exact Or.inl (Or.inr (by cases p; dsimp only at hp2 he; rw [he, hp2]))
    | inr hlt => exact Or.inl (Or.inl ⟨hp2, Nat.zero_le _, hlt⟩)
  · exact Or.inr ⟨hp2, hp1_lo, hp1_hi⟩

private theorem hop2_m5 {k : Nat} (hk : 4 ≤ k) :
    let m := 2 * k
    Seg (even6R2 m) (0, m - 5) (0, 1) (3 * k + 2) (hop2Cov m (m - 5)) := by
  let m := 2 * k
  have hm : 8 ≤ m := nat_two_mul_ge hk
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hm4 : 4 ≤ m := Nat.le_trans (by decide) hm
  have hk1 : 1 ≤ k := Nat.le_trans (by decide) hk
  have hk2 : 2 ≤ k := Nat.le_trans (by decide) hk
  have hs3 : even6R2 m (m - 3, m - 4) = (m - 2, m - 3) := by
    have h := even6R2_col_m3 hm (Nat.le_refl _) (Nat.ne_of_gt (nat_lt_sub_of_add_lt (Nat.lt_of_lt_of_le (by decide) hm)))
    rw [nat_sub_k_add (a := 3) (b := 1) hm4] at h; exact h
  have hs4 : even6R2 m (m - 2, m - 3) = (m - 1, m - 3) :=
    even6R2_col_m2_ge2 hm (nat_le_sub_of_add_le (Nat.le_trans (by decide) hm)) (Nat.le_refl _)
  have hodd_run := seg_step2_inc (f := even6R2 m) (m - 1) 1 (k - 1) (fun t ht => by
    have h1_lt : 1 + 2 * t < m - 2 := by
      have h2t : 2 * (t + 1) ≤ m - 2 := by rw [nat_two_k_sub2 hk1]; exact nat_two_mul_ge ht
      exact Nat.lt_of_lt_of_le (by rw [Nat.mul_succ, Nat.add_comm 1 (2 * t)]; exact nat_add_lt_add_left (by decide : 1 < 2) (2 * t)) h2t
    have hne4 : 1 + 2 * t ≠ m - 4 := fun h => nat_even_ne_odd (a := k - 2) (b := t) (by rw [← nat_two_k_sub4 hk2, ← h, Nat.add_comm])
    exact even6R2_row_m1_step2 hm h1_lt hne4)
  rw [show 1 + 2 * (k - 1) = m - 1 from by rw [Nat.add_comm]; exact (nat_two_k_sub1 hk1).symm] at hodd_run
  have htr := Seg.trans (Seg.trans (Seg.trans (Seg.trans (Seg.trans (hop2_m5_runs hm)
    (Seg.of_eq hs3)) (Seg.of_eq hs4)) (Seg.of_eq (even6R2_pt_m1_m3 hm))) (Seg.of_eq (even6R2_pt_1_m2 hm)))
    (Seg.trans hodd_run (Seg.of_eq (even6R2_pt_m1_m1 hm)))
  have hlen : m - 2 + 1 + 1 + 1 + 1 + (k - 1 + 1) = 3 * k + 2 := by
    rw [nat_sub_add_cancel hk1, Nat.add_assoc (m - 2) 1 1, nat_sub_add_cancel (Nat.le_trans (by decide) hm),
        Nat.add_assoc m 1 1, Nat.add_assoc (2 * k) 2 k, Nat.add_comm 2 k, ← Nat.add_assoc,
        show 2 * k + k = 3 * k from by rw [nat_add_one_mul 2 k]]
  refine Seg.weaken (Seg.castLen hlen htr) fun p hp => ?_
  rw [hop2Cov_m5_eq hm] at hp
  rcases hp with h | ⟨hp2, hp1_lo, hp1_hi⟩ | h | h | h | ⟨hp2, r, hr, hpr⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
  · cases Nat.eq_or_lt_of_le (nat_le_sub_of_lt_sub hp1_hi hm3) with
    | inl he => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by cases p; dsimp only at hp2 he; rw [he, hp2])))))
    | inr hlt => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hp2, hp1_lo, hlt⟩)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · have hrk : r < k := by
      cases Nat.lt_or_ge r k with
      | inl hlt => exact hlt
      | inr hge => exact False.elim (Nat.not_le_of_gt (Nat.lt_trans (Nat.lt_succ_self _) hr) (nat_two_mul_ge hge))
    cases Nat.eq_or_lt_of_le (nat_le_sub_1 hrk) with
    | inl he => exact Or.inr (Or.inr (by cases p; dsimp only at hp2 hpr; rw [hp2, hpr, he, ← nat_two_k_sub1 hk1]))
    | inr hlt => exact Or.inr (Or.inl ⟨hp2, r, hlt, by rw [hpr, Nat.add_comm]⟩)

private theorem hop2_m4 {m : Nat} (hm : 8 ≤ m) :
    Seg (even6R2 m) (0, m - 4) (0, 0) m (hop2Cov m (m - 4)) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hm4 : 4 ≤ m := Nat.le_trans (by decide) hm
  have hm6 : 6 ≤ m := Nat.le_trans (by decide) hm
  have hrun1 := even6R2_horiz_run hm (m - 4) 0 (Nat.le_of_lt (nat_sub_lt_sub_of_gt (by decide) hm4)) 3
    (by rw [Nat.zero_add]; exact nat_le_sub_of_add_le (Nat.le_trans (by decide) hm)) (fun t ht => by
      rw [Nat.zero_add]; intro h
      have h1 : t + (m - 4) < 3 + (m - 4) := nat_add_lt_add_right ht (m - 4)
      rw [h, Nat.add_comm 3 (m - 4), nat_sub_k_add (a := 1) (b := 3) hm4] at h1; exact Nat.lt_irrefl _ h1)
  rw [Nat.zero_add] at hrun1
  have hs_diag : even6R2 m (3, m - 4) = (3, m - 3) := by
    have h := even6R2_diag hm (nat_le_sub_of_add_le (Nat.le_trans (by decide) hm)) (Nat.le_refl _)
      (by rw [Nat.add_comm]; exact nat_sub_k_add (a := 1) (b := 3) hm4)
    rw [nat_sub_k_add (a := 3) (b := 1) hm4] at h; exact h
  have h3m6 : 3 + (m - 6) = m - 3 := by rw [Nat.add_comm]; exact nat_sub_k_add (a := 3) (b := 3) hm6
  have hrun2 := even6R2_horiz_run hm (m - 3) 3 (Nat.le_refl _) (m - 6) (Nat.le_of_eq h3m6) (fun t _ => by
    have hgt : m - 1 < 3 + t + (m - 3) := Nat.lt_of_lt_of_le (nat_sub_1_lt hm0) (by
      calc m = 3 + (m - 3) := by rw [Nat.add_comm]; exact (nat_sub_add_cancel hm3).symm
        _ ≤ 3 + (m - 3) + t := Nat.le_add_right _ t
        _ = 3 + t + (m - 3) := add_swap_r 3 (m - 3) t)
    exact Nat.ne_of_gt hgt)
  rw [h3m6] at hrun2
  have htr := Seg.trans (Seg.trans (Seg.trans (Seg.trans hrun1 (Seg.of_eq hs_diag)) hrun2)
    (Seg.of_eq (even6R2_pt_m3_m3 hm))) (Seg.of_eq (even6R2_pt_m1_m2 hm))
  have hlen : 3 + 1 + (m - 6) + 1 + 1 = m := by
    rw [Nat.add_comm 4 (m - 6), Nat.add_assoc (m - 6) 4 1, Nat.add_assoc (m - 6) 5 1, nat_sub_add_cancel hm6]
  refine Seg.weaken (Seg.castLen hlen htr) fun p hp => ?_
  rw [hop2Cov_m4_eq hm] at hp
  rcases hp with ⟨hp2, hp1⟩ | ⟨hp2, hp1_lo, hp1_hi⟩ | h
  · cases Nat.eq_or_lt_of_le hp1 with
    | inl he => exact Or.inl (Or.inl (Or.inl (Or.inr (by cases p; dsimp only at hp2 he; rw [he, hp2]))))
    | inr hlt => exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hp2, Nat.zero_le _, hlt⟩)))
  · cases Nat.eq_or_lt_of_le (nat_le_sub_of_lt_sub hp1_hi hm3) with
    | inl he => exact Or.inl (Or.inr (by cases p; dsimp only at hp2 he; rw [he, hp2]))
    | inr hlt => exact Or.inl (Or.inl (Or.inr ⟨hp2, hp1_lo, hlt⟩))
  · exact Or.inr h

private theorem hop2_m3 {k : Nat} (hk : 4 ≤ k) :
    let m := 2 * k
    Seg (even6R2 m) (0, m - 3) (0, 2) (k + 3) (hop2Cov m (m - 3)) := by
  let m := 2 * k
  have hm : 8 ≤ m := nat_two_mul_ge hk
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hk3 : 3 ≤ k := Nat.le_trans (by decide) hk
  have h3_end : 3 + 2 * (k - 3) = m - 3 := (nat_sub_eq_of_eq_add (show m = 3 + 2 * (k - 3) + 3 from by
    rw [Nat.add_comm 3 (2 * (k - 3)), Nat.add_assoc, show (3 : Nat) + 3 = 2 * 3 from rfl, ← Nat.mul_add, nat_sub_add_cancel hk3])).symm
  have hs0 : even6R2 m (0, m - 3) = (1, m - 3) := even6R2_bulk hm (nat_lt_sub_of_add_lt (Nat.lt_of_lt_of_le (by decide) hm)) (Nat.le_refl _)
    (by rw [Nat.zero_add]; exact Nat.ne_of_lt (Nat.lt_trans (nat_sub_3_lt_sub_2 hm3) (nat_sub_2_lt_sub_1 hm2)))
  have hs1 : even6R2 m (1, m - 3) = (2, m - 3) := even6R2_bulk hm (nat_lt_sub_of_add_lt (Nat.lt_of_lt_of_le (by decide) hm)) (Nat.le_refl _)
    (by rw [Nat.add_comm 1 (m - 3), nat_sub_k_add (a := 2) (b := 1) hm3]; exact (nat_sub_1_ne_sub_2 hm2).symm)
  have hodd_run := seg_step2_inc (f := even6R2 m) (m - 2) 3 (k - 3) (fun t ht => by
    have h3_lt : 3 + 2 * t < m - 3 := by
      rw [← h3_end]; exact nat_add_lt_add_left (by rw [Nat.mul_comm 2 t, Nat.mul_comm 2 (k - 3)]; exact nat_mul_lt_mul_right ht (by decide)) 3
    exact even6R2_row_m2_step2 hm h3_lt (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 3) (Nat.le_add_right 3 _))))
  rw [h3_end] at hodd_run
  have htr := Seg.trans (Seg.trans (Seg.trans (Seg.trans (Seg.trans (Seg.trans
    (Seg.of_eq hs0) (Seg.of_eq hs1)) (Seg.of_eq (even6R2_pt_2_m3 hm))) hodd_run)
    (Seg.of_eq (even6R2_pt_m3_m2 hm))) (Seg.of_eq (even6R2_pt_m2_m1 hm))) (Seg.of_eq (even6R2_col_m1 hm (Nat.zero_le _)))
  have hlen : 1 + 1 + 1 + (k - 3) + 1 + 1 + 1 = k + 3 := by
    rw [Nat.add_comm 3 (k - 3), nat_sub_add_cancel hk3, Nat.add_assoc, Nat.add_assoc]
  refine Seg.weaken (Seg.castLen hlen htr) fun p hp => ?_
  rw [hop2Cov_m3_eq hm] at hp
  rcases hp with ⟨hp2, hp1⟩ | ⟨hp2, r, hr, hpr⟩ | h | h
  · cases p with | mk px py =>
    dsimp only at hp1 hp2
    cases px with
    | zero => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by rw [hp2]))))))
    | succ px => cases px with
      | zero => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by rw [hp2]))))))
      | succ px => cases px with
        | zero => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by rw [hp2])))))
        | succ px => exact False.elim (Nat.not_succ_le_zero px (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hp1)))
  · have hr_le : r ≤ k - 3 := by
      have h2r : 2 * r ≤ 2 * (k - 3) := nat_le_of_add_le_add_right (c := 3) (by
        rw [Nat.add_comm (2 * (k - 3)) 3, h3_end]; exact nat_le_sub_of_lt_sub hr hm3)
      cases Nat.lt_or_ge (k - 3) r with
      | inr hle => exact hle
      | inl hgt => exact False.elim (Nat.not_le_of_gt (by rw [Nat.mul_comm 2 (k - 3), Nat.mul_comm 2 r]; exact nat_mul_lt_mul_right hgt (by decide)) h2r)
    cases Nat.eq_or_lt_of_le hr_le with
    | inl he => exact Or.inl (Or.inl (Or.inr (by cases p; dsimp only at hp2 hpr; rw [hpr, he, Nat.add_comm, h3_end, hp2])))
    | inr hlt => exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hp2, r, hlt, by rw [hpr, Nat.add_comm]⟩)))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

private theorem hop2_m2 {k : Nat} (hk : 4 ≤ k) :
    let m := 2 * k
    Seg (even6R2 m) (0, m - 2) (0, m - 1) k (hop2Cov m (m - 2)) := by
  let m := 2 * k
  have hm : 8 ≤ m := nat_two_mul_ge hk
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hk1 : 1 ≤ k := Nat.le_trans (by decide) hk
  have heven_run := seg_step2_inc (f := even6R2 m) (m - 2) 0 (k - 1) (fun t ht => by
    rw [Nat.zero_add]
    have h1 : 2 * t + 2 ≤ m - 2 := by rw [nat_two_k_sub2 hk1, nat_mul_add_one 2 t]; exact nat_two_mul_ge ht
    have h2 : 2 * t + 1 < m - 2 := Nat.lt_of_lt_of_le (nat_add_lt_add_left (by decide : 1 < 2) (2 * t)) h1
    have h2t_lt : 2 * t < m - 3 := by rw [← nat_sub_k_add (a := 2) (b := 1) hm3] at h2; exact Nat.lt_of_succ_lt_succ h2
    exact even6R2_row_m2_step2 hm h2t_lt (fun h => nat_even_ne_odd (a := t) (b := 0) h))
  rw [Nat.zero_add, ← nat_two_k_sub2 hk1] at heven_run
  refine Seg.weaken (Seg.castLen (nat_sub_add_cancel hk1) (Seg.trans heven_run (Seg.of_eq (even6R2_pt_m2_m2 hm)))) fun p hp => ?_
  rw [hop2Cov_m2_eq hm] at hp
  rcases hp with ⟨hp2, r, hr, hpr⟩
  have hrk : r < k := by
    cases Nat.lt_or_ge r k with | inl hlt => exact hlt | inr hge => exact False.elim (Nat.not_le_of_gt hr (nat_two_mul_ge hge))
  cases Nat.eq_or_lt_of_le (nat_le_sub_1 hrk) with
  | inl he => exact Or.inr (by cases p; dsimp only at hp2 hpr; rw [hp2, hpr, he, ← nat_two_k_sub2 hk1])
  | inr hlt => exact Or.inl ⟨hp2, r, hlt, by rw [Nat.zero_add]; exact hpr⟩

private theorem hop2_m1 {k : Nat} (hk : 4 ≤ k) :
    let m := 2 * k
    Seg (even6R2 m) (0, m - 1) (0, 3) (k + 1) (hop2Cov m (m - 1)) := by
  let m := 2 * k
  have hm : 8 ≤ m := nat_two_mul_ge hk
  have hm4 : 4 ≤ m := Nat.le_trans (by decide) hm
  have hk2 : 2 ≤ k := Nat.le_trans (by decide) hk
  have heven_run := seg_step2_inc (f := even6R2 m) (m - 1) 0 (k - 2) (fun t ht => by
    rw [Nat.zero_add]
    have h2t_lt4 : 2 * t < m - 4 := by
      rw [nat_two_k_sub4 hk2, Nat.mul_comm 2 t, Nat.mul_comm 2 (k - 2)]; exact nat_mul_lt_mul_right ht (by decide)
    exact even6R2_row_m1_step2 hm (Nat.lt_trans h2t_lt4 (nat_sub_lt_sub_of_gt (by decide) hm4)) (Nat.ne_of_lt h2t_lt4))
  rw [Nat.zero_add, ← nat_two_k_sub4 hk2] at heven_run
  have htr := Seg.trans (Seg.trans (Seg.trans heven_run (Seg.of_eq (even6R2_pt_m4_m1 hm)))
    (Seg.of_eq (even6R2_pt_m2_0 hm))) (Seg.of_eq (even6R2_col_m1 hm (nat_le_sub_of_add_le (Nat.le_trans (by decide) hm))))
  have hlen : k - 2 + 1 + 1 + 1 = k + 1 := by rw [Nat.add_assoc (k - 2) 1 1, nat_sub_add_cancel hk2]
  refine Seg.weaken (Seg.castLen hlen htr) fun p hp => ?_
  rw [hop2Cov_m1_eq hm] at hp
  rcases hp with ⟨hp2, r, hr, hpr⟩ | h | h
  · have hr_le : r ≤ k - 2 := by
      rw [nat_two_k_sub2 (Nat.le_trans (by decide) hk)] at hr
      cases Nat.lt_or_ge r (k - 1) with
      | inl hlt => exact nat_le_sub_of_lt_sub hlt hk2
      | inr hge => exact False.elim (Nat.not_le_of_gt hr (nat_two_mul_ge hge))
    cases Nat.eq_or_lt_of_le hr_le with
    | inl he => exact Or.inl (Or.inl (Or.inr (by cases p; dsimp only at hp2 hpr; rw [hp2, hpr, he, ← nat_two_k_sub4 hk2])))
    | inr hlt => exact Or.inl (Or.inl (Or.inl ⟨hp2, r, hlt, by rw [Nat.zero_add]; exact hpr⟩))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

private theorem hop2_chain4 {m : Nat} (hm : 8 ≤ m) (j0 n : Nat) (hj0 : 2 ≤ j0) (hn : j0 + 4 * n ≤ m - 2) :
    Seg (even6R2 m) (0, j0) (0, j0 + 4 * n) (n * (m + 1))
      (fun p => ∃ r, r < n ∧ hop2Cov m (j0 + 4 * r) p) := by
  have hch := Seg.chain (fun r => (0, j0 + 4 * r)) (m + 1) (fun r p => hop2Cov m (j0 + 4 * r) p) n (fun r hr => by
    have hr6 : j0 + 4 * r ≤ m - 6 := by
      have h1 : j0 + 4 * r + 4 ≤ j0 + 4 * n := by
        rw [Nat.add_assoc, show 4 * r + 4 = 4 * (r + 1) from nat_mul_add_one 4 r]
        exact nat_add_le_add_left (by rw [Nat.mul_comm 4 (r + 1), Nat.mul_comm 4 n]; exact nat_mul_le_mul_right hr 4) j0
      have h2 : j0 + 4 * r + 4 ≤ m - 2 := Nat.le_trans h1 hn
      have h3 : j0 + 4 * r + 6 ≤ m := by
        have := nat_add_le_add_right h2 2; rw [nat_sub_add_cancel (Nat.le_trans (by decide) hm), Nat.add_assoc] at this; exact this
      exact nat_le_sub_of_add_le h3
    have h := hop2_mid hm (Nat.le_trans hj0 (Nat.le_add_right j0 _)) hr6
    rw [Nat.add_assoc, nat_mul_add_one 4 r] at h; exact h)
  rw [Nat.mul_zero, Nat.add_zero] at hch; exact hch

private theorem hop2Cov_lo {m px py : Nat} (hm : 8 ≤ m) (hpx : px < m) (hpy : py = 0 ∨ py = 1) :
    ∃ j, j < m ∧ hop2Cov m j (px, py) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  rcases hpy with hy0 | hy1
  · cases Nat.lt_or_ge px (m - 2) with
    | inl hlt => exact ⟨0, hm0, by rw [hop2Cov_0_eq]; exact Or.inl ⟨hy0, hlt⟩⟩
    | inr hge =>
      cases Nat.eq_or_lt_of_le hge with
      | inl he => exact ⟨m - 1, nat_sub_1_lt hm0, by rw [hop2Cov_m1_eq hm]; exact Or.inr (Or.inl (by rw [← he, hy0]))⟩
      | inr hlt =>
        have hpx1 : px = m - 1 := Nat.le_antisymm (nat_le_sub_1 hpx) (by rw [← nat_sub_2_add_1 hm2]; exact hlt)
        exact ⟨m - 3, nat_sub_lt_self (by decide) hm3, by rw [hop2Cov_m3_eq hm]; exact Or.inr (Or.inr (Or.inr (by rw [hpx1, hy0])))⟩
  · cases Nat.lt_or_ge px (m - 2) with
    | inl hlt => exact ⟨1, Nat.lt_of_lt_of_le (by decide) hm, by rw [hop2Cov_1_eq]; exact Or.inl ⟨hy1, hlt⟩⟩
    | inr hge =>
      cases Nat.eq_or_lt_of_le hge with
      | inl he => exact ⟨0, hm0, by rw [hop2Cov_0_eq]; exact Or.inr (Or.inl (by rw [← he, hy1]))⟩
      | inr hlt =>
        have hpx1 : px = m - 1 := Nat.le_antisymm (nat_le_sub_1 hpx) (by rw [← nat_sub_2_add_1 hm2]; exact hlt)
        exact ⟨m - 1, nat_sub_1_lt hm0, by rw [hop2Cov_m1_eq hm]; exact Or.inr (Or.inr (by rw [hpx1, hy1]))⟩

private theorem hop2Cov_hi {k px py : Nat} (hk : 4 ≤ k) (hpx : px < 2 * k)
    (hpy : py = 2 * k - 1 ∨ py = 2 * k - 2 ∨ py = 2 * k - 3) :
    ∃ j, j < 2 * k ∧ hop2Cov (2 * k) j (px, py) := by
  let m := 2 * k
  have hm : 8 ≤ m := nat_two_mul_ge hk
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hm4 : 4 ≤ m := Nat.le_trans (by decide) hm
  have hm5 : 5 ≤ m := Nat.le_trans (by decide) hm
  have hk1 : 1 ≤ k := Nat.le_trans (by decide) hk
  rcases hpy with hym1 | hym2 | hym3
  · rcases nat_even_half_or (m := m) (k := k) rfl hpx with ⟨r, _, hpxe⟩ | ⟨r, _, hpxo⟩
    · cases Nat.decEq px (m - 2) with
      | isTrue h2 => exact ⟨m - 3, nat_sub_lt_self (by decide) hm3, by rw [hop2Cov_m3_eq hm]; exact Or.inr (Or.inr (Or.inl (by rw [h2, hym1])))⟩
      | isFalse h2 =>
        have hlt : 2 * r < m - 2 := by
          rw [← hpxe]
          exact Nat.lt_of_le_of_ne (nat_le_sub_of_lt_sub (Nat.lt_of_le_of_ne (nat_le_sub_1 hpx) (fun h1 =>
            nat_even_ne_odd (a := r) (b := k - 1) (by rw [← hpxe, h1, nat_two_k_sub1 hk1]))) hm2) h2
        exact ⟨m - 1, nat_sub_1_lt hm0, by rw [hop2Cov_m1_eq hm]; exact Or.inl ⟨hym1, r, hlt, hpxe⟩⟩
    · exact ⟨m - 5, nat_sub_lt_self (by decide) hm5, by rw [hop2Cov_m5_eq hm]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hym1, r, by rw [← hpxo]; exact hpx, hpxo⟩))))⟩
  · rcases nat_even_half_or (m := m) (k := k) rfl hpx with ⟨r, _, hpxe⟩ | ⟨r, _, hpxo⟩
    · exact ⟨m - 2, nat_sub_2_lt hm0, by rw [hop2Cov_m2_eq hm]; exact ⟨hym2, r, by rw [← hpxe]; exact hpx, hpxe⟩⟩
    · cases Nat.decEq px 1 with
      | isTrue hx1 => exact ⟨m - 5, nat_sub_lt_self (by decide) hm5, by rw [hop2Cov_m5_eq hm]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hx1, hym2])))))⟩
      | isFalse hx1 =>
        cases Nat.decEq px (m - 1) with
        | isTrue hxm1 => exact ⟨m - 4, nat_sub_lt_self (by decide) hm4, by rw [hop2Cov_m4_eq hm]; exact Or.inr (Or.inr (by rw [hxm1, hym2]))⟩
        | isFalse hxm1 =>
          have hr0 : 0 < r := by cases r with | zero => rw [Nat.mul_zero, Nat.zero_add] at hpxo; exact False.elim (hx1 hpxo) | succ _ => exact Nat.zero_lt_succ _
          have hlt2 : px < m - 2 := Nat.lt_of_le_of_ne (nat_le_sub_of_lt_sub (nat_lt_sub1_of_ne hpx hxm1) hm2) (fun h2 =>
            nat_even_ne_odd (a := k - 1) (b := r) (by rw [← nat_two_k_sub2 hk1, ← h2, hpxo]))
          have hpx3 : px = 2 * (r - 1) + 3 := by
            rw [hpxo, show (3 : Nat) = 2 + 1 from rfl, ← Nat.add_assoc, nat_mul_add_one 2 (r - 1), nat_sub_add_cancel hr0]
          exact ⟨m - 3, nat_sub_lt_self (by decide) hm3, by rw [hop2Cov_m3_eq hm]; exact Or.inr (Or.inl ⟨hym2, r - 1, by rw [← hpx3]; exact hlt2, hpx3⟩)⟩
  · cases Nat.lt_or_ge 2 px with
    | inr hle2 => exact ⟨m - 3, nat_sub_lt_self (by decide) hm3, by rw [hop2Cov_m3_eq hm]; exact Or.inl ⟨hym3, hle2⟩⟩
    | inl hgt2 =>
      cases Nat.lt_or_ge px (m - 2) with
      | inl hlt => exact ⟨m - 4, nat_sub_lt_self (by decide) hm4, by rw [hop2Cov_m4_eq hm]; exact Or.inr (Or.inl ⟨hym3, hgt2, hlt⟩)⟩
      | inr hge =>
        refine ⟨m - 5, nat_sub_lt_self (by decide) hm5, ?_⟩; rw [hop2Cov_m5_eq hm]
        cases Nat.eq_or_lt_of_le hge with
        | inl he => exact Or.inr (Or.inr (Or.inl (by rw [← he, hym3])))
        | inr hlt => exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [Nat.le_antisymm (nat_le_sub_1 hpx) (by rw [← nat_sub_2_add_1 hm2]; exact hlt), hym3]))))

private theorem hop2Cov_mid_rows {m px py : Nat} (hm : 8 ≤ m) (hpx : px < m) (hy2 : 2 ≤ py) (hy4 : py ≤ m - 4) :
    ∃ j, j < m ∧ hop2Cov m j (px, py) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hm3 : 3 ≤ m := Nat.le_trans (by decide) hm
  have hm4 : 4 ≤ m := Nat.le_trans (by decide) hm
  have hm5 : 5 ≤ m := Nat.le_trans (by decide) hm
  have hm6 : 6 ≤ m := Nat.le_trans (by decide) hm
  have hpy : py < m := Nat.lt_of_le_of_lt hy4 (nat_sub_lt_self (by decide) hm4)
  cases Nat.lt_or_ge px (m - 2) with
  | inr hge =>
    have hpx21 : px = m - 2 ∨ px = m - 1 := by
      cases Nat.eq_or_lt_of_le hge with
      | inl he => exact Or.inl he.symm
      | inr hlt => exact Or.inr (Nat.le_antisymm (nat_le_sub_1 hpx) (by rw [← nat_sub_2_add_1 hm2]; exact hlt))
    cases Nat.decEq py 2 with
    | isTrue h =>
      refine ⟨1, Nat.lt_of_lt_of_le (by decide) hm, ?_⟩; rw [hop2Cov_1_eq]
      rcases hpx21 with hx | hx; exact Or.inr (Or.inl (by rw [hx, h])); exact Or.inr (Or.inr (by rw [hx, h]))
    | isFalse h2 =>
      cases Nat.decEq py 3 with
      | isTrue h3 =>
        refine ⟨0, hm0, ?_⟩; rw [hop2Cov_0_eq]
        rcases hpx21 with hx | hx; exact Or.inr (Or.inr (Or.inl (by rw [hx, h3]))); exact Or.inr (Or.inr (Or.inr (by rw [hx, h3])))
      | isFalse h3 =>
        have hy4' : 4 ≤ py := Nat.lt_of_le_of_ne (Nat.lt_of_le_of_ne hy2 (fun h => h2 h.symm)) (fun h => h3 h.symm)
        let j := py - 2
        have hj2 : 2 ≤ j := nat_le_sub_of_add_le hy4'
        have hj_eq : j + 2 = py := nat_sub_add_cancel (Nat.le_trans (by decide) hy4')
        have hj6 : j ≤ m - 6 := nat_le_sub_of_add_le (by
          have := nat_add_le_add_right hy4 4; rw [nat_sub_add_cancel hm4, ← hj_eq, Nat.add_assoc] at this; exact this)
        refine ⟨j, Nat.lt_of_le_of_lt hj6 (nat_sub_lt_self (by decide) hm6), ?_⟩
        rw [hop2Cov_mid_eq hj2 hj6]
        rcases hpx21 with hx | hx
        · exact Or.inr (Or.inr (Or.inl (by rw [hx, hj_eq])))
        · exact Or.inr (Or.inr (Or.inr (by rw [hx, hj_eq])))
  | inl hlt2 =>
    cases Nat.lt_or_ge (m - 1 - py) px with
    | inr hle =>
      cases Nat.decEq py (m - 4) with
      | isTrue h4 =>
        have hpx3 : px ≤ 3 := by
          rw [h4] at hle
          have : m - 1 - (m - 4) = 3 := nat_sub_eq_of_eq_add (by rw [Nat.add_comm]; exact (nat_sub_k_add (a := 1) (b := 3) hm4).symm)
          rw [this] at hle; exact hle
        exact ⟨m - 4, nat_sub_lt_self (by decide) hm4, by rw [hop2Cov_m4_eq hm]; exact Or.inl ⟨h4, hpx3⟩⟩
      | isFalse h4 =>
        cases Nat.decEq py (m - 5) with
        | isTrue h5 =>
          have hpx4 : px ≤ 4 := by
            rw [h5] at hle
            have : m - 1 - (m - 5) = 4 := nat_sub_eq_of_eq_add (by rw [Nat.add_comm]; exact (nat_sub_k_add (a := 1) (b := 4) hm5).symm)
            rw [this] at hle; exact hle
          exact ⟨m - 5, nat_sub_lt_self (by decide) hm5, by rw [hop2Cov_m5_eq hm]; exact Or.inl ⟨h5, hpx4⟩⟩
        | isFalse h5 =>
          have hy6 : py ≤ m - 6 := nat_le_sub_of_lt_sub (Nat.lt_of_le_of_ne (nat_le_sub_of_lt_sub (Nat.lt_of_le_of_ne hy4 h4) hm5) h5) hm6
          exact ⟨py, hpy, by rw [hop2Cov_mid_eq hy2 hy6]; exact Or.inl ⟨rfl, hle⟩⟩
    | inl hgt =>
      have hy_ne2 : py ≠ 2 := by
        intro h2; rw [h2] at hgt
        have : m - 1 - 2 = m - 3 := nat_sub_eq_of_eq_add (nat_sub_3_add_2 hm3).symm
        rw [this] at hgt
        exact Nat.not_le_of_gt hlt2 (by rw [← nat_sub_k_add (a := 2) (b := 1) hm3]; exact hgt)
      have hy3 : 3 ≤ py := Nat.lt_of_le_of_ne hy2 (fun h => hy_ne2 h.symm)
      cases Nat.decEq py (m - 4) with
      | isTrue h4 =>
        have hpx4 : 4 ≤ px := by
          rw [h4] at hgt
          have : m - 1 - (m - 4) = 3 := nat_sub_eq_of_eq_add (by rw [Nat.add_comm]; exact (nat_sub_k_add (a := 1) (b := 3) hm4).symm)
          rw [this] at hgt; exact hgt
        exact ⟨m - 5, nat_sub_lt_self (by decide) hm5, by rw [hop2Cov_m5_eq hm]; exact Or.inr (Or.inl ⟨h4, hpx4, hlt2⟩)⟩
      | isFalse h4 =>
        let j := py - 1
        have hj2 : 2 ≤ j := nat_le_sub_of_add_le hy3
        have hj_eq : j + 1 = py := nat_sub_add_cancel (Nat.le_trans (by decide) hy3)
        have hj6 : j ≤ m - 6 := nat_le_sub_of_add_le (by
          have hy5 : py ≤ m - 5 := nat_le_sub_of_lt_sub (Nat.lt_of_le_of_ne hy4 h4) hm5
          have := nat_add_le_add_right hy5 5; rw [nat_sub_add_cancel hm5, ← hj_eq, Nat.add_assoc] at this; exact this)
        have hpx_lo : m - 1 - j ≤ px := by
          have hle1 : py ≤ m - 1 := Nat.le_trans hy4 (Nat.le_of_lt (nat_sub_lt_sub_of_gt (by decide) hm4))
          have h1 : m - 1 - py + 1 = m - 1 - j := nat_add_right_cancel (by
            rw [Nat.add_assoc, Nat.add_comm 1 j, hj_eq, nat_sub_add_cancel hle1,
                nat_sub_add_cancel (Nat.le_trans (Nat.sub_le py 1) hle1)])
          rw [← h1]; exact hgt
        exact ⟨j, Nat.lt_of_le_of_lt hj6 (nat_sub_lt_self (by decide) hm6), by rw [hop2Cov_mid_eq hj2 hj6]; exact Or.inr (Or.inl ⟨hj_eq.symm, hpx_lo, hlt2⟩)⟩

private theorem hop2Cov_complete {k : Nat} (hk : 4 ≤ k) {p : Nat × Nat} (hp : InSq (2 * k) p) :
    ∃ j, j < 2 * k ∧ hop2Cov (2 * k) j p := by
  let m := 2 * k
  have hm : 8 ≤ m := nat_two_mul_ge hk
  cases p with | mk px py =>
  cases Nat.decEq py 0 with
  | isTrue hy0 => exact hop2Cov_lo hm hp.1 (Or.inl hy0)
  | isFalse hy0 =>
    cases Nat.decEq py 1 with
    | isTrue hy1 => exact hop2Cov_lo hm hp.1 (Or.inr hy1)
    | isFalse hy1 =>
      have hy2 : 2 ≤ py := Nat.lt_of_le_of_ne (nat_pos_of_ne_zero hy0) (fun h => hy1 h.symm)
      cases Nat.decEq py (m - 1) with
      | isTrue h => exact hop2Cov_hi hk hp.1 (Or.inl h)
      | isFalse hm1 =>
        cases Nat.decEq py (m - 2) with
        | isTrue h => exact hop2Cov_hi hk hp.1 (Or.inr (Or.inl h))
        | isFalse hm2 =>
          cases Nat.decEq py (m - 3) with
          | isTrue h => exact hop2Cov_hi hk hp.1 (Or.inr (Or.inr h))
          | isFalse hm3 =>
            have hy4 : py ≤ m - 4 := nat_le_sub_of_lt_sub (Nat.lt_of_le_of_ne
              (nat_le_sub_of_lt_sub (Nat.lt_of_le_of_ne (nat_le_sub_of_lt_sub
                (nat_lt_sub1_of_ne hp.2 hm1) (Nat.le_trans (by decide) hm)) hm2) (Nat.le_trans (by decide) hm)) hm3) (Nat.le_trans (by decide) hm)
            exact hop2Cov_mid_rows hm hp.1 hy2 hy4

private theorem nat_div4 (n : Nat) : ∃ r rem, rem < 4 ∧ n = 4 * r + rem := by
  induction n with
  | zero => exact ⟨0, 0, by decide, rfl⟩
  | succ n ih =>
    rcases ih with ⟨r, rem, hrem, rfl⟩
    cases Nat.decEq (rem + 1) 4 with
    | isTrue h4 =>
      refine ⟨r + 1, 0, by decide, ?_⟩
      show 4 * r + rem + 1 = 4 * (r + 1) + 0
      rw [Nat.add_assoc, h4, nat_mul_add_one 4 r]; rfl
    | isFalse h4 => exact ⟨r, rem + 1, Nat.lt_of_le_of_ne hrem h4, by rw [Nat.add_assoc]⟩

private theorem nat_lt_of_mul4_lt {a b : Nat} (h : 4 * a < 4 * b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl h' => exact h'
  | inr h' => exact False.elim (Nat.not_le_of_gt h (by rw [Nat.mul_comm 4 b, Nat.mul_comm 4 a]; exact nat_mul_le_mul_right h' 4))

private theorem nat_even6_hmul {m : Nat} (hm : 6 ≤ m) :
    (m - 6) * (m + 1) + (3 * m + 6) + (m + m) = m * m := by
  have h3m2 : 3 * m + (m + m) = 5 * m := by
    rw [← Nat.add_assoc, nat_add_one_mul 3 m, nat_add_one_mul 4 m]
  calc (m - 6) * (m + 1) + (3 * m + 6) + (m + m)
    _ = ((m - 6) * m + (m - 6)) + (3 * m + 6) + (m + m) := by rw [Nat.mul_add, Nat.mul_one]
    _ = (m - 6) * m + ((m - 6) + 6) + (3 * m + (m + m)) := by
      rw [Nat.add_assoc ((m - 6) * m) (m - 6) (3 * m + 6),
          Nat.add_comm (3 * m) 6, ← Nat.add_assoc (m - 6) 6 (3 * m),
          ← Nat.add_assoc ((m - 6) * m) ((m - 6) + 6) (3 * m),
          Nat.add_assoc ((m - 6) * m + ((m - 6) + 6)) (3 * m) (m + m)]
    _ = (m - 6) * m + m + 5 * m := by rw [nat_sub_add_cancel hm, h3m2]
    _ = (m - 6) * m + 6 * m := by rw [Nat.add_assoc, Nat.add_comm m (5 * m), nat_add_one_mul 5 m]
    _ = (m - 6 + 6) * m := (nat_add_mul (m - 6) 6 m).symm
    _ = m * m := by rw [nat_sub_add_cancel hm]

private theorem hop2_j_split {m j : Nat} (hm : 8 ≤ m) (hj : j < m) :
    j = 0 ∨ j = 1 ∨ j = m - 5 ∨ j = m - 4 ∨ j = m - 3 ∨ j = m - 2 ∨ j = m - 1 ∨
    (j ≤ m - 6 ∧ ((∃ r, j = 4 + 4 * r) ∨ (∃ r, j = 5 + 4 * r) ∨ (∃ r, j = 2 + 4 * r) ∨ (∃ r, j = 3 + 4 * r))) := by
  cases Nat.decEq j 0 with | isTrue h => exact Or.inl h | isFalse hj0 =>
  cases Nat.decEq j 1 with | isTrue h => exact Or.inr (Or.inl h) | isFalse hj1 =>
  cases Nat.decEq j (m - 5) with | isTrue h => exact Or.inr (Or.inr (Or.inl h)) | isFalse hjm5 =>
  cases Nat.decEq j (m - 4) with | isTrue h => exact Or.inr (Or.inr (Or.inr (Or.inl h))) | isFalse hjm4 =>
  cases Nat.decEq j (m - 3) with | isTrue h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))) | isFalse hjm3 =>
  cases Nat.decEq j (m - 2) with | isTrue h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) | isFalse hjm2 =>
  cases Nat.decEq j (m - 1) with | isTrue h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) | isFalse hjm1 =>
  have hj6 : j ≤ m - 6 := nat_le_sub_of_lt_sub (Nat.lt_of_le_of_ne (nat_le_sub_of_lt_sub (Nat.lt_of_le_of_ne
    (nat_le_sub_of_lt_sub (Nat.lt_of_le_of_ne (nat_le_sub_of_lt_sub (Nat.lt_of_le_of_ne
      (nat_le_sub_of_lt_sub (nat_lt_sub1_of_ne hj hjm1) (Nat.le_trans (by decide) hm)) hjm2)
      (Nat.le_trans (by decide) hm)) hjm3) (Nat.le_trans (by decide) hm)) hjm4)
      (Nat.le_trans (by decide) hm)) hjm5) (Nat.le_trans (by decide) hm)
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hj6, ?_⟩))))))
  rcases nat_div4 j with ⟨r, rem, hrem, hjeq⟩
  rcases lt4_cases hrem with rfl | rfl | rfl | rfl
  · have hr0 : 0 < r := by cases r with | zero => rw [Nat.mul_zero, Nat.add_zero] at hjeq; exact False.elim (hj0 hjeq) | succ _ => exact Nat.zero_lt_succ _
    exact Or.inl ⟨r - 1, by rw [hjeq, Nat.add_zero, Nat.add_comm 4, nat_mul_add_one 4 (r - 1), nat_sub_add_cancel hr0]⟩
  · have hr0 : 0 < r := by cases r with | zero => rw [Nat.mul_zero, Nat.zero_add] at hjeq; exact False.elim (hj1 hjeq) | succ _ => exact Nat.zero_lt_succ _
    exact Or.inr (Or.inl ⟨r - 1, by rw [hjeq, show (5 : Nat) = 1 + 4 from rfl, Nat.add_assoc, Nat.add_comm 4, nat_mul_add_one 4 (r - 1), nat_sub_add_cancel hr0, Nat.add_comm]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨r, by rw [hjeq, Nat.add_comm]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨r, by rw [hjeq, Nat.add_comm]⟩))

private theorem even6R2_len_4q {q : Nat} (hq : 2 ≤ q) :
    let m := 4 * q; let k := 2 * q
    (m + 1 + (q - 2) * (m + 1) + (k + 3) + (q - 1) * (m + 1)) +
      (k + (k + 1) + (q - 2) * (m + 1) + (3 * k + 2)) + (m + (q - 2) * (m + 1) + m) = m * m := by
  let m := 4 * q; let k := 2 * q
  have hm_eq : m = 2 * k := by show 4 * q = 2 * (2 * q); rw [← nat_mul_assoc]
  have hm : 6 ≤ m := Nat.le_trans (by decide : 6 ≤ 8) (by rw [hm_eq]; exact nat_two_mul_ge (nat_two_mul_ge hq))
  have hq_sum : 1 + (q - 2) + (q - 1) + (q - 2) + (q - 2) = m - 6 := by
    have hq1 : 1 ≤ q := Nat.le_trans (by decide) hq
    have h4 : ∀ a b : Nat, (a + 2) + (b + 1) + (a + 2) + (a + 2) = 1 + a + b + a + a + 6 := fun a b => by
      rw [← Nat.add_assoc (a + 2) b 1, add_swap_r a 2 b, Nat.add_assoc (a + b) 2 1,
          ← Nat.add_assoc (a + b + 3) a 2, add_swap_r (a + b) 3 a, Nat.add_assoc (a + b + a) 3 2,
          ← Nat.add_assoc (a + b + a + 5) a 2, add_swap_r (a + b + a) 5 a, Nat.add_assoc (a + b + a + a) 5 2,
          show (5 : Nat) + 2 = 1 + 6 from rfl, ← Nat.add_assoc,
          Nat.add_comm (a + b + a + a) 1, ← Nat.add_assoc 1 (a + b + a) a, ← Nat.add_assoc 1 (a + b) a, ← Nat.add_assoc 1 a b]
    exact (nat_sub_eq_of_eq_add (by
      calc 4 * q = q + q + q + q := by rw [Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.one_mul]
        _ = (q - 2 + 2) + (q - 1 + 1) + (q - 2 + 2) + (q - 2 + 2) := by rw [nat_sub_add_cancel hq, nat_sub_add_cancel hq1]
        _ = 1 + (q - 2) + (q - 1) + (q - 2) + (q - 2) + 6 := h4 (q - 2) (q - 1))).symm
  have h6k : (k + 3) + k + (k + 1) + (3 * k + 2) = 3 * m + 6 := by
    have h3m : 3 * m = 6 * k := by show 3 * (4 * q) = 6 * (2 * q); rw [← nat_mul_assoc, ← nat_mul_assoc]
    rw [h3m]
    calc k + 3 + k + (k + 1) + (3 * k + 2)
      _ = (k + k + k + 3 * k) + (3 + 1 + 2) := by
        rw [add_swap_r k 3 k, ← Nat.add_assoc (k + k + 3) k 1, add_swap_r (k + k) 3 k,
            Nat.add_assoc (k + k + k) 3 1, ← Nat.add_assoc (k + k + k + 4) (3 * k) 2,
            add_swap_r (k + k + k) 4 (3 * k), Nat.add_assoc (k + k + k + 3 * k) 4 2]
      _ = 6 * k + 6 := by rw [show k + k + k = 3 * k from by rw [Nat.succ_mul, Nat.succ_mul, Nat.one_mul], ← nat_add_mul]
  dsimp only; rw [← nat_even6_hmul hm, ← h6k, ← hq_sum, nat_add_mul, nat_add_mul, nat_add_mul, nat_add_mul, Nat.one_mul]
  have hre : ∀ a b c d e f g h i j : Nat,
      (a + b + c + d) + (e + f + g + h) + (i + j + i) = (a + b + d + g + j) + (c + e + f + h) + (i + i) := fun a b c d e f g h i j => by
    have h1 : e + f + g + h = g + (e + f + h) := by rw [add_swap_r (e + f) g h, Nat.add_comm (e + f + h) g]
    have h2 : c + (e + f + h) = c + e + f + h := by rw [← Nat.add_assoc c (e + f) h, ← Nat.add_assoc c e f]
    have h3 : i + j + i = j + (i + i) := by rw [add_swap_r i j i, Nat.add_comm (i + i) j]
    rw [add_swap_r (a + b) c d, h1, Nat.add_assoc (a + b + d) c (g + (e + f + h)),
        ← Nat.add_assoc c g (e + f + h), Nat.add_comm c g, Nat.add_assoc g c (e + f + h),
        h2, ← Nat.add_assoc (a + b + d) g (c + e + f + h), h3,
        Nat.add_assoc (a + b + d + g) (c + e + f + h) (j + (i + i)),
        ← Nat.add_assoc (c + e + f + h) j (i + i), Nat.add_comm (c + e + f + h) j,
        Nat.add_assoc j (c + e + f + h) (i + i), ← Nat.add_assoc (a + b + d + g) j _,
        ← Nat.add_assoc (a + b + d + g + j) (c + e + f + h) (i + i)]
  exact hre (m + 1) ((q - 2) * (m + 1)) (k + 3) ((q - 1) * (m + 1)) k (k + 1) ((q - 2) * (m + 1)) (3 * k + 2) m ((q - 2) * (m + 1))

private theorem even6R2_seg_4q {q : Nat} (hq : 2 ≤ q) :
    let m := 4 * q
    Seg (even6R2 m) (0, 0) (0, 0) (m * m) (InSq m) := by
  let m := 4 * q; let k := 2 * q
  have hm_eq : m = 2 * k := by show 4 * q = 2 * (2 * q); rw [← nat_mul_assoc]
  have hk : 4 ≤ k := nat_two_mul_ge hq
  have hm : 8 ≤ m := by rw [hm_eq]; exact nat_two_mul_ge hk
  have h5_end : 5 + 4 * (q - 2) = m - 3 := (nat_sub_eq_of_eq_add (show 4 * q = 5 + 4 * (q - 2) + 3 from by
    rw [Nat.add_comm 5 (4 * (q - 2)), Nat.add_assoc, show (5 : Nat) + 3 = 4 * 2 from rfl, ← Nat.mul_add, nat_sub_add_cancel hq])).symm
  have h2_end : 2 + 4 * (q - 1) = m - 2 := (nat_sub_eq_of_eq_add (show 4 * q = 2 + 4 * (q - 1) + 2 from by
    rw [Nat.add_comm 2 (4 * (q - 1)), Nat.add_assoc, show (2 : Nat) + 2 = 4 * 1 from rfl, ← Nat.mul_add, nat_sub_add_cancel (Nat.le_trans (by decide) hq)])).symm
  have h3_end : 3 + 4 * (q - 2) = m - 5 := (nat_sub_eq_of_eq_add (show 4 * q = 3 + 4 * (q - 2) + 5 from by
    rw [Nat.add_comm 3 (4 * (q - 2)), Nat.add_assoc, show (3 : Nat) + 5 = 4 * 2 from rfl, ← Nat.mul_add, nat_sub_add_cancel hq])).symm
  have h4_end : 4 + 4 * (q - 2) = m - 4 := (nat_sub_eq_of_eq_add (show 4 * q = 4 + 4 * (q - 2) + 4 from by
    rw [Nat.add_comm 4 (4 * (q - 2)), Nat.add_assoc, show (4 : Nat) + 4 = 4 * 2 from rfl, ← Nat.mul_add, nat_sub_add_cancel hq])).symm
  have c5 := hop2_chain4 hm 5 (q - 2) (by decide) (by rw [h5_end]; exact Nat.le_of_lt (nat_sub_3_lt_sub_2 (Nat.le_trans (by decide) hm)))
  rw [h5_end] at c5
  have c2 := hop2_chain4 hm 2 (q - 1) (Nat.le_refl 2) (Nat.le_of_eq h2_end)
  rw [h2_end] at c2
  have c3 := hop2_chain4 hm 3 (q - 2) (by decide) (by rw [h3_end]; exact Nat.le_of_lt (nat_sub_lt_sub_of_gt (by decide) (Nat.le_trans (by decide) hm)))
  rw [h3_end] at c3
  have c4 := hop2_chain4 hm 4 (q - 2) (by decide) (by rw [h4_end]; exact Nat.le_of_lt (nat_sub_lt_sub_of_gt (by decide) (Nat.le_trans (by decide) hm)))
  rw [h4_end] at c4
  have h_m3 : Seg (even6R2 m) (0, m - 3) (0, 2) (k + 3) (hop2Cov m (m - 3)) := by rw [hm_eq]; exact hop2_m3 hk
  have h_m2 : Seg (even6R2 m) (0, m - 2) (0, m - 1) k (hop2Cov m (m - 2)) := by rw [hm_eq]; exact hop2_m2 hk
  have h_m1 : Seg (even6R2 m) (0, m - 1) (0, 3) (k + 1) (hop2Cov m (m - 1)) := by rw [hm_eq]; exact hop2_m1 hk
  have h_m5 : Seg (even6R2 m) (0, m - 5) (0, 1) (3 * k + 2) (hop2Cov m (m - 5)) := by rw [hm_eq]; exact hop2_m5 hk
  have htr := Seg.trans (Seg.trans (Seg.trans (Seg.trans (Seg.trans (hop2_0 hm) c5) h_m3) c2)
    (Seg.trans (Seg.trans (Seg.trans h_m2 h_m1) c3) h_m5)) (Seg.trans (Seg.trans (hop2_1 hm) c4) (hop2_m4 hm))
  refine Seg.weaken (Seg.castLen (even6R2_len_4q hq) htr) fun p hp => ?_
  rcases hop2Cov_complete hk (by rw [← hm_eq]; exact hp) with ⟨j, hj, hcov⟩
  rw [← hm_eq] at hj hcov
  rcases hop2_j_split hm hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨hj6, ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hcov))))
  · exact Or.inr (Or.inl (Or.inl hcov))
  · exact Or.inl (Or.inr (Or.inr hcov))
  · exact Or.inr (Or.inr hcov)
  · exact Or.inl (Or.inl (Or.inl (Or.inr hcov)))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl hcov))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr hcov))))
  · exact Or.inr (Or.inl (Or.inr ⟨r, nat_lt_of_mul4_lt (nat_lt_of_add_lt_add_left (by rw [h4_end]; exact Nat.lt_of_le_of_lt hj6 (nat_sub_lt_sub_of_gt (by decide) (Nat.le_trans (by decide) hm)))), hcov⟩))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨r, nat_lt_of_mul4_lt (nat_lt_of_add_lt_add_left (by rw [h5_end]; exact Nat.lt_of_le_of_lt hj6 (nat_sub_lt_sub_of_gt (by decide) (Nat.le_trans (by decide) hm)))), hcov⟩))))
  · exact Or.inl (Or.inl (Or.inr ⟨r, nat_lt_of_mul4_lt (nat_lt_of_add_lt_add_left (by rw [h2_end]; exact Nat.lt_of_le_of_lt hj6 (nat_sub_lt_sub_of_gt (by decide) (Nat.le_trans (by decide) hm)))), hcov⟩))
  · exact Or.inl (Or.inr (Or.inl (Or.inr ⟨r, nat_lt_of_mul4_lt (nat_lt_of_add_lt_add_left (by rw [h3_end]; exact Nat.lt_of_le_of_lt hj6 (nat_sub_lt_sub_of_gt (by decide) (Nat.le_trans (by decide) hm)))), hcov⟩)))

private theorem even6R2_len_4q2 {q : Nat} (hq : 2 ≤ q) :
    let m := 4 * q + 2; let k := 2 * q + 1
    (m + 1 + (q - 2) * (m + 1) + (3 * k + 2) + m) +
      ((q - 1) * (m + 1) + k + (k + 1) + (q - 1) * (m + 1)) +
      ((k + 3) + (q - 1) * (m + 1) + m) = m * m := by
  let m := 4 * q + 2; let k := 2 * q + 1
  have hm_eq : m = 2 * k := by show 4 * q + 2 = 2 * (2 * q + 1); rw [Nat.mul_add, Nat.mul_one, ← nat_mul_assoc]
  have hm : 6 ≤ m := Nat.le_trans (by decide : 6 ≤ 8) (by rw [hm_eq]; exact nat_two_mul_ge (Nat.le_trans (nat_two_mul_ge hq) (Nat.le_succ _)))
  have hq_sum : 1 + (q - 2) + (q - 1) + (q - 1) + (q - 1) = m - 6 := by
    have hq1 : 1 ≤ q := Nat.le_trans (by decide) hq
    have h4 : ∀ a b : Nat, (a + 2) + (b + 1) + (b + 1) + (b + 1) + 2 = 1 + a + b + b + b + 6 := fun a b => by
      rw [← Nat.add_assoc (a + 2) b 1, add_swap_r a 2 b, Nat.add_assoc (a + b) 2 1,
          ← Nat.add_assoc (a + b + 3) b 1, add_swap_r (a + b) 3 b, Nat.add_assoc (a + b + b) 3 1,
          ← Nat.add_assoc (a + b + b + 4) b 1, add_swap_r (a + b + b) 4 b, Nat.add_assoc (a + b + b + b) 4 1,
          Nat.add_assoc (a + b + b + b) 5 2, show (5 : Nat) + 2 = 1 + 6 from rfl, ← Nat.add_assoc,
          Nat.add_comm (a + b + b + b) 1, ← Nat.add_assoc 1 (a + b + b) b, ← Nat.add_assoc 1 (a + b) b, ← Nat.add_assoc 1 a b]
    exact (nat_sub_eq_of_eq_add (by
      calc 4 * q + 2 = q + q + q + q + 2 := by rw [Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.one_mul]
        _ = (q - 2 + 2) + (q - 1 + 1) + (q - 1 + 1) + (q - 1 + 1) + 2 := by rw [nat_sub_add_cancel hq, nat_sub_add_cancel hq1]
        _ = 1 + (q - 2) + (q - 1) + (q - 1) + (q - 1) + 6 := h4 (q - 2) (q - 1))).symm
  have h6k : (3 * k + 2) + k + (k + 1) + (k + 3) = 3 * m + 6 := by
    have h3m : 3 * m = 6 * k := by rw [hm_eq, ← nat_mul_assoc]
    rw [h3m]
    calc 3 * k + 2 + k + (k + 1) + (k + 3)
      _ = (3 * k + k + k + k) + (2 + 1 + 3) := by
        rw [add_swap_r (3 * k) 2 k, ← Nat.add_assoc (3 * k + k + 2) k 1, add_swap_r (3 * k + k) 2 k,
            Nat.add_assoc (3 * k + k + k) 2 1, ← Nat.add_assoc (3 * k + k + k + 3) k 3,
            add_swap_r (3 * k + k + k) 3 k, Nat.add_assoc (3 * k + k + k + k) 3 3]
      _ = 6 * k + 6 := by rw [nat_add_one_mul 3 k, nat_add_one_mul 4 k, nat_add_one_mul 5 k]
  dsimp only; rw [← nat_even6_hmul hm, ← h6k, ← hq_sum, nat_add_mul, nat_add_mul, nat_add_mul, nat_add_mul, Nat.one_mul]
  have hre : ∀ a b c d e f g h i j : Nat,
      (a + b + c + d) + (e + f + g + h) + (i + j + d) = (a + b + e + h + j) + (c + f + g + i) + (d + d) := fun a b c d e f g h i j => by
    have h1 : e + f + g + h = (e + h) + (f + g) := by rw [Nat.add_assoc e f g, add_swap_r e (f + g) h]
    have h2 : c + d + (f + g) = c + f + g + d := by rw [add_swap_r c d (f + g), ← Nat.add_assoc c f g]
    have h3 : i + j + d = j + (i + d) := by rw [Nat.add_comm i j, Nat.add_assoc j i d]
    rw [Nat.add_assoc (a + b) c d, h1, Nat.add_assoc (a + b) (c + d) ((e + h) + (f + g)),
        ← Nat.add_assoc (c + d) (e + h) (f + g), Nat.add_comm (c + d) (e + h),
        Nat.add_assoc (e + h) (c + d) (f + g), h2, ← Nat.add_assoc (a + b) (e + h) (c + f + g + d),
        ← Nat.add_assoc (a + b + (e + h)) (c + f + g) d, h3,
        Nat.add_assoc (a + b + (e + h) + (c + f + g)) d (j + (i + d)),
        ← Nat.add_assoc d j (i + d), Nat.add_comm d j, Nat.add_assoc j d (i + d),
        Nat.add_comm d (i + d), Nat.add_assoc i d d,
        Nat.add_assoc (a + b + (e + h)) (c + f + g) (j + (i + (d + d))),
        ← Nat.add_assoc (c + f + g) j (i + (d + d)), Nat.add_comm (c + f + g) j,
        Nat.add_assoc j (c + f + g) (i + (d + d)),
        ← Nat.add_assoc (a + b + (e + h)) j _, ← Nat.add_assoc (c + f + g) i (d + d),
        ← Nat.add_assoc (a + b) e h, ← Nat.add_assoc (a + b + e + h + j) (c + f + g + i) (d + d)]
  exact hre (m + 1) ((q - 2) * (m + 1)) (3 * k + 2) m ((q - 1) * (m + 1)) k (k + 1) ((q - 1) * (m + 1)) (k + 3) ((q - 1) * (m + 1))

private theorem even6R2_seg_4q2 {q : Nat} (hq : 2 ≤ q) :
    let m := 4 * q + 2
    Seg (even6R2 m) (0, 0) (0, 0) (m * m) (InSq m) := by
  let m := 4 * q + 2; let k := 2 * q + 1
  have hm_eq : m = 2 * k := by show 4 * q + 2 = 2 * (2 * q + 1); rw [Nat.mul_add, Nat.mul_one, ← nat_mul_assoc]
  have hk : 4 ≤ k := Nat.le_trans (nat_two_mul_ge hq) (Nat.le_succ _)
  have hm : 8 ≤ m := by rw [hm_eq]; exact nat_two_mul_ge hk
  have h5_end : 5 + 4 * (q - 2) = m - 5 := (nat_sub_eq_of_eq_add (show 4 * q + 2 = 5 + 4 * (q - 2) + 5 from by
    rw [Nat.add_comm 5 (4 * (q - 2)), Nat.add_assoc, show (5 : Nat) + 5 = 4 * 2 + 2 from rfl, ← Nat.add_assoc, ← Nat.mul_add, nat_sub_add_cancel hq])).symm
  have h4_end : 4 + 4 * (q - 1) = m - 2 := (nat_sub_eq_of_eq_add (show 4 * q + 2 = 4 + 4 * (q - 1) + 2 from by
    rw [Nat.add_comm 4 (4 * (q - 1)), nat_mul_add_one 4 (q - 1), nat_sub_add_cancel (Nat.le_trans (by decide) hq)])).symm
  have h3_end : 3 + 4 * (q - 1) = m - 3 := (nat_sub_eq_of_eq_add (show 4 * q + 2 = 3 + 4 * (q - 1) + 3 from by
    rw [Nat.add_comm 3 (4 * (q - 1)), Nat.add_assoc, show (3 : Nat) + 3 = 4 * 1 + 2 from rfl, ← Nat.add_assoc, ← Nat.mul_add, nat_sub_add_cancel (Nat.le_trans (by decide) hq)])).symm
  have h2_end : 2 + 4 * (q - 1) = m - 4 := (nat_sub_eq_of_eq_add (show 4 * q + 2 = 2 + 4 * (q - 1) + 4 from by
    rw [Nat.add_comm 2 (4 * (q - 1)), Nat.add_assoc, show (2 : Nat) + 4 = 4 * 1 + 2 from rfl, ← Nat.add_assoc, ← Nat.mul_add, nat_sub_add_cancel (Nat.le_trans (by decide) hq)])).symm
  have c5 := hop2_chain4 hm 5 (q - 2) (by decide) (by rw [h5_end]; exact Nat.le_of_lt (nat_sub_lt_sub_of_gt (by decide) (Nat.le_trans (by decide) hm)))
  rw [h5_end] at c5
  have c4 := hop2_chain4 hm 4 (q - 1) (by decide) (Nat.le_of_eq h4_end)
  rw [h4_end] at c4
  have c3 := hop2_chain4 hm 3 (q - 1) (by decide) (by rw [h3_end]; exact Nat.le_of_lt (nat_sub_3_lt_sub_2 (Nat.le_trans (by decide) hm)))
  rw [h3_end] at c3
  have c2 := hop2_chain4 hm 2 (q - 1) (Nat.le_refl 2) (by rw [h2_end]; exact Nat.le_of_lt (nat_sub_lt_sub_of_gt (by decide) (Nat.le_trans (by decide) hm)))
  rw [h2_end] at c2
  have h_m5 : Seg (even6R2 m) (0, m - 5) (0, 1) (3 * k + 2) (hop2Cov m (m - 5)) := by rw [hm_eq]; exact hop2_m5 hk
  have h_m2 : Seg (even6R2 m) (0, m - 2) (0, m - 1) k (hop2Cov m (m - 2)) := by rw [hm_eq]; exact hop2_m2 hk
  have h_m1 : Seg (even6R2 m) (0, m - 1) (0, 3) (k + 1) (hop2Cov m (m - 1)) := by rw [hm_eq]; exact hop2_m1 hk
  have h_m3 : Seg (even6R2 m) (0, m - 3) (0, 2) (k + 3) (hop2Cov m (m - 3)) := by rw [hm_eq]; exact hop2_m3 hk
  have htr := Seg.trans (Seg.trans (Seg.trans (Seg.trans (Seg.trans (hop2_0 hm) c5) h_m5) (hop2_1 hm))
    (Seg.trans (Seg.trans (Seg.trans c4 h_m2) h_m1) c3)) (Seg.trans (Seg.trans h_m3 c2) (hop2_m4 hm))
  refine Seg.weaken (Seg.castLen (even6R2_len_4q2 hq) htr) fun p hp => ?_
  rcases hop2Cov_complete hk (by rw [← hm_eq]; exact hp) with ⟨j, hj, hcov⟩
  rw [← hm_eq] at hj hcov
  rcases hop2_j_split hm hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨hj6, ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hcov))))
  · exact Or.inl (Or.inl (Or.inr hcov))
  · exact Or.inl (Or.inl (Or.inl (Or.inr hcov)))
  · exact Or.inr (Or.inr hcov)
  · exact Or.inr (Or.inl (Or.inl hcov))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr hcov))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr hcov)))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl ⟨r, nat_lt_of_mul4_lt (nat_lt_of_add_lt_add_left (by rw [h4_end]; exact Nat.lt_of_le_of_lt hj6 (nat_sub_lt_sub_of_gt (by decide) (Nat.le_trans (by decide) hm)))), hcov⟩))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨r, nat_lt_of_mul4_lt (nat_lt_of_add_lt_add_left (by rw [h5_end]; exact Nat.lt_of_le_of_lt hj6 (nat_sub_lt_sub_of_gt (by decide) (Nat.le_trans (by decide) hm)))), hcov⟩))))
  · exact Or.inr (Or.inl (Or.inr ⟨r, nat_lt_of_mul4_lt (nat_lt_of_add_lt_add_left (by rw [h2_end]; exact Nat.lt_of_le_of_lt hj6 (nat_sub_lt_sub_of_gt (by decide) (Nat.le_trans (by decide) hm)))), hcov⟩))
  · exact Or.inl (Or.inr (Or.inr ⟨r, nat_lt_of_mul4_lt (nat_lt_of_add_lt_add_left (by rw [h3_end]; exact Nat.lt_of_le_of_lt hj6 (nat_sub_lt_sub_of_gt (by decide) (Nat.le_trans (by decide) hm)))), hcov⟩))

private theorem even6R2_seg {k : Nat} (hk : 4 ≤ k) :
    Seg (even6R2 (2 * k)) (0, 0) (0, 0) ((2 * k) * (2 * k)) (InSq (2 * k)) := by
  have hgo : ∀ n : Nat, (∃ q, n = 2 * q) ∨ (∃ q, n = 2 * q + 1) := by
    intro n; induction n with
    | zero => exact Or.inl ⟨0, rfl⟩
    | succ n ih => rcases ih with ⟨q, rfl⟩ | ⟨q, rfl⟩; exact Or.inr ⟨q, rfl⟩; exact Or.inl ⟨q + 1, by rw [Nat.mul_succ]⟩
  rcases hgo k with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hq : 2 ≤ q := by
      cases Nat.lt_or_ge q 2 with
      | inr h => exact h
      | inl hlt =>
        have : 2 * q < 4 := by rw [Nat.mul_comm 2 q]; exact nat_mul_lt_mul_right hlt (by decide)
        exact False.elim (Nat.not_le_of_gt this hk)
    have h4q : 2 * (2 * q) = 4 * q := by rw [← nat_mul_assoc]
    rw [h4q]; exact even6R2_seg_4q hq
  · have hq : 2 ≤ q := by
      cases Nat.lt_or_ge q 2 with
      | inr h => exact h
      | inl hlt =>
        have hq1 : q ≤ 1 := Nat.le_of_succ_le_succ hlt
        have : 2 * q + 1 ≤ 3 := Nat.succ_le_succ (nat_two_mul_ge hq1)
        exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 3 < 4) hk) this)
    have h4q2 : 2 * (2 * q + 1) = 4 * q + 2 := by rw [Nat.mul_add, Nat.mul_one, ← nat_mul_assoc]
    rw [h4q2]; exact even6R2_seg_4q2 hq

private theorem even6R2_seg_m6 : Seg (even6R2 6) (0, 0) (0, 0) (6 * 6) (InSq 6) := by
  let chk (i j : Nat) : Bool :=
    let t := idx6c2 i j
    let q := iterN (even6R2 6) t (0, 0)
    Nat.ble (t + 1) 36 && Nat.beq q.1 i && Nat.beq q.2 j
  let row (i : Nat) : Bool :=
    chk i 0 && chk i 1 && chk i 2 && chk i 3 && chk i 4 && chk i 5
  have hall : row 0 && row 1 && row 2 && row 3 && row 4 && row 5 = true := rfl
  have hrow : ∀ {i : Nat}, i < 6 → row i = true := by
    intro i hi
    have h01234 := (splitBoth hall).1; have h5 := (splitBoth hall).2
    have h0123 := (splitBoth h01234).1; have h4 := (splitBoth h01234).2
    have h012 := (splitBoth h0123).1; have h3 := (splitBoth h0123).2
    have h01 := (splitBoth h012).1; have h2 := (splitBoth h012).2
    have h0 := (splitBoth h01).1; have h1 := (splitBoth h01).2
    cases i with | zero => exact h0 | succ i =>
    cases i with | zero => exact h1 | succ i =>
    cases i with | zero => exact h2 | succ i =>
    cases i with | zero => exact h3 | succ i =>
    cases i with | zero => exact h4 | succ i =>
    cases i with | zero => exact h5 | succ i =>
      exact False.elim (Nat.not_lt_zero i (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
        (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)))))))
  have hchk : ∀ {i j : Nat}, i < 6 → j < 6 → chk i j = true := by
    intro i j hi hj
    have hr := hrow hi
    have h01234 := (splitBoth hr).1; have h5 := (splitBoth hr).2
    have h0123 := (splitBoth h01234).1; have h4 := (splitBoth h01234).2
    have h012 := (splitBoth h0123).1; have h3 := (splitBoth h0123).2
    have h01 := (splitBoth h012).1; have h2 := (splitBoth h012).2
    have h0 := (splitBoth h01).1; have h1 := (splitBoth h01).2
    cases j with | zero => exact h0 | succ j =>
    cases j with | zero => exact h1 | succ j =>
    cases j with | zero => exact h2 | succ j =>
    cases j with | zero => exact h3 | succ j =>
    cases j with | zero => exact h4 | succ j =>
    cases j with | zero => exact h5 | succ j =>
      exact False.elim (Nat.not_lt_zero j (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
        (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))))))
  refine ⟨rfl, fun p hp => ?_⟩
  cases p with | mk i j =>
  have hc := hchk hp.1 hp.2
  have h12 := (splitBoth hc).1; have h3 := (splitBoth hc).2
  have h1 := (splitBoth h12).1; have h2 := (splitBoth h12).2
  refine ⟨idx6c2 i j, nat_le_of_ble h1, ?_⟩
  have hq1 := nat_eq_of_beq h2
  have hq2 := nat_eq_of_beq h3
  cases hq : iterN (even6R2 6) (idx6c2 i j) (0, 0) with
  | mk a b => rw [hq] at hq1 hq2; dsimp only at hq1 hq2; rw [hq1, hq2]

private theorem even6_step_cycles {k : Nat} (hk : 3 ≤ k) :
    IsDirectedHamiltonianCycle (2 * k) (even6Step (2 * k) .c0) ∧
    IsDirectedHamiltonianCycle (2 * k) (even6Step (2 * k) .c1) ∧
    IsDirectedHamiltonianCycle (2 * k) (even6Step (2 * k) .c2) := by
  let m := 2 * k
  have hm : 6 ≤ m := nat_two_mul_ge hk
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hc0 : IsDirectedHamiltonianCycle m (even6Step m .c0) :=
    hamCycle_of_return_map hm0 (fun v _ => permStep_is_bump m (even6Perm m v) .c0 v)
      (fun _ hv => even6Inv_in hm0 .c0 hv) (fun _ hv => even6Step_inv hm .c0 hv)
      (fun _ hp => even6_ret_c0 hm hp) (fun p _ => even6R0_in hm p) (even6R0_seg hk)
  have hc1 : IsDirectedHamiltonianCycle m (even6Step m .c1) :=
    hamCycle_of_return_map hm0 (fun v _ => permStep_is_bump m (even6Perm m v) .c1 v)
      (fun _ hv => even6Inv_in hm0 .c1 hv) (fun _ hv => even6Step_inv hm .c1 hv)
      (fun _ hp => even6_ret_c1 hm hp) (fun _ hp => even6R1_in hm hp) (even6R1_seg hk)
  have hc2_seg : Seg (even6R2 m) (0, 0) (0, 0) (m * m) (InSq m) := by
    cases Nat.decEq k 3 with
    | isTrue hk3 =>
      have hm6 : m = 6 := by show 2 * k = 6; rw [hk3]
      rw [hm6]; exact even6R2_seg_m6
    | isFalse hk3 => exact even6R2_seg (Nat.lt_of_le_of_ne hk (fun h => hk3 h.symm))
  have hc2 : IsDirectedHamiltonianCycle m (even6Step m .c2) :=
    hamCycle_of_return_map hm0 (fun v _ => permStep_is_bump m (even6Perm m v) .c2 v)
      (fun _ hv => even6Inv_in hm0 .c2 hv) (fun _ hv => even6Step_inv hm .c2 hv)
      (fun _ hp => even6_ret_c2 hm hp) (fun _ hp => even6R2_in hm hp) hc2_seg
  exact ⟨hc0, hc1, hc2⟩

/-- Every even directed 3D torus `(Z / (2k) Z)³` with `k ≥ 2` admits a decomposition into three
    arc-disjoint directed Hamiltonian cycles. -/
theorem even_torus_three_hamiltonian_cycles (k : Nat) (hk : 2 ≤ k) :
    HasThreeHamiltonianCycles (2 * k) := by
  cases Nat.decEq k 2 with
  | isTrue hk2 => rw [hk2]; exact even4_cycles
  | isFalse hk2 =>
    have hk3 : 3 ≤ k := Nat.lt_of_le_of_ne hk (fun h => hk2 h.symm)
    have ⟨hc0, hc1, hc2⟩ := even6_step_cycles hk3
    exact hasThree_of_perm (Nat.le_trans (by decide) (nat_two_mul_ge hk3)) (even6Perm (2 * k)) hc0 hc1 hc2

/-! ## 5. Complete Necessary & Sufficient Theorem (`m ≥ 2 : ↔ 3 ≤ m`) & Division-Free M5–M7 `UInt64` Router -/

private theorem nat_even_or_odd (n : Nat) : (∃ k, n = 2 * k) ∨ (∃ k, n = 2 * k + 1) := by
  induction n with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ n ih =>
    rcases ih with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact Or.inr ⟨k, rfl⟩
    · exact Or.inl ⟨k + 1, by rw [Nat.mul_succ]⟩

/-- Complete necessary and sufficient characterization for Knuth's directed 3D torus
    Hamiltonian arc-decomposition problem (2026): for every modulus `m ≥ 2`, the directed
    3D torus `(Z / m Z)³` decomposes into three arc-disjoint directed Hamiltonian cycles
    if and only if `3 ≤ m`. -/
theorem directed_torus_three_hamiltonian_cycles_iff (m : Nat) (hm : 2 ≤ m) :
    HasThreeHamiltonianCycles m ↔ 3 ≤ m := by
  constructor
  · intro h
    cases Nat.lt_or_ge m 3 with
    | inr h3 => exact h3
    | inl hlt =>
      have hm2 : m = 2 := Nat.le_antisymm (Nat.le_of_succ_le_succ hlt) hm
      rw [hm2] at h
      exact False.elim (torus_impossible_m2 h)
  · intro h3
    rcases nat_even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : 2 ≤ k := by
        cases Nat.lt_or_ge k 2 with
        | inr h => exact h
        | inl hlt =>
          have hk1 : k ≤ 1 := Nat.le_of_succ_le_succ hlt
          have h2k : 2 * k ≤ 2 := nat_two_mul_ge hk1
          exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 2 < 3) h3) h2k)
      exact even_torus_three_hamiltonian_cycles k hk
    · have hk : 1 ≤ k := by
        cases k with
        | zero => exact False.elim (Nat.not_le_of_gt (by decide : 2 * 0 + 1 < 3) h3)
        | succ k' => exact Nat.succ_le_succ (Nat.zero_le k')
      exact odd_torus_three_hamiltonian_cycles k hk

/-- Unified local `S_3` routing permutation `σ(m, v) ∈ {0..5}` for all moduli `m ≥ 3`. -/
def torusRoutePerm (m : Nat) (v : TorusV) : Nat :=
  if m % 2 = 1 then oddPerm m v
  else if m = 4 then even4Perm m v
  else even6Perm m v

/-- Unified mathematical one-step transition on `(Z / m Z)³` for color `c` and modulus `m ≥ 3`. -/
def torusRouteStep (m : Nat) (c : Coord3) (v : TorusV) : TorusV :=
  permStep m (torusRoutePerm m v) c v

private theorem hamCycle_congr {m : Nat} {f g : TorusV → TorusV} (heq : ∀ v, f v = g v)
    (hf : IsDirectedHamiltonianCycle m f) : IsDirectedHamiltonianCycle m g := by
  have hiter : ∀ n v, iterN f n v = iterN g n v := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro v; show iterN f n (f v) = iterN g n (g v); rw [heq v, ih (g v)]
  refine ⟨fun v hv => by rw [← heq v]; exact hf.1 v hv, by rw [← hiter]; exact hf.2.1, fun v hv => ?_⟩
  rcases hf.2.2 v hv with ⟨t, ht, htv⟩
  exact ⟨t, ht, by rw [← hiter]; exact htv⟩

/-- Explicit M1–M4 universal decomposition theorem for the unified router `torusRouteStep`:
    for every `m ≥ 3`, the three maps `torusRouteStep m .c0`, `.c1`, `.c2` are arc-disjoint
    directed Hamiltonian cycles partitioning all `3m³` directed arcs of `(Z / m Z)³`. -/
theorem torusRoute_hamiltonian_decomposition (m : Nat) (hm : 3 ≤ m) :
    IsDirectedHamiltonianCycle m (torusRouteStep m .c0) ∧
    IsDirectedHamiltonianCycle m (torusRouteStep m .c1) ∧
    IsDirectedHamiltonianCycle m (torusRouteStep m .c2) ∧
    (∀ v, InTorus m v →
      torusRouteStep m .c0 v ≠ torusRouteStep m .c1 v ∧
      torusRouteStep m .c0 v ≠ torusRouteStep m .c2 v ∧
      torusRouteStep m .c1 v ≠ torusRouteStep m .c2 v) := by
  have hm2 : 2 ≤ m := Nat.le_trans (by decide) hm
  have hdisj : ∀ v, InTorus m v →
      torusRouteStep m .c0 v ≠ torusRouteStep m .c1 v ∧
      torusRouteStep m .c0 v ≠ torusRouteStep m .c2 v ∧
      torusRouteStep m .c1 v ≠ torusRouteStep m .c2 v := fun v hv => by
    have hne := bumpTorus_ne hm2 hv
    unfold torusRouteStep permStep
    cases torusRoutePerm m v with
    | zero => exact ⟨hne.1, hne.2.1, hne.2.2⟩
    | succ p => cases p with
      | zero => exact ⟨hne.2.1, hne.1, hne.2.2.symm⟩
      | succ p => cases p with
        | zero => exact ⟨hne.1.symm, hne.2.2, hne.2.1⟩
        | succ p => cases p with
          | zero => exact ⟨hne.2.2, hne.1.symm, hne.2.1.symm⟩
          | succ p => cases p with
            | zero => exact ⟨hne.2.1.symm, hne.2.2.symm, hne.1⟩
            | succ _ => exact ⟨hne.2.2.symm, hne.2.1.symm, hne.1.symm⟩
  rcases nat_even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hmod : (2 * k) % 2 = 0 := by rw [Nat.mul_comm 2 k]; exact mod_mul_zero k 2 (by decide)
    have hmod_ne : (2 * k) % 2 ≠ 1 := by rw [hmod]; decide
    cases Nat.decEq k 2 with
    | isTrue hk2 =>
      subst hk2
      have hstep : ∀ c v, even4Step c v = torusRouteStep (2 * 2) c v := fun c v => by
        unfold even4Step torusRouteStep torusRoutePerm
        rw [iteFalse0 hmod_ne, iteTrue0 rfl]
      exact ⟨hamCycle_congr (hstep .c0) (even4_cycle .c0),
             hamCycle_congr (hstep .c1) (even4_cycle .c1),
             hamCycle_congr (hstep .c2) (even4_cycle .c2), hdisj⟩
    | isFalse hk2 =>
      have hk : 2 ≤ k := by
        cases Nat.lt_or_ge k 2 with
        | inr h => exact h
        | inl hlt =>
          have h2k : 2 * k ≤ 2 := nat_two_mul_ge (Nat.le_of_succ_le_succ hlt)
          exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 2 < 3) hm) h2k)
      have hk3 : 3 ≤ k := Nat.lt_of_le_of_ne hk (fun h => hk2 h.symm)
      have hm6 : 6 ≤ 2 * k := nat_two_mul_ge hk3
      have hne4 : 2 * k ≠ 4 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 4 < 6) hm6)
      have hstep : ∀ c v, even6Step (2 * k) c v = torusRouteStep (2 * k) c v := fun c v => by
        unfold even6Step torusRouteStep torusRoutePerm
        rw [iteFalse0 hmod_ne, iteFalse0 hne4]
      have ⟨hc0, hc1, hc2⟩ := even6_step_cycles hk3
      exact ⟨hamCycle_congr (hstep .c0) hc0, hamCycle_congr (hstep .c1) hc1, hamCycle_congr (hstep .c2) hc2, hdisj⟩
  · have hk : 1 ≤ k := by
      cases k with
      | zero => exact False.elim (Nat.not_le_of_gt (by decide : 2 * 0 + 1 < 3) hm)
      | succ k' => exact Nat.succ_le_succ (Nat.zero_le k')
    have hmod : (2 * k + 1) % 2 = 1 := by rw [Nat.mul_comm 2 k, mod_mul_add k 1 2 (by decide)]
    have hstep : ∀ c v, oddStep (2 * k + 1) c v = torusRouteStep (2 * k + 1) c v := fun c v => by
      unfold oddStep torusRouteStep torusRoutePerm
      rw [iteTrue0 hmod]
    have ⟨hc0, hc1, hc2⟩ := odd_step_cycles hk
    exact ⟨hamCycle_congr (hstep .c0) hc0, hamCycle_congr (hstep .c1) hc1, hamCycle_congr (hstep .c2) hc2, hdisj⟩

/-! ### M5–M7 Division-Free Unboxed `UInt64` Router Kernel -/

private def u64Lt (a b : UInt64) : Bool :=
  if a < b then true else false

private def u64Eq (a b : UInt64) : Bool :=
  if a < b then false else if b < a then false else true

private def u64IsOdd (m : UInt64) : Bool :=
  u64Lt 0 (m * 9223372036854775808)

private def incMod64 (m x : UInt64) : UInt64 :=
  let x1 := x + 1
  if u64Eq x1 m then 0 else x1

private def addMod64 (m a b : UInt64) : UInt64 :=
  let ab := a + b
  if u64Lt ab m then ab else ab - m

private def pick3 (c d0 d1 d2 : UInt64) : UInt64 :=
  if u64Lt c 1 then d0 else if u64Lt c 2 then d1 else d2

private def permDir64 (p c : UInt64) : UInt64 :=
  if u64Lt p 1 then pick3 c 0 1 2
  else if u64Lt p 2 then pick3 c 0 2 1
  else if u64Lt p 3 then pick3 c 1 0 2
  else if u64Lt p 4 then pick3 c 1 2 0
  else if u64Lt p 5 then pick3 c 2 0 1
  else pick3 c 2 1 0

private def lStarPerm64 (m i j : UInt64) : UInt64 :=
  let m1 := m - 1
  let m2 := m - 2
  if u64Eq i m1 then
    if u64Eq j 0 then 4 else if u64Eq j m1 then 5 else 1
  else if u64Eq j m1 then
    if u64Eq i 0 then 3 else if u64Eq i m2 then 4 else 5
  else if u64Eq (i + j) m2 then
    if u64Eq i m2 then 3 else 2
  else 0

private def routePerm64 (m i j k : UInt64) : UInt64 :=
  let s := addMod64 m (addMod64 m i j) k
  let m1 := m - 1
  if u64IsOdd m then
    if u64Eq s 0 then 0
    else if u64Eq s m1 then (if u64Eq i 0 then 3 else 5)
    else (if u64Eq i m1 then 2 else 4)
  else if u64Eq m 4 then
    if u64Eq s 0 then lStarPerm64 m i j
    else if u64Eq s 1 then 3
    else 4
  else
    let m2 := m - 2
    if u64Eq s 0 then lStarPerm64 m i j
    else if u64Eq s 1 then (if u64Eq k 2 then 1 else 3)
    else if u64Eq s 2 then (if u64Eq i m2 then 1 else 0)
    else if u64Eq s 3 then (if u64Eq j m2 then 5 else 0)
    else if u64Eq s 4 then (if u64Eq i 0 then 1 else 0)
    else 0

/-- M5 division-free unboxed `UInt64` router kernel for all moduli `3 ≤ m < 2²⁰`.
    Given pre-wrapped coordinates `i, j, k < m` and color `c < 3`, returns the next
    torus vertex packed as `ni * 2⁴⁰ + nj * 2²⁰ + nk` using only word addition,
    subtraction, multiplication, and unsigned comparison (zero `%`, `/`, or runtime calls). -/
def torusStep64 (m c i j k : UInt64) : UInt64 :=
  let a := permDir64 (routePerm64 m i j k) c
  let ni := if u64Lt a 1 then incMod64 m i else i
  let nj := if u64Eq a 1 then incMod64 m j else j
  let nk := if u64Eq a 2 then incMod64 m k else k
  ni * 1099511627776 + nj * 1048576 + nk

private theorem u64_add_toNat {a b : UInt64} (h : a.toNat + b.toNat < 18446744073709551616) :
    (a + b).toNat = a.toNat + b.toNat := modSmall h

private theorem u64_mul_def (a b : UInt64) :
    (a * b).toNat = (a.toNat * b.toNat) % 18446744073709551616 := rfl

private theorem u64_mul_toNat {a b : UInt64} (h : a.toNat * b.toNat < 18446744073709551616) :
    (a * b).toNat = a.toNat * b.toNat := modSmall h

private theorem u64_sub_toNat {a b : UInt64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have ha : a.toNat < 18446744073709551616 := a.toBitVec.toFin.isLt
  have hb : b.toNat ≤ 18446744073709551616 := Nat.le_of_lt b.toBitVec.toFin.isLt
  have hsum : 18446744073709551616 - b.toNat + a.toNat =
      1 * 18446744073709551616 + (a.toNat - b.toNat) := by
    have hadd : (18446744073709551616 - b.toNat + a.toNat) + b.toNat =
        (1 * 18446744073709551616 + (a.toNat - b.toNat)) + b.toNat := by
      rw [add_swap_r, nat_sub_add_cancel hb, Nat.one_mul, Nat.add_assoc, nat_sub_add_cancel h]
    exact nat_add_right_cancel hadd
  change (18446744073709551616 - b.toNat + a.toNat) % 18446744073709551616 = a.toNat - b.toNat
  rw [hsum, mod_mul_add 1 _ 18446744073709551616 (by decide)]
  exact modSmall (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha)

private theorem u64Lt_true {a b : UInt64} (h : a.toNat < b.toNat) : u64Lt a b = true := by
  unfold u64Lt; exact iteTrue0 h

private theorem u64Lt_false {a b : UInt64} (h : ¬ a.toNat < b.toNat) : u64Lt a b = false := by
  unfold u64Lt; exact iteFalse0 h

private theorem u64Eq_true {a b : UInt64} (h : a.toNat = b.toNat) : u64Eq a b = true := by
  unfold u64Eq
  have h1 : ¬ (a < b) := by show ¬ (a.toNat < b.toNat); rw [h]; exact Nat.lt_irrefl _
  have h2 : ¬ (b < a) := by show ¬ (b.toNat < a.toNat); rw [h]; exact Nat.lt_irrefl _
  rw [iteFalse0 h1, iteFalse0 h2]

private theorem bif_true {α : Sort _} (a b : α) : (if (true = true) then a else b) = a := rfl
private theorem bif_false {α : Sort _} (a b : α) : (if (false = true) then a else b) = b := rfl

private theorem u64Eq_false {a b : UInt64} (h : a.toNat ≠ b.toNat) : u64Eq a b = false := by
  unfold u64Eq
  cases Nat.lt_or_ge a.toNat b.toNat with
  | inl hlt => exact iteTrue0 hlt
  | inr hge =>
    have h1 : ¬ (a < b) := Nat.not_lt_of_ge hge
    have h2 : b < a := Nat.lt_of_le_of_ne hge h.symm
    rw [iteFalse0 h1, iteTrue0 h2]

private theorem u64IsOdd_true {m : UInt64} (h : m.toNat % 2 = 1) : u64IsOdd m = true := by
  have h2_63 : (9223372036854775808 : UInt64).toNat = 9223372036854775808 := by decide
  have h2h : 2 * 9223372036854775808 = 18446744073709551616 := by decide
  rcases nat_even_or_odd m.toNat with ⟨q, hq⟩ | ⟨q, hq⟩
  · rw [hq, Nat.mul_comm 2 q, mod_mul_zero q 2 (by decide)] at h; exact False.elim (Nat.noConfusion h)
  · unfold u64IsOdd
    have hmul : (m * 9223372036854775808).toNat = 9223372036854775808 := by
      rw [u64_mul_def, h2_63, hq, nat_add_mul, Nat.one_mul, Nat.mul_comm 2 q, nat_mul_assoc, h2h,
          mod_mul_add q _ 18446744073709551616 (by decide)]
    exact u64Lt_true (by rw [hmul]; decide)

private theorem u64IsOdd_false {m : UInt64} (h : m.toNat % 2 ≠ 1) : u64IsOdd m = false := by
  have h2_63 : (9223372036854775808 : UInt64).toNat = 9223372036854775808 := by decide
  have h2h : 2 * 9223372036854775808 = 18446744073709551616 := by decide
  rcases nat_even_or_odd m.toNat with ⟨q, hq⟩ | ⟨q, hq⟩
  · unfold u64IsOdd
    have hmul : (m * 9223372036854775808).toNat = 0 := by
      rw [u64_mul_def, h2_63, hq, Nat.mul_comm 2 q, nat_mul_assoc, h2h]
      exact mod_mul_zero q 18446744073709551616 (by decide)
    exact u64Lt_false (by rw [hmul]; exact Nat.lt_irrefl 0)
  · rw [hq, Nat.mul_comm 2 q, mod_mul_add q 1 2 (by decide)] at h
    exact False.elim (h rfl)

private theorem incMod64_toNat {m x : UInt64} (hm : m.toNat < 1048576) (hx : x.toNat < m.toNat) :
    (incMod64 m x).toNat = (x.toNat + 1) % m.toNat := by
  have hx1_lt : x.toNat + 1 < 18446744073709551616 :=
    Nat.lt_of_le_of_lt hx (Nat.lt_trans hm (by decide))
  have hx1 : (x + 1).toNat = x.toNat + 1 := u64_add_toNat hx1_lt
  unfold incMod64; dsimp only
  rw [inc_mod_eq hx]
  cases Nat.decEq (x.toNat + 1) m.toNat with
  | isTrue he =>
    rw [u64Eq_true (by rw [hx1]; exact he), bif_true, iteTrue0 he]; rfl
  | isFalse he =>
    rw [u64Eq_false (by rw [hx1]; exact he), bif_false, iteFalse0 he]; exact hx1

private theorem addMod64_toNat {m a b : UInt64} (hm : m.toNat < 1048576)
    (ha : a.toNat < m.toNat) (hb : b.toNat < m.toNat) :
    (addMod64 m a b).toNat = (a.toNat + b.toNat) % m.toNat := by
  have hab_lt : a.toNat + b.toNat < 18446744073709551616 :=
    Nat.lt_trans (nat_add_lt_add_left hb a.toNat)
      (Nat.lt_trans (nat_add_lt_add_right ha m.toNat)
        (Nat.lt_trans (nat_add_lt_add_left hm m.toNat)
          (Nat.lt_trans (nat_add_lt_add_right hm 1048576) (by decide))))
  have hab : (a + b).toNat = a.toNat + b.toNat := u64_add_toNat hab_lt
  unfold addMod64; dsimp only
  cases Nat.lt_or_ge (a.toNat + b.toNat) m.toNat with
  | inl hlt =>
    rw [u64Lt_true (by rw [hab]; exact hlt), bif_true]
    exact hab.trans (modSmall hlt).symm
  | inr hge =>
    rw [u64Lt_false (by rw [hab]; exact Nat.not_lt_of_ge hge), bif_false]
    have hsub : ((a + b) - m).toNat = a.toNat + b.toNat - m.toNat := by
      rw [u64_sub_toNat (by rw [hab]; exact hge), hab]
    rw [hsub]
    have hlt_m : a.toNat + b.toNat - m.toNat < m.toNat := by
      have h1 : a.toNat + b.toNat - m.toNat + m.toNat < m.toNat + m.toNat := by
        rw [nat_sub_add_cancel hge]
        exact Nat.lt_trans (nat_add_lt_add_left hb a.toNat) (nat_add_lt_add_right ha m.toNat)
      exact nat_le_of_add_le_add_right (c := m.toNat) (by
        change (a.toNat + b.toNat - m.toNat) + 1 + m.toNat ≤ m.toNat + m.toNat
        rw [Nat.add_assoc, Nat.add_comm 1 m.toNat, ← Nat.add_assoc]; exact h1)
    have hdecomp : a.toNat + b.toNat = 1 * m.toNat + (a.toNat + b.toNat - m.toNat) := by
      rw [Nat.one_mul, Nat.add_comm m.toNat, nat_sub_add_cancel hge]
    have hm0 : 0 < m.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
    calc a.toNat + b.toNat - m.toNat
      _ = (a.toNat + b.toNat - m.toNat) % m.toNat := (modSmall hlt_m).symm
      _ = (1 * m.toNat + (a.toNat + b.toNat - m.toNat)) % m.toNat := (mod_mul_add 1 _ m.toNat hm0).symm
      _ = (a.toNat + b.toNat) % m.toNat := congrArg (· % m.toNat) hdecomp.symm

private theorem lStarPerm64_toNat {m i j : UInt64} (hm3 : 3 ≤ m.toNat) (hm : m.toNat < 1048576)
    (hi : i.toNat < m.toNat) (hj : j.toNat < m.toNat) :
    (lStarPerm64 m i j).toNat = lStarPerm m.toNat i.toNat j.toNat := by
  have hm1 : 1 ≤ m.toNat := Nat.le_trans (by decide) hm3
  have hm2 : 2 ≤ m.toNat := Nat.le_trans (by decide) hm3
  have hm1_eq : (m - 1).toNat = m.toNat - 1 := u64_sub_toNat hm1
  have hm2_eq : (m - 2).toNat = m.toNat - 2 := u64_sub_toNat hm2
  have hij_eq : (i + j).toNat = i.toNat + j.toNat := u64_add_toNat
    (Nat.lt_trans (nat_add_lt_add_left hj i.toNat)
      (Nat.lt_trans (nat_add_lt_add_right hi m.toNat)
        (Nat.lt_trans (nat_add_lt_add_left hm m.toNat)
          (Nat.lt_trans (nat_add_lt_add_right hm 1048576) (by decide)))))
  unfold lStarPerm64 lStarPerm; dsimp only
  cases Nat.decEq i.toNat (m.toNat - 1) with
  | isTrue h1 =>
    rw [u64Eq_true (by rw [hm1_eq]; exact h1), bif_true, iteTrue0 h1]
    cases Nat.decEq j.toNat 0 with
    | isTrue h2 => rw [u64Eq_true h2, bif_true, iteTrue0 h2]; rfl
    | isFalse h2 =>
      rw [u64Eq_false h2, bif_false, iteFalse0 h2]
      cases Nat.decEq j.toNat (m.toNat - 1) with
      | isTrue h3 => rw [u64Eq_true (by rw [hm1_eq]; exact h3), bif_true, iteTrue0 h3]; rfl
      | isFalse h3 => rw [u64Eq_false (by rw [hm1_eq]; exact h3), bif_false, iteFalse0 h3]; rfl
  | isFalse h1 =>
    rw [u64Eq_false (by rw [hm1_eq]; exact h1), bif_false, iteFalse0 h1]
    cases Nat.decEq j.toNat (m.toNat - 1) with
    | isTrue h2 =>
      rw [u64Eq_true (by rw [hm1_eq]; exact h2), bif_true, iteTrue0 h2]
      cases Nat.decEq i.toNat 0 with
      | isTrue h3 => rw [u64Eq_true h3, bif_true, iteTrue0 h3]; rfl
      | isFalse h3 =>
        rw [u64Eq_false h3, bif_false, iteFalse0 h3]
        cases Nat.decEq i.toNat (m.toNat - 2) with
        | isTrue h4 => rw [u64Eq_true (by rw [hm2_eq]; exact h4), bif_true, iteTrue0 h4]; rfl
        | isFalse h4 => rw [u64Eq_false (by rw [hm2_eq]; exact h4), bif_false, iteFalse0 h4]; rfl
    | isFalse h2 =>
      rw [u64Eq_false (by rw [hm1_eq]; exact h2), bif_false, iteFalse0 h2]
      cases Nat.decEq (i.toNat + j.toNat) (m.toNat - 2) with
      | isTrue h3 =>
        rw [u64Eq_true (by rw [hij_eq, hm2_eq]; exact h3), bif_true, iteTrue0 h3]
        cases Nat.decEq i.toNat (m.toNat - 2) with
        | isTrue h4 => rw [u64Eq_true (by rw [hm2_eq]; exact h4), bif_true, iteTrue0 h4]; rfl
        | isFalse h4 => rw [u64Eq_false (by rw [hm2_eq]; exact h4), bif_false, iteFalse0 h4]; rfl
      | isFalse h3 => rw [u64Eq_false (by rw [hij_eq, hm2_eq]; exact h3), bif_false, iteFalse0 h3]; rfl

private theorem routePerm64_toNat {m i j k : UInt64} (hm3 : 3 ≤ m.toNat) (hm : m.toNat < 1048576)
    (hi : i.toNat < m.toNat) (hj : j.toNat < m.toNat) (hk : k.toNat < m.toNat) :
    (routePerm64 m i j k).toNat = torusRoutePerm m.toNat ⟨i.toNat, j.toNat, k.toNat⟩ := by
  have hm0 : 0 < m.toNat := Nat.lt_of_lt_of_le (by decide) hm3
  have hm1 : 1 ≤ m.toNat := Nat.le_trans (by decide) hm3
  have hm2 : 2 ≤ m.toNat := Nat.le_trans (by decide) hm3
  have hm1_eq : (m - 1).toNat = m.toNat - 1 := u64_sub_toNat hm1
  have hm2_eq : (m - 2).toNat = m.toNat - 2 := u64_sub_toNat hm2
  have hs_ij : (addMod64 m i j).toNat = (i.toNat + j.toNat) % m.toNat := addMod64_toNat hm hi hj
  have hs_eq : (addMod64 m (addMod64 m i j) k).toNat = layerSum m.toNat ⟨i.toNat, j.toNat, k.toNat⟩ := by
    rw [addMod64_toNat hm (by rw [hs_ij]; exact mod_lt_of_pos _ _ hm0) hk, hs_ij,
        mod_add_mod_left _ _ _ hm0]
    rfl
  unfold routePerm64 torusRoutePerm; dsimp only
  cases Nat.decEq (m.toNat % 2) 1 with
  | isTrue hodd =>
    rw [u64IsOdd_true hodd, bif_true, iteTrue0 hodd]
    unfold oddPerm; dsimp only
    cases Nat.decEq (layerSum m.toNat ⟨i.toNat, j.toNat, k.toNat⟩) 0 with
    | isTrue hs0 => rw [u64Eq_true (b := 0) (hs_eq.trans hs0), bif_true, iteTrue0 hs0]; rfl
    | isFalse hs0 =>
      rw [u64Eq_false (fun h => hs0 (hs_eq.symm.trans h)), bif_false, iteFalse0 hs0]
      cases Nat.decEq (layerSum m.toNat ⟨i.toNat, j.toNat, k.toNat⟩) (m.toNat - 1) with
      | isTrue hs1 =>
        rw [u64Eq_true (by rw [hs_eq, hm1_eq]; exact hs1), bif_true, iteTrue0 hs1]
        cases Nat.decEq i.toNat 0 with
        | isTrue hi0 => rw [u64Eq_true hi0, bif_true, iteTrue0 hi0]; rfl
        | isFalse hi0 => rw [u64Eq_false hi0, bif_false, iteFalse0 hi0]; rfl
      | isFalse hs1 =>
        rw [u64Eq_false (by rw [hs_eq, hm1_eq]; exact hs1), bif_false, iteFalse0 hs1]
        cases Nat.decEq i.toNat (m.toNat - 1) with
        | isTrue hi1 => rw [u64Eq_true (by rw [hm1_eq]; exact hi1), bif_true, iteTrue0 hi1]; rfl
        | isFalse hi1 => rw [u64Eq_false (by rw [hm1_eq]; exact hi1), bif_false, iteFalse0 hi1]; rfl
  | isFalse heven =>
    rw [u64IsOdd_false heven, bif_false, iteFalse0 heven]
    cases Nat.decEq m.toNat 4 with
    | isTrue hm4 =>
      rw [u64Eq_true hm4, bif_true, iteTrue0 hm4]
      unfold even4Perm; dsimp only
      cases Nat.decEq (layerSum m.toNat ⟨i.toNat, j.toNat, k.toNat⟩) 0 with
      | isTrue hs0 => rw [u64Eq_true (b := 0) (hs_eq.trans hs0), bif_true, iteTrue0 hs0]; exact lStarPerm64_toNat hm3 hm hi hj
      | isFalse hs0 =>
        rw [u64Eq_false (b := 0) (fun h => hs0 (hs_eq.symm.trans h)), bif_false, iteFalse0 hs0]
        cases Nat.decEq (layerSum m.toNat ⟨i.toNat, j.toNat, k.toNat⟩) 1 with
        | isTrue hs1 => rw [u64Eq_true (b := 1) (hs_eq.trans hs1), bif_true, iteTrue0 hs1]; rfl
        | isFalse hs1 => rw [u64Eq_false (b := 1) (fun h => hs1 (hs_eq.symm.trans h)), bif_false, iteFalse0 hs1]; rfl
    | isFalse hm4 =>
      rw [u64Eq_false hm4, bif_false, iteFalse0 hm4]
      unfold even6Perm; dsimp only
      cases Nat.decEq (layerSum m.toNat ⟨i.toNat, j.toNat, k.toNat⟩) 0 with
      | isTrue hs0 => rw [u64Eq_true (b := 0) (hs_eq.trans hs0), bif_true, iteTrue0 hs0]; exact lStarPerm64_toNat hm3 hm hi hj
      | isFalse hs0 =>
        rw [u64Eq_false (b := 0) (fun h => hs0 (hs_eq.symm.trans h)), bif_false, iteFalse0 hs0]
        cases Nat.decEq (layerSum m.toNat ⟨i.toNat, j.toNat, k.toNat⟩) 1 with
        | isTrue hs1 =>
          rw [u64Eq_true (b := 1) (hs_eq.trans hs1), bif_true, iteTrue0 hs1]
          cases Nat.decEq k.toNat 2 with
          | isTrue hk2 => rw [u64Eq_true hk2, bif_true, iteTrue0 hk2]; rfl
          | isFalse hk2 => rw [u64Eq_false hk2, bif_false, iteFalse0 hk2]; rfl
        | isFalse hs1 =>
          rw [u64Eq_false (b := 1) (fun h => hs1 (hs_eq.symm.trans h)), bif_false, iteFalse0 hs1]
          cases Nat.decEq (layerSum m.toNat ⟨i.toNat, j.toNat, k.toNat⟩) 2 with
          | isTrue hs2 =>
            rw [u64Eq_true (b := 2) (hs_eq.trans hs2), bif_true, iteTrue0 hs2]
            cases Nat.decEq i.toNat (m.toNat - 2) with
            | isTrue hi2 => rw [u64Eq_true (by rw [hm2_eq]; exact hi2), bif_true, iteTrue0 hi2]; rfl
            | isFalse hi2 => rw [u64Eq_false (by rw [hm2_eq]; exact hi2), bif_false, iteFalse0 hi2]; rfl
          | isFalse hs2 =>
            rw [u64Eq_false (b := 2) (fun h => hs2 (hs_eq.symm.trans h)), bif_false, iteFalse0 hs2]
            cases Nat.decEq (layerSum m.toNat ⟨i.toNat, j.toNat, k.toNat⟩) 3 with
            | isTrue hs3 =>
              rw [u64Eq_true (b := 3) (hs_eq.trans hs3), bif_true, iteTrue0 hs3]
              cases Nat.decEq j.toNat (m.toNat - 2) with
              | isTrue hj2 => rw [u64Eq_true (by rw [hm2_eq]; exact hj2), bif_true, iteTrue0 hj2]; rfl
              | isFalse hj2 => rw [u64Eq_false (by rw [hm2_eq]; exact hj2), bif_false, iteFalse0 hj2]; rfl
            | isFalse hs3 =>
              rw [u64Eq_false (b := 3) (fun h => hs3 (hs_eq.symm.trans h)), bif_false, iteFalse0 hs3]
              cases Nat.decEq (layerSum m.toNat ⟨i.toNat, j.toNat, k.toNat⟩) 4 with
              | isTrue hs4 =>
                rw [u64Eq_true (b := 4) (hs_eq.trans hs4), bif_true, iteTrue0 hs4]
                cases Nat.decEq i.toNat 0 with
                | isTrue hi0 => rw [u64Eq_true hi0, bif_true, iteTrue0 hi0]; rfl
                | isFalse hi0 => rw [u64Eq_false hi0, bif_false, iteFalse0 hi0]; rfl
              | isFalse hs4 => rw [u64Eq_false (b := 4) (fun h => hs4 (hs_eq.symm.trans h)), bif_false, iteFalse0 hs4]; rfl

private theorem packV64_toNat {ni nj nk : UInt64}
    (hi : ni.toNat < 1048576) (hj : nj.toNat < 1048576) (hk : nk.toNat < 1048576) :
    (ni * 1099511627776 + nj * 1048576 + nk).toNat =
      ni.toNat * 1099511627776 + nj.toNat * 1048576 + nk.toNat := by
  have h2_40 : (1099511627776 : UInt64).toNat = 1099511627776 := by decide
  have h2_20 : (1048576 : UInt64).toNat = 1048576 := by decide
  have h1 : ni.toNat * 1099511627776 < 1048576 * 1099511627776 := nat_mul_lt_mul_right hi (by decide)
  have h2 : nj.toNat * 1048576 < 1048576 * 1048576 := nat_mul_lt_mul_right hj (by decide)
  have h1w : ni.toNat * 1099511627776 < 18446744073709551616 := Nat.lt_trans h1 (by decide)
  have h2w : nj.toNat * 1048576 < 18446744073709551616 := Nat.lt_trans h2 (by decide)
  have hm1 : (ni * 1099511627776).toNat = ni.toNat * 1099511627776 := by
    rw [u64_mul_toNat (by rw [h2_40]; exact h1w), h2_40]
  have hm2 : (nj * 1048576).toNat = nj.toNat * 1048576 := by
    rw [u64_mul_toNat (by rw [h2_20]; exact h2w), h2_20]
  have h12 : ni.toNat * 1099511627776 + nj.toNat * 1048576 < 1048576 * 1099511627776 + 1048576 * 1048576 :=
    Nat.lt_trans (nat_add_lt_add_left h2 _) (nat_add_lt_add_right h1 _)
  have h12w : ni.toNat * 1099511627776 + nj.toNat * 1048576 < 18446744073709551616 := Nat.lt_trans h12 (by decide)
  have hm12 : (ni * 1099511627776 + nj * 1048576).toNat = ni.toNat * 1099511627776 + nj.toNat * 1048576 := by
    rw [u64_add_toNat (by rw [hm1, hm2]; exact h12w), hm1, hm2]
  have h123w : ni.toNat * 1099511627776 + nj.toNat * 1048576 + nk.toNat < 18446744073709551616 :=
    Nat.lt_trans (Nat.lt_trans (nat_add_lt_add_left hk _) (nat_add_lt_add_right h12 _)) (by decide)
  rw [u64_add_toNat (by rw [hm12]; exact h123w), hm12]

private theorem u64_step_of_dir {m i j k a : UInt64} (hm : m.toNat < 1048576)
    (hi : i.toNat < m.toNat) (hj : j.toNat < m.toNat) (hk : k.toNat < m.toNat) (ha : a.toNat < 3) :
    let v' := bumpTorus m.toNat (match a.toNat with | 0 => .c0 | 1 => .c1 | _ => .c2) ⟨i.toNat, j.toNat, k.toNat⟩
    let ni := if u64Lt a 1 then incMod64 m i else i
    let nj := if u64Eq a 1 then incMod64 m j else j
    let nk := if u64Eq a 2 then incMod64 m k else k
    (ni * 1099511627776 + nj * 1048576 + nk).toNat =
      v'.i * 1099511627776 + v'.j * 1048576 + v'.k ∧ InTorus m.toNat v' := by
  have hm0 : 0 < m.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  have hinc_i : (incMod64 m i).toNat = (i.toNat + 1) % m.toNat := incMod64_toNat hm hi
  have hinc_j : (incMod64 m j).toNat = (j.toNat + 1) % m.toNat := incMod64_toNat hm hj
  have hinc_k : (incMod64 m k).toNat = (k.toNat + 1) % m.toNat := incMod64_toNat hm hk
  have hi' : (incMod64 m i).toNat < 1048576 := by rw [hinc_i]; exact Nat.lt_trans (mod_lt_of_pos _ _ hm0) hm
  have hj' : (incMod64 m j).toNat < 1048576 := by rw [hinc_j]; exact Nat.lt_trans (mod_lt_of_pos _ _ hm0) hm
  have hk' : (incMod64 m k).toNat < 1048576 := by rw [hinc_k]; exact Nat.lt_trans (mod_lt_of_pos _ _ hm0) hm
  have hi0 : i.toNat < 1048576 := Nat.lt_trans hi hm
  have hj0 : j.toNat < 1048576 := Nat.lt_trans hj hm
  have hk0 : k.toNat < 1048576 := Nat.lt_trans hk hm
  cases h0 : a.toNat with
  | zero =>
    dsimp only
    rw [u64Lt_true (by rw [h0]; decide), bif_true,
        u64Eq_false (by rw [h0]; decide), bif_false,
        u64Eq_false (by rw [h0]; decide), bif_false]
    refine ⟨?_, bumpTorus_inTorus hm0 .c0 ⟨hi, hj, hk⟩⟩
    rw [packV64_toNat hi' hj0 hk0, hinc_i]; rfl
  | succ a1 =>
    cases a1 with
    | zero =>
      dsimp only
      rw [u64Lt_false (by rw [h0]; decide), bif_false,
          u64Eq_true h0, bif_true,
          u64Eq_false (by rw [h0]; decide), bif_false]
      refine ⟨?_, bumpTorus_inTorus hm0 .c1 ⟨hi, hj, hk⟩⟩
      rw [packV64_toNat hi0 hj' hk0, hinc_j]; rfl
    | succ a2 =>
      cases a2 with
      | zero =>
        dsimp only
        rw [u64Lt_false (by rw [h0]; decide), bif_false,
            u64Eq_false (by rw [h0]; decide), bif_false,
            u64Eq_true h0, bif_true]
        refine ⟨?_, bumpTorus_inTorus hm0 .c2 ⟨hi, hj, hk⟩⟩
        rw [packV64_toNat hi0 hj0 hk', hinc_k]; rfl
      | succ a3 =>
        rw [h0] at ha
        exact False.elim (Nat.not_lt_zero a3 (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ ha))))

private theorem u64_ext0 {a b : UInt64} (h : a.toNat = b.toNat) : a = b := by
  cases a with | ofBitVec av =>
  cases b with | ofBitVec bv =>
  cases av with | ofFin af =>
  cases bv with | ofFin bf =>
  cases af with | mk an ah =>
  cases bf with | mk bn bh =>
  dsimp [UInt64.toNat, BitVec.toNat] at h
  subst h; rfl

private theorem u64_lt3 {c : UInt64} (hc : c.toNat < 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  cases h : c.toNat with
  | zero => exact Or.inl (u64_ext0 h)
  | succ n => cases n with
    | zero => exact Or.inr (Or.inl (u64_ext0 h))
    | succ n => cases n with
      | zero => exact Or.inr (Or.inr (u64_ext0 h))
      | succ n => rw [h] at hc; exact False.elim (Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hc))))

private theorem u64_lt6 {p : UInt64} (hp : p.toNat < 6) :
    p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by
  cases h : p.toNat with
  | zero => exact Or.inl (u64_ext0 h)
  | succ n => cases n with
    | zero => exact Or.inr (Or.inl (u64_ext0 h))
    | succ n => cases n with
      | zero => exact Or.inr (Or.inr (Or.inl (u64_ext0 h)))
      | succ n => cases n with
        | zero => exact Or.inr (Or.inr (Or.inr (Or.inl (u64_ext0 h))))
        | succ n => cases n with
          | zero => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (u64_ext0 h)))))
          | succ n => cases n with
            | zero => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (u64_ext0 h)))))
            | succ n => rw [h] at hp; exact False.elim (Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hp)))))))

private theorem lStarPerm_lt6 (m i j : Nat) : lStarPerm m i j < 6 := by
  unfold lStarPerm
  split
  · split; decide; split <;> decide
  · split
    · split; decide; split <;> decide
    · split; (split <;> decide); decide

private theorem torusRoutePerm_lt6 (m : Nat) (v : TorusV) : torusRoutePerm m v < 6 := by
  unfold torusRoutePerm
  split
  · unfold oddPerm; dsimp only; split; decide; split; (split <;> decide); (split <;> decide)
  · split
    · unfold even4Perm; dsimp only; split; exact lStarPerm_lt6 m v.i v.j; split <;> decide
    · unfold even6Perm; dsimp only; split; exact lStarPerm_lt6 m v.i v.j; split; (split <;> decide)
      split; (split <;> decide); split; (split <;> decide); split; (split <;> decide); decide

private theorem permDir64_spec (m : Nat) (v : TorusV) {p c : UInt64} (hp : p.toNat < 6) (hc : c.toNat < 3) :
    (permDir64 p c).toNat < 3 ∧
    bumpTorus m (match (permDir64 p c).toNat with | 0 => .c0 | 1 => .c1 | _ => .c2) v =
      permStep m p.toNat (match c.toNat with | 0 => .c0 | 1 => .c1 | _ => .c2) v := by
  rcases u64_lt6 hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases u64_lt3 hc with rfl | rfl | rfl <;> exact ⟨by decide, rfl⟩

/-- M7 word-kernel soundness: for all moduli `3 ≤ m < 2²⁰`, colors `c < 3`, and pre-wrapped
    coordinates `i, j, k < m`, the division-free unboxed `UInt64` kernel `torusStep64`
    computes the exact packed successor vertex of `torusRouteStep` with zero overflow. -/
theorem m7_torusStep64_sound (m c i j k : UInt64)
    (hm3 : 3 ≤ m.toNat) (hm : m.toNat < 1048576) (hc : c.toNat < 3)
    (hi : i.toNat < m.toNat) (hj : j.toNat < m.toNat) (hk : k.toNat < m.toNat) :
    let cc : Coord3 := match c.toNat with | 0 => .c0 | 1 => .c1 | _ => .c2
    let v' := torusRouteStep m.toNat cc ⟨i.toNat, j.toNat, k.toNat⟩
    (torusStep64 m c i j k).toNat = v'.i * 1099511627776 + v'.j * 1048576 + v'.k ∧
    InTorus m.toNat v' := by
  have hp : (routePerm64 m i j k).toNat = torusRoutePerm m.toNat ⟨i.toNat, j.toNat, k.toNat⟩ :=
    routePerm64_toNat hm3 hm hi hj hk
  have hp6 : (routePerm64 m i j k).toNat < 6 := by rw [hp]; exact torusRoutePerm_lt6 m.toNat ⟨i.toNat, j.toNat, k.toNat⟩
  have hd := permDir64_spec m.toNat ⟨i.toNat, j.toNat, k.toNat⟩ hp6 hc
  have hstep := u64_step_of_dir (a := permDir64 (routePerm64 m i j k) c) hm hi hj hk hd.1
  have hv_eq : bumpTorus m.toNat (match (permDir64 (routePerm64 m i j k) c).toNat with | 0 => .c0 | 1 => .c1 | _ => .c2)
      ⟨i.toNat, j.toNat, k.toNat⟩ =
      torusRouteStep m.toNat (match c.toNat with | 0 => .c0 | 1 => .c1 | _ => .c2) ⟨i.toNat, j.toNat, k.toNat⟩ := by
    unfold torusRouteStep; rw [← hp]; exact hd.2
  dsimp only at hstep ⊢
  rw [hv_eq] at hstep
  exact hstep

private theorem packV_inj {a1 b1 c1 a2 b2 c2 : Nat}
    (hb1 : b1 < 1048576) (hc1 : c1 < 1048576)
    (hb2 : b2 < 1048576) (hc2 : c2 < 1048576)
    (heq : a1 * 1099511627776 + b1 * 1048576 + c1 = a2 * 1099511627776 + b2 * 1048576 + c2) :
    a1 = a2 ∧ b1 = b2 ∧ c1 = c2 := by
  have hB : 1048576 * 1048576 = 1099511627776 := by decide
  have hlt1 : b1 * 1048576 + c1 < 1099511627776 := by
    have h1 : b1 + 1 ≤ 1048576 := hb1
    have h2 : (b1 + 1) * 1048576 ≤ 1099511627776 := by rw [← hB]; exact nat_mul_le_mul_right h1 1048576
    rw [nat_add_mul, Nat.one_mul] at h2
    exact Nat.lt_of_lt_of_le (nat_add_lt_add_left hc1 _) h2
  have hlt2 : b2 * 1048576 + c2 < 1099511627776 := by
    have h1 : b2 + 1 ≤ 1048576 := hb2
    have h2 : (b2 + 1) * 1048576 ≤ 1099511627776 := by rw [← hB]; exact nat_mul_le_mul_right h1 1048576
    rw [nat_add_mul, Nat.one_mul] at h2
    exact Nat.lt_of_lt_of_le (nat_add_lt_add_left hc2 _) h2
  have ha : a1 = a2 := by
    cases Nat.lt_or_ge a1 a2 with
    | inl hlt =>
      have hle : (a1 + 1) * 1099511627776 ≤ a2 * 1099511627776 := nat_mul_le_mul_right hlt _
      rw [nat_add_mul, Nat.one_mul] at hle
      have hgt : a1 * 1099511627776 + (b1 * 1048576 + c1) < a2 * 1099511627776 + (b2 * 1048576 + c2) :=
        Nat.lt_of_lt_of_le (nat_add_lt_add_left hlt1 _) (Nat.le_trans hle (Nat.le_add_right _ _))
      rw [← Nat.add_assoc, ← Nat.add_assoc, heq] at hgt
      exact False.elim (Nat.lt_irrefl _ hgt)
    | inr hge =>
      cases Nat.eq_or_lt_of_le hge with
      | inl h => exact h.symm
      | inr hlt =>
        have hle : (a2 + 1) * 1099511627776 ≤ a1 * 1099511627776 := nat_mul_le_mul_right hlt _
        rw [nat_add_mul, Nat.one_mul] at hle
        have hgt : a2 * 1099511627776 + (b2 * 1048576 + c2) < a1 * 1099511627776 + (b1 * 1048576 + c1) :=
          Nat.lt_of_lt_of_le (nat_add_lt_add_left hlt2 _) (Nat.le_trans hle (Nat.le_add_right _ _))
        rw [← Nat.add_assoc, ← Nat.add_assoc, heq] at hgt
        exact False.elim (Nat.lt_irrefl _ hgt)
  rw [ha, Nat.add_assoc, Nat.add_assoc] at heq
  have hbc : b1 * 1048576 + c1 = b2 * 1048576 + c2 := nat_add_left_cancel heq
  have hb : b1 = b2 := by
    cases Nat.lt_or_ge b1 b2 with
    | inl hlt =>
      have hle : (b1 + 1) * 1048576 ≤ b2 * 1048576 := nat_mul_le_mul_right hlt _
      rw [nat_add_mul, Nat.one_mul] at hle
      have hgt : b1 * 1048576 + c1 < b2 * 1048576 + c2 :=
        Nat.lt_of_lt_of_le (nat_add_lt_add_left hc1 _) (Nat.le_trans hle (Nat.le_add_right _ _))
      rw [hbc] at hgt; exact False.elim (Nat.lt_irrefl _ hgt)
    | inr hge =>
      cases Nat.eq_or_lt_of_le hge with
      | inl h => exact h.symm
      | inr hlt =>
        have hle : (b2 + 1) * 1048576 ≤ b1 * 1048576 := nat_mul_le_mul_right hlt _
        rw [nat_add_mul, Nat.one_mul] at hle
        have hgt : b2 * 1048576 + c2 < b1 * 1048576 + c1 :=
          Nat.lt_of_lt_of_le (nat_add_lt_add_left hc2 _) (Nat.le_trans hle (Nat.le_add_right _ _))
        rw [hbc] at hgt; exact False.elim (Nat.lt_irrefl _ hgt)
  rw [hb] at hbc
  exact ⟨ha, hb, nat_add_left_cancel hbc⟩

/-- M6–M7 machine-word arc partition: for all `3 ≤ m < 2²⁰` and every vertex `(i, j, k) ∈ [0, m)³`,
    the three packed `UInt64` transitions `torusStep64 m 0/1/2 i j k` are pairwise distinct. -/
theorem m7_torusStep64_arc_disjoint (m i j k : UInt64)
    (hm3 : 3 ≤ m.toNat) (hm : m.toNat < 1048576)
    (hi : i.toNat < m.toNat) (hj : j.toNat < m.toNat) (hk : k.toNat < m.toNat) :
    torusStep64 m 0 i j k ≠ torusStep64 m 1 i j k ∧
    torusStep64 m 0 i j k ≠ torusStep64 m 2 i j k ∧
    torusStep64 m 1 i j k ≠ torusStep64 m 2 i j k := by
  have ⟨hs0, hin0⟩ := m7_torusStep64_sound m 0 i j k hm3 hm (by decide) hi hj hk
  have ⟨hs1, hin1⟩ := m7_torusStep64_sound m 1 i j k hm3 hm (by decide) hi hj hk
  have ⟨hs2, hin2⟩ := m7_torusStep64_sound m 2 i j k hm3 hm (by decide) hi hj hk
  have hdisj := (torusRoute_hamiltonian_decomposition m.toNat hm3).2.2.2 ⟨i.toNat, j.toNat, k.toNat⟩ ⟨hi, hj, hk⟩
  have hne : ∀ {u w : TorusV} {a b : UInt64},
      InTorus m.toNat u → InTorus m.toNat w → u ≠ w →
      a.toNat = u.i * 1099511627776 + u.j * 1048576 + u.k →
      b.toNat = w.i * 1099511627776 + w.j * 1048576 + w.k → a ≠ b := by
    intro u w a b hu hw hneq ha hb hab
    have hnat : u.i * 1099511627776 + u.j * 1048576 + u.k = w.i * 1099511627776 + w.j * 1048576 + w.k := by
      rw [← ha, ← hb, hab]
    have ⟨h1, h2, h3⟩ := packV_inj (Nat.lt_trans hu.2.1 hm) (Nat.lt_trans hu.2.2 hm)
      (Nat.lt_trans hw.2.1 hm) (Nat.lt_trans hw.2.2 hm) hnat
    cases u; cases w; dsimp only at h1 h2 h3; exact hneq (by rw [h1, h2, h3])
  exact ⟨hne hin0 hin1 hdisj.1 hs0 hs1, hne hin0 hin2 hdisj.2.1 hs0 hs2, hne hin1 hin2 hdisj.2.2 hs1 hs2⟩

/-- M6–M7 full-cycle soundness: for all moduli `3 ≤ m < 2²⁰` and all three colors `c < 3`,
    the mathematical orbit `iterN (torusRouteStep m.toNat cc)` forms a single directed
    Hamiltonian `m³`-cycle, and at EVERY time step `t : Nat` the unboxed `UInt64` kernel
    `torusStep64 m c` computes the exact packed `(t + 1)`-th vertex with zero overflow. -/
theorem m7_torusStep64_full_cycle (m c : UInt64)
    (hm3 : 3 ≤ m.toNat) (hm : m.toNat < 1048576) (hc : c.toNat < 3) :
    let cc : Coord3 := match c.toNat with | 0 => .c0 | 1 => .c1 | _ => .c2
    let f := torusRouteStep m.toNat cc
    iterN f (m.toNat * m.toNat * m.toNat) ⟨0, 0, 0⟩ = ⟨0, 0, 0⟩ ∧
    (∀ v, InTorus m.toNat v → ∃ t, t < m.toNat * m.toNat * m.toNat ∧ iterN f t ⟨0, 0, 0⟩ = v) ∧
    (∀ t (i j k : UInt64),
      i.toNat = (iterN f t ⟨0, 0, 0⟩).i →
      j.toNat = (iterN f t ⟨0, 0, 0⟩).j →
      k.toNat = (iterN f t ⟨0, 0, 0⟩).k →
      (torusStep64 m c i j k).toNat =
        (iterN f (t + 1) ⟨0, 0, 0⟩).i * 1099511627776 +
        (iterN f (t + 1) ⟨0, 0, 0⟩).j * 1048576 +
        (iterN f (t + 1) ⟨0, 0, 0⟩).k) := by
  have hm0 : 0 < m.toNat := Nat.lt_of_lt_of_le (by decide) hm3
  have ⟨hc0, hc1, hc2, _⟩ := torusRoute_hamiltonian_decomposition m.toNat hm3
  have hcyc : IsDirectedHamiltonianCycle m.toNat
      (torusRouteStep m.toNat (match c.toNat with | 0 => .c0 | 1 => .c1 | _ => .c2)) := by
    rcases u64_lt3 hc with rfl | rfl | rfl
    · exact hc0
    · exact hc1
    · exact hc2
  refine ⟨hcyc.2.1, hcyc.2.2, fun t i j k hi hj hk => ?_⟩
  have hvt_in : InTorus m.toNat (iterN (torusRouteStep m.toNat (match c.toNat with | 0 => .c0 | 1 => .c1 | _ => .c2)) t ⟨0, 0, 0⟩) :=
    (iterN_inTorus hm0 hcyc.1 t ⟨hm0, hm0, hm0⟩).1
  have ⟨hs, _⟩ := m7_torusStep64_sound m c i j k hm3 hm hc (by rw [hi]; exact hvt_in.1)
    (by rw [hj]; exact hvt_in.2.1) (by rw [hk]; exact hvt_in.2.2)
  have hv_eq : (⟨i.toNat, j.toNat, k.toNat⟩ : TorusV) =
      iterN (torusRouteStep m.toNat (match c.toNat with | 0 => .c0 | 1 => .c1 | _ => .c2)) t ⟨0, 0, 0⟩ := by
    rw [hi, hj, hk]
  rw [iterN_succ_right, ← hv_eq]
  exact hs

end Crystal.KnuthCycles
