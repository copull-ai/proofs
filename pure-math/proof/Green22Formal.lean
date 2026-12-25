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

# Ben Green's Open Problem 22: Sharp Lower Bound `9 ≤ N` (`GreensOpenProblems/22.lean`)

This file uses a colouring of the interval {1, ..., N}. Both x and y must be
at least 3. Their sum and product must lie in the interval and have the same
colour. We prove that forcing requires N at least 9 for every positive number
of colours and that N = 9 already suffices with one colour.
-/

namespace FormalConjectures.Green22

abbrev Icc1 (N : Nat) : Type := { k : Nat // 1 ≤ k ∧ k ≤ N }

def HasMonochromaticSumProduct (N r : Nat) (coloring : Icc1 N → Fin r) : Prop :=
  ∃ x y : Nat, 3 ≤ x ∧ 3 ≤ y ∧
    ∃ h_sum : 1 ≤ x + y ∧ x + y ≤ N,
    ∃ h_prod : 1 ≤ x * y ∧ x * y ≤ N,
      coloring ⟨x + y, h_sum⟩ = coloring ⟨x * y, h_prod⟩

end FormalConjectures.Green22

namespace FormalConjectures.Green22

/-- Constructive proof of `Green22.green_22.variants.lower_nine`:
    since `r ≠ 0`, the constant `0` colouring exists, and any witness `x, y ≥ 3`
    forces `9 = 3 * 3 ≤ x * y ≤ N`. -/
theorem green_22_lower_nine :
    ∀ r : Nat, r ≠ 0 →
      ∀ N : Nat, (∀ c : Icc1 N → Fin r, HasMonochromaticSumProduct N r c) → 9 ≤ N := by
  intro r hr N hall
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
  let c0 : Icc1 N → Fin r := fun _ => ⟨0, hr_pos⟩
  rcases hall c0 with ⟨x, y, hx, hy, _, ⟨_, hprod_le⟩, _⟩
  have h9 : 9 ≤ x * y := Nat.mul_le_mul hx hy
  exact Nat.le_trans h9 hprod_le

/-- At `r = 1`, `N = 9` already forces a monochromatic `{x + y, x * y}` via `(3, 3)`. -/
theorem green_22_r1_sharp :
    ∀ c : Icc1 9 → Fin 1, HasMonochromaticSumProduct 9 1 c := by
  intro c
  refine ⟨3, 3, by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ?_⟩
  have unique : ∀ u : Fin 1, u.val = 0 :=
    fun u => Nat.le_antisymm (Nat.le_of_lt_succ u.isLt) (Nat.zero_le _)
  exact Fin.eq_of_val_eq ((unique _).trans (unique _).symm)

end FormalConjectures.Green22
