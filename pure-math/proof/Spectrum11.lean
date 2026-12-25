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

An eleven-element operation satisfying Equations 3, 5099 and 56085,
and refuting Equations 5 and 43.
This proves a separation at the given size. Minimality is a separate question.
-/

namespace EquationalTheories.SpectrumN11Quandle

class Magma (α : Type _) where
  op : α → α → α

end EquationalTheories.SpectrumN11Quandle

namespace EquationalTheories.SpectrumN11Quandle


abbrev Equation3 (G : Type _) [Magma G] : Prop := ∀ x : G, x = (Magma.op x x)
abbrev Equation5 (G : Type _) [Magma G] : Prop := ∀ x y : G, x = (Magma.op y x)
abbrev Equation43 (G : Type _) [Magma G] : Prop := ∀ x y : G, (Magma.op x y) = (Magma.op y x)
abbrev Equation5099 (G : Type _) [Magma G] : Prop := ∀ x y : G, x = (Magma.op y (Magma.op y (Magma.op y (Magma.op y (Magma.op y x)))))
abbrev Equation56085 (G : Type _) [Magma G] : Prop := ∀ x y z : G, (Magma.op x (Magma.op y z)) = (Magma.op (Magma.op x y) (Magma.op x z))

def quandle11Op (x y : Nat) : Nat :=
  (9 * x + 3 * y) % 11

theorem quandle11Op_lt (x y : Nat) : quandle11Op x y < 11 :=
  Nat.mod_lt _ (Nat.succ_pos 10)

@[reducible] def magmaQuandle11 : Magma (Fin 11) where
  op x y := ⟨quandle11Op x.1 y.1, quandle11Op_lt x.1 y.1⟩

theorem magmaQuandle11_idempotent : @Equation3 (Fin 11) magmaQuandle11 :=
  by decide +kernel

theorem magmaQuandle11_eq5099 : @Equation5099 (Fin 11) magmaQuandle11 :=
  by decide +kernel

theorem magmaQuandle11_eq56085 : @Equation56085 (Fin 11) magmaQuandle11 :=
  by decide +kernel

theorem magmaQuandle11_not_eq5 : ¬ @Equation5 (Fin 11) magmaQuandle11 := by
  intro h
  exact (by decide : (1 : Nat) ≠ 3)
    (congrArg Fin.val (h ⟨1, by decide⟩ ⟨0, by decide⟩))

theorem magmaQuandle11_not_eq43 : ¬ @Equation43 (Fin 11) magmaQuandle11 := by
  intro h
  exact (by decide : (9 : Nat) ≠ 3)
    (congrArg Fin.val (h ⟨1, by decide⟩ ⟨0, by decide⟩))

theorem LeftDistributive5Torsion_not_implies_Equation5 :
    ¬ (∀ (G : Type) [Magma G],
        Equation3 G → Equation5099 G → Equation56085 G → Equation5 G) :=
  fun hall => magmaQuandle11_not_eq5
    (@hall (Fin 11) magmaQuandle11 magmaQuandle11_idempotent
      magmaQuandle11_eq5099 magmaQuandle11_eq56085)

end EquationalTheories.SpectrumN11Quandle
