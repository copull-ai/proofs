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

Equation26302 implies Equation168 by two substitutions. Interchanging
sides and renaming variables gives another form of the same law. The
product shift on pairs separates Equation26302 from Equations 3, 43 and 4512.
-/

namespace EquationalTheories.Order5NaturalCentralBookProof

class Magma (α : Type _) where
  op : α → α → α

end EquationalTheories.Order5NaturalCentralBookProof

namespace EquationalTheories.Order5NaturalCentralBookProof


abbrev Equation3 (G : Type _) [Magma G] : Prop :=
  ∀ x : G, x = (Magma.op x x)

abbrev Equation43 (G : Type _) [Magma G] : Prop :=
  ∀ x y : G, (Magma.op x y) = (Magma.op y x)

abbrev Equation168 (G : Type _) [Magma G] : Prop :=
  ∀ x y z : G, x = (Magma.op (Magma.op y x) (Magma.op x z))

abbrev CentralReversed (G : Type _) [Magma G] : Prop :=
  ∀ x y z : G, (Magma.op (Magma.op x y) (Magma.op y z)) = y

abbrev Equation4512 (G : Type _) [Magma G] : Prop :=
  ∀ x y z : G, (Magma.op x (Magma.op y z)) = (Magma.op (Magma.op x y) z)

/-- Order-5 4-variable Natural Central Groupoid Law (`Equation26302` in the Order-5 catalog). -/
abbrev Equation26302 (G : Type _) [Magma G] : Prop :=
  ∀ x y z w : G, x = (Magma.op (Magma.op y (Magma.op (Magma.op z x) w)) (Magma.op x w))

/--
**2-Step Book Proof (`Equation26302 ⟹ Equation168`)**:
Instantiating `Equation26302` at `(y ◇ x, y, y, z)` collapses the nested Order-5 prefix
`(y ◇ ((y ◇ (y ◇ x)) ◇ z)) ◇ ((y ◇ x) ◇ z)` directly to `y ◇ x`.
-/
theorem Equation26302_implies_Equation168 (G : Type _) [Magma G] (h : Equation26302 G) :
    Equation168 G := by
  intro x y z
  have h1 : (Magma.op y x) = (Magma.op (Magma.op y (Magma.op (Magma.op y (Magma.op y x)) z)) (Magma.op (Magma.op y x) z)) :=
    h (Magma.op y x) y y z
  have h2 : x = (Magma.op (Magma.op (Magma.op y (Magma.op (Magma.op y (Magma.op y x)) z)) (Magma.op (Magma.op y x) z)) (Magma.op x z)) :=
    h x (Magma.op y (Magma.op (Magma.op y (Magma.op y x)) z)) y z
  exact h2.trans (congrArg (fun _x => Magma.op _x (Magma.op x z)) h1.symm)

/-- Exchanging sides and renaming x and y is reversible. -/
theorem reversed_iff_Equation168 (G : Type _) [Magma G] :
    CentralReversed G ↔ Equation168 G :=
  ⟨fun h x y z => (h y x z).symm, fun h x y z => (h y x z).symm⟩

/-- Law 168 in the other orientation. -/
theorem Equation26302_implies_Equation168_reversed (G : Type _) [Magma G] (h : Equation26302 G) :
    CentralReversed G := by
  have h168 := Equation26302_implies_Equation168 G h
  intro x y z
  exact (h168 y x z).symm

/-- **Left Product Absorption**: `(u ◇ (a ◇ b)) ◇ b = a ◇ b` in every `Equation26302` magma. -/
theorem Equation26302_left_product_absorb (G : Type _) [Magma G] (h : Equation26302 G) :
    ∀ u a b : G, (Magma.op (Magma.op u (Magma.op a b)) b) = (Magma.op a b) := by
  have h168 := Equation26302_implies_Equation168 G h
  intro u a b
  have hb : (Magma.op (Magma.op a b) (Magma.op b b)) = b := (h168 b a b).symm
  have hab : (Magma.op a b) = (Magma.op (Magma.op u (Magma.op a b)) (Magma.op (Magma.op a b) (Magma.op b b))) := h168 (Magma.op a b) u (Magma.op b b)
  exact (congrArg (fun _x => Magma.op (Magma.op u (Magma.op a b)) _x) hb.symm).trans hab.symm

/-- **Right Product Absorption**: `a ◇ ((a ◇ b) ◇ v) = a ◇ b` in every `Equation26302` magma. -/
theorem Equation26302_right_product_absorb (G : Type _) [Magma G] (h : Equation26302 G) :
    ∀ a b v : G, (Magma.op a (Magma.op (Magma.op a b) v)) = (Magma.op a b) := by
  have h168 := Equation26302_implies_Equation168 G h
  intro a b v
  have ha : (Magma.op (Magma.op a a) (Magma.op a b)) = a := (h168 a a b).symm
  have hab : (Magma.op a b) = (Magma.op (Magma.op (Magma.op a a) (Magma.op a b)) (Magma.op (Magma.op a b) v)) := h168 (Magma.op a b) (Magma.op a a) v
  exact (congrArg (fun _x => Magma.op _x (Magma.op (Magma.op a b) v)) ha.symm).trans hab.symm

/-- Universal shift magma `(a, b) ◇ (c, d) = (b, c)` on `α × α`. -/
@[reducible] def pairShiftMagma (α : Type _) : Magma (α × α) where
  op p q := (p.2, q.1)

theorem pairShiftMagma_satisfies_Equation26302 (α : Type _) :
    @Equation26302 (α × α) (pairShiftMagma α) := by
  rintro ⟨x1, x2⟩ ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩
  rfl

theorem Equation26302_not_implies_Equation3 :
    ¬ (∀ (G : Type) [Magma G], Equation26302 G → Equation3 G) := by
  intro hall
  letI : Magma (Bool × Bool) := pairShiftMagma Bool
  have h3 := hall (Bool × Bool) (pairShiftMagma_satisfies_Equation26302 Bool) (false, true)
  exact Bool.noConfusion (congrArg Prod.fst h3)

theorem Equation26302_not_implies_Equation43 :
    ¬ (∀ (G : Type) [Magma G], Equation26302 G → Equation43 G) := by
  intro hall
  letI : Magma (Bool × Bool) := pairShiftMagma Bool
  have h43 := hall (Bool × Bool) (pairShiftMagma_satisfies_Equation26302 Bool) (false, false) (true, true)
  exact Bool.noConfusion (congrArg Prod.fst h43)

theorem Equation26302_not_implies_Equation4512 :
    ¬ (∀ (G : Type) [Magma G], Equation26302 G → Equation4512 G) := by
  intro hall
  letI : Magma (Bool × Bool) := pairShiftMagma Bool
  have h4512 := hall (Bool × Bool) (pairShiftMagma_satisfies_Equation26302 Bool)
    (false, false) (false, true) (false, false)
  exact Bool.noConfusion (congrArg Prod.snd h4512)

end EquationalTheories.Order5NaturalCentralBookProof
