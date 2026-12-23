set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

/-
Copyright (c) 2026 Pure Mathematics Formalization Authors. All rights reserved.
Released under Apache 2.0 license.

Equation26302 implies Equation168 by two substitutions. Interchanging
sides and renaming variables gives another form of the same law. The
product shift on pairs separates Equation26302 from Equations 3, 43 and 4512.
-/

namespace EquationalTheories.Order5NaturalCentralBookProof

class Magma (α : Type _) where
  op : α → α → α

end EquationalTheories.Order5NaturalCentralBookProof

namespace EquationalTheories.Order5NaturalCentralBookProof

infix:65 " ◇ " => Magma.op

abbrev Equation3 (G : Type _) [Magma G] : Prop :=
  ∀ x : G, x = x ◇ x

abbrev Equation43 (G : Type _) [Magma G] : Prop :=
  ∀ x y : G, x ◇ y = y ◇ x

abbrev Equation168 (G : Type _) [Magma G] : Prop :=
  ∀ x y z : G, x = (y ◇ x) ◇ (x ◇ z)

abbrev CentralReversed (G : Type _) [Magma G] : Prop :=
  ∀ x y z : G, (x ◇ y) ◇ (y ◇ z) = y

abbrev Equation4512 (G : Type _) [Magma G] : Prop :=
  ∀ x y z : G, x ◇ (y ◇ z) = (x ◇ y) ◇ z

/-- Order-5 4-variable Natural Central Groupoid Law (`Equation26302` in the Order-5 catalog). -/
abbrev Equation26302 (G : Type _) [Magma G] : Prop :=
  ∀ x y z w : G, x = (y ◇ ((z ◇ x) ◇ w)) ◇ (x ◇ w)

/--
**2-Step Book Proof (`Equation26302 ⟹ Equation168`)**:
Instantiating `Equation26302` at `(y ◇ x, y, y, z)` collapses the nested Order-5 prefix
`(y ◇ ((y ◇ (y ◇ x)) ◇ z)) ◇ ((y ◇ x) ◇ z)` directly to `y ◇ x`.
-/
theorem Equation26302_implies_Equation168 (G : Type _) [Magma G] (h : Equation26302 G) :
    Equation168 G := by
  intro x y z
  have h1 : y ◇ x = (y ◇ ((y ◇ (y ◇ x)) ◇ z)) ◇ ((y ◇ x) ◇ z) :=
    h (y ◇ x) y y z
  have h2 : x = ((y ◇ ((y ◇ (y ◇ x)) ◇ z)) ◇ ((y ◇ x) ◇ z)) ◇ (x ◇ z) :=
    h x (y ◇ ((y ◇ (y ◇ x)) ◇ z)) y z
  exact h2.trans (congrArg (· ◇ (x ◇ z)) h1.symm)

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
    ∀ u a b : G, (u ◇ (a ◇ b)) ◇ b = a ◇ b := by
  have h168 := Equation26302_implies_Equation168 G h
  intro u a b
  have hb : (a ◇ b) ◇ (b ◇ b) = b := (h168 b a b).symm
  have hab : a ◇ b = (u ◇ (a ◇ b)) ◇ ((a ◇ b) ◇ (b ◇ b)) := h168 (a ◇ b) u (b ◇ b)
  exact (congrArg ((u ◇ (a ◇ b)) ◇ ·) hb.symm).trans hab.symm

/-- **Right Product Absorption**: `a ◇ ((a ◇ b) ◇ v) = a ◇ b` in every `Equation26302` magma. -/
theorem Equation26302_right_product_absorb (G : Type _) [Magma G] (h : Equation26302 G) :
    ∀ a b v : G, a ◇ ((a ◇ b) ◇ v) = a ◇ b := by
  have h168 := Equation26302_implies_Equation168 G h
  intro a b v
  have ha : (a ◇ a) ◇ (a ◇ b) = a := (h168 a a b).symm
  have hab : a ◇ b = ((a ◇ a) ◇ (a ◇ b)) ◇ ((a ◇ b) ◇ v) := h168 (a ◇ b) (a ◇ a) v
  exact (congrArg (· ◇ ((a ◇ b) ◇ v)) ha.symm).trans hab.symm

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
