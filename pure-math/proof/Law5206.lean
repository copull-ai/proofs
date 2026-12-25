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
-/

/-!
# A carrier supports law 5206 exactly when any two elements coincide.

The original equational derivation is followed by a converse or a construction.
The law number is the index of the displayed formula in the local enumeration.
-/

namespace Crystal.Order5

def Holds5206 {M : Type} (op : M → M → M) : Prop :=
  ∀ x y z : M, x = op y (op z (op x (op x (op y z))))

end Crystal.Order5

namespace Crystal.Order5

section
variable {M : Type} (op : M → M → M)

/-- **Law 5206 implies the trivial law `x = y` (every model has at most one element).**
Derivation: 12 intermediate lemmas, 29 rewrite steps in total. -/
theorem law5206_trivial
    (h : ∀ x y z : M, x = (op y (op z (op x (op x (op y z)))))) :
    ∀ x y : M, x = y :=
  have l1 : ∀ x y : M, (op x (op (op x (op y y)) x)) = y := fun x y =>
    calc (op x (op (op x (op y y)) x))
      _ = (op x (op (op x (op y y)) (op y (op y (op x (op x (op y y))))))) := congrArg (fun t => (op x (op (op x (op y y)) t))) (h x y y)
      _ = y := (h y x (op x (op y y))).symm
  have l2 : ∀ x y : M, (op (op x (op y y)) (op x (op x y))) = x := fun x y =>
    calc (op (op x (op y y)) (op x (op x y)))
      _ = (op (op x (op y y)) (op x (op x (op x (op (op x (op y y)) x))))) := congrArg (fun t => (op (op x (op y y)) (op x (op x t)))) ((l1 x y).symm)
      _ = x := (h x (op x (op y y)) x).symm
  have l3 : ∀ x y : M, (op x (op (op x y) x)) = (op y (op y y)) := fun x y =>
    calc (op x (op (op x y) x))
      _ = (op x (op (op x (op (op y (op y y)) (op y (op y y)))) x)) := congrArg (fun t => (op x (op (op x t) x))) ((l2 y y).symm)
      _ = (op y (op y y)) := l1 x (op y (op y y))
  have l4 : ∀ x : M, x = (op (op x x) (op (op x x) (op x x))) := fun x =>
    calc x
      _ = (op x (op (op x (op x x)) x)) := (l1 x x).symm
      _ = (op (op x x) (op (op x x) (op x x))) := l3 x (op x x)
  have l6 : ∀ x : M, (op x (op x x)) = (op x x) := fun x =>
    calc (op x (op x x))
      _ = (op x (op x (op (op x x) (op (op x x) (op x x))))) := congrArg (fun t => (op x (op x t))) (l4 x)
      _ = (op x x) := (h (op x x) x x).symm
  have l7 : ∀ x : M, (op x x) = x := fun x =>
    calc (op x x)
      _ = (op x (op x x)) := (l6 x).symm
      _ = (op x (op (op x x) x)) := (l3 x x).symm
      _ = (op x (op (op x (op x x)) x)) := congrArg (fun t => (op x (op t x))) ((l6 x).symm)
      _ = x := l1 x x
  have l8 : ∀ x y : M, (op x (op (op x y) x)) = y := fun x y =>
    calc (op x (op (op x y) x))
      _ = (op x (op (op x (op y y)) x)) := congrArg (fun t => (op x (op (op x t) x))) ((l7 y).symm)
      _ = y := l1 x y
  have l12 : ∀ x y : M, (op x (op y x)) = (op (op x y) x) := fun x y =>
    calc (op x (op y x))
      _ = (op x (op (op x (op (op x y) x)) x)) := congrArg (fun t => (op x (op t x))) ((l8 x y).symm)
      _ = (op (op x y) x) := l8 x (op (op x y) x)
  have l13 : ∀ x y : M, (op x (op x (op y x))) = y := fun x y =>
    calc (op x (op x (op y x)))
      _ = (op x (op (op x y) x)) := congrArg (fun t => (op x t)) (l12 x y)
      _ = y := l8 x y
  have l14 : ∀ x y : M, (op x (op y x)) = y := fun x y =>
    calc (op x (op y x))
      _ = (op x (op y (op y (op y (op x y))))) := congrArg (fun t => (op x (op y t))) ((l13 y x).symm)
      _ = y := (h y x y).symm
  have l15 : ∀ x y : M, x = (op y x) := fun x y =>
    calc x
      _ = (op y (op (op y x) y)) := (l8 y x).symm
      _ = (op y x) := l14 y (op y x)
  have l16 : ∀ x y : M, x = y := fun x y =>
    calc x
      _ = (op x x) := (l7 x).symm
      _ = (op x (op (op x (op y y)) x)) := congrArg (fun t => (op x t)) (l15 x (op x (op y y)))
      _ = y := l1 x y
  fun x y =>
    calc x
      _ = x := l16 x x
      _ = y := (l16 y x).symm

end

/-- The converse holds without assuming an inhabitant. -/
theorem law5206_iff_subsingleton {M : Type} (op : M → M → M) :
    Holds5206 op ↔ (∀ x y : M, x = y) :=
  ⟨law5206_trivial op, fun h x _ _ => h x _⟩

/-- This includes the empty carrier. -/
theorem finite5206_iff (n : Nat) :
    (∃ op : Fin n → Fin n → Fin n, Holds5206 op) ↔ n ≤ 1 := by
  constructor
  · intro h
    obtain ⟨op, h⟩ := h
    apply Nat.le_of_not_gt
    intro lo
    have e := (law5206_iff_subsingleton op).mp h
      ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) lo⟩ ⟨1, lo⟩
    exact (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val e)
  · intro small
    refine ⟨fun x _ => x, ?_⟩
    apply (law5206_iff_subsingleton _).mpr
    intro x y
    have zero (t : Fin n) : t.val = 0 :=
      Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le t.isLt small)) (Nat.zero_le _)
    exact Fin.ext ((zero x).trans (zero y).symm)

end Crystal.Order5
