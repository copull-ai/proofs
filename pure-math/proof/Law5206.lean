set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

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
local infixl:65 " ◇ " => op

/-- **Law 5206 implies the trivial law `x = y` (every model has at most one element).**
Derivation: 12 intermediate lemmas, 29 rewrite steps in total. -/
theorem law5206_trivial
    (h : ∀ x y z : M, x = (y ◇ (z ◇ (x ◇ (x ◇ (y ◇ z)))))) :
    ∀ x y : M, x = y :=
  have l1 : ∀ x y : M, (x ◇ ((x ◇ (y ◇ y)) ◇ x)) = y := fun x y =>
    calc (x ◇ ((x ◇ (y ◇ y)) ◇ x))
      _ = (x ◇ ((x ◇ (y ◇ y)) ◇ (y ◇ (y ◇ (x ◇ (x ◇ (y ◇ y))))))) := congrArg (fun t => (x ◇ ((x ◇ (y ◇ y)) ◇ t))) (h x y y)
      _ = y := (h y x (x ◇ (y ◇ y))).symm
  have l2 : ∀ x y : M, ((x ◇ (y ◇ y)) ◇ (x ◇ (x ◇ y))) = x := fun x y =>
    calc ((x ◇ (y ◇ y)) ◇ (x ◇ (x ◇ y)))
      _ = ((x ◇ (y ◇ y)) ◇ (x ◇ (x ◇ (x ◇ ((x ◇ (y ◇ y)) ◇ x))))) := congrArg (fun t => ((x ◇ (y ◇ y)) ◇ (x ◇ (x ◇ t)))) ((l1 x y).symm)
      _ = x := (h x (x ◇ (y ◇ y)) x).symm
  have l3 : ∀ x y : M, (x ◇ ((x ◇ y) ◇ x)) = (y ◇ (y ◇ y)) := fun x y =>
    calc (x ◇ ((x ◇ y) ◇ x))
      _ = (x ◇ ((x ◇ ((y ◇ (y ◇ y)) ◇ (y ◇ (y ◇ y)))) ◇ x)) := congrArg (fun t => (x ◇ ((x ◇ t) ◇ x))) ((l2 y y).symm)
      _ = (y ◇ (y ◇ y)) := l1 x (y ◇ (y ◇ y))
  have l4 : ∀ x : M, x = ((x ◇ x) ◇ ((x ◇ x) ◇ (x ◇ x))) := fun x =>
    calc x
      _ = (x ◇ ((x ◇ (x ◇ x)) ◇ x)) := (l1 x x).symm
      _ = ((x ◇ x) ◇ ((x ◇ x) ◇ (x ◇ x))) := l3 x (x ◇ x)
  have l6 : ∀ x : M, (x ◇ (x ◇ x)) = (x ◇ x) := fun x =>
    calc (x ◇ (x ◇ x))
      _ = (x ◇ (x ◇ ((x ◇ x) ◇ ((x ◇ x) ◇ (x ◇ x))))) := congrArg (fun t => (x ◇ (x ◇ t))) (l4 x)
      _ = (x ◇ x) := (h (x ◇ x) x x).symm
  have l7 : ∀ x : M, (x ◇ x) = x := fun x =>
    calc (x ◇ x)
      _ = (x ◇ (x ◇ x)) := (l6 x).symm
      _ = (x ◇ ((x ◇ x) ◇ x)) := (l3 x x).symm
      _ = (x ◇ ((x ◇ (x ◇ x)) ◇ x)) := congrArg (fun t => (x ◇ (t ◇ x))) ((l6 x).symm)
      _ = x := l1 x x
  have l8 : ∀ x y : M, (x ◇ ((x ◇ y) ◇ x)) = y := fun x y =>
    calc (x ◇ ((x ◇ y) ◇ x))
      _ = (x ◇ ((x ◇ (y ◇ y)) ◇ x)) := congrArg (fun t => (x ◇ ((x ◇ t) ◇ x))) ((l7 y).symm)
      _ = y := l1 x y
  have l12 : ∀ x y : M, (x ◇ (y ◇ x)) = ((x ◇ y) ◇ x) := fun x y =>
    calc (x ◇ (y ◇ x))
      _ = (x ◇ ((x ◇ ((x ◇ y) ◇ x)) ◇ x)) := congrArg (fun t => (x ◇ (t ◇ x))) ((l8 x y).symm)
      _ = ((x ◇ y) ◇ x) := l8 x ((x ◇ y) ◇ x)
  have l13 : ∀ x y : M, (x ◇ (x ◇ (y ◇ x))) = y := fun x y =>
    calc (x ◇ (x ◇ (y ◇ x)))
      _ = (x ◇ ((x ◇ y) ◇ x)) := congrArg (fun t => (x ◇ t)) (l12 x y)
      _ = y := l8 x y
  have l14 : ∀ x y : M, (x ◇ (y ◇ x)) = y := fun x y =>
    calc (x ◇ (y ◇ x))
      _ = (x ◇ (y ◇ (y ◇ (y ◇ (x ◇ y))))) := congrArg (fun t => (x ◇ (y ◇ t))) ((l13 y x).symm)
      _ = y := (h y x y).symm
  have l15 : ∀ x y : M, x = (y ◇ x) := fun x y =>
    calc x
      _ = (y ◇ ((y ◇ x) ◇ y)) := (l8 y x).symm
      _ = (y ◇ x) := l14 y (y ◇ x)
  have l16 : ∀ x y : M, x = y := fun x y =>
    calc x
      _ = (x ◇ x) := (l7 x).symm
      _ = (x ◇ ((x ◇ (y ◇ y)) ◇ x)) := congrArg (fun t => (x ◇ t)) (l15 x (x ◇ (y ◇ y)))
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
