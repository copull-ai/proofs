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
# Law 6540 and the decision criterion for arbitrary binary terms.

The original equational derivation is followed by a converse or a construction.
The law number is the index of the displayed formula in the local enumeration.
-/

namespace Crystal.Order5

def Holds6540 {M : Type} (op : M → M → M) : Prop :=
  ∀ x y z : M, x = op x (op y (op (op y x) (op x z)))

end Crystal.Order5

namespace Crystal.Order5

section
variable {M : Type} (op : M → M → M)

/-- **Law 6540 implies the left-projection law `x = x ◇ y`.**
Derivation: 10 intermediate lemmas, 23 rewrite steps in total. -/
theorem law6540_leftProjection
    (h : ∀ x y z : M, x = (op x (op y (op (op y x) (op x z))))) :
    ∀ x y : M, x = (op x y) :=
  have l1 : ∀ x y : M, (op x (op y (op y x))) = x := fun x y =>
    calc (op x (op y (op y x)))
      _ = (op x (op y (op (op y x) (op x (op (op x (op y x)) (op (op y x) x)))))) := congrArg (fun t => (op x (op y t))) (h (op y x) x x)
      _ = x := (h x y (op (op x (op y x)) (op (op y x) x))).symm
  have l2 : ∀ x : M, (op (op x x) x) = (op x x) := fun x =>
    calc (op (op x x) x)
      _ = (op (op x x) (op x (op x (op x x)))) := congrArg (fun t => (op (op x x) t)) ((l1 x x).symm)
      _ = (op x x) := l1 (op x x) x
  have l5 : ∀ x : M, (op x (op (op x x) (op x x))) = x := fun x =>
    calc (op x (op (op x x) (op x x)))
      _ = (op x (op (op x x) (op (op x x) x))) := congrArg (fun t => (op x (op (op x x) t))) ((l2 x).symm)
      _ = x := l1 x (op x x)
  have l6 : ∀ x : M, (op x x) = x := fun x =>
    calc (op x x)
      _ = (op x (op x (op (op x x) (op x x)))) := congrArg (fun t => (op x t)) ((l5 x).symm)
      _ = x := (h x x x).symm
  have l7 : ∀ x y : M, (op x (op x (op x (op x y)))) = x := fun x y =>
    calc (op x (op x (op x (op x y))))
      _ = (op x (op x (op (op x x) (op x y)))) := congrArg (fun t => (op x (op x (op t (op x y))))) ((l6 x).symm)
      _ = x := (h x x y).symm
  have l8 : ∀ x y : M, (op (op x (op x y)) x) = (op x (op x y)) := fun x y =>
    calc (op (op x (op x y)) x)
      _ = (op (op x (op x y)) (op x (op x (op x (op x y))))) := congrArg (fun t => (op (op x (op x y)) t)) ((l7 x y).symm)
      _ = (op x (op x y)) := l1 (op x (op x y)) x
  have l12 : ∀ x y : M, (op x (op x (op x y))) = x := fun x y =>
    calc (op x (op x (op x y)))
      _ = (op x (op (op x (op x y)) (op x (op x y)))) := congrArg (fun t => (op x t)) ((l6 (op x (op x y))).symm)
      _ = (op x (op (op x (op x y)) (op (op x (op x y)) x))) := congrArg (fun t => (op x (op (op x (op x y)) t))) ((l8 x y).symm)
      _ = x := l1 x (op x (op x y))
  have l13 : ∀ x y : M, (op (op x y) x) = (op x y) := fun x y =>
    calc (op (op x y) x)
      _ = (op (op x y) (op x (op x (op x y)))) := congrArg (fun t => (op (op x y) t)) ((l12 x y).symm)
      _ = (op x y) := l1 (op x y) x
  have l14 : ∀ x y : M, (op x (op x y)) = x := fun x y =>
    calc (op x (op x y))
      _ = (op x (op (op x y) (op x y))) := congrArg (fun t => (op x t)) ((l6 (op x y)).symm)
      _ = (op x (op (op x y) (op (op x y) x))) := congrArg (fun t => (op x (op (op x y) t))) ((l13 x y).symm)
      _ = x := l1 x (op x y)
  have l15 : ∀ x y : M, (op x y) = x := fun x y =>
    calc (op x y)
      _ = (op x (op y (op y x))) := congrArg (fun t => (op x t)) ((l14 y x).symm)
      _ = x := l1 x y
  fun x y =>
    calc x
      _ = (op x y) := (l15 x y).symm

end

theorem law6540_iff_left_projection {M : Type} (op : M → M → M) :
    Holds6540 op ↔ (∀ x y, x = op x y) :=
  ⟨law6540_leftProjection op, fun h x _ _ => h x _⟩

/-- Formal binary expressions over a set of variable names A. -/
inductive Term6540 (A : Type) where
  | var : A → Term6540 A
  | mul : Term6540 A → Term6540 A → Term6540 A

def Term6540.first {A : Type} : Term6540 A → A
  | .var a => a
  | .mul l _ => l.first

def Term6540.eval {A M : Type} (op : M → M → M) (val : A → M) : Term6540 A → M
  | .var a => val a
  | .mul l r => op (l.eval op val) (r.eval op val)

theorem law6540_eval {A M : Type} (op : M → M → M) (h : Holds6540 op)
    (val : A → M) : ∀ t : Term6540 A, t.eval op val = val t.first
  | .var _ => rfl
  | .mul l r =>
    (law6540_leftProjection op h (l.eval op val) (r.eval op val)).symm.trans
      (law6540_eval op h val l)

/-- All valid identities are obtained by comparing the leftmost variables.
For the reverse test use the variable names as the carrier, with left projection. -/
theorem law6540_valid_iff {A : Type} (s t : Term6540 A) :
    (∀ (M : Type) (op : M → M → M), Holds6540 op → ∀ val : A → M,
      s.eval op val = t.eval op val) ↔ s.first = t.first := by
  constructor
  · intro h
    let proj : A → A → A := fun x _ => x
    have hp : Holds6540 proj := fun _ _ _ => rfl
    have eq := h A proj hp (fun x => x)
    exact (law6540_eval proj hp (fun x => x) s).symm.trans
      (eq.trans (law6540_eval proj hp (fun x => x) t))
  · intro e M op h val
    exact (law6540_eval op h val s).trans
      ((congrArg val e).trans (law6540_eval op h val t).symm)

end Crystal.Order5
