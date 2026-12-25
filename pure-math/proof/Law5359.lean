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
# Law 5359, Steiner quasigroups and the unique third point.

The original equational derivation is followed by a converse or a construction.
The law number is the index of the displayed formula in the local enumeration.
-/

namespace Crystal.Order5

def Holds5359 {M : Type} (op : M → M → M) : Prop :=
  ∀ x y z : M, x = op y (op z (op z (op x (op y y))))

end Crystal.Order5

namespace Crystal.Order5

section
variable {M : Type} (op : M → M → M)

/-- **Law 5359 implies idempotence `x = x ◇ x`** (3 lemmas, 8 rewrite steps). -/
theorem law5359_idempotent
    (h : ∀ x y z : M, x = (op y (op z (op z (op x (op y y)))))) :
    ∀ x : M, x = (op x x) :=
  have l1 : ∀ x : M, (op (op x x) (op x x)) = x := fun x =>
    calc (op (op x x) (op x x))
      _ = (op (op x x) (op x (op x (op x (op (op x x) (op x x)))))) := congrArg (fun t => (op (op x x) t)) (h (op x x) x x)
      _ = x := (h x (op x x) x).symm
  have l2 : ∀ x y : M, (op x (op y (op y x))) = (op x x) := fun x y =>
    calc (op x (op y (op y x)))
      _ = (op x (op y (op y (op (op x x) (op x x))))) := congrArg (fun t => (op x (op y (op y t)))) ((l1 x).symm)
      _ = (op x x) := (h (op x x) x y).symm
  have l3 : ∀ x : M, (op x x) = x := fun x =>
    calc (op x x)
      _ = (op x (op x (op x x))) := (l2 x x).symm
      _ = (op x (op x (op x (op x (op x x))))) := congrArg (fun t => (op x (op x t))) ((l2 x x).symm)
      _ = x := (h x x x).symm
  fun x =>
    calc x
      _ = (op x x) := (l3 x).symm

/-- **Law 5359 implies commutativity `x ◇ y = y ◇ x`** (8 lemmas, 18 rewrite steps). -/
theorem law5359_commutative
    (h : ∀ x y z : M, x = (op y (op z (op z (op x (op y y)))))) :
    ∀ x y : M, (op x y) = (op y x) :=
  have l1 : ∀ x : M, (op (op x x) (op x x)) = x := fun x =>
    calc (op (op x x) (op x x))
      _ = (op (op x x) (op x (op x (op x (op (op x x) (op x x)))))) := congrArg (fun t => (op (op x x) t)) (h (op x x) x x)
      _ = x := (h x (op x x) x).symm
  have l2 : ∀ x y : M, (op x (op y (op y x))) = (op x x) := fun x y =>
    calc (op x (op y (op y x)))
      _ = (op x (op y (op y (op (op x x) (op x x))))) := congrArg (fun t => (op x (op y (op y t)))) ((l1 x).symm)
      _ = (op x x) := (h (op x x) x y).symm
  have l3 : ∀ x : M, (op x x) = x := fun x =>
    calc (op x x)
      _ = (op x (op x (op x x))) := (l2 x x).symm
      _ = (op x (op x (op x (op x (op x x))))) := congrArg (fun t => (op x (op x t))) ((l2 x x).symm)
      _ = x := (h x x x).symm
  have l5 : ∀ x y z : M, (op x (op y (op y (op z x)))) = z := fun x y z =>
    calc (op x (op y (op y (op z x))))
      _ = (op x (op y (op y (op z (op x x))))) := congrArg (fun t => (op x (op y (op y (op z t))))) ((l3 x).symm)
      _ = z := (h z x y).symm
  have l6 : ∀ x y : M, (op (op x y) x) = y := fun x y =>
    calc (op (op x y) x)
      _ = (op (op x y) (op y (op y (op y (op x y))))) := congrArg (fun t => (op (op x y) t)) ((l5 y y x).symm)
      _ = y := l5 (op x y) y y
  have l7 : ∀ x y : M, (op x (op y x)) = y := fun x y =>
    calc (op x (op y x))
      _ = (op (op (op y x) y) (op y x)) := congrArg (fun t => (op t (op y x))) ((l6 y x).symm)
      _ = y := l6 (op y x) y
  have l8 : ∀ x y : M, (op x (op x y)) = y := fun x y =>
    calc (op x (op x y))
      _ = (op x (op x (op x (op y x)))) := congrArg (fun t => (op x (op x t))) ((l7 x y).symm)
      _ = y := l5 x x y
  have l10 : ∀ x y : M, (op x y) = (op y x) := fun x y =>
    calc (op x y)
      _ = (op (op y (op y x)) y) := congrArg (fun t => (op t y)) ((l8 y x).symm)
      _ = (op y x) := l6 y (op y x)
  fun x y =>
    calc (op x y)
      _ = (op y x) := (l10 y x).symm

/-- **Law 5359 implies the identity `x = y ◇ (y ◇ x)`** (7 lemmas, 16 rewrite steps). -/
theorem law5359_involutive
    (h : ∀ x y z : M, x = (op y (op z (op z (op x (op y y)))))) :
    ∀ x y : M, x = (op y (op y x)) :=
  have l1 : ∀ x : M, (op (op x x) (op x x)) = x := fun x =>
    calc (op (op x x) (op x x))
      _ = (op (op x x) (op x (op x (op x (op (op x x) (op x x)))))) := congrArg (fun t => (op (op x x) t)) (h (op x x) x x)
      _ = x := (h x (op x x) x).symm
  have l2 : ∀ x y : M, (op x (op y (op y x))) = (op x x) := fun x y =>
    calc (op x (op y (op y x)))
      _ = (op x (op y (op y (op (op x x) (op x x))))) := congrArg (fun t => (op x (op y (op y t)))) ((l1 x).symm)
      _ = (op x x) := (h (op x x) x y).symm
  have l3 : ∀ x : M, (op x x) = x := fun x =>
    calc (op x x)
      _ = (op x (op x (op x x))) := (l2 x x).symm
      _ = (op x (op x (op x (op x (op x x))))) := congrArg (fun t => (op x (op x t))) ((l2 x x).symm)
      _ = x := (h x x x).symm
  have l5 : ∀ x y z : M, (op x (op y (op y (op z x)))) = z := fun x y z =>
    calc (op x (op y (op y (op z x))))
      _ = (op x (op y (op y (op z (op x x))))) := congrArg (fun t => (op x (op y (op y (op z t))))) ((l3 x).symm)
      _ = z := (h z x y).symm
  have l6 : ∀ x y : M, (op (op x y) x) = y := fun x y =>
    calc (op (op x y) x)
      _ = (op (op x y) (op y (op y (op y (op x y))))) := congrArg (fun t => (op (op x y) t)) ((l5 y y x).symm)
      _ = y := l5 (op x y) y y
  have l7 : ∀ x y : M, (op x (op y x)) = y := fun x y =>
    calc (op x (op y x))
      _ = (op (op (op y x) y) (op y x)) := congrArg (fun t => (op t (op y x))) ((l6 y x).symm)
      _ = y := l6 (op y x) y
  have l8 : ∀ x y : M, (op x (op x y)) = y := fun x y =>
    calc (op x (op x y))
      _ = (op x (op x (op x (op y x)))) := congrArg (fun t => (op x (op x t))) ((l7 x y).symm)
      _ = y := l5 x x y
  fun x y =>
    calc x
      _ = (op y (op y x)) := (l8 y x).symm

/-- **Conversely**, the three Steiner-quasigroup identities imply law 5359. -/
theorem steiner_implies_law5359
    (hidem : ∀ x : M, x = (op x x))
    (hcomm : ∀ x y : M, (op x y) = (op y x))
    (hinv : ∀ x y : M, x = (op y (op y x))) :
    ∀ x y z : M, x = (op y (op z (op z (op x (op y y))))) :=
  have l3 : ∀ x y : M, (op x (op y x)) = y := fun x y =>
    calc (op x (op y x))
      _ = (op x (op x y)) := congrArg (fun t => (op x t)) ((hcomm x y).symm)
      _ = y := (hinv y x).symm
  fun x y z =>
    calc x
      _ = (op y (op x y)) := (l3 y x).symm
      _ = (op y (op z (op z (op x y)))) := congrArg (fun t => (op y t)) (hinv (op x y) z)
      _ = (op y (op z (op z (op x (op y y))))) := congrArg (fun t => (op y (op z (op z (op x t))))) (hidem y)

/-- **Law 5359 characterises Steiner quasigroups.** -/
theorem law5359_iff_steiner :
    (∀ x y z : M, x = (op y (op z (op z (op x (op y y)))))) ↔
      ((∀ x : M, x = (op x x)) ∧ (∀ x y : M, (op x y) = (op y x)) ∧ (∀ x y : M, x = (op y (op y x)))) :=
  ⟨fun h => ⟨law5359_idempotent op h, law5359_commutative op h, law5359_involutive op h⟩,
   fun h => steiner_implies_law5359 op h.1 h.2.1 h.2.2⟩

end

/-- Every distinct pair has a third point. It is the unique solution of
a·z = b as well as the unique solution of z·b = a. -/
theorem law5359_unique_completion {M : Type} (op : M → M → M)
    (h : Holds5359 op) {a b : M} (ab : a ≠ b) :
    ∃ c : M, c ≠ a ∧ c ≠ b ∧ op a b = c ∧ op b c = a ∧ op c a = b ∧
        (∀ z, op a z = b ↔ z = c) ∧ (∀ z, op z b = a ↔ z = c) := by
  have ide := law5359_idempotent op h
  have com := law5359_commutative op h
  have inv := law5359_involutive op h
  let c := op a b
  have ac : op a c = b := (inv b a).symm
  have bc : op b c = a :=
    (congrArg (op b) (com a b)).trans (inv a b).symm
  have ca : c ≠ a := fun e => ab ((ide a).trans ((congrArg (op a) e.symm).trans ac))
  have cb : c ≠ b := fun e => ab ((bc.symm.trans (congrArg (op b) e)).trans (ide b).symm)
  refine ⟨c, ca, cb, rfl, bc, (com c a).trans ac, ?_, ?_⟩
  · exact fun z => ⟨fun ez => (inv z a).trans (congrArg (op a) ez),
                    fun ez => (congrArg (op a) ez).trans ac⟩
  · intro z
    constructor
    · intro ez
      exact (inv z b).trans ((congrArg (op b) ((com b z).trans ez)).trans (com b a))
    · intro ez
      exact (congrArg (fun t => op t b) ez).trans ((com c b).trans bc)

/-- Two points cannot support the law. -/
theorem law5359_no_two : ¬ ∃ op : Fin 2 → Fin 2 → Fin 2, Holds5359 op := by
  intro h
  obtain ⟨op, h⟩ := h
  have e : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ :=
    fun d => (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val d)
  obtain ⟨c, h0, h1, _⟩ := law5359_unique_completion op h e
  cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ c.isLt) with
  | inl hc => exact h1 (Fin.ext hc)
  | inr hc =>
    exact h0 (Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hc) (Nat.zero_le _)))

def steinerThree (a b : Fin 3) : Fin 3 :=
  ⟨(2 * a.val + 2 * b.val) % 3, Nat.mod_lt _ (by decide)⟩

theorem law5359_at_three : Holds5359 steinerThree := by
  unfold Holds5359
  decide +kernel

end Crystal.Order5
