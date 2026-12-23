set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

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
local infixl:65 " ◇ " => op

/-- **Law 5359 implies idempotence `x = x ◇ x`** (3 lemmas, 8 rewrite steps). -/
theorem law5359_idempotent
    (h : ∀ x y z : M, x = (y ◇ (z ◇ (z ◇ (x ◇ (y ◇ y)))))) :
    ∀ x : M, x = (x ◇ x) :=
  have l1 : ∀ x : M, ((x ◇ x) ◇ (x ◇ x)) = x := fun x =>
    calc ((x ◇ x) ◇ (x ◇ x))
      _ = ((x ◇ x) ◇ (x ◇ (x ◇ (x ◇ ((x ◇ x) ◇ (x ◇ x)))))) := congrArg (fun t => ((x ◇ x) ◇ t)) (h (x ◇ x) x x)
      _ = x := (h x (x ◇ x) x).symm
  have l2 : ∀ x y : M, (x ◇ (y ◇ (y ◇ x))) = (x ◇ x) := fun x y =>
    calc (x ◇ (y ◇ (y ◇ x)))
      _ = (x ◇ (y ◇ (y ◇ ((x ◇ x) ◇ (x ◇ x))))) := congrArg (fun t => (x ◇ (y ◇ (y ◇ t)))) ((l1 x).symm)
      _ = (x ◇ x) := (h (x ◇ x) x y).symm
  have l3 : ∀ x : M, (x ◇ x) = x := fun x =>
    calc (x ◇ x)
      _ = (x ◇ (x ◇ (x ◇ x))) := (l2 x x).symm
      _ = (x ◇ (x ◇ (x ◇ (x ◇ (x ◇ x))))) := congrArg (fun t => (x ◇ (x ◇ t))) ((l2 x x).symm)
      _ = x := (h x x x).symm
  fun x =>
    calc x
      _ = (x ◇ x) := (l3 x).symm

/-- **Law 5359 implies commutativity `x ◇ y = y ◇ x`** (8 lemmas, 18 rewrite steps). -/
theorem law5359_commutative
    (h : ∀ x y z : M, x = (y ◇ (z ◇ (z ◇ (x ◇ (y ◇ y)))))) :
    ∀ x y : M, (x ◇ y) = (y ◇ x) :=
  have l1 : ∀ x : M, ((x ◇ x) ◇ (x ◇ x)) = x := fun x =>
    calc ((x ◇ x) ◇ (x ◇ x))
      _ = ((x ◇ x) ◇ (x ◇ (x ◇ (x ◇ ((x ◇ x) ◇ (x ◇ x)))))) := congrArg (fun t => ((x ◇ x) ◇ t)) (h (x ◇ x) x x)
      _ = x := (h x (x ◇ x) x).symm
  have l2 : ∀ x y : M, (x ◇ (y ◇ (y ◇ x))) = (x ◇ x) := fun x y =>
    calc (x ◇ (y ◇ (y ◇ x)))
      _ = (x ◇ (y ◇ (y ◇ ((x ◇ x) ◇ (x ◇ x))))) := congrArg (fun t => (x ◇ (y ◇ (y ◇ t)))) ((l1 x).symm)
      _ = (x ◇ x) := (h (x ◇ x) x y).symm
  have l3 : ∀ x : M, (x ◇ x) = x := fun x =>
    calc (x ◇ x)
      _ = (x ◇ (x ◇ (x ◇ x))) := (l2 x x).symm
      _ = (x ◇ (x ◇ (x ◇ (x ◇ (x ◇ x))))) := congrArg (fun t => (x ◇ (x ◇ t))) ((l2 x x).symm)
      _ = x := (h x x x).symm
  have l5 : ∀ x y z : M, (x ◇ (y ◇ (y ◇ (z ◇ x)))) = z := fun x y z =>
    calc (x ◇ (y ◇ (y ◇ (z ◇ x))))
      _ = (x ◇ (y ◇ (y ◇ (z ◇ (x ◇ x))))) := congrArg (fun t => (x ◇ (y ◇ (y ◇ (z ◇ t))))) ((l3 x).symm)
      _ = z := (h z x y).symm
  have l6 : ∀ x y : M, ((x ◇ y) ◇ x) = y := fun x y =>
    calc ((x ◇ y) ◇ x)
      _ = ((x ◇ y) ◇ (y ◇ (y ◇ (y ◇ (x ◇ y))))) := congrArg (fun t => ((x ◇ y) ◇ t)) ((l5 y y x).symm)
      _ = y := l5 (x ◇ y) y y
  have l7 : ∀ x y : M, (x ◇ (y ◇ x)) = y := fun x y =>
    calc (x ◇ (y ◇ x))
      _ = (((y ◇ x) ◇ y) ◇ (y ◇ x)) := congrArg (fun t => (t ◇ (y ◇ x))) ((l6 y x).symm)
      _ = y := l6 (y ◇ x) y
  have l8 : ∀ x y : M, (x ◇ (x ◇ y)) = y := fun x y =>
    calc (x ◇ (x ◇ y))
      _ = (x ◇ (x ◇ (x ◇ (y ◇ x)))) := congrArg (fun t => (x ◇ (x ◇ t))) ((l7 x y).symm)
      _ = y := l5 x x y
  have l10 : ∀ x y : M, (x ◇ y) = (y ◇ x) := fun x y =>
    calc (x ◇ y)
      _ = ((y ◇ (y ◇ x)) ◇ y) := congrArg (fun t => (t ◇ y)) ((l8 y x).symm)
      _ = (y ◇ x) := l6 y (y ◇ x)
  fun x y =>
    calc (x ◇ y)
      _ = (y ◇ x) := (l10 y x).symm

/-- **Law 5359 implies the identity `x = y ◇ (y ◇ x)`** (7 lemmas, 16 rewrite steps). -/
theorem law5359_involutive
    (h : ∀ x y z : M, x = (y ◇ (z ◇ (z ◇ (x ◇ (y ◇ y)))))) :
    ∀ x y : M, x = (y ◇ (y ◇ x)) :=
  have l1 : ∀ x : M, ((x ◇ x) ◇ (x ◇ x)) = x := fun x =>
    calc ((x ◇ x) ◇ (x ◇ x))
      _ = ((x ◇ x) ◇ (x ◇ (x ◇ (x ◇ ((x ◇ x) ◇ (x ◇ x)))))) := congrArg (fun t => ((x ◇ x) ◇ t)) (h (x ◇ x) x x)
      _ = x := (h x (x ◇ x) x).symm
  have l2 : ∀ x y : M, (x ◇ (y ◇ (y ◇ x))) = (x ◇ x) := fun x y =>
    calc (x ◇ (y ◇ (y ◇ x)))
      _ = (x ◇ (y ◇ (y ◇ ((x ◇ x) ◇ (x ◇ x))))) := congrArg (fun t => (x ◇ (y ◇ (y ◇ t)))) ((l1 x).symm)
      _ = (x ◇ x) := (h (x ◇ x) x y).symm
  have l3 : ∀ x : M, (x ◇ x) = x := fun x =>
    calc (x ◇ x)
      _ = (x ◇ (x ◇ (x ◇ x))) := (l2 x x).symm
      _ = (x ◇ (x ◇ (x ◇ (x ◇ (x ◇ x))))) := congrArg (fun t => (x ◇ (x ◇ t))) ((l2 x x).symm)
      _ = x := (h x x x).symm
  have l5 : ∀ x y z : M, (x ◇ (y ◇ (y ◇ (z ◇ x)))) = z := fun x y z =>
    calc (x ◇ (y ◇ (y ◇ (z ◇ x))))
      _ = (x ◇ (y ◇ (y ◇ (z ◇ (x ◇ x))))) := congrArg (fun t => (x ◇ (y ◇ (y ◇ (z ◇ t))))) ((l3 x).symm)
      _ = z := (h z x y).symm
  have l6 : ∀ x y : M, ((x ◇ y) ◇ x) = y := fun x y =>
    calc ((x ◇ y) ◇ x)
      _ = ((x ◇ y) ◇ (y ◇ (y ◇ (y ◇ (x ◇ y))))) := congrArg (fun t => ((x ◇ y) ◇ t)) ((l5 y y x).symm)
      _ = y := l5 (x ◇ y) y y
  have l7 : ∀ x y : M, (x ◇ (y ◇ x)) = y := fun x y =>
    calc (x ◇ (y ◇ x))
      _ = (((y ◇ x) ◇ y) ◇ (y ◇ x)) := congrArg (fun t => (t ◇ (y ◇ x))) ((l6 y x).symm)
      _ = y := l6 (y ◇ x) y
  have l8 : ∀ x y : M, (x ◇ (x ◇ y)) = y := fun x y =>
    calc (x ◇ (x ◇ y))
      _ = (x ◇ (x ◇ (x ◇ (y ◇ x)))) := congrArg (fun t => (x ◇ (x ◇ t))) ((l7 x y).symm)
      _ = y := l5 x x y
  fun x y =>
    calc x
      _ = (y ◇ (y ◇ x)) := (l8 y x).symm

/-- **Conversely**, the three Steiner-quasigroup identities imply law 5359. -/
theorem steiner_implies_law5359
    (hidem : ∀ x : M, x = (x ◇ x))
    (hcomm : ∀ x y : M, (x ◇ y) = (y ◇ x))
    (hinv : ∀ x y : M, x = (y ◇ (y ◇ x))) :
    ∀ x y z : M, x = (y ◇ (z ◇ (z ◇ (x ◇ (y ◇ y))))) :=
  have l3 : ∀ x y : M, (x ◇ (y ◇ x)) = y := fun x y =>
    calc (x ◇ (y ◇ x))
      _ = (x ◇ (x ◇ y)) := congrArg (fun t => (x ◇ t)) ((hcomm x y).symm)
      _ = y := (hinv y x).symm
  fun x y z =>
    calc x
      _ = (y ◇ (x ◇ y)) := (l3 y x).symm
      _ = (y ◇ (z ◇ (z ◇ (x ◇ y)))) := congrArg (fun t => (y ◇ t)) (hinv (x ◇ y) z)
      _ = (y ◇ (z ◇ (z ◇ (x ◇ (y ◇ y))))) := congrArg (fun t => (y ◇ (z ◇ (z ◇ (x ◇ t))))) (hidem y)

/-- **Law 5359 characterises Steiner quasigroups.** -/
theorem law5359_iff_steiner :
    (∀ x y z : M, x = (y ◇ (z ◇ (z ◇ (x ◇ (y ◇ y)))))) ↔
      ((∀ x : M, x = (x ◇ x)) ∧ (∀ x y : M, (x ◇ y) = (y ◇ x)) ∧ (∀ x y : M, x = (y ◇ (y ◇ x)))) :=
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
