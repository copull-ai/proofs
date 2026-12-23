set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

/-
Copyright (c) 2026 Pure Mathematics Formalization Authors. All rights reserved.
Released under Apache 2.0 license.

Gaussian integer action at size five. The operation x + 2y modulo 5
satisfies Equation86082 and refutes Equation905134.
This proves a separation at the given size. Minimality is a separate question.
-/

namespace EquationalTheories.SpectrumN5Eq86082

class Magma (α : Type _) where
  op : α → α → α

end EquationalTheories.SpectrumN5Eq86082

namespace EquationalTheories.SpectrumN5Eq86082

infix:65 " ◇ " => Magma.op

private theorem andProof {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h


abbrev Equation86082 (G : Type _) [Magma G] : Prop :=
  ∀ x y z w : G, x = y ◇ (z ◇ ((y ◇ z) ◇ (w ◇ (x ◇ w))))

abbrev Equation905134 (G : Type _) [Magma G] : Prop :=
  ∀ x : G, x ◇ (x ◇ (x ◇ x)) = (x ◇ x) ◇ (x ◇ x)

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allBelow n p

theorem of_allBelow_true : ∀ {n : Nat} {p : Nat → Bool},
    allBelow n p = true → ∀ k : Nat, k < n → p k = true
  | 0, _, _, _, hk => nomatch hk
  | _ + 1, _, h, k, hk =>
    have ⟨hn, hrest⟩ := andProof h
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
    | Or.inl heq => heq ▸ hn
    | Or.inr hlt => of_allBelow_true hrest k hlt

def opMod5 (x y : Nat) : Nat := (x + 2 * y) % 5

@[reducible] def magmaMod5 : Magma (Fin 5) where
  op x y := ⟨opMod5 x.1 y.1, Nat.mod_lt _ (Nat.succ_pos 4)⟩

private theorem opMod5_inner_cert :
    (allBelow 5 fun a => allBelow 5 fun d =>
      Nat.beq (opMod5 d (opMod5 a d)) ((2 * a) % 5)) = true := by decide

private theorem opMod5_outer_cert :
    (allBelow 5 fun a => allBelow 5 fun b => allBelow 5 fun c =>
      Nat.beq a (opMod5 b (opMod5 c (opMod5 (opMod5 b c) ((2 * a) % 5))))) = true := by decide

theorem magmaMod5_satisfies_Equation86082 : @Equation86082 (Fin 5) magmaMod5 := by
  intro x y z w
  have hin := Nat.eq_of_beq_eq_true (of_allBelow_true (of_allBelow_true opMod5_inner_cert x.1 x.2) w.1 w.2)
  have hout := Nat.eq_of_beq_eq_true
    (of_allBelow_true (of_allBelow_true (of_allBelow_true opMod5_outer_cert x.1 x.2) y.1 y.2) z.1 z.2)
  apply Fin.eq_of_val_eq
  change x.1 = opMod5 y.1 (opMod5 z.1 (opMod5 (opMod5 y.1 z.1) (opMod5 w.1 (opMod5 x.1 w.1))))
  rw [hin]
  exact hout

theorem magmaMod5_refutes_Equation905134 : ¬ @Equation905134 (Fin 5) magmaMod5 := by
  intro h
  exact absurd (congrArg Fin.val (h ⟨1, Nat.succ_lt_succ (Nat.succ_pos 3)⟩)) (fun hc => nomatch hc)

theorem Equation86082_not_implies_Equation905134 :
    ¬ (∀ (G : Type) [Magma G], Equation86082 G → Equation905134 G) :=
  fun hall => magmaMod5_refutes_Equation905134
    (@hall (Fin 5) magmaMod5 magmaMod5_satisfies_Equation86082)

end EquationalTheories.SpectrumN5Eq86082
