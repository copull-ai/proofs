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

A five-element model of Equation5099 refuting Equation5
This proves a separation at the given size. Minimality is a separate question.
-/

namespace EquationalTheories.SpectrumN5Eq5099

class Magma (α : Type _) where
  op : α → α → α

end EquationalTheories.SpectrumN5Eq5099

namespace EquationalTheories.SpectrumN5Eq5099


private theorem andProof {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

abbrev Equation5 (G : Type _) [Magma G] : Prop :=
  ∀ x y : G, x = (Magma.op y x)

abbrev Equation5099 (G : Type _) [Magma G] : Prop :=
  ∀ x y : G, x = (Magma.op y (Magma.op y (Magma.op y (Magma.op y (Magma.op y x)))))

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

def op5099 (x y : Nat) : Nat :=
  match 5 * x + y with
  | 0 => 4
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 2
  | 6 => 3
  | 7 => 4
  | 8 => 0
  | 9 => 1
  | 10 => 0
  | 11 => 1
  | 12 => 2
  | 13 => 3
  | 14 => 4
  | 15 => 3
  | 16 => 4
  | 17 => 0
  | 18 => 1
  | 19 => 2
  | 20 => 1
  | 21 => 2
  | 22 => 3
  | 23 => 4
  | 24 => 0
  | _ => 0

theorem op5099_lt {x y : Nat} (hx : x < 5) (hy : y < 5) : op5099 x y < 5 := by
  have hc : (allBelow 5 fun a => allBelow 5 fun b => Nat.ble (op5099 a b + 1) 5) = true := by decide +kernel
  exact Nat.le_of_ble_eq_true (of_allBelow_true (of_allBelow_true hc x hx) y hy)

@[reducible] def magma5099 : Magma (Fin 5) where
  op x y := ⟨op5099 x.1 y.1, op5099_lt x.2 y.2⟩

theorem magma5099_satisfies_Equation5099 : @Equation5099 (Fin 5) magma5099 := by
  have hcheck : (allBelow 5 fun a => allBelow 5 fun b =>
      Nat.beq a (op5099 b (op5099 b (op5099 b (op5099 b (op5099 b a)))))) = true := by decide +kernel
  intro x y
  exact Fin.eq_of_val_eq (Nat.eq_of_beq_eq_true
    (of_allBelow_true (of_allBelow_true hcheck x.1 x.2) y.1 y.2))

theorem magma5099_refutes_Equation5 : ¬ @Equation5 (Fin 5) magma5099 := by
  intro h
  exact absurd (congrArg Fin.val (h ⟨0, by decide⟩ ⟨0, by decide⟩)) (by decide)

theorem Equation5099_not_implies_Equation5 :
    ¬ (∀ (G : Type) [Magma G], Equation5099 G → Equation5 G) :=
  fun hall => magma5099_refutes_Equation5 (@hall (Fin 5) magma5099 magma5099_satisfies_Equation5099)

end EquationalTheories.SpectrumN5Eq5099
