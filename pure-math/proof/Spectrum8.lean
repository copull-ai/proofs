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

An eight-element loop satisfying Equation910472 but refuting Equation914612
and Equation4512. The loop operations are explicit.
This proves a separation at the given size. Minimality is a separate question.
-/

namespace EquationalTheories.SpectrumN8BurnBolLoop

class Magma (α : Type _) where
  op : α → α → α

end EquationalTheories.SpectrumN8BurnBolLoop

namespace EquationalTheories.SpectrumN8BurnBolLoop


private theorem andProof {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

abbrev Equation4512 (G : Type _) [Magma G] : Prop :=
  ∀ x y z : G, (Magma.op x (Magma.op y z)) = (Magma.op (Magma.op x y) z)

abbrev Equation910472 (G : Type _) [Magma G] : Prop :=
  ∀ x y z : G, (Magma.op x (Magma.op y (Magma.op x z))) = (Magma.op (Magma.op x (Magma.op y x)) z)

abbrev Equation914612 (G : Type _) [Magma G] : Prop :=
  ∀ x y z : G, (Magma.op x (Magma.op y (Magma.op x z))) = (Magma.op (Magma.op (Magma.op x y) x) z)

def IsLoopWithUnit (G : Type _) [Magma G] (e : G) : Prop :=
  (∀ x : G, (Magma.op e x) = x ∧ (Magma.op x e) = x) ∧
  (∀ a b : G, ∃ x : G, (Magma.op a x) = b) ∧
  (∀ a b : G, ∃ y : G, (Magma.op y a) = b)

inductive Q4 : Type where
  | c0 | c1 | c2 | c3

private def codeQ4 : Q4 → Nat
  | .c0 => 0
  | .c1 => 1
  | .c2 => 2
  | .c3 => 3

private def beqQ4 (a b : Q4) : Bool := Nat.beq (codeQ4 a) (codeQ4 b)

private theorem of_beqQ4 {x y : Q4} (h : beqQ4 x y = true) : x = y := by
  cases x <;> cases y <;> first | rfl | cases h

def addQ4 : Q4 → Q4 → Q4
  | .c0, y => y
  | .c1, .c0 => .c1 | .c1, .c1 => .c2 | .c1, .c2 => .c3 | .c1, .c3 => .c0
  | .c2, .c0 => .c2 | .c2, .c1 => .c3 | .c2, .c2 => .c0 | .c2, .c3 => .c1
  | .c3, .c0 => .c3 | .c3, .c1 => .c0 | .c3, .c2 => .c1 | .c3, .c3 => .c2

def negQ4 : Q4 → Q4
  | .c0 => .c0 | .c1 => .c3 | .c2 => .c2 | .c3 => .c1

def subQ4 (x y : Q4) : Q4 := addQ4 x (negQ4 y)

def allQ4 (p : Q4 → Bool) : Bool :=
  p .c0 && p .c1 && p .c2 && p .c3

private theorem of_allQ4 {p : Q4 → Bool} (h : allQ4 p = true) (x : Q4) : p x = true := by
  have ⟨h02, h3⟩ := andProof h
  have ⟨h01, h2⟩ := andProof h02
  have ⟨h0, h1⟩ := andProof h01
  cases x
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private theorem q4_bol_laws_certA :
    (allQ4 fun x => allQ4 fun y => allQ4 fun z =>
      beqQ4 (addQ4 x (addQ4 y (addQ4 x z))) (addQ4 (addQ4 x (addQ4 y x)) z) &&
      beqQ4 (addQ4 x (subQ4 (addQ4 x z) y)) (subQ4 z (addQ4 x (addQ4 y x))) &&
      beqQ4 (subQ4 (addQ4 y (addQ4 x z)) x) (addQ4 (subQ4 (addQ4 y x) x) z)) = true := by decide

private theorem q4_bol_laws_certB :
    (allQ4 fun x => allQ4 fun y => allQ4 fun z =>
      beqQ4 (addQ4 x (addQ4 y (subQ4 z x))) (addQ4 (subQ4 (addQ4 y x) x) z) &&
      beqQ4 (addQ4 x (subQ4 (addQ4 x z) y)) (addQ4 (addQ4 x (subQ4 x y)) z) &&
      beqQ4 (subQ4 (addQ4 y (subQ4 z x)) x) (subQ4 z (addQ4 x (subQ4 x y)))) = true := by decide

private theorem q4_div_laws_cert :
    (allQ4 fun a => allQ4 fun b =>
      beqQ4 (addQ4 a (subQ4 b a)) b &&
      beqQ4 (subQ4 (addQ4 b a) a) b &&
      beqQ4 (addQ4 (subQ4 b a) a) b &&
      beqQ4 (subQ4 a (subQ4 a b)) b) = true := by decide

abbrev Burn8 : Type := Bool × Q4

@[reducible] instance instMagmaBurn8 : Magma Burn8 where
  op u v := (xor u.1 v.1, cond (u.1 && v.1) (subQ4 v.2 u.2) (addQ4 u.2 v.2))

def ldivBurn8 (a b : Burn8) : Burn8 :=
  let sx := xor a.1 b.1
  (sx, cond (a.1 && sx) (addQ4 b.2 a.2) (subQ4 b.2 a.2))

def rdivBurn8 (b a : Burn8) : Burn8 :=
  let sy := xor b.1 a.1
  (sy, cond (sy && a.1) (subQ4 a.2 b.2) (subQ4 b.2 a.2))

theorem burn8_isLoop : IsLoopWithUnit Burn8 (false, .c0) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, x⟩
    cases s <;> cases x <;> exact ⟨rfl, rfl⟩
  · rintro ⟨sa, a⟩ ⟨sb, b⟩
    have hc := of_allQ4 (of_allQ4 q4_div_laws_cert a) b
    have ⟨h13, _⟩ := andProof hc
    have ⟨h12, _⟩ := andProof h13
    have ⟨h1, h2⟩ := andProof h12
    refine ⟨ldivBurn8 (sa, a) (sb, b), ?_⟩
    cases sa <;> cases sb
    · exact congrArg (false, ·) (of_beqQ4 h1)
    · exact congrArg (true, ·) (of_beqQ4 h1)
    · exact congrArg (false, ·) (of_beqQ4 h2)
    · exact congrArg (true, ·) (of_beqQ4 h1)
  · rintro ⟨sa, a⟩ ⟨sb, b⟩
    have hc := of_allQ4 (of_allQ4 q4_div_laws_cert a) b
    have ⟨h13, h4⟩ := andProof hc
    have ⟨_, h3⟩ := andProof h13
    refine ⟨rdivBurn8 (sb, b) (sa, a), ?_⟩
    cases sb <;> cases sa
    · exact congrArg (false, ·) (of_beqQ4 h3)
    · exact congrArg (false, ·) (of_beqQ4 h4)
    · exact congrArg (true, ·) (of_beqQ4 h3)
    · exact congrArg (true, ·) (of_beqQ4 h3)

theorem burn8_satisfies_Equation910472 : Equation910472 Burn8 := by
  rintro ⟨s1, x⟩ ⟨s2, y⟩ ⟨s3, z⟩
  have hcA := of_allQ4 (of_allQ4 (of_allQ4 q4_bol_laws_certA x) y) z
  have hcB := of_allQ4 (of_allQ4 (of_allQ4 q4_bol_laws_certB x) y) z
  have ⟨h12, h3⟩ := andProof hcA
  have ⟨h1, h2⟩ := andProof h12
  have ⟨h45, h6⟩ := andProof hcB
  have ⟨h4, h5⟩ := andProof h45
  cases s1 <;> cases s2 <;> cases s3
  · exact congrArg (false, ·) (of_beqQ4 h1)
  · exact congrArg (true, ·)  (of_beqQ4 h1)
  · exact congrArg (true, ·)  (of_beqQ4 h1)
  · exact congrArg (false, ·) (of_beqQ4 h2)
  · exact congrArg (false, ·) (of_beqQ4 h3)
  · exact congrArg (true, ·)  (of_beqQ4 h4)
  · exact congrArg (true, ·)  (of_beqQ4 h5)
  · exact congrArg (false, ·) (of_beqQ4 h6)

theorem burn8_refutes_Equation914612 : ¬ Equation914612 Burn8 := by
  intro h
  have heq := congrArg Prod.snd (h (true, .c0) (false, .c1) (false, .c0))
  exact absurd (congrArg codeQ4 heq) (by decide)

theorem burn8_refutes_Equation4512 : ¬ Equation4512 Burn8 := by
  intro h
  have heq := congrArg Prod.snd (h (false, .c1) (true, .c0) (true, .c0))
  exact absurd (congrArg codeQ4 heq) (by decide)

theorem Loop_Equation910472_not_implies_Equation914612 :
    ¬ (∀ (G : Type) [Magma G], (∃ e : G, IsLoopWithUnit G e) → Equation910472 G → Equation914612 G) :=
  fun hall => burn8_refutes_Equation914612
    (hall Burn8 ⟨(false, .c0), burn8_isLoop⟩ burn8_satisfies_Equation910472)

theorem Equation910472_not_implies_Equation914612 :
    ¬ (∀ (G : Type) [Magma G], Equation910472 G → Equation914612 G) :=
  fun hall => burn8_refutes_Equation914612 (hall Burn8 burn8_satisfies_Equation910472)

end EquationalTheories.SpectrumN8BurnBolLoop
