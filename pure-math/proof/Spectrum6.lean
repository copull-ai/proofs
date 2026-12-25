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

Right division on the six-element symmetric group satisfies the four-variable
Equation42358811 and refutes Equation16.
This proves a separation at the given size. Minimality is a separate question.
-/

namespace EquationalTheories.SpectrumN6WardS3

class Magma (α : Type _) where
  op : α → α → α

end EquationalTheories.SpectrumN6WardS3

namespace EquationalTheories.SpectrumN6WardS3


private theorem andProof {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

abbrev Equation16 (G : Type _) [Magma G] : Prop :=
  ∀ x y : G, x = (Magma.op y (Magma.op y x))

abbrev Equation42358811 (G : Type _) [Magma G] : Prop :=
  ∀ x y z w : G, x = (Magma.op y (Magma.op (Magma.op (Magma.op (Magma.op z z) x) w) (Magma.op (Magma.op (Magma.op y y) y) w)))

inductive S3 : Type where
  | e0 | e1 | e2 | e3 | e4 | e5

private def codeS3 : S3 → UInt8
  | .e0 => 0
  | .e1 => 1
  | .e2 => 2
  | .e3 => 3
  | .e4 => 4
  | .e5 => 5

private def beqS3 : S3 → S3 → Bool
  | .e0, .e0 => true | .e1, .e1 => true | .e2, .e2 => true
  | .e3, .e3 => true | .e4, .e4 => true | .e5, .e5 => true
  | _, _ => false

private theorem of_beqS3 {a b : S3} (h : beqS3 a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

def s3Mul : S3 → S3 → S3
  | .e0, y => y
  | x, .e0 => x
  | .e1, .e1 => .e2 | .e1, .e2 => .e0 | .e1, .e3 => .e5 | .e1, .e4 => .e3 | .e1, .e5 => .e4
  | .e2, .e1 => .e0 | .e2, .e2 => .e1 | .e2, .e3 => .e4 | .e2, .e4 => .e5 | .e2, .e5 => .e3
  | .e3, .e1 => .e4 | .e3, .e2 => .e5 | .e3, .e3 => .e0 | .e3, .e4 => .e1 | .e3, .e5 => .e2
  | .e4, .e1 => .e5 | .e4, .e2 => .e3 | .e4, .e3 => .e2 | .e4, .e4 => .e0 | .e4, .e5 => .e1
  | .e5, .e1 => .e3 | .e5, .e2 => .e4 | .e5, .e3 => .e1 | .e5, .e4 => .e2 | .e5, .e5 => .e0

def s3Inv : S3 → S3
  | .e0 => .e0 | .e1 => .e2 | .e2 => .e1 | .e3 => .e3 | .e4 => .e4 | .e5 => .e5

@[reducible] instance instMagmaS3 : Magma S3 where
  op x y := s3Mul x (s3Inv y)

def allS3 (p : S3 → Bool) : Bool :=
  p .e0 && p .e1 && p .e2 && p .e3 && p .e4 && p .e5

theorem of_allS3 {p : S3 → Bool} (h : allS3 p = true) (x : S3) : p x = true := by
  have ⟨h04, h5⟩ := andProof h
  have ⟨h03, h4⟩ := andProof h04
  have ⟨h02, h3⟩ := andProof h03
  have ⟨h01, h2⟩ := andProof h02
  have ⟨h0, h1⟩ := andProof h01
  cases x
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem s3Mul_assoc : ∀ a b c : S3, s3Mul (s3Mul a b) c = s3Mul a (s3Mul b c) := by
  have hc : (allS3 fun a => allS3 fun b => allS3 fun c =>
      beqS3 (s3Mul (s3Mul a b) c) (s3Mul a (s3Mul b c))) = true := by decide
  exact fun a b c => of_beqS3 (of_allS3 (of_allS3 (of_allS3 hc a) b) c)

theorem s3_right_inv (a : S3) : s3Mul a (s3Inv a) = .e0 := by cases a <;> rfl
theorem s3_left_inv (a : S3) : s3Mul (s3Inv a) a = .e0 := by cases a <;> rfl
theorem s3_one_mul (a : S3) : s3Mul .e0 a = a := by cases a <;> rfl
theorem s3_inv_inv (a : S3) : s3Inv (s3Inv a) = a := by cases a <;> rfl

theorem s3_mul_inv_rev : ∀ a b : S3, s3Inv (s3Mul a b) = s3Mul (s3Inv b) (s3Inv a) := by
  have hc : (allS3 fun a => allS3 fun b =>
      beqS3 (s3Inv (s3Mul a b)) (s3Mul (s3Inv b) (s3Inv a))) = true := by decide
  exact fun a b => of_beqS3 (of_allS3 (of_allS3 hc a) b)

theorem s3_satisfies_Equation42358811 : Equation42358811 S3 := by
  intro x y z w
  show x = s3Mul y (s3Inv
    (s3Mul (s3Mul (s3Mul (s3Mul z (s3Inv z)) (s3Inv x)) (s3Inv w))
      (s3Inv (s3Mul (s3Mul (s3Mul y (s3Inv y)) (s3Inv y)) (s3Inv w)))))
  rw [s3_right_inv z, s3_right_inv y, s3_one_mul, s3_one_mul]
  rw [s3_mul_inv_rev (s3Inv y) (s3Inv w), s3_inv_inv w, s3_inv_inv y]
  rw [s3Mul_assoc (s3Inv x) (s3Inv w) (s3Mul w y)]
  rw [← s3Mul_assoc (s3Inv w) w y, s3_left_inv w, s3_one_mul]
  rw [s3_mul_inv_rev (s3Inv x) y, s3_inv_inv x]
  rw [← s3Mul_assoc y (s3Inv y) x, s3_right_inv y, s3_one_mul]

theorem s3_refutes_Equation16 : ¬ Equation16 S3 := by
  intro h
  exact (by decide : codeS3 .e3 ≠ codeS3 (Magma.op .e1 (Magma.op .e1 .e3))) (congrArg codeS3 (h .e3 .e1))

theorem Equation42358811_not_implies_Equation16 :
    ¬ (∀ (G : Type) [Magma G], Equation42358811 G → Equation16 G) :=
  fun hall => s3_refutes_Equation16 (hall S3 s3_satisfies_Equation42358811)

end EquationalTheories.SpectrumN6WardS3
