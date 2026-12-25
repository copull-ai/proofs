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

/-! Two precise readings of coprimality for the explicit sums in Problem 939.
The two lists use the coefficient convention c * m^r. The assertions concern
these witnesses only. Failure of the stronger test says nothing about other lists.
-/
namespace TwoReadings

def values (r : Nat) (terms : List (Nat × Nat)) : List Nat :=
  terms.map fun cm => cm.1 * cm.2 ^ r

def collective (l : List Nat) : Prop := l.foldr Nat.gcd 0 = 1

def byPairs (l : List Nat) : Prop := l.Pairwise (fun a b => Nat.gcd a b = 1)

theorem tailCollision {x y z : Nat} {xs : List Nat} (h : Nat.gcd y z ≠ 1) :
    ¬ byPairs (x :: y :: z :: xs) := by
  intro good
  cases good with
  | cons _ rest =>
    cases rest with
    | cons hy _ => exact h (hy z (.head _))

end TwoReadings

namespace TwoReadings

def terms7 : List (Nat × Nat) :=
  [(1, 211 ^ (7 : Nat) - 210 ^ (7 : Nat)), (14, 211 ^ (6 : Nat) * 210),
   (70, 211 ^ (4 : Nat) * 210 ^ (3 : Nat)), (42, 211 ^ (2 : Nat) * 210 ^ (5 : Nat)),
   (2, 210 ^ (7 : Nat))]

def terms8 : List (Nat × Nat) :=
  [(1, 43 ^ (8 : Nat) - 42 ^ (8 : Nat)), (16, 43 ^ (7 : Nat) * 42),
   (48, 43 ^ (5 : Nat) * 42 ^ (3 : Nat)), (64, 43 ^ (5 : Nat) * 42 ^ (3 : Nat)),
   (112, 43 ^ (3 : Nat) * 42 ^ (5 : Nat)), (16, 43 * 42 ^ (7 : Nat))]

theorem seven :
    collective (values 7 terms7) ∧ ¬ byPairs (values 7 terms7) ∧
    (values 7 terms7).sum = (211 ^ (7 : Nat) + 210 ^ (7 : Nat)) ^ (7 : Nat) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold collective
    decide +kernel
  · apply tailCollision
    decide +kernel
  · decide +kernel

theorem eight :
    collective (values 8 terms8) ∧ ¬ byPairs (values 8 terms8) ∧
    (values 8 terms8).sum = (43 ^ (8 : Nat) + 42 ^ (8 : Nat)) ^ (8 : Nat) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold collective
    decide +kernel
  · apply tailCollision
    decide +kernel
  · decide +kernel

theorem both_senses_do_not_coincide :
    ¬ (∀ xs : List Nat, collective xs → byPairs xs) :=
  fun h => seven.2.1 (h _ seven.1)

end TwoReadings
