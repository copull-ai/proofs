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

/-! Erdős 1033, the three-halves degree-sum question. Join an independent
set of size nine to a matching on fourteen vertices. There are 133 edges,
and every triangle has vertex degrees 14, 10 and 10. -/
namespace TriangleDegreeSums

abbrev Graph (n : Nat) := Fin n → Fin n → Bool

def edgeCount {n : Nat} (g : Graph n) : Nat :=
  ((List.finRange n).map (fun i => ((List.finRange n).filter
    (fun j => i < j && g i j)).length)).sum

def degree {n : Nat} (g : Graph n) (i : Fin n) :=
  ((List.finRange n).filter (g i)).length

def graph : Graph 23 := fun i j =>
  if i.val < 9 then decide (9 ≤ j.val) else if j.val < 9 then true
  else decide (i ≠ j ∧ (i.val-9)/2 = (j.val-9)/2)

end TriangleDegreeSums

namespace TriangleDegreeSums

theorem erdos_1033_three_halves : ¬ ∀ (n : Nat) (g : Graph n),
    (∀ i, g i i = false) → (∀ i j, g i j = g j i) → n^2 < 4*edgeCount g →
    ∃ a b c, g a b=true ∧ g a c=true ∧ g b c=true ∧
      3*n ≤ 2*(degree g a + degree g b + degree g c) := by
  intro h
  have ec : edgeCount graph = 133 := by decide +kernel
  have degrees : ∀ v, degree graph v = (if v.val < 9 then 14 else 10) := by decide +kernel
  have bound : ∀ a b c : Fin 23, graph a b=true → graph a c=true → graph b c=true →
      (if a.val<9 then 14 else 10) + (if b.val<9 then 14 else 10) +
        (if c.val<9 then 14 else 10) = 34 := by decide +kernel
  obtain ⟨a,b,c,ab,ac,bc,big⟩ := h 23 graph (by decide +kernel) (by decide +kernel) (by rw [ec]; decide)
  rw [degrees a,degrees b,degrees c,bound a b c ab ac bc] at big
  exact (by decide : ¬ 3*23 ≤ 2*34) big

end TriangleDegreeSums
