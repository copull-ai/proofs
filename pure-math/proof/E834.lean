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

/-! Erdős 834(ii). The edges are the nine-vertex construction in Appendix A
of R. Li, arXiv 2512.24850. Vertices form the low nine bits of a natural
number. A two-colouring is its blue vertex set. -/
namespace CriticalTriples

def edge (i j k : Nat) : Nat := 2^(i-1) + 2^(j-1) + 2^(k-1)
def edges : List Nat :=
  [edge 1 2 3, edge 1 2 9, edge 1 3 8, edge 1 4 6, edge 1 4 8, edge 1 4 9,
   edge 1 5 7, edge 1 5 8, edge 1 5 9, edge 1 6 7, edge 2 3 6, edge 2 3 7,
   edge 2 4 9, edge 2 5 9, edge 2 6 7, edge 3 4 8, edge 3 5 8, edge 3 6 7,
   edge 4 6 8, edge 4 6 9, edge 5 7 8, edge 5 7 9]

-- Vertex i is bit i, with bits numbered from zero in these tests.
def marked (m i : Nat) : Bool := Nat.beq (m / 2^i % 2) 1

-- The intersection is read from the lowest bit upwards.  A positive m
-- has exactly 1 + floor(log2 m) digits, so no high digits are lost.
def commonDigits : Nat → Nat → Nat → Nat
 | 0, _, _ => 0
 | k + 1, m, n => (m % 2) * (n % 2) + 2 * commonDigits k (m / 2) (n / 2)

def common (m n : Nat) := commonDigits (m.log2 + 1) m n

def properTwo (es : List Nat) (blue : Nat) : Bool :=
  es.all fun e => (common e blue != 0) && (common e blue != e)
def colorableTwo (n : Nat) (es : List Nat) : Bool :=
  (List.range (2^n)).any (properTwo es)
-- After disjointness has been checked, a + b is their union.
def properThree (es : List Nat) (a b : Nat) : Bool :=
  common a b == 0 && es.all (fun e => (common e a != e) && (common e b != e) && (common e (a + b) != 0))
def degree (es : List Nat) (i : Nat) := (es.filter (fun e => marked e i)).length

end CriticalTriples

namespace CriticalTriples

/-- Each deleted edge and each deleted vertex admits its own two-colouring. -/
theorem erdos_834_ii : ∃ (n : Nat) (es : List Nat),
    es.Nodup ∧ es.all (fun e => e < 2^n && ((List.range n).filter (marked e)).length == 3) = true ∧
    (∃ a b : Fin (2^n), properThree es a.val b.val = true) ∧ colorableTwo n es = false ∧
    es.all (fun e => colorableTwo n (es.erase e)) = true ∧
    (List.range n).all (fun v => colorableTwo n (es.filter (fun e => !marked e v))) = true ∧
    (List.range n).all (fun v => 7 ≤ degree es v) = true := by
  refine ⟨9,edges,by decide +kernel,by decide +kernel,?_,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact ⟨⟨1, by decide⟩, ⟨30, by decide⟩, by decide⟩

end CriticalTriples
