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

/-- Every edge is a 3-element subset of the nine vertices. -/
theorem edges_three_uniform :
    edges.all (fun e => e < 2^9 && ((List.range 9).filter (marked e)).length == 3) = true := by
  decide +kernel

/-- The colour classes `a = 1`, `b = 30` (and the rest) properly 3-colour the hypergraph. -/
theorem witness_proper_three : properThree edges 1 30 = true := by decide +kernel

/-- No vertex 2-colouring of the nine vertices is proper. -/
theorem not_colorable_two : colorableTwo 9 edges = false := by decide +kernel

/-- Each deleted edge and each deleted vertex admits its own two-colouring. -/
theorem erdos_834_ii : ∃ (n : Nat) (es : List Nat),
    es.Nodup ∧ es.all (fun e => e < 2^n && ((List.range n).filter (marked e)).length == 3) = true ∧
    (∃ a b : Fin (2^n), properThree es a.val b.val = true) ∧ colorableTwo n es = false ∧
    es.all (fun e => colorableTwo n (es.erase e)) = true ∧
    (List.range n).all (fun v => colorableTwo n (es.filter (fun e => !marked e v))) = true ∧
    (List.range n).all (fun v => 7 ≤ degree es v) = true := by
  refine ⟨9,edges,by decide +kernel,edges_three_uniform,?_,not_colorable_two,
    by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact ⟨⟨1, by decide⟩, ⟨30, by decide⟩, witness_proper_three⟩


/-! ## Division-Free `UInt64` 9-Bit Hypergraph M5 Word Kernels & M7 Soundness Bridges -/

private abbrev pos2 : 0 < 2 := Nat.succ_pos 1
private theorem pow2_pos (k : Nat) : 0 < 2 ^ k := Nat.pow_pos pos2

private theorem natMulA (a b : Nat) : (c : Nat) → a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => (congrArg (· + a * b) (natMulA a b c)).trans (Nat.mul_add a (b * c) b).symm

private theorem shrink (a : Nat) : {b c : Nat} → a + b = a + c → b = c := by
  induction a with
  | zero => intro b c h; rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ a ih => intro b c h; rw [Nat.succ_add, Nat.succ_add] at h; exact ih (Nat.succ.inj h)

private theorem refill64 {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    cases a with
    | zero => exact False.elim (Nat.not_lt_zero b h)
    | succ a =>
      rw [Nat.succ_sub_succ, Nat.add_succ]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

private theorem modCoreEq (x y : Nat) (hy : 0 < y) : Nat.modCore x y = x % y := by
  have sm : ∀ u, u < y → Nat.modCore u y = u := fun u hu => by
    unfold Nat.modCore; split
    · rw [Nat.modCore.go]; split
      · exact False.elim (Nat.not_le_of_gt hu (by assumption))
      · rfl
    · contradiction
  cases x with
  | zero => exact sm 0 hy
  | succ n =>
    change Nat.modCore (n + 1) y = (if y ≤ n + 1 then Nat.modCore (n + 1) y else n + 1)
    split
    · rfl
    · exact sm (n + 1) (Nat.lt_of_not_ge (by assumption))

private theorem division (x y : Nat) (hy : 0 < y) : y * (x / y) + x % y = x := by
  have go : ∀ f u (hf : u < f), y * Nat.div.go y hy f u hf + Nat.modCore.go y hy f u hf = u := by
    intro f; induction f with
    | zero => intro u hf; exact False.elim (Nat.not_succ_le_zero u hf)
    | succ _ ih =>
      intro u hf; rw [Nat.div.go, Nat.modCore.go]; split
      · rename_i hx; rw [Nat.mul_succ, Nat.add_right_comm, ih, refill64 hx]
      · exact Nat.zero_add u
  rw [← modCoreEq x y hy]; change y * Nat.div x y + Nat.modCore x y = x
  unfold Nat.div Nat.modCore; split
  · apply go
  · contradiction

private theorem remLt (x y : Nat) (hy : 0 < y) : x % y < y := modCoreEq x y hy ▸ Nat.modCore_lt hy

private theorem components (x y q r : Nat) (hy : 0 < y) (hr : r < y) (e : y * q + r = x) : x / y = q ∧ x % y = r := by
  have fb : ∀ a b c d, c < y → a < b → y * a + c ≠ y * b + d := fun a b c d hc hab eq =>
    Nat.lt_irrefl _ (eq ▸ Nat.lt_of_lt_of_le (by rw [Nat.mul_succ]; exact Nat.add_lt_add_left hc _)
      (Nat.le_trans (Nat.mul_le_mul_left y hab) (Nat.le_add_right (y * b) d)))
  have t := (division x y hy).trans e.symm
  have l : x / y = q := Nat.le_antisymm (Nat.le_of_not_gt (fun h => fb _ _ _ _ hr h t.symm))
    (Nat.le_of_not_gt (fun h => fb _ _ _ _ (remLt _ _ hy) h t))
  rw [l] at t; exact ⟨l, shrink _ t⟩

private theorem addMulMod (m q u : Nat) (hm : 0 < m) : (m * q + u) % m = u % m :=
  (components (m * q + u) m (q + u / m) (u % m) hm (remLt u m hm)
    (by rw [Nat.mul_add, Nat.add_assoc, division u m hm])).2

private theorem modSmall {x m : Nat} (hm : 0 < m) (h : x < m) : x % m = x :=
  (components x m 0 x hm h (by rw [Nat.mul_zero, Nat.zero_add])).2

private theorem parity (v : Nat) : v % 2 = 0 ∨ v % 2 = 1 :=
  (by decide : ∀ i : Fin 2, i.val = 0 ∨ i.val = 1) ⟨_, remLt v 2 pos2⟩

private theorem powers (a b : Nat) : 2 ^ (a + b) = 2 ^ a * 2 ^ b := by
  induction b with
  | zero => exact (Nat.mul_one _).symm
  | succ b ih => rw [Nat.add_succ, Nat.pow_succ, ih, Nat.pow_succ, natMulA]

private theorem twice (x : Nat) {y z : Nat} (hy : 0 < y) (hz : 0 < z) :
    x / y / z = x / (y * z) := by
  have small : y * ((x / y) % z) + x % y < y * z :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (remLt x y hy) _)
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left y (remLt _ _ hz))
  have whole : y * z * (x / y / z) + (y * (x / y % z) + x % y) = x := by
    rw [← Nat.add_assoc, natMulA, ← Nat.mul_add, division _ _ hz, division _ _ hy]
  exact (components _ _ _ _ (Nat.mul_pos hy hz) small whole).1.symm

private theorem iteTrue0 {P : Prop} [Decidable P] {α : Sort _} {a b : α} (h : P) :
    (if P then a else b) = a := by
  cases ‹Decidable P› with
  | isFalse hn => exact False.elim (hn h)
  | isTrue _ => rfl

private theorem iteFalse0 {P : Prop} [Decidable P] {α : Sort _} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  cases ‹Decidable P› with
  | isFalse _ => rfl
  | isTrue hp => exact False.elim (h hp)

private theorem u64_add_toNat {a b : UInt64} (h : a.toNat + b.toNat < 18446744073709551616) :
    (a + b).toNat = a.toNat + b.toNat :=
  modSmall (by decide) h

private theorem u64_sub_toNat {a b : UInt64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  let W := 18446744073709551616
  have hWpos : 0 < W := by decide
  have ha : a.toNat < W := a.toBitVec.toFin.isLt
  have hb : b.toNat ≤ W := Nat.le_of_lt b.toBitVec.toFin.isLt
  have hsum : W - b.toNat + a.toNat = W * 1 + (a.toNat - b.toNat) := by
    apply shrink b.toNat
    have hl : b.toNat + (W - b.toNat + a.toNat) = W + a.toNat := by
      rw [← Nat.add_assoc, Nat.add_comm b.toNat (W - b.toNat), refill64 hb]
    have hr : b.toNat + (W * 1 + (a.toNat - b.toNat)) = W + a.toNat := by
      rw [Nat.mul_one, Nat.add_left_comm, Nat.add_comm b.toNat (a.toNat - b.toNat), refill64 h]
    exact hl.trans hr.symm
  change (W - b.toNat + a.toNat) % W = a.toNat - b.toNat
  rw [hsum, addMulMod W 1 _ hWpos]
  exact modSmall hWpos (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha)

def pow2_64 (k : UInt64) : UInt64 :=
  let r0 : UInt64 := if k < 32 then k else k - 32
  let p0 : UInt64 := if k < 32 then 1 else 0x100000000
  let r1 : UInt64 := if r0 < 16 then r0 else r0 - 16
  let p1 : UInt64 := if r0 < 16 then p0 else p0 * 0x10000
  let r2 : UInt64 := if r1 < 8 then r1 else r1 - 8
  let p2 : UInt64 := if r1 < 8 then p1 else p1 * 0x100
  let r3 : UInt64 := if r2 < 4 then r2 else r2 - 4
  let p3 : UInt64 := if r2 < 4 then p2 else p2 * 0x10
  let r4 : UInt64 := if r3 < 2 then r3 else r3 - 2
  let p4 : UInt64 := if r3 < 2 then p3 else p3 * 4
  if r4 < 1 then p4 else p4 * 2

def u64Bit (w idx : UInt64) : UInt64 :=
  if idx < 64 then
    if w * pow2_64 (63 - idx) < 0x8000000000000000 then 0 else 1
  else 0

private theorem sub_lt_of_lt_double {x b : Nat} (hge : b ≤ x) (hlt : x < b + b) : x - b < b := by
  apply Nat.lt_of_not_ge
  intro hge2
  have h1 : b + b ≤ (x - b) + b := Nat.add_le_add_right hge2 b
  rw [refill64 hge] at h1
  exact Nat.not_le_of_gt hlt h1

private theorem stage_spec {B P r p : UInt64} {b : Nat}
    (hB : B.toNat = b) (hP : P.toNat = 2 ^ b)
    (hr : r.toNat < b + b) (hp : p.toNat * 2 ^ r.toNat < 18446744073709551616) :
    let r' := if r < B then r else r - B
    let p' := if r < B then p else p * P
    r'.toNat < b ∧ p'.toNat * 2 ^ r'.toNat = p.toNat * 2 ^ r.toNat := by
  dsimp only
  cases Nat.lt_or_ge r.toNat b with
  | inl hlt =>
    have hltB : r < B := by show r.toNat < B.toNat; rw [hB]; exact hlt
    rw [iteTrue0 hltB, iteTrue0 hltB]
    exact ⟨hlt, rfl⟩
  | inr hge =>
    have hnltB : ¬ (r < B) := by show ¬ (r.toNat < B.toNat); rw [hB]; exact Nat.not_lt_of_ge hge
    rw [iteFalse0 hnltB, iteFalse0 hnltB]
    have hsub : (r - B).toNat = r.toNat - b := by
      rw [u64_sub_toNat (by rw [hB]; exact hge), hB]
    have hr'_lt : (r - B).toNat < b := by rw [hsub]; exact sub_lt_of_lt_double hge hr
    have hsplit : 2 ^ r.toNat = 2 ^ b * 2 ^ (r.toNat - b) := by
      have he : b + (r.toNat - b) = r.toNat := (Nat.add_comm _ _).trans (refill64 hge)
      conv => lhs; rw [← he]
      exact powers b (r.toNat - b)
    have hpP_lt : p.toNat * 2 ^ b < 18446744073709551616 := by
      have hle : p.toNat * 2 ^ b * 1 ≤ p.toNat * 2 ^ b * 2 ^ (r.toNat - b) :=
        Nat.mul_le_mul_left _ (pow2_pos _)
      rw [Nat.mul_one, natMulA, ← hsplit] at hle
      exact Nat.lt_of_le_of_lt hle hp
    have hpP : (p * P).toNat = p.toNat * 2 ^ b := by
      change (p.toNat * P.toNat) % 18446744073709551616 = _
      rw [hP]
      exact modSmall (by decide) hpP_lt
    refine ⟨hr'_lt, ?_⟩
    rw [hpP, hsub, natMulA, ← hsplit]

private theorem pow2_lt_64 {k : Nat} (hk : k < 64) : 2 ^ k < 18446744073709551616 := by
  have hd : 64 = k + ((63 - k) + 1) := by
    have h1 : (k + 1) + (63 - k) = 64 := by
      have hle : k ≤ 63 := Nat.le_of_lt_succ hk
      rw [Nat.add_right_comm k 1 (63 - k), Nat.add_comm k (63 - k), refill64 hle]
    rw [Nat.add_assoc, Nat.add_comm 1 (63 - k)] at h1
    exact h1.symm
  have h64 : 2 ^ 64 = 18446744073709551616 := by decide
  rw [← h64, hd, powers]
  have h2 : 2 ≤ 2 ^ ((63 - k) + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.le_mul_of_pos_right 2 (pow2_pos (63 - k))
  have hle : 2 ^ k * 2 ≤ 2 ^ k * 2 ^ ((63 - k) + 1) := Nat.mul_le_mul_left (2 ^ k) h2
  rw [Nat.mul_two] at hle
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (pow2_pos k)) hle

private theorem pow2_64_toNat_of_lt (k : UInt64) (hk : k.toNat < 64) :
    (pow2_64 k).toNat = 2 ^ k.toNat := by
  have h0 : (1 : UInt64).toNat * 2 ^ k.toNat < 18446744073709551616 := by
    rw [show (1 : UInt64).toNat = 1 by decide, Nat.one_mul]; exact pow2_lt_64 hk
  let r0 : UInt64 := if k < 32 then k else k - 32
  let p0 : UInt64 := if k < 32 then 1 else 0x100000000
  have hp0_eq : p0 = (if k < 32 then (1 : UInt64) else (1 : UInt64) * 0x100000000) := by
    cases Nat.lt_or_ge k.toNat 32 with
    | inl h =>
      have hk32 : k < 32 := h
      change (if k < 32 then (1 : UInt64) else 0x100000000) = _
      rw [iteTrue0 hk32, iteTrue0 hk32]
    | inr h =>
      have hnk32 : ¬ (k < 32) := Nat.not_lt_of_ge h
      change (if k < 32 then (1 : UInt64) else 0x100000000) = _
      rw [iteFalse0 hnk32, iteFalse0 hnk32]; decide
  have ⟨hr0_raw, hp0_raw⟩ := stage_spec (B := 32) (P := 0x100000000) (r := k) (p := 1) (b := 32) (by decide) (by decide) hk h0
  have hr0 : r0.toNat < 32 := hr0_raw
  have hp0 : p0.toNat * 2 ^ r0.toNat = (1 : UInt64).toNat * 2 ^ k.toNat := by rw [hp0_eq]; exact hp0_raw
  let r1 : UInt64 := if r0 < 16 then r0 else r0 - 16
  let p1 : UInt64 := if r0 < 16 then p0 else p0 * 0x10000
  have ⟨hr1, hp1⟩ : r1.toNat < 16 ∧ p1.toNat * 2 ^ r1.toNat = p0.toNat * 2 ^ r0.toNat :=
    stage_spec (B := 16) (P := 0x10000) (r := r0) (p := p0) (b := 16) (by decide) (by decide) hr0 (hp0.symm ▸ h0)
  let r2 : UInt64 := if r1 < 8 then r1 else r1 - 8
  let p2 : UInt64 := if r1 < 8 then p1 else p1 * 0x100
  have h10 := hp1.trans hp0
  have ⟨hr2, hp2⟩ : r2.toNat < 8 ∧ p2.toNat * 2 ^ r2.toNat = p1.toNat * 2 ^ r1.toNat :=
    stage_spec (B := 8) (P := 0x100) (r := r1) (p := p1) (b := 8) (by decide) (by decide) hr1 (h10.symm ▸ h0)
  let r3 : UInt64 := if r2 < 4 then r2 else r2 - 4
  let p3 : UInt64 := if r2 < 4 then p2 else p2 * 0x10
  have h20 := hp2.trans h10
  have ⟨hr3, hp3⟩ : r3.toNat < 4 ∧ p3.toNat * 2 ^ r3.toNat = p2.toNat * 2 ^ r2.toNat :=
    stage_spec (B := 4) (P := 0x10) (r := r2) (p := p2) (b := 4) (by decide) (by decide) hr2 (h20.symm ▸ h0)
  let r4 : UInt64 := if r3 < 2 then r3 else r3 - 2
  let p4 : UInt64 := if r3 < 2 then p3 else p3 * 4
  have h30 := hp3.trans h20
  have ⟨hr4, hp4⟩ : r4.toNat < 2 ∧ p4.toNat * 2 ^ r4.toNat = p3.toNat * 2 ^ r3.toNat :=
    stage_spec (B := 2) (P := 4) (r := r3) (p := p3) (b := 2) (by decide) (by decide) hr3 (h30.symm ▸ h0)
  let r5 : UInt64 := if r4 < 1 then r4 else r4 - 1
  let p5 : UInt64 := if r4 < 1 then p4 else p4 * 2
  have h40 := hp4.trans h30
  have ⟨hr5, hp5⟩ : r5.toNat < 1 ∧ p5.toNat * 2 ^ r5.toNat = p4.toNat * 2 ^ r4.toNat :=
    stage_spec (B := 1) (P := 2) (r := r4) (p := p4) (b := 1) (by decide) (by decide) hr4 (h40.symm ▸ h0)
  have h50 : p5.toNat * 2 ^ r5.toNat = (1 : UInt64).toNat * 2 ^ k.toNat := hp5.trans h40
  have hr5_zero : r5.toNat = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hr5) (Nat.zero_le _)
  rw [hr5_zero, Nat.pow_zero, Nat.mul_one, show (1 : UInt64).toNat = 1 by decide, Nat.one_mul] at h50
  exact h50

private theorem pow2_64_spec (idx : UInt64) (h : idx.toNat < 64) :
    (pow2_64 (63 - idx)).toNat = 2 ^ (63 - idx.toNat) := by
  have hle : idx.toNat ≤ (63 : UInt64).toNat := Nat.le_of_lt_succ h
  have hsub : (63 - idx).toNat = 63 - idx.toNat := u64_sub_toNat hle
  have h63 : (63 - idx).toNat < 64 := by rw [hsub]; exact Nat.lt_succ_of_le (Nat.sub_le 63 idx.toNat)
  rw [pow2_64_toNat_of_lt (63 - idx) h63, hsub]

private theorem u64Bit_toNat (w idx : UInt64) (hidx : idx.toNat < 64) :
    (u64Bit w idx).toNat = (w.toNat / 2 ^ idx.toNat) % 2 := by
  let i := idx.toNat
  let p := 2 ^ i
  let s := 2 ^ (63 - i)
  let H := 9223372036854775808
  let W := 18446744073709551616
  have hWpos : 0 < W := by decide
  have hle63 : i ≤ 63 := Nat.le_of_lt_succ hidx
  have hps : s * p = H := by
    change 2 ^ (63 - i) * 2 ^ i = 2 ^ 63
    rw [← powers (63 - i) i, refill64 hle63]
  have h2ps : s * (p * 2) = W := by
    change 2 ^ (63 - i) * 2 ^ (i + 1) = 2 ^ 64
    rw [← powers (63 - i) (i + 1), ← Nat.add_assoc, refill64 hle63]
  let q := w.toNat / p
  let r := w.toNat % p
  let q2 := q / 2
  let b := q % 2
  have hdiv1 : p * q + r = w.toNat := division w.toNat p (pow2_pos i)
  have hr : r < p := remLt w.toNat p (pow2_pos i)
  have hdiv2 : 2 * q2 + b = q := division q 2 pos2
  have hw_decomp : w.toNat = p * 2 * q2 + (p * b + r) := by
    calc w.toNat
      _ = p * (2 * q2 + b) + r := by rw [hdiv2, hdiv1]
      _ = p * (2 * q2) + p * b + r := by rw [Nat.mul_add]
      _ = p * 2 * q2 + (p * b + r) := by rw [← natMulA p 2 q2, Nat.add_assoc]
  have hmul_decomp : w.toNat * s = W * q2 + (H * b + s * r) := by
    calc w.toNat * s
      _ = s * w.toNat := Nat.mul_comm _ _
      _ = s * (p * 2 * q2 + (p * b + r)) := by rw [hw_decomp]
      _ = s * (p * 2 * q2) + s * (p * b + r) := Nat.mul_add _ _ _
      _ = s * (p * 2) * q2 + (s * (p * b) + s * r) := by rw [← natMulA s (p * 2) q2, Nat.mul_add]
      _ = W * q2 + ((s * p) * b + s * r) := by rw [h2ps, ← natMulA s p b]
      _ = W * q2 + (H * b + s * r) := by rw [hps]
  have hsr_lt : s * r < H := by
    have h1 : s * (r + 1) ≤ s * p := Nat.mul_le_mul_left s hr
    rw [Nat.mul_succ, hps] at h1
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (pow2_pos (63 - i))) h1
  have hprod_toNat : (w * pow2_64 (63 - idx)).toNat = (H * b + s * r) % W := by
    change (w.toNat * (pow2_64 (63 - idx)).toNat) % W = _
    rw [pow2_64_spec idx hidx]
    change (w.toNat * s) % W = _
    rw [hmul_decomp, addMulMod W q2 _ hWpos]
  have hlt64 : idx < 64 := hidx
  unfold u64Bit
  rw [iteTrue0 hlt64]
  have hH_val : (0x8000000000000000 : UInt64).toNat = H := by decide
  rcases parity q with hb0 | hb1
  · have hb0' : b = 0 := hb0
    have hval : (w * pow2_64 (63 - idx)).toNat = s * r := by
      rw [hprod_toNat, hb0', Nat.mul_zero, Nat.zero_add]
      exact modSmall hWpos (Nat.lt_trans hsr_lt (by decide : H < W))
    have hltH : w * pow2_64 (63 - idx) < 0x8000000000000000 := by
      show (w * pow2_64 (63 - idx)).toNat < (0x8000000000000000 : UInt64).toNat
      rw [hval, hH_val]; exact hsr_lt
    rw [iteTrue0 hltH]; exact (by decide : (0 : UInt64).toNat = 0).trans hb0'.symm
  · have hb1' : b = 1 := hb1
    have hltW : H + s * r < W := by
      have hHH : H + H = W := by decide
      rw [← hHH]; exact Nat.add_lt_add_left hsr_lt H
    have hval : (w * pow2_64 (63 - idx)).toNat = H + s * r := by
      rw [hprod_toNat, hb1', Nat.mul_one]
      exact modSmall hWpos hltW
    have hgeH : ¬ (w * pow2_64 (63 - idx) < 0x8000000000000000) := by
      show ¬ ((w * pow2_64 (63 - idx)).toNat < (0x8000000000000000 : UInt64).toNat)
      rw [hval, hH_val]; exact Nat.not_lt_of_ge (Nat.le_add_right H (s * r))
    rw [iteFalse0 hgeH]; exact (by decide : (1 : UInt64).toNat = 1).trans hb1'.symm

def inter9_64 (m n : UInt64) : UInt64 :=
  u64Bit m 0 * u64Bit n 0 +
  2 * (u64Bit m 1 * u64Bit n 1) +
  4 * (u64Bit m 2 * u64Bit n 2) +
  8 * (u64Bit m 3 * u64Bit n 3) +
  16 * (u64Bit m 4 * u64Bit n 4) +
  32 * (u64Bit m 5 * u64Bit n 5) +
  64 * (u64Bit m 6 * u64Bit n 6) +
  128 * (u64Bit m 7 * u64Bit n 7) +
  256 * (u64Bit m 8 * u64Bit n 8)

def u64Ne (a b : UInt64) : Bool :=
  if a < b then true else if b < a then true else false

def disjoint9_64 (aMask bMask : UInt64) : UInt64 :=
  if u64Ne (inter9_64 aMask bMask) 0 then 0 else 1

def properTwoEdge64 (edgeMask blueMask : UInt64) : UInt64 :=
  let c := inter9_64 edgeMask blueMask
  if u64Ne c 0 then (if u64Ne c edgeMask then 1 else 0) else 0

def properThreeEdge64 (edgeMask aMask bMask : UInt64) : UInt64 :=
  if u64Ne (inter9_64 edgeMask aMask) edgeMask then
    if u64Ne (inter9_64 edgeMask bMask) edgeMask then
      if u64Ne (inter9_64 edgeMask (aMask + bMask)) 0 then 1 else 0
    else 0
  else 0

private theorem u64Ne_iff {a b : UInt64} : u64Ne a b = true ↔ a.toNat ≠ b.toNat := by
  unfold u64Ne
  cases Nat.lt_or_ge a.toNat b.toNat with
  | inl hlt =>
    have hab : a < b := hlt
    rw [iteTrue0 hab]; exact ⟨fun _ h => Nat.lt_irrefl _ (h ▸ hlt), fun _ => rfl⟩
  | inr hge =>
    have hnab : ¬ (a < b) := Nat.not_lt_of_ge hge
    rw [iteFalse0 hnab]
    cases Nat.lt_or_ge b.toNat a.toNat with
    | inl hgt =>
      have hba : b < a := hgt
      rw [iteTrue0 hba]; exact ⟨fun _ h => Nat.lt_irrefl _ (h ▸ hgt), fun _ => rfl⟩
    | inr hle =>
      have hnba : ¬ (b < a) := Nat.not_lt_of_ge hle
      rw [iteFalse0 hnba]
      have heq : a.toNat = b.toNat := Nat.le_antisymm hle hge
      exact ⟨fun h => Bool.noConfusion h, fun hne => False.elim (hne heq)⟩

private theorem commonDigits_zero : (k n : Nat) → commonDigits k 0 n = 0
  | 0, _ => rfl
  | k + 1, n => by
    unfold commonDigits
    have h0mod : 0 % 2 = 0 := rfl
    have h0div : 0 / 2 = 0 := rfl
    rw [h0mod, h0div, Nat.zero_mul, Nat.zero_add, commonDigits_zero k (n / 2), Nat.mul_zero]

private theorem div2_lt_pow {m k : Nat} (h : m < 2 ^ (k + 1)) : m / 2 < 2 ^ k := by
  apply Nat.lt_of_not_ge
  intro hge
  have h1 : 2 * 2 ^ k ≤ 2 * (m / 2) := Nat.mul_le_mul_left 2 hge
  have h2 : 2 * (m / 2) ≤ m := by
    conv => rhs; rw [← division m 2 pos2]
    exact Nat.le_add_right _ _
  have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow] at h1
  exact Nat.not_le_of_gt h (Nat.le_trans h1 h2)

private theorem commonDigits_pad : (k j m n : Nat) → m < 2 ^ k →
    commonDigits (k + j) m n = commonDigits k m n
  | 0, j, m, n, hm => by
    have hm0 : m = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hm) (Nat.zero_le _)
    subst hm0; rw [Nat.zero_add, commonDigits_zero]; rfl
  | k + 1, j, m, n, hm => by
    rw [Nat.succ_add]
    unfold commonDigits
    rw [commonDigits_pad k j (m / 2) (n / 2) (div2_lt_pow hm)]

private theorem div32_lt16 {e : Nat} (he : e < 512) : e / 32 < 16 := by
  apply Nat.lt_of_not_ge
  intro hge
  have h1 : 32 * 16 ≤ 32 * (e / 32) := Nat.mul_le_mul_left 32 hge
  have h2 : 32 * (e / 32) ≤ e := by
    conv => rhs; rw [← division e 32 (by decide)]
    exact Nat.le_add_right _ _
  exact Nat.not_le_of_gt he (Nat.le_trans h1 h2)

private theorem common_eq_digits9 (e n : Nat) (he : e < 512) :
    common e n = commonDigits 9 e n := by
  unfold common
  let hi : Fin 16 := ⟨e / 32, div32_lt16 he⟩
  let lo : Fin 32 := ⟨e % 32, remLt e 32 (by decide)⟩
  have he_eq : 32 * hi.val + lo.val = e := division e 32 (by decide)
  have hboth : (32 * hi.val + lo.val).log2 + 1 ≤ 9 ∧
      32 * hi.val + lo.val < 2 ^ ((32 * hi.val + lo.val).log2 + 1) :=
    (by decide : ∀ a : Fin 16, ∀ b : Fin 32,
      (32 * a.val + b.val).log2 + 1 ≤ 9 ∧
      32 * a.val + b.val < 2 ^ ((32 * a.val + b.val).log2 + 1)) hi lo
  rw [he_eq] at hboth
  have h9 : (e.log2 + 1) + (9 - (e.log2 + 1)) = 9 :=
    (Nat.add_comm _ _).trans (refill64 hboth.1)
  have hpad := commonDigits_pad (e.log2 + 1) (9 - (e.log2 + 1)) e n hboth.2
  rw [h9] at hpad
  exact hpad.symm

private theorem bit_prod_bound (m n idx : UInt64) (hidx : idx.toNat < 64) :
    (u64Bit m idx * u64Bit n idx).toNat = ((m.toNat / 2 ^ idx.toNat) % 2) * ((n.toNat / 2 ^ idx.toNat) % 2) ∧
    ((m.toNat / 2 ^ idx.toNat) % 2) * ((n.toNat / 2 ^ idx.toNat) % 2) ≤ 1 := by
  have hm := u64Bit_toNat m idx hidx
  have hn := u64Bit_toNat n idx hidx
  have hml : (m.toNat / 2 ^ idx.toNat) % 2 ≤ 1 := Nat.le_of_lt_succ (remLt _ 2 pos2)
  have hnl : (n.toNat / 2 ^ idx.toNat) % 2 ≤ 1 := Nat.le_of_lt_succ (remLt _ 2 pos2)
  have hle1 : ((m.toNat / 2 ^ idx.toNat) % 2) * ((n.toNat / 2 ^ idx.toNat) % 2) ≤ 1 :=
    Nat.mul_le_mul hml hnl
  have hmul : (u64Bit m idx * u64Bit n idx).toNat =
      ((m.toNat / 2 ^ idx.toNat) % 2) * ((n.toNat / 2 ^ idx.toNat) % 2) := by
    change ((u64Bit m idx).toNat * (u64Bit n idx).toNat) % 18446744073709551616 = _
    rw [hm, hn]
    exact modSmall (by decide) (Nat.lt_of_le_of_lt hle1 (by decide))
  exact ⟨hmul, hle1⟩

private theorem scale_bit_toNat {c : UInt64} {cn : Nat} (hc : c.toNat = cn) (hcn : cn ≤ 256)
    {p : UInt64} {pn : Nat} (hp : p.toNat = pn) (hpn : pn ≤ 1) :
    (c * p).toNat = cn * pn ∧ cn * pn ≤ cn := by
  have hle : cn * pn ≤ cn := by
    have h := Nat.mul_le_mul_left cn hpn; rw [Nat.mul_one] at h; exact h
  have hlt : cn * pn < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hle hcn) (by decide)
  have heq : (c * p).toNat = cn * pn := by
    change (c.toNat * p.toNat) % 18446744073709551616 = _
    rw [hc, hp]; exact modSmall (by decide) hlt
  exact ⟨heq, hle⟩

private theorem u64_add_chain {a b : UInt64} {na nb : Nat}
    (ha : a.toNat = na) (hb : b.toNat = nb) (hlt : na + nb < 18446744073709551616) :
    (a + b).toNat = na + nb := by
  rw [u64_add_toNat (by rw [ha, hb]; exact hlt), ha, hb]

private theorem commonDigits9_expand (a b : Nat) :
    commonDigits 9 a b =
      (a / 1 % 2) * (b / 1 % 2) +
      2 * ((a / 2 % 2) * (b / 2 % 2)) +
      4 * ((a / 4 % 2) * (b / 4 % 2)) +
      8 * ((a / 8 % 2) * (b / 8 % 2)) +
      16 * ((a / 16 % 2) * (b / 16 % 2)) +
      32 * ((a / 32 % 2) * (b / 32 % 2)) +
      64 * ((a / 64 % 2) * (b / 64 % 2)) +
      128 * ((a / 128 % 2) * (b / 128 % 2)) +
      256 * ((a / 256 % 2) * (b / 256 % 2)) := by
  have hd1 : ∀ x : Nat, x / 1 = x := fun x =>
    (components x 1 x 0 (Nat.succ_pos 0) (Nat.succ_pos 0) (Nat.one_mul x)).1
  unfold commonDigits; unfold commonDigits; unfold commonDigits
  unfold commonDigits; unfold commonDigits; unfold commonDigits
  unfold commonDigits; unfold commonDigits; unfold commonDigits
  unfold commonDigits
  rw [Nat.mul_zero, Nat.add_zero]
  repeat rw [twice _ (by decide) pos2]
  rw [hd1 a, hd1 b]
  repeat rw [Nat.mul_add]
  repeat rw [← natMulA]
  repeat rw [← Nat.add_assoc]

private theorem inter9_64_toNat (m n : UInt64) :
    (inter9_64 m n).toNat = commonDigits 9 m.toNat n.toNat := by
  have ⟨e0, b0⟩ := bit_prod_bound m n 0 (by decide)
  have ⟨e1, b1⟩ := scale_bit_toNat (c := 2) (cn := 2) (by decide) (by decide)
    (bit_prod_bound m n 1 (by decide)).1 (bit_prod_bound m n 1 (by decide)).2
  have ⟨e2, b2⟩ := scale_bit_toNat (c := 4) (cn := 4) (by decide) (by decide)
    (bit_prod_bound m n 2 (by decide)).1 (bit_prod_bound m n 2 (by decide)).2
  have ⟨e3, b3⟩ := scale_bit_toNat (c := 8) (cn := 8) (by decide) (by decide)
    (bit_prod_bound m n 3 (by decide)).1 (bit_prod_bound m n 3 (by decide)).2
  have ⟨e4, b4⟩ := scale_bit_toNat (c := 16) (cn := 16) (by decide) (by decide)
    (bit_prod_bound m n 4 (by decide)).1 (bit_prod_bound m n 4 (by decide)).2
  have ⟨e5, b5⟩ := scale_bit_toNat (c := 32) (cn := 32) (by decide) (by decide)
    (bit_prod_bound m n 5 (by decide)).1 (bit_prod_bound m n 5 (by decide)).2
  have ⟨e6, b6⟩ := scale_bit_toNat (c := 64) (cn := 64) (by decide) (by decide)
    (bit_prod_bound m n 6 (by decide)).1 (bit_prod_bound m n 6 (by decide)).2
  have ⟨e7, b7⟩ := scale_bit_toNat (c := 128) (cn := 128) (by decide) (by decide)
    (bit_prod_bound m n 7 (by decide)).1 (bit_prod_bound m n 7 (by decide)).2
  have ⟨e8, b8⟩ := scale_bit_toNat (c := 256) (cn := 256) (by decide) (by decide)
    (bit_prod_bound m n 8 (by decide)).1 (bit_prod_bound m n 8 (by decide)).2
  have s1 := Nat.add_le_add b0 b1
  have s2 := Nat.add_le_add s1 b2
  have s3 := Nat.add_le_add s2 b3
  have s4 := Nat.add_le_add s3 b4
  have s5 := Nat.add_le_add s4 b5
  have s6 := Nat.add_le_add s5 b6
  have s7 := Nat.add_le_add s6 b7
  have s8 := Nat.add_le_add s7 b8
  unfold inter9_64
  have a1 := u64_add_chain e0 e1 (Nat.lt_of_le_of_lt s1 (by decide))
  have a2 := u64_add_chain a1 e2 (Nat.lt_of_le_of_lt s2 (by decide))
  have a3 := u64_add_chain a2 e3 (Nat.lt_of_le_of_lt s3 (by decide))
  have a4 := u64_add_chain a3 e4 (Nat.lt_of_le_of_lt s4 (by decide))
  have a5 := u64_add_chain a4 e5 (Nat.lt_of_le_of_lt s5 (by decide))
  have a6 := u64_add_chain a5 e6 (Nat.lt_of_le_of_lt s6 (by decide))
  have a7 := u64_add_chain a6 e7 (Nat.lt_of_le_of_lt s7 (by decide))
  have a8 := u64_add_chain a7 e8 (Nat.lt_of_le_of_lt s8 (by decide))
  exact a8.trans (commonDigits9_expand m.toNat n.toNat).symm

private theorem peq64 : (n : Nat) → Nat.beq n n = true
  | 0 => rfl
  | n + 1 => peq64 n

private theorem bne_nat_iff (a b : Nat) : (a != b) = true ↔ a ≠ b := by
  change (!(Nat.beq a b)) = true ↔ a ≠ b
  cases h : Nat.beq a b with
  | true =>
    have hab : a = b := Nat.eq_of_beq_eq_true h
    exact ⟨fun hc => Bool.noConfusion hc, fun hne => False.elim (hne hab)⟩
  | false =>
    refine ⟨fun _ heq => ?_, fun _ => rfl⟩
    subst heq
    have htrue : Nat.beq a a = true := peq64 a
    rw [h] at htrue
    exact Bool.noConfusion htrue

theorem m7_disjoint9_64_iff (aMask bMask : UInt64)
    (ha : aMask.toNat < 512) :
    disjoint9_64 aMask bMask = 1 ↔ (common aMask.toNat bMask.toNat == 0) = true := by
  have hc : (inter9_64 aMask bMask).toNat = common aMask.toNat bMask.toNat := by
    rw [inter9_64_toNat, common_eq_digits9 aMask.toNat bMask.toNat ha]
  unfold disjoint9_64
  cases h1 : u64Ne (inter9_64 aMask bMask) 0 with
  | true =>
    have hne0 : common aMask.toNat bMask.toNat ≠ 0 := by
      have h := (u64Ne_iff (a := inter9_64 aMask bMask) (b := 0)).1 h1
      rw [hc, show (0 : UInt64).toNat = 0 by decide] at h; exact h
    refine ⟨fun h => False.elim ((by decide : (0 : UInt64) ≠ 1) h), fun hbeq => ?_⟩
    exact False.elim (hne0 (Nat.eq_of_beq_eq_true hbeq))
  | false =>
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    change Nat.beq (common aMask.toNat bMask.toNat) 0 = true
    cases hbeq : Nat.beq (common aMask.toNat bMask.toNat) 0 with
    | true => rfl
    | false =>
      have hne0 : common aMask.toNat bMask.toNat ≠ 0 := fun heq => by
        rw [heq] at hbeq; exact Bool.noConfusion hbeq
      have ht := (u64Ne_iff (a := inter9_64 aMask bMask) (b := 0)).2
        (by rw [hc, show (0 : UInt64).toNat = 0 by decide]; exact hne0)
      rw [h1] at ht; exact Bool.noConfusion ht

theorem m7_properTwoEdge64_iff (edgeMask blueMask : UInt64)
    (he : edgeMask.toNat < 512) :
    properTwoEdge64 edgeMask blueMask = 1 ↔
      ((common edgeMask.toNat blueMask.toNat != 0) &&
       (common edgeMask.toNat blueMask.toNat != edgeMask.toNat)) = true := by
  have hc : (inter9_64 edgeMask blueMask).toNat = common edgeMask.toNat blueMask.toNat := by
    rw [inter9_64_toNat, common_eq_digits9 edgeMask.toNat blueMask.toNat he]
  unfold properTwoEdge64
  dsimp only
  cases h1 : u64Ne (inter9_64 edgeMask blueMask) 0 with
  | false =>
    refine ⟨fun h => False.elim ((by decide : (0 : UInt64) ≠ 1) h), fun hand => ?_⟩
    cases hleft : (common edgeMask.toNat blueMask.toNat != 0) with
    | false => rw [hleft] at hand; exact Bool.noConfusion hand
    | true =>
      have hne0 := (bne_nat_iff _ _).1 hleft
      have ht := (u64Ne_iff (a := inter9_64 edgeMask blueMask) (b := 0)).2
        (by rw [hc, show (0 : UInt64).toNat = 0 by decide]; exact hne0)
      rw [h1] at ht; exact Bool.noConfusion ht
  | true =>
    have hne0 : common edgeMask.toNat blueMask.toNat ≠ 0 := by
      have h := (u64Ne_iff (a := inter9_64 edgeMask blueMask) (b := 0)).1 h1
      rw [hc, show (0 : UInt64).toNat = 0 by decide] at h; exact h
    have hb1 : (common edgeMask.toNat blueMask.toNat != 0) = true := (bne_nat_iff _ _).2 hne0
    rw [hb1, Bool.true_and]
    cases h2 : u64Ne (inter9_64 edgeMask blueMask) edgeMask with
    | true =>
      have hnee : common edgeMask.toNat blueMask.toNat ≠ edgeMask.toNat := by
        have h := (u64Ne_iff (a := inter9_64 edgeMask blueMask) (b := edgeMask)).1 h2
        rw [hc] at h; exact h
      exact ⟨fun _ => (bne_nat_iff _ _).2 hnee, fun _ => rfl⟩
    | false =>
      refine ⟨fun h => False.elim ((by decide : (0 : UInt64) ≠ 1) h), fun hb2 => ?_⟩
      have hnee := (bne_nat_iff _ _).1 hb2
      have ht := (u64Ne_iff (a := inter9_64 edgeMask blueMask) (b := edgeMask)).2
        (by rw [hc]; exact hnee)
      rw [h2] at ht; exact Bool.noConfusion ht

theorem m7_properThreeEdge64_iff (edgeMask aMask bMask : UInt64)
    (he : edgeMask.toNat < 512)
    (hab : aMask.toNat + bMask.toNat < 18446744073709551616) :
    properThreeEdge64 edgeMask aMask bMask = 1 ↔
      ((common edgeMask.toNat aMask.toNat != edgeMask.toNat) &&
       (common edgeMask.toNat bMask.toNat != edgeMask.toNat) &&
       (common edgeMask.toNat (aMask.toNat + bMask.toNat) != 0)) = true := by
  have hca : (inter9_64 edgeMask aMask).toNat = common edgeMask.toNat aMask.toNat := by
    rw [inter9_64_toNat, common_eq_digits9 _ _ he]
  have hcb : (inter9_64 edgeMask bMask).toNat = common edgeMask.toNat bMask.toNat := by
    rw [inter9_64_toNat, common_eq_digits9 _ _ he]
  have hcab : (inter9_64 edgeMask (aMask + bMask)).toNat =
      common edgeMask.toNat (aMask.toNat + bMask.toNat) := by
    rw [inter9_64_toNat, u64_add_toNat hab, common_eq_digits9 _ _ he]
  unfold properThreeEdge64
  cases h1 : u64Ne (inter9_64 edgeMask aMask) edgeMask with
  | false =>
    refine ⟨fun h => False.elim ((by decide : (0 : UInt64) ≠ 1) h), fun hand => ?_⟩
    cases hb1 : (common edgeMask.toNat aMask.toNat != edgeMask.toNat) with
    | false => rw [hb1] at hand; exact Bool.noConfusion hand
    | true =>
      have ht := (u64Ne_iff (a := inter9_64 edgeMask aMask) (b := edgeMask)).2
        (by rw [hca]; exact (bne_nat_iff _ _).1 hb1)
      rw [h1] at ht; exact Bool.noConfusion ht
  | true =>
    have hb1 : (common edgeMask.toNat aMask.toNat != edgeMask.toNat) = true :=
      (bne_nat_iff _ _).2 (by
        have h := (u64Ne_iff (a := inter9_64 edgeMask aMask) (b := edgeMask)).1 h1
        rw [hca] at h; exact h)
    rw [hb1, Bool.true_and]
    cases h2 : u64Ne (inter9_64 edgeMask bMask) edgeMask with
    | false =>
      refine ⟨fun h => False.elim ((by decide : (0 : UInt64) ≠ 1) h), fun hand => ?_⟩
      cases hb2 : (common edgeMask.toNat bMask.toNat != edgeMask.toNat) with
      | false => rw [hb2] at hand; exact Bool.noConfusion hand
      | true =>
        have ht := (u64Ne_iff (a := inter9_64 edgeMask bMask) (b := edgeMask)).2
          (by rw [hcb]; exact (bne_nat_iff _ _).1 hb2)
        rw [h2] at ht; exact Bool.noConfusion ht
    | true =>
      have hb2 : (common edgeMask.toNat bMask.toNat != edgeMask.toNat) = true :=
        (bne_nat_iff _ _).2 (by
          have h := (u64Ne_iff (a := inter9_64 edgeMask bMask) (b := edgeMask)).1 h2
          rw [hcb] at h; exact h)
      rw [hb2, Bool.true_and]
      cases h3 : u64Ne (inter9_64 edgeMask (aMask + bMask)) 0 with
      | true =>
        have hb3 : (common edgeMask.toNat (aMask.toNat + bMask.toNat) != 0) = true :=
          (bne_nat_iff _ _).2 (by
            have h := (u64Ne_iff (a := inter9_64 edgeMask (aMask + bMask)) (b := 0)).1 h3
            rw [hcab, show (0 : UInt64).toNat = 0 by decide] at h; exact h)
        exact ⟨fun _ => hb3, fun _ => rfl⟩
      | false =>
        refine ⟨fun h => False.elim ((by decide : (0 : UInt64) ≠ 1) h), fun hb3 => ?_⟩
        have ht := (u64Ne_iff (a := inter9_64 edgeMask (aMask + bMask)) (b := 0)).2
          (by rw [hcab, show (0 : UInt64).toNat = 0 by decide]; exact (bne_nat_iff _ _).1 hb3)
        rw [h3] at ht; exact Bool.noConfusion ht

/-! ## The Kernels on the Actual Hypergraph and its Witness Colouring (M6) -/

private theorem and_split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => exact False.elim (Bool.noConfusion h)
  | true => exact ⟨rfl, h⟩

private theorem all_true_of_mem {α : Type} (p : α → Bool) :
    (l : List α) → l.all p = true → ∀ x, x ∈ l → p x = true
  | [], _, _, hx => nomatch hx
  | a :: as, h, x, hx => by
    have ⟨h1, h2⟩ := and_split (a := p a) (b := as.all p) h
    cases hx with
    | head => exact h1
    | tail _ hx' => exact all_true_of_mem p as h2 x hx'

private theorem exists_false_of_all_false {α : Type} (p : α → Bool) :
    (l : List α) → l.all p = false → ∃ x, x ∈ l ∧ p x = false
  | [], h => Bool.noConfusion (show true = false from h)
  | a :: as, h => by
    cases hpa : p a with
    | false => exact ⟨a, List.Mem.head as, hpa⟩
    | true =>
      have h2 : as.all p = false := by
        have h' : (p a && as.all p) = false := h
        rw [hpa] at h'; exact h'
      have ⟨x, hx, hpx⟩ := exists_false_of_all_false p as h2
      exact ⟨x, List.Mem.tail a hx, hpx⟩

private theorem any_false_of_mem {α : Type} (p : α → Bool) :
    (l : List α) → l.any p = false → ∀ x, x ∈ l → p x = false
  | [], _, _, hx => nomatch hx
  | a :: as, h, x, hx => by
    have h' : (p a || as.any p) = false := h
    cases hpa : p a with
    | true => rw [hpa] at h'; exact Bool.noConfusion (show true = false from h')
    | false =>
      rw [hpa] at h'
      cases hx with
      | head => exact hpa
      | tail _ hx' => exact any_false_of_mem p as h' x hx'

private theorem mem_range_loop : (n : Nat) → (ns : List Nat) → (b : Nat) → (b < n ∨ b ∈ ns) →
    b ∈ List.range.loop n ns
  | 0, _, b, h => h.elim (fun hb => False.elim (Nat.not_lt_zero b hb)) id
  | n + 1, ns, b, h =>
    mem_range_loop n (n :: ns) b (h.elim
      (fun hb => (Nat.lt_or_ge b n).elim Or.inl
        (fun hge => Or.inr (Nat.le_antisymm (Nat.le_of_lt_succ hb) hge ▸ List.Mem.head ns)))
      (fun hm => Or.inr (List.Mem.tail n hm)))

private theorem edge_lt_512 {e : Nat} (he : e ∈ edges) : e < 512 :=
  of_decide_eq_true (and_split (all_true_of_mem _ edges edges_three_uniform e he)).1

/-- **M6 (witness colour classes).** The disjointness kernel accepts the colour classes `a = 1`,
    `b = 30` of `erdos_834_ii`. -/
theorem m7_disjoint9_64_on_witness : disjoint9_64 1 30 = 1 := by
  have h1 : (1 : UInt64).toNat = 1 := by decide
  have h30 : (30 : UInt64).toNat = 30 := by decide
  have hd := m7_disjoint9_64_iff 1 30 (by decide)
  rw [h1, h30] at hd
  exact hd.2 (and_split witness_proper_three).1

/-- **M6 (witness 3-colouring).** The three-colour kernel accepts the colour classes `a = 1`,
    `b = 30` of `erdos_834_ii` on every edge word of the hypergraph. -/
theorem m7_properThreeEdge64_on_witness (eW : UInt64) (he : eW.toNat ∈ edges) :
    properThreeEdge64 eW 1 30 = 1 := by
  have h1 : (1 : UInt64).toNat = 1 := by decide
  have h30 : (30 : UInt64).toNat = 30 := by decide
  have ht := m7_properThreeEdge64_iff eW 1 30 (edge_lt_512 he) (by decide)
  rw [h1, h30] at ht
  exact ht.2 (all_true_of_mem _ edges (and_split witness_proper_three).2 _ he)

private theorem properTwoEdge64_zero_or_one (e b : UInt64) :
    properTwoEdge64 e b = 0 ∨ properTwoEdge64 e b = 1 := by
  unfold properTwoEdge64
  dsimp only
  cases u64Ne (inter9_64 e b) 0 with
  | false => exact Or.inl rfl
  | true =>
    cases u64Ne (inter9_64 e b) e with
    | false => exact Or.inl rfl
    | true => exact Or.inr rfl

/-- **M6 (no proper 2-colouring).** For every blue-mask word below `2^9`, some edge of the
    hypergraph is rejected by the two-colour kernel: the word-level form of
    `colorableTwo 9 edges = false` in `erdos_834_ii`. -/
theorem m7_properTwoEdge64_rejects_every_mask (blue : UInt64) (hb : blue.toNat < 512) :
    ∃ e, e ∈ edges ∧ ∀ eW : UInt64, eW.toNat = e → properTwoEdge64 eW blue = 0 := by
  have hfalse : properTwo edges blue.toNat = false :=
    any_false_of_mem _ (List.range (2^9)) not_colorable_two _
      (mem_range_loop (2^9) [] blue.toNat (Or.inl hb))
  have ⟨e, he, hbody⟩ := exists_false_of_all_false _ edges hfalse
  refine ⟨e, he, fun eW heW => ?_⟩
  subst heW
  cases properTwoEdge64_zero_or_one eW blue with
  | inl h0 => exact h0
  | inr h1 =>
    exact Bool.noConfusion
      (((m7_properTwoEdge64_iff eW blue (edge_lt_512 he)).1 h1).symm.trans hbody)

end CriticalTriples
