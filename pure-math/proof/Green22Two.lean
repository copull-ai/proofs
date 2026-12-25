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
# Ben Green's Open Problem 22: monochromatic `x + y` and `x * y` — exact thresholds for one and two colours

*Reference:* B. Green, "100 open problems", Problem 22, and `GreensOpenProblems/22.lean` of the
`formal-conjectures` repository, where `green_22.variants.lower_nine` is the motivating variant.

> If `{1, …, N}` is `r`-coloured then, for `N ≥ N₀(r)`, there are integers `x, y ≥ 3` such that
> `x + y` and `x * y` have the same colour.  Find reasonable bounds for `N₀(r)`.

The known general upper bound is doubly exponential in a power of `r`.  This file determines the
threshold exactly for one and two colours:

* `lower_nine` : for every `r ≥ 1`, forcing needs `N ≥ 9` (the benchmark statement);
* `forced_one_iff` : with one colour, forcing happens exactly when `N ≥ 9`, so `N₀(1) = 9`;
* `forced_two_iff` : with two colours, forcing happens exactly when `N ≥ 54`, so `N₀(2) = 54`.

For two colours, join `x + y` to `x * y` for all `x, y ≥ 3`.  Up to `53` this graph is bipartite
(an explicit 2-colouring is checked by the kernel), and at `54` the nine products

  `3·7, 4·6, 3·8, 5·6, 3·10, 4·9, 3·12, 6·9, 3·18`

close the odd cycle `21 – 10 – 24 – 11 – 30 – 13 – 36 – 15 – 54 – 21`.

Encoding: a colouring is a function `ℕ → Fin r`; only its values on `{1, …, N}` matter, which
matches colourings of `{1, …, N}` for `r ≥ 1`.
-/

namespace Crystal.Green22

/-- Every colouring with `r` colours has `x, y ≥ 3` such that `x + y` and `x * y` both lie in
`{1, …, N}` and receive the same colour. -/
def Forced (N r : Nat) : Prop :=
  ∀ c : Nat → Fin r, ∃ x y, 3 ≤ x ∧ 3 ≤ y ∧ x + y ≤ N ∧ x * y ≤ N ∧ c (x + y) = c (x * y)

end Crystal.Green22

namespace Crystal.Green22

theorem Forced.mono {N M r : Nat} (h : Forced N r) (hNM : N ≤ M) : Forced M r := fun c =>
  let ⟨x, y, hx, hy, hs, hp, hc⟩ := h c
  ⟨x, y, hx, hy, Nat.le_trans hs hNM, Nat.le_trans hp hNM, hc⟩

/-- **`green_22.variants.lower_nine`.**  If every `r`-colouring of `{1, …, N}` has a monochromatic
pair `x + y`, `x * y` with `x, y ≥ 3`, then `N ≥ 9`. -/
theorem lower_nine (r : Nat) (hr : r ≠ 0) (N : Nat) (h : Forced N r) : 9 ≤ N :=
  let ⟨_, _, hx, hy, _, hp, _⟩ := h (fun _ => ⟨0, Nat.pos_of_ne_zero hr⟩)
  Nat.le_trans (Nat.mul_le_mul hx hy) hp

/-! ## One colour -/

theorem forced_one : Forced 9 1 := fun c =>
  ⟨3, 3, Nat.le_refl 3, Nat.le_refl 3, by decide, by decide,
    Fin.eq_of_val_eq ((Nat.le_antisymm (Nat.le_of_lt_succ (c (3 + 3)).isLt) (Nat.zero_le _)).trans
      (Nat.le_antisymm (Nat.le_of_lt_succ (c (3 * 3)).isLt) (Nat.zero_le _)).symm)⟩

/-- **`N₀(1) = 9`.** -/
theorem forced_one_iff (N : Nat) : Forced N 1 ↔ 9 ≤ N :=
  ⟨lower_nine 1 (by decide) N, fun h => forced_one.mono h⟩

/-! ## Two colours: the odd cycle at `54` -/

/-- Among three colours out of two, two coincide. -/
theorem pigeon : ∀ a b d : Fin 2, a = b ∨ b = d ∨ a = d := by decide

theorem forced_two : Forced 54 2 := fun c =>
  match pigeon (c 21) (c 10) (c 24) with
  | .inl h => ⟨3, 7, by decide, by decide, by decide, by decide, h.symm⟩
  | .inr (.inl h) => ⟨4, 6, by decide, by decide, by decide, by decide, h⟩
  | .inr (.inr h1) =>
    match pigeon (c 24) (c 11) (c 30) with
    | .inl h => ⟨3, 8, by decide, by decide, by decide, by decide, h.symm⟩
    | .inr (.inl h) => ⟨5, 6, by decide, by decide, by decide, by decide, h⟩
    | .inr (.inr h2) =>
      match pigeon (c 30) (c 13) (c 36) with
      | .inl h => ⟨3, 10, by decide, by decide, by decide, by decide, h.symm⟩
      | .inr (.inl h) => ⟨4, 9, by decide, by decide, by decide, by decide, h⟩
      | .inr (.inr h3) =>
        match pigeon (c 36) (c 15) (c 54) with
        | .inl h => ⟨3, 12, by decide, by decide, by decide, by decide, h.symm⟩
        | .inr (.inl h) => ⟨6, 9, by decide, by decide, by decide, by decide, h⟩
        | .inr (.inr h4) =>
          ⟨3, 18, by decide, by decide, by decide, by decide, h1.trans (h2.trans (h3.trans h4))⟩

/-! ## Two colours: a colouring of `{1, …, 53}` -/

/-- `true` iff `f k = true` for every `k < n`. -/
def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

private theorem splitBoth {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => exact False.elim (Bool.noConfusion h)
  | true => exact ⟨rfl, h⟩

private theorem splitEither {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | false => exact Or.inr h
  | true => exact Or.inl rfl

private theorem subLe : ∀ {a b c : Nat}, a + b ≤ c → a ≤ c - b
  | _, 0, _, h => h
  | _, _ + 1, 0, h => False.elim (Nat.not_lt_zero _ h)
  | _, b + 1, c + 1, h => Nat.succ_sub_succ c b ▸ subLe (Nat.le_of_succ_le_succ h)

/-- An admissible product fits in the quotient. Only this direction is needed. -/
private theorem divideBound {k d v : Nat} (hd : 0 < d) (h : k * d ≤ v) : k ≤ v / d := by
  have go : ∀ f u (hf : u < f) k, k * d ≤ u → k ≤ Nat.div.go d hd f u hf := by
    intro f; induction f with
    | zero => intro u hf; exact False.elim (Nat.not_lt_zero u hf)
    | succ _ ih =>
      intro u hf k hk; rw [Nat.div.go]; split
      · cases k with
        | zero => exact Nat.zero_le _
        | succ k => exact Nat.succ_le_succ (ih (u - d) _ k (subLe (Nat.succ_mul k d ▸ hk)))
      · next hnd =>
        cases k with
        | zero => exact Nat.zero_le _
        | succ k => exact False.elim (hnd (Nat.le_trans (Nat.le_add_left d (k * d)) (Nat.succ_mul k d ▸ hk)))
  change k ≤ Nat.div v d; unfold Nat.div; split
  · exact go (v + 1) v (Nat.lt_succ_self v) k h
  · contradiction

theorem allBelow_spec (f : Nat → Bool) (n : Nat) (h : allBelow f n = true) :
    ∀ k, k < n → f k = true := by
  induction n with
  | zero => exact fun k hk => absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    have hand : f n = true ∧ allBelow f n = true := splitBoth h
    intro k hk
    cases Nat.lt_or_ge k n with
    | inl hlt => exact ih hand.2 k hlt
    | inr hge => exact Nat.le_antisymm (Nat.le_of_lt_succ hk) hge ▸ hand.1

/-- The colouring `c` has no pair `x, y ≥ 3` with `x * y ≤ N` and `c (x + y) = c (x * y)`. -/
def Avoids (N : Nat) (c : Nat → Nat) : Prop :=
  ∀ x y, 3 ≤ x → 3 ≤ y → x * y ≤ N → c (x + y) ≠ c (x * y)

theorem not_forced_of_avoids (N r : Nat) (c : Nat → Nat) (hr : ∀ i, c i < r) (h : Avoids N c) :
    ¬ Forced N r := fun hf =>
  let ⟨x, y, hx, hy, _, hp, hc⟩ := hf (fun i => ⟨c i, hr i⟩)
  h x y hx hy hp (congrArg Fin.val hc)

/-- Boolean form of `Avoids`: for `3 ≤ x ≤ N / 3` and `3 ≤ y ≤ N / x`. -/
def avoidsCheck (N : Nat) (c : Nat → Nat) : Bool :=
  allBelow (fun x => decide (x < 3) ||
    allBelow (fun y => decide (y < 3 ∨ c (x + y) ≠ c (x * y))) (N / x + 1)) (N / 3 + 1)

theorem avoids_of_check (N : Nat) (c : Nat → Nat) (h : avoidsCheck N c = true) : Avoids N c := by
  intro x y hx hy hp hc
  have hxb : x < N / 3 + 1 := Nat.lt_succ_of_le
    (divideBound (by decide) (Nat.le_trans (Nat.mul_le_mul_left x hy) hp))
  have hyb : y < N / x + 1 := Nat.lt_succ_of_le
    (divideBound (Nat.lt_of_lt_of_le (by decide) hx) (Nat.mul_comm x y ▸ hp))
  cases splitEither (allBelow_spec _ _ h x hxb) with
  | inl h3 => exact absurd hx (Nat.not_le_of_gt (of_decide_eq_true h3))
  | inr hin =>
    cases of_decide_eq_true (allBelow_spec _ _ hin y hyb) with
    | inl h3 => exact absurd hy (Nat.not_le_of_gt h3)
    | inr hne => exact hne hc

/-- A 2-colouring of `{1, …, 53}`: colour `1` on
`7, 8, 9, 21, 24, 25, 27, 28, 30, 32, 33, 35, 36, 39, 40, 42, 44, 45, 48, 49, 50, 51, 52`
(the set bits of the constant), colour `0` elsewhere. -/
def colour53 (i : Nat) : Nat := Nat.shiftRight 0x1f359b5b200380 i % 2

theorem colour53_avoids : Avoids 53 colour53 := avoids_of_check 53 colour53 (by decide +kernel)

theorem not_forced_two_53 : ¬ Forced 53 2 :=
  not_forced_of_avoids 53 2 colour53 (fun _ => Nat.mod_lt _ (by decide)) colour53_avoids

/-- **`N₀(2) = 54`.**  Every 2-colouring of `{1, …, N}` has `x, y ≥ 3` with `x + y` and `x * y`
of the same colour if and only if `N ≥ 54`. -/
theorem forced_two_iff (N : Nat) : Forced N 2 ↔ 54 ≤ N :=
  ⟨fun h => Nat.le_of_not_lt fun hlt => not_forced_two_53 (h.mono (Nat.le_of_lt_succ hlt)),
    fun h => forced_two.mono h⟩


/-! ## Division-Free `UInt64` M5 Sum-Product Bitmask & 9-Cycle Forcing Kernels & M7 Bridges -/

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

def u64Ne (a b : UInt64) : Bool :=
  if a < b then true else if b < a then true else false

def avoidsPair53_64 (mask53 x y : UInt64) : UInt64 :=
  let cs := u64Bit mask53 (x + y)
  let cp := u64Bit mask53 (x * y)
  if u64Ne cs cp then 1 else 0

def forced54Cycle9_64 (mask64 : UInt64) : UInt64 :=
  if avoidsPair53_64 mask64 3 7 < 1 then 1
  else if avoidsPair53_64 mask64 4 6 < 1 then 1
  else if avoidsPair53_64 mask64 3 8 < 1 then 1
  else if avoidsPair53_64 mask64 5 6 < 1 then 1
  else if avoidsPair53_64 mask64 3 10 < 1 then 1
  else if avoidsPair53_64 mask64 4 9 < 1 then 1
  else if avoidsPair53_64 mask64 3 12 < 1 then 1
  else if avoidsPair53_64 mask64 6 9 < 1 then 1
  else if avoidsPair53_64 mask64 3 18 < 1 then 1
  else 0

private theorem shiftRight_eq_div_pow2 (m : Nat) : (i : Nat) → Nat.shiftRight m i = m / 2 ^ i
  | 0 => (components m 1 m 0 (Nat.succ_pos 0) (Nat.succ_pos 0) (Nat.one_mul m)).1.symm
  | i + 1 => by
    change (Nat.shiftRight m i) / 2 = m / 2 ^ (i + 1)
    rw [shiftRight_eq_div_pow2 m i, twice m (pow2_pos i) pos2, Nat.pow_succ]

private theorem add_le_mul_of_ge2 {x y : Nat} (hx : 2 ≤ x) (hy : 2 ≤ y) : x + y ≤ x * y := by
  cases Nat.le_total x y with
  | inl hxy =>
    have h1 : x + y ≤ y + y := Nat.add_le_add_right hxy y
    rw [← Nat.two_mul] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_right y hx)
  | inr hyx =>
    have h1 : x + y ≤ x + x := Nat.add_le_add_left hyx x
    rw [← Nat.mul_two] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_left x hy)

private theorem u64Ne_iff {a b : UInt64} : u64Ne a b = true ↔ a.toNat ≠ b.toNat := by
  unfold u64Ne
  cases Nat.lt_or_ge a.toNat b.toNat with
  | inl hlt =>
    have hab : a < b := hlt
    rw [iteTrue0 hab]
    exact ⟨fun _ h => Nat.lt_irrefl _ (h ▸ hlt), fun _ => rfl⟩
  | inr hge =>
    have hnab : ¬ (a < b) := Nat.not_lt_of_ge hge
    rw [iteFalse0 hnab]
    cases Nat.lt_or_ge b.toNat a.toNat with
    | inl hgt =>
      have hba : b < a := hgt
      rw [iteTrue0 hba]
      exact ⟨fun _ h => Nat.lt_irrefl _ (h ▸ hgt), fun _ => rfl⟩
    | inr hle =>
      have hnba : ¬ (b < a) := Nat.not_lt_of_ge hle
      rw [iteFalse0 hnba]
      have heq : a.toNat = b.toNat := Nat.le_antisymm hle hge
      exact ⟨fun h => Bool.noConfusion h, fun hne => False.elim (hne heq)⟩

private theorem avoidsPair63_64_iff (mask x y : UInt64)
    (hx : 3 ≤ x.toNat) (hy : 3 ≤ y.toNat) (hp : x.toNat * y.toNat < 64) :
    avoidsPair53_64 mask x y = 1 ↔
      (mask.toNat / 2 ^ (x.toNat + y.toNat)) % 2 ≠ (mask.toNat / 2 ^ (x.toNat * y.toNat)) % 2 := by
  have hx2 : 2 ≤ x.toNat := Nat.le_trans (by decide) hx
  have hy2 : 2 ≤ y.toNat := Nat.le_trans (by decide) hy
  have hsum_lt64 : x.toNat + y.toNat < 64 := Nat.lt_of_le_of_lt (add_le_mul_of_ge2 hx2 hy2) hp
  have hxy_add : (x + y).toNat = x.toNat + y.toNat :=
    u64_add_toNat (Nat.lt_trans hsum_lt64 (by decide))
  have hxy_mul : (x * y).toNat = x.toNat * y.toNat :=
    modSmall (by decide) (Nat.lt_trans hp (by decide))
  have hcs : (u64Bit mask (x + y)).toNat = (mask.toNat / 2 ^ (x.toNat + y.toNat)) % 2 := by
    rw [u64Bit_toNat mask (x + y) (hxy_add ▸ hsum_lt64), hxy_add]
  have hcp : (u64Bit mask (x * y)).toNat = (mask.toNat / 2 ^ (x.toNat * y.toNat)) % 2 := by
    rw [u64Bit_toNat mask (x * y) (hxy_mul ▸ hp), hxy_mul]
  unfold avoidsPair53_64
  dsimp only
  cases hne : u64Ne (u64Bit mask (x + y)) (u64Bit mask (x * y)) with
  | true =>
    have hdiff := u64Ne_iff.1 hne
    rw [hcs, hcp] at hdiff
    exact ⟨fun _ => hdiff, fun _ => rfl⟩
  | false =>
    refine ⟨fun h => False.elim ((by decide : (0 : UInt64) ≠ 1) h), fun hdiff => ?_⟩
    rw [← hcs, ← hcp] at hdiff
    have htrue := u64Ne_iff.2 hdiff
    rw [hne] at htrue
    exact Bool.noConfusion htrue

theorem m7_avoidsPair53_64_iff (x y : UInt64)
    (hx : 3 ≤ x.toNat) (hy : 3 ≤ y.toNat) (hp : x.toNat * y.toNat ≤ 53) :
    avoidsPair53_64 0x1f359b5b200380 x y = 1 ∧
    ∀ mask : UInt64,
      (avoidsPair53_64 mask x y = 1 ↔
        (mask.toNat / 2 ^ (x.toNat + y.toNat)) % 2 ≠ (mask.toNat / 2 ^ (x.toNat * y.toNat)) % 2) := by
  have hp64 : x.toNat * y.toNat < 64 := Nat.lt_of_le_of_lt hp (by decide)
  have hall : ∀ mask : UInt64,
      avoidsPair53_64 mask x y = 1 ↔
        (mask.toNat / 2 ^ (x.toNat + y.toNat)) % 2 ≠ (mask.toNat / 2 ^ (x.toNat * y.toNat)) % 2 :=
    fun mask => avoidsPair63_64_iff mask x y hx hy hp64
  refine ⟨?_, hall⟩
  have hc53 := colour53_avoids x.toNat y.toNat hx hy hp
  unfold colour53 at hc53
  rw [shiftRight_eq_div_pow2, shiftRight_eq_div_pow2] at hc53
  have hmask_val : (0x1f359b5b200380 : UInt64).toNat = 0x1f359b5b200380 := by decide
  exact (hall 0x1f359b5b200380).2 (by rw [hmask_val]; exact hc53)

private theorem avoidsPair_zero_or_one (mask x y : UInt64) :
    avoidsPair53_64 mask x y = 0 ∨ avoidsPair53_64 mask x y = 1 := by
  unfold avoidsPair53_64
  dsimp only
  cases u64Ne (u64Bit mask (x + y)) (u64Bit mask (x * y)) with
  | false => exact Or.inl rfl
  | true => exact Or.inr rfl

private theorem avoids_branch {c rest : UInt64} (hc : c = 0 ∨ c = 1)
    (hrest : c = 1 → rest = 1) : (if c < 1 then (1 : UInt64) else rest) = 1 := by
  rcases hc with rfl | rfl
  · exact iteTrue0 (by decide : (0 : UInt64) < 1)
  · rw [iteFalse0 (by decide : ¬ ((1 : UInt64) < 1))]; exact hrest rfl

private theorem bit2_eq_of_ne {u v w : Nat} (hu : u < 2) (hv : v < 2) (hw : w < 2)
    (h1 : v ≠ u) (h2 : v ≠ w) : u = w :=
  (by decide : ∀ a b c : Fin 2, b.val ≠ a.val → b.val ≠ c.val → a.val = c.val)
    ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ h1 h2

theorem m7_forced54Cycle9_64_eq_one (mask64 : UInt64) :
    forced54Cycle9_64 mask64 = 1 := by
  unfold forced54Cycle9_64
  apply avoids_branch (avoidsPair_zero_or_one mask64 3 7); intro h1
  apply avoids_branch (avoidsPair_zero_or_one mask64 4 6); intro h2
  apply avoids_branch (avoidsPair_zero_or_one mask64 3 8); intro h3
  apply avoids_branch (avoidsPair_zero_or_one mask64 5 6); intro h4
  apply avoids_branch (avoidsPair_zero_or_one mask64 3 10); intro h5
  apply avoids_branch (avoidsPair_zero_or_one mask64 4 9); intro h6
  apply avoids_branch (avoidsPair_zero_or_one mask64 3 12); intro h7
  apply avoids_branch (avoidsPair_zero_or_one mask64 6 9); intro h8
  apply avoids_branch (avoidsPair_zero_or_one mask64 3 18); intro h9
  have p1 := (avoidsPair63_64_iff mask64 3 7 (by decide) (by decide) (by decide)).1 h1
  have p2 := (avoidsPair63_64_iff mask64 4 6 (by decide) (by decide) (by decide)).1 h2
  have p3 := (avoidsPair63_64_iff mask64 3 8 (by decide) (by decide) (by decide)).1 h3
  have p4 := (avoidsPair63_64_iff mask64 5 6 (by decide) (by decide) (by decide)).1 h4
  have p5 := (avoidsPair63_64_iff mask64 3 10 (by decide) (by decide) (by decide)).1 h5
  have p6 := (avoidsPair63_64_iff mask64 4 9 (by decide) (by decide) (by decide)).1 h6
  have p7 := (avoidsPair63_64_iff mask64 3 12 (by decide) (by decide) (by decide)).1 h7
  have p8 := (avoidsPair63_64_iff mask64 6 9 (by decide) (by decide) (by decide)).1 h8
  have p9 := (avoidsPair63_64_iff mask64 3 18 (by decide) (by decide) (by decide)).1 h9
  have e1 := bit2_eq_of_ne (remLt _ 2 pos2) (remLt _ 2 pos2) (remLt _ 2 pos2) p1 p2
  have e2 := bit2_eq_of_ne (remLt _ 2 pos2) (remLt _ 2 pos2) (remLt _ 2 pos2) p3 p4
  have e3 := bit2_eq_of_ne (remLt _ 2 pos2) (remLt _ 2 pos2) (remLt _ 2 pos2) p5 p6
  have e4 := bit2_eq_of_ne (remLt _ 2 pos2) (remLt _ 2 pos2) (remLt _ 2 pos2) p7 p8
  exact False.elim (p9 (e1.trans (e2.trans (e3.trans e4))))

end Crystal.Green22
