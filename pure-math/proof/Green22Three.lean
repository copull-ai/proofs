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
# Ben Green's Open Problem 22 with three colours: the threshold is at least `774`

*Reference:* B. Green, "100 open problems", Problem 22, and `GreensOpenProblems/22.lean` of the
`formal-conjectures` repository (`green_22`, `green_22.variants.lower_nine`).

> If `{1, …, N}` is `r`-coloured then, for `N ≥ N₀(r)`, there are integers `x, y ≥ 3` such that
> `x + y` and `x * y` have the same colour.  Find reasonable bounds for `N₀(r)`.

This file proves a lower bound for three colours: an explicit 3-colouring of `{1, …, 773}` has no
pair `x, y ≥ 3` with `x + y` and `x * y` of the same colour (`colour773_avoids`).  Hence every `N`
that forces such a pair for all 3-colourings satisfies `N ≥ 774` (`forced_three_ge`), that is,
`N₀(3) ≥ 774`.

No upper bound for three colours is claimed.

The colouring is a single number whose base-4 digits are the colours.  The kernel checks every pair
`3 ≤ x ≤ y` with `x * y ≤ 773` (the condition is symmetric in `x` and `y`); the check is split
into three independent parts according to `x mod 3`.

Encoding: a colouring is a function `ℕ → Fin r`; only its values on `{1, …, N}` matter.
-/

namespace Crystal.Green22.ThreeColours

/-- Every colouring with `r` colours has `x, y ≥ 3` such that `x + y` and `x * y` both lie in
`{1, …, N}` and receive the same colour. -/
def Forced (N r : Nat) : Prop :=
  ∀ c : Nat → Fin r, ∃ x y, 3 ≤ x ∧ 3 ≤ y ∧ x + y ≤ N ∧ x * y ≤ N ∧ c (x + y) = c (x * y)

end Crystal.Green22.ThreeColours

namespace Crystal.Green22.ThreeColours

theorem Forced.mono {N M r : Nat} (h : Forced N r) (hNM : N ≤ M) : Forced M r := fun c =>
  let ⟨x, y, hx, hy, hs, hp, hc⟩ := h c
  ⟨x, y, hx, hy, Nat.le_trans hs hNM, Nat.le_trans hp hNM, hc⟩

/-- The colouring `c` has no pair `x, y ≥ 3` with `x * y ≤ N` and `c (x + y) = c (x * y)`. -/
def Avoids (N : Nat) (c : Nat → Nat) : Prop :=
  ∀ x y, 3 ≤ x → 3 ≤ y → x * y ≤ N → c (x + y) ≠ c (x * y)

theorem not_forced_of_avoids (N r : Nat) (c : Nat → Nat) (hr : ∀ i, c i < r) (h : Avoids N c) :
    ¬ Forced N r := fun hf =>
  let ⟨x, y, hx, hy, _, hp, hc⟩ := hf (fun i => ⟨c i, hr i⟩)
  h x y hx hy hp (congrArg Fin.val hc)

/-! ## The check -/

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

private theorem refill : ∀ {a b : Nat}, b ≤ a → a - b + b = a
  | _, 0, _ => rfl
  | 0, _ + 1, h => False.elim (Nat.not_lt_zero _ h)
  | a + 1, b + 1, h => Nat.succ_sub_succ a b ▸ Nat.add_succ _ _ ▸ congrArg Nat.succ (refill (Nat.le_of_succ_le_succ h))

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

/-- Part `j` of the check: for every `x < B` with `3 ≤ x` and `x % 3 = j`, and every `y = x + t`
with `x * y ≤ N`, the colours of `x + y` and `x * y` differ. -/
def partCheck (N : Nat) (c : Nat → Nat) (B j : Nat) : Bool :=
  allBelow (fun x => Nat.blt x 3 || !Nat.beq (Nat.mod x 3) j ||
    allBelow (fun t => !Nat.beq (c (Nat.add (Nat.add x x) t)) (c (Nat.mul x (Nat.add x t))))
      (Nat.succ (Nat.sub (Nat.div N x) x))) B

private theorem peq : (n : Nat) → Nat.beq n n = true
  | 0 => rfl
  | n + 1 => peq n

private theorem rebuild {x y : Nat} (h : x ≤ y) : x + (y - x) = y :=
  (Nat.add_comm _ _).trans (refill h)

theorem ordered_of_parts (N B : Nat) (c : Nat → Nat) (hB : N < B * B)
    (h0 : partCheck N c B 0 = true) (h1 : partCheck N c B 1 = true)
    (h2 : partCheck N c B 2 = true) (x y : Nat) (hx : 3 ≤ x) (hxy : x ≤ y) (hp : x * y ≤ N) :
    c (x + y) ≠ c (x * y) := by
  intro hc
  have hx0 : 0 < x := Nat.lt_of_lt_of_le (by decide) hx
  have hxB : x < B := Nat.lt_of_not_le fun hBx =>
    Nat.lt_irrefl N (Nat.lt_of_lt_of_le hB
      (Nat.le_trans (Nat.mul_le_mul hBx hBx) (Nat.le_trans (Nat.mul_le_mul_left x hxy) hp)))
  have hy : y ≤ N / x := divideBound hx0 (Nat.mul_comm x y ▸ hp)
  have ht : y - x < Nat.succ (N / x - x) := Nat.lt_succ_of_le (Nat.sub_le_sub_right hy x)
  have hsum : x + x + (y - x) = x + y := by rw [Nat.add_assoc, rebuild hxy]
  have inner : ∀ j, partCheck N c B j = true → x % 3 = j → False := by
    intro j hj hmod
    cases splitEither (allBelow_spec _ _ hj x hxB) with
    | inl hl =>
      cases splitEither hl with
      | inl h3 => exact absurd hx (Nat.not_le_of_gt (Nat.le_of_ble_eq_true h3))
      | inr hne =>
        have hne' : (!Nat.beq (x % 3) j) = true := hne
        rw [hmod, peq] at hne'
        exact Bool.noConfusion hne'
    | inr hin =>
      have hcell : (!Nat.beq (c (x + x + (y - x))) (c (x * (x + (y - x))))) = true :=
        allBelow_spec _ _ hin (y - x) ht
      rw [hsum, rebuild hxy, hc, peq] at hcell
      exact Bool.noConfusion hcell
  have hlt : x % 3 < 3 := Nat.mod_lt x (by decide)
  have tri : ∀ i : Fin 3, i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by decide
  exact (tri ⟨x % 3, hlt⟩).elim (inner 0 h0)
    (fun p => p.elim (inner 1 h1) (inner 2 h2))

theorem avoids_of_parts (N B : Nat) (c : Nat → Nat) (hB : N < B * B)
    (h0 : partCheck N c B 0 = true) (h1 : partCheck N c B 1 = true)
    (h2 : partCheck N c B 2 = true) : Avoids N c := by
  intro x y hx hy hp
  cases Nat.le_total x y with
  | inl hxy => exact ordered_of_parts N B c hB h0 h1 h2 x y hx hxy hp
  | inr hyx =>
    rw [Nat.add_comm x y, Nat.mul_comm x y]
    exact ordered_of_parts N B c hB h0 h1 h2 y x hy hyx (Nat.mul_comm x y ▸ hp)

/-! ## The colouring of `{1, …, 773}` -/

/-- A 3-colouring of `{1, …, 773}`: the colour of `i` is the `i`-th base-4 digit of the constant
(539 integers of colour `0`, among them every `i ≥ 262`; 177 of colour `1`; 57 of colour `2`). -/
def colour773 (i : Nat) : Nat :=
  Nat.mod (Nat.mod (Nat.shiftRight
    0x15555555555555555555555555555555555555555555555555555555555555555555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaa80000000005550000
    (Nat.mul 2 i)) 4) 3

theorem part0 : partCheck 773 colour773 28 0 = true := by decide +kernel
theorem part1 : partCheck 773 colour773 28 1 = true := by decide +kernel
theorem part2 : partCheck 773 colour773 28 2 = true := by decide +kernel

/-- The colouring has no pair `x, y ≥ 3` with `x * y ≤ 773` and `x + y`, `x * y` of the same colour. -/
theorem colour773_avoids : Avoids 773 colour773 :=
  avoids_of_parts 773 28 colour773 (by decide) part0 part1 part2

theorem not_forced_three_773 : ¬ Forced 773 3 :=
  not_forced_of_avoids 773 3 colour773 (fun _ => Nat.mod_lt _ (by decide)) colour773_avoids

/-- **`N₀(3) ≥ 774`.**  If every 3-colouring of `{1, …, N}` has `x, y ≥ 3` with `x + y` and `x * y`
of the same colour, then `N ≥ 774`. -/
theorem forced_three_ge (N : Nat) (h : Forced N 3) : 774 ≤ N :=
  Nat.le_of_not_lt fun hlt => not_forced_three_773 (h.mono (Nat.le_of_lt_succ hlt))


/-! ## Division-Free `UInt64` M5 9-Limb Base-4 3-Colour Decoder & M7 Soundness Bridges -/

private abbrev pos2 : 0 < 2 := Nat.succ_pos 1
private theorem pow2_pos (k : Nat) : 0 < 2 ^ k := Nat.pow_pos pos2

private theorem natMulA (a b : Nat) : (c : Nat) → a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => (congrArg (· + a * b) (natMulA a b c)).trans (Nat.mul_add a (b * c) b).symm

private theorem shrink (a : Nat) : {b c : Nat} → a + b = a + c → b = c := by
  induction a with
  | zero => intro b c h; rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ a ih => intro b c h; rw [Nat.succ_add, Nat.succ_add] at h; exact ih (Nat.succ.inj h)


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
      · rename_i hx; rw [Nat.mul_succ, Nat.add_right_comm, ih, refill hx]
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
      rw [← Nat.add_assoc, Nat.add_comm b.toNat (W - b.toNat), refill hb]
    have hr : b.toNat + (W * 1 + (a.toNat - b.toNat)) = W + a.toNat := by
      rw [Nat.mul_one, Nat.add_left_comm, Nat.add_comm b.toNat (a.toNat - b.toNat), refill h]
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
  rw [refill hge] at h1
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
      have he : b + (r.toNat - b) = r.toNat := (Nat.add_comm _ _).trans (refill hge)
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
      rw [Nat.add_right_comm k 1 (63 - k), Nat.add_comm k (63 - k), refill hle]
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
    rw [← powers (63 - i) i, refill hle63]
  have h2ps : s * (p * 2) = W := by
    change 2 ^ (63 - i) * 2 ^ (i + 1) = 2 ^ 64
    rw [← powers (63 - i) (i + 1), ← Nat.add_assoc, refill hle63]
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

def decodeBase4Mod3_64 (limbVal shiftBits : UInt64) : UInt64 :=
  let d := u64Bit limbVal shiftBits + 2 * u64Bit limbVal (shiftBits + 1)
  if d < 3 then d else 0

def colour773_64 (i : UInt64) : UInt64 :=
  if i < 32 then decodeBase4Mod3_64 0x0000000005550000 (2 * i)
  else if i < 64 then decodeBase4Mod3_64 0xaaaaaaaaaaaaaaa8 (2 * (i - 32))
  else if i < 96 then decodeBase4Mod3_64 0x555aaaaaaaaaaaaa (2 * (i - 64))
  else if i < 128 then decodeBase4Mod3_64 0x5555555555555555 (2 * (i - 96))
  else if i < 160 then decodeBase4Mod3_64 0x5555555555555555 (2 * (i - 128))
  else if i < 192 then decodeBase4Mod3_64 0x5555555555555555 (2 * (i - 160))
  else if i < 224 then decodeBase4Mod3_64 0x5555555555555555 (2 * (i - 192))
  else if i < 256 then decodeBase4Mod3_64 0x5555555555555555 (2 * (i - 224))
  else if i < 288 then decodeBase4Mod3_64 0x0000000000000155 (2 * (i - 256))
  else 0

def avoidsPair773_64 (x y : UInt64) : UInt64 :=
  let cs := colour773_64 (x + y)
  let cp := colour773_64 (x * y)
  if cs < cp then 1 else if cp < cs then 1 else 0

private theorem mod4_from_two_bits (q : Nat) :
    (q % 2) + 2 * ((q / 2) % 2) = q % 4 := by
  let b0 := q % 2
  let q1 := q / 2
  let b1 := q1 % 2
  let q2 := q1 / 2
  have hd0 : 2 * q1 + b0 = q := division q 2 pos2
  have hd1 : 2 * q2 + b1 = q1 := division q1 2 pos2
  have hb0 : b0 ≤ 1 := Nat.le_of_lt_succ (remLt q 2 pos2)
  have hb1 : b1 ≤ 1 := Nat.le_of_lt_succ (remLt q1 2 pos2)
  have hrem_lt4 : b0 + 2 * b1 < 4 := by
    have h2b1 : 2 * b1 ≤ 2 := by
      have h := Nat.mul_le_mul_left 2 hb1
      rw [Nat.mul_one] at h; exact h
    exact Nat.lt_succ_of_le (Nat.add_le_add hb0 h2b1)
  have hwhole : 4 * q2 + (b0 + 2 * b1) = q := by
    calc 4 * q2 + (b0 + 2 * b1)
      _ = (2 * 2) * q2 + (2 * b1 + b0) := by rw [Nat.add_comm b0 (2 * b1)]
      _ = 2 * (2 * q2 + b1) + b0 := by rw [natMulA 2 2 q2, ← Nat.add_assoc, ← Nat.mul_add]
      _ = 2 * q1 + b0 := by rw [hd1]
      _ = q := hd0
  exact (components q 4 q2 (b0 + 2 * b1) (by decide) hrem_lt4 hwhole).2.symm

theorem m7_decodeBase4Mod3_64_eq (limbVal shiftBits : UInt64)
    (hsh : shiftBits.toNat + 1 < 64) :
    (decodeBase4Mod3_64 limbVal shiftBits).toNat = ((limbVal.toNat / 2 ^ shiftBits.toNat) % 4) % 3 := by
  have hsh0 : shiftBits.toNat < 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ 1) hsh
  have hsh1_eq : (shiftBits + 1).toNat = shiftBits.toNat + 1 :=
    u64_add_toNat (Nat.lt_trans hsh (by decide))
  let q := limbVal.toNat / 2 ^ shiftBits.toNat
  have hb0 : (u64Bit limbVal shiftBits).toNat = q % 2 := u64Bit_toNat limbVal shiftBits hsh0
  have hb1 : (u64Bit limbVal (shiftBits + 1)).toNat = (q / 2) % 2 := by
    rw [u64Bit_toNat limbVal (shiftBits + 1) (hsh1_eq ▸ hsh), hsh1_eq,
        Nat.pow_succ, ← twice limbVal.toNat (pow2_pos shiftBits.toNat) pos2]
  have hb0_le : (u64Bit limbVal shiftBits).toNat ≤ 1 := by
    rw [hb0]; exact Nat.le_of_lt_succ (remLt q 2 pos2)
  have h2b1_eq : (2 * u64Bit limbVal (shiftBits + 1)).toNat = 2 * ((q / 2) % 2) := by
    change ((2 : UInt64).toNat * (u64Bit limbVal (shiftBits + 1)).toNat) % 18446744073709551616 = _
    rw [show (2 : UInt64).toNat = 2 by decide, hb1]
    have hle2 : 2 * ((q / 2) % 2) ≤ 2 * 1 := Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ (remLt _ 2 pos2))
    exact modSmall (by decide) (Nat.lt_of_le_of_lt hle2 (by decide))
  let d := u64Bit limbVal shiftBits + 2 * u64Bit limbVal (shiftBits + 1)
  have hd_eq : d.toNat = q % 4 := by
    have hsum_le : (u64Bit limbVal shiftBits).toNat + (2 * u64Bit limbVal (shiftBits + 1)).toNat ≤ 3 := by
      rw [h2b1_eq]
      have hle2 : 2 * ((q / 2) % 2) ≤ 2 := by
        have h := Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ (remLt (q / 2) 2 pos2))
        rw [Nat.mul_one] at h; exact h
      exact Nat.add_le_add hb0_le hle2
    rw [u64_add_toNat (Nat.lt_of_le_of_lt hsum_le (by decide)), hb0, h2b1_eq]
    exact mod4_from_two_bits q
  unfold decodeBase4Mod3_64
  dsimp only
  cases Nat.lt_or_ge (q % 4) 3 with
  | inl hlt3 =>
    have hd_lt3 : d < 3 := by show d.toNat < (3 : UInt64).toNat; rw [hd_eq]; exact hlt3
    rw [iteTrue0 hd_lt3, hd_eq]
    exact (modSmall (by decide) hlt3).symm
  | inr hge3 =>
    have hnd_lt3 : ¬ (d < 3) := by show ¬ (d.toNat < (3 : UInt64).toNat); rw [hd_eq]; exact Nat.not_lt_of_ge hge3
    have hq3 : q % 4 = 3 := Nat.le_antisymm (Nat.le_of_lt_succ (remLt q 4 (by decide))) hge3
    rw [iteFalse0 hnd_lt3, hq3]
    decide

private theorem shiftRight_eq_div_pow2 (m : Nat) : (i : Nat) → Nat.shiftRight m i = m / 2 ^ i
  | 0 => (components m 1 m 0 (Nat.succ_pos 0) (Nat.succ_pos 0) (Nat.one_mul m)).1.symm
  | i + 1 => by
    change (Nat.shiftRight m i) / 2 = m / 2 ^ (i + 1)
    rw [shiftRight_eq_div_pow2 m i, twice m (pow2_pos i) pos2, Nat.pow_succ]

private theorem addMulDiv (m q u : Nat) (hm : 0 < m) : (m * q + u) / m = q + u / m :=
  (components (m * q + u) m (q + u / m) (u % m) hm (remLt u m hm)
    (by rw [Nat.mul_add, Nat.add_assoc, division u m hm])).1

private abbrev c773Big : Nat :=
  0x15555555555555555555555555555555555555555555555555555555555555555555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaa80000000005550000

private theorem sub_lt_of_add_lt {x b c : Nat} (hge : b ≤ x) (hlt : x < b + c) : x - b < c := by
  apply Nat.lt_of_not_ge
  intro hge2
  have h1 : b + c ≤ b + (x - b) := Nat.add_le_add_left hge2 b
  rw [Nat.add_comm b (x - b), refill hge] at h1
  exact Nat.not_le_of_gt hlt h1

private theorem limb_slice_eq {B : Nat} {i B64 limb : UInt64}
    (hB : B64.toNat = B)
    (hge : B ≤ i.toNat) (hlt : i.toNat < B + 32)
    (hlimb : (Nat.shiftRight c773Big (2 * B)) % 18446744073709551616 = limb.toNat) :
    (decodeBase4Mod3_64 limb (2 * (i - B64))).toNat = colour773 i.toNat := by
  rw [shiftRight_eq_div_pow2] at hlimb
  let j := i.toNat - B
  let W := 18446744073709551616
  have hWpos : 0 < W := by decide
  have hj_lt32 : j < 32 := sub_lt_of_add_lt hge hlt
  have hj_le31 : j ≤ 31 := Nat.le_of_lt_succ hj_lt32
  have h2j_le62 : 2 * j ≤ 62 := Nat.mul_le_mul_left 2 hj_le31
  have hsub : (i - B64).toNat = j := by
    rw [u64_sub_toNat (by rw [hB]; exact hge), hB]
  have hsh : (2 * (i - B64)).toNat = 2 * j := by
    change ((2 : UInt64).toNat * (i - B64).toNat) % W = 2 * j
    rw [show (2 : UInt64).toNat = 2 by decide, hsub]
    exact modSmall hWpos (Nat.lt_of_le_of_lt h2j_le62 (by decide))
  have hsh_lt : (2 * (i - B64)).toNat + 1 < 64 := by
    rw [hsh]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right h2j_le62 1) (by decide)
  rw [m7_decodeBase4Mod3_64_eq limb (2 * (i - B64)) hsh_lt, hsh]
  unfold colour773
  change ((limb.toNat / 2 ^ (2 * j)) % 4) % 3 = ((Nat.shiftRight c773Big (2 * i.toNat)) % 4) % 3
  rw [shiftRight_eq_div_pow2]
  have hi_eq : i.toNat = B + j := ((Nat.add_comm B j).trans (refill hge)).symm
  have h2i_eq : 2 * i.toNat = 2 * B + 2 * j := by rw [hi_eq, Nat.mul_add]
  rw [h2i_eq, powers (2 * B) (2 * j), ← twice c773Big (pow2_pos (2 * B)) (pow2_pos (2 * j))]
  let X := c773Big / 2 ^ (2 * B)
  have hX_div : W * (X / W) + limb.toNat = X := by rw [← hlimb]; exact division X W hWpos
  have h64_split : 64 = ((62 - 2 * j) + 2) + 2 * j := by
    have h1 : (62 - 2 * j) + 2 * j = 62 := refill h2j_le62
    rw [Nat.add_right_comm (62 - 2 * j) 2 (2 * j), h1]
  have hW_split : W = (2 ^ (62 - 2 * j) * 4) * 2 ^ (2 * j) := by
    change 2 ^ 64 = (2 ^ (62 - 2 * j) * 2 ^ 2) * 2 ^ (2 * j)
    rw [← powers (62 - 2 * j) 2, ← powers ((62 - 2 * j) + 2) (2 * j), ← h64_split]
  have hm : ∀ Q : Nat, W * Q = 2 ^ (2 * j) * (4 * (2 ^ (62 - 2 * j) * Q)) := fun Q => by
    rw [hW_split,
        Nat.mul_comm (2 ^ (62 - 2 * j) * 4) (2 ^ (2 * j)),
        natMulA (2 ^ (2 * j)) (2 ^ (62 - 2 * j) * 4) Q,
        Nat.mul_comm (2 ^ (62 - 2 * j)) 4,
        natMulA 4 (2 ^ (62 - 2 * j)) Q]
  have hX_eq : X = 2 ^ (2 * j) * (4 * (2 ^ (62 - 2 * j) * (X / W))) + limb.toNat :=
    hX_div.symm.trans (congrArg (· + limb.toNat) (hm (X / W)))
  have hmod4 : (X / 2 ^ (2 * j)) % 4 = (limb.toNat / 2 ^ (2 * j)) % 4 := by
    conv => lhs; rw [hX_eq]
    rw [addMulDiv (2 ^ (2 * j)) _ limb.toNat (pow2_pos (2 * j)),
        addMulMod 4 _ _ (by decide)]
  rw [hmod4]

private theorem shiftRight_add (m a : Nat) : (b : Nat) →
    Nat.shiftRight m (a + b) = Nat.shiftRight (Nat.shiftRight m a) b
  | 0 => rfl
  | b + 1 => congrArg (· / 2) (shiftRight_add m a b)

private theorem shiftRight_zero : (b : Nat) → Nat.shiftRight 0 b = 0
  | 0 => rfl
  | b + 1 => by change (Nat.shiftRight 0 b) / 2 = 0; rw [shiftRight_zero b]

private theorem u64_ext {a b : UInt64} (h : a.toNat = b.toNat) : a = b := by
  cases a with | ofBitVec av => cases b with | ofBitVec bv =>
  cases av with | ofFin af => cases bv with | ofFin bf =>
  cases af with | mk an ah => cases bf with | mk bn bh =>
  dsimp [UInt64.toNat, BitVec.toNat] at h; subst h; rfl

theorem m7_colour773_64_eq (i : UInt64) :
    (colour773_64 i).toNat = colour773 i.toNat := by
  unfold colour773_64
  cases Nat.lt_or_ge i.toNat 32 with
  | inl h32 =>
    have hc : i < 32 := h32
    rw [iteTrue0 hc]
    have hi0 : i - 0 = i := u64_ext (u64_sub_toNat (Nat.zero_le i.toNat))
    have h0sub : decodeBase4Mod3_64 0x0000000005550000 (2 * i) =
        decodeBase4Mod3_64 0x0000000005550000 (2 * (i - 0)) := by rw [hi0]
    rw [h0sub]
    exact limb_slice_eq (B := 0) (B64 := 0) (limb := 0x0000000005550000)
      (by decide) (Nat.zero_le _) (by rw [Nat.zero_add]; exact h32) (by decide +kernel)
  | inr hge32 =>
    have hn32 : ¬ (i < 32) := Nat.not_lt_of_ge hge32
    rw [iteFalse0 hn32]
    cases Nat.lt_or_ge i.toNat 64 with
    | inl h64 =>
      have hc : i < 64 := h64; rw [iteTrue0 hc]
      exact limb_slice_eq (B := 32) (B64 := 32) (limb := 0xaaaaaaaaaaaaaaa8)
        (by decide) hge32 h64 (by decide +kernel)
    | inr hge64 =>
      have hn64 : ¬ (i < 64) := Nat.not_lt_of_ge hge64; rw [iteFalse0 hn64]
      cases Nat.lt_or_ge i.toNat 96 with
      | inl h96 =>
        have hc : i < 96 := h96; rw [iteTrue0 hc]
        exact limb_slice_eq (B := 64) (B64 := 64) (limb := 0x555aaaaaaaaaaaaa)
          (by decide) hge64 h96 (by decide +kernel)
      | inr hge96 =>
        have hn96 : ¬ (i < 96) := Nat.not_lt_of_ge hge96; rw [iteFalse0 hn96]
        cases Nat.lt_or_ge i.toNat 128 with
        | inl h128 =>
          have hc : i < 128 := h128; rw [iteTrue0 hc]
          exact limb_slice_eq (B := 96) (B64 := 96) (limb := 0x5555555555555555)
            (by decide) hge96 h128 (by decide +kernel)
        | inr hge128 =>
          have hn128 : ¬ (i < 128) := Nat.not_lt_of_ge hge128; rw [iteFalse0 hn128]
          cases Nat.lt_or_ge i.toNat 160 with
          | inl h160 =>
            have hc : i < 160 := h160; rw [iteTrue0 hc]
            exact limb_slice_eq (B := 128) (B64 := 128) (limb := 0x5555555555555555)
              (by decide) hge128 h160 (by decide +kernel)
          | inr hge160 =>
            have hn160 : ¬ (i < 160) := Nat.not_lt_of_ge hge160; rw [iteFalse0 hn160]
            cases Nat.lt_or_ge i.toNat 192 with
            | inl h192 =>
              have hc : i < 192 := h192; rw [iteTrue0 hc]
              exact limb_slice_eq (B := 160) (B64 := 160) (limb := 0x5555555555555555)
                (by decide) hge160 h192 (by decide +kernel)
            | inr hge192 =>
              have hn192 : ¬ (i < 192) := Nat.not_lt_of_ge hge192; rw [iteFalse0 hn192]
              cases Nat.lt_or_ge i.toNat 224 with
              | inl h224 =>
                have hc : i < 224 := h224; rw [iteTrue0 hc]
                exact limb_slice_eq (B := 192) (B64 := 192) (limb := 0x5555555555555555)
                  (by decide) hge192 h224 (by decide +kernel)
              | inr hge224 =>
                have hn224 : ¬ (i < 224) := Nat.not_lt_of_ge hge224; rw [iteFalse0 hn224]
                cases Nat.lt_or_ge i.toNat 256 with
                | inl h256 =>
                  have hc : i < 256 := h256; rw [iteTrue0 hc]
                  exact limb_slice_eq (B := 224) (B64 := 224) (limb := 0x5555555555555555)
                    (by decide) hge224 h256 (by decide +kernel)
                | inr hge256 =>
                  have hn256 : ¬ (i < 256) := Nat.not_lt_of_ge hge256; rw [iteFalse0 hn256]
                  cases Nat.lt_or_ge i.toNat 288 with
                  | inl h288 =>
                    have hc : i < 288 := h288; rw [iteTrue0 hc]
                    exact limb_slice_eq (B := 256) (B64 := 256) (limb := 0x0000000000000155)
                      (by decide) hge256 h288 (by decide +kernel)
                  | inr hge288 =>
                    have hn288 : ¬ (i < 288) := Nat.not_lt_of_ge hge288; rw [iteFalse0 hn288]
                    unfold colour773
                    change (0 : UInt64).toNat = ((Nat.shiftRight c773Big (2 * i.toNat)) % 4) % 3
                    have h576 : 576 ≤ 2 * i.toNat := Nat.mul_le_mul_left 2 hge288
                    let rem := 2 * i.toNat - 576
                    have hsplit : 2 * i.toNat = 576 + rem :=
                      ((Nat.add_comm 576 rem).trans (refill h576)).symm
                    have htop0 : Nat.shiftRight c773Big 576 = 0 := by decide +kernel
                    rw [hsplit, shiftRight_add c773Big 576 rem, htop0, shiftRight_zero rem]
                    rfl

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

theorem m7_avoidsPair773_64_eq_one (x y : UInt64)
    (hx : 3 ≤ x.toNat) (hy : 3 ≤ y.toNat) (hp : x.toNat * y.toNat ≤ 773) :
    avoidsPair773_64 x y = 1 := by
  have hx2 : 2 ≤ x.toNat := Nat.le_trans (by decide) hx
  have hy2 : 2 ≤ y.toNat := Nat.le_trans (by decide) hy
  have hsum_le : x.toNat + y.toNat ≤ 773 := Nat.le_trans (add_le_mul_of_ge2 hx2 hy2) hp
  have hxy_add : (x + y).toNat = x.toNat + y.toNat :=
    u64_add_toNat (Nat.lt_of_le_of_lt hsum_le (by decide))
  have hxy_mul : (x * y).toNat = x.toNat * y.toNat :=
    modSmall (by decide) (Nat.lt_of_le_of_lt hp (by decide))
  have hne : colour773 (x.toNat + y.toNat) ≠ colour773 (x.toNat * y.toNat) :=
    colour773_avoids x.toNat y.toNat hx hy hp
  have hcs : (colour773_64 (x + y)).toNat = colour773 (x.toNat + y.toNat) := by
    rw [m7_colour773_64_eq (x + y), hxy_add]
  have hcp : (colour773_64 (x * y)).toNat = colour773 (x.toNat * y.toNat) := by
    rw [m7_colour773_64_eq (x * y), hxy_mul]
  unfold avoidsPair773_64
  dsimp only
  cases Nat.lt_or_ge (colour773_64 (x + y)).toNat (colour773_64 (x * y)).toNat with
  | inl hlt =>
    have hlt64 : colour773_64 (x + y) < colour773_64 (x * y) := hlt
    rw [iteTrue0 hlt64]
  | inr hge =>
    have hnlt64 : ¬ (colour773_64 (x + y) < colour773_64 (x * y)) := Nat.not_lt_of_ge hge
    rw [iteFalse0 hnlt64]
    cases Nat.lt_or_ge (colour773_64 (x * y)).toNat (colour773_64 (x + y)).toNat with
    | inl hgt =>
      have hgt64 : colour773_64 (x * y) < colour773_64 (x + y) := hgt
      rw [iteTrue0 hgt64]
    | inr hle =>
      have heq : (colour773_64 (x + y)).toNat = (colour773_64 (x * y)).toNat :=
        Nat.le_antisymm hle hge
      rw [hcs, hcp] at heq
      exact False.elim (hne heq)

end Crystal.Green22.ThreeColours
