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

end Crystal.Green22.ThreeColours
