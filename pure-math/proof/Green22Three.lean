set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option autoImplicit false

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

set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option autoImplicit false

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

private theorem refill {a b : Nat} (h : b ≤ a) : a - b + b = a := by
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
      · rename_i hx; rw [Nat.mul_succ, Nat.add_right_comm, ih, refill hx]
      · exact Nat.zero_add u
  rw [← modCoreEq x y hy]; change y * Nat.div x y + Nat.modCore x y = x
  unfold Nat.div Nat.modCore; split
  · apply go
  · contradiction

/-- An admissible product fits in the quotient. Only this direction is needed. -/
private theorem divideBound {k d v : Nat} (hd : 0 < d) (h : k * d ≤ v) : k ≤ v / d := by
  have sm : d * (v / d) + v % d < d * (v / d) + d :=
    Nat.add_lt_add_left (Nat.mod_lt _ hd) _
  rw [division v d hd, ← Nat.mul_succ] at sm
  apply Nat.le_of_not_gt
  intro ht
  exact Nat.lt_irrefl v (Nat.lt_of_lt_of_le sm
    (Nat.le_trans (Nat.mul_le_mul_left d ht) ((Nat.mul_comm k d) ▸ h)))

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
