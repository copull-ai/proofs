set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option autoImplicit false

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

set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option autoImplicit false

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

end Crystal.Green22
