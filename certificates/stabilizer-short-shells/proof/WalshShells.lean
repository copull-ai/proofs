set_option genInjectivity false
-- SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
-- SPDX-FileCopyrightText: 2027 Natsuki Yamaguchi
-- Copull  https://copull.ai  https://github.com/copull-ai/proofs

/- Integer obstructions for the short-vector argument.
   The signed column test uses only Walsh energy. Its output concerns
   the resulting inequalities and need not be geometrically attainable. -/

namespace Shell

def power (x : Nat) : Prop := ∃ i : Nat, x = 2^i

def capacity (rows cols : Nat) : Prop :=
  cols ≤ 16 ∧ rows * cols ≤ 16

end Shell
namespace Shell

theorem reassoc (a b c : Nat) : (a*b)*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

theorem powerPositive {x : Nat} (h : power x) : 0 < x := by
  cases h with
  | intro n hx => rw [hx]; exact Nat.pow_pos (by decide)

theorem productPower {x y : Nat} (a : power x) (b : power y) : power (x*y) := by
  cases b with
  | intro j hj =>
    rw [hj]
    clear hj
    induction j with
    | zero => rw [Nat.pow_zero, Nat.mul_one]; exact a
    | succ k ih =>
      cases ih with
      | intro i hi =>
        exact ⟨i+1, by rw [Nat.pow_succ 2 k, ← reassoc, hi, Nat.pow_succ]⟩

/-- Adjacent powers leave no intermediate power. -/
theorem gap {x y : Nat} (a : power x) (b : power y) (lo : x ≤ y)
    (hi : y < x+x) : y = x := by
  cases a with
  | intro i hx =>
    cases b with
    | intro j hy =>
      cases Nat.lt_or_ge i j with
      | inr h =>
        apply Nat.le_antisymm _ lo
        rw [hx, hy]
        exact Nat.pow_le_pow_right (by decide) h
      | inl h =>
        have u : 2^(i+1) ≤ 2^j := Nat.pow_le_pow_right (by decide) h
        rw [Nat.pow_succ, Nat.mul_succ, Nat.mul_one, ← hx, ← hy] at u
        exact False.elim (Nat.not_le_of_lt hi u)

theorem successorGap {x r : Nat} (a : power x) (b : power r) (large : 1 < r) :
    ¬ power (x*(r+1)) := by
  intro bad
  have pos := powerPositive a
  have lt : x*r < x*(r+1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) pos
  have small : r+1 < r+r := Nat.add_lt_add_left large r
  have u := Nat.mul_lt_mul_of_pos_left small pos
  rw [Nat.mul_add x r r] at u
  have e := gap (productPower a b) bad (Nat.le_of_lt lt) u
  exact Nat.not_lt_of_ge (Nat.le_of_eq e) lt

theorem cancelSum (a : Nat) {x y : Nat} (e : a+x = a+y) : x = y := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at e; exact e
  | succ a ih =>
    rw [Nat.succ_add, Nat.succ_add] at e
    exact ih (Nat.succ.inj e)

/-- D is the number of coordinates, L the denominator of the uniform
    weight, and 1/R the nontrivial Fourier magnitude. The last premise
    is the cleared Parseval identity with the common term expanded. -/
theorem shortObstruction {D L R : Nat} (dp : power D) (lp : power L)
    (rp : power R) (large : 1 < R) (small : 2*(R*R) ≤ L)
    (energy : D*(2*(R*R)+R) = D*L + L*(4*(R*(R+1)))) : False := by
  have pr := powerPositive rp
  have extra := Nat.mul_pos (powerPositive lp)
    (Nat.mul_pos (show 0 < 4 by decide) (Nat.mul_pos pr (Nat.zero_lt_succ R)))
  have ub : L < 2*(R*R)+R := by
    apply Nat.lt_of_not_ge
    intro h
    have wrong := Nat.mul_le_mul_left D h
    rw [energy] at wrong
    exact Nat.not_le_of_lt (Nat.lt_add_of_pos_right extra) wrong
  have rsmall : R ≤ 2*(R*R) := by
    have t : 1 ≤ 2*R := Nat.mul_pos (by decide) pr
    have u := Nat.mul_le_mul_right R t
    rw [Nat.one_mul, reassoc] at u
    exact u
  have top := Nat.lt_of_lt_of_le ub (Nat.add_le_add_left rsmall _)
  have base := productPower (show power 2 from ⟨1,rfl⟩) (productPower rp rp)
  have equal := gap base lp small top
  rw [equal, Nat.mul_add] at energy
  have e := cancelSum _ energy
  have prod := productPower dp rp
  have fact := productPower base (productPower (show power 4 from ⟨2,rfl⟩) rp)
  apply successorGap fact rp large
  rw [reassoc (2*(R*R)) (4*R), reassoc 4 R, ← e]
  exact prod

/-- The gate law of a sum-difference transform. A gate combines
    two entries; an arbitrary nonnegative valuation may be used. -/
class Energy (V : Type) [Add V] [Sub V] where
  sq : V → Nat
  law : ∀ a b : V, sq (a+b) + sq (a-b) = 2 * (sq a + sq b)

variable {V : Type} [Add V] [Sub V] [Energy V]
open Energy

def paired (v : List (V × V)) : Nat :=
  match v with
  | [] => 0
  | x :: t => (sq x.1 + sq x.2) + paired t

def mixed (v : List (V × V)) : Nat :=
  match v with
  | [] => 0
  | x :: t => (sq (x.1 + x.2) + sq (x.1 - x.2)) + mixed t

theorem layer (v : List (V × V)) : mixed v = 2 * paired v := by
  induction v with
  | nil => rfl
  | cons x t ih =>
    rw [mixed, paired, law, ih, Nat.mul_add 2 (sq x.1 + sq x.2)]

/-- Only the energy matching between adjacent layers is needed.
    Permutations of a layer are allowed. -/
inductive Layers {V : Type} [Add V] [Sub V] [Energy V] :
    List (List (V × V)) → Nat → Nat → Prop where
  | nil (s : Nat) : Layers [] s s
  | cons {t : List (List (V × V))} {s : Nat} (v : List (V × V)) :
    Layers t (mixed v) s → Layers (v :: t) (paired v) s

theorem total {vs : List (List (V × V))} {u w : Nat} (h : Layers vs u w) :
    w = 2^vs.length * u := by
  induction h with
  | nil s => exact (Nat.one_mul s).symm
  | cons v _ ih =>
    rw [List.length_cons, Nat.pow_succ, reassoc, ← layer]
    exact ih

/-- The selected columns each account for rows squared units of energy.
    This is forced if their signed Walsh sums have magnitude rows. -/
theorem rectangle {vs : List (List (V × V))} {rows cols e : Nat}
    (h : Layers vs rows e) (input : 0 < rows)
    (visible : rows * (rows * cols) ≤ e) : rows * cols ≤ 2^vs.length := by
  rw [total h, Nat.mul_comm (2^vs.length)] at visible
  exact Nat.le_of_mul_le_mul_left visible input

theorem feasible {vs : List (List (V × V))} {rows cols e : Nat}
    (h : Layers vs rows e) (input : 0 < rows) (depth : vs.length = 4)
    (visible : rows * (rows * cols) ≤ e) : capacity rows cols := by
  have t := rectangle h input visible
  rw [depth] at t
  have u := Nat.mul_le_mul_right cols input
  rw [Nat.one_mul] at u
  exact ⟨Nat.le_trans u t, t⟩

theorem band {lo hi k r : Nat} (a : lo ≤ r) (b : r ≤ hi)
    (c : k ≤ 16) (d : hi * k ≤ 16) (e : 16 < lo * (k+1)) (z : Nat) :
    z ≤ k ↔ capacity r z := by
  constructor
  · intro test
    exact ⟨Nat.le_trans test c, Nat.le_trans (Nat.mul_le_mul b test) d⟩
  · intro valid
    apply Nat.le_of_not_gt
    intro larger
    exact Nat.not_le_of_lt e (Nat.le_trans (Nat.mul_le_mul a larger) valid.2)

theorem low {r : Nat} (h : r < 2) (z : Nat) :
    z ≤ 16 ↔ capacity r z := by
  constructor
  · intro test
    have lt : r ≤ 1 := Nat.le_of_lt_succ h
    have prod := Nat.mul_le_mul lt test
    exact ⟨test, Nat.le_trans prod (by decide)⟩
  · exact fun valid => valid.1

theorem high {r : Nat} (h : 17 ≤ r) (z : Nat) :
    z ≤ 0 ↔ capacity r z := by
  constructor
  · intro test
    exact ⟨Nat.le_trans test (by decide),
      Nat.le_trans (Nat.mul_le_mul_left r test) (Nat.zero_le _)⟩
  · intro valid
    apply Nat.le_of_not_gt
    intro positive
    have enough := Nat.mul_le_mul h positive
    exact Nat.not_le_of_lt (show 16 < 17*1 by decide) (Nat.le_trans enough valid.2)

theorem keep (a b : UInt64) (z : Nat) :
    z ≤ (if a < b then a else b).toNat ↔ z ≤ a.toNat ∧ z ≤ b.toNat := by
  cases Nat.lt_or_ge a.toNat b.toNat with
  | inl h =>
    rw [ite_eq_left (show a < b from h)]
    exact ⟨fun t => ⟨t, Nat.le_trans t (Nat.le_of_lt h)⟩, fun t => t.1⟩
  | inr h =>
    rw [ite_eq_right (show ¬ a < b from Nat.not_lt_of_ge h)]
    exact ⟨fun t => ⟨Nat.le_trans t h, t⟩, fun t => t.2⟩

theorem rightPart {a b c : Prop} (h : b ↔ c) : a ∧ b ↔ a ∧ c :=
  ⟨fun x => ⟨x.1, h.mp x.2⟩, fun x => ⟨x.1, h.mpr x.2⟩⟩

/-- One step keeps the greatest common column budget admitted by
    the current four-layer energy test and the previous bound. -/
def step (prior rows : UInt64) : UInt64 :=
  let now : UInt64 := if rows < 2 then 16 else
    if rows < 3 then 8 else if rows < 4 then 5 else
    if rows < 5 then 4 else if rows < 6 then 3 else
    if rows < 9 then 2 else if rows < 17 then 1 else 0
  if prior < now then prior else now

theorem decode (s r : UInt64) (z : Nat) :
    z ≤ (step s r).toNat ↔ z ≤ s.toNat ∧ capacity r.toNat z := by
  unfold step
  dsimp only
  refine Iff.trans (keep _ _ _) (rightPart ?_)
  cases Nat.lt_or_ge r.toNat 2 with
  | inr h2 =>
    rw [ite_eq_right (show ¬ r < 2 from Nat.not_lt_of_ge h2)]
    cases Nat.lt_or_ge r.toNat 3 with
    | inr h3 =>
      rw [ite_eq_right (show ¬ r < 3 from Nat.not_lt_of_ge h3)]
      cases Nat.lt_or_ge r.toNat 4 with
      | inr h4 =>
        rw [ite_eq_right (show ¬ r < 4 from Nat.not_lt_of_ge h4)]
        cases Nat.lt_or_ge r.toNat 5 with
        | inr h5 =>
          rw [ite_eq_right (show ¬ r < 5 from Nat.not_lt_of_ge h5)]
          cases Nat.lt_or_ge r.toNat 6 with
          | inr h6 =>
            rw [ite_eq_right (show ¬ r < 6 from Nat.not_lt_of_ge h6)]
            cases Nat.lt_or_ge r.toNat 9 with
            | inr h9 =>
              rw [ite_eq_right (show ¬ r < 9 from Nat.not_lt_of_ge h9)]
              cases Nat.lt_or_ge r.toNat 17 with
              | inr h17 =>
                rw [ite_eq_right (show ¬ r < 17 from Nat.not_lt_of_ge h17)]
                exact high h17 z
              | inl h =>
                rw [ite_eq_left (show r < 17 from h)]
                exact band (k:=1) h9 (Nat.le_of_lt_succ h) (by decide) (by decide) (by decide) z
            | inl h =>
              rw [ite_eq_left (show r < 9 from h)]
              exact band (k:=2) h6 (Nat.le_of_lt_succ h) (by decide) (by decide) (by decide) z
          | inl h =>
            rw [ite_eq_left (show r < 6 from h)]
            exact band (k:=3) h5 (Nat.le_of_lt_succ h) (by decide) (by decide) (by decide) z
        | inl h =>
          rw [ite_eq_left (show r < 5 from h)]
          exact band (k:=4) h4 (Nat.le_of_lt_succ h) (by decide) (by decide) (by decide) z
      | inl h =>
        rw [ite_eq_left (show r < 4 from h)]
        exact band (k:=5) h3 (Nat.le_of_lt_succ h) (by decide) (by decide) (by decide) z
    | inl h =>
      rw [ite_eq_left (show r < 3 from h)]
      exact band (k:=8) h2 (Nat.le_of_lt_succ h) (by decide) (by decide) (by decide) z
  | inl h =>
    rw [ite_eq_left (show r < 2 from h)]
    exact low h z

noncomputable def scan (s : UInt64) (xs : List UInt64) : UInt64 :=
  match xs with
  | [] => s
  | x :: t => scan (step s x) t

theorem single (s r : UInt64) : scan s [r] = step s r := rfl

theorem combine (s : UInt64) (xs ys : List UInt64) :
    scan s (xs ++ ys) = scan (scan s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons r t ih => exact ih (step s r)

/-- Exact upper endpoint for all column counts passing the energy tests. -/
theorem optimal (s : UInt64) (xs : List UInt64) (z : Nat) :
    z ≤ (scan s xs).toNat ↔ z ≤ s.toNat ∧ ∀ x ∈ xs, capacity x.toNat z := by
  induction xs generalizing s with
  | nil =>
    exact ⟨fun h => ⟨h, fun _ mem => nomatch mem⟩, fun h => h.1⟩
  | cons x tail ih =>
    refine Iff.trans (ih (scan s [x])) ?_
    rw [single]
    constructor
    · intro h
      have first := (decode s x z).mp h.1
      refine ⟨first.1, ?_⟩
      intro y mem
      cases mem with
      | head => exact first.2
      | tail _ rest => exact h.2 y rest
    · intro h
      exact ⟨(decode s x z).mpr ⟨h.1, h.2 x (List.Mem.head _)⟩,
             fun y mem => h.2 y (List.Mem.tail _ mem)⟩

/-- A column count present in every valid four-layer record
    survives every comparison of the actual word machine. -/
theorem survives (s : UInt64) (xs : List UInt64) (z : Nat) (prior : z ≤ s.toNat)
    (data : ∀ r ∈ xs, ∃ vs : List (List (V × V)), ∃ e : Nat,
      Layers vs r.toNat e ∧ 0 < r.toNat ∧ vs.length = 4 ∧
        r.toNat * (r.toNat * z) ≤ e) : z ≤ (scan s xs).toNat := by
  apply (optimal s xs z).mpr
  refine ⟨prior, ?_⟩
  intro r mem
  cases data r mem with
  | intro vs witness =>
    cases witness with
    | intro e h => exact feasible h.1 h.2.1 h.2.2.1 h.2.2.2

theorem nextBound (s : UInt64) (xs : List UInt64) (r : UInt64) (z : Nat)
    {vs : List (List (V × V))} {e : Nat} (prior : z ≤ (scan s xs).toNat)
    (h : Layers vs r.toNat e) (input : 0 < r.toNat) (depth : vs.length = 4)
    (visible : r.toNat * (r.toNat * z) ≤ e) :
    z ≤ (step (scan s xs) r).toNat :=
  (decode _ _ _).mpr ⟨prior, feasible h input depth visible⟩

/-- The diagonal Walsh equations after removing the mandatory unit
    from each squared magnitude. Count is the sum of residual weights,
    and squares is the sum of their squares. -/
structure Diagonal (d count squares : Nat) : Prop where
  shape : d = 8 ∨ d = 16
  first : 8 * count = 3 * d
  second : 64 * squares = d * (d+8)
  positive : count ≤ squares

theorem diagonalSize {d k q : Nat} (h : Diagonal d k q) :
    d = 16 ∧ k = 6 ∧ q = 6 := by
  cases h.shape with
  | inl a =>
    have u := h.first
    have v := h.second
    rw [a] at u v
    have e : k = 3 := Nat.eq_of_mul_eq_mul_left (show 0 < 8 by decide) u
    have f : q = 2 := Nat.eq_of_mul_eq_mul_left (show 0 < 64 by decide) v
    have contra := h.positive
    rw [e, f] at contra
    exact False.elim (Nat.not_le_of_lt (by decide) contra)
  | inr a =>
    have u := h.first
    have v := h.second
    rw [a] at u v
    exact ⟨a, Nat.eq_of_mul_eq_mul_left (show 0 < 8 by decide) u,
              Nat.eq_of_mul_eq_mul_left (show 0 < 64 by decide) v⟩

/-- With six active rows the word leaves at most two columns. -/
theorem endpointCap {s r : UInt64} (h : r.toNat = 6) : (step s r).toNat ≤ 2 := by
  have t := ((decode s r _).mp (Nat.le_refl _)).2
  rw [h] at t
  exact (band (lo:=6) (hi:=8) (k:=2) (r:=6) (by decide) (by decide)
    (by decide) (by decide) (by decide) _).mpr t

/-- Both frequency tables would force six active coordinates, which
    is incompatible with the energy required by the signed rectangle. -/
theorem endpoint {d x y z e : Nat} {r : UInt64} {vs : List (List (V × V))}
    (rows : Diagonal d r.toNat x) (cols : Diagonal d z y)
    (transform : Layers vs r.toNat e) (depth : vs.length = 4)
    (visible : r.toNat * (r.toNat * z) ≤ e) : False := by
  have a := (diagonalSize rows).2.1
  have b := (diagonalSize cols).2.1
  have init : z ≤ (scan 16 []).toNat := by rw [b]; exact (by decide)
  have input : 0 < r.toNat := by rw [a]; decide
  have passed := nextBound 16 [] r z init transform input depth visible
  have t := Nat.le_trans passed (endpointCap a)
  rw [b] at t
  exact Nat.not_le_of_lt (by decide) t
end Shell
