set_option genInjectivity false
-- SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
-- SPDX-FileCopyrightText: 2027 Natsuki Yamaguchi
-- Copull  https://copull.ai  https://github.com/copull-ai/proofs

/- Four stabilizer lines. This part treats the integer comparison
   matrix for the Schur complement after choosing the common origin.
   The two input levels are excess overlap exponents above four.
   A zero overlap belongs to the final level. -/

namespace Spokes

inductive Level where
  | first
  | second
  | third
  | fourth
  | last

open Level

noncomputable def level (t : Nat) : Level :=
  if t < 1 then first else if t < 2 then second else
  if t < 3 then third else if t < 4 then fourth else last

noncomputable def diagonal (t : Level) : Nat :=
  match t with
  | first => 161
  | second => 193
  | third => 209
  | fourth => 217
  | last => 221

noncomputable def arm (t : Level) : Nat :=
  match t with
  | first => 34
  | second => 46
  | third => 62
  | fourth => 87
  | last => 101

noncomputable def choose (i j : Level) (near far : Nat) : Nat :=
  match i with
  | last =>
    match j with
    | last => far
    | first => near
    | second => near
    | third => near
    | fourth => near
  | first => near
  | second => near
  | third => near
  | fourth => near

noncomputable def center (i j : Level) := choose i j 20 9

noncomputable def side (i j : Level) := choose i j 17 7

noncomputable def limit (i j : Level) := choose i j 101 89

def row (i j : Level) (h : Nat) : Prop :=
  arm i * center i j + h * side i j < diagonal i * side i j

end Spokes
namespace Spokes
open Level

/-- Scalar actions on nonnegative quantities. The order can compare
    all the coordinates. Multiples of any nonzero quantity reflect
    the order of natural numbers. -/
class Scale (R : Type) [LE R] [Add R] where
  zero : R
  times : Nat → R → R
  trans : ∀ {x y z : R}, x ≤ y → y ≤ z → x ≤ z
  total : ∀ x y : R, x ≤ y ∨ y ≤ x
  least : ∀ {x : R}, x ≤ zero → x = zero
  inc : ∀ (k : Nat) {x y : R}, x ≤ y → times k x ≤ times k y
  add : ∀ {x y z t : R}, x ≤ y → z ≤ t → x + z ≤ y + t
  join : ∀ k m (x : R), times k x + times m x = times (k+m) x
  reflect : ∀ {a b : Nat} {x : R}, times a x ≤ times b x → a ≤ b ∨ x = zero

open Scale
variable {R : Type} [LE R] [Add R] [Scale R]

def closed (a b c : Nat) (x y z : R) : Prop :=
  times a x ≤ times b y + times c z

theorem peak {a b c : Nat} {x y z : R} (strict : b+c < a)
    (test : closed a b c x y z) (hy : y ≤ x) (hz : z ≤ x) :
    x = zero ∧ y = zero ∧ z = zero := by
  have t := trans test (add (inc b hy) (inc c hz))
  rw [join] at t
  cases reflect t with
  | inl bad => exact False.elim (Nat.not_le_of_lt strict bad)
  | inr e =>
    rw [e] at hy hz
    exact ⟨e, least hy, least hz⟩

/-- Apply strict dominance at the largest of the three scaled moduli. -/
theorem dominance {a b c r s t u v w : Nat} {x y z : R}
    (sa : r+s < a) (sb : t+u < b) (sc : v+w < c)
    (ha : closed a r s x y z) (hb : closed b t u y x z)
    (hc : closed c v w z x y) : x = zero ∧ y = zero ∧ z = zero := by
  cases total x y with
  | inl hxy =>
    cases total y z with
    | inl hyz =>
      have h := peak sc hc (trans hxy hyz) hyz
      exact ⟨h.2.1,h.2.2,h.1⟩
    | inr hzy =>
      have h := peak sb hb hxy hzy
      exact ⟨h.2.1,h.1,h.2.2⟩
  | inr hyx =>
    cases total x z with
    | inl hxz =>
      have h := peak sc hc hxz (trans hyx hxz)
      exact ⟨h.2.1,h.2.2,h.1⟩
    | inr hzx => exact peak sa ha hyx hzx

/-- The greatest integer third entry that the selected row can tolerate. -/
noncomputable def budget (i j : Level) : Nat :=
  match i with
  | first => 120
  | second => 138
  | third => 136
  | fourth => 114
  | last =>
    match j with
    | last => 91
    | first => 102
    | second => 102
    | third => 102
    | fourth => 102

theorem centerPass (i j : Level) :
    arm i * side i j + arm j * side i j < 161 * center i j := by
  cases i <;> cases j <;> decide

theorem threshold (i j : Level) :
    row i j (budget i j) ∧ ¬row i j (budget i j+1) := by
  unfold row
  cases i <;> cases j <;> decide

theorem rowSmaller {i j : Level} {h k : Nat} (le : h ≤ k) (t : row i j k) :
    row i j h :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _) t

theorem rowTest (i j : Level) (h : Nat) : h ≤ budget i j ↔ row i j h := by
  constructor
  · intro test
    exact rowSmaller test (threshold i j).1
  · intro pass
    apply Nat.le_of_not_gt
    intro bad
    exact (threshold i j).2 (rowSmaller bad pass)

theorem pressure {i j : Level} {h : Nat} (hi : h ≤ limit i j) :
    row i j h := by
  apply (rowTest i j h).mp
  have t : limit i j ≤ budget i j := by cases i <;> cases j <;> decide
  exact Nat.le_trans hi t

def obstructions (i j : Level) (h : Nat) (x y z : R) : Prop :=
  closed (161 * center i j) (arm i * side i j) (arm j * side i j) x y z ∧
  closed (diagonal i * side i j) (arm i * center i j) (h * side i j) y x z ∧
  closed (diagonal j * side i j) (arm j * center i j) (h * side i j) z x y

theorem switch (i j : Level) (a b : Nat) :
    choose i j a b = choose j i a b := by
  cases i <;> cases j <;> rfl

theorem nonsingular {i j : Level} {h : Nat} {x y z : R}
    (l : row i j h) (r : row j i h) (tests : obstructions i j h x y z) :
    x = zero ∧ y = zero ∧ z = zero := by
  have c : center j i = center i j := switch j i 20 9
  have s : side j i = side i j := switch j i 17 7
  unfold row at r
  rw [c,s] at r
  exact dominance (centerPass i j) l r tests.1 tests.2.1 tests.2.2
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

/-- u and v encode the two remaining spoke levels, with the
    selected row first. Large levels all have the same meaning. -/
def step (prior u v : UInt64) : UInt64 :=
  let now : UInt64 := if u < 1 then 120 else
    if u < 2 then 138 else if u < 3 then 136 else
    if u < 4 then 114 else if v < 4 then 102 else 91
  if prior < now then prior else now

theorem finalBand (v : UInt64) :
    (if v < 4 then (102 : UInt64) else 91).toNat = budget last (level v.toNat) := by
  unfold level
  cases Nat.lt_or_ge v.toNat 4 with
  | inl h =>
    rw [ite_eq_left (show v < 4 from h), ite_eq_left h]
    cases Nat.lt_or_ge v.toNat 1 with
    | inl a => rw [ite_eq_left a]; rfl
    | inr a =>
      rw [ite_eq_right (Nat.not_lt_of_ge a)]
      cases Nat.lt_or_ge v.toNat 2 with
      | inl b => rw [ite_eq_left b]; rfl
      | inr b =>
        rw [ite_eq_right (Nat.not_lt_of_ge b)]
        cases Nat.lt_or_ge v.toNat 3 with
        | inl c => rw [ite_eq_left c]; rfl
        | inr c => rw [ite_eq_right (Nat.not_lt_of_ge c)]; rfl
  | inr h =>
    have h1 : 1 ≤ v.toNat := Nat.le_trans (by decide : 1 ≤ 4) h
    have h2 : 2 ≤ v.toNat := Nat.le_trans (by decide : 2 ≤ 4) h
    have h3 : 3 ≤ v.toNat := Nat.le_trans (by decide : 3 ≤ 4) h
    rw [ite_eq_right (show ¬ v < 4 from Nat.not_lt_of_ge h),
        ite_eq_right (Nat.not_lt_of_ge h1), ite_eq_right (Nat.not_lt_of_ge h2),
        ite_eq_right (Nat.not_lt_of_ge h3), ite_eq_right (Nat.not_lt_of_ge h)]
    rfl

theorem decode (s u v : UInt64) (h : Nat) :
    h ≤ (step s u v).toNat ↔ h ≤ s.toNat ∧ row (level u.toNat) (level v.toNat) h := by
  unfold step
  dsimp only
  refine Iff.trans (keep _ _ _) (rightPart (Iff.trans ?_ (rowTest _ _ h)))
  unfold level
  cases Nat.lt_or_ge u.toNat 1 with
  | inl a => rw [ite_eq_left (show u < 1 from a), ite_eq_left a]; exact Iff.rfl
  | inr a =>
    rw [ite_eq_right (show ¬ u < 1 from Nat.not_lt_of_ge a),
        ite_eq_right (Nat.not_lt_of_ge a)]
    cases Nat.lt_or_ge u.toNat 2 with
    | inl b => rw [ite_eq_left (show u < 2 from b), ite_eq_left b]; exact Iff.rfl
    | inr b =>
      rw [ite_eq_right (show ¬ u < 2 from Nat.not_lt_of_ge b),
          ite_eq_right (Nat.not_lt_of_ge b)]
      cases Nat.lt_or_ge u.toNat 3 with
      | inl c => rw [ite_eq_left (show u < 3 from c), ite_eq_left c]; exact Iff.rfl
      | inr c =>
        rw [ite_eq_right (show ¬ u < 3 from Nat.not_lt_of_ge c),
            ite_eq_right (Nat.not_lt_of_ge c)]
        cases Nat.lt_or_ge u.toNat 4 with
        | inl d => rw [ite_eq_left (show u < 4 from d), ite_eq_left d]; exact Iff.rfl
        | inr d =>
          rw [ite_eq_right (show ¬ u < 4 from Nat.not_lt_of_ge d),
              ite_eq_right (Nat.not_lt_of_ge d), finalBand]
          exact Iff.rfl

noncomputable def scan (s : UInt64) (xs : List (UInt64 × UInt64)) : UInt64 :=
  match xs with
  | [] => s
  | p :: t => scan (step s p.1 p.2) t

theorem single (s u v : UInt64) : scan s [(u,v)] = step s u v := rfl

theorem combine (s : UInt64) (xs ys : List (UInt64 × UInt64)) :
    scan s (xs ++ ys) = scan (scan s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons p t ih => exact ih (step s p.1 p.2)

def valid (h : Nat) (p : UInt64 × UInt64) : Prop :=
  row (level p.1.toNat) (level p.2.toNat) h

/-- All words and all finite histories. The retained value is exact
    for the comparison inequalities, including both endpoints. -/
theorem optimal (s : UInt64) (xs : List (UInt64 × UInt64)) (h : Nat) :
    h ≤ (scan s xs).toNat ↔ h ≤ s.toNat ∧ ∀ p ∈ xs, valid h p := by
  induction xs generalizing s with
  | nil =>
    exact ⟨fun q => ⟨q, fun _ mem => nomatch mem⟩, fun q => q.1⟩
  | cons p tail ih =>
    refine Iff.trans (ih (scan s [(p.1,p.2)])) ?_
    rw [single]
    constructor
    · intro q
      have start := (decode s p.1 p.2 h).mp q.1
      refine ⟨start.1, ?_⟩
      intro w mem
      cases mem with
      | head => exact start.2
      | tail _ rest => exact q.2 w rest
    · intro q
      exact ⟨(decode _ _ _ _).mpr ⟨q.1,q.2 p (List.Mem.head _)⟩,
             fun w mem => q.2 w (List.Mem.tail _ mem)⟩

def physical (h : Nat) (p : UInt64 × UInt64) : Prop :=
  h ≤ limit (level p.1.toNat) (level p.2.toNat)

/-- The bounds 101 and 89 from the support estimate pass every row. -/
theorem retained (s : UInt64) (xs : List (UInt64 × UInt64)) (h : Nat)
    (start : h ≤ s.toNat) (data : ∀ p ∈ xs, physical h p) :
    h ≤ (scan s xs).toNat := by
  apply (optimal s xs h).mpr
  exact ⟨start,fun p mem => pressure (data p mem)⟩
/-- Process the two orders of an observed pair after any prefix. -/
theorem extend (s u v : UInt64) (xs : List (UInt64 × UInt64))
    (h : Nat) (prior : h ≤ (scan s xs).toNat)
    (bound : h ≤ limit (level u.toNat) (level v.toNat)) :
    h ≤ (scan s (xs ++ [(u,v),(v,u)])).toNat := by
  rw [combine]
  apply retained _ _ _ prior
  intro p mem
  cases mem with
  | head => exact bound
  | tail _ rest =>
    cases rest with
    | head =>
      show h ≤ choose (level v.toNat) (level u.toNat) 101 89
      rw [switch]
      exact bound
    | tail _ e => nomatch e

/-- Any prefix or suffix is allowed. Reading the final word suffices
    to rule out nonzero obstructions on any pair recorded both ways. -/
theorem fromHistory {s u v : UInt64} {xs : List (UInt64 × UInt64)}
    {h : Nat} {x y z : R} (pass : h ≤ (scan s xs).toNat)
    (left : (u,v) ∈ xs) (right : (v,u) ∈ xs)
    (tests : obstructions (level u.toNat) (level v.toNat) h x y z) :
    x = zero ∧ y = zero ∧ z = zero := by
  have data := ((optimal _ _ _).mp pass).2
  exact nonsingular (data (u,v) left) (data (v,u) right) tests

/-- In particular, a mutual entry bounded by the support estimate
    gives strict dominance on the actual two-step extension. -/
theorem certificate {s u v : UInt64} {xs : List (UInt64 × UInt64)}
    {h : Nat} {x y z : R} (prior : h ≤ (scan s xs).toNat)
    (bound : h ≤ limit (level u.toNat) (level v.toNat))
    (tests : obstructions (level u.toNat) (level v.toNat) h x y z) :
    x = zero ∧ y = zero ∧ z = zero := by
  have pass := extend s u v xs h prior bound
  apply fromHistory pass _ _ tests
  · exact List.mem_append_right _ (List.Mem.head _)
  · exact List.mem_append_right _ (List.Mem.tail _ (List.Mem.head _))
end Spokes
