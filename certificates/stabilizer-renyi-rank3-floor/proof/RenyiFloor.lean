set_option genInjectivity false
-- SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
-- SPDX-FileCopyrightText: 2027 Natsuki Yamaguchi
-- Copull  https://copull.ai  https://github.com/copull-ai/proofs

/- Fourth moments on a span of three stabilizer lines.
   The mathematical input consists of the code, frame and projection
   inequalities in Observed. The proof uses nonnegative quantities only.
   The scalar step keeps the least integral denominator certified by a
   stream of these inequalities, including the initial requirement. -/

namespace Three

class Quantities (R : Type) [LE R] [Add R] [Mul R] where
  num : Nat → R
  refl : ∀ x : R, x ≤ x
  trans : ∀ {x y z : R}, x ≤ y → y ≤ z → x ≤ z
  liftLe : ∀ {i j : Nat}, i ≤ j → num i ≤ num j
  liftAdd : ∀ i j, num (i + j) = num i + num j
  liftMul : ∀ i j, num (i * j) = num i * num j
  unit : ∀ x : R, num 1 * x = x
  comm : ∀ x y : R, x * y = y * x
  assoc : ∀ x y z : R, (x * y) * z = x * (y * z)
  dist : ∀ x y z : R, x * (y + z) = x * y + x * z
  addLe : ∀ {x y u v : R}, x ≤ y → u ≤ v → x + u ≤ y + v
  mulLe : ∀ {x y u v : R}, x ≤ y → u ≤ v → x * u ≤ y * v
  cancelAdd : ∀ {x y z : R}, x + y ≤ x + z → y ≤ z
  cancelScale : ∀ {i : Nat} {x y : R}, 0 < i → num i * x ≤ num i * y → x ≤ y
  compareSq : ∀ {x y : R}, x * x ≤ y * y → x ≤ y

def fourth {R : Type} [Mul R] (x : R) := (x * x) * (x * x)

end Three

namespace Three
open Quantities

variable {R : Type} [LE R] [Add R] [Mul R] [Quantities R]

theorem scale (a b : Nat) (x : R) :
    num a * (num b * x) = num (a * b) * x := by
  rw [← assoc, ← liftMul]

theorem rightUnit (x : R) : x * num 1 = x := by
  rw [comm, unit]

theorem scaledSquare (a : Nat) (x : R) :
    num a * x * (num a * x) = num (a*a) * (x*x) := by
  rw [assoc, ← assoc x, comm x (num a), assoc (num a) x, scale]

theorem scaledFourth (a : Nat) (x : R) :
    fourth (num a * x) = num (fourth a) * fourth x := by
  unfold fourth
  rw [scaledSquare, scaledSquare]

theorem fourthNumber (a : Nat) : fourth (num a : R) = num (fourth a) := by
  unfold fourth
  rw [← liftMul, ← liftMul]

theorem fourthLe {x y : R} (h : x ≤ y) : fourth x ≤ fourth y :=
  mulLe (mulLe h h) (mulLe h h)

/-- Remove a positive natural scale only after every denominator
    has been cleared. This works over any nonnegative ordered system
    satisfying the explicit laws above. -/
theorem clear {m d z : Nat} {psi : R} (pos : 0 < m)
    (raw : num m ≤ num d * psi) (test : d ≤ m*z) :
    num 1 ≤ num z * psi := by
  apply cancelScale pos
  rw [rightUnit, scale]
  exact trans raw (mulLe (liftLe test) (refl _))

theorem transfer {a b k e z : Nat} {x psi : R}
    (pos : 0 < k * fourth a) (lo : num a ≤ num b * x)
    (moment : num k * fourth x ≤ num e * psi)
    (test : fourth b * e ≤ k * fourth a * z) : num 1 ≤ num z * psi := by
  apply clear pos _ test
  have lower := fourthLe lo
  rw [fourthNumber, scaledFourth] at lower
  have h := mulLe (refl (num k : R)) lower
  rw [← liftMul, ← assoc, comm (num k), assoc] at h
  have h' := mulLe (refl (num (fourth b) : R)) moment
  rw [scale (fourth b) e] at h'
  exact trans h h'

/-- The overlap comparison used both before and after the pair merge. -/
theorem overlap {r : R} (h : num 32 * (r*r) ≤ num 1) :
    num 28 * r ≤ num 5 := by
  apply compareSq
  rw [scaledSquare, ← liftMul]
  have h' := mulLe (refl (num 25 : R)) h
  rw [scale, rightUnit] at h'
  exact trans (mulLe (liftLe (show 28*28 ≤ 25*32 by decide)) (refl _)) h'

/-- c is the sum of squared lengths in a decomposition.
    w is the sum of squared projection lengths. The first premise bounds
    cross terms. The second is Cauchy-Schwarz. -/
theorem frameLower {b a loss : Nat} {u w c : R} (split : loss + a = b)
    (cross : c ≤ u*c + num 1) (cs : num 1 ≤ w*c)
    (small : num b * u ≤ num loss) : num a ≤ num b * w := by
  have t := mulLe (refl (num b : R)) cross
  rw [dist, rightUnit, ← assoc] at t
  have bound := trans t (addLe (mulLe small (refl c)) (refl _))
  have fact : num b * c = num loss * c + num a * c := by
    rw [← split, liftAdd, comm, dist, comm c (num loss), comm c (num a)]
  rw [fact] at bound
  have h := mulLe (refl (num a : R)) cs
  rw [rightUnit, comm w, ← assoc] at h
  exact trans h (mulLe (cancelAdd bound) (refl w))

theorem frameSize {s r : R} (h : num 32 * (r*r) ≤ num 1)
    (bound : s ≤ num 3 + num 6 * (r*r)) : num 16 * s ≤ num 51 := by
  have t := mulLe (refl (num 16 : R)) bound
  rw [dist, ← liftMul, scale] at t
  have h' := mulLe (refl (num 3 : R)) h
  rw [scale, rightUnit] at h'
  have step := addLe (refl (num 48 : R)) h'
  rw [← liftAdd] at step
  exact trans t step

theorem frameMoment {s w psi : R} (small : num 16 * s ≤ num 51)
    (moment : fourth w ≤ num 3 * (s*s) * psi) :
    num 256 * fourth w ≤ num (3*51*51) * psi := by
  have h := mulLe small small
  rw [scaledSquare, ← liftMul] at h
  have t := mulLe (refl (num 256 : R)) moment
  rw [← assoc, scale] at t
  have d := mulLe (refl (num 3 : R)) h
  rw [← liftMul, scale] at d
  exact trans t (mulLe d (refl _))

theorem pairGap {p q : R} (both : num 23 ≤ num 28 * (p+q))
    (h : num 2 * p ≤ num 1) : num 9 ≤ num 28 * q := by
  have t := mulLe (refl (num 14 : R)) h
  rw [scale, rightUnit] at t
  rw [dist] at both
  have b : num 14 + num 9 ≤ num 14 + num 28 * q := by
    rw [← liftAdd]
    exact trans both (addLe t (refl _))
  exact cancelAdd b

/- n is the common code exponent. Among nonorthogonal pairs, d is
   the smallest exponent of a reciprocal squared overlap. Use d = 5
   if they are all orthogonal. A positive flag reports 2p >= 1 in
   the pair case. Either report is valid at equality. -/

inductive Case where
  | hull | frame | pair | line

noncomputable def select (n d flag : Nat) : Case :=
  if n < 9 then .hull else
  if d < 5 then (if flag < 1 then .line else .pair) else .frame

def pays (k : Case) (z : Nat) : Prop :=
  match k with
  | .hull  => 257 ≤ 2*z
  | .frame => fourth 14 * (3*51*51) ≤ 256 * fourth 9 * z
  | .pair  => fourth 2 * 17 ≤ 2 * fourth 1 * z
  | .line  => fourth 28 * 1 ≤ 1 * fourth 9 * z

/-- Input from the Pauli and Hilbert space argument.
    In the two frame estimates, r is an amplitude and c is the squared
    coefficient mass before recombining the components. -/
structure Observed (n d flag : Nat) (psi : R) : Prop where
  code : num 2 ≤ num (2^n+1) * psi
  lines : 5 ≤ d → ∃ r c w s : R,
    num (2^d) * (r*r) ≤ num 1 ∧
    c ≤ (num 2 * r)*c + num 1 ∧ num 1 ≤ w*c ∧
    s ≤ num 3 + num 6 * (r*r) ∧ fourth w ≤ num 3 * (s*s) * psi
  merged : 9 ≤ n → d < 5 → ∃ r c p q : R,
    num (2^n) * (r*r) ≤ num (2^d) ∧
    c ≤ r*c + num 1 ∧ num 1 ≤ (p+q)*c ∧
    num 2 * fourth p ≤ num (2^d+1) * psi ∧ fourth q ≤ psi ∧
    (flag < 1 → num 2 * p ≤ num 1) ∧ (1 ≤ flag → num 1 ≤ num 2 * p)

theorem shrink {d n : Nat} {r : R} (dn : 2^d ≤ 16) (nn : 512 ≤ 2^n)
    (bound : num (2^n) * (r*r) ≤ num (2^d)) : num 32 * (r*r) ≤ num 1 := by
  apply cancelScale (show 0 < 16 by decide)
  rw [scale, rightUnit]
  exact trans (mulLe (liftLe nn) (refl _)) (trans bound (liftLe dn))

theorem dyadic {i j : Nat} (h : i ≤ j) : 2^i ≤ 2^j :=
  Nat.pow_le_pow_right (by decide) h

theorem certified {n d flag z : Nat} {psi : R} (data : Observed n d flag psi)
    (budget : pays (select n d flag) z) : num 1 ≤ num z * psi := by
  unfold select at budget
  cases Nat.lt_or_ge n 9 with
  | inl hn =>
    rw [ite_eq_left hn] at budget
    have cap : 2^n+1 ≤ 257 := Nat.succ_le_succ (dyadic (j := 8) (Nat.le_of_lt_succ hn))
    exact clear (m := 2) (d := 257) (by decide)
      (trans data.code (mulLe (liftLe cap) (refl _))) budget
  | inr hn =>
    rw [ite_eq_right (Nat.not_lt_of_ge hn)] at budget
    cases Nat.lt_or_ge d 5 with
    | inr hd =>
      rw [ite_eq_right (Nat.not_lt_of_ge hd)] at budget
      obtain ⟨r,c,w,s,hr,hc,hw,hs,h⟩ := data.lines hd
      have l : 32 ≤ 2^d := dyadic (i := 5) hd
      have small := trans (mulLe (liftLe l) (refl _)) hr
      have t : num 14 * (num 2 * r) ≤ num 5 := by
        rw [scale]
        exact overlap small
      have lo := frameLower (a := 9) rfl hc hw t
      exact transfer (by decide) lo (frameMoment (frameSize small hs) h) budget
    | inl hd =>
      rw [ite_eq_left hd] at budget
      obtain ⟨r,c,p,q,hr,hc,hpq,hp,hq,hlo,hhi⟩ := data.merged hn hd
      have dc : 2^d ≤ 16 := dyadic (j := 4) (Nat.le_of_lt_succ hd)
      have small := shrink dc (dyadic (i := 9) hn) hr
      cases Nat.lt_or_ge flag 1 with
      | inl low =>
        rw [ite_eq_left low] at budget
        have both := frameLower (a := 23) rfl hc hpq (overlap small)
        have h : num 1 * fourth q ≤ num 1 * psi := mulLe (refl _) hq
        exact transfer (by decide) (pairGap both (hlo low)) h budget
      | inr high =>
        rw [ite_eq_right (Nat.not_lt_of_ge high)] at budget
        have cap : 2^d + 1 ≤ 17 := Nat.succ_le_succ dc
        exact transfer (by decide) (hhi high)
          (trans hp (mulLe (liftLe cap) (refl _))) budget

/-- The ceiling is sharp for the retained rational bounds. It need
    not be the best possible denominator for the physical moment. -/
def need (k : Case) : Nat :=
  match k with
  | .hull => 129
  | .frame => 179
  | .pair => 136
  | .line => 94

theorem ceiling {a b k : Nat} (under : a * k < b) (enough : b ≤ a * (k+1))
    (z : Nat) : k+1 ≤ z ↔ b ≤ a*z := by
  constructor
  · intro h
    exact Nat.le_trans enough (Nat.mul_le_mul (Nat.le_refl _) h)
  · intro h
    exact Nat.lt_of_not_ge fun hz =>
      Nat.not_le_of_lt under (Nat.le_trans h (Nat.mul_le_mul (Nat.le_refl _) hz))

theorem threshold (k : Case) (z : Nat) : need k ≤ z ↔ pays k z := by
  cases k with
  | hull => exact ceiling (a := 2) (b := 257) (k := 128) (by decide) (by decide) z
  | frame =>
    exact ceiling (a := 256 * fourth 9) (b := fourth 14 * (3*51*51))
      (k := 178) (by decide) (by decide) z
  | pair =>
    exact ceiling (a := 2 * fourth 1) (b := fourth 2 * 17)
      (k := 135) (by decide) (by decide) z
  | line =>
    exact ceiling (a := 1 * fourth 9) (b := fourth 28 * 1)
      (k := 93) (by decide) (by decide) z

theorem limit (k : Case) : need k ≤ 179 := by
  cases k <;> decide

theorem uniform {n d flag : Nat} {psi : R} (data : Observed n d flag psi) :
    num 1 ≤ num 180 * psi :=
  certified data ((threshold _ _).mp (Nat.le_trans (limit _) (by decide)))

/-- The state is an exact running maximum. No word arithmetic can wrap. -/
def step (prior n d flag : UInt64) : UInt64 :=
  let now : UInt64 := if n < 9 then 129 else
    if d < 5 then (if flag < 1 then 94 else 136) else 179
  if prior < now then now else prior

structure Record where
  n : UInt64
  d : UInt64
  flag : UInt64

noncomputable def scan (s : UInt64) (xs : List Record) : UInt64 :=
  match xs with
  | [] => s
  | x :: tail => scan (step s x.n x.d x.flag) tail

noncomputable def kind (x : Record) : Case := select x.n.toNat x.d.toNat x.flag.toNat

theorem single (s : UInt64) (x : Record) :
    scan s [x] = step s x.n x.d x.flag := rfl

theorem larger (a b : UInt64) (z : Nat) :
    (if a < b then b else a).toNat ≤ z ↔ a.toNat ≤ z ∧ b.toNat ≤ z := by
  cases Nat.lt_or_ge a.toNat b.toNat with
  | inl h =>
    rw [ite_eq_left (show a < b from h)]
    exact ⟨fun hz => ⟨Nat.le_trans (Nat.le_of_lt h) hz, hz⟩, fun h' => h'.2⟩
  | inr h =>
    rw [ite_eq_right (show ¬ a < b from Nat.not_lt_of_ge h)]
    exact ⟨fun hz => ⟨hz, Nat.le_trans h hz⟩, fun h' => h'.1⟩

theorem decode (s : UInt64) (x : Record) (z : Nat) :
    (scan s [x]).toNat ≤ z ↔ s.toNat ≤ z ∧ pays (kind x) z := by
  rw [single]
  unfold step
  dsimp only
  refine Iff.trans (larger _ _ _) ?_
  have eq :
      (if x.n < 9 then (129 : UInt64) else
       if x.d < 5 then (if x.flag < 1 then 94 else 136) else 179).toNat =
      need (kind x) := by
    unfold kind select
    cases Nat.lt_or_ge x.n.toNat 9 with
    | inl h =>
      rw [ite_eq_left (show x.n < 9 from h), ite_eq_left h]
      rfl
    | inr h =>
      have hn := Nat.not_lt_of_ge h
      rw [ite_eq_right (show ¬ x.n < 9 from hn), ite_eq_right hn]
      cases Nat.lt_or_ge x.d.toNat 5 with
      | inr e =>
        have hd := Nat.not_lt_of_ge e
        rw [ite_eq_right (show ¬ x.d < 5 from hd), ite_eq_right hd]
        rfl
      | inl e =>
        rw [ite_eq_left (show x.d < 5 from e), ite_eq_left e]
        cases Nat.lt_or_ge x.flag.toNat 1 with
        | inl l =>
          rw [ite_eq_left (show x.flag < 1 from l), ite_eq_left l]
          rfl
        | inr l =>
          have hf := Nat.not_lt_of_ge l
          rw [ite_eq_right (show ¬ x.flag < 1 from hf), ite_eq_right hf]
          rfl
  rw [eq]
  exact ⟨fun h => ⟨h.1, (threshold _ _).mp h.2⟩,
         fun h => ⟨h.1, (threshold _ _).mpr h.2⟩⟩

/-- Exact specification at every prefix, including the empty prefix.
    The initial requirement and all recorded inequalities are necessary
    and sufficient for an integer budget to pass. -/
theorem optimal (s : UInt64) (xs : List Record) (z : Nat) :
    (scan s xs).toNat ≤ z ↔ s.toNat ≤ z ∧ ∀ x ∈ xs, pays (kind x) z := by
  induction xs generalizing s with
  | nil =>
    exact ⟨fun h => ⟨h, fun _ mem => nomatch mem⟩, fun h => h.1⟩
  | cons x tail ih =>
    refine Iff.trans (ih (scan s [x])) ?_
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

/-- For any starting requirement below the worst threshold, the
    mathematical bound also limits the exact word after every prefix. -/
theorem bounded (s : UInt64) (hs : s.toNat ≤ 179) (xs : List Record) :
    (scan s xs).toNat ≤ 179 :=
  (optimal s xs 179).mpr ⟨hs, fun x _ => (threshold (kind x) 179).mp (limit _)⟩

/-- The state read directly at the end of the stream is a valid
    denominator for the moment of every recorded observation. -/
theorem recorded (s : UInt64) (xs : List Record) (x : Record) (mem : x ∈ xs)
    {psi : R} (data : Observed x.n.toNat x.d.toNat x.flag.toNat psi) :
    num 1 ≤ num (scan s xs).toNat * psi :=
  certified data (((optimal s xs _).mp (Nat.le_refl _)).2 x mem)

/-- The selected four rational tests all pass exactly from 179 on.
    This is a threshold for the algebraic certificates alone. -/
theorem allCases (z : Nat) : (∀ k, pays k z) ↔ 179 ≤ z := by
  constructor
  · intro test
    exact (threshold .frame z).mpr (test .frame)
  · intro large k
    exact (threshold k z).mp (Nat.le_trans (limit k) large)

/-- The arithmetic floor with the smallest integral denominator that
    works for all four certificates. -/
theorem sharpUniform {n d flag : Nat} {psi : R} (data : Observed n d flag psi) :
    num 1 ≤ num 179 * psi :=
  certified data ((allCases 179).mpr (Nat.le_refl _) _)

/-- Records can be grouped into blocks without changing the state. -/
theorem combine (s : UInt64) (xs ys : List Record) :
    scan s (xs ++ ys) = scan (scan s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x tail ih => exact ih (step s x.n x.d x.flag)

/-- A new observation can be appended to any valid history. The
    updated word certifies the moment of this new observation. -/
theorem appendMoment (s : UInt64) (xs : List Record) (x : Record)
    {psi : R} (data : Observed x.n.toNat x.d.toNat x.flag.toNat psi) :
    num 1 ≤ num (step (scan s xs) x.n x.d x.flag).toNat * psi := by
  have h := recorded s (xs ++ [x]) x (List.mem_append_right xs (List.Mem.head _)) data
  rw [combine, single] at h
  exact h
end Three
