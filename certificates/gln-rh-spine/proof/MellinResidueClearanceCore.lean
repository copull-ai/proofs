set_option genInjectivity false

/- SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
   Copyright (c) 2026 Natsuki Yamaguchi
   https://copull.ai   https://github.com/copull-ai/proofs

   Mellin residue clearance. All bounds below concern one point, one
   character and one common positive unit. No analytic input is inferred
   from the mere existence of a finite table. -/

namespace Mellin

/-- Only the ordered additive laws and scalar action needed for the real
    projection of the residue identity. No division or choice of roots. -/
class Line (F : Type) [Zero F] [One F] [Add F] [Neg F] [Mul F] [LE F] [LT F] : Prop where
  refl (x : F) : x ≤ x
  trans {x y z : F} : x ≤ y → y ≤ z → x ≤ z
  weak {x y : F} : x < y → x ≤ y
  step {x y z : F} : x < y → y ≤ z → x < z
  conflict {x y : F} : x < y → y ≤ x → False
  mono {a b c d : F} : a ≤ b → c ≤ d → a + c ≤ b + d
  shift {x y : F} (z : F) : x < y → x + z < y + z
  assoc (x y z : F) : x + y + z = x + (y + z)
  swap (x y : F) : x + y = y + x
  neutral (x : F) : 0 + x = x
  inverse (x : F) : x + -x = 0
  distribute (x y z : F) : x * (y + z) = x * y + x * z
  vanish (x : F) : x * 0 = 0
  unit (x : F) : x * 1 = x
  negate (x y : F) : x * -y = -(x * y)
  twice (x : F) : - -x = x

/-- An integer multiple in the common unit. -/
def copies {F : Type} [Zero F] [Add F] (x : F) (n : Nat) : F := Nat.rec 0 (fun _ s => s + x) n

theorem copy_next {F : Type} [Zero F] [Add F] (x : F) (n : Nat) :
    copies x (n+1) = copies x n + x := rfl

section Projection
variable {F : Type} [Zero F] [One F] [Add F] [Neg F] [Mul F] [LE F] [LT F] [Line F]
open Line

theorem at_zero (x : F) : x + 0 = x := (swap x 0).trans (neutral x)

theorem restore (x y : F) : x + y + -y = x := by
  rw [assoc, inverse, at_zero]

theorem copy_add (x : F) (a b : Nat) : copies x (a+b) = copies x a + copies x b := by
  induction b with
  | zero => exact (at_zero _).symm
  | succ b ih =>
    rw [Nat.add_succ, copy_next x (a+b), ih, assoc, copy_next]

theorem copy_mono {x y : F} (h : x ≤ y) (n : Nat) : copies x n ≤ copies y n := by
  induction n with
  | zero => exact refl _
  | succ n ih => exact mono ih h

theorem count_strict {x : F} (h : 0 < x) {a b : Nat} (lt : a < b) :
    copies x a < copies x b := by
  have rise (i : Nat) : copies x i < copies x (i+1) := by
    have d := shift (copies x i) h
    rw [neutral, swap x] at d
    exact d
  induction lt with
  | refl => exact rise a
  | step t ih => exact step ih (weak (rise _))

theorem copies_positive {x : F} (h : 0 < x) (n : Nat) : 0 ≤ copies x n := by
  cases n with
  | zero => exact refl _
  | succ k => exact weak (count_strict h (Nat.succ_pos k))

theorem projection (x : F) (n : Nat) : x * copies (1 : F) n = copies x n := by
  induction n with
  | zero => exact vanish x
  | succ n ih => rw [copy_next, distribute, unit, ih, copy_next]

/-- Two sided bounds on a real coordinate, expressed without an absolute value. -/
def Within (x r : F) : Prop := x ≤ r ∧ -x ≤ r

/-- R is the real residue, U the real coordinate of AP, M that of the Mellin
    transform. The pole hypothesis makes the imaginary cross term zero. -/
def AtPoint (n : Nat) (R M U E e p : F) : Prop :=
  R = -copies (1 : F) n ∧ E = U + -(M * R) ∧ Within E e ∧ Within U p

/-- Quantitative inequality before using the integrality gap. -/
theorem order_bound {n : Nat} {R M U E e p m : F}
    (point : AtPoint n R M U E e p) (lower : m ≤ M) :
    copies m n ≤ e + p := by
  have identity : E + -U = copies M n := by
    rw [point.2.1, point.1, negate, twice, projection, swap U, restore]
  apply trans (copy_mono lower n)
  rw [← identity]
  exact mono point.2.2.1.1 point.2.2.2.2

/-- A nonzero integer order would consume at least one full lower bound. -/
theorem clearance {n : Nat} {R M U E e p m : F}
    (point : AtPoint n R M U E e p) (pos : 0 < m) (lower : m ≤ M)
    (margin : e + p < m) : n = 0 := by
  cases n with
  | zero => rfl
  | succ k =>
    have h := mono (copies_positive pos k) (refl m)
    rw [neutral] at h
    exact False.elim (conflict margin (trans h (order_bound point lower)))

theorem neg_small {x : F} (p : 0 ≤ x) : -x ≤ x := by
  have h := mono p (refl (-x))
  rw [neutral, inverse] at h
  exact trans h p

/-- For every nonnegative split, the boundary admits order one.
    Take M = e+p, U = -p, E = e and R = -1. -/
theorem sharp {e p : F} (he : 0 ≤ e) (hp : 0 ≤ p) :
    AtPoint 1 (-1) (e + p) (-p) e e p := by
  have one : copies (1 : F) 1 = 1 := neutral 1
  refine ⟨(congrArg Neg.neg one).symm, ?_, ⟨refl _, neg_small he⟩, neg_small hp, ?_⟩
  · rw [negate, twice, unit, swap (-p), restore]
  · rw [twice]
    exact refl _

end Projection

def threshold : Nat := 4294967296

/-- All larger amounts have a single representation. -/
def clip (x : Nat) : Nat := if x < threshold then x else threshold

theorem clip_below {x : Nat} (h : x < threshold) : clip x = x :=
  ite_eq_left h

theorem clip_above {x : Nat} (h : threshold ≤ x) : clip x = threshold :=
  ite_eq_right (Nat.not_lt_of_le h)

theorem clip_bound (x : Nat) : clip x ≤ threshold := by
  cases Nat.decLt x threshold with
  | isTrue h => rw [clip_below h]; exact Nat.le_of_lt h
  | isFalse h => rw [clip_above (Nat.le_of_not_gt h)]; exact Nat.le_refl _

theorem clip_shift (x y : Nat) : clip (clip x + y) = clip (x + y) := by
  cases Nat.decLt x threshold with
  | isTrue h => rw [clip_below h]
  | isFalse h =>
    have t := Nat.le_of_not_gt h
    rw [clip_above t, clip_above (Nat.le_add_right _ _),
      clip_above (Nat.le_trans t (Nat.le_add_right _ _))]

theorem clip_compare (b s : Nat) :
    clip b < clip s ↔ b < threshold ∧ b < s := by
  cases Nat.decLt b threshold with
  | isFalse h =>
    rw [clip_above (Nat.le_of_not_gt h)]
    exact ⟨fun k => False.elim (Nat.not_lt_of_le (clip_bound s) k),
      fun k => False.elim (h k.1)⟩
  | isTrue h =>
    rw [clip_below h]
    cases Nat.decLt s threshold with
    | isTrue l => rw [clip_below l]; exact ⟨fun k => ⟨h, k⟩, fun k => k.2⟩
    | isFalse l =>
      have t := Nat.le_of_not_gt l
      rw [clip_above t]
      exact ⟨fun k => ⟨k, Nat.lt_of_lt_of_le k t⟩, fun k => k.1⟩

/-- Compare the factors before multiplying. The top word is absorbing. -/
def push (s a b : UInt64) : UInt64 :=
  if s < 4294967296 then
    if a < 1 then s
    else if b < 1 then s
    else if a < 4294967296 then
      if b < 4294967296 then
        let z := s + a*b
        if z < 4294967296 then z else 4294967296
      else 4294967296
    else 4294967296
  else 4294967296

theorem scalar_equation (s a b : UInt64) :
    push s a b =
      if s < 4294967296 then
        if a < 1 then s
        else if b < 1 then s
        else if a < 4294967296 then
          if b < 4294967296 then
            let z := s + a*b
            if z < 4294967296 then z else 4294967296
          else 4294967296
        else 4294967296
      else 4294967296 := rfl

theorem fits {s a b : Nat} (hs : s < threshold) (ha : a < threshold) (hb : b < threshold) :
    s + a*b < 2^64 :=
  have mul : a*b ≤ threshold * 4294967295 :=
    Nat.mul_le_mul (Nat.le_of_lt ha) (Nat.le_of_lt_succ hb)
  show s + a*b < threshold + threshold * 4294967295 from
    Nat.add_lt_add_of_lt_of_le hs mul

theorem short_mod {n m : Nat} (h : n < m) : n % m = n := by
  cases n with
  | zero => rfl
  | succ k => exact ite_eq_right (Nat.not_le_of_lt h)

theorem fused_exact (s a b : UInt64) (hs : s.toNat < threshold)
    (ha : a.toNat < threshold) (hb : b.toNat < threshold) :
    (s + a*b).toNat = s.toNat + a.toNat*b.toNat := by
  have fit := fits hs ha hb
  have prod := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fit
  rw [UInt64.toNat_add, UInt64.toNat_mul, short_mod prod, short_mod fit]

theorem outside {a b : UInt64} (h : ¬ a < b) : b.toNat ≤ a.toNat :=
  Nat.le_of_not_gt fun k => h (UInt64.lt_iff_toNat_lt.mpr k)

theorem finish (w : UInt64) :
    (if w < 4294967296 then w else 4294967296).toNat = clip w.toNat := by
  cases UInt64.decLt w 4294967296 with
  | isTrue h => rw [ite_eq_left h, clip_below (UInt64.lt_iff_toNat_lt.mp h)]
  | isFalse h => rw [ite_eq_right h, clip_above (outside h)]; rfl

/-- The arithmetic is exact on every branch, including a zero paired
    with an arbitrarily large factor and a noncanonical initial word. -/
theorem push_exact (s a b : UInt64) :
    (push s a b).toNat = clip (s.toNat + a.toNat*b.toNat) := by
  rw [scalar_equation]
  cases UInt64.decLt s 4294967296 with
  | isFalse h =>
    rw [ite_eq_right h, clip_above (Nat.le_trans (outside h) (Nat.le_add_right _ _))]
    rfl
  | isTrue h =>
    have small : s.toNat < threshold := UInt64.lt_iff_toNat_lt.mp h
    rw [ite_eq_left h]
    cases UInt64.decLt a 1 with
    | isTrue z =>
      have e : a.toNat = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (UInt64.lt_iff_toNat_lt.mp z))
      rw [ite_eq_left z, e, Nat.zero_mul, Nat.add_zero, clip_below small]
    | isFalse az =>
      rw [ite_eq_right az]
      cases UInt64.decLt b 1 with
      | isTrue z =>
        have e : b.toNat = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (UInt64.lt_iff_toNat_lt.mp z))
        rw [ite_eq_left z, e, Nat.mul_zero, Nat.add_zero, clip_below small]
      | isFalse bz =>
        rw [ite_eq_right bz]
        cases UInt64.decLt a 4294967296 with
        | isFalse ha =>
          have l := Nat.le_trans (outside ha) (Nat.le_mul_of_pos_right _ (outside bz))
          rw [ite_eq_right ha, clip_above (Nat.le_trans l (Nat.le_add_left _ _))]
          rfl
        | isTrue ha =>
          rw [ite_eq_left ha]
          cases UInt64.decLt b 4294967296 with
          | isFalse hb =>
            have l := Nat.le_trans (outside hb) (Nat.le_mul_of_pos_left _ (outside az))
            rw [ite_eq_right hb, clip_above (Nat.le_trans l (Nat.le_add_left _ _))]
            rfl
          | isTrue hb =>
            rw [ite_eq_left hb]
            exact (finish _).trans (congrArg clip (fused_exact _ _ _ small
              (UInt64.lt_iff_toNat_lt.mp ha) (UInt64.lt_iff_toNat_lt.mp hb)))

/-- The clock is a natural prefix length. At time zero the seed is included. -/
def total {F : Type} [Add F] (s : F) (u : Nat → F) (n : Nat) : F :=
  Nat.rec s (fun i y => y + u i) n

theorem next {F : Type} [Add F] (s : F) (u : Nat → F) (i : Nat) :
    total s u (i+1) = total s u i + u i := rfl

theorem interval (s : Nat) (u : Nat → Nat) (i k : Nat) :
    total s u (i+k) = total s u i + total 0 (fun j => u (i+j)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, next, ih, Nat.add_assoc, next]

/-- Every block has the same additive balance even when its incoming
    state is already saturated. The true total itself need not fit a word. -/
theorem balance (s : Nat) (u : Nat → Nat) (i k : Nat) :
    clip (total s u (i+k)) =
      clip (clip (total s u i) + total 0 (fun j => u (i+j)) k) := by
  rw [interval, clip_shift]

def products (a b : Nat → UInt64) (i : Nat) : Nat := (a i).toNat * (b i).toNat

/-- One computation for every finite prefix. Normalize the seed at time zero. -/
noncomputable def run (s : UInt64) (a b : Nat → UInt64) (n : Nat) : UInt64 :=
  Nat.rec (push s 0 0) (fun i y => push y (a i) (b i)) n

theorem read_all (s : UInt64) (a b : Nat → UInt64) (n : Nat) :
    (run s a b n).toNat = clip (total s.toNat (products a b) n) := by
  induction n with
  | zero =>
    change (push s 0 0).toNat = clip s.toNat
    rw [push_exact]
    rfl
  | succ n ih =>
    change (push (run s a b n) (a n) (b n)).toNat = _
    rw [push_exact, ih, balance _ _ n 1]
    change _ = clip (clip _ + (0 + (a n).toNat * (b n).toNat))
    rw [Nat.zero_add]

def cost (e p t : UInt64) (c d : Nat → UInt64) (n : Nat) : Nat :=
  e.toNat + p.toNat + total t.toNat (products c d) n

/-- Both sides of the comparison can be streamed using the same update.
    The second state accumulates t plus the per-step error products. -/
noncomputable def charged (e p t : UInt64) (c d : Nat → UInt64) (n : Nat) : UInt64 :=
  push (push e p 1) (run t c d n) 1

theorem charged_exact (e p t : UInt64) (c d : Nat → UInt64) (n : Nat) :
    (charged e p t c d n).toNat = clip (cost e p t c d n) := by
  rw [charged, push_exact, push_exact, UInt64.toNat_one, Nat.mul_one, Nat.mul_one,
    read_all, clip_shift, Nat.add_comm, clip_shift, Nat.add_comm, cost]

/-- This equivalence includes oversized budgets. A failed comparison has
    no implication for a residue. -/
theorem comparison (s e p t : UInt64) (a b c d : Nat → UInt64) (n : Nat) :
    charged e p t c d n < run s a b n ↔
      cost e p t c d n < threshold ∧
        cost e p t c d n < total s.toNat (products a b) n := by
  apply Iff.trans UInt64.lt_iff_toNat_lt
  rw [charged_exact, read_all]
  exact clip_compare _ _

section Certification
variable {F : Type} [Zero F] [One F] [Add F] [Neg F] [Mul F] [LE F] [LT F] [Line F]
open Line

theorem regroup (a b c d : F) : a + b + (c + d) = a + c + (b + d) := by
  rw [← assoc, assoc a b, swap b c, ← assoc, assoc (a + c)]

/-- Propagate certified lower contributions and their error charges together.
    The actual contributions v may be signed. No relation at a later
    time or at another evaluation point is needed. -/
theorem aggregate (δ z : F) (s t : Nat) (u w : Nat → Nat) (v : Nat → F) (k : Nat)
    (start : copies δ s ≤ z + copies δ t)
    (localBound : ∀ i, i < k → copies δ (u i) ≤ v i + copies δ (w i)) :
    copies δ (total s u k) ≤ total z v k + copies δ (total t w k) := by
  induction k with
  | zero => exact start
  | succ k ih =>
    have prev := ih fun i lt => localBound i (Nat.lt_succ_of_lt lt)
    have h := mono prev (localBound k (Nat.lt_succ_self _))
    rw [regroup (total z v k)] at h
    rw [next, next, next, copy_add, copy_add]
    exact h

theorem margin_of_cost {δ M : F} (scale : 0 < δ) {e p t s : Nat}
    (lt : e + p + t < s) (cover : copies δ s ≤ M + copies δ t) :
    copies δ e + copies δ p < M := by
  have h := step (count_strict scale lt) cover
  rw [copy_add, copy_add] at h
  have r := shift (-(copies δ t)) h
  rw [restore, restore] at r
  exact r

theorem positive_of_gap {δ M : F} {e p : Nat} (scale : 0 < δ)
    (gap : copies δ e + copies δ p < M) : 0 < M := by
  rw [← copy_add] at gap
  have move := shift (-(copies δ (e+p))) gap
  rw [inverse] at move
  have h := mono (copies_positive scale (e+p)) (refl (-(copies δ (e+p))))
  rw [neutral, inverse] at h
  have right := mono (refl M) h
  rw [at_zero] at right
  exact step move right

/-- All samples, estimates, errors and the pole equation use the same
    coordinate and positive unit. A successful machine comparison forces
    the order to vanish. -/
theorem certified_order {δ z R M U E : F} {n k : Nat}
    (s e p t : UInt64) (a b c d : Nat → UInt64) (v : Nat → F)
    (scale : 0 < δ)
    (point : AtPoint n R M U E (copies δ e.toNat) (copies δ p.toNat))
    (start : copies δ s.toNat ≤ z + copies δ t.toNat)
    (pieces : ∀ i, i < k → copies δ (products a b i) ≤ v i + copies δ (products c d i))
    (lower : total z v k ≤ M)
    (hit : charged e p t c d k < run s a b k) : n = 0 := by
  have data := aggregate δ z s.toNat t.toNat (products a b) (products c d) v k start pieces
  have cover := trans data (mono lower (refl _))
  have spent := ((comparison s e p t a b c d k).mp hit).2
  have narrow := margin_of_cost scale spent cover
  exact clearance point (positive_of_gap scale narrow) (refl M) narrow

/-- The order result also clears the original signed residue. -/
theorem certified_residue {δ z R M U E : F} {n k : Nat}
    (s e p t : UInt64) (a b c d : Nat → UInt64) (v : Nat → F)
    (scale : 0 < δ)
    (point : AtPoint n R M U E (copies δ e.toNat) (copies δ p.toNat))
    (start : copies δ s.toNat ≤ z + copies δ t.toNat)
    (pieces : ∀ i, i < k → copies δ (products a b i) ≤ v i + copies δ (products c d i))
    (lower : total z v k ≤ M)
    (hit : charged e p t c d k < run s a b k) : R = 0 := by
  have zero := certified_order s e p t a b c d v scale point start pieces lower hit
  rw [point.1, zero]
  exact (neutral (-(0 : F))).symm.trans (inverse 0)

end Certification

/-- A concrete model for signed integer observations. Encode Re E as x-y
    and Re(AP) as u-v. Representatives need not be reduced. -/
def IntegerPoint (n M e p x y u v : Nat) : Prop :=
  x + v = y + u + n*M ∧ x ≤ y+e ∧ y ≤ x+e ∧ u ≤ v+p ∧ v ≤ u+p

theorem integer_bound {n M e p x y u v : Nat} (h : IntegerPoint n M e p x y u v) :
    n*M ≤ e+p := by
  have high := Nat.add_le_add h.2.1 h.2.2.2.2
  rw [h.1, ← Nat.add_assoc, Nat.add_assoc y e, Nat.add_comm e u,
    ← Nat.add_assoc, Nat.add_assoc (y+u)] at high
  exact Nat.le_of_not_gt (fun l => Nat.not_lt_of_le high (Nat.add_lt_add_left l _))

/-- The strict budget is necessary and sufficient for uniform integer
    clearance over all M at least m, including the case m = 0. -/
theorem integer_threshold (e p m : Nat) :
    e+p < m ↔ ∀ n M x y u v, m ≤ M → IntegerPoint n M e p x y u v → n = 0 := by
  constructor
  · intro gap n M x y u v bound point
    cases n with
    | zero => rfl
    | succ k =>
      have order := Nat.le_mul_of_pos_left M (Nat.succ_pos k)
      exact False.elim (Nat.not_lt_of_le (integer_bound point)
        (Nat.lt_of_lt_of_le gap (Nat.le_trans bound order)))
  · intro clear
    cases Nat.decLt (e+p) m with
    | isTrue l => exact l
    | isFalse h =>
      have bad : IntegerPoint 1 (e+p) e p e 0 0 p := by
        refine ⟨?_, ?_, Nat.zero_le _, Nat.zero_le _, ?_⟩
        · rw [Nat.one_mul, Nat.zero_add]
        · rw [Nat.zero_add]; exact Nat.le_refl _
        · rw [Nat.zero_add]; exact Nat.le_refl _
      exact False.elim (Nat.noConfusion (clear 1 (e+p) e 0 0 p (Nat.le_of_not_gt h) bad))

/-- A fixed data-independent guarantee. Only the lower sum s and its
    charged error t are known, not M or the signed representatives. -/
def Uniform (e p t s : Nat) : Prop :=
  ∀ n M x y u v, s ≤ M + t → IntegerPoint n M e p x y u v → n = 0

/-- Including the entire tail charge, there is no weaker uniform test.
    If the margin fails, M = e+p and order one still fit the observations. -/
theorem sharp_budget (e p t s : Nat) : e+p+t < s ↔ Uniform e p t s := by
  constructor
  · intro l n M x y u v cover point
    have net := Nat.lt_of_lt_of_le l cover
    have enough : e+p < M := by
      cases Nat.decLt (e+p) M with
      | isTrue h => exact h
      | isFalse h =>
        exact False.elim (Nat.not_lt_of_le (Nat.add_le_add_right (Nat.le_of_not_gt h) t) net)
    exact (integer_threshold _ _ _).mp enough n M x y u v (Nat.le_refl _) point
  · intro cert
    cases Nat.decLt (e+p+t) s with
    | isTrue h => exact h
    | isFalse h =>
      have bad : e+p < e+p := by
        apply (integer_threshold e p (e+p)).mpr
        intro n M x y u v big point
        exact cert n M x y u v (Nat.le_trans (Nat.le_of_not_gt h)
          (Nat.add_le_add_right big t)) point
      exact False.elim (Nat.lt_irrefl _ bad)

/-- The only extra obstruction for a word is an oversized charged budget. -/
theorem exact_alarm (s e p t : UInt64) (a b c d : Nat → UInt64) (k : Nat) :
    charged e p t c d k < run s a b k ↔
      cost e p t c d k < threshold ∧
        Uniform e.toNat p.toNat (total t.toNat (products c d) k)
          (total s.toNat (products a b) k) := by
  apply Iff.trans (comparison s e p t a b c d k)
  exact ⟨fun h => ⟨h.1, (sharp_budget _ _ _ _).mp h.2⟩,
    fun h => ⟨h.1, (sharp_budget _ _ _ _).mpr h.2⟩⟩

/-- Direct integer certificate, with no algebra or order instances supplied
    by the caller. All amounts use a common unit. -/
theorem integer_alarm {n M x y u v k : Nat} (s e p t : UInt64) (a b c d : Nat → UInt64)
    (point : IntegerPoint n M e.toNat p.toNat x y u v)
    (cover : total s.toNat (products a b) k ≤ M + total t.toNat (products c d) k)
    (hit : charged e p t c d k < run s a b k) : n = 0 :=
  ((exact_alarm s e p t a b c d k).mp hit).2 n M x y u v cover point

theorem reached (x : Nat) : threshold ≤ x ↔ clip x = threshold := by
  refine ⟨clip_above, fun hit => ?_⟩
  cases Nat.decLt x threshold with
  | isTrue l => exact False.elim (Nat.ne_of_lt l ((clip_below l).symm.trans hit))
  | isFalse h => exact Nat.le_of_not_gt h

/-- This answers the saturation question at the end of any prefix. -/
theorem threshold_test (s : UInt64) (a b : Nat → UInt64) (i : Nat) :
    (run s a b i).toNat = threshold ↔ threshold ≤ total s.toNat (products a b) i := by
  rw [read_all]
  exact (reached _).symm

theorem permanent (s : UInt64) (a b : Nat → UInt64) (i k : Nat)
    (sat : (run s a b i).toNat = threshold) : (run s a b (i+k)).toNat = threshold := by
  apply (threshold_test _ _ _ _).mpr
  rw [interval]
  exact Nat.le_trans ((threshold_test _ _ _ _).mp sat) (Nat.le_add_right _ _)

/-- Reverse accounting before saturation, for any known block length and
    its increments. In particular k = 1 gives the last exact addition. -/
theorem recover_block (s : UInt64) (a b : Nat → UInt64) (i k : Nat)
    (live : (run s a b (i+k)).toNat < threshold) :
    (run s a b i).toNat + total 0 (fun j => products a b (i+j)) k =
      (run s a b (i+k)).toNat := by
  rw [read_all, balance] at live
  rw [read_all, read_all, balance]
  generalize clip (total s.toNat (products a b) i) + total 0 (fun j => products a b (i+j)) k = x at *
  cases Nat.decLt x threshold with
  | isTrue l => exact (clip_below l).symm
  | isFalse h =>
    rw [clip_above (Nat.le_of_not_gt h)] at live
    exact False.elim (Nat.lt_irrefl _ live)

end Mellin
