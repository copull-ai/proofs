set_option genInjectivity false
-- SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
-- SPDX-FileCopyrightText: 2026 Natsuki Yamaguchi

-- Bilateral projection, paired rounding and closed-shell bounds for reflected factors.

namespace Reflected

-- The identities also hold in positive characteristic. No division is used.
class Laws (R : Type u) [Zero R] [One R] [Add R] [Neg R] [Mul R] : Prop where
  assoc (a b c : R) : a + b + c = a + (b + c)
  swap (a b : R) : a + b = b + a
  zero (a : R) : a + 0 = a
  cancel (a : R) : a + -a = 0
  group (a b c : R) : a * b * c = a * (b * c)
  flip (a b : R) : a * b = b * a
  dist (a b c : R) : a * (b + c) = a * b + a * c
  unit (a : R) : a * 1 = a
  nil (a : R) : a * 0 = 0
  sign (a b : R) : a * -b = -(a * b)

open Laws

variable {R : Type u} [Zero R] [One R] [Add R] [Neg R] [Mul R] [Laws R]

private theorem leftZero (a : R) : 0 + a = a := (swap _ _).trans (zero a)
private theorem leftUnit (a : R) : 1 * a = a := (Laws.flip _ _).trans (unit a)

private theorem shuffle (a b c d : R) : a + b + (c + d) = a + c + (b + d) := by
  rw [assoc, ← assoc b, swap b c, assoc c b, ← assoc]

private theorem refund (a b : R) : a + b + -b = a := by rw [assoc, cancel, zero]

private theorem inverse (a b : R) (h : a + b = 0) : b = -a := by
  rw [← refund b a, swap b a, h, leftZero]

private theorem negZero : -(0 : R) = 0 := (inverse 0 0 (zero _)).symm

private theorem reverseSign (a : R) : - -a = a := (inverse (-a) a ((swap _ _).trans (cancel _))).symm

private theorem negSum (a b : R) : -(a + b) = -a + -b := by
  symm
  apply inverse
  rw [shuffle, cancel, cancel, zero]

private theorem spread (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [Laws.flip, dist, Laws.flip c a, Laws.flip c b]

private theorem leftSign (a b : R) : -a * b = -(a * b) := by rw [Laws.flip, sign, Laws.flip b]

private theorem exchange (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← group, Laws.flip a b, group]

private theorem regroup (a b c d : R) : a * b * (c * d) = a * c * (b * d) := by
  rw [group, exchange b, ← group]

def twice (a : R) := a + a
def four (a : R) := twice (twice a)

private theorem twiceSum (a b : R) : twice (a + b) = twice a + twice b := shuffle a b a b

private theorem twiceScale (a b : R) : twice a * b = twice (a * b) := spread a a b

private theorem twiceNeg (a : R) : twice (-a) = -twice a := (negSum _ _).symm

variable {I : Type v}

def total (xs : List I) (f : I → R) : R :=
  match xs with
  | [] => 0
  | i :: tail => f i + total tail f

omit [One R] [Neg R] [Mul R] [Laws R] in
private theorem byPoint (xs : List I) {f g : I → R} (h : ∀ i, f i = g i) :
    total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change f i + total xs f = g i + total xs g
    rw [h, ih]

private theorem totalSum (xs : List I) (f g : I → R) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => exact (zero 0).symm
  | cons i xs ih =>
    change f i + g i + total xs _ = f i + total xs f + (g i + total xs g)
    rw [ih, shuffle]

private theorem totalScale (xs : List I) (a : R) (f : I → R) :
    total xs (fun i => a * f i) = a * total xs f := by
  induction xs with
  | nil => exact (nil a).symm
  | cons i xs ih =>
    change a * f i + total xs _ = a * (f i + total xs f)
    rw [ih, dist]

private theorem totalNeg (xs : List I) (f : I → R) :
    total xs (fun i => -f i) = -total xs f := by
  induction xs with
  | nil => exact negZero.symm
  | cons i xs ih =>
    change -f i + total xs _ = -(f i + total xs f)
    rw [ih, negSum]

def dot (xs : List I) (u f : I → R) := total xs (fun i => u i * f i)

def centre (xs : List I) (u f : I → R) (i : I) := dot xs u u * f i + -(u i * dot xs u f)

-- Apply the same unnormalised projection first to rows and then to columns.
def project (xs : List I) (u : I → R) (m : I → I → R) (i j : I) :=
  centre xs u (fun k => centre xs u (m k) j) i

private theorem dotSum (xs : List I) (u f g : I → R) :
    dot xs u (fun i => f i + g i) = dot xs u f + dot xs u g := by
  unfold dot
  rw [← totalSum]
  exact byPoint xs (fun i => dist _ _ _)

private theorem dotScale (xs : List I) (u f : I → R) (a : R) :
    dot xs u (fun i => a * f i) = a * dot xs u f := by
  unfold dot
  rw [← totalScale]
  exact byPoint xs (fun i => exchange _ _ _)

private theorem dotNeg (xs : List I) (u f : I → R) :
    dot xs u (fun i => -f i) = -dot xs u f := by
  unfold dot
  rw [← totalNeg]
  exact byPoint xs (fun i => sign _ _)

private theorem centreSum (xs : List I) (u f g : I → R) (i : I) :
    centre xs u (fun k => f k + g k) i = centre xs u f i + centre xs u g i := by
  unfold centre
  rw [dotSum, dist, dist, negSum, shuffle]

private theorem centreScale (xs : List I) (u f : I → R) (a : R) (i : I) :
    centre xs u (fun k => a * f k) i = a * centre xs u f i := by
  unfold centre
  rw [dotScale, exchange _ a, exchange _ a, dist a, sign]

private theorem centreSelf (xs : List I) (u : I → R) (i : I) : centre xs u u i = 0 := by
  unfold centre
  rw [Laws.flip, cancel]

-- Here n = uᵀu. The last contraction is uᵀ M u.
theorem projectionFormula (xs : List I) (u : I → R) (m : I → I → R) (i j : I) :
    let n := dot xs u u
    project xs u m i j =
      (n * n * m i j + -(n * (u j * dot xs u (m i)))) +
      (-(n * (u i * dot xs u (fun k => m k j))) +
        u i * u j * dot xs u (fun k => dot xs u (m k))) := by
  dsimp only
  unfold project centre
  rw [dotSum, dotNeg, dotScale, dotScale, dist, sign, dist, sign, negSum, reverseSign,
      group, exchange (u i) (dot xs u u), group]

theorem numberShiftInvisible (xs : List I) (u x : I → R) (m : I → I → R) (i j : I) :
    project xs u (fun a b => m a b + (x a * u b + u a * x b)) i j = project xs u m i j := by
  have row (a : I) :
      centre xs u (fun b => m a b + (x a * u b + u a * x b)) j =
        centre xs u (m a) j + centre xs u x j * u a := by
    rw [centreSum, centreSum, centreScale, centreScale, centreSelf, nil, leftZero, Laws.flip (u a)]
  have replace (f g : I → R) (h : ∀ a, f a = g a) : centre xs u f i = centre xs u g i := by
    have d : dot xs u f = dot xs u g := byPoint xs (fun a => congrArg (fun t => u a * t) (h a))
    unfold centre
    rw [d, h]
  unfold project
  refine Eq.trans (replace _ (fun a => centre xs u (m a) j + centre xs u x j * u a) row) ?_
  rw [centreSum, centreScale, centreSelf, nil, zero]

def first (c s a b : R) := c * a + s * b
def second (c s a b : R) := c * b + -(s * a)

private theorem recover (c s a b : R) (unitary : c * c + s * s = 1) :
    s * first c s a b + c * second c s a b = b := by
  unfold first second
  rw [dist, dist, sign, exchange s c, swap _ (-(c * (s * a))), shuffle, cancel,
    leftZero, swap, ← group, ← group s, ← spread, unitary, leftUnit]

private theorem recoverFirst (c s a b : R) (unitary : c * c + s * s = 1) :
    c * first c s a b + -(s * second c s a b) = a := by
  unfold first second
  rw [dist, dist, sign, negSum, reverseSign, exchange c s, swap (-(s * (c * b))),
    shuffle, cancel, zero, ← group, ← group s, ← spread, unitary, leftUnit]

private theorem rotateGram (c s a b x y : R) (unitary : c * c + s * s = 1) :
    first c s a b * first c s x y + second c s a b * second c s x y = a * x + b * y := by
  have splitPair (u v : R) :
      u * first c s x y + v * second c s x y =
      (c * u + -(s * v)) * x + (s * u + c * v) * y := by
    unfold first second
    rw [dist, dist, sign, exchange u c, exchange u s, exchange v c, exchange v s,
      swap (c * (v * y)), shuffle, spread, spread, leftSign, group, group, group, group]
  rw [splitPair, recoverFirst _ _ _ _ unitary, recover _ _ _ _ unitary]

private theorem corrected (c s a b e : R) :
    s * (first c s a b + e) = first c s (s * a) (s * b + e) := by
  unfold first
  rw [dist, dist, exchange s c, dist s (s * b), assoc]

private theorem companion (c s a b e : R) :
    s * second c s a b + c * e = second c s (s * a) (s * b + e) := by
  unfold second
  rw [dist, sign, exchange s c, dist c, assoc, swap (-(s * (s * a))), ← assoc]

-- The two numerators are just the rotation of sA and sB+E.
-- Entry i has coordinates a,b,e and entry j has coordinates x,y,f.
theorem compensatedGram (c s a b e x y f : R) (unitary : c * c + s * s = 1) :
    s * (first c s a b + e) * (s * (first c s x y + f)) +
    (s * second c s a b + c * e) * (s * second c s x y + c * f) =
    s * s * (a * x + b * y) + (s * (b * f + e * y) + e * f) := by
  rw [corrected, corrected, companion, companion, rotateGram _ _ _ _ _ _ unitary,
    spread (s * b), dist (s * b), dist e, regroup, regroup s b, exchange e s,
    group s b, assoc (s * s * (b * y)), ← assoc (s * (b * f)),
    ← dist s (b * f), ← assoc, ← dist (s * s)]

-- Take c=3/5, s=4/5, A=1, B=0 and E=1/5. In units of 1/25
-- an unchanged second row leaves a cross term of six.
theorem uncompensatedExample :
    let x := first (3 : Int) 4 1 0
    let y := second (3 : Int) 4 1 0
    (x + 1) * (x + 1) + y * y = x * x + y * y + 1 + 6 := by rfl

-- Work in the commutative algebra generated by a single observable d.
-- z denotes the inactive mass times the identity. Both halves use
-- the same label, so reversing one active sign changes the diagonal.
def positive (z d : R) := twice ((z + -d) * (z + -d)) + -1

def negative (z d : R) := twice ((z + -d) * (z + d)) + -(twice z + -1)

theorem negativeEven (z d : R) : negative z (-d) = negative z d := by
  unfold negative
  rw [reverseSign, Laws.flip]

theorem reflectedPair (z d : R) :
    positive z d + negative z d = (four (z * z) + -twice z) + -four (z * d) := by
  have join : z + -d + (z + d) = twice z := by
    rw [shuffle, swap (-d), cancel, zero]
    rfl
  have offset : -(1 : R) + -(twice z + -1) = -twice z := by
    rw [← negSum, ← assoc, swap (1 : R), refund]
  unfold positive negative
  rw [shuffle, offset, ← twiceSum, ← dist, join]
  unfold four
  rw [Laws.flip, twiceScale, dist, sign, twiceSum, twiceSum, twiceNeg, twiceNeg,
      assoc, swap (-(twice (twice (z * d)))), ← assoc]

theorem balancedPair (z d : R) (half : z + z = 1) :
    positive z d + negative z d = -twice d := by
  have reduce (x : R) : twice (z * x) = x := by
    rw [← twiceScale]
    change (z + z) * x = x
    rw [half, leftUnit]
  rw [reflectedPair]
  unfold four
  rw [reduce, reduce d, cancel, leftZero]

structure Row (R : Type u) where
  label : Nat
  mass : R
  inactive : R
  reversed : Bool

def response (r : Row R) (d : R) :=
  bif r.reversed then negative r.inactive d else positive r.inactive d

-- The two states have opposite centred first moments. Any common
-- second-moment correction disappears before taking the half-difference.
def oddPart (r : Row R) (d : R) :=
  bif r.reversed then 0 else four (r.inactive * d)

theorem branchContrast (r : Row R) (d q : R) :
    (response r (-d) + q) + -(response r d + q) = twice (oddPart r d) := by
  have remove (x y b : R) : (x + b) + -(y + b) = x + -y := by
    rw [negSum, shuffle, cancel, zero]
  rw [remove]
  unfold response oddPart
  cases r.reversed
  · change positive r.inactive (-d) + -positive r.inactive d =
      twice (four (r.inactive * d))
    let z := r.inactive
    rw [← remove _ _ (negative z d)]
    have hi := reflectedPair z (-d)
    rw [negativeEven, sign, show ∀ a : R, four (-a) = -four a from
      fun a => (congrArg twice (twiceNeg a)).trans (twiceNeg _), reverseSign] at hi
    rw [hi, reflectedPair, negSum, reverseSign, shuffle, cancel, leftZero]
    rfl
  · change negative r.inactive (-d) + -negative r.inactive d = twice 0
    rw [negativeEven, cancel]
    exact (zero 0).symm

class Ordered (R : Type u) [Zero R] [Add R] [Mul R] [LE R] : Prop where
  refl (x : R) : x ≤ x
  trans {x y z : R} : x ≤ y → y ≤ z → x ≤ z
  add {x y b c : R} : x ≤ y → b ≤ c → x + b ≤ y + c
  scale {a b c : R} : 0 ≤ a → b ≤ c → a * b ≤ a * c
  halve {x y : R} : x + x ≤ y + y → x ≤ y

def capacity (r : Row R) := r.mass * oddPart r (1 + -r.inactive)

def budget (rows : List (Row R)) (linear : R) := linear + total rows capacity

def contrast (rows : List (Row R)) (linear d₀ : R) (d : Row R → R) :=
  linear * d₀ + total rows (fun r => r.mass * oddPart r (d r))

-- Each common correction q may include a nonzero variance. The test only
-- needs the same correction on the two complementary closed shells.
def shellValue (rows : List (Row R)) (linear t : R) (d q : Row R → R) :=
  linear * t + total rows (fun r => r.mass * (response r (d r) + q r))

private theorem totalTwice {I : Type v} (xs : List I) (f : I → R) :
    total xs (fun i => twice (f i)) = twice (total xs f) := totalSum xs f f

theorem shellDifference (rows : List (Row R)) (linear t : R) (d q : Row R → R) :
    shellValue rows linear t (fun r => -d r) q + -shellValue rows linear (-t) d q =
      twice (contrast rows linear t d) := by
  unfold shellValue contrast
  rw [negSum, sign linear, reverseSign, shuffle, twiceSum, ← totalNeg, ← totalSum, ← totalTwice]
  apply congrArg (fun x => twice (linear * t) + x)
  apply byPoint
  intro r
  rw [← sign, ← dist, branchContrast, Laws.flip, twiceScale, Laws.flip (oddPart r (d r))]

section Estimates

variable [LE R] [Ordered R]

omit [Laws R] in
private theorem boundedRow (r : Row R) (d : R) (p : 0 ≤ r.mass) (z : 0 ≤ r.inactive)
    (test : d ≤ 1 + -r.inactive) : r.mass * oddPart r d ≤ capacity r := by
  apply Ordered.scale p
  unfold oddPart
  cases r.reversed
  · have h := Ordered.scale z test
    have k := Ordered.add h h
    exact Ordered.add k k
  · exact Ordered.refl _

omit [Laws R] in
private theorem boundedTable (rows : List (Row R)) (d : Row R → R)
    (valid : ∀ r, r ∈ rows → 0 ≤ r.mass ∧ 0 ≤ r.inactive ∧ d r ≤ 1 + -r.inactive) :
    total rows (fun r => r.mass * oddPart r (d r)) ≤ total rows capacity := by
  induction rows with
  | nil => exact Ordered.refl _
  | cons r rs ih =>
    have h := valid r (.head _)
    exact Ordered.add (boundedRow r (d r) h.1 h.2.1 h.2.2)
      (ih (fun t ht => valid t (.tail _ ht)))

-- Equal weights on the two one-sided tests eliminate the common centre.
theorem twoStateBound (e centre h l limit δ : R)
    (gap : h + -l ≤ twice limit)
    (high : e + centre ≤ h + δ) (low : e + -centre ≤ -l + δ) : e + -δ ≤ limit := by
  have pair := Ordered.add high low
  rw [shuffle e, cancel, zero, shuffle] at pair
  have up := Ordered.add gap (Ordered.refl (δ + δ))
  unfold twice at up
  rw [shuffle limit limit] at up
  have cut := Ordered.add (Ordered.halve (Ordered.trans pair up)) (Ordered.refl (-δ))
  rw [refund] at cut
  exact cut

theorem closedShellDual (rows : List (Row R)) (linear d₀ : R) (d q : Row R → R)
    (α e centre δ : R) (scale : 0 ≤ α) (mass : 0 ≤ linear) (test : d₀ ≤ 1)
    (valid : ∀ r, r ∈ rows → 0 ≤ r.mass ∧ 0 ≤ r.inactive ∧ d r ≤ 1 + -r.inactive)
    (high : e + centre ≤ α * shellValue rows linear d₀ (fun r => -d r) q + δ)
    (low : e + -centre ≤ -(α * shellValue rows linear (-d₀) d q) + δ) :
    e + -δ ≤ α * budget rows linear := by
  have h := Ordered.scale mass test
  rw [unit] at h
  have pay := Ordered.scale scale (Ordered.add h (boundedTable rows d valid))
  refine twoStateBound _ _ _ _ _ _ ?_ high low
  rw [← sign, ← dist, shellDifference, Laws.flip α, twiceScale, Laws.flip _ α]
  exact Ordered.add pay pay

end Estimates

-- One base-digit operation. The three factors need not share a radix.
def chargeWord (previous outer inactive active : UInt64) : UInt64 :=
  previous + 2 * (2 * (outer * (inactive * active)))

theorem wordResidues (w p z a : UInt64) :
    (chargeWord w p z a).toNat =
      (w.toNat + 2 * ((2 * ((p.toNat * ((z.toNat * a.toNat) % 2^64)) % 2^64)) % 2^64) % 2^64) % 2^64 := by
  rw [chargeWord, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mul, UInt64.toNat_mul, UInt64.toNat_mul]
  rfl

private theorem readSmall (k : Nat) (bound : k < 2 ^ 64) : k % 2 ^ 64 = k := by
  cases k with
  | zero => rfl
  | succ k =>
    change (if 2 ^ 64 ≤ k + 1 then Nat.modCore (k + 1) (2 ^ 64) else k + 1) = k + 1
    split
    · exact False.elim (Nat.not_le_of_gt bound (by assumption))
    · rfl

theorem wordExact (w p z a : UInt64)
    (inner : z.toNat * a.toNat < 2^64)
    (weighted : p.toNat * (z.toNat * a.toNat) < 2^64)
    (bound : w.toNat + 2 * (2 * (p.toNat * (z.toNat * a.toNat))) < 2^64) :
    (chargeWord w p z a).toNat = w.toNat + 2 * (2 * (p.toNat * (z.toNat * a.toNat))) := by
  have term := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) bound
  have pair := term
  rw [Nat.two_mul] at pair
  have lower := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) pair
  rw [wordResidues, readSmall _ inner, readSmall _ weighted, readSmall _ lower,
      readSmall _ term, readSmall _ bound]

-- An additive readout sets the unit of a digit position. The chosen digit
-- bounds allow a previous value below 2^60 and three digits below 2^16.
omit [One R] [Zero R] [Neg R] [Mul R] [Laws R] in
theorem digitCharge (read : Nat → R) (add : ∀ i j, read (i + j) = read i + read j)
    (w p z a : UInt64) (hw : w.toNat < 2^60) (hp : p.toNat < 2^16)
    (hz : z.toNat < 2^16) (ha : a.toNat < 2^16) :
    read (chargeWord w p z a).toNat = read w.toNat + four (read (p.toNat * (z.toNat * a.toNat))) := by
  have le (x n : Nat) (h : x < n) : x ≤ n := Nat.le_of_lt h
  have small := Nat.mul_le_mul (le _ _ hz) (le _ _ ha)
  have weighted := Nat.mul_le_mul (le _ _ hp) small
  have term := Nat.mul_le_mul (Nat.le_refl 2) (Nat.mul_le_mul (Nat.le_refl 2) weighted)
  have last := Nat.add_le_add (le _ _ hw) term
  rw [wordExact w p z a (Nat.lt_of_le_of_lt small (by decide))
      (Nat.lt_of_le_of_lt weighted (by decide)) (Nat.lt_of_le_of_lt last (by decide)), add]
  rw [Nat.two_mul, Nat.two_mul, add, add]
  rfl
-- The value of a digit includes its place and the denominator of its table.
structure Digit (R : Type u) where
  word : UInt64
  place : R
  fits : word.toNat < 2^16

structure Reading (R : Type u) [Add R] [Mul R] where
  val : Nat → R
  add (i j : Nat) : val (i + j) = val i + val j
  mul (i j : Nat) : val (i * j) = val i * val j

def amount (v : Reading R) (x : Digit R) := x.place * v.val x.word.toNat

def partialCharge (v : Reading R) (p z a : Digit R) :=
  p.place * (z.place * a.place) * v.val (chargeWord 0 p.word z.word a.word).toNat

private theorem scaleFour (x y : R) : x * four y = four (x * y) := by
  unfold four
  rw [Laws.flip, twiceScale, twiceScale, Laws.flip y]

private theorem single (v : Reading R) (p z a : Digit R) :
    partialCharge v p z a = four (amount v p * (amount v z * amount v a)) := by
  have stop : v.val 0 = 0 := by
    have hh := v.add 0 0
    change v.val 0 = v.val 0 + v.val 0 at hh
    have drop := congrArg (fun x => x + -v.val 0) hh
    change v.val 0 + -v.val 0 = v.val 0 + v.val 0 + -v.val 0 at drop
    rw [cancel, refund] at drop
    exact drop.symm
  unfold partialCharge amount
  rw [digitCharge v.val v.add 0 _ _ _ (by decide) p.fits z.fits a.fits]
  change _ * (v.val 0 + _) = _
  rw [stop, leftZero, scaleFour, v.mul, v.mul, regroup p.place, regroup z.place]

private theorem distribute (xs : List (Digit R)) (f : Digit R → R) (b : R) :
    total xs (fun x => four (f x * b)) = four (total xs f * b) := by
  unfold four
  rw [totalTwice, totalTwice, Laws.flip (total xs f), ← totalScale]
  exact congrArg (fun y => twice (twice y)) (byPoint xs (fun x => Laws.flip _ _))

def convolution (v : Reading R) (ps zs as' : List (Digit R)) :=
  total ps (fun p => total zs (fun z => total as' (fun a => partialCharge v p z a)))

theorem convolutionExact (v : Reading R) (ps zs as' : List (Digit R)) :
    convolution v ps zs as' =
      four (total ps (amount v) * (total zs (amount v) * total as' (amount v))) := by
  unfold convolution
  rw [← distribute]
  apply byPoint
  intro p
  rw [Laws.flip (amount v p), group, ← distribute]
  apply byPoint
  intro z
  rw [Laws.flip (amount v z), group, ← distribute]
  apply byPoint
  intro a
  rw [single, Laws.flip (amount v p), Laws.flip (amount v z), group, Laws.flip (amount v z)]

structure Expansion (v : Reading R) where
  row : Row R
  outer : List (Digit R)
  idle : List (Digit R)
  live : List (Digit R)
  mass : total outer (amount v) = row.mass
  inactive : total idle (amount v) = row.inactive
  active : total live (amount v) = 1 + -row.inactive

def price (v : Reading R) (x : Expansion v) :=
  bif x.row.reversed then 0 else convolution v x.outer x.idle x.live

private theorem priceExact (v : Reading R) (x : Expansion v) :
    price v x = capacity x.row := by
  unfold price capacity oddPart
  rw [convolutionExact, x.mass, x.inactive, x.active]
  cases x.row.reversed
  · change four (x.row.mass * _) = x.row.mass * four _
    rw [scaleFour]
  · exact (nil x.row.mass).symm

-- The aggregate lives in R, even when it needs more than one word.
theorem decodedDual [LE R] [Ordered R]
    (v : Reading R) (table : List (Expansion v))
    (linear d₀ : R) (d q : Row R → R) (α e centre δ : R)
    (scale : 0 ≤ α) (mass : 0 ≤ linear) (test : d₀ ≤ 1) :
    let rows := table.map Expansion.row
    (∀ r, r ∈ rows → 0 ≤ r.mass ∧ 0 ≤ r.inactive ∧ d r ≤ 1 + -r.inactive) →
    e + centre ≤ α * shellValue rows linear d₀ (fun r => -d r) q + δ →
    e + -centre ≤ -(α * shellValue rows linear (-d₀) d q) + δ →
    e + -δ ≤ α * (linear + total table (price v)) := by
  have eq (xs : List (Expansion v)) :
      total xs (price v) = total (xs.map Expansion.row) capacity := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change price v x + total xs _ = capacity x.row + total (xs.map Expansion.row) _
      rw [priceExact, ih]
  intro rows valid high low
  rw [eq]
  exact closedShellDual rows linear d₀ d q α e centre δ scale mass test valid high low

end Reflected
