set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

namespace Reading

theorem noWrap {x n : Nat} (h : x < n) : x % n = x := by
  cases x with
  | zero => rfl
  | succ x =>
    change (if n ≤ x + 1 then _ else _) = _
    split
    next k => exact False.elim (Nat.not_le_of_gt h k)
    next => rfl

def Fits (w : UInt32) (v b : Nat) : Prop := w.toNat = v ∧ v ≤ b

theorem byte (w : UInt8) : Fits w.toUInt32 w.toNat 255 :=
  ⟨rfl, Nat.le_of_lt_succ (UInt8.toNat_lt w)⟩

theorem sum {a b : UInt32} {x y m n : Nat}
    (h : Fits a x m) (k : Fits b y n) (room : m + n < 4294967296) :
    Fits (a+b) (x+y) (m+n) :=
  have bound := Nat.add_le_add h.right k.right
  have eval : (a+b).toNat = (a.toNat + b.toNat) % 4294967296 := rfl
  ⟨by rw [eval, h.left, k.left, noWrap (Nat.lt_of_le_of_lt bound room)], bound⟩

theorem times {a b : UInt32} {x y m n : Nat}
    (h : Fits a x m) (k : Fits b y n) (room : m * n < 4294967296) :
    Fits (a*b) (x*y) (m*n) :=
  have bound := Nat.mul_le_mul h.right k.right
  have eval : (a*b).toNat = (a.toNat * b.toNat) % 4294967296 := rfl
  ⟨by rw [eval, h.left, k.left, noWrap (Nat.lt_of_le_of_lt bound room)], bound⟩

end Reading

namespace ModalHeat

theorem squareBalance {R : Type} [Add R] [Mul R]
    (assoc : ∀ a b c : R, (a+b)+c = a+(b+c))
    (comm : ∀ a b : R, a*b = b*a)
    (dist : ∀ a b c : R, a*(b+c) = a*b+a*c)
    (a b d : R) (step : a+d=b) : a*a + d*(a+b) = b*b := by
  rw [dist, ← assoc, comm d a, ← dist, step, comm a b, comm d b, ← dist, step]

def cap {R : Type} [LE R] [DecidableLE R] (x c : R) : R :=
  if x ≤ c then x else c

def mode {R : Type} [LE R] [DecidableLE R] (x : R) (c : Nat → R) : Nat → R
  | 0 => x
  | n+1 => cap (mode x c n) (c n)

theorem advance {R : Type} [LE R] [DecidableLE R] (x : R) (c : Nat → R) (n : Nat) :
    mode x c (n+1) = cap (mode x c n) (c n) := rfl

theorem falls (x c : Nat) : cap x c ≤ x ∧ cap x c ≤ c :=
  Decidable.byCases (p := x ≤ c)
    (fun h => by rw [cap, ite_eq_left h]; exact ⟨Nat.le_refl _, h⟩)
    (fun h => by rw [cap, ite_eq_right h]; exact ⟨Nat.le_of_not_ge h, Nat.le_refl _⟩)

theorem below (x : Nat) (c : Nat → Nat) (n : Nat) : mode x c n ≤ x :=
  Nat.rec (motive := fun i => mode x c i ≤ x) (Nat.le_refl _)
    (fun i h => Nat.le_trans (falls (mode x c i) (c i)).left h) n

theorem unchanged (x : Nat) (c : Nat → Nat) (n : Nat) :
    mode x c n = x ↔ ∀ i, i < n → x ≤ c i := by
  induction n with
  | zero => exact ⟨fun _ i h => False.elim (Nat.not_lt_zero i h), fun _ => rfl⟩
  | succ n ih =>
    rw [advance]
    have f := falls (mode x c n) (c n)
    constructor
    · intro same i hi
      have prior : mode x c n = x :=
        Nat.le_antisymm (below x c n) (Nat.le_trans (Nat.le_of_eq same.symm) f.left)
      exact Or.elim (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi))
        (fun e => by rw [e]; exact Nat.le_trans (Nat.le_of_eq same.symm) f.right)
        (ih.mp prior i)
    · intro h
      rw [ih.mpr (fun i hi => h i (Nat.le_succ_of_le hi)), cap, ite_eq_left (h n (Nat.lt_succ_self n))]

theorem remove (x d : Nat) : x + d - d = x := by
  induction d with
  | zero => rfl
  | succ d ih => exact (Nat.succ_sub_succ_eq_sub ..).trans ih

theorem restore {x y : Nat} (h : y ≤ x) : y + (x-y) = x := by
  obtain ⟨d,e⟩ := Nat.le.dest h
  rw [← e, Nat.add_comm y d, remove, Nat.add_comm]

def loss (x : Nat) (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let b := mode x c n
    let a := mode x c (n+1)
    (b-a)*(a+b) + loss x c n

theorem modeBalance (x : Nat) (c : Nat → Nat) (n : Nat) :
    mode x c n * mode x c n + loss x c n = x*x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let a := mode x c (n+1)
    let b := mode x c n
    have h : a ≤ b := (falls b (c n)).left
    change a*a + ((b-a)*(a+b) + loss x c n) = _
    rw [← Nat.add_assoc, squareBalance Nat.add_assoc Nat.mul_comm Nat.mul_add a b (b-a) (restore h)]
    exact ih

def measure (k x y : Nat) : Nat := x*x + k*(y*y)

theorem exchange (a b c d : Nat) : a+b+(c+d) = (a+c)+(b+d) := by
  rw [← Nat.add_assoc, Nat.add_right_comm a b c, Nat.add_assoc]

theorem balance (k x y : Nat) (c d : Nat → Nat) (n : Nat) :
    measure k (mode x c n) (mode y d n) + (loss x c n + k * loss y d n) = measure k x y := by
  unfold measure
  rw [exchange, ← Nat.mul_add, modeBalance, modeBalance]

theorem monotone (k x y : Nat) (c d : Nat → Nat) (n : Nat) :
    measure k (mode x c n) (mode y d n) ≤ measure k x y :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (balance k x y c d n))

theorem strictSquare {a b : Nat} (h : a < b) : a*a < b*b :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.le_of_lt h))
    (Nat.mul_lt_mul_of_pos_left h (Nat.lt_of_le_of_lt (Nat.zero_le _) h))

theorem energyBoundary (x y : Nat) (c d : Nat → Nat) (n : Nat) :
    measure 1 (mode x c n) (mode y d n) = measure 1 x y ↔
      (∀ i, i < n → x ≤ c i) ∧ (∀ i, i < n → y ≤ d i) := by
  unfold measure
  rw [Nat.one_mul, Nat.one_mul]
  constructor
  · intro h
    have low := below x c n
    have high := below y d n
    have left := Nat.le_antisymm low (Nat.le_of_not_gt (fun lt =>
      Nat.not_lt_of_ge (Nat.le_of_eq h.symm)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (strictSquare lt) _)
          (Nat.add_le_add_left (Nat.mul_le_mul high high) _))))
    have right := Nat.le_antisymm high (Nat.le_of_not_gt (fun lt =>
      Nat.not_lt_of_ge (Nat.le_of_eq h.symm)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (strictSquare lt) _)
          (Nat.add_le_add_right (Nat.mul_le_mul low low) _))))
    exact ⟨(unchanged x c n).mp left, (unchanged y d n).mp right⟩
  · intro h
    rw [(unchanged x c n).mpr h.left, (unchanged y d n).mpr h.right]

theorem regroup (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

theorem heatMode (x c q s : Nat) (step : q * (x - cap x c) = s * x) :
    q * (cap x c * cap x c) + s * (x * (cap x c + x)) = q * (x*x) := by
  have bal := squareBalance Nat.add_assoc Nat.mul_comm Nat.mul_add _ _ _ (restore (falls x c).left)
  rw [← regroup s, ← step, regroup, ← Nat.mul_add, bal]

theorem heatStep (k x y c d q s : Nat)
    (low : q * (x - cap x c) = s * x)
    (high : q * (y - cap y d) = (4*s) * y) :
    q * measure k (cap x c) (cap y d) +
      (s * (x * (cap x c + x)) + k * ((4*s) * (y * (cap y d + y)))) =
      q * measure k x y := by
  have swap (r : Nat) : q*(k*r) = k*(q*r) := by
    rw [← regroup, Nat.mul_comm q k, regroup]
  unfold measure
  rw [Nat.mul_add q, Nat.mul_add q (x*x), swap, swap (y*y), exchange, ← Nat.mul_add k,
    heatMode x c q s low, heatMode y d q (4*s) high]

theorem activeHeat (k : Nat) :
    8 * measure k 7 2 + (120 + k * 96) = 8 * measure k 8 4 :=
  heatStep k 8 4 7 2 8 1 rfl rfl

def capWord (x c : UInt8) : UInt8 := if x ≤ c then x else c

def measureWord (k x y : UInt8) : UInt32 :=
  x.toUInt32 * x.toUInt32 + k.toUInt32 * (y.toUInt32 * y.toUInt32)

theorem capEquation (x c : UInt8) : capWord x c = (if x ≤ c then x else c) := rfl

theorem measureEquation (k x y : UInt8) :
    measureWord k x y = x.toUInt32*x.toUInt32 + k.toUInt32*(y.toUInt32*y.toUInt32) := rfl

theorem exactCap (x c : UInt8) : (capWord x c).toNat = cap x.toNat c.toNat := by
  rw [capEquation, cap]
  exact Decidable.byCases (p := x.toNat ≤ c.toNat)
    (fun h => by rw [ite_eq_left (show x ≤ c from h), ite_eq_left h])
    (fun h => by rw [ite_eq_right (show ¬ x ≤ c from h), ite_eq_right h])

theorem exactMeasure (k x y : UInt8) : (measureWord k x y).toNat = measure k.toNat x.toNat y.toNat := by
  rw [measureEquation]
  have low := Reading.times (Reading.byte x) (Reading.byte x) (by decide)
  have high := Reading.times (Reading.byte y) (Reading.byte y) (by decide)
  exact (Reading.sum low (Reading.times (Reading.byte k) high (by decide)) (by decide)).left

def track (x : UInt8) (c : Nat → UInt8) : Nat → UInt8
  | 0 => x
  | n+1 => capWord (track x c n) (c n)

def levels (c : Nat → UInt8) (n : Nat) := (c n).toNat

theorem exactTrack (x : UInt8) (c : Nat → UInt8) (n : Nat) :
    (track x c n).toNat = mode x.toNat (levels c) n :=
  Nat.rec (motive := fun i => (track x c i).toNat = mode x.toNat (levels c) i) rfl
    (fun i h => Eq.trans (exactCap (track x c i) (c i)) (congrArg (fun z => cap z (levels c i)) h)) n

theorem accounted (k x y : UInt8) (c d : Nat → UInt8) (n : Nat) :
    (measureWord k (track x c n) (track y d n)).toNat +
      (loss x.toNat (levels c) n + k.toNat * loss y.toNat (levels d) n) =
      measure k.toNat x.toNat y.toNat := by
  rw [exactMeasure, exactTrack, exactTrack]
  exact balance _ _ _ _ _ _

theorem energy (x y : UInt8) (c d : Nat → UInt8) (n : Nat) :
    (measureWord 1 (track x c n) (track y d n)).toNat +
      (loss x.toNat (levels c) n + loss y.toNat (levels d) n) =
      x.toNat*x.toNat + y.toNat*y.toNat := by
  have h : (measureWord 1 (track x c n) (track y d n)).toNat +
      (loss x.toNat (levels c) n + 1 * loss y.toNat (levels d) n) =
      x.toNat*x.toNat + 1 * (y.toNat*y.toNat) := accounted 1 x y c d n
  rw [Nat.one_mul, Nat.one_mul] at h
  exact h

theorem enstrophy (x y : UInt8) (c d : Nat → UInt8) (n : Nat) :
    (measureWord 4 (track x c n) (track y d n)).toNat +
      (loss x.toNat (levels c) n + 4 * loss y.toNat (levels d) n) =
      x.toNat*x.toNat + 4 * (y.toNat*y.toNat) := accounted 4 x y c d n

theorem heatRead (k x y c d : UInt8) (q s : Nat)
    (low : q * (x.toNat - (capWord x c).toNat) = s * x.toNat)
    (high : q * (y.toNat - (capWord y d).toNat) = (4*s) * y.toNat) :
    q * (measureWord k (capWord x c) (capWord y d)).toNat +
      (s * (x.toNat * ((capWord x c).toNat + x.toNat)) +
        k.toNat * ((4*s) * (y.toNat * ((capWord y d).toNat + y.toNat)))) =
      q * (measureWord k x y).toNat := by
  rw [exactCap] at low high
  rw [exactMeasure, exactMeasure, exactCap, exactCap]
  exact heatStep _ _ _ _ _ _ _ low high

end ModalHeat
