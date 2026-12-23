set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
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

namespace VortexClock

def Guaranteed {R : Type} [Add R] [Mul R] [LE R] (q w d : R) : Prop :=
  ∀ z, z ≤ q*w + d*w → z ≤ q*w + q*w

theorem limit {R : Type} [Add R] [Mul R] [LE R] (q w d : R)
    (refl : ∀ a : R, a ≤ a)
    (trans : ∀ a b c : R, a ≤ b → b ≤ c → a ≤ c)
    (shift : ∀ a b c : R, a+b ≤ a+c ↔ b ≤ c)
    (scale : ∀ a b : R, a*w ≤ b*w ↔ a ≤ b) :
    Guaranteed q w d ↔ d ≤ q :=
  ⟨fun h => (scale d q).mp ((shift _ _ _).mp (h _ (refl _))),
   fun h z hz => trans z _ _ hz ((shift _ _ _).mpr ((scale d q).mpr h))⟩

theorem orderShift (a b c : Nat) : a+b ≤ a+c ↔ b ≤ c :=
  ⟨fun h => Nat.le_of_not_gt (fun k => Nat.not_lt_of_ge h (Nat.add_lt_add_left k a)),
   fun h => Nat.add_le_add_left h a⟩

theorem critical (q w h : Nat) : Guaranteed q w (h*w) ↔ h*w ≤ q := by
  cases Nat.eq_zero_or_pos w with
  | inl z =>
    rw [z, Nat.mul_zero]
    exact ⟨fun _ => Nat.zero_le _, fun _ _ e => e⟩
  | inr positive =>
    exact limit q w (h*w) Nat.le_refl (fun _ _ _ => Nat.le_trans) orderShift
      (fun _ _ => ⟨fun le => Nat.le_of_mul_le_mul_right le positive, Nat.mul_le_mul_right w⟩)

def numerator (q w h : Nat) := q*w + (h*w)*w

theorem sharp (q w h : Nat) (bad : q < h*w) : q*w+q*w < numerator q w h :=
  Nat.lt_of_not_ge (fun e => Nat.not_le_of_gt bad ((critical q w h).mp
    (fun _ hz => Nat.le_trans hz e)))

theorem boundary (q w h : Nat) (positive : 0 < w) :
    numerator q w h = q*w+q*w ↔ h*w = q := by
  constructor
  · intro e
    have le := (orderShift _ _ _).mp (Nat.le_of_eq e)
    have ge := (orderShift _ _ _).mp (Nat.le_of_eq e.symm)
    exact Nat.le_antisymm (Nat.le_of_mul_le_mul_right le positive)
      (Nat.le_of_mul_le_mul_right ge positive)
  · intro e
    rw [numerator, e]

theorem strictControl (q : Nat) :
    numerator q 1 q = q*1+q*1 ∧ q*1+q*1 < numerator q 1 (q+1) :=
  ⟨(boundary _ _ _ (by decide)).mpr (Nat.mul_one _),
    sharp _ _ _ (by rw [Nat.mul_one]; exact Nat.lt_succ_self _)⟩

def join (a b : Nat) := if a ≤ b then b else a

theorem joinLimit (a b q : Nat) : join a b ≤ q ↔ a ≤ q ∧ b ≤ q :=
  Decidable.byCases (p := a ≤ b)
    (fun h => by
      rw [join, ite_eq_left h]
      exact ⟨fun k => ⟨Nat.le_trans h k, k⟩, fun k => k.right⟩)
    (fun h => by
      rw [join, ite_eq_right h]
      exact ⟨fun k => ⟨k, Nat.le_trans (Nat.le_of_not_ge h) k⟩, fun k => k.left⟩)

def run (a : Nat) (w h : Nat → Nat) : Nat → Nat
  | 0 => a
  | i+1 => join (run a w h i) (h i * w i)

theorem advance (a : Nat) (w h : Nat → Nat) (i : Nat) :
    run a w h (i+1) = join (run a w h i) (h i * w i) := rfl

theorem allSteps (a q : Nat) (w h : Nat → Nat) (n : Nat) :
    run a w h n ≤ q ↔ a ≤ q ∧ ∀ i, i<n → Guaranteed q (w i) (h i * w i) := by
  induction n with
  | zero =>
    exact ⟨fun k => ⟨k, fun i e => False.elim (Nat.not_lt_zero i e)⟩, fun k => k.left⟩
  | succ n ih =>
    rw [advance]
    constructor
    · intro k
      have pair := (joinLimit ..).mp k
      have before := ih.mp pair.left
      refine ⟨before.left, fun i e => ?_⟩
      exact Or.elim (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e))
        (fun same => by rw [same]; exact (critical ..).mpr pair.right) (before.right i)
    · intro k
      exact (joinLimit ..).mpr
        ⟨ih.mpr ⟨k.left, fun i e => k.right i (Nat.le_succ_of_le e)⟩,
          (critical ..).mp (k.right n (Nat.lt_succ_self n))⟩

theorem stepBound {q a b h : Nat} (positive : 0 < q)
    (obs : q*b ≤ numerator q a h) (safe : Guaranteed q a (h*a)) : b ≤ a+a :=
  Nat.le_of_mul_le_mul_left
    (show q*b ≤ q*(a+a) from by rw [Nat.mul_add]; exact safe _ obs) positive

theorem historyBound (q : Nat) (positive : 0 < q) (w h : Nat → Nat) (n : Nat)
    (law : ∀ i, i<n → q*w (i+1) ≤ numerator q (w i) (h i))
    (ok : ∀ i, i<n → Guaranteed q (w i) (h i * w i)) :
    w n ≤ w 0 * 2^n := by
  induction n with
  | zero => exact Nat.le_of_eq (Nat.mul_one _).symm
  | succ n ih =>
    have prev := ih (fun i e => law i (Nat.le_succ_of_le e))
      (fun i e => ok i (Nat.le_succ_of_le e))
    have step := stepBound positive (law n (Nat.lt_succ_self n)) (ok n (Nat.lt_succ_self n))
    have power : (2:Nat)^(n+1)=2^n+2^n := by rw [Nat.pow_succ, Nat.mul_succ, Nat.mul_one]
    rw [power, Nat.mul_add]
    exact Nat.le_trans step (Nat.add_le_add prev prev)

def maximumWord (x y : UInt8) : UInt8 := if x ≤ y then y else x

def growthWord (w h : UInt8) (r : UInt16) : UInt32 :=
  (r.toUInt32 + 1) * w.toUInt32 + h.toUInt32 * w.toUInt32 * w.toUInt32

def observeWord (a : UInt16) (w h : UInt8) : UInt16 :=
  let v := (h.toUInt32 * w.toUInt32).toUInt16
  if a ≤ v then v else a

def safeWord (a r : UInt16) : UInt8 :=
  if a ≤ r then 1 else if a = r+1 then 1 else 0

theorem maximumEquation (x y : UInt8) : maximumWord x y = (if x ≤ y then y else x) := rfl

theorem growthEquation (w h : UInt8) (r : UInt16) :
    growthWord w h r =
      (r.toUInt32+1)*w.toUInt32 + h.toUInt32*w.toUInt32*w.toUInt32 := rfl

theorem observeEquation (a : UInt16) (w h : UInt8) :
    observeWord a w h =
      (if a ≤ (h.toUInt32*w.toUInt32).toUInt16 then (h.toUInt32*w.toUInt32).toUInt16 else a) := rfl

theorem safeEquation (a r : UInt16) :
    safeWord a r = (if a ≤ r then 1 else if a = r+1 then 1 else 0) := rfl

theorem exactMaximum (x y : UInt8) : (maximumWord x y).toNat = join x.toNat y.toNat := by
  rw [maximumEquation, join]
  exact Decidable.byCases (p := x.toNat ≤ y.toNat)
    (fun h => by rw [ite_eq_left (show x ≤ y from h), ite_eq_left h])
    (fun h => by rw [ite_eq_right (show ¬ x ≤ y from h), ite_eq_right h])

theorem exactScale (r : UInt16) : Reading.Fits (r.toUInt32+1) (r.toNat+1) 65536 :=
  Reading.sum (a := r.toUInt32) (b := 1) (m := 65535) (n := 1)
    ⟨rfl, Nat.le_of_lt_succ (UInt16.toNat_lt r)⟩ ⟨rfl, Nat.le_refl _⟩ (by decide)

theorem exactGrowth (w h : UInt8) (r : UInt16) :
    (growthWord w h r).toNat = numerator (r.toNat+1) w.toNat h.toNat := by
  rw [growthEquation]
  have first := Reading.times (exactScale r) (Reading.byte w) (by decide)
  have rate := Reading.times (Reading.byte h) (Reading.byte w) (by decide)
  have change := Reading.times rate (Reading.byte w) (by decide)
  exact (Reading.sum first change (by decide)).left

theorem exactObserve (a : UInt16) (w h : UInt8) :
    (observeWord a w h).toNat = join a.toNat (h.toNat*w.toNat) := by
  let v := (h.toUInt32*w.toUInt32).toUInt16
  have fit := Reading.times (Reading.byte h) (Reading.byte w) (by decide)
  have t : v.toNat = (h.toUInt32*w.toUInt32).toNat % 65536 := rfl
  have value : v.toNat = h.toNat*w.toNat := by
    rw [t, fit.left, Reading.noWrap (Nat.lt_of_le_of_lt fit.right (by decide))]
  rw [observeEquation, ← value, join]
  exact Decidable.byCases (p := a ≤ v)
    (fun ok => by
      rw [ite_eq_left ok, ite_eq_left (show a.toNat ≤ v.toNat from ok)])
    (fun no => by
      rw [ite_eq_right no, ite_eq_right (show ¬ a.toNat ≤ v.toNat from no)])

theorem exactSafe (a r : UInt16) :
    safeWord a r = 1 ↔ a.toNat ≤ r.toNat+1 := by
  rw [safeEquation]
  exact Decidable.byCases (p := a ≤ r)
    (fun h => by
      rw [ite_eq_left h]
      exact ⟨fun _ => Nat.le_succ_of_le (show a.toNat ≤ r.toNat from h), fun _ => rfl⟩)
    (fun h => by
      rw [ite_eq_right h]
      have lt : r.toNat < a.toNat := Nat.lt_of_not_ge (show ¬ a.toNat ≤ r.toNat from h)
      have room : r.toNat+1 < 65536 := Nat.lt_of_le_of_lt lt (UInt16.toNat_lt a)
      have rep : (r+1).toNat = (r.toNat+1)%65536 := rfl
      have value := rep.trans (Reading.noWrap room)
      constructor
      · intro ok
        have e : a = r+1 := Decidable.byContradiction (fun bad => by
          rw [ite_eq_right bad] at ok
          exact (by decide : (0 : UInt8) ≠ 1) ok)
        exact Nat.le_of_eq ((congrArg UInt16.toNat e).trans value)
      · intro le
        have e : a = r+1 := UInt16.toNat_inj.mp ((Nat.le_antisymm le lt).trans value.symm)
        exact ite_eq_left e)

def samples (x y : Nat → UInt8) (i : Nat) := join (x i).toNat (y i).toNat

def rates (h : Nat → UInt8) (i : Nat) := (h i).toNat

def track (a : UInt16) (x y h : Nat → UInt8) : Nat → UInt16
  | 0 => a
  | i+1 => observeWord (track a x y h i) (maximumWord (x i) (y i)) (h i)

theorem exactTrack (a : UInt16) (x y h : Nat → UInt8) (n : Nat) :
    (track a x y h n).toNat = run a.toNat (samples x y) (rates h) n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    change (observeWord (track a x y h i) (maximumWord (x i) (y i)) (h i)).toNat = _
    rw [exactObserve, exactMaximum, ih, advance]
    rfl

def future (x y h : Nat → UInt8) (r : UInt16) (i : Nat) :=
  (growthWord (maximumWord (x i) (y i)) (h i) r).toNat

theorem exactFuture (x y h : Nat → UInt8) (r : UInt16) (i : Nat) :
    future x y h r i = numerator (r.toNat+1) (samples x y i) (rates h i) := by
  unfold future
  rw [exactGrowth, exactMaximum]
  rfl

theorem certified (a r : UInt16) (x y h : Nat → UInt8) (n : Nat) :
    safeWord (track a x y h n) r = 1 ↔
      a.toNat ≤ r.toNat+1 ∧ ∀ i, i<n → ∀ z, z ≤ future x y h r i →
        z ≤ (r.toNat+1)*samples x y i + (r.toNat+1)*samples x y i := by
  have link := allSteps a.toNat (r.toNat+1) (samples x y) (rates h) n
  constructor
  · intro pass
    have accepted := (exactSafe ..).mp pass
    rw [exactTrack] at accepted
    have k := link.mp accepted
    exact ⟨k.left, fun i e z hz => k.right i e z
      (show z ≤ numerator (r.toNat+1) (samples x y i) (rates h i) from by rw [← exactFuture]; exact hz)⟩
  · intro k
    apply (exactSafe ..).mpr
    rw [exactTrack]
    exact link.mpr ⟨k.left, fun i e z hz => k.right i e z (by rw [exactFuture]; exact hz)⟩

theorem observedBound (a r : UInt16) (x y h : Nat → UInt8) (n : Nat)
    (pass : safeWord (track a x y h n) r = 1)
    (law : ∀ i, i<n → (r.toNat+1)*samples x y (i+1) ≤ future x y h r i) :
    samples x y n ≤ samples x y 0 * 2^n := by
  have accepted := (exactSafe ..).mp pass
  rw [exactTrack] at accepted
  exact historyBound (r.toNat+1) (Nat.zero_lt_succ _) (samples x y) (rates h) n
    (fun i e => by rw [← exactFuture]; exact law i e)
    ((allSteps ..).mp accepted).right

theorem active :
    growthWord 12 3 35 = 864 ∧ safeWord (observeWord 0 12 3) 35 = 1 ∧
    safeWord (observeWord 0 12 3) 34 = 0 := ⟨rfl,rfl,rfl⟩

end VortexClock
