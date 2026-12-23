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

namespace LinkedLoops

structure Edges (R : Type) where
  x : R
  y : R
  z : R

def alpha {R : Type} [Add R] (s : Edges R) := s.x + s.z

def beta {R : Type} [Add R] (s : Edges R) := s.y + s.z

abbrev Gradient {R : Type} [Add R] (s t : Edges R) (p q : R) : Prop :=
  s.x+p = t.x+q ∧ s.y+p = t.y+q ∧ s.z+q = t.z+p

def Periods {R : Type} [Add R] (s t : Edges R) : Prop :=
  alpha s = alpha t ∧ beta s = beta t

theorem kelvin {R : Type} [Add R]
    (assoc : ∀ a b c : R, (a+b)+c = a+(b+c))
    (comm : ∀ a b : R, a+b = b+a)
    (cancel : ∀ a b c : R, a+c = b+c → a=b)
    {s t : Edges R} {p q : R} (h : Gradient s t p q) : Periods s t := by
  have regroup (a b c d : R) : (a+b)+(c+d) = (a+c)+(b+d) := by
    rw [assoc, ← assoc b, comm b c, assoc c, ← assoc]
  have loop (a b : R) (e : a+p=b+q) : a+s.z=b+t.z := by
    apply cancel _ _ (p+q)
    rw [regroup a, e, h.right.right, comm p q, regroup b]
  exact ⟨loop _ _ h.left, loop _ _ h.right.left⟩

theorem cancelTail (a b c : Nat) (h : a+c = b+c) : a=b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.succ.inj h)

theorem exactGradient (s t : Edges Nat) : (∃ p q, Gradient s t p q) ↔ Periods s t :=
  ⟨fun h => Exists.elim h (fun _ g => Exists.elim g (fun _ e =>
    kelvin Nat.add_assoc Nat.add_comm cancelTail e)),
   fun h => ⟨s.z, t.z, h.left, h.right, Nat.add_comm _ _⟩⟩

def curl {R : Type} [Add R] (s : Edges R) : Edges R :=
  ⟨beta s, alpha s, beta s + alpha s⟩

def dot {R : Type} [Add R] [Mul R] (s w : Edges R) :=
  s.x*w.x + s.y*w.y + s.z*w.z

theorem closed {R : Type} [Add R] (s : Edges R) : (curl s).x + (curl s).y = (curl s).z := rfl

theorem splitFlux {R : Type} [Add R] [Mul R]
    (assoc : ∀ a b c : R, (a+b)+c = a+(b+c))
    (comm : ∀ a b : R, a+b = b+a)
    (flip : ∀ a b : R, a*b = b*a)
    (dist : ∀ a b c : R, a*(b+c) = a*b+a*c)
    (s w : Edges R) (h : w.x+w.y=w.z) :
    dot s w = w.x * alpha s + w.y * beta s := by
  have regroup (a b c d : R) : (a+b)+(c+d) = (a+c)+(b+d) := by
    rw [assoc, ← assoc b, comm b c, assoc c, ← assoc]
  unfold dot alpha beta
  rw [← h, dist s.z, regroup, flip s.x, flip s.y, flip s.z, flip s.z, ← dist, ← dist]

def helicity (s : Edges Nat) : Nat := dot s (curl s)

theorem factor (s : Edges Nat) :
    helicity s = alpha s * beta s + alpha s * beta s := by
  have h : helicity s = beta s * alpha s + alpha s * beta s :=
    splitFlux Nat.add_assoc Nat.add_comm Nat.mul_comm Nat.mul_add s (curl s) (closed s)
  rw [h, Nat.mul_comm (beta s)]

def update (s t : Edges Nat) (p q : Nat) :=
  if Gradient s t p q then t else s

def run (s : Edges Nat) (v : Nat → Edges Nat) (p q : Nat → Nat) : Nat → Edges Nat
  | 0 => s
  | i+1 => update (run s v p q i) (v i) (p i) (q i)

theorem advance (s : Edges Nat) (v : Nat → Edges Nat) (p q : Nat → Nat) (i : Nat) :
    run s v p q (i+1) = update (run s v p q i) (v i) (p i) (q i) := rfl

theorem localPeriods (s t : Edges Nat) (p q : Nat) : Periods s (update s t p q) :=
  Decidable.byCases (p := Gradient s t p q)
    (fun h => by rw [update, ite_eq_left h]; exact kelvin Nat.add_assoc Nat.add_comm cancelTail h)
    (fun h => by rw [update, ite_eq_right h]; exact ⟨rfl,rfl⟩)

theorem circulation (s : Edges Nat) (v : Nat → Edges Nat) (p q : Nat → Nat) (n : Nat) :
    Periods s (run s v p q n) :=
  Nat.rec (motive := fun i => Periods s (run s v p q i)) ⟨rfl,rfl⟩
    (fun i prev =>
      have now := localPeriods (run s v p q i) (v i) (p i) (q i)
      ⟨prev.left.trans now.left, prev.right.trans now.right⟩) n

theorem frozenCurl (s : Edges Nat) (v : Nat → Edges Nat) (p q : Nat → Nat) (n : Nat) :
    curl (run s v p q n) = curl s := by
  have h := circulation s v p q n
  unfold curl
  rw [h.left, h.right]

theorem conserved (s : Edges Nat) (v : Nat → Edges Nat) (p q : Nat → Nat) (n : Nat) :
    helicity (run s v p q n) = helicity s := by
  have h := circulation s v p q n
  rw [factor, factor s, h.left, h.right]

def periodWord (x z : UInt8) : UInt32 := x.toUInt32 + z.toUInt32

def checkWord (a p b q : UInt8) : UInt8 :=
  if a.toUInt16+p.toUInt16 = b.toUInt16+q.toUInt16 then 1 else 0

def helicityWord (x y z : UInt8) : UInt32 :=
  let t := periodWord x z * periodWord y z
  t + t

theorem periodEquation (x z : UInt8) : periodWord x z = x.toUInt32 + z.toUInt32 := rfl

theorem checkEquation (a p b q : UInt8) :
    checkWord a p b q = (if a.toUInt16+p.toUInt16 = b.toUInt16+q.toUInt16 then 1 else 0) := rfl

theorem helicityEquation (x y z : UInt8) :
    helicityWord x y z =
      periodWord x z * periodWord y z + periodWord x z * periodWord y z := rfl

theorem exactPeriod (x z : UInt8) :
    Reading.Fits (periodWord x z) (x.toNat+z.toNat) 510 := by
  rw [periodEquation]
  exact Reading.sum (Reading.byte x) (Reading.byte z) (by decide)

theorem pairSmall (a b : UInt8) :
    (a.toUInt16+b.toUInt16).toNat = a.toNat+b.toNat := by
  have bound := Nat.add_le_add (Reading.byte a).right (Reading.byte b).right
  have value : (a.toUInt16+b.toUInt16).toNat = (a.toNat+b.toNat) % 65536 := rfl
  exact value.trans (Reading.noWrap (Nat.lt_of_le_of_lt bound (by decide)))

theorem exactCheck (a p b q : UInt8) :
    checkWord a p b q = 1 ↔ a.toNat+p.toNat = b.toNat+q.toNat := by
  have e : a.toUInt16+p.toUInt16 = b.toUInt16+q.toUInt16 ↔
      a.toNat+p.toNat = b.toNat+q.toNat := by
    rw [← pairSmall a p, ← pairSmall b q]
    exact UInt16.toNat_inj.symm
  rw [checkEquation]
  constructor
  · intro ok
    exact e.mp (Decidable.byContradiction (fun h => by
      rw [ite_eq_right h] at ok
      exact (by decide : (0 : UInt8) ≠ 1) ok))
  · intro h
    exact ite_eq_left (e.mpr h)

def read (s : Edges UInt8) : Edges Nat := ⟨s.x.toNat, s.y.toNat, s.z.toNat⟩

theorem exactHelicity (s : Edges UInt8) :
    (helicityWord s.x s.y s.z).toNat = helicity (read s) := by
  rw [helicityEquation, factor]
  have t := Reading.times (exactPeriod s.x s.z) (exactPeriod s.y s.z) (by decide)
  exact (Reading.sum t t (by decide)).left

abbrev Pass (s t : Edges UInt8) (p q : UInt8) : Prop :=
  checkWord s.x p t.x q = 1 ∧ checkWord s.y p t.y q = 1 ∧ checkWord s.z q t.z p = 1

theorem exactPass (s t : Edges UInt8) (p q : UInt8) :
    Pass s t p q ↔ Gradient (read s) (read t) p.toNat q.toNat :=
  ⟨fun h => ⟨(exactCheck ..).mp h.left, (exactCheck ..).mp h.right.left,
              (exactCheck ..).mp h.right.right⟩,
   fun h => ⟨(exactCheck ..).mpr h.left, (exactCheck ..).mpr h.right.left,
              (exactCheck ..).mpr h.right.right⟩⟩

theorem admissible (s t : Edges UInt8) :
    (∃ p q, Pass s t p q) ↔ Periods (read s) (read t) :=
  ⟨fun h => Exists.elim h (fun p e => Exists.elim e (fun q g =>
    kelvin Nat.add_assoc Nat.add_comm cancelTail ((exactPass s t p q).mp g))),
   fun h => ⟨s.z, t.z, (exactPass ..).mpr ⟨h.left, h.right, Nat.add_comm _ _⟩⟩⟩

def push (s t : Edges UInt8) (p q : UInt8) :=
  if Pass s t p q then t else s

theorem exactPush (s t : Edges UInt8) (p q : UInt8) :
    read (push s t p q) = update (read s) (read t) p.toNat q.toNat := by
  unfold push update
  exact Decidable.byCases (p := Pass s t p q)
    (fun h => by rw [ite_eq_left h, ite_eq_left ((exactPass ..).mp h)])
    (fun h => by rw [ite_eq_right h, ite_eq_right (fun k => h ((exactPass ..).mpr k))])

def track (s : Edges UInt8) (v : Nat → Edges UInt8) (p q : Nat → UInt8) : Nat → Edges UInt8
  | 0 => s
  | i+1 => push (track s v p q i) (v i) (p i) (q i)

theorem exactTrack (s : Edges UInt8) (v : Nat → Edges UInt8) (p q : Nat → UInt8) (n : Nat) :
    read (track s v p q n) = run (read s) (fun i => read (v i))
      (fun i => (p i).toNat) (fun i => (q i).toNat) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change read (push (track s v p q n) (v n) (p n) (q n)) = _
    rw [exactPush, ih, advance]

theorem kelvinWordRead (s : Edges UInt8) (v : Nat → Edges UInt8) (p q : Nat → UInt8) (n : Nat) :
    let a := track s v p q n
    (periodWord a.x a.z).toNat = alpha (read s) ∧ (periodWord a.y a.z).toNat = beta (read s) := by
  have h := circulation (read s) (fun i => read (v i))
      (fun i => (p i).toNat) (fun i => (q i).toNat) n
  rw [← exactTrack] at h
  exact ⟨(exactPeriod ..).left.trans h.left.symm, (exactPeriod ..).left.trans h.right.symm⟩

theorem helicityWordRead (s : Edges UInt8) (v : Nat → Edges UInt8) (p q : Nat → UInt8) (n : Nat) :
    let a := track s v p q n
    (helicityWord a.x a.y a.z).toNat = helicity (read s) := by
  have h := conserved (read s) (fun i => read (v i))
      (fun i => (p i).toNat) (fun i => (q i).toNat) n
  rw [← exactTrack] at h
  exact (exactHelicity _).trans h

theorem active : push ⟨1,3,7⟩ ⟨4,6,4⟩ 5 2 = ⟨4,6,4⟩ ∧
    helicityWord 4 6 4 = 160 ∧ push ⟨1,3,7⟩ ⟨4,6,5⟩ 5 2 = ⟨1,3,7⟩ :=
  ⟨rfl,rfl,rfl⟩

theorem lossOfDirection :
    helicityWord 2 3 0 = helicityWord 1 6 0 ∧ periodWord 2 0 ≠ periodWord 1 0 :=
  ⟨rfl, by decide⟩

end LinkedLoops
