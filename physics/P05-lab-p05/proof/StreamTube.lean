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

namespace StreamTube

def head {R : Type} [Add R] [Mul R] (p v : R) := p+p+v*v

def Momentum {R : Type} [Add R] [Mul R] (p v q w : R) : Prop :=
  p+p+v*(v+w) = q+q+w*(v+w)

theorem bernoulli {R : Type} [Add R] [Mul R]
    (assoc : ∀ a b c : R, (a+b)+c=a+(b+c))
    (comm : ∀ a b : R, a+b=b+a)
    (flip : ∀ a b : R, a*b=b*a)
    (dist : ∀ a b c : R, a*(b+c)=a*b+a*c)
    (cancel : ∀ a b c : R, a+c=b+c → a=b)
    (p v q w : R) : Momentum p v q w ↔ head p v = head q w := by
  unfold Momentum head
  rw [dist, dist, flip w v, comm (v*w) (w*w), ← assoc, ← assoc]
  exact ⟨cancel _ _ _, fun h => congrArg (fun z => z+v*w) h⟩

theorem cancelTail (a b c : Nat) (h : a+c = b+c) : a=b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.succ.inj h)

theorem move (p v q w : Nat) : Momentum p v q w ↔ head p v = head q w :=
  bernoulli Nat.add_assoc Nat.add_comm Nat.mul_comm Nat.mul_add cancelTail p v q w

theorem chain (f : Nat → Nat) (n : Nat) (h : ∀ i, i<n → f i=f (i+1)) : f n=f 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (h n (Nat.lt_succ_self n)).symm.trans (ih (fun i e => h i (Nat.le_succ_of_le e)))

theorem streamline (p v : Nat → Nat) (n : Nat)
    (law : ∀ i, i<n → Momentum (p i) (v i) (p (i+1)) (v (i+1))) :
    head (p n) (v n) = head (p 0) (v 0) :=
  chain (fun i => head (p i) (v i)) n (fun i e => (move ..).mp (law i e))

theorem headBoundary (p v : Nat → Nat) (n : Nat) :
    (∀ i, i<n → Momentum (p i) (v i) (p (i+1)) (v (i+1))) ↔
    (∀ j, j≤n → head (p j) (v j) = head (p 0) (v 0)) :=
  ⟨fun h j e => streamline p v j (fun i k => h i (Nat.lt_of_lt_of_le k e)),
   fun h i e => (move ..).mpr ((h i (Nat.le_of_lt e)).trans ((h (i+1) e).symm))⟩

def Harmonic {R : Type} [Add R] [Mul R] (a b x y z : R) : Prop :=
  a*x+b*z = a*y+b*y

theorem slope {R : Type} [LE R] [Add R] [Mul R]
    (left : ∀ i j k : R, k+i ≤ k+j ↔ i ≤ j)
    (right : ∀ i j k : R, i+k ≤ j+k ↔ i ≤ j)
    (a b : R)
    (first : ∀ i j : R, a*i ≤ a*j ↔ i ≤ j)
    (second : ∀ i j : R, b*i ≤ b*j ↔ i ≤ j)
    (x y z : R) (law : Harmonic a b x y z) : x ≤ y ↔ y ≤ z := by
  have e : a*x+b*z = a*y+b*y := law
  constructor
  · intro h
    apply (second y z).mp
    apply (left _ _ (a*y)).mp
    rw [← e]
    exact (right _ _ _).mpr ((first ..).mpr h)
  · intro h
    apply (first x y).mp
    apply (right _ _ (b*z)).mp
    rw [e]
    exact (left _ _ _).mpr ((second ..).mpr h)

theorem cancelOrder (a b c : Nat) : c+a ≤ c+b ↔ a ≤ b :=
  ⟨fun h => Nat.le_of_not_gt (fun k => Nat.not_lt_of_ge h (Nat.add_lt_add_left k c)),
   fun h => Nat.add_le_add_left h c⟩

theorem reverseOrder (a b c : Nat) : a+c ≤ b+c ↔ a ≤ b := by
  rw [Nat.add_comm a, Nat.add_comm b]
  exact cancelOrder _ _ _

theorem rising {a b x y z : Nat} (ha : 0<a) (hb : 0<b) (e : Harmonic a b x y z) :
    x ≤ y ↔ y ≤ z :=
  slope cancelOrder reverseOrder a b
    (fun _ _ => ⟨fun k => Nat.le_of_mul_le_mul_left k ha, Nat.mul_le_mul_left a⟩)
    (fun _ _ => ⟨fun k => Nat.le_of_mul_le_mul_left k hb, Nat.mul_le_mul_left b⟩) x y z e

theorem reverseFlow {a b x y z : Nat} (h : Harmonic a b x y z) : Harmonic b a z y x := by
  unfold Harmonic
  rw [Nat.add_comm (b*z), Nat.add_comm (b*y)]
  exact h

theorem falling {a b x y z : Nat} (ha : 0<a) (hb : 0<b) (e : Harmonic a b x y z) :
    y ≤ x ↔ z ≤ y := (rising hb ha (reverseFlow e)).symm

def Speed (x y v : Nat) : Prop := x+v=y ∨ y+v=x

theorem reverseSpeed {x y v : Nat} (h : Speed x y v) : Speed y x v :=
  Or.elim h Or.inr Or.inl

theorem direction {x y v : Nat} (h : Speed x y v) (up : x ≤ y) : x+v=y :=
  Or.elim h (fun e => e)
    (fun e =>
      have t := Nat.le_antisymm up (Nat.le_trans (Nat.le_add_right _ v) (Nat.le_of_eq e))
      Eq.trans (congrArg (fun s => s+v) t) (e.trans t))

theorem flowRise {a b x y z v w : Nat}
    (law : Harmonic a b x y z) (l : x+v=y) (r : y+w=z) :
    a*v=b*w := by
  have left : a*x+a*v=a*y := by rw [← Nat.mul_add,l]
  have right : b*y+b*w=b*z := by rw [← Nat.mul_add,r]
  have e : a*x+(b*y+b*w)=(a*x+a*v)+b*y := by rw [left,right]; exact law
  rw [← Nat.add_assoc, Nat.add_right_comm (a*x) (a*v) (b*y),
    Nat.add_comm (a*x+b*y) (b*w), Nat.add_comm (a*x+b*y) (a*v)] at e
  exact (cancelTail _ _ _ e).symm

theorem flow {a b x y z v w : Nat}
    (ha : 0<a) (hb : 0<b) (law : Harmonic a b x y z)
    (l : Speed x y v) (r : Speed y z w) : a*v=b*w :=
  Or.elim (Nat.le_total x y)
    (fun e => flowRise law (direction l e) (direction r ((rising ha hb law).mp e)))
    (fun e => (flowRise (reverseFlow law)
      (direction (reverseSpeed r) ((falling ha hb law).mp e)) (direction (reverseSpeed l) e)).symm)

def Tube (a f : Nat → Nat) (n : Nat) : Prop :=
  ∀ i, i<n → 0<a i ∧ 0<a (i+1) ∧
    Harmonic (a i) (a (i+1)) (f i) (f (i+1)) (f (i+2))

theorem discharge (a f v : Nat → Nat) (n : Nat) (tube : Tube a f n)
    (speed : ∀ i, i≤n → Speed (f i) (f (i+1)) (v i)) :
    a n*v n = a 0*v 0 :=
  chain (fun i => a i*v i) n
    (fun i e =>
      have localLaw := tube i e
      flow localLaw.left localLaw.right.left localLaw.right.right
        (speed i (Nat.le_of_lt e)) (speed (i+1) e))

theorem ordered {R : Type} (r : R → R → Prop) (refl : ∀ x, r x x)
    (trans : ∀ x y z, r x y → r y z → r x z) (f : Nat → R) (n : Nat)
    (first : r (f 0) (f 1))
    (propagate : ∀ i, i<n → r (f i) (f (i+1)) → r (f (i+1)) (f (i+2))) :
    r (f n) (f (n+1)) ∧ ∀ j, j≤n+1 → r (f 0) (f j) ∧ r (f j) (f (n+1)) := by
  induction n with
  | zero =>
    refine ⟨first, fun j e => ?_⟩
    exact Or.elim (Nat.eq_or_lt_of_le e)
      (fun h => by rw [h]; exact ⟨first,refl _⟩)
      (fun h => by rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)]; exact ⟨refl _,first⟩)
  | succ n ih =>
    have prev := ih (fun i e => propagate i (Nat.le_succ_of_le e))
    have now := propagate n (Nat.lt_succ_self n) prev.left
    refine ⟨now, fun j e => ?_⟩
    exact Or.elim (Nat.eq_or_lt_of_le e)
      (fun h => by
        rw [h]
        exact ⟨trans _ _ _ (prev.right _ (Nat.le_refl _)).left now, refl _⟩)
      (fun h =>
        have k := prev.right j (Nat.le_of_lt_succ h)
        ⟨k.left, trans _ _ _ k.right now⟩)

theorem extrema (a f : Nat → Nat) (n : Nat) (law : Tube a f n)
    (i : Nat) (e : i≤n+1) :
    (f 0 ≤ f i ∧ f i ≤ f (n+1)) ∨ (f i ≤ f 0 ∧ f (n+1) ≤ f i) :=
  Or.elim (Nat.le_total (f 0) (f 1))
    (fun up => Or.inl ((ordered (fun x y => x ≤ y) Nat.le_refl (fun _ _ _ => Nat.le_trans)
      f n up (fun j k =>
        have h := law j k
        (rising h.left h.right.left h.right.right).mp)).right i e))
    (fun down => Or.inr ((ordered (fun x y => y ≤ x) Nat.le_refl
      (fun _ _ _ h g => Nat.le_trans g h) f n down (fun j k =>
        have h := law j k
        (falling h.left h.right.left h.right.right).mp)).right i e))

theorem flat (a f : Nat → Nat) (n : Nat) (law : Tube a f n)
    (eq : f 0 = f (n+1)) (i : Nat) (e : i≤n+1) : f i=f 0 :=
  Or.elim (extrema a f n law i e)
    (fun k => Nat.le_antisymm (Nat.le_trans k.right (Nat.le_of_eq eq.symm)) k.left)
    (fun k => Nat.le_antisymm k.left (Nat.le_trans (Nat.le_of_eq eq) k.right))

def higher (x y : Nat) := if x≤y then y else x

theorem higherLimit (x y b : Nat) : higher x y ≤ b ↔ x≤b ∧ y≤b :=
  Decidable.byCases (p := x≤y)
    (fun h => by
      rw [higher, ite_eq_left h]
      exact ⟨fun k => ⟨Nat.le_trans h k,k⟩,fun k => k.right⟩)
    (fun h => by
      rw [higher, ite_eq_right h]
      exact ⟨fun k => ⟨k,Nat.le_trans (Nat.le_of_not_ge h) k⟩,fun k => k.left⟩)

def peak (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | i+1 => higher (peak f i) (f (i+1))

theorem advance (f : Nat → Nat) (i : Nat) :
    peak f (i+1) = higher (peak f i) (f (i+1)) := rfl

theorem peakLimit (f : Nat → Nat) (n b : Nat) : peak f n ≤ b ↔ ∀ i, i≤n → f i≤b := by
  induction n with
  | zero =>
    exact ⟨fun k i e => by rw [Nat.eq_zero_of_le_zero e]; exact k,
      fun k => k 0 (Nat.le_refl _)⟩
  | succ n ih =>
    rw [advance]
    constructor
    · intro k i e
      have pair := (higherLimit ..).mp k
      exact Or.elim (Nat.eq_or_lt_of_le e)
        (fun h => by rw [h]; exact pair.right)
        (fun h => ih.mp pair.left i (Nat.le_of_lt_succ h))
    · intro k
      exact (higherLimit ..).mpr
        ⟨ih.mpr (fun i h => k i (Nat.le_succ_of_le h)),k _ (Nat.le_refl _)⟩

theorem maximum (a f : Nat → Nat) (n : Nat) (law : Tube a f n) :
    peak f (n+1) = higher (f 0) (f (n+1)) := by
  have top := (higherLimit (f 0) (f (n+1)) _).mp (Nat.le_refl _)
  have old := (peakLimit f (n+1) _).mp (Nat.le_refl _)
  exact Nat.le_antisymm
    ((peakLimit ..).mpr (fun i e => Or.elim (extrema a f n law i e)
      (fun k => Nat.le_trans k.right top.right) (fun k => Nat.le_trans k.left top.left)))
    ((higherLimit ..).mpr ⟨old _ (Nat.zero_le _),old _ (Nat.le_refl _)⟩)

theorem regroup (a b c : Nat) : a*b*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

theorem fluxSquare (a v : Nat) : (a*a)*(v*v)=(a*v)*(a*v) := by
  rw [regroup a a, ← regroup a v, regroup a v (a*v), Nat.mul_comm v (a*v)]

theorem coupled (a f p v : Nat → Nat) (n : Nat) (tube : Tube a f n)
    (speed : ∀ i, i≤n → Speed (f i) (f (i+1)) (v i))
    (law : ∀ i, i<n → Momentum (p i) (v i) (p (i+1)) (v (i+1))) :
    a n*a n * head (p 0) (v 0) =
      a n*a n * (p n+p n) + (a 0*v 0)*(a 0*v 0) := by
  rw [← streamline p v n law, head, Nat.mul_add, fluxSquare, discharge a f v n tube speed]

def headWord (p : UInt16) (v : UInt8) : UInt32 :=
  p.toUInt32 + p.toUInt32 + v.toUInt32 * v.toUInt32

def fluxWord (a v : UInt8) : UInt32 := a.toUInt32 * v.toUInt32

def crestWord (x y : UInt8) : UInt8 := if x≤y then y else x

theorem headEquation (p : UInt16) (v : UInt8) :
    headWord p v = p.toUInt32+p.toUInt32+v.toUInt32*v.toUInt32 := rfl

theorem fluxEquation (a v : UInt8) : fluxWord a v = a.toUInt32*v.toUInt32 := rfl

theorem crestEquation (x y : UInt8) : crestWord x y = (if x≤y then y else x) := rfl

theorem exactHead (p : UInt16) (v : UInt8) : (headWord p v).toNat = head p.toNat v.toNat := by
  rw [headEquation]
  have bounded : Reading.Fits p.toUInt32 p.toNat 65535 :=
    ⟨rfl,Nat.le_of_lt_succ (UInt16.toNat_lt p)⟩
  have staticPart := Reading.sum bounded bounded (by decide)
  have dynamicPart := Reading.times (Reading.byte v) (Reading.byte v) (by decide)
  exact (Reading.sum staticPart dynamicPart (by decide)).left

theorem exactFlux (a v : UInt8) : (fluxWord a v).toNat = a.toNat*v.toNat := by
  rw [fluxEquation]
  exact (Reading.times (Reading.byte a) (Reading.byte v) (by decide)).left

theorem exactCrest (x y : UInt8) : (crestWord x y).toNat = higher x.toNat y.toNat := by
  rw [crestEquation,higher]
  exact Decidable.byCases (p := x.toNat ≤ y.toNat)
    (fun h => by rw [ite_eq_left (show x ≤ y from h), ite_eq_left h])
    (fun h => by rw [ite_eq_right (show ¬ x ≤ y from h), ite_eq_right h])

def values (f : Nat → UInt8) (i : Nat) := (f i).toNat

def pressures (p : Nat → UInt16) (i : Nat) := (p i).toNat

def track (f : Nat → UInt8) : Nat → UInt8
  | 0 => f 0
  | i+1 => crestWord (track f i) (f (i+1))

theorem exactTrack (f : Nat → UInt8) (n : Nat) :
    (track f n).toNat = peak (values f) n :=
  Nat.rec (motive := fun i => (track f i).toNat = peak (values f) i) rfl
    (fun i h => (exactCrest (track f i) (f (i+1))).trans
      (congrArg (fun z => higher z (values f (i+1))) h)) n

theorem headRead (p : Nat → UInt16) (v : Nat → UInt8) (n : Nat)
    (law : ∀ i, i<n → Momentum (pressures p i) (values v i)
      (pressures p (i+1)) (values v (i+1))) :
    (headWord (p n) (v n)).toNat = (headWord (p 0) (v 0)).toNat := by
  rw [exactHead, exactHead]
  exact streamline (pressures p) (values v) n law

theorem dischargeRead (a f v : Nat → UInt8) (n : Nat) (tube : Tube (values a) (values f) n)
    (speed : ∀ i, i≤n → Speed (values f i) (values f (i+1)) (values v i)) :
    (fluxWord (a n) (v n)).toNat = (fluxWord (a 0) (v 0)).toNat := by
  rw [exactFlux, exactFlux]
  exact discharge (values a) (values f) (values v) n tube speed

theorem maximumRead (a f : Nat → UInt8) (n : Nat) (tube : Tube (values a) (values f) n) :
    (track f (n+1)).toNat = (crestWord (f 0) (f (n+1))).toNat := by
  rw [exactTrack, exactCrest]
  exact maximum (values a) (values f) n tube

theorem coupledRead (a f v : Nat → UInt8) (p : Nat → UInt16) (n : Nat)
    (tube : Tube (values a) (values f) n)
    (speed : ∀ i, i≤n → Speed (values f i) (values f (i+1)) (values v i))
    (law : ∀ i, i<n → Momentum (pressures p i) (values v i)
      (pressures p (i+1)) (values v (i+1))) :
    (a n).toNat * (a n).toNat * (headWord (p 0) (v 0)).toNat =
      (a n).toNat * (a n).toNat * ((p n).toNat+(p n).toNat) +
      (fluxWord (a 0) (v 0)).toNat * (fluxWord (a 0) (v 0)).toNat := by
  rw [exactHead, exactFlux]
  exact coupled (values a) (values f) (pressures p) (values v) n tube speed law

theorem active :
    Momentum 8 2 2 4 ∧ Harmonic 2 1 0 2 6 ∧ Speed 0 2 2 ∧ Speed 2 6 4 ∧
    headWord 8 2=20 ∧ headWord 2 4=20 ∧ fluxWord 2 2=4 ∧ fluxWord 1 4=4 :=
  ⟨rfl,rfl,Or.inl rfl,Or.inl rfl,rfl,rfl,rfl,rfl⟩

theorem independent :
    (Momentum 3 2 3 2 ∧ Speed 0 2 2 ∧ Speed 2 0 2 ∧ ¬Harmonic 1 1 0 2 0) ∧
    (Harmonic 2 1 0 2 6 ∧ Speed 0 2 2 ∧ Speed 2 6 4 ∧ ¬Momentum 8 2 8 4) :=
  ⟨⟨rfl,Or.inl rfl,Or.inr rfl,by unfold Harmonic; decide⟩,
   ⟨rfl,Or.inl rfl,Or.inl rfl,by unfold Momentum; decide⟩⟩

end StreamTube
