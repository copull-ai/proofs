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

namespace SplitFlow

def fold {R : Type} [Add R] (z : R) (f : Nat → R) : Nat → R
  | 0 => z
  | i+1 => fold z f i + f i

def after {R : Type} [Add R] (l r : Nat → R) (i : Nat) := l i+r (i+2)
def before {R : Type} [Add R] (l r : Nat → R) (i : Nat) := l (i+1)+r (i+1)

section Balance

variable {R : Type} [Add R]
variable (aa : ∀ a b c : R, a+b+c=a+(b+c)) (ac : ∀ a b : R, a+b=b+a)
include aa ac

theorem weave (a b c d : R) : (a+b)+(c+d)=(a+c)+(b+d) := by
  rw [aa,← aa b,ac b c,aa,← aa a]

theorem slide (z : R) (f : Nat → R) (n : Nat) :
    fold z (fun i => f (i+1)) n + f 0 = fold z f n + f n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [fold,fold,aa, ac (f (i+1)),← aa,ih]

theorem linear (z : R) (zero : z+z=z) (f g : Nat → R) (n : Nat) :
    fold z (fun i => f i+g i) n = fold z f n+fold z g n := by
  induction n with
  | zero => exact zero.symm
  | succ i ih =>
    rw [fold,fold,fold,ih,weave aa ac]

theorem telescope (z : R) (zero : z+z=z) (l r : Nat → R) (n : Nat) :
    fold z (after l r) n + (l n+r 1) =
    fold z (before l r) n + (l 0+r (n+1)) := by
  have b : fold z (fun i => r (i+2)) n + r 1 =
      fold z (fun i => r (i+1)) n + r (n+1) :=
    slide aa ac z (fun i => r (i+1)) n
  unfold after before
  rw [linear aa ac z zero l (fun i => r (i+2)),
      linear aa ac z zero (fun i => l (i+1)) (fun i => r (i+1)),
      weave aa ac _ _ (l n),weave aa ac _ _ (l 0), b,slide aa ac z l n]

end Balance

theorem group (a b c : Nat) : a*b*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

theorem spread (a b c : Nat) : (a+b)*c=a*c+b*c := by
  rw [Nat.mul_comm,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

theorem swap (a b c : Nat) : a*b*c=a*c*b := by
  rw [group,Nat.mul_comm b c,← group]

theorem grid (a b : Nat) : (a*a)*(b*b) = (a*b)*(a*b) := by
  rw [group a a, ← group a b, group a b (a*b), Nat.mul_comm b (a*b)]

theorem mesh (a b c d : Nat) : (a+b)+(c+d)=(a+c)+(b+d) :=
  weave Nat.add_assoc Nat.add_comm a b c d

theorem gap {a b : Nat} (h : a≤b) : ∃ d, b=a+d := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step _ ih =>
    obtain ⟨d,k⟩ := ih
    exact ⟨d+1,congrArg Nat.succ k⟩

theorem squareGap (x d : Nat) :
    (x+d)*(x+d)+x*x = ((x+d)*x+(x+d)*x)+d*d := by
  rw [Nat.mul_add, spread x d d,Nat.mul_comm x d,
    Nat.add_assoc, Nat.add_comm (d*x+d*d),← Nat.add_assoc (x*x),← spread x d x,
    ← Nat.add_assoc]

theorem am (a b : Nat) (ne : a ≠ b) : a*b+a*b < a*a+b*b := by
  have step : ∀ i j : Nat, i<j → j*i+j*i < j*j+i*i := by
    intro i j h
    obtain ⟨d,e⟩ := gap (Nat.le_of_lt h)
    have pos : 0<d := Nat.pos_of_ne_zero (fun k => by rw [e,k] at h; exact Nat.lt_irrefl _ h)
    rw [e,squareGap]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos pos pos)
  exact Or.elim (Nat.le_total a b)
    (fun h => by rw [Nat.mul_comm a b,Nat.add_comm (a*a)]; exact step a b (Nat.lt_of_le_of_ne h ne))
    (fun h => step b a (Nat.lt_of_le_of_ne h (fun k => ne k.symm)))

def low {R : Type} [Add R] [Mul R] (m b x : R) := m*(b*x)+m*(b*x)
def high {R : Type} [Add R] [Mul R] (r e b x : R) := e*(b*b)+r*(x*x)

theorem beamTest (c v b x : Nat) :
    low (c*v) b x ≤ high c (c*v*v) b x ∧
    (0<c → v*b ≠ x → low (c*v) b x < high c (c*v*v) b x) := by
  unfold low high
  rw [group c v v, group c (v*v), grid, ← Nat.mul_add c ((v*b)*(v*b)),
    group c v (b*x), ← group v b x,← Nat.mul_add c]
  constructor
  · exact Nat.mul_le_mul_left c (Decidable.byCases (p:=v*b=x)
      (fun h => by rw [h]; exact Nat.le_refl _) (fun h => Nat.le_of_lt (am _ _ h)))
  · intro pos ne
    exact Nat.mul_lt_mul_of_pos_left (am _ _ ne) pos

theorem combine {R : Type} [Add R] [Mul R]
    (aa : ∀ a b c : R, a+b+c=a+(b+c)) (ac : ∀ a b : R, a+b=b+a)
    (splitMul : ∀ a b c : R, (a+b)*c=a*c+b*c) (r m e s n f b x : R) :
    low (m+n) b x = low m b x + low n b x ∧
    high (r+s) (e+f) b x = high r e b x + high s f b x := by
  unfold low high
  rw [splitMul,splitMul e,splitMul r,weave aa ac (m*_) (n*_),weave aa ac (e*_) (f*_)]
  exact ⟨rfl,rfl⟩

theorem pairTest (c d v w b x : Nat) :
    low (c*v+d*w) b x ≤ high (c+d) (c*v*v+d*w*w) b x ∧
    (0<c → 0<d → v<w → 0<b →
      low (c*v+d*w) b x < high (c+d) (c*v*v+d*w*w) b x) := by
  have u := beamTest c v b x
  have t := beamTest d w b x
  have k := combine Nat.add_assoc Nat.add_comm spread c (c*v) (c*v*v) d (d*w) (d*w*w) b x
  rw [k.left,k.right]
  refine ⟨Nat.add_le_add u.left t.left, ?_⟩
  intro hc hd sep hb
  exact Decidable.byCases (p:=v*b=x)
    (fun h => Nat.add_lt_add_of_le_of_lt u.left
      (t.right hd (fun e => Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_right sep hb) (h.trans e.symm))))
    (fun h => Nat.add_lt_add_of_lt_of_le (u.right hc h) t.left)

theorem determinant {r m e : Nat} (h : low m r m < high r e r m) : m*m < r*e := by
  unfold low high at h
  have a : m*(r*m)=r*(m*m) := by rw [← group,Nat.mul_comm m r,group]
  have b : e*(r*r) = r*(r*e) := by rw [Nat.mul_comm,group]
  rw [a,b] at h
  exact Nat.lt_of_not_ge (fun k => Nat.not_le_of_lt h (Nat.add_le_add_right (Nat.mul_le_mul_left r k) _))

theorem positive (a b c d v w x y : Nat) (ha : 0<a) (hb : 0<b) (sep : v<w) :
    (a*v+b*w+(c*x+d*y))*(a*v+b*w+(c*x+d*y)) <
    (a+b+(c+d))*(a*v*v+b*w*w+(c*x*x+d*y*y)) := by
  let R := a+b+(c+d)
  let M := a*v+b*w+(c*x+d*y)
  have p : 0<R := Nat.lt_of_lt_of_le ha
    (Nat.le_trans (Nat.le_add_right a b) (Nat.le_add_right (a+b) (c+d)))
  have k := combine Nat.add_assoc Nat.add_comm spread (a+b) (a*v+b*w) (a*v*v+b*w*w) (c+d) (c*x+d*y) (c*x*x+d*y*y) R M
  apply determinant
  rw [k.left,k.right]
  exact Nat.add_lt_add_of_lt_of_le ((pairTest a b v w R M).right ha hb sep p)
    (pairTest c d x y R M).left

end SplitFlow

namespace SplitFlow

theorem strip (k a b : Nat) (h : k+a=k+b) : a=b := by
  induction k with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ k ih => rw [Nat.succ_add, Nat.succ_add] at h; exact ih (Nat.succ.inj h)

theorem gas (y x d : Nat) (sep : y=x+d) :
    (y*y+x*x)+(y*y+x*x) = (y+x)*(y+x)+d*d ∧
    (y*y*y+x*x*x)+(y*y*y+x*x*x) = (y+x)*((y*y+x*x)+d*d) := by
  have t : y*y+x*x = (y*x+y*x)+d*d := by rw [sep,squareGap]
  constructor
  · have s : (y+x)*(y+x)=(y*y+x*x)+(y*x+y*x) := by
      rw [spread, Nat.mul_add,Nat.mul_add, Nat.mul_comm x y,
        Nat.add_comm (y*x) (x*x),mesh]
    rw [s,Nat.add_assoc (y*y+x*x),← t]
  · have mix : (y+x)*(y*x)+(y*y*y+x*x*x) = (y+x)*(y*y+x*x) := by
      have u : (y+x)*(y*x)=y*y*x+x*x*y := by
        rw [spread,← group, Nat.mul_comm y x,← group x]
      rw [u,Nat.mul_add,spread,spread,
          Nat.mul_comm y (y*y),Nat.mul_comm x (x*x),
          Nat.mul_comm x (y*y),Nat.mul_comm y (x*x),mesh,
          Nat.add_comm (y*y*x)]
    have s : y*y*y+x*x*x=(y+x)*(y*x+d*d) := by
      apply strip ((y+x)*(y*x))
      rw [mix,t,Nat.add_assoc (y*x),Nat.mul_add (y+x) (y*x)]
    rw [s,← Nat.mul_add,mesh (y*x) (d*d),t,← Nat.add_assoc (y*x+y*x)]

structure Gas where
  r : Nat
  v : Nat
  w : Nat

def east (a v : Nat) := a+v
def west (a v : Nat) := a-v

def shot (g : Nat → Nat → Nat) (c : Nat → Nat) (s : Gas) :=
  g (c s.v*s.r) s.v + g (c s.w*s.r) s.w

def mass (c _ : Nat) := c
def momentum (c v : Nat) := c*v
def energy (c v : Nat) := c*v*v

def Plus (a : Nat) (s : Nat → Gas) (g : Nat → Nat → Nat) (i : Nat) :=
  shot g (east a) (s i)
def Minus (a : Nat) (s : Nat → Gas) (g : Nat → Nat → Nat) (i : Nat) :=
  shot g (west a) (s i)

def Wide (a : Nat) (s : Gas) : Prop := s.v≤a ∧ s.w≤a

def Linear (g : Nat → Nat → Nat) := ∀ b c v, g (b+c) v = g b v + g c v

theorem massLine : Linear mass := fun _ _ _ => rfl
theorem momentumLine : Linear momentum := spread
theorem energyLine : Linear energy := by
  intro b c v
  unfold energy
  rw [spread,spread]

theorem subTail (c a : Nat) : (c+a)-a=c := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Nat.add_succ,Nat.succ_sub_succ]
    exact ih

theorem difference {a v : Nat} (h : v≤a) : (a-v)+v=a := by
  obtain ⟨d,k⟩ := gap h
  rw [k,Nat.add_comm v d,subTail]

theorem shares {a v : Nat} (h : v≤a) : east a v + west a v = a+a := by
  unfold east west
  rw [Nat.add_assoc,Nat.add_comm v,difference h]

theorem source {a : Nat} {s : Gas} (wide : Wide a s)
    (g : Nat → Nat → Nat) (lin : Linear g) :
    shot g (east a) s + shot g (west a) s = shot g (fun _ => a+a) s := by
  unfold shot
  rw [mesh,← lin,← lin,← spread,← spread,shares wide.left,shares wide.right]

def updated (a : Nat) (s : Nat → Gas) (g : Nat → Nat → Nat) :=
  after (Plus a s g) (Minus a s g)

def old (a : Nat) (s : Nat → Gas) (g : Nat → Nat → Nat) (i : Nat) :=
  shot g (fun _ => a+a) (s (i+1))

theorem replace (f g : Nat → Nat) (n : Nat) (h : ∀ i, i<n → f i=g i) :
    fold 0 f n=fold 0 g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fold,fold,h n (Nat.lt_succ_self _),ih (fun i e => h i (Nat.le_succ_of_le e))]

theorem balance (a : Nat) (s : Nat → Gas) (n : Nat)
    (wide : ∀ i, i<n → Wide a (s (i+1)))
    (g : Nat → Nat → Nat) (lin : Linear g) :
    fold 0 (updated a s g) n + (Plus a s g n+Minus a s g 1) =
    fold 0 (old a s g) n + (Plus a s g 0+Minus a s g (n+1)) := by
  have t := telescope Nat.add_assoc Nat.add_comm 0 rfl (Plus a s g) (Minus a s g) n
  rw [replace (before (Plus a s g) (Minus a s g)) (old a s g) n (fun i e => source (wide i e) g lin)] at t
  exact t

theorem internal (a : Nat) (s : Nat → Gas) (i : Nat)
    (pos : 0<a) (wet : 0<(s i).r) (sep : (s i).v < (s i).w) :
    updated a s momentum i * updated a s momentum i <
      updated a s mass i * updated a s energy i :=
  positive (east a (s i).v*(s i).r) (east a (s i).w*(s i).r)
    (west a (s (i+2)).v*(s (i+2)).r) (west a (s (i+2)).w*(s (i+2)).r)
    (s i).v (s i).w (s (i+2)).v (s (i+2)).w
    (Nat.mul_pos (Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _)) wet)
    (Nat.mul_pos (Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _)) wet) sep

theorem density (a : Nat) (s : Nat → Gas) (i : Nat)
    (pos : 0<a) (wet : 0<(s i).r) : 0<updated a s mass i :=
  Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.lt_of_lt_of_le pos (Nat.le_add_right a (s i).v)) wet)
    (Nat.le_trans (Nat.le_add_right _ (east a (s i).w*(s i).r))
      (Nat.le_add_right _ (Minus a s mass (i+2))))

theorem advance (x : Nat → Nat) (outgoing incoming : Nat → Nat) (t : Nat)
    (step : ∀ i, i<t → x (i+1)+outgoing i=x i+incoming i) :
    x t + fold 0 outgoing t=x 0+fold 0 incoming t := by
  induction t with
  | zero => rfl
  | succ i ih =>
    rw [fold,fold, Nat.add_comm (fold 0 outgoing i),← Nat.add_assoc,
      step i (Nat.lt_succ_self _),Nat.add_right_comm,
      ih (fun j e => step j (Nat.le_succ_of_le e)),Nat.add_assoc]

theorem period (a : Nat) (s : Nat → Nat → Gas) (n t : Nat)
    (g : Nat → Nat → Nat) (lin : Linear g)
    (wide : ∀ j, j<t → ∀ i, i<n → Wide a (s j (i+1)))
    (matchStep : ∀ j, j<t → ∀ i, i<n → old a (s (j+1)) g i=updated a (s j) g i) :
    fold 0 (old a (s t) g) n + fold 0 (fun j => Plus a (s j) g n+Minus a (s j) g 1) t =
    fold 0 (old a (s 0) g) n + fold 0 (fun j => Plus a (s j) g 0+Minus a (s j) g (n+1)) t := by
  apply advance (fun j => fold 0 (old a (s j) g) n)
  intro j e
  rw [replace _ _ n (matchStep j e)]
  exact balance a (s j) n (wide j e) g lin

theorem sharp (a v : Nat) : east a v+west a v=a+a ↔ v≤a :=
  ⟨fun h => Nat.le_of_not_gt (fun e =>
      Nat.not_lt_of_ge (Nat.le_of_eq h)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left e a) (Nat.le_add_right _ _))),shares⟩

def cold (i : Nat) : Gas := if i=0 then ⟨1,0,0⟩ else ⟨1,0,3⟩

theorem collapse :
    0<updated 3 cold mass 0 ∧
    updated 3 cold momentum 0 * updated 3 cold momentum 0 =
      updated 3 cold mass 0 * updated 3 cold energy 0 :=
  ⟨show 0<9 from by decide,rfl⟩

end SplitFlow

namespace SplitFlow

def rightMass (a r v : UInt8) : UInt16 := (a+v).toUInt16*r.toUInt16
def leftMass (a r v : UInt8) : UInt16 := (a-v).toUInt16*r.toUInt16
def rightMomentum (a r v : UInt8) : UInt32 := (rightMass a r v).toUInt32*v.toUInt32
def leftMomentum (a r v : UInt8) : UInt32 := (leftMass a r v).toUInt32*v.toUInt32
def rightEnergy (a r v : UInt8) : UInt32 := rightMomentum a r v*v.toUInt32
def leftEnergy (a r v : UInt8) : UInt32 := leftMomentum a r v*v.toUInt32

theorem rightM (a r v : UInt8) : rightMass a r v = (a+v).toUInt16*r.toUInt16 := rfl
theorem leftM (a r v : UInt8) : leftMass a r v = (a-v).toUInt16*r.toUInt16 := rfl
theorem rightJ (a r v : UInt8) :
    rightMomentum a r v = (rightMass a r v).toUInt32*v.toUInt32 := rfl
theorem leftJ (a r v : UInt8) :
    leftMomentum a r v = (leftMass a r v).toUInt32*v.toUInt32 := rfl
theorem rightE (a r v : UInt8) :
    rightEnergy a r v = rightMomentum a r v*v.toUInt32 := rfl
theorem leftE (a r v : UInt8) :
    leftEnergy a r v = leftMomentum a r v*v.toUInt32 := rfl

def er (a v : UInt8) := (a.toNat+v.toNat)%256
def el (a v : UInt8) := (256-v.toNat+a.toNat)%256

theorem small (x y : UInt8) :
    (x.toUInt16*y.toUInt16).toNat = x.toNat*y.toNat :=
  Reading.noWrap (x:=x.toNat*y.toNat) (n:=65536)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Reading.byte x).right (Reading.byte y).right) (by decide))

theorem exactRightM (a r v : UInt8) : (rightMass a r v).toNat = er a v*r.toNat := by
  rw [rightM]
  exact small (a+v) r

theorem exactLeftM (a r v : UInt8) : (leftMass a r v).toNat = el a v*r.toNat := by
  rw [leftM]
  exact small (a-v) r

theorem baseFit (u : UInt16) {x : Nat} (h : u.toNat=x) :
    Reading.Fits u.toUInt32 x 65535 :=
  ⟨h,by rw [← h]; exact Nat.le_of_lt_succ (UInt16.toNat_lt u)⟩

theorem exactRightJ (a r v : UInt8) :
    Reading.Fits (rightMomentum a r v) (er a v*r.toNat*v.toNat) (65535*255) := by
  rw [rightJ]
  exact Reading.times (baseFit _ (exactRightM a r v)) (Reading.byte v) (by decide)

theorem exactLeftJ (a r v : UInt8) :
    Reading.Fits (leftMomentum a r v) (el a v*r.toNat*v.toNat) (65535*255) := by
  rw [leftJ]
  exact Reading.times (baseFit _ (exactLeftM a r v)) (Reading.byte v) (by decide)

theorem exactRightE (a r v : UInt8) :
    (rightEnergy a r v).toNat = er a v*r.toNat*v.toNat*v.toNat := by
  rw [rightE]
  exact (Reading.times (exactRightJ a r v) (Reading.byte v) (by decide)).left

theorem exactLeftE (a r v : UInt8) :
    (leftEnergy a r v).toNat = el a v*r.toNat*v.toNat*v.toNat := by
  rw [leftE]
  exact (Reading.times (exactLeftJ a r v) (Reading.byte v) (by decide)).left

theorem goSmall {n x : Nat} (h : x<n) (p : 0<n) (k : Nat) (t : x<k) :
    Nat.modCore.go n p k x t=x := by
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero x t)
  | succ k =>
    rw [Nat.modCore.go]
    exact dite_eq_right (Nat.not_le_of_gt h)

theorem oneLap {n x : Nat} (h : x<n+1) : ((n+1)+x)%(n+1)=x := by
  rw [Nat.add_comm]
  change (if n+1 ≤ x+(n+1) then _ else _) = _
  rw [ite_eq_left (Nat.le_add_left _ _)]
  change Nat.modCore (x+(n+1)) (n+1) = _
  unfold Nat.modCore
  rw [dite_eq_left (Nat.zero_lt_succ n),Nat.modCore.go,dite_eq_left (Nat.le_add_left _ _)]
  exact (goSmall (by rw [subTail]; exact h) _ _ _).trans (subTail x (n+1))

def Clear (a v : UInt8) := v.toNat≤a.toNat ∧ a.toNat+v.toNat<256

theorem limits (a v : UInt8) (h : Clear a v) :
    er a v=east a.toNat v.toNat ∧ el a v=west a.toNat v.toNat := by
  have q : 256-v.toNat+a.toNat = 256+(a.toNat-v.toNat) := by
    have d := difference h.left
    have k := difference (Nat.le_of_lt (UInt8.toNat_lt v))
    calc
      _ = 256-v.toNat+((a.toNat-v.toNat)+v.toNat) := congrArg (fun z => 256-v.toNat+z) d.symm
      _ = _ := by rw [Nat.add_comm (a.toNat-_),← Nat.add_assoc,k]
  exact ⟨Reading.noWrap h.right,by
    unfold el west
    rw [q,oneLap (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (UInt8.toNat_lt a))]⟩

end SplitFlow

namespace SplitFlow

structure Bits where
  r : UInt8
  v : UInt8
  w : UInt8

def observe (s : Nat → Bits) (i : Nat) : Gas :=
  ⟨(s i).r.toNat,(s i).v.toNat,(s i).w.toNat⟩

def Domain (a : UInt8) (s : Nat → Bits) := ∀ i, Clear a (s i).v ∧ Clear a (s i).w

abbrev Sensor := UInt8 → UInt8 → UInt8 → Nat

def read (f : Sensor) (a : UInt8) (s : Nat → Bits) (i : Nat) :=
  f a (s i).r (s i).v + f a (s i).r (s i).w

def packet (f g : Sensor) (a : UInt8) (s : Nat → Bits) :=
  after (read f a s) (read g a s)

def Match (f g : Sensor) (u : Nat → Nat → Nat) :=
  ∀ a r v, Clear a v →
    f a r v = u (east a.toNat v.toNat*r.toNat) v.toNat ∧
    g a r v = u (west a.toNat v.toNat*r.toNat) v.toNat

def mr : Sensor := fun a r v => (rightMass a r v).toNat
def ml : Sensor := fun a r v => (leftMass a r v).toNat
def jr : Sensor := fun a r v => (rightMomentum a r v).toNat
def jl : Sensor := fun a r v => (leftMomentum a r v).toNat
def br : Sensor := fun a r v => (rightEnergy a r v).toNat
def bl : Sensor := fun a r v => (leftEnergy a r v).toNat

theorem massMatch : Match mr ml mass := by
  intro a r v h
  have t := limits a v h
  unfold mr ml mass
  rw [exactRightM,exactLeftM,t.left,t.right]
  exact ⟨rfl,rfl⟩

theorem momentumMatch : Match jr jl momentum := by
  intro a r v h
  have t := limits a v h
  unfold jr jl momentum
  rw [(exactRightJ ..).left,(exactLeftJ ..).left,t.left,t.right]
  exact ⟨rfl,rfl⟩

theorem energyMatch : Match br bl energy := by
  intro a r v h
  have t := limits a v h
  unfold br bl energy
  rw [exactRightE,exactLeftE,t.left,t.right]
  exact ⟨rfl,rfl⟩

theorem addEq {a b c d : Nat} (h : a=b) (k : c=d) : a+c=b+d := by rw [h,k]

theorem exactCells {f g : Sensor} {u : Nat → Nat → Nat} (valid : Match f g u)
    {a : UInt8} {s : Nat → Bits} (safe : Domain a s) (i : Nat) :
    read f a s i = Plus a.toNat (observe s) u i ∧
    read g a s i = Minus a.toNat (observe s) u i :=
  have k := valid _ (s i).r _ (safe i).left
  have t := valid _ (s i).r _ (safe i).right
  ⟨addEq k.left t.left,addEq k.right t.right⟩

theorem exactPacket {f g : Sensor} {u : Nat → Nat → Nat} (valid : Match f g u)
    {a : UInt8} {s : Nat → Bits} (safe : Domain a s) (i : Nat) :
    packet f g a s i = updated a.toNat (observe s) u i :=
  addEq (exactCells valid safe i).left (exactCells valid safe (i+2)).right

def Budget (f g : Sensor) (u : Nat → Nat → Nat) (a : UInt8) (s : Nat → Bits) (n : Nat) :=
  fold 0 (packet f g a s) n + (read f a s n + read g a s 1) =
  fold 0 (old a.toNat (observe s) u) n + (read f a s 0 + read g a s (n+1))

theorem closeBudget {f g : Sensor} {u : Nat → Nat → Nat} (lin : Linear u)
    (valid : Match f g u) {a : UInt8} {s : Nat → Bits} (safe : Domain a s) (n : Nat) :
    Budget f g u a s n := by
  unfold Budget
  rw [replace (packet f g a s) (updated a.toNat (observe s) u) n
    (fun i _ => exactPacket valid safe i), (exactCells valid safe n).left,
    (exactCells valid safe 1).right,(exactCells valid safe 0).left,
    (exactCells valid safe (n+1)).right]
  exact balance _ _ n (fun i _ => ⟨(safe (i+1)).left.left,(safe (i+1)).right.left⟩) u lin

theorem massRead (a : UInt8) (s : Nat → Bits) (n : Nat) (safe : Domain a s) :
    Budget mr ml mass a s n := closeBudget massLine massMatch safe n

theorem momentumRead (a : UInt8) (s : Nat → Bits) (n : Nat) (safe : Domain a s) :
    Budget jr jl momentum a s n := closeBudget momentumLine momentumMatch safe n

theorem energyRead (a : UInt8) (s : Nat → Bits) (n : Nat) (safe : Domain a s) :
    Budget br bl energy a s n := closeBudget energyLine energyMatch safe n

theorem densityRead (a : UInt8) (s : Nat → Bits) (i : Nat) (safe : Domain a s)
    (pos : 0<a.toNat) (wet : 0<(s i).r.toNat) : 0<packet mr ml a s i := by
  rw [exactPacket massMatch safe]
  exact density _ _ i pos wet

theorem positiveRead (a : UInt8) (s : Nat → Bits) (i : Nat) (safe : Domain a s)
    (pos : 0<a.toNat) (wet : 0<(s i).r.toNat) (sep : (s i).v.toNat<(s i).w.toNat) :
    packet jr jl a s i * packet jr jl a s i < packet mr ml a s i * packet br bl a s i := by
  rw [exactPacket momentumMatch safe,exactPacket massMatch safe,exactPacket energyMatch safe]
  exact internal _ _ i pos wet sep

theorem mixedTime {f g : Sensor} {u : Nat → Nat → Nat} (lin : Linear u) (valid : Match f g u) (a : UInt8) (s : Nat → Nat → Bits) (n t : Nat)
    (safe : ∀ j, j<t → Domain a (s j))
    (step : ∀ j, j<t → ∀ i, i<n →
      old a.toNat (observe (s (j+1))) u i=packet f g a (s j) i) :
    fold 0 (old a.toNat (observe (s t)) u) n +
      fold 0 (fun j => read f a (s j) n + read g a (s j) 1) t =
    fold 0 (old a.toNat (observe (s 0)) u) n +
      fold 0 (fun j => read f a (s j) 0 + read g a (s j) (n+1)) t := by
  apply advance (fun j => fold 0 (old a.toNat (observe (s j)) u) n)
  intro j e
  rw [replace _ _ n (step j e)]
  exact closeBudget lin valid (safe j e) n

theorem massTime (a : UInt8) (s : Nat → Nat → Bits) (n t : Nat)
    (safe : ∀ j, j<t → Domain a (s j))
    (step : ∀ j, j<t → ∀ i, i<n →
      old a.toNat (observe (s (j+1))) mass i=packet mr ml a (s j) i) :
    fold 0 (old a.toNat (observe (s t)) mass) n +
      fold 0 (fun j => read mr a (s j) n + read ml a (s j) 1) t =
    fold 0 (old a.toNat (observe (s 0)) mass) n +
      fold 0 (fun j => read mr a (s j) 0 + read ml a (s j) (n+1)) t :=
  mixedTime massLine massMatch a s n t safe step

theorem momentumTime (a : UInt8) (s : Nat → Nat → Bits) (n t : Nat)
    (safe : ∀ j, j<t → Domain a (s j))
    (step : ∀ j, j<t → ∀ i, i<n →
      old a.toNat (observe (s (j+1))) momentum i=packet jr jl a (s j) i) :
    fold 0 (old a.toNat (observe (s t)) momentum) n +
      fold 0 (fun j => read jr a (s j) n + read jl a (s j) 1) t =
    fold 0 (old a.toNat (observe (s 0)) momentum) n +
      fold 0 (fun j => read jr a (s j) 0 + read jl a (s j) (n+1)) t :=
  mixedTime momentumLine momentumMatch a s n t safe step

theorem energyTime (a : UInt8) (s : Nat → Nat → Bits) (n t : Nat)
    (safe : ∀ j, j<t → Domain a (s j))
    (step : ∀ j, j<t → ∀ i, i<n →
      old a.toNat (observe (s (j+1))) energy i=packet br bl a (s j) i) :
    fold 0 (old a.toNat (observe (s t)) energy) n +
      fold 0 (fun j => read br a (s j) n + read bl a (s j) 1) t =
    fold 0 (old a.toNat (observe (s 0)) energy) n +
      fold 0 (fun j => read br a (s j) 0 + read bl a (s j) (n+1)) t :=
  mixedTime energyLine energyMatch a s n t safe step

theorem exampleStep :
    rightMass 4 2 3=14 ∧ leftMass 4 2 3=2 ∧ rightMomentum 4 2 3=42 ∧
    leftMomentum 4 2 3=6 ∧ rightEnergy 4 2 3=126 ∧ leftEnergy 4 2 3=18 ∧
    rightMass 255 1 1=0 ∧ leftMass 0 1 1=255 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end SplitFlow
