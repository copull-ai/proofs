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

end Reading

namespace CycleHodge

structure Triple (R : Type) where
  x : R
  y : R
  z : R

def uniform {R : Type} (a : R) : Triple R := ⟨a,a,a⟩

def total {R : Type} [Add R] (u : Triple R) := u.x+u.y+u.z

def triple {R : Type} [Add R] (a : R) := a+a+a

def dilate {R : Type} [Add R] (u : Triple R) : Triple R :=
  ⟨triple u.x, triple u.y, triple u.z⟩

def project {R : Type} [Add R] (u : Triple R) : Triple R := uniform (total u)

def Solenoidal {R : Type} (u : Triple R) := u.x=u.y ∧ u.y=u.z

def dot {R : Type} [Add R] [Mul R] (u v : Triple R) := u.x*v.x+u.y*v.y+u.z*v.z

def Gradient {R : Type} [Add R] (u v p : Triple R) : Prop :=
  u.x+p.x=v.x+p.y ∧ u.y+p.y=v.y+p.z ∧ u.z+p.z=v.z+p.x

theorem telescope {R : Type} [Add R]
    (assoc : ∀ a b c : R, (a+b)+c=a+(b+c))
    (comm : ∀ a b : R, a+b=b+a)
    (cancel : ∀ a b c : R, a+c=b+c → a=b)
    {u v p : Triple R} (e : Gradient u v p) : total u=total v := by
  have regroup (a b c d : R) : a+b+(c+d)=a+c+(b+d) := by
    rw [assoc, ← assoc b, comm b c, assoc c, ← assoc]
  have changeOrder (a b c x y z : R) :
      a+b+c+(x+y+z) = (a+x)+(b+y)+(c+z) := by
    rw [regroup (a+b) c (x+y) z, regroup a b x y]
  unfold total
  apply cancel _ _ (p.x+p.y+p.z)
  rw [changeOrder u.x, e.left, e.right.left, e.right.right, ← changeOrder, assoc p.y,
    comm p.z p.x, ← assoc p.y, comm p.y p.x]

theorem orthogonal {R : Type} [Add R] [Mul R]
    (assoc : ∀ a b c : R, (a+b)+c=a+(b+c))
    (comm : ∀ a b : R, a+b=b+a)
    (cancel : ∀ a b c : R, a+c=b+c → a=b)
    (distrib : ∀ a b c : R, (a+b)*c=a*c+b*c)
    {u v p : Triple R} (e : Gradient u v p)
    (w : Triple R) (h : Solenoidal w) : dot u w=dot v w := by
  have pair (a : Triple R) : dot a w = total a * w.z := by
    unfold dot total
    rw [h.left, h.right, distrib, distrib]
  rw [pair u, pair v, telescope assoc comm cancel e]

theorem cancelTail (a b c : Nat) (h : a+c = b+c) : a=b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.succ.inj h)

theorem distrib (a b c : Nat) : (a+b)*c=a*c+b*c := by
  rw [Nat.mul_comm (a+b), Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

def vertex (a b : Nat) := a+a+b

def pressure (u : Triple Nat) : Triple Nat :=
  ⟨vertex u.z u.y, vertex u.x u.z, vertex u.y u.x⟩

theorem edge (x y z : Nat) :
    triple x + vertex z y = (x+y+z) + vertex x z := by
  unfold triple vertex
  rw [← Nat.add_assoc, ← Nat.add_assoc, Nat.add_right_comm (x+x+x+z) z y,
    Nat.add_right_comm (x+x+x) z y, Nat.add_right_comm (x+x) x y,
    Nat.add_right_comm x x y, ← Nat.add_assoc (x+y+z), ← Nat.add_assoc (x+y+z),
    Nat.add_right_comm (x+y) z x, Nat.add_right_comm (x+y+x) z x]

theorem split (u : Triple Nat) : Gradient (dilate u) (project u) (pressure u) := by
  have rotate (a b c : Nat) : a+b+c=b+c+a := by rw [Nat.add_assoc, Nat.add_comm a]
  refine ⟨edge _ _ _, ?_, ?_⟩
  · change triple u.y + vertex u.x u.z = (u.x+u.y+u.z) + vertex u.y u.x
    rw [rotate u.x]
    exact edge _ _ _
  · change triple u.z + vertex u.y u.x = (u.x+u.y+u.z) + vertex u.z u.y
    rw [← rotate u.z]
    exact edge _ _ _

theorem free {R : Type} [Add R] (u : Triple R) : Solenoidal (project u) := ⟨rfl,rfl⟩

theorem repeatProjection {R : Type} [Add R] (u : Triple R) :
    project (project u) = dilate (project u) := rfl

theorem residual (u w : Triple Nat) (h : Solenoidal w) :
    dot (dilate u) w=dot (project u) w :=
  orthogonal Nat.add_assoc Nat.add_comm cancelTail distrib (split u) w h

theorem strictTriple {a b : Nat} (h : a < b) : triple a < triple b :=
  Nat.add_lt_add (Nat.add_lt_add h h) h

theorem uniqueTriple {a b : Nat} (h : triple a = triple b) : a=b :=
  Nat.le_antisymm
    (Nat.le_of_not_gt (fun k => Nat.not_lt_of_ge (Nat.le_of_eq h) (strictTriple k)))
    (Nat.le_of_not_gt (fun k => Nat.not_lt_of_ge (Nat.le_of_eq h.symm) (strictTriple k)))

theorem fixed (u : Triple Nat) : project u = dilate u ↔ Solenoidal u := by
  constructor
  · intro h
    have same := free u
    rw [h] at same
    exact ⟨uniqueTriple same.left, uniqueTriple same.right⟩
  · intro h
    change uniform (u.x+u.y+u.z) = Triple.mk (triple u.x) (triple u.y) (triple u.z)
    rw [h.left,h.right]
    rfl

theorem unique (u : Triple Nat) (a : Nat) :
    (∀ w, Solenoidal w → dot (dilate u) w = dot (uniform a) w) ↔ a=total u := by
  constructor
  · intro h
    have pair (b : Nat) : dot (uniform b) (uniform 1) = triple b := by
      change b*1+b*1+b*1 = _
      rw [Nat.mul_one]
      rfl
    have e := (h (uniform 1) ⟨rfl,rfl⟩).symm.trans (residual u (uniform 1) ⟨rfl,rfl⟩)
    exact uniqueTriple ((pair a).symm.trans (e.trans (pair _)))
  · intro h w hw
    rw [h]
    exact residual u w hw

theorem diagonal (a b c d e f g h i : Nat) :
    a+b+c+(d+e+f)+(g+h+i) = b+d+(f+h)+(g+c)+(a+e+i) := by
  repeat rw [Nat.add_assoc]
  rw [Nat.add_left_comm a b, Nat.add_left_comm c d, Nat.add_left_comm a d,
    Nat.add_left_comm e f, Nat.add_left_comm c f, Nat.add_left_comm a f,
    Nat.add_left_comm g h, Nat.add_left_comm e h, Nat.add_left_comm c h,
    Nat.add_left_comm a h, Nat.add_left_comm e g, Nat.add_left_comm c g,
    Nat.add_left_comm a g, Nat.add_left_comm a c]

theorem tripleNorm (a b c : Nat) :
    (a+b+c)+(a+b+c)+(a+b+c) = (a+b+(b+c)+(c+a))+(a+b+c) := by
  have t : a+b+c+(a+b+c) = a+b+(b+c)+(c+a) := by
    rw [Nat.add_assoc (a+b), Nat.add_assoc a b c, ← Nat.add_assoc c a, Nat.add_comm (c+a) (b+c),
      ← Nat.add_assoc]
  rw [t]

theorem orderedProduct {a b : Nat} (h : a ≤ b) : a*b+b*a ≤ a*a+b*b := by
  obtain ⟨d,hd⟩ := Nat.le.dest h
  have e : a*(a+d)+(a+d)*a+d*d = a*a+(a+d)*(a+d) := by
    rw [Nat.mul_add, Nat.mul_add, distrib, distrib]
    rw [Nat.add_right_comm (a*a) (a*d) (a*a+d*a), Nat.add_assoc, Nat.add_assoc]
  rw [← hd]
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e)

theorem product (a b : Nat) : a*b+b*a ≤ a*a+b*b :=
  Or.elim (Nat.le_total a b) orderedProduct
    (fun h => by rw [Nat.add_comm (a*b), Nat.add_comm (a*a)]; exact orderedProduct h)

theorem contraction (u : Triple Nat) : total u * total u ≤ triple (dot u u) := by
  let x := u.x
  let y := u.y
  let z := u.z
  have pairs := Nat.add_le_add (Nat.add_le_add (product x y) (product y z)) (product z x)
  have bound := Nat.add_le_add_right pairs (x*x+y*y+z*z)
  have source : total u * total u = (x*y+y*x+(y*z+z*y)+(z*x+x*z)) + (x*x+y*y+z*z) := by
    change (x+y+z)*(x+y+z) = _
    rw [distrib, distrib, Nat.mul_add, Nat.mul_add x, Nat.mul_add y, Nat.mul_add y,
      Nat.mul_add z, Nat.mul_add z]
    exact diagonal _ _ _ _ _ _ _ _ _
  have target : triple (dot u u) = (x*x+y*y+(y*y+z*z)+(z*z+x*x)) + (x*x+y*y+z*z) := by
    change (x*x+y*y+z*z)+(x*x+y*y+z*z)+(x*x+y*y+z*z) = _
    exact tripleNorm _ _ _
  rw [source, target]
  exact bound

def stir {R : Type} (u : Triple R) (c : Nat) : Triple R :=
  if c=0 then ⟨u.y,u.x,u.z⟩ else ⟨u.x,u.z,u.y⟩

def run {R : Type} (u : Triple R) (c : Nat → Nat) : Nat → Triple R
  | 0 => u
  | i+1 => stir (run u c i) (c i)

theorem advance {R : Type} (u : Triple R) (c : Nat → Nat) (i : Nat) :
    run u c (i+1) = stir (run u c i) (c i) := rfl

theorem kick (u : Triple Nat) (c : Nat) : ∃ p, Gradient (stir u c) u p := by
  unfold stir
  exact Decidable.byCases (p := c=0)
    (fun h => by
      rw [ite_eq_left h]
      exact ⟨⟨u.x,u.y,u.x⟩, Nat.add_comm _ _, Nat.add_comm _ _, rfl⟩)
    (fun h => by
      rw [ite_eq_right h]
      exact ⟨⟨u.y,u.y,u.z⟩, rfl, Nat.add_comm _ _, Nat.add_comm _ _⟩)

theorem pressureHistory (f : Nat → Triple Nat)
    (motion : ∀ i, ∃ p, Gradient (f (i+1)) (f i) p) (n : Nat) :
    total (f n)=total (f 0) :=
  Nat.rec (motive := fun i => total (f i) = total (f 0)) rfl
    (fun i prev => Exists.elim (motion i) (fun _ h =>
      (telescope Nat.add_assoc Nat.add_comm cancelTail h).trans prev)) n

theorem invariant (u : Triple Nat) (c : Nat → Nat) (n : Nat) :
    total (run u c n) = total u :=
  pressureHistory (run u c) (fun i => kick (run u c i) (c i)) n

theorem orthogonalHistory (u : Triple Nat) (c : Nat → Nat) (n : Nat)
    (w : Triple Nat) (h : Solenoidal w) :
    dot (dilate (run u c n)) w = dot (project u) w := by
  rw [residual _ _ h, project, invariant]
  rfl

def projectWord (x y z : UInt8) : UInt32 := x.toUInt32 + y.toUInt32 + z.toUInt32

def pressureWord (a b : UInt8) : UInt32 := a.toUInt32 + a.toUInt32 + b.toUInt32

def pickWord (c a b : UInt8) : UInt8 := if c = 0 then a else b

theorem projectEquation (x y z : UInt8) :
    projectWord x y z = x.toUInt32 + y.toUInt32 + z.toUInt32 := rfl

theorem pressureEquation (a b : UInt8) :
    pressureWord a b = a.toUInt32 + a.toUInt32 + b.toUInt32 := rfl

theorem pickEquation (c a b : UInt8) :
    pickWord c a b = (if c=0 then a else b) := rfl

def read (u : Triple UInt8) : Triple Nat := ⟨u.x.toNat,u.y.toNat,u.z.toNat⟩

theorem exactProject (u : Triple UInt8) : (projectWord u.x u.y u.z).toNat = total (read u) := by
  rw [projectEquation]
  have xy := Reading.sum (Reading.byte u.x) (Reading.byte u.y) (by decide)
  exact (Reading.sum xy (Reading.byte u.z) (by decide)).left

theorem exactPressure (a b : UInt8) : (pressureWord a b).toNat = vertex a.toNat b.toNat := by
  rw [pressureEquation]
  have aa := Reading.sum (Reading.byte a) (Reading.byte a) (by decide)
  exact (Reading.sum aa (Reading.byte b) (by decide)).left

def shift (u : Triple UInt8) (c : UInt8) : Triple UInt8 :=
  ⟨pickWord c u.y u.x, pickWord c u.x u.z, pickWord c u.z u.y⟩

theorem exactShift (u : Triple UInt8) (c : UInt8) :
    read (shift u c) = stir (read u) c.toNat := by
  unfold shift stir
  rw [pickEquation, pickEquation, pickEquation]
  exact Decidable.byCases (p := c=0)
    (fun h => by rw [h]; rfl)
    (fun h => by
      have ne : c.toNat ≠ 0 := fun t => h (UInt8.toNat_inj.mp t)
      rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, ite_eq_right ne]
      rfl)

def track (u : Triple UInt8) (c : Nat → UInt8) : Nat → Triple UInt8
  | 0 => u
  | i+1 => shift (track u c i) (c i)

theorem exactTrack (u : Triple UInt8) (c : Nat → UInt8) (n : Nat) :
    read (track u c n) = run (read u) (fun i => (c i).toNat) n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    change read (shift (track u c i) (c i)) = _
    rw [exactShift, ih, advance]

theorem projectedRead (u : Triple UInt8) (c : Nat → UInt8) (n : Nat) :
    let a := track u c n
    (projectWord a.x a.y a.z).toNat = total (read u) := by
  exact (exactProject (track u c n)).trans
    ((congrArg total (exactTrack u c n)).trans (invariant _ _ _))

theorem orthogonalRead (u : Triple UInt8) (c : Nat → UInt8) (n : Nat)
    (w : Triple Nat) (h : Solenoidal w) :
    dot (dilate (read (track u c n))) w =
      dot (uniform (projectWord u.x u.y u.z).toNat) w := by
  rw [exactProject, exactTrack]
  exact orthogonalHistory _ _ _ _ h

def readPotential (u : Triple UInt8) : Triple Nat :=
  ⟨(pressureWord u.z u.y).toNat,(pressureWord u.x u.z).toNat,(pressureWord u.y u.x).toNat⟩

theorem exactPotential (u : Triple UInt8) : readPotential u = pressure (read u) := by
  unfold readPotential
  rw [exactPressure, exactPressure, exactPressure]
  rfl

theorem pressureRead (u : Triple UInt8) (c : Nat → UInt8) (n : Nat) :
    let a := track u c n
    Gradient (dilate (read a)) (uniform (projectWord u.x u.y u.z).toNat) (readPotential a) := by
  let a := track u c n
  have eq : total (read a) = total (read u) :=
    (congrArg total (exactTrack u c n)).trans (invariant _ _ _)
  dsimp only
  rw [exactPotential, exactProject, ← eq]
  exact split (read a)

theorem energyRead (u : Triple UInt8) (c : Nat → UInt8) (n : Nat) :
    let a := track u c n
    (projectWord u.x u.y u.z).toNat * (projectWord u.x u.y u.z).toNat ≤ triple (dot (read a) (read a)) := by
  let a := track u c n
  have eq : total (read a) = total (read u) :=
    (congrArg total (exactTrack u c n)).trans (invariant _ _ _)
  dsimp only
  rw [exactProject, ← eq]
  exact contraction (read a)

theorem active :
    shift ⟨2,8,1⟩ 0 = ⟨8,2,1⟩ ∧ projectWord 8 2 1 = 11 ∧
    readPotential ⟨8,2,1⟩ = ⟨4,17,12⟩ := ⟨rfl,rfl,rfl⟩

end CycleHodge
