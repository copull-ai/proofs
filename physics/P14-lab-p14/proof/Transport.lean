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
set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Radix
theorem restore {x y : Nat} (h : y≤x) : (x-y)+y=x := by
  induction y generalizing x with
  | zero => rfl
  | succ y ih =>
    cases x with
    | zero => exact False.elim (Nat.not_lt_zero y h)
    | succ x => rw [Nat.succ_sub_succ, Nat.add_succ, ih (Nat.le_of_succ_le_succ h)]

theorem pair (y : Nat) (p : 0<y) (f x : Nat) (e : x<f) :
    Nat.modCore.go y p f x e + y * Nat.div.go y p f x e = x := by
  induction f generalizing x with
  | zero => exact False.elim (Nat.not_lt_zero _ e)
  | succ f ih =>
    rw [Nat.modCore.go,Nat.div.go]
    exact Decidable.byCases (p:=y≤x)
      (fun h => by rw [dite_eq_left h,dite_eq_left h,Nat.mul_succ,← Nat.add_assoc,ih,restore h])
      (fun h => by rw [dite_eq_right h,dite_eq_right h,Nat.mul_zero,Nat.add_zero])

theorem digits (x y : Nat) (p : 0<y) : x%y + y*(x/y)=x := by
  have t : Nat.modCore x y + y*(x/y)=x := by
    change Nat.modCore x y + y*(Nat.div x y)=x
    unfold Nat.modCore Nat.div
    rw [dite_eq_left p,dite_eq_left p]
    exact pair y p _ _ _
  cases x with
  | zero =>
    have k : Nat.modCore 0 y = 0 := by
      unfold Nat.modCore
      rw [dite_eq_left p,Nat.modCore.go,dite_eq_right (Nat.not_le_of_gt p)]
    rw [k] at t
    exact t
  | succ x =>
    change (if y≤x+1 then _ else _) + _ = _
    exact Decidable.byCases (p:=y≤x+1)
      (fun h => by rw [ite_eq_left h]; exact t)
      (fun h => by
        have k : Nat.modCore (x+1) y = x+1 := by
          unfold Nat.modCore
          rw [dite_eq_left p,Nat.modCore.go,dite_eq_right h]
        rw [k] at t
        rw [ite_eq_right h]
        exact t)

theorem low (x : Nat) : (UInt8.ofNat x).toNat + 256*(x/256) = x :=
  digits x 256 (by decide)

theorem lower {x b : Nat} (h : x≤b+1) : x/256≤b := by
  have top : 256*(x/256)≤x := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq (low x))
  exact Nat.le_of_not_gt (fun e => by
    have d := Nat.le_trans (Nat.mul_le_mul (show 2≤256 by decide) e) (Nat.le_trans top h)
    rw [Nat.mul_comm,Nat.mul_succ,Nat.mul_one] at d
    exact Nat.not_le_of_gt (Nat.lt_add_of_pos_right (Nat.zero_lt_succ b)) d)
end Radix
namespace Transport

def positive {R : Type} [Add R] [Mul R] (q d v x y z : R) :=
  (d+v)*x+q*y+d*z
def loss {R : Type} [Add R] [Mul R] (d v y z : R) :=
  (d+d)*y+v*z
def mix {R : Type} [Add R] [Mul R] (a b c x y z : R) :=
  a*x+b*y+c*z

section Scalar
variable {R : Type} [Add R] [Mul R]
variable (aa : ∀ a b c : R, a+b+c=a+(b+c))
variable (ac : ∀ a b : R, a+b=b+a)
include aa ac

omit [Mul R] in
theorem weave (a b c d : R) : (a+b)+(c+d)=(a+c)+(b+d) := by
  rw [aa,← aa b,ac b c,aa,← aa a]

theorem decompose (spread : ∀ a b c : R, (a+b)*c=a*c+b*c)
    (q d v w e x y z : R) (middle : w+(d+d)=q) (right : e+v=d) :
    positive q d v x y z=mix (d+v) w e x y z+loss d v y z := by
  have t : q*y=w*y+(d+d)*y := by rw [← middle,spread]
  have u : d*z=e*z+v*z := by rw [← right,spread]
  rw [positive,mix,loss,t,u,← aa ((d+v)*x),weave aa ac _ ((d+d)*y)]

theorem order [LE R]
    (expand : ∀ a b c : R, a*(b+c)=a*b+a*c)
    (spread : ∀ a b c : R, (a+b)*c=a*c+b*c)
    (add : ∀ a b c d : R, a≤b → c≤d → a+c≤b+d)
    (mul : ∀ a b c : R, a≤b → c*a≤c*b)
    (a b c x y z u v w h : R) (lx : x≤u+h) (ly : y≤v+h) (lz : z≤w+h) :
    mix a b c x y z ≤ mix a b c u v w + (a+b+c)*h := by
  have e := add _ _ _ _ (add _ _ _ _ (mul _ _ a lx) (mul _ _ b ly)) (mul _ _ c lz)
  rw [expand,expand,expand,weave aa ac (a*u),weave aa ac (a*u+b*v),
      ← spread a b h,← spread (a+b) c h] at e
  exact e

end Scalar

theorem group (a b c : Nat) : a*b*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

theorem spread (a b c : Nat) : (a+b)*c=a*c+b*c := by
  rw [Nat.mul_comm,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

def Stable (q d v : Nat) := d+d≤q ∧ v≤d

theorem domination (q d v : Nat) (ok : Stable q d v)
    (x y z a b c h : Nat) (lx : x≤a+h) (ly : y≤b+h) (lz : z≤c+h) :
    positive q d v x y z + loss d v b c ≤
    positive q d v a b c + loss d v y z + q*h := by
  have m := Radix.restore ok.left
  have r := Radix.restore ok.right
  let w := q-(d+d)
  let e := d-v
  have t := order Nat.add_assoc Nat.add_comm Nat.mul_add spread
    (fun _ _ _ _ => Nat.add_le_add) (fun _ _ k => Nat.mul_le_mul_left k)
    (d+v) w e x y z a b c h lx ly lz
  have sum : d+v+w+e=q := by
    rw [Nat.add_comm (d+v),Nat.add_assoc,Nat.add_assoc d,Nat.add_comm v e,r,m]
  rw [sum] at t
  rw [decompose Nat.add_assoc Nat.add_comm spread q d v w e _ _ _ m r,
    decompose Nat.add_assoc Nat.add_comm spread q d v w e _ _ _ m r,
    Nat.add_assoc (mix _ _ _ x _ _),Nat.add_assoc (mix _ _ _ a _ _),
    Nat.add_comm (loss d v y z),Nat.add_right_comm (mix _ _ _ a _ _)]
  exact Nat.add_le_add_right t _

def Principle (q d v : Nat) :=
  ∀ a b x y z, a≤x ∧ x≤b → a≤y ∧ y≤b → a≤z ∧ z≤b →
    q*a+loss d v y z ≤ positive q d v x y z ∧
    positive q d v x y z ≤ q*b+loss d v y z

theorem remove (a b t : Nat) : a+t≤b+t ↔ a≤b := by
  constructor
  · intro h
    induction t with
    | zero => exact h
    | succ t ih => exact ih (Nat.le_of_succ_le_succ h)
  · exact fun h => Nat.add_le_add_right h _

theorem uniform (q d v a : Nat) :
    positive q d v a a a = q*a+loss d v a a := by
  rw [positive,loss,spread d v,spread d d,Nat.add_comm (d*a+v*a),
    Nat.add_assoc (q*a),Nat.add_assoc,Nat.add_assoc,Nat.add_comm (v*a)]

theorem threshold (q d v : Nat) : Principle q d v ↔ Stable q d v := by
  constructor
  · intro p
    have z : 0≤0 ∧ 0≤1 := ⟨by decide,by decide⟩
    have o : 0≤1 ∧ 1≤1 := ⟨by decide,by decide⟩
    have m := (p 0 1 0 1 0 z o z).left
    have r := (p 0 1 0 0 1 z z o).left
    rw [positive,loss,Nat.mul_zero,Nat.mul_zero,Nat.mul_zero,Nat.mul_zero,
      Nat.mul_one,Nat.mul_one,Nat.zero_add,Nat.zero_add] at m
    rw [positive,loss,Nat.mul_zero,Nat.mul_zero,Nat.mul_zero,
      Nat.mul_one,Nat.mul_one,Nat.zero_add,Nat.zero_add,Nat.zero_add] at r
    exact ⟨m,r⟩
  · intro ok a b x y z lx ly lz
    have lo := domination q d v ok a a a x y z 0 lx.left ly.left lz.left
    have hi := domination q d v ok x y z b b b 0 lx.right ly.right lz.right
    rw [uniform,Nat.mul_zero,Nat.add_zero,Nat.add_right_comm] at lo
    rw [uniform,Nat.mul_zero,Nat.add_zero,Nat.add_right_comm (q*b)] at hi
    exact ⟨(remove ..).mp lo,(remove ..).mp hi⟩

def near (dir : Bool) (i : Nat) := if dir then i else i+2

def scale (q : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => q n * scale q n

def field (q d v : Nat → Nat) (dir : Nat → Bool) (f g : Nat → Nat) : Nat → Nat → Nat
  | 0,i => f i
  | n+1,i => positive (q n) (d n) (v n)
      (field q d v dir f g n (near (dir n) i))
      (field q d v dir f g n (i+1))
      (field q d v dir f g n (near (!dir n) i)) +
    loss (d n) (v n)
      (field q d v dir g f n (i+1))
      (field q d v dir g f n (near (!dir n) i))

def Safety (q d v : Nat → Nat) (n : Nat) := ∀ i, i<n → Stable (q i) (d i) (v i)

theorem advance (q d v : Nat → Nat) (n : Nat) : Safety q d v (n+1) ↔
    Safety q d v n ∧ Stable (q n) (d n) (v n) :=
  ⟨fun h => ⟨fun i e => h i (Nat.le_succ_of_le e),h n (Nat.lt_succ_self _)⟩,
   fun h i e => Or.elim (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e))
     (fun t => by rw [t]; exact h.right) (h.left i)⟩

theorem comparison (q d v : Nat → Nat) (dir : Nat → Bool) (f g : Nat → Nat)
    (h n : Nat) (ok : Safety q d v n) (base : ∀ i, f i≤g i+h) (i : Nat) :
    field q d v dir f g n i ≤ field q d v dir g f n i + scale q n*h := by
  induction n generalizing i with
  | zero => rw [scale,Nat.one_mul]; exact base i
  | succ n ih =>
    have step := (advance ..).mp ok
    rw [field,field,scale,group]
    exact domination _ _ _ step.right _ _ _ _ _ _ _ (ih step.left _) (ih step.left _) (ih step.left _)

end Transport
namespace Transport

theorem swap (a b c : Nat) : a*(b*c)=b*(a*c) := by
  rw [← group,Nat.mul_comm a b,group]

theorem mesh (a b c d : Nat) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [group,swap b c,← group]

def sqDiff (a b : Nat) := if b≤a then (a-b)*(a-b) else (b-a)*(b-a)

theorem twice (a : Nat) : 2*a=a+a := by rw [Nat.succ_mul,Nat.one_mul]

theorem square (x b : Nat) :
    x*x+2*(b*(x+b))=(x+b)*(x+b)+b*b := by
  rw [twice,Nat.mul_add b,spread x b,Nat.mul_add x,Nat.mul_add b,
    Nat.mul_comm x b,Nat.add_assoc (x*x),Nat.add_assoc (x*x),
    Nat.add_assoc (b*x),Nat.add_assoc (b*x),Nat.add_assoc (b*x),
    Nat.add_comm (b*b) (b*x+_),Nat.add_assoc (b*x) (b*b)]

theorem polarized (a b : Nat) :
    sqDiff a b + 2*(b*a)=a*a+b*b := by
  unfold sqDiff
  have t {p q : Nat} (e : q≤p) :
      (p-q)*(p-q)+2*(q*p)=p*p+q*q := by
    have d := square (p-q) q
    rw [Radix.restore e] at d
    exact d
  exact Decidable.byCases (p:=b≤a)
    (fun e => by rw [ite_eq_left e]; exact t e)
    (fun e => by rw [ite_eq_right e,Nat.mul_comm b a,Nat.add_comm (a*a)]; exact t (Nat.le_of_not_ge e))

theorem deficit (a b c : Nat) :
    sqDiff a b+c ≤ a*a ↔ b*b+c≤2*(b*a) := by
  have k := remove (sqDiff a b+c) (a*a) (2*(b*a))
  rw [Nat.add_right_comm (sqDiff a b),polarized,Nat.add_assoc] at k
  rw [Nat.add_comm (a*a),Nat.add_comm (a*a)] at k
  exact Iff.trans k.symm (remove ..)

def amplitude (q d v p t : Nat) :=
  sqDiff (q*(p+t)) (4*(d*p)) + 16*(v*v)*(p*t)

def RationalModes (q d v : Nat) :=
  ∀ p t, 0<p → amplitude q d v p t ≤ q*(p+t)*(q*(p+t))

def Spectrum (q d v : Nat) := d+d≤q ∧ 2*(v*v)≤d*q

theorem reduceMode (q d v p t : Nat) (pos : 0<p) :
    amplitude q d v p t ≤ q*(p+t)*(q*(p+t)) ↔
      2*(d*d)*p + 2*(v*v)*t ≤ d*q*(p+t) := by
  have one : 4*(d*p)*(4*(d*p))=8*p*(2*(d*d)*p) := by
    rw [mesh 4,mesh d p,group 2,mesh 8,swap p]
  have two : 16*(v*v)*(p*t)=8*p*(2*(v*v)*t) := by
    rw [group 16,group 2,mesh 8,swap p]
  have rhs : 2*(4*(d*p)*(q*(p+t)))=8*p*(d*q*(p+t)) := by
    rw [group 4,← group 2,Nat.mul_comm d p,group p d,group d q,group 8]
  unfold amplitude
  apply Iff.trans (deficit ..)
  rw [one,two,rhs,← Nat.mul_add]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h (Nat.mul_pos (by decide) pos),
    Nat.mul_le_mul_left _⟩

theorem weighted {R : Type} [Mul R] [Add R] [LE R]
    (expand : ∀ a b c : R, a*(b+c)=a*b+a*c)
    (add : ∀ a b c d : R, a≤b → c≤d → a+c≤b+d)
    (mul : ∀ a b c : R, a≤b → a*c≤b*c)
    (x y b p t : R) (hx : x≤b) (hy : y≤b) : x*p + y*t ≤ b*(p+t) := by
  rw [expand]
  exact add _ _ _ _ (mul _ _ p hx) (mul _ _ t hy)

theorem modalBoundary (q d v : Nat) : RationalModes q d v ↔ Spectrum q d v := by
  constructor
  · intro test
    have k (t : Nat) := (reduceMode q d v 1 t (by decide)).mp (test 1 t (by decide))
    have endpt := k 0
    rw [Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.add_zero,Nat.mul_one,
      ← group,twice,Nat.mul_comm d q] at endpt
    have e : d+d≤q := by
      cases d with
      | zero => exact Nat.zero_le _
      | succ d =>
        rw [Nat.mul_comm,Nat.mul_comm q] at endpt
        exact Nat.le_of_mul_le_mul_left endpt (Nat.zero_lt_succ d)
    refine ⟨e,Nat.le_of_not_gt (fun h => ?_)⟩
    have t := k (d*q+1)
    rw [Nat.mul_add (d*q),Nat.mul_one (d*q)] at t
    have b := Nat.le_trans (Nat.mul_le_mul_right (d*q+1) h) (Nat.le_trans (Nat.le_add_left _ _) t)
    rw [Nat.succ_mul,Nat.add_comm (d*q*(d*q+1)) (d*q+1)] at b
    exact Nat.not_succ_le_self (d*q) ((remove ..).mp b)
  · intro h p t pos
    apply (reduceMode q d v p t pos).mpr
    have e := Nat.mul_le_mul_right d h.left
    rw [← twice,group,Nat.mul_comm q] at e
    exact weighted Nat.mul_add (fun _ _ _ _ => Nat.add_le_add)
      (fun _ _ k => Nat.mul_le_mul_right k) _ _ _ p t e h.right

theorem smaller (q d v : Nat) (h : Stable q d v) : Spectrum q d v := by
  have t := Nat.mul_le_mul_right d h.left
  rw [← twice,group,Nat.mul_comm q] at t
  exact ⟨h.left,Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul h.right h.right)) t⟩

theorem separate :
    RationalModes 9 2 3 ∧ ¬ Principle 9 2 3 ∧ positive 9 2 3 0 0 1 < loss 2 3 0 1 :=
  ⟨(modalBoundary ..).mpr ⟨by decide,by decide⟩,
    fun h => (by decide : ¬ 3≤2) ((threshold ..).mp h).right,by decide⟩

end Transport
namespace Transport

def powerGain (q d v : Nat → Nat) (p t : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => amplitude (q n) (d n) (v n) p t * powerGain q d v p t n

def denominator (q : Nat → Nat) (p t : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => (q n*(p+t)*(q n*(p+t))) * denominator q p t n

theorem damping (q d v : Nat → Nat) (p t n : Nat) (pos : 0<p)
    (ok : ∀ i, i<n → Spectrum (q i) (d i) (v i)) :
    powerGain q d v p t n ≤ denominator q p t n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [powerGain,denominator]
    exact Nat.mul_le_mul ((modalBoundary ..).mpr (ok n (Nat.lt_succ_self _)) p t pos)
      (ih (fun i e => ok i (Nat.le_succ_of_le e)))

def sumWord (q d v x y z : UInt8) : UInt32 :=
  (d.toUInt32+v.toUInt32)*x.toUInt32 + q.toUInt32*y.toUInt32 + d.toUInt32*z.toUInt32
def orderWord (q d v : UInt8) : UInt8 :=
  if d.toUInt16 + d.toUInt16 ≤ q.toUInt16 then if v≤d then 1 else 0 else 0
def modeWord (q d v : UInt8) : UInt8 :=
  let r := v.toUInt32*v.toUInt32
  if d.toUInt16 + d.toUInt16 ≤ q.toUInt16 then
    if r+r≤d.toUInt32*q.toUInt32 then 1 else 0 else 0

theorem sumEquation (q d v x y z : UInt8) :
    sumWord q d v x y z =
      (d.toUInt32+v.toUInt32)*x.toUInt32 + q.toUInt32*y.toUInt32 + d.toUInt32*z.toUInt32 := rfl
theorem orderEquation (q d v : UInt8) :
    orderWord q d v =
      (if d.toUInt16+d.toUInt16≤q.toUInt16 then if v≤d then 1 else 0 else 0) := rfl
theorem modeEquation (q d v : UInt8) :
    modeWord q d v =
      (if d.toUInt16+d.toUInt16≤q.toUInt16 then
        if v.toUInt32*v.toUInt32+v.toUInt32*v.toUInt32≤d.toUInt32*q.toUInt32 then 1 else 0 else 0) := rfl

theorem exactSum (q d v x y z : UInt8) :
    (sumWord q d v x y z).toNat = positive q.toNat d.toNat v.toNat x.toNat y.toNat z.toNat := by
  rw [sumEquation]
  have first := Reading.times (Reading.sum (Reading.byte d) (Reading.byte v) (by decide))
    (Reading.byte x) (by decide)
  have second := Reading.times (Reading.byte q) (Reading.byte y) (by decide)
  have last := Reading.times (Reading.byte d) (Reading.byte z) (by decide)
  exact (Reading.sum (Reading.sum first second (by decide)) last (by decide)).left

theorem exactTime (q d : UInt8) :
    d.toUInt16+d.toUInt16≤q.toUInt16 ↔ d.toNat+d.toNat≤q.toNat := by
  have t := Nat.add_le_add (Reading.byte d).right (Reading.byte d).right
  change (d.toNat+d.toNat)%65536≤q.toNat ↔ _
  rw [Reading.noWrap (Nat.lt_of_le_of_lt t (by decide : 255+255<65536))]

theorem exactFrequency (q d v : UInt8) :
    v.toUInt32*v.toUInt32+v.toUInt32*v.toUInt32 ≤ d.toUInt32*q.toUInt32 ↔
      2*(v.toNat*v.toNat)≤d.toNat*q.toNat := by
  have r := Reading.times (Reading.byte v) (Reading.byte v) (by decide)
  have b := Reading.times (Reading.byte d) (Reading.byte q) (by decide)
  rw [twice,← (Reading.sum r r (by decide)).left,← b.left]
  exact Iff.rfl

theorem tests {a b p r : Prop} [Decidable a] [Decidable b] [Decidable p] [Decidable r]
    (ha : a↔p) (hb : b↔r) :
    (if a then if b then (1:UInt8) else 0 else 0) =
    (if p then if r then 1 else 0 else 0) := by
  exact Decidable.byCases (p:=a)
    (fun h => by
      rw [ite_eq_left h,ite_eq_left (ha.mp h)]
      exact Decidable.byCases (p:=b)
        (fun k => by rw [ite_eq_left k,ite_eq_left (hb.mp k)])
        (fun k => by rw [ite_eq_right k,ite_eq_right (show ¬r from fun t => k (hb.mpr t))]))
    (fun h => by rw [ite_eq_right h,ite_eq_right (show ¬p from fun t => h (ha.mpr t))])

theorem exactOrder (q d v : UInt8) :
    orderWord q d v =
      (if d.toNat+d.toNat≤q.toNat then if v.toNat≤d.toNat then 1 else 0 else 0) :=
  Eq.trans (orderEquation ..) (tests (exactTime q d) Iff.rfl)

theorem exactMode (q d v : UInt8) :
    modeWord q d v =
      (if d.toNat+d.toNat≤q.toNat then if 2*(v.toNat*v.toNat)≤d.toNat*q.toNat
        then 1 else 0 else 0) :=
  Eq.trans (modeEquation ..) (tests (exactTime ..) (exactFrequency ..))

theorem accepted {p r : Prop} [Decidable p] [Decidable r] :
    (if p then if r then (1:UInt8) else 0 else 0) = 1 ↔ p ∧ r := by
  have bad : (0:UInt8) ≠ 1 := by decide
  constructor
  · intro h
    have t : p := Decidable.byContradiction (fun e => by rw [ite_eq_right e] at h; exact bad h)
    rw [ite_eq_left t] at h
    exact ⟨t,Decidable.byContradiction (fun e => by rw [ite_eq_right e] at h; exact bad h)⟩
  · intro h
    rw [ite_eq_left h.left,ite_eq_left h.right]

theorem orderPass (q d v : UInt8) :
    orderWord q d v = 1 ↔ Stable q.toNat d.toNat v.toNat := by
  rw [exactOrder]
  exact accepted

theorem modePass (q d v : UInt8) :
    modeWord q d v = 1 ↔ Spectrum q.toNat d.toNat v.toNat := by
  rw [exactMode]
  exact accepted

theorem radixLinear (q d v x y z a b c : Nat) :
    positive q d v (x+256*a) (y+256*b) (z+256*c) =
      positive q d v x y z + 256*positive q d v a b c := by
  unfold positive
  rw [Nat.mul_add (d+v),Nat.mul_add q,Nat.mul_add d,
    swap (d+v) 256,swap q 256,swap d 256,
    weave Nat.add_assoc Nat.add_comm ((d+v)*x) _ (q*y),
    weave Nat.add_assoc Nat.add_comm ((d+v)*x+q*y) _ (d*z),
    ← Nat.mul_add 256,← Nat.mul_add 256]

def wide (q d v : UInt8) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | n+1, l, x, r =>
    if l=0 ∧ x=0 ∧ r=0 then 0 else
      (sumWord q d v (UInt8.ofNat l) (UInt8.ofNat x) (UInt8.ofNat r)).toNat +
      256 * wide q d v n (l/256) (x/256) (r/256)

theorem exactWide (q d v : UInt8) (n l x r : Nat) (hl : l≤n) (hx : x≤n) (hr : r≤n) :
    wide q d v n l x r = positive q.toNat d.toNat v.toNat l x r := by
  induction n generalizing l x r with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hl,Nat.eq_zero_of_le_zero hx,Nat.eq_zero_of_le_zero hr]
    rfl
  | succ n ih =>
    rw [wide]
    exact Decidable.byCases (p:=l=0 ∧ x=0 ∧ r=0)
      (fun e => by rw [ite_eq_left e,e.left,e.right.left,e.right.right]; rfl)
      (fun e => by
        rw [ite_eq_right e,exactSum,
          ih _ _ _ (Radix.lower hl) (Radix.lower hx) (Radix.lower hr),
          ← radixLinear,Radix.low,Radix.low,Radix.low])

def upwards (q d v : UInt8) (x y z : Nat) :=
  wide q d v (x+y+z) x y z

theorem exactUp (q d v : UInt8) (x y z : Nat) :
    upwards q d v x y z = positive q.toNat d.toNat v.toNat x y z :=
  exactWide q d v _ x y z (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) (Nat.le_add_left _ _)

theorem exactLoss (d v : UInt8) (y z : Nat) :
    upwards v d d y z 0 = loss d.toNat v.toNat y z := by
  rw [exactUp]
  rfl

def values (x : Nat → UInt8) (i : Nat) := (x i).toNat

def machine (q d v : Nat → UInt8) (dir : Nat → Bool) (f g : Nat → Nat) : Nat → Nat → Nat
  | 0,i => f i
  | n+1,i => upwards (q n) (d n) (v n)
      (machine q d v dir f g n (near (dir n) i))
      (machine q d v dir f g n (i+1))
      (machine q d v dir f g n (near (!dir n) i)) +
    upwards (v n) (d n) (d n)
      (machine q d v dir g f n (i+1))
      (machine q d v dir g f n (near (!dir n) i)) 0

theorem exactMachine (q d v : Nat → UInt8) (dir : Nat → Bool)
    (f g : Nat → Nat) (n i : Nat) :
    machine q d v dir f g n i = field (values q) (values d) (values v) dir f g n i := by
  induction n generalizing f g i with
  | zero => rfl
  | succ n ih =>
    rw [machine,exactLoss,exactUp,ih,ih,ih,ih,ih]
    rfl

theorem readBounds (q d v : Nat → UInt8) (dir : Nat → Bool) (f g : Nat → Nat)
    (h n : Nat) (ok : ∀ i, i<n → orderWord (q i) (d i) (v i)=1)
    (base : ∀ i, f i≤g i+h) (i : Nat) :
    machine q d v dir f g n i ≤ machine q d v dir g f n i + scale (values q) n*h := by
  rw [exactMachine,exactMachine]
  exact comparison _ _ _ dir f g h n (fun j e => (orderPass ..).mp (ok j e)) base i

theorem readDamping (q d v : Nat → UInt8) (p t n : Nat) (pos : 0<p)
    (ok : ∀ i, i<n → modeWord (q i) (d i) (v i)=1) :
    powerGain (values q) (values d) (values v) p t n ≤ denominator (values q) p t n :=
  damping _ _ _ _ _ n pos (fun i e => (modePass ..).mp (ok i e))

theorem splitTest :
    orderWord 9 2 3=0 ∧ modeWord 9 2 3=1 ∧ sumWord 9 2 3 0 0 1=2 ∧
    sumWord 3 2 2 0 1 0=3 := ⟨rfl,rfl,rfl,rfl⟩

end Transport
namespace Transport

theorem nextField (q d v : Nat → Nat) (dir : Nat → Bool) (f g : Nat → Nat)
    (n i : Nat) :
    field q d v dir f g (n+1) i = positive (q n) (d n) (v n)
      (field q d v dir f g n (near (dir n) i))
      (field q d v dir f g n (i+1))
      (field q d v dir f g n (near (!dir n) i)) +
    loss (d n) (v n)
      (field q d v dir g f n (i+1))
      (field q d v dir g f n (near (!dir n) i)) := rfl

theorem reports (q d v : UInt8) :
    (orderWord q d v=1 ↔ Principle q.toNat d.toNat v.toNat) ∧
    (modeWord q d v=1 ↔ RationalModes q.toNat d.toNat v.toNat) :=
  ⟨Iff.trans (orderPass ..) (threshold ..).symm,Iff.trans (modePass ..) (modalBoundary ..).symm⟩

theorem implication (q d v : UInt8) (h : orderWord q d v=1) : modeWord q d v=1 :=
  (modePass ..).mpr (smaller _ _ _ ((orderPass ..).mp h))

end Transport
