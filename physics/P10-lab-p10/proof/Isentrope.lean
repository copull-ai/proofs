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

end Reading

namespace Isentrope

section Ordered
variable {R : Type} [LE R] [DecidableRel (fun a b : R => a≤b)]

def high (a x : R) := if a≤x then x else a
def low (b x : R) := if x≤b then x else b
def clip (a b x : R) := low b (high a x)

variable (anti : ∀ a b : R, a≤b → b≤a → a=b)

include anti in
theorem toLeft (a b x : R) (u : a≤b) (v : x≤a) : clip a b x=a := by
  have t : high a x=a := Decidable.byCases (p:=a≤x)
    (fun h => (ite_eq_left h).trans (anti _ _ h v).symm)
    (fun h => ite_eq_right h)
  rw [clip,t]
  exact ite_eq_left u

include anti in
theorem toRight (a b x : R) (u : a≤x) (v : b≤x) : clip a b x=b := by
  rw [clip,high,ite_eq_left u]
  exact Decidable.byCases (p:=x≤b)
    (fun h => (ite_eq_left h).trans (anti _ _ h v))
    (fun h => ite_eq_right h)

theorem inside (a b x : R) (u : a≤x) (v : x≤b) : clip a b x=x := by
  rw [clip,high,ite_eq_left u]
  exact ite_eq_left v

include anti in
theorem ride [Add R]
    (total : ∀ a b : R, a≤b ∨ b≤a) (trans : ∀ a b c : R, a≤b → b≤c → a≤c)
    (refl : ∀ a : R, a≤a) (add : ∀ a b c d : R, a≤b → c≤d → a+c≤b+d)
    (a b c d x k : R) (ab : a≤b) (cd : c≤d) (lo : x≤a → k=c)
    (hi : b≤x → k=d) (mid : a≤x → x≤b → c≤k ∧ k≤d) :
    clip (a+c) (b+d) (x+k) = clip a b x+k := by
  have space := add _ _ _ _ ab cd
  exact Or.elim (total x a)
    (fun u => by
      rw [lo u,toLeft anti a b x ab u,toLeft anti _ _ _ space (add _ _ _ _ u (refl _))])
    (fun u => Or.elim (total x b)
      (fun v =>
        have m := mid u v
        by rw [inside a b x u v,inside _ _ _ (add _ _ _ _ u m.left) (add _ _ _ _ v m.right)])
      (fun v => by
        have h := add _ _ _ _ v (refl d)
        rw [hi v,toRight anti a b x u v,toRight anti _ _ _ (trans _ _ _ space h) h]))

end Ordered

theorem group (a b c : Nat) : a*b*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

theorem spread (a b c : Nat) : (a+b)*c=a*c+b*c := by
  rw [Nat.mul_comm,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

theorem cross (a b c : Nat) : a*(b*c)=b*(a*c) := by
  rw [← group,Nat.mul_comm a b,group]

theorem pressure (x d : Nat) :
    (x+d)*(x+d)*(x+d)=x*x*x+d*(x*x+x*(x+d)+(x+d)*(x+d)) := by
  have u : x*(x+d)*(x+d) = x*x*(x+d)+d*(x*(x+d)) := by
    rw [← group d x, Nat.mul_comm d x, ← spread, ← Nat.mul_add]
  have v : x*x*(x+d)=x*x*x+d*(x*x) := by
    rw [Nat.mul_add,Nat.mul_comm d]
  calc
    _ = x*(x+d)*(x+d)+d*((x+d)*(x+d)) := by
      rw [← group d, ← spread, ← spread]
    _ = _ := by
      rw [u,v,Nat.mul_add d _ ((x+d)*(x+d)),Nat.mul_add d (x*x),
        ← Nat.add_assoc (x*x*x),← Nat.add_assoc]

theorem anti (a b : Nat) : a≤b → b≤a → a=b := Nat.le_antisymm

def fan (a b t x : Nat) := clip (t*a) (t*b) x

theorem range (a b t x : Nat) (ab : a≤b) :
    t*a≤fan a b t x ∧ fan a b t x≤t*b := by
  have u := Nat.mul_le_mul_left t ab
  unfold fan
  exact Or.elim (Nat.le_total x (t*a))
    (fun k => by rw [toLeft anti _ _ _ u k]; exact ⟨Nat.le_refl _,u⟩)
    (fun k => Or.elim (Nat.le_total x (t*b))
      (fun d => by rw [inside _ _ _ k d]; exact ⟨k,d⟩)
      (fun d => by rw [toRight anti _ _ _ k d]; exact ⟨u,Nat.le_refl _⟩))

theorem sameScale {t x y : Nat} (pos : 0<t) (h : t*x=t*y) : x=y :=
  Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h) pos)
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h.symm) pos)

theorem follow {a b t x h k : Nat} (ab : a≤b) (pos : 0<t)
    (velocity : t*k=h*fan a b t x) :
    fan a b (t+h) (x+k)=fan a b t x+k := by
  have width := Nat.mul_le_mul_left t ab
  have room := range a b t x ab
  unfold fan
  rw [spread,spread]
  apply ride anti Nat.le_total (fun _ _ _ => Nat.le_trans) Nat.le_refl
    (fun _ _ _ _ => Nat.add_le_add) _ _ _ _ _ _ width (Nat.mul_le_mul_left h ab)
  · intro l
    apply sameScale pos
    rw [velocity,fan,toLeft anti _ _ _ width l,cross]
  · intro r
    apply sameScale pos
    rw [velocity,fan,toRight anti _ _ _ (Nat.le_trans width r) r,cross]
  · intro _ _
    have l := Nat.mul_le_mul_left h room.left
    have r := Nat.mul_le_mul_left h room.right
    rw [cross h t,← velocity] at l
    rw [← velocity,cross h t] at r
    exact ⟨Nat.le_of_mul_le_mul_left l pos,Nat.le_of_mul_le_mul_left r pos⟩

abbrev Line := Nat → Nat

def Characteristic (a b : Nat) (t x h k : Line) (n : Nat) :=
  ∀ i, i<n → 0<t i ∧ t (i+1)=t i+h i ∧ x (i+1)=x i+k i ∧
    t i*k i=h i*fan a b (t i) (x i)

theorem advance (a b : Nat) (t x h k : Line) (n : Nat) (ab : a≤b)
    (path : Characteristic a b t x h k (n+1)) :
    fan a b (t (n+1)) (x (n+1))=fan a b (t n) (x n)+k n := by
  have e := path n (Nat.lt_succ_self _)
  rw [e.right.left,e.right.right.left]
  exact follow ab e.left e.right.right.right

theorem invariant (a b : Nat) (t x h k : Line) (n : Nat) (ab : a≤b)
    (path : Characteristic a b t x h k n) :
    t 0 * fan a b (t n) (x n)=t n * fan a b (t 0) (x 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := path n (Nat.lt_succ_self _)
    have old := ih (fun i r => path i (Nat.le_succ_of_le r))
    have step : t 0*k n=h n*fan a b (t 0) (x 0) := by
      apply sameScale e.left
      rw [cross (t n) (t 0), e.right.right.right,cross (t 0) (h n),old,cross (h n) (t n)]
    rw [advance a b t x h k n ab path,e.right.left,Nat.mul_add,spread,old,step]

end Isentrope

namespace Isentrope

def Rare (a b c d : Nat) := a≤b ∧ c≤d ∧ a<c ∧ b<d

theorem ordered {a b c d : Nat} (law : Rare a b c d) (t x : Nat) :
    fan a b t x ≤ fan c d t x := by
  have ab := Nat.mul_le_mul_left t law.left
  have cd := Nat.mul_le_mul_left t law.right.left
  have ac := Nat.mul_le_mul_left t (Nat.le_of_lt law.right.right.left)
  have bd := Nat.mul_le_mul_left t (Nat.le_of_lt law.right.right.right)
  have left := range a b t x law.left
  have right := range c d t x law.right.left
  unfold fan at left right ⊢
  exact Or.elim (Nat.le_total x (t*a))
    (fun h => by rw [toLeft anti _ _ _ ab h]; exact Nat.le_trans ac right.left)
    (fun h => Or.elim (Nat.le_total (t*d) x)
      (fun r => by rw [toRight anti _ _ _ (Nat.le_trans cd r) r]; exact Nat.le_trans left.right bd)
      (fun r =>
        have u : clip (t*a) (t*b) x≤x := Or.elim (Nat.le_total x (t*b))
          (fun k => Nat.le_of_eq (inside _ _ _ h k)) (Nat.le_trans left.right)
        Nat.le_trans u (Or.elim (Nat.le_total x (t*c))
          (fun k => Nat.le_trans k right.left)
          (fun k => Nat.le_of_eq (inside _ _ _ k r).symm))))

theorem vacuum {a b c d : Nat} (law : Rare a b c d)
    (t x : Nat) (left : t*c≤x) (right : x≤t*b) :
    fan a b t x=x ∧ fan c d t x=x :=
  ⟨inside _ _ _ (Nat.le_trans
      (Nat.mul_le_mul_left t (Nat.le_of_lt law.right.right.left)) left) right,
   inside _ _ _ left (Nat.le_trans right
      (Nat.mul_le_mul_left t (Nat.le_of_lt law.right.right.right)))⟩

theorem positiveIff {a b c d : Nat} (law : Rare a b c d) (t : Nat) (pos : 0<t) :
    (∀ x, fan a b t x < fan c d t x) ↔ b<c := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge (fun e =>
      have v := vacuum law t (t*c) (Nat.le_refl _) (Nat.mul_le_mul_left t e)
      Nat.ne_of_lt (h (t*c)) (v.left.trans v.right.symm))
  · intro h x
    exact Nat.lt_of_le_of_lt (range a b t x law.left).right
      (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h pos)
        (range c d t x law.right.left).left)

theorem plateau {a b c d : Nat} (law : Rare a b c d)
    (t x : Nat) (left : t*b≤x) (right : x≤t*c) :
    fan a b t x=t*b ∧ fan c d t x=t*c :=
  ⟨toRight anti _ _ _ (Nat.le_trans (Nat.mul_le_mul_left t law.left) left) left,
   toLeft anti _ _ _ (Nat.mul_le_mul_left t law.right.left) right⟩

def slope (a b t x : Nat) := if t*a<x then (if x<t*b then 1 else 0) else 0

theorem burgers (a b t x : Nat) : fan a b t x * slope a b t x = x*slope a b t x := by
  unfold slope fan
  exact Decidable.byCases (p:=t*a<x)
    (fun k => by
      rw [ite_eq_left k]
      exact Decidable.byCases (p:=x<t*b)
        (fun h => by rw [inside _ _ _ (Nat.le_of_lt k) (Nat.le_of_lt h)])
        (fun h => by rw [ite_eq_right h]; rfl))
    (fun k => by rw [ite_eq_right k]; rfl)

def Primitive {R : Type} [Add R] [Mul R] (u r x v w : R) : Prop :=
  (u*w+x*v)+r*(v+w)=u*v+x*w ∧
  u*(v+w)+r*w=x*(v+w)+r*v

theorem reconstruct {R : Type} [Add R] [Mul R]
    (aa : ∀ a b c : R, a+b+c=a+(b+c))
    (ac : ∀ a b : R, a+b=b+a)
    (dist : ∀ a b c : R, a*(b+c)=a*b+a*c)
    (u r x v w : R)
    (slow : u*v=x*v+r*v) (fast : u*w+r*w=x*w) : Primitive u r x v w := by
  constructor
  · rw [dist,ac (u*w),aa,← aa (u*w), ac (u*w),aa (r*v),← aa (x*v),← slow,fast]
  · rw [dist,dist,aa,fast,slow,aa,ac (r*v),← aa]

theorem gap {a b : Nat} (h : a≤b) : ∃ d, b=a+d := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step _ ih =>
    obtain ⟨d,k⟩ := ih
    exact ⟨d+1,congrArg Nat.succ k⟩

theorem subTail (c a : Nat) : (c+a)-a=c := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Nat.add_succ,Nat.succ_sub_succ]
    exact ih

theorem diff {a v : Nat} (h : v≤a) : (a-v)+v=a := by
  obtain ⟨d,k⟩ := gap h
  rw [k,Nat.add_comm v d,subTail]

theorem recover {a b : Nat} (ab : a≤b) :
    a+b=(a+a)+(b-a) ∧ (a+b)+(b-a)=b+b := by
  have u : a+(b-a)=b := by rw [Nat.add_comm,diff ab]
  constructor
  · rw [Nat.add_assoc,u]
  · rw [Nat.add_comm a b,Nat.add_assoc,u]

theorem euler {a b c d : Nat} (law : Rare a b c d) (t x : Nat) :
    Primitive (fan a b t x+fan c d t x) (fan c d t x-fan a b t x)
      (x+x) (slope a b t x) (slope c d t x) := by
  have m := recover (ordered law t x)
  apply reconstruct Nat.add_assoc Nat.add_comm Nat.mul_add
  · rw [m.left,spread,spread,burgers,spread x]
  · rw [← spread,m.right,spread,burgers,spread x]

theorem touching :
    Rare 1 4 4 7 ∧ fan 1 4 3 12=fan 4 7 3 12 ∧
    Rare 1 5 4 7 ∧ fan 1 5 2 9=fan 4 7 2 9 :=
  ⟨⟨by decide,by decide,by decide,by decide⟩,rfl,
    ⟨by decide,by decide,by decide,by decide⟩,rfl⟩

end Isentrope

namespace Isentrope

def scaleWord (t a : UInt8) : UInt16 := t.toUInt16*a.toUInt16
def lowerWord (a x : UInt16) : UInt16 := if a≤x then x else a
def upperWord (b x : UInt16) : UInt16 := if x≤b then x else b
def slopeWord (a x : UInt16) : UInt8 := if a<x then 1 else 0
def densityWord (A B : UInt16) : UInt16 := if A≤B then B-A else 0
def velocityWord (A B : UInt16) : UInt32 := A.toUInt32+B.toUInt32

theorem scaleEquation (t a : UInt8) :
    scaleWord t a=t.toUInt16*a.toUInt16 := rfl
theorem lowerEquation (a x : UInt16) :
    lowerWord a x=(if a≤x then x else a) := rfl
theorem upperEquation (b x : UInt16) :
    upperWord b x=(if x≤b then x else b) := rfl
theorem slopeEquation (a x : UInt16) :
    slopeWord a x=(if a<x then 1 else 0) := rfl
theorem densityEquation (A B : UInt16) :
    densityWord A B=(if A≤B then B-A else 0) := rfl
theorem velocityEquation (A B : UInt16) :
    velocityWord A B=A.toUInt32+B.toUInt32 := rfl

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

theorem minus {a v n : Nat} (h : v≤a) (k : a<n+1) :
    ((n+1)-v+a)%(n+1)=a-v := by
  have q : (n+1)-v+a = n+1+(a-v) := by
    calc
      _ = (n+1)-v+((a-v)+v) := congrArg (fun z => (n+1)-v+z) (diff h).symm
      _ = _ := by
        rw [Nat.add_comm (a-v),← Nat.add_assoc,diff (Nat.le_trans h (Nat.le_of_lt k))]
  rw [q,oneLap (Nat.lt_of_le_of_lt (Nat.sub_le _ _) k)]

theorem zeroDiff {a b : Nat} (h : a≤b) : a-b=0 := by
  induction a generalizing b with
  | zero => exact Nat.zero_sub _
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero a h)
    | succ b =>
      rw [Nat.succ_sub_succ]
      exact ih (Nat.le_of_succ_le_succ h)

theorem exactScale (t a : UInt8) : (scaleWord t a).toNat=t.toNat*a.toNat := by
  rw [scaleEquation]
  exact Reading.noWrap (x:=t.toNat*a.toNat) (n:=65536)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Reading.byte t).right (Reading.byte a).right) (by decide))

theorem exactLower (a x : UInt16) : (lowerWord a x).toNat = high a.toNat x.toNat := by
  rw [lowerEquation,high]
  exact Decidable.byCases (p:=a≤x)
    (fun h => by rw [ite_eq_left h,ite_eq_left (show a.toNat≤x.toNat from h)])
    (fun h => by rw [ite_eq_right h,ite_eq_right (show ¬ a.toNat≤x.toNat from h)])

theorem exactUpper (b x : UInt16) : (upperWord b x).toNat = low b.toNat x.toNat := by
  rw [upperEquation,low]
  exact Decidable.byCases (p:=x≤b)
    (fun h => by rw [ite_eq_left h,ite_eq_left (show x.toNat≤b.toNat from h)])
    (fun h => by rw [ite_eq_right h,ite_eq_right (show ¬ x.toNat≤b.toNat from h)])

theorem exactSlope (a x : UInt16) : (slopeWord a x).toNat =
    (if a.toNat<x.toNat then 1 else 0) := by
  rw [slopeEquation]
  exact Decidable.byCases (p:=a<x)
    (fun h => by rw [ite_eq_left h,ite_eq_left (show a.toNat<x.toNat from h)]; rfl)
    (fun h => by rw [ite_eq_right h,ite_eq_right (show ¬ a.toNat<x.toNat from h)]; rfl)

theorem exactDensity (A B : UInt16) : (densityWord A B).toNat = B.toNat-A.toNat := by
  rw [densityEquation]
  exact Decidable.byCases (p:=A≤B)
    (fun h => by
      rw [ite_eq_left h]
      exact minus (a:=B.toNat) (v:=A.toNat) (n:=65535) h (UInt16.toNat_lt _))
    (fun h => by
      rw [ite_eq_right h,zeroDiff (show B.toNat≤A.toNat from Nat.le_of_not_ge h)]
      rfl)

theorem exactVelocity (A B : UInt16) : (velocityWord A B).toNat=A.toNat+B.toNat := by
  rw [velocityEquation]
  have fit (v : UInt16) : Reading.Fits v.toUInt32 v.toNat 65535 :=
    ⟨rfl,Nat.le_of_lt_succ (UInt16.toNat_lt v)⟩
  exact (Reading.sum (fit A) (fit B) (by decide)).left

def gradient (a b t : UInt8) (x : UInt16) :=
  (slopeWord (scaleWord t a) x).toNat * (slopeWord x (scaleWord t b)).toNat

theorem exactSample (a b t : UInt8) (x : UInt16) :
    (upperWord (scaleWord t b) (lowerWord (scaleWord t a) x)).toNat=fan a.toNat b.toNat t.toNat x.toNat := by
  rw [exactUpper,exactLower,exactScale,exactScale]
  rfl

theorem exactGradient (a b t : UInt8) (x : UInt16) :
    gradient a b t x=slope a.toNat b.toNat t.toNat x.toNat := by
  rw [gradient,exactSlope,exactSlope,exactScale,exactScale,slope]
  exact Decidable.byCases (p:=t.toNat*a.toNat<x.toNat)
    (fun h => by rw [ite_eq_left h,ite_eq_left h,Nat.one_mul])
    (fun h => by rw [ite_eq_right h,ite_eq_right h,Nat.zero_mul])

def speed (a b c d t : UInt8) (x : UInt16) :=
  (velocityWord (upperWord (scaleWord t b) (lowerWord (scaleWord t a) x)) (upperWord (scaleWord t d) (lowerWord (scaleWord t c) x))).toNat

def density (a b c d t : UInt8) (x : UInt16) :=
  (densityWord (upperWord (scaleWord t b) (lowerWord (scaleWord t a) x)) (upperWord (scaleWord t d) (lowerWord (scaleWord t c) x))).toNat

theorem exactSpeed (a b c d t : UInt8) (x : UInt16) :
    speed a b c d t x=fan a.toNat b.toNat t.toNat x.toNat+fan c.toNat d.toNat t.toNat x.toNat := by
  rw [speed,exactVelocity,exactSample,exactSample]

theorem exactState (a b c d t : UInt8) (x : UInt16) :
    density a b c d t x=fan c.toNat d.toNat t.toNat x.toNat-fan a.toNat b.toNat t.toNat x.toNat := by
  rw [density,exactDensity,exactSample,exactSample]

end Isentrope

namespace Isentrope

theorem readEuler (a b c d t : UInt8) (x : UInt16)
    (law : Rare a.toNat b.toNat c.toNat d.toNat) :
    Primitive (speed a b c d t x) (density a b c d t x) (x.toNat+x.toNat)
      (gradient a b t x) (gradient c d t x) := by
  rw [exactSpeed,exactState,exactGradient,exactGradient]
  exact euler law _ _

theorem readPath (a b t : UInt8) (x : UInt16) (times points h k : Line)
    (n : Nat) (ab : a.toNat≤b.toNat)
    (path : Characteristic a.toNat b.toNat times points h k n)
    (start : times 0=t.toNat) (atPoint : points 0=x.toNat) :
    t.toNat*fan a.toNat b.toNat (times n) (points n) =
      times n*(upperWord (scaleWord t b) (lowerWord (scaleWord t a) x)).toNat := by
  rw [exactSample,← start,← atPoint]
  exact invariant _ _ _ _ _ _ _ ab path

theorem readFast (a b c d t : UInt8) (x : UInt16) (times points h k : Line)
    (n : Nat) (law : Rare a.toNat b.toNat c.toNat d.toNat)
    (path : Characteristic c.toNat d.toNat times points h k n)
    (start : times 0=t.toNat) (atPoint : points 0=x.toNat) :
    (t.toNat+t.toNat)*fan c.toNat d.toNat (times n) (points n) =
    times n*(speed a b c d t x+density a b c d t x) := by
  have v := readPath c d t x times points h k n law.right.left path start atPoint
  rw [exactSample] at v
  rw [exactSpeed,exactState,(recover (ordered law t.toNat x.toNat)).right,spread,Nat.mul_add,v]

theorem readSlow (a b c d t : UInt8) (x : UInt16) (times points h k : Line)
    (n : Nat) (law : Rare a.toNat b.toNat c.toNat d.toNat)
    (path : Characteristic a.toNat b.toNat times points h k n)
    (start : times 0=t.toNat) (atPoint : points 0=x.toNat) :
    (t.toNat+t.toNat)*fan a.toNat b.toNat (times n) (points n) +
      times n*density a b c d t x = times n*speed a b c d t x := by
  have v := readPath a b t x times points h k n law.left path start atPoint
  rw [exactSample] at v
  rw [exactSpeed,exactState,(recover (ordered law t.toNat x.toNat)).left,spread,
      Nat.mul_add,Nat.mul_add,v]

theorem posDiff (a b : Nat) : 0<b-a ↔ a<b := by
  constructor
  · intro p
    exact Nat.lt_of_not_ge (fun e => Nat.ne_of_gt p (zeroDiff e))
  · intro p
    have e := diff (Nat.le_of_lt p)
    exact Nat.pos_of_ne_zero (fun k => by rw [k,Nat.zero_add] at e; exact Nat.ne_of_lt p e)

theorem readGap (a b c d t : UInt8) (pos : 0<t.toNat)
    (law : Rare a.toNat b.toNat c.toNat d.toNat) :
    (∀ x : UInt16, 0<density a b c d t x) ↔ b.toNat<c.toNat := by
  constructor
  · intro h
    have z := h (scaleWord t c)
    rw [exactState,exactScale] at z
    exact Nat.lt_of_not_ge (fun e =>
      have u := vacuum law t.toNat _ (Nat.le_refl _) (Nat.mul_le_mul_left _ e)
      Nat.ne_of_lt ((posDiff ..).mp z) (u.left.trans u.right.symm))
  · intro h x
    rw [exactState]
    exact (posDiff ..).mpr ((positiveIff law _ pos).mpr h _)

theorem exampleStep :
    density 1 3 5 7 4 8=12 ∧ speed 1 3 5 7 4 8=28 ∧
    density 1 3 5 7 4 16=8 ∧ speed 1 3 5 7 4 16=32 ∧
    density 1 3 5 7 4 24=12 ∧ speed 1 3 5 7 4 24=36 ∧
    density 1 4 4 7 4 16=0 ∧ density 1 5 4 7 4 17=0 ∧
    gradient 1 3 4 8=1 ∧ gradient 5 7 4 8=0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Isentrope
