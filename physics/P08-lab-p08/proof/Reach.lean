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

namespace Reach

def mix {R : Type} [Add R] [Mul R] (p n k x y z : R) := p*x+n*y+k*z

def Stable {R : Type} [Add R] [Mul R] [LE R] (p n k q : R) :=
  ∀ b x y z, x≤b → y≤b → z≤b → mix p n k x y z ≤ q*b

theorem envelope {R : Type} [Add R] [Mul R] [LE R]
    (one : R) (unit : ∀ a : R, a*one=a)
    (refl : ∀ a : R, a≤a) (trans : ∀ a b c : R, a≤b → b≤c → a≤c)
    (add : ∀ a b c d : R, a≤b → c≤d → a+c≤b+d)
    (left : ∀ a b c : R, a≤b → c*a≤c*b)
    (right : ∀ a b c : R, a≤b → a*c≤b*c)
    (spread : ∀ a b c : R, (a+b)*c=a*c+b*c)
    (p n k q : R) :
    Stable p n k q ↔ p+n+k≤q := by
  constructor
  · intro h
    have e := h one one one one (refl _) (refl _) (refl _)
    unfold mix at e
    rw [unit,unit,unit,unit] at e
    exact e
  · intro h b x y z hx hy hz
    have step := right _ _ b h
    rw [spread,spread] at step
    exact trans _ _ _ (add _ _ _ _ (add _ _ _ _ (left _ _ _ hx) (left _ _ _ hy))
      (left _ _ _ hz)) step

theorem group (a b c : Nat) : a*b*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

theorem spread (a b c : Nat) : (a+b)*c=a*c+b*c := by
  rw [Nat.mul_comm,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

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

theorem zeroDiff {a b : Nat} (h : a≤b) : a-b=0 := by
  induction a generalizing b with
  | zero => exact Nat.zero_sub _
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero a h)
    | succ b =>
      rw [Nat.succ_sub_succ]
      exact ih (Nat.le_of_succ_le_succ h)

def gain (q k : Nat) := (q-k)+(k-q)+k

theorem criterion (q k : Nat) :
    Stable (q-k) (k-q) k q ↔ k≤q := by
  have t := envelope 1 Nat.mul_one Nat.le_refl (fun _ _ _ => Nat.le_trans)
    (fun _ _ _ _ => Nat.add_le_add) (fun _ _ c => Nat.mul_le_mul_left c)
    (fun _ _ c => Nat.mul_le_mul_right c) spread (q-k) (k-q) k q
  exact Iff.trans t
    ⟨fun h => Nat.le_trans (Nat.le_add_left _ _) h,
     fun h => by rw [zeroDiff h,Nat.add_zero,diff h]; exact Nat.le_refl _⟩

def distance (k : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => distance k s n + k (s+n)

def Local (q : Nat) (k : Nat → Nat) (t : Nat) := ∀ i, i<t → k i≤q

def Cone (q : Nat) (k : Nat → Nat) (t : Nat) :=
  ∀ s n, s+n≤t → distance k s n ≤ n*q

theorem reach (q : Nat) (k : Nat → Nat) (t : Nat) : Cone q k t ↔ Local q k t := by
  constructor
  · intro h i e
    have m := h i 1 e
    rw [distance,distance,Nat.zero_add,Nat.one_mul] at m
    exact m
  · intro h s n
    induction n with
    | zero => intro _; rw [distance,Nat.zero_mul]; exact Nat.le_refl _
    | succ n ih =>
      intro e
      rw [distance,Nat.succ_mul]
      exact Nat.add_le_add (ih (Nat.le_of_succ_le e)) (h _ e)

theorem iffGuard (q : Nat) (k : Nat → Nat) (t : Nat) :
    Cone q k t ↔ ∀ i, i<t → Stable (q-k i) (k i-q) (k i) q :=
  Iff.trans (reach ..)
    ⟨fun h i e => (criterion q (k i)).mpr (h i e),
     fun h i e => (criterion q (k i)).mp (h i e)⟩

def up (d : Bool) (j : Nat) := if d then j else j+2

def field (q : Nat) (k : Nat → Nat) (d : Nat → Bool)
    (f g : Nat → Nat) : Nat → Nat → Nat
  | 0, j => f j
  | n+1, j => mix (q-k n) (k n-q) (k n)
      (field q k d f g n (j+1)) (field q k d g f n (j+1)) (field q k d f g n (up (d n) j))

theorem advance (q : Nat) (k : Nat → Nat) (d : Nat → Bool)
    (f g : Nat → Nat) (n j : Nat) :
    field q k d f g (n+1) j = mix (q-k n) (k n-q) (k n)
      (field q k d f g n (j+1)) (field q k d g f n (j+1))
      (field q k d f g n (up (d n) j)) := rfl

def Window (j n i : Nat) := j≤i ∧ i≤j+(n+n)

theorem inside (j n l i : Nat) (left : j≤l) (right : l≤j+2)
    (h : Window l n i) : Window j (n+1) i := by
  have e : j+2+(n+n)=j+((n+1)+(n+1)) := by
    rw [Nat.add_assoc, Nat.add_comm 2, Nat.add_right_comm n 1, ← Nat.add_assoc n n 1]
  exact ⟨Nat.le_trans left h.left,Nat.le_trans h.right
    (Nat.le_trans (Nat.add_le_add_right right (n+n)) (Nat.le_of_eq e))⟩

theorem center (j n i : Nat) (h : Window (j+1) n i) : Window j (n+1) i :=
  inside j n (j+1) i (Nat.le_succ _) (Nat.le_succ _) h

theorem side (j n i : Nat) (d : Bool) (h : Window (up d j) n i) : Window j (n+1) i :=
  inside j n (up d j) i
    (by cases d <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _)
    (by cases d <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _) h

theorem support (q : Nat) (k : Nat → Nat) (d : Nat → Bool)
    (f g u v : Nat → Nat) (n j : Nat)
    (same : ∀ i, Window j n i → f i=u i ∧ g i=v i) :
    field q k d f g n j=field q k d u v n j := by
  induction n generalizing f g u v j with
  | zero => exact (same j ⟨Nat.le_refl _,Nat.le_refl _⟩).left
  | succ n ih =>
    have h := fun i e => same i (center j n i e)
    rw [advance,advance,ih f g u v _ h,ih g f v u _ (fun i e => ⟨(h i e).right,(h i e).left⟩),
      ih f g u v (up (d n) j) (fun i e => same i (side j n i (d n) e))]

theorem bound (q : Nat) (k : Nat → Nat) (d : Nat → Bool)
    (f g : Nat → Nat) (n j b : Nat) (safe : Cone q k n)
    (init : ∀ i, Window j n i → f i≤b ∧ g i≤b) :
    field q k d f g n j ≤ q^n*b := by
  induction n generalizing f g j with
  | zero => rw [Nat.pow_zero,Nat.one_mul]; exact (init j ⟨Nat.le_refl _,Nat.le_refl _⟩).left
  | succ n ih =>
    have h := fun i e => init i (center j n i e)
    have old : Cone q k n := fun s l e => safe s l (Nat.le_succ_of_le e)
    rw [advance,Nat.pow_succ,Nat.mul_comm (q^n),group]
    exact (iffGuard q k _).mp safe n (Nat.lt_succ_self _)
      _ _ _ _ (ih f g _ old h) (ih g f _ old (fun i e => ⟨(h i e).right,(h i e).left⟩))
      (ih f g _ old (fun i e => init i (side j n i (d n) e)))

end Reach

namespace Reach

def portion (k : Nat → Nat) (d : Nat → Bool) (outward : Bool) (i : Nat) :=
  if d i=outward then k i else 0

def Covers (q : Nat) (k : Nat → Nat) (d : Nat → Bool) (t : Nat) :=
  ∀ s n, s+n≤t → ∀ e : Bool,
    distance (portion k d e) s n ≤ distance (portion k d (!e)) s n + n*q

theorem geometry (q : Nat) (k : Nat → Nat) (d : Nat → Bool) (t : Nat) :
    Covers q k d t ↔ Cone q k t := by
  constructor
  · intro h
    apply (reach ..).mpr
    intro i e
    have a := h i 1 e (d i)
    have ne : d i ≠ !(d i) := by cases d i <;> decide
    rw [distance,distance,distance,distance,Nat.one_mul,Nat.add_zero,portion,
      ite_eq_left (Eq.refl _),portion,ite_eq_right ne,Nat.zero_add,Nat.zero_add] at a
    exact a
  · intro h s n e b
    have inside : Local q (portion k d b) t := fun i r =>
      Decidable.byCases (p:=d i=b)
        (fun a => by rw [portion,ite_eq_left a]; exact (reach ..).mp h i r)
        (fun a => by rw [portion,ite_eq_right a]; exact Nat.zero_le _)
    exact Nat.le_trans ((reach ..).mpr inside s n e) (Nat.le_add_left _ _)

def pulse (a b : Nat) : Nat → Nat
  | 0 => a
  | i+1 => pulse b a i

theorem pulseSide (a b : Nat) (j : Nat) (d : Bool) :
    pulse a b (up d j) = pulse a b j := by cases d <;> rfl

theorem eigen {R : Type} [Add R] [Mul R]
    (dist : ∀ a b c : R, (a+b)*c=a*c+b*c)
    (p n k x y : R) (same : p*x=p*y) : mix p n k x y y=(p+n+k)*y := by
  unfold mix
  rw [dist,dist,same]

theorem alternating (q k : Nat) (d : Nat → Bool)
    (n j a b : Nat) (above : q≤k) :
    field q (fun _ => k) d (pulse a b) (pulse b a) n j =
      gain q k ^ n * pulse a b j := by
  induction n generalizing j a b with
  | zero => exact (Nat.one_mul _).symm
  | succ n ih =>
    rw [advance,ih (j+1) a b,ih (j+1) b a,ih (up (d n) j) a b,pulseSide]
    have h : (q-k)*(gain q k^n*pulse a b (j+1))=(q-k)*(gain q k^n*pulse a b j) := by
      rw [zeroDiff above,Nat.zero_mul,Nat.zero_mul]
    rw [Nat.pow_succ,Nat.mul_comm (gain q k^n) (gain q k),group (gain q k)]
    exact eigen spread _ _ _ _ _ h

theorem growth (q n : Nat) :
    (q+n)*q^n ≤ q*(q+2)^n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [Nat.pow_succ,Nat.pow_succ,← group q]
    apply Nat.le_trans _ (Nat.mul_le_mul_right (q+2) ih)
    rw [← Nat.add_assoc,← group,spread _ 1, Nat.one_mul,spread _ (q^i) q,Nat.mul_add _ q 2]
    have k : q*q^i ≤ (q+i)*q^i*2 :=
      Nat.le_trans (Nat.mul_le_mul_right (q^i) (Nat.le_add_right q i))
        (by rw [Nat.mul_succ,Nat.mul_one]; exact Nat.le_add_right _ _)
    rw [Nat.mul_comm q (q^i)] at k
    exact Nat.add_le_add_left k _

theorem larger (q b n : Nat) (pos : 0<q) (late : b*q<n) :
    b*q^n < (q+2)^n := by
  have t := Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le late (Nat.le_add_left n q))
      (Nat.pow_pos pos)) (growth q n)
  rw [Nat.mul_comm b q,group] at t
  exact Nat.lt_of_not_ge (fun h => Nat.not_le_of_lt t (Nat.mul_le_mul_left q h))

theorem extra (q : Nat) : gain q (q+1) = q+2 := by
  unfold gain
  rw [zeroDiff (Nat.le_succ _),Nat.zero_add,Nat.add_comm q 1,subTail,
      Nat.add_comm 1 q,Nat.add_comm 1 (q+1)]

theorem unstable (q b n : Nat) (d : Nat → Bool) (pos : 0<q) (late : b*q<n) :
    b*q^n < field q (fun _ => q+1) d (pulse 1 0) (pulse 0 1) n 0 ∧
    field q (fun _ => q+1) d (pulse 0 1) (pulse 1 0) n 0=0 := by
  rw [alternating _ _ _ _ _ _ _ (Nat.le_succ _), alternating _ _ _ _ _ _ _ (Nat.le_succ _),
    extra]
  exact ⟨by rw [pulse,Nat.mul_one]; exact larger q b n pos late,rfl⟩

end Reach

namespace Reach

def guardWord (a q k : UInt8) : UInt8 := if k≤q then a else 0
def centerWord (q k x y : UInt8) : UInt16 :=
  if k≤q then (q-k).toUInt16*x.toUInt16 else (k-q).toUInt16*y.toUInt16
def sumWord (c : UInt16) (k z : UInt8) : UInt32 :=
  c.toUInt32 + k.toUInt32*z.toUInt32

theorem guardEquation (a q k : UInt8) :
    guardWord a q k = (if k≤q then a else 0) := rfl
theorem centerEquation (q k x y : UInt8) :
    centerWord q k x y =
      (if k≤q then (q-k).toUInt16*x.toUInt16 else (k-q).toUInt16*y.toUInt16) := rfl
theorem sumEquation (c : UInt16) (k z : UInt8) :
    sumWord c k z = c.toUInt32 + k.toUInt32*z.toUInt32 := rfl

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

theorem wordDiff (a v : UInt8) (h : v≤a) : (a-v).toNat = a.toNat-v.toNat := by
  have q : 256-v.toNat+a.toNat = 256+(a.toNat-v.toNat) := by
    have d := diff (a:=a.toNat) (v:=v.toNat) h
    have k := diff (Nat.le_of_lt (UInt8.toNat_lt v))
    calc
      _ = 256-v.toNat+((a.toNat-v.toNat)+v.toNat) := congrArg (fun z => 256-v.toNat+z) d.symm
      _ = _ := by rw [Nat.add_comm (a.toNat-_),← Nat.add_assoc,k]
  change (256-v.toNat+a.toNat)%256=_
  rw [q,oneLap (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (UInt8.toNat_lt a))]

theorem small (x y : UInt8) :
    (x.toUInt16*y.toUInt16).toNat = x.toNat*y.toNat :=
  Reading.noWrap (x:=x.toNat*y.toNat) (n:=65536)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Reading.byte x).right (Reading.byte y).right) (by decide))

theorem exactGuard (a q k : UInt8) :
    guardWord a q k ≠ 0 ↔ a ≠ 0 ∧ k.toNat≤q.toNat := by
  rw [guardEquation]
  exact Decidable.byCases (p:=k≤q)
    (fun h => by rw [ite_eq_left h]; exact ⟨fun e => ⟨e,h⟩,fun e => e.left⟩)
    (fun h => by
      rw [ite_eq_right h]
      exact ⟨fun e => False.elim (e rfl),fun e => False.elim (h e.right)⟩)

theorem exactCenter (q k x y : UInt8) :
    (centerWord q k x y).toNat = (q.toNat-k.toNat)*x.toNat+(k.toNat-q.toNat)*y.toNat := by
  rw [centerEquation]
  exact Decidable.byCases (p:=k≤q)
    (fun h => by
      rw [ite_eq_left h,small,wordDiff q k h,zeroDiff (show k.toNat≤q.toNat from h),
        Nat.zero_mul,Nat.add_zero])
    (fun h => by
      have e : q.toNat≤k.toNat := Nat.le_of_not_ge h
      rw [ite_eq_right h,small,wordDiff k q e,zeroDiff e,Nat.zero_mul,Nat.zero_add])

theorem exactSum (c : UInt16) (k z : UInt8) :
    (sumWord c k z).toNat = c.toNat+k.toNat*z.toNat := by
  rw [sumEquation]
  have h : Reading.Fits c.toUInt32 c.toNat 65535 :=
    ⟨rfl,Nat.le_of_lt_succ (UInt16.toNat_lt c)⟩
  exact (Reading.sum h (Reading.times (Reading.byte k) (Reading.byte z) (by decide)) (by decide)).left

def sample (q k x y z : UInt8) := (sumWord (centerWord q k x y) k z).toNat

theorem exactSample (q k x y z : UInt8) :
    sample q k x y z = mix (q.toNat-k.toNat) (k.toNat-q.toNat) k.toNat x.toNat y.toNat z.toNat := by
  unfold sample mix
  rw [exactSum,exactCenter]

def extend (q k : UInt8) (x y z : Nat) :=
  sample q k 1 0 0*x + sample q k 0 1 0*y + sample q k 0 0 1*z

theorem exactExtend (q k : UInt8) (x y z : Nat) :
    extend q k x y z = mix (q.toNat-k.toNat) (k.toNat-q.toNat) k.toNat x y z := by
  unfold extend
  rw [exactSample,exactSample,exactSample]
  unfold mix
  change ((q.toNat-k.toNat)*1+(k.toNat-q.toNat)*0+k.toNat*0)*x+
      ((q.toNat-k.toNat)*0+(k.toNat-q.toNat)*1+k.toNat*0)*y+
      ((q.toNat-k.toNat)*0+(k.toNat-q.toNat)*0+k.toNat*1)*z=_
  rw [Nat.mul_one,Nat.mul_one,Nat.mul_one,Nat.mul_zero,Nat.mul_zero,Nat.mul_zero,Nat.zero_add, Nat.add_zero 0,Nat.zero_add]
  rfl

def vals (k : Nat → UInt8) (i : Nat) := (k i).toNat

def wire (q : UInt8) (k : Nat → UInt8) (d : Nat → Bool)
    (f g : Nat → Nat) : Nat → Nat → Nat
  | 0,j => f j
  | n+1,j => extend q (k n)
      (wire q k d f g n (j+1)) (wire q k d g f n (j+1))
      (wire q k d f g n (up (d n) j))

theorem exactWire (q : UInt8) (k : Nat → UInt8) (d : Nat → Bool)
    (f g : Nat → Nat) (n j : Nat) :
    wire q k d f g n j = field q.toNat (vals k) d f g n j := by
  induction n generalizing f g j with
  | zero => rfl
  | succ n ih =>
    rw [wire,exactExtend,ih,ih g f,ih f g,advance]
    rfl

def track (a q : UInt8) (k : Nat → UInt8) : Nat → UInt8
  | 0 => a
  | i+1 => guardWord (track a q k i) q (k i)

theorem exactTrack (a q : UInt8) (k : Nat → UInt8) (n : Nat) :
    track a q k n ≠ 0 ↔ a ≠ 0 ∧ Cone q.toNat (vals k) n := by
  induction n with
  | zero =>
    exact ⟨fun h => ⟨h,(reach ..).mpr (fun i e => False.elim (Nat.not_lt_zero i e))⟩,
      fun h => h.left⟩
  | succ i ih =>
    rw [track]
    constructor
    · intro h
      have step := (exactGuard ..).mp h
      have old := ih.mp step.left
      exact ⟨old.left,(reach ..).mpr (fun j e =>
        Or.elim (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e))
          (fun t => by rw [t]; exact step.right) ((reach ..).mp old.right j))⟩
    · intro h
      exact (exactGuard ..).mpr ⟨ih.mpr ⟨h.left,fun s n e => h.right s n (Nat.le_succ_of_le e)⟩,
           (reach ..).mp h.right i (Nat.lt_succ_self i)⟩

end Reach

namespace Reach

theorem readCone (a q : UInt8) (k : Nat → UInt8) (d : Nat → Bool) (n : Nat) :
    track a q k n ≠ 0 ↔ a ≠ 0 ∧ Covers q.toNat (vals k) d n :=
  ⟨fun h =>
    have t := (exactTrack ..).mp h
    ⟨t.left,(geometry ..).mpr t.right⟩,
   fun h => (exactTrack ..).mpr ⟨h.left,(geometry ..).mp h.right⟩⟩

theorem readStability (a q : UInt8) (k : Nat → UInt8) (n : Nat) :
    track a q k n ≠ 0 ↔ a ≠ 0 ∧ ∀ i, i<n → ∀ b x y z,
      x≤b → y≤b → z≤b → extend q (k i) x y z ≤ q.toNat*b := by
  constructor
  · intro h
    have t := (exactTrack ..).mp h
    refine ⟨t.left, fun i e b x y z hx hy hz => ?_⟩
    rw [exactExtend]
    exact (iffGuard ..).mp t.right i e b x y z hx hy hz
  · intro h
    apply (exactTrack ..).mpr
    refine ⟨h.left,(iffGuard ..).mpr (fun i e b x y z hx hy hz => ?_)⟩
    have out := h.right i e b x y z hx hy hz
    rw [exactExtend] at out
    exact out

theorem readBound (a q : UInt8) (k : Nat → UInt8) (d : Nat → Bool)
    (f g : Nat → Nat) (n j b : Nat) (pass : track a q k n ≠ 0)
    (init : ∀ i, Window j n i → f i≤b ∧ g i≤b) :
    wire q k d f g n j ≤ q.toNat^n*b := by
  rw [exactWire]
  exact bound _ _ d f g n j b ((exactTrack ..).mp pass).right init

theorem readLoss (q k : UInt8) (b n : Nat) (d : Nat → Bool) (pos : 0<q.toNat)
    (beyond : k.toNat=q.toNat+1) (late : b*q.toNat<n) :
    b*q.toNat^n < wire q (fun _ => k) d (pulse 1 0) (pulse 0 1) n 0 := by
  rw [exactWire]
  change b*q.toNat^n < field q.toNat (fun _ => k.toNat) d (pulse 1 0) (pulse 0 1) n 0
  rw [beyond]
  exact (unstable q.toNat b n d pos late).left

theorem endpoints :
    sample 4 3 2 7 9 = 29 ∧ sample 4 4 2 7 9 = 36 ∧ sample 4 5 2 7 9 = 52 ∧
    guardWord 1 4 3 = 1 ∧ guardWord 1 4 4 = 1 ∧ guardWord 1 4 5 = 0 ∧
    wire 4 (fun _ => 5) (fun _ => true) (pulse 1 0) (pulse 0 1) 3 0 = 216 ∧
    wire 4 (fun _ => 5) (fun _ => false) (pulse 1 0) (pulse 0 1) 3 0 = 216 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Reach
