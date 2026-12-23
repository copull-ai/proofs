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

namespace Thermal

def cell {R : Type} [Add R] [Mul R] (k c l x r : R) := k*(l+r) + c*x
def mass {R : Type} [Add R] (k c : R) := k+k+c

def fold {R : Type} [Add R] (z : R) (f : Nat → R) : Nat → R
  | 0 => z
  | i+1 => fold z f i + f i

def shift {R : Type} (f : Nat → R) (i : Nat) := f (i+1)
def stencil {R : Type} [Add R] [Mul R] (k c : R) (f : Nat → R) (i : Nat) :=
  cell k c (f i) (f (i+1)) (f (i+2))

section Scalar
variable {R : Type} [Add R] [Mul R]
variable (aa : ∀ a b c : R, a+b+c=a+(b+c)) (ac : ∀ a b : R, a+b=b+a)
variable (times : ∀ a b c : R, a*(b+c)=a*b+a*c) (spread : ∀ a b c : R, (a+b)*c=a*c+b*c)
include aa ac

omit [Mul R] in
theorem weave (a b c d : R) : (a+b)+(c+d)=(a+c)+(b+d) := by
  rw [aa,← aa b,ac b c,aa,← aa a]

omit [Mul R] in
theorem slide (z : R) (f : Nat → R) (n : Nat) :
    fold z (shift f) n + f 0 = fold z f n + f n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [fold,fold,aa,ac (shift f i),← aa,ih]
    rfl

include times

theorem linear (k c l x r a b d : R) :
    cell k c (l+a) (x+b) (r+d) = cell k c l x r + cell k c a b d := by
  unfold cell
  rw [weave aa ac l a, times k, times c, weave aa ac (k*(l+r))]

theorem collect (k c z : R) (zero : z+z=z) (mz : ∀ a : R, a*z=z)
    (f : Nat → R) (n : Nat) :
    fold z (stencil k c f) n =
      cell k c (fold z f n) (fold z (shift f) n) (fold z (shift (shift f)) n) := by
  induction n with
  | zero => rw [fold,fold,fold,fold,cell,zero,mz,mz,zero]
  | succ n ih =>
    rw [fold,fold,fold,fold,ih,linear aa ac times]
    rfl

include spread

theorem periodicSum (k c z : R) (zero : z+z=z) (mz : ∀ a : R, a*z=z)
    (cancel : ∀ a b t : R, a+t=b+t → a=b)
    (f : Nat → R) (n : Nat) (e : f n=f 0) (u : f (n+1)=f 1) :
    fold z (stencil k c f) n = mass k c * fold z f n := by
  have one := slide aa ac z f n
  have two := slide aa ac z (shift f) n
  rw [e] at one
  rw [show shift f n=shift f 0 from u] at two
  rw [collect aa ac times k c z zero mz, cancel _ _ _ two, cancel _ _ _ one,
      cell,mass,times,spread,spread]

omit aa ac in
theorem interval [LE R] (add : ∀ a b c d : R, a≤b → c≤d → a+c≤b+d)
    (mul : ∀ a b c : R, a≤b → c*a≤c*b)
    (k c l x r a b : R) (hl : a≤l ∧ l≤b) (hx : a≤x ∧ x≤b) (hr : a≤r ∧ r≤b) :
    mass k c*a ≤ cell k c l x r ∧ cell k c l x r ≤ mass k c*b := by
  have eq (s : R) : mass k c*s = cell k c s s s := by
    rw [mass,cell,spread,spread,times]
  rw [eq,eq]
  exact ⟨add _ _ _ _ (mul _ _ k (add _ _ _ _ hl.left hr.left)) (mul _ _ c hx.left),
    add _ _ _ _ (mul _ _ k (add _ _ _ _ hl.right hr.right)) (mul _ _ c hx.right)⟩

end Scalar

theorem group (a b c : Nat) : a*b*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

theorem spread (a b c : Nat) : (a+b)*c=a*c+b*c := by
  rw [Nat.mul_comm,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

theorem strip (a b t : Nat) (h : a+t=b+t) : a=b := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih (Nat.succ.inj h)

theorem inside (k c l x r a b : Nat) (hl : a≤l ∧ l≤b)
    (hx : a≤x ∧ x≤b) (hr : a≤r ∧ r≤b) :
    mass k c*a ≤ cell k c l x r ∧ cell k c l x r ≤ mass k c*b :=
  interval Nat.mul_add spread (fun _ _ _ _ => Nat.add_le_add)
    (fun _ _ m => Nat.mul_le_mul_left m) k c l x r a b hl hx hr

def Fourier (q k l x r v : Nat) : Prop := v+(k+k)*x=k*(l+r)+q*x

theorem flux (k c l x r : Nat) :
    Fourier (mass k c) k l x r (cell k c l x r) := by
  rw [Fourier,cell,mass,spread (k+k) c,Nat.add_assoc,Nat.add_comm (c*x)]

def Admissible (q k : Nat) : Prop :=
  ∀ a b l x r, a≤l ∧ l≤b → a≤x ∧ x≤b → a≤r ∧ r≤b →
    ∃ v, Fourier q k l x r v ∧ q*a≤v ∧ v≤q*b

theorem boundary (q k : Nat) : Admissible q k ↔ k+k≤q := by
  constructor
  · intro test
    have z : 0≤0 ∧ 0≤1 := ⟨by decide,by decide⟩
    obtain ⟨v,h,_⟩ := test 0 1 0 1 0 z ⟨by decide,by decide⟩ z
    rw [Fourier,Nat.mul_one,Nat.zero_add,Nat.mul_zero,Nat.zero_add,Nat.mul_one] at h
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h)
  · intro e a b l x r hl hx hr
    have t : mass k (q-(k+k))=q := by
      rw [mass,Nat.add_comm,Radix.restore e]
    rw [← t]
    exact ⟨_,flux _ _ _ _ _,inside _ _ _ _ _ _ _ hl hx hr⟩

def scale (k c : Nat → Nat) : Nat → Nat
  | 0 => 1
  | t+1 => mass (k t) (c t)*scale k c t

def orbit (k c f : Nat → Nat) : Nat → Nat → Nat
  | 0 => f
  | t+1 => stencil (k t) (c t) (orbit k c f t)

theorem advance (k c f : Nat → Nat) (t i : Nat) :
    Fourier (mass (k t) (c t)) (k t)
      (orbit k c f t i) (orbit k c f t (i+1)) (orbit k c f t (i+2))
      (orbit k c f (t+1) i) :=
  flux _ _ _ _ _

def Period (n : Nat) (f : Nat → Nat) := ∀ i, f (n+i)=f i

theorem rotate (k c f : Nat → Nat) (n t : Nat) (h : Period n f) :
    Period n (orbit k c f t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro i
    rw [orbit,stencil,stencil,ih,Nat.add_assoc,Nat.add_assoc,ih,ih]

theorem conserve (k c f : Nat → Nat) (n t : Nat) (h : Period n f) :
    fold 0 (orbit k c f t) n = scale k c t * fold 0 f n := by
  induction t with
  | zero => rw [orbit,scale,Nat.one_mul]
  | succ t ih =>
    have e := rotate k c f n t h
    rw [orbit,periodicSum Nat.add_assoc Nat.add_comm Nat.mul_add spread _ _ 0 rfl
      Nat.mul_zero strip _ n (e 0) (e 1),ih,scale,group]

theorem bounds (k c f : Nat → Nat) (a b t i : Nat)
    (init : ∀ j, a≤f j ∧ f j≤b) :
    scale k c t*a ≤ orbit k c f t i ∧ orbit k c f t i ≤ scale k c t*b := by
  induction t generalizing i with
  | zero => rw [scale,Nat.one_mul,Nat.one_mul]; exact init i
  | succ t ih =>
    rw [orbit,scale,group,group]
    exact inside _ _ _ _ _ _ _ (ih i) (ih (i+1)) (ih (i+2))

end Thermal
namespace Thermal

def cellWord (k c l x r : UInt8) : UInt32 :=
  k.toUInt32 * (l.toUInt32 + r.toUInt32) + c.toUInt32 * x.toUInt32
def massWord (k c : UInt8) : UInt16 := k.toUInt16 + k.toUInt16 + c.toUInt16
def guardWord (q : UInt16) (k : UInt8) : UInt8 := if massWord k 0 ≤ q then 1 else 0

theorem cellEquation (k c l x r : UInt8) :
    cellWord k c l x r = k.toUInt32*(l.toUInt32+r.toUInt32)+c.toUInt32*x.toUInt32 := rfl
theorem massEquation (k c : UInt8) :
    massWord k c = k.toUInt16+k.toUInt16+c.toUInt16 := rfl
theorem guardEquation (q : UInt16) (k : UInt8) :
    guardWord q k = (if massWord k 0 ≤ q then 1 else 0) := rfl

theorem exactCell (k c l x r : UInt8) :
    (cellWord k c l x r).toNat = cell k.toNat c.toNat l.toNat x.toNat r.toNat := by
  rw [cellEquation]
  have sides := Reading.sum (Reading.byte l) (Reading.byte r) (by decide)
  exact (Reading.sum (Reading.times (Reading.byte k) sides (by decide))
    (Reading.times (Reading.byte c) (Reading.byte x) (by decide)) (by decide)).left

theorem exactMass (k c : UInt8) :
    (massWord k c).toNat = mass k.toNat c.toNat := by
  rw [massEquation]
  have s := Nat.add_le_add (Reading.byte k).right (Reading.byte k).right
  have t := Nat.add_le_add s (Reading.byte c).right
  change ((k.toNat+k.toNat)%65536+c.toNat)%65536=_
  rw [Reading.noWrap (Nat.lt_of_le_of_lt s (by decide : 255+255<65536)),
      Reading.noWrap (Nat.lt_of_le_of_lt t (by decide : 255+255+255<65536))]
  rfl

theorem exactGuard (q : UInt16) (k : UInt8) :
    guardWord q k = (if k.toNat+k.toNat ≤ q.toNat then 1 else 0) := by
  rw [guardEquation]
  have h : (massWord k 0).toNat = k.toNat+k.toNat := exactMass k 0
  exact Decidable.byCases (p:=massWord k 0 ≤ q)
    (fun e => by rw [ite_eq_left e,← h,ite_eq_left (show (massWord k 0).toNat≤q.toNat from e)])
    (fun e => by rw [ite_eq_right e,← h,ite_eq_right (show ¬ (massWord k 0).toNat≤q.toNat from e)])

theorem readBoundary (q : UInt16) (k : UInt8) :
    guardWord q k = 1 ↔ Admissible q.toNat k.toNat := by
  rw [exactGuard]
  exact Iff.trans
    ⟨fun h => Decidable.byContradiction (fun e => by
      rw [ite_eq_right e] at h; exact (by decide : (0:UInt8) ≠ 1) h),
     fun e => ite_eq_left e⟩ (boundary ..).symm

theorem radixLinear (k c x y z a b d : Nat) :
    cell k c (x+256*a) (y+256*b) (z+256*d) =
    cell k c x y z + 256*cell k c a b d := by
  have swap (s t : Nat) : s*(256*t)=256*(s*t) := by
    rw [← group,Nat.mul_comm s 256,group]
  rw [linear Nat.add_assoc Nat.add_comm Nat.mul_add]
  unfold cell
  rw [← Nat.mul_add 256,
    swap k,swap c,← Nat.mul_add 256]

def wide (k c : UInt8) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | n+1, l, x, r =>
    if l=0 ∧ x=0 ∧ r=0 then 0 else
      (cellWord k c (UInt8.ofNat l) (UInt8.ofNat x) (UInt8.ofNat r)).toNat +
      256 * wide k c n (l/256) (x/256) (r/256)

theorem exactWide (k c : UInt8) (n l x r : Nat) (hl : l≤n) (hx : x≤n) (hr : r≤n) :
    wide k c n l x r = cell k.toNat c.toNat l x r := by
  induction n generalizing l x r with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hl,Nat.eq_zero_of_le_zero hx,Nat.eq_zero_of_le_zero hr]
    rfl
  | succ n ih =>
    rw [wide]
    exact Decidable.byCases (p:=l=0 ∧ x=0 ∧ r=0)
      (fun e => by rw [ite_eq_left e,e.left,e.right.left,e.right.right]; rfl)
      (fun e => by
        rw [ite_eq_right e,exactCell,
          ih _ _ _ (Radix.lower hl) (Radix.lower hx) (Radix.lower hr),
          ← radixLinear,Radix.low,Radix.low,Radix.low])

def words (k c : Nat → UInt8) (f : Nat → Nat) : Nat → Nat → Nat
  | 0 => f
  | t+1 => fun i =>
    let u := words k c f t
    wide (k t) (c t) (u i+u (i+1)+u (i+2)) (u i) (u (i+1)) (u (i+2))

def values (x : Nat → UInt8) (i : Nat) := (x i).toNat

def denom (k c : Nat → UInt8) : Nat → Nat
  | 0 => 1
  | t+1 => (massWord (k t) (c t)).toNat * denom k c t

theorem exactDenom (k c : Nat → UInt8) (t : Nat) :
    denom k c t = scale (values k) (values c) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [denom,exactMass,ih]; rfl

theorem exactWords (k c : Nat → UInt8) (f : Nat → Nat) (t i : Nat) :
    words k c f t i = orbit (values k) (values c) f t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [words]
    dsimp only
    rw [exactWide _ _ _ _ _ _
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
      (Nat.le_add_left _ _),ih,ih,ih]
    rfl

theorem readBounds (k c : Nat → UInt8) (f : Nat → Nat) (a b t i : Nat)
    (init : ∀ j, a≤f j ∧ f j≤b) :
    denom k c t*a ≤ words k c f t i ∧ words k c f t i ≤ denom k c t*b := by
  rw [exactWords,exactDenom]
  exact bounds _ _ _ _ _ _ _ init

theorem readTotal (k c : Nat → UInt8) (f : Nat → Nat) (n t : Nat) (h : Period n f) :
    fold 0 (words k c f t) n = denom k c t * fold 0 f n := by
  have e : fold 0 (words k c f t) n = fold 0 (orbit (values k) (values c) f t) n := by
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [fold,fold,ih,exactWords]
  rw [e,exactDenom]
  exact conserve _ _ _ _ _ h

theorem examples :
    guardWord 4 2=1 ∧ guardWord 3 2=0 ∧ cellWord 2 0 1 0 2=6 ∧
    cellWord 255 255 255 255 255=195075 := ⟨rfl,rfl,rfl,rfl⟩

end Thermal
