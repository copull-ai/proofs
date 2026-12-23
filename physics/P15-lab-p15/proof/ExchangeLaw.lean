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
set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace ExchangeLaw

theorem group (a b c : Nat) : a*b*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

theorem spread (a b c : Nat) : (a+b)*c=a*c+b*c := by
  rw [Nat.mul_comm,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

theorem swap (a b c : Nat) : a*b*c=a*c*b := by
  rw [group,Nat.mul_comm b c,← group]

theorem mesh {R : Type} [Mul R] (ma : ∀ a b c : R, a*b*c=a*(b*c))
    (mc : ∀ a b : R, a*b=b*a) (a b c d : R) :
    (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [ma,← ma b,mc b c,ma,← ma a]

theorem grid (a b n : Nat) : (a*b)^n=a^n*b^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,ih,mesh group Nat.mul_comm]

theorem remove (a b t : Nat) (h : a+t≤b+t) : a≤b := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih (Nat.le_of_succ_le_succ h)

theorem power (x n : Nat) : x^n ≤ (x+1)^n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [Nat.pow_succ,Nat.pow_succ]
    exact Nat.mul_le_mul ih (Nat.le_succ x)

theorem lower (x n : Nat) :
    x^n*x + x^n*n ≤ (x+1)^n*x := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have e := Nat.add_le_add (Nat.mul_le_mul_right x ih)
      (Nat.mul_le_mul_right x (power x n))
    rw [spread,swap (x^n) n,← spread ((x+1)^n*x),
        ← Nat.mul_succ ((x+1)^n) x] at e
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_succ (x^n*x) n,← Nat.add_assoc]
    exact e

theorem upper (x n : Nat) :
    (x+1)^n*(x+1) ≤ x^n*(x+1)+(x+1)^n*n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have e := Nat.mul_le_mul_right x ih
    rw [spread,swap (x^n),swap ((x+1)^n) n] at e
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_succ ((x+1)^n*(x+1)),
        Nat.mul_succ ((x+1)^n*(x+1)),← Nat.add_assoc]
    exact Nat.add_le_add_right
      (Nat.le_trans e (Nat.add_le_add_left (Nat.mul_le_mul_right n
        (Nat.mul_le_mul_left ((x+1)^n) (Nat.le_succ x))) _)) _

theorem square (m : Nat) : (m+1)*(m+1)=(m+2)*m+1 := by
  rw [Nat.mul_succ,Nat.succ_mul (m+1),Nat.add_assoc]

theorem first (m x : Nat) (e : x=(m+2)*m) :
    (x+1)^m*(m+1) ≤ x^m*(m+2) := by
  have t := Nat.mul_le_mul_right (m+2) (upper x m)
  rw [spread,swap ((x+1)^m) (x+1),swap (x^m) (x+1),group ((x+1)^m) m,
    Nat.mul_comm m (m+2),← e,Nat.mul_succ ((x+1)^m) (m+1),spread] at t
  have k := Nat.le_trans t (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ x)) _)
  have f := remove _ _ _ k
  rw [Nat.mul_comm _ (x+1),Nat.mul_comm (x^m*(m+2))] at f
  exact Nat.le_of_mul_le_mul_left f (Nat.zero_lt_succ x)

theorem second (m x : Nat) (e : x=(m+2)*m) (pos : 0<m) :
    x^(m+1)*(m+2) ≤ (x+1)^(m+1)*(m+1) := by
  have z : 0<x := by rw [e]; exact Nat.mul_pos (Nat.zero_lt_succ _) pos
  have t := Nat.mul_le_mul_right (m+1) (lower x (m+1))
  rw [spread,swap (x^(m+1)) x,group (x^(m+1)) (m+1) (m+1),square,← e,
      swap ((x+1)^(m+1)) x] at t
  have f := Nat.le_trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left (x^(m+1)) (Nat.le_succ x)) _) t
  rw [← spread,Nat.mul_comm _ x,Nat.mul_comm _ x] at f
  rw [Nat.mul_succ (x^(m+1)) (m+1)]
  exact Nat.le_of_mul_le_mul_left f z

def Ratio (a b c d : Nat) := a*d ≤ c*b

theorem chain {a b c d e f : Nat} (pos : 0<d)
    (h : Ratio a b c d) (k : Ratio c d e f) : Ratio a b e f := by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    d*(a*f) = a*d*f := by rw [Nat.mul_comm a d,group]
    _ ≤ c*b*f := Nat.mul_le_mul_right f h
    _ = b*(c*f) := by rw [Nat.mul_comm c b,group]
    _ ≤ b*(e*d) := Nat.mul_le_mul_left b k
    _ = d*(e*b) := by rw [Nat.mul_comm e d,← group,Nat.mul_comm b d,group,Nat.mul_comm b e]

theorem up (m : Nat) : Ratio ((m+1)^m) (m^m) ((m+2)^(m+1)) ((m+1)^(m+1)) := by
  rw [Ratio,Nat.pow_succ,Nat.pow_succ,← group,swap ((m+2)^m),← grid,← grid,square]
  exact first m _ rfl

theorem down (m : Nat) (p : 0<m) :
    Ratio ((m+2)^(m+2)) ((m+1)^(m+2)) ((m+1)^(m+1)) (m^(m+1)) := by
  rw [Ratio,Nat.pow_succ _ (m+1),Nat.pow_succ _ (m+1),swap ((m+2)^(m+1)),← group,
    ← grid,← grid,square]
  exact second m _ rfl p

theorem mid (m : Nat) : Ratio ((m+1)^m) (m^m) ((m+1)^(m+1)) (m^(m+1)) := by
  rw [Ratio,Nat.pow_succ,Nat.pow_succ,← group,swap ((m+1)^m) (m+1)]
  exact Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem compare (u x : Nat) (p : 0<x) :
    Ratio ((u+1)^u) (u^u) ((x+1)^(x+1)) (x^(x+1)) := by

  have pos (m : Nat) : 0<m^m := by
    cases m with
    | zero => exact Nat.zero_lt_succ 0
    | succ n => exact Nat.pow_pos (Nat.zero_lt_succ n)
  exact Or.elim (Nat.le_total u x)
    (fun h => by
      have push : Ratio ((u+1)^u) (u^u) ((x+1)^x) (x^x) := by
        clear p
        induction h with
        | refl => exact Nat.le_refl _
        | @step n _ ih => exact chain (pos n) ih (up n)
      exact chain (pos x) push (mid x))
    (fun h => by
      have pull : Ratio ((u+1)^(u+1)) (u^(u+1)) ((x+1)^(x+1)) (x^(x+1)) := by
        induction h with
        | refl => exact Nat.le_refl _
        | @step n e ih => exact chain (Nat.pow_pos (Nat.le_trans p e)) (down n (Nat.le_trans p e)) ih
      exact chain (Nat.pow_pos (Nat.le_trans p h)) (mid u) pull)

def weight (n : Nat) := n^n

theorem tangent (u x : Nat) :
    weight (u+1)*(weight x*x) ≤ weight (x+1)*(weight u*(u+1)) := by
  cases x with
  | zero => exact Nat.zero_le _
  | succ x =>
    have d := Nat.mul_le_mul_right (u+1) (compare u (x+1) (Nat.zero_lt_succ _))
    rw [swap ((u+1)^u),group ((x+2)^(x+2)),Nat.pow_succ _ (x+1)] at d
    unfold weight
    rw [Nat.pow_succ (u+1)]
    exact d

end ExchangeLaw
namespace ExchangeLaw

theorem twist (a b c : Nat) : a*(b*c)=b*(a*c) := by
  rw [← group,Nat.mul_comm a b,group]

theorem exponent (a m n : Nat) : a^(m+n)=a^m*a^n := by
  induction n with
  | zero => rw [Nat.pow_zero,Nat.mul_one]; rfl
  | succ n ih =>
    rw [Nat.add_succ,Nat.pow_succ,ih,Nat.pow_succ a n,group]

theorem multiply (a m n : Nat) : a^(m*n)=(a^m)^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,exponent,ih,Nat.pow_succ]

theorem powerMono {a b : Nat} (h : a≤b) (n : Nat) : a^n≤b^n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [Nat.pow_succ,Nat.pow_succ]
    exact Nat.mul_le_mul ih h

theorem powerReflect {a b n : Nat} (pos : 0<n) (h : a^n≤b^n) : a≤b := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl _ pos)
  | succ n =>
    exact Nat.le_of_not_gt (fun e => by
      have k := Nat.mul_lt_mul_of_pos_left e (Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) e) (n:=n))
      have t := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b (powerMono (Nat.le_of_lt e) n)) k
      rw [Nat.pow_succ,Nat.pow_succ] at h
      exact Nat.not_le_of_gt t h)

class Carrier (R : Type) where
  neutral : R
  join : R → R → R
  act : Nat → R → R
  assoc : ∀ a b c, join (join a b) c=join a (join b c)
  comm : ∀ a b, join a b=join b a
  zero : join neutral neutral=neutral
  empty : ∀ k, act k neutral=neutral
  unit : ∀ a, act 0 a=neutral
  split : ∀ m n a, act (m+n) a=join (act m a) (act n a)
  compose : ∀ m n a, act (m*n) a=act m (act n a)
  expand : ∀ k a b, act k (join a b)=join (act k a) (act k b)

abbrev additive : Carrier Nat :=
  ⟨0,Nat.add,Nat.mul,Nat.add_assoc,Nat.add_comm,rfl,Nat.mul_zero,Nat.zero_mul,
   spread,group,Nat.mul_add⟩

abbrev multiplicative : Carrier Nat :=
  ⟨1,Nat.mul,fun k x => x^k,group,Nat.mul_comm,rfl,
   (fun k => by induction k with
     | zero => rfl
     | succ k ih => rw [Nat.pow_succ,ih]),
   (fun _ => rfl),(fun m n a => exponent a m n),
   (fun m n a => by rw [Nat.mul_comm m n,multiply]),
   (fun k a b => grid a b k)⟩

open Carrier

def collect {R : Type} [Carrier R] (f : Nat → R) : Nat → R
  | 0 => neutral
  | n+1 => join (collect f n) (f n)

def aggregate {R : Type} [Carrier R] (w : Nat → Nat) (f : Nat → R) (n : Nat) :=
  collect (fun i => act (w i) (f i)) n

def total (f : Nat → Nat) (n : Nat) := @collect Nat additive f n
def sum (w f : Nat → Nat) (n : Nat) := @aggregate Nat additive w f n
def prod (w f : Nat → Nat) (n : Nat) := @aggregate Nat multiplicative w f n

theorem nextTotal (f : Nat → Nat) (n : Nat) : total f (n+1)=total f n+f n := rfl
theorem nextSum (w f : Nat → Nat) (n : Nat) : sum w f (n+1)=sum w f n+w n*f n := rfl
theorem nextProd (w f : Nat → Nat) (n : Nat) : prod w f (n+1)=prod w f n*f n^(w n) := rfl

def Balanced (p : Nat → Nat) (a : Nat → Nat → Nat) (n : Nat) :=
  ∀ i j, i<n → j<n → p i * a i j = p j * a j i

def Rows (a : Nat → Nat → Nat) (n q : Nat) := ∀ i, i<n → total (a i) n=q

section Fold
variable {R : Type} [Carrier R]

theorem combine (x y z t : R) :
    join (join x y) (join z t)=join (join x z) (join y t) := by
  rw [assoc,← assoc y,comm y z,assoc z,← assoc]

theorem same (f g : Nat → R) (n : Nat) (h : ∀ i, i<n → f i=g i) :
    collect f n=collect g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [collect,collect,ih (fun i e => h i (Nat.le_succ_of_le e)),h n (Nat.lt_succ_self _)]

theorem align (f g : Nat → R) (n : Nat) :
    collect (fun i => join (f i) (g i)) n=join (collect f n) (collect g n) := by
  induction n with
  | zero => exact Carrier.zero.symm
  | succ n ih => rw [collect,collect,collect,ih,combine]

theorem repeatNeutral (n : Nat) : collect (fun _ => (neutral : R)) n=neutral := by
  induction n with
  | zero => rfl
  | succ n ih => rw [collect,ih,Carrier.zero]

theorem transpose (f : Nat → Nat → R) (n m : Nat) :
    collect (fun i => collect (f i) m) n =
    collect (fun j => collect (fun i => f i j) n) m := by
  induction n with
  | zero => exact (repeatNeutral m).symm
  | succ n ih =>
    rw [collect,ih]
    exact (align (fun j => collect (fun i => f i j) n) (f n) m).symm

theorem distribute (k : Nat) (f : Nat → R) (n : Nat) :
    collect (fun i => act k (f i)) n=act k (collect f n) := by
  induction n with
  | zero => exact (empty _).symm
  | succ n ih => rw [collect,collect,ih,expand]

theorem constant (w : Nat → Nat) (x : R) (n : Nat) :
    aggregate w (fun _ => x) n=act (total w n) x := by
  unfold aggregate
  induction n with
  | zero => exact (unit _).symm
  | succ n ih => rw [collect,ih,nextTotal,split]

theorem invariant (p : Nat → Nat) (a : Nat → Nat → Nat) (n q : Nat)
    (balance : Balanced p a n) (row : Rows a n q) (f : Nat → R) :
    aggregate p (fun i => aggregate (a i) f n) n = act q (aggregate p f n) := by
  let pair := fun i j => act (p i) (act (a i j) (f j))
  calc
    _ = collect (fun i => collect (pair i) n) n :=
      same _ _ _ (fun i _ => (distribute (p i) (fun j => act (a i j) (f j)) n).symm)
    _ = collect (fun j => collect (fun i => pair i j) n) n := transpose pair n n
    _ = collect (fun j => act q (act (p j) (f j))) n := by
      apply same
      intro j hj
      have e : ∀ i, i<n → pair i j=act (a j i) (act (p j) (f j)) := by
        intro i hi
        unfold pair
        rw [← compose,balance i j hi hj,Nat.mul_comm,compose]
      rw [same _ _ n e]
      exact (constant (a j) (act (p j) (f j)) n).trans
        (congrArg (fun k => act k (act (p j) (f j))) (row j hj))
    _ = _ := distribute q (fun j => act (p j) (f j)) n

end Fold

end ExchangeLaw
namespace ExchangeLaw

theorem positive (x : Nat) : 0<weight x := by
  cases x with
  | zero => exact Nat.zero_lt_succ _
  | succ x => exact Nat.pow_pos (Nat.zero_lt_succ _)

theorem convex (x y : Nat) (e : x≤y) :
    weight (x+1)*weight y ≤ weight (y+1)*weight x := by
  exact Or.elim (Nat.eq_or_lt_of_le e)
    (fun h => by rw [h]; exact Nat.le_refl _)
    (fun h => by
      have t := tangent x y
      rw [← group,← group] at t
      have k := Nat.le_trans t (Nat.mul_le_mul_left _ (show x+1≤y from h))
      rw [Nat.mul_comm _ y,Nat.mul_comm _ y] at k
      exact Nat.le_of_mul_le_mul_left k (Nat.lt_of_le_of_lt (Nat.zero_le _) h))

def tilt (z n : Nat) := weight n * weight z^n
def rate (z n : Nat) := weight (z+1)^n

theorem adjacent (z n : Nat) :
    tilt z n*rate z (n+1)=weight n*weight (z+1)*(weight z^n*rate z n) ∧
    tilt z (n+1)*rate z n=weight (n+1)*weight z*(weight z^n*rate z n) := by
  unfold tilt rate
  rw [Nat.pow_succ,Nat.pow_succ,
    Nat.mul_comm (weight (z+1)^n) (weight (z+1)),
    mesh group Nat.mul_comm (weight n) (weight z^n),
    Nat.mul_comm (weight z^n) (weight z),
    ← group (weight (n+1)),group (weight (n+1)*weight z)]
  exact ⟨rfl,rfl⟩

theorem support (z n : Nat) :
    weight z * (weight z^z * weight (z+1)^n) ≤
    weight n * (weight z^n * weight (z+1)^z) := by
  have pos (i : Nat) : 0<rate z i := Nat.pow_pos (positive _)
  have e : Ratio (tilt z z) (rate z z) (tilt z n) (rate z n) := by
    exact Or.elim (Nat.le_total z n)
      (fun h => by
        induction h with
        | refl => exact Nat.le_refl _
        | @step i e ih =>
          apply chain (pos i) ih
          rw [Ratio,(adjacent z i).left,(adjacent z i).right,
            Nat.mul_comm (weight i) (weight (z+1))]
          exact Nat.mul_le_mul_right _ (convex z i e))
      (fun h => by
        have pull : ∀ i, n≤i → i≤z → Ratio (tilt z i) (rate z i) (tilt z n) (rate z n) := by
          intro i u
          induction u with
          | refl => intro _; exact Nat.le_refl _
          | @step i _ ih =>
            intro hi
            apply chain (pos i) _ (ih (Nat.le_of_succ_le hi))
            rw [Ratio,(adjacent z i).left,(adjacent z i).right,
              Nat.mul_comm (weight i) (weight (z+1))]
            exact Nat.mul_le_mul_right _ (convex i z (Nat.le_of_succ_le hi))
        exact pull z h (Nat.le_refl _))
  rw [← group,← group]
  exact e

theorem prodMul (w f g : Nat → Nat) (n : Nat) :
    prod w (fun i => f i*g i) n=prod w f n*prod w g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nextProd,nextProd,nextProd,grid,ih,mesh group Nat.mul_comm]

theorem prodLe (w f g : Nat → Nat) (n : Nat) (h : ∀ i, i<n → f i≤g i) :
    prod w f n≤prod w g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [nextProd,nextProd]
    exact Nat.mul_le_mul (ih (fun i e => h i (Nat.le_succ_of_le e)))
      (powerMono (h _ (Nat.lt_succ_self _)) _)

theorem prodEq (w f g : Nat → Nat) (n : Nat) (h : ∀ i, f i=g i) :
    prod w f n=prod w g n :=
  Nat.le_antisymm (prodLe w f g n (fun i _ => Nat.le_of_eq (h i)))
    (prodLe w g f n (fun i _ => Nat.le_of_eq (h i).symm))

theorem prodConst (w : Nat → Nat) (k n : Nat) :
    prod w (fun _ => k) n=k^(total w n) :=
  @constant Nat multiplicative w k n

theorem prodPow (w f : Nat → Nat) (k n : Nat) :
    prod w (fun i => f i^k) n=prod w f n^k := by
  induction n with
  | zero =>
    change 1=1^k
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.pow_succ,← ih]
  | succ n ih =>
    rw [nextProd,nextProd,ih,grid,← multiply (f n) k,← multiply,Nat.mul_comm k (w n)]

theorem prodExp (w f : Nat → Nat) (k n : Nat) :
    prod w (fun i => k^(f i)) n=k^(sum w f n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nextProd,nextSum,ih,exponent,← multiply,Nat.mul_comm (f n)]

theorem sumScale (w f : Nat → Nat) (k n : Nat) :
    sum w (fun i => k*f i) n=k*sum w f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nextSum,nextSum,ih,twist (w n) k,← Nat.mul_add]

theorem homogeneous (q x : Nat) : weight (q*x)=(q^x*weight x)^q := by
  unfold weight
  rw [grid q x,Nat.mul_comm q x,multiply q,multiply x,grid]

theorem exchange (w f : Nat → Nat) (q n : Nat) :
    prod w (fun i => weight (q*f i)) n =
    (q^(sum w f n)*prod w (fun i => weight (f i)) n)^q := by
  rw [prodEq _ _ (fun i => (q^(f i)*weight (f i))^q) n
    (fun i => homogeneous q (f i)),prodPow,prodMul,prodExp]

theorem jensen (w f : Nat → Nat) (q n : Nat) (norm : total w n=q) (pos : 0<q) :
    weight (sum w f n) ≤ q^(sum w f n)*prod w (fun i => weight (f i)) n := by
  let z := sum w f n
  have t := prodLe w
    (fun i => weight z * (weight z^z * weight (z+1)^(q*f i)))
    (fun i => weight (q*f i) * (weight z^(q*f i) * weight (z+1)^z))
    n (fun i _ => support z (q*f i))
  rw [prodMul,prodMul,prodMul,prodMul,
      prodConst,prodConst,prodConst,prodExp,prodExp,sumScale,norm,
      exchange,Nat.mul_comm q (sum w f n),multiply _ (sum w f n),multiply _ (sum w f n)] at t
  have k := Nat.mul_pos
    (Nat.pow_pos (n:=q) (Nat.pow_pos (n:=z) (positive z)))
    (Nat.pow_pos (n:=q) (Nat.pow_pos (n:=z) (positive (z+1))))
  apply powerReflect pos
  apply Nat.le_of_mul_le_mul_left _ k
  rw [Nat.mul_comm _ (weight _^q),Nat.mul_comm _ ((_ * _) ^ q)]
  exact t

end ExchangeLaw
namespace ExchangeLaw

def unit (j i : Nat) := if i=j then 1 else 0

theorem basis (f : Nat → Nat) (j n : Nat) :
    sum f (unit j) n = if j<n then f j else 0 := by
  induction n with
  | zero => rw [ite_eq_right (Nat.not_lt_zero _)]; rfl
  | succ n ih =>
    rw [nextSum,ih,unit]
    exact Decidable.byCases (p:=n=j)
      (fun h => by
        rw [ite_eq_left h,h,ite_eq_right (Nat.lt_irrefl _),ite_eq_left (Nat.lt_succ_self _),
            Nat.mul_one,Nat.zero_add])
      (fun h => by
        rw [ite_eq_right h,Nat.mul_zero,Nat.add_zero]
        exact Decidable.byCases (p:=j<n)
          (fun k => by rw [ite_eq_left k,ite_eq_left (show j<n+1 from Nat.le_succ_of_le k)])
          (fun k => by
            have m : ¬j<n+1 := fun e => Or.elim (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e))
              (fun t => h t.symm) k
            rw [ite_eq_right k,ite_eq_right m]))

def step (a : Nat → Nat → Nat) (f : Nat → Nat) (n i : Nat) := sum (a i) f n

def incoming (p : Nat → Nat) (a : Nat → Nat → Nat) (f : Nat → Nat) (n i : Nat) :=
  sum (fun j => p j*a j i) f n

theorem detailed (p : Nat → Nat) (a : Nat → Nat → Nat) (n : Nat) :
    Balanced p a n ↔ ∀ f i, i<n → p i * step a f n i = incoming p a f n i := by
  constructor
  · intro h f i hi
    have e : ∀ m, m≤n → p i * step a f m i = incoming p a f m i := by
      intro m
      unfold step incoming
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro u
        rw [nextSum,nextSum,Nat.mul_add,ih (Nat.le_of_succ_le u),← group,h i m hi u]
    exact e n (Nat.le_refl _)
  · intro h i j hi hj
    have e := h (unit j) i hi
    rw [step,incoming,basis,basis,ite_eq_left hj,ite_eq_left hj] at e
    exact e

theorem stationarity (p : Nat → Nat) (a : Nat → Nat → Nat) (n q : Nat)
    (balance : Balanced p a n) (row : Rows a n q) (i : Nat) (hi : i<n) :
    incoming p a (fun _ => 1) n i=p i*q := by
  rw [← (detailed p a n).mp balance _ _ hi,step]
  have s : sum (a i) (fun _ => 1) n = total (a i) n*1 :=
    @constant Nat additive (a i) 1 n
  rw [s,Nat.mul_one,row i hi]

def entropy (p f : Nat → Nat) (n : Nat) := prod p (fun i => weight (f i)) n

theorem massStep (p : Nat → Nat) (a : Nat → Nat → Nat) (f : Nat → Nat)
    (n q : Nat) (balance : Balanced p a n) (row : Rows a n q) :
    sum p (step a f n) n=q*sum p f n :=
  @invariant Nat additive p a n q balance row f

theorem entropyStep (p : Nat → Nat) (a : Nat → Nat → Nat) (f : Nat → Nat)
    (n q : Nat) (balance : Balanced p a n) (row : Rows a n q) (pos : 0<q) :
    entropy p (step a f n) n ≤ q^(sum p (step a f n) n)*entropy p f n^q := by
  have t := prodLe p (fun i => weight (step a f n i))
    (fun i => q^(step a f n i) * prod (a i) (fun j => weight (f j)) n)
    n (fun i e => jensen (a i) f q n (row i e) pos)
  have reduced : prod p (fun i => prod (a i) (fun j => weight (f j)) n) n=entropy p f n^q :=
    @invariant Nat multiplicative p a n q balance row (fun j => weight (f j))
  rw [prodMul,prodExp,reduced] at t
  exact t

def orbit (a : Nat → Nat → Nat → Nat) (f : Nat → Nat) (n : Nat) : Nat → Nat → Nat
  | 0 => f
  | t+1 => step (a t) (orbit a f n t) n

def scale (q : Nat → Nat) : Nat → Nat
  | 0 => 1
  | t+1 => q t*scale q t

def Path (p q : Nat → Nat) (a : Nat → Nat → Nat → Nat) (n t : Nat) :=
  ∀ i, i<t → Balanced p (a i) n ∧ Rows (a i) n (q i) ∧ 0<q i

theorem advance (p q : Nat → Nat) (a : Nat → Nat → Nat → Nat) (n t : Nat) :
    Path p q a n (t+1) ↔ Path p q a n t ∧
      Balanced p (a t) n ∧ Rows (a t) n (q t) ∧ 0<q t :=
  ⟨fun h => ⟨fun i e => h i (Nat.le_succ_of_le e),h t (Nat.lt_succ_self _)⟩,
   fun h i e => Or.elim (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e))
     (fun k => by rw [k]; exact h.right) (h.left i)⟩

theorem mass (p q : Nat → Nat) (a : Nat → Nat → Nat → Nat)
    (f : Nat → Nat) (n t : Nat) (h : Path p q a n t) :
    sum p (orbit a f n t) n = scale q t * sum p f n := by
  induction t with
  | zero => rw [scale,Nat.one_mul]; rfl
  | succ t ih =>
    have e := (advance ..).mp h
    rw [orbit,massStep _ _ _ n (q t) e.right.left e.right.right.left,
      ih e.left,scale,group]

theorem contraction (p q : Nat → Nat) (a : Nat → Nat → Nat → Nat)
    (f : Nat → Nat) (n t : Nat) (h : Path p q a n t) :
    entropy p (orbit a f n t) n ≤
      scale q t^(sum p (orbit a f n t) n)*entropy p f n^(scale q t) := by
  induction t with
  | zero =>
    have unitPower (k : Nat) : 1^k=1 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Nat.pow_succ,ih]
    have once (v : Nat) : v^1=v := Nat.one_mul v
    rw [scale,orbit,unitPower,Nat.one_mul,once]
    exact Nat.le_refl _
  | succ t ih =>
    have e := (advance ..).mp h
    have k := entropyStep p (a t) (orbit a f n t) n (q t)
      e.right.left e.right.right.left e.right.right.right
    apply Nat.le_trans k
    apply Nat.le_trans (Nat.mul_le_mul_left _ (powerMono (ih e.left) (q t)))
    rw [grid,scale,grid,← multiply,← multiply,
      orbit,massStep _ _ _ n (q t) e.right.left e.right.right.left,
      Nat.mul_comm (sum p (orbit a f n t) n) (q t),
      Nat.mul_comm (scale q t) (q t),group]
    exact Nat.le_refl _

def dual (x y : Nat) : Nat → Nat
  | 0 => x
  | _+1 => y

theorem concrete :
    Balanced (dual 1 2) (fun _ => dual 1 2) 2 ∧
    Rows (fun _ => dual 1 2) 2 3 ∧
    entropy (dual 1 2) (step (fun _ => dual 1 2) (dual 3 0) 2) 2 <
      3^9*entropy (dual 1 2) (dual 3 0) 2 ^3 := by
  refine ⟨fun i j _ _ => Nat.mul_comm _ _,fun _ _ => rfl,?_⟩
  change 3^3 * (3^3)^2 < 3^9 * (3^3)^3
  decide

theorem loss :
    3^16 * entropy (dual 1 1) (dual 3 1) 2 ^3 <
      entropy (dual 1 1) (dual 9 7) 2 := by
  change 3^16 * (3^3)^3 < 9^9 * 7^7
  decide

end ExchangeLaw
namespace ExchangeLaw

def termWord (a x : UInt8) : UInt16 := a.toUInt16*x.toUInt16
def flowWord (p a x : UInt8) : UInt32 := (termWord p a).toUInt32*x.toUInt32
def testWord (p a r b : UInt8) : UInt8 :=
  if termWord p a = termWord r b then 1 else 0

theorem termEquation (a x : UInt8) : termWord a x=a.toUInt16*x.toUInt16 := rfl
theorem flowEquation (p a x : UInt8) :
    flowWord p a x=(termWord p a).toUInt32*x.toUInt32 := rfl
theorem testEquation (p a r b : UInt8) :
    testWord p a r b=(if termWord p a = termWord r b then 1 else 0) := rfl

theorem exactTerm (a x : UInt8) : (termWord a x).toNat=a.toNat*x.toNat := by
  rw [termEquation]
  exact Reading.noWrap (x:=a.toNat*x.toNat) (n:=65536)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Reading.byte a).right (Reading.byte x).right) (by decide))

theorem exactFlow (p a x : UInt8) : (flowWord p a x).toNat=p.toNat*a.toNat*x.toNat := by
  rw [flowEquation]
  have e : Reading.Fits (termWord p a).toUInt32 (p.toNat*a.toNat) (255*255) :=
    ⟨exactTerm ..,Nat.mul_le_mul (Reading.byte p).right (Reading.byte a).right⟩
  exact (Reading.times e (Reading.byte x) (by decide)).left

theorem sameValue (a b : UInt16) (e : a.toNat=b.toNat) : a=b := by
  obtain ⟨⟨⟨u,_⟩⟩⟩ := a
  obtain ⟨⟨⟨v,_⟩⟩⟩ := b
  change u=v at e
  cases e
  rfl

theorem exactTest (p a r b : UInt8) :
    testWord p a r b=(if p.toNat*a.toNat=r.toNat*b.toNat then 1 else 0) := by
  rw [testEquation,← exactTerm,← exactTerm]
  exact Decidable.byCases (p:=termWord p a = termWord r b)
    (fun h => by rw [h,ite_eq_left (Eq.refl _),ite_eq_left (Eq.refl _)])
    (fun h => by rw [ite_eq_right h,ite_eq_right
      (show ¬(termWord p a).toNat=(termWord r b).toNat from fun e => h (sameValue _ _ e))])

theorem tested (p a r b : UInt8) :
    testWord p a r b=1 ↔ p.toNat*a.toNat=r.toNat*b.toNat := by
  rw [exactTest]
  exact ⟨fun h => Decidable.byContradiction (fun e => by
      rw [ite_eq_right e] at h; exact (by decide : (0:UInt8)≠1) h),
    fun e => ite_eq_left e⟩

def expand (g : UInt8 → Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,x => if x=0 then 0 else g (UInt8.ofNat x)+256*expand g n (x/256)

theorem exactExpand (g : UInt8 → Nat) (k : Nat) (h : ∀ b : UInt8, g b=k*b.toNat)
    (n x : Nat) (e : x≤n) : expand g n x=k*x := by
  induction n generalizing x with
  | zero => rw [Nat.eq_zero_of_le_zero e]; rfl
  | succ n ih =>
    rw [expand]
    exact Decidable.byCases (p:=x=0)
      (fun p => by rw [ite_eq_left p,p]; rfl)
      (fun p => by
        rw [ite_eq_right p,h,ih _ (Radix.lower e),twist 256 k,← Nat.mul_add,Radix.low])

def words (p : Nat → UInt8) (i : Nat) := (p i).toNat
def table (a : Nat → Nat → UInt8) (i j : Nat) := (a i j).toNat
def tables (a : Nat → Nat → Nat → UInt8) (t : Nat) := table (a t)

def check (p : Nat → UInt8) (a : Nat → Nat → UInt8) (n : Nat) :=
  ∀ i j, i<n → j<n → testWord (p i) (a i j) (p j) (a j i)=1

theorem exactCheck (p : Nat → UInt8) (a : Nat → Nat → UInt8) (n : Nat) :
    check p a n ↔ Balanced (words p) (table a) n :=
  ⟨fun h i j u v => (tested ..).mp (h i j u v),
   fun h i j u v => (tested ..).mpr (h i j u v)⟩

def run (a : Nat → Nat → Nat → UInt8) (f : Nat → Nat) (n : Nat) : Nat → Nat → Nat
  | 0,i => f i
  | t+1,i => total (fun j => expand (fun b => (termWord (a t i j) b).toNat)
      (run a f n t j) (run a f n t j)) n

theorem exactRun (a : Nat → Nat → Nat → UInt8) (f : Nat → Nat) (n t i : Nat) :
    run a f n t i = orbit (tables a) f n t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,orbit]
    apply @same Nat additive
    intro j _
    rw [exactExpand _ (a t i j).toNat (exactTerm (a t i j)) _ _ (Nat.le_refl _),ih]
    rfl

def flux (p : Nat → UInt8) (a : Nat → Nat → UInt8) (f : Nat → Nat) (n i : Nat) :=
  total (fun j => expand (fun b => (flowWord (p j) (a j i) b).toNat) (f j) (f j)) n

theorem exactFlux (p : Nat → UInt8) (a : Nat → Nat → UInt8) (f : Nat → Nat) (n i : Nat) :
    flux p a f n i=incoming (words p) (table a) f n i := by
  apply @same Nat additive
  intro j _
  exact exactExpand _ _ (exactFlow (p j) (a j i)) _ _ (Nat.le_refl _)

theorem link (p : Nat → UInt8) (a : Nat → Nat → UInt8) (n : Nat) :
    check p a n ↔ ∀ f i, i<n → (p i).toNat * step (table a) f n i = flux p a f n i :=
  Iff.trans (exactCheck ..) (Iff.trans (detailed ..)
    ⟨fun h f i e => (h f i e).trans (exactFlux ..).symm,
     fun h f i e => (h f i e).trans (exactFlux ..)⟩)

def Legal (p : Nat → UInt8) (q : Nat → Nat) (a : Nat → Nat → Nat → UInt8) (n t : Nat) :=
  ∀ i, i<t → check p (a i) n ∧ Rows (table (a i)) n (q i) ∧ 0<q i

theorem exactPath (p : Nat → UInt8) (q : Nat → Nat) (a : Nat → Nat → Nat → UInt8)
    (n t : Nat) : Legal p q a n t ↔ Path (words p) q (tables a) n t :=
  ⟨fun h i e => ⟨(exactCheck ..).mp (h i e).left,(h i e).right⟩,
   fun h i e => ⟨(exactCheck ..).mpr (h i e).left,(h i e).right⟩⟩

theorem observeMass (p : Nat → UInt8) (a : Nat → Nat → Nat → UInt8)
    (f : Nat → Nat) (n t : Nat) :
    sum (words p) (run a f n t) n = sum (words p) (orbit (tables a) f n t) n := by
  apply @same Nat additive
  intro i _
  rw [exactRun]

theorem observeEntropy (p : Nat → UInt8) (a : Nat → Nat → Nat → UInt8)
    (f : Nat → Nat) (n t : Nat) :
    entropy (words p) (run a f n t) n = entropy (words p) (orbit (tables a) f n t) n :=
  prodEq _ _ _ n (fun i => congrArg weight (exactRun a f n t i))

theorem readMass (p : Nat → UInt8) (q : Nat → Nat) (a : Nat → Nat → Nat → UInt8)
    (f : Nat → Nat) (n t : Nat) (h : Legal p q a n t) :
    sum (words p) (run a f n t) n = scale q t * sum (words p) f n :=
  (observeMass p a f n t).trans (mass _ _ _ _ _ _ ((exactPath ..).mp h))

theorem readEntropy (p : Nat → UInt8) (q : Nat → Nat) (a : Nat → Nat → Nat → UInt8)
    (f : Nat → Nat) (n t : Nat) (h : Legal p q a n t) :
    entropy (words p) (run a f n t) n ≤
      scale q t^(sum (words p) (run a f n t) n) * entropy (words p) f n^(scale q t) := by
  rw [observeEntropy,observeMass]
  exact contraction _ _ _ _ _ _ ((exactPath ..).mp h)

theorem readForward (p : Nat → UInt8) (q : Nat → Nat) (a : Nat → Nat → Nat → UInt8)
    (f : Nat → Nat) (n t : Nat) (h : Legal p q a n (t+1)) :
    total (flux p (a t) (run a f n t) n) n = scale q (t+1) * sum (words p) f n := by
  rw [← readMass p q a f n (t+1) h]
  apply @same Nat additive
  intro i e
  have fact := (link ..).mp (h t (Nat.lt_succ_self _)).left (run a f n t) i e
  rw [← fact,exactRun,orbit]
  apply congrArg (fun z => (p i).toNat*z)
  apply @same Nat additive
  intro j _
  rw [exactRun]
  rfl

theorem samples : testWord 1 2 2 1=1 ∧ testWord 1 0 1 2=0 ∧
    termWord 255 255=65025 ∧ flowWord 255 255 255=16581375 := ⟨rfl,rfl,rfl,rfl⟩

end ExchangeLaw
