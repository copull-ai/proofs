set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

namespace Scalar
theorem nCancel {a b : Nat} : (t : Nat) → a + t = b + t → a = b
  | 0, h => h | t + 1, h => nCancel t (Nat.succ.inj h)
theorem nMulAssoc (a b : Nat) : (c : Nat) → a * b * c = a * (b * c)
  | 0 => rfl | c + 1 => by rw [Nat.mul_succ, Nat.mul_succ, Nat.left_distrib, nMulAssoc a b c]
theorem nRightDistrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]
theorem nMulLeftComm (a b c : Nat) : a * (b * c) = b * (a * c) := by rw [← nMulAssoc, Nat.mul_comm a b, nMulAssoc]
/-- Positive and negative parts; `Rep x a b` says `x = a - b`. -/
def pp : Int → Nat
  | .ofNat n => n | .negSucc _ => 0
def nn : Int → Nat
  | .ofNat _ => 0 | .negSucc n => n + 1
def Rep (x : Int) (a b : Nat) : Prop := pp x + b = nn x + a
theorem repSelf (x : Int) : Rep x (pp x) (nn x) := Nat.add_comm _ _
theorem rep0 : Rep 0 0 0 := rfl
theorem rep1 : Rep 1 1 0 := rfl
theorem repSubNatNat : (a b : Nat) → Rep (Int.subNatNat a b) a b
  | 0, b => by
    cases b with
    | zero => rfl
    | succ b => exact Nat.zero_add (b + 1)
  | a+1, 0 => by unfold Int.subNatNat; rw [Nat.zero_sub]; exact (Nat.zero_add (a + 1)).symm
  | a+1, b+1 => by
    have e : Int.subNatNat (a + 1) (b + 1) = Int.subNatNat a b := by
      unfold Int.subNatNat; rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
    rw [e]; exact congrArg Nat.succ (repSubNatNat a b)
theorem repMove {x : Int} {a b c d : Nat} (h : Rep x a b) (e : a + d = c + b) : Rep x c d :=
  nCancel b (by calc pp x + d + b = pp x + b + d := by simp only [-eq_self, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]; rfl
                  _ = nn x + (a + d) := by rw [h]; simp only [-eq_self, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]; rfl
                  _ = nn x + c + b := by rw [e]; simp only [-eq_self, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]; rfl)
theorem repAdd {x y : Int} {a b c d : Nat} (hx : Rep x a b) (hy : Rep y c d) : Rep (x + y) (a + c) (b + d) := by
  have h0 : Rep (x + y) (pp x + pp y) (nn x + nn y) := by
    cases x with
    | ofNat m => cases y with
      | ofNat n => exact (Nat.zero_add _).symm
      | negSucc n => show Rep (Int.subNatNat m (n + 1)) (m + 0) (0 + (n + 1)); rw [Nat.zero_add]; exact repSubNatNat _ _
    | negSucc m => cases y with
      | ofNat n => show Rep (Int.subNatNat n (m + 1)) (0 + n) ((m + 1) + 0); rw [Nat.zero_add]; exact repSubNatNat _ _
      | negSucc n => show 0 + ((m + 1) + (n + 1)) = (m + n + 1 + 1) + (0 + 0); simp only [-eq_self, Nat.left_distrib, nRightDistrib, nMulAssoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_comm, nMulLeftComm, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.one_mul]; rfl
  apply repMove h0
  calc pp x + pp y + (b + d) = (pp x + b) + (pp y + d) := by simp only [-eq_self, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]; rfl
    _ = a + c + (nn x + nn y) := by rw [hx, hy]; simp only [-eq_self, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]; rfl
theorem repNeg {x : Int} {a b : Nat} (h : Rep x a b) : Rep (-x) b a := by
  have e1 : pp (-x) = nn x ∧ nn (-x) = pp x := by
    cases x with
    | ofNat n => cases n <;> exact ⟨rfl, rfl⟩
    | negSucc n => exact ⟨rfl, rfl⟩
  unfold Rep; rw [e1.1, e1.2]; exact h.symm
theorem repMul {x y : Int} {a b c d : Nat} (hx : Rep x a b) (hy : Rep y c d) :
    Rep (x * y) (a * c + b * d) (a * d + b * c) := by
  have pN (k : Nat) : pp (Int.negOfNat k) = 0 := by cases k <;> rfl
  have nN (k : Nat) : nn (Int.negOfNat k) = k := by cases k <;> rfl
  have h0 : Rep (x * y) (pp x * pp y + nn x * nn y) (pp x * nn y + nn x * pp y) := by
    cases x with
    | ofNat m => cases y with
      | ofNat n => show m * n + (m * 0 + 0 * n) = 0 + (m * n + 0 * 0); simp only [-eq_self, Nat.left_distrib, nRightDistrib, nMulAssoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_comm, nMulLeftComm, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.one_mul]; rfl
      | negSucc n =>
        show pp (Int.negOfNat (m * (n + 1))) + (m * (n + 1) + 0 * 0) = nn (Int.negOfNat (m * (n + 1))) + (m * 0 + 0 * (n + 1))
        rw [pN, nN]; simp only [-eq_self, Nat.left_distrib, nRightDistrib, nMulAssoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_comm, nMulLeftComm, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.one_mul]; rfl
    | negSucc m => cases y with
      | ofNat n =>
        show pp (Int.negOfNat ((m + 1) * n)) + (0 * 0 + (m + 1) * n) = nn (Int.negOfNat ((m + 1) * n)) + (0 * n + (m + 1) * 0)
        rw [pN, nN]; simp only [-eq_self, Nat.left_distrib, nRightDistrib, nMulAssoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_comm, nMulLeftComm, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.one_mul]; rfl
      | negSucc n => show (m + 1) * (n + 1) + (0 * (n + 1) + (m + 1) * 0) = 0 + (0 * 0 + (m + 1) * (n + 1)); simp only [-eq_self, Nat.left_distrib, nRightDistrib, nMulAssoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_comm, nMulLeftComm, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.one_mul]; rfl
  apply repMove h0
  apply nCancel (b * pp y + a * nn y)
  calc pp x * pp y + nn x * nn y + (a * d + b * c) + (b * pp y + a * nn y)
        = (pp x + b) * pp y + (nn x + a) * nn y + a * d + b * c := by simp only [-eq_self, Nat.left_distrib, nRightDistrib, nMulAssoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_comm, nMulLeftComm, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.one_mul]; rfl
    _ = (nn x + a) * pp y + (pp x + b) * nn y + a * d + b * c := by rw [hx]
    _ = nn x * pp y + pp x * nn y + a * (pp y + d) + b * (nn y + c) := by simp only [-eq_self, Nat.left_distrib, nRightDistrib, nMulAssoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_comm, nMulLeftComm, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.one_mul]; rfl
    _ = nn x * pp y + pp x * nn y + a * (nn y + c) + b * (pp y + d) := by rw [hy]
    _ = a * c + b * d + (pp x * nn y + nn x * pp y) + (b * pp y + a * nn y) := by simp only [-eq_self, Nat.left_distrib, nRightDistrib, nMulAssoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_comm, nMulLeftComm, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.one_mul]; rfl
theorem repEq {x y : Int} {a b c d : Nat} (hx : Rep x a b) (hy : Rep y c d) (e : a + d = c + b) : x = y := by
  have canon : (x y : Int) → pp x + nn y = pp y + nn x → x = y
    | .ofNat _, .ofNat _, h => congrArg Int.ofNat h
    | .ofNat a, .negSucc b, h => Nat.noConfusion h
    | .negSucc a, .ofNat b, h => Nat.noConfusion h.symm
    | .negSucc a, .negSucc b, h =>
      congrArg Int.negSucc ((Nat.zero_add a).symm.trans ((Nat.succ.inj h).symm.trans (Nat.zero_add b)))
  apply canon x y (nCancel (b + c) _)
  calc pp x + nn y + (b + c) = (pp x + b) + (nn y + c) := by simp only [-eq_self, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]; rfl
    _ = (nn x + a) + (pp y + d) := by rw [hx, hy]
    _ = nn x + pp y + (c + b) := by rw [← e]; simp only [-eq_self, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]; rfl
    _ = pp y + nn x + (b + c) := by simp only [-eq_self, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]; rfl
class CRing (R : Type) extends Add R, Mul R, Neg R, Sub R, Zero R, One R where
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  add_zero : ∀ a : R, a + 0 = a
  add_neg : ∀ a : R, a + -a = 0
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  mul_one : ∀ a : R, a * 1 = a
  mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c
  sub_eq : ∀ a b : R, a - b = a + -b
namespace CRing
variable {R : Type} [CRing R]
theorem zero_add (a : R) : 0 + a = a := by rw [add_comm, add_zero]
theorem add_left_comm (a b c : R) : a + (b + c) = b + (a + c) := by rw [← add_assoc, add_comm a b, add_assoc]
theorem mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by rw [← mul_assoc, mul_comm a b, mul_assoc]
theorem add_mul (a b c : R) : (a + b) * c = a * c + b * c := by rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]
theorem one_mul (a : R) : 1 * a = a := by rw [mul_comm, mul_one]
theorem add_right_cancel {a b c : R} (h : a + c = b + c) : a = b := by
  have e : a + c + -c = b + c + -c := by rw [h]
  rwa [add_assoc, add_assoc, add_neg, add_zero, add_zero] at e
theorem mul_zero (a : R) : a * 0 = 0 := add_right_cancel (c := a * 0) (by rw [← mul_add, add_zero, zero_add])
theorem zero_mul (a : R) : 0 * a = 0 := by rw [mul_comm, mul_zero]
theorem neg_add_self (a : R) : -a + a = 0 := by rw [add_comm, add_neg]
theorem sub_self (a : R) : a - a = 0 := by rw [sub_eq, add_neg]
theorem sub_add_cancel (a b : R) : a - b + b = a := by rw [sub_eq, add_assoc, neg_add_self, add_zero]
theorem eq_of_sub_eq_zero {a b : R} (h : a - b = 0) : a = b := by rw [← sub_add_cancel a b, h, zero_add]
end CRing
instance intCRing : CRing Int where
  add_assoc x y z := repEq (repAdd (repAdd (repSelf x) (repSelf y)) (repSelf z)) (repAdd (repSelf x) (repAdd (repSelf y) (repSelf z))) (by simp only [-eq_self, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]; rfl)
  add_comm x y := repEq (repAdd (repSelf x) (repSelf y)) (repAdd (repSelf y) (repSelf x)) (by simp only [-eq_self, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]; rfl)
  add_zero x := repEq (repAdd (repSelf x) rep0) (repSelf x) (by simp only [-eq_self, Nat.left_distrib, nRightDistrib, nMulAssoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_comm, nMulLeftComm, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.one_mul]; rfl)
  add_neg x := repEq (repAdd (repSelf x) (repNeg (repSelf x))) rep0 (by simp only [-eq_self, Nat.left_distrib, nRightDistrib, nMulAssoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_comm, nMulLeftComm, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.one_mul]; rfl)
  mul_assoc x y z := repEq (repMul (repMul (repSelf x) (repSelf y)) (repSelf z)) (repMul (repSelf x) (repMul (repSelf y) (repSelf z))) (by simp only [-eq_self, Nat.left_distrib, nRightDistrib, nMulAssoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_comm, nMulLeftComm, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.one_mul]; rfl)
  mul_comm x y := repEq (repMul (repSelf x) (repSelf y)) (repMul (repSelf y) (repSelf x)) (by simp only [-eq_self, Nat.left_distrib, nRightDistrib, nMulAssoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_comm, nMulLeftComm, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.one_mul]; rfl)
  mul_one x := repEq (repMul (repSelf x) rep1) (repSelf x) (by simp only [-eq_self, Nat.left_distrib, nRightDistrib, nMulAssoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_comm, nMulLeftComm, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.one_mul]; rfl)
  mul_add x y z := repEq (repMul (repSelf x) (repAdd (repSelf y) (repSelf z))) (repAdd (repMul (repSelf x) (repSelf y)) (repMul (repSelf x) (repSelf z))) (by simp only [-eq_self, Nat.left_distrib, nRightDistrib, nMulAssoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_comm, nMulLeftComm, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.one_mul]; rfl)
  sub_eq _ _ := rfl

open CRing
variable {R : Type} [CRing R]
theorem mul_neg (a b : R) : a * -b = -(a * b) := by
  apply add_right_cancel (c:=a*b)
  rw [← mul_add,neg_add_self,mul_zero,neg_add_self]
theorem neg_mul (a b : R) : -a*b = -(a*b) := by
  rw [mul_comm,mul_neg,mul_comm]
theorem neg_neg (a : R) : - -a = a := by
  apply add_right_cancel (c:= -a)
  rw [neg_add_self,add_neg]
theorem neg_add (a b : R) : -(a+b) = -a + -b := by
  apply add_right_cancel (c:=a+b)
  rw [neg_add_self,add_assoc,add_left_comm (-b) a,neg_add_self,add_zero,neg_add_self]

def Pair (x a b : R) := x = a - b
theorem atom (x : R) : Pair x x 0 := by
  have n : -(0:R) = 0 := by rw [← add_zero (-(0:R)), neg_add_self]
  unfold Pair
  rw [sub_eq,n,add_zero]
theorem plus {x a b y c d : R} (e : Pair x a b) (f : Pair y c d) :
    Pair (x+y) (a+c) (b+d) := by
  unfold Pair at *
  rw [e,f,sub_eq,sub_eq,sub_eq,neg_add,add_assoc,add_left_comm (-b) c,add_assoc a c]
theorem flip {x a b : R} (e : Pair x a b) : Pair (-x) b a := by
  unfold Pair at *
  rw [e,sub_eq,neg_add,neg_neg,sub_eq,add_comm]
theorem minus {x a b y c d : R} (e : Pair x a b) (f : Pair y c d) :
    Pair (x-y) (a+d) (b+c) := by rw [sub_eq]; exact plus e (flip f)
theorem prod {x a b y c d : R} (e : Pair x a b) (f : Pair y c d) :
    Pair (x*y) (a*c+b*d) (a*d+b*c) := by
  unfold Pair at *
  rw [e,f,sub_eq,sub_eq,sub_eq,neg_add,add_mul,mul_add,mul_neg,
    neg_mul,mul_add,mul_neg,neg_add,neg_neg]
  simp only [-eq_self,add_assoc,add_comm,add_left_comm]
  rfl
theorem check {x a b y c d : R} (e : Pair x a b) (f : Pair y c d)
    (balance : a+d=c+b) : x=y := by
  unfold Pair at *
  apply add_right_cancel (c:=b+d)
  rw [e,f,← add_assoc,sub_add_cancel, add_comm b d,← add_assoc,sub_add_cancel,balance]

end Scalar
set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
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

namespace Jacobi
open Scalar Scalar.CRing
variable {R : Type} [CRing R]
abbrev V (R : Type) := R × R × R
structure Body (R : Type) where
  pos : V R
  vel : V R
  left : R
  right : R
  first : R
  second : R
structure Model (R : Type) where
  rate : R
  l : R
  r : R
  m : R
  n : R

def plusV {T : Type} [Add T] (a b : V T) := (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)
def minusV (a b : V R) := (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)
def times (d : R) (a : V R) := (d*a.1,d*a.2.1,d*a.2.2)
def inner (a b : V R) := a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2
def sq (p : V R) := inner p p
def radial (p : V R) := p.1*p.1+p.2.1*p.2.1
def planar (p : V R) := (p.1,p.2.1,(0:R))
def offset (l : R) (p : V R) := (p.1-l,p.2.1,p.2.2)
def pair (l : R) (a b : V R) := plusV (offset l a) (offset l b)
def potential (w : R) (p : Body R) := w*w*radial p.pos+p.first+p.second
def integral (w : R) (p : Body R) := potential w p-sq p.vel
def atPoint (s : Model R) (p : Body R) :=
  sq (offset s.l p.pos)=p.left*p.left ∧ sq (offset s.r p.pos)=p.right*p.right ∧
  p.first*p.left=s.m ∧ p.second*p.right=s.n
def twoEnds (k r t x y : R) := x=k*t*(r+t) ∧ y=k*r*(r+t)
def matchEnds (s : Model R) (p q : Body R) (k l : R) :=
  atPoint s p ∧ atPoint s q ∧ twoEnds k p.left q.left p.first q.first ∧
    twoEnds l p.right q.right p.second q.second

def gradient (s : Model R) (p q : Body R) (k l : R) :=
  minusV (minusV (times (s.rate*s.rate) (planar (plusV p.pos q.pos)))
    (times k (pair s.l p.pos q.pos))) (times l (pair s.r p.pos q.pos))
def coriolis (w : R) (v : V R) :=
  ((w+w)*v.2.1,-((w+w)*v.1),(0:R))
def motion (w d h : R) (p q : Body R) (g : V R) :=
  times d (minusV q.pos p.pos)=times h (plusV p.vel q.vel) ∧
  times d (minusV q.vel p.vel)=times h (plusV g (coriolis w (plusV p.vel q.vel)))
def arc (s : Model R) (d h k l : R) (p q : Body R) :=
  matchEnds s p q k l ∧ motion s.rate d h p q (gradient s p q k l)

theorem bilinear (x y z : V R) :
    inner (minusV x y) z=inner x z-inner y z := by
  obtain ⟨a,b,c⟩ := x
  obtain ⟨d,e,f⟩ := y
  obtain ⟨u,v,w⟩ := z
  exact Scalar.check (plus (plus (prod (minus (atom a) (atom d)) (atom u)) (prod (minus (atom b) (atom e)) (atom v))) (prod (minus (atom c) (atom f)) (atom w))) (minus (plus (plus (prod (atom a) (atom u)) (prod (atom b) (atom v))) (prod (atom c) (atom w))) (plus (plus (prod (atom d) (atom u)) (prod (atom e) (atom v))) (prod (atom f) (atom w)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem factor (d : R) (x y : V R) :
    inner (times d x) y=d*inner x y := by
  obtain ⟨a,b,c⟩ := x
  obtain ⟨u,v,w⟩ := y
  exact Scalar.check (plus (plus (prod (prod (atom d) (atom a)) (atom u)) (prod (prod (atom d) (atom b)) (atom v))) (prod (prod (atom d) (atom c)) (atom w))) (prod (atom d) (plus (plus (prod (atom a) (atom u)) (prod (atom b) (atom v))) (prod (atom c) (atom w)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem symmetric (x y : V R) : inner x y=inner y x := by
  obtain ⟨a,b,c⟩ := x
  obtain ⟨u,v,w⟩ := y
  exact Scalar.check (plus (plus (prod (atom a) (atom u)) (prod (atom b) (atom v))) (prod (atom c) (atom w))) (plus (plus (prod (atom u) (atom a)) (prod (atom v) (atom b))) (prod (atom w) (atom c))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem squareGap (x y : V R) :
    inner (plusV x y) (minusV y x)=sq y-sq x := by
  obtain ⟨a,b,c⟩ := x
  obtain ⟨u,v,w⟩ := y
  exact Scalar.check (plus (plus (prod (plus (atom a) (atom u)) (minus (atom u) (atom a))) (prod (plus (atom b) (atom v)) (minus (atom v) (atom b)))) (prod (plus (atom c) (atom w)) (minus (atom w) (atom c)))) (minus (plus (plus (prod (atom u) (atom u)) (prod (atom v) (atom v))) (prod (atom w) (atom w))) (plus (plus (prod (atom a) (atom a)) (prod (atom b) (atom b))) (prod (atom c) (atom c)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem planarGap (x y : V R) :
    inner (planar (plusV x y)) (minusV y x)=radial y-radial x := by
  obtain ⟨a,b,c⟩ := x
  obtain ⟨u,v,w⟩ := y
  exact Scalar.check (plus (plus (prod (plus (atom a) (atom u)) (minus (atom u) (atom a))) (prod (plus (atom b) (atom v)) (minus (atom v) (atom b)))) (prod (atom (0:R)) (minus (atom w) (atom c)))) (minus (plus (prod (atom u) (atom u)) (prod (atom v) (atom v))) (plus (prod (atom a) (atom a)) (prod (atom b) (atom b)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem sourceGap (a b : V R) (l k r t x y : R)
    (start : sq (offset l a)=r*r) (stop : sq (offset l b)=t*t)
    (relation : twoEnds k r t x y) :
    k*inner (pair l a b) (minusV b a)=x-y := by
  have same : minusV b a=minusV (offset l b) (offset l a) := by
    have e (u v : R) : v-u=(v-l)-(u-l) := Scalar.check (minus (atom v) (atom u)) (minus (minus (atom v) (atom l)) (minus (atom u) (atom l))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
    exact Prod.ext (e _ _) rfl
  rw [same,pair,squareGap,start,stop,relation.left,relation.right]
  exact Scalar.check (prod (atom k) (minus (prod (atom t) (atom t)) (prod (atom r) (atom r)))) (minus (prod (prod (atom k) (atom t)) (plus (atom r) (atom t))) (prod (prod (atom k) (atom r)) (plus (atom r) (atom t)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem secant (s : Model R) (a b : Body R) (k l : R) (e : matchEnds s a b k l) :
    inner (gradient s a b k l) (minusV b.pos a.pos)=potential s.rate b-potential s.rate a := by
  have x := sourceGap a.pos b.pos s.l k _ _ _ _ e.left.left e.right.left.left e.right.right.left
  have y := sourceGap a.pos b.pos s.r l _ _ _ _ e.left.right.left e.right.left.right.left e.right.right.right
  rw [gradient,bilinear,bilinear,factor,factor,factor,planarGap,x,y]
  have z (w r t f g h i : R) :
      w*(t-r)-(f-g)-(h-i)=w*t+g+i-(w*r+f+h) :=
    Scalar.check (minus (minus (prod (atom w) (minus (atom t) (atom r))) (minus (atom f) (atom g))) (minus (atom h) (atom i))) (minus (plus (plus (prod (atom w) (atom t)) (atom g)) (atom i)) (plus (plus (prod (atom w) (atom r)) (atom f)) (atom h))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  exact z _ _ _ _ _ _ _

theorem transverse (w : R) (g v : V R) :
    inner (plusV g (coriolis w v)) v=inner g v := by
  obtain ⟨a,b,c⟩ := g
  obtain ⟨x,y,z⟩ := v
  exact Scalar.check (plus (plus (prod (plus (atom a) (prod (plus (atom w) (atom w)) (atom y))) (atom x)) (prod (plus (atom b) (flip (prod (plus (atom w) (atom w)) (atom x)))) (atom y))) (prod (plus (atom c) (atom (0:R))) (atom z))) (plus (plus (prod (atom a) (atom x)) (prod (atom b) (atom y))) (prod (atom c) (atom z))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem work (w d h : R) (p q : Body R) (g : V R) (e : motion w d h p q g) :
    d*(sq q.vel-sq p.vel)=d*inner g (minusV q.pos p.pos) := by
  rw [← squareGap,symmetric (plusV p.vel q.vel),← factor,e.right,factor,transverse,
    symmetric g,← factor,← e.left,factor,symmetric]

theorem sharp (w d h : R) (p q : Body R) (g : V R)
    (regular : ∀ x y, d*x=d*y → x=y) (e : motion w d h p q g) :
    integral w q=integral w p ↔ inner g (minusV q.pos p.pos)=potential w q-potential w p := by
  have b := regular _ _ (work _ _ _ _ _ _ e)
  rw [← b,integral,integral]
  have swap (a b x y : R) : a-x=b-y → x-y=a-b := by
    intro k
    have l : x-y=a-b+(b-y-(a-x)) := Scalar.check (minus (atom x) (atom y)) (plus (minus (atom a) (atom b)) (minus (minus (atom b) (atom y)) (minus (atom a) (atom x)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
    rw [l,k,sub_self,add_zero]
  have rev (a b x y : R) : x-y=a-b → a-x=b-y := by
    intro k
    have l : a-x-(b-y)=a-b-(x-y) := Scalar.check (minus (minus (atom a) (atom x)) (minus (atom b) (atom y))) (minus (minus (atom a) (atom b)) (minus (atom x) (atom y))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
    apply eq_of_sub_eq_zero
    rw [l,k,sub_self]
  exact ⟨swap _ _ _ _,rev _ _ _ _⟩

theorem conserve (s : Model R) (d h k l : R) (p q : Body R)
    (regular : ∀ x y, d*x=d*y → x=y) (e : arc s d h k l p q) :
    integral s.rate q=integral s.rate p :=
  (sharp _ _ _ _ _ _ regular e.right).mpr (secant _ _ _ _ _ e.left)

def history (s : Model R) (d : R) (h k l : Nat → R) (p : Nat → Body R) :=
  ∀ n, arc s d (h n) (k n) (l n) (p n) (p (n+1))

theorem advance (s : Model R) (d : R) (h k l : Nat → R) (p : Nat → Body R)
    (e : history s d h k l p) (n : Nat) :
    times d (minusV (p (n+1)).pos (p n).pos)=times (h n) (plusV (p n).vel (p (n+1)).vel) :=
  (e n).right.left

theorem jacobiAt (s : Model R) (d : R) (h k l : Nat → R) (p : Nat → Body R)
    (regular : ∀ x y, d*x=d*y → x=y) (e : history s d h k l p) (n : Nat) :
    integral s.rate (p n)=integral s.rate (p 0) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (conserve _ _ _ _ _ _ _ regular (e n)).trans ih

def box (b x : V Nat) := x.1<b.1 ∧ x.2.1<b.2.1 ∧ x.2.2<b.2.2

theorem trap (p : Nat → V Nat) (b margin : V Nat) (v : Nat → Nat) (c : Nat)
    (initial : box b (p 0))
    (near : ∀ i, box b (p i) → box (plusV b margin) (p (i+1)))
    (shell : ∀ i, box (plusV b margin) (p i) → ¬box b (p i) → v i<c)
    (hill : ∀ i, c≤v i) (n : Nat) : box b (p n) := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    unfold box
    exact Decidable.byContradiction (fun h => Nat.not_le_of_gt (shell _ (near n ih) h) (hill _))

end Jacobi

namespace Jacobi
open Scalar Scalar.CRing
structure Frame where
  pos : V UInt8
  vel : V UInt16
  posNeg : V Bool
  velNeg : V Bool
  left : UInt8
  right : UInt8
  k : UInt16
  l : UInt16

def spinWord (w x : UInt8) : UInt32 :=
  w.toUInt32*w.toUInt32*x.toUInt32*x.toUInt32
def speedWord (v : UInt16) : UInt32 := v.toUInt32*v.toUInt32
def sourceWord (k : UInt16) (r s : UInt8) : UInt32 :=
  k.toUInt32*r.toUInt32*s.toUInt32

theorem spinRule (w x : UInt8) :
    spinWord w x=w.toUInt32*w.toUInt32*x.toUInt32*x.toUInt32 := rfl
theorem speedRule (v : UInt16) : speedWord v=v.toUInt32*v.toUInt32 := rfl
theorem sourceRule (k : UInt16) (r s : UInt8) :
    sourceWord k r s=k.toUInt32*r.toUInt32*s.toUInt32 := rfl

theorem half (k : UInt16) : Reading.Fits k.toUInt32 k.toNat 65535 :=
  ⟨rfl,Nat.le_of_lt_succ (UInt16.toNat_lt k)⟩

theorem spinExact (w x : UInt8) :
    (spinWord w x).toNat=w.toNat*w.toNat*(x.toNat*x.toNat) := by
  rw [spinRule,← nMulAssoc (w.toNat*w.toNat)]
  have a := Reading.byte w
  have b := Reading.byte x
  exact (Reading.times (Reading.times (Reading.times a a (by decide)) b (by decide))
    b (by decide)).left

theorem speedExact (v : UInt16) : (speedWord v).toNat=v.toNat*v.toNat := by
  rw [speedRule]
  exact (Reading.times (half v) (half v) (by decide)).left

theorem sourceExact (k : UInt16) (r s : UInt8) :
    (sourceWord k r s).toNat=k.toNat*r.toNat*s.toNat := by
  rw [sourceRule]
  exact (Reading.times (Reading.times (half k) (Reading.byte r) (by decide))
    (Reading.byte s) (by decide)).left

def field (u : UInt8) := Int.ofNat u.toNat
def wide (u : UInt16) := Int.ofNat u.toNat
def sign (x : Int) (b : Bool) := if b then -x else x
def actual (p q : Frame) : Body Int :=
  ⟨(sign (field p.pos.1) p.posNeg.1,sign (field p.pos.2.1) p.posNeg.2.1,
     sign (field p.pos.2.2) p.posNeg.2.2),
   (sign (wide p.vel.1) p.velNeg.1,sign (wide p.vel.2.1) p.velNeg.2.1,
     sign (wide p.vel.2.2) p.velNeg.2.2),
   field p.left,field p.right,
   wide p.k*field q.left*(field p.left+field q.left),
   wide p.l*field q.right*(field p.right+field q.right)⟩
def site (p : Nat → Frame) (n : Nat) := actual (p n) (p (n+1))
def system (w : UInt8) (l r : Int) (m n : Nat) : Model Int :=
  ⟨field w,l,r,Int.ofNat m,Int.ofNat n⟩
def frames (w : UInt8) (l r : Int) (m n : Nat) (d : Int) (h : Nat → Int) (p : Nat → Frame) :=
  history (system w l r m n) d h (fun i => wide (p i).k) (fun i => wide (p i).l) (site p)

def price (k : UInt16) (r t : UInt8) :=
  (sourceWord k t r).toNat+(sourceWord k t t).toNat
def brightness (w : UInt8) (p q : Frame) :=
  (spinWord w p.pos.1).toNat+(spinWord w p.pos.2.1).toNat+
    price p.k p.left q.left+price p.l p.right q.right
def kinetic (p : Frame) :=
  (speedWord p.vel.1).toNat+(speedWord p.vel.2.1).toNat+(speedWord p.vel.2.2).toNat
def reading (w : UInt8) (p q : Frame) :=
  Int.ofNat (brightness w p q)-Int.ofNat (kinetic p)

theorem signs (z : Int) (b : Bool) : sign z b*sign z b=z*z := by
  cases b with
  | false => rfl
  | true =>
    change (-z)*(-z)=z*z
    rw [neg_mul,mul_neg,neg_neg]

theorem priceExact (k : UInt16) (r t : UInt8) :
    price k r t=k.toNat*t.toNat*(r.toNat+t.toNat) := by
  rw [price,sourceExact,sourceExact,Nat.mul_add]

theorem lightExact (w : UInt8) (p q : Frame) :
    Int.ofNat (brightness w p q)=potential (field w) (actual p q) := by
  rw [brightness,spinExact,spinExact,priceExact,priceExact,← Nat.mul_add]
  unfold potential radial actual
  dsimp only
  rw [signs,signs]
  rfl

theorem kineticExact (p q : Frame) :
    Int.ofNat (kinetic p)=sq (actual p q).vel := by
  rw [kinetic,speedExact,speedExact,speedExact]
  unfold sq inner actual
  dsimp only
  rw [signs,signs,signs]
  rfl

theorem exactReading (w : UInt8) (p : Nat → Frame) (i : Nat) :
    reading w (p i) (p (i+1))=integral (field w) (site p i) := by
  rw [reading,lightExact,kineticExact (p i) (p (i+1))]; rfl

theorem readJacobi (w : UInt8) (l r : Int) (m n : Nat) (d : Int) (h : Nat → Int)
    (p : Nat → Frame) (regular : ∀ x y, d*x=d*y → x=y)
    (steps : frames w l r m n d h p) (i : Nat) :
    reading w (p i) (p (i+1))=reading w (p 0) (p 1) := by
  rw [exactReading]
  have e : reading w (p 0) (p 1)=integral (field w) (site p 0) := exactReading w p 0
  rw [e]
  exact jacobiAt _ _ _ _ _ _ regular steps i

theorem reflectMass (a u m s t : Nat) (positive : 0<s) (low : s≤u)
    (mass : a*u=m) (bound : m≤t*s) : a≤t := by
  have e := Nat.le_trans (Nat.mul_le_mul_left a low) (Nat.le_trans (Nat.le_of_eq mass) bound)
  exact Nat.le_of_not_gt (fun h => Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right h positive) e)

def ranges (p : Frame) : V Nat := (p.pos.1.toNat,p.pos.2.1.toNat,p.pos.2.2.toNat)
def wall (w m n c : Nat) (p : Frame) :=
  ∃ x y a b u v : Nat,
    p.pos.1.toNat≤x ∧ p.pos.2.1.toNat≤y ∧
    0<a ∧ a≤p.left.toNat ∧ 0<b ∧ b≤p.right.toNat ∧
    m≤u*a ∧ n≤v*b ∧ w*w*(x*x+y*y)+u+v<c

theorem dark (w : UInt8) (l r : Int) (m n c : Nat) (p q : Frame)
    (e : atPoint (system w l r m n) (actual p q))
    (limit : wall w.toNat m n c p) : brightness w p q<c := by
  obtain ⟨x,y,a,b,u,v,hx,hy,pa,ha,pb,hb,hm,hn,hc⟩ := limit
  have ea : price p.k p.left q.left*p.left.toNat=m := by
    rw [priceExact]; exact Int.ofNat.inj e.right.right.left
  have eb : price p.l p.right q.right*p.right.toNat=n := by
    rw [priceExact]; exact Int.ofNat.inj e.right.right.right
  rw [brightness,spinExact,spinExact,← Nat.mul_add]
  apply Nat.lt_of_le_of_lt _ hc
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul hx hx) (Nat.mul_le_mul hy hy)))
    (reflectMass _ _ _ _ _ pa ha ea hm)) (reflectMass _ _ _ _ _ pb hb eb hn)

theorem readBox (w : UInt8) (l r : Int) (m n c : Nat) (d : Int) (h : Nat → Int)
    (p : Nat → Frame) (b margin : V Nat)
    (regular : ∀ x y, d*x=d*y → x=y)
    (steps : frames w l r m n d h p)
    (level : reading w (p 0) (p 1)=Int.ofNat c)
    (initial : box b (ranges (p 0)))
    (near : ∀ i, box b (ranges (p i)) → box (plusV b margin) (ranges (p (i+1))))
    (shell : ∀ i, box (plusV b margin) (ranges (p i)) → ¬box b (ranges (p i)) →
      wall w.toNat m n c (p i)) (j : Nat) : box b (ranges (p j)) := by
  apply trap (fun i => ranges (p i)) b margin (fun i => brightness w (p i) (p (i+1))) c initial near _ _ j
  · intro i e f
    exact dark _ l r m n _ _ _ (steps i).left.left (shell i e f)
  · intro i
    have val := (readJacobi _ _ _ _ _ _ _ _ regular steps i).trans level
    have add := sub_add_cancel (Int.ofNat (brightness w (p i) (p (i+1)))) (Int.ofNat (kinetic (p i)))
    unfold reading at val
    rw [val] at add
    have e : c+kinetic (p i)=brightness w (p i) (p (i+1)) := Int.ofNat.inj add
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e)
end Jacobi

namespace Jacobi
open Scalar Scalar.CRing
theorem injective (k : Nat) (positive : 0<k) (x y : Int)
    (e : Int.ofNat k*x=Int.ofNat k*y) : x=y := by
  have regular : ∀ z : Int, Int.ofNat k*z=0 → z=0 := by
    intro z h
    cases z with
    | ofNat n =>
      have t : k*n=0 := Int.ofNat.inj h
      have nzero := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt (fun u =>
        Nat.ne_of_gt (Nat.mul_pos positive u) t))
      rw [nzero]; rfl
    | negSucc n =>
      change Int.negOfNat (k*(n+1))=0 at h
      have above := Nat.mul_pos positive (Nat.zero_lt_succ n)
      generalize k*(n+1)=m at h above
      cases m with
      | zero => exact False.elim (Nat.lt_irrefl _ above)
      | succ m => exact Int.noConfusion h
  apply eq_of_sub_eq_zero
  apply regular
  rw [sub_eq,mul_add,mul_neg,e,add_neg]

inductive Quarter where
  | upper | falling | lower | rising

def next : Quarter → Quarter
  | .upper => .falling
  | .falling => .lower
  | .lower => .rising
  | .rising => .upper

def phase : Nat → Quarter
  | 0 => .upper
  | i+1 => next (phase i)

def point (z : UInt8) (v : UInt16) (a b : Bool) (r : UInt8) : Frame :=
  ⟨(0,0,z),(0,0,v),(false,false,a),(false,false,b),r,r,4608,4608⟩

def row : Quarter → Frame
  | .upper => point 7 0 false false 25
  | .falling => point 0 672 false true 24
  | .lower => point 7 0 true false 25
  | .rising => point 0 672 false false 24

def flight (i : Nat) := row (phase i)
def binary := system 35 (-24) 24 135475200 135475200

theorem primaryOrbit :
    (35:Nat)*35*8*24*24*24=135475200 := rfl

theorem piece (t : Quarter) :
    arc binary 96 1 4608 4608
      (actual (row t) (row (next t))) (actual (row (next t)) (row (next (next t)))) := by
  cases t <;> exact ⟨⟨⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,rfl,rfl⟩

theorem coefficient (t : Quarter) : (row t).k=4608 ∧ (row t).l=4608 := by
  cases t <;> exact ⟨rfl,rfl⟩

theorem realized : frames 35 (-24) 24 135475200 135475200 96 (fun _ => 1) flight := by
  intro i
  have e : (flight i).k=4608 ∧ (flight i).l=4608 := coefficient (phase i)
  dsimp only
  rw [e.left,e.right]
  exact piece (phase i)

theorem orbitLevel (i : Nat) :
    reading 35 (flight i) (flight (i+1))=10838016 :=
  (readJacobi 35 (-24) 24 135475200 135475200 96 (fun _ => 1) flight
    (injective 96 (by decide)) realized i).trans rfl

theorem period (i : Nat) : flight (i+4)=flight i := by
  change row (next (next (next (next (phase i)))))=row (phase i)
  cases phase i <;> rfl

theorem travel : (site flight 0).pos.2.2=7 ∧ (site flight 1).vel.2.2= -672 ∧
    (site flight 2).pos.2.2= -7 ∧ (site flight 3).vel.2.2=672 := ⟨rfl,rfl,rfl,rfl⟩
end Jacobi

namespace Jacobi
open Scalar Scalar.CRing

/-- Ordered by distance to the closer and farther primaries, using |x|, |y|, |z|. -/
def geometry (x y z a b : Nat) :=
  ∃ t : Nat, t+y*y+z*z=a*a ∧
    (∀ i, i+24≤x → i*i≤t) ∧ (x+24)*(x+24)+y*y+z*z=b*b

theorem nearSquare (x : Nat) :
    ∃ t : Nat, (Int.ofNat x-24)*(Int.ofNat x-24)=Int.ofNat t ∧
      ∀ i, i+24≤x → i*i≤t := by
  have sqZ (z : Int) : ∃ t, z*z=Int.ofNat t := by
    cases z with
    | ofNat m => exact ⟨m*m,rfl⟩
    | negSucc m => exact ⟨(m+1)*(m+1),rfl⟩
  obtain ⟨t,e⟩ := sqZ (Int.ofNat x-24)
  refine ⟨t,e,?_⟩
  intro i h
  have w : ∃ j, i≤j ∧ x=j+24 := by
    clear e
    induction h with
    | refl => exact ⟨i,Nat.le_refl _,rfl⟩
    | step a ih =>
      obtain ⟨j,hj,hx⟩ := ih
      exact ⟨j+1,Nat.le.step hj,by rw [hx,Nat.succ_add]⟩
  obtain ⟨j,hj,hx⟩ := w
  have key : Int.ofNat x-24=Int.ofNat j := by
    apply add_right_cancel (c:=24)
    rw [sub_add_cancel,hx]
    rfl
  rw [key] at e
  have q : j*j=t := Int.ofNat.inj e
  exact Nat.le_trans (Nat.mul_le_mul hj hj) (Nat.le_of_eq q)

theorem orderDistances (p q : Frame) (e : atPoint binary (actual p q)) :
    let x := p.pos.1.toNat
    let y := p.pos.2.1.toNat
    let z := p.pos.2.2.toNat
    geometry x y z p.left.toNat p.right.toNat ∨ geometry x y z p.right.toNat p.left.toNat := by
  obtain ⟨el,er,_,_⟩ := e
  change sq (offset (-24) (actual p q).pos) = field p.left*field p.left at el
  change sq (offset 24 (actual p q).pos) = field p.right*field p.right at er
  unfold sq inner offset actual at el er
  dsimp only at el er
  rw [signs,signs] at el er
  have n (x c : Int) : (-x)-(-c)= -(x-c) := by
    rw [sub_eq,sub_eq,neg_add]
  have f (x c : Int) : (-x)-c= -(x+c) := by rw [sub_eq,neg_add]
  have m (x c : Int) : x-(-c)=x+c := by rw [sub_eq,neg_neg]
  obtain ⟨t,key,lower⟩ := nearSquare p.pos.1.toNat
  have near : (field p.pos.1-24)*(field p.pos.1-24)=Int.ofNat t := key
  cases h : p.posNeg.1 with
  | false =>
    rw [h] at el er
    rw [show sign (field p.pos.1) false=field p.pos.1 from rfl] at el er
    rw [m] at el
    rw [near] at er
    exact Or.inr ⟨t,Int.ofNat.inj er,lower,Int.ofNat.inj el⟩
  | true =>
    rw [h] at el er
    rw [show sign (field p.pos.1) true= -field p.pos.1 from rfl] at el er
    rw [n,neg_mul,mul_neg,neg_neg,near] at el
    rw [f,neg_mul,mul_neg,neg_neg] at er
    exact Or.inl ⟨t,Int.ofNat.inj el,lower,Int.ofNat.inj er⟩

def certificate (x y a b : Nat) :=
  ∃ X Y r s u v : Nat, x≤X ∧ y≤Y ∧ 0<r ∧ r≤a ∧ 0<s ∧ s≤b ∧
    135475200≤u*r ∧ 135475200≤v*s ∧ 35*35*(X*X+Y*Y)+u+v<10838016

theorem lowerRoot {x y : Nat} (e : x*x≤y*y) : x≤y := by
  apply Nat.le_of_not_gt
  intro h
  have p := Nat.lt_of_le_of_lt (Nat.zero_le y) h
  exact Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left y (Nat.le_of_lt h))
    (Nat.mul_lt_mul_of_pos_right h p)) e

theorem strata (x y z a b : Nat) (e : geometry x y z a b)
    (hx : x≤54) (hy : y≤36) (outside : 54≤x ∨ 36≤y ∨ 36≤z) :
    certificate x y a b := by
  obtain ⟨t,ha,lo,hb⟩ := e
  have near (l s r : Nat) (e : l≤t) (f : s≤y*y+z*z) (g : r*r≤l+s) : r≤a := by
    apply lowerRoot
    rw [← ha,Nat.add_assoc]
    exact Nat.le_trans g (Nat.add_le_add e f)
  have far (l s r : Nat) (e : l≤x) (f : s≤y*y+z*z)
      (g : r*r≤(l+24)*(l+24)+s) : r≤b := by
    apply lowerRoot
    rw [← hb,Nat.add_assoc]
    have w := Nat.add_le_add_right e 24
    exact Nat.le_trans g (Nat.add_le_add (Nat.mul_le_mul w w) f)
  cases outside with
  | inl fac =>
    have l := lo 30 fac
    exact Decidable.byCases (p:=y≤18)
      (fun ys =>
        ⟨54,18,30,78,4515840,1736862,hx,ys,by decide,near 900 0 30 l (Nat.zero_le _) (by decide),
          by decide,far 54 0 78 fac (Nat.zero_le _) (by decide),by decide,by decide,by decide⟩)
      (fun ys => by
        have h : 19≤y := Nat.lt_of_not_ge ys
        have sq : 361≤y*y+z*z := Nat.le_trans (Nat.mul_le_mul h h) (Nat.le_add_right _ _)
        exact ⟨54,36,35,80,3870720,1693440,hx,hy,by decide,near 900 361 35 l sq (by decide),
          by decide,far 54 361 80 fac sq (by decide),by decide,by decide,by decide⟩)
  | inr lat =>
    have sq : 1296≤y*y+z*z := Or.elim lat
      (fun h => Nat.le_trans (Nat.mul_le_mul h h) (Nat.le_add_right _ _))
      (fun h => Nat.le_trans (Nat.mul_le_mul h h) (Nat.le_add_left _ _))
    exact Decidable.byCases (p:=x≤24)
      (fun xs => ⟨24,36,36,43,3763200,3150587,xs,hy,by decide,
        near 0 1296 36 (Nat.zero_le _) sq (by decide),by decide,
        far 0 1296 43 (Nat.zero_le _) sq (by decide),by decide,by decide,by decide⟩)
      (fun xs => Decidable.byCases (p:=x≤42)
        (fun xm => ⟨42,36,36,60,3763200,2257920,xm,hy,by decide,
          near 0 1296 36 (Nat.zero_le _) sq (by decide),by decide,
          far 24 1296 60 (Nat.le_of_lt (Nat.lt_of_not_ge xs)) sq (by decide),by decide,by decide,by decide⟩)
        (fun xm => by
          have h : 43≤x := Nat.lt_of_not_ge xm
          exact ⟨54,36,40,76,3386880,1782569,hx,hy,by decide,near 361 1296 40 (lo 19 h) sq (by decide),
            by decide,far 43 1296 76 h sq (by decide),by decide,by decide,by decide⟩))

def interior : V Nat := (54,36,36)
def buffer : V Nat := (1,1,7)
theorem geometricWall (p q : Frame) (e : atPoint binary (actual p q))
    (near : box (plusV interior buffer) (ranges p)) (outside : ¬box interior (ranges p)) :
    wall 35 135475200 135475200 10838016 p := by
  have hx : p.pos.1.toNat≤54 := Nat.le_of_lt_succ near.left
  have hy : p.pos.2.1.toNat≤36 := Nat.le_of_lt_succ near.right.left
  have neg : 54≤p.pos.1.toNat ∨ 36≤p.pos.2.1.toNat ∨ 36≤p.pos.2.2.toNat :=
    Decidable.byCases (p:=p.pos.1.toNat<54)
      (fun x => Or.inr (Decidable.byCases (p:=p.pos.2.1.toNat<36)
        (fun y => Or.inr (Nat.le_of_not_gt (fun z => outside ⟨x,y,z⟩)))
        (fun y => Or.inl (Nat.le_of_not_gt y))))
      (fun x => Or.inl (Nat.le_of_not_gt x))
  cases orderDistances p q e with
  | inl g => exact strata _ _ _ _ _ g hx hy neg
  | inr g =>
    obtain ⟨x,y,r,s,u,v,a,b,c,d,i,j,k,l,m⟩ := strata _ _ _ _ _ g hx hy neg
    exact ⟨x,y,s,r,v,u,a,b,i,j,c,d,l,k,by rw [Nat.add_assoc,Nat.add_comm v u,← Nat.add_assoc]; exact m⟩

theorem captured (d : Int) (h : Nat → Int) (p : Nat → Frame)
    (regular : ∀ x y, d*x=d*y → x=y)
    (steps : frames 35 (-24) 24 135475200 135475200 d h p)
    (level : reading 35 (p 0) (p 1)=10838016)
    (initial : box interior (ranges (p 0)))
    (near : ∀ i, box interior (ranges (p i)) → box (plusV interior buffer) (ranges (p (i+1))))
    (n : Nat) : box interior (ranges (p n)) :=
  readBox 35 (-24) 24 135475200 135475200 10838016 d h p interior buffer regular steps
    level initial near (fun i => geometricWall _ _ (steps i).left.left) n

theorem confinedFlight (n : Nat) : box interior (ranges (flight n)) := by
  apply captured 96 (fun _ => 1) flight (injective 96 (by decide)) realized rfl _ _ n
  · exact ⟨by decide,by decide,by decide⟩
  · intro j _
    unfold flight
    cases phase (j+1) <;> exact ⟨by decide,by decide,by decide⟩
end Jacobi
