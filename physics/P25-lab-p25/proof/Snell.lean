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

namespace Radix

theorem restore {x y : Nat} (h : y≤x) : (x-y)+y=x := by
  induction y generalizing x with
  | zero => rfl
  | succ y ih =>
    cases x with
    | zero => exact False.elim (Nat.not_lt_zero y h)
    | succ x => rw [Nat.succ_sub_succ, Nat.add_succ, ih (Nat.le_of_succ_le_succ h)]

theorem subTail (c a : Nat) : (c+a)-a=c := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Nat.add_succ,Nat.succ_sub_succ]
    exact ih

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

theorem boundedDiff {a v n : Nat} (h : v≤a) (k : a<n+1) :
    ((n+1)-v+a)%(n+1)=a-v := by
  have q : (n+1)-v+a = n+1+(a-v) := by
    calc
      _ = (n+1)-v+((a-v)+v) := congrArg (fun z => (n+1)-v+z) (Radix.restore h).symm
      _ = _ := by
        rw [Nat.add_comm (a-v),← Nat.add_assoc,Radix.restore (Nat.le_trans h (Nat.le_of_lt k))]
  rw [q,oneLap (Nat.lt_of_le_of_lt (Nat.sub_le _ _) k)]


end Radix

namespace Snell
open Scalar Scalar.CRing
variable {R : Type} [CRing R]
abbrev V (R : Type) := R × R × R
def tangent (u : V R) := u.1*u.1+u.2.1*u.2.1
def norm (u : V R) := tangent u+u.2.2*u.2.2
def capacity (n d : R) := n*n*d
def along (n : R) (u : V R) : V R := (n*u.1,n*u.2.1,n*u.2.2)
def contact (u v : V R) := u.1=v.1 ∧ u.2.1=v.2.1

theorem transverse (n : R) (u : V R) : tangent (along n u)=capacity n (tangent u) := by
  unfold tangent along capacity
  dsimp only
  simp only [-eq_self,mul_add,mul_assoc,mul_comm,mul_left_comm]
  rfl
theorem full (n : R) (u : V R) : norm (along n u)=capacity n (norm u) := by
  unfold norm
  rw [transverse]
  unfold along capacity
  dsimp only
  simp only [-eq_self,mul_add,mul_assoc,mul_comm,mul_left_comm]
  rfl

theorem refracted (n m d : R) (u v : V R) (out : norm v=d)
    (same : contact (along n u) (along m v)) :
    capacity n (tangent u)+(m*v.2.2)*(m*v.2.2)=capacity m d := by
  have e : tangent (along n u)=tangent (along m v) := by
    unfold tangent
    rw [same.1,same.2]
  rw [← transverse,e,← out]
  exact full m v

theorem rootTest (n m d : R) (u : V R) :
    (∃ v : V R, contact (along n u) v ∧ norm v=capacity m d) ↔
    ∃ z : R, z*z=capacity m d-capacity n (tangent u) := by
  constructor
  · rintro ⟨v,h,e⟩
    refine ⟨v.2.2,?_⟩
    have q : tangent (along n u)=tangent v := by
      unfold tangent
      rw [h.1,h.2]
    apply add_right_cancel (c:=capacity n (tangent u))
    rw [sub_add_cancel,add_comm,← transverse,q]
    exact e
  · rintro ⟨z,h⟩
    refine ⟨((along n u).1,(along n u).2.1,z),⟨rfl,rfl⟩,?_⟩
    change tangent (along n u)+z*z=_
    rw [transverse,h,add_comm,sub_add_cancel]

def capN (n d : Nat) := n*n*d

theorem realTest [LE R] (embed : Nat → R)
    (mul : ∀ a b, embed (a*b)=embed a*embed b)
    (order : ∀ a b, (0:R)≤embed b-embed a ↔ a≤b)
    (squares : ∀ z : R, 0≤z*z)
    (roots : ∀ w : R, 0≤w → ∃ z : R, z*z=w)
    (n p m d : Nat) (u : V R) (num : tangent u=embed p) :
    (∃ v : V R, contact (along (embed n) u) v ∧ norm v=capacity (embed m) (embed d)) ↔
    capN n p ≤ capN m d := by
  have q (a b : Nat) : capacity (embed a) (embed b)=embed (capN a b) := by
    unfold capacity capN
    rw [mul,mul]
  apply (rootTest _ _ _ _).trans
  rw [num,q,q]
  constructor
  · rintro ⟨z,h⟩
    apply (order _ _).mp
    rw [← h]
    exact squares _
  · intro h
    exact roots _ ((order _ _).mpr h)

def available (n p m d : Nat) := ∃ k : Nat, capN n p+k=capN m d
theorem existsIff (n p m d : Nat) : available n p m d ↔ capN n p ≤ capN m d := by
  constructor
  · rintro ⟨k,h⟩
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h)
  · intro h
    have gap {a b : Nat} (e : a≤b) : ∃ k, a+k=b := by
      induction e with
      | refl => exact ⟨0,rfl⟩
      | step _ ih =>
        obtain ⟨k,e⟩ := ih
        exact ⟨k+1,congrArg Nat.succ e⟩
    exact gap h

theorem impossible (n p m d : Nat) :
    ¬available n p m d ↔ capN m d < capN n p :=
  ⟨fun h => Nat.lt_of_not_ge (fun e => h ((existsIff _ _ _ _).mpr e)),
   fun h e => Nat.not_le_of_gt h ((existsIff _ _ _ _).mp e)⟩
end Snell


namespace Snell
open Scalar Scalar.CRing
variable {R : Type} [CRing R]
inductive Mode where
  | transmit
  | grazing
  | reflect

abbrev State (R : Type) := R × R × Bool
def start (n p d : R) (side : Bool) : State R :=
  (n,capacity n d-capacity n p,side)
def ticket (d : R) (s : State R) := capacity s.1 d-s.2.1
def proposal (d m : R) (s : State R) := s.2.1+(capacity m d-capacity s.1 d)
def encounter (g : R → Mode) (d m : R) (s : State R) :=
  match g s.2.1 with
  | .transmit =>
    match g (proposal d m s) with
    | .reflect => (s.1,s.2.1,!s.2.2)
    | .grazing => (m,proposal d m s,s.2.2)
    | .transmit => (m,proposal d m s,s.2.2)
  | .reflect => s
  | .grazing => s

def path (g : R → Mode) (d : R) (f : Nat → R) (s : State R) : Nat → State R
  | 0 => s
  | t+1 => encounter g d (f t) (path g d f s t)
theorem advance (g : R → Mode) (d : R) (f : Nat → R) (s : State R) (t : Nat) :
    path g d f s (t+1) = encounter g d (f t) (path g d f s t) := rfl
theorem reset (a b : R) : a-(a-b)=b := Scalar.check (minus (atom a) (minus (atom a) (atom b))) (atom b) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
theorem shift (d m : R) (s : State R) :
    proposal d m s=capacity m d-ticket d s := by
  have e (x a b : R) : x+(a-b)=a-(b-x) := Scalar.check (plus (atom x) (minus (atom a) (atom b))) (minus (atom a) (minus (atom b) (atom x))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  exact e _ _ _
theorem sameTicket (g : R → Mode) (d m : R) (s : State R) :
    ticket d (encounter g d m s)=ticket d s := by
  have h : ticket d (m,proposal d m s,s.2.2)=ticket d s := by
    change capacity m d-proposal d m s=ticket d s
    rw [shift,reset]
  unfold encounter
  cases g s.2.1 with
  | reflect => rfl
  | grazing => rfl
  | transmit =>
    dsimp only
    cases g (proposal d m s) with
    | reflect => rfl
    | grazing => exact h
    | transmit => exact h
theorem conserve (g : R → Mode) (d : R) (f : Nat → R) (s : State R) (t : Nat) :
    ticket d (path g d f s t)=ticket d s := by
  induction t with
  | zero => rfl
  | succ t ih => rw [advance,sameTicket,ih]
theorem candidate (g : R → Mode) (n p d m : R) (side : Bool) (f : Nat → R) (t : Nat) :
    proposal d m (path g d f (start n p d side) t)=capacity m d-capacity n p := by
  rw [shift,conserve]
  have e : ticket d (start n p d side)=capacity n p := reset _ _
  rw [e]
theorem marginAt (g : R → Mode) (n p d : R) (side : Bool) (f : Nat → R) (t : Nat) :
    let s := path g d f (start n p d side) t
    s.2.1=capacity s.1 d-capacity n p := by
  let s := path g d f (start n p d side) t
  have e : ticket d s=capacity n p := (conserve _ _ _ _ _).trans (reset _ _)
  have r : capacity s.1 d-ticket d s=s.2.1 := reset _ _
  rw [e] at r
  exact r.symm

def flipAt (g : R → Mode) (d m : R) (s : State R) :=
  match g s.2.1 with
  | .transmit =>
    match g (proposal d m s) with
    | .reflect => true
    | .grazing => false
    | .transmit => false
  | .reflect => false
  | .grazing => false
def count (g : R → Mode) (d : R) (f : Nat → R) (s : State R) : Nat → Nat
  | 0 => 0
  | t+1 => if flipAt g d (f t) (path g d f s t)
      then count g d f s t+1 else count g d f s t
def switches (b : Bool) : Nat → Bool
  | 0 => b
  | n+1 => !(switches b n)
theorem flipLaw (g : R → Mode) (d m : R) (s : State R) :
    (encounter g d m s).2.2=(if flipAt g d m s then !s.2.2 else s.2.2) := by
  unfold encounter flipAt
  cases g s.2.1 with
  | grazing => rfl
  | reflect => rfl
  | transmit =>
    dsimp only
    cases g (proposal d m s) <;> rfl
theorem direction (g : R → Mode) (d : R) (f : Nat → R) (s : State R) (t : Nat) :
    (path g d f s t).2.2=switches s.2.2 (count g d f s t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [advance,flipLaw,count,ih]
    cases flipAt g d (f t) (path g d f s t) <;> rfl

theorem halted (g : R → Mode) (d m : R) (s : State R) (h : g s.2.1=Mode.grazing) :
    encounter g d m s=s := by unfold encounter; rw [h]
theorem trapped (g : R → Mode) (d : R) (f : Nat → R) (s : State R) (t : Nat)
    (h : g (path g d f s t).2.1=Mode.grazing) (k : Nat) :
    path g d f s (t+k)=path g d f s t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ,advance,ih,halted _ _ _ _ h]

end Snell


namespace Snell
open Scalar Scalar.CRing
def sense : Int → Mode
  | .ofNat n =>
    match n with
    | 0 => .grazing
    | _+1 => .transmit
  | .negSucc _ => .reflect
def signNat (a b : Nat) : Mode :=
  if a<b then .transmit else if b<a then .reflect else .grazing

theorem positiveDiff {a b : Nat} (h : a<b) :
    ∃ k, Int.ofNat b-Int.ofNat a=Int.ofNat (k+1) := by
  have gap {u v : Nat} (e : u≤v) : ∃ k, k+u=v := by
    induction e with
    | refl => exact ⟨0,Nat.zero_add _⟩
    | step _ ih =>
      obtain ⟨k,t⟩ := ih
      exact ⟨k+1,by rw [Nat.succ_add,t]⟩
  obtain ⟨k,t⟩ := gap (show a+1≤b from h)
  refine ⟨k,add_right_cancel (c:=Int.ofNat a) ?_⟩
  rw [sub_add_cancel]
  exact congrArg Int.ofNat (show b=k+1+a by rw [← t,Nat.add_succ,Nat.succ_add])
theorem signExact (a b : Nat) :
    sense (Int.ofNat b-Int.ofNat a)=signNat a b := by
  unfold signNat
  exact Decidable.byCases (p:=a<b)
    (fun h => by
      obtain ⟨k,e⟩ := positiveDiff h
      rw [ite_eq_left h,e]
      rfl)
    (fun h => by
      rw [ite_eq_right h]
      exact Decidable.byCases (p:=b<a)
        (fun v => by
          obtain ⟨k,e⟩ := positiveDiff v
          have flip (x y : Int) : x-y= -(y-x) := Scalar.check (minus (atom x) (atom y)) (flip (minus (atom y) (atom x))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
          rw [ite_eq_left v,flip,e]
          rfl)
        (fun v => by
          rw [ite_eq_right v,Nat.le_antisymm (Nat.le_of_not_gt h) (Nat.le_of_not_gt v),sub_self]
          rfl))
theorem reflecting (a b : Nat) : signNat a b=Mode.reflect ↔ b<a := by
  unfold signNat
  constructor
  · intro h
    exact Decidable.byContradiction (fun v => by
      rw [ite_eq_right v] at h
      exact Decidable.byCases (p:=a<b)
        (fun e => by rw [ite_eq_left e] at h; exact Mode.noConfusion h)
        (fun e => by rw [ite_eq_right e] at h; exact Mode.noConfusion h))
  · intro v
    rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt v)),ite_eq_left v]
theorem critical (a b : Nat) : signNat a b=Mode.grazing ↔ a=b := by
  unfold signNat
  constructor
  · intro h
    have e : ¬ a<b := fun v => by rw [ite_eq_left v] at h; exact Mode.noConfusion h
    rw [ite_eq_right e] at h
    have f : ¬ b<a := fun v => by rw [ite_eq_left v] at h; exact Mode.noConfusion h
    exact Nat.le_antisymm (Nat.le_of_not_gt f) (Nat.le_of_not_gt e)
  · intro h
    rw [h,ite_eq_right (Nat.lt_irrefl _),ite_eq_right (Nat.lt_irrefl _)]
theorem transmitting (a b : Nat) : signNat a b=Mode.transmit ↔ a<b := by
  unfold signNat
  constructor
  · intro h
    exact Decidable.byContradiction (fun e => by
      rw [ite_eq_right e] at h
      exact Decidable.byCases (p:=b<a)
        (fun v => by rw [ite_eq_left v] at h; exact Mode.noConfusion h)
        (fun v => by rw [ite_eq_right v] at h; exact Mode.noConfusion h))
  · intro h
    rw [ite_eq_left h]

theorem allowedStep {R : Type} [CRing R] (g : R → Mode) (d m : R) (s : State R)
    (h : g s.2.1≠Mode.reflect) : g (encounter g d m s).2.1≠Mode.reflect := by
  unfold encounter
  cases e : g s.2.1 with
  | reflect => exact h
  | grazing => exact h
  | transmit =>
    dsimp only
    cases t : g (proposal d m s) with
    | transmit =>
      dsimp only
      rw [t]
      intro z
      exact Mode.noConfusion z
    | grazing =>
      dsimp only
      rw [t]
      intro z
      exact Mode.noConfusion z
    | reflect => exact h

theorem allowedAt {R : Type} [CRing R] (g : R → Mode) (d : R)
    (f : Nat → R) (s : State R) (h : g s.2.1≠Mode.reflect) (t : Nat) :
    g (path g d f s t).2.1≠Mode.reflect := by
  induction t with
  | zero => exact h
  | succ t ih => exact allowedStep g d _ _ ih
end Snell


namespace Snell
open Scalar Scalar.CRing

def capacityWord (n p : UInt8) : UInt32 := n.toUInt32*n.toUInt32*p.toUInt32
def modeWord (n p m d : UInt8) : UInt8 :=
  if capacityWord n p < capacityWord m d then 0
  else if capacityWord m d < capacityWord n p then 2 else 1
def marginWord (n p m d : UInt8) : UInt32 :=
  if capacityWord n p<capacityWord m d then capacityWord m d-capacityWord n p
  else capacityWord n p-capacityWord m d
def domainWord (n p m d : UInt8) : UInt8 :=
  if 0<n then if 0<m then if 0<d then if p≤d then 1 else 0 else 0 else 0 else 0

theorem capacityRule (n p : UInt8) :
    capacityWord n p=n.toUInt32*n.toUInt32*p.toUInt32 := rfl
theorem modeRule (n p m d : UInt8) :
    modeWord n p m d=(if capacityWord n p < capacityWord m d then 0
      else if capacityWord m d < capacityWord n p then 2 else 1) := rfl
theorem marginRule (n p m d : UInt8) :
    marginWord n p m d=(if capacityWord n p<capacityWord m d then capacityWord m d-capacityWord n p
      else capacityWord n p-capacityWord m d) := rfl
theorem domainRule (n p m d : UInt8) :
    domainWord n p m d=(if 0<n then if 0<m then if 0<d then if p≤d then 1 else 0 else 0 else 0 else 0) := rfl

theorem capacityBound (n p : UInt8) :
    Reading.Fits (capacityWord n p) (capN n.toNat p.toNat) 16581375 := by
  rw [capacityRule]
  exact Reading.times (Reading.times (Reading.byte n) (Reading.byte n) (by decide)) (Reading.byte p) (by decide)

theorem capacityExact (n p : UInt8) :
    (capacityWord n p).toNat=capN n.toNat p.toNat := (capacityBound n p).left

theorem modeExact (n p m d : UInt8) :
    modeWord n p m d =
      (if capN n.toNat p.toNat < capN m.toNat d.toNat then 0
       else if capN m.toNat d.toNat < capN n.toNat p.toNat then 2 else 1) := by
  rw [modeRule,← capacityExact,← capacityExact]
  rfl
theorem gate (p : Prop) [Decidable p] (x : UInt8) :
    (if p then x else 0)=1 ↔ p ∧ x=1 := by
  constructor
  · intro h
    have e : p := Decidable.byContradiction (fun n => by
      rw [ite_eq_right n] at h
      exact (by decide : (0:UInt8)≠1) h)
    exact ⟨e,by rwa [ite_eq_left e] at h⟩
  · intro h
    rw [ite_eq_left h.1,h.2]
theorem domainExact (n p m d : UInt8) :
    domainWord n p m d=1 ↔ 0<n.toNat ∧ 0<m.toNat ∧ 0<d.toNat ∧ p.toNat≤d.toNat := by
  rw [domainRule]
  constructor
  · intro h
    obtain ⟨a,h⟩ := (gate _ _).mp h
    obtain ⟨b,h⟩ := (gate _ _).mp h
    obtain ⟨c,h⟩ := (gate _ _).mp h
    exact ⟨a,b,c,((gate _ _).mp h).1⟩
  · intro h
    apply (gate _ _).mpr
    refine ⟨h.1,(gate _ _).mpr ?_⟩
    refine ⟨h.2.1,(gate _ _).mpr ?_⟩
    exact ⟨h.2.2.1,(gate _ _).mpr ⟨h.2.2.2,rfl⟩⟩

def val (x : UInt8) := Int.ofNat x.toNat
def decode (w : UInt8) : Mode :=
  if w=0 then .transmit else if w=1 then .grazing else .reflect

theorem decodeExact (n p m d : UInt8) :
    decode (modeWord n p m d)=signNat (capN n.toNat p.toNat) (capN m.toNat d.toNat) := by
  rw [modeExact]
  unfold signNat
  exact Decidable.byCases (p:=capN n.toNat p.toNat<capN m.toNat d.toNat)
    (fun h => by rw [ite_eq_left h,ite_eq_left h];rfl)
    (fun h => by
      rw [ite_eq_right h,ite_eq_right h]
      exact Decidable.byCases (p:=capN m.toNat d.toNat<capN n.toNat p.toNat)
        (fun e => by rw [ite_eq_left e,ite_eq_left e];rfl)
        (fun e => by rw [ite_eq_right e,ite_eq_right e];rfl))
theorem branch (n p m d : UInt8) :
    decode (modeWord n p m d)=sense (capacity (val m) (val d)-capacity (val n) (val p)) :=
  (decodeExact _ _ _ _).trans (signExact _ _).symm
end Snell


namespace Snell
open Scalar Scalar.CRing
theorem sub32 (a b : UInt32) (h : b.toNat≤a.toNat) :
    (a-b).toNat=a.toNat-b.toNat :=
  Radix.boundedDiff (a:=a.toNat) (v:=b.toNat) (n:=4294967295) h (UInt32.toNat_lt a)
theorem distance (a b : UInt32) :
    (if a<b then b-a else a-b).toNat =
    (if a.toNat<b.toNat then b.toNat-a.toNat else a.toNat-b.toNat) :=
  Decidable.byCases (p:=a<b)
    (fun h => by
      have q : a.toNat<b.toNat := h
      rw [ite_eq_left h,ite_eq_left q,sub32 b a (Nat.le_of_lt q)])
    (fun h => by
      have q : ¬ a.toNat<b.toNat := h
      rw [ite_eq_right h,ite_eq_right q,sub32 a b (Nat.le_of_not_gt q)])

theorem marginExact (n p m d : UInt8) :
    let a := capN n.toNat p.toNat
    let b := capN m.toNat d.toNat
    (marginWord n p m d).toNat=(if a<b then b-a else a-b) := by
  dsimp only
  rw [marginRule,distance,capacityExact,capacityExact]

def margin (n p m d : UInt8) :=
  let v := Int.ofNat (marginWord n p m d).toNat
  if modeWord n p m d=0 then v else -v
theorem delta (a b : Nat) (h : b≤a) : Int.ofNat (a-b)=Int.ofNat a-Int.ofNat b :=
  add_right_cancel (c:=Int.ofNat b) (by
    rw [sub_add_cancel]; exact congrArg Int.ofNat (Radix.restore h))

theorem signedDistance (a b : Nat) :
    let q : UInt8 := if a<b then 0 else if b<a then 2 else 1
    let v := Int.ofNat (if a<b then b-a else a-b)
    (if q=0 then v else -v)=Int.ofNat b-Int.ofNat a := by
  dsimp only
  exact Decidable.byCases (p:=a<b)
    (fun h => by rw [ite_eq_left h,ite_eq_left h,ite_eq_left (Eq.refl (0:UInt8)),delta _ _ (Nat.le_of_lt h)])
    (fun h => by
      have off : (if b<a then (2:UInt8) else 1)≠0 :=
        Decidable.byCases (p:=b<a)
          (fun e => by rw [ite_eq_left e]; decide)
          (fun e => by rw [ite_eq_right e]; decide)
      have neg (x y : Int) : -(x-y)=y-x := Scalar.check (flip (minus (atom x) (atom y))) (minus (atom y) (atom x)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
      rw [ite_eq_right h,ite_eq_right h,ite_eq_right off,delta _ _ (Nat.le_of_not_gt h),neg])
theorem marginInt (n p m d : UInt8) : margin n p m d =
    capacity (val m) (val d)-capacity (val n) (val p) := by
  unfold margin
  rw [modeExact,marginExact]
  exact signedDistance _ _
end Snell


namespace Snell
open Scalar Scalar.CRing
abbrev Packet := UInt8 × Bool
def machine (n p m d : UInt8) (s : Packet) : Packet :=
  match decode (modeWord n p s.1 d) with
  | .transmit =>
    match decode (modeWord n p m d) with
    | .reflect => (s.1,!s.2)
    | .grazing => (m,s.2)
    | .transmit => (m,s.2)
  | .grazing => s
  | .reflect => s
def words (n p d : UInt8) (side : Bool) (f : Nat → UInt8) : Nat → Packet
  | 0 => (n,side)
  | t+1 => machine n p (f t) d (words n p d side f t)
def observe (n p d : UInt8) (s : Packet) : State Int :=
  (val s.1,margin n p s.1 d,s.2)
def reading (n p d : UInt8) (side : Bool) (f : Nat → UInt8) (t : Nat) :=
  observe n p d (words n p d side f t)

theorem exactReading (n p d : UInt8) (s : Packet) :
    observe n p d s=(val s.1,capacity (val s.1) (val d)-capacity (val n) (val p),s.2) := by
  unfold observe
  rw [marginInt]
theorem machineExact (n p m d : UInt8) (s : Packet) :
    observe n p d (machine n p m d s) =
      encounter sense (val d) (val m) (observe n p d s) := by
  rw [exactReading,exactReading]
  have first : proposal (val d) (val m)
      (val s.1,capacity (val s.1) (val d)-capacity (val n) (val p),s.2) =
      capacity (val m) (val d)-capacity (val n) (val p) := by
    rw [shift]
    unfold ticket
    dsimp only
    rw [reset]
  unfold machine encounter
  dsimp only
  rw [first,branch,branch]
  cases sense (capacity (val s.1) (val d)-capacity (val n) (val p)) with
  | grazing => rfl
  | reflect => rfl
  | transmit =>
    dsimp only
    cases sense (capacity (val m) (val d)-capacity (val n) (val p)) <;> rfl

theorem wordsExact (n p d : UInt8) (side : Bool) (f : Nat → UInt8) (t : Nat) :
    reading n p d side f t =
      path sense (val d) (fun k => val (f k)) (start (val n) (val p) (val d) side) t := by
  unfold reading
  induction t with
  | zero => rw [words,exactReading];rfl
  | succ t ih => rw [words,machineExact,ih,advance]

theorem readInvariant (n p d : UInt8) (side : Bool) (f : Nat → UInt8) (t : Nat) :
    let s := reading n p d side f t
    s.2.1=capacity s.1 (val d)-capacity (val n) (val p) := by
  dsimp only
  rw [wordsExact]
  exact marginAt _ _ _ _ _ _ _

theorem readProposal (n p d : UInt8) (side : Bool) (f : Nat → UInt8) (t : Nat) :
    sense (proposal (val d) (val (f t)) (reading n p d side f t)) =
      decode (modeWord n p (f t) d) := by
  rw [wordsExact,candidate,branch]

theorem readReflect (n p d : UInt8) (side : Bool) (f : Nat → UInt8) (t : Nat) :
    sense (proposal (val d) (val (f t)) (reading n p d side f t))=Mode.reflect ↔
      ¬ available n.toNat p.toNat (f t).toNat d.toNat := by
  rw [readProposal,decodeExact]
  exact (reflecting _ _).trans (impossible _ _ _ _).symm

theorem readDirection (n p d : UInt8) (side : Bool) (f : Nat → UInt8) (t : Nat) :
    (reading n p d side f t).2.2=switches side
      (count sense (val d) (fun k => val (f k)) (start (val n) (val p) (val d) side) t) := by
  rw [wordsExact]
  exact direction _ _ _ _ _

theorem readStopped (n p d : UInt8) (side : Bool) (f : Nat → UInt8) (t : Nat)
    (graze : decode (modeWord n p (words n p d side f t).1 d)=Mode.grazing) (k : Nat) :
    reading n p d side f (t+k)=reading n p d side f t := by
  have e : sense (reading n p d side f t).2.1=Mode.grazing := by
    unfold reading
    rw [exactReading]
    exact (branch _ _ _ _).symm.trans graze
  rw [wordsExact] at e
  rw [wordsExact,wordsExact]
  exact trapped _ _ _ _ _ e k

theorem readAllowed (n p d : UInt8) (side : Bool) (f : Nat → UInt8)
    (ok : domainWord n p n d=1) (t : Nat) :
    sense (reading n p d side f t).2.1 ≠ Mode.reflect := by
  have e := (domainExact _ _ _ _).mp ok
  have z : capN n.toNat p.toNat≤capN n.toNat d.toNat :=
    Nat.mul_le_mul_left _ e.2.2.2
  rw [wordsExact]
  apply allowedAt
  change sense (capacity (val n) (val d)-capacity (val n) (val p))≠_
  rw [← branch,decodeExact]
  exact fun h => Nat.not_lt_of_ge z ((reflecting _ _).mp h)

theorem readPhysical {R : Type} [CRing R] [LE R] (embed : Nat → R)
    (mul : ∀ a b, embed (a*b)=embed a*embed b)
    (order : ∀ a b, (0:R)≤embed b-embed a ↔ a≤b)
    (squares : ∀ z : R, 0≤z*z)
    (roots : ∀ w : R, 0≤w → ∃ z : R, z*z=w)
    (n p d : UInt8) (side : Bool) (f : Nat → UInt8) (t : Nat)
    (u : V R) (num : tangent u=embed p.toNat) (len : norm u=embed d.toNat) :
    sense (proposal (val d) (val (f t)) (reading n p d side f t))≠Mode.reflect ↔
      ∃ v : V R, contact (along (embed n.toNat) u) v ∧
        norm v=capacity (embed (f t).toNat) (norm u) := by
  rw [len,readProposal,decodeExact]
  apply Iff.trans _ (realTest embed mul order squares roots _ _ _ _ u num).symm
  exact ⟨fun h => Nat.le_of_not_gt (fun z => h ((reflecting _ _).mpr z)),
    fun h z => Nat.not_lt_of_ge h ((reflecting _ _).mp z)⟩

theorem boundary :
    modeWord 3 1 1 8=2 ∧ modeWord 3 1 1 9=1 ∧ modeWord 3 1 1 10=0 ∧
    words 3 1 8 true (fun _ => 1) 1=(3,false) ∧
    words 3 1 9 true (fun k => if k=0 then 1 else 2) 2=(1,true) ∧
    words 3 1 10 true (fun _ => 1) 1=(1,true) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
end Snell

