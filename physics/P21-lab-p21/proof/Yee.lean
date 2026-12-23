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

namespace Digits
open Scalar Scalar.CRing

theorem halves (z : Int) : Int.ofNat (pp z) - Int.ofNat (nn z) = z := by
  cases z with
  | ofNat x => rfl
  | negSucc x => rfl
end Digits

namespace Digits
open Scalar Scalar.CRing
def twin (f : UInt8 → UInt8 → UInt32) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, x, y => if x+y=0 then 0 else
      (f (UInt8.ofNat x) (UInt8.ofNat y)).toNat + 256*twin f n (x/256) (y/256)

theorem splitLinear {f : UInt8 → UInt8 → UInt32} {k l : Nat}
    (law : ∀ a b : UInt8, (f a b).toNat = k*a.toNat+l*b.toNat)
    (n x y : Nat) (hx : x≤n) (hy : y≤n) : twin f n x y=k*x+l*y := by
  induction n generalizing x y with
  | zero => rw [Nat.eq_zero_of_le_zero hx,Nat.eq_zero_of_le_zero hy]; rfl
  | succ n ih =>
    rw [twin]
    exact Decidable.byCases (p:=x+y=0)
      (fun e => by
        have u := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right x y) (Nat.le_of_eq e))
        have v := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left y x) (Nat.le_of_eq e))
        rw [ite_eq_left e,u,v]; rfl)
      (fun e => by
        rw [ite_eq_right e,law,ih _ _ (Radix.lower hx) (Radix.lower hy),
          Nat.mul_add,nMulLeftComm 256 k,nMulLeftComm 256 l,Nat.add_assoc,
          Nat.add_left_comm (l*_),← Nat.add_assoc,← Nat.mul_add,← Nat.mul_add,Radix.low,Radix.low])

def packed (f : UInt8 → UInt8 → UInt32) (x y : Int) :=
  Int.ofNat (twin f (pp x+pp y) (pp x) (pp y)) -
  Int.ofNat (twin f (nn x+nn y) (nn x) (nn y))

theorem pairLinear {f : UInt8 → UInt8 → UInt32} {k l : Nat}
    (law : ∀ a b : UInt8, (f a b).toNat = k*a.toNat+l*b.toNat)
    (x y : Int) : packed f x y = Int.ofNat k*x + Int.ofNat l*y := by
  unfold packed
  rw [splitLinear law _ _ _ (Nat.le_add_right _ _) (Nat.le_add_left _ _),
      splitLinear law _ _ _ (Nat.le_add_right _ _) (Nat.le_add_left _ _)]
  have scale (a b : Nat) : Int.ofNat (a*b) = Int.ofNat a * Int.ofNat b := rfl
  have add (a b : Nat) : Int.ofNat (a+b) = Int.ofNat a + Int.ofNat b := rfl
  rw [add,add,scale,scale,scale,scale,sub_eq,neg_add,add_assoc,
      add_left_comm (Int.ofNat l*_),← add_assoc,← mul_neg,← mul_neg,← mul_add,← mul_add,
      ← sub_eq,← sub_eq,halves,halves]
end Digits


namespace Field
open Scalar Scalar.CRing
abbrev V (R : Type) := R × R × R
variable {R : Type} [CRing R]
def lift₂ (f : R → R → R) (u v : V R) : V R :=
  (f u.1 v.1, f u.2.1 v.2.1, f u.2.2 v.2.2)
def inc (u v : V R) := lift₂ (fun a b => a+b) u v
def dec (u v : V R) := lift₂ (fun a b => a-b) u v
def scale (a : R) (u : V R) : V R := (a*u.1,a*u.2.1,a*u.2.2)
def dot (u v : V R) := u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
omit [CRing R] in
theorem triple {a b c d e f : R} (x : a=d) (y : b=e) (z : c=f) :
    (a,b,c)=(d,e,f) := by rw [x,y,z]
end Field

namespace Ledger
open Scalar Scalar.CRing
variable {R X : Type} [CRing R]
def total (f : X → R) : List X → R
  | [] => 0
  | p :: ps => f p + total f ps

theorem equal {f g : X → R} (e : ∀ p, f p=g p) (ps : List X) :
    total f ps=total g ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [total,total,e,ih]
theorem join (f g : X → R) (ps : List X) :
    total (fun p => f p+g p) ps=total f ps+total g ps := by
  induction ps with
  | nil => exact (add_zero _).symm
  | cons p ps ih =>
    rw [total,total,total,ih,add_assoc,add_left_comm (g p) (total f ps),← add_assoc]
theorem deduct (f g : X → R) (ps : List X) :
    total (fun p => f p-g p) ps=total f ps-total g ps := by
  induction ps with
  | nil => exact (sub_self _).symm
  | cons p ps ih =>
    have e (a b c d : R) : a-b+(c-d)=a+c-(b+d) :=
      Scalar.check (plus (minus (atom a) (atom b)) (minus (atom c) (atom d))) (minus (plus (atom a) (atom c)) (plus (atom b) (atom d))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
    rw [total,total,total,ih,e]
theorem stretch (a : R) (f : X → R) (ps : List X) :
    total (fun p => a*f p) ps=a*total f ps := by
  induction ps with
  | nil => exact (mul_zero _).symm
  | cons p ps ih => rw [total,total,ih,mul_add]
end Ledger


namespace Yee
open Scalar Scalar.CRing Field
variable {R X : Type} [CRing R]
structure Axis (X : Type) where
  up : X → X
  dn : X → X
  cancel : ∀ p, up (dn p) = p
structure Mesh (X : Type) where
  x : Axis X
  y : Axis X
  z : Axis X
def Regular (m : Mesh X) := ∀ p,
    m.y.up (m.x.up p)=m.x.up (m.y.up p) ∧
    m.z.up (m.y.up p)=m.y.up (m.z.up p) ∧
    m.x.up (m.z.up p)=m.z.up (m.x.up p)
abbrev F (X R : Type) := X → V R
abbrev State (X R : Type) := F X R × F X R
def div (m : Mesh X) (v : F X R) (p : X) :=
  ((v (m.x.up p)).1-(v p).1) +
  ((v (m.y.up p)).2.1-(v p).2.1) +
  ((v (m.z.up p)).2.2-(v p).2.2)
def turn (a b c : V R) : V R :=
  (b.2.2-c.2.1, c.1-a.2.2, a.2.1-b.1)
def front (m : Mesh X) (u : F X R) (p : X) : V R :=
  turn (dec (u (m.x.up p)) (u p))
       (dec (u (m.y.up p)) (u p))
       (dec (u (m.z.up p)) (u p))
def back (m : Mesh X) (v : F X R) (p : X) : V R :=
  turn (dec (v p) (v (m.x.dn p)))
       (dec (v p) (v (m.y.dn p)))
       (dec (v p) (v (m.z.dn p)))

theorem divForm (m : Mesh X) (u : F X R) (p : X) :
    div m (front m u) p =
    ((u (m.y.up (m.x.up p))).2.2-(u (m.x.up (m.y.up p))).2.2) +
    ((u (m.z.up (m.y.up p))).1-(u (m.y.up (m.z.up p))).1) +
    ((u (m.x.up (m.z.up p))).2.1-(u (m.z.up (m.x.up p))).2.1) := by
  have law (xy yx yz zy zx xz yz0 xz0 zy0 xy0 zx0 yx0 a b c : R) :
      ((xy-xz0-(xz-xy0))-(yz0-c-(zy0-b))) +
      ((yz-yx0-(yx-yz0))-(zx0-a-(xz0-c))) +
      ((zx-zy0-(zy-zx0))-(xy0-b-(yx0-a))) =
      xy-yx+(yz-zy)+(zx-xz) :=
    Scalar.check (plus (plus (minus (minus (minus (atom xy) (atom xz0)) (minus (atom xz) (atom xy0))) (minus (minus (atom yz0) (atom c)) (minus (atom zy0) (atom b)))) (minus (minus (minus (atom yz) (atom yx0)) (minus (atom yx) (atom yz0))) (minus (minus (atom zx0) (atom a)) (minus (atom xz0) (atom c))))) (minus (minus (minus (atom zx) (atom zy0)) (minus (atom zy) (atom zx0))) (minus (minus (atom xy0) (atom b)) (minus (atom yx0) (atom a))))) (plus (plus (minus (atom xy) (atom yx)) (minus (atom yz) (atom zy))) (minus (atom zx) (atom xz))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  exact law _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem solenoidal (m : Mesh X) (ok : Regular m) (u : F X R) (p : X) :
    div m (front m u) p = 0 := by
  rw [divForm, (ok p).1, (ok p).2.1, (ok p).2.2,
    sub_self,sub_self,sub_self,add_zero,add_zero]

theorem detect [DecidableEq X] (a b : X) (h : ∀ u : X → Int, u a-u b=0) :
    a=b := by
  have e := eq_of_sub_eq_zero (h (fun p => if p=a then 1 else 0))
  exact Decidable.byContradiction (fun n => by
    have d : b≠a := fun s => n s.symm
    rw [ite_eq_left (Eq.refl a),ite_eq_right d] at e
    exact (by decide : (1:Int)≠0) e)

theorem compatible [DecidableEq X] (m : Mesh X) :
    (∀ (u : F X Int) (p : X), div m (front m u) p=0) ↔ Regular m := by
  constructor
  · intro h p
    have law (u : F X Int) := (divForm m u p).symm.trans (h u p)
    exact ⟨detect _ _ (fun u => by
      have e := law (fun q => (0,0,u q))
      dsimp only at e
      rw [sub_self,add_zero,add_zero] at e
      exact e),
      detect _ _ (fun u => by
        have e := law (fun q => (u q,0,0))
        dsimp only at e
        rw [sub_self,zero_add,add_zero] at e
        exact e),
      detect _ _ (fun u => by
        have e := law (fun q => (0,u q,0))
        dsimp only at e
        rw [sub_self,add_zero,zero_add] at e
        exact e)⟩
  · exact fun h => solenoidal m h

def flux (m : Mesh X) (u v : F X R) (p : X) : V R :=
  ((u (m.x.up p)).2.1*(v p).2.2-(u (m.x.up p)).2.2*(v p).2.1,
   (u (m.y.up p)).2.2*(v p).1-(u (m.y.up p)).1*(v p).2.2,
   (u (m.z.up p)).1*(v p).2.1-(u (m.z.up p)).2.1*(v p).1)
def outflow (m : Mesh X) (v : F X R) (p : X) :=
  ((v p).1-(v (m.x.dn p)).1) +
  ((v p).2.1-(v (m.y.dn p)).2.1) +
  ((v p).2.2-(v (m.z.dn p)).2.2)
theorem fluxLaw (m : Mesh X) (u v : F X R) (p : X) :
    outflow m (flux m u v) p = dot (v p) (front m u p) - dot (u p) (back m v p) := by
  have law (a b c x y z ab ac bc ba ca cb xy xz yz yx zx zy : R) :
      (ab*z-ac*y-(b*xz-c*xy))+(bc*x-ba*z-(c*yx-a*yz))+(ca*y-cb*x-(a*zy-b*zx)) =
      x*(bc-c-(cb-b))+y*(ca-a-(ac-c))+z*(ab-b-(ba-a)) -
      (a*(z-yz-(y-zy))+b*(x-zx-(z-xz))+c*(y-xy-(x-yx))) :=
    Scalar.check (plus (plus (minus (minus (prod (atom ab) (atom z)) (prod (atom ac) (atom y))) (minus (prod (atom b) (atom xz)) (prod (atom c) (atom xy)))) (minus (minus (prod (atom bc) (atom x)) (prod (atom ba) (atom z))) (minus (prod (atom c) (atom yx)) (prod (atom a) (atom yz))))) (minus (minus (prod (atom ca) (atom y)) (prod (atom cb) (atom x))) (minus (prod (atom a) (atom zy)) (prod (atom b) (atom zx))))) (minus (plus (plus (prod (atom x) (minus (minus (atom bc) (atom c)) (minus (atom cb) (atom b)))) (prod (atom y) (minus (minus (atom ca) (atom a)) (minus (atom ac) (atom c))))) (prod (atom z) (minus (minus (atom ab) (atom b)) (minus (atom ba) (atom a))))) (plus (plus (prod (atom a) (minus (minus (atom z) (atom yz)) (minus (atom y) (atom zy)))) (prod (atom b) (minus (minus (atom x) (atom zx)) (minus (atom z) (atom xz))))) (prod (atom c) (minus (minus (atom y) (atom xy)) (minus (atom x) (atom yx)))))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  unfold outflow flux
  rw [m.x.cancel,m.y.cancel,m.z.cancel]
  exact law _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Yee


namespace Yee
open Scalar Scalar.CRing Field
variable {R X : Type} [CRing R]
theorem frontScale (m : Mesh X) (d : R) (u : F X R) (p : X) :
    front m (fun r => scale d (u r)) p=scale d (front m u p) := by
  have law (a b c e : R) : d*a-d*b-(d*c-d*e)=d*(a-b-(c-e)) :=
    Scalar.check (minus (minus (prod (atom d) (atom a)) (prod (atom d) (atom b))) (minus (prod (atom d) (atom c)) (prod (atom d) (atom e)))) (prod (atom d) (minus (minus (atom a) (atom b)) (minus (atom c) (atom e)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  exact triple (law _ _ _ _) (law _ _ _ _) (law _ _ _ _)

theorem divSub (m : Mesh X) (d : R) (u : F X R) (h : R) (v : F X R) (p : X) :
    div m (fun r => dec (scale d (u r)) (scale h (v r))) p =
    d*div m u p-h*div m v p := by
  have law (a b c e f g j k l o r s : R) :
      d*a-h*j-(d*b-h*k)+(d*c-h*l-(d*e-h*o))+(d*f-h*r-(d*g-h*s)) =
      d*(a-b+(c-e)+(f-g))-h*(j-k+(l-o)+(r-s)) :=
    Scalar.check (plus (plus (minus (minus (prod (atom d) (atom a)) (prod (atom h) (atom j))) (minus (prod (atom d) (atom b)) (prod (atom h) (atom k)))) (minus (minus (prod (atom d) (atom c)) (prod (atom h) (atom l))) (minus (prod (atom d) (atom e)) (prod (atom h) (atom o))))) (minus (minus (prod (atom d) (atom f)) (prod (atom h) (atom r))) (minus (prod (atom d) (atom g)) (prod (atom h) (atom s))))) (minus (prod (atom d) (plus (plus (minus (atom a) (atom b)) (minus (atom c) (atom e))) (minus (atom f) (atom g)))) (prod (atom h) (plus (plus (minus (atom j) (atom k)) (minus (atom l) (atom o))) (minus (atom r) (atom s))))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  exact law _ _ _ _ _ _ _ _ _ _ _ _

def phase (m : Mesh X) (d h : R) (j : F X R) (s : State X R) : F X R :=
  fun p => inc (scale d (s.1 p)) (scale h (dec (back m s.2 p) (j p)))
def step (m : Mesh X) (d h : R) (j : F X R) (s : State X R) : State X R :=
  (fun p => scale d (phase m d h j s p),
   fun p => dec (scale (d*d) (s.2 p)) (scale h (front m (phase m d h j s) p)))

theorem noLeak (m : Mesh X) (ok : Regular m) (d h : R) (j : F X R) (s : State X R) (p : X) :
    div m (step m d h j s).2 p = d*d*div m s.2 p := by
  unfold step
  dsimp only
  rw [divSub,solenoidal m ok,mul_zero,sub_eq]
  have z : -(0:R)=0 := by rw [← add_zero (-(0:R)), neg_add_self]
  rw [z,add_zero]

def store (d h e b f : R) := d*(e*e)+(d*(b*b)+h*b*f)
def energy (d h : R) (e b f : V R) :=
  store d h e.1 b.1 f.1 + store d h e.2.1 b.2.1 f.2.1 + store d h e.2.2 b.2.2 f.2.2

theorem electric (d h q e a c j : R) (gain : d*(a-q*e)=h*q*(c-j)) :
    d*(a*a)+h*q*((a+q*e)*j-(a+q*e)*c) = q*q*(d*(e*e)) := by
  calc d*(a*a)+h*q*((a+q*e)*j-(a+q*e)*c)
      = q*q*(d*(e*e)) + ((d*(a-q*e))*(a+q*e)-h*q*(c-j)*(a+q*e)) :=
      Scalar.check (plus (prod (atom d) (prod (atom a) (atom a))) (prod (prod (atom h) (atom q)) (minus (prod (plus (atom a) (prod (atom q) (atom e))) (atom j)) (prod (plus (atom a) (prod (atom q) (atom e))) (atom c))))) (plus (prod (prod (atom q) (atom q)) (prod (atom d) (prod (atom e) (atom e)))) (minus (prod (prod (atom d) (minus (atom a) (prod (atom q) (atom e)))) (plus (atom a) (prod (atom q) (atom e)))) (prod (prod (prod (atom h) (atom q)) (minus (atom c) (atom j))) (plus (atom a) (prod (atom q) (atom e)))))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
    _ = _ := by rw [gain,sub_self,add_zero]

theorem magnetic (d h q b y f g : R) (gain : d*(y-q*b)= -(h*g)) :
    d*(y*y)+h*y*g+h*q*(b*(g+q*f)) = q*q*(d*(b*b)+h*b*f) := by
  calc d*(y*y)+h*y*g+h*q*(b*(g+q*f))
      = q*q*(d*(b*b)+h*b*f) + ((d*(y-q*b))*(y+q*b)-(-(h*g))*(y+q*b)) :=
      Scalar.check (plus (plus (prod (atom d) (prod (atom y) (atom y))) (prod (prod (atom h) (atom y)) (atom g))) (prod (prod (atom h) (atom q)) (prod (atom b) (plus (atom g) (prod (atom q) (atom f)))))) (plus (prod (prod (atom q) (atom q)) (plus (prod (atom d) (prod (atom b) (atom b))) (prod (prod (atom h) (atom b)) (atom f)))) (minus (prod (prod (atom d) (minus (atom y) (prod (atom q) (atom b)))) (plus (atom y) (prod (atom q) (atom b)))) (prod (flip (prod (atom h) (atom g))) (plus (atom y) (prod (atom q) (atom b)))))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
    _ = _ := by rw [gain,sub_self,add_zero]

theorem scalarLaw (d h e b c j f z : R) :
    let a := d*(d*e+h*(c-j))
    let q := d*d
    let y := q*b-h*z
    let g := d*z
    store d h a y g+h*q*((a+q*e)*j+(b*(g+q*f)-(a+q*e)*c)) = q*q*store d h e b f := by
  dsimp only
  have am : d*(d*(d*e+h*(c-j))-d*d*e)=h*(d*d)*(c-j) :=
    Scalar.check (prod (atom d) (minus (prod (atom d) (plus (prod (atom d) (atom e)) (prod (atom h) (minus (atom c) (atom j))))) (prod (prod (atom d) (atom d)) (atom e)))) (prod (prod (atom h) (prod (atom d) (atom d))) (minus (atom c) (atom j))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  have bm : d*(d*d*b-h*z-d*d*b)= -(h*(d*z)) :=
    Scalar.check (prod (atom d) (minus (minus (prod (prod (atom d) (atom d)) (atom b)) (prod (atom h) (atom z))) (prod (prod (atom d) (atom d)) (atom b)))) (flip (prod (atom h) (prod (atom d) (atom z)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  have rearrange (a r w i s t : R) : a+r+w*(i+(s-t)) = (a+w*(i-t))+(r+w*s) :=
    Scalar.check (plus (plus (atom a) (atom r)) (prod (atom w) (plus (atom i) (minus (atom s) (atom t))))) (plus (plus (atom a) (prod (atom w) (minus (atom i) (atom t)))) (plus (atom r) (prod (atom w) (atom s)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  unfold store
  rw [rearrange,electric _ _ _ _ _ _ _ am,magnetic _ _ _ _ _ _ _ bm,← mul_add]

theorem combine {a b k i j x y f g c e u r s : R}
    (m : a+k*(i+(x-c))=u*r) (n : b+k*(j+(y-e))=u*s)
    (l : f=x+y) (w : g=c+e) :
    a+b+k*(i+j+(f-g))=u*(r+s) := by
  rw [l,w,mul_add u,← m,← n]
  exact Scalar.check (plus (plus (atom a) (atom b)) (prod (atom k) (plus (plus (atom i) (atom j)) (minus (plus (atom x) (atom y)) (plus (atom c) (atom e)))))) (plus (plus (atom a) (prod (atom k) (plus (atom i) (minus (atom x) (atom c))))) (plus (atom b) (prod (atom k) (plus (atom j) (minus (atom y) (atom e)))))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem energyGain (d h : R) (e b c j f z : V R) :
    let a := scale d (inc (scale d e) (scale h (dec c j)))
    let q := d*d
    let y := dec (scale q b) (scale h z)
    let g := scale d z
    let t := inc a (scale q e)
    energy d h a y g+h*q*(dot t j + (dot b (inc g (scale q f)) - dot t c)) =
    q*q*energy d h e b f :=
  combine (combine (scalarLaw d h e.1 b.1 c.1 j.1 f.1 z.1)
    (scalarLaw d h e.2.1 b.2.1 c.2.1 j.2.1 f.2.1 z.2.1) rfl rfl)
    (scalarLaw d h e.2.2 b.2.2 c.2.2 j.2.2 f.2.2 z.2.2) rfl rfl

def density (m : Mesh X) (d h : R) (s : State X R) (p : X) :=
  energy d h (s.1 p) (s.2 p) (front m s.1 p)
def centre (d : R) (s t : State X R) : F X R :=
  fun p => inc (t.1 p) (scale (d*d) (s.1 p))
def drain (m : Mesh X) (d : R) (j : F X R) (s t : State X R) (p : X) :=
  dot (centre d s t p) (j p) + outflow m (flux m (centre d s t) s.2) p
theorem frontCentre (m : Mesh X) (d : R) (s t : State X R) (p : X) :
    front m (centre d s t) p = inc (front m t.1 p) (scale (d*d) (front m s.1 p)) := by
  have law (a b c e f g i j : R) :
      a+d*d*f-(b+d*d*g)-(c+d*d*i-(e+d*d*j))=a-b-(c-e)+d*d*(f-g-(i-j)) :=
    Scalar.check (minus (minus (plus (atom a) (prod (prod (atom d) (atom d)) (atom f))) (plus (atom b) (prod (prod (atom d) (atom d)) (atom g)))) (minus (plus (atom c) (prod (prod (atom d) (atom d)) (atom i))) (plus (atom e) (prod (prod (atom d) (atom d)) (atom j))))) (plus (minus (minus (atom a) (atom b)) (minus (atom c) (atom e))) (prod (prod (atom d) (atom d)) (minus (minus (atom f) (atom g)) (minus (atom i) (atom j))))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  exact triple (law _ _ _ _ _ _ _ _) (law _ _ _ _ _ _ _ _) (law _ _ _ _ _ _ _ _)

theorem poynting (m : Mesh X) (d h : R) (j : F X R) (s : State X R) (p : X) :
    let t := step m d h j s
    density m d h t p+h*(d*d)*drain m d j s t p=(d*d)*(d*d)*density m d h s p := by
  dsimp only
  unfold density drain
  rw [fluxLaw,frontCentre]
  unfold step
  dsimp only
  rw [frontScale]
  exact energyGain d h (s.1 p) (s.2 p) (back m s.2 p) (j p)
    (front m s.1 p) (front m (phase m d h j s) p)

end Yee


namespace Yee
open Scalar Scalar.CRing Field
variable {R X : Type} [CRing R]
def evolution (next : F X R → State X R → State X R)
    (J : Nat → F X R) (s : State X R) : Nat → State X R
  | 0 => s
  | n+1 => next (J n) (evolution next J s n)

def Agrees (s t : State X R) :=
  (∀ p, s.1 p=t.1 p) ∧ (∀ p, s.2 p=t.2 p)

def Driven (m : Mesh X) (d h : R) (J : Nat → F X R) (v : Nat → State X R) :=
  ∀ n, Agrees (v (n+1)) (step m d h (J n) (v n))

theorem advance (m : Mesh X) (d h : R) (J : Nat → F X R) (s : State X R) :
    Driven m d h J (evolution (step m d h) J s) :=
  fun _ => ⟨fun _ => rfl,fun _ => rfl⟩

theorem divCongr (m : Mesh X) {a b : F X R} (e : ∀ p, a p=b p) (p : X) :
    div m a p=div m b p := by
  unfold div
  rw [e,e,e,e]

theorem spinCongr (m : Mesh X) {a b : F X R} (e : ∀ p, a p=b p) (p : X) :
    front m a p=front m b p := by
  unfold front
  rw [e,e,e,e]

theorem fluxCongr (m : Mesh X) (s : State X R) (d : R) {a b : State X R}
    (e : Agrees a b) (p : X) :
    flux m (centre d s a) s.2 p=flux m (centre d s b) s.2 p := by
  unfold flux centre
  rw [e.1,e.1,e.1]

theorem drainCongr (m : Mesh X) (s : State X R) (d : R) (j : F X R) {a b : State X R}
    (e : Agrees a b) (p : X) :
    drain m d j s a p=drain m d j s b p := by
  unfold drain outflow
  rw [fluxCongr m s d e,fluxCongr m s d e,fluxCongr m s d e,fluxCongr m s d e]
  have z : centre d s a p=centre d s b p := by unfold centre; rw [e.1]
  rw [z]

def weight (q : R) : Nat → R
  | 0 => 1
  | n+1 => q*weight q n

def released (m : Mesh X) (d h : R) (J : Nat → F X R) (v : Nat → State X R)
    (p : X) : Nat → R
  | 0 => 0
  | n+1 => (d*d)*(d*d)*released m d h J v p n +
      h*(d*d)*drain m d (J n) (v n) (v (n+1)) p

theorem divAt (m : Mesh X) (ok : Regular m) (d h : R) (J : Nat → F X R)
    (v : Nat → State X R) (f : Driven m d h J v) (p : X) (n : Nat) :
    div m (v n).2 p = weight (d*d) n*div m (v 0).2 p := by
  induction n with
  | zero => rw [weight,one_mul]
  | succ n ih =>
    rw [divCongr m (f n).2,noLeak m ok,ih,weight,mul_assoc (d*d)]

theorem volumeStep (m : Mesh X) (d h : R) (J : Nat → F X R) (v : Nat → State X R)
    (f : Driven m d h J v) (p : X) (n : Nat) :
    density m d h (v (n+1)) p + h*(d*d)*drain m d (J n) (v n) (v (n+1)) p =
    (d*d)*(d*d)*density m d h (v n) p := by
  rw [drainCongr m (v n) d (J n) (f n)]
  unfold density
  rw [(f n).1,(f n).2,spinCongr m (f n).1]
  exact poynting m d h (J n) (v n) p

theorem balanceAt (m : Mesh X) (d h : R) (J : Nat → F X R) (v : Nat → State X R)
    (f : Driven m d h J v) (p : X) (n : Nat) :
    density m d h (v n) p + released m d h J v p n =
    weight ((d*d)*(d*d)) n*density m d h (v 0) p := by
  induction n with
  | zero => rw [released,add_zero,weight,one_mul]
  | succ n ih =>
    rw [released,add_comm ((d*d)*(d*d)*_),← add_assoc,volumeStep m d h J v f,
      ← mul_add,ih,weight,mul_assoc ((d*d)*(d*d))]

end Yee


namespace Yee
open Scalar Scalar.CRing Field
variable {X : Type}
def ampWord (d h e j : UInt8) : UInt32 :=
  d.toUInt32*e.toUInt32+h.toUInt32*j.toUInt32
def curlWord (h a b : UInt8) : UInt32 :=
  h.toUInt32*(a.toUInt32+b.toUInt32)
theorem ampRule (d h e j : UInt8) :
    ampWord d h e j=d.toUInt32*e.toUInt32+h.toUInt32*j.toUInt32 := rfl
theorem curlRule (h a b : UInt8) :
    curlWord h a b=h.toUInt32*(a.toUInt32+b.toUInt32) := rfl

theorem ampExact (d h e j : UInt8) :
    (ampWord d h e j).toNat = d.toNat*e.toNat+h.toNat*j.toNat := by
  rw [ampRule]
  exact (Reading.sum (Reading.times (Reading.byte d) (Reading.byte e) (by decide))
    (Reading.times (Reading.byte h) (Reading.byte j) (by decide)) (by decide)).left
theorem curlExact (h a b : UInt8) :
    (curlWord h a b).toNat = h.toNat*a.toNat+h.toNat*b.toNat := by
  rw [curlRule,← Nat.mul_add]
  exact (Reading.times (Reading.byte h)
    (Reading.sum (Reading.byte a) (Reading.byte b) (by decide)) (by decide)).left

def val (x : UInt8) := Int.ofNat x.toNat
def amp (d h : UInt8) := Digits.packed (ampWord d h)
def stretch (d : UInt8) (v : V Int) : V Int :=
  (amp d 0 v.1 0,amp d 0 v.2.1 0,amp d 0 v.2.2 0)
def coil (h : UInt8) (a b : Int) := Digits.packed (curlWord h) a (-b)
def twist (h : UInt8) (a b c : V Int) : V Int :=
  (coil h b.2.2 c.2.1,coil h c.1 a.2.2,coil h a.2.1 b.1)
def drive (d h : UInt8) (e j : V Int) :=
  lift₂ (amp d h) e (-j.1,-j.2.1,-j.2.2)
def first (m : Mesh X) (d h : UInt8) (j : F X Int) (s : State X Int) : F X Int :=
  fun p => inc (drive d h (s.1 p) (j p))
    (twist h (dec (s.2 p) (s.2 (m.x.dn p)))
       (dec (s.2 p) (s.2 (m.y.dn p))) (dec (s.2 p) (s.2 (m.z.dn p))))
def machine (m : Mesh X) (d h : UInt8) (j : F X Int) (s : State X Int) : State X Int :=
  let w := first m d h j s
  (fun p => stretch d (w p),
   fun p => dec (stretch d (stretch d (s.2 p)))
     (twist h (dec (w (m.x.up p)) (w p))
       (dec (w (m.y.up p)) (w p)) (dec (w (m.z.up p)) (w p))))

theorem ampInt (d h : UInt8) (e j : Int) :
    amp d h e j=val d*e+val h*j := Digits.pairLinear (ampExact d h) e j
theorem coilInt (h : UInt8) (a b : Int) : coil h a b=val h*(a-b) := by
  unfold coil
  rw [Digits.pairLinear (curlExact h),← mul_add,← sub_eq]
  rfl
theorem stretchExact (d : UInt8) (v : V Int) : stretch d v=scale (val d) v := by
  have law (x : Int) : amp d 0 x 0=val d*x := by rw [ampInt,mul_zero,add_zero]
  exact triple (law _) (law _) (law _)
theorem stretchTwice (d : UInt8) (v : V Int) :
    stretch d (stretch d v)=scale (val d*val d) v := by
  rw [stretchExact,stretchExact]
  exact triple (mul_assoc _ _ _).symm (mul_assoc _ _ _).symm (mul_assoc _ _ _).symm
theorem twistExact (h : UInt8) (a b c : V Int) :
    twist h a b c=scale (val h) (turn a b c) :=
  triple (coilInt _ _ _) (coilInt _ _ _) (coilInt _ _ _)
theorem firstExact (m : Mesh X) (d h : UInt8) (j : F X Int) (s : State X Int) (p : X) :
    first m d h j s p=phase m (val d) (val h) j s p := by
  have law (x y z : Int) :
      amp d h x (-y)+val h*z=val d*x+val h*(z-y) := by
    rw [ampInt,add_assoc,add_comm (val h*(-y)),← mul_add,← sub_eq]
  unfold first
  rw [twistExact]
  exact triple (law _ _ _) (law _ _ _) (law _ _ _)

theorem machineExact (m : Mesh X) (d h : UInt8) (j : F X Int) (s : State X Int) :
    Agrees (machine m d h j s) (step m (val d) (val h) j s) := by
  constructor
  · intro p
    unfold machine
    dsimp only
    rw [stretchExact,firstExact]
    rfl
  · intro p
    unfold machine
    dsimp only
    rw [stretchTwice,twistExact,firstExact,firstExact,firstExact,firstExact]
    rfl

def words (m : Mesh X) (d h : UInt8) (J : Nat → F X Int) (s : State X Int) :=
  evolution (machine m d h) J s

theorem wordsExact (m : Mesh X) (d h : UInt8) (J : Nat → F X Int) (s : State X Int) :
    Driven m (val d) (val h) J (words m d h J s) :=
  fun n => machineExact m d h (J n) (words m d h J s n)

theorem readFlux (m : Mesh X) (ok : Regular m) (d h : UInt8) (J : Nat → F X Int)
    (s : State X Int) (p : X) (n : Nat) :
    div m (words m d h J s n).2 p=weight (val d*val d) n*div m s.2 p :=
  divAt m ok _ _ J _ (wordsExact m d h J s) p n
theorem readFree (m : Mesh X) (ok : Regular m) (d h : UInt8) (J : Nat → F X Int)
    (s : State X Int) (p : X) (n : Nat) (zero : div m s.2 p=0) :
    div m (words m d h J s n).2 p=0 := by
  rw [readFlux m ok,zero,mul_zero]
theorem readEnergy (m : Mesh X) (d h : UInt8) (J : Nat → F X Int)
    (s : State X Int) (p : X) (n : Nat) :
    let v := words m d h J s
    let q := val d*val d
    density m (val d) (val h) (v n) p+released m (val d) (val h) J v p n =
    weight (q*q) n*density m (val d) (val h) s p :=
  balanceAt m _ _ J _ (wordsExact m d h J s) p n

end Yee


namespace Yee
open Scalar Scalar.CRing Field
variable {R X : Type} [CRing R]
def Closed (m : Mesh X) (ps : List X) (R : Type) [CRing R] :=
  ∀ f : X → R,
    Ledger.total (fun p => f (m.x.dn p)) ps=Ledger.total f ps ∧
    Ledger.total (fun p => f (m.y.dn p)) ps=Ledger.total f ps ∧
    Ledger.total (fun p => f (m.z.dn p)) ps=Ledger.total f ps

theorem noBoundary (m : Mesh X) (ps : List X) (closed : Closed m ps R) (v : F X R) :
    Ledger.total (outflow m v) ps=0 := by
  unfold outflow
  rw [Ledger.join,Ledger.join,Ledger.deduct,Ledger.deduct,Ledger.deduct,
    (closed (fun p => (v p).1)).1,(closed (fun p => (v p).2.1)).2.1,
    (closed (fun p => (v p).2.2)).2.2,sub_self,sub_self,sub_self,add_zero,add_zero]

theorem totalStep (m : Mesh X) (ps : List X) (closed : Closed m ps R) (d h : R)
    (J : Nat → F X R) (v : Nat → State X R) (f : Driven m d h J v) (n : Nat) :
    Ledger.total (density m d h (v (n+1))) ps +
      h*(d*d)*Ledger.total (fun p => dot (centre d (v n) (v (n+1)) p) (J n p)) ps =
    (d*d)*(d*d)*Ledger.total (density m d h (v n)) ps := by
  have e := Ledger.equal (fun p => volumeStep m d h J v f p n) ps
  unfold drain at e
  rw [Ledger.join,Ledger.stretch,Ledger.join,noBoundary m ps closed,add_zero,Ledger.stretch] at e
  exact e

theorem readClosed (m : Mesh X) (ps : List X) (closed : Closed m ps Int) (d h : UInt8)
    (J : Nat → F X Int) (s : State X Int) (n : Nat) :
    let v := words m d h J s
    let q := val d*val d
    Ledger.total (density m (val d) (val h) (v (n+1))) ps +
      val h*q*Ledger.total (fun p => dot (centre (val d) (v n) (v (n+1)) p) (J n p)) ps =
    q*q*Ledger.total (density m (val d) (val h) (v n)) ps :=
  totalStep m ps closed _ _ J _ (wordsExact m d h J s) n

def bad : Mesh (Bool × Bool) :=
  ⟨⟨fun p => (!p.1,p.2),fun p => (!p.1,p.2),fun p => by
      cases p with
      | mk x y => cases x <;> rfl⟩,
   ⟨fun p => (p.2,p.1),fun p => (p.2,p.1),fun _ => rfl⟩,
   ⟨fun p => p,fun p => p,fun _ => rfl⟩⟩
def testE : F (Bool × Bool) Int := fun p => (0,0,if p.1 && p.2 then 1 else 0)
theorem broken :
    div bad (step bad (1:Int) 1 (fun _ => (0,0,0)) (testE,fun _ => (0,0,0))).2
      (true,false)=1 := rfl
end Yee

