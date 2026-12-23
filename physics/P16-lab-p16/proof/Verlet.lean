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

def total (f : UInt8 → UInt32) : Nat → Nat → Nat
  | 0, _ => 0
  | m+1, x => if x=0 then 0 else
      (f (UInt8.ofNat x)).toNat + 256*total f m (x/256)

theorem linear {f : UInt8 → UInt32} {k : Nat}
    (law : ∀ a : UInt8, (f a).toNat = k*a.toNat)
    (m x : Nat) (room : x≤m) : total f m x=k*x := by
  induction m generalizing x with
  | zero => rw [Nat.eq_zero_of_le_zero room]; rfl
  | succ m ih =>
    rw [total]
    exact Decidable.byCases (p:=x=0)
      (fun e => by rw [ite_eq_left e,e]; rfl)
      (fun e => by
        rw [ite_eq_right e,law,ih _ (Radix.lower room),nMulLeftComm 256 k,
          ← Nat.mul_add, Radix.low])

def signed (f : UInt8 → UInt32) (z : Int) :=
  Int.ofNat (total f (pp z) (pp z)) - Int.ofNat (total f (nn z) (nn z))

theorem halves (z : Int) : Int.ofNat (pp z) - Int.ofNat (nn z) = z := by
  cases z with
  | ofNat x => rfl
  | negSucc x => rfl

theorem times {f : UInt8 → UInt32} {k : Nat}
    (law : ∀ a : UInt8, (f a).toNat = k*a.toNat)
    (z : Int) : signed f z = Int.ofNat k * z := by
  unfold signed
  rw [linear law _ _ (Nat.le_refl _),linear law _ _ (Nat.le_refl _)]
  have scale (x : Nat) : Int.ofNat (k*x) = Int.ofNat k * Int.ofNat x := rfl
  rw [scale,scale, sub_eq,← mul_neg,← mul_add,← sub_eq,halves]
end Digits

namespace Verlet
open Scalar Scalar.CRing
variable {R : Type} [CRing R]

/-- Homogeneous velocity Verlet. A phase point holds q and v=2s p.
    At d=2s^2 the kick uses t and the physical step is t/s. -/
def step (d t : R) (p : R × R) :=
  let half := p.2-t*p.1
  let next := d*p.1+t*half
  (next,d*half-t*next)

def block (a b c : R) (p : R × R) :=
  (a*p.1+b*p.2,a*p.2-b*c*p.1)

def form (c : R) (p : R × R) := c*(p.1*p.1)+p.2*p.2
def wedge (p q : R × R) := p.1*q.2-p.2*q.1
def stiffness (d t : R) := d+d-t*t
def det (a b c : R) := a*a+b*b*c

theorem factor (d t : R) (p : R × R) :
    step d t p = block (d-t*t) t (stiffness d t) p := by
  obtain ⟨x,v⟩ := p
  apply Prod.ext
  · exact Scalar.check (plus (prod (atom d) (atom x)) (prod (atom t) (minus (atom v) (prod (atom t) (atom x))))) (plus (prod (minus (atom d) (prod (atom t) (atom t))) (atom x)) (prod (atom t) (atom v))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · exact Scalar.check (minus (prod (atom d) (minus (atom v) (prod (atom t) (atom x)))) (prod (atom t) (plus (prod (atom d) (atom x)) (prod (atom t) (minus (atom v) (prod (atom t) (atom x))))))) (minus (prod (minus (atom d) (prod (atom t) (atom t))) (atom v)) (prod (prod (atom t) (minus (plus (atom d) (atom d)) (prod (atom t) (atom t)))) (atom x))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem determinant (d t : R) : det (d-t*t) t (stiffness d t) = d*d :=
  Scalar.check (plus (prod (minus (atom d) (prod (atom t) (atom t))) (minus (atom d) (prod (atom t) (atom t)))) (prod (prod (atom t) (atom t)) (minus (plus (atom d) (atom d)) (prod (atom t) (atom t))))) (prod (atom d) (atom d)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem areaMatrix (a b c : R) (p q : R × R) :
    wedge (block a b c p) (block a b c q) = det a b c*wedge p q := by
  obtain ⟨x,v⟩ := p
  obtain ⟨y,w⟩ := q
  exact Scalar.check (minus (prod (plus (prod (atom a) (atom x)) (prod (atom b) (atom v))) (minus (prod (atom a) (atom w)) (prod (prod (atom b) (atom c)) (atom y)))) (prod (minus (prod (atom a) (atom v)) (prod (prod (atom b) (atom c)) (atom x))) (plus (prod (atom a) (atom y)) (prod (atom b) (atom w))))) (prod (plus (prod (atom a) (atom a)) (prod (prod (atom b) (atom b)) (atom c))) (minus (prod (atom x) (atom w)) (prod (atom v) (atom y)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem formMatrix (a b c : R) (p : R × R) :
    form c (block a b c p) = det a b c*form c p := by
  obtain ⟨x,v⟩ := p
  exact Scalar.check (plus (prod (atom c) (prod (plus (prod (atom a) (atom x)) (prod (atom b) (atom v))) (plus (prod (atom a) (atom x)) (prod (atom b) (atom v))))) (prod (minus (prod (atom a) (atom v)) (prod (prod (atom b) (atom c)) (atom x))) (minus (prod (atom a) (atom v)) (prod (prod (atom b) (atom c)) (atom x))))) (prod (plus (prod (atom a) (atom a)) (prod (prod (atom b) (atom b)) (atom c))) (plus (prod (atom c) (prod (atom x) (atom x))) (prod (atom v) (atom v)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem inverseMatrix (a b c : R) (p : R × R) :
    block a (-b) c (block a b c p) = (det a b c*p.1,det a b c*p.2) := by
  obtain ⟨x,v⟩ := p
  apply Prod.ext
  · exact Scalar.check (plus (prod (atom a) (plus (prod (atom a) (atom x)) (prod (atom b) (atom v)))) (prod (flip (atom b)) (minus (prod (atom a) (atom v)) (prod (prod (atom b) (atom c)) (atom x))))) (prod (plus (prod (atom a) (atom a)) (prod (prod (atom b) (atom b)) (atom c))) (atom x)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · exact Scalar.check (minus (prod (atom a) (minus (prod (atom a) (atom v)) (prod (prod (atom b) (atom c)) (atom x)))) (prod (prod (flip (atom b)) (atom c)) (plus (prod (atom a) (atom x)) (prod (atom b) (atom v))))) (prod (plus (prod (atom a) (atom a)) (prod (prod (atom b) (atom b)) (atom c))) (atom v)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem phaseArea (d t : R) (p q : R × R) :
    wedge (step d t p) (step d t q)=d*d*wedge p q := by
  rw [factor,factor,areaMatrix,determinant]

theorem shadow (d t : R) (p : R × R) :
    form (stiffness d t) (step d t p)=d*d*form (stiffness d t) p := by
  rw [factor,formMatrix,determinant]

theorem back (d t : R) (p : R × R) :
    step d (-t) (step d t p) = (d*d*p.1,d*d*p.2) := by
  have e : (-t)*(-t) = t*t := by rw [neg_mul,mul_neg,neg_neg]
  have c : stiffness d (-t)=stiffness d t := by unfold stiffness; rw [e]
  rw [factor,factor,e,c,inverseMatrix,determinant]

def phase (t : R) (sign : Bool) := if sign then t else -t
def flow (d t : R) (stream : Nat → Bool) (p : R × R) : Nat → R × R
  | 0 => p
  | n+1 => step d (phase t (stream n)) (flow d t stream p n)
def weight (d : R) : Nat → R
  | 0 => 1
  | n+1 => d*d*weight d n

theorem advance (d t : R) (s : Nat → Bool) (p : R × R) (n : Nat) :
    flow d t s p (n+1) = step d (phase t (s n)) (flow d t s p n) := rfl

theorem areaAt (d t : R) (s : Nat → Bool) (p q : R × R) (n : Nat) :
    wedge (flow d t s p n) (flow d t s q n)=weight d n*wedge p q := by
  induction n with
  | zero => rw [flow,flow,weight,one_mul]
  | succ n ih => rw [advance,advance,phaseArea,ih,weight,← mul_assoc (d*d)]

theorem fixedShape (d t : R) (b : Bool) : stiffness d (phase t b)=stiffness d t := by
  cases b with
  | true => rfl
  | false =>
    change d+d-(-t)*(-t)=d+d-t*t
    rw [neg_mul,mul_neg,neg_neg]

theorem shadowAt (d t : R) (s : Nat → Bool) (p : R × R) (n : Nat) :
    form (stiffness d t) (flow d t s p n) = weight d n*form (stiffness d t) p := by
  induction n with
  | zero => rw [flow,weight,one_mul]
  | succ n ih =>
    have h := shadow d (phase t (s n)) (flow d t s p n)
    rw [fixedShape] at h
    rw [advance,h,ih,weight,← mul_assoc (d*d)]

theorem lowerIdentity (d t : R) (p : R × R) :
    form (d+d) p = form (stiffness d t) p + (t*p.1)*(t*p.1) := by
  obtain ⟨x,v⟩ := p
  exact Scalar.check (plus (prod (plus (atom d) (atom d)) (prod (atom x) (atom x))) (prod (atom v) (atom v))) (plus (plus (prod (minus (plus (atom d) (atom d)) (prod (atom t) (atom t))) (prod (atom x) (atom x))) (prod (atom v) (atom v))) (prod (prod (atom t) (atom x)) (prod (atom t) (atom x)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem upperIdentity (d t : R) (p : R × R) :
    (d+d)*form (stiffness d t) p =
    stiffness d t*form (d+d) p + (t*p.2)*(t*p.2) := by
  obtain ⟨x,v⟩ := p
  exact Scalar.check (prod (plus (atom d) (atom d)) (plus (prod (minus (plus (atom d) (atom d)) (prod (atom t) (atom t))) (prod (atom x) (atom x))) (prod (atom v) (atom v)))) (plus (prod (minus (plus (atom d) (atom d)) (prod (atom t) (atom t))) (plus (prod (plus (atom d) (atom d)) (prod (atom x) (atom x))) (prod (atom v) (atom v)))) (prod (prod (atom t) (atom v)) (prod (atom t) (atom v)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

def Positive (x : Int) := ∃ k : Nat, 0<k ∧ x=Int.ofNat k
def Below (x y : Int) := ∃ k : Nat, y=x+Int.ofNat k

theorem square (x : Int) : ∃ k : Nat, x*x=Int.ofNat k ∧ (k=0 → x=0) := by
  cases x with
  | ofNat m =>
    refine ⟨m*m,rfl,?_⟩
    cases m with
    | zero => exact fun _ => rfl
    | succ n => exact fun h => False.elim (Nat.ne_of_gt (Nat.mul_pos (Nat.zero_lt_succ n) (Nat.zero_lt_succ n)) h)
  | negSucc n =>
    exact ⟨(n+1)*(n+1),rfl,fun h => False.elim (Nat.ne_of_gt (Nat.mul_pos (Nat.zero_lt_succ n) (Nat.zero_lt_succ n)) h)⟩

theorem coercive (c : Int) : Positive c ↔
    ∀ x v : Int, (x=0 → v=0 → False) → Positive (form c (x,v)) := by
  constructor
  · rintro ⟨m,hm,rfl⟩ x v ne
    obtain ⟨a,ea,za⟩ := square x
    obtain ⟨b,eb,zb⟩ := square v
    refine ⟨m*a+b,?_,?_⟩
    · exact Decidable.byCases (p:=a=0)
        (fun h => Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero (fun k => ne (za h) (zb k))) (Nat.le_add_left _ _))
        (fun h => Nat.lt_of_lt_of_le (Nat.mul_pos hm (Nat.pos_of_ne_zero h)) (Nat.le_add_right _ _))
    · change Int.ofNat m*(x*x)+v*v=_
      rw [ea,eb]; rfl
  · intro h
    have e := h 1 0 (fun k _ => (by decide : (1:Int)≠0) k)
    change Positive (c*((1:Int)*1)+0*0) at e
    rw [mul_one,mul_one,mul_zero,add_zero] at e
    exact e

theorem noDrift (d t : Int) (s : Nat → Bool) (p : Int × Int) (n : Nat) :
    Below (weight d n*form (stiffness d t) p) (form (d+d) (flow d t s p n)) ∧
    Below (stiffness d t*form (d+d) (flow d t s p n))
      ((d+d)*(weight d n*form (stiffness d t) p)) := by
  rw [← shadowAt d t s p n]
  constructor
  · obtain ⟨k,e,_⟩ := square (t*(flow d t s p n).1)
    exact ⟨k,by rw [lowerIdentity,e]⟩
  · obtain ⟨k,e,_⟩ := square (t*(flow d t s p n).2)
    exact ⟨k,by rw [upperIdentity,e]⟩

theorem edgeStep (z v : R) :
    step (1+1) (1+1) ((-z)*v,v) =
    ((-(z+1))*(-(1+1)*v),-(1+1)*v) := by
  rw [factor]
  apply Prod.ext
  · exact Scalar.check (plus (prod (minus (plus (atom (1:R)) (atom (1:R))) (prod (plus (atom (1:R)) (atom (1:R))) (plus (atom (1:R)) (atom (1:R))))) (prod (flip (atom z)) (atom v))) (prod (plus (atom (1:R)) (atom (1:R))) (atom v))) (prod (flip (plus (atom z) (atom (1:R)))) (prod (flip (plus (atom (1:R)) (atom (1:R)))) (atom v))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · exact Scalar.check (minus (prod (minus (plus (atom (1:R)) (atom (1:R))) (prod (plus (atom (1:R)) (atom (1:R))) (plus (atom (1:R)) (atom (1:R))))) (atom v)) (prod (prod (plus (atom (1:R)) (atom (1:R))) (minus (plus (plus (atom (1:R)) (atom (1:R))) (plus (atom (1:R)) (atom (1:R)))) (prod (plus (atom (1:R)) (atom (1:R))) (plus (atom (1:R)) (atom (1:R)))))) (prod (flip (atom z)) (atom v)))) (prod (flip (plus (atom (1:R)) (atom (1:R)))) (atom v)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

def edgeWeight : Nat → Int
  | 0 => 1
  | n+1 => (-2)*edgeWeight n

theorem critical (n : Nat) :
    flow (2:Int) 2 (fun _ => true) (0,1) n =
    ((-Int.ofNat n)*edgeWeight n,edgeWeight n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [advance,ih]
    exact edgeStep (Int.ofNat n) (edgeWeight n)

end Verlet

namespace Verlet
open Scalar Scalar.CRing

def scaleWord (s x : UInt8) : UInt32 :=
  (s.toUInt32+s.toUInt32)*s.toUInt32*x.toUInt32
def kickWord (t x : UInt8) : UInt16 := t.toUInt16*x.toUInt16
def stableWord (s t : UInt8) : UInt8 :=
  if t.toUInt16 < s.toUInt16+s.toUInt16 then 1 else 0

theorem scaleRule (s x : UInt8) :
    scaleWord s x=(s.toUInt32+s.toUInt32)*s.toUInt32*x.toUInt32 := rfl
theorem kickRule (t x : UInt8) : kickWord t x=t.toUInt16*x.toUInt16 := rfl
theorem stableRule (s t : UInt8) :
    stableWord s t=(if t.toUInt16 < s.toUInt16+s.toUInt16 then 1 else 0) := rfl

def size (s : UInt8) := (s.toNat+s.toNat)*s.toNat
def den (s : UInt8) := Int.ofNat (size s)
def span (t : UInt8) := Int.ofNat t.toNat

theorem scaleExact (s x : UInt8) : (scaleWord s x).toNat = size s*x.toNat := by
  rw [scaleRule]
  have e := Reading.byte s
  exact (Reading.times (Reading.times (Reading.sum e e (by decide)) e (by decide))
    (Reading.byte x) (by decide)).left

theorem kickExact (t x : UInt8) : (kickWord t x).toNat = t.toNat*x.toNat := by
  rw [kickRule]
  have h := Nat.mul_le_mul (Reading.byte t).right (Reading.byte x).right
  exact Reading.noWrap (Nat.lt_of_le_of_lt h (by decide : 255*255<65536))

theorem stableExact (s t : UInt8) :
    stableWord s t=(if t.toNat < s.toNat+s.toNat then 1 else 0) := by
  rw [stableRule]
  have a := (Reading.byte s).right
  have h : (s.toUInt16+s.toUInt16).toNat=s.toNat+s.toNat :=
    Reading.noWrap (Nat.lt_of_le_of_lt (Nat.add_le_add a a) (by decide : 255+255<65536))
  rw [← h]
  rfl

theorem gap {a b : Nat} (h : a<b) : ∃ k, 0<k ∧ b=k+a := by
  induction h with
  | refl => exact ⟨1,by decide, Nat.add_comm a 1⟩
  | step h ih =>
    obtain ⟨k,_,e⟩ := ih
    exact ⟨k+1,Nat.zero_lt_succ _,by rw [e,Nat.succ_add]⟩

theorem positiveDiff (a b : Nat) :
    Positive (Int.ofNat b-Int.ofNat a) ↔ a<b := by
  constructor
  · rintro ⟨k,h,e⟩
    have q := sub_add_cancel (Int.ofNat b) (Int.ofNat a)
    rw [e] at q
    have p : k+a=b := Int.ofNat.inj q
    rw [← p,Nat.add_comm]
    exact Nat.lt_add_of_pos_right h
  · intro h
    obtain ⟨k,hk,e⟩ := gap h
    exact ⟨k,hk,add_right_cancel (c:=Int.ofNat a) (by rw [sub_add_cancel,e]; rfl)⟩

theorem squareOrder (a b : Nat) : a*a<b*b ↔ a<b := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge (fun e => Nat.not_le_of_gt h (Nat.mul_le_mul e e))
  · intro h
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt h))
      (Nat.mul_lt_mul_of_pos_right h (Nat.lt_of_le_of_lt (Nat.zero_le _) h))

theorem threshold (s t : UInt8) :
    stableWord s t=1 ↔ Positive (stiffness (den s) (span t)) := by
  rw [stableExact]
  have h : size s+size s=(s.toNat+s.toNat)*(s.toNat+s.toNat) :=
    (Nat.mul_add _ _ _).symm
  change _ ↔ Positive (Int.ofNat (size s+size s)-Int.ofNat (t.toNat*t.toNat))
  rw [h]
  exact Iff.trans
    ⟨fun e => Decidable.byContradiction (fun n => by
        rw [ite_eq_right n] at e; exact (by decide : (0:UInt8)≠1) e),
      fun e => ite_eq_left e⟩
    (Iff.trans (squareOrder _ _).symm (positiveDiff _ _).symm)

def stretch (s : UInt8) (x : Int) := Digits.signed (scaleWord s) x
def impulse (t : UInt8) (b : Bool) (x : Int) :=
  phase (Digits.signed (fun a => (kickWord t a).toUInt32) x) b
def machine (s t : UInt8) (b : Bool) (p : Int × Int) :=
  let half := p.2-impulse t b p.1
  let next := stretch s p.1+impulse t b half
  (next,stretch s half-impulse t b next)
def words (s t : UInt8) (turn : Nat → Bool) (p : Int × Int) : Nat → Int × Int
  | 0 => p
  | n+1 => machine s t (turn n) (words s t turn p n)

theorem stretchExact (s : UInt8) (x : Int) : stretch s x=den s*x :=
  Digits.times (scaleExact s) x

theorem impulseExact (t : UInt8) (b : Bool) (x : Int) :
    impulse t b x = phase (span t) b*x := by
  have e : ∀ a : UInt8, (kickWord t a).toUInt32.toNat=t.toNat*a.toNat := kickExact t
  unfold impulse
  rw [Digits.times e]
  cases b with
  | true => rfl
  | false => exact (neg_mul (span t) x).symm

theorem machineExact (s t : UInt8) (b : Bool) (p : Int × Int) :
    machine s t b p = step (den s) (phase (span t) b) p := by
  unfold machine
  dsimp only
  rw [impulseExact,stretchExact,impulseExact,stretchExact,impulseExact]
  rfl

theorem wordsExact (s t : UInt8) (turn : Nat → Bool) (p : Int × Int) (n : Nat) :
    words s t turn p n = flow (den s) (span t) turn p n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [words,machineExact,ih,advance]

theorem readArea (s t : UInt8) (turn : Nat → Bool) (p q : Int × Int) (n : Nat) :
    wedge (words s t turn p n) (words s t turn q n)=weight (den s) n*wedge p q := by
  rw [wordsExact,wordsExact]
  exact areaAt _ _ _ _ _ _

theorem readShadow (s t : UInt8) (turn : Nat → Bool) (p : Int × Int) (n : Nat) :
    form (stiffness (den s) (span t)) (words s t turn p n) =
    weight (den s) n*form (stiffness (den s) (span t)) p := by
  rw [wordsExact]
  exact shadowAt _ _ _ _ _

theorem readBounds (s t : UInt8) (turn : Nat → Bool) (p : Int × Int) (n : Nat)
    (ok : stableWord s t=1) :
    let d := den s
    let c := stiffness d (span t)
    let e := form (d+d) (words s t turn p n)
    let h := weight d n*form c p
    Positive c ∧ Below h e ∧ Below (c*e) ((d+d)*h) := by
  dsimp only
  rw [wordsExact]
  exact ⟨(threshold s t).mp ok,noDrift _ _ _ _ _⟩

theorem motion :
    words 1 1 (fun _ => true) (2,0) 1=(2,-6) ∧
    words 1 1 (fun _ => true) (2,0) 3=(-16,0) ∧
    stableWord 1 2=0 ∧ stableWord 128 255=1 := ⟨rfl,rfl,rfl,rfl⟩

end Verlet
