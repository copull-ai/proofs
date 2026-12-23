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

namespace Digits
open Scalar Scalar.CRing
def join (f : UInt8 → UInt8 → UInt32) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | m+1, x, y => if x=0 ∧ y=0 then 0 else
      (f (UInt8.ofNat x) (UInt8.ofNat y)).toNat + 256*join f m (x/256) (y/256)

theorem split (a b x y : Nat) :
    a*(UInt8.ofNat x).toNat+b*(UInt8.ofNat y).toNat+
    256*(a*(x/256)+b*(y/256)) = a*x+b*y := by
  have weave (l r x y : Nat) : (l+r)+(x+y) = (l+x)+(r+y) := by
    rw [Nat.add_assoc,← Nat.add_assoc r,Nat.add_comm r x,Nat.add_assoc,← Nat.add_assoc]
  rw [Nat.mul_add 256,nMulLeftComm 256 a,nMulLeftComm 256 b,weave,
    ← Nat.mul_add,← Nat.mul_add,Radix.low,Radix.low]

theorem joined {f : UInt8 → UInt8 → UInt32} {a b : Nat}
    (law : ∀ i j : UInt8, (f i j).toNat=a*i.toNat+b*j.toNat)
    (m x y : Nat) (left : x≤m) (right : y≤m) :
    join f m x y=a*x+b*y := by
  induction m generalizing x y with
  | zero => rw [Nat.eq_zero_of_le_zero left,Nat.eq_zero_of_le_zero right]; rfl
  | succ m ih =>
    rw [join]
    exact Decidable.byCases (p:=x=0 ∧ y=0)
      (fun e => by rw [ite_eq_left e,e.left,e.right]; rfl)
      (fun e => by
        rw [ite_eq_right e,law,ih _ _ (Radix.lower left) (Radix.lower right),split])

def two (f : UInt8 → UInt8 → UInt32) (x y : Int) :=
  Int.ofNat (join f (pp x+pp y) (pp x) (pp y)) -
  Int.ofNat (join f (nn x+nn y) (nn x) (nn y))

theorem combine {R : Type} [CRing R] (a b x y z w : R) :
    a*x+b*y-(a*z+b*w)=a*(x-z)+b*(y-w) :=
  Scalar.check (minus (plus (prod (atom a) (atom x)) (prod (atom b) (atom y))) (plus (prod (atom a) (atom z)) (prod (atom b) (atom w)))) (plus (prod (atom a) (minus (atom x) (atom z))) (prod (atom b) (minus (atom y) (atom w)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem twoExact {f : UInt8 → UInt8 → UInt32} {a b : Nat}
    (law : ∀ i j : UInt8, (f i j).toNat=a*i.toNat+b*j.toNat)
    (x y : Int) :
    two f x y = Int.ofNat a*x + Int.ofNat b*y := by
  unfold two
  rw [joined law _ _ _ (Nat.le_add_right _ _) (Nat.le_add_left _ _),
      joined law _ _ _ (Nat.le_add_right _ _) (Nat.le_add_left _ _)]
  have scale (m n : Nat) : Int.ofNat (a*m+b*n) =
      Int.ofNat a * Int.ofNat m + Int.ofNat b * Int.ofNat n := rfl
  rw [scale,scale,combine,halves,halves]
end Digits

namespace Kepler
open Scalar Scalar.CRing
variable {R : Type} [CRing R]

def dot (p q : R × R) := p.1*q.1+p.2*q.2
def cross (p q : R × R) := p.1*q.2-p.2*q.1
def tangent (p : R × R) := (-p.2,p.1)
def times (d : R) (p : R × R) := (d*p.1,d*p.2)
def first (d k : R) (b c v : R × R) := d*dot b v-dot c v-k*dot b v
def second (a b v : R × R) := dot b v-dot a v
def area (p : (R × R) × R × R) := cross p.1 p.2
def coord (d k a b f : R) := d*(b+b)-(d*a+k*b)+f
def move (d k : R) (p : (R × R) × R × R) (f : R × R) :=
  (times d p.2,(coord d k p.1.1 p.2.1 f.1,coord d k p.1.2 p.2.2 f.2))

/-- The outgoing interval has denominator multiplied by d. -/
theorem noether (d incoming left right torque : R)
    (symmetry : d*left+right=0)
    (equation : d*incoming+left+torque=0) :
    right=d*d*incoming+d*torque := by
  apply add_right_cancel (c:=d*left)
  rw [add_comm right,symmetry]
  have e : d*d*incoming+d*torque+d*left=d*(d*incoming+left+torque) :=
    Scalar.check (plus (plus (prod (prod (atom d) (atom d)) (atom incoming)) (prod (atom d) (atom torque))) (prod (atom d) (atom left))) (prod (atom d) (plus (plus (prod (atom d) (atom incoming)) (atom left)) (atom torque))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  rw [e,equation,mul_zero]

theorem rotation (d k : R) (b c : R × R) :
    d*first d k b c (tangent b)+second (times d b) c (tangent c)=0 := by
  obtain ⟨x,y⟩ := b
  obtain ⟨u,v⟩ := c
  exact Scalar.check (plus (prod (atom d) (minus (minus (prod (atom d) (plus (prod (atom x) (flip (atom y))) (prod (atom y) (atom x)))) (plus (prod (atom u) (flip (atom y))) (prod (atom v) (atom x)))) (prod (atom k) (plus (prod (atom x) (flip (atom y))) (prod (atom y) (atom x)))))) (minus (plus (prod (atom u) (flip (atom v))) (prod (atom v) (atom u))) (plus (prod (prod (atom d) (atom x)) (flip (atom v))) (prod (prod (atom d) (atom y)) (atom u))))) (atom (0:R)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem angular (a b : R × R) : second a b (tangent b)=cross a b := by
  obtain ⟨x,y⟩ := a
  obtain ⟨u,v⟩ := b
  exact Scalar.check (minus (plus (prod (atom u) (flip (atom v))) (prod (atom v) (atom u))) (plus (prod (atom x) (flip (atom v))) (prod (atom y) (atom u)))) (minus (prod (atom x) (atom v)) (prod (atom y) (atom u))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem forceWork (b f : R × R) : dot f (tangent b)=cross b f := by
  obtain ⟨x,y⟩ := b
  obtain ⟨u,v⟩ := f
  exact Scalar.check (plus (prod (atom u) (flip (atom y))) (prod (atom v) (atom x))) (minus (prod (atom x) (atom v)) (prod (atom y) (atom u))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem variational (d k : R) (p : (R × R) × R × R) (f v : R × R) :
    d*second p.1 p.2 v + first d k p.2 (move d k p f).2 v+dot f v=0 := by
  obtain ⟨⟨a,b⟩,x,y⟩ := p
  obtain ⟨i,j⟩ := f
  obtain ⟨u,w⟩ := v
  exact Scalar.check (plus (plus (prod (atom d) (minus (plus (prod (atom x) (atom u)) (prod (atom y) (atom w))) (plus (prod (atom a) (atom u)) (prod (atom b) (atom w))))) (minus (minus (prod (atom d) (plus (prod (atom x) (atom u)) (prod (atom y) (atom w)))) (plus (prod (plus (minus (prod (atom d) (plus (atom x) (atom x))) (plus (prod (atom d) (atom a)) (prod (atom k) (atom x)))) (atom i)) (atom u)) (prod (plus (minus (prod (atom d) (plus (atom y) (atom y))) (plus (prod (atom d) (atom b)) (prod (atom k) (atom y)))) (atom j)) (atom w)))) (prod (atom k) (plus (prod (atom x) (atom u)) (prod (atom y) (atom w)))))) (plus (prod (atom i) (atom u)) (prod (atom j) (atom w)))) (atom (0:R)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem torqueBalance (d k : R) (p : (R × R) × R × R) (f : R × R) :
    area (move d k p f)=d*d*area p+d*cross p.2 f := by
  have e := noether d _ _ _ _ (rotation d k p.2 (move d k p f).2)
    (variational d k p f (tangent p.2))
  rw [angular,angular,forceWork] at e
  exact e

theorem sharp (d k : R) (p : (R × R) × R × R) (f : R × R)
    (regular : ∀ a : R, d*a=0 → a=0) :
    area (move d k p f)=d*d*area p ↔ cross p.2 f=0 := by
  rw [torqueBalance]
  constructor
  · intro h
    apply regular
    apply add_right_cancel (c:=d*d*area p)
    rw [add_comm,h,zero_add]
  · intro h
    rw [h,mul_zero,add_zero]

def step (d k : R) (p : (R × R) × R × R) := move d k p (0,0)
def orbit (d k : Nat → R) (p : (R × R) × R × R) : Nat → (R × R) × R × R
  | 0 => p
  | n+1 => step (d n) (k n) (orbit d k p n)
def denom (d : Nat → R) : Nat → R
  | 0 => 1
  | n+1 => d n*denom d n

theorem advance (d k : Nat → R) (p : (R × R) × R × R) (n : Nat) :
    orbit d k p (n+1)=step (d n) (k n) (orbit d k p n) := rfl

theorem areaLaw (d k : Nat → R) (p : (R × R) × R × R) (n : Nat) :
    area (orbit d k p n)=denom d n*denom d n*area p := by
  induction n with
  | zero => rw [orbit,denom,one_mul,one_mul]
  | succ n ih =>
    rw [advance,step,torqueBalance,ih,denom]
    have z (x : R × R) : cross x (0,0)=0 := by
      change x.1*0-x.2*0=0
      rw [mul_zero,mul_zero,sub_self]
    rw [z,mul_zero,add_zero]
    have e (a b c : R) : a*a*(b*b*c)=a*b*(a*b)*c := Scalar.check (prod (prod (atom a) (atom a)) (prod (prod (atom b) (atom b)) (atom c))) (prod (prod (prod (atom a) (atom b)) (prod (atom a) (atom b))) (atom c)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
    exact e _ _ _

def admissible (g scale d k r : R) (b : R × R) :=
  r*r=dot b b ∧ k*r*r*r=d*g*scale*scale*scale

def squareStart : (Int × Int) × Int × Int := ((1,0),(0,1))
def fixed (x : Int) := fun (_ : Nat) => x
def squareOrbit (n : Nat) := orbit (fixed 1) (fixed 2) squareStart n

theorem quarter (p : (R × R) × R × R) :
    step 1 (1+1) p = (p.2,(-p.1.1,-p.1.2)) := by
  have q (x y : R) : coord 1 (1+1) x y 0 = -x := Scalar.check (plus (minus (prod (atom (1:R)) (plus (atom y) (atom y))) (plus (prod (atom (1:R)) (atom x)) (prod (plus (atom (1:R)) (atom (1:R))) (atom y)))) (atom (0:R))) (flip (atom x)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  unfold step move times
  rw [q,q,one_mul,one_mul]

theorem unitRadius (n : Nat) :
    dot (squareOrbit n).1 (squareOrbit n).1=1 ∧ dot (squareOrbit n).2 (squareOrbit n).2=1 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have e : squareOrbit (n+1)=step 1 (1+1) (squareOrbit n) := rfl
    rw [e,quarter]
    refine ⟨ih.right,?_⟩
    change (-(squareOrbit n).1.1)*(-(squareOrbit n).1.1)+
      (-(squareOrbit n).1.2)*(-(squareOrbit n).1.2)=1
    rw [neg_mul,mul_neg,neg_neg,neg_mul,mul_neg,neg_neg]
    exact ih.left

theorem squareKepler (n : Nat) :
    admissible 2 (denom (fixed 1) n) 1 2 1 (squareOrbit n).2 := by
  have e : denom (fixed 1) n=1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [denom,ih,mul_one]; rfl
  rw [e]
  exact ⟨(unitRadius n).right.symm,rfl⟩

theorem orbitWitness : squareOrbit 1=((0,1),(-1,0)) ∧ squareOrbit 4=squareStart ∧
    area squareStart=1 := ⟨rfl,rfl,rfl⟩

end Kepler

namespace Kepler
open Scalar Scalar.CRing
variable {R : Type} [CRing R]

def centered (d a b c : R) := c+d*a-d*(b+b)

theorem clear (d k r a b : R) :
    r*(r*(r*centered d a b (coord d k a b 0))) = -(k*r*r*r)*b :=
  Scalar.check (prod (atom r) (prod (atom r) (prod (atom r) (minus (plus (plus (minus (prod (atom d) (plus (atom b) (atom b))) (plus (prod (atom d) (atom a)) (prod (atom k) (atom b)))) (atom (0:R))) (prod (atom d) (atom a))) (prod (atom d) (plus (atom b) (atom b))))))) (prod (flip (prod (prod (prod (atom k) (atom r)) (atom r)) (atom r))) (atom b)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

def law (d r m : R) (a b c : R × R) :=
  r*(r*(r*centered d a.1 b.1 c.1))=(-m)*b.1 ∧
  r*(r*(r*centered d a.2 b.2 c.2))=(-m)*b.2

theorem forceAt (d k : Nat → R) (p : (R × R) × R × R) (n : Nat) (r m : R)
    (radial : k n*r*r*r=m) :
    law (d n) r m (orbit d k p n).1 (orbit d k p n).2 (orbit d k p (n+1)).2 := by
  rw [advance,← radial]
  exact ⟨clear _ _ _ _ _,clear _ _ _ _ _⟩

def carryWord (d b : UInt8) : UInt16 := d.toUInt16*b.toUInt16
def forceWord (d k a b : UInt8) : UInt32 :=
  d.toUInt32*a.toUInt32+k.toUInt32*b.toUInt32
def radialWord (k r : UInt8) : UInt32 :=
  k.toUInt32*r.toUInt32*r.toUInt32*r.toUInt32

theorem carryRule (d b : UInt8) : carryWord d b=d.toUInt16*b.toUInt16 := rfl
theorem forceRule (d k a b : UInt8) :
    forceWord d k a b=d.toUInt32*a.toUInt32+k.toUInt32*b.toUInt32 := rfl
theorem radialRule (k r : UInt8) :
    radialWord k r=k.toUInt32*r.toUInt32*r.toUInt32*r.toUInt32 := rfl

theorem carryExact (d b : UInt8) :
    (carryWord d b).toUInt32.toNat=d.toNat*b.toNat := by
  rw [carryRule]
  have h := Nat.mul_le_mul (Reading.byte d).right (Reading.byte b).right
  exact Reading.noWrap (Nat.lt_of_le_of_lt h (by decide : 255*255<65536))

theorem forceExact (d k a b : UInt8) :
    (forceWord d k a b).toNat=d.toNat*a.toNat+k.toNat*b.toNat := by
  rw [forceRule]
  exact (Reading.sum (Reading.times (Reading.byte d) (Reading.byte a) (by decide))
    (Reading.times (Reading.byte k) (Reading.byte b) (by decide)) (by decide)).left

theorem radialExact (k r : UInt8) :
    (radialWord k r).toNat=k.toNat*r.toNat*r.toNat*r.toNat := by
  rw [radialRule]
  have a := Reading.byte r
  have b := Reading.times (Reading.byte k) a (by decide)
  exact (Reading.times (Reading.times b a (by decide)) a (by decide)).left

def field (u : UInt8) := Int.ofNat u.toNat
def values (u : Nat → UInt8) (n : Nat) := field (u n)
def carry (d : UInt8) (x : Int) := Digits.signed (fun b => (carryWord d b).toUInt32) x
def update (d k : UInt8) (x y : Int) :=
  carry d (y+y) - Digits.two (forceWord d k) x y
def machine (d k : UInt8) (p : (Int × Int) × Int × Int) :=
  ((carry d p.2.1,carry d p.2.2),(update d k p.1.1 p.2.1,update d k p.1.2 p.2.2))
def words (d k : Nat → UInt8) (p : (Int × Int) × Int × Int) : Nat → (Int × Int) × Int × Int
  | 0 => p
  | n+1 => machine (d n) (k n) (words d k p n)
def divider (d : Nat → UInt8) : Nat → Int
  | 0 => 1
  | n+1 => carry (d n) (divider d n)

theorem exactCarry (d : UInt8) (x : Int) : carry d x=field d*x :=
  Digits.times (carryExact d) x

theorem exactUpdate (d k : UInt8) (x y : Int) :
    update d k x y=coord (field d) (field k) x y 0 := by
  rw [update,exactCarry,Digits.twoExact (forceExact d k),coord,add_zero]
  rfl

theorem exactMachine (d k : UInt8) (p : (Int × Int) × Int × Int) :
    machine d k p=step (field d) (field k) p := by
  rw [machine,exactCarry,exactCarry,exactUpdate,exactUpdate]; rfl

theorem exactWords (d k : Nat → UInt8) (p : (Int × Int) × Int × Int) (n : Nat) :
    words d k p n=orbit (values d) (values k) p n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [words,exactMachine,ih,advance]; rfl

theorem exactDivisor (d : Nat → UInt8) (n : Nat) :
    divider d n=denom (values d) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [divider,exactCarry,ih,denom]; rfl

theorem readArea (d k : Nat → UInt8) (p : (Int × Int) × Int × Int) (n : Nat) :
    area (words d k p n)=divider d n*divider d n*area p := by
  rw [exactWords,exactDivisor]
  exact areaLaw _ _ _ _

theorem readKepler (d k : Nat → UInt8) (p : (Int × Int) × Int × Int)
    (n : Nat) (r : UInt8) (g : Int)
    (length : field r*field r=dot (words d k p n).2 (words d k p n).2)
    (force : Int.ofNat (radialWord (k n) r).toNat=
      field (d n)*g*divider d n*divider d n*divider d n) :
    let m := field (d n)*g*divider d n*divider d n*divider d n
    admissible g (divider d n) (field (d n)) (field (k n)) (field r) (words d k p n).2 ∧
    law (field (d n)) (field r) m (words d k p n).1 (words d k p n).2 (words d k p (n+1)).2 := by
  rw [radialExact] at force
  refine ⟨⟨length,force⟩,?_⟩
  rw [exactWords,exactWords]
  exact forceAt (values d) (values k) p n (field r) _ force

theorem readSquare (n : Nat) :
    admissible 2 (divider (fun _ => 1) n) 1 2 1
      (words (fun _ => 1) (fun _ => 2) squareStart n).2 := by
  rw [exactWords,exactDivisor]
  exact squareKepler n

end Kepler
