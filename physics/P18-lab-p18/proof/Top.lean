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

namespace Top
open Scalar Scalar.CRing
variable {R : Type} [CRing R]

def norm (u v : R) := u*u+v*v
def cosine (u v : R) := u*u-v*v
def sine (u v : R) := u*v+u*v
def act (a b d : R) (p : R × R × R) :=
  (a*p.1-b*p.2.1,a*p.2.1+b*p.1,d*p.2.2)
def spin (u v : R) := act (cosine u v) (sine u v) (norm u v)
def dot (p q : R × R × R) := p.1*q.1+p.2.1*q.2.1+p.2.2*q.2.2
def twist (p q : R × R × R) := p.1*q.2.1-p.2.1*q.1
def volume (p q r : R × R × R) := twist p q*r.2.2+twist q r*p.2.2+twist r p*q.2.2
def casimir (p : R × R × R) := dot p p
def kinetic (a c : R) (p : R × R × R) :=
  a*(p.1*p.1+p.2.1*p.2.1)+c*(p.2.2*p.2.2)

/-- The Hamilton product of two quaternions, scalar coordinate first. -/
def multiply (p q : R × R × R × R) :=
  let (a,b,c,d) := p
  let (w,x,y,z) := q
  (a*w-b*x-c*y-d*z,a*x+b*w+c*z-d*y,a*y-b*z+c*w+d*x,a*z+b*y-c*x+d*w)
def pureVector (p : R × R × R) := ((0:R),p)
def axis (u v : R) := (u,(0:R),(0:R),v)

theorem leftProduct (u v x y z : R) :
    multiply (axis u v) (pureVector (x,y,z))=
    (-(v*z),u*x-v*y,u*y+v*x,u*z) := by
  apply Prod.ext
  · exact Scalar.check (minus (minus (minus (prod (atom u) (atom (0:R))) (prod (atom (0:R)) (atom x))) (prod (atom (0:R)) (atom y))) (prod (atom v) (atom z))) (flip (prod (atom v) (atom z))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · apply Prod.ext
    · exact Scalar.check (minus (plus (plus (prod (atom u) (atom x)) (prod (atom (0:R)) (atom (0:R)))) (prod (atom (0:R)) (atom z))) (prod (atom v) (atom y))) (minus (prod (atom u) (atom x)) (prod (atom v) (atom y))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
    · apply Prod.ext
      · exact Scalar.check (plus (plus (minus (prod (atom u) (atom y)) (prod (atom (0:R)) (atom z))) (prod (atom (0:R)) (atom (0:R)))) (prod (atom v) (atom x))) (plus (prod (atom u) (atom y)) (prod (atom v) (atom x))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
      · exact Scalar.check (plus (minus (plus (prod (atom u) (atom z)) (prod (atom (0:R)) (atom y))) (prod (atom (0:R)) (atom x))) (prod (atom v) (atom (0:R)))) (prod (atom u) (atom z)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem quaternion (u v : R) (p : R × R × R) :
    multiply (multiply (axis u v) (pureVector p)) (axis u (-v))=pureVector (spin u v p) := by
  obtain ⟨x,y,z⟩ := p
  rw [leftProduct]
  apply Prod.ext
  · exact Scalar.check (minus (minus (minus (prod (flip (prod (atom v) (atom z))) (atom u)) (prod (minus (prod (atom u) (atom x)) (prod (atom v) (atom y))) (atom (0:R)))) (prod (plus (prod (atom u) (atom y)) (prod (atom v) (atom x))) (atom (0:R)))) (prod (prod (atom u) (atom z)) (flip (atom v)))) (atom (0:R)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · apply Prod.ext
    · exact Scalar.check (minus (plus (plus (prod (flip (prod (atom v) (atom z))) (atom (0:R))) (prod (minus (prod (atom u) (atom x)) (prod (atom v) (atom y))) (atom u))) (prod (plus (prod (atom u) (atom y)) (prod (atom v) (atom x))) (flip (atom v)))) (prod (prod (atom u) (atom z)) (atom (0:R)))) (minus (prod (minus (prod (atom u) (atom u)) (prod (atom v) (atom v))) (atom x)) (prod (plus (prod (atom u) (atom v)) (prod (atom u) (atom v))) (atom y))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
    · apply Prod.ext
      · exact Scalar.check (plus (plus (minus (prod (flip (prod (atom v) (atom z))) (atom (0:R))) (prod (minus (prod (atom u) (atom x)) (prod (atom v) (atom y))) (flip (atom v)))) (prod (plus (prod (atom u) (atom y)) (prod (atom v) (atom x))) (atom u))) (prod (prod (atom u) (atom z)) (atom (0:R)))) (plus (prod (minus (prod (atom u) (atom u)) (prod (atom v) (atom v))) (atom y)) (prod (plus (prod (atom u) (atom v)) (prod (atom u) (atom v))) (atom x))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
      · exact Scalar.check (plus (minus (plus (prod (flip (prod (atom v) (atom z))) (flip (atom v))) (prod (minus (prod (atom u) (atom x)) (prod (atom v) (atom y))) (atom (0:R)))) (prod (plus (prod (atom u) (atom y)) (prod (atom v) (atom x))) (atom (0:R)))) (prod (prod (atom u) (atom z)) (atom u))) (prod (plus (prod (atom u) (atom u)) (prod (atom v) (atom v))) (atom z)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem pythagoras (u v : R) :
    cosine u v*cosine u v+sine u v*sine u v=norm u v*norm u v :=
  Scalar.check (plus (prod (minus (prod (atom u) (atom u)) (prod (atom v) (atom v))) (minus (prod (atom u) (atom u)) (prod (atom v) (atom v)))) (prod (plus (prod (atom u) (atom v)) (prod (atom u) (atom v))) (plus (prod (atom u) (atom v)) (prod (atom u) (atom v))))) (prod (plus (prod (atom u) (atom u)) (prod (atom v) (atom v))) (plus (prod (atom u) (atom u)) (prod (atom v) (atom v)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

/-- Cayley step of the two transverse Euler equations. -/
def midpoint (u v : R) (p q : R × R × R) :=
  u*(q.1-norm u v*p.1)=(-v)*(q.2.1+norm u v*p.2.1) ∧
  u*(q.2.1-norm u v*p.2.1)=v*(q.1+norm u v*p.1) ∧ q.2.2=norm u v*p.2.2

theorem euler (u v : R) (p : R × R × R) : midpoint u v p (spin u v p) := by
  obtain ⟨x,y,z⟩ := p
  refine ⟨?_,?_,rfl⟩
  · exact Scalar.check (prod (atom u) (minus (minus (prod (minus (prod (atom u) (atom u)) (prod (atom v) (atom v))) (atom x)) (prod (plus (prod (atom u) (atom v)) (prod (atom u) (atom v))) (atom y))) (prod (plus (prod (atom u) (atom u)) (prod (atom v) (atom v))) (atom x)))) (prod (flip (atom v)) (plus (plus (prod (minus (prod (atom u) (atom u)) (prod (atom v) (atom v))) (atom y)) (prod (plus (prod (atom u) (atom v)) (prod (atom u) (atom v))) (atom x))) (prod (plus (prod (atom u) (atom u)) (prod (atom v) (atom v))) (atom y)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · exact Scalar.check (prod (atom u) (minus (plus (prod (minus (prod (atom u) (atom u)) (prod (atom v) (atom v))) (atom y)) (prod (plus (prod (atom u) (atom v)) (prod (atom u) (atom v))) (atom x))) (prod (plus (prod (atom u) (atom u)) (prod (atom v) (atom v))) (atom y)))) (prod (atom v) (plus (minus (prod (minus (prod (atom u) (atom u)) (prod (atom v) (atom v))) (atom x)) (prod (plus (prod (atom u) (atom v)) (prod (atom u) (atom v))) (atom y))) (prod (plus (prod (atom u) (atom u)) (prod (atom v) (atom v))) (atom x)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem transverse (a b x y r s : R) :
    (a*x-b*y)*(a*r-b*s)+(a*y+b*x)*(a*s+b*r)=(a*a+b*b)*(x*r+y*s) :=
  Scalar.check (plus (prod (minus (prod (atom a) (atom x)) (prod (atom b) (atom y))) (minus (prod (atom a) (atom r)) (prod (atom b) (atom s)))) (prod (plus (prod (atom a) (atom y)) (prod (atom b) (atom x))) (plus (prod (atom a) (atom s)) (prod (atom b) (atom r))))) (prod (plus (prod (atom a) (atom a)) (prod (atom b) (atom b))) (plus (prod (atom x) (atom r)) (prod (atom y) (atom s)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem inner (a b d : R) (p q : R × R × R) (h : a*a+b*b=d*d) :
    dot (act a b d p) (act a b d q)=d*d*dot p q := by
  obtain ⟨x,y,z⟩ := p
  obtain ⟨r,s,t⟩ := q
  change (a*x-b*y)*(a*r-b*s)+(a*y+b*x)*(a*s+b*r)+d*z*(d*t)=d*d*(x*r+y*s+z*t)
  rw [transverse,h,mul_add (d*d) (x*r+y*s)]
  exact congrArg (fun w => d*d*(x*r+y*s)+w) (Scalar.check (prod (prod (atom d) (atom z)) (prod (atom d) (atom t))) (prod (prod (atom d) (atom d)) (prod (atom z) (atom t))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl))

theorem sharp (a b d : R) :
    (∀ p : R × R × R, casimir (act a b d p)=d*d*casimir p) ↔ a*a+b*b=d*d := by
  constructor
  · intro h
    have e := h (1,0,0)
    change (a*1-b*0)*(a*1-b*0)+(a*0+b*1)*(a*0+b*1)+d*0*(d*0)=d*d*(1*1+0*0+0*0) at e
    have t : a*1-b*0=a := Scalar.check (minus (prod (atom a) (atom (1:R))) (prod (atom b) (atom (0:R)))) (atom a) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
    rw [t,mul_zero,zero_add,mul_one,mul_zero,mul_zero,add_zero,
        mul_one,add_zero,add_zero,mul_one] at e
    exact e
  · intro h p
    exact inner a b d p p h

theorem planar (a b d : R) (p q : R × R × R) (h : a*a+b*b=d*d) :
    twist (act a b d p) (act a b d q)=d*d*twist p q := by
  rw [← h]
  obtain ⟨x,y,z⟩ := p
  obtain ⟨r,s,t⟩ := q
  exact Scalar.check (minus (prod (minus (prod (atom a) (atom x)) (prod (atom b) (atom y))) (plus (prod (atom a) (atom s)) (prod (atom b) (atom r)))) (prod (plus (prod (atom a) (atom y)) (prod (atom b) (atom x))) (minus (prod (atom a) (atom r)) (prod (atom b) (atom s))))) (prod (plus (prod (atom a) (atom a)) (prod (atom b) (atom b))) (minus (prod (atom x) (atom s)) (prod (atom y) (atom r)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem proper (u v : R) (p q r : R × R × R) :
    volume (spin u v p) (spin u v q) (spin u v r)=
      (norm u v*norm u v*norm u v)*volume p q r := by
  have e (x y : R × R × R) := planar _ _ _ x y (pythagoras u v)
  unfold volume spin
  rw [e,e,e]
  have z (d x a y b w c : R) :
      d*d*x*(d*a)+d*d*y*(d*b)+d*d*w*(d*c)=d*d*d*(x*a+y*b+w*c) :=
    Scalar.check (plus (plus (prod (prod (prod (atom d) (atom d)) (atom x)) (prod (atom d) (atom a))) (prod (prod (prod (atom d) (atom d)) (atom y)) (prod (atom d) (atom b)))) (prod (prod (prod (atom d) (atom d)) (atom w)) (prod (atom d) (atom c)))) (prod (prod (prod (atom d) (atom d)) (atom d)) (plus (plus (prod (atom x) (atom a)) (prod (atom y) (atom b))) (prod (atom w) (atom c)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  exact z (norm u v) (twist p q) r.2.2 (twist q r) p.2.2 (twist r p) q.2.2

theorem energy (u v i j : R) (p : R × R × R) :
    kinetic i j (spin u v p)=norm u v*norm u v*kinetic i j p := by
  obtain ⟨x,y,z⟩ := p
  have e (a b d : R) (h : a*a+b*b=d*d) :
      i*((a*x-b*y)*(a*x-b*y)+(a*y+b*x)*(a*y+b*x))+j*(d*z*(d*z)) =
      d*d*(i*(x*x+y*y)+j*(z*z)) := by
    rw [transverse,h]
    exact Scalar.check (plus (prod (atom i) (prod (prod (atom d) (atom d)) (plus (prod (atom x) (atom x)) (prod (atom y) (atom y))))) (prod (atom j) (prod (prod (atom d) (atom z)) (prod (atom d) (atom z))))) (prod (prod (atom d) (atom d)) (plus (prod (atom i) (plus (prod (atom x) (atom x)) (prod (atom y) (atom y)))) (prod (atom j) (prod (atom z) (atom z))))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  exact e _ _ _ (pythagoras u v)

def path (u v : Nat → R) (p : R × R × R) : Nat → R × R × R
  | 0 => p
  | n+1 => spin (u n) (v n) (path u v p n)
def scale (u v : Nat → R) : Nat → R
  | 0 => 1
  | n+1 => norm (u n) (v n)*scale u v n

theorem advance (u v : Nat → R) (p : R × R × R) (n : Nat) :
    path u v p (n+1)=spin (u n) (v n) (path u v p n) := rfl
theorem eulerAt (u v : Nat → R) (p : R × R × R) (n : Nat) :
    midpoint (u n) (v n) (path u v p n) (path u v p (n+1)) :=
  euler _ _ _

theorem orthogonalAt (u v : Nat → R) (p q : R × R × R) (n : Nat) :
    dot (path u v p n) (path u v q n)=scale u v n*scale u v n*dot p q := by
  induction n with
  | zero => rw [scale,path,path,one_mul,one_mul]
  | succ n ih =>
    rw [advance,advance,spin,inner _ _ _ _ _ (pythagoras _ _),ih,scale]
    have e (a b c : R) : a*a*(b*b*c)=a*b*(a*b)*c := Scalar.check (prod (prod (atom a) (atom a)) (prod (prod (atom b) (atom b)) (atom c))) (prod (prod (prod (atom a) (atom b)) (prod (atom a) (atom b))) (atom c)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
    exact e _ _ _

theorem orientationAt (u v : Nat → R) (p q r : R × R × R) (n : Nat) :
    volume (path u v p n) (path u v q n) (path u v r n)=
    scale u v n*scale u v n*scale u v n*volume p q r := by
  induction n with
  | zero => rw [scale,path,path,path,one_mul,one_mul,one_mul]
  | succ n ih =>
    rw [advance,advance,advance,proper,ih,scale]
    have e (a b c : R) : a*a*a*(b*b*b*c)=a*b*(a*b)*(a*b)*c :=
      Scalar.check (prod (prod (prod (atom a) (atom a)) (atom a)) (prod (prod (prod (atom b) (atom b)) (atom b)) (atom c))) (prod (prod (prod (prod (atom a) (atom b)) (prod (atom a) (atom b))) (prod (atom a) (atom b))) (atom c)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
    exact e _ _ _

theorem casimirAt (u v : Nat → R) (p : R × R × R) (n : Nat) :
    casimir (path u v p n)=scale u v n*scale u v n*casimir p := orthogonalAt u v p p n

theorem energyAt (u v : Nat → R) (i j : R) (p : R × R × R) (n : Nat) :
    kinetic i j (path u v p n)=scale u v n*scale u v n*kinetic i j p := by
  induction n with
  | zero => rw [scale,path,one_mul,one_mul]
  | succ n ih =>
    rw [advance,energy,ih,scale]
    have e (a b c : R) : a*a*(b*b*c)=a*b*(a*b)*c := Scalar.check (prod (prod (atom a) (atom a)) (prod (prod (atom b) (atom b)) (atom c))) (prod (prod (prod (atom a) (atom b)) (prod (atom a) (atom b))) (atom c)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
    exact e _ _ _

end Top

namespace Top
open Scalar Scalar.CRing
def diagonalWord (u x : UInt8) : UInt32 :=
  u.toUInt32*u.toUInt32*x.toUInt32
def couplingWord (u v x : UInt8) : UInt32 :=
  (u.toUInt32+u.toUInt32)*v.toUInt32*x.toUInt32
def axisWord (u v x : UInt8) : UInt32 :=
  (u.toUInt32*u.toUInt32+v.toUInt32*v.toUInt32)*x.toUInt32

theorem diagonalRule (u x : UInt8) :
    diagonalWord u x=u.toUInt32*u.toUInt32*x.toUInt32 := rfl
theorem couplingRule (u v x : UInt8) :
    couplingWord u v x=(u.toUInt32+u.toUInt32)*v.toUInt32*x.toUInt32 := rfl
theorem axisRule (u v x : UInt8) :
    axisWord u v x=(u.toUInt32*u.toUInt32+v.toUInt32*v.toUInt32)*x.toUInt32 := rfl

theorem diagonalExact (u x : UInt8) :
    (diagonalWord u x).toNat=u.toNat*u.toNat*x.toNat := by
  rw [diagonalRule]
  have a := Reading.byte u
  exact (Reading.times (Reading.times a a (by decide)) (Reading.byte x) (by decide)).left

theorem couplingExact (u v x : UInt8) :
    (couplingWord u v x).toNat=(u.toNat*v.toNat+u.toNat*v.toNat)*x.toNat := by
  rw [couplingRule,← nRightDistrib]
  have a := Reading.byte u
  exact (Reading.times (Reading.times (Reading.sum a a (by decide)) (Reading.byte v)
    (by decide)) (Reading.byte x) (by decide)).left

theorem axisExact (u v x : UInt8) :
    (axisWord u v x).toNat=(u.toNat*u.toNat+v.toNat*v.toNat)*x.toNat := by
  rw [axisRule]
  have a := Reading.byte u
  have b := Reading.byte v
  exact (Reading.times (Reading.sum (Reading.times a a (by decide))
    (Reading.times b b (by decide)) (by decide)) (Reading.byte x) (by decide)).left

def field (u : UInt8) := Int.ofNat u.toNat
def directed (v : UInt8) (b : Bool) := if b then field v else -field v
def values (u : Nat → UInt8) (n : Nat) := field (u n)
def turns (v : Nat → UInt8) (b : Nat → Bool) (n : Nat) := directed (v n) (b n)
def diag (u v : UInt8) (x : Int) :=
  Digits.signed (diagonalWord u) x - Digits.signed (diagonalWord v) x
def tilt (u v : UInt8) (b : Bool) (x : Int) :=
  let a := Digits.signed (couplingWord u v) x
  if b then a else -a
def axial (u v : UInt8) (x : Int) := Digits.signed (axisWord u v) x
def machine (u v : UInt8) (b : Bool) (p : Int × Int × Int) :=
  (diag u v p.1-tilt u v b p.2.1,diag u v p.2.1+tilt u v b p.1,axial u v p.2.2)
def words (u v : Nat → UInt8) (s : Nat → Bool) (p : Int × Int × Int) : Nat → Int × Int × Int
  | 0 => p
  | n+1 => machine (u n) (v n) (s n) (words u v s p n)
def weight (u v : Nat → UInt8) : Nat → Int
  | 0 => 1
  | n+1 => axial (u n) (v n) (weight u v n)

theorem signedSquare (v : UInt8) (b : Bool) :
    directed v b*directed v b=field v*field v := by
  cases b with
  | true => rfl
  | false =>
    change (-field v)*(-field v)=_
    rw [neg_mul,mul_neg,neg_neg]

theorem exactDiag (u v : UInt8) (b : Bool) (x : Int) :
    diag u v x=cosine (field u) (directed v b)*x := by
  rw [diag,Digits.times (diagonalExact u),Digits.times (diagonalExact v),
    cosine,signedSquare,sub_eq,sub_eq,add_mul,neg_mul]
  rfl

theorem exactTilt (u v : UInt8) (b : Bool) (x : Int) :
    tilt u v b x=sine (field u) (directed v b)*x := by
  unfold tilt
  rw [Digits.times (couplingExact u v)]
  cases b with
  | true => rfl
  | false =>
    change -((field u*field v+field u*field v)*x)=(field u*(-field v)+field u*(-field v))*x
    rw [mul_neg,← neg_add,neg_mul]

theorem exactAxis (u v : UInt8) (b : Bool) (x : Int) :
    axial u v x=norm (field u) (directed v b)*x := by
  rw [axial,Digits.times (axisExact u v),norm,signedSquare]
  rfl

theorem machineExact (u v : UInt8) (b : Bool) (p : Int × Int × Int) :
    machine u v b p=spin (field u) (directed v b) p := by
  rw [machine,exactDiag _ _ b,exactTilt,exactDiag _ _ b,exactTilt,exactAxis _ _ b]; rfl

theorem wordsExact (u v : Nat → UInt8) (s : Nat → Bool) (p : Int × Int × Int) (n : Nat) :
    words u v s p n = path (values u) (turns v s) p n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [words,machineExact,ih,advance]; rfl

theorem weightExact (u v : Nat → UInt8) (s : Nat → Bool) (n : Nat) :
    weight u v n = scale (values u) (turns v s) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [weight,exactAxis _ _ (s n),ih,scale]; rfl

theorem readEuler (u v : Nat → UInt8) (s : Nat → Bool) (p : Int × Int × Int) (n : Nat) :
    midpoint (values u n) (turns v s n) (words u v s p n) (words u v s p (n+1)) := by
  rw [wordsExact,wordsExact]
  exact eulerAt _ _ _ _

theorem readInner (u v : Nat → UInt8) (s : Nat → Bool) (p q : Int × Int × Int) (n : Nat) :
    dot (words u v s p n) (words u v s q n)=weight u v n*weight u v n*dot p q := by
  rw [wordsExact,wordsExact,weightExact u v s]
  exact orthogonalAt _ _ _ _ _

theorem readVolume (u v : Nat → UInt8) (s : Nat → Bool) (p q r : Int × Int × Int) (n : Nat) :
    volume (words u v s p n) (words u v s q n) (words u v s r n)=
    weight u v n*weight u v n*weight u v n*volume p q r := by
  rw [wordsExact,wordsExact,wordsExact,weightExact u v s]
  exact orientationAt _ _ _ _ _ _

theorem readCasimir (u v : Nat → UInt8) (s : Nat → Bool) (p : Int × Int × Int) (n : Nat) :
    casimir (words u v s p n)=weight u v n*weight u v n*casimir p := by
  rw [wordsExact,weightExact u v s]
  exact casimirAt _ _ _ _

theorem readEnergy (u v : Nat → UInt8) (s : Nat → Bool) (i j : Int)
    (p : Int × Int × Int) (n : Nat) :
    kinetic i j (words u v s p n)=weight u v n*weight u v n*kinetic i j p := by
  rw [wordsExact,weightExact u v s]
  exact energyAt _ _ _ _ _ _

theorem nontrivial :
    words (fun _ => 1) (fun _ => 1) (fun _ => true) (1,0,1) 1=(0,2,2) ∧
    words (fun _ => 1) (fun _ => 1) (fun _ => true) (1,0,1) 4=(16,0,16) ∧
    machine 2 1 false (5,0,3)=(15,-20,15) := ⟨rfl,rfl,rfl⟩
end Top

namespace Top
open Scalar Scalar.CRing
variable {R : Type} [CRing R]
theorem conjugate (u v : R) :
    multiply (axis u v) (axis u (-v))=(norm u v,(0:R),(0:R),(0:R)) := by
  apply Prod.ext
  · exact Scalar.check (minus (minus (minus (prod (atom u) (atom u)) (prod (atom (0:R)) (atom (0:R)))) (prod (atom (0:R)) (atom (0:R)))) (prod (atom v) (flip (atom v)))) (plus (prod (atom u) (atom u)) (prod (atom v) (atom v))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · apply Prod.ext
    · exact Scalar.check (minus (plus (plus (prod (atom u) (atom (0:R))) (prod (atom (0:R)) (atom u))) (prod (atom (0:R)) (flip (atom v)))) (prod (atom v) (atom (0:R)))) (atom (0:R)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
    · apply Prod.ext
      · exact Scalar.check (plus (plus (minus (prod (atom u) (atom (0:R))) (prod (atom (0:R)) (flip (atom v)))) (prod (atom (0:R)) (atom u))) (prod (atom v) (atom (0:R)))) (atom (0:R)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
      · exact Scalar.check (plus (minus (plus (prod (atom u) (flip (atom v))) (prod (atom (0:R)) (atom (0:R)))) (prod (atom (0:R)) (atom (0:R)))) (prod (atom v) (atom u))) (atom (0:R)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem quaternionAt (u v : Nat → R) (p : R × R × R) (n : Nat) :
    multiply (multiply (axis (u n) (v n)) (pureVector (path u v p n)))
      (axis (u n) (-v n))=pureVector (path u v p (n+1)) :=
  quaternion _ _ _

theorem readQuaternion (u v : Nat → UInt8) (s : Nat → Bool) (p : Int × Int × Int) (n : Nat) :
    multiply (multiply (axis (values u n) (turns v s n)) (pureVector (words u v s p n)))
      (axis (values u n) (-(turns v s n)))=pureVector (words u v s p (n+1)) := by
  rw [wordsExact,wordsExact]
  exact quaternionAt _ _ _ _
end Top
