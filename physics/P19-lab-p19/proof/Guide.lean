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

namespace Guide
open Scalar Scalar.CRing
variable {R : Type} [CRing R]
abbrev V (R : Type) := R × R
abbrev State (R : Type) := V R × V R × R

def plusV (p q : V R) := (p.1+q.1,p.2+q.2)
def minusV (p q : V R) := (p.1-q.1,p.2-q.2)
def times (d : R) (p : V R) := (d*p.1,d*p.2)
def normal (a b : R) (p : V R) := a*p.1+b*p.2
def mass (a b : R) := a*a+b*b
def square (p : V R) := p.1*p.1+p.2*p.2

/-- Subtract the normal component in homogeneous coordinates. -/
def project (a b c : R) (p : V R) :=
  let r := normal a b p-c
  minusV (times (mass a b) p) (times r (a,b))

theorem resolve (a b c : R) (p : V R) :
    project a b c p =
    (b*b*p.1+a*c-a*b*p.2,a*a*p.2+b*c-a*b*p.1) := by
  obtain ⟨x,y⟩ := p
  apply Prod.ext
  · exact Scalar.check (minus (prod (plus (prod (atom a) (atom a)) (prod (atom b) (atom b))) (atom x)) (prod (minus (plus (prod (atom a) (atom x)) (prod (atom b) (atom y))) (atom c)) (atom a))) (minus (plus (prod (prod (atom b) (atom b)) (atom x)) (prod (atom a) (atom c))) (prod (prod (atom a) (atom b)) (atom y))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · exact Scalar.check (minus (prod (plus (prod (atom a) (atom a)) (prod (atom b) (atom b))) (atom y)) (prod (minus (plus (prod (atom a) (atom x)) (prod (atom b) (atom y))) (atom c)) (atom b))) (minus (plus (prod (prod (atom a) (atom a)) (atom y)) (prod (atom b) (atom c))) (prod (prod (atom a) (atom b)) (atom x))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem feasible (a b c : R) (p : V R) :
    normal a b (project a b c p)=mass a b*c := by
  rw [resolve]
  obtain ⟨x,y⟩ := p
  exact Scalar.check (plus (prod (atom a) (minus (plus (prod (prod (atom b) (atom b)) (atom x)) (prod (atom a) (atom c))) (prod (prod (atom a) (atom b)) (atom y)))) (prod (atom b) (minus (plus (prod (prod (atom a) (atom a)) (atom y)) (prod (atom b) (atom c))) (prod (prod (atom a) (atom b)) (atom x))))) (prod (plus (prod (atom a) (atom a)) (prod (atom b) (atom b))) (atom c)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem fixes (a b c : R) (p : V R) (h : normal a b p=c) :
    project a b c p=times (mass a b) p := by
  unfold project
  dsimp only
  rw [h,sub_self]
  have e (x y : R) : x-0*y=x := Scalar.check (minus (atom x) (prod (atom (0:R)) (atom y))) (atom x) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  unfold minusV times
  dsimp only
  rw [e,e]

theorem criterion (a b c : R) (p : V R)
    (regular : ∀ x y, mass a b*x=mass a b*y → x=y) :
    project a b c p=times (mass a b) p ↔ normal a b p=c := by
  constructor
  · intro h
    apply regular
    rw [← feasible a b c p,h]
    have e (d x y : R) : d*(a*x+b*y)=a*(d*x)+b*(d*y) :=
      Scalar.check (prod (atom d) (plus (prod (atom a) (atom x)) (prod (atom b) (atom y)))) (plus (prod (atom a) (prod (atom d) (atom x))) (prod (atom b) (prod (atom d) (atom y)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
    exact e _ _ _
  · exact fixes _ _ _ _

theorem repeated (a b c : R) (p : V R) :
    project a b (mass a b*c) (project a b c p)=times (mass a b) (project a b c p) :=
  fixes a b _ _ (feasible a b c p)

theorem shifted (a b c : R) (p q : V R) :
    project a b c (plusV p q)=plusV (project a b c p) (project a b 0 q) := by
  rw [resolve,resolve,resolve]
  obtain ⟨x,y⟩ := p
  obtain ⟨s,t⟩ := q
  apply Prod.ext
  · exact Scalar.check (minus (plus (prod (prod (atom b) (atom b)) (plus (atom x) (atom s))) (prod (atom a) (atom c))) (prod (prod (atom a) (atom b)) (plus (atom y) (atom t)))) (plus (minus (plus (prod (prod (atom b) (atom b)) (atom x)) (prod (atom a) (atom c))) (prod (prod (atom a) (atom b)) (atom y))) (minus (plus (prod (prod (atom b) (atom b)) (atom s)) (prod (atom a) (atom (0:R)))) (prod (prod (atom a) (atom b)) (atom t)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · exact Scalar.check (minus (plus (prod (prod (atom a) (atom a)) (plus (atom y) (atom t))) (prod (atom b) (atom c))) (prod (prod (atom a) (atom b)) (plus (atom x) (atom s)))) (plus (minus (plus (prod (prod (atom a) (atom a)) (atom y)) (prod (atom b) (atom c))) (prod (prod (atom a) (atom b)) (atom x))) (minus (plus (prod (prod (atom a) (atom a)) (atom t)) (prod (atom b) (atom (0:R)))) (prod (prod (atom a) (atom b)) (atom s)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem pythagoras (a b : R) (p : V R) :
    square (project a b 0 p)+mass a b*(normal a b p*normal a b p)=
    mass a b*mass a b*square p := by
  obtain ⟨x,y⟩ := p
  have law (d r : R) :
      (d*x-r*a)*(d*x-r*a)+(d*y-r*b)*(d*y-r*b)+d*(r*r) =
      d*d*(x*x+y*y)+(a*a+b*b)*(r*r)+d*(r*r)-d*r*((a*x+b*y)+(a*x+b*y)) :=
    Scalar.check (plus (plus (prod (minus (prod (atom d) (atom x)) (prod (atom r) (atom a))) (minus (prod (atom d) (atom x)) (prod (atom r) (atom a)))) (prod (minus (prod (atom d) (atom y)) (prod (atom r) (atom b))) (minus (prod (atom d) (atom y)) (prod (atom r) (atom b))))) (prod (atom d) (prod (atom r) (atom r)))) (minus (plus (plus (prod (prod (atom d) (atom d)) (plus (prod (atom x) (atom x)) (prod (atom y) (atom y)))) (prod (plus (prod (atom a) (atom a)) (prod (atom b) (atom b))) (prod (atom r) (atom r)))) (prod (atom d) (prod (atom r) (atom r)))) (prod (prod (atom d) (atom r)) (plus (plus (prod (atom a) (atom x)) (prod (atom b) (atom y))) (plus (prod (atom a) (atom x)) (prod (atom b) (atom y)))))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  have e (z d r : R) : z+d*(r*r)+d*(r*r)-d*r*(r+r)=z :=
    Scalar.check (minus (plus (plus (atom z) (prod (atom d) (prod (atom r) (atom r)))) (prod (atom d) (prod (atom r) (atom r)))) (prod (prod (atom d) (atom r)) (plus (atom r) (atom r)))) (atom z) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  have z (r : R) : r-0=r := Scalar.check (minus (atom r) (atom (0:R))) (atom r) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  unfold project
  dsimp only
  rw [z]
  exact (law (a*a+b*b) (a*x+b*y)).trans (e _ _ _)

theorem closest (a b c : R) (p q : V R) (h : normal a b q=c) :
    square (minusV (project a b c p) (times (mass a b) q))+
      mass a b*((normal a b p-c)*(normal a b p-c))=
      mass a b*mass a b*square (minusV p q) := by
  have congruent : plusV q (minusV p q)=p := by
    have e (x y : R) : y+(x-y)=x := Scalar.check (plus (atom y) (minus (atom x) (atom y))) (atom x) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
    apply Prod.ext
    · exact e _ _
    · exact e _ _
  have sub : minusV (project a b c p) (times (mass a b) q)=
      project a b 0 (minusV p q) := by
    have l := shifted a b c q (minusV p q)
    rw [congruent,fixes _ _ _ _ h] at l
    rw [l]
    have e (x y : R) : x+y-x=y := Scalar.check (minus (plus (atom x) (atom y)) (atom x)) (atom y) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
    apply Prod.ext
    · exact e _ _
    · exact e _ _
  have diff : normal a b p-c = normal a b (minusV p q) := by
    rw [← h]
    obtain ⟨x,y⟩ := p
    obtain ⟨s,t⟩ := q
    exact Scalar.check (minus (plus (prod (atom a) (atom x)) (prod (atom b) (atom y))) (plus (prod (atom a) (atom s)) (prod (atom b) (atom t)))) (plus (prod (atom a) (minus (atom x) (atom s))) (prod (atom b) (minus (atom y) (atom t)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  rw [sub,diff]
  exact pythagoras _ _ _

def advance (a b : R) (s : State R) (input : V R) : State R :=
  let v := plusV s.2.1 input
  (project a b s.2.2 (plusV s.1 v),project a b 0 v,mass a b*s.2.2)

def valid (a b : R) (s : State R) :=
  normal a b s.1=s.2.2 ∧ normal a b s.2.1=0

theorem settle (a b : R) (s : State R) (input : V R) :
    valid a b (advance a b s input) := by
  refine ⟨feasible _ _ _ _,?_⟩
  exact (feasible a b 0 (plusV s.2.1 input)).trans (mul_zero _)

theorem drift (a b : R) (s : State R) (input : V R) (h : valid a b s) :
    (advance a b s input).1 = plusV (times (mass a b) s.1) (advance a b s input).2.1 := by
  unfold advance
  dsimp only
  rw [shifted,fixes _ _ _ _ h.left]

def path (a b : R) (s : State R) (f : Nat → V R) : Nat → State R
  | 0 => s
  | n+1 => advance a b (path a b s f n) (f n)

theorem go (a b : R) (s : State R) (f : Nat → V R) (n : Nat) :
    path a b s f (n+1)=advance a b (path a b s f n) (f n) := rfl

theorem allValid (a b : R) (s : State R) (f : Nat → V R) (n : Nat) :
    valid a b (path a b s f (n+1)) := settle _ _ _ _

theorem consistent (a b : R) (s : State R) (f : Nat → V R) (n : Nat) :
    (path a b s f (n+2)).1 =
    plusV (times (mass a b) (path a b s f (n+1)).1) (path a b s f (n+2)).2.1 :=
  drift _ _ _ _ (allValid _ _ _ _ _)

def work (p f : V R) :=
  let t := p.1*f.1+p.2*f.2
  t+t+square f

theorem supply (p f : V R) : square (plusV p f) = square p + work p f := by
  obtain ⟨x,y⟩ := p
  obtain ⟨r,s⟩ := f
  exact Scalar.check (plus (prod (plus (atom x) (atom r)) (plus (atom x) (atom r))) (prod (plus (atom y) (atom s)) (plus (atom y) (atom s)))) (plus (plus (prod (atom x) (atom x)) (prod (atom y) (atom y))) (plus (plus (plus (prod (atom x) (atom r)) (prod (atom y) (atom s))) (plus (prod (atom x) (atom r)) (prod (atom y) (atom s)))) (plus (prod (atom r) (atom r)) (prod (atom s) (atom s))))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

def removed (a b : R) (p f : V R) :=
  let r := normal a b (plusV p f)
  mass a b*(r*r)

def sum (d z : R) (g : Nat → R) : Nat → R
  | 0 => z
  | n+1 => d*d*sum d z g n+g n

theorem transfer (a b : R) (s : State R) (f : Nat → V R) (n : Nat) :
    square (path a b s f (n+1)).2.1 + removed a b (path a b s f n).2.1 (f n)=
    mass a b*mass a b*(square (path a b s f n).2.1+work (path a b s f n).2.1 (f n)) := by
  rw [← supply]
  exact pythagoras a b (plusV (path a b s f n).2.1 (f n))

def balance (a b : R) (s : State R) (f : Nat → V R) (p : Nat → State R) (n : Nat) :=
  square (p n).2.1 + sum (mass a b) 0 (fun j => removed a b (p j).2.1 (f j)) n =
    sum (mass a b) (square s.2.1) (fun j => mass a b*mass a b*work (p j).2.1 (f j)) n

theorem account (a b : R) (s : State R) (f : Nat → V R) (n : Nat) :
    balance a b s f (path a b s f) n := by
  unfold balance
  induction n with
  | zero => rw [path,sum,sum,add_zero]
  | succ n ih =>
    rw [sum,sum,← ih]
    have combine (v l x w r d : R) (e : v+r=d*(x+w)) :
        v+(d*l+r)=d*(x+l)+d*w := by
      have h : v+(d*l+r)=v+r+d*l := Scalar.check (plus (atom v) (plus (prod (atom d) (atom l)) (atom r))) (plus (plus (atom v) (atom r)) (prod (atom d) (atom l))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
      rw [h,e]
      exact Scalar.check (plus (prod (atom d) (plus (atom x) (atom w))) (prod (atom d) (atom l))) (plus (prod (atom d) (plus (atom x) (atom l))) (prod (atom d) (atom w))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
    exact combine _ _ _ _ _ _ (transfer a b s f n)

end Guide

namespace Guide
open Scalar Scalar.CRing
variable {R : Type} [CRing R]
def trial (s : State R) (input : V R) := plusV s.1 (plusV s.2.1 input)
def residual (a b : R) (s : State R) (input : V R) := normal a b (trial s input)-s.2.2
def optimal (a b : R) (s : State R) (input : V R) (q x : V R) :=
  square (minusV x (times (mass a b) q))+mass a b*(residual a b s input*residual a b s input)=
    mass a b*mass a b*square (minusV (trial s input) q)

theorem nearestAt (a b : R) (s : State R) (f : Nat → V R) (n : Nat) (q : V R)
    (feasiblePoint : normal a b q=(path a b s f n).2.2) :
    optimal a b (path a b s f n) (f n) q (path a b s f (n+1)).1 :=
  closest a b _ (trial (path a b s f n) (f n)) q feasiblePoint

theorem zeroSquare (v : V Int) (h : square v=0) : v=(0,0) := by
  have sq (x : Int) : ∃ k : Nat, x*x=Int.ofNat k ∧ (k=0 → x=0) := by
    cases x with
    | ofNat m =>
      refine ⟨m*m,rfl,?_⟩
      cases m with
      | zero => exact fun _ => rfl
      | succ n => exact fun e => False.elim (Nat.ne_of_gt (Nat.mul_pos (Nat.zero_lt_succ n) (Nat.zero_lt_succ n)) e)
    | negSucc n =>
      exact ⟨(n+1)*(n+1),rfl,fun e => False.elim (Nat.ne_of_gt (Nat.mul_pos (Nat.zero_lt_succ n) (Nat.zero_lt_succ n)) e)⟩
  obtain ⟨a,ea,za⟩ := sq v.1
  obtain ⟨b,eb,zb⟩ := sq v.2
  rw [square,ea,eb] at h
  have w : a+b=0 := Int.ofNat.inj h
  exact Prod.ext (za (Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right a b) (Nat.le_of_eq w))))
    (zb (Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq w))))

theorem unique (p q : V Int) :
    square (minusV p q)=0 ↔ p=q := by
  constructor
  · intro h
    have e := zeroSquare _ h
    exact Prod.ext (eq_of_sub_eq_zero (congrArg Prod.fst e))
      (eq_of_sub_eq_zero (congrArg Prod.snd e))
  · intro h
    rw [h]
    have w : minusV q q=(0,0) := Prod.ext (sub_self _) (sub_self _)
    rw [w]
    rfl

theorem sumCongr (d z : R) (g h : Nat → R) (e : ∀ j, g j=h j) (n : Nat) :
    sum d z g n=sum d z h n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum,sum,ih,e]

def blendWord (a b x c : UInt8) : UInt32 :=
  a.toUInt32*a.toUInt32*x.toUInt32+b.toUInt32*c.toUInt32
def mixedWord (a b y : UInt8) : UInt32 := a.toUInt32*b.toUInt32*y.toUInt32
def weightWord (a b c : UInt8) : UInt32 :=
  (a.toUInt32*a.toUInt32+b.toUInt32*b.toUInt32)*c.toUInt32

theorem blendRule (a b x c : UInt8) :
    blendWord a b x c=a.toUInt32*a.toUInt32*x.toUInt32+b.toUInt32*c.toUInt32 := rfl
theorem mixedRule (a b y : UInt8) : mixedWord a b y=a.toUInt32*b.toUInt32*y.toUInt32 := rfl
theorem weightRule (a b c : UInt8) :
    weightWord a b c=(a.toUInt32*a.toUInt32+b.toUInt32*b.toUInt32)*c.toUInt32 := rfl

theorem blendExact (a b x c : UInt8) :
    (blendWord a b x c).toNat=(a.toNat*a.toNat)*x.toNat+b.toNat*c.toNat := by
  rw [blendRule]
  have z := Reading.byte a
  exact (Reading.sum (Reading.times (Reading.times z z (by decide)) (Reading.byte x) (by decide))
    (Reading.times (Reading.byte b) (Reading.byte c) (by decide)) (by decide)).left

theorem mixedExact (a b y : UInt8) :
    (mixedWord a b y).toNat=a.toNat*b.toNat*y.toNat := by
  rw [mixedRule]
  exact (Reading.times (Reading.times (Reading.byte a) (Reading.byte b) (by decide))
    (Reading.byte y) (by decide)).left

theorem weightExact (a b c : UInt8) :
    (weightWord a b c).toNat=(a.toNat*a.toNat+b.toNat*b.toNat)*c.toNat := by
  rw [weightRule]
  have x := Reading.byte a
  have y := Reading.byte b
  exact (Reading.times (Reading.sum (Reading.times x x (by decide)) (Reading.times y y (by decide))
    (by decide)) (Reading.byte c) (by decide)).left

def field (u : UInt8) := Int.ofNat u.toNat
def pair (a b : UInt8) (c : Int) (p : V Int) :=
  (Digits.two (blendWord b a) p.1 c - Digits.signed (mixedWord a b) p.2,
   Digits.two (blendWord a b) p.2 c - Digits.signed (mixedWord a b) p.1)
def machine (a b : UInt8) (s : State Int) (input : V Int) : State Int :=
  let v := plusV s.2.1 input
  (pair a b s.2.2 (plusV s.1 v),pair a b 0 v,Digits.signed (weightWord a b) s.2.2)
def words (a b : UInt8) (s : State Int) (f : Nat → V Int) : Nat → State Int
  | 0 => s
  | n+1 => machine a b (words a b s f n) (f n)

theorem pairExact (a b : UInt8) (c : Int) (p : V Int) :
    pair a b c p=project (field a) (field b) c p := by
  rw [pair,Digits.twoExact (blendExact b a),Digits.twoExact (blendExact a b),
    Digits.times (mixedExact a b),Digits.times (mixedExact a b),resolve]
  rfl

theorem machineExact (a b : UInt8) (s : State Int) (input : V Int) :
    machine a b s input=advance (field a) (field b) s input := by
  unfold machine
  dsimp only
  rw [pairExact,pairExact,Digits.times (weightExact a b)]
  rfl

theorem wordsExact (a b : UInt8) (s : State Int) (f : Nat → V Int) (n : Nat) :
    words a b s f n=path (field a) (field b) s f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [words,machineExact,ih,go]

theorem readValid (a b : UInt8) (s : State Int) (f : Nat → V Int) (n : Nat) :
    valid (field a) (field b) (words a b s f (n+1)) := by
  rw [wordsExact]
  exact allValid _ _ _ _ _

theorem readDrift (a b : UInt8) (s : State Int) (f : Nat → V Int) (n : Nat) :
    (words a b s f (n+2)).1 =
    plusV (times (mass (field a) (field b)) (words a b s f (n+1)).1)
      (words a b s f (n+2)).2.1 := by
  rw [wordsExact,wordsExact]
  exact consistent _ _ _ _ _

theorem readClosest (a b : UInt8) (s : State Int) (f : Nat → V Int) (n : Nat) (q : V Int)
    (h : normal (field a) (field b) q=(words a b s f n).2.2) :
    optimal (field a) (field b) (words a b s f n) (f n) q (words a b s f (n+1)).1 := by
  rw [wordsExact] at h
  rw [wordsExact,wordsExact]
  exact nearestAt _ _ _ _ _ _ h

theorem readBalance (a b : UInt8) (s : State Int) (f : Nat → V Int) (n : Nat) :
    balance (field a) (field b) s f (words a b s f) n := by
  unfold balance
  let d := mass (field a) (field b)
  let p := path (field a) (field b) s f
  have q : ∀ j, words a b s f j=p j := wordsExact a b s f
  rw [q,
    sumCongr d 0 _ (fun j => removed (field a) (field b) (p j).2.1 (f j))
      (fun j => by rw [q]),
    sumCongr d (square s.2.1) _ (fun j => d*d*work (p j).2.1 (f j))
      (fun j => by rw [q])]
  exact account _ _ _ _ _

theorem sliding :
    machine 1 2 ((1,0),(2,-1),1) (1,0)=((19,-7),(14,-7),5) ∧
    words 1 2 ((1,0),(2,-1),1) (fun _ => (0,0)) 2=((125,-50),(50,-25),25) :=
  ⟨rfl,rfl⟩
end Guide
