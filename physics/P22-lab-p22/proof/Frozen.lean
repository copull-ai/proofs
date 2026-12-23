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

namespace Lanes
open Scalar Scalar.CRing
def cast (n : Nat) := Int.ofNat n
def digit (x : UInt8) := cast x.toNat
def pairTotal (f : UInt8 → UInt8 → Int) : Nat → Nat → Nat → Int
  | 0, _, _ => 0
  | n+1, x, y => if x+y=0 then 0 else
      f (UInt8.ofNat x) (UInt8.ofNat y) + cast 256*pairTotal f n (x/256) (y/256)
theorem pairNat {f : UInt8 → UInt8 → Int} {r s : Int}
    (law : ∀ a b, f a b=digit a*r+digit b*s)
    (n x y : Nat) (hx : x≤n) (hy : y≤n) :
    pairTotal f n x y=cast x*r+cast y*s := by
  have c0 : cast 0=0 := rfl
  have zero : cast 0*r+cast 0*s=0 := by rw [c0,zero_mul,zero_mul,add_zero]
  have low (j : Nat) : digit (UInt8.ofNat j)+cast 256*cast (j/256)=cast j :=
    congrArg cast (Radix.low j)
  induction n generalizing x y with
  | zero => rw [Nat.eq_zero_of_le_zero hx,Nat.eq_zero_of_le_zero hy,zero];rfl
  | succ n ih =>
    rw [pairTotal]
    exact Decidable.byCases (p:=x+y=0)
      (fun e => by
        have u := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right x y) (Nat.le_of_eq e))
        have v := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left y x) (Nat.le_of_eq e))
        rw [ite_eq_left e,u,v,zero])
      (fun e => by
        rw [ite_eq_right e,law,ih _ _ (Radix.lower hx) (Radix.lower hy),
          mul_add,← mul_assoc,← mul_assoc,add_assoc,
          add_left_comm (digit _*s),← add_assoc,← add_mul,← add_mul,low,low])

def extend (f : UInt8 → UInt8 → Int) (x y : Int) :=
  pairTotal f (pp x+pp y) (pp x) (pp y) - pairTotal f (nn x+nn y) (nn x) (nn y)

theorem exactPair {f : UInt8 → UInt8 → Int} {r s : Int}
    (law : ∀ a b, f a b=digit a*r+digit b*s) (x y : Int) :
    extend f x y=x*r+y*s := by
  unfold extend
  rw [pairNat law _ _ _ (Nat.le_add_right _ _) (Nat.le_add_left _ _),
      pairNat law _ _ _ (Nat.le_add_right _ _) (Nat.le_add_left _ _),
      sub_eq,neg_add,add_assoc,add_left_comm (cast _*s),← add_assoc,
      ← neg_mul,← neg_mul,← add_mul,← add_mul,← sub_eq,← sub_eq]
  unfold cast
  rw [Digits.halves,Digits.halves]

def binary (f : UInt8 → UInt8 → UInt16) (x y : Int) :=
  extend (fun a _ => Digits.signed (fun b => (f a b).toUInt32) y) x 0

theorem binaryExact {f : UInt8 → UInt8 → UInt16}
    (law : ∀ a b, (f a b).toNat=a.toNat*b.toNat) (x y : Int) :
    binary f x y=x*y := by
  have e (a b : UInt8) : Digits.signed (fun t => (f a t).toUInt32) y=digit a*y+digit b*0 := by
    have q : ∀ t : UInt8, (f a t).toUInt32.toNat=a.toNat*t.toNat := law a
    rw [Digits.times q,mul_zero,add_zero]
    rfl
  unfold binary
  rw [exactPair e,mul_zero,add_zero]

def inner (f : UInt8 → UInt8 → UInt8 → UInt8 → UInt32) (a b : UInt8) :=
  extend (fun x y => cast (f a b x y).toNat)
def four (f : UInt8 → UInt8 → UInt8 → UInt8 → UInt32) (a b x y : Int) :=
  extend (fun u v => inner f u v x y) a b

theorem fourExact {f : UInt8 → UInt8 → UInt8 → UInt8 → UInt32}
    (law : ∀ a b x y, (f a b x y).toNat=a.toNat*x.toNat+b.toNat*y.toNat)
    (a b x y : Int) : four f a b x y=a*x+b*y := by
  have e (u v : UInt8) : inner f u v x y=digit u*x+digit v*y := by
    have eq (s t : UInt8) : cast (f u v s t).toNat=digit s*digit u+digit t*digit v := by
      rw [law,mul_comm (digit s),mul_comm (digit t)]
      rfl
    unfold inner
    rw [exactPair eq,mul_comm x,mul_comm y]
  exact exactPair e a b
end Lanes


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


namespace Frozen
open Scalar Scalar.CRing Field
variable {R : Type} [CRing R]
abbrev Matrix (R : Type) := V R × V R × V R
def cross (u v : V R) : V R :=
  (u.2.1*v.2.2-u.2.2*v.2.1,
   u.2.2*v.1-u.1*v.2.2,
   u.1*v.2.1-u.2.1*v.1)
def cof (A : Matrix R) : Matrix R :=
  (cross A.2.1 A.2.2,cross A.2.2 A.1,cross A.1 A.2.1)
def det (A : Matrix R) := dot A.1 (cross A.2.1 A.2.2)
def act (A : Matrix R) (u : V R) : V R :=
  (dot (A.1.1,A.2.1.1,A.2.2.1) u,
   dot (A.1.2.1,A.2.1.2.1,A.2.2.2.1) u,
   dot (A.1.2.2,A.2.1.2.2,A.2.2.2.2) u)
def compose (A B : Matrix R) : Matrix R :=
  (act A B.1,act A B.2.1,act A B.2.2)
def frame (R : Type) [CRing R] : Matrix R :=
  ((1,0,0),(0,1,0),(0,0,1))

theorem dotEq (u v : V R) : dot u v=dot v u := by
  unfold dot
  rw [mul_comm u.1,mul_comm u.2.1,mul_comm u.2.2]
theorem orthL (u v : V R) : dot u (cross u v)=0 := by
  have law (a b c d e f : R) :
      a*(b*f-c*e)+b*(c*d-a*f)+c*(a*e-b*d)=0 :=
    Scalar.check (plus (plus (prod (atom a) (minus (prod (atom b) (atom f)) (prod (atom c) (atom e)))) (prod (atom b) (minus (prod (atom c) (atom d)) (prod (atom a) (atom f))))) (prod (atom c) (minus (prod (atom a) (atom e)) (prod (atom b) (atom d))))) (atom (0:R)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  exact law _ _ _ _ _ _
theorem orthR (u v : V R) : dot u (cross v u)=0 := by
  have law (a b c d e f : R) :
      a*(e*c-f*b)+b*(f*a-d*c)+c*(d*b-e*a)=0 :=
    Scalar.check (plus (plus (prod (atom a) (minus (prod (atom e) (atom c)) (prod (atom f) (atom b)))) (prod (atom b) (minus (prod (atom f) (atom a)) (prod (atom d) (atom c))))) (prod (atom c) (minus (prod (atom d) (atom b)) (prod (atom e) (atom a))))) (atom (0:R)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  exact law _ _ _ _ _ _
theorem cycle (u v w : V R) : dot u (cross v w)=dot v (cross w u) := by
  have law (a b c d e f g h i : R) :
      a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g) =
      d*(h*c-i*b)+e*(i*a-g*c)+f*(g*b-h*a) :=
    Scalar.check (plus (plus (prod (atom a) (minus (prod (atom e) (atom i)) (prod (atom f) (atom h)))) (prod (atom b) (minus (prod (atom f) (atom g)) (prod (atom d) (atom i))))) (prod (atom c) (minus (prod (atom d) (atom h)) (prod (atom e) (atom g))))) (plus (plus (prod (atom d) (minus (prod (atom h) (atom c)) (prod (atom i) (atom b)))) (prod (atom e) (minus (prod (atom i) (atom a)) (prod (atom g) (atom c))))) (prod (atom f) (minus (prod (atom g) (atom b)) (prod (atom h) (atom a))))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  exact law _ _ _ _ _ _ _ _ _
theorem distribute (A : Matrix R) (u v : V R) :
    dot (act A u) v = u.1*dot A.1 v + u.2.1*dot A.2.1 v + u.2.2*dot A.2.2 v := by
  unfold act dot
  dsimp only
  simp only [-eq_self,mul_add,add_mul,mul_assoc,mul_comm,mul_left_comm,add_assoc,add_comm,add_left_comm]
  rfl
theorem distributeR (v : V R) (A : Matrix R) (u : V R) :
    dot v (act A u) = u.1*dot v A.1 + u.2.1*dot v A.2.1 + u.2.2*dot v A.2.2 := by
  rw [dotEq,distribute,dotEq A.1,dotEq A.2.1,dotEq A.2.2]

theorem transport (A : Matrix R) (u v : V R) :
    dot (act A u) (act (cof A) v)=det A*dot u v := by
  rw [distribute,distributeR,distributeR,distributeR]
  unfold cof det
  dsimp only
  rw [orthR,orthL,orthL,orthR,orthR,orthL,
      cycle A.2.2 A.1 A.2.1,cycle A.2.1 A.2.2 A.1,cycle A.2.2 A.1 A.2.1]
  change _ = _ * (u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2)
  simp only [-eq_self,mul_add,mul_assoc,mul_comm,mul_left_comm,mul_zero,add_zero,zero_add]
  rfl

theorem blade (a b c d e f x y z u v w : R) :
    (b*f-e*c)*(y*w-z*v)+(c*d-f*a)*(z*u-x*w)+(a*e-d*b)*(x*v-y*u) =
    (a*x+b*y+c*z)*(d*u+e*v+f*w)-(a*u+b*v+c*w)*(d*x+e*y+f*z) :=
  Scalar.check (plus (plus (prod (minus (prod (atom b) (atom f)) (prod (atom e) (atom c))) (minus (prod (atom y) (atom w)) (prod (atom z) (atom v)))) (prod (minus (prod (atom c) (atom d)) (prod (atom f) (atom a))) (minus (prod (atom z) (atom u)) (prod (atom x) (atom w))))) (prod (minus (prod (atom a) (atom e)) (prod (atom d) (atom b))) (minus (prod (atom x) (atom v)) (prod (atom y) (atom u))))) (minus (prod (plus (plus (prod (atom a) (atom x)) (prod (atom b) (atom y))) (prod (atom c) (atom z))) (plus (plus (prod (atom d) (atom u)) (prod (atom e) (atom v))) (prod (atom f) (atom w)))) (prod (plus (plus (prod (atom a) (atom u)) (prod (atom b) (atom v))) (prod (atom c) (atom w))) (plus (plus (prod (atom d) (atom x)) (prod (atom e) (atom y))) (prod (atom f) (atom z))))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem areaLaw (A : Matrix R) (u v : V R) :
    act (cof A) (cross u v)=cross (act A u) (act A v) := by
  have comm (a b c d e f x y z w t k : R) :
      (b*f-e*c)*(y*k-z*t)+(c*d-f*a)*(z*w-x*k)+(a*e-d*b)*(x*t-y*w) =
      (a*x+b*y+c*z)*(d*w+e*t+f*k)-(d*x+e*y+f*z)*(a*w+b*t+c*k) := by
    rw [blade,mul_comm (a*w+b*t+c*k)]
  exact triple (comm _ _ _ _ _ _ _ _ _ _ _ _) (comm _ _ _ _ _ _ _ _ _ _ _ _)
    (comm _ _ _ _ _ _ _ _ _ _ _ _)

theorem fluxLaw (A : Matrix R) (b u v : V R) :
    dot (act A b) (cross (act A u) (act A v)) = det A*dot b (cross u v) := by
  rw [← areaLaw,transport]
theorem detMul (A B : Matrix R) : det (compose A B)=det A*det B :=
  fluxLaw A B.1 B.2.1 B.2.2
theorem actMul (A B : Matrix R) (u : V R) :
    act (compose A B) u=act A (act B u) := by
  have law (z : V R) : dot (dot z B.1,dot z B.2.1,dot z B.2.2) u=dot z (act B u) := by
    rw [distributeR]
    change dot z B.1*u.1+dot z B.2.1*u.2.1+dot z B.2.2*u.2.2=_
    rw [mul_comm u.1,mul_comm u.2.1,mul_comm u.2.2]
  exact triple (law (A.1.1,A.2.1.1,A.2.2.1))
    (law (A.1.2.1,A.2.1.2.1,A.2.2.2.1)) (law (A.1.2.2,A.2.1.2.2,A.2.2.2.2))
theorem initialDet : det (frame R)=(1:R) := by
  unfold det frame cross dot
  dsimp only
  simp only [-eq_self,mul_zero,zero_mul,one_mul,sub_self,add_zero]
  have z : -(0:R)=0 := by rw [← add_zero (-(0:R)), neg_add_self]
  rw [sub_eq,z,add_zero]
theorem initialAct (b : V R) : act (frame R) b=b := by
  unfold act frame dot
  dsimp only
  simp only [-eq_self,zero_mul,one_mul,zero_add,add_zero]
  rfl

theorem fluxCriterion (A : Matrix R) :
    (∀ b a : V R, dot (act A b) (act (cof A) a)=dot b a) ↔ det A=1 := by
  constructor
  · intro h
    have e := h (1,0,0) (1,0,0)
    rw [transport] at e
    have unit : dot ((1:R),0,0) (1,0,0)=1 := by
      unfold dot
      dsimp only
      rw [mul_one,mul_zero,add_zero,add_zero]
    rwa [unit,mul_one] at e
  · intro h b a
    rw [transport,h,one_mul]

end Frozen


namespace Frozen
open Scalar Scalar.CRing Field
variable {R : Type} [CRing R]
def transpose (A : Matrix R) : Matrix R :=
  ((A.1.1,A.2.1.1,A.2.2.1),(A.1.2.1,A.2.1.2.1,A.2.2.2.1),(A.1.2.2,A.2.1.2.2,A.2.2.2.2))

theorem dual (A : Matrix R) (u v : V R) :
    dot v (act A u)=dot u (act (transpose A) v) := by
  rw [distributeR,dotEq v A.1,dotEq v A.2.1,dotEq v A.2.2]
  rfl
theorem cofTranspose (A : Matrix R) :
    cof (transpose A)=transpose (cof A) := by
  unfold cof transpose cross
  dsimp only
  simp only [-eq_self,mul_comm]
  rfl
theorem detTranspose (A : Matrix R) : det (transpose A)=det A := by
  have law (a b c d e f g h i : R) :
      a*(e*i-h*f)+d*(h*c-b*i)+g*(b*f-e*c) =
      a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g) :=
    Scalar.check (plus (plus (prod (atom a) (minus (prod (atom e) (atom i)) (prod (atom h) (atom f)))) (prod (atom d) (minus (prod (atom h) (atom c)) (prod (atom b) (atom i))))) (prod (atom g) (minus (prod (atom b) (atom f)) (prod (atom e) (atom c))))) (plus (plus (prod (atom a) (minus (prod (atom e) (atom i)) (prod (atom f) (atom h)))) (prod (atom b) (minus (prod (atom f) (atom g)) (prod (atom d) (atom i))))) (prod (atom c) (minus (prod (atom d) (atom h)) (prod (atom e) (atom g))))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  exact law _ _ _ _ _ _ _ _ _
theorem recover (A : Matrix R) (u v : V R) :
    dot v (act (cof A) (act (transpose A) u)) = det A*dot v u := by
  rw [dual (cof A),← cofTranspose,transport,detTranspose,dotEq u v]
theorem separate (u v : V R) (h : ∀ z, dot u z=dot v z) : u=v := by
  have a := h (1,0,0)
  have b := h (0,1,0)
  have c := h (0,0,1)
  unfold dot at a b c
  dsimp only at a b c
  simp only [-eq_self,mul_one,mul_zero,add_zero,zero_add] at a b c
  exact triple a b c
theorem characterize (A : Matrix R) (b y : V R)
    (cancel : ∀ x z, det A*x=det A*z → x=z) :
    (∀ a, dot y (act (cof A) a)=det A*dot b a) ↔ y=act A b := by
  constructor
  · intro h
    apply separate
    intro z
    have e := (h (act (transpose A) z)).trans (transport A b _).symm
    rw [recover,recover] at e
    exact cancel _ _ e
  · intro h a
    rw [h,transport]
end Frozen


namespace Frozen
open Scalar Scalar.CRing Field
variable {R : Type} [CRing R]
abbrev Forcing (R : Type) := Matrix R × V R × V R
abbrev State (R : Type) := Matrix R × V R
def impulse (b w k g : V R) := inc (inc w (cross k b)) g
def step (b : V R) (t : Forcing R) (s : State R) : State R :=
  (compose t.1 s.1,impulse b s.2 t.2.1 t.2.2)
def run (b u : V R) (f : Nat → Forcing R) : Nat → State R
  | 0 => (frame R,u)
  | n+1 => step b (f n) (run b u f n)
def jac (f : Nat → Forcing R) : Nat → R
  | 0 => 1
  | n+1 => det (f n).1*jac f n
def work (b : V R) (f : Nat → Forcing R) : Nat → R
  | 0 => 0
  | n+1 => work b f n+dot b (f n).2.2
def velocity (s : State R) := act (cof s.1) s.2

theorem advance (b u : V R) (f : Nat → Forcing R) (n : Nat) :
    run b u f (n+1)=step b (f n) (run b u f n) := rfl
theorem appendDot (a b c : V R) : dot a (inc b c)=dot a b+dot a c := by
  unfold inc lift₂ dot
  dsimp only
  simp only [-eq_self,mul_add,add_assoc,add_comm,add_left_comm]
  rfl
theorem kickLaw (b w k g : V R) :
    dot b (impulse b w k g)=dot b w+dot b g := by
  unfold impulse
  rw [appendDot,appendDot,orthR,add_zero]
theorem carryAt (b u : V R) (f : Nat → Forcing R) (n : Nat) :
    act (run b u f (n+1)).1 b=act (f n).1 (act (run b u f n).1 b) :=
  actMul _ _ _
theorem determinantAt (b u : V R) (f : Nat → Forcing R) (n : Nat) :
    det (run b u f n).1=jac f n := by
  induction n with
  | zero => exact initialDet
  | succ n ih =>
    rw [advance,jac]
    exact (detMul _ _).trans (congrArg (fun z => det (f n).1*z) ih)
theorem frozenAt (b u l r : V R) (f : Nat → Forcing R) (n : Nat) :
    let A := (run b u f n).1
    dot (act A b) (cross (act A l) (act A r))=jac f n*dot b (cross l r) := by
  dsimp only
  rw [fluxLaw,determinantAt]
theorem pullAt (b u : V R) (f : Nat → Forcing R) (n : Nat) :
    dot b (run b u f n).2 = dot b u+work b f n := by
  induction n with
  | zero => rw [work,add_zero];rfl
  | succ n ih =>
    rw [advance,work]
    unfold step
    dsimp only
    rw [kickLaw,ih,add_assoc]
theorem crossAt (b u : V R) (f : Nat → Forcing R) (n : Nat) :
    let s := run b u f n
    dot (act s.1 b) (velocity s)=jac f n*(dot b u+work b f n) := by
  dsimp only
  unfold velocity
  rw [transport,determinantAt,pullAt]
end Frozen


namespace Frozen
open Scalar Scalar.CRing Field Ledger
variable {R X : Type} [CRing R]
structure Line (X : Type) where
  up : X → X
  dn : X → X
  cancel : ∀ p, up (dn p) = p
abbrev Grid (X : Type) := Line X × Line X × Line X
def grad (m : Grid X) (v : X → R) (p : X) : V R :=
  (v (m.1.up p)-v p,v (m.2.1.up p)-v p,v (m.2.2.up p)-v p)
def div (m : Grid X) (b : X → V R) (p : X) :=
  ((b p).1-(b (m.1.dn p)).1) +
  ((b p).2.1-(b (m.2.1.dn p)).2.1) +
  ((b p).2.2-(b (m.2.2.dn p)).2.2)
def transportFlux (m : Grid X) (b : X → V R) (v : X → R) (p : X) : V R :=
  ((b p).1*v (m.1.up p),(b p).2.1*v (m.2.1.up p),(b p).2.2*v (m.2.2.up p))
def Closed (m : Grid X) (ps : List X) (R : Type) [CRing R] :=
  ∀ f : X → R, total (fun p => f (m.1.dn p)) ps=total f ps ∧
    total (fun p => f (m.2.1.dn p)) ps=total f ps ∧
    total (fun p => f (m.2.2.dn p)) ps=total f ps
theorem green (m : Grid X) (b : X → V R) (v : X → R) (p : X) :
    dot (b p) (grad m v p)+div m b p*v p = div m (transportFlux m b v) p := by
  have law (a b c x y z u v w t : R) :
      a*(u-t)+b*(v-t)+c*(w-t)+(a-x+(b-y)+(c-z))*t =
      a*u-x*t+(b*v-y*t)+(c*w-z*t) :=
    Scalar.check (plus (plus (plus (prod (atom a) (minus (atom u) (atom t))) (prod (atom b) (minus (atom v) (atom t)))) (prod (atom c) (minus (atom w) (atom t)))) (prod (plus (plus (minus (atom a) (atom x)) (minus (atom b) (atom y))) (minus (atom c) (atom z))) (atom t))) (plus (plus (minus (prod (atom a) (atom u)) (prod (atom x) (atom t))) (minus (prod (atom b) (atom v)) (prod (atom y) (atom t)))) (minus (prod (atom c) (atom w)) (prod (atom z) (atom t)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  unfold div transportFlux
  rw [m.1.cancel,m.2.1.cancel,m.2.2.cancel]
  exact law _ _ _ _ _ _ _ _ _ _
theorem closeDiv (m : Grid X) (ps : List X) (closed : Closed m ps R) (b : X → V R) :
    total (div m b) ps=0 := by
  unfold div
  rw [join,join,deduct,deduct,deduct,(closed (fun p => (b p).1)).1,
    (closed (fun p => (b p).2.1)).2.1,(closed (fun p => (b p).2.2)).2.2,
    sub_self,sub_self,sub_self,add_zero,add_zero]
theorem noWork (m : Grid X) (ps : List X) (closed : Closed m ps R)
    (b : X → V R) (free : ∀ p, div m b p=0) (v : X → R) :
    total (fun p => dot (b p) (grad m v p)) ps=0 := by
  have e (p : X) : dot (b p) (grad m v p)=div m (transportFlux m b v) p := by
    have e := green m b v p
    rwa [free,zero_mul,add_zero] at e
  exact (equal e ps).trans (closeDiv m ps closed _)

def absent (p : X) : List X → Prop
  | [] => True
  | q :: ps => q≠p ∧ absent p ps
def once (p : X) : List X → Prop
  | [] => False
  | q :: ps => (q=p ∧ absent p ps) ∨ (q≠p ∧ once p ps)
def probe [DecidableEq X] (p q : X) : R := if q=p then 1 else 0
theorem missing [DecidableEq X] (ps : List X) (p : X) (a : X → R) (h : absent p ps) :
    total (fun q => a q*probe p q) ps=0 := by
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    rw [absent] at h
    rw [total,ih h.2]
    unfold probe
    rw [ite_eq_right h.1,mul_zero,add_zero]
theorem uniquePoint [DecidableEq X] (ps : List X) (p : X) (a : X → R) (h : once p ps) :
    total (fun q => a q*probe p q) ps=a p := by
  induction ps with
  | nil => exact False.elim h
  | cons q ps ih =>
    rw [once] at h
    cases h with
    | inl z =>
      rw [total,missing ps p a z.2,z.1]
      unfold probe
      rw [ite_eq_left (Eq.refl p),mul_one,add_zero]
    | inr z =>
      rw [total,ih z.2]
      unfold probe
      rw [ite_eq_right z.1,mul_zero,zero_add]

theorem criterion [DecidableEq X] (m : Grid X) (ps : List X) (closed : Closed m ps R)
    (complete : ∀ p, once p ps) (b : X → V R) :
    (∀ v, total (fun p => dot (b p) (grad m v p)) ps=0) ↔ ∀ p, div m b p=0 := by
  constructor
  · intro h p
    have e := equal (green m b (probe p)) ps
    rw [join,h,zero_add,uniquePoint ps p (div m b) (complete p),closeDiv m ps closed] at e
    exact e
  · exact fun h => noWork m ps closed b h
end Frozen


namespace Frozen
open Scalar Scalar.CRing Field Ledger
variable {R X : Type} [CRing R]
abbrev Loads (X R : Type) := Nat → X → Matrix R × V R
def input (m : Grid X) (f : Loads X R) (v : Nat → X → R) (p : X) (n : Nat) :
    Forcing R := ((f n p).1,(f n p).2,grad m (v n) p)

def denominator (d : X → R) : List X → R
  | [] => 1
  | p :: ps => d p*denominator d ps
def numerator (d a : X → R) : List X → R
  | [] => 0
  | p :: ps => a p*denominator d ps+d p*numerator d a ps

theorem clearDen (d a u : X → R) (e : ∀ p, a p = d p*u p) (ps : List X) :
    numerator d a ps=denominator d ps*total u ps := by
  induction ps with
  | nil => exact (mul_zero _).symm
  | cons p ps ih =>
    rw [numerator,denominator,total,e,ih]
    simp only [-eq_self,mul_add,mul_assoc,mul_comm,mul_left_comm]
    rfl
theorem totalWork (m : Grid X) (ps : List X) (closed : Closed m ps R)
    (b : X → V R) (free : ∀ p, div m b p=0) (f : Loads X R) (v : Nat → X → R)
    (n : Nat) : total (fun p => work (b p) (input m f v p) n) ps=0 := by
  induction n with
  | zero =>
    have z (xs : List X) : total (fun _ : X => (0:R)) xs=0 := by
      induction xs with
      | nil => rfl
      | cons q qs ih => rw [total,zero_add,ih]
    exact z ps
  | succ n ih =>
    have q := noWork m ps closed b free (v n)
    exact (join (fun p => work (b p) (input m f v p) n)
      (fun p => dot (b p) (grad m (v n) p)) ps).trans (by rw [ih,q,add_zero])

theorem globalLaw (m : Grid X) (ps : List X) (closed : Closed m ps R)
    (b u : X → V R) (free : ∀ p, div m b p=0) (f : Loads X R) (v : Nat → X → R)
    (n : Nat) (d a : X → R)
    (jacobian : ∀ p, d p=jac (input m f v p) n)
    (reading : ∀ p, let s := run (b p) (u p) (input m f v p) n
        a p = dot (act s.1 (b p)) (velocity s)) :
    numerator d a ps=denominator d ps*total (fun p => dot (b p) (u p)) ps := by
  have one (p : X) :
      a p=d p*(dot (b p) (u p)+work (b p) (input m f v p) n) := by
    rw [reading,jacobian]
    exact crossAt _ _ _ _
  rw [clearDen d a _ one,join,totalWork m ps closed b free f v n,add_zero]
end Frozen


namespace Frozen
open Scalar Scalar.CRing Field
variable {X : Type}
def minorWord (a b x y : UInt8) : UInt32 :=
  a.toUInt32*x.toUInt32+b.toUInt32*y.toUInt32
def axialWord (z w : UInt8) : UInt16 := z.toUInt16*w.toUInt16
theorem minorRule (a b x y : UInt8) :
    minorWord a b x y=a.toUInt32*x.toUInt32+b.toUInt32*y.toUInt32 := rfl
theorem axialRule (z w : UInt8) : axialWord z w=z.toUInt16*w.toUInt16 := rfl
theorem minorExact (a b x y : UInt8) :
    (minorWord a b x y).toNat=a.toNat*x.toNat+b.toNat*y.toNat := by
  rw [minorRule]
  exact (Reading.sum (Reading.times (Reading.byte a) (Reading.byte x) (by decide))
    (Reading.times (Reading.byte b) (Reading.byte y) (by decide)) (by decide)).left
theorem axialExact (z w : UInt8) : (axialWord z w).toNat=z.toNat*w.toNat := by
  rw [axialRule]
  have h := Nat.mul_le_mul (Reading.byte z).right (Reading.byte w).right
  exact Reading.noWrap (Nat.lt_of_le_of_lt h (by decide : 255*255<65536))

def inner (u v : V Int) :=
  Lanes.four minorWord u.1 u.2.1 v.1 v.2.1+Lanes.binary axialWord u.2.2 v.2.2
def minor (a b x y : Int) := Lanes.four minorWord a b x (-y)
def wedge (u v : V Int) : V Int :=
  (minor u.2.1 u.2.2 v.2.2 v.2.1,
   minor u.2.2 u.1 v.1 v.2.2,
   minor u.1 u.2.1 v.2.1 v.1)
def carry (A : Matrix Int) (u : V Int) : V Int :=
  (inner (A.1.1,A.2.1.1,A.2.2.1) u,
   inner (A.1.2.1,A.2.1.2.1,A.2.2.2.1) u,
   inner (A.1.2.2,A.2.1.2.2,A.2.2.2.2) u)
def faces (A : Matrix Int) : Matrix Int :=
  (wedge A.2.1 A.2.2,wedge A.2.2 A.1,wedge A.1 A.2.1)
def volume (A : Matrix Int) := inner A.1 (wedge A.2.1 A.2.2)
def product (A B : Matrix Int) : Matrix Int :=
  (carry A B.1,carry A B.2.1,carry A B.2.2)
def machine (b : V Int) (t : Forcing Int) (s : State Int) : State Int :=
  (product t.1 s.1,inc (inc s.2 (wedge t.2.1 b)) t.2.2)
def words (b u : V Int) (f : Nat → Forcing Int) : Nat → State Int
  | 0 => (frame Int,u)
  | n+1 => machine b (f n) (words b u f n)
def helicity (b : V Int) (s : State Int) :=
  inner (carry s.1 b) (carry (faces s.1) s.2)

theorem innerExact (u v : V Int) : inner u v=dot u v := by
  unfold inner
  rw [Lanes.fourExact minorExact,Lanes.binaryExact axialExact]
  rfl
theorem minorInt (a b x y : Int) : minor a b x y=a*x-b*y := by
  unfold minor
  rw [Lanes.fourExact minorExact,mul_neg,← sub_eq]
theorem wedgeExact (u v : V Int) : wedge u v=cross u v :=
  triple (minorInt _ _ _ _) (minorInt _ _ _ _) (minorInt _ _ _ _)
theorem carryExact (A : Matrix Int) (u : V Int) : carry A u=act A u :=
  triple (innerExact _ _) (innerExact _ _) (innerExact _ _)
theorem volumeExact (A : Matrix Int) : volume A=det A := by
  unfold volume
  rw [innerExact,wedgeExact]
  rfl
theorem facesExact (A : Matrix Int) : faces A=cof A := by
  unfold faces
  rw [wedgeExact,wedgeExact,wedgeExact]
  rfl
theorem productExact (A B : Matrix Int) : product A B=compose A B := by
  unfold product
  rw [carryExact,carryExact,carryExact]
  rfl
theorem machineExact (b : V Int) (t : Forcing Int) (s : State Int) :
    machine b t s=step b t s := by
  unfold machine
  rw [productExact,wedgeExact]
  rfl
theorem wordsExact (b u : V Int) (f : Nat → Forcing Int) (n : Nat) :
    words b u f n=run b u f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [words,machineExact,ih,advance]
theorem helicityExact (b : V Int) (s : State Int) :
    helicity b s=dot (act s.1 b) (velocity s) := by
  unfold helicity
  rw [innerExact,carryExact,carryExact,facesExact]
  rfl
theorem readStart (b u : V Int) (f : Nat → Forcing Int) :
    carry (words b u f 0).1 b=b := by
  rw [carryExact]
  exact initialAct b
theorem readStep (b u : V Int) (f : Nat → Forcing Int) (n : Nat) :
    carry (words b u f (n+1)).1 b=carry (f n).1 (carry (words b u f n).1 b) := by
  rw [carryExact,carryExact,carryExact,wordsExact,wordsExact]
  exact carryAt _ _ _ _
theorem readArea (b u l r : V Int) (f : Nat → Forcing Int) (n : Nat) :
    let A := (words b u f n).1
    inner (carry A b) (wedge (carry A l) (carry A r))=volume A*inner b (wedge l r) := by
  dsimp only
  rw [wordsExact,innerExact,innerExact,wedgeExact,wedgeExact,
    carryExact,carryExact,carryExact,volumeExact,determinantAt]
  exact frozenAt _ _ _ _ _ _
theorem readLocal (b u : V Int) (f : Nat → Forcing Int) (n : Nat) :
    let s := words b u f n
    helicity b s=volume s.1*(inner b u+work b f n) := by
  dsimp only
  rw [wordsExact,helicityExact,volumeExact,determinantAt,innerExact]
  exact crossAt _ _ _ _
theorem readTotal (m : Grid X) (ps : List X) (closed : Closed m ps Int)
    (b u : X → V Int) (free : ∀ p, div m b p=0) (f : Loads X Int) (v : Nat → X → Int)
    (n : Nat) :
    let s := fun p => words (b p) (u p) (input m f v p) n
    let d := fun p => volume (s p).1
    numerator d (fun p => helicity (b p) (s p)) ps =
    denominator d ps*Ledger.total (fun p => inner (b p) (u p)) ps := by
  dsimp only
  rw [Ledger.equal (fun p => innerExact (b p) (u p)) ps]
  apply globalLaw m ps closed b u free f v n
  · intro p
    rw [wordsExact,volumeExact,determinantAt]
  · intro p
    rw [wordsExact,helicityExact]
end Frozen


namespace Frozen
open Scalar Scalar.CRing Field
theorem readUnique (b u y : V Int) (f : Nat → Forcing Int) (n : Nat)
    (cancel : ∀ x z, jac f n*x=jac f n*z → x=z) :
    let A := (words b u f n).1
    (∀ a, inner y (carry (faces A) a)=jac f n*inner b a) ↔ y=carry A b := by
  dsimp only
  rw [wordsExact,carryExact]
  have scale := determinantAt b u f n
  have inj (x z : Int) (h : det (run b u f n).1*x=det (run b u f n).1*z) :
      x=z := cancel x z (by rwa [scale] at h)
  constructor
  · intro h
    apply (characterize _ b y inj).mp
    intro a
    have e := h a
    rwa [innerExact,innerExact,carryExact,facesExact,← scale] at e
  · intro h a
    rw [innerExact,innerExact,carryExact,facesExact,← scale]
    exact (characterize _ b y inj).mpr h a
end Frozen

