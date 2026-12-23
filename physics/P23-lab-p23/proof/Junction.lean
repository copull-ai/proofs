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


namespace Junction
open Scalar Scalar.CRing
variable {R : Type} [CRing R]
abbrev Wave (R : Type) := R × R
def node (l r : R) (w : Wave R) :=
  let t := r*w.1+l*w.2
  t+t
def scatter (l r : R) (w : Wave R) : Wave R :=
  (node l r w-(l+r)*w.1,node l r w-(l+r)*w.2)
def power (l r : R) (w : Wave R) := r*(w.1*w.1)+l*(w.2*w.2)
def Connected (l r : R) (w z : Wave R) :=
  (l+r)*w.1+z.1 = (l+r)*w.2+z.2 ∧
  r*((l+r)*w.1-z.1) = l*(z.2-(l+r)*w.2)
theorem pressure (l r : R) (w : Wave R) :
    (l+r)*w.1+(scatter l r w).1=node l r w ∧
    (l+r)*w.2+(scatter l r w).2=node l r w := by
  unfold scatter
  dsimp only
  constructor <;> rw [add_comm,sub_add_cancel]

theorem flux (l r : R) (w : Wave R) :
    Connected l r w (scatter l r w) := by
  refine ⟨(pressure l r w).1.trans (pressure l r w).2.symm,?_⟩
  obtain ⟨x,y⟩ := w
  exact Scalar.check (prod (atom r) (minus (prod (plus (atom l) (atom r)) (atom x)) (minus (plus (plus (prod (atom r) (atom x)) (prod (atom l) (atom y))) (plus (prod (atom r) (atom x)) (prod (atom l) (atom y)))) (prod (plus (atom l) (atom r)) (atom x))))) (prod (atom l) (minus (minus (plus (plus (prod (atom r) (atom x)) (prod (atom l) (atom y))) (plus (prod (atom r) (atom x)) (prod (atom l) (atom y)))) (prod (plus (atom l) (atom r)) (atom y))) (prod (plus (atom l) (atom r)) (atom y)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem residual (l r x y a b : R) :
    let q := l+r
    let u := q*x+a-(q*y+b)
    let v := r*(q*x-a)-l*(b-q*y)
    q*(a-(scatter l r (x,y)).1) = l*u-v ∧
    q*(b-(scatter l r (x,y)).2) = -(r*u)-v := by
  have law (q : R) (e : q=l+r) :
      q*(a-(r*x+l*y+(r*x+l*y)-q*x)) = l*(q*x+a-(q*y+b))-(r*(q*x-a)-l*(b-q*y)) ∧
      q*(b-(r*x+l*y+(r*x+l*y)-q*y)) = -(r*(q*x+a-(q*y+b)))-(r*(q*x-a)-l*(b-q*y)) := by
    rw [e]
    exact ⟨Scalar.check (prod (plus (atom l) (atom r)) (minus (atom a) (minus (plus (plus (prod (atom r) (atom x)) (prod (atom l) (atom y))) (plus (prod (atom r) (atom x)) (prod (atom l) (atom y)))) (prod (plus (atom l) (atom r)) (atom x))))) (minus (prod (atom l) (minus (plus (prod (plus (atom l) (atom r)) (atom x)) (atom a)) (plus (prod (plus (atom l) (atom r)) (atom y)) (atom b)))) (minus (prod (atom r) (minus (prod (plus (atom l) (atom r)) (atom x)) (atom a))) (prod (atom l) (minus (atom b) (prod (plus (atom l) (atom r)) (atom y)))))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl),
      Scalar.check (prod (plus (atom l) (atom r)) (minus (atom b) (minus (plus (plus (prod (atom r) (atom x)) (prod (atom l) (atom y))) (plus (prod (atom r) (atom x)) (prod (atom l) (atom y)))) (prod (plus (atom l) (atom r)) (atom y))))) (minus (flip (prod (atom r) (minus (plus (prod (plus (atom l) (atom r)) (atom x)) (atom a)) (plus (prod (plus (atom l) (atom r)) (atom y)) (atom b))))) (minus (prod (atom r) (minus (prod (plus (atom l) (atom r)) (atom x)) (atom a))) (prod (atom l) (minus (atom b) (prod (plus (atom l) (atom r)) (atom y)))))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)⟩
  exact law _ rfl

theorem unique (l r : R) (w z : Wave R)
    (cancel : ∀ a b, (l+r)*a=(l+r)*b → a=b) :
    Connected l r w z ↔ z=scatter l r w := by
  constructor
  · intro h
    obtain ⟨x,y⟩ := w
    obtain ⟨a,b⟩ := z
    have e := residual l r x y a b
    dsimp only at e
    unfold Connected at h
    dsimp only at h
    have m : -(0:R)=0 := by rw [← add_zero (-(0:R)), neg_add_self]
    rw [h.1,h.2,sub_self,sub_self,mul_zero,mul_zero,m,sub_self] at e
    have f (i j : R) (t : (l+r)*(i-j)=0) : i=j :=
      eq_of_sub_eq_zero (cancel _ _ (t.trans (mul_zero _).symm))
    rw [f _ _ e.1,f _ _ e.2]
  · intro h
    rw [h]
    exact flux l r w

theorem energy (l r : R) (w z : Wave R) (h : Connected l r w z) :
    power l r z=(l+r)*(l+r)*power l r w := by
  have work (q x y a b : R) (p : q*x+a=q*y+b) (i : r*(q*x-a)=l*(b-q*y)) :
      r*(a*a)+l*(b*b)=q*q*(r*(x*x)+l*(y*y)) := by
    calc r*(a*a)+l*(b*b)
        = q*q*(r*(x*x)+l*(y*y)) + (l*(b-q*y)*(q*y+b)-r*(q*x-a)*(q*x+a)) :=
        Scalar.check (plus (prod (atom r) (prod (atom a) (atom a))) (prod (atom l) (prod (atom b) (atom b)))) (plus (prod (prod (atom q) (atom q)) (plus (prod (atom r) (prod (atom x) (atom x))) (prod (atom l) (prod (atom y) (atom y))))) (minus (prod (prod (atom l) (minus (atom b) (prod (atom q) (atom y)))) (plus (prod (atom q) (atom y)) (atom b))) (prod (prod (atom r) (minus (prod (atom q) (atom x)) (atom a))) (plus (prod (atom q) (atom x)) (atom a))))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
      _ = _ := by rw [p,i,sub_self,add_zero]
  exact work (l+r) w.1 w.2 z.1 z.2 h.1 h.2

theorem conserving (l r : R) (w : Wave R) :
    power l r (scatter l r w)=(l+r)*(l+r)*power l r w := energy l r w _ (flux _ _ _)

theorem terms (l r x y : R) :
    scatter l r (x,y)=((r-l)*x+(l+l)*y,(r+r)*x+(l-r)*y) := by
  have a : r*x+l*y+(r*x+l*y)-(l+r)*x=(r-l)*x+(l+l)*y :=
    Scalar.check (minus (plus (plus (prod (atom r) (atom x)) (prod (atom l) (atom y))) (plus (prod (atom r) (atom x)) (prod (atom l) (atom y)))) (prod (plus (atom l) (atom r)) (atom x))) (plus (prod (minus (atom r) (atom l)) (atom x)) (prod (plus (atom l) (atom l)) (atom y))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  have b : r*x+l*y+(r*x+l*y)-(l+r)*y=(r+r)*x+(l-r)*y :=
    Scalar.check (minus (plus (plus (prod (atom r) (atom x)) (prod (atom l) (atom y))) (plus (prod (atom r) (atom x)) (prod (atom l) (atom y)))) (prod (plus (atom l) (atom r)) (atom y))) (plus (prod (plus (atom r) (atom r)) (atom x)) (prod (minus (atom l) (atom r)) (atom y))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  unfold scatter node
  dsimp only
  rw [a,b]
theorem reciprocal (l r : R) (w : Wave R) :
    scatter l r (scatter l r w)=((l+r)*(l+r)*w.1,(l+r)*(l+r)*w.2) := by
  obtain ⟨x,y⟩ := w
  rw [terms,terms]
  have a : (r-l)*((r-l)*x+(l+l)*y)+(l+l)*((r+r)*x+(l-r)*y)=(l+r)*(l+r)*x :=
    Scalar.check (plus (prod (minus (atom r) (atom l)) (plus (prod (minus (atom r) (atom l)) (atom x)) (prod (plus (atom l) (atom l)) (atom y)))) (prod (plus (atom l) (atom l)) (plus (prod (plus (atom r) (atom r)) (atom x)) (prod (minus (atom l) (atom r)) (atom y))))) (prod (prod (plus (atom l) (atom r)) (plus (atom l) (atom r))) (atom x)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  have b : (r+r)*((r-l)*x+(l+l)*y)+(l-r)*((r+r)*x+(l-r)*y)=(l+r)*(l+r)*y :=
    Scalar.check (plus (prod (plus (atom r) (atom r)) (plus (prod (minus (atom r) (atom l)) (atom x)) (prod (plus (atom l) (atom l)) (atom y)))) (prod (minus (atom l) (atom r)) (plus (prod (plus (atom r) (atom r)) (atom x)) (prod (minus (atom l) (atom r)) (atom y))))) (prod (prod (plus (atom l) (atom r)) (plus (atom l) (atom r))) (atom y)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  rw [a,b]

theorem matching (l r : R) :
    (∀ x, (scatter l r (x,0)).1=0) ↔ l=r := by
  constructor
  · intro h
    have e := h 1
    rw [terms] at e
    dsimp only at e
    rw [mul_one,mul_zero,add_zero] at e
    exact (eq_of_sub_eq_zero e).symm
  · intro h x
    rw [terms,h,sub_self,zero_mul,mul_zero,add_zero]

theorem pass (l r : R) (h : l=r) (w : Wave R) :
    scatter l r w=((l+r)*w.2,(l+r)*w.1) := by
  obtain ⟨x,y⟩ := w
  rw [terms,h,sub_self,zero_mul,zero_mul,zero_add,add_zero]

end Junction


namespace Junction
open Scalar Scalar.CRing
def Nonneg (x : Int) := ∃ k : Nat, x=Int.ofNat k
def Below (x y : Int) := Nonneg (y-x)
theorem nonnegativeSum {a b : Int} (h : Nonneg a) (k : Nonneg b) : Nonneg (a+b) := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := k
  exact ⟨i+j,rfl⟩
theorem nonnegativeMul {a b : Int} (h : Nonneg a) (k : Nonneg b) : Nonneg (a*b) := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := k
  exact ⟨i*j,rfl⟩
theorem square (x : Int) : Nonneg (x*x) := by
  cases x with
  | ofNat i => exact ⟨i*i,rfl⟩
  | negSucc i => exact ⟨(i+1)*(i+1),rfl⟩
theorem doubleSign (x : Int) : Nonneg (x+x) ↔ Nonneg x := by
  constructor
  · intro h
    cases x with
    | ofNat n => exact ⟨n,rfl⟩
    | negSucc n =>
      obtain ⟨k,e⟩ := h
      exact False.elim (Int.noConfusion e)
  · intro h
    exact nonnegativeSum h h
theorem reflectionGap {R : Type} [CRing R] (l r x : R) :
    let a := (scatter l r (x,0)).1
    let t := (l+r)*x
    t*t-a*a=(l*r+l*r+(l*r+l*r))*(x*x) := by
  dsimp only
  rw [terms]
  dsimp only
  rw [mul_zero,add_zero]
  exact Scalar.check (minus (prod (prod (plus (atom l) (atom r)) (atom x)) (prod (plus (atom l) (atom r)) (atom x))) (prod (prod (minus (atom r) (atom l)) (atom x)) (prod (minus (atom r) (atom l)) (atom x)))) (prod (plus (plus (prod (atom l) (atom r)) (prod (atom l) (atom r))) (plus (prod (atom l) (atom r)) (prod (atom l) (atom r)))) (prod (atom x) (atom x))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
theorem passive (l r : Int) :
    (∀ x : Int, let a := (scatter l r (x,0)).1
                let t := (l+r)*x
                Below (a*a) (t*t)) ↔ Nonneg (l*r) := by
  constructor
  · intro h
    have e := h 1
    dsimp only at e
    unfold Below at e
    rw [reflectionGap,mul_one,mul_one] at e
    exact (doubleSign _).mp ((doubleSign _).mp e)
  · intro h x
    dsimp only
    unfold Below
    rw [reflectionGap]
    exact nonnegativeMul ((doubleSign _).mpr ((doubleSign _).mpr h)) (square _)
theorem active :
    (scatter (3:Int) (-1) (1,0)).1= -4 ∧
    ¬ Below ((-4:Int)*(-4)) (2*2) := by
  refine ⟨rfl,?_⟩
  intro h
  obtain ⟨_,e⟩ := h
  exact Int.noConfusion e
end Junction


namespace Junction
open Scalar Scalar.CRing
variable {R : Type} [CRing R]

abbrev Signal (R : Type) := Wave R × Wave R
def reflect (k z u : R) := k*z+u
def step (l r : R) (c : Signal R) (w : Wave R) : Wave R :=
  let z := scatter l r w
  (reflect c.1.1 z.1 c.2.1,reflect c.1.2 z.2 c.2.2)
def run (l r : R) (c : Nat → Signal R) (w : Wave R) : Nat → Wave R
  | 0 => w
  | n+1 => step l r (c n) (run l r c w n)
def Driven (l r : R) (c : Nat → Signal R) (v : Nat → Wave R) :=
  ∀ n, v (n+1)=step l r (c n) (v n)
def lost (d k z : R) := (d*d-k*k)*(z*z)
def given (k z u : R) := (k*z+(k*z+u))*u
def spent (l r d : R) (c : Signal R) (w : Wave R) :=
  let z := scatter l r w
  r*lost d c.1.1 z.1+l*lost d c.1.2 z.2
def work (l r : R) (c : Signal R) (w : Wave R) :=
  let z := scatter l r w
  r*given c.1.1 z.1 c.2.1+l*given c.1.2 z.2 c.2.2
def amount (q : R) (f : Nat → R) (u : R) : Nat → R
  | 0 => u
  | n+1 => q*amount q f u n+f n
def loss (l r d : R) (c : Nat → Signal R) (v : Nat → Wave R) :=
  amount (d*d*((l+r)*(l+r))) (fun n => spent l r d (c n) (v n)) 0
def available (l r d : R) (c : Nat → Signal R) (v : Nat → Wave R) :=
  amount (d*d*((l+r)*(l+r))) (fun n => work l r (c n) (v n)) (power l r (v 0))

theorem advance (l r : R) (c : Nat → Signal R) (w : Wave R) :
    Driven l r c (run l r c w) := fun _ => rfl
theorem oneEnd (d k z u : R) :
    reflect k z u*reflect k z u+lost d k z=d*d*(z*z)+given k z u :=
  Scalar.check (plus (prod (plus (prod (atom k) (atom z)) (atom u)) (plus (prod (atom k) (atom z)) (atom u))) (prod (minus (prod (atom d) (atom d)) (prod (atom k) (atom k))) (prod (atom z) (atom z)))) (plus (prod (prod (atom d) (atom d)) (prod (atom z) (atom z))) (prod (plus (prod (atom k) (atom z)) (plus (prod (atom k) (atom z)) (atom u))) (atom u))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem endpoints (l r d : R) (c : Signal R) (z : Wave R) :
    power l r (reflect c.1.1 z.1 c.2.1,reflect c.1.2 z.2 c.2.2) +
      (r*lost d c.1.1 z.1+l*lost d c.1.2 z.2) =
    d*d*power l r z+(r*given c.1.1 z.1 c.2.1+l*given c.1.2 z.2 c.2.2) := by
  have regroup (a b e f : R) : r*a+l*b+(r*e+l*f)=r*(a+e)+l*(b+f) := by
    rw [mul_add,mul_add,add_assoc,add_left_comm (l*b) (r*e),← add_assoc]
  unfold power
  dsimp only
  rw [regroup,oneEnd,oneEnd,← regroup,mul_add (d*d),mul_left_comm r (d*d),
    mul_left_comm l (d*d)]

theorem stage (l r d : R) (c : Signal R) (w : Wave R) :
    power l r (step l r c w)+spent l r d c w =
    d*d*((l+r)*(l+r))*power l r w + work l r c w := by
  unfold step spent work
  dsimp only
  rw [endpoints,conserving,← mul_assoc (d*d)]

theorem budget (l r d : R) (c : Nat → Signal R) (v : Nat → Wave R)
    (trace : Driven l r c v) (n : Nat) :
    power l r (v n)+loss l r d c v n=available l r d c v n := by
  unfold loss available
  induction n with
  | zero => rw [amount,amount,add_zero]
  | succ n ih =>
    let q := d*d*((l+r)*(l+r))
    have move (a b e : R) : a+(q*b+e)=a+e+q*b := by rw [add_comm (q*b),add_assoc]
    rw [amount,amount,move,trace,stage,← ih,mul_add q,add_assoc,add_comm (work _ _ _ _),← add_assoc]
theorem through (l r : R) (equal : l=r) (c : Nat → Signal R) (v : Nat → Wave R)
    (trace : Driven l r c v) (n : Nat) :
    v (n+1)=
      (reflect (c n).1.1 ((l+r)*(v n).2) (c n).2.1,
       reflect (c n).1.2 ((l+r)*(v n).1) (c n).2.2) := by
  rw [trace]
  unfold step
  rw [pass l r equal]

theorem dissipates (l r d : Int) (c : Nat → Signal Int) (v : Nat → Wave Int)
    (hl : Nonneg l) (hr : Nonneg r)
    (n : Nat) (ok : ∀ i, i<n → Nonneg (d*d-(c i).1.1*(c i).1.1) ∧ Nonneg (d*d-(c i).1.2*(c i).1.2)) : Nonneg (loss l r d c v n) := by
  unfold loss
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    rw [amount]
    apply nonnegativeSum (nonnegativeMul (nonnegativeMul (square _) (square _)) (ih (fun i h => ok i (Nat.lt_succ_of_lt h))))
    exact nonnegativeSum (nonnegativeMul hr (nonnegativeMul (ok n (Nat.lt_succ_self n)).1 (square _)))
      (nonnegativeMul hl (nonnegativeMul (ok n (Nat.lt_succ_self n)).2 (square _)))

theorem envelope (l r d : Int) (c : Nat → Signal Int) (v : Nat → Wave Int)
    (trace : Driven l r c v) (hl : Nonneg l) (hr : Nonneg r)
    (n : Nat) (ok : ∀ i, i<n → Nonneg (d*d-(c i).1.1*(c i).1.1) ∧ Nonneg (d*d-(c i).1.2*(c i).1.2)) : Below (power l r (v n)) (available l r d c v n) := by
  unfold Below
  rw [← budget l r d c v trace n,add_comm,sub_eq,add_assoc,add_neg,add_zero]
  exact dissipates _ _ _ _ _ hl hr n ok
end Junction


namespace Junction
open Scalar Scalar.CRing
def nodeWord (l r x y : UInt8) : UInt32 :=
  let t := r.toUInt32*x.toUInt32+l.toUInt32*y.toUInt32
  t+t
def spanWord (l r x : UInt8) : UInt32 :=
  (l.toUInt32+r.toUInt32)*x.toUInt32
def matchWord (l r : UInt8) : UInt8 := if l=r then 1 else 0
def passiveWord (d m : UInt8) : UInt8 := if m≤d then 1 else 0

theorem nodeRule (l r x y : UInt8) :
    nodeWord l r x y=(let t := r.toUInt32*x.toUInt32+l.toUInt32*y.toUInt32; t+t) := rfl
theorem spanRule (l r x : UInt8) :
    spanWord l r x=(l.toUInt32+r.toUInt32)*x.toUInt32 := rfl
theorem matchRule (l r : UInt8) : matchWord l r=(if l=r then 1 else 0) := rfl
theorem passiveRule (d m : UInt8) : passiveWord d m=(if m≤d then 1 else 0) := rfl

theorem nodeExact (l r x y : UInt8) :
    (nodeWord l r x y).toNat=(r.toNat+r.toNat)*x.toNat+(l.toNat+l.toNat)*y.toNat := by
  rw [nodeRule]
  have e := Reading.sum (Reading.times (Reading.byte r) (Reading.byte x) (by decide))
    (Reading.times (Reading.byte l) (Reading.byte y) (by decide)) (by decide)
  exact (Reading.sum e e (by decide)).left.trans (by
    simp only [-eq_self,nRightDistrib,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm];rfl)
theorem spanExact (l r x : UInt8) :
    (spanWord l r x).toNat=(l.toNat+r.toNat)*x.toNat := by
  rw [spanRule]
  exact (Reading.times (Reading.sum (Reading.byte l) (Reading.byte r) (by decide))
    (Reading.byte x) (by decide)).left

def val (x : UInt8) := Int.ofNat x.toNat
theorem flag (p : Prop) [Decidable p] :
    (if p then (1:UInt8) else 0)=1 ↔ p :=
  ⟨fun h => Decidable.byContradiction (fun n => by
    rw [ite_eq_right n] at h; exact (by decide : (0:UInt8)≠1) h),
   fun h => ite_eq_left h⟩
theorem matchExact (l r : UInt8) :
    matchWord l r=1 ↔ val l=val r := by
  rw [matchRule]
  exact (flag _).trans ⟨congrArg val,fun h => UInt8.toNat_inj.mp (Int.ofNat.inj h)⟩
theorem passExact (d m : UInt8) : passiveWord d m=1 ↔ m.toNat≤d.toNat := by
  rw [passiveRule]
  exact flag (m≤d)
theorem detect (l r : UInt8) :
    matchWord l r=1 ↔ ∀ x, (scatter (val l) (val r) (x,0)).1=0 :=
  (matchExact _ _).trans (matching _ _).symm

abbrev Coeff := UInt8 × Bool
abbrev Command := (Coeff × Coeff) × Wave Int
def signed (p : Bool) (x : Int) := if p then x else -x
def gain (a : Coeff) := signed a.2 (val a.1)
def decode (c : Command) : Signal Int := ((gain c.1.1,gain c.1.2),c.2)
def voltage (l r : UInt8) (w : Wave Int) := Digits.packed (nodeWord l r) w.1 w.2
def span (l r : UInt8) (x : Int) := Digits.signed (spanWord l r) x
def outgoing (l r : UInt8) (w : Wave Int) : Wave Int :=
  let v := voltage l r w
  (v-span l r w.1,v-span l r w.2)
def echo (a : Coeff) (z u : Int) := signed a.2 (span a.1 0 z)+u
def machine (l r : UInt8) (c : Command) (w : Wave Int) : Wave Int :=
  let z := outgoing l r w
  (echo c.1.1 z.1 c.2.1,echo c.1.2 z.2 c.2.2)
def words (l r : UInt8) (c : Nat → Command) (w : Wave Int) : Nat → Wave Int
  | 0 => w
  | n+1 => machine l r (c n) (words l r c w n)

theorem spanInt (l r : UInt8) (x : Int) :
    span l r x=(val l+val r)*x :=
  Digits.times (spanExact l r) x
theorem voltageExact (l r : UInt8) (w : Wave Int) :
    voltage l r w=node (val l) (val r) w := by
  unfold voltage
  rw [Digits.pairLinear (nodeExact l r)]
  change (val r+val r)*w.1+(val l+val l)*w.2 = _
  unfold node
  dsimp only
  rw [add_mul,add_mul,add_assoc,add_left_comm (val r*w.1) (val l*w.2),← add_assoc]
theorem outgoingExact (l r : UInt8) (w : Wave Int) :
    outgoing l r w=scatter (val l) (val r) w := by
  unfold outgoing
  dsimp only
  rw [voltageExact,spanInt,spanInt]
  rfl
theorem echoExact (a : Coeff) (z u : Int) : echo a z u=reflect (gain a) z u := by
  unfold echo gain reflect
  rw [spanInt, show val 0=0 from rfl,add_zero]
  have e (p : Bool) (x : Int) : signed p (x*z)=signed p x*z := by
    cases p with
    | true => rfl
    | false => exact (neg_mul x z).symm
  rw [e]
theorem machineExact (l r : UInt8) (c : Command) (w : Wave Int) :
    machine l r c w=step (val l) (val r) (decode c) w := by
  unfold machine
  dsimp only
  rw [outgoingExact,echoExact,echoExact]
  rfl
theorem wordsExact (l r : UInt8) (c : Nat → Command) (w : Wave Int) :
    Driven (val l) (val r) (fun n => decode (c n)) (words l r c w) :=
  fun n => machineExact l r (c n) (words l r c w n)

theorem damping (d : UInt8) (a : Coeff) (ok : passiveWord d a.1=1) :
    Nonneg (val d*val d-gain a*gain a) := by
  have sq (p : Bool) (x : Int) : signed p x*signed p x=x*x := by
    cases p with
    | true => rfl
    | false => exact (neg_mul x (-x)).trans (by rw [mul_neg,neg_neg])
  unfold gain
  rw [sq]
  have e := (passExact _ _).mp ok
  have h := Radix.restore (Nat.mul_le_mul e e)
  refine ⟨d.toNat*d.toNat-a.1.toNat*a.1.toNat,?_⟩
  apply add_right_cancel (c:=val a.1*val a.1)
  rw [sub_add_cancel]
  exact congrArg Int.ofNat h.symm

theorem readAccount (l r d : UInt8) (c : Nat → Command) (w : Wave Int) (n : Nat) :
    let v := words l r c w
    let cmd := fun i => decode (c i)
    power (val l) (val r) (v n)+loss (val l) (val r) (val d) cmd v n =
    available (val l) (val r) (val d) cmd v n :=
  budget _ _ _ _ _ (wordsExact l r c w) n
theorem readPassive (l r d : UInt8) (c : Nat → Command) (w : Wave Int)
    (n : Nat) (ok : ∀ i, i<n → passiveWord d (c i).1.1.1=1 ∧ passiveWord d (c i).1.2.1=1) :
    let v := words l r c w
    Below (power (val l) (val r) (v n))
      (available (val l) (val r) (val d) (fun i => decode (c i)) v n) :=
  envelope _ _ _ _ _ (wordsExact l r c w) ⟨l.toNat,rfl⟩ ⟨r.toNat,rfl⟩ n
    (fun i h => ⟨damping d (c i).1.1 (ok i h).1,damping d (c i).1.2 (ok i h).2⟩)
theorem readMatched (l r : UInt8) (matched : matchWord l r=1)
    (c : Nat → Command) (w : Wave Int) (n : Nat) :
    let q := val l+val r
    let v := words l r c w
    let t := decode (c n)
    v (n+1)=(reflect t.1.1 (q*(v n).2) t.2.1,reflect t.1.2 (q*(v n).1) t.2.2) :=
  through _ _ ((matchExact _ _).mp matched) _ _ (wordsExact l r c w) n

end Junction

