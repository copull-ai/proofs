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

end Lanes

namespace Tellegen
open Scalar Scalar.CRing Ledger
variable {R X E : Type} [CRing R]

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


abbrev Graph (E X : Type) := (E → X) × (E → X)
abbrev Chain (E R : Type) := List (E × R)
def drop (G : Graph E X) (v : X → R) (e : E) := v (G.1 e)-v (G.2 e)
def work (u : E → R) (c : Chain E R) := total (fun a => u a.1*a.2) c
def oppose (b : Chain E R) : Chain E R → Chain E R
  | [] => b
  | (e,i) :: a => (e,-i) :: oppose b a

theorem workCons (u : E → R) (e : E) (i : R) (c : Chain E R) :
    work u ((e,i)::c)=u e*i+work u c := rfl
theorem workOppose (u : E → R) (b a : Chain E R) :
    work u (oppose b a)=work u b-work u a := by
  induction a with
  | nil =>
    have z : -(0:R)=0 := by rw [← add_zero (-(0:R)), neg_add_self]
    change work u b=work u b-0
    rw [sub_eq,z,add_zero]
  | cons k a ih =>
    obtain ⟨e,i⟩ := k
    rw [oppose,workCons,workCons,ih,sub_eq,sub_eq,mul_neg,neg_add,add_left_comm]

variable [DecidableEq X]
def incidence (G : Graph E X) (p : X) (e : E) : R :=
  probe (G.1 e) p - probe (G.2 e) p
def net (G : Graph E X) (c : Chain E R) (p : X) :=
  work (incidence G p) c
def KCL (G : Graph E X) (c : Chain E R) := ∀ p, net G c p=0
def KVL (G : Graph E X) (u : E → R) := ∃ v, ∀ e, u e=drop G v e

omit [DecidableEq X] in
theorem zeroTotal (ps : List X) : total (fun _ : X => (0:R)) ps=0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [total,zero_add,ih]

theorem single (G : Graph E X) (ps : List X) (complete : ∀ p, once p ps)
    (v : X → R) (e : E) (i : R) :
    total (fun p => v p*(incidence G p e*i)) ps=drop G v e*i := by
  have law (p : X) :
      v p*(incidence G p e*i) =
      i*(v p*probe (G.1 e) p-v p*probe (G.2 e) p) := by
    have group (a b c : R) : a*((b-c)*i)=i*(a*b-a*c) :=
      Scalar.check (prod (atom a) (prod (minus (atom b) (atom c)) (atom i))) (prod (atom i) (minus (prod (atom a) (atom b)) (prod (atom a) (atom c)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
    exact group _ _ _
  rw [equal law,stretch,deduct,uniquePoint ps _ v (complete _),
    uniquePoint ps _ v (complete _),mul_comm]
  rfl

theorem transfer (G : Graph E X) (ps : List X) (complete : ∀ p, once p ps)
    (v : X → R) (c : Chain E R) :
    work (drop G v) c=total (fun p => v p*net G c p) ps := by
  induction c with
  | nil =>
    have z (p : X) : v p*net G ([] : Chain E R) p=0 := mul_zero _
    rw [equal z,zeroTotal]
    rfl
  | cons a c ih =>
    obtain ⟨e,i⟩ := a
    have h (p : X) : v p*net G ((e,i)::c) p =
        v p*(incidence G p e*i)+v p*net G c p := mul_add _ _ _
    rw [workCons,equal h,join,single G ps complete,ih]

theorem tellegen (G : Graph E X) (ps : List X) (complete : ∀ p, once p ps)
    (u : E → R) (c : Chain E R) (volt : KVL G u) (flow : KCL G c) :
    work u c=0 := by
  obtain ⟨v,h⟩ := volt
  have a : work u c=work (drop G v) c :=
    equal (fun t : E × R => congrArg (fun z => z*t.2) (h t.1)) c
  have e (p : X) : v p*net G c p=0 := by rw [flow,mul_zero]
  rw [a,transfer G ps complete,equal e,zeroTotal]

theorem symmetric (p q : X) : probe p q=(probe q p : R) := by
  unfold probe
  exact Decidable.byCases (p:=q=p)
    (fun h => by rw [h])
    (fun h => by rw [ite_eq_right h,ite_eq_right (show p≠q from fun t => h t.symm)])

theorem currentIff (G : Graph E X) (ps : List X) (complete : ∀ p, once p ps)
    (c : Chain E R) : (∀ v, work (drop G v) c=0) ↔ KCL G c := by
  constructor
  · intro h p
    have lemma (a : E × R) :
        incidence G p a.1*a.2=drop G (probe p) a.1*a.2 := by
      unfold incidence drop
      rw [symmetric (G.1 a.1),symmetric (G.2 a.1)]
    exact (equal lemma c).trans (h (probe p))
  · intro h v
    exact tellegen G ps complete (drop G v) c ⟨v,fun _ => rfl⟩ h

def routes (G : Graph E X) (root : X) (path : X → Chain E R) :=
  ∀ x p, net G (path x) p=probe x p-probe root p
def loop (G : Graph E X) (path : X → Chain E R) (e : E) :=
  (e,(1:R)) :: oppose (path (G.2 e)) (path (G.1 e))
omit [DecidableEq X] in
theorem loopLaw (G : Graph E X) (path : X → Chain E R) (u : E → R) (e : E) :
    work u (loop G path e) =
      u e+(work u (path (G.2 e))-work u (path (G.1 e))) := by
  unfold loop
  rw [workCons,workOppose,mul_one]
theorem loopBalanced (G : Graph E X) (root : X) (path : X → Chain E R)
    (h : routes G root path) (e : E) : KCL G (loop G path e) := by
  intro p
  unfold net
  unfold routes net at h
  rw [loopLaw,h,h]
  have z (a b c : R) : a-b+(b-c-(a-c))=0 := Scalar.check (plus (minus (atom a) (atom b)) (minus (minus (atom b) (atom c)) (minus (atom a) (atom c)))) (atom (0:R)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  exact z _ _ _

theorem voltageIff (G : Graph E X) (ps : List X) (complete : ∀ p, once p ps)
    (root : X) (path : X → Chain E R) (h : routes G root path) (u : E → R) :
    (∀ c, KCL G c → work u c=0) ↔ KVL G u := by
  constructor
  · intro t
    refine ⟨fun p => work u (path p),fun e => ?_⟩
    have q := t (loop G path e) (loopBalanced G root path h e)
    rw [loopLaw] at q
    have law (a b c : R) : a-(b-c)=a+(c-b) := Scalar.check (minus (atom a) (minus (atom b) (atom c))) (plus (atom a) (minus (atom c) (atom b))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
    apply eq_of_sub_eq_zero
    unfold drop
    rw [law]
    exact q
  · exact fun v c h => tellegen G ps complete _ _ v h
end Tellegen


namespace Tellegen
open Scalar Scalar.CRing Ledger
variable {R X E : Type} [CRing R]
abbrev Input (E X R : Type) := Chain E R × (X → R)
def midpoint (q : Nat → X → R) (n : Nat) (p : X) := q (n+1) p+q n p
def stored (ps : List X) (x : X → R) := total (fun p => x p*x p) ps
def port (ps : List X) (v j : X → R) := total (fun p => v p*j p) ps
def prefixSum (a : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => prefixSum a n+a n

theorem squareGain (x y : R) : (y+x)*(y-x)+x*x=y*y := Scalar.check (plus (prod (plus (atom y) (atom x)) (minus (atom y) (atom x))) (prod (atom x) (atom x))) (prod (atom y) (atom y)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

variable [DecidableEq X]
def step (G : Graph E X) (i : Input E X R) (x : X → R) (p : X) :=
  x p+i.2 p-net G i.1 p
def history (G : Graph E X) (s : Nat → Input E X R) (x : X → R) : Nat → X → R
  | 0 => x
  | n+1 => step G (s n) (history G s x n)
def Driven (G : Graph E X) (s : Nat → Input E X R) (q : Nat → X → R) :=
  ∀ n p, q (n+1) p=step G (s n) (q n) p
theorem advance (G : Graph E X) (s : Nat → Input E X R) (x : X → R) :
    Driven G s (history G s x) := fun _ _ => rfl
theorem currentAt (G : Graph E X) (s : Nat → Input E X R) (q : Nat → X → R)
    (trace : Driven G s q) (n : Nat) (p : X) :
    net G (s n).1 p+(q (n+1) p-q n p)=(s n).2 p := by
  have law (a b c : R) : c+(a+b-c-a)=b := Scalar.check (plus (atom c) (minus (minus (plus (atom a) (atom b)) (atom c)) (atom a))) (atom b) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  rw [trace]
  exact law _ _ _
theorem exchange (G : Graph E X) (ps : List X) (complete : ∀ p, once p ps)
    (s : Nat → Input E X R) (q : Nat → X → R)
    (trace : Driven G s q) (n : Nat) (v : X → R) :
    work (drop G v) (s n).1 + total (fun p => v p*(q (n+1) p-q n p)) ps =
    port ps v (s n).2 := by
  rw [transfer G ps complete,← join]
  apply equal
  intro p
  rw [← mul_add,currentAt G s q trace]
theorem capacitor (G : Graph E X) (ps : List X) (complete : ∀ p, once p ps)
    (s : Nat → Input E X R) (q : Nat → X → R)
    (trace : Driven G s q) (n : Nat) :
    stored ps (q (n+1)) + work (drop G (midpoint q n)) (s n).1 =
    stored ps (q n)+port ps (midpoint q n) (s n).2 := by
  have e : total (fun p => midpoint q n p*(q (n+1) p-q n p)) ps +
      stored ps (q n)=stored ps (q (n+1)) := by
    unfold stored midpoint
    rw [← join]
    exact equal (fun p => squareGain (q n p) (q (n+1) p)) ps
  rw [← e,add_comm _ (stored ps (q n)),add_assoc,
    add_comm _ (work _ _),exchange G ps complete s q trace]

theorem balance (G : Graph E X) (ps : List X) (complete : ∀ p, once p ps)
    (s : Nat → Input E X R) (q : Nat → X → R)
    (trace : Driven G s q) (n : Nat) :
    stored ps (q n)+prefixSum (fun t => work (drop G (midpoint q t)) (s t).1) n =
    stored ps (q 0)+prefixSum (fun t => port ps (midpoint q t) (s t).2) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixSum,prefixSum,add_comm (prefixSum _ n) (work _ _),← add_assoc,
      capacitor G ps complete s q trace,add_assoc,add_comm (port _ _ _),← add_assoc,ih,add_assoc]

theorem closedAt (G : Graph E X) (ps : List X) (complete : ∀ p, once p ps)
    (s : Nat → Input E X R) (q : Nat → X → R)
    (trace : Driven G s q) (n : Nat) :
    (∀ v, work (drop G v) (s n).1=0) ↔
      ∀ p, q (n+1) p-q n p=(s n).2 p := by
  constructor
  · intro h p
    have e := currentAt G s q trace n p
    rwa [(currentIff G ps complete _).mp h p,zero_add] at e
  · intro h
    apply (currentIff G ps complete _).mpr
    intro p
    have e := currentAt G s q trace n p
    rw [h] at e
    exact add_right_cancel (e.trans (zero_add _).symm)
end Tellegen


namespace Tellegen
open Scalar Scalar.CRing Ledger
variable {R X E : Type} [CRing R]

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

theorem wordDiff (a v : UInt8) (h : v≤a) : (a-v).toNat = a.toNat-v.toNat :=
  boundedDiff (a:=a.toNat) (v:=v.toNat) (n:=255) h (UInt8.toNat_lt a)


def routeWord (p q i : UInt8) : UInt8 := if p=q then i else 0
def branchWord (a b i : UInt8) : UInt32 :=
  (a.toUInt32+((255:UInt8)-b).toUInt32)*i.toUInt32
def pointWord (v i : UInt8) : UInt16 := v.toUInt16*i.toUInt16

theorem routeRule (p q i : UInt8) : routeWord p q i=(if p=q then i else 0) := rfl
theorem branchRule (a b i : UInt8) :
    branchWord a b i=(a.toUInt32+((255:UInt8)-b).toUInt32)*i.toUInt32 := rfl
theorem pointRule (v i : UInt8) : pointWord v i=v.toUInt16*i.toUInt16 := rfl
theorem routeExact (p q i : UInt8) :
    (routeWord p q i).toNat=(if p=q then i.toNat else 0) := by
  rw [routeRule]
  exact Decidable.byCases (p:=p=q)
    (fun h => by rw [ite_eq_left h,ite_eq_left h])
    (fun h => by rw [ite_eq_right h,ite_eq_right h]; rfl)
theorem pointExact (v i : UInt8) : (pointWord v i).toNat=v.toNat*i.toNat := by
  rw [pointRule]
  have h := Nat.mul_le_mul (Reading.byte v).right (Reading.byte i).right
  exact Reading.noWrap (Nat.lt_of_le_of_lt h (by decide : 255*255<65536))
theorem branchExact (a b i : UInt8) :
    (branchWord a b i).toNat=(a.toNat+(255-b.toNat))*i.toNat := by
  rw [branchRule]
  have h := (Reading.times
    (Reading.sum (Reading.byte a) (Reading.byte ((255:UInt8)-b)) (by decide))
    (Reading.byte i) (by decide)).left
  have ok : b≤(255:UInt8) := (Reading.byte b).right
  rw [wordDiff _ _ ok] at h
  exact h

def segment (i x y : UInt8) :=
  Lanes.cast (branchWord x y i).toNat-Lanes.cast (branchWord 0 0 i).toNat
def debit (x y i : Int) :=
  Lanes.extend (fun k _ => Lanes.extend (segment k) x y) i 0
def amount (p q : UInt8) (i : Int) :=
  Digits.signed (fun a => (routeWord p q a).toUInt32) i
def reading (v i : Int) := Lanes.binary pointWord v i

theorem segmentExact (i x y : UInt8) :
    segment i x y=Lanes.digit x*Lanes.digit i+Lanes.digit y*(-Lanes.digit i) := by
  have back : Lanes.cast (255-y.toNat)=Lanes.cast 255-Lanes.digit y := by
    apply add_right_cancel (c:=Lanes.digit y)
    rw [sub_add_cancel]
    exact congrArg Lanes.cast (Radix.restore (Reading.byte y).right)
  have law (a b c d : Int) : (a+(b-c))*d-b*d=a*d+c*(-d) :=
    Scalar.check (minus (prod (plus (atom a) (minus (atom b) (atom c))) (atom d)) (prod (atom b) (atom d))) (plus (prod (atom a) (atom d)) (prod (atom c) (flip (atom d)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  unfold segment
  rw [branchExact,branchExact]
  change (Lanes.digit x+Lanes.cast (255-y.toNat))*Lanes.digit i-
    Lanes.cast 255*Lanes.digit i=_
  rw [back,law]
theorem debitExact (x y i : Int) : debit x y i=(x-y)*i := by
  have law (a b : UInt8) :
      Lanes.extend (segment a) x y=Lanes.digit a*(x-y)+Lanes.digit b*0 := by
    rw [Lanes.exactPair (segmentExact a),mul_zero,add_zero,sub_eq,mul_add,
      mul_comm x,mul_neg y,mul_neg,mul_comm y]
  unfold debit
  rw [Lanes.exactPair law,mul_zero,add_zero,mul_comm]
theorem readingExact (v i : Int) : reading v i=v*i := Lanes.binaryExact pointExact _ _
theorem amountExact (p q : UInt8) (i : Int) :
    amount p q i=(if p=q then (1:Int) else 0)*i := by
  let k := if p=q then (1:Nat) else 0
  have pick (a : UInt8) : (routeWord p q a).toUInt32.toNat=k*a.toNat := by
    change (routeWord p q a).toNat=_
    rw [routeExact]
    unfold k
    exact Decidable.byCases (p:=p=q)
      (fun h => by rw [ite_eq_left h,ite_eq_left h,Nat.one_mul])
      (fun h => by rw [ite_eq_right h,ite_eq_right h,Nat.zero_mul])
  unfold amount
  rw [Digits.times pick]
  unfold k
  exact Decidable.byCases (p:=p=q)
    (fun h => by rw [ite_eq_left h,ite_eq_left h]; rfl)
    (fun h => by rw [ite_eq_right h,ite_eq_right h]; rfl)
end Tellegen


namespace Tellegen
open Scalar Scalar.CRing Ledger
variable {X E : Type}

def Faithful (key : X → UInt8) := ∀ p q, key p=key q → p=q
def collected (G : Graph E X) (key : X → UInt8) (c : Chain E Int) (p : X) :=
  total (fun t => amount (key p) (key (G.1 t.1)) t.2 -
    amount (key p) (key (G.2 t.1)) t.2) c
def measured (G : Graph E X) (v : X → Int) (c : Chain E Int) :=
  total (fun t => debit (v (G.1 t.1)) (v (G.2 t.1)) t.2) c
def supply (ps : List X) (u j : X → Int) := total (fun p => reading (u p) (j p)) ps
def words (G : Graph E X) (key : X → UInt8) (s : Nat → Input E X Int) (x : X → Int) :
    Nat → X → Int
  | 0 => x
  | n+1 => fun p => words G key s x n p+(s n).2 p-collected G key (s n).1 p

theorem measuredExact (G : Graph E X) (v : X → Int) (c : Chain E Int) :
    measured G v c=work (drop G v) c :=
  equal (fun a : E × Int => debitExact (v (G.1 a.1)) (v (G.2 a.1)) a.2) c
theorem supplyExact (ps : List X) (u j : X → Int) : supply ps u j=port ps u j :=
  equal (fun p => readingExact (u p) (j p)) ps
theorem prefixExact (a b : Nat → Int) (e : ∀ t, a t=b t) (n : Nat) :
    prefixSum a n=prefixSum b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prefixSum,prefixSum,e,ih]

variable [DecidableEq X]
theorem routed (key : X → UInt8) (ok : Faithful key) (p q : X) (i : Int) :
    amount (key p) (key q) i=probe q p*i := by
  rw [amountExact]
  unfold probe
  exact Decidable.byCases (p:=p=q)
    (fun h => by rw [h,ite_eq_left (Eq.refl (key q)),ite_eq_left (Eq.refl q)])
    (fun h => by rw [ite_eq_right (show key p≠key q from fun e => h (ok p q e)),
      ite_eq_right h])
theorem collectedExact (G : Graph E X) (key : X → UInt8) (ok : Faithful key)
    (c : Chain E Int) (p : X) : collected G key c p=net G c p := by
  unfold collected net work
  apply equal
  intro t
  rw [routed key ok,routed key ok]
  unfold incidence
  rw [sub_eq,sub_eq,add_mul,neg_mul]
theorem wordsExact (G : Graph E X) (key : X → UInt8) (ok : Faithful key)
    (s : Nat → Input E X Int) (x : X → Int) : Driven G s (words G key s x) := by
  intro n p
  rw [words]
  dsimp only
  rw [collectedExact G key ok]
  rfl

theorem readPower (G : Graph E X) (ps : List X) (complete : ∀ p, once p ps)
    (key : X → UInt8) (ok : Faithful key) (s : Nat → Input E X Int) (x : X → Int)
    (n : Nat) (v : X → Int) :
    let q := words G key s x
    measured G v (s n).1 + supply ps v (fun p => q (n+1) p-q n p) =
    supply ps v (s n).2 := by
  dsimp only
  rw [measuredExact,supplyExact,supplyExact]
  exact exchange G ps complete s _ (wordsExact G key ok s x) n v

theorem readOrthogonal (G : Graph E X) (ps : List X) (complete : ∀ p, once p ps)
    (key : X → UInt8) (ok : Faithful key) (s : Nat → Input E X Int) (x : X → Int)
    (n : Nat) :
    let q := words G key s x
    (∀ v, measured G v (s n).1=0) ↔
      ∀ p, q (n+1) p-q n p=(s n).2 p := by
  have law := closedAt G ps complete s _ (wordsExact G key ok s x) n
  exact ⟨fun h => law.mp (fun v => (measuredExact G v _).symm.trans (h v)),
    fun h v => (measuredExact G v _).trans (law.mpr h v)⟩

theorem readBalance (G : Graph E X) (ps : List X) (complete : ∀ p, once p ps)
    (key : X → UInt8) (ok : Faithful key) (s : Nat → Input E X Int) (x : X → Int)
    (n : Nat) :
    let q := words G key s x
    supply ps (q n) (q n)+prefixSum (fun t => measured G (midpoint q t) (s t).1) n =
    supply ps x x+prefixSum (fun t => supply ps (midpoint q t) (s t).2) n := by
  let q := words G key s x
  have a := prefixExact (fun t => measured G (midpoint q t) (s t).1)
    (fun t => work (drop G (midpoint q t)) (s t).1)
    (fun t => measuredExact G (midpoint q t) (s t).1) n
  have b := prefixExact (fun t => supply ps (midpoint q t) (s t).2)
    (fun t => port ps (midpoint q t) (s t).2)
    (fun t => supplyExact ps (midpoint q t) (s t).2) n
  dsimp only
  rw [supplyExact,supplyExact,a,b]
  exact balance G ps complete s q (wordsExact G key ok s x) n
end Tellegen


namespace Tellegen
theorem collision :
    let G : Graph Unit Bool := (fun _ => false,fun _ => true)
    let c : Chain Unit Int := [((),1)]
    net G c false=1 ∧ collected G (fun _ => 0) c false=0 ∧
    measured G (fun k => if k then 0 else 1) c=1 := ⟨rfl,rfl,rfl⟩
end Tellegen

