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

namespace Bar
open Scalar Scalar.CRing
variable {R : Type} [CRing R]
abbrev V (R : Type) := R × R
def shift (p q : V R) := (p.1+q.1,p.2+q.2)
def scaled (a : R) (p : V R) := (a*p.1,a*p.2)
def dot (p q : V R) := p.1*q.1+p.2*q.2
/-- Fixed end nodes, two free axial displacements, three elements of stiffness k,c,k. -/
def internal (k c : R) (u v : V R) :=
  k*dot u v + c*((u.1-u.2)*(v.1-v.2))
def traction (k c : R) (u : V R) :=
  ((k+c)*u.1-c*u.2,(k+c)*u.2-c*u.1)
def determinant (k c : R) := k*(k+c+c)
def response (k c : R) (f : V R) :=
  ((k+c)*f.1+c*f.2,(k+c)*f.2+c*f.1)
def energy (k c : R) (u : V R) := internal k c u u

theorem assembly (k c : R) (u v : V R) :
    internal k c u v=dot (traction k c u) v := by
  obtain ⟨x,y⟩ := u
  obtain ⟨s,t⟩ := v
  exact Scalar.check (plus (prod (atom k) (plus (prod (atom x) (atom s)) (prod (atom y) (atom t)))) (prod (atom c) (prod (minus (atom x) (atom y)) (minus (atom s) (atom t))))) (plus (prod (minus (prod (plus (atom k) (atom c)) (atom x)) (prod (atom c) (atom y))) (atom s)) (prod (minus (prod (plus (atom k) (atom c)) (atom y)) (prod (atom c) (atom x))) (atom t))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem weakStrong (k c : R) (u f : V R) :
    (∀ v, internal k c u v=dot f v) ↔ traction k c u=f := by
  constructor
  · intro h
    have e (x : V R) : dot x (1,0)=x.1 := by rw [dot,mul_one,mul_zero,add_zero]
    have r (x : V R) : dot x (0,1)=x.2 := by rw [dot,mul_one,mul_zero,zero_add]
    have a := h (1,0)
    have b := h (0,1)
    rw [assembly,e,e] at a
    rw [assembly,r,r] at b
    exact Prod.ext a b
  · intro h v
    rw [assembly,h]

theorem solve (k c : R) (f : V R) :
    traction k c (response k c f)=scaled (determinant k c) f := by
  obtain ⟨x,y⟩ := f
  apply Prod.ext
  · exact Scalar.check (minus (prod (plus (atom k) (atom c)) (plus (prod (plus (atom k) (atom c)) (atom x)) (prod (atom c) (atom y)))) (prod (atom c) (plus (prod (plus (atom k) (atom c)) (atom y)) (prod (atom c) (atom x))))) (prod (prod (atom k) (plus (plus (atom k) (atom c)) (atom c))) (atom x)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · exact Scalar.check (minus (prod (plus (atom k) (atom c)) (plus (prod (plus (atom k) (atom c)) (atom y)) (prod (atom c) (atom x)))) (prod (atom c) (plus (prod (plus (atom k) (atom c)) (atom x)) (prod (atom c) (atom y))))) (prod (prod (atom k) (plus (plus (atom k) (atom c)) (atom c))) (atom y)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem recover (k c : R) (u : V R) :
    response k c (traction k c u)=scaled (determinant k c) u := by
  obtain ⟨x,y⟩ := u
  apply Prod.ext
  · exact Scalar.check (plus (prod (plus (atom k) (atom c)) (minus (prod (plus (atom k) (atom c)) (atom x)) (prod (atom c) (atom y)))) (prod (atom c) (minus (prod (plus (atom k) (atom c)) (atom y)) (prod (atom c) (atom x))))) (prod (prod (atom k) (plus (plus (atom k) (atom c)) (atom c))) (atom x)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · exact Scalar.check (plus (prod (plus (atom k) (atom c)) (minus (prod (plus (atom k) (atom c)) (atom y)) (prod (atom c) (atom x)))) (prod (atom c) (minus (prod (plus (atom k) (atom c)) (atom x)) (prod (atom c) (atom y))))) (prod (prod (atom k) (plus (plus (atom k) (atom c)) (atom c))) (atom y)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem linearity (k c : R) (f g : V R) :
    response k c (shift f g)=shift (response k c f) (response k c g) := by
  obtain ⟨x,y⟩ := f
  obtain ⟨s,t⟩ := g
  apply Prod.ext
  · exact Scalar.check (plus (prod (plus (atom k) (atom c)) (plus (atom x) (atom s))) (prod (atom c) (plus (atom y) (atom t)))) (plus (plus (prod (plus (atom k) (atom c)) (atom x)) (prod (atom c) (atom y))) (plus (prod (plus (atom k) (atom c)) (atom s)) (prod (atom c) (atom t)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · exact Scalar.check (plus (prod (plus (atom k) (atom c)) (plus (atom y) (atom t))) (prod (atom c) (plus (atom x) (atom s)))) (plus (plus (prod (plus (atom k) (atom c)) (atom y)) (prod (atom c) (atom x))) (plus (prod (plus (atom k) (atom c)) (atom t)) (prod (atom c) (atom s)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem variations (k c : R) (u v : V R) :
    energy k c (shift u v) =
    energy k c u + (internal k c u v + internal k c (shift u v) v) := by
  obtain ⟨x,y⟩ := u
  obtain ⟨s,t⟩ := v
  have aux (a b : R) : (a+b)*(a+b)=a*a+(a*b+(a+b)*b) :=
    Scalar.check (prod (plus (atom a) (atom b)) (plus (atom a) (atom b))) (plus (prod (atom a) (atom a)) (plus (prod (atom a) (atom b)) (prod (plus (atom a) (atom b)) (atom b)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  have diff : x+s-(y+t)=(x-y)+(s-t) := Scalar.check (minus (plus (atom x) (atom s)) (plus (atom y) (atom t))) (plus (minus (atom x) (atom y)) (minus (atom s) (atom t))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  unfold energy internal dot shift
  dsimp only
  rw [diff,aux x,aux y,aux (x-y)]
  simp only [-eq_self,mul_add,add_assoc,add_comm,add_left_comm]
  rfl

theorem sharp (k c x : R) : energy k c (x,x) = k*dot (x,x) (x,x) := by
  unfold energy internal
  dsimp only
  rw [sub_self,mul_zero,mul_zero,add_zero]

def Above (x y : Int) := ∃ k : Nat, x=y+Int.ofNat k
def Strict (x : Int) := ∃ k : Nat, 0<k ∧ x=Int.ofNat k
theorem square (x : Int) : ∃ k : Nat, x*x=Int.ofNat k ∧ (k=0 → x=0) := by
  cases x with
  | ofNat m =>
    refine ⟨m*m,rfl,?_⟩
    cases m with
    | zero => exact fun _ => rfl
    | succ n => exact fun h => False.elim (Nat.ne_of_gt (Nat.mul_pos (Nat.zero_lt_succ n) (Nat.zero_lt_succ n)) h)
  | negSucc n =>
    exact ⟨(n+1)*(n+1),rfl,fun h => False.elim (Nat.ne_of_gt (Nat.mul_pos (Nat.zero_lt_succ n) (Nat.zero_lt_succ n)) h)⟩

theorem lower (k : Int) (c : Nat) (u : V Int) :
    Above (energy k (Int.ofNat c) u) (k*dot u u) := by
  obtain ⟨m,e,_⟩ := square (u.1-u.2)
  exact ⟨c*m,by rw [energy,internal,e]; rfl⟩

theorem definite (k c : Nat) :
    0<k ↔ ∀ u : V Int, (u.1=0 → u.2=0 → False) →
      Strict (energy (Int.ofNat k) (Int.ofNat c) u) := by
  constructor
  · intro pos u ne
    obtain ⟨s,e⟩ := lower (Int.ofNat k) c u
    obtain ⟨a,h,za⟩ := square u.1
    obtain ⟨b,i,zb⟩ := square u.2
    have p : 0<a+b := Decidable.byCases (p:=a=0)
      (fun z => Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero (fun q => ne (za z) (zb q))) (Nat.le_add_left _ _))
      (fun z => Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero z) (Nat.le_add_right _ _))
    exact ⟨k*(a+b)+s,Nat.lt_of_lt_of_le (Nat.mul_pos pos p) (Nat.le_add_right _ _),
           by rw [e,dot,h,i]; rfl⟩
  · intro ok
    obtain ⟨a,h,e⟩ := ok (1,1) (fun x _ => (by decide : (1:Int)≠0) x)
    rw [sharp] at e
    exact Nat.pos_of_ne_zero (fun z => by
      rw [z] at e
      exact Nat.ne_of_gt h (Int.ofNat.inj (show Int.ofNat a=Int.ofNat 0 from e.symm)))

def load (f : V R) (g : Nat → V R) : Nat → V R
  | 0 => f
  | n+1 => shift (load f g n) (g n)
def path (k c : R) (f : V R) (g : Nat → V R) : Nat → V R
  | 0 => response k c f
  | n+1 => shift (path k c f g n) (response k c (g n))

theorem advance (k c : R) (f : V R) (g : Nat → V R) (n : Nat) :
    path k c f g (n+1)=shift (path k c f g n) (response k c (g n)) := rfl
theorem linearAt (k c : R) (f : V R) (g : Nat → V R) (n : Nat) :
    path k c f g n=response k c (load f g n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [advance,ih,load,linearity]

theorem nodalAt (k c : R) (f : V R) (g : Nat → V R) (n : Nat) :
    traction k c (path k c f g n)=scaled (determinant k c) (load f g n) := by
  rw [linearAt,solve]

theorem virtualAt (k c : R) (f : V R) (g : Nat → V R) (n : Nat) (v : V R) :
    internal k c (path k c f g n) v=dot (scaled (determinant k c) (load f g n)) v :=
  (weakStrong _ _ _ _).mpr (nodalAt k c f g n) v

def work (d : R) (f : V R) (g : Nat → V R) (jump : Nat → V R) : Nat → R
  | 0 => 0
  | n+1 => work d f g jump n +
    (dot (scaled d (load f g n)) (jump n) + dot (scaled d (load f g (n+1))) (jump n))

theorem budgetAt (k c : R) (f : V R) (g : Nat → V R) (n : Nat) :
    energy k c (path k c f g n)=energy k c (response k c f) +
      work (determinant k c) f g (fun t => response k c (g t)) n := by
  induction n with
  | zero => rw [work,add_zero]; rfl
  | succ n ih =>
    rw [work,← add_assoc,← ih,← virtualAt,← virtualAt,advance,variations]

theorem lowerAt (k : Int) (c : Nat) (f : V Int) (g : Nat → V Int) (n : Nat) :
    Above (dot (scaled (determinant k (Int.ofNat c)) (load f g n))
      (path k (Int.ofNat c) f g n))
      (k*dot (path k (Int.ofNat c) f g n) (path k (Int.ofNat c) f g n)) := by
  rw [← virtualAt]
  exact lower _ _ _
end Bar

namespace Bar
open Scalar Scalar.CRing
def diagonalWord (k c x : UInt8) : UInt32 :=
  (k.toUInt32+c.toUInt32)*x.toUInt32
def bondWord (c x : UInt8) : UInt32 := c.toUInt32*x.toUInt32
def divisorWord (k c : UInt8) : UInt32 :=
  k.toUInt32*(k.toUInt32+c.toUInt32+c.toUInt32)
theorem diagonalRule (k c x : UInt8) :
    diagonalWord k c x=(k.toUInt32+c.toUInt32)*x.toUInt32 := rfl
theorem bondRule (c x : UInt8) :
    bondWord c x=c.toUInt32*x.toUInt32 := rfl
theorem divisorRule (k c : UInt8) :
    divisorWord k c=k.toUInt32*(k.toUInt32+c.toUInt32+c.toUInt32) := rfl

theorem diagonalExact (k c x : UInt8) :
    (diagonalWord k c x).toNat=(k.toNat+c.toNat)*x.toNat := by
  rw [diagonalRule]
  exact (Reading.times (Reading.sum (Reading.byte k) (Reading.byte c) (by decide))
    (Reading.byte x) (by decide)).left
theorem bondExact (c x : UInt8) :
    (bondWord c x).toNat=c.toNat*x.toNat := by
  rw [bondRule]
  exact (Reading.times (Reading.byte c) (Reading.byte x) (by decide)).left
theorem divisorExact (k c : UInt8) :
    (divisorWord k c).toNat=k.toNat*(k.toNat+c.toNat+c.toNat) := by
  rw [divisorRule]
  have h := Reading.byte k
  have g := Reading.byte c
  exact (Reading.times h (Reading.sum (Reading.sum h g (by decide)) g (by decide)) (by decide)).left

def field (k : UInt8) := Int.ofNat k.toNat
def divisor (k c : UInt8) := Int.ofNat (divisorWord k c).toNat
def inverse (k c : UInt8) (u : V Int) :=
  (Digits.signed (diagonalWord k c) u.1 + Digits.signed (bondWord c) u.2,
   Digits.signed (diagonalWord k c) u.2 + Digits.signed (bondWord c) u.1)
def direct (k c : UInt8) (u : V Int) :=
  (Digits.signed (diagonalWord k c) u.1 - Digits.signed (bondWord c) u.2,
   Digits.signed (diagonalWord k c) u.2 - Digits.signed (bondWord c) u.1)
def words (k c : UInt8) (f : V Int) (g : Nat → V Int) : Nat → V Int
  | 0 => inverse k c f
  | n+1 => shift (words k c f g n) (inverse k c (g n))

theorem divisorLaw (k c : UInt8) :
    divisor k c=determinant (field k) (field c) := by
  rw [divisor,divisorExact]; rfl
theorem divisorPositive (k c : UInt8) (pos : 0<k.toNat) : Strict (divisor k c) := by
  rw [divisor,divisorExact]
  exact ⟨_,Nat.mul_pos pos (Nat.lt_of_lt_of_le pos
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))),rfl⟩
theorem inverseExact (k c : UInt8) (u : V Int) :
    inverse k c u=response (field k) (field c) u := by
  unfold inverse
  rw [Digits.times (diagonalExact k c),Digits.times (bondExact c),
    Digits.times (diagonalExact k c),Digits.times (bondExact c)]
  rfl
theorem directExact (k c : UInt8) (u : V Int) :
    direct k c u=traction (field k) (field c) u := by
  unfold direct
  rw [Digits.times (diagonalExact k c),Digits.times (bondExact c),
    Digits.times (diagonalExact k c),Digits.times (bondExact c)]
  rfl
theorem wordsExact (k c : UInt8) (f : V Int) (g : Nat → V Int) (n : Nat) :
    words k c f g n=path (field k) (field c) f g n := by
  induction n with
  | zero => exact inverseExact _ _ _
  | succ n ih => rw [words,ih,inverseExact,advance]

theorem readNodal (k c : UInt8) (f : V Int) (g : Nat → V Int) (n : Nat) :
    direct k c (words k c f g n)=scaled (divisor k c) (load f g n) := by
  rw [directExact,wordsExact,divisorLaw]
  exact nodalAt _ _ _ _ _
theorem readVirtual (k c : UInt8) (f : V Int) (g : Nat → V Int) (n : Nat) (v : V Int) :
    internal (field k) (field c) (words k c f g n) v =
    dot (scaled (divisor k c) (load f g n)) v := by
  rw [wordsExact,divisorLaw]
  exact virtualAt _ _ _ _ _ _
theorem workExact (k c : UInt8) (f : V Int) (g : Nat → V Int) (n : Nat) :
    work (determinant (field k) (field c)) f g (fun t => inverse k c (g t)) n =
    work (determinant (field k) (field c)) f g (fun t => response (field k) (field c) (g t)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [work,ih,work,inverseExact]
theorem readBudget (k c : UInt8) (f : V Int) (g : Nat → V Int) (n : Nat) :
    energy (field k) (field c) (words k c f g n)=
    energy (field k) (field c) (inverse k c f)+
    work (divisor k c) f g (fun t => inverse k c (g t)) n := by
  rw [wordsExact,divisorLaw,inverseExact]
  rw [workExact]
  exact budgetAt _ _ _ _ _
theorem readLower (k c : UInt8) (f : V Int) (g : Nat → V Int) (n : Nat) :
    Above (dot (scaled (divisor k c) (load f g n)) (words k c f g n))
      (field k*dot (words k c f g n) (words k c f g n)) := by
  rw [wordsExact,divisorLaw]
  exact lowerAt _ _ _ _ _
theorem casesAt :
    words 2 3 (1,-2) (fun _ => (2,1)) 2=(25,15) ∧
    direct 0 3 (7,7)=(0,0) ∧ divisor 0 3=0 ∧ divisor 2 3=16 :=
  ⟨rfl,rfl,rfl,rfl⟩
end Bar
