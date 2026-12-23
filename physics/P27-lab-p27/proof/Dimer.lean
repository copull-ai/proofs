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

namespace Dimer
open Scalar Scalar.CRing
variable {R : Type} [CRing R]
abbrev V (R : Type) := R × R
abbrev State (R : Type) := V R × V R
def square (x : V R) := x.1*x.1+x.2*x.2
def inner (p q : State R) :=
  p.1.1*q.1.1+p.1.2*q.1.2+p.2.1*q.2.1+p.2.2*q.2.2
def phase (p : State R) := ((-p.1.2,p.1.1),(-p.2.2,p.2.1))
def complexInner (p q : State R) := (inner p q,inner (phase p) q)
def probability (p : State R) := inner p p

/-- Numerator of t I - i (r Z + s X), with a complex pair at each site. -/
def act (t r s : R) (p : State R) :=
  ((t*p.1.1+r*p.1.2+s*p.2.2,t*p.1.2-r*p.1.1-s*p.2.1),
   (t*p.2.1+s*p.1.2-r*p.2.2,t*p.2.2-s*p.1.1+r*p.2.1))
def scale (a : R) (p : State R) :=
  ((a*p.1.1,a*p.1.2),(a*p.2.1,a*p.2.2))
def mass (t r s : R) := t*t+r*r+s*s

theorem complexLinear (t r s : R) (p : State R) :
    phase (act t r s p)=act t r s (phase p) := by
  obtain ⟨⟨x,y⟩,⟨z,w⟩⟩ := p
  apply Prod.ext
  · apply Prod.ext
    · exact Scalar.check (flip (minus (minus (prod (atom t) (atom y)) (prod (atom r) (atom x))) (prod (atom s) (atom z)))) (plus (plus (prod (atom t) (flip (atom y))) (prod (atom r) (atom x))) (prod (atom s) (atom z))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
    · exact Scalar.check (plus (plus (prod (atom t) (atom x)) (prod (atom r) (atom y))) (prod (atom s) (atom w))) (minus (minus (prod (atom t) (atom x)) (prod (atom r) (flip (atom y)))) (prod (atom s) (flip (atom w)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · apply Prod.ext
    · exact Scalar.check (flip (plus (minus (prod (atom t) (atom w)) (prod (atom s) (atom x))) (prod (atom r) (atom z)))) (minus (plus (prod (atom t) (flip (atom w))) (prod (atom s) (atom x))) (prod (atom r) (atom z))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
    · exact Scalar.check (minus (plus (prod (atom t) (atom z)) (prod (atom s) (atom y))) (prod (atom r) (atom w))) (plus (minus (prod (atom t) (atom z)) (prod (atom s) (flip (atom y)))) (prod (atom r) (flip (atom w)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem adjoint (t r s : R) (p q : State R) :
    inner (act t r s p) q=inner p (act t (-r) (-s) q) := by
  obtain ⟨⟨x,y⟩,⟨z,w⟩⟩ := p
  obtain ⟨⟨h,i⟩,⟨j,k⟩⟩ := q
  exact Scalar.check (plus (plus (plus (prod (plus (plus (prod (atom t) (atom x)) (prod (atom r) (atom y))) (prod (atom s) (atom w))) (atom h)) (prod (minus (minus (prod (atom t) (atom y)) (prod (atom r) (atom x))) (prod (atom s) (atom z))) (atom i))) (prod (minus (plus (prod (atom t) (atom z)) (prod (atom s) (atom y))) (prod (atom r) (atom w))) (atom j))) (prod (plus (minus (prod (atom t) (atom w)) (prod (atom s) (atom x))) (prod (atom r) (atom z))) (atom k))) (plus (plus (plus (prod (atom x) (plus (plus (prod (atom t) (atom h)) (prod (flip (atom r)) (atom i))) (prod (flip (atom s)) (atom k)))) (prod (atom y) (minus (minus (prod (atom t) (atom i)) (prod (flip (atom r)) (atom h))) (prod (flip (atom s)) (atom j))))) (prod (atom z) (minus (plus (prod (atom t) (atom j)) (prod (flip (atom s)) (atom i))) (prod (flip (atom r)) (atom k))))) (prod (atom w) (plus (minus (prod (atom t) (atom k)) (prod (flip (atom s)) (atom h))) (prod (flip (atom r)) (atom j))))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem reverse (t r s : R) (p : State R) :
    act t (-r) (-s) (act t r s p)=scale (mass t r s) p := by
  obtain ⟨⟨x,y⟩,⟨z,w⟩⟩ := p
  apply Prod.ext
  · apply Prod.ext
    · exact Scalar.check (plus (plus (prod (atom t) (plus (plus (prod (atom t) (atom x)) (prod (atom r) (atom y))) (prod (atom s) (atom w)))) (prod (flip (atom r)) (minus (minus (prod (atom t) (atom y)) (prod (atom r) (atom x))) (prod (atom s) (atom z))))) (prod (flip (atom s)) (plus (minus (prod (atom t) (atom w)) (prod (atom s) (atom x))) (prod (atom r) (atom z))))) (prod (plus (plus (prod (atom t) (atom t)) (prod (atom r) (atom r))) (prod (atom s) (atom s))) (atom x)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
    · exact Scalar.check (minus (minus (prod (atom t) (minus (minus (prod (atom t) (atom y)) (prod (atom r) (atom x))) (prod (atom s) (atom z)))) (prod (flip (atom r)) (plus (plus (prod (atom t) (atom x)) (prod (atom r) (atom y))) (prod (atom s) (atom w))))) (prod (flip (atom s)) (minus (plus (prod (atom t) (atom z)) (prod (atom s) (atom y))) (prod (atom r) (atom w))))) (prod (plus (plus (prod (atom t) (atom t)) (prod (atom r) (atom r))) (prod (atom s) (atom s))) (atom y)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · apply Prod.ext
    · exact Scalar.check (minus (plus (prod (atom t) (minus (plus (prod (atom t) (atom z)) (prod (atom s) (atom y))) (prod (atom r) (atom w)))) (prod (flip (atom s)) (minus (minus (prod (atom t) (atom y)) (prod (atom r) (atom x))) (prod (atom s) (atom z))))) (prod (flip (atom r)) (plus (minus (prod (atom t) (atom w)) (prod (atom s) (atom x))) (prod (atom r) (atom z))))) (prod (plus (plus (prod (atom t) (atom t)) (prod (atom r) (atom r))) (prod (atom s) (atom s))) (atom z)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
    · exact Scalar.check (plus (minus (prod (atom t) (plus (minus (prod (atom t) (atom w)) (prod (atom s) (atom x))) (prod (atom r) (atom z)))) (prod (flip (atom s)) (plus (plus (prod (atom t) (atom x)) (prod (atom r) (atom y))) (prod (atom s) (atom w))))) (prod (flip (atom r)) (minus (plus (prod (atom t) (atom z)) (prod (atom s) (atom y))) (prod (atom r) (atom w))))) (prod (plus (plus (prod (atom t) (atom t)) (prod (atom r) (atom r))) (prod (atom s) (atom s))) (atom w)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem realInner (t r s : R) (p q : State R) :
    inner (act t r s p) (act t r s q)=mass t r s*inner p q := by
  rw [adjoint,reverse]
  unfold inner scale
  dsimp only
  rw [mul_left_comm _ (mass t r s),mul_left_comm p.1.2 (mass t r s),
    mul_left_comm p.2.1 (mass t r s),mul_left_comm p.2.2 (mass t r s),
    ← mul_add,← mul_add,← mul_add]

theorem criterion (t r s d : R) :
    (∀ p : State R, probability (act t r s p)=d*d*probability p) ↔ mass t r s=d*d := by
  constructor
  · intro h
    have e := h ((1,0),(0,0))
    unfold probability at e
    rw [realInner] at e
    have one : inner (((1:R),0),(0,0)) ((1,0),(0,0))=1 := by
      unfold inner
      dsimp only
      rw [mul_one,mul_zero,add_zero,add_zero,add_zero]
    rw [one,mul_one,mul_one] at e
    exact e
  · intro h p
    rw [probability,probability,realInner,h]

def radius (d a b : R) := d*d+a*a+b*b
def center (d a b : R) := d*d-a*a-b*b
def turn (d a : R) := (d+d)*a
def step (d a b : R) := act (center d a b) (turn d a) (turn d b)

theorem identity (d a b : R) :
    mass (center d a b) (turn d a) (turn d b)=radius d a b*radius d a b :=
  Scalar.check (plus (plus (prod (minus (minus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b))) (minus (minus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b)))) (prod (prod (plus (atom d) (atom d)) (atom a)) (prod (plus (atom d) (atom d)) (atom a)))) (prod (prod (plus (atom d) (atom d)) (atom b)) (prod (plus (atom d) (atom d)) (atom b)))) (prod (plus (plus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b))) (plus (plus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem unitary (d a b : R) (p q : State R) :
    inner (step d a b p) (step d a b q)=radius d a b*radius d a b*inner p q := by
  rw [step,realInner,identity]

/-- At one site, d (q-Dp) = -i [a (q+Dp) + b (v+Du)]. -/
def site (d a b m : R) (p u q v : V R) :=
  d*(q.1-m*p.1)=a*(q.2+m*p.2)+b*(v.2+m*u.2) ∧
  d*(q.2-m*p.2)=-(a*(q.1+m*p.1)+b*(v.1+m*u.1))
def equation (d a b : R) (p q : State R) :=
  site d a b (radius d a b) p.1 p.2 q.1 q.2 ∧
  site d (-a) b (radius d a b) p.2 p.1 q.2 q.1

theorem midpoint (d a b : R) (p : State R) : equation d a b p (step d a b p) := by
  obtain ⟨⟨x,y⟩,⟨z,w⟩⟩ := p
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact Scalar.check (prod (atom d) (minus (plus (plus (prod (minus (minus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b))) (atom x)) (prod (prod (plus (atom d) (atom d)) (atom a)) (atom y))) (prod (prod (plus (atom d) (atom d)) (atom b)) (atom w))) (prod (plus (plus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b))) (atom x)))) (plus (prod (atom a) (plus (minus (minus (prod (minus (minus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b))) (atom y)) (prod (prod (plus (atom d) (atom d)) (atom a)) (atom x))) (prod (prod (plus (atom d) (atom d)) (atom b)) (atom z))) (prod (plus (plus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b))) (atom y)))) (prod (atom b) (plus (plus (minus (prod (minus (minus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b))) (atom w)) (prod (prod (plus (atom d) (atom d)) (atom b)) (atom x))) (prod (prod (plus (atom d) (atom d)) (atom a)) (atom z))) (prod (plus (plus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b))) (atom w))))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · exact Scalar.check (prod (atom d) (minus (minus (minus (prod (minus (minus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b))) (atom y)) (prod (prod (plus (atom d) (atom d)) (atom a)) (atom x))) (prod (prod (plus (atom d) (atom d)) (atom b)) (atom z))) (prod (plus (plus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b))) (atom y)))) (flip (plus (prod (atom a) (plus (plus (plus (prod (minus (minus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b))) (atom x)) (prod (prod (plus (atom d) (atom d)) (atom a)) (atom y))) (prod (prod (plus (atom d) (atom d)) (atom b)) (atom w))) (prod (plus (plus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b))) (atom x)))) (prod (atom b) (plus (minus (plus (prod (minus (minus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b))) (atom z)) (prod (prod (plus (atom d) (atom d)) (atom b)) (atom y))) (prod (prod (plus (atom d) (atom d)) (atom a)) (atom w))) (prod (plus (plus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b))) (atom z)))))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · exact Scalar.check (prod (atom d) (minus (minus (plus (prod (minus (minus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b))) (atom z)) (prod (prod (plus (atom d) (atom d)) (atom b)) (atom y))) (prod (prod (plus (atom d) (atom d)) (atom a)) (atom w))) (prod (plus (plus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b))) (atom z)))) (plus (prod (flip (atom a)) (plus (plus (minus (prod (minus (minus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b))) (atom w)) (prod (prod (plus (atom d) (atom d)) (atom b)) (atom x))) (prod (prod (plus (atom d) (atom d)) (atom a)) (atom z))) (prod (plus (plus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b))) (atom w)))) (prod (atom b) (plus (minus (minus (prod (minus (minus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b))) (atom y)) (prod (prod (plus (atom d) (atom d)) (atom a)) (atom x))) (prod (prod (plus (atom d) (atom d)) (atom b)) (atom z))) (prod (plus (plus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b))) (atom y))))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · exact Scalar.check (prod (atom d) (minus (plus (minus (prod (minus (minus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b))) (atom w)) (prod (prod (plus (atom d) (atom d)) (atom b)) (atom x))) (prod (prod (plus (atom d) (atom d)) (atom a)) (atom z))) (prod (plus (plus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b))) (atom w)))) (flip (plus (prod (flip (atom a)) (plus (minus (plus (prod (minus (minus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b))) (atom z)) (prod (prod (plus (atom d) (atom d)) (atom b)) (atom y))) (prod (prod (plus (atom d) (atom d)) (atom a)) (atom w))) (prod (plus (plus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b))) (atom z)))) (prod (atom b) (plus (plus (plus (prod (minus (minus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b))) (atom x)) (prod (prod (plus (atom d) (atom d)) (atom a)) (atom y))) (prod (prod (plus (atom d) (atom d)) (atom b)) (atom w))) (prod (plus (plus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b))) (atom x)))))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

def current (b m : R) (p u q v : V R) :=
  b*((q.1+m*p.1)*(v.2+m*u.2)-(q.2+m*p.2)*(v.1+m*u.1))

theorem continuity (d a b m : R) (p u q v : V R) (h : site d a b m p u q v) :
    d*(square q-m*m*square p)=current b m p u q v := by
  have polar (x y z w : R) :
      d*(z*z+w*w-m*m*(x*x+y*y))=d*(z-m*x)*(z+m*x)+d*(w-m*y)*(w+m*y) :=
    Scalar.check (prod (atom d) (minus (plus (prod (atom z) (atom z)) (prod (atom w) (atom w))) (prod (prod (atom m) (atom m)) (plus (prod (atom x) (atom x)) (prod (atom y) (atom y)))))) (plus (prod (prod (atom d) (minus (atom z) (prod (atom m) (atom x)))) (plus (atom z) (prod (atom m) (atom x)))) (prod (prod (atom d) (minus (atom w) (prod (atom m) (atom y)))) (plus (atom w) (prod (atom m) (atom y))))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  have flux (x y z w : R) : (a*y+b*w)*x+(-(a*x+b*z))*y=b*(x*w-y*z) :=
    Scalar.check (plus (prod (plus (prod (atom a) (atom y)) (prod (atom b) (atom w))) (atom x)) (prod (flip (plus (prod (atom a) (atom x)) (prod (atom b) (atom z)))) (atom y))) (prod (atom b) (minus (prod (atom x) (atom w)) (prod (atom y) (atom z)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  rw [square,square,polar,h.left,h.right,flux]
  rfl

def path (d a b : Nat → R) (p : State R) : Nat → State R
  | 0 => p
  | n+1 => step (d n) (a n) (b n) (path d a b p n)
def weight (d a b : Nat → R) : Nat → R
  | 0 => 1
  | n+1 => radius (d n) (a n) (b n)*weight d a b n

theorem advance (d a b : Nat → R) (p : State R) (n : Nat) :
    path d a b p (n+1)=step (d n) (a n) (b n) (path d a b p n) := rfl
theorem equationAt (d a b : Nat → R) (p : State R) (n : Nat) :
    equation (d n) (a n) (b n) (path d a b p n) (path d a b p (n+1)) :=
  midpoint _ _ _ _
theorem probabilityAt (d a b : Nat → R) (p q : State R) (n : Nat) :
    inner (path d a b p n) (path d a b q n)=weight d a b n*weight d a b n*inner p q := by
  induction n with
  | zero => rw [path,path,weight,one_mul,one_mul]
  | succ n ih =>
    rw [advance,advance,unitary,ih,weight]
    have aux (x y z : R) : x*x*(y*y*z)=x*y*(x*y)*z :=
      Scalar.check (prod (prod (atom x) (atom x)) (prod (prod (atom y) (atom y)) (atom z))) (prod (prod (prod (atom x) (atom y)) (prod (atom x) (atom y))) (atom z)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
    exact aux _ _ _

theorem phaseAt (d a b : Nat → R) (p : State R) (n : Nat) :
    phase (path d a b p n)=path d a b (phase p) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [advance,advance,step,complexLinear,ih]

theorem complexAt (d a b : Nat → R) (p q : State R) (n : Nat) :
    complexInner (path d a b p n) (path d a b q n)=
    (weight d a b n*weight d a b n*(complexInner p q).1,
     weight d a b n*weight d a b n*(complexInner p q).2) := by
  rw [complexInner,phaseAt,probabilityAt,probabilityAt]
  rfl

theorem fluxAt (d a b : Nat → R) (p : State R) (n : Nat) :
    let x := path d a b p n
    let y := path d a b p (n+1)
    let m := radius (d n) (a n) (b n)
    d n*(square y.1-m*m*square x.1) = current (b n) m x.1 x.2 y.1 y.2 ∧
    d n*(square y.2-m*m*square x.2) = current (b n) m x.2 x.1 y.2 y.1 :=
  ⟨continuity _ _ _ _ _ _ _ _ (equationAt d a b p n).left,
   continuity _ _ _ _ _ _ _ _ (equationAt d a b p n).right⟩
end Dimer

namespace Dimer
open Scalar Scalar.CRing
def squareWord (a x : UInt8) : UInt32 := a.toUInt32*a.toUInt32*x.toUInt32
def transferWord (d b x : UInt8) : UInt32 :=
  (d.toUInt32+d.toUInt32)*b.toUInt32*x.toUInt32
def radiusWord (d a b : UInt8) : UInt32 :=
  d.toUInt32*d.toUInt32+a.toUInt32*a.toUInt32+b.toUInt32*b.toUInt32
theorem squareRule (a x : UInt8) :
    squareWord a x=a.toUInt32*a.toUInt32*x.toUInt32 := rfl
theorem transferRule (d b x : UInt8) :
    transferWord d b x=(d.toUInt32+d.toUInt32)*b.toUInt32*x.toUInt32 := rfl
theorem radiusRule (d a b : UInt8) :
    radiusWord d a b=d.toUInt32*d.toUInt32+a.toUInt32*a.toUInt32+b.toUInt32*b.toUInt32 := rfl

theorem squareExact (a x : UInt8) :
    (squareWord a x).toNat=a.toNat*a.toNat*x.toNat := by
  rw [squareRule]
  have h := Reading.byte a
  exact (Reading.times (Reading.times h h (by decide)) (Reading.byte x) (by decide)).left
theorem transferExact (d b x : UInt8) :
    (transferWord d b x).toNat=(d.toNat+d.toNat)*b.toNat*x.toNat := by
  rw [transferRule]
  have h := Reading.byte d
  exact (Reading.times (Reading.times (Reading.sum h h (by decide)) (Reading.byte b)
    (by decide)) (Reading.byte x) (by decide)).left
theorem radiusExact (d a b : UInt8) :
    (radiusWord d a b).toNat=d.toNat*d.toNat+a.toNat*a.toNat+b.toNat*b.toNat := by
  rw [radiusRule]
  have h := Reading.byte d
  have g := Reading.byte a
  have z := Reading.byte b
  exact (Reading.sum (Reading.sum (Reading.times h h (by decide)) (Reading.times g g (by decide))
    (by decide)) (Reading.times z z (by decide)) (by decide)).left

def field (d : UInt8) := Int.ofNat d.toNat
def signed (a : UInt8) (v : Bool) := if v then field a else -field a
def realPart (d a b : UInt8) (x : Int) :=
  Digits.signed (squareWord d) x-Digits.signed (squareWord a) x-Digits.signed (squareWord b) x
def imagPart (d a : UInt8) (v : Bool) (x : Int) :=
  let t := Digits.signed (transferWord d a) x
  if v then t else -t
def machine (d a b : UInt8) (u v : Bool) (p : State Int) :=
  let f := realPart d a b
  let g := imagPart d a u
  let h := imagPart d b v
  ((f p.1.1 + g p.1.2 + h p.2.2, f p.1.2 - g p.1.1 - h p.2.1),
   (f p.2.1 + h p.1.2 - g p.2.2, f p.2.2 - h p.1.1 + g p.2.1))

theorem squareSign (a : UInt8) (u : Bool) :
    signed a u*signed a u=field a*field a := by
  cases u with
  | true => rfl
  | false =>
    change (-field a)*(-field a)=_
    rw [neg_mul,mul_neg,neg_neg]
theorem realExact (d a b : UInt8) (u v : Bool) (x : Int) :
    realPart d a b x=center (field d) (signed a u) (signed b v)*x := by
  have dist (i j k t : Int) : i*t-j*t-k*t=(i-j-k)*t := by
    rw [sub_eq,sub_eq,sub_eq,sub_eq,add_mul,add_mul,neg_mul,neg_mul]
  rw [realPart,Digits.times (squareExact d),Digits.times (squareExact a),
      Digits.times (squareExact b),center,squareSign,squareSign,dist]
  rfl
theorem imagExact (d a : UInt8) (u : Bool) (x : Int) :
    imagPart d a u x=turn (field d) (signed a u)*x := by
  unfold imagPart
  rw [Digits.times (transferExact d a)]
  cases u with
  | true => rfl
  | false =>
    change -((field d+field d)*field a*x)=(field d+field d)*(-field a)*x
    rw [mul_neg,neg_mul]

theorem machineExact (d a b : UInt8) (u v : Bool) (p : State Int) :
    machine d a b u v p=step (field d) (signed a u) (signed b v) p := by
  unfold machine
  dsimp only
  simp only [realExact d a b u v,imagExact]
  rfl

abbrev Stream := Nat → UInt8
abbrev Directions := Nat → Bool
def ds (d : Stream) (n : Nat) := field (d n)
def hs (a : Stream) (u : Directions) (n : Nat) := signed (a n) (u n)
def words (d a b : Stream) (u v : Directions) (p : State Int) : Nat → State Int
  | 0 => p
  | n+1 => machine (d n) (a n) (b n) (u n) (v n) (words d a b u v p n)
def divisor (d a b : Stream) : Nat → Nat
  | 0 => 1
  | n+1 => (radiusWord (d n) (a n) (b n)).toNat*divisor d a b n

theorem wordsExact (d a b : Stream) (u v : Directions) (p : State Int) (n : Nat) :
    words d a b u v p n=path (ds d) (hs a u) (hs b v) p n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [words,machineExact,ih,advance]; rfl

theorem divisorExact (d a b : Stream) (u v : Directions) (n : Nat) :
    Int.ofNat (divisor d a b n)=weight (ds d) (hs a u) (hs b v) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [divisor,radiusExact,weight,← ih,radius,hs,hs,squareSign,squareSign]
    rfl

theorem positive (d a b : Stream) (h : ∀ i, 0<(d i).toNat) (n : Nat) :
    0<divisor d a b n := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    rw [divisor,radiusExact]
    exact Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.mul_pos (h n) (h n))
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) ih

theorem readProbability (d a b : Stream) (u v : Directions) (p : State Int) (n : Nat) :
    probability (words d a b u v p n) =
    Int.ofNat (divisor d a b n)*Int.ofNat (divisor d a b n)*probability p := by
  rw [wordsExact,divisorExact d a b u v]
  exact probabilityAt _ _ _ _ _ _

theorem readComplex (d a b : Stream) (u v : Directions) (p q : State Int) (n : Nat) :
    let m := Int.ofNat (divisor d a b n)
    complexInner (words d a b u v p n) (words d a b u v q n)=
    (m*m*(complexInner p q).1,m*m*(complexInner p q).2) := by
  dsimp only
  rw [wordsExact,wordsExact,divisorExact d a b u v]
  exact complexAt _ _ _ _ _ _

theorem readEquation (d a b : Stream) (u v : Directions) (p : State Int) (n : Nat) :
    equation (ds d n) (hs a u n) (hs b v n)
      (words d a b u v p n) (words d a b u v p (n+1)) := by
  rw [wordsExact,wordsExact]
  exact equationAt _ _ _ _ _

theorem readCurrent (d a b : Stream) (u v : Directions) (p : State Int) (n : Nat) :
    let x := words d a b u v p n
    let y := words d a b u v p (n+1)
    let m := radius (ds d n) (hs a u n) (hs b v n)
    ds d n*(square y.1-m*m*square x.1) = current (hs b v n) m x.1 x.2 y.1 y.2 ∧
    ds d n*(square y.2-m*m*square x.2) = current (hs b v n) m x.2 x.1 y.2 y.1 := by
  dsimp only
  rw [wordsExact,wordsExact]
  exact fluxAt _ _ _ _ _

theorem transport :
    machine 1 0 1 true true ((1,0),(0,0))=((0,0),(0,-2)) ∧
    machine 2 1 2 true true ((1,0),(0,1))=((7,-4),(-4,-9)) ∧
    probability (act (1:Int) 0 1 ((1,0),(0,0)))=2 := ⟨rfl,rfl,rfl⟩
end Dimer
