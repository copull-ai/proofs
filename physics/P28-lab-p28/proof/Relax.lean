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

namespace Relax
open Scalar Scalar.CRing
variable {R : Type} [CRing R] {I : Type}
abbrev C (R : Type) := R × R
abbrev V (R : Type) := C R × C R
abbrev M (R : Type) := V R × V R
abbrev Kernel (R I : Type) := I → I → M R
abbrev Ket (R I : Type) := I → V R

def zeroC : C R := (0,0)
def addC (x y : C R) := (x.1+y.1,x.2+y.2)
def timesC (t : R) (x : C R) := (t*x.1,t*x.2)
def cross (x y : C R) := (x.1*y.1+x.2*y.2,x.2*y.1-x.1*y.2)
def zeroM : M R := ((zeroC,zeroC),(zeroC,zeroC))
def addM (x y : M R) :=
  ((addC x.1.1 y.1.1,addC x.1.2 y.1.2),(addC x.2.1 y.2.1,addC x.2.2 y.2.2))
def outer (x y : V R) :=
  ((cross x.1 y.1,cross x.1 y.2),(cross x.2 y.1,cross x.2 y.2))
def trace (x : M R) := addC x.1.1 x.2.2

/-- K₀=diag(d,a), K₁=b|0⟩⟨1|. The common physical divisor is d. -/
def stay (d a : R) (x : V R) := (timesC d x.1,timesC a x.2)
def drop (b : R) (x : V R) : V R := (timesC b x.2,zeroC)
def act (d a b : R) (x : M R) :=
  ((addC (timesC (d*d) x.1.1) (timesC (b*b) x.2.2),timesC (d*a) x.1.2),
   (timesC (a*d) x.2.1,timesC (a*a) x.2.2))

theorem crossScale (a b : R) (x y : C R) :
    cross (timesC a x) (timesC b y)=timesC (a*b) (cross x y) := by
  obtain ⟨s,t⟩ := x
  obtain ⟨u,v⟩ := y
  apply Prod.ext
  · exact Scalar.check (plus (prod (prod (atom a) (atom s)) (prod (atom b) (atom u))) (prod (prod (atom a) (atom t)) (prod (atom b) (atom v)))) (prod (prod (atom a) (atom b)) (plus (prod (atom s) (atom u)) (prod (atom t) (atom v)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · exact Scalar.check (minus (prod (prod (atom a) (atom t)) (prod (atom b) (atom u))) (prod (prod (atom a) (atom s)) (prod (atom b) (atom v)))) (prod (prod (atom a) (atom b)) (minus (prod (atom t) (atom u)) (prod (atom s) (atom v)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem noRight (x : C R) : cross x zeroC=zeroC := by
  unfold cross zeroC
  dsimp only
  rw [mul_zero,mul_zero,add_zero,sub_self]
theorem noLeft (x : C R) : cross zeroC x=zeroC := by
  unfold cross zeroC
  dsimp only
  rw [zero_mul,zero_mul,add_zero,sub_self]
theorem addNone (x : C R) : addC x zeroC=x := by
  unfold addC zeroC
  dsimp only
  rw [add_zero,add_zero]
theorem timesNone (t : R) : timesC t zeroC=zeroC := by
  unfold timesC zeroC
  dsimp only
  rw [mul_zero]
theorem distribute (t : R) (x y : C R) :
    timesC t (addC x y)=addC (timesC t x) (timesC t y) := by
  unfold timesC addC
  dsimp only
  rw [mul_add,mul_add]
theorem regroup (a b x y : C R) :
    addC (addC a b) (addC x y) = addC (addC a x) (addC b y) := by
  unfold addC
  dsimp only
  rw [add_assoc,add_left_comm b.1,← add_assoc,add_assoc a.2,add_left_comm b.2,← add_assoc a.2]

theorem kraus (d a b : R) (x y : V R) :
    act d a b (outer x y)=
      addM (outer (stay d a x) (stay d a y)) (outer (drop b x) (drop b y)) := by
  unfold act outer addM stay drop
  dsimp only
  rw [crossScale,crossScale,crossScale,crossScale,crossScale,noRight,noLeft,noRight,
      addNone,addNone,addNone]

theorem zeroAct (d a b : R) : act d a b zeroM=zeroM := by
  unfold act zeroM
  dsimp only
  rw [timesNone,timesNone,timesNone,timesNone,timesNone,addNone]
theorem linear (d a b : R) (x y : M R) :
    act d a b (addM x y)=addM (act d a b x) (act d a b y) := by
  unfold act addM
  dsimp only
  rw [distribute,distribute,distribute,distribute,distribute,regroup]

theorem associate (x y z : M R) :
    addM (addM x y) z=addM x (addM y z) := by
  unfold addM addC
  dsimp only
  simp only [-eq_self,add_assoc]
  rfl

theorem partialTrace (d a b : R) (h : a*a+b*b=d*d) (x : M R) :
    trace (act d a b x)=timesC (d*d) (trace x) := by
  have aux (u v : R) : d*d*u+b*b*v+a*a*v=d*d*(u+v) := by
    rw [add_assoc,← add_mul,add_comm (b*b),h,← mul_add]
  exact Prod.ext (aux _ _) (aux _ _)

theorem criterion (d a b : R) :
    (∀ x : M R, trace (act d a b x)=timesC (d*d) (trace x)) ↔ a*a+b*b=d*d := by
  constructor
  · intro h
    have e := congrArg Prod.fst (h ((zeroC,zeroC),(zeroC,(1,0))))
    change d*d*0+b*b*1+a*a*1=d*d*(0+1) at e
    rw [mul_zero,zero_add,mul_one,mul_one,zero_add,mul_one,add_comm] at e
    exact e
  · exact partialTrace _ _ _

/-- A finite sum of complex rank-one Gram kernels over an arbitrary ancilla. -/
def gram : List (Ket R I) → Kernel R I
  | [] => fun _ _ => zeroM
  | x::xs => fun i j => addM (outer (x i) (x j)) (gram xs i j)
def Positive (p : Kernel R I) := ∃ xs : List (Ket R I), ∀ i j, p i j=gram xs i j
def split (d a b : R) : List (Ket R I) → List (Ket R I)
  | [] => []
  | x::xs => (fun i => stay d a (x i)) :: (fun i => drop b (x i)) :: split d a b xs

theorem branches (d a b : R) (xs : List (Ket R I)) (i j : I) :
    act d a b (gram xs i j)=gram (split d a b xs) i j := by
  induction xs with
  | nil => exact zeroAct _ _ _
  | cons x xs ih =>
    rw [gram,linear,kraus,ih,associate,split,gram,gram]

theorem completelyPositive (d a b : R) (p : Kernel R I) (h : Positive p) :
    Positive (fun i j => act d a b (p i j)) := by
  obtain ⟨xs,hx⟩ := h
  exact ⟨split d a b xs,fun i j => by dsimp only; rw [hx,branches]⟩

def size (u v : R) := u*u+v*v
def retain (u v : R) := u*u-v*v
def relax (u v : R) := (u+u)*v
def step (u v : R) := act (size u v) (retain u v) (relax u v)
def factor (u v : R) := size u v*size u v

theorem complete (u v : R) :
    retain u v*retain u v + relax u v*relax u v = size u v*size u v :=
  Scalar.check (plus (prod (minus (prod (atom u) (atom u)) (prod (atom v) (atom v))) (minus (prod (atom u) (atom u)) (prod (atom v) (atom v)))) (prod (prod (plus (atom u) (atom u)) (atom v)) (prod (plus (atom u) (atom u)) (atom v)))) (prod (plus (prod (atom u) (atom u)) (prod (atom v) (atom v))) (plus (prod (atom u) (atom u)) (prod (atom v) (atom v)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

def path (u v : Nat → R) (p : Kernel R I) : Nat → Kernel R I
  | 0 => p
  | n+1 => fun i j => step (u n) (v n) (path u v p n i j)
def weight (u v : Nat → R) : Nat → R
  | 0 => 1
  | n+1 => factor (u n) (v n)*weight u v n
def total (p : Kernel R I) : List I → C R
  | [] => zeroC
  | i::is => addC (trace (p i i)) (total p is)

theorem advance (u v : Nat → R) (p : Kernel R I) (n : Nat) (i j : I) :
    path u v p (n+1) i j=step (u n) (v n) (path u v p n i j) := rfl
theorem positiveAt (u v : Nat → R) (p : Kernel R I) (h : Positive p) (n : Nat) :
    Positive (path u v p n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact completelyPositive (size (u n) (v n)) (retain (u n) (v n))
      (relax (u n) (v n)) (path u v p n) ih
theorem traceAt (u v : Nat → R) (p : Kernel R I) (n : Nat) (i j : I) :
    trace (path u v p n i j)=timesC (weight u v n) (trace (p i j)) := by
  induction n with
  | zero =>
    rw [path,weight,timesC,one_mul,one_mul]
  | succ n ih =>
    rw [advance,step,partialTrace _ _ _ (complete _ _),ih,weight,factor]
    unfold timesC
    dsimp only
    simp only [-eq_self,mul_assoc]
    rfl
theorem totalAt (u v : Nat → R) (p : Kernel R I) (n : Nat) (is : List I) :
    total (path u v p n) is=timesC (weight u v n) (total p is) := by
  induction is with
  | nil => exact (timesNone _).symm
  | cons i is ih => rw [total,traceAt,ih,total,distribute]
end Relax

namespace Relax
open Scalar Scalar.CRing
variable {I : Type}
def armWord (u x : UInt8) : UInt32 := u.toUInt32*u.toUInt32*x.toUInt32
def decayWord (u v x : UInt8) : UInt32 :=
  (u.toUInt32+u.toUInt32)*v.toUInt32*x.toUInt32
def scaleWord (u v x : UInt8) : UInt32 :=
  (u.toUInt32*u.toUInt32+v.toUInt32*v.toUInt32)*x.toUInt32
theorem armRule (u x : UInt8) :
    armWord u x=u.toUInt32*u.toUInt32*x.toUInt32 := rfl
theorem decayRule (u v x : UInt8) :
    decayWord u v x=(u.toUInt32+u.toUInt32)*v.toUInt32*x.toUInt32 := rfl
theorem scaleRule (u v x : UInt8) :
    scaleWord u v x=(u.toUInt32*u.toUInt32+v.toUInt32*v.toUInt32)*x.toUInt32 := rfl

theorem armExact (u x : UInt8) : (armWord u x).toNat=u.toNat*u.toNat*x.toNat := by
  rw [armRule]
  have h := Reading.byte u
  exact (Reading.times (Reading.times h h (by decide)) (Reading.byte x) (by decide)).left
theorem decayExact (u v x : UInt8) :
    (decayWord u v x).toNat=(u.toNat+u.toNat)*v.toNat*x.toNat := by
  rw [decayRule]
  have h := Reading.byte u
  exact (Reading.times (Reading.times (Reading.sum h h (by decide)) (Reading.byte v)
    (by decide)) (Reading.byte x) (by decide)).left
theorem scaleExact (u v x : UInt8) :
    (scaleWord u v x).toNat=(u.toNat*u.toNat+v.toNat*v.toNat)*x.toNat := by
  rw [scaleRule]
  have a := Reading.byte u
  have b := Reading.byte v
  exact (Reading.times (Reading.sum (Reading.times a a (by decide))
    (Reading.times b b (by decide)) (by decide)) (Reading.byte x) (by decide)).left

def field (u : UInt8) := Int.ofNat u.toNat
def value (u : Nat → UInt8) (n : Nat) := field (u n)
def applyC (f : Int → Int) (x : C Int) := (f x.1,f x.2)
def diagonal (u v : UInt8) := applyC (fun z =>
  Digits.signed (armWord u) z - Digits.signed (armWord v) z)
def base (u v : UInt8) := applyC (Digits.signed (scaleWord u v))
def jump (u v : UInt8) := applyC (Digits.signed (decayWord u v))
def machine (u v : UInt8) (x : M Int) :=
  ((addC (base u v (base u v x.1.1)) (jump u v (jump u v x.2.2)),
    base u v (diagonal u v x.1.2)),
   (diagonal u v (base u v x.2.1),diagonal u v (diagonal u v x.2.2)))

theorem diagonalExact (u v : UInt8) (x : C Int) :
    diagonal u v x=timesC (retain (field u) (field v)) x := by
  have dist (i j t : Int) : i*t-j*t=(i-j)*t := by
    rw [sub_eq,sub_eq,add_mul,neg_mul]
  unfold diagonal applyC
  dsimp only
  rw [Digits.times (armExact u),Digits.times (armExact v),dist,
      Digits.times (armExact u),Digits.times (armExact v),dist]
  rfl
theorem jumpExact (u v : UInt8) (x : C Int) :
    jump u v x=timesC (relax (field u) (field v)) x := by
  rw [jump,applyC,Digits.times (decayExact u v),Digits.times (decayExact u v)]
  rfl
theorem baseExact (u v : UInt8) (x : C Int) :
    base u v x=timesC (size (field u) (field v)) x := by
  rw [base,applyC,Digits.times (scaleExact u v),Digits.times (scaleExact u v)]
  rfl
theorem machineExact (u v : UInt8) (x : M Int) :
    machine u v x=step (field u) (field v) x := by
  have seq (i j : Int) (y : C Int) : timesC i (timesC j y)=timesC (i*j) y :=
    Prod.ext (mul_assoc i j y.1).symm (mul_assoc i j y.2).symm
  unfold machine
  simp only [diagonalExact,jumpExact,baseExact,seq]
  rfl

def words (u v : Nat → UInt8) (p : Kernel Int I) : Nat → Kernel Int I
  | 0 => p
  | n+1 => fun i j => machine (u n) (v n) (words u v p n i j)
def divisor (u v : Nat → UInt8) : Nat → Int
  | 0 => 1
  | n+1 => Digits.signed (scaleWord (u n) (v n))
      (Digits.signed (scaleWord (u n) (v n)) (divisor u v n))

theorem wordsExact (u v : Nat → UInt8) (p : Kernel Int I) (n : Nat) (i j : I) :
    words u v p n i j=path (value u) (value v) p n i j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [words]; dsimp only; rw [machineExact,ih,advance]; rfl

theorem divisorExact (u v : Nat → UInt8) (n : Nat) :
    divisor u v n=weight (value u) (value v) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [divisor,Digits.times (scaleExact (u n) (v n)),
        Digits.times (scaleExact (u n) (v n)),ih,weight,factor,mul_assoc]
    rfl

theorem positiveScale (u v : Nat → UInt8)
    (h : ∀ i, 0<(u i).toNat*(u i).toNat+(v i).toNat*(v i).toNat) (n : Nat) :
    ∃ k : Nat, 0<k ∧ divisor u v n=Int.ofNat k := by
  induction n with
  | zero => exact ⟨1,by decide,rfl⟩
  | succ n ih =>
    obtain ⟨k,hk,e⟩ := ih
    rw [divisor,Digits.times (scaleExact (u n) (v n)),
      Digits.times (scaleExact (u n) (v n)),e]
    exact ⟨_,Nat.mul_pos (h n) (Nat.mul_pos (h n) hk),rfl⟩

theorem totalExact (u v : Nat → UInt8) (p : Kernel Int I) (n : Nat) (is : List I) :
    total (words u v p n) is=total (path (value u) (value v) p n) is := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [total,wordsExact,ih,total]

theorem readPositive (u v : Nat → UInt8) (p : Kernel Int I) (h : Positive p) (n : Nat) :
    Positive (words u v p n) := by
  obtain ⟨xs,hx⟩ := positiveAt (value u) (value v) p h n
  exact ⟨xs,fun i j => (wordsExact u v p n i j).trans (hx i j)⟩
theorem readMarginal (u v : Nat → UInt8) (p : Kernel Int I) (n : Nat) (i j : I) :
    trace (words u v p n i j)=timesC (divisor u v n) (trace (p i j)) := by
  rw [wordsExact,divisorExact]
  exact traceAt _ _ _ _ _ _
theorem readTotal (u v : Nat → UInt8) (p : Kernel Int I) (n : Nat) (is : List I) :
    total (words u v p n) is=timesC (divisor u v n) (total p is) := by
  rw [totalExact,divisorExact]
  exact totalAt _ _ _ _ _

def bell (i : Bool) : V Int := if i then ((1,0),(0,0)) else ((0,0),(0,1))
def pair : Kernel Int Bool := gram [bell]
theorem entangledInput : Positive pair := ⟨[bell],fun _ _ => rfl⟩
theorem entangledOutput (u v : Nat → UInt8) (n : Nat) :
    Positive (words u v pair n) := readPositive _ _ _ entangledInput _
theorem nontrivial :
    machine 2 1 (pair false false)=(((16,0),(0,0)),((0,0),(9,0))) ∧
    (machine 2 1 (pair true false)).1.2=(0,-15) ∧
    total (words (fun _ => 2) (fun _ => 1) pair 1) [false,true]=(50,0) ∧
    trace (act 5 3 0 (pair false false))=(9,0) :=
  ⟨rfl,rfl,rfl,rfl⟩
end Relax
