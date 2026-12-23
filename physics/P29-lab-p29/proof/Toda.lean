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

namespace Toda
open Scalar Scalar.CRing
variable {R : Type} [CRing R]
abbrev V (R : Type) := R × R × R
abbrev S (R : Type) := V R × R × R
def stretch (f : R) (q : V R) := (f*q.1,f*q.2.1,f*q.2.2)
def scaled (f : R) (p : S R) := (stretch f p.1,f*p.2.1,f*p.2.2)
def mirror (p : S R) := ((p.1.2.2,p.1.2.1,p.1.1),p.2.2,p.2.1)
def view (b : Bool) (p : S R) := if b then p else mirror p

/-- Two pivots, with the factor A in the second denominator cleared. -/
def first (p : S R) := p.1.1+p.2.1
def second (p : S R) := p.1.1*p.1.2.1+first p*p.2.2
def factor (p : S R) := first p * second p
def forward (p : S R) : S R :=
  let a := first p
  let c := second p
  let f := a*c
  ((a*f,c*c,p.1.2.2*(p.1.1*(p.1.2.1*a))),p.1.2.1*(p.2.1*c),a*(a*(p.1.2.2*p.2.2)))
def step (b : Bool) (p : S R) := view b (forward (view b p))
def gain (b : Bool) (p : S R) := factor (view b p)

/-- Coefficient equations of the quotient-difference update with open ends. -/
def QD (p q : S R) (f : R) :=
  q.1.1=f*(p.1.1+p.2.1) ∧
  q.1.2.1+q.2.1=f*(p.1.2.1+p.2.2) ∧
  q.1.2.2+q.2.2=f*p.1.2.2 ∧
  q.1.1*q.2.1=f*f*(p.1.2.1*p.2.1) ∧
  q.1.2.1*q.2.2=f*f*(p.1.2.2*p.2.2)

theorem pivots (p : S R) : QD p (forward p) (factor p) := by
  obtain ⟨⟨x,y,z⟩,u,v⟩ := p
  have mid (a c : R) (h : c+y*u=a*(y+v)) :
      c*c+y*(u*c)=a*c*(y+v) := by
    have e : c*c+y*(u*c)=(c+y*u)*c := Scalar.check (plus (prod (atom c) (atom c)) (prod (atom y) (prod (atom u) (atom c)))) (prod (plus (atom c) (prod (atom y) (atom u))) (atom c)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
    rw [e,h,mul_assoc,mul_comm (y+v) c,← mul_assoc]
  have side (a : R) :
      z*(x*(y*a))+a*(a*(z*v))=a*(x*y+a*v)*z :=
    Scalar.check (plus (prod (atom z) (prod (atom x) (prod (atom y) (atom a)))) (prod (atom a) (prod (atom a) (prod (atom z) (atom v))))) (prod (prod (atom a) (plus (prod (atom x) (atom y)) (prod (atom a) (atom v)))) (atom z)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  have left (a c : R) : a*(a*c)*(y*(u*c))=a*c*(a*c)*(y*u) :=
    Scalar.check (prod (prod (atom a) (prod (atom a) (atom c))) (prod (atom y) (prod (atom u) (atom c)))) (prod (prod (prod (atom a) (atom c)) (prod (atom a) (atom c))) (prod (atom y) (atom u))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  have right (a c : R) : c*c*(a*(a*(z*v)))=a*c*(a*c)*(z*v) :=
    Scalar.check (prod (prod (atom c) (atom c)) (prod (atom a) (prod (atom a) (prod (atom z) (atom v))))) (prod (prod (prod (atom a) (atom c)) (prod (atom a) (atom c))) (prod (atom z) (atom v))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  refine ⟨mul_comm _ _,mid (x+u) (x*y+(x+u)*v) ?_,side (x+u),
    left (x+u) (x*y+(x+u)*v),right (x+u) (x*y+(x+u)*v)⟩
  exact Scalar.check (plus (plus (prod (atom x) (atom y)) (prod (plus (atom x) (atom u)) (atom v))) (prod (atom y) (atom u))) (prod (plus (atom x) (atom u)) (plus (atom y) (atom v))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem unique (p q r : S R) (f : R) (a : QD p q f) (b : QD p r f)
    (firstRegular : ∀ m n, q.1.1*m=q.1.1*n → m=n)
    (secondRegular : ∀ m n, q.1.2.1*m=q.1.2.1*n → m=n) : q=r := by
  have x := a.left.trans b.left.symm
  have u := firstRegular q.2.1 r.2.1 (by rw [a.2.2.2.1,x,b.2.2.2.1])
  have y : q.1.2.1=r.1.2.1 := add_right_cancel (c:=q.2.1) (a.2.1.trans (by rw [u,b.2.1]))
  have v := secondRegular q.2.2 r.2.2 (by rw [a.2.2.2.2,y,b.2.2.2.2])
  have z : q.1.2.2=r.1.2.2 := add_right_cancel (c:=q.2.2) (a.2.2.1.trans (by rw [v,b.2.2.1]))
  exact Prod.ext (Prod.ext x (Prod.ext y z)) (Prod.ext u v)

theorem singular :
    QD (((0:Int),2,1),0,0) ((0,1,1),1,0) 1 ∧
    QD (((0:Int),2,1),0,0) ((0,2,1),0,0) 1 ∧
    (((0:Int),1,1),1,0) ≠ ((0,2,1),0,0) :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,by decide⟩

theorem backward (p q : S R) (f g : R) (h : QD p q f) :
    QD (mirror q) (mirror (scaled (g*f) p)) g := by
  unfold QD mirror scaled stretch
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [h.2.2.1,mul_assoc]
  · rw [h.2.1,← mul_add,mul_assoc]
  · rw [h.1,← mul_add,mul_assoc]
  · rw [h.2.2.2.2]
    have aux (x y : R) : g*f*x*(g*f*y)=g*g*(f*f*(x*y)) :=
      Scalar.check (prod (prod (prod (atom g) (atom f)) (atom x)) (prod (prod (atom g) (atom f)) (atom y))) (prod (prod (atom g) (atom g)) (prod (prod (atom f) (atom f)) (prod (atom x) (atom y)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
    exact aux _ _
  · rw [h.2.2.2.1]
    have aux (x y : R) : g*f*x*(g*f*y)=g*g*(f*f*(x*y)) :=
      Scalar.check (prod (prod (prod (atom g) (atom f)) (atom x)) (prod (prod (atom g) (atom f)) (atom y))) (prod (prod (atom g) (atom g)) (prod (prod (atom f) (atom f)) (prod (atom x) (atom y)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
    exact aux _ _

/-- Bidiagonal factors of the nonsymmetric Jacobi matrix, at common denominator d. -/
def lower (p : S R) (d : R) (w : V R) :=
  (d*w.1,p.2.1*w.1+d*w.2.1,p.2.2*w.2.1+d*w.2.2)
def upper (p : S R) (d : R) (w : V R) :=
  (p.1.1*w.1+d*w.2.1,p.1.2.1*w.2.1+d*w.2.2,p.1.2.2*w.2.2)
def jacobi (p : S R) (d : R) (w : V R) := lower p d (upper p d w)
def matrix (p : S R) (d : R) (w : V R) :=
  (d*p.1.1*w.1+d*d*w.2.1,
   p.2.1*w.1+d*p.1.2.1*w.2.1+d*d*w.2.2,p.2.2*w.2.1+d*p.1.2.2*w.2.2)
def left (p : S R) : S R :=
  ((p.1.1,p.1.2.1+p.2.1,p.1.2.2+p.2.2),p.1.1*p.2.1,p.1.2.1*p.2.2)
def right (p : S R) : S R :=
  ((p.1.1+p.2.1,p.1.2.1+p.2.2,p.1.2.2),p.1.2.1*p.2.1,p.1.2.2*p.2.2)
def amplify (f : R) (p : S R) :=
  (stretch f p.1,f*f*p.2.1,f*f*p.2.2)

theorem factored (p : S R) (d : R) (w : V R) :
    jacobi p d w=matrix (left p) d w := by
  obtain ⟨⟨x,y,z⟩,u,v⟩ := p
  obtain ⟨i,j,k⟩ := w
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact Scalar.check (prod (atom d) (plus (prod (atom x) (atom i)) (prod (atom d) (atom j)))) (plus (prod (prod (atom d) (atom x)) (atom i)) (prod (prod (atom d) (atom d)) (atom j))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · exact Scalar.check (plus (prod (atom u) (plus (prod (atom x) (atom i)) (prod (atom d) (atom j)))) (prod (atom d) (plus (prod (atom y) (atom j)) (prod (atom d) (atom k))))) (plus (plus (prod (prod (atom x) (atom u)) (atom i)) (prod (prod (atom d) (plus (atom y) (atom u))) (atom j))) (prod (prod (atom d) (atom d)) (atom k))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · exact Scalar.check (plus (prod (atom v) (plus (prod (atom y) (atom j)) (prod (atom d) (atom k)))) (prod (atom d) (prod (atom z) (atom k)))) (plus (prod (prod (atom y) (atom v)) (atom j)) (prod (prod (atom d) (plus (atom z) (atom v))) (atom k))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem exchanged (p : S R) (d : R) (w : V R) :
    upper p d (lower p d w)=matrix (right p) d w := by
  obtain ⟨⟨x,y,z⟩,u,v⟩ := p
  obtain ⟨i,j,k⟩ := w
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact Scalar.check (plus (prod (atom x) (prod (atom d) (atom i))) (prod (atom d) (plus (prod (atom u) (atom i)) (prod (atom d) (atom j))))) (plus (prod (prod (atom d) (plus (atom x) (atom u))) (atom i)) (prod (prod (atom d) (atom d)) (atom j))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · exact Scalar.check (plus (prod (atom y) (plus (prod (atom u) (atom i)) (prod (atom d) (atom j)))) (prod (atom d) (plus (prod (atom v) (atom j)) (prod (atom d) (atom k))))) (plus (plus (prod (prod (atom y) (atom u)) (atom i)) (prod (prod (atom d) (plus (atom y) (atom v))) (atom j))) (prod (prod (atom d) (atom d)) (atom k))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · exact Scalar.check (prod (atom z) (plus (prod (atom v) (atom j)) (prod (atom d) (atom k)))) (plus (prod (prod (atom z) (atom v)) (atom j)) (prod (prod (atom d) (atom z)) (atom k))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem covariance (p : S R) (d f : R) (w : V R) :
    matrix (amplify f p) (f*d) w=stretch (f*f) (matrix p d w) := by
  obtain ⟨⟨x,y,z⟩,u,v⟩ := p
  obtain ⟨i,j,k⟩ := w
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact Scalar.check (plus (prod (prod (prod (atom f) (atom d)) (prod (atom f) (atom x))) (atom i)) (prod (prod (prod (atom f) (atom d)) (prod (atom f) (atom d))) (atom j))) (prod (prod (atom f) (atom f)) (plus (prod (prod (atom d) (atom x)) (atom i)) (prod (prod (atom d) (atom d)) (atom j)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · exact Scalar.check (plus (plus (prod (prod (prod (atom f) (atom f)) (atom u)) (atom i)) (prod (prod (prod (atom f) (atom d)) (prod (atom f) (atom y))) (atom j))) (prod (prod (prod (atom f) (atom d)) (prod (atom f) (atom d))) (atom k))) (prod (prod (atom f) (atom f)) (plus (plus (prod (atom u) (atom i)) (prod (prod (atom d) (atom y)) (atom j))) (prod (prod (atom d) (atom d)) (atom k)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · exact Scalar.check (plus (prod (prod (prod (atom f) (atom f)) (atom v)) (atom j)) (prod (prod (prod (atom f) (atom d)) (prod (atom f) (atom z))) (atom k))) (prod (prod (atom f) (atom f)) (plus (prod (atom v) (atom j)) (prod (prod (atom d) (atom z)) (atom k)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem refactor (p q : S R) (f : R) (h : QD p q f) :
    left q=amplify f (right p) :=
  Prod.ext (Prod.ext h.1 (Prod.ext h.2.1 h.2.2.1)) (Prod.ext h.2.2.2.1 h.2.2.2.2)

theorem lax (p q : S R) (d f : R) (h : QD p q f) (w : V R) :
    jacobi q (f*d) w=stretch (f*f) (upper p d (lower p d w)) := by
  rw [factored,refactor p q f h,covariance,exchanged]
end Toda

namespace Toda
open Scalar Scalar.CRing
variable {R : Type} [CRing R]
/-- The three elementary coefficients of the monic characteristic polynomial.
    The two lower entries have degree two, the three diagonal entries degree one. -/
def poly (p : S R) :=
  let x := p.1.1
  let y := p.1.2.1
  let z := p.1.2.2
  (x+y+z,x*y+x*z+y*z-p.2.1-p.2.2,x*y*z-p.2.1*z-p.2.2*x)
def spectrum (p : S R) := poly (left p)
def degrees (f : R) (a : V R) := (f*a.1,f*f*a.2.1,f*f*f*a.2.2)

theorem shiftPoly (p : S R) (f : R) :
    poly (amplify f p)=degrees f (poly p) := by
  obtain ⟨⟨x,y,z⟩,u,v⟩ := p
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact Scalar.check (plus (plus (prod (atom f) (atom x)) (prod (atom f) (atom y))) (prod (atom f) (atom z))) (prod (atom f) (plus (plus (atom x) (atom y)) (atom z))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · exact Scalar.check (minus (minus (plus (plus (prod (prod (atom f) (atom x)) (prod (atom f) (atom y))) (prod (prod (atom f) (atom x)) (prod (atom f) (atom z)))) (prod (prod (atom f) (atom y)) (prod (atom f) (atom z)))) (prod (prod (atom f) (atom f)) (atom u))) (prod (prod (atom f) (atom f)) (atom v))) (prod (prod (atom f) (atom f)) (minus (minus (plus (plus (prod (atom x) (atom y)) (prod (atom x) (atom z))) (prod (atom y) (atom z))) (atom u)) (atom v))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · exact Scalar.check (minus (minus (prod (prod (prod (atom f) (atom x)) (prod (atom f) (atom y))) (prod (atom f) (atom z))) (prod (prod (prod (atom f) (atom f)) (atom u)) (prod (atom f) (atom z)))) (prod (prod (prod (atom f) (atom f)) (atom v)) (prod (atom f) (atom x)))) (prod (prod (prod (atom f) (atom f)) (atom f)) (minus (minus (prod (prod (atom x) (atom y)) (atom z)) (prod (atom u) (atom z))) (prod (atom v) (atom x)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem exchangePoly (p : S R) : poly (right p)=spectrum p := by
  obtain ⟨⟨x,y,z⟩,u,v⟩ := p
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact Scalar.check (plus (plus (plus (atom x) (atom u)) (plus (atom y) (atom v))) (atom z)) (plus (plus (atom x) (plus (atom y) (atom u))) (plus (atom z) (atom v))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · exact Scalar.check (minus (minus (plus (plus (prod (plus (atom x) (atom u)) (plus (atom y) (atom v))) (prod (plus (atom x) (atom u)) (atom z))) (prod (plus (atom y) (atom v)) (atom z))) (prod (atom y) (atom u))) (prod (atom z) (atom v))) (minus (minus (plus (plus (prod (atom x) (plus (atom y) (atom u))) (prod (atom x) (plus (atom z) (atom v)))) (prod (plus (atom y) (atom u)) (plus (atom z) (atom v)))) (prod (atom x) (atom u))) (prod (atom y) (atom v))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · exact Scalar.check (minus (minus (prod (prod (plus (atom x) (atom u)) (plus (atom y) (atom v))) (atom z)) (prod (prod (atom y) (atom u)) (atom z))) (prod (prod (atom z) (atom v)) (plus (atom x) (atom u)))) (minus (minus (prod (prod (atom x) (plus (atom y) (atom u))) (plus (atom z) (atom v))) (prod (prod (atom x) (atom u)) (plus (atom z) (atom v)))) (prod (prod (atom y) (atom v)) (atom x))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem reversal (p : S R) : poly (mirror p)=poly p := by
  obtain ⟨⟨x,y,z⟩,u,v⟩ := p
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact Scalar.check (plus (plus (atom z) (atom y)) (atom x)) (plus (plus (atom x) (atom y)) (atom z)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · exact Scalar.check (minus (minus (plus (plus (prod (atom z) (atom y)) (prod (atom z) (atom x))) (prod (atom y) (atom x))) (atom v)) (atom u)) (minus (minus (plus (plus (prod (atom x) (atom y)) (prod (atom x) (atom z))) (prod (atom y) (atom z))) (atom u)) (atom v)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · exact Scalar.check (minus (minus (prod (prod (atom z) (atom y)) (atom x)) (prod (atom v) (atom x))) (prod (atom u) (atom z))) (minus (minus (prod (prod (atom x) (atom y)) (atom z)) (prod (atom u) (atom z))) (prod (atom v) (atom x))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem viewed (b : Bool) (p : S R) : spectrum (view b p)=spectrum p := by
  cases b with
  | true => rfl
  | false =>
    change poly (mirror (right p))=spectrum p
    rw [reversal,exchangePoly]

theorem conservation (p q : S R) (f : R) (h : QD p q f) :
    spectrum q=degrees f (spectrum p) := by
  change poly (left q)=_
  rw [refactor _ _ _ h,shiftPoly,exchangePoly]

theorem oneStep (b : Bool) (p : S R) :
    spectrum (step b p)=degrees (gain b p) (spectrum p) := by
  rw [step,viewed,conservation _ _ _ (pivots _),viewed]; rfl

theorem chain (f g : R) (w : V R) : degrees f (degrees g w)=degrees (f*g) w := by
  obtain ⟨x,y,z⟩ := w
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (mul_assoc _ _ _).symm
  · exact Scalar.check (prod (prod (atom f) (atom f)) (prod (prod (atom g) (atom g)) (atom y))) (prod (prod (prod (atom f) (atom g)) (prod (atom f) (atom g))) (atom y)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · exact Scalar.check (prod (prod (prod (atom f) (atom f)) (atom f)) (prod (prod (prod (atom g) (atom g)) (atom g)) (atom z))) (prod (prod (prod (prod (atom f) (atom g)) (prod (atom f) (atom g))) (prod (atom f) (atom g))) (atom z)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

def path (b : Nat → Bool) (p : S R) : Nat → S R
  | 0 => p
  | n+1 => step (b n) (path b p n)
def weight (b : Nat → Bool) (p : S R) : Nat → R
  | 0 => 1
  | n+1 => gain (b n) (path b p n)*weight b p n

theorem advance (b : Nat → Bool) (p : S R) (n : Nat) :
    path b p (n+1)=step (b n) (path b p n) := rfl
omit [CRing R] in
theorem undo (b : Bool) (p : S R) : view b (view b p)=p := by
  cases b <;> rfl
theorem qdAt (b : Nat → Bool) (p : S R) (n : Nat) :
    QD (view (b n) (path b p n)) (view (b n) (path b p (n+1)))
       (gain (b n) (path b p n)) := by
  rw [advance,step,undo]
  exact pivots _
theorem laxAt (b : Nat → Bool) (p : S R) (n : Nat) (w : V R) :
    let q := view (b n) (path b p n)
    let r := view (b n) (path b p (n+1))
    let g := factor q
    jacobi r (weight b p (n+1)) w =
      stretch (g*g) (upper q (weight b p n) (lower q (weight b p n) w)) :=
  lax _ _ _ _ (qdAt b p n) _
theorem conservedAt (b : Nat → Bool) (p : S R) (n : Nat) :
    spectrum (path b p n)=degrees (weight b p n) (spectrum p) := by
  induction n with
  | zero =>
    rw [path,weight,degrees,one_mul,one_mul,one_mul,one_mul,one_mul]
  | succ n ih => rw [advance,oneStep,ih,chain,weight]

def Positive (x : Int) := ∃ k : Nat, 0<k ∧ x=Int.ofNat k
def Interior (p : S Int) := Positive p.1.1 ∧ Positive p.1.2.1 ∧ Positive p.1.2.2 ∧
  Positive p.2.1 ∧ Positive p.2.2
theorem addPos {x y : Int} (a : Positive x) (b : Positive y) : Positive (x+y) := by
  obtain ⟨k,h,rfl⟩ := a
  obtain ⟨l,_,rfl⟩ := b
  exact ⟨k+l,Nat.lt_of_lt_of_le h (Nat.le_add_right _ _),rfl⟩
theorem mulPos {x y : Int} (a : Positive x) (b : Positive y) : Positive (x*y) := by
  obtain ⟨k,h,rfl⟩ := a
  obtain ⟨l,g,rfl⟩ := b
  exact ⟨k*l,Nat.mul_pos h g,rfl⟩
theorem orientPos (b : Bool) {p : S Int} (h : Interior p) : Interior (view b p) := by
  cases b with
  | true => exact h
  | false => exact ⟨h.2.2.1,h.2.1,h.1,h.2.2.2.2,h.2.2.2.1⟩
theorem nonzero {p : S Int} (h : Interior p) : Positive (factor p) ∧ Interior (forward p) := by
  obtain ⟨x,y,z,u,v⟩ := h
  have a := addPos x u
  have c := addPos (mulPos x y) (mulPos a v)
  have f := mulPos a c
  exact ⟨f,mulPos a f,mulPos c c,mulPos z (mulPos x (mulPos y a)),mulPos y (mulPos u c),
    mulPos a (mulPos a (mulPos z v))⟩
theorem interiorAt (b : Nat → Bool) (p : S Int) (h : Interior p) (n : Nat) :
    Interior (path b p n) ∧ Positive (weight b p n) := by
  induction n with
  | zero => exact ⟨h,1,by decide,rfl⟩
  | succ n ih =>
    have e := nonzero (orientPos (b n) ih.left)
    exact ⟨orientPos (b n) e.right,mulPos e.left ih.right⟩
end Toda

namespace Toda
open Scalar Scalar.CRing
variable {R : Type} [CRing R]
/-- Determinant of tI-J by expansion along the first row. -/
def characteristic (p : S R) (t : R) :=
  (t-p.1.1)*((t-p.1.2.1)*(t-p.1.2.2)-p.2.2)-p.2.1*(t-p.1.2.2)
def evaluate (a : V R) (t : R) := t*t*t-a.1*t*t+a.2.1*t-a.2.2
theorem expand (p : S R) (t : R) : characteristic p t=evaluate (poly p) t := by
  obtain ⟨⟨x,y,z⟩,u,v⟩ := p
  exact Scalar.check (minus (prod (minus (atom t) (atom x)) (minus (prod (minus (atom t) (atom y)) (minus (atom t) (atom z))) (atom v))) (prod (atom u) (minus (atom t) (atom z)))) (minus (plus (minus (prod (prod (atom t) (atom t)) (atom t)) (prod (prod (plus (plus (atom x) (atom y)) (atom z)) (atom t)) (atom t))) (prod (minus (minus (plus (plus (prod (atom x) (atom y)) (prod (atom x) (atom z))) (prod (atom y) (atom z))) (atom u)) (atom v)) (atom t))) (minus (minus (prod (prod (atom x) (atom y)) (atom z)) (prod (atom u) (atom z))) (prod (atom v) (atom x)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
theorem homogeneous (a : V R) (f t : R) :
    evaluate (degrees f a) (f*t)=f*f*f*evaluate a t := by
  obtain ⟨x,y,z⟩ := a
  exact Scalar.check (minus (plus (minus (prod (prod (prod (atom f) (atom t)) (prod (atom f) (atom t))) (prod (atom f) (atom t))) (prod (prod (prod (atom f) (atom x)) (prod (atom f) (atom t))) (prod (atom f) (atom t)))) (prod (prod (prod (atom f) (atom f)) (atom y)) (prod (atom f) (atom t)))) (prod (prod (prod (atom f) (atom f)) (atom f)) (atom z))) (prod (prod (prod (atom f) (atom f)) (atom f)) (minus (plus (minus (prod (prod (atom t) (atom t)) (atom t)) (prod (prod (atom x) (atom t)) (atom t))) (prod (atom y) (atom t))) (atom z))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
theorem polynomialAt (b : Nat → Bool) (p : S R) (n : Nat) (t : R) :
    let d := weight b p n
    characteristic (left (path b p n)) (d*t)=d*d*d*characteristic (left p) t := by
  dsimp only
  rw [expand,expand]
  change evaluate (spectrum (path b p n)) _=_
  rw [conservedAt,homogeneous]
  rfl
end Toda

namespace Toda
open Scalar Scalar.CRing
theorem neverZero {x : Int} (h : Positive x) : x≠0 := by
  obtain ⟨k,e,rfl⟩ := h
  exact fun eq => Nat.ne_of_gt e (Int.ofNat.inj eq)
theorem regular {x : Int} (h : Positive x) (m n : Int) (e : x*m=x*n) : m=n := by
  have trivial (z : Int) (g : x*z=0) : z=0 := by
    cases z with
    | ofNat u =>
      cases u with
      | zero => rfl
      | succ k => exact False.elim (neverZero (mulPos h ⟨k+1,Nat.zero_lt_succ _,rfl⟩) g)
    | negSucc k =>
      change x*(-Int.ofNat (k+1))=0 at g
      rw [mul_neg] at g
      have nz : Positive (x*Int.ofNat (k+1)) := mulPos h ⟨_,Nat.zero_lt_succ _,rfl⟩
      exact False.elim (neverZero nz (by
        have a := add_neg (x*Int.ofNat (k+1))
        rw [g,add_zero] at a
        exact a))
  exact eq_of_sub_eq_zero (trivial (m-n) (by rw [sub_eq,mul_add,mul_neg,e,add_neg]))
theorem returnStep (p : S Int) (h : Interior p) :
    forward (mirror (forward p))=mirror (scaled (factor (mirror (forward p))*factor p) p) := by
  have r := (nonzero (orientPos false (nonzero h).right)).right
  exact unique _ _ _ _ (pivots _) (backward _ _ _ _ (pivots _))
    (regular r.1) (regular r.2.1)
theorem reverseAt (b : Nat → Bool) (p : S Int) (h : Interior p) (n : Nat) :
    let x := view (b n) (path b p n)
    let y := view (b n) (path b p (n+1))
    forward (mirror y)=mirror (scaled (factor (mirror y)*factor x) x) := by
  dsimp only
  rw [advance,step,undo]
  exact returnStep _ (orientPos (b n) (interiorAt b p h n).left)
end Toda

namespace Toda
open Scalar Scalar.CRing
def field (u : UInt8) := Int.ofNat u.toNat
def pivotWord (x u y v : UInt8) : UInt32 :=
  x.toUInt32*y.toUInt32+(x.toUInt32+u.toUInt32)*v.toUInt32
def edgeWord (x u y : UInt8) : UInt32 :=
  (x.toUInt32+u.toUInt32)*y.toUInt32
def bondWord (x y : UInt8) : UInt32 := x.toUInt32*y.toUInt32
theorem pivotRule (x u y v : UInt8) :
    pivotWord x u y v=x.toUInt32*y.toUInt32+(x.toUInt32+u.toUInt32)*v.toUInt32 := rfl
theorem edgeRule (x u y : UInt8) :
    edgeWord x u y=(x.toUInt32+u.toUInt32)*y.toUInt32 := rfl
theorem bondRule (x y : UInt8) : bondWord x y=x.toUInt32*y.toUInt32 := rfl
theorem pivotExact (x u y v : UInt8) :
    (pivotWord x u y v).toNat=x.toNat*y.toNat+(x.toNat+u.toNat)*v.toNat := by
  rw [pivotRule]
  have h := Reading.byte x
  exact (Reading.sum (Reading.times h (Reading.byte y) (by decide))
    (Reading.times (Reading.sum h (Reading.byte u) (by decide)) (Reading.byte v)
     (by decide)) (by decide)).left
theorem edgeExact (x u y : UInt8) :
    (edgeWord x u y).toNat=(x.toNat+u.toNat)*y.toNat := by
  rw [edgeRule]
  exact (Reading.times (Reading.sum (Reading.byte x) (Reading.byte u) (by decide))
    (Reading.byte y) (by decide)).left
theorem bondExact (x y : UInt8) :
    (bondWord x y).toNat=x.toNat*y.toNat := by
  rw [bondRule]
  exact (Reading.times (Reading.byte x) (Reading.byte y) (by decide)).left

/-- Process the other digit pair after the right variables have been lifted. -/
def gather (f : UInt8 → UInt8 → Int) : Nat → Nat → Nat → Int
  | 0, _, _ => 0
  | m+1, x, y => if x=0 ∧ y=0 then 0 else
      f (UInt8.ofNat x) (UInt8.ofNat y) + Int.ofNat 256*gather f m (x/256) (y/256)
theorem gatherLaw {f : UInt8 → UInt8 → Int} {a b : Int}
    (law : ∀ i j, f i j=a*field i+b*field j) (m x y : Nat) (hx : x≤m) (hy : y≤m) :
    gather f m x y=a*Int.ofNat x+b*Int.ofNat y := by
  have regroup {R : Type} [CRing R] (a b k i j u v : R) :
      a*i+b*j+k*(a*u+b*v)=a*(i+k*u)+b*(j+k*v) :=
    Scalar.check (plus (plus (prod (atom a) (atom i)) (prod (atom b) (atom j))) (prod (atom k) (plus (prod (atom a) (atom u)) (prod (atom b) (atom v))))) (plus (prod (atom a) (plus (atom i) (prod (atom k) (atom u)))) (prod (atom b) (plus (atom j) (prod (atom k) (atom v))))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  have low (z : Nat) :
      field (UInt8.ofNat z)+Int.ofNat 256*Int.ofNat (z/256)=Int.ofNat z :=
    congrArg Int.ofNat (Radix.low z)
  have zero : a*Int.ofNat 0+b*Int.ofNat 0=0 := by
    change a*0+b*0=0
    rw [mul_zero,mul_zero,add_zero]
  induction m generalizing x y with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hx,Nat.eq_zero_of_le_zero hy,zero]
    rfl
  | succ m ih =>
    rw [gather]
    exact Decidable.byCases (p:=x=0 ∧ y=0)
      (fun e => by rw [ite_eq_left e,e.1,e.2,zero])
      (fun e => by rw [ite_eq_right e,law,ih _ _ (Radix.lower hx) (Radix.lower hy),
                      regroup,low,low])

def signedPair (f : UInt8 → UInt8 → Int) (x y : Int) :=
  gather f (pp x+pp y) (pp x) (pp y) - gather f (nn x+nn y) (nn x) (nn y)
theorem pairLaw {f : UInt8 → UInt8 → Int} {a b : Int}
    (law : ∀ i j, f i j=a*field i+b*field j) (x y : Int) :
    signedPair f x y=a*x+b*y := by
  unfold signedPair
  rw [gatherLaw law _ _ _ (Nat.le_add_right _ _) (Nat.le_add_left _ _),
      gatherLaw law _ _ _ (Nat.le_add_right _ _) (Nat.le_add_left _ _),
      Digits.combine,Digits.halves,Digits.halves]

def pivot (x u y v : Int) := signedPair (fun i j => Digits.two (pivotWord i j) y v) x u
def edge (x u y : Int) := signedPair (fun i j => Digits.signed (edgeWord i j) y) x u
def bond (x y : Int) := signedPair (fun i _ => Digits.signed (bondWord i) y) x 0

theorem pivotLift (x u y v : Int) : pivot x u y v=x*y+(x+u)*v := by
  have aux {R : Type} [CRing R] (x u y v : R) : x*y+(x+u)*v=(y+v)*x+v*u :=
    Scalar.check (plus (prod (atom x) (atom y)) (prod (plus (atom x) (atom u)) (atom v))) (plus (prod (plus (atom y) (atom v)) (atom x)) (prod (atom v) (atom u))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  rw [pivot,aux]
  apply pairLaw
  intro i j
  rw [Digits.twoExact (pivotExact i j)]
  exact aux (field i) (field j) y v
theorem edgeLift (x u y : Int) : edge x u y=(x+u)*y := by
  have aux (i j : Int) : (i+j)*y=y*i+y*j := by rw [mul_comm,mul_add]
  rw [edge,aux]
  apply pairLaw
  intro i j
  rw [Digits.times (edgeExact i j)]
  exact aux (field i) (field j)
theorem bondLift (x y : Int) : bond x y=x*y := by
  have law (i j : UInt8) : Digits.signed (bondWord i) y=y*field i+0*field j := by
    rw [Digits.times (bondExact i),zero_mul,add_zero,mul_comm]
    rfl
  rw [bond,pairLaw law,zero_mul,add_zero,mul_comm y]

def sweep (p : S Int) : S Int × Int :=
  let x := p.1.1
  let y := p.1.2.1
  let z := p.1.2.2
  let u := p.2.1
  let v := p.2.2
  let c := pivot x u y v
  let f := edge x u c
  (((edge x u f,bond c c,bond z (bond x (edge x u y))),bond y (bond u c),
     edge x u (edge x u (bond z v))),f)

theorem sweepExact (p : S Int) : sweep p=(forward p,factor p) := by
  unfold sweep
  dsimp only
  simp only [pivotLift,edgeLift,bondLift]
  rw [mul_comm (p.1.1+p.2.1) p.1.2.1]
  rfl

def words (b : Nat → Bool) (p : S Int) : Nat → S Int × Int
  | 0 => (p,1)
  | n+1 =>
    let t := words b p n
    let r := sweep (view (b n) t.1)
    (view (b n) r.1,bond r.2 t.2)
theorem wordsExact (b : Nat → Bool) (p : S Int) (n : Nat) :
    words b p n=(path b p n,weight b p n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [words]
    rw [ih,sweepExact,bondLift,advance,weight]
    rfl

theorem readQD (b : Nat → Bool) (p : S Int) (n : Nat) :
    QD (view (b n) (words b p n).1) (view (b n) (words b p (n+1)).1)
       (gain (b n) (words b p n).1) := by
  rw [wordsExact,wordsExact]
  exact qdAt _ _ _

theorem readLax (b : Nat → Bool) (p : S Int) (n : Nat) (w : V Int) :
    let q := view (b n) (words b p n).1
    let r := view (b n) (words b p (n+1)).1
    let g := factor q
    jacobi r (words b p (n+1)).2 w=
      stretch (g*g) (upper q (words b p n).2 (lower q (words b p n).2 w)) := by
  dsimp only
  rw [wordsExact,wordsExact]
  exact laxAt _ _ _ _

theorem readSpectrum (b : Nat → Bool) (p : S Int) (n : Nat) :
    spectrum (words b p n).1=degrees (words b p n).2 (spectrum p) := by
  rw [wordsExact]
  exact conservedAt _ _ _

theorem readPhysical (b : Nat → Bool) (p : S Int) (h : Interior p) (n : Nat) :
    Interior (words b p n).1 ∧ Positive (words b p n).2 ∧
    spectrum (words b p n).1=degrees (words b p n).2 (spectrum p) := by
  rw [wordsExact]
  exact ⟨(interiorAt b p h n).1,(interiorAt b p h n).2,conservedAt _ _ _⟩
end Toda

namespace Toda
open Scalar Scalar.CRing
theorem readPolynomial (b : Nat → Bool) (p : S Int) (n : Nat) (t : Int) :
    let d := (words b p n).2
    characteristic (left (words b p n).1) (d*t)=d*d*d*characteristic (left p) t := by
  dsimp only
  rw [wordsExact]
  exact polynomialAt _ _ _ _
theorem mixed :
    sweep ((1,1,1),1,1)=(((12,9,2),3,4),6) ∧
    spectrum (((1:Int),1,1),1,1)=(5,6,1) ∧
    pivot 257 (-1) 3 2=1283 := ⟨rfl,rfl,rfl⟩
end Toda

namespace Toda
theorem readReverse (b : Nat → Bool) (p : S Int) (h : Interior p) (n : Nat) :
    let x := view (b n) (words b p n).1
    let y := view (b n) (words b p (n+1)).1
    (sweep (mirror y)).1=mirror (scaled ((sweep (mirror y)).2*(sweep x).2) x) := by
  dsimp only
  rw [wordsExact,wordsExact,sweepExact,sweepExact]
  exact reverseAt _ _ h _
end Toda
