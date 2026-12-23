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

namespace Coupling
open Scalar Scalar.CRing
variable {R : Type} [CRing R]
abbrev V (R : Type) := R × R × R × R
abbrev State (R : Type) := V R × R

/-- Fluid plug velocity, the two structural velocities, spring extension. -/
def momentum (x : V R) := x.1+x.2.1+x.2.2.1
def energy (x : V R) :=
  x.1*x.1+x.2.1*x.2.1+x.2.2.1*x.2.2.1+x.2.2.2*x.2.2.2
def twice (x : R) := x+x
def triple (x : R) := x+x+x
def gap (d a b : R) (x : V R) := d*x.1-a*x.2.1-b*x.2.2.1
def mass (d a b : R) := d*d+a*a+b*b
def power (d a b j : R) (x : V R) := -(d*j)*x.1+a*j*x.2.1+b*j*x.2.2.1
def net (d a b j : R) := -(d*j)+a*j+b*j
def transfer (d a b k j : R) (x : V R) :=
  (k*x.1-d*j,k*x.2.1+a*j,k*x.2.2.1+b*j,k*x.2.2.2)
def contact (d a b : R) (x : V R) :=
  transfer d a b (mass d a b) (gap d a b x) x

theorem work (d a b j : R) (x : V R) :
    power d a b j x=-(j*gap d a b x) := by
  obtain ⟨f,s,t,z⟩ := x
  exact Scalar.check (plus (plus (prod (flip (prod (atom d) (atom j))) (atom f)) (prod (prod (atom a) (atom j)) (atom s))) (prod (prod (atom b) (atom j)) (atom t))) (flip (prod (atom j) (minus (minus (prod (atom d) (atom f)) (prod (atom a) (atom s))) (prod (atom b) (atom t))))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem balance (a b j : R) : net (a+b) a b j=0 :=
  Scalar.check (plus (plus (flip (prod (plus (atom a) (atom b)) (atom j))) (prod (atom a) (atom j))) (prod (atom b) (atom j))) (atom (0:R)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem netIff (d a b : R) : (∀ j, net d a b j=0) ↔ d=a+b := by
  constructor
  · intro h
    have e := h 1
    rw [net,mul_one,mul_one,mul_one,add_assoc,add_comm] at e
    exact (eq_of_sub_eq_zero (by rw [sub_eq]; exact e)).symm
  · intro h
    rw [h]
    exact balance a b

theorem workIff (d a b : R) (x : V R) :
    (∀ j, power d a b j x=0) ↔ gap d a b x=0 := by
  constructor
  · intro h
    have e := h 1
    rw [work,one_mul] at e
    have q := add_neg (gap d a b x)
    rw [e,add_zero] at q
    exact q
  · intro h j
    rw [work,h,mul_zero]
    exact Scalar.check (flip (atom (0:R))) (atom (0:R)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem compatible (d a b : R) (x : V R) :
    gap d a b (contact d a b x)=0 := by
  have residual (f s t k j : R) :
      d*(k*f-d*j)-a*(k*s+a*j)-b*(k*t+b*j)=k*(d*f-a*s-b*t)-(d*d+a*a+b*b)*j :=
    Scalar.check (minus (minus (prod (atom d) (minus (prod (atom k) (atom f)) (prod (atom d) (atom j)))) (prod (atom a) (plus (prod (atom k) (atom s)) (prod (atom a) (atom j))))) (prod (atom b) (plus (prod (atom k) (atom t)) (prod (atom b) (atom j))))) (minus (prod (atom k) (minus (minus (prod (atom d) (atom f)) (prod (atom a) (atom s))) (prod (atom b) (atom t)))) (prod (plus (plus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b))) (atom j))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  unfold contact transfer
  rw [gap]
  dsimp only
  rw [residual]
  exact sub_self _

theorem transmitted (d a b k j : R) (x : V R) :
    momentum (transfer d a b k j x)=k*momentum x+net d a b j := by
  obtain ⟨f,s,t,z⟩ := x
  exact Scalar.check (plus (plus (minus (prod (atom k) (atom f)) (prod (atom d) (atom j))) (plus (prod (atom k) (atom s)) (prod (atom a) (atom j)))) (plus (prod (atom k) (atom t)) (prod (atom b) (atom j)))) (plus (prod (atom k) (plus (plus (atom f) (atom s)) (atom t))) (plus (plus (flip (prod (atom d) (atom j))) (prod (atom a) (atom j))) (prod (atom b) (atom j)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem impact (d a b k j : R) (x : V R) :
    energy (transfer d a b k j x)=
    k*k*energy x-k*j*(gap d a b x+gap d a b x)+mass d a b*j*j := by
  obtain ⟨f,s,t,z⟩ := x
  exact Scalar.check (plus (plus (plus (prod (minus (prod (atom k) (atom f)) (prod (atom d) (atom j))) (minus (prod (atom k) (atom f)) (prod (atom d) (atom j)))) (prod (plus (prod (atom k) (atom s)) (prod (atom a) (atom j))) (plus (prod (atom k) (atom s)) (prod (atom a) (atom j))))) (prod (plus (prod (atom k) (atom t)) (prod (atom b) (atom j))) (plus (prod (atom k) (atom t)) (prod (atom b) (atom j))))) (prod (prod (atom k) (atom z)) (prod (atom k) (atom z)))) (plus (minus (prod (prod (atom k) (atom k)) (plus (plus (plus (prod (atom f) (atom f)) (prod (atom s) (atom s))) (prod (atom t) (atom t))) (prod (atom z) (atom z)))) (prod (prod (atom k) (atom j)) (plus (minus (minus (prod (atom d) (atom f)) (prod (atom a) (atom s))) (prod (atom b) (atom t))) (minus (minus (prod (atom d) (atom f)) (prod (atom a) (atom s))) (prod (atom b) (atom t)))))) (prod (prod (plus (plus (prod (atom d) (atom d)) (prod (atom a) (atom a))) (prod (atom b) (atom b))) (atom j)) (atom j))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem projection (d a b : R) (x : V R) :
    energy (contact d a b x)+mass d a b*gap d a b x*gap d a b x=
      mass d a b*mass d a b*energy x := by
  have e (k j h : R) : k*k*h-k*j*(j+j)+k*j*j+k*j*j=k*k*h :=
    Scalar.check (plus (plus (minus (prod (prod (atom k) (atom k)) (atom h)) (prod (prod (atom k) (atom j)) (plus (atom j) (atom j)))) (prod (prod (atom k) (atom j)) (atom j))) (prod (prod (atom k) (atom j)) (atom j))) (prod (prod (atom k) (atom k)) (atom h)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  rw [contact,impact,e]

/-- Unit masses and stiffness. The free structural stage is implicit midpoint at unit time. -/
def predict (r : R) (x : V R) :=
  (triple (x.1+r),twice (x.2.1-x.2.2.2)+x.2.2.1,
   twice (x.2.2.1+x.2.2.2)+x.2.1,twice (x.2.1-x.2.2.1)+x.2.2.2)
def free (r : R) (x y : V R) :=
  y.1=triple (x.1+r) ∧
  twice (y.2.1-triple x.2.1)=-(triple x.2.2.2+y.2.2.2) ∧
  twice (y.2.2.1-triple x.2.2.1)=triple x.2.2.2+y.2.2.2 ∧
  twice (y.2.2.2-triple x.2.2.2)=triple (x.2.1-x.2.2.1)+(y.2.1-y.2.2.1)

theorem midpoint (r : R) (x : V R) : free r x (predict r x) := by
  obtain ⟨f,s,t,z⟩ := x
  refine ⟨rfl,?_,?_,?_⟩
  · exact Scalar.check (plus (minus (plus (plus (minus (atom s) (atom z)) (minus (atom s) (atom z))) (atom t)) (plus (plus (atom s) (atom s)) (atom s))) (minus (plus (plus (minus (atom s) (atom z)) (minus (atom s) (atom z))) (atom t)) (plus (plus (atom s) (atom s)) (atom s)))) (flip (plus (plus (plus (atom z) (atom z)) (atom z)) (plus (plus (minus (atom s) (atom t)) (minus (atom s) (atom t))) (atom z)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · exact Scalar.check (plus (minus (plus (plus (plus (atom t) (atom z)) (plus (atom t) (atom z))) (atom s)) (plus (plus (atom t) (atom t)) (atom t))) (minus (plus (plus (plus (atom t) (atom z)) (plus (atom t) (atom z))) (atom s)) (plus (plus (atom t) (atom t)) (atom t)))) (plus (plus (plus (atom z) (atom z)) (atom z)) (plus (plus (minus (atom s) (atom t)) (minus (atom s) (atom t))) (atom z))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  · exact Scalar.check (plus (minus (plus (plus (minus (atom s) (atom t)) (minus (atom s) (atom t))) (atom z)) (plus (plus (atom z) (atom z)) (atom z))) (minus (plus (plus (minus (atom s) (atom t)) (minus (atom s) (atom t))) (atom z)) (plus (plus (atom z) (atom z)) (atom z)))) (plus (plus (plus (minus (atom s) (atom t)) (minus (atom s) (atom t))) (minus (atom s) (atom t))) (minus (plus (plus (minus (atom s) (atom z)) (minus (atom s) (atom z))) (atom t)) (plus (plus (plus (atom t) (atom z)) (plus (atom t) (atom z))) (atom s)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

def workIn (r : R) (x : V R) := r*(x.1+x.1+r)
def three : R := 1+1+1
theorem tripleMul (x : R) : triple x=three*x := by
  rw [three,add_mul,add_mul,one_mul]; rfl

theorem freeMomentum (r : R) (x : V R) :
    momentum (predict r x)=three*(momentum x+r) := by
  obtain ⟨f,s,t,z⟩ := x
  exact Scalar.check (plus (plus (plus (plus (plus (atom f) (atom r)) (plus (atom f) (atom r))) (plus (atom f) (atom r))) (plus (plus (minus (atom s) (atom z)) (minus (atom s) (atom z))) (atom t))) (plus (plus (plus (atom t) (atom z)) (plus (atom t) (atom z))) (atom s))) (prod (plus (plus (atom (1:R)) (atom (1:R))) (atom (1:R))) (plus (plus (plus (atom f) (atom s)) (atom t)) (atom r))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem freeEnergy (r : R) (x : V R) :
    energy (predict r x)=three*three*(energy x+workIn r x) := by
  have square (i j : R) :
      (i+i+j)*(i+i+j)=j*j+((1+1)*(1+1))*(i*i+i*j) :=
    Scalar.check (prod (plus (plus (atom i) (atom i)) (atom j)) (plus (plus (atom i) (atom i)) (atom j))) (plus (prod (atom j) (atom j)) (prod (prod (plus (atom (1:R)) (atom (1:R))) (plus (atom (1:R)) (atom (1:R)))) (plus (prod (atom i) (atom i)) (prod (atom i) (atom j))))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  have collect (k m n o u v w : R) :
      m+k*u+(n+k*v)+(o+k*w)=m+n+o+k*(u+v+w) :=
    Scalar.check (plus (plus (plus (atom m) (prod (atom k) (atom u))) (plus (atom n) (prod (atom k) (atom v)))) (plus (atom o) (prod (atom k) (atom w)))) (plus (plus (plus (atom m) (atom n)) (atom o)) (prod (atom k) (plus (plus (atom u) (atom v)) (atom w)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  have twiceSum (s t z : R) :
      ((s-z)*(s-z)+(s-z)*t)+((t+z)*(t+z)+(t+z)*s)+((s-t)*(s-t)+(s-t)*z)=
      (1+1)*(s*s+t*t+z*z) :=
    Scalar.check (plus (plus (plus (prod (minus (atom s) (atom z)) (minus (atom s) (atom z))) (prod (minus (atom s) (atom z)) (atom t))) (plus (prod (plus (atom t) (atom z)) (plus (atom t) (atom z))) (prod (plus (atom t) (atom z)) (atom s)))) (plus (prod (minus (atom s) (atom t)) (minus (atom s) (atom t))) (prod (minus (atom s) (atom t)) (atom z)))) (prod (plus (atom (1:R)) (atom (1:R))) (plus (plus (prod (atom s) (atom s)) (prod (atom t) (atom t))) (prod (atom z) (atom z)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  have nine (h : R) :
      h+(1+1)*(1+1)*((1+1)*h)=three*three*h :=
    Scalar.check (plus (atom h) (prod (prod (plus (atom (1:R)) (atom (1:R))) (plus (atom (1:R)) (atom (1:R)))) (prod (plus (atom (1:R)) (atom (1:R))) (atom h)))) (prod (prod (plus (plus (atom (1:R)) (atom (1:R))) (atom (1:R))) (plus (plus (atom (1:R)) (atom (1:R))) (atom (1:R)))) (atom h)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  have spring (s t z : R) :
      (s-z+(s-z)+t)*(s-z+(s-z)+t)+(t+z+(t+z)+s)*(t+z+(t+z)+s)+
      (s-t+(s-t)+z)*(s-t+(s-t)+z)=three*three*(s*s+t*t+z*z) := by
    rw [square,square,square,collect,twiceSum,add_comm (t*t) (s*s),nine]
  have sum (m f s t z : R) :
      m*(f+r)*(m*(f+r))+m*m*(s*s+t*t+z*z)=m*m*(f*f+s*s+t*t+z*z+r*(f+f+r)) :=
    Scalar.check (plus (prod (prod (atom m) (plus (atom f) (atom r))) (prod (atom m) (plus (atom f) (atom r)))) (prod (prod (atom m) (atom m)) (plus (plus (prod (atom s) (atom s)) (prod (atom t) (atom t))) (prod (atom z) (atom z))))) (prod (prod (atom m) (atom m)) (plus (plus (plus (plus (prod (atom f) (atom f)) (prod (atom s) (atom s))) (prod (atom t) (atom t))) (prod (atom z) (atom z))) (prod (atom r) (plus (plus (atom f) (atom f)) (atom r))))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  obtain ⟨f,s,t,z⟩ := x
  change triple (f+r)*triple (f+r)+(s-z+(s-z)+t)*(s-z+(s-z)+t)+
    (t+z+(t+z)+s)*(t+z+(t+z)+s)+(s-t+(s-t)+z)*(s-t+(s-t)+z)=_
  have rearrange (a b c d : R) : a+b+c+d=a+(b+c+d) := by
    rw [add_assoc (a+b),add_assoc,← add_assoc b]
  rw [tripleMul,rearrange,spring]
  exact sum _ _ _ _ _
end Coupling

namespace Coupling
open Scalar Scalar.CRing
variable {R : Type} [CRing R]
def impedance (a b : R) := mass (a+b) a b
def factor (a b : R) := impedance a b*three
def freeStage (p : R) (x : State R) := predict (x.2*p) x.1
def residual (a b p : R) (x : State R) := gap (a+b) a b (freeStage p x)
def step (a b p : R) (x : State R) :=
  (contact (a+b) a b (freeStage p x),factor a b*x.2)
def spent (a b p : R) (x : State R) :=
  impedance a b*residual a b p x*residual a b p x

theorem totalStep (a b p : R) (x : State R) :
    momentum (step a b p x).1 = factor a b*(momentum x.1+x.2*p) := by
  unfold step contact freeStage
  dsimp only
  rw [transmitted,balance,add_zero,freeMomentum,← mul_assoc]
  rfl

theorem budget (a b p : R) (x : State R) :
    energy (step a b p x).1 + spent a b p x =
    factor a b*factor a b*(energy x.1+workIn (x.2*p) x.1) := by
  change energy (contact (a+b) a b (freeStage p x)) +
     mass (a+b) a b*gap (a+b) a b (freeStage p x)*gap (a+b) a b (freeStage p x)=_
  rw [projection,freeStage,freeEnergy]
  have aux (k m z : R) : k*k*(m*m*z)=k*m*(k*m)*z :=
    Scalar.check (prod (prod (atom k) (atom k)) (prod (prod (atom m) (atom m)) (atom z))) (prod (prod (prod (atom k) (atom m)) (prod (atom k) (atom m))) (atom z)) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)
  exact aux _ _ _

def path (a b p : Nat → R) (x : V R) : Nat → State R
  | 0 => (x,1)
  | n+1 => step (a n) (b n) (p n) (path a b p x n)
def sumPressure (p : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => sumPressure p n+p n

theorem advance (a b p : Nat → R) (x : V R) (n : Nat) :
    path a b p x (n+1)=step (a n) (b n) (p n) (path a b p x n) := rfl
theorem freeAt (a b p : Nat → R) (x : V R) (n : Nat) :
    let h := path a b p x n
    free (h.2*p n) h.1 (freeStage (p n) h) := midpoint _ _

theorem fluxAt (a b p : Nat → R) (x : V R) (n : Nat) :
    let h := path a b p x n
    let y := (path a b p x (n+1)).1
    let j := residual (a n) (b n) (p n) h
    let d := a n+b n
    net d (a n) (b n) j=0 ∧ gap d (a n) (b n) y=0 ∧ power d (a n) (b n) j y=0 := by
  dsimp only
  have e : gap (a n+b n) (a n) (b n) (path a b p x (n+1)).1=0 :=
    compatible _ _ _ _
  exact ⟨balance _ _ _,e,(workIff _ _ _ _).mpr e _⟩

theorem momentumAt (a b p : Nat → R) (x : V R) (n : Nat) :
    momentum (path a b p x n).1 = (path a b p x n).2*(momentum x+sumPressure p n) := by
  induction n with
  | zero =>
    rw [path,sumPressure,add_zero]
    exact (one_mul _).symm
  | succ n ih =>
    rw [advance,totalStep,ih,sumPressure,← mul_add,add_assoc]
    exact (mul_assoc _ _ _).symm

/-- Credit is the accumulated pressure work. Debt is the accumulated impact loss. -/
def credit (a b p : Nat → R) (h : Nat → State R) : Nat → R
  | 0 => 0
  | n+1 => factor (a n) (b n)*factor (a n) (b n)*
      (credit a b p h n+workIn ((h n).2*p n) (h n).1)
def debt (a b p : Nat → R) (h : Nat → State R) : Nat → R
  | 0 => 0
  | n+1 => factor (a n) (b n)*factor (a n) (b n)*debt a b p h n+
      spent (a n) (b n) (p n) (h n)

theorem ledger (e f l k d old paid cost charge : R)
    (now : f+l=k*k*(e+charge)) (prior : e+cost=d*d*old+paid) :
    f+(k*k*cost+l)=k*d*(k*d)*old+k*k*(paid+charge) := by
  have move : e+charge+cost=e+cost+charge := by rw [add_assoc,add_comm charge,← add_assoc]
  rw [add_comm (k*k*cost),← add_assoc,now,← mul_add,move,prior]
  exact Scalar.check (prod (prod (atom k) (atom k)) (plus (plus (prod (prod (atom d) (atom d)) (atom old)) (atom paid)) (atom charge))) (plus (prod (prod (prod (atom k) (atom d)) (prod (atom k) (atom d))) (atom old)) (prod (prod (atom k) (atom k)) (plus (atom paid) (atom charge)))) (by simp only [-eq_self,mul_add,add_mul, mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul, one_mul, mul_one, add_assoc, add_comm, add_left_comm, add_zero, zero_add]; rfl)

theorem energyAt (a b p : Nat → R) (x : V R) (n : Nat) :
    let h := path a b p x
    energy (h n).1 + debt a b p h n = (h n).2*(h n).2*energy x + credit a b p h n := by
  dsimp only
  induction n with
  | zero =>
    rw [path,debt,credit]
    dsimp only
    rw [one_mul,one_mul]
  | succ n ih =>
    rw [advance,debt,credit]
    exact ledger _ _ _ _ _ _ _ _ _ (budget _ _ _ _) ih

def Positive (x : Int) := ∃ k : Nat, 0<k ∧ x=Int.ofNat k
def Nonnegative (x : Int) := ∃ k : Nat, x=Int.ofNat k
theorem squareNN (x : Int) : Nonnegative (x*x) := by
  cases x with
  | ofNat m => exact ⟨m*m,rfl⟩
  | negSucc m => exact ⟨(m+1)*(m+1),rfl⟩
theorem multiplyNN {x y : Int} (h : Nonnegative x) (g : Nonnegative y) : Nonnegative (x*y) := by
  obtain ⟨m,rfl⟩ := h
  obtain ⟨n,rfl⟩ := g
  exact ⟨m*n,rfl⟩
theorem combineNN {x y : Int} (h : Nonnegative x) (g : Nonnegative y) : Nonnegative (x+y) := by
  obtain ⟨m,rfl⟩ := h
  obtain ⟨n,rfl⟩ := g
  exact ⟨m+n,rfl⟩
theorem lossNN (a b p : Int) (x : State Int) : Nonnegative (spent a b p x) := by
  rw [spent,mul_assoc]
  exact multiplyNN (combineNN (combineNN (squareNN _) (squareNN _)) (squareNN _)) (squareNN _)
theorem debtNN (a b p : Nat → Int) (h : Nat → State Int) (n : Nat) :
    Nonnegative (debt a b p h n) := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih => exact combineNN (multiplyNN (squareNN _) ih) (lossNN _ _ _ _)

theorem upperAt (a b p : Nat → Int) (x : V Int) (n : Nat) :
    let h := path a b p x
    ∃ k : Nat, energy (h n).1 + Int.ofNat k=(h n).2*(h n).2*energy x+credit a b p h n := by
  obtain ⟨k,e⟩ := debtNN a b p (path a b p x) n
  exact ⟨k,by rw [← e]; exact energyAt _ _ _ _ _⟩
end Coupling

namespace Coupling
open Scalar Scalar.CRing
def springWord (x y : UInt8) : UInt32 := x.toUInt32+x.toUInt32+y.toUInt32
def loadWord (a x : UInt8) : UInt32 := a.toUInt32*x.toUInt32
def resultantWord (a b x : UInt8) : UInt32 :=
  (a.toUInt32+b.toUInt32)*x.toUInt32
def inertiaWord (a b x : UInt8) : UInt32 :=
  let d := a.toUInt32+b.toUInt32
  (d*d+a.toUInt32*a.toUInt32+b.toUInt32*b.toUInt32)*x.toUInt32
theorem springRule (x y : UInt8) :
    springWord x y=x.toUInt32+x.toUInt32+y.toUInt32 := rfl
theorem loadRule (a x : UInt8) :
    loadWord a x=a.toUInt32*x.toUInt32 := rfl
theorem resultantRule (a b x : UInt8) :
    resultantWord a b x=(a.toUInt32+b.toUInt32)*x.toUInt32 := rfl
theorem inertiaRule (a b x : UInt8) :
    inertiaWord a b x=((a.toUInt32+b.toUInt32)*(a.toUInt32+b.toUInt32)+
      a.toUInt32*a.toUInt32+b.toUInt32*b.toUInt32)*x.toUInt32 := rfl

theorem springExact (x y : UInt8) :
    (springWord x y).toNat=2*x.toNat+1*y.toNat := by
  rw [springRule,Nat.one_mul,Nat.mul_comm 2, Nat.mul_succ,Nat.mul_one]
  have h := Reading.byte x
  exact (Reading.sum (Reading.sum h h (by decide)) (Reading.byte y) (by decide)).left
theorem loadExact (a x : UInt8) :
    (loadWord a x).toNat=a.toNat*x.toNat := by
  rw [loadRule]
  exact (Reading.times (Reading.byte a) (Reading.byte x) (by decide)).left
theorem resultantExact (a b x : UInt8) :
    (resultantWord a b x).toNat=(a.toNat+b.toNat)*x.toNat := by
  rw [resultantRule]
  exact (Reading.times (Reading.sum (Reading.byte a) (Reading.byte b) (by decide))
    (Reading.byte x) (by decide)).left
theorem inertiaExact (a b x : UInt8) :
    (inertiaWord a b x).toNat=((a.toNat+b.toNat)*(a.toNat+b.toNat)+
      a.toNat*a.toNat+b.toNat*b.toNat)*x.toNat := by
  rw [inertiaRule]
  have h := Reading.byte a
  have g := Reading.byte b
  have d := Reading.sum h g (by decide)
  exact (Reading.times (Reading.sum (Reading.sum (Reading.times d d (by decide))
    (Reading.times h h (by decide)) (by decide)) (Reading.times g g (by decide)) (by decide))
    (Reading.byte x) (by decide)).left

def field (a : UInt8) := Int.ofNat a.toNat
def directed (p : UInt8) (u : Bool) := if u then field p else -field p
def spring (x y : Int) := Digits.two springWord x y
def push (a : UInt8) (x : Int) := Digits.signed (loadWord a) x
def mix (a b : UInt8) (x : Int) := Digits.signed (resultantWord a b) x
def inertia (a b : UInt8) (x : Int) := Digits.signed (inertiaWord a b) x
def pressure (p : UInt8) (u : Bool) (x : Int) :=
  if u then push p x else -(push p x)
def trial (p : UInt8) (u : Bool) (x : State Int) :=
  let f := x.1.1 + pressure p u x.2
  let s := x.1.2.1
  let t := x.1.2.2.1
  let z := x.1.2.2.2
  (spring f f,spring (s-z) t,spring (t+z) s,spring (s-t) z)
def multiplier (a b : UInt8) (x : V Int) :=
  mix a b x.1 - push a x.2.1 - push b x.2.2.1
def impulses (a b : UInt8) (j : Int) :=
  (-(mix a b j),push a j,push b j)
def exchange (a b : UInt8) (x : V Int) :=
  let j := multiplier a b x
  let r := impulses a b j
  (inertia a b x.1+r.1,inertia a b x.2.1+r.2.1,
   inertia a b x.2.2.1+r.2.2,inertia a b x.2.2.2)
def machine (a b p : UInt8) (u : Bool) (x : State Int) :=
  (exchange a b (trial p u x),inertia a b (spring x.2 x.2))

theorem springLift (x y : Int) : spring x y=twice x+y := by
  rw [spring,Digits.twoExact springExact]
  change ((1:Int)+1)*x+1*y=_
  rw [add_mul,one_mul,one_mul]; rfl
theorem loadLift (a : UInt8) (x : Int) : push a x=field a*x :=
  Digits.times (loadExact a) _
theorem resultantLift (a b : UInt8) (x : Int) : mix a b x=(field a+field b)*x :=
  Digits.times (resultantExact a b) _
theorem inertiaLift (a b : UInt8) (x : Int) : inertia a b x=impedance (field a) (field b)*x :=
  Digits.times (inertiaExact a b) _
theorem pressureLift (p : UInt8) (u : Bool) (x : Int) :
    pressure p u x=x*directed p u := by
  rw [pressure,loadLift,mul_comm (field p)]
  cases u with
  | true => rfl
  | false => exact (mul_neg x (field p)).symm

theorem trialExact (p : UInt8) (u : Bool) (x : State Int) :
    trial p u x=freeStage (directed p u) x := by
  unfold trial
  dsimp only
  rw [pressureLift,springLift,springLift,springLift,springLift]
  rfl
theorem multiplierExact (a b : UInt8) (x : V Int) :
    multiplier a b x=gap (field a+field b) (field a) (field b) x := by
  rw [multiplier,resultantLift,loadLift,loadLift]; rfl
theorem impulsesExact (a b : UInt8) (j : Int) :
    (impulses a b j).1+(impulses a b j).2.1+(impulses a b j).2.2=
    net (field a+field b) (field a) (field b) j := by
  unfold impulses
  dsimp only
  rw [resultantLift,loadLift,loadLift]; rfl
theorem exchangeExact (a b : UInt8) (x : V Int) :
    exchange a b x=contact (field a+field b) (field a) (field b) x := by
  unfold exchange impulses
  dsimp only
  simp only [inertiaLift,multiplierExact,resultantLift,loadLift]
  rfl
theorem machineExact (a b p : UInt8) (u : Bool) (x : State Int) :
    machine a b p u x=step (field a) (field b) (directed p u) x := by
  rw [machine,trialExact,exchangeExact,inertiaLift,springLift]
  have e : twice x.2 + x.2=three*x.2 := tripleMul _
  rw [e,← mul_assoc]
  rfl

abbrev Stream := Nat → UInt8
abbrev Sign := Nat → Bool
def value (a : Stream) (n : Nat) := field (a n)
def drive (p : Stream) (u : Sign) (n : Nat) := directed (p n) (u n)
def words (a b p : Stream) (u : Sign) (x : V Int) : Nat → State Int
  | 0 => (x,1)
  | n+1 => machine (a n) (b n) (p n) (u n) (words a b p u x n)

theorem wordsExact (a b p : Stream) (u : Sign) (x : V Int) (n : Nat) :
    words a b p u x n=path (value a) (value b) (drive p u) x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [words,machineExact,ih,advance]; rfl
theorem creditExact (a b p : Stream) (u : Sign) (x : V Int) (n : Nat) :
    credit (value a) (value b) (drive p u) (words a b p u x) n=
    credit (value a) (value b) (drive p u) (path (value a) (value b) (drive p u) x) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [credit,ih,credit,wordsExact]
theorem debtExact (a b p : Stream) (u : Sign) (x : V Int) (n : Nat) :
    debt (value a) (value b) (drive p u) (words a b p u x) n=
    debt (value a) (value b) (drive p u) (path (value a) (value b) (drive p u) x) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [debt,ih,debt,wordsExact]

theorem posFactor (a b : UInt8) (ok : 0<a.toNat+b.toNat) :
    Positive (factor (field a) (field b)) := by
  let m := (a.toNat+b.toNat)*(a.toNat+b.toNat)+a.toNat*a.toNat+b.toNat*b.toNat
  have e : 0<m := Nat.lt_of_lt_of_le (Nat.mul_pos ok ok)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  exact ⟨m*3,Nat.mul_pos e (by decide),rfl⟩
theorem denominator (a b p : Stream) (u : Sign) (x : V Int)
    (ok : ∀ i, 0<(a i).toNat+(b i).toNat) (n : Nat) :
    Positive (words a b p u x n).2 := by
  rw [wordsExact]
  induction n with
  | zero => exact ⟨1,by decide,rfl⟩
  | succ n ih =>
    obtain ⟨k,h,e⟩ := ih
    obtain ⟨m,g,r⟩ := posFactor _ _ (ok n)
    rw [advance,step]
    dsimp only
    rw [value,value,r,e]
    exact ⟨m*k,Nat.mul_pos g h,rfl⟩

theorem readFree (a b p : Stream) (u : Sign) (x : V Int) (n : Nat) :
    let h := words a b p u x n
    free (pressure (p n) (u n) h.2) h.1 (trial (p n) (u n) h) := by
  dsimp only
  rw [wordsExact,pressureLift,trialExact]
  exact freeAt (value a) (value b) (drive p u) x n
theorem readFlux (a b p : Stream) (u : Sign) (x : V Int) (n : Nat) :
    let h := words a b p u x n
    let y := (words a b p u x (n+1)).1
    let j := multiplier (a n) (b n) (trial (p n) (u n) h)
    let r := impulses (a n) (b n) j
    r.1+r.2.1+r.2.2=0 ∧ multiplier (a n) (b n) y=0 ∧
      power (value a n+value b n) (value a n) (value b n) j y=0 := by
  dsimp only
  rw [wordsExact,wordsExact,impulsesExact,multiplierExact,multiplierExact,trialExact]
  exact fluxAt (value a) (value b) (drive p u) x n
theorem readMomentum (a b p : Stream) (u : Sign) (x : V Int) (n : Nat) :
    let h := words a b p u x n
    momentum h.1=h.2*(momentum x+sumPressure (drive p u) n) := by
  dsimp only
  rw [wordsExact]
  exact momentumAt _ _ _ _ _
theorem readEnergy (a b p : Stream) (u : Sign) (x : V Int) (n : Nat) :
    let h := words a b p u x
    energy (h n).1+debt (value a) (value b) (drive p u) h n=
    (h n).2*(h n).2*energy x+credit (value a) (value b) (drive p u) h n := by
  dsimp only
  rw [wordsExact,debtExact,creditExact]
  exact energyAt _ _ _ _ _
theorem readUpper (a b p : Stream) (u : Sign) (x : V Int) (n : Nat) :
    let h := words a b p u x
    ∃ k : Nat, energy (h n).1+Int.ofNat k=(h n).2*(h n).2*energy x+
      credit (value a) (value b) (drive p u) h n := by
  dsimp only
  rw [wordsExact,creditExact]
  exact upperAt _ _ _ _ _
theorem response :
    machine 2 3 2 false ((1,2,-1,3),1)=((21,-168,147,342),114) ∧
    impulses 2 3 (-27)=(135,-54,-81) ∧
    net (5:Int) 2 4 1=1 ∧ power (5:Int) 2 3 1 (1,0,0,0)= -5 :=
  ⟨rfl,rfl,rfl,rfl⟩
end Coupling
