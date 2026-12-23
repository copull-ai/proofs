set_option genInjectivity false
set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# Lorenz energy, sharp reciprocal steps and exact observation intervals

For the field at 10, 28 and 3*b = 8, Euler steps of length 1/q preserve
the ellipsoid of energy at most 33500 for every starting point exactly when
the positive integer q is at least 38472. The threshold is 115416 for the
field multiplied by three. We give an integer polynomial certificate for
the upper bound and one rational boundary witness for the converse.

The three observations are integer lower bounds for |x|, |y| and |z - 56|.
Calibrated observations take the integer part of each magnitude.
The registers compute the lower and upper codes of a running maximum
and test whether the same interval of steps is safe at every restart.
A lower code of 33501 is an alarm. A valid lower code and upper code
of 33501 include the cap of 33500. All other upper endpoints are open.

Sampling a continuous solution uses its own derivative and time hypotheses.
Inverting independently observed cells uses square roots. The forward
trajectory bound and the word calculation do not require square roots.
The rational example has constant observations and strictly increasing energy.
-/

namespace WordRecoveryBasis
theorem modSmall {x m : Nat} (h : x < m) : x % m = x := by
  cases x with
  | zero => rfl
  | succ x =>
    change (if m ≤ x+1 then _ else _) = _
    split
    next k => exact False.elim (Nat.not_le_of_gt h k)
    next => rfl

end WordRecoveryBasis

namespace HeatRing
open WordRecoveryBasis

/-! ## Small tools -/

theorem iteTrue {α : Type} {p : Prop} [d : Decidable p] (h : p) (a b : α) : (if p then a else b) = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse n => exact absurd h n

theorem iteFalse {α : Type} {p : Prop} [d : Decidable p] (h : ¬ p) (a b : α) : (if p then a else b) = b := by
  cases d with
  | isTrue t => exact absurd t h
  | isFalse _ => rfl

end HeatRing

set_option genCtorIdx false
set_option maxHeartbeats 120000
set_option maxRecDepth 32000
set_option linter.unusedSimpArgs false
noncomputable section
namespace Lorenz
universe u v

/-- A commutative ring presented with its canonical integer map. -/
class Ring (R : Type u) extends Add R, Mul R where
  z : Int → R
  za : ∀ a b, z (a+b) = z a + z b
  zm : ∀ a b, z (a*b) = z a * z b
  ac : ∀ a b : R, a+b=b+a
  aa : ∀ a b c : R, (a+b)+c=a+(b+c)
  az : ∀ a : R, a+z 0=a
  mc : ∀ a b : R, a*b=b*a
  ma : ∀ a b c : R, (a*b)*c=a*(b*c)
  mo : ∀ a : R, a*z 1=a
  mz : ∀ a : R, a*z 0=z 0
  dist : ∀ a b c : R, a*(b+c)=a*b+a*c
  negOne : ∀ a : R, a+z (-1)*a=z 0

variable {R : Type u} [Ring R]
abbrev Z (i : Int) : R := Ring.z i
noncomputable def neg (a : R) : R := Z (-1)*a
private theorem zadd (a : R) : Z 0+a=a := (Ring.ac _ _).trans (Ring.az _)
private theorem zmul (a : R) : Z 0*a=Z 0 := (Ring.mc _ _).trans (Ring.mz _)
private theorem omul (a : R) : Z 1*a=a := (Ring.mc _ _).trans (Ring.mo _)
private theorem rd (a b c : R) : (a+b)*c=a*c+b*c := by
  rw [Ring.mc (a+b),Ring.dist,Ring.mc c a,Ring.mc c b]
private theorem al (a b c : R) : a+(b+c)=b+(a+c) :=
  (Ring.aa _ _ _).symm.trans ((congrArg (·+c) (Ring.ac a b)).trans (Ring.aa _ _ _))
private theorem ml (a b c : R) : a*(b*c)=b*(a*c) :=
  (Ring.ma _ _ _).symm.trans ((congrArg (·*c) (Ring.mc a b)).trans (Ring.ma _ _ _))
private theorem yes {P : Prop} [s : Decidable P] (h : P) {A : Sort u} (a b : A) :
    (if P then a else b)=a := by cases s with | isTrue _ => rfl | isFalse e => exact (e h).elim
private theorem no {P : Prop} [s : Decidable P] (h : ¬P) {A : Sort u} (a b : A) :
    (if P then a else b)=b := by cases s with | isFalse _ => rfl | isTrue e => exact (h e).elim

private theorem za' (a b : Int) : (Z (a+b) : R)=Z a+Z b := Ring.za _ _
private theorem zm' (a b : Int) : (Z (a*b) : R)=Z a*Z b := Ring.zm _ _

/- Reflect polynomial identities in a fixed number of scalar invariants. -/
inductive Expr where
  | num : Int → Expr
  | var : Nat → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
noncomputable def eval (x : Nat → R) : Expr → R
  | .num c => Z c
  | .var i => x i
  | .add a b => eval x a+eval x b
  | .mul a b => eval x a*eval x b
private abbrev Terms := List (List Nat × Int)
private noncomputable def mono (x : Nat → R) : List Nat → R
  | [] => Z 1
  | i::t => x i*mono x t
private noncomputable def mergeVar (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j::s => if i≤j then i::j::s else j::mergeVar i s
private noncomputable def joinVar : List Nat → List Nat → List Nat
  | [], t => t
  | i::s,t => mergeVar i (joinVar s t)
private theorem monoIns (x : Nat → R) (i : Nat) (s : List Nat) :
    mono x (mergeVar i s)=x i*mono x s := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    change mono x (if i≤j then _ else _) = _
    cases (inferInstance : Decidable (i≤j)) with
    | isTrue h => rw [yes h]; rfl
    | isFalse h => rw [no h]; change x j*mono x (mergeVar i s)=_; rw [ih,ml]; rfl
private theorem monoJoin (x : Nat → R) (s t : List Nat) :
    mono x (joinVar s t)=mono x s*mono x t := by
  induction s with
  | nil => exact (omul _).symm
  | cons i s ih => change mono x (mergeVar i (joinVar s t))=_; rw [monoIns,ih]; exact (Ring.ma _ _ _).symm
private noncomputable def termsVal (x : Nat → R) : Terms → R
  | [] => Z 0
  | (s,c)::t => Z c*mono x s+termsVal x t
private noncomputable def insertTerm (s : List Nat) (a : Int) : Terms → Terms
  | [] => [(s,a)]
  | (t,b)::q => if s=t then (t,a+b)::q else (t,b)::insertTerm s a q
private theorem insertVal (x : Nat → R) (s : List Nat) (a : Int) (q : Terms) :
    termsVal x (insertTerm s a q)=Z a*mono x s+termsVal x q := by
  induction q with
  | nil => rfl
  | cons t q ih =>
    obtain ⟨v,b⟩ := t
    change termsVal x (if s=v then _ else _) = _
    cases (inferInstance : Decidable (s=v)) with
    | isTrue h =>
      subst v; rw [yes rfl]; change Z (a+b)*mono x s+_=_
      rw [za',rd,Ring.aa]; rfl
    | isFalse h => rw [no h]; change _+termsVal x (insertTerm s a q)=_; rw [ih,al]; rfl
private noncomputable def polyAdd : Terms → Terms → Terms
  | [],q => q
  | (t,a)::p,q => insertTerm t a (polyAdd p q)
private theorem polyAddVal (x : Nat → R) (p q : Terms) :
    termsVal x (polyAdd p q)=termsVal x p+termsVal x q := by
  induction p with
  | nil => exact (zadd _).symm
  | cons t p ih => obtain ⟨s,a⟩ := t; rw [polyAdd,insertVal,ih]; exact (Ring.aa _ _ _).symm
private noncomputable def prodTerm (s : List Nat) (a : Int) : Terms → Terms
  | [] => []
  | (t,b)::p => (joinVar s t,a*b)::prodTerm s a p
private theorem prodTermVal (x : Nat → R) (s : List Nat) (a : Int) (p : Terms) :
    termsVal x (prodTerm s a p)=(Z a*mono x s)*termsVal x p := by
  induction p with
  | nil => exact (Ring.mz _).symm
  | cons t p ih =>
    obtain ⟨t,b⟩ := t
    change Z (a*b)*mono x (joinVar s t)+termsVal x (prodTerm s a p)=(Z a*mono x s)*(Z b*mono x t+_)
    rw [zm',monoJoin,ih,Ring.dist]; simp only [-eq_self,Ring.ma,Ring.mc,ml] <;> rfl
private noncomputable def polyMul : Terms → Terms → Terms
  | [],_ => []
  | (s,a)::p,q => polyAdd (prodTerm s a q) (polyMul p q)
private theorem polyMulVal (x : Nat → R) (p q : Terms) :
    termsVal x (polyMul p q)=termsVal x p*termsVal x q := by
  induction p with
  | nil => exact (zmul _).symm
  | cons t p ih => obtain ⟨s,a⟩ := t; rw [polyMul,polyAddVal,prodTermVal,ih]; exact (rd _ _ _).symm
private noncomputable def normExpr : Expr → Terms
  | .num c => [([],c)]
  | .var i => [([i],1)]
  | .add a b => polyAdd (normExpr a) (normExpr b)
  | .mul a b => polyMul (normExpr a) (normExpr b)
private theorem normVal (x : Nat → R) (p : Expr) : termsVal x (normExpr p)=eval x p := by
  induction p with
  | num a => change Z a*Z 1+Z 0=Z a; rw [Ring.az,Ring.mo]
  | var i => change Z 1*(x i*Z 1)+Z 0=x i; rw [Ring.az,omul,Ring.mo]
  | add a b ha hb => exact (polyAddVal _ _ _).trans (congr (congrArg (fun t => (t+·)) ha) hb)
  | mul a b ha hb => exact (polyMulVal _ _ _).trans (congr (congrArg (fun t => (t*·)) ha) hb)
private noncomputable def allZero : Terms → Bool
  | [] => true
  | (_,c)::p => if c=0 then allZero p else false
private theorem zeroVal (x : Nat → R) (p : Terms) (h : allZero p=true) : termsVal x p=Z 0 := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨s,c⟩ := t
    change (if c=0 then allZero p else false)=true at h
    cases (inferInstance : Decidable (c=0)) with
    | isTrue e => subst c; rw [yes rfl] at h; change Z 0*mono x s+_=Z 0; rw [zmul,zadd]; exact ih h
    | isFalse e => rw [no e] at h; contradiction
private noncomputable def difference (p q : Expr) := Expr.add p (.mul (.num (-1)) q)
private theorem equalOfZero {a b : R} (h : a+neg b=Z 0) : a=b := by
  have t := congrArg (·+b) h
  change (a+(Z (-1)*b))+b=Z 0+b at t
  rw [Ring.aa,Ring.ac (Z (-1)*b) b,Ring.negOne,Ring.az,zadd] at t
  exact t
private theorem identity (x : Nat → R) (p q : Expr)
    (h : allZero (normExpr (difference p q))=true) : eval x p=eval x q :=
  equalOfZero ((normVal x _).symm.trans (zeroVal x _ h))

private noncomputable def atD {A : Type u} (a : A) : List A → Nat → A
  | [],_ => a
  | h::_,0 => h
  | _::s,i+1 => atD a s i

private instance exprNumeral (n : Nat) : OfNat Expr n := ⟨.num (.ofNat n)⟩
private instance exprAddition : Add Expr := ⟨.add⟩
private instance exprProduct : Mul Expr := ⟨.mul⟩
private instance exprNegation : Neg Expr := ⟨fun a => .mul (.num (-1)) a⟩
private instance exprSubtraction : Sub Expr := ⟨fun a b => .add a (-b)⟩

instance scalarNat (n : Nat) : OfNat R n := ⟨Z (.ofNat n)⟩
instance scalarNeg : Neg R := ⟨neg⟩
instance scalarSub : Sub R := ⟨fun a b => a + neg b⟩

/-- The order is given by nonnegative differences, with a separate strict positive cone. -/
class Signs (R : Type u) [Ring R] where
  nn : R → Prop
  pos : R → Prop
  incl : ∀ {a}, pos a → nn a
  strict : ∀ {a}, pos a → a ≠ 0
  either : ∀ a, pos a ∨ nn (-a)
  sign : ∀ a, nn a ∨ nn (-a)
  proper : ∀ {a}, nn a → nn (-a) → a = 0
  add : ∀ {a b}, nn a → nn b → nn (a+b)
  plus : ∀ {a b}, pos a → nn b → pos (a+b)
  mul : ∀ {a b}, nn a → nn b → nn (a*b)
  times : ∀ {a b}, pos a → pos b → pos (a*b)
  sq : ∀ a, nn (a*a)
  sqPos : ∀ {a}, a ≠ 0 → pos (a*a)
  unit : ∀ n : Nat, pos (Z (R:=R) (.ofNat (n+1)))
  zero : nn (0 : R)
  domain : ∀ {a b : R}, a*b=0 → a=0 ∨ b=0

noncomputable def Le [Signs R] (a b : R) := Signs.nn (b-a)
noncomputable def Lt [Signs R] (a b : R) := Signs.pos (b-a)
instance scalarLE [Signs R] : LE R := ⟨Le⟩
instance scalarLT [Signs R] : LT R := ⟨Lt⟩
private theorem nnInt [Signs R] (n : Nat) : Signs.nn (Z (R:=R) (.ofNat n)) := by
  cases n with
  | zero => exact Signs.zero
  | succ n => exact Signs.incl (Signs.unit n)
private theorem transLe [Signs R] {a b c : R} (h : a ≤ b) (k : b ≤ c) : a ≤ c := by
  show Signs.nn (c-a)
  rw [show c-a=(b-a)+(c-b) from (identity (atD (Z 0 : R) [a, b, c])
      ((.var 2 : Expr) - (.var 0 : Expr))
      (((.var 1 : Expr) - (.var 0 : Expr)) + ((.var 2 : Expr) - (.var 1 : Expr))) rfl)]
  exact Signs.add h k
private theorem scaleLe [Signs R] {a b c : R} (nn : Signs.nn c) (h : a ≤ b) : c*a ≤ c*b := by
  show Signs.nn (c*b-c*a); rw [show c*b-c*a=c*(b-a) from (identity (atD (Z 0 : R) [a, b, c])
      (((.var 2 : Expr) * (.var 1 : Expr)) - ((.var 2 : Expr) * (.var 0 : Expr)))
      ((.var 2 : Expr) * ((.var 1 : Expr) - (.var 0 : Expr))) rfl)]
  exact Signs.mul nn h
private theorem plusLe [Signs R] {a b c d : R} (h : a ≤ b) (k : c ≤ d) : a+c ≤ b+d := by
  show Signs.nn ((b+d)-(a+c))
  rw [show (b+d)-(a+c)=(b-a)+(d-c) from (identity (atD (Z 0 : R) [a, b, c, d])
      (((.var 1 : Expr) + (.var 3 : Expr)) - ((.var 0 : Expr) + (.var 2 : Expr)))
      (((.var 1 : Expr) - (.var 0 : Expr)) + ((.var 3 : Expr) - (.var 2 : Expr))) rfl)]
  exact Signs.add h k
private theorem leSelf [Signs R] (a : R) : a ≤ a := by
  show Signs.nn (a-a); rw [show a-a=0 from (identity (atD (Z 0 : R) [a])
      ((.var 0 : Expr) - (.var 0 : Expr))
      0 rfl)]; exact Signs.zero
private theorem leZero [Signs R] {a : R} (h : Signs.nn a) : (0:R) ≤ a := by
  show Signs.nn (a-0); rw [show a-0=a from (identity (atD (Z 0 : R) [a])
      ((.var 0 : Expr) - 0)
      (.var 0 : Expr) rfl)]; exact h
private theorem opposite [Signs R] {a : R} (p : Signs.pos a) (n : Signs.nn (-a)) : False :=
  Signs.strict p (Signs.proper (Signs.incl p) n)
private theorem posFactor [Signs R] {a b : R} (h : Signs.pos (a*b)) (b0 : Signs.nn b) : Signs.pos a := by
  cases Signs.either a with
  | inl t => exact t
  | inr t =>
    apply False.elim (opposite h _)
    rw [show -(a*b)=(-a)*b from (identity (atD (Z 0 : R) [a, b])
        (-((.var 0 : Expr) * (.var 1 : Expr)))
        ((-(.var 0 : Expr)) * (.var 1 : Expr)) rfl)]
    exact Signs.mul t b0

structure Vec (R : Type u) where
  x : R
  y : R
  z : R

omit [Ring R] in
private theorem vecEq {a b c d e f : R} (ha : a=d) (hb : b=e) (hc : c=f) :
    Vec.mk a b c=Vec.mk d e f := by cases ha; cases hb; cases hc; rfl

noncomputable def field (s r b : R) (u : Vec R) : Vec R :=
  ⟨s*(u.y-u.x),r*u.x-u.y-u.x*u.z,u.x*u.y-b*u.z⟩
noncomputable def along (u : Vec R) (t : R) (w : Vec R) : Vec R :=
  ⟨u.x+t*w.x,u.y+t*w.y,u.z+t*w.z⟩

noncomputable def energy (s r : R) (u : Vec R) := r*(u.x*u.x)+s*(u.y*u.y)+s*((u.z-2*r)*(u.z-2*r))
noncomputable def differential (s r : R) (u w : Vec R) :=
  (2*r*u.x)*w.x+(2*s*u.y)*w.y+(2*s*(u.z-2*r))*w.z
theorem energy_taylor (s r t : R) (u w : Vec R) :
    energy s r (along u t w) = energy s r u+t*differential s r u w+
      (t*t)*(r*(w.x*w.x)+s*(w.y*w.y)+s*(w.z*w.z)) := by
  obtain ⟨x,y,z⟩ := u; obtain ⟨i,j,k⟩ := w
  exact (identity (atD (Z 0 : R) [i, j, k, r, s, t, x, y, z])
      ((((.var 3 : Expr) * (((.var 6 : Expr) + ((.var 5 : Expr) * (.var 0 : Expr))) * ((.var 6 : Expr) + ((.var 5 : Expr) * (.var 0 : Expr))))) + ((.var 4 : Expr) * (((.var 7 : Expr) + ((.var 5 : Expr) * (.var 1 : Expr))) * ((.var 7 : Expr) + ((.var 5 : Expr) * (.var 1 : Expr)))))) + ((.var 4 : Expr) * ((((.var 8 : Expr) + ((.var 5 : Expr) * (.var 2 : Expr))) - (2 * (.var 3 : Expr))) * (((.var 8 : Expr) + ((.var 5 : Expr) * (.var 2 : Expr))) - (2 * (.var 3 : Expr))))))
      ((((((.var 3 : Expr) * ((.var 6 : Expr) * (.var 6 : Expr))) + ((.var 4 : Expr) * ((.var 7 : Expr) * (.var 7 : Expr)))) + ((.var 4 : Expr) * (((.var 8 : Expr) - (2 * (.var 3 : Expr))) * ((.var 8 : Expr) - (2 * (.var 3 : Expr)))))) + ((.var 5 : Expr) * (((((2 * (.var 3 : Expr)) * (.var 6 : Expr)) * (.var 0 : Expr)) + (((2 * (.var 4 : Expr)) * (.var 7 : Expr)) * (.var 1 : Expr))) + (((2 * (.var 4 : Expr)) * ((.var 8 : Expr) - (2 * (.var 3 : Expr)))) * (.var 2 : Expr))))) + (((.var 5 : Expr) * (.var 5 : Expr)) * ((((.var 3 : Expr) * ((.var 0 : Expr) * (.var 0 : Expr))) + ((.var 4 : Expr) * ((.var 1 : Expr) * (.var 1 : Expr)))) + ((.var 4 : Expr) * ((.var 2 : Expr) * (.var 2 : Expr)))))) rfl)

noncomputable def classicalThree (u : Vec R) : Vec R :=
  ⟨30*(u.y-u.x),84*u.x-3*u.y-3*u.x*u.z,3*u.x*u.y-8*u.z⟩
theorem classical_field (b : R) (hb : 3*b=8) (u : Vec R) :
    classicalThree u = ⟨3*(field 10 28 b u).x,3*(field 10 28 b u).y,3*(field 10 28 b u).z⟩ := by
  obtain ⟨x,y,z⟩ := u
  apply vecEq
  · exact (identity (atD (Z 0 : R) [x, y])
      (30 * ((.var 1 : Expr) - (.var 0 : Expr)))
      (3 * (10 * ((.var 1 : Expr) - (.var 0 : Expr)))) rfl)
  · exact (identity (atD (Z 0 : R) [x, y, z])
      (((84 * (.var 0 : Expr)) - (3 * (.var 1 : Expr))) - ((3 * (.var 0 : Expr)) * (.var 2 : Expr)))
      (3 * (((28 * (.var 0 : Expr)) - (.var 1 : Expr)) - ((.var 0 : Expr) * (.var 2 : Expr)))) rfl)
  · change 3*x*y-8*z=3*(x*y-b*z)
    rw [← hb]; exact (identity (atD (Z 0 : R) [b, x, y, z])
        (((3 * (.var 1 : Expr)) * (.var 2 : Expr)) - ((3 * (.var 0 : Expr)) * (.var 3 : Expr)))
        (3 * (((.var 1 : Expr) * (.var 2 : Expr)) - ((.var 0 : Expr) * (.var 3 : Expr)))) rfl)

noncomputable def powerThree (u : Vec R) := differential 10 28 u (classicalThree u)
theorem trapping_identity (u : Vec R) :
    200704-6*energy 10 28 u-powerThree u =
      1512*(u.x*u.x)+(10*u.z-112)*(10*u.z-112) := by
  obtain ⟨x,y,z⟩ := u
  exact (identity (atD (Z 0 : R) [x, y, z])
      ((200704 - (6 * (((28 * ((.var 0 : Expr) * (.var 0 : Expr))) + (10 * ((.var 1 : Expr) * (.var 1 : Expr)))) + (10 * (((.var 2 : Expr) - (2 * 28)) * ((.var 2 : Expr) - (2 * 28))))))) - (((((2 * 28) * (.var 0 : Expr)) * (30 * ((.var 1 : Expr) - (.var 0 : Expr)))) + (((2 * 10) * (.var 1 : Expr)) * (((84 * (.var 0 : Expr)) - (3 * (.var 1 : Expr))) - ((3 * (.var 0 : Expr)) * (.var 2 : Expr))))) + (((2 * 10) * ((.var 2 : Expr) - (2 * 28))) * (((3 * (.var 0 : Expr)) * (.var 1 : Expr)) - (8 * (.var 2 : Expr))))))
      ((1512 * ((.var 0 : Expr) * (.var 0 : Expr))) + (((10 * (.var 2 : Expr)) - 112) * ((10 * (.var 2 : Expr)) - 112))) rfl)
theorem trapping_bound [Signs R] (u : Vec R) :
    powerThree u + 6*energy 10 28 u ≤ 200704 := by
  let d := powerThree u; let v := energy 10 28 u
  show Signs.nn (200704-(d+6*v))
  rw [show 200704-(d+6*v)=200704-6*v-d from (identity (atD (Z 0 : R) [d, v])
      (200704 - ((.var 0 : Expr) + (6 * (.var 1 : Expr))))
      ((200704 - (6 * (.var 1 : Expr))) - (.var 0 : Expr)) rfl),trapping_identity]
  exact Signs.add (Signs.mul (nnInt 1512) (Signs.sq _)) (Signs.sq _)
theorem exterior_descent [Signs R] (u : Vec R) (outside : 33500 ≤ energy 10 28 u) :
    powerThree u < -3 := by
  let d:=powerThree u; let v:=energy 10 28 u
  show Signs.pos ((-3)-d)
  rw [show (-3)-d=293+(6*(v-33500)+(200704-(d+6*v))) from (identity (atD (Z 0 : R) [d, v])
      ((-3) - (.var 0 : Expr))
      (293 + ((6 * ((.var 1 : Expr) - 33500)) + (200704 - ((.var 0 : Expr) + (6 * (.var 1 : Expr)))))) rfl)]
  exact Signs.plus (Signs.unit 292) (Signs.add (Signs.mul (nnInt 6) outside) (trapping_bound u))

private theorem subZero {x y : R} (e : x-y=0) : x=y := equalOfZero e

private theorem rightScale [Signs R] {a b c : R} (h : a ≤ b) (p : Signs.nn c) : a*c ≤ b*c := by
  rw [Ring.mc a c,Ring.mc b c]; exact scaleLe p h

variable {X : Type v}

private theorem splitOrder [Signs R] (a b : R) : a < b ∨ b ≤ a := by
  obtain h | h := Signs.either (b-a)
  · exact Or.inl h
  · apply Or.inr; show Signs.nn (a-b)
    rw [show a-b= -(b-a) from (identity (atD (Z 0 : R) [a, b])
        ((.var 0 : Expr) - (.var 1 : Expr))
        (-((.var 1 : Expr) - (.var 0 : Expr))) rfl)]; exact h
private theorem strictLe [Signs R] {a b : R} (h : a < b) : a ≤ b := Signs.incl h
private theorem eqLe [Signs R] {a b : R} (h : a ≤ b) (k : b ≤ a) : a=b := by
  apply subZero
  apply Signs.proper k
  rw [show -(a-b)=b-a from (identity (atD (Z 0 : R) [a, b])
      (-((.var 0 : Expr) - (.var 1 : Expr)))
      ((.var 1 : Expr) - (.var 0 : Expr)) rfl)]; exact h
private theorem ltLeTrans [Signs R] {a b c : R} (h : a < b) (k : b ≤ c) : a < c := by
  show Signs.pos (c-a); rw [show c-a=(b-a)+(c-b) from (identity (atD (Z 0 : R) [a, b, c])
      ((.var 2 : Expr) - (.var 0 : Expr))
      (((.var 1 : Expr) - (.var 0 : Expr)) + ((.var 2 : Expr) - (.var 1 : Expr))) rfl)]; exact Signs.plus h k
private theorem leLtTrans [Signs R] {a b c : R} (h : a ≤ b) (k : b < c) : a < c := by
  show Signs.pos (c-a); rw [show c-a=(c-b)+(b-a) from (identity (atD (Z 0 : R) [a, b, c])
      ((.var 2 : Expr) - (.var 0 : Expr))
      (((.var 2 : Expr) - (.var 1 : Expr)) + ((.var 1 : Expr) - (.var 0 : Expr))) rfl)]; exact Signs.plus k h

theorem ellipsoid_coordinates [Signs R] (u : Vec R) (c : R) (inside : energy 10 28 u ≤ c) :
    28*(u.x*u.x) ≤ c ∧ 10*(u.y*u.y) ≤ c ∧ 10*((u.z-56)*(u.z-56)) ≤ c := by
  obtain ⟨x,y,z⟩:=u
  have a:=Signs.mul (nnInt (R:=R) 28) (Signs.sq x)
  have b:=Signs.mul (nnInt (R:=R) 10) (Signs.sq y)
  have d:=Signs.mul (nnInt (R:=R) 10) (Signs.sq (z-56))
  refine ⟨transLe ?_ inside,transLe ?_ inside,transLe ?_ inside⟩
  · show Signs.nn (energy 10 28 ⟨x,y,z⟩-28*(x*x))
    rw [show energy 10 28 ⟨x,y,z⟩-28*(x*x)=10*(y*y)+10*((z-56)*(z-56)) from (identity (atD (Z 0 : R) [x, y, z])
        ((((28 * ((.var 0 : Expr) * (.var 0 : Expr))) + (10 * ((.var 1 : Expr) * (.var 1 : Expr)))) + (10 * (((.var 2 : Expr) - (2 * 28)) * ((.var 2 : Expr) - (2 * 28))))) - (28 * ((.var 0 : Expr) * (.var 0 : Expr))))
        ((10 * ((.var 1 : Expr) * (.var 1 : Expr))) + (10 * (((.var 2 : Expr) - 56) * ((.var 2 : Expr) - 56)))) rfl)]
    exact Signs.add b d
  · show Signs.nn (energy 10 28 ⟨x,y,z⟩-10*(y*y))
    rw [show energy 10 28 ⟨x,y,z⟩-10*(y*y)=28*(x*x)+10*((z-56)*(z-56)) from (identity (atD (Z 0 : R) [x, y, z])
        ((((28 * ((.var 0 : Expr) * (.var 0 : Expr))) + (10 * ((.var 1 : Expr) * (.var 1 : Expr)))) + (10 * (((.var 2 : Expr) - (2 * 28)) * ((.var 2 : Expr) - (2 * 28))))) - (10 * ((.var 1 : Expr) * (.var 1 : Expr))))
        ((28 * ((.var 0 : Expr) * (.var 0 : Expr))) + (10 * (((.var 2 : Expr) - 56) * ((.var 2 : Expr) - 56)))) rfl)]
    exact Signs.add a d
  · show Signs.nn (energy 10 28 ⟨x,y,z⟩-10*((z-56)*(z-56)))
    rw [show energy 10 28 ⟨x,y,z⟩-10*((z-56)*(z-56))=28*(x*x)+10*(y*y) from (identity (atD (Z 0 : R) [x, y, z])
        ((((28 * ((.var 0 : Expr) * (.var 0 : Expr))) + (10 * ((.var 1 : Expr) * (.var 1 : Expr)))) + (10 * (((.var 2 : Expr) - (2 * 28)) * ((.var 2 : Expr) - (2 * 28))))) - (10 * (((.var 2 : Expr) - 56) * ((.var 2 : Expr) - 56))))
        ((28 * ((.var 0 : Expr) * (.var 0 : Expr))) + (10 * ((.var 1 : Expr) * (.var 1 : Expr)))) rfl)]
    exact Signs.add a b

/-- The scalar calculus uses a mean-value theorem and a last sublevel time on a compact interval. -/
structure EnergyPath [Signs R] (u : R → Vec R) where
  mean : ∀ a b, a < b → ∃ t, a < t ∧ t < b ∧
    3*(energy 10 28 (u b)-energy 10 28 (u a))=(b-a)*powerThree (u t)
  compact : ∀ a b c, a ≤ b →
    (∀ t, a ≤ t → t ≤ b → c ≤ energy 10 28 (u t)) ∨
    (∃ s, a ≤ s ∧ s ≤ b ∧ energy 10 28 (u s) ≤ c ∧
      ∀ t, s < t → t ≤ b → c ≤ energy 10 28 (u t))

private theorem pathDrop [Signs R] {u : R → Vec R} (h : EnergyPath u) (a b : R) (ab : a < b)
    (out : ∀ t, a < t → t < b → (33500:R) ≤ energy 10 28 (u t)) :
    energy 10 28 (u b)+(b-a) < energy 10 28 (u a) := by
  obtain ⟨t,atime,btime,e⟩ := h.mean a b ab
  let v:=energy 10 28 (u a); let w:=energy 10 28 (u b); let d:=b-a; let p:=powerThree (u t)
  have fall := Signs.times ab (exterior_descent _ (out t atime btime))
  apply posFactor (b:=(3:R)) _ (nnInt 3)
  change Signs.pos ((v-(w+d))*3)
  rw [show (v-(w+d))*3= -(3*(w-v))-3*d from (identity (atD (Z 0 : R) [d, v, w])
      (((.var 1 : Expr) - ((.var 2 : Expr) + (.var 0 : Expr))) * 3)
      ((-(3 * ((.var 2 : Expr) - (.var 1 : Expr)))) - (3 * (.var 0 : Expr))) rfl),
      show 3*(w-v)=d*p from e,show -(d*p)-3*d=d*((-3)-p) from (identity (atD (Z 0 : R) [d, p])
          ((-((.var 0 : Expr) * (.var 1 : Expr))) - (3 * (.var 0 : Expr)))
          ((.var 0 : Expr) * ((-3) - (.var 1 : Expr))) rfl)]
  exact fall

theorem absorption_time [Signs R] {u : R → Vec R} (h : EnergyPath u) (a b : R) (ab : a < b)
    (elapsed : energy 10 28 (u a) ≤ 33500+(b-a)) : energy 10 28 (u b) ≤ 33500 := by
  obtain all | ⟨s,_,sb,atLevel,after⟩ := h.compact a b 33500 (strictLe ab)
  · have drop := pathDrop h a b ab (fun t l r => all t (strictLe l) (strictLe r))
    let v:=energy 10 28 (u a); let w:=energy 10 28 (u b); let d:=b-a
    show Signs.nn (33500-w)
    rw [show 33500-w=(33500+d-v)+(v-(w+d)) from (identity (atD (Z 0 : R) [d, v, w])
        (33500 - (.var 2 : Expr))
        (((33500 + (.var 0 : Expr)) - (.var 1 : Expr)) + ((.var 1 : Expr) - ((.var 2 : Expr) + (.var 0 : Expr)))) rfl)]
    exact Signs.add elapsed (Signs.incl drop)
  · obtain lt | ge := splitOrder s b
    · have drop := pathDrop h s b lt (fun t l r => after t l (strictLe r))
      let v:=energy 10 28 (u s); let w:=energy 10 28 (u b); let d:=b-s
      apply transLe (b:=v) _ atLevel
      show Signs.nn (v-w)
      rw [show v-w=(v-(w+d))+d from (identity (atD (Z 0 : R) [d, v, w])
          ((.var 1 : Expr) - (.var 2 : Expr))
          (((.var 1 : Expr) - ((.var 2 : Expr) + (.var 0 : Expr))) + (.var 0 : Expr)) rfl)]
      exact Signs.add (Signs.incl drop) (Signs.incl lt)
    · exact (eqLe sb ge) ▸ atLevel

theorem forward_trapping [Signs R] {u : R → Vec R} (h : EnergyPath u) (a b : R) (ab : a ≤ b)
    (start : energy 10 28 (u a) ≤ 33500) : energy 10 28 (u b) ≤ 33500 := by
  obtain t | rev := splitOrder a b
  · apply absorption_time h a b t
    let x:=energy 10 28 (u a)
    show Signs.nn ((33500+(b-a))-x)
    rw [show (33500+(b-a))-x=(33500-x)+(b-a) from (identity (atD (Z 0 : R) [a, b, x])
        ((33500 + ((.var 1 : Expr) - (.var 0 : Expr))) - (.var 2 : Expr))
        ((33500 - (.var 2 : Expr)) + ((.var 1 : Expr) - (.var 0 : Expr))) rfl)]
    exact Signs.add start ab
  · exact (eqLe ab rev) ▸ start

namespace IntegerModel

private noncomputable def pos : Int → Nat | .ofNat n => n | .negSucc _ => 0

end IntegerModel

/-- Ordinary scalar differentiation, with the mean-value and compact interval principles. -/
structure Calculus (R : Type u) [Ring R] [Signs R] where
  D : (R → R) → (R → R) → Prop
  constant : ∀ a : R, D (fun _ => a) (fun _ => 0)
  add : ∀ {f g a b}, D f a → D g b → D (fun t => f t+g t) (fun t => a t+b t)
  mul : ∀ {f g a b}, D f a → D g b → D (fun t => f t*g t) (fun t => a t*g t+f t*b t)
  ext : ∀ {f a g b}, D f a → (∀ t, f t=g t) → (∀ t, a t=b t) → D g b
  mean : ∀ {f a}, D f a → ∀ i j, i < j → ∃ t, i < t ∧ t < j ∧ f j-f i=(j-i)*a t
  compact : ∀ {f df}, D f df → ∀ a b c, a ≤ b →
    (∀ t, a ≤ t → t ≤ b → c ≤ f t) ∨
    (∃ s, a ≤ s ∧ s ≤ b ∧ f s ≤ c ∧ ∀ t, s < t → t ≤ b → c ≤ f t)

noncomputable def CoordinateDerivative [Signs R] (d : Calculus R) (u w : R → Vec R) :=
  d.D (fun t => (u t).x) (fun t => (w t).x) ∧ d.D (fun t => (u t).y) (fun t => (w t).y) ∧
  d.D (fun t => (u t).z) (fun t => (w t).z)
private theorem dSub [Signs R] (d : Calculus R) {f g a b : R → R} (p : d.D f a) (q : d.D g b) :
    d.D (fun t => f t-g t) (fun t => a t-b t) := by
  apply d.ext (d.add p (d.mul (d.constant (Z (-1))) q)) (fun _ => rfl)
  intro t; let x:=a t; let y:=g t; let z:=b t
  change x+(0*y+Z (-1)*z)=x-z
  rw [show (0:R)*y=0 from zmul _,show (0:R)+Z (-1)*z=Z (-1)*z from zadd _]; rfl

theorem energy_chain_rule [Signs R] (d : Calculus R) (u w : R → Vec R) (cd : CoordinateDerivative d u w) :
    d.D (fun t => energy 10 28 (u t)) (fun t => differential 10 28 (u t) (w t)) := by
  obtain ⟨px,py,pz⟩:=cd
  have shift := dSub d pz (d.mul (d.constant (2:R)) (d.constant (28:R)))
  have e:=d.add (d.add (d.mul (d.constant (28:R)) (d.mul px px)) (d.mul (d.constant (10:R)) (d.mul py py)))
    (d.mul (d.constant (10:R)) (d.mul shift shift))
  apply d.ext e (fun _ => rfl)
  intro t; obtain ⟨x,y,z⟩:=u t; obtain ⟨i,j,k⟩:=w t
  exact (identity (atD (Z 0 : R) [i, j, k, x, y, z])
      ((((0 * ((.var 3 : Expr) * (.var 3 : Expr))) + (28 * (((.var 0 : Expr) * (.var 3 : Expr)) + ((.var 3 : Expr) * (.var 0 : Expr))))) + ((0 * ((.var 4 : Expr) * (.var 4 : Expr))) + (10 * (((.var 1 : Expr) * (.var 4 : Expr)) + ((.var 4 : Expr) * (.var 1 : Expr)))))) + ((0 * (((.var 5 : Expr) - (2 * 28)) * ((.var 5 : Expr) - (2 * 28)))) + (10 * ((((.var 2 : Expr) - ((0 * 28) + (2 * 0))) * ((.var 5 : Expr) - (2 * 28))) + (((.var 5 : Expr) - (2 * 28)) * ((.var 2 : Expr) - ((0 * 28) + (2 * 0))))))))
      (((((2 * 28) * (.var 3 : Expr)) * (.var 0 : Expr)) + (((2 * 10) * (.var 4 : Expr)) * (.var 1 : Expr))) + (((2 * 10) * ((.var 5 : Expr) - (2 * 28))) * (.var 2 : Expr))) rfl)

theorem lorenz_energy_path [Signs R] (d : Calculus R) (b : R) (hb : 3*b=8) (u : R → Vec R)
    (ode : CoordinateDerivative d u (fun t => field 10 28 b (u t))) : EnergyPath u := by
  have e:=energy_chain_rule d _ _ ode
  refine ⟨?_,d.compact e⟩
  intro i j ij; obtain ⟨t,lo,hi,h⟩:=d.mean e i j ij
  refine ⟨t,lo,hi,?_⟩
  rw [h]; let k:=j-i
  unfold powerThree; rw [classical_field b hb]
  let w:=field 10 28 b (u t); let a:=(u t).x; let y:=(u t).y; let z:=(u t).z
  let l:=w.x; let m:=w.y; let n:=w.z
  exact (identity (atD (Z 0 : R) [a, k, l, m, n, y, z])
      (3 * ((.var 1 : Expr) * (((((2 * 28) * (.var 0 : Expr)) * (.var 2 : Expr)) + (((2 * 10) * (.var 5 : Expr)) * (.var 3 : Expr))) + (((2 * 10) * ((.var 6 : Expr) - (2 * 28))) * (.var 4 : Expr)))))
      ((.var 1 : Expr) * (((((2 * 28) * (.var 0 : Expr)) * (3 * (.var 2 : Expr))) + (((2 * 10) * (.var 5 : Expr)) * (3 * (.var 3 : Expr)))) + (((2 * 10) * ((.var 6 : Expr) - (2 * 28))) * (3 * (.var 4 : Expr))))) rfl)
theorem global_ellipsoid [Signs R] (d : Calculus R) (b : R) (hb : 3*b=8) (u : R → Vec R)
    (ode : CoordinateDerivative d u (fun t => field 10 28 b (u t))) (a t : R) (time : a < t) :
    (energy 10 28 (u a) ≤ 33500+(t-a) → energy 10 28 (u t) ≤ 33500) ∧
    (energy 10 28 (u a) ≤ 33500 → energy 10 28 (u t) ≤ 33500) :=
  ⟨absorption_time (lorenz_energy_path d b hb u ode) a t time,
   forward_trapping (lorenz_energy_path d b hb u ode) a t (strictLe time)⟩

end Lorenz
end

namespace Lorenz
universe u
class Division (R : Type u) [Ring R] where
  quotient : R → R → R
  clear : ∀ a b : R, b≠0 → b*quotient a b=a
end Lorenz
namespace Lorenz
universe u
/-- Existence of nonnegative square roots on the nonnegative half-line. -/
class SquareRoots (R : Type u) [Ring R] [Signs R] where
  root : ∀ a : R, Signs.nn a → ∃ t : R, Signs.nn t ∧ t*t=a
end Lorenz

set_option maxHeartbeats 1300000
set_option maxRecDepth 100000

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

/-- Canonical copy of a nonnegative integer in the scalar ring. -/
noncomputable def whole (n : Nat) : R := Z (.ofNat n)

theorem whole_add (a b : Nat) : whole (R:=R) (a+b) = whole a + whole b :=
  Ring.za (.ofNat a) (.ofNat b)

theorem whole_mul (a b : Nat) : whole (R:=R) (a*b) = whole a * whole b :=
  Ring.zm (.ofNat a) (.ofNat b)

theorem whole_diff (a b : Nat) : whole (R:=R) (a+b) - whole a = whole b := by
  rw [whole_add]
  let x := Expr.var 0
  let y := Expr.var 1
  exact identity (atD (0:R) [whole a, whole b]) (x+y-x) y rfl

variable [Signs R]

theorem whole_nn (a : Nat) : Signs.nn (whole (R:=R) a) := nnInt a

theorem whole_pos {a : Nat} (p : 0 < a) : Signs.pos (whole (R:=R) a) := by
  cases a with
  | zero => exact (Nat.not_lt_zero _ p).elim
  | succ a => exact Signs.unit a

theorem nn_cancel {c x : R} (hc : Signs.pos c) (h : Signs.nn (c*x)) : Signs.nn x := by
  let u := Expr.var 0
  let v := Expr.var 1
  obtain negx | posx := Signs.either (-x)
  · apply (opposite (Signs.times hc negx) _).elim
    rw [show -(c*(-x))=c*x from identity (atD (0:R) [c,x]) (-(u*(-v))) (u*v) rfl]
    exact h
  · rw [show -(-x)=x from identity (atD (0:R) [x]) (-(-u)) u rfl] at posx
    exact posx

theorem both_impossible {a b : R} (lt : a < b) (le : b ≤ a) : False := by
  apply opposite (a:=b-a) lt
  rw [show -(b-a)=a-b from identity (atD (0:R) [a,b])
    (-(Expr.var 1 - Expr.var 0)) (Expr.var 0 - Expr.var 1) rfl]
  exact le

theorem whole_order (a b : Nat) : whole (R:=R) a ≤ whole b ↔ a ≤ b := by
  constructor
  · intro le
    cases Nat.lt_or_ge b a with
    | inr h => exact h
    | inl h =>
      have lt : whole (R:=R) b < whole a := by
        obtain ⟨k, hk⟩ := Nat.le.dest h
        rw [← hk, Nat.succ_eq_add_one, Nat.add_assoc]
        show Signs.pos (whole (R:=R) (b + (1+k)) - whole b)
        rw [whole_diff]
        exact whole_pos (Nat.le_add_right 1 k)
      exact (both_impossible lt le).elim
  · intro h
    obtain ⟨k, hk⟩ := Nat.le.dest h
    rw [← hk]
    show Signs.nn (whole (R:=R) (a+k)-whole a)
    rw [whole_diff]
    exact whole_nn k

theorem pos_square {a : R} (p : Signs.pos a) : Signs.pos (a*a) := Signs.times p p

theorem mul_right {a b c : R} (hab : a ≤ b) (hc : Signs.nn c) : a*c ≤ b*c :=
  rightScale hab hc

theorem le_expand {a b c : R} (h : a ≤ b) (k : Signs.nn c) : a ≤ b+c := by
  have t := plusLe h (leZero k)
  rw [show a+0=a from Ring.az a] at t
  exact t

theorem lift_nn {a : R} (h : (0:R) ≤ a) : Signs.nn a := by
  change Signs.nn (a-0) at h
  rw [show a-0=a from identity (atD (0:R) [a]) (Expr.var 0 - 0) (Expr.var 0) rfl] at h
  exact h

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

/-- The state advanced by the polynomial vector field 3 f.
One such step of length h corresponds to length 3 h for the original field. -/
noncomputable def advance (h : R) (u : Vec R) := along u h (classicalThree u)

noncomputable def room (u : Vec R) := 33500 - energy 10 28 u

noncomputable def drive (u : Vec R) :=
  296 + (1512*(u.x*u.x) + (10*u.z-112)*(10*u.z-112))

noncomputable def cost (u : Vec R) :=
  let v := classicalThree u
  28*(v.x*v.x)+10*(v.y*v.y)+10*(v.z*v.z)

noncomputable def Inside [Signs R] (u : Vec R) : Prop := energy 10 28 u ≤ 33500

theorem drive_identity (u : Vec R) :
    drive u = 296 + (200704-6*energy 10 28 u-powerThree u) :=
  congrArg (fun z : R => 296+z) (trapping_identity u).symm

/-- Exact defect of the Euler step, including the quadratic remainder. -/
theorem room_step (h : R) (u : Vec R) :
    room (advance h u) = (1-6*h)*room u + h*(drive u-h*cost u) := by
  rw [drive_identity]
  unfold room advance
  rw [energy_taylor]
  exact identity (atD (0:R) [energy 10 28 u, powerThree u, cost u, h])
    (33500-((.var 0 : Expr)+(.var 3 : Expr)*(.var 1 : Expr)+((.var 3 : Expr)*(.var 3 : Expr))*(.var 2 : Expr))) ((1-6*(.var 3 : Expr))*(33500-(.var 0 : Expr))+(.var 3 : Expr)*(296+(200704-6*(.var 0 : Expr)-(.var 1 : Expr))-(.var 3 : Expr)*(.var 2 : Expr))) rfl

theorem clear_step {q h : R} (hq : q*h=1) (u : Vec R) :
    (q*q)*room (advance h u) = (q*(q-6))*room u + (q*drive u-cost u) := by
  rw [room_step]
  let a := room u
  let b := drive u
  let c := cost u
  have eq : q*q*((1-6*h)*a+h*(b-h*c)) =
      (q*(q-6*(q*h)))*a + ((q*(q*h))*b-((q*h)*(q*h))*c) :=
    identity (atD (0:R) [q,h,a,b,c])
      ((.var 0 : Expr)*(.var 0 : Expr)*((1-6*(.var 1 : Expr))*(.var 2 : Expr)+(.var 1 : Expr)*((.var 3 : Expr)-(.var 1 : Expr)*(.var 4 : Expr))))
      (((.var 0 : Expr)*((.var 0 : Expr)-6*((.var 0 : Expr)*(.var 1 : Expr))))*(.var 2 : Expr)+(((.var 0 : Expr)*((.var 0 : Expr)*(.var 1 : Expr)))*(.var 3 : Expr)-(((.var 0 : Expr)*(.var 1 : Expr))*((.var 0 : Expr)*(.var 1 : Expr)))*(.var 4 : Expr))) rfl
  rw [hq] at eq
  exact eq.trans (identity (atD (0:R) [q,h,a,b,c])
    (((.var 0 : Expr)*((.var 0 : Expr)-6*1))*(.var 2 : Expr)+(((.var 0 : Expr)*1)*(.var 3 : Expr)-(1*1)*(.var 4 : Expr))) (((.var 0 : Expr)*((.var 0 : Expr)-6))*(.var 2 : Expr)+((.var 0 : Expr)*(.var 3 : Expr)-(.var 4 : Expr))) rfl)

theorem advance_on_field (b : R) (hb : 3*b=8) (h : R) (u : Vec R) :
    advance h u = along u (3*h) (field 10 28 b u) := by
  unfold advance
  rw [classical_field b hb]
  have scale : ∀ a : R, h*(3*a)=(3*h)*a := by
    intro a
    rw [← Ring.ma, Ring.mc h]
  unfold along
  dsimp only
  rw [scale,scale,scale]

variable [Signs R]

theorem drive_pos (u : Vec R) : Signs.pos (drive u) :=
  Signs.plus (Signs.unit 295)
    (Signs.add (Signs.mul (nnInt 1512) (Signs.sq u.x)) (Signs.sq (10*u.z-112)))

theorem inside_iff (u : Vec R) : Inside u ↔ Signs.nn (room u) := Iff.rfl

theorem step_criterion {q h : R} (pos : Signs.pos q) (unit : q*h=1) (u : Vec R) :
    Inside (advance h u) ↔ Signs.nn ((q*(q-6))*room u + (q*drive u-cost u)) := by
  rw [← clear_step unit]
  exact ⟨fun h => Signs.mul (Signs.sq q) h, nn_cancel (pos_square pos)⟩

theorem at_boundary {q h : R} (pos : Signs.pos q) (unit : q*h=1) (u : Vec R)
    (edge : room u=0) :
    Inside (advance h u) ↔ cost u ≤ q*drive u := by
  have hx : q*(q-6)*room u + (q*drive u-cost u) = q*drive u-cost u := by
    rw [edge]
    exact identity (atD (0:R) [q,drive u,cost u])
      (Expr.var 0*(Expr.var 0-6)*0+(Expr.var 0*Expr.var 1-Expr.var 2))
      (Expr.var 0*Expr.var 1-Expr.var 2) rfl
  have c := step_criterion pos unit u
  rw [hx] at c
  exact c

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

/-- Extra room after charging the y and z coordinates. -/
noncomputable def spare (y z : R) := 3350 - (z-56)*(z-56) - y*y

noncomputable def coefficient (z : R) := 1416114 - 5040*z

noncomputable def remainder (z : R) := 11231255*z*z - 253793880*z + 1433752160

theorem discriminant (z : R) :
    44925020 * remainder z =
    (22462510*z-253793880)*(22462510*z-253793880) + 10937588800 :=
  identity (atD (0:R) [z])
      (44925020*(11231255*(.var 0 : Expr)*(.var 0 : Expr)-253793880*(.var 0 : Expr)+1433752160))
      ((22462510*(.var 0 : Expr)-253793880)*(22462510*(.var 0 : Expr)-253793880)+10937588800) rfl

theorem coefficient_identity (z : R) :
    coefficient z = 841974 + 42*(3350-(z-56)*(z-56)) + 42*((z-116)*(z-116)) :=
  identity (atD (0:R) [z])
      (1416114-5040*(.var 0 : Expr))
      (841974+42*(3350-((.var 0 : Expr)-56)*((.var 0 : Expr)-56))+42*(((.var 0 : Expr)-116)*((.var 0 : Expr)-116))) rfl

theorem spare_identity (u : Vec R) :
    10*spare u.y u.z = room u + 28*(u.x*u.x) := by
  obtain ⟨x,y,z⟩ := u
  exact identity (atD (0:R) [x,y,z])
      (10*(3350-((.var 2 : Expr)-56)*((.var 2 : Expr)-56)-(.var 1 : Expr)*(.var 1 : Expr)))
      ((33500-(28*((.var 0 : Expr)*(.var 0 : Expr))+10*((.var 1 : Expr)*(.var 1 : Expr))+10*(((.var 2 : Expr)-2*28)*((.var 2 : Expr)-2*28))))+28*((.var 0 : Expr)*(.var 0 : Expr))) rfl

variable [Signs R]

theorem spare_nn (u : Vec R) (hu : Inside u) : Signs.nn (spare u.y u.z) := by
  apply nn_cancel (Signs.unit (R:=R) 9)
  change Signs.nn ((10:R)*spare u.y u.z)
  rw [spare_identity]
  exact Signs.add hu (Signs.mul (nnInt 28) (Signs.sq u.x))

theorem y_bound (u : Vec R) (hu : Inside u) : Signs.nn (3350-u.y*u.y) := by
  have e : 3350-u.y*u.y = spare u.y u.z + (u.z-56)*(u.z-56) :=
    identity (atD (0:R) [u.y,u.z])
      (3350-(.var 0 : Expr)*(.var 0 : Expr))
      (3350-((.var 1 : Expr)-56)*((.var 1 : Expr)-56)-(.var 0 : Expr)*(.var 0 : Expr)+((.var 1 : Expr)-56)*((.var 1 : Expr)-56)) rfl
  rw [e]
  exact Signs.add (spare_nn u hu) (Signs.sq (u.z-56))

theorem z_bound (u : Vec R) (hu : Inside u) : Signs.nn (3350-(u.z-56)*(u.z-56)) := by
  have e : 3350-(u.z-56)*(u.z-56) = spare u.y u.z + u.y*u.y :=
    identity (atD (0:R) [u.y,u.z])
      (3350-((.var 1 : Expr)-56)*((.var 1 : Expr)-56))
      (3350-((.var 1 : Expr)-56)*((.var 1 : Expr)-56)-(.var 0 : Expr)*(.var 0 : Expr)+(.var 0 : Expr)*(.var 0 : Expr)) rfl
  rw [e]
  exact Signs.add (spare_nn u hu) (Signs.sq u.y)

theorem coefficient_nn (u : Vec R) (hu : Inside u) : Signs.nn (coefficient u.z) := by
  rw [coefficient_identity]
  exact Signs.add (Signs.add (nnInt 841974) (Signs.mul (nnInt 42) (z_bound u hu)))
    (Signs.mul (nnInt 42) (Signs.sq (u.z-116)))

theorem remainder_nn (z : R) : Signs.nn (remainder z) := by
  apply nn_cancel (Signs.unit (R:=R) 44925019)
  change Signs.nn ((44925020:R)*remainder z)
  rw [discriminant]
  exact Signs.add (Signs.sq (22462510*z-253793880)) (nnInt 10937588800)

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

/-- Polynomial certificate for the reciprocal step 115416. The products with room,
spare and the two coordinate bounds are nonnegative in the original ellipsoid. -/
theorem sum_of_squares (u : Vec R) :
    115416*drive u-cost u =
      (2529+9*(u.x*u.x))*room u +
      252*((u.x*u.x)*(u.x*u.x)) +
      5*((5883*u.x+u.y)*(5883*u.x+u.y)) +
      (15*u.x+(10*u.z-113)*u.y)*(15*u.x+(10*u.z-113)*u.y) +
      coefficient u.z*(u.x*u.x) +
      (3350-u.y*u.y)*((10*u.z-113)*(10*u.z-113)) +
      remainder u.z + 5*spare u.y u.z := by
  obtain ⟨x,y,z⟩ := u
  exact identity (atD (0:R) [x,y,z])
      (115416*(296+(1512*((.var 0 : Expr)*(.var 0 : Expr))+(10*(.var 2 : Expr)-112)*(10*(.var 2 : Expr)-112)))-
      (28*((30*((.var 1 : Expr)-(.var 0 : Expr)))*(30*((.var 1 : Expr)-(.var 0 : Expr))))+10*((84*(.var 0 : Expr)-3*(.var 1 : Expr)-3*(.var 0 : Expr)*(.var 2 : Expr))*(84*(.var 0 : Expr)-3*(.var 1 : Expr)-3*(.var 0 : Expr)*(.var 2 : Expr)))+
       10*((3*(.var 0 : Expr)*(.var 1 : Expr)-8*(.var 2 : Expr))*(3*(.var 0 : Expr)*(.var 1 : Expr)-8*(.var 2 : Expr)))))
      ((2529+9*((.var 0 : Expr)*(.var 0 : Expr)))*(33500-(28*((.var 0 : Expr)*(.var 0 : Expr))+10*((.var 1 : Expr)*(.var 1 : Expr))+10*(((.var 2 : Expr)-2*28)*((.var 2 : Expr)-2*28))))+
      252*(((.var 0 : Expr)*(.var 0 : Expr))*((.var 0 : Expr)*(.var 0 : Expr)))+5*((5883*(.var 0 : Expr)+(.var 1 : Expr))*(5883*(.var 0 : Expr)+(.var 1 : Expr)))+
      (15*(.var 0 : Expr)+(10*(.var 2 : Expr)-113)*(.var 1 : Expr))*(15*(.var 0 : Expr)+(10*(.var 2 : Expr)-113)*(.var 1 : Expr))+
      (1416114-5040*(.var 2 : Expr))*((.var 0 : Expr)*(.var 0 : Expr))+(3350-(.var 1 : Expr)*(.var 1 : Expr))*((10*(.var 2 : Expr)-113)*(10*(.var 2 : Expr)-113))+
      (11231255*(.var 2 : Expr)*(.var 2 : Expr)-253793880*(.var 2 : Expr)+1433752160)+5*(3350-((.var 2 : Expr)-56)*((.var 2 : Expr)-56)-(.var 1 : Expr)*(.var 1 : Expr))) rfl

variable [Signs R]

theorem cost_bound (u : Vec R) (hu : Inside u) : cost u ≤ 115416*drive u := by
  show Signs.nn (115416*drive u-cost u)
  rw [sum_of_squares]
  have h₁ := Signs.mul (Signs.add (nnInt 2529) (Signs.mul (nnInt 9) (Signs.sq u.x)))
    ((inside_iff u).mp hu)
  have h₂ := Signs.mul (nnInt 252) (Signs.sq (u.x*u.x))
  have h₃ := Signs.mul (nnInt 5) (Signs.sq (5883*u.x+u.y))
  have h₄ := Signs.sq (15*u.x+(10*u.z-113)*u.y)
  have h₅ := Signs.mul (coefficient_nn u hu) (Signs.sq u.x)
  have h₆ := Signs.mul (y_bound u hu) (Signs.sq (10*u.z-113))
  have h₇ := remainder_nn u.z
  have h₈ := Signs.mul (nnInt 5) (spare_nn u hu)
  exact Signs.add (Signs.add (Signs.add (Signs.add (Signs.add
    (Signs.add (Signs.add h₁ h₂) h₃) h₄) h₅) h₆) h₇) h₈

theorem step_inside {q h : R} (hq : Signs.pos q) (unit : q*h=1)
    (bound : 115416 ≤ q) (u : Vec R) (hu : Inside u) : Inside (advance h u) := by
  apply (step_criterion hq unit u).mpr
  have six : (6:R) ≤ q :=
    transLe ((whole_order (R:=R) 6 115416).mpr (by decide)) bound
  have left := Signs.mul (Signs.mul (Signs.incl hq) (show Signs.nn (q-6) from six))
    ((inside_iff u).mp hu)
  have right := transLe (cost_bound u hu) (mul_right bound (Signs.incl (drive_pos u)))
  exact Signs.add left right

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

/-- A rational point on the boundary. Its common denominator is 181976. -/
noncomputable def witnessPoint (i : R) : Vec R :=
  ⟨-(1125*i),6690647*i,2056077*i⟩

noncomputable def scaledRoom (t : R) (u : Vec R) :=
  33500*(t*t) - (28*(u.x*u.x)+10*(u.y*u.y)+10*((u.z-56*t)*(u.z-56*t)))

/-- Homogenization allows the strict numerical check to use integer arithmetic. -/
noncomputable def scaledExcess (t : R) (u : Vec R) :=
  let a := 30*t*(u.y-u.x)
  let b := 84*t*u.x-3*t*u.y-3*u.x*u.z
  let c := 3*u.x*u.y-8*t*u.z
  let d := 296*(t*t)+(1512*(u.x*u.x)+(10*u.z-112*t)*(10*u.z-112*t))
  28*(a*a)+10*(b*b)+10*(c*c) - (115415*(t*t))*d

theorem scaledRoom_one (u : Vec R) : scaledRoom 1 u = room u := by
  obtain ⟨x,y,z⟩ := u
  exact identity (atD (0:R) [x,y,z])
      (33500*(1*1)-(28*((.var 0 : Expr)*(.var 0 : Expr))+10*((.var 1 : Expr)*(.var 1 : Expr))+10*(((.var 2 : Expr)-56*1)*((.var 2 : Expr)-56*1))))
      (33500-(28*((.var 0 : Expr)*(.var 0 : Expr))+10*((.var 1 : Expr)*(.var 1 : Expr))+10*(((.var 2 : Expr)-2*28)*((.var 2 : Expr)-2*28)))) rfl

theorem scaledExcess_one (u : Vec R) : scaledExcess 1 u = cost u - 115415*drive u := by
  obtain ⟨x,y,z⟩ := u
  exact identity (atD (0:R) [x,y,z])
      (28*((30*1*((.var 1 : Expr)-(.var 0 : Expr)))*(30*1*((.var 1 : Expr)-(.var 0 : Expr))))+
    10*((84*1*(.var 0 : Expr)-3*1*(.var 1 : Expr)-3*(.var 0 : Expr)*(.var 2 : Expr))*(84*1*(.var 0 : Expr)-3*1*(.var 1 : Expr)-3*(.var 0 : Expr)*(.var 2 : Expr)))+
    10*((3*(.var 0 : Expr)*(.var 1 : Expr)-8*1*(.var 2 : Expr))*(3*(.var 0 : Expr)*(.var 1 : Expr)-8*1*(.var 2 : Expr)))-
    (115415*(1*1))*(296*(1*1)+(1512*((.var 0 : Expr)*(.var 0 : Expr))+(10*(.var 2 : Expr)-112*1)*(10*(.var 2 : Expr)-112*1))))
      (28*((30*((.var 1 : Expr)-(.var 0 : Expr)))*(30*((.var 1 : Expr)-(.var 0 : Expr))))+10*((84*(.var 0 : Expr)-3*(.var 1 : Expr)-3*(.var 0 : Expr)*(.var 2 : Expr))*(84*(.var 0 : Expr)-3*(.var 1 : Expr)-3*(.var 0 : Expr)*(.var 2 : Expr)))+
    10*((3*(.var 0 : Expr)*(.var 1 : Expr)-8*(.var 2 : Expr))*(3*(.var 0 : Expr)*(.var 1 : Expr)-8*(.var 2 : Expr)))-115415*(296+(1512*((.var 0 : Expr)*(.var 0 : Expr))+(10*(.var 2 : Expr)-112)*(10*(.var 2 : Expr)-112)))) rfl

theorem witness_edge {i : R} (hi : 181976*i=1) : room (witnessPoint i) = 0 := by
  rw [← scaledRoom_one, ← hi]
  exact identity (atD (0:R) [i])
      (33500*((181976*(.var 0 : Expr))*(181976*(.var 0 : Expr)))-
    (28*((-(1125*(.var 0 : Expr)))*(-(1125*(.var 0 : Expr))))+10*((6690647*(.var 0 : Expr))*(6690647*(.var 0 : Expr)))+
    10*((2056077*(.var 0 : Expr)-56*(181976*(.var 0 : Expr)))*(2056077*(.var 0 : Expr)-56*(181976*(.var 0 : Expr))))))
      (0) rfl

theorem witness_excess {i : R} (hi : 181976*i=1) :
    cost (witnessPoint i) - 115415*drive (witnessPoint i) =
    48327163636112986020*((i*i)*(i*i)) := by
  rw [← scaledExcess_one, ← hi]
  exact identity (atD (0:R) [i])
      (28*((30*(181976*(.var 0 : Expr))*(6690647*(.var 0 : Expr)-(-(1125*(.var 0 : Expr)))))*(30*(181976*(.var 0 : Expr))*(6690647*(.var 0 : Expr)-(-(1125*(.var 0 : Expr))))))+
    10*((84*(181976*(.var 0 : Expr))*(-(1125*(.var 0 : Expr)))-3*(181976*(.var 0 : Expr))*(6690647*(.var 0 : Expr))-3*(-(1125*(.var 0 : Expr)))*(2056077*(.var 0 : Expr)))*
        (84*(181976*(.var 0 : Expr))*(-(1125*(.var 0 : Expr)))-3*(181976*(.var 0 : Expr))*(6690647*(.var 0 : Expr))-3*(-(1125*(.var 0 : Expr)))*(2056077*(.var 0 : Expr))))+
    10*((3*(-(1125*(.var 0 : Expr)))*(6690647*(.var 0 : Expr))-8*(181976*(.var 0 : Expr))*(2056077*(.var 0 : Expr)))*
        (3*(-(1125*(.var 0 : Expr)))*(6690647*(.var 0 : Expr))-8*(181976*(.var 0 : Expr))*(2056077*(.var 0 : Expr))))-
    (115415*((181976*(.var 0 : Expr))*(181976*(.var 0 : Expr))))*
      (296*((181976*(.var 0 : Expr))*(181976*(.var 0 : Expr)))+(1512*((-(1125*(.var 0 : Expr)))*(-(1125*(.var 0 : Expr))))+
        (10*(2056077*(.var 0 : Expr))-112*(181976*(.var 0 : Expr)))*(10*(2056077*(.var 0 : Expr))-112*(181976*(.var 0 : Expr))))))
      (48327163636112986020*(((.var 0 : Expr)*(.var 0 : Expr))*((.var 0 : Expr)*(.var 0 : Expr)))) rfl

variable [Signs R]

theorem nonzero_inverse {m i : R} (hi : m*i=1) : i ≠ 0 := by
  intro eq
  have hn : (1:R) ≠ 0 := Signs.strict (Signs.unit 0)
  exact hn (hi.symm.trans ((congrArg (fun w : R => m*w) eq).trans (Ring.mz m)))

theorem witness_strict {i : R} (hi : 181976*i=1) :
    115415*drive (witnessPoint i) < cost (witnessPoint i) := by
  show Signs.pos (cost (witnessPoint i)-115415*drive (witnessPoint i))
  rw [witness_excess hi]
  exact Signs.times (Signs.unit 48327163636112986019)
    (pos_square (Signs.sqPos (nonzero_inverse hi)))

theorem witness_breaks {q h i : R} (pos : Signs.pos q) (unit : q*h=1)
    (hi : 181976*i=1) (small : q ≤ 115415) :
    Inside (witnessPoint i) ∧ ¬Inside (advance h (witnessPoint i)) := by
  constructor
  · apply (inside_iff _).mpr
    rw [witness_edge hi]
    exact Signs.zero
  · intro step
    have le := (at_boundary pos unit _ (witness_edge hi)).mp step
    exact both_impossible (witness_strict hi)
      (transLe le (mul_right small (Signs.incl (drive_pos _))))

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

/-- For q = 0 the inverse equation is impossible. No convention for division
by zero is used in this safety condition. -/
noncomputable def SafeStep (S : Type u) [Ring S] [Signs S] (q : Nat) : Prop :=
  ∃ h : S, whole q*h=1 ∧ ∀ u : Vec S, Inside u → Inside (advance h u)

noncomputable def reciprocal [Division R] (q : Nat) : R :=
  Division.quotient 1 (whole q)

variable [Signs R]

theorem number_pos {q : Nat} {h : R} (e : whole q*h=1) : 0 < q := by
  cases q with
  | zero => exact (nonzero_inverse ((Ring.mc h (whole 0)).trans e) rfl).elim
  | succ k => exact Nat.zero_lt_succ k

theorem large_enough {q : Nat} (ok : 115416 ≤ q) : 0 < q :=
  Nat.lt_of_lt_of_le (by decide) ok

variable [Division R]

theorem reciprocal_eq {q : Nat} (pos : 0 < q) :
    whole q*reciprocal (R:=R) q=1 :=
  Division.clear 1 (whole q) (Signs.strict (whole_pos pos))

theorem exact_edge (S : Type u) [Ring S] [Signs S] [Division S] :
    let w := witnessPoint (reciprocal (R:=S) 181976)
    room w = 0 ∧ 115415*drive w < cost w :=
  have u : (181976:S)*reciprocal 181976=1 := reciprocal_eq (q:=181976) (by decide)
  ⟨witness_edge u, witness_strict u⟩

theorem fails_below {q : Nat} (low : q < 115416) {h : R} (unit : whole q*h=1) :
    let w := witnessPoint (reciprocal (R:=R) 181976)
    Inside w ∧ ¬Inside (advance h w) :=
  witness_breaks (whole_pos (number_pos unit)) unit
    (reciprocal_eq (R:=R) (q:=181976) (by decide))
    ((whole_order (R:=R) q 115415).mpr (Nat.le_of_lt_succ low))

theorem integer_test {q : Nat} {h : R} (unit : whole q*h=1) :
    (∀ u : Vec R, Inside u → Inside (advance h u)) ↔ 115416 ≤ q := by
  constructor
  · intro step
    cases Nat.lt_or_ge q 115416 with
    | inr e => exact e
    | inl bad =>
      obtain ⟨inside,leaves⟩ := fails_below bad unit
      exact (leaves (step _ inside)).elim
  · intro ok
    exact step_inside (whole_pos (number_pos unit)) unit
      ((whole_order (R:=R) 115416 q).mpr ok)

/-- Sharp among positive *integer reciprocals* for the tripled Lorenz field,
uniformly over every starting point of the closed ellipsoid. -/
theorem sharp_threshold (S : Type u) [Ring S] [Signs S] [Division S] (q : Nat) :
    SafeStep S q ↔ 115416 ≤ q := by
  constructor
  · rintro ⟨h,unit,step⟩
    exact (integer_test unit).mp step
  · intro ok
    have unit := reciprocal_eq (R:=S) (large_enough ok)
    exact ⟨_, unit, (integer_test unit).mpr ok⟩

theorem neighbours (S : Type u) [Ring S] [Signs S] [Division S] :
    SafeStep S 115416 ∧ ¬SafeStep S 115415 :=
  ⟨(sharp_threshold S 115416).mpr (Nat.le_refl _), fun h =>
    Nat.not_succ_le_self 115415 ((sharp_threshold S 115415).mp h)⟩

theorem dyadic_neighbours (S : Type u) [Ring S] [Signs S] [Division S] :
    SafeStep S (2^17) ∧ ¬SafeStep S (2^16) :=
  ⟨(sharp_threshold S _).mpr (by decide),
   fun h => (show ¬115416 ≤ (2:Nat)^16 by decide) ((sharp_threshold S _).mp h)⟩

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

/-- Euler step on the original vector field, with 3*b = 8. -/
noncomputable def euler (b h : R) (u : Vec R) := along u h (field 10 28 b u)

noncomputable def Preserves [Signs R] (b : R) (q : Nat) : Prop :=
  ∃ h : R, whole q*h=1 ∧ ∀ u : Vec R, Inside u → Inside (euler b h u)

theorem triple_cut (q : Nat) : 115416 ≤ 3*q ↔ 38472 ≤ q := by
  constructor
  · intro ok
    cases Nat.lt_or_ge q 38472 with
    | inr h => exact h
    | inl h =>
      have less : 3*q < 3*38472 := Nat.mul_lt_mul_of_pos_left h (by decide)
      exact (Nat.not_lt_of_ge ok less).elim
  · exact Nat.mul_le_mul_left 3

theorem triple_unit {q : Nat} {s : R} (e : whole (3*q)*s=1) :
    whole q*(3*s)=1 := by
  rw [← Ring.ma, Ring.mc (whole q)]
  rw [whole_mul] at e
  exact e

theorem inverse_unique {m x y : R} (u : m*x=1) (v : m*y=1) : x=y := by
  calc
    x = x*1 := (Ring.mo x).symm
    _ = x*(m*y) := congrArg (fun t => x*t) v.symm
    _ = y*(m*x) := identity (atD (0:R) [x,m,y])
      ((.var 0 : Expr)*((.var 1 : Expr)*(.var 2 : Expr)))
      ((.var 2 : Expr)*((.var 1 : Expr)*(.var 0 : Expr))) rfl
    _ = y*1 := congrArg (fun t => y*t) u
    _ = y := Ring.mo y

variable [Signs R] [Division R]

theorem standard_advance {b h : R} (hb : 3*b=8) {q : Nat} (e : whole q*h=1)
    (u : Vec R) : euler b h u = advance (reciprocal (3*q)) u := by
  have pos := Nat.mul_pos (by decide : 0 < 3) (number_pos e)
  have he := inverse_unique e (triple_unit (reciprocal_eq (R:=R) pos))
  rw [advance_on_field b hb, he]
  rfl

theorem standard_criterion {b h : R} (hb : 3*b=8) {q : Nat} (e : whole q*h=1) :
    (∀ u : Vec R, Inside u → Inside (euler b h u)) ↔ 38472 ≤ q := by
  have pos := Nat.mul_pos (by decide : 0 < 3) (number_pos e)
  have test := (integer_test (reciprocal_eq (R:=R) pos)).trans (triple_cut q)
  constructor
  · intro p
    apply test.mp
    intro u hu
    rw [← standard_advance hb e]
    exact p u hu
  · intro p u hu
    rw [standard_advance hb e]
    exact test.mpr p u hu

theorem standard_witness {b h : R} (hb : 3*b=8) {q : Nat} (e : whole q*h=1)
    (low : q < 38472) :
    let w := witnessPoint (reciprocal (R:=R) 181976)
    Inside w ∧ ¬Inside (euler b h w) := by
  have pos := Nat.mul_pos (by decide : 0 < 3) (number_pos e)
  have bad : 3*q < 115416 := Nat.mul_lt_mul_of_pos_left low (by decide)
  have fail := fails_below bad (reciprocal_eq (R:=R) pos)
  exact ⟨fail.1, fun p => fail.2 ((congrArg Inside (standard_advance hb e _)).mp p)⟩

theorem valid_positive {q : Nat} (ok : 38472 ≤ q) : 0 < q :=
  Nat.lt_of_lt_of_le (by decide) ok

/-- Sharp reciprocal step for the unscaled field. Both constants fit a 16-bit word. -/
theorem standard_threshold {b : R} (hb : 3*b=8) (q : Nat) :
    Preserves b q ↔ 38472 ≤ q := by
  constructor
  · rintro ⟨h,unit,step⟩
    exact (standard_criterion hb unit).mp step
  · intro ok
    have unit := reciprocal_eq (R:=R) (valid_positive ok)
    exact ⟨_, unit, (standard_criterion hb unit).mpr ok⟩

theorem standard_sharp {b : R} (hb : 3*b=8) :
    Preserves b 38472 ∧ ¬Preserves b 38471 :=
  ⟨(standard_threshold hb 38472).mpr (Nat.le_refl _), fun h =>
   Nat.not_succ_le_self 38471 ((standard_threshold hb 38471).mp h)⟩

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

/-- A schedule can be used from any time s. The argument n counts steps. -/
noncomputable def trace [Division R] (b : R) (q : Nat → Nat) (s : Nat) (u : Vec R) :
    Nat → Vec R
  | 0 => u
  | n+1 => euler b (reciprocal (q (s+n))) (trace b q s u n)

def Legal (q : Nat → Nat) (n : Nat) := ∀ i, i < n → 38472 ≤ q i

/-- All denominators in the prefix are positive, and every subinterval of the prefix
preserves the ellipsoid for every restart state in it. -/
noncomputable def Stable [Signs R] [Division R] (b : R) (q : Nat → Nat) (n : Nat) :=
  (∀ i, i < n → 0 < q i) ∧
  ∀ s k, s+k ≤ n → ∀ u : Vec R, Inside u → Inside (trace b q s u k)

theorem legal_zero (q : Nat → Nat) : Legal q 0 := fun _ bad => (Nat.not_lt_zero _ bad).elim

theorem legal_succ (q : Nat → Nat) (n : Nat) :
    Legal q (n+1) ↔ Legal q n ∧ 38472 ≤ q n := by
  constructor
  · intro l
    exact ⟨fun i hi => l i (Nat.lt_succ_of_lt hi), l n (Nat.lt_succ_self n)⟩
  · rintro ⟨l,h⟩ i hi
    cases Nat.lt_or_ge i n with
    | inl t => exact l i t
    | inr t =>
      have e := Nat.le_antisymm (Nat.le_of_lt_succ hi) t
      rw [e]
      exact h

variable [Signs R] [Division R]

theorem trace_inside {b : R} (hb : 3*b=8) {q : Nat → Nat} {n : Nat} (ok : Legal q n)
    (s k : Nat) (hk : s+k ≤ n) (u : Vec R) (hu : Inside u) :
    Inside (trace b q s u k) := by
  induction k with
  | zero => exact hu
  | succ k ih =>
    have step := ok (s+k) hk
    have unit := reciprocal_eq (R:=R) (valid_positive step)
    exact (standard_criterion hb unit).mpr step _ (ih (Nat.le_of_lt hk))

theorem stable_iff {b : R} (hb : 3*b=8) (q : Nat → Nat) (n : Nat) :
    Stable b q n ↔ Legal q n := by
  constructor
  · rintro ⟨pos,safe⟩ i hi
    have unit := reciprocal_eq (R:=R) (pos i hi)
    exact (standard_criterion hb unit).mp (safe i 1 hi)
  · intro ok
    exact ⟨fun i hi => valid_positive (ok i hi), trace_inside hb ok⟩

theorem all_intervals {b : R} (hb : 3*b=8) (q : Nat → Nat) :
    (∀ n, Stable b q n) ↔ ∀ i, 38472 ≤ q i := by
  constructor
  · intro all i
    exact (stable_iff hb q (i+1)).mp (all _) i (Nat.lt_succ_self i)
  · intro all n
    exact (stable_iff hb q n).mpr fun i _ => all i

/-- Even when a test fails late, one fixed restart state suffices. -/
theorem local_failure {b : R} (hb : 3*b=8) (q : Nat → Nat) (i : Nat)
    (pos : 0 < q i) (bad : q i < 38472) :
    let w := witnessPoint (reciprocal (R:=R) 181976)
    Inside w ∧ ¬Inside (trace b q i w 1) :=
  standard_witness hb (reciprocal_eq pos) bad

noncomputable def restPoint : Vec R := ⟨0,0,0⟩

omit [Signs R] in
/-- The origin is fixed for any schedule. -/
theorem origin_trace (b : R) (q : Nat → Nat) (s k : Nat) :
    trace b q s restPoint k = restPoint := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change euler b _ (trace b q s restPoint k) = restPoint
    rw [ih]
    let h := reciprocal (R:=R) (q (s+k))
    have hx : (0:R) + h*(10*(0-0)) = 0 :=
      identity (atD (0:R) [h])
      (0+(.var 0 : Expr)*(10*(0-0)))
      (0) rfl
    have hy : (0:R) + h*(28*0-0-0*0) = 0 :=
      identity (atD (0:R) [h])
      (0+(.var 0 : Expr)*(28*0-0-0*0))
      (0) rfl
    have hz : (0:R) + h*(0*0-b*0) = 0 :=
      identity (atD (0:R) [h,b])
      (0+(.var 0 : Expr)*(0*0-(.var 1 : Expr)*0))
      (0) rfl
    exact congr (congr (congrArg (Vec.mk (R:=R)) hx) hy) hz

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

/-- Nonnegative magnitudes of x, y and z minus 56. The third reading bounds |z - 56|. -/
def level (u : Vec Nat) : Nat := 28*u.x*u.x + 10*u.y*u.y + 10*u.z*u.z

def triple (x y z : Nat) : Nat := level ⟨x,y,z⟩

def Within (u : Vec Nat) : Prop := level u ≤ 33500

def clipped (e : Nat) : Nat := if 33500 < e then 33501 else e

def upper (a b : Nat) : Nat := if a < b then b else a

def peak (o : Nat → Vec Nat) : Nat → Nat
  | 0 => level (o 0)
  | n+1 => upper (peak o n) (level (o (n+1)))

def BoundedReadings (o : Nat → Vec Nat) (n : Nat) :=
  ∀ i, i ≤ n → Within (o i)

theorem clip_small {n : Nat} (ok : n ≤ 33500) : clipped n = n :=
  iteFalse (Nat.not_lt_of_ge ok) _ _

theorem clip_large {n : Nat} (bad : 33500 < n) : clipped n = 33501 :=
  iteTrue bad _ _

theorem clip_top (n : Nat) : clipped n ≤ 33501 := by
  cases Nat.lt_or_ge 33500 n with
  | inl bad => rw [clip_large bad]; exact Nat.le_refl _
  | inr ok => rw [clip_small ok]; exact Nat.le_succ_of_le ok

theorem clip_good (n : Nat) : clipped n ≤ 33500 ↔ n ≤ 33500 := by
  cases Nat.lt_or_ge 33500 n with
  | inl bad =>
    rw [clip_large bad]
    exact ⟨fun h => (Nat.not_succ_le_self _ h).elim, fun h => (Nat.not_lt_of_ge h bad).elim⟩
  | inr ok => rw [clip_small ok]

theorem upper_sides (a b : Nat) : upper a b = a ∨ upper a b = b := by
  unfold upper
  cases Nat.lt_or_ge a b with
  | inl h => exact Or.inr (iteTrue h _ _)
  | inr h => exact Or.inl (iteFalse (Nat.not_lt_of_ge h) _ _)

theorem upper_le (a b k : Nat) : upper a b ≤ k ↔ a ≤ k ∧ b ≤ k := by
  unfold upper
  cases Nat.lt_or_ge a b with
  | inl h =>
    rw [iteTrue h]
    exact ⟨fun t => ⟨Nat.le_trans (Nat.le_of_lt h) t,t⟩,And.right⟩
  | inr h =>
    rw [iteFalse (Nat.not_lt_of_ge h)]
    exact ⟨fun t => ⟨t,Nat.le_trans h t⟩,And.left⟩

theorem clip_order {a b : Nat} (h : a ≤ b) : clipped a ≤ clipped b := by
  cases Nat.lt_or_ge 33500 b with
  | inl bad => rw [clip_large bad]; exact clip_top a
  | inr ok => rw [clip_small ok,clip_small (Nat.le_trans h ok)]; exact h

theorem upper_clip (a b : Nat) :
    upper (clipped a) (clipped b) = clipped (upper a b) := by
  have p := (upper_le a b _).mp (Nat.le_refl _)
  have q := (upper_le (clipped a) (clipped b) _).mp (Nat.le_refl _)
  apply Nat.le_antisymm ((upper_le _ _ _).mpr ⟨clip_order p.1,clip_order p.2⟩)
  cases upper_sides a b with
  | inl h => rw [h]; exact q.1
  | inr h => rw [h]; exact q.2

theorem peak_le (o : Nat → Vec Nat) (n k : Nat) :
    peak o n ≤ k ↔ ∀ i, i ≤ n → level (o i) ≤ k := by
  induction n with
  | zero =>
    constructor
    · intro h i hi
      have z := Nat.eq_zero_of_le_zero hi
      rw [z]
      exact h
    · intro h; exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    change upper (peak o n) (level (o (n+1))) ≤ k ↔ _
    constructor
    · intro h i hi
      have pair := (upper_le _ _ _).mp h
      cases Nat.lt_or_ge n i with
      | inl gt =>
        have e := Nat.le_antisymm hi gt
        rw [e]
        exact pair.2
      | inr le => exact ih.mp pair.1 i le
    · intro h
      exact (upper_le _ _ _).mpr
        ⟨ih.mpr fun i hi => h i (Nat.le_succ_of_le hi),h (n+1) (Nat.le_refl _)⟩

theorem peak_within (o : Nat → Vec Nat) (n : Nat) :
    peak o n ≤ 33500 ↔ BoundedReadings o n := peak_le o n 33500

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

theorem twice_product (m n : Nat) : (m+m)*n = m*n + m*n := by
  rw [Nat.mul_comm (m+m), Nat.mul_add, Nat.mul_comm n m]

theorem twice_weight (m n : Nat) : (m+m)*n*n = m*n*n + m*n*n := by
  rw [twice_product, twice_product]

theorem twice_sum (a b : Nat) : a+a+(b+b) = (a+b)+(a+b) := by
  have switch : a+(b+b) = b+(a+b) :=
    (Nat.add_assoc a b b).symm.trans
      ((congrArg (fun t => t+b) (Nat.add_comm a b)).trans (Nat.add_assoc b a b))
  exact (Nat.add_assoc a a (b+b)).trans
    ((congrArg (fun t => a+t) switch).trans (Nat.add_assoc a b (a+b)).symm)

def halfLevel (x y z : Nat) := 14*x*x + 5*y*y + 5*z*z

theorem level_double (u : Vec Nat) :
    level u = halfLevel u.x u.y u.z + halfLevel u.x u.y u.z := by
  unfold halfLevel
  change (14+14)*u.x*u.x + (5+5)*u.y*u.y + (5+5)*u.z*u.z = _
  rw [twice_weight, twice_weight, twice_weight, twice_sum, twice_sum]

theorem level_even (u : Vec Nat) : ∃ t, level u = t+t :=
  ⟨_,level_double u⟩

theorem peak_even (o : Nat → Vec Nat) (n : Nat) : ∃ t, peak o n = t+t := by
  induction n with
  | zero => exact level_even (o 0)
  | succ n ih =>
    change ∃ t, upper (peak o n) (level (o (n+1))) = t+t
    cases upper_sides (peak o n) (level (o (n+1))) with
    | inl h => rw [h]; exact ih
    | inr h => rw [h]; exact level_even _

theorem alarm_distinct (o : Nat → Vec Nat) (n : Nat) : 33501 ≠ peak o n := by
  obtain ⟨t,eq⟩ := peak_even o n
  intro bad
  have e := bad.trans eq
  cases Nat.lt_or_ge 16750 t with
  | inl h =>
    have large : 33502 ≤ t+t := Nat.add_le_add h h
    rw [← e] at large
    exact Nat.not_succ_le_self _ large
  | inr h =>
    have small : t+t ≤ 33500 := Nat.add_le_add h h
    rw [← e] at small
    exact Nat.not_succ_le_self _ small

theorem sharp_readings :
    triple 25 40 0 = 33500 ∧ triple 6 0 57 = 33498 ∧ triple 6 1 57 = 33508 ∧
    triple 34 57 57 = 97348 ∧ triple 34 57 57 % 65536 = 31812 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

theorem weight_mono (a : Nat) {s t : Nat} (h : s ≤ t) : a*s*s ≤ a*t*t :=
  Nat.mul_le_mul (Nat.mul_le_mul_left a h) h

theorem limit_x {x : Nat} (h : x ≤ 34) : 14*x*x ≤ 16184 :=
  Nat.le_trans (weight_mono 14 h) (by decide)

theorem limit_y {y : Nat} (h : y ≤ 57) : 5*y*y ≤ 16245 :=
  Nat.le_trans (weight_mono 5 h) (by decide)

theorem box_of_within {x y z : Nat} (ok : triple x y z ≤ 33500) :
    x ≤ 34 ∧ y ≤ 57 ∧ z ≤ 57 := by
  let a := 28*x*x
  let b := 10*y*y
  let c := 10*z*z
  have ab := Nat.le_trans (Nat.le_add_right (a+b) c) ok
  have left := Nat.le_trans (Nat.le_add_right a b) ab
  have mid := Nat.le_trans (Nat.le_add_left b a) ab
  have last := Nat.le_trans (Nat.le_add_left c (a+b)) ok
  have one : ∀ t, 10*t*t ≤ 33500 → t ≤ 57 := by
    intro t h
    cases Nat.lt_or_ge 57 t with
    | inr k => exact k
    | inl k =>
      have lo : 10*58*58 ≤ 33500 := Nat.le_trans (weight_mono 10 k) h
      exact absurd lo (by decide)
  refine ⟨?_, one y mid, one z last⟩
  cases Nat.lt_or_ge 34 x with
  | inr k => exact k
  | inl k =>
    have lo : 28*35*35 ≤ 33500 := Nat.le_trans (weight_mono 28 k) left
    exact absurd lo (by decide)

theorem outside {x y z : Nat} (reject : ¬(x ≤ 34 ∧ y ≤ 57 ∧ z ≤ 57)) :
    33501 = clipped (triple x y z) :=
  (clip_large (Nat.lt_of_not_ge (fun h => reject (box_of_within h)))).symm

theorem first_product {a x : Nat} (h : a ≤ 28) (e : x ≤ 57) : a*x ≤ 33500 :=
  Nat.le_trans (Nat.mul_le_mul h e) (by decide)

theorem envelope {x y z : Nat} (hx : x ≤ 34) (hy : y ≤ 57) (hz : z ≤ 57) :
    halfLevel x y z ≤ 48674 :=
  Nat.add_le_add (Nat.add_le_add (limit_x hx) (limit_y hy)) (limit_y hz)

theorem doubled_top : halfLevel 34 57 57 = 48674 ∧ triple 34 57 57 = 97348 := ⟨rfl,rfl⟩

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

/-- The arithmetic interface. Addition and multiplication wrap.
The order is the unsigned order. No unbounded arithmetic is required in the update. -/
class Meter (W : Type) where
  size : Nat
  fits : 48674 < size
  val : W → Nat
  small : ∀ a, val a < size
  word : Nat → W
  number : ∀ n, val (word n) = n % size
  plus : W → W → W
  times : W → W → W
  sum : ∀ a b, val (plus a b) = (val a+val b) % size
  prod : ∀ a b, val (times a b) = (val a*val b) % size
  below : W → W → Prop
  test : ∀ a b, Decidable (below a b)
  order : ∀ a b, below a b ↔ val a < val b

open Meter
variable {W : Type} [Meter W]

instance decideBelow (a b : W) : Decidable (below a b) := Meter.test a b

def weighted (a : Nat) (x : W) := times (times (word a) x) x

def sumWord (x y z : W) : W :=
  plus (plus (weighted 14 x) (weighted 5 y)) (weighted 5 z)

def finish (h : W) : W :=
  if below (word 16750) h then word 33501 else plus h h

def sampleWord (x y z : W) : W :=
  if below (word 34) x then word 33501 else
  if below (word 57) y then word 33501 else
  if below (word 57) z then word 33501 else
  finish (sumWord x y z)

def stepWord (old q x y z : W) : W :=
  if below q (word 38472) then word 33501 else
  if below (word 33500) old then word 33501 else
    let v := sampleWord x y z
    if below old v then v else old

def unpack (u : Vec W) : Vec Nat := ⟨val u.x,val u.y,val u.z⟩

def measures (o : Nat → Vec W) (i : Nat) : Vec Nat := unpack (o i)

def numbers (q : Nat → W) (i : Nat) : Nat := val (q i)

def runWord (o : Nat → Vec W) (q : Nat → W) : Nat → W
  | 0 => sampleWord (o 0).x (o 0).y (o 0).z
  | n+1 => stepWord (runWord o q n) (q n) (o (n+1)).x (o (n+1)).y (o (n+1)).z

theorem fits_number (W : Type) [Meter W] {n : Nat} (h : n ≤ 38472) :
    val (word n : W) = n :=
  (Meter.number (W:=W) n).trans (modSmall (Nat.lt_of_le_of_lt h (Nat.lt_of_le_of_lt (by decide : 38472 ≤ 48674) (fits (W:=W)))))

theorem small_energy (W : Type) [Meter W] {n : Nat} (h : n ≤ 48674) : n < size W :=
  Nat.lt_of_le_of_lt h (fits (W:=W))

theorem plus_exact (x y : W) (h : val x + val y ≤ 48674) :
    val (plus x y) = val x + val y := (Meter.sum x y).trans (modSmall (small_energy W h))

theorem times_exact (x y : W) (h : val x * val y ≤ 33500) :
    val (times x y) = val x * val y := (Meter.prod x y).trans (modSmall (small_energy W (Nat.le_trans h (by decide))))

theorem weighted_exact (a : Nat) (x : W) (ha : a ≤ 28) (hx : val x ≤ 57)
    (bound : a*val x*val x ≤ 33500) : val (weighted a x) = a*val x*val x := by
  have n := fits_number W (Nat.le_trans ha (by decide))
  have p : val (word a : W)*val x ≤ 33500 := by rw [n]; exact first_product ha hx
  have t := (times_exact (word a) x p).trans (congrArg (fun z => z * val x) n)
  have last : val (times (word a) x) * val x ≤ 33500 := by rw [t]; exact bound
  unfold weighted
  rw [times_exact _ _ last, t]

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

open Meter
variable {W : Type} [Meter W]

theorem alarm_value (W : Type) [Meter W] : val (word 33501 : W) = 33501 :=
  fits_number W (by decide)

theorem low_test {m : Nat} (k : m ≤ 38472) (a : W) :
    below (word m) a ↔ m < val a := by
  have tr := order (word m) a
  rw [fits_number W k] at tr
  exact tr

theorem cutoff {m : Nat} (k : m ≤ 38472) (a : W) :
    below a (word m) ↔ val a < m := by
  have tr := order a (word m)
  rw [fits_number W k] at tr
  exact tr

theorem sum_exact (x y z : W) (hx : val x ≤ 34) (hy : val y ≤ 57) (hz : val z ≤ 57) :
    val (sumWord x y z) = halfLevel (val x) (val y) (val z) := by
  have ax := weighted_exact 14 x (by decide) (Nat.le_trans hx (by decide))
    (Nat.le_trans (limit_x hx) (by decide))
  have ay := weighted_exact 5 y (by decide) hy (Nat.le_trans (limit_y hy) (by decide))
  have az := weighted_exact 5 z (by decide) hz (Nat.le_trans (limit_y hz) (by decide))
  have hxy : val (weighted 14 x) + val (weighted 5 y) ≤ 48674 := by
    rw [ax,ay]
    exact Nat.le_trans (Nat.add_le_add (limit_x hx) (limit_y hy)) (by decide)
  have exy := plus_exact _ _ hxy
  have hxyz : val (plus (weighted 14 x) (weighted 5 y)) + val (weighted 5 z) ≤ 48674 := by
    rw [exy,ax,ay,az]
    exact envelope hx hy hz
  unfold sumWord
  rw [plus_exact _ _ hxyz,exy,ax,ay,az]
  rfl

theorem finish_exact (h : W) :
    val (finish h) = clipped (val h + val h) := by
  have cut := low_test (m:=16750) (by decide) h
  unfold finish
  cases test (word 16750) h with
  | isTrue yes =>
    have low := cut.mp yes
    have big : 33500 < val h + val h := Nat.add_lt_add low low
    rw [iteTrue yes,alarm_value,clip_large big]
  | isFalse no =>
    have le := Nat.le_of_not_lt (fun z => no (cut.mpr z))
    have small : val h + val h ≤ 33500 := Nat.add_le_add le le
    rw [iteFalse no,plus_exact _ _ (Nat.le_trans small (by decide)),clip_small small]

theorem sample_exact (x y z : W) :
    val (sampleWord x y z) = clipped (triple (val x) (val y) (val z)) := by
  have tx := low_test (m:=34) (by decide) x
  have ty := low_test (m:=57) (by decide) y
  have tz := low_test (m:=57) (by decide) z
  unfold sampleWord
  cases test (word 34) x with
  | isTrue short =>
    rw [iteTrue short,alarm_value]
    exact outside (fun h => Nat.not_lt_of_ge h.1 (tx.mp short))
  | isFalse ex =>
    rw [iteFalse ex]
    have hx := Nat.le_of_not_lt (fun h => ex (tx.mpr h))
    cases test (word 57) y with
    | isTrue short =>
      rw [iteTrue short,alarm_value]
      exact outside (fun h => Nat.not_lt_of_ge h.2.1 (ty.mp short))
    | isFalse ey =>
      rw [iteFalse ey]
      have hy := Nat.le_of_not_lt (fun h => ey (ty.mpr h))
      cases test (word 57) z with
      | isTrue short =>
        rw [iteTrue short,alarm_value]
        exact outside (fun h => Nat.not_lt_of_ge h.2.2 (tz.mp short))
      | isFalse ez =>
        rw [iteFalse ez]
        have hz := Nat.le_of_not_lt (fun h => ez (tz.mpr h))
        rw [finish_exact,sum_exact x y z hx hy hz]
        exact congrArg clipped (level_double ⟨val x,val y,val z⟩).symm

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

open Meter
variable {W : Type} [Meter W]

def update (old q v : Nat) : Nat :=
  if q < 38472 then 33501 else
  if 33500 < old then 33501 else upper old (clipped v)

theorem step_exact (old q x y z : W) :
    val (stepWord old q x y z) =
    update (val old) (val q) (triple (val x) (val y) (val z)) := by
  have cut := cutoff (m:=38472) (by decide) q
  have alarm := low_test (m:=33500) (by decide) old
  unfold stepWord update
  cases test q (word 38472) with
  | isTrue short => rw [iteTrue short,iteTrue (cut.mp short),alarm_value]
  | isFalse good =>
    have ok : ¬ val q < 38472 := fun h => good (cut.mpr h)
    rw [iteFalse good,iteFalse ok]
    cases test (word 33500) old with
    | isTrue bad => rw [iteTrue bad,iteTrue (alarm.mp bad),alarm_value]
    | isFalse valid =>
      have le : ¬ 33500 < val old := fun h => valid (alarm.mpr h)
      rw [iteFalse valid,iteFalse le,← sample_exact]
      unfold upper
      let v := sampleWord x y z
      change val (if below old v then v else old) =
        if val old < val v then val v else val old
      cases test old v with
      | isTrue lt => rw [iteTrue lt,iteTrue ((order old v).mp lt)]
      | isFalse no =>
        have ge : ¬val old < val v := fun h => no ((order _ _).mpr h)
        rw [iteFalse no,iteFalse ge]

theorem good_update {q : Nat} (ok : 38472 ≤ q) (a b : Nat) :
    update (clipped a) q b = clipped (upper a b) := by
  unfold update
  rw [iteFalse (Nat.not_lt_of_ge ok)]
  cases Nat.lt_or_ge 33500 (clipped a) with
  | inl bad =>
    have higher : 33500 < upper a b := by
      apply Nat.lt_of_not_ge
      intro small
      have ha := ((upper_le a b _).mp small).1
      exact Nat.not_lt_of_ge ((clip_good a).mpr ha) bad
    rw [iteTrue bad,clip_large higher]
  | inr h =>
    rw [iteFalse (Nat.not_lt_of_ge h)]
    exact upper_clip a b

theorem bad_update {q : Nat} (bad : q < 38472) (a b : Nat) :
    update a q b = 33501 := iteTrue bad _ _

theorem sticky (q b : Nat) : update 33501 q b = 33501 := by
  cases Nat.lt_or_ge q 38472 with
  | inl h => exact bad_update h _ _
  | inr h =>
    unfold update
    rw [iteFalse (Nat.not_lt_of_ge h),iteTrue (Nat.lt_succ_self 33500)]

theorem run_zero (o : Nat → Vec W) (q : Nat → W) :
    val (runWord o q 0) = clipped (peak (measures o) 0) :=
  sample_exact _ _ _

theorem run_next (o : Nat → Vec W) (q : Nat → W) (n : Nat) :
    val (runWord o q (n+1)) =
      update (val (runWord o q n)) (numbers q n) (level (measures o (n+1))) :=
  step_exact _ _ _ _ _

/-- All input words, all schedules and all times. No promise on smoothness
or on the origin of the readings is needed in the word calculation. -/
theorem run_split (o : Nat → Vec W) (q : Nat → W) (n : Nat) :
    (Legal (numbers q) n ∧ val (runWord o q n) = clipped (peak (measures o) n)) ∨
    (¬Legal (numbers q) n ∧ val (runWord o q n) = 33501) := by
  induction n with
  | zero => exact Or.inl ⟨legal_zero _,run_zero o q⟩
  | succ n ih =>
    rw [run_next]
    cases ih with
    | inr bad =>
      refine Or.inr ⟨fun h => bad.1 ((legal_succ _ _).mp h).1, ?_⟩
      rw [bad.2,sticky]
    | inl good =>
      cases Nat.lt_or_ge (numbers q n) 38472 with
      | inl h =>
        exact Or.inr ⟨fun k => Nat.not_lt_of_ge ((legal_succ _ _).mp k).2 h,bad_update h _ _⟩
      | inr h =>
        refine Or.inl ⟨(legal_succ _ _).mpr ⟨good.1,h⟩, ?_⟩
        rw [good.2,good_update h]
        rfl

theorem run_upper (o : Nat → Vec W) (q : Nat → W) (n : Nat) :
    val (runWord o q n) ≤ 33501 := by
  cases run_split o q n with
  | inl good => rw [good.2]; exact clip_top _
  | inr bad => rw [bad.2]; exact Nat.le_refl _

theorem run_decides (o : Nat → Vec W) (q : Nat → W) (n : Nat) :
    (Legal (numbers q) n ∧ BoundedReadings (measures o) n ∧
      val (runWord o q n) = peak (measures o) n) ∨
    (¬(Legal (numbers q) n ∧ BoundedReadings (measures o) n) ∧
      val (runWord o q n) = 33501) := by
  cases run_split o q n with
  | inr bad => exact Or.inr ⟨fun h => bad.1 h.1,bad.2⟩
  | inl good =>
    cases Nat.lt_or_ge 33500 (peak (measures o) n) with
    | inl high =>
      exact Or.inr ⟨fun h => Nat.not_lt_of_ge ((peak_within _ _).mpr h.2) high,
        good.2.trans (clip_large high)⟩
    | inr bounded =>
      exact Or.inl ⟨good.1,(peak_within _ _).mp bounded,good.2.trans (clip_small bounded)⟩

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

/-- Embed integer magnitudes back into the ellipsoid, translated along the z axis. -/
noncomputable def place (u : Vec Nat) : Vec R :=
  ⟨whole u.x, whole u.y, 56 + whole u.z⟩

theorem translate (z : R) : 56+z-2*28 = z :=
  identity (atD (0:R) [z])
      (56+(.var 0 : Expr)-2*28)
      ((.var 0 : Expr)) rfl

theorem center (z : R) : z-2*28 = z-56 :=
  identity (atD (0:R) [z])
      ((.var 0 : Expr)-2*28)
      ((.var 0 : Expr)-56) rfl

theorem read_energy (m : Vec Nat) :
    whole (R:=R) (level m) = 28*(whole m.x*whole m.x) +
      10*(whole m.y*whole m.y) + 10*(whole m.z*whole m.z) := by
  unfold level
  rw [whole_add,whole_add,whole_mul,whole_mul,whole_mul,whole_mul,whole_mul,whole_mul,
      Ring.ma,Ring.ma,Ring.ma]
  rfl

theorem placed_energy (m : Vec Nat) :
    energy 10 28 (place (R:=R) m) = whole (level m) := by
  rw [read_energy]
  change 28*(whole m.x*whole m.x)+10*(whole m.y*whole m.y)+
    10*((56+whole m.z-2*28)*(56+whole m.z-2*28)) = (_ : R)
  rw [translate]

variable [Signs R]

theorem inside_place (S : Type u) [Ring S] [Signs S] (m : Vec Nat) :
    Inside (place (R:=S) m) ↔ Within m := by
  unfold Inside
  rw [placed_energy]
  exact whole_order _ 33500

/-- A lower reading, without making a decision about the sign of a scalar. -/
noncomputable def Lower (a : Nat) (r : R) := whole a ≤ r ∨ whole a ≤ -r

noncomputable def Observes (m : Vec Nat) (v : Vec R) :=
  Lower m.x v.x ∧ Lower m.y v.y ∧ Lower m.z (v.z-56)

theorem lower_sq {a : Nat} {r : R} (h : Lower a r) :
    whole a * whole a ≤ r*r := by
  have grow : ∀ s : R, whole a ≤ s → whole a * whole a ≤ s*s := by
    intro s le
    have nonneg := lift_nn (transLe (leZero (whole_nn a)) le)
    exact transLe (mul_right le (whole_nn a)) (scaleLe nonneg le)
  cases h with
  | inl t => exact grow r t
  | inr t =>
    have e : (-r)*(-r)=r*r := identity (atD (0:R) [r])
      ((-(.var 0 : Expr))*(-(.var 0 : Expr)))
      ((.var 0 : Expr)*(.var 0 : Expr)) rfl
    have k := grow (-r) t
    rw [e] at k
    exact k

theorem read_le_energy {m : Vec Nat} {v : Vec R} (h : Observes m v) :
    whole (level m) ≤ energy 10 28 v := by
  rw [read_energy]
  unfold energy
  rw [center]
  exact plusLe (plusLe (scaleLe (nnInt 28) (lower_sq h.1))
    (scaleLe (nnInt 10) (lower_sq h.2.1))) (scaleLe (nnInt 10) (lower_sq h.2.2))

theorem observed_within {m : Vec Nat} {v : Vec R} (h : Observes m v) (hv : Inside v) :
    Within m := (whole_order (R:=R) _ 33500).mp (transLe (read_le_energy h) hv)

theorem observed_self (S : Type u) [Ring S] [Signs S] (m : Vec Nat) :
    Observes m (place (R:=S) m) := by
  refine ⟨Or.inl (leSelf _),Or.inl (leSelf _),Or.inl ?_⟩
  change whole (R:=S) m.z ≤ 56+whole m.z-56
  rw [show (56:S)+whole m.z-56 = whole m.z from identity (atD (0:S) [whole m.z])
      (56+(.var 0 : Expr)-56)
      ((.var 0 : Expr)) rfl]
  exact leSelf _

theorem zero_lower (v : R) : Lower 0 v := by
  cases Signs.sign v with
  | inl h => exact Or.inl (leZero h)
  | inr h => exact Or.inr (leZero h)

theorem zero_observed (v : Vec R) : Observes ⟨0,0,0⟩ v :=
  ⟨zero_lower _,zero_lower _,zero_lower _⟩

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

/-- The mathematical specification refers only to the recurrence on scalars
and the measured points. We derive the bound on finite schedules. -/
noncomputable def Certified [Signs R] [Division R] (b : R)
    (o : Nat → Vec Nat) (q : Nat → Nat) (n : Nat) :=
  Stable b q n ∧ ∀ i, i ≤ n → Inside (place (R:=R) (o i))

def legalTest (q : Nat → Nat) : (n : Nat) → Decidable (Legal q n)
  | 0 => isTrue (legal_zero q)
  | n+1 =>
    match legalTest q n with
    | isFalse h => isFalse (fun t => h ((legal_succ q n).mp t).1)
    | isTrue h =>
      if ok : 38472 ≤ q n then isTrue ((legal_succ q n).mpr ⟨h,ok⟩)
      else isFalse (fun t => ok ((legal_succ q n).mp t).2)

variable [Signs R] [Division R]

theorem certified_iff {b : R} (hb : 3*b=8)
    (o : Nat → Vec Nat) (q : Nat → Nat) (n : Nat) :
    Certified b o q n ↔ Legal q n ∧ BoundedReadings o n :=
  ⟨fun h => ⟨(stable_iff hb q n).mp h.1,fun i hi =>
    (inside_place R _).mp (h.2 i hi)⟩,fun h => ⟨(stable_iff hb q n).mpr h.1,
    fun i hi => (inside_place R _).mpr (h.2 i hi)⟩⟩

noncomputable def certTest {b : R} (hb : 3*b=8)
    (o : Nat → Vec Nat) (q : Nat → Nat) (n : Nat) : Decidable (Certified b o q n) :=
  match legalTest q n with
  | isFalse bad => isFalse (fun h => bad ((certified_iff hb o q n).mp h).1)
  | isTrue good =>
    if low : peak o n ≤ 33500 then
      isTrue ((certified_iff hb o q n).mpr ⟨good,(peak_within o n).mp low⟩)
    else
      isFalse (fun h => low ((peak_within o n).mpr ((certified_iff hb o q n).mp h).2))

/-- The intended value is the unbounded natural maximum on certified prefixes.
Every other prefix, including a zero denominator, must return the alarm. -/
noncomputable def trueAnswer {b : R} (hb : 3*b=8)
    (o : Nat → Vec Nat) (q : Nat → Nat) (n : Nat) : Nat :=
  @ite Nat (Certified b o q n) (certTest hb o q n) (peak o n) 33501

theorem answer_good {b : R} (hb : 3*b=8) {o : Nat → Vec Nat} {q : Nat → Nat}
    {n : Nat} (ok : Certified b o q n) : trueAnswer hb o q n = peak o n :=
  @iteTrue Nat _ (certTest hb o q n) ok _ _

theorem answer_bad {b : R} (hb : 3*b=8) {o : Nat → Vec Nat} {q : Nat → Nat}
    {n : Nat} (bad : ¬ Certified b o q n) : trueAnswer hb o q n = 33501 :=
  @iteFalse Nat _ (certTest hb o q n) bad _ _

theorem true_answer_iff {b : R} (hb : 3*b=8)
    (o : Nat → Vec Nat) (q : Nat → Nat) (n : Nat) :
    trueAnswer hb o q n = peak o n ↔ Certified b o q n := by
  constructor
  · intro e
    cases certTest hb o q n with
    | isTrue ok => exact ok
    | isFalse bad => exact (alarm_distinct o n ((answer_bad hb bad).symm.trans e)).elim
  · exact answer_good hb

theorem true_alarm_iff {b : R} (hb : 3*b=8)
    (o : Nat → Vec Nat) (q : Nat → Nat) (n : Nat) :
    trueAnswer hb o q n = 33501 ↔ ¬Certified b o q n :=
  ⟨fun e good => alarm_distinct o n (e.symm.trans (answer_good hb good)),answer_bad hb⟩

open Meter
variable {W : Type} [Meter W]

/-- Every input, including a faulty observation or denominator. This uses
the invariant for every restart and the boundary witness via certified_iff. -/
theorem every_word {b : R} (hb : 3*b=8) (o : Nat → Vec W) (q : Nat → W) (n : Nat) :
    val (runWord o q n) = trueAnswer hb (measures o) (numbers q) n := by
  have law := certified_iff hb (measures o) (numbers q) n
  cases run_decides o q n with
  | inl ok =>
    exact ok.2.2.trans (answer_good hb (law.mpr ⟨ok.1,ok.2.1⟩)).symm
  | inr bad =>
    exact bad.2.trans (answer_bad hb (fun h => bad.1 (law.mp h))).symm

theorem exact_iff_certified {b : R} (hb : 3*b=8) (o : Nat → Vec W) (q : Nat → W) (n : Nat) :
    val (runWord o q n) = peak (measures o) n ↔ Certified b (measures o) (numbers q) n := by
  rw [every_word hb]
  exact true_answer_iff hb _ _ _

theorem alarm_iff {b : R} (hb : 3*b=8) (o : Nat → Vec W) (q : Nat → W) (n : Nat) :
    val (runWord o q n) = 33501 ↔ ¬Certified b (measures o) (numbers q) n := by
  rw [every_word hb]
  exact true_alarm_iff hb _ _ _

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

open Meter
variable {W : Type} [Meter W]

def blank (W : Type) [Meter W] (_ : Nat) : Vec W := ⟨word 0,word 0,word 0⟩

theorem blank_value (W : Type) [Meter W] (i : Nat) : measures (blank W) i = ⟨0,0,0⟩ := by
  change Vec.mk (val (word 0 : W)) (val (word 0 : W)) (val (word 0 : W)) = _
  rw [fits_number W (Nat.zero_le _)]

theorem blank_peak (W : Type) [Meter W] (n : Nat) : peak (measures (blank W)) n = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (peak_le _ _ _).mpr
  intro i _
  rw [blank_value]
  exact Nat.le_refl 0

variable [Signs R] [Division R]

noncomputable def Follows (o : Nat → Vec W) (u : Nat → Vec R) (n : Nat) :=
  ∀ i, i ≤ n → Observes (measures o i) (u i)

theorem from_observations {b : R} (hb : 3*b=8)
    (o : Nat → Vec W) (q : Nat → W) (n : Nat) (u : Nat → Vec R)
    (bound : ∀ i, i ≤ n → Inside (u i)) (seen : Follows o u n) :
    val (runWord o q n) = peak (measures o) n ↔ Stable b (numbers q) n := by
  constructor
  · intro h
    exact ((exact_iff_certified hb o q n).mp h).1
  · intro safe
    exact (exact_iff_certified hb o q n).mpr ⟨safe, fun i hi =>
      (inside_place R _).mpr (observed_within (seen i hi) (bound i hi))⟩

/-- On an actual Euler trajectory only the initial condition, the schedule,
and the relation between measurements and states have to be supplied. -/
theorem physical_peak {b : R} (hb : 3*b=8)
    (o : Nat → Vec W) (q : Nat → W) (n : Nat) (u : Vec R) (start : Inside u)
    (seen : Follows o (trace b (numbers q) 0 u) n) :
    val (runWord o q n) = peak (measures o) n ↔ Stable b (numbers q) n := by
  constructor
  · intro h
    exact ((exact_iff_certified hb o q n).mp h).1
  · intro safe
    have stays : ∀ i, i ≤ n → Inside (trace b (numbers q) 0 u i) := by
      intro i hi
      apply safe.2 0 i _ u start
      rw [Nat.zero_add]
      exact hi
    exact (from_observations hb o q n _ stays seen).mpr safe

theorem observed_run {b : R} (hb : 3*b=8)
    (o : Nat → Vec W) (q : Nat → W) (n : Nat) (u : Vec R) (start : Inside u)
    (seen : Follows o (trace b (numbers q) 0 u) n) (ok : Legal (numbers q) n) :
    (∀ i, i ≤ n → Inside (trace b (numbers q) 0 u i)) ∧
    val (runWord o q n) = peak (measures o) n ∧ peak (measures o) n ≤ 33500 := by
  have stable := (stable_iff hb _ _).mpr ok
  have eq := (physical_peak hb o q n u start seen).mpr stable
  have cert := (exact_iff_certified hb o q n).mp eq
  refine ⟨fun i hi => stable.2 0 i ?_ u start, eq,
    (peak_within _ _).mpr ((certified_iff hb _ _ _).mp cert).2⟩
  rw [Nat.zero_add]; exact hi

theorem zero_run {b : R} (hb : 3*b=8) (q : Nat → W) (n : Nat) :
    val (runWord (blank W) q n) = 0 ↔ Stable b (numbers q) n := by
  have iff := exact_iff_certified hb (blank W) q n
  rw [blank_peak] at iff
  constructor
  · intro t; exact (iff.mp t).1
  · intro stable
    apply iff.mpr
    refine ⟨stable,fun i _ => (inside_place R _).mpr ?_⟩
    rw [blank_value]
    exact Nat.zero_le _

/-- Necessity applies to a schedule certified for every restart state.
A particular trajectory can stay inside for a schedule that fails this test. -/
theorem stability_iff_all_observers {b : R} (hb : 3*b=8)
    (q : Nat → W) (n : Nat) :
    Stable b (numbers q) n ↔
      ∀ u : Vec R, Inside u → ∀ o : Nat → Vec W,
        Follows o (trace b (numbers q) 0 u) n →
        val (runWord o q n) = peak (measures o) n := by
  constructor
  · intro stable u hu o seen
    exact (physical_peak hb o q n u hu seen).mpr stable
  · intro every
    let u : Vec R := place ⟨0,0,0⟩
    have hu : Inside u := (inside_place R _).mpr (Nat.zero_le _)
    have seen : Follows (blank W) (trace b (numbers q) 0 u) n := by
      intro i _
      rw [blank_value]
      exact zero_observed _
    exact (zero_run hb q n).mp ((every u hu _ seen).trans (blank_peak W n))

theorem all_times {b : R} (hb : 3*b=8)
    (q : Nat → W) (o : Nat → Vec W) (u : Vec R) (hu : Inside u)
    (seen : ∀ i, Observes (measures o i) (trace b (numbers q) 0 u i)) :
    (∀ n, val (runWord o q n) = peak (measures o) n) ↔
      ∀ i, 38472 ≤ val (q i) := by
  have each := fun n => physical_peak hb o q n u hu (fun i _ => seen i)
  exact ⟨fun h => (all_intervals hb (numbers q)).mp (fun n => (each n).mp (h n)),
    fun h n => (each n).mpr ((all_intervals hb (numbers q)).mpr h n)⟩

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

open Meter
variable {W : Type} [Meter W]

/-- Observation-only use of the same kernel. The fixed legal code leaves
the sampling times entirely free. It never advances a continuous solution. -/
def measureRun (o : Nat → Vec W) (n : Nat) : W := runWord o (fun _ => word 38472) n

theorem measure_iff (o : Nat → Vec W) (n : Nat) :
    val (measureRun o n) = peak (measures o) n ↔ BoundedReadings (measures o) n := by
  let q : Nat → W := fun _ => word 38472
  have ok : Legal (numbers q) n := fun _ _ =>
    Nat.le_of_eq (fits_number W (Nat.le_refl 38472)).symm
  cases run_decides o q n with
  | inl yes => exact ⟨fun _ => yes.2.1,fun _ => yes.2.2⟩
  | inr no =>
    exact ⟨fun h => (alarm_distinct _ _ (no.2.symm.trans h)).elim,
      fun h => (no.1 ⟨ok,h⟩).elim⟩

variable [Signs R]

theorem measured_curve (o : Nat → Vec W) (n : Nat) (u : Nat → Vec R)
    (bound : ∀ i, i ≤ n → Inside (u i)) (seen : Follows o u n) :
    val (measureRun o n) = peak (measures o) n ∧ peak (measures o) n ≤ 33500 := by
  have valid : BoundedReadings (measures o) n :=
    fun i hi => observed_within (seen i hi) (bound i hi)
  exact ⟨(measure_iff o n).mpr valid, (peak_within _ _).mpr valid⟩

/-- All sample times from an actual solution of the original coordinate equations.
Both the elapsed-time entrance test and the observations use the same path u. -/
theorem observed_absorption (d : Calculus R) (b : R) (hb : 3*b=8) (u : R → Vec R)
    (ode : CoordinateDerivative d u (fun t => field 10 28 b (u t))) (a : R)
    (t : Nat → R) (o : Nat → Vec W)
    (after : ∀ i, a < t i)
    (elapsed : ∀ i, energy 10 28 (u a) ≤ 33500+(t i-a))
    (seen : ∀ i, Observes (measures o i) (u (t i))) (n : Nat) :
    val (measureRun o n) = peak (measures o) n ∧ peak (measures o) n ≤ 33500 :=
  measured_curve o n (fun i => u (t i)) (fun i _ =>
    (global_ellipsoid d b hb u ode a (t i) (after i)).1 (elapsed i)) (fun i _ => seen i)

/-- The invariant part requires no extra division operation on the scalar ring. -/
theorem observed_trajectory (d : Calculus R) (b : R) (hb : 3*b=8) (u : R → Vec R)
    (ode : CoordinateDerivative d u (fun t => field 10 28 b (u t))) (a : R)
    (start : energy 10 28 (u a) ≤ 33500) (t : Nat → R) (o : Nat → Vec W)
    (after : ∀ i, a ≤ t i)
    (seen : ∀ i, Observes (measures o i) (u (t i))) (n : Nat) :
    val (measureRun o n) = peak (measures o) n ∧ peak (measures o) n ≤ 33500 :=
  measured_curve o n (fun i => u (t i)) (fun i _ =>
    forward_trapping (lorenz_energy_path d b hb u ode) a (t i) (after i) start)
    (fun i _ => seen i)

/-- Coarse lower observations alone do not characterize the original position. -/
theorem coarse_readings (S : Type u) [Ring S] [Signs S] :
    ∃ v : Vec S, ¬Inside v ∧ Observes ⟨0,0,0⟩ v ∧ Within ⟨0,0,0⟩ := by
  refine ⟨place ⟨35,0,0⟩, ?_, zero_observed _, Nat.zero_le _⟩
  intro inside
  have high : 34300 ≤ 33500 := (inside_place S _).mp inside
  exact absurd high (by decide)

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

instance meter16 : Meter UInt16 where
  size := 65536
  fits := by decide
  val := UInt16.toNat
  small := UInt16.toNat_lt
  word := UInt16.ofNat
  number := fun _ => rfl
  plus := fun a b => a + b
  times := fun a b => a * b
  sum := fun _ _ => rfl
  prod := fun _ _ => rfl
  below := fun a b => a < b
  test := fun a b => inferInstanceAs (Decidable (a < b))
  order := fun _ _ => Iff.rfl

instance meter32 : Meter UInt32 where
  size := 4294967296
  fits := by decide
  val := UInt32.toNat
  small := UInt32.toNat_lt
  word := UInt32.ofNat
  number := fun _ => rfl
  plus := fun a b => a + b
  times := fun a b => a * b
  sum := fun _ _ => rfl
  prod := fun _ _ => rfl
  below := fun a b => a < b
  test := fun a b => inferInstanceAs (Decidable (a < b))
  order := fun _ _ => Iff.rfl

instance meter64 : Meter UInt64 where
  size := 18446744073709551616
  fits := by decide
  val := UInt64.toNat
  small := UInt64.toNat_lt
  word := UInt64.ofNat
  number := fun _ => rfl
  plus := fun a b => a + b
  times := fun a b => a * b
  sum := fun _ _ => rfl
  prod := fun _ _ => rfl
  below := fun a b => a < b
  test := fun a b => inferInstanceAs (Decidable (a < b))
  order := fun _ _ => Iff.rfl

def sample16 (x y z : UInt16) : UInt16 :=
  if 34 < x then 33501 else
  if 57 < y then 33501 else
  if 57 < z then 33501 else
    let h := 14 * x * x + 5 * y * y + 5 * z * z
    if 16750 < h then 33501 else h + h

def step16 (old q x y z : UInt16) : UInt16 :=
  if q < 38472 then 33501 else
  if 33500 < old then 33501 else
    let v := sample16 x y z
    if old < v then v else old

def sample32 (x y z : UInt32) : UInt32 :=
  if 34 < x then 33501 else
  if 57 < y then 33501 else
  if 57 < z then 33501 else
    let h := 14 * x * x + 5 * y * y + 5 * z * z
    if 16750 < h then 33501 else h + h

def step32 (old q x y z : UInt32) : UInt32 :=
  if q < 38472 then 33501 else
  if 33500 < old then 33501 else
    let v := sample32 x y z
    if old < v then v else old

def sample64 (x y z : UInt64) : UInt64 :=
  if 34 < x then 33501 else
  if 57 < y then 33501 else
  if 57 < z then 33501 else
    let h := 14 * x * x + 5 * y * y + 5 * z * z
    if 16750 < h then 33501 else h + h

def step64 (old q x y z : UInt64) : UInt64 :=
  if q < 38472 then 33501 else
  if 33500 < old then 33501 else
    let v := sample64 x y z
    if old < v then v else old

theorem sample16_link (x y z : UInt16) :
    sample16 x y z = sampleWord x y z := rfl

theorem step16_link (old q x y z : UInt16) :
    step16 old q x y z = stepWord old q x y z := rfl

def run16 (o : Nat → Vec UInt16) (q : Nat → UInt16) : Nat → UInt16
  | 0 => sample16 (o 0).x (o 0).y (o 0).z
  | n+1 => step16 (run16 o q n) (q n) (o (n+1)).x (o (n+1)).y (o (n+1)).z

theorem run16_link (o : Nat → Vec UInt16) (q : Nat → UInt16) (n : Nat) :
    run16 o q n = runWord o q n := by
  induction n with
  | zero => exact sample16_link _ _ _
  | succ n ih =>
    rw [run16,step16_link,ih]
    rfl

theorem sample32_link (x y z : UInt32) :
    sample32 x y z = sampleWord x y z := rfl

theorem step32_link (old q x y z : UInt32) :
    step32 old q x y z = stepWord old q x y z := rfl

def run32 (o : Nat → Vec UInt32) (q : Nat → UInt32) : Nat → UInt32
  | 0 => sample32 (o 0).x (o 0).y (o 0).z
  | n+1 => step32 (run32 o q n) (q n) (o (n+1)).x (o (n+1)).y (o (n+1)).z

theorem run32_link (o : Nat → Vec UInt32) (q : Nat → UInt32) (n : Nat) :
    run32 o q n = runWord o q n := by
  induction n with
  | zero => exact sample32_link _ _ _
  | succ n ih =>
    rw [run32,step32_link,ih]
    rfl

theorem sample64_link (x y z : UInt64) :
    sample64 x y z = sampleWord x y z := rfl

theorem step64_link (old q x y z : UInt64) :
    step64 old q x y z = stepWord old q x y z := rfl

def run64 (o : Nat → Vec UInt64) (q : Nat → UInt64) : Nat → UInt64
  | 0 => sample64 (o 0).x (o 0).y (o 0).z
  | n+1 => step64 (run64 o q n) (q n) (o (n+1)).x (o (n+1)).y (o (n+1)).z

theorem run64_link (o : Nat → Vec UInt64) (q : Nat → UInt64) (n : Nat) :
    run64 o q n = runWord o q n := by
  induction n with
  | zero => exact sample64_link _ _ _
  | succ n ih =>
    rw [run64,step64_link,ih]
    rfl

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

/-- Exact primitive for a processor whose native product has 32 bits.
Only its implementation changes. Both factors are tested before narrowing. -/
def shortProduct (a b : UInt64) : UInt64 :=
  if 65535 < a then a*b else
  if 65535 < b then a*b else
    (a.toUInt32*b.toUInt32).toUInt64

theorem product_small {a b : UInt64} (h : a.toNat ≤ 65535) (k : b.toNat ≤ 65535) :
    (a.toUInt32*b.toUInt32).toUInt64 = a*b := by
  apply UInt64.toNat_inj.mp
  change (a.toNat % 4294967296)*(b.toNat % 4294967296) % 4294967296 =
    (a.toNat*b.toNat) % 18446744073709551616
  have ha : a.toNat < 4294967296 := Nat.lt_of_le_of_lt h (by decide)
  have hb : b.toNat < 4294967296 := Nat.lt_of_le_of_lt k (by decide)
  have xy : a.toNat*b.toNat < 4294967296 := Nat.lt_of_le_of_lt (Nat.mul_le_mul h k) (by decide)
  have big : a.toNat*b.toNat < 18446744073709551616 := Nat.lt_trans xy (by decide)
  rw [modSmall ha,modSmall hb,modSmall xy,modSmall big]

theorem shortProduct_correct (a b : UInt64) : shortProduct a b = a*b := by
  unfold shortProduct
  cases (inferInstance : Decidable ((65535:UInt64) < a)) with
  | isTrue more => exact iteTrue more _ _
  | isFalse le =>
    rw [iteFalse le]
    cases (inferInstance : Decidable ((65535:UInt64) < b)) with
    | isTrue more => exact iteTrue more _ _
    | isFalse right =>
      rw [iteFalse right]
      exact product_small (Nat.le_of_not_lt le) (Nat.le_of_not_lt right)

/-- A guard on coordinates alone cannot justify testing a wrapped sum. -/
def unchecked16 (x y z : UInt16) := 28*x*x + 10*y*y + 10*z*z

theorem overflow_example :
    triple 34 57 57 = 97348 ∧ (unchecked16 34 57 57).toNat = 31812 ∧
    (unchecked16 34 57 57).toNat ≤ 33500 ∧ (sample16 34 57 57).toNat = 33501 :=
  ⟨rfl,rfl,by decide,rfl⟩

theorem word_edges :
    sample16 25 40 0 = 33500 ∧ step16 0 38472 25 40 0 = 33500 ∧
    step16 0 38471 25 40 0 = 33501 ∧ step16 33501 38472 0 0 0 = 33501 ∧
    sample16 6 1 57 = 33501 ∧ sample32 6 0 57 = 33498 ∧
    sample64 18446744073709551615 0 0 = 33501 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

/-- An alarm at time i tests reading i and, if i is positive, step i-1. -/
def Fault (o : Nat → Vec Nat) (q : Nat → Nat) (i : Nat) :=
  33500 < level (o i) ∨ ∃ j, i=j+1 ∧ q j < 38472

def Clean (o : Nat → Vec Nat) (q : Nat → Nat) (n : Nat) :=
  Legal q n ∧ BoundedReadings o n

theorem clean_prefix {o : Nat → Vec Nat} {q : Nat → Nat} {i n : Nat}
    (ok : Clean o q n) (le : i ≤ n) : Clean o q i :=
  ⟨fun j lt => ok.1 j (Nat.lt_of_lt_of_le lt le),
    fun j t => ok.2 j (Nat.le_trans t le)⟩

theorem fault_defeats {o : Nat → Vec Nat} {q : Nat → Nat} {i n : Nat}
    (fault : Fault o q i) (le : i ≤ n) : ¬Clean o q n := by
  intro clean
  cases fault with
  | inl bad => exact Nat.not_lt_of_ge (clean.2 i le) bad
  | inr step =>
    obtain ⟨j,eq,bad⟩ := step
    rw [eq] at le
    exact Nat.not_lt_of_ge (clean.1 j le) bad

theorem first_fault (o : Nat → Vec Nat) (q : Nat → Nat) (n : Nat) :
    Clean o q n ∨ ∃ i, i ≤ n ∧ Fault o q i ∧ ∀ j, j < i → Clean o q j := by
  induction n with
  | zero =>
    cases Nat.lt_or_ge 33500 (level (o 0)) with
    | inl bad =>
      exact Or.inr ⟨0,Nat.le_refl _,Or.inl bad,fun _ e => (Nat.not_lt_zero _ e).elim⟩
    | inr ok =>
      exact Or.inl ⟨legal_zero _,(peak_within o 0).mp ok⟩
  | succ n ih =>
    cases ih with
    | inr old =>
      obtain ⟨i,le,err,prior⟩ := old
      exact Or.inr ⟨i,Nat.le_succ_of_le le,err,prior⟩
    | inl prior =>
      have before : ∀ j, j < n+1 → Clean o q j :=
        fun _ h => clean_prefix prior (Nat.le_of_lt_succ h)
      cases Nat.lt_or_ge 33500 (level (o (n+1))) with
      | inl bad => exact Or.inr ⟨n+1,Nat.le_refl _,Or.inl bad,before⟩
      | inr low =>
        cases Nat.lt_or_ge (q n) 38472 with
        | inl bad => exact Or.inr ⟨n+1,Nat.le_refl _,Or.inr ⟨n,rfl,bad⟩,before⟩
        | inr step =>
          have old := (peak_within o n).mpr prior.2
          have high : peak o (n+1) ≤ 33500 := (upper_le _ _ _).mpr ⟨old,low⟩
          exact Or.inl ⟨(legal_succ q n).mpr ⟨prior.1,step⟩,(peak_within _ _).mp high⟩

variable [Signs R] [Division R]

/-- Three possible causes. The last is witnessed by a fixed restart state,
without knowing the scalar trajectory of the requesting system. -/
noncomputable def Reason (b : R) (o : Nat → Vec Nat) (q : Nat → Nat) (i : Nat) :=
  ¬Inside (place (R:=R) (o i)) ∨
    ∃ j, i=j+1 ∧ (q j=0 ∨
      (0 < q j ∧
        let w := witnessPoint (reciprocal (R:=R) 181976)
        Inside w ∧ ¬Inside (trace b q j w 1)))

theorem reason_of_fault {b : R} (hb : 3*b=8)
    {o : Nat → Vec Nat} {q : Nat → Nat} {i : Nat} (bad : Fault o q i) :
    Reason b o q i := by
  cases bad with
  | inl high =>
    exact Or.inl (fun h => Nat.not_lt_of_ge ((inside_place R _).mp h) high)
  | inr step =>
    obtain ⟨j,e,low⟩ := step
    refine Or.inr ⟨j,e,?_⟩
    cases Nat.lt_or_ge 0 (q j) with
    | inl pos => exact Or.inr ⟨pos,local_failure hb q j pos low⟩
    | inr h => exact Or.inl (Nat.eq_zero_of_le_zero h)

theorem fault_of_reason {b : R} (hb : 3*b=8)
    {o : Nat → Vec Nat} {q : Nat → Nat} {i : Nat} (bad : Reason b o q i) :
    Fault o q i := by
  cases bad with
  | inl out => exact Or.inl (Nat.lt_of_not_ge (fun h => out ((inside_place R _).mpr h)))
  | inr step =>
    obtain ⟨j,e,err⟩ := step
    refine Or.inr ⟨j,e,?_⟩
    cases err with
    | inl zero => rw [zero]; decide
    | inr fail =>
      apply Nat.lt_of_not_ge
      intro ok
      have step := (standard_criterion hb (reciprocal_eq (R:=R) fail.1)).mpr ok
      exact fail.2.2 (step _ fail.2.1)

open Meter
variable {W : Type} [Meter W]

theorem alarm_cause {b : R} (hb : 3*b=8) (o : Nat → Vec W) (q : Nat → W) (n : Nat) :
    val (runWord o q n) = 33501 ↔
      ∃ i, i ≤ n ∧ Reason b (measures o) (numbers q) i ∧
        (∀ j, j < i → val (runWord o q j) = peak (measures o) j) ∧
        (∀ j, i ≤ j → val (runWord o q j) = 33501) := by
  constructor
  · intro alarm
    cases first_fault (measures o) (numbers q) n with
    | inl ok =>
      exact ((alarm_iff hb o q n).mp alarm ((certified_iff hb _ _ _).mpr ok)).elim
    | inr fault =>
      obtain ⟨i,le,err,earlier⟩ := fault
      refine ⟨i,le,reason_of_fault hb err,?_,?_⟩
      · intro j lt
        exact (exact_iff_certified hb o q j).mpr ((certified_iff hb _ _ _).mpr (earlier j lt))
      · intro j after
        exact (alarm_iff hb o q j).mpr
          (fun h => fault_defeats err after ((certified_iff hb _ _ _).mp h))
  · rintro ⟨i,le,_,_,after⟩
    exact after n le

theorem alarm_iff_reason {b : R} (hb : 3*b=8)
    (o : Nat → Vec W) (q : Nat → W) (n : Nat) :
    val (runWord o q n) = 33501 ↔ ∃ i, i ≤ n ∧ Reason b (measures o) (numbers q) i := by
  constructor
  · intro alarm
    obtain ⟨i,le,err,_⟩ := (alarm_cause hb o q n).mp alarm
    exact ⟨i,le,err⟩
  · rintro ⟨i,le,err⟩
    exact (alarm_iff hb o q n).mpr
      (fun h => fault_defeats (fault_of_reason hb err) le ((certified_iff hb _ _ _).mp h))

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

variable [Signs R] [Division R]

theorem machine16 {b : R} (hb : 3*b=8)
    (o : Nat → Vec UInt16) (q : Nat → UInt16) (n : Nat) :
    (run16 o q n).toNat = trueAnswer hb (measures o) (numbers q) n ∧
    ((run16 o q n).toNat = peak (measures o) n ↔ Certified b (measures o) (numbers q) n) ∧
    ((run16 o q n).toNat = 33501 ↔ ∃ i, i ≤ n ∧ Reason b (measures o) (numbers q) i) := by
  rw [run16_link]
  exact ⟨every_word hb o q n,exact_iff_certified hb o q n,alarm_iff_reason hb o q n⟩

theorem actual16 {b : R} (hb : 3*b=8)
    (o : Nat → Vec UInt16) (q : Nat → UInt16) (u : Vec R) (hu : Inside u)
    (seen : ∀ i, Observes (measures o i) (trace b (numbers q) 0 u i)) :
    (∀ n, (run16 o q n).toNat = peak (measures o) n) ↔
      ∀ i, 38472 ≤ (q i).toNat := by
  have eq := all_times hb q o u hu seen
  exact ⟨fun h => eq.mp (fun n => by have t := h n; rw [run16_link] at t; exact t),
    fun h n => by rw [run16_link]; exact eq.mpr h n⟩

theorem machine32 {b : R} (hb : 3*b=8)
    (o : Nat → Vec UInt32) (q : Nat → UInt32) (n : Nat) :
    (run32 o q n).toNat = trueAnswer hb (measures o) (numbers q) n ∧
    ((run32 o q n).toNat = peak (measures o) n ↔ Certified b (measures o) (numbers q) n) ∧
    ((run32 o q n).toNat = 33501 ↔ ∃ i, i ≤ n ∧ Reason b (measures o) (numbers q) i) := by
  rw [run32_link]
  exact ⟨every_word hb o q n,exact_iff_certified hb o q n,alarm_iff_reason hb o q n⟩

theorem actual32 {b : R} (hb : 3*b=8)
    (o : Nat → Vec UInt32) (q : Nat → UInt32) (u : Vec R) (hu : Inside u)
    (seen : ∀ i, Observes (measures o i) (trace b (numbers q) 0 u i)) :
    (∀ n, (run32 o q n).toNat = peak (measures o) n) ↔
      ∀ i, 38472 ≤ (q i).toNat := by
  have eq := all_times hb q o u hu seen
  exact ⟨fun h => eq.mp (fun n => by have t := h n; rw [run32_link] at t; exact t),
    fun h n => by rw [run32_link]; exact eq.mpr h n⟩

theorem machine64 {b : R} (hb : 3*b=8)
    (o : Nat → Vec UInt64) (q : Nat → UInt64) (n : Nat) :
    (run64 o q n).toNat = trueAnswer hb (measures o) (numbers q) n ∧
    ((run64 o q n).toNat = peak (measures o) n ↔ Certified b (measures o) (numbers q) n) ∧
    ((run64 o q n).toNat = 33501 ↔ ∃ i, i ≤ n ∧ Reason b (measures o) (numbers q) i) := by
  rw [run64_link]
  exact ⟨every_word hb o q n,exact_iff_certified hb o q n,alarm_iff_reason hb o q n⟩

theorem actual64 {b : R} (hb : 3*b=8)
    (o : Nat → Vec UInt64) (q : Nat → UInt64) (u : Vec R) (hu : Inside u)
    (seen : ∀ i, Observes (measures o i) (trace b (numbers q) 0 u i)) :
    (∀ n, (run64 o q n).toNat = peak (measures o) n) ↔
      ∀ i, 38472 ≤ (q i).toNat := by
  have eq := all_times hb q o u hu seen
  exact ⟨fun h => eq.mp (fun n => by have t := h n; rw [run64_link] at t; exact t),
    fun h n => by rw [run64_link]; exact eq.mpr h n⟩

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

variable [Signs R]

/-- Integer parts of absolute displacements. The upper endpoint is excluded. -/
noncomputable def Bin (a : Nat) (r : R) :=
  (whole a ≤ r ∧ r < whole (a+1)) ∨ (whole a ≤ -r ∧ -r < whole (a+1))

noncomputable def Calibrated (m : Vec Nat) (v : Vec R) :=
  Bin m.x v.x ∧ Bin m.y v.y ∧ Bin m.z (v.z-56)

theorem bin_lower {a : Nat} {r : R} (h : Bin a r) : Lower a r :=
  h.elim (fun t => Or.inl t.1) (fun t => Or.inr t.1)

theorem calibrated_observes {m : Vec Nat} {v : Vec R} (h : Calibrated m v) : Observes m v :=
  ⟨bin_lower h.1,bin_lower h.2.1,bin_lower h.2.2⟩

theorem bin_or_over (m : Nat) (r : R) :
    (∃ i : Nat, Bin i r) ∨ Lower m r := by
  induction m with
  | zero => exact Or.inr (zero_lower r)
  | succ a ih =>
    cases ih with
    | inl ok => exact Or.inl ok
    | inr high =>
      cases high with
      | inl h =>
        cases splitOrder r (whole (a+1)) with
        | inl lt => exact Or.inl ⟨a,Or.inl ⟨h,lt⟩⟩
        | inr ge => exact Or.inr (Or.inl ge)
      | inr h =>
        cases splitOrder (-r) (whole (a+1)) with
        | inl lt => exact Or.inl ⟨a,Or.inr ⟨h,lt⟩⟩
        | inr ge => exact Or.inr (Or.inr ge)

theorem bin_square {a : Nat} {r : R} (h : Bin a r) :
    r*r < whole (a+1) * whole (a+1) := by
  have grow : ∀ t : R, whole a ≤ t → t < whole (a+1) →
      t*t < whole (a+1) * whole (a+1) := by
    intro t lower upper
    let s : R := whole (a+1)
    have ht := lift_nn (transLe (leZero (whole_nn a)) lower)
    have p : Signs.pos s := whole_pos (Nat.succ_pos a)
    show Signs.pos (s*s-t*t)
    rw [show s*s-t*t=(s-t)*(s+t) from identity (atD (0:R) [s,t])
      ((.var 0 : Expr)*(.var 0 : Expr)-(.var 1 : Expr)*(.var 1 : Expr))
      (((.var 0 : Expr)-(.var 1 : Expr))*((.var 0 : Expr)+(.var 1 : Expr))) rfl]
    exact Signs.times upper (Signs.plus p ht)
  cases h with
  | inl t => exact grow r t.1 t.2
  | inr t =>
    have e : (-r)*(-r)=r*r := identity (atD (0:R) [r])
      ((-(.var 0 : Expr))*(-(.var 0 : Expr)))
      ((.var 0 : Expr)*(.var 0 : Expr)) rfl
    have le := grow (-r) t.1 t.2
    rw [e] at le
    exact le

theorem bin_unique {a b : Nat} {r : R} (h : Bin a r) (g : Bin b r) : a = b := by
  have le : ∀ i j, Bin i r → Bin j r → i ≤ j := by
    intro i j hi hj
    cases Nat.lt_or_ge j i with
    | inr k => exact k
    | inl k =>
      have t := (whole_order (R:=R) _ _).mpr k
      have e := transLe (mul_right t (whole_nn _)) (scaleLe (whole_nn _) t)
      exact (both_impossible (bin_square hj) (transLe e (lower_sq (bin_lower hi)))).elim
  exact Nat.le_antisymm (le a b h g) (le b a g h)

theorem calibrated_unique {m m' : Vec Nat} {v : Vec R}
    (h : Calibrated m v) (g : Calibrated m' v) : m = m' := by
  obtain ⟨x,y,z⟩ := m
  obtain ⟨w,t,r⟩ := m'
  have e : x = w := bin_unique h.1 g.1
  have f : y = t := bin_unique h.2.1 g.2.1
  have a : z = r := bin_unique h.2.2 g.2.2
  rw [e,f,a]

theorem calibrated_exists {v : Vec R} (inside : Inside v) : ∃ m : Vec Nat, Calibrated m v := by
  cases bin_or_over 35 v.x with
  | inr over =>
    have bad : Within ⟨35,0,0⟩ := observed_within ⟨over,zero_lower _,zero_lower _⟩ inside
    exact absurd (show 34300 ≤ 33500 from bad) (by decide)
  | inl a =>
    cases bin_or_over 58 v.y with
    | inr over =>
      have bad : Within ⟨0,58,0⟩ := observed_within ⟨zero_lower _,over,zero_lower _⟩ inside
      exact absurd (show 33640 ≤ 33500 from bad) (by decide)
    | inl b =>
      cases bin_or_over 58 (v.z-56) with
      | inr over =>
        have bad : Within ⟨0,0,58⟩ := observed_within ⟨zero_lower _,zero_lower _,over⟩ inside
        exact absurd (show 33640 ≤ 33500 from bad) (by decide)
      | inl c =>
        obtain ⟨x,hx⟩ := a
        obtain ⟨y,hy⟩ := b
        obtain ⟨z,hz⟩ := c
        exact ⟨⟨x,y,z⟩,hx,hy,hz⟩

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

def raised (m : Vec Nat) : Vec Nat := ⟨m.x+1,m.y+1,m.z+1⟩

def slope (m : Vec Nat) : Nat := 14*m.x+5*m.y+5*m.z

theorem read_slope (m : Vec Nat) : whole (R:=R) (slope m) =
    14*whole m.x+5*whole m.y+5*whole m.z := by
  unfold slope
  rw [whole_add,whole_add,whole_mul,whole_mul,whole_mul]
  rfl

theorem cell_growth (m : Vec Nat) :
    whole (R:=R) (level (raised m)) = whole (level m) + (4*whole (slope m)+48) := by
  rw [read_energy,read_energy,read_slope]
  unfold raised
  dsimp only
  rw [whole_add,whole_add,whole_add]
  exact identity (atD (0:R) [whole m.x,whole m.y,whole m.z])
      (28*(((.var 0 : Expr)+1)*((.var 0 : Expr)+1))+10*(((.var 1 : Expr)+1)*((.var 1 : Expr)+1))+10*(((.var 2 : Expr)+1)*((.var 2 : Expr)+1)))
      (28*((.var 0 : Expr)*(.var 0 : Expr))+10*((.var 1 : Expr)*(.var 1 : Expr))+10*((.var 2 : Expr)*(.var 2 : Expr))+(4*(14*(.var 0 : Expr)+5*(.var 1 : Expr)+5*(.var 2 : Expr))+48)) rfl

variable [Signs R]

theorem strict_scale {a x y : R} (ha : Signs.pos a) (h : x < y) : a*x < a*y := by
  show Signs.pos (a*y-a*x)
  rw [show a*y-a*x=a*(y-x) from identity (atD (0:R) [a,x,y])
      ((.var 0 : Expr)*(.var 2 : Expr)-(.var 0 : Expr)*(.var 1 : Expr))
      ((.var 0 : Expr)*((.var 2 : Expr)-(.var 1 : Expr))) rfl]
  exact Signs.times ha h

theorem strict_right_add {a b c d : R} (h : a ≤ b) (t : c < d) : a+c < b+d := by
  show Signs.pos (b+d-(a+c))
  rw [show b+d-(a+c)=(d-c)+(b-a) from identity (atD (0:R) [a,b,c,d])
      ((.var 1 : Expr)+(.var 3 : Expr)-((.var 0 : Expr)+(.var 2 : Expr)))
      (((.var 3 : Expr)-(.var 2 : Expr))+((.var 1 : Expr)-(.var 0 : Expr))) rfl]
  exact Signs.plus t h

theorem below_next {m : Vec Nat} {v : Vec R} (h : Calibrated m v) :
    energy 10 28 v < whole (level (raised m)) := by
  rw [read_energy]
  unfold energy
  rw [center]
  exact strict_right_add (plusLe (scaleLe (nnInt 28) (strictLe (bin_square h.1)))
    (scaleLe (nnInt 10) (strictLe (bin_square h.2.1))))
    (strict_scale (Signs.unit 9) (bin_square h.2.2))

/-- The gap between two consecutive integers removes an entire possible slope. -/
theorem lattice_strip (n : Nat) :
    Signs.nn ((whole (R:=R) n-25)*(whole n-26)) := by
  cases Nat.lt_or_ge 25 n with
  | inl hi =>
    exact Signs.mul ((whole_order (R:=R) 25 n).mpr (Nat.le_of_lt hi))
      ((whole_order (R:=R) 26 n).mpr hi)
  | inr lo =>
    let x := whole (R:=R) n
    rw [show (x-25)*(x-26)=(25-x)*(26-x) from identity (atD (0:R) [x])
      (((.var 0 : Expr)-25)*((.var 0 : Expr)-26))
      ((25-(.var 0 : Expr))*(26-(.var 0 : Expr))) rfl]
    exact Signs.mul ((whole_order (R:=R) n 25).mpr lo)
      ((whole_order (R:=R) n 26).mpr (Nat.le_succ_of_le lo))

theorem lattice_bound (m : Vec Nat) :
    102*whole (R:=R) (slope m) ≤ whole (level m) + 31200 := by
  rw [read_energy, read_slope]
  let x := whole (R:=R) m.x
  let y := whole (R:=R) m.y
  let z := whole (R:=R) m.z
  show Signs.nn (28*(x*x)+10*(y*y)+10*(z*z)+31200-102*(14*x+5*y+5*z))
  rw [show 28*(x*x)+10*(y*y)+10*(z*z)+31200-102*(14*x+5*y+5*z) =
      28*((x-25)*(x-26))+10*((y-25)*(y-26))+10*((z-25)*(z-26))
    from identity (atD (0:R) [x,y,z])
      (28*((.var 0 : Expr)*(.var 0 : Expr))+10*((.var 1 : Expr)*(.var 1 : Expr))+10*((.var 2 : Expr)*(.var 2 : Expr))+31200-102*(14*(.var 0 : Expr)+5*(.var 1 : Expr)+5*(.var 2 : Expr)))
      (28*(((.var 0 : Expr)-25)*((.var 0 : Expr)-26))+10*(((.var 1 : Expr)-25)*((.var 1 : Expr)-26))+10*(((.var 2 : Expr)-25)*((.var 2 : Expr)-26))) rfl]
  exact Signs.add (Signs.add (Signs.mul (nnInt 28) (lattice_strip m.x))
    (Signs.mul (nnInt 10) (lattice_strip m.y))) (Signs.mul (nnInt 10) (lattice_strip m.z))

theorem calibrated_gap {v : Vec R} {m : Vec Nat} (h : Calibrated m v) (hv : Inside v) :
    whole (level m) ≤ energy 10 28 v ∧ energy 10 28 v < whole (level m) + 2484 := by
  refine ⟨read_le_energy (calibrated_observes h),?_⟩
  cases Nat.lt_or_ge 609 (slope m) with
  | inr lo =>
    have k := below_next h
    rw [cell_growth] at k
    have le : 4*whole (R:=R) (slope m)+48 ≤ 2484 := by
      rw [show (2484:R) = 4*609+48 from identity (atD (0:R) []) 2484 (4*609+48) rfl]
      exact plusLe (scaleLe (nnInt 4) ((whole_order (R:=R) _ 609).mpr lo)) (leSelf 48)
    exact ltLeTrans k (plusLe (leSelf _) le)
  | inl hi =>
    have k := transLe (scaleLe (nnInt 102) ((whole_order (R:=R) 610 _).mpr hi))
      (lattice_bound m)
    have gap : (33500:R) < whole (level m)+2484 := by
      let x := whole (R:=R) (level m)
      show Signs.pos (x+2484-33500)
      rw [show x+2484-33500=4+(x+31200-102*610) from identity (atD (0:R) [x])
      ((.var 0 : Expr)+2484-33500)
      (4+((.var 0 : Expr)+31200-102*610)) rfl]
      exact Signs.plus (Signs.unit 3) k
    exact leLtTrans hv gap

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

def column (m : Vec Nat) : Nat := 3*m.x + m.y + m.z

theorem read_column (m : Vec Nat) :
    whole (R:=R) (column m) = 3*whole m.x+whole m.y+whole m.z := by
  unfold column
  rw [whole_add,whole_add,whole_mul]
  rfl

variable [Signs R]

theorem whole_strict {i j : Nat} (h : i < j) : whole (R:=R) i < whole j := by
  cases splitOrder (whole (R:=R) i) (whole j) with
  | inl t => exact t
  | inr r => exact (Nat.not_le_of_lt h ((whole_order _ _).mp r)).elim

theorem strip_nn (i a : Nat) :
    Signs.nn ((whole (R:=R) i-whole a)*(whole i-whole (a+1))) := by
  cases Nat.lt_or_ge a i with
  | inl hi =>
    exact Signs.mul ((whole_order (R:=R) a i).mpr (Nat.le_of_lt hi))
      ((whole_order (R:=R) (a+1) i).mpr hi)
  | inr lo =>
    let x := whole (R:=R) i
    let l := whole (R:=R) a
    let h := whole (R:=R) (a+1)
    rw [show (x-l)*(x-h)=(l-x)*(h-x) from identity (atD (0:R) [x,l,h])
      (((.var 0 : Expr)-(.var 1 : Expr))*((.var 0 : Expr)-(.var 2 : Expr)))
      (((.var 1 : Expr)-(.var 0 : Expr))*((.var 2 : Expr)-(.var 0 : Expr))) rfl]
    exact Signs.mul ((whole_order (R:=R) i a).mpr lo)
      ((whole_order (R:=R) i (a+1)).mpr (Nat.le_succ_of_le lo))

theorem slope_ceiling (m : Vec Nat) (high : 610 ≤ slope m) :
    (31020:R) ≤ whole (level m) := by
  have t := transLe (scaleLe (nnInt 102) ((whole_order (R:=R) 610 _).mpr high))
    (lattice_bound m)
  let x := whole (R:=R) (level m)
  show Signs.nn (x-31020)
  rw [show x-31020=x+31200-102*610 from identity (atD (0:R) [x])
      ((.var 0 : Expr)-31020)
      ((.var 0 : Expr)+31200-102*610) rfl]
  exact t

theorem left_column (m : Vec Nat) (high : 609 ≤ slope m) (side : column m ≤ 126) :
    (31020:R) ≤ whole (level m) := by
  have t := (whole_order (R:=R) 609 _).mpr high
  have u := (whole_order (R:=R) _ 126).mpr side
  rw [read_slope] at t
  rw [read_column] at u
  rw [read_energy]
  let x := whole (R:=R) m.x
  let y := whole (R:=R) m.y
  let z := whole (R:=R) m.z
  show Signs.nn (28*(x*x)+10*(y*y)+10*(z*z)-31020)
  rw [show 28*(x*x)+10*(y*y)+10*(z*z)-31020 =
      28*((x-24)*(x-25))+10*((y-25)*(y-26))+10*((z-25)*(z-26))+
      158*(14*x+5*y+5*z-609)+280*(126-(3*x+y+z))+122 from
    identity (atD (0:R) [x,y,z])
      (28*((.var 0 : Expr)*(.var 0 : Expr))+10*((.var 1 : Expr)*(.var 1 : Expr))+10*((.var 2 : Expr)*(.var 2 : Expr))-31020)
      (28*(((.var 0 : Expr)-24)*((.var 0 : Expr)-25))+10*(((.var 1 : Expr)-25)*((.var 1 : Expr)-26))+10*(((.var 2 : Expr)-25)*((.var 2 : Expr)-26))+
      158*(14*(.var 0 : Expr)+5*(.var 1 : Expr)+5*(.var 2 : Expr)-609)+280*(126-(3*(.var 0 : Expr)+(.var 1 : Expr)+(.var 2 : Expr)))+122) rfl]
  exact Signs.add (Signs.add (Signs.add (Signs.add (Signs.add
    (Signs.mul (nnInt 28) (strip_nn m.x 24)) (Signs.mul (nnInt 10) (strip_nn m.y 25)))
    (Signs.mul (nnInt 10) (strip_nn m.z 25))) (Signs.mul (nnInt 158) t))
    (Signs.mul (nnInt 280) u)) (nnInt 122)

theorem right_column (m : Vec Nat) (high : 609 ≤ slope m) (side : 128 ≤ column m) :
    (31020:R) ≤ whole (level m) := by
  have t := (whole_order (R:=R) 609 _).mpr high
  have u := (whole_order (R:=R) 128 _).mpr side
  rw [read_slope] at t
  rw [read_column] at u
  rw [read_energy]
  let x := whole (R:=R) m.x
  let y := whole (R:=R) m.y
  let z := whole (R:=R) m.z
  show Signs.nn (28*(x*x)+10*(y*y)+10*(z*z)-31020)
  rw [show 28*(x*x)+10*(y*y)+10*(z*z)-31020 =
      28*((x-26)*(x-27))+10*((y-25)*(y-26))+10*((z-25)*(z-26))+
      46*(14*x+5*y+5*z-609)+280*(3*x+y+z-128)+178 from
    identity (atD (0:R) [x,y,z])
      (28*((.var 0 : Expr)*(.var 0 : Expr))+10*((.var 1 : Expr)*(.var 1 : Expr))+10*((.var 2 : Expr)*(.var 2 : Expr))-31020)
      (28*(((.var 0 : Expr)-26)*((.var 0 : Expr)-27))+10*(((.var 1 : Expr)-25)*((.var 1 : Expr)-26))+10*(((.var 2 : Expr)-25)*((.var 2 : Expr)-26))+
      46*(14*(.var 0 : Expr)+5*(.var 1 : Expr)+5*(.var 2 : Expr)-609)+280*(3*(.var 0 : Expr)+(.var 1 : Expr)+(.var 2 : Expr)-128)+178) rfl]
  exact Signs.add (Signs.add (Signs.add (Signs.add (Signs.add
    (Signs.mul (nnInt 28) (strip_nn m.x 26)) (Signs.mul (nnInt 10) (strip_nn m.y 25)))
    (Signs.mul (nnInt 10) (strip_nn m.z 25))) (Signs.mul (nnInt 46) t))
    (Signs.mul (nnInt 280) u)) (nnInt 178)

theorem low_second (m : Vec Nat) (high : 609 ≤ slope m) (side : m.y ≤ 22) :
    (31020:R) ≤ whole (level m) := by
  have t := (whole_order (R:=R) 609 _).mpr high
  have u := (whole_order (R:=R) _ 22).mpr side
  rw [read_slope] at t
  rw [read_energy]
  let x := whole (R:=R) m.x
  let y := whole (R:=R) m.y
  let z := whole (R:=R) m.z
  show Signs.nn (28*(x*x)+10*(y*y)+10*(z*z)-31020)
  rw [show 28*(x*x)+10*(y*y)+10*(z*z)-31020 =
      28*((x-25)*(x-26))+10*((y-22)*(y-23))+10*((z-25)*(z-26))+
      102*(14*x+5*y+5*z-609)+60*(22-y)+18 from
    identity (atD (0:R) [x,y,z])
      (28*((.var 0 : Expr)*(.var 0 : Expr))+10*((.var 1 : Expr)*(.var 1 : Expr))+10*((.var 2 : Expr)*(.var 2 : Expr))-31020)
      (28*(((.var 0 : Expr)-25)*((.var 0 : Expr)-26))+10*(((.var 1 : Expr)-22)*((.var 1 : Expr)-23))+10*(((.var 2 : Expr)-25)*((.var 2 : Expr)-26))+
      102*(14*(.var 0 : Expr)+5*(.var 1 : Expr)+5*(.var 2 : Expr)-609)+60*(22-(.var 1 : Expr))+18) rfl]
  exact Signs.add (Signs.add (Signs.add (Signs.add (Signs.add
    (Signs.mul (nnInt 28) (strip_nn m.x 25)) (Signs.mul (nnInt 10) (strip_nn m.y 22)))
    (Signs.mul (nnInt 10) (strip_nn m.z 25))) (Signs.mul (nnInt 102) t))
    (Signs.mul (nnInt 60) u)) (nnInt 18)

theorem low_third (m : Vec Nat) (high : 609 ≤ slope m) (side : m.z ≤ 22) :
    (31020:R) ≤ whole (level m) := by
  have t := (whole_order (R:=R) 609 _).mpr high
  have u := (whole_order (R:=R) _ 22).mpr side
  rw [read_slope] at t
  rw [read_energy]
  let x := whole (R:=R) m.x
  let y := whole (R:=R) m.y
  let z := whole (R:=R) m.z
  show Signs.nn (28*(x*x)+10*(y*y)+10*(z*z)-31020)
  rw [show 28*(x*x)+10*(y*y)+10*(z*z)-31020 =
      28*((x-25)*(x-26))+10*((y-25)*(y-26))+10*((z-22)*(z-23))+
      102*(14*x+5*y+5*z-609)+60*(22-z)+18 from
    identity (atD (0:R) [x,y,z])
      (28*((.var 0 : Expr)*(.var 0 : Expr))+10*((.var 1 : Expr)*(.var 1 : Expr))+10*((.var 2 : Expr)*(.var 2 : Expr))-31020)
      (28*(((.var 0 : Expr)-25)*((.var 0 : Expr)-26))+10*(((.var 1 : Expr)-25)*((.var 1 : Expr)-26))+10*(((.var 2 : Expr)-22)*((.var 2 : Expr)-23))+
      102*(14*(.var 0 : Expr)+5*(.var 1 : Expr)+5*(.var 2 : Expr)-609)+60*(22-(.var 2 : Expr))+18) rfl]
  exact Signs.add (Signs.add (Signs.add (Signs.add (Signs.add
    (Signs.mul (nnInt 28) (strip_nn m.x 25)) (Signs.mul (nnInt 10) (strip_nn m.y 25)))
    (Signs.mul (nnInt 10) (strip_nn m.z 22))) (Signs.mul (nnInt 102) t))
    (Signs.mul (nnInt 60) u)) (nnInt 18)

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

def Extreme (m : Vec Nat) :=
  m = ⟨26,23,26⟩ ∨ m = ⟨26,24,25⟩ ∨ m = ⟨26,25,24⟩ ∨ m = ⟨26,26,23⟩

theorem whole_unique {a b : Nat} [Signs R] (e : whole (R:=R) a = whole b) : a = b :=
  Nat.le_antisymm ((whole_order (R:=R) _ _).mp (e.symm ▸ leSelf (whole (R:=R) b)))
    ((whole_order (R:=R) _ _).mp (e ▸ leSelf (whole (R:=R) a)))

theorem two_lines (m : Vec Nat) [Signs R]
    (sum : whole (R:=R) (slope m) = 609) (col : whole (R:=R) (column m) = 127) :
    m.x = 26 ∧ m.y+m.z = 49 := by
  let x := whole (R:=R) m.x
  let y := whole (R:=R) m.y
  let z := whole (R:=R) m.z
  rw [read_slope] at sum
  rw [read_column] at col
  have e : x = 26 := by
    have h : x=5*(3*x+y+z)-(14*x+5*y+5*z) := identity (atD (0:R) [x,y,z])
      ((.var 0 : Expr))
      (5*(3*(.var 0 : Expr)+(.var 1 : Expr)+(.var 2 : Expr))-(14*(.var 0 : Expr)+5*(.var 1 : Expr)+5*(.var 2 : Expr))) rfl
    rw [col,sum] at h
    exact h.trans (identity (atD (0:R) []) (5*127-609) 26 rfl)
  have f : whole (R:=R) (m.y+m.z) = 49 := by
    rw [whole_add]
    have h : y+z=3*x+y+z-3*x := identity (atD (0:R) [x,y,z])
      ((.var 1 : Expr)+(.var 2 : Expr))
      (3*(.var 0 : Expr)+(.var 1 : Expr)+(.var 2 : Expr)-3*(.var 0 : Expr)) rfl
    rw [col,e] at h
    exact h.trans (identity (atD (0:R) []) (127-3*26) 49 rfl)
  exact ⟨whole_unique (R:=R) e,whole_unique (R:=R) f⟩

theorem unique_end {a b c : Nat} (e : a+b = a+c) : b = c := by
  have l : ∀ i j, a+i=a+j → i ≤ j := by
    intro i j eq
    cases Nat.lt_or_ge j i with
    | inr h => exact h
    | inl bad =>
      have lt := Nat.add_lt_add_left bad a
      rw [eq] at lt
      exact (Nat.lt_irrefl _ lt).elim
  exact Nat.le_antisymm (l _ _ e) (l _ _ e.symm)

theorem last_pair (m : Vec Nat) (hx : m.x = 26) (s : m.y+m.z = 49)
    (hy : 23 ≤ m.y) (hz : 23 ≤ m.z) : Extreme m := by
  obtain ⟨x,y,z⟩ := m
  change x=26 at hx
  change y+z=49 at s
  change 23 ≤ y at hy
  change 23 ≤ z at hz
  have pair : ∀ a b, y=a → a+b=49 → (⟨x,y,z⟩ : Vec Nat)=⟨26,a,b⟩ := by
    intro a b eq e
    have t : a+z=a+b := by rw [← eq, s, eq,e]
    rw [eq,hx,unique_end t]
  cases Nat.lt_or_ge 23 y with
  | inr le => exact Or.inl (pair 23 26 (Nat.le_antisymm le hy) rfl)
  | inl t =>
    cases Nat.lt_or_ge 24 y with
    | inr le => exact Or.inr (Or.inl (pair 24 25 (Nat.le_antisymm le t) rfl))
    | inl u =>
      cases Nat.lt_or_ge 25 y with
      | inr le => exact Or.inr (Or.inr (Or.inl (pair 25 24 (Nat.le_antisymm le u) rfl)))
      | inl v =>
        cases Nat.lt_or_ge 26 y with
        | inr le => exact Or.inr (Or.inr (Or.inr (pair 26 23 (Nat.le_antisymm le v) rfl)))
        | inl w =>
          have high : 50 ≤ y+z := Nat.add_le_add (show 27 ≤ y from w) hz
          rw [s] at high
          exact (Nat.not_succ_le_self _ high).elim

variable [Signs R]

theorem four_cells (m : Vec Nat) (high : 609 ≤ slope m) (small : whole (R:=R) (level m) < 31020) :
    Extreme m := by
  have top : slope m ≤ 609 :=
    Nat.le_of_not_gt (fun h => both_impossible small (slope_ceiling m h))
  have left : 127 ≤ column m :=
    Nat.lt_of_not_ge (fun h => both_impossible small (left_column m high h))
  have right : column m ≤ 127 :=
    Nat.le_of_not_gt (fun h => both_impossible small (right_column m high h))
  have y : 23 ≤ m.y := Nat.lt_of_not_ge (fun h => both_impossible small (low_second m high h))
  have z : 23 ≤ m.z := Nat.lt_of_not_ge (fun h => both_impossible small (low_third m high h))
  have p := two_lines (R:=R) m (congrArg whole (Nat.le_antisymm top high))
    (congrArg whole (Nat.le_antisymm right left))
  exact last_pair m p.1 p.2 y z

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

noncomputable def corner (m : Vec Nat) (a : R) : Vec R :=
  ⟨whole (m.x+1)-a,whole (m.y+1)-a,56+(whole (m.z+1)-a)⟩

def nearCorner : Vec Nat := ⟨26,24,25⟩

theorem extreme_data {m : Vec Nat} (h : Extreme m) :
    slope m = 609 ∧ level (raised m) ≤ 33500 ∧
        (level m = 30938 ∨ level m = 30978) := by
  obtain h | h | h | h := h
  · rw [h]; exact ⟨rfl,by decide,Or.inr rfl⟩
  · rw [h]; exact ⟨rfl,by decide,Or.inl rfl⟩
  · rw [h]; exact ⟨rfl,by decide,Or.inl rfl⟩
  · rw [h]; exact ⟨rfl,by decide,Or.inr rfl⟩

theorem corner_energy {m : Vec Nat} (h : Extreme m) (a t : R) :
    energy 10 28 (corner m a) - (whole (level m)+t) =
      48*(a*a)+(2484-t-2532*a) := by
  have s : 14*whole (R:=R) m.x+5*whole m.y+5*whole m.z = 609 :=
    (read_slope m).symm.trans (congrArg whole (extreme_data h).1)
  unfold energy corner
  dsimp only
  rw [read_energy,whole_add,whole_add,whole_add]
  let x := whole (R:=R) m.x
  let y := whole (R:=R) m.y
  let z := whole (R:=R) m.z
  have e : 28*((x+1-a)*(x+1-a))+10*((y+1-a)*(y+1-a))+
      10*((56+(z+1-a)-2*28)*(56+(z+1-a)-2*28))-(28*(x*x)+10*(y*y)+10*(z*z)+t) =
      48*(a*a)+(2484-t-2532*a)+4*(1-a)*(14*x+5*y+5*z-609) :=
    identity (atD (0:R) [x,y,z,a,t])
      (28*(((.var 0 : Expr)+1-(.var 3 : Expr))*((.var 0 : Expr)+1-(.var 3 : Expr)))+10*(((.var 1 : Expr)+1-(.var 3 : Expr))*((.var 1 : Expr)+1-(.var 3 : Expr)))+
      10*((56+((.var 2 : Expr)+1-(.var 3 : Expr))-2*28)*(56+((.var 2 : Expr)+1-(.var 3 : Expr))-2*28))-(28*((.var 0 : Expr)*(.var 0 : Expr))+10*((.var 1 : Expr)*(.var 1 : Expr))+10*((.var 2 : Expr)*(.var 2 : Expr))+(.var 4 : Expr)))
      (48*((.var 3 : Expr)*(.var 3 : Expr))+(2484-(.var 4 : Expr)-2532*(.var 3 : Expr))+4*(1-(.var 3 : Expr))*(14*(.var 0 : Expr)+5*(.var 1 : Expr)+5*(.var 2 : Expr)-609)) rfl
  rw [s] at e
  exact e.trans (identity (atD (0:R) [a,t])
      (48*((.var 0 : Expr)*(.var 0 : Expr))+(2484-(.var 1 : Expr)-2532*(.var 0 : Expr))+4*(1-(.var 0 : Expr))*(609-609))
      (48*((.var 0 : Expr)*(.var 0 : Expr))+(2484-(.var 1 : Expr)-2532*(.var 0 : Expr))) rfl)

variable [Signs R]

theorem extreme_of_excess {v : Vec R} {m : Vec Nat} (h : Calibrated m v)
    (hv : Inside v) (bad : whole (level m)+2480 < energy 10 28 v) : Extreme m := by
  have lower : whole (R:=R) (level m)+2480 < 33500 := ltLeTrans bad hv
  have small : whole (R:=R) (level m) < 31020 := by
    let x := whole (R:=R) (level m)
    show Signs.pos (31020-x)
    rw [show 31020-x=33500-(x+2480) from identity (atD (0:R) [x])
      (31020-(.var 0 : Expr))
      (33500-((.var 0 : Expr)+2480)) rfl]
    exact lower
  apply four_cells m _ small
  apply Nat.lt_of_not_ge
  intro low
  have k := below_next h
  rw [cell_growth] at k
  have le : 4*whole (R:=R) (slope m)+48 ≤ 2480 := by
    rw [show (2480:R)=4*608+48 from identity (atD (0:R) []) 2480 (4*608+48) rfl]
    exact plusLe (scaleLe (nnInt 4) ((whole_order (R:=R) _ 608).mpr low)) (leSelf 48)
  exact both_impossible bad (transLe (strictLe k) (plusLe (leSelf _) le))

theorem ordinary_gap {v : Vec R} {m : Vec Nat} (h : Calibrated m v)
    (hv : Inside v) (ordinary : ¬ Extreme m) :
    energy 10 28 v ≤ whole (level m)+2480 := by
  cases splitOrder (whole (level m)+2480) (energy 10 28 v) with
  | inl bad => exact (ordinary (extreme_of_excess h hv bad)).elim
  | inr ok => exact ok
theorem below_integer {a : R} (ha : Signs.pos a) (one : a ≤ 1) (n : Nat) :
    Bin n (whole (n+1)-a) := by
  apply Or.inl
  rw [whole_add]
  let x := whole (R:=R) n
  constructor
  · show Signs.nn (x+1-a-x)
    rw [show x+1-a-x=1-a from identity (atD (0:R) [x,a])
      ((.var 0 : Expr)+1-(.var 1 : Expr)-(.var 0 : Expr))
      (1-(.var 1 : Expr)) rfl]
    exact one
  · show Signs.pos (x+1-(x+1-a))
    rw [show x+1-(x+1-a)=a from identity (atD (0:R) [x,a])
      ((.var 0 : Expr)+1-((.var 0 : Expr)+1-(.var 1 : Expr)))
      ((.var 1 : Expr)) rfl]
    exact ha

theorem corner_reading {a : R} (ha : Signs.pos a) (one : a ≤ 1) (m : Vec Nat) :
    Calibrated m (corner m a) := by
  refine ⟨below_integer ha one m.x,below_integer ha one m.y,?_⟩
  let z := whole (R:=R) (m.z+1)-a
  change Bin m.z (56+z-56)
  rw [show 56+z-56=z from identity (atD (0:R) [z])
      (56+(.var 0 : Expr)-56)
      ((.var 0 : Expr)) rfl]
  exact below_integer ha one m.z
variable [Division R]

theorem approach {d : R} (p : Signs.pos d) :
    ∃ a : R, Signs.pos a ∧ a ≤ 1 ∧ 2532*a ≤ d := by
  cases splitOrder d 2532 with
  | inr ge =>
    refine ⟨1,Signs.unit 0,leSelf _,?_⟩
    rw [show (2532:R)*1=2532 from Ring.mo _]
    exact ge
  | inl lt =>
    let a := Division.quotient d 2532
    have e : 2532*a=d := Division.clear _ _ (Signs.strict (Signs.unit 2531))
    have pos : Signs.pos a := by
      cases Signs.either a with
      | inl h => exact h
      | inr h =>
        apply (opposite p _).elim
        rw [← e,show -(2532*a)=2532*(-a) from identity (atD (0:R) [a])
      (-(2532*(.var 0 : Expr)))
      (2532*(-(.var 0 : Expr))) rfl]
        exact Signs.mul (nnInt 2532) h
    refine ⟨a,pos,?_,e.symm ▸ leSelf d⟩
    apply nn_cancel (show Signs.pos (2532:R) from Signs.unit 2531)
    rw [show 2532*(1-a)=2532-2532*a from identity (atD (0:R) [a])
      (2532*(1-(.var 0 : Expr)))
      (2532-2532*(.var 0 : Expr)) rfl,e]
    exact strictLe lt

theorem sharp_cell {m : Vec Nat} (e : Extreme m) {t : R} (lt : t < 2484) :
    ∃ v : Vec R, Inside v ∧ Calibrated m v ∧
      whole (level m)+t < energy 10 28 v := by
  obtain ⟨a,p,one,le⟩ := approach (d:=2484-t) lt
  have read := corner_reading p one m
  have top := below_next read
  refine ⟨corner m a,transLe (strictLe top)
    ((whole_order (R:=R) _ 33500).mpr (extreme_data e).2.1),read,?_⟩
  show Signs.pos (energy 10 28 (corner m a) - (whole (level m)+t))
  rw [corner_energy e]
  exact Signs.plus (Signs.times (Signs.unit 47) (pos_square p)) le

theorem extreme_iff (S : Type u) [Ring S] [Signs S] [Division S] (m : Vec Nat) :
    Extreme m ↔ ∃ v : Vec S, Inside v ∧ Calibrated m v ∧
      whole (level m)+2480 < energy 10 28 v := by
  constructor
  · intro e
    exact sharp_cell e (whole_strict (R:=S) (i:=2480) (j:=2484) (by decide))
  · rintro ⟨v,hv,cal,bad⟩
    exact extreme_of_excess cal hv bad

theorem sharp_corner {t : R} (lt : t < 2484) :
    ∃ v : Vec R, Inside v ∧ Calibrated nearCorner v ∧
      whole (level nearCorner)+t < energy 10 28 v :=
  sharp_cell (Or.inr (Or.inl rfl)) lt
theorem sharp_resolution (t : R) :
    (∀ m : Vec Nat, ∀ v : Vec R, Inside v → Calibrated m v →
      energy 10 28 v < whole (level m) + t) ↔ 2484 ≤ t := by
  constructor
  · intro all
    cases splitOrder t 2484 with
    | inr h => exact h
    | inl lt =>
      obtain ⟨v,hv,read,exceeds⟩ := sharp_corner lt
      exact (both_impossible exceeds (strictLe (all _ _ hv read))).elim
  · intro bound m v hv read
    exact ltLeTrans (calibrated_gap read hv).2 (plusLe (leSelf _) bound)

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

theorem peak_attained (o : Nat → Vec Nat) (n : Nat) :
    ∃ i, i ≤ n ∧ peak o n = level (o i) := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,rfl⟩
  | succ n ih =>
    cases upper_sides (peak o n) (level (o (n+1))) with
    | inl left =>
      obtain ⟨i,le,atPeak⟩ := ih
      exact ⟨i,Nat.le_succ_of_le le,left.trans atPeak⟩
    | inr right => exact ⟨n+1,Nat.le_refl _,right⟩

open Meter
variable {W : Type} [Meter W]

def encode (W : Type) [Meter W] (m : Vec Nat) : Vec W :=
  ⟨word m.x,word m.y,word m.z⟩

theorem unpacks (W : Type) [Meter W] {m : Vec Nat} (ok : Within m) :
    unpack (encode W m) = m := by
  obtain ⟨x,y,z⟩ := m
  have b := box_of_within (x:=x) (y:=y) (z:=z) ok
  have hx := fits_number W (Nat.le_trans b.1 (by decide))
  have hy := fits_number W (Nat.le_trans b.2.1 (by decide))
  have hz := fits_number W (Nat.le_trans b.2.2 (by decide))
  exact congr (congr (congrArg (Vec.mk (R:=Nat)) hx) hy) hz

variable [Signs R]

noncomputable def Records (o : Nat → Vec W) (u : Nat → Vec R) (n : Nat) :=
  ∀ i, i ≤ n → Calibrated (measures o i) (u i)

theorem one_reading (W : Type) [Meter W] {v : Vec R} (inside : Inside v) :
    ∃ w : Vec W, Calibrated (unpack w) v := by
  obtain ⟨m,h⟩ := calibrated_exists inside
  refine ⟨encode W m,?_⟩
  rw [unpacks W (observed_within (calibrated_observes h) inside)]
  exact h

/-- Finite histories can be encoded without any choice principle. -/
theorem has_record (W : Type) [Meter W] (u : Nat → Vec R) (n : Nat)
    (bound : ∀ i, i ≤ n → Inside (u i)) : ∃ o : Nat → Vec W, Records o u n := by
  induction n with
  | zero =>
    obtain ⟨w,ok⟩ := one_reading W (bound 0 (Nat.le_refl 0))
    refine ⟨fun _ => w,fun i hi => ?_⟩
    rw [Nat.eq_zero_of_le_zero hi]
    exact ok
  | succ n ih =>
    obtain ⟨o,prev⟩ := ih (fun i hi => bound i (Nat.le_succ_of_le hi))
    obtain ⟨w,ok⟩ := one_reading W (bound (n+1) (Nat.le_refl _))
    refine ⟨fun i => if i ≤ n then o i else w,fun i hi => ?_⟩
    change Calibrated (unpack (if i ≤ n then o i else w)) (u i)
    cases Nat.lt_or_ge n i with
    | inl next =>
      rw [iteFalse (Nat.not_le_of_lt next),Nat.le_antisymm hi next]
      exact ok
    | inr old =>
      rw [iteTrue old]
      exact prev i old

theorem records_follow {o : Nat → Vec W} {u : Nat → Vec R} {n : Nat} (h : Records o u n) :
    Follows o u n := fun i le => calibrated_observes (h i le)

/-- The return value p reports the exact observed maximum. It also locates the
actual maximum of the sampled energies in the half-open interval [p,p+2484). -/
noncomputable def Encloses (u : Nat → Vec R) (n p : Nat) :=
  (∃ i, i ≤ n ∧ whole p ≤ energy 10 28 (u i)) ∧
  ∀ i, i ≤ n → energy 10 28 (u i) < whole p + 2484

theorem recorded_peak {o : Nat → Vec W} {u : Nat → Vec R} {n : Nat}
    (read : Records o u n) (bound : ∀ i, i ≤ n → Inside (u i)) :
    Encloses u n (peak (measures o) n) := by
  constructor
  · obtain ⟨i,le,eq⟩ := peak_attained (measures o) n
    refine ⟨i,le,?_⟩
    rw [eq]
    exact (calibrated_gap (read i le) (bound i le)).1
  · intro i le
    have low := (peak_le _ n _).mp (Nat.le_refl (peak (measures o) n)) i le
    exact ltLeTrans (calibrated_gap (read i le) (bound i le)).2
      (plusLe ((whole_order _ _).mpr low) (leSelf _))

theorem recorded_curve {o : Nat → Vec W} {u : Nat → Vec R} {n : Nat}
    (read : Records o u n) (bound : ∀ i, i ≤ n → Inside (u i)) :
    val (measureRun o n) = peak (measures o) n ∧
    Encloses u n (val (measureRun o n)) := by
  have eq := (measured_curve o n u bound (records_follow read)).1
  rw [eq]
  exact ⟨rfl,recorded_peak read bound⟩

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

open Meter
variable {W : Type} [Meter W] [Signs R]

theorem recorded_absorption (d : Calculus R) (b : R) (hb : 3*b=8) (u : R → Vec R)
    (ode : CoordinateDerivative d u (fun t => field 10 28 b (u t))) (a : R)
    (t : Nat → R) (after : ∀ i, a < t i)
    (elapsed : ∀ i, energy 10 28 (u a) ≤ 33500+(t i-a))
    (W : Type) [Meter W] (n : Nat) :
    (∃ o : Nat → Vec W, Records o (fun i => u (t i)) n) ∧
    ∀ o : Nat → Vec W, Records o (fun i => u (t i)) n →
      val (measureRun o n) = peak (measures o) n ∧
      Encloses (fun i => u (t i)) n (val (measureRun o n)) := by
  have inside : ∀ i, i ≤ n → Inside (u (t i)) := fun i _ =>
    (global_ellipsoid d b hb u ode a (t i) (after i)).1 (elapsed i)
  exact ⟨has_record W _ n inside,fun _ read => recorded_curve read inside⟩

variable [Division R]

/-- Every safe schedule admits a calibrated record of any length. Every such record
has an exact machine maximum, which bounds the actual energies of the same trace. -/
theorem recorded_run {b : R} (hb : 3*b=8) (q : Nat → W) (n : Nat) (u : Vec R)
    (hu : Inside u) (ok : Legal (numbers q) n) :
    let v := trace b (numbers q) 0 u
    (∃ o : Nat → Vec W, Records o v n) ∧
    ∀ o : Nat → Vec W, Records o v n →
      val (runWord o q n) = peak (measures o) n ∧
      peak (measures o) n ≤ 33500 ∧ Encloses v n (val (runWord o q n)) := by
  let v := trace b (numbers q) 0 u
  have inside : ∀ i, i ≤ n → Inside (v i) := by
    intro i le
    apply trace_inside hb ok 0 i _ u hu
    rw [Nat.zero_add]
    exact le
  refine ⟨has_record W v n inside,?_⟩
  intro o read
  obtain ⟨_,eq,small⟩ := observed_run hb o q n u hu (records_follow read) ok
  rw [eq]
  exact ⟨rfl,small,recorded_peak read inside⟩

/-- No smaller uniform uncertainty is valid, even with arbitrary word precision
and an admissible schedule. The zero-length prefix already forces this. -/
theorem machine_resolution {b : R} (hb : 3*b=8) (W : Type) [Meter W] (t : R) :
    (∀ q : Nat → W, ∀ n : Nat, Legal (numbers q) n → ∀ u : Vec R, Inside u →
      ∀ o : Nat → Vec W, Records o (trace b (numbers q) 0 u) n →
      ∀ i, i ≤ n → energy 10 28 (trace b (numbers q) 0 u i) < whole (val (runWord o q n))+t)
      ↔ 2484 ≤ t := by
  constructor
  · intro always
    cases splitOrder t 2484 with
    | inr high => exact high
    | inl lt =>
      obtain ⟨v,hv,cal,exceeds⟩ := sharp_corner lt
      let q : Nat → W := fun _ => word 38472
      let o : Nat → Vec W := fun _ => encode W nearCorner
      have read : measures o 0 = nearCorner :=
        unpacks W (observed_within (calibrated_observes cal) hv)
      have good : Records o (trace b (numbers q) 0 v) 0 := by
        intro i le
        rw [Nat.eq_zero_of_le_zero le,read]
        exact cal
      have low : energy 10 28 v < whole (val (runWord o q 0))+t :=
        always q 0 (legal_zero _) v hv o good 0 (Nat.le_refl _)
      have e : val (runWord o q 0) = level (measures o 0) :=
        ((recorded_run hb q 0 v hv (legal_zero _)).2 o good).1
      rw [e,read] at low
      exact (both_impossible low (strictLe exceeds)).elim
  · intro high q n ok u hu o read i le
    have low := ((recorded_run hb q n u hu ok).2 o read).2.2.2 i le
    exact ltLeTrans low (plusLe (leSelf _) high)

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

/-- Points on the diagonal of a half-open observation cell. -/
noncomputable def diagonal (m : Vec Nat) (r : R) : Vec R :=
  ⟨whole m.x+r,whole m.y+r,56+(whole m.z+r)⟩

theorem diagonal_energy (m : Vec Nat) (r : R) :
    energy 10 28 (diagonal m r) = whole (level m) + (4*whole (slope m)*r+48*(r*r)) := by
  rw [read_energy,read_slope]
  exact identity (atD (0:R) [whole m.x,whole m.y,whole m.z,r])
      (28*(((.var 0 : Expr)+(.var 3 : Expr))*((.var 0 : Expr)+(.var 3 : Expr)))+10*(((.var 1 : Expr)+(.var 3 : Expr))*((.var 1 : Expr)+(.var 3 : Expr)))+10*((56+((.var 2 : Expr)+(.var 3 : Expr))-2*28)*(56+((.var 2 : Expr)+(.var 3 : Expr))-2*28)))
      (28*((.var 0 : Expr)*(.var 0 : Expr))+10*((.var 1 : Expr)*(.var 1 : Expr))+10*((.var 2 : Expr)*(.var 2 : Expr))+(4*(14*(.var 0 : Expr)+5*(.var 1 : Expr)+5*(.var 2 : Expr))*(.var 3 : Expr)+48*((.var 3 : Expr)*(.var 3 : Expr)))) rfl

variable [Signs R]

theorem on_diagonal (m : Vec Nat) {r : R} (lo : Signs.nn r) (hi : r < 1) :
    Calibrated m (diagonal m r) := by
  have b : ∀ i, Bin i (whole i+r) := by
    intro i
    apply Or.inl
    rw [whole_add]
    exact ⟨le_expand (leSelf _) lo,strict_right_add (leSelf _) hi⟩
  refine ⟨b m.x,b m.y,?_⟩
  let z := whole m.z+r
  change Bin m.z (56+z-56)
  rw [show 56+z-56=z from identity (atD (0:R) [z])
      (56+(.var 0 : Expr)-56)
      ((.var 0 : Expr)) rfl]
  exact b m.z

theorem placed_record (S : Type u) [Ring S] [Signs S] (m : Vec Nat) :
    Calibrated m (place (R:=S) m) := by
  have h : (0:S) < 1 := whole_strict (i:=0) (j:=1) (by decide)
  have e : diagonal m (0:S) = place m := by
    unfold diagonal place
    rw [show whole (R:=S) m.x+0=whole m.x from Ring.az _,
        show whole (R:=S) m.y+0=whole m.y from Ring.az _,
        show whole (R:=S) m.z+0=whole m.z from Ring.az _]
  rw [← e]
  exact on_diagonal m Signs.zero h

theorem square_order {x y : R} (hy : Signs.nn y) (h : x*x ≤ y*y) : x ≤ y := by
  cases splitOrder y x with
  | inr ok => exact ok
  | inl bad =>
    have p : Signs.pos (x+y) := by
      rw [show x+y=(x-y)+(y+y) from identity (atD (0:R) [x,y])
      ((.var 0 : Expr)+(.var 1 : Expr))
      (((.var 0 : Expr)-(.var 1 : Expr))+((.var 1 : Expr)+(.var 1 : Expr))) rfl]
      exact Signs.plus bad (Signs.add hy hy)
    have q : y*y < x*x := by
      show Signs.pos (x*x-y*y)
      rw [show x*x-y*y=(x-y)*(x+y) from identity (atD (0:R) [x,y])
      ((.var 0 : Expr)*(.var 0 : Expr)-(.var 1 : Expr)*(.var 1 : Expr))
      (((.var 0 : Expr)-(.var 1 : Expr))*((.var 0 : Expr)+(.var 1 : Expr))) rfl]
      exact Signs.times bad p
    exact (both_impossible q h).elim

theorem square_strict {x y : R} (hy : Signs.nn y) (h : x*x < y*y) : x < y := by
  cases splitOrder x y with
  | inl ok => exact ok
  | inr bad =>
    have e := eqLe (square_order hy (strictLe h)) bad
    rw [e] at h
    exact (both_impossible h (leSelf _)).elim

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

variable [Signs R]

theorem times_twelve {x y : R} (e : 12*(x-y)=0) : x=y := by
  have t : x-y=0 := (Signs.domain e).resolve_left (Signs.strict (Signs.unit 11))
  have a : x=x-y+y := identity (atD (0:R) [x,y])
      ((.var 0 : Expr))
      ((.var 0 : Expr)-(.var 1 : Expr)+(.var 1 : Expr)) rfl
  rw [t] at a
  exact a.trans ((Ring.ac _ _).trans (Ring.az _))

theorem diagonal_value {s l t r k : R} (root : k*k=s*s+12*(t-l))
    (change : 24*r=k-s) : l+(4*s*r+48*(r*r))=t := by
  apply times_twelve
  have eq : 24*r+s=k := by
    rw [change]
    exact identity (atD (0:R) [k,s])
      ((.var 0 : Expr)-(.var 1 : Expr)+(.var 1 : Expr))
      ((.var 0 : Expr)) rfl
  rw [show 12*(l+(4*s*r+48*(r*r))-t) =
        (24*r+s)*(24*r+s)-(s*s+12*(t-l)) from
    identity (atD (0:R) [l,s,r,t])
      (12*((.var 0 : Expr)+(4*(.var 1 : Expr)*(.var 2 : Expr)+48*((.var 2 : Expr)*(.var 2 : Expr)))-(.var 3 : Expr)))
      ((24*(.var 2 : Expr)+(.var 1 : Expr))*(24*(.var 2 : Expr)+(.var 1 : Expr))-((.var 1 : Expr)*(.var 1 : Expr)+12*((.var 3 : Expr)-(.var 0 : Expr)))) rfl, eq, ← root]
  exact identity (atD (0:R) [k])
      ((.var 0 : Expr)*(.var 0 : Expr)-(.var 0 : Expr)*(.var 0 : Expr))
      (0) rfl

variable [Division R] [SquareRoots R]

theorem on_segment {s l t : R} (hs : Signs.nn s)
    (lo : l ≤ t) (hi : t < l+(4*s+48)) :
    ∃ r : R, Signs.nn r ∧ r < 1 ∧ l+(4*s*r+48*(r*r))=t := by
  have extra := Signs.mul (nnInt 12) (show Signs.nn (t-l) from lo)
  obtain ⟨k,hk,eq⟩ := SquareRoots.root _ (Signs.add (Signs.sq s) extra)
  have lower : s ≤ k := square_order hk (by rw [eq]; exact le_expand (leSelf _) extra)
  have upper : k < s+24 := by
    apply square_strict (Signs.add hs (nnInt 24))
    rw [eq]
    show Signs.pos ((s+24)*(s+24)-(s*s+12*(t-l)))
    rw [show (s+24)*(s+24)-(s*s+12*(t-l))=12*(l+(4*s+48)-t) from
        identity (atD (0:R) [s,l,t])
      (((.var 0 : Expr)+24)*((.var 0 : Expr)+24)-((.var 0 : Expr)*(.var 0 : Expr)+12*((.var 2 : Expr)-(.var 1 : Expr))))
      (12*((.var 1 : Expr)+(4*(.var 0 : Expr)+48)-(.var 2 : Expr))) rfl]
    exact Signs.times (Signs.unit 11) hi
  let r := Division.quotient (k-s) 24
  have e : 24*r=k-s := Division.clear _ _ (Signs.strict (Signs.unit 23))
  refine ⟨r,nn_cancel (show Signs.pos (24:R) from Signs.unit 23) ?_,?_,diagonal_value eq e⟩
  · rw [e]; exact lower
  · cases splitOrder r 1 with
    | inl ok => exact ok
    | inr high =>
      have bad : s+24 ≤ k := by
        have n : Signs.nn (24*r-24*1) := scaleLe (nnInt 24) high
        rw [e,show k-s-24*1=k-(s+24) from identity (atD (0:R) [k,s])
      ((.var 0 : Expr)-(.var 1 : Expr)-24*1)
      ((.var 0 : Expr)-((.var 1 : Expr)+24)) rfl] at n
        exact n
      exact (both_impossible upper bad).elim

/-- All energies realized by a single calibrated observation.
Square roots are used only to fill the interval. -/
theorem cell_values (m : Vec Nat) (t : R) :
    (∃ v : Vec R, Inside v ∧ Calibrated m v ∧ energy 10 28 v=t) ↔
      whole (level m) ≤ t ∧ t < whole (level (raised m)) ∧ t ≤ 33500 := by
  constructor
  · rintro ⟨v,hv,cal,vt⟩
    rw [← vt]
    exact ⟨read_le_energy (calibrated_observes cal),below_next cal,hv⟩
  · rintro ⟨low,high,tight⟩
    rw [cell_growth] at high
    obtain ⟨r,lo,hi,e⟩ := on_segment (whole_nn _) low high
    have eq := (diagonal_energy m r).trans e
    refine ⟨diagonal m r,?_,on_diagonal m lo hi,eq⟩
    unfold Inside
    rw [eq]
    exact tight

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

theorem when_yes {X : Type u} {p : Prop} [d : Decidable p] (h : p) (x y : X) :
    (if p then x else y) = x := by
  cases d with
  | isTrue _ => rfl
  | isFalse f => exact (f h).elim

theorem when_no {X : Type u} {p : Prop} [d : Decidable p] (h : ¬p) (x y : X) :
    (if p then x else y) = y := by
  cases d with
  | isTrue t => exact (h t).elim
  | isFalse _ => rfl

def tops (o : Nat → Vec Nat) (i : Nat) := raised (o i)

variable [Signs R]

/-- At least one sample attains t. All earlier samples up to n are bounded by t. -/
noncomputable def IsMaximum (u : Nat → Vec R) (n : Nat) (t : R) :=
  (∃ i, i ≤ n ∧ energy 10 28 (u i)=t) ∧ ∀ i, i ≤ n → energy 10 28 (u i) ≤ t

theorem has_maximum (u : Nat → Vec R) (n : Nat) : ∃ t, IsMaximum u n t := by
  induction n with
  | zero =>
    refine ⟨energy 10 28 (u 0),⟨0,Nat.le_refl _,rfl⟩,?_⟩
    intro i le
    rw [Nat.eq_zero_of_le_zero le]
    exact leSelf _
  | succ n ih =>
    obtain ⟨t,⟨j,le,atJ⟩,prev⟩ := ih
    let x := energy 10 28 (u (n+1))
    have go : ∀ a : R, t ≤ a → x ≤ a → ∀ i, i ≤ n+1 → energy 10 28 (u i) ≤ a := by
      intro a ht hx i hi
      cases Nat.lt_or_ge n i with
      | inl last => rw [Nat.le_antisymm hi last]; exact hx
      | inr old => exact transLe (prev i old) ht
    cases splitOrder t x with
    | inl last => exact ⟨x,⟨n+1,Nat.le_refl _,rfl⟩,go _ (strictLe last) (leSelf _)⟩
    | inr old =>
      exact ⟨t,⟨j,Nat.le_succ_of_le le,atJ⟩,go _ (leSelf _) old⟩

noncomputable def Range (o : Nat → Vec Nat) (n : Nat) (t : R) :=
  whole (peak o n) ≤ t ∧ t < whole (peak (tops o) n) ∧ t ≤ 33500

theorem range_bounded {o : Nat → Vec Nat} {n : Nat} {t : R} (h : Range o n t) :
    BoundedReadings o n :=
  (peak_within o n).mp ((whole_order (R:=R) _ 33500).mp (transLe h.1 h.2.2))

open Meter
variable {W : Type} [Meter W]

/-- Distinct samples may choose their own locations inside their cells.
No relation between consecutive states is imposed in this inverse problem. -/
noncomputable def Possible (o : Nat → Vec W) (n : Nat) (t : R) :=
  ∃ u : Nat → Vec R, Records o u n ∧ (∀ i, i ≤ n → Inside (u i)) ∧ IsMaximum u n t

theorem possible_range {o : Nat → Vec W} {n : Nat} {t : R} (h : Possible o n t) :
    Range (measures o) n t := by
  obtain ⟨u,read,bound,⟨i,hi,eq⟩,max⟩ := h
  obtain ⟨j,hj,low⟩ := peak_attained (measures o) n
  have above := (peak_le (tops (measures o)) n _).mp (Nat.le_refl _) i hi
  refine ⟨?_,?_,?_⟩
  · rw [low]
    exact transLe (read_le_energy (calibrated_observes (read j hj))) (max j hj)
  · rw [← eq]
    exact ltLeTrans (below_next (read i hi)) ((whole_order _ _).mpr above)
  · rw [← eq]
    exact bound i hi

variable [Division R] [SquareRoots R]

theorem history_values (o : Nat → Vec W) (n : Nat) (t : R) :
    Possible o n t ↔ Range (measures o) n t := by
  refine ⟨possible_range,?_⟩
  intro h
  have low : ∀ i, i ≤ n → whole (level (measures o i)) ≤ t := fun i le =>
    transLe ((whole_order _ _).mpr
      ((peak_le (measures o) n _).mp (Nat.le_refl _) i le)) h.1
  obtain ⟨j,le,high⟩ := peak_attained (tops (measures o)) n
  have top := h.2.1
  rw [high] at top
  obtain ⟨v,hv,cal,vt⟩ := (cell_values _ t).mpr ⟨low j le,top,h.2.2⟩
  let u := fun i => if i=j then v else place (R:=R) (measures o i)
  have read : Records o u n := by
    intro i _
    unfold u
    cases Nat.decEq i j with
    | isTrue eq => rw [eq,when_yes rfl]; exact cal
    | isFalse ne => rw [when_no ne]; exact placed_record _ _
  have bound : ∀ i, i ≤ n → energy 10 28 (u i) ≤ t := by
    intro i hi
    unfold u
    cases Nat.decEq i j with
    | isTrue eq => rw [when_yes eq,vt]; exact leSelf _
    | isFalse ne => rw [when_no ne,placed_energy]; exact low i hi
  refine ⟨u,read,fun i hi => transLe (bound i hi) h.2.2,⟨j,le,?_⟩,bound⟩
  unfold u
  rw [when_yes rfl,vt]

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

open Meter
variable {W : Type} [Meter W]

/-- At the largest word, unconditional addition would wrap to zero.
Already excessive coordinates stay excessive without any addition. -/
def bump (x : W) := if below x (word 58) then plus x (word 1) else x

def upperWord (x : Vec W) : Vec W := ⟨bump x.x,bump x.y,bump x.z⟩

def topRun (o : Nat → Vec W) (q : Nat → W) (n : Nat) :=
  runWord (fun i => upperWord (o i)) q n

theorem bump_cases (x : W) :
    val (bump x) = val x+1 ∨ (58 ≤ val x ∧ val (bump x) = val x) := by
  have t := cutoff (m:=58) (by decide) x
  unfold bump
  cases test x (word 58) with
  | isTrue yes =>
    apply Or.inl
    rw [iteTrue yes]
    have one := fits_number W (n:=1) (by decide)
    have h : val x + val (word 1 : W) ≤ 48674 := by
      rw [one]
      exact Nat.le_trans (show val x+1 ≤ 58 from t.mp yes) (by decide)
    rw [plus_exact _ _ h,one]
  | isFalse no =>
    rw [iteFalse no]
    exact Or.inr ⟨Nat.le_of_not_lt (fun lt => no (t.mpr lt)),rfl⟩

theorem bump_small (x : W) (h : val x < 58) : val (bump x) = val x+1 :=
  (bump_cases x).resolve_right (fun k => Nat.not_lt_of_ge k.1 h)

theorem bump_mono (x : W) : val x ≤ val (bump x) := by
  cases bump_cases x with
  | inl changed => rw [changed]; exact Nat.le_succ _
  | inr same => exact Nat.le_of_eq same.2.symm

theorem clipped_upper (w : Vec W) :
    clipped (level (unpack (upperWord w))) = clipped (level (raised (unpack w))) := by
  obtain ⟨x,y,z⟩ := w
  change clipped (triple (val (bump x)) (val (bump y)) (val (bump z))) =
    clipped (triple (val x+1) (val y+1) (val z+1))
  have reject : ¬ (val x < 58 ∧ val y < 58 ∧ val z < 58) →
      ∀ a b c, val x ≤ a → val y ≤ b → val z ≤ c → 33501 = clipped (triple a b c) := by
    intro bad a b c hx hy hz
    exact outside (fun h => bad ⟨Nat.lt_of_le_of_lt (Nat.le_trans hx h.1) (by decide),
      Nat.lt_succ_of_le (Nat.le_trans hy h.2.1),Nat.lt_succ_of_le (Nat.le_trans hz h.2.2)⟩)
  cases (inferInstance : Decidable (val x < 58 ∧ val y < 58 ∧ val z < 58)) with
  | isTrue ok => rw [bump_small _ ok.1,bump_small _ ok.2.1,bump_small _ ok.2.2]
  | isFalse no =>
    exact (reject no _ _ _ (bump_mono x) (bump_mono y) (bump_mono z)).symm.trans
      (reject no _ _ _ (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _))

theorem lifted_peak (o : Nat → Vec W) (n : Nat) :
    clipped (peak (measures (fun i => upperWord (o i))) n) =
    clipped (peak (tops (measures o)) n) := by
  induction n with
  | zero => exact clipped_upper _
  | succ n ih =>
    rw [peak,peak,← upper_clip,← upper_clip,ih]
    exact congrArg (upper _) (clipped_upper _)

theorem top_split (o : Nat → Vec W) (q : Nat → W) (n : Nat) :
    (Legal (numbers q) n ∧ val (topRun o q n) = clipped (peak (tops (measures o)) n)) ∨
      (¬Legal (numbers q) n ∧ val (topRun o q n) = 33501) := by
  cases run_split (fun i => upperWord (o i)) q n with
  | inl yes => exact Or.inl ⟨yes.1,yes.2.trans (lifted_peak o n)⟩
  | inr no => exact Or.inr no

theorem top_on_legal (o : Nat → Vec W) (q : Nat → W) (n : Nat) (ok : Legal (numbers q) n) :
    val (topRun o q n) = clipped (peak (tops (measures o)) n) :=
  ((top_split o q n).resolve_right (fun h => h.1 ok)).2

theorem top_dominates (o : Nat → Vec Nat) (n : Nat) :
    peak o n ≤ peak (tops o) n := by
  apply (peak_le o n _).mpr
  intro i le
  have e := (peak_le (tops o) n _).mp (Nat.le_refl _) i le
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (weight_mono 28 (Nat.le_succ _))
    (weight_mono 10 (Nat.le_succ _))) (weight_mono 10 (Nat.le_succ _))) e

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

/-- A high register of 33501 makes the imposed cap 33500 closed.
A high register of 33500 excludes its endpoint. Two copies of 33501
describe the empty interval and are the alarm. -/
noncomputable def Decodes [Signs R] (p h : Nat) (t : R) :=
  whole p ≤ t ∧ t < whole h ∧ t ≤ 33500

open Meter
variable {W : Type} [Meter W]

theorem top_alarm (o : Nat → Vec W) (q : Nat → W) (n : Nat)
    (alarm : val (runWord o q n) = 33501) :
    val (topRun o q n) = 33501 := by
  cases top_split o q n with
  | inr bad => exact bad.2
  | inl ok =>
    rw [ok.2]
    have big : 33500 < peak (measures o) n := by
      apply Nat.lt_of_not_ge
      intro low
      have e := ((run_split o q n).resolve_right (fun k => k.1 ok.1)).2
      rw [alarm,clip_small low] at e
      exact Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_of_eq e) low)
    exact clip_large (Nat.lt_of_lt_of_le big (top_dominates _ _))

variable [Signs R]

theorem upper_cut {t : R} (small : t ≤ 33500) (h : Nat) :
    t < whole (clipped h) ↔ t < whole h := by
  cases Nat.lt_or_ge 33500 h with
  | inr le => rw [clip_small le]
  | inl big =>
    rw [clip_large big]
    exact ⟨fun _ => leLtTrans small (whole_strict big),
      fun _ => leLtTrans small (whole_strict (i:=33500) (j:=33501) (by decide))⟩

theorem no_band (t : R) : ¬ Decodes 33501 33501 t :=
  fun h => both_impossible h.2.1 h.1

theorem band_zero (t : R) : Decodes 33500 33501 t ↔ t = 33500 :=
  ⟨fun h => eqLe h.2.2 h.1,fun e => by
    rw [e]
    exact ⟨leSelf _,whole_strict (i:=33500) (j:=33501) (by decide),leSelf _⟩⟩

theorem endpoint_change (S : Type u) [Ring S] [Signs S] :
    Decodes 31908 33501 (33500:S) ∧ ¬ Decodes 31908 33500 (33500:S) :=
  ⟨⟨(whole_order (R:=S) 31908 33500).mpr (by decide),
     whole_strict (i:=33500) (j:=33501) (by decide),leSelf _⟩,
    fun h => both_impossible h.2.1 (leSelf _)⟩

variable [Division R]

noncomputable def pairTruth {b : R} (hb : 3*b=8)
    (o : Nat → Vec Nat) (q : Nat → Nat) (n : Nat) :=
  @ite (Nat × Nat) (Certified b o q n) (certTest hb o q n)
    (peak o n,clipped (peak (tops o) n)) (33501,33501)

/-- Both registers are exact at all times on the entire input space. -/
theorem both_words {b : R} (hb : 3*b=8) (o : Nat → Vec W) (q : Nat → W) (n : Nat) :
    (val (runWord o q n),val (topRun o q n)) = pairTruth hb (measures o) (numbers q) n := by
  unfold pairTruth
  cases certTest hb (measures o) (numbers q) n with
  | isTrue yes =>
    rw [(exact_iff_certified hb o q n).mpr yes,
      top_on_legal o q n ((stable_iff hb _ _).mp yes.1)]
    rfl
  | isFalse no =>
    have alarm := (alarm_iff hb o q n).mpr no
    rw [alarm,top_alarm o q n alarm]
    rfl

theorem band_iff {b : R} (hb : 3*b=8)
    (o : Nat → Vec W) (q : Nat → W) (n : Nat) (t : R) :
    Decodes (val (runWord o q n)) (val (topRun o q n)) t ↔
    Stable b (numbers q) n ∧ Range (measures o) n t := by
  cases certTest hb (measures o) (numbers q) n with
  | isTrue yes =>
    rw [(exact_iff_certified hb o q n).mpr yes,
      top_on_legal o q n ((stable_iff hb _ _).mp yes.1)]
    exact ⟨fun h => ⟨yes.1,h.1,(upper_cut h.2.2 _).mp h.2.1,h.2.2⟩,
      fun h => ⟨h.2.1,(upper_cut h.2.2.2 _).mpr h.2.2.1,h.2.2.2⟩⟩
  | isFalse no =>
    have alarm := (alarm_iff hb o q n).mpr no
    rw [alarm,top_alarm o q n alarm]
    exact ⟨fun h => (no_band t h).elim,fun h => (no ⟨h.1,fun i hi =>
      (inside_place R _).mpr (range_bounded h.2 i hi)⟩).elim⟩

/-- Each sample may independently range over its calibrated cell inside the
ellipsoid. Requiring them to form one trajectory can shrink this set. -/
theorem exact_uncertainty [SquareRoots R] {b : R} (hb : 3*b=8)
    (o : Nat → Vec W) (q : Nat → W) (n : Nat) (t : R) :
    Decodes (val (runWord o q n)) (val (topRun o q n)) t ↔
    Stable b (numbers q) n ∧ Possible o n t := by
  have e := band_iff hb o q n t
  exact ⟨fun h => ⟨(e.mp h).1,(history_values o n t).mpr (e.mp h).2⟩,
    fun h => e.mpr ⟨h.1,possible_range h.2⟩⟩

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

open Meter
variable {W : Type} [Meter W] [Signs R]

theorem lower_attained (o : Nat → Vec W) (n : Nat)
    (ok : BoundedReadings (measures o) n) :
    Possible o n (whole (R:=R) (peak (measures o) n)) := by
  let u := fun i => place (R:=R) (measures o i)
  obtain ⟨j,le,atJ⟩ := peak_attained (measures o) n
  refine ⟨u,fun i _ => placed_record R _,fun i hi => (inside_place R _).mpr (ok i hi),
    ⟨j,le,(placed_energy _).trans (congrArg whole atJ.symm)⟩,?_⟩
  intro i hi
  unfold u
  rw [placed_energy]
  exact (whole_order _ _).mpr ((peak_le (measures o) n _).mp (Nat.le_refl _) i hi)

theorem measured_band {o : Nat → Vec W} {u : Nat → Vec R} {n : Nat} {t : R}
    (read : Records o u n) (bound : ∀ i, i ≤ n → Inside (u i)) (atT : IsMaximum u n t) :
    Decodes (val (measureRun o n)) (val (topRun o (fun _ => word 38472) n)) t := by
  have ok : Legal (numbers (W:=W) (fun _ => word 38472)) n := fun _ _ =>
    Nat.le_of_eq (fits_number W (Nat.le_refl 38472)).symm
  have h := possible_range (o:=o) (n:=n) (t:=t) ⟨u,read,bound,atT⟩
  rw [(recorded_curve read bound).1,top_on_legal o _ n ok]
  exact ⟨h.1,(upper_cut h.2.2 _).mpr h.2.1,h.2.2⟩

theorem continuous_band (d : Calculus R) (b : R) (hb : 3*b=8) (u : R → Vec R)
    (ode : CoordinateDerivative d u (fun t => field 10 28 b (u t))) (a : R)
    (s : Nat → R) (after : ∀ i, a < s i)
    (elapsed : ∀ i, energy 10 28 (u a) ≤ 33500+(s i-a))
    (o : Nat → Vec W) (n : Nat) (read : Records o (fun i => u (s i)) n)
    (t : R) (atT : IsMaximum (fun i => u (s i)) n t) :
    Decodes (val (measureRun o n)) (val (topRun o (fun _ => word 38472) n)) t :=
  measured_band read
    (fun i _ => (global_ellipsoid d b hb u ode a (s i) (after i)).1 (elapsed i)) atT

variable [Division R]

theorem band_exists {b : R} (hb : 3*b=8)
    (o : Nat → Vec W) (q : Nat → W) (n : Nat) :
    (∃ t : R, Decodes (val (runWord o q n)) (val (topRun o q n)) t) ↔
      Certified b (measures o) (numbers q) n := by
  constructor
  · rintro ⟨t,read⟩
    have h := (band_iff hb o q n t).mp read
    exact ⟨h.1,fun i hi => (inside_place R _).mpr (range_bounded h.2 i hi)⟩
  · intro cert
    have ok := ((certified_iff hb _ _ _).mp cert).2
    exact ⟨_,(band_iff hb o q n _).mpr
      ⟨cert.1,possible_range (lower_attained (R:=R) o n ok)⟩⟩

theorem alarm_iff_empty {b : R} (hb : 3*b=8) (o : Nat → Vec W) (q : Nat → W) (n : Nat) :
    val (runWord o q n) = 33501 ↔
      ∀ t : R, ¬ Decodes (val (runWord o q n)) (val (topRun o q n)) t := by
  have e := band_exists hb o q n
  constructor
  · intro alarm t d
    exact (alarm_iff hb o q n).mp alarm (e.mp ⟨t,d⟩)
  · intro empty
    apply (alarm_iff hb o q n).mpr
    intro cert
    obtain ⟨t,h⟩ := e.mpr cert
    exact empty t h

/-- An actual path uses the same initial state, observations and denominators.
Only this implication, from a physical path to the interval, uses the recurrence. -/
theorem actual_band {b : R} (hb : 3*b=8)
    (o : Nat → Vec W) (q : Nat → W) (n : Nat) (u : Vec R) (hu : Inside u)
    (read : Records o (trace b (numbers q) 0 u) n) (t : R)
    (atT : IsMaximum (trace b (numbers q) 0 u) n t) :
    Decodes (val (runWord o q n)) (val (topRun o q n)) t ↔ Stable b (numbers q) n := by
  constructor
  · intro h
    exact ((band_iff hb o q n t).mp h).1
  · intro stable
    have bound : ∀ i, i ≤ n → Inside (trace b (numbers q) 0 u i) := by
      intro i le
      apply stable.2 0 i _ u hu
      rw [Nat.zero_add]
      exact le
    exact (band_iff hb o q n t).mpr ⟨stable,possible_range ⟨_,read,bound,atT⟩⟩

theorem exact_at_every_time {b : R} (hb : 3*b=8)
    (o : Nat → Vec W) (q : Nat → W) (u : Vec R) (hu : Inside u)
    (read : ∀ i, Calibrated (measures o i) (trace b (numbers q) 0 u i)) :
    (∀ n t, IsMaximum (trace b (numbers q) 0 u) n t →
      Decodes (val (runWord o q n)) (val (topRun o q n)) t) ↔
      ∀ i, 38472 ≤ val (q i) := by
  constructor
  · intro h
    apply (all_intervals hb (numbers q)).mp
    intro n
    obtain ⟨t,ht⟩ := has_maximum (trace b (numbers q) 0 u) n
    exact (actual_band hb o q n u hu (fun i _ => read i) t ht).mp (h n t ht)
  · intro h n t ht
    exact (actual_band hb o q n u hu (fun i _ => read i) t ht).mpr
      ((all_intervals hb (numbers q)).mpr h n)

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

/-- The upper code names the open endpoint, or the closed cap when it exceeds it. -/
def face (h : Nat) : Nat := if 33500 < h then 33500 else h

theorem face_le (h : Nat) : face h ≤ h ∧ face h ≤ 33500 := by
  unfold face
  cases Nat.lt_or_ge 33500 h with
  | inl a => rw [iteTrue a]; exact ⟨Nat.le_of_lt a,Nat.le_refl _⟩
  | inr b => rw [iteFalse (Nat.not_lt_of_ge b)]; exact ⟨Nat.le_refl _,b⟩

theorem face_clipped (h : Nat) : face (clipped h) = face h := by
  cases Nat.lt_or_ge 33500 h with
  | inl a => rw [clip_large a]; exact (iteTrue a _ _).symm
  | inr b => rw [clip_small b]

theorem integer_growth (S : Type u) [Ring S] [Signs S] (m : Vec Nat) :
    level (raised m) = level m+(4*slope m+48) := by
  apply whole_unique (R:=S)
  rw [cell_growth,whole_add,whole_add,whole_mul]
  rfl

theorem large_faces (S : Type u) [Ring S] [Signs S] (m : Vec Nat) :
    level m+2480 < face (level (raised m)) ↔ Extreme m := by
  constructor
  · intro wide
    have cap := face_le (level (raised m))
    have low : level m < 31020 := by
      cases Nat.lt_or_ge (level m) 31020 with
      | inl h => exact h
      | inr e =>
        have k : 33500 ≤ level m+2480 := Nat.add_le_add_right e 2480
        exact (Nat.not_lt_of_ge (Nat.le_trans cap.2 k) wide).elim
    apply four_cells (R:=S) m _ (whole_strict low)
    apply Nat.lt_of_not_ge
    intro small
    have k : 4*slope m+48 ≤ 2480 := Nat.add_le_add_right (Nat.mul_le_mul_left 4 small) 48
    have up := cap.1
    have high := Nat.lt_of_lt_of_le wide up
    rw [integer_growth S] at high
    exact Nat.not_lt_of_ge (Nat.add_le_add_left k _) high
  · intro e
    obtain h | h | h | h := e
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide

theorem cell_width (S : Type u) [Ring S] [Signs S] (m : Vec Nat) :
    face (level (raised m)) ≤ level m+2484 := by
  cases Nat.lt_or_ge (level m+2480) (face (level (raised m))) with
  | inr small => exact Nat.le_trans small (Nat.add_le_add_left (by decide : 2480 ≤ 2484) _)
  | inl wide =>
    have data := extreme_data ((large_faces S m).mp wide)
    rw [integer_growth S,data.1]
    exact (face_le _).1

open Meter
variable {W : Type} [Meter W]

theorem interval_width (S : Type u) [Ring S] [Signs S]
    (o : Nat → Vec W) (q : Nat → W) (n : Nat) :
    face (val (topRun o q n)) ≤ val (runWord o q n) + 2484 := by
  cases run_decides o q n with
  | inr bad =>
    rw [bad.2]
    exact Nat.le_trans (face_le _).2 (by decide)
  | inl good =>
    rw [good.2.2,top_on_legal o q n good.1,face_clipped]
    obtain ⟨i,le,atI⟩ := peak_attained (tops (measures o)) n
    rw [atI]
    exact Nat.le_trans (cell_width S (measures o i))
      (Nat.add_le_add_right ((peak_le (measures o) n _).mp (Nat.le_refl _) i le) 2484)

theorem wide_history (S : Type u) [Ring S] [Signs S]
    (o : Nat → Vec W) (q : Nat → W) (n : Nat)
    (wide : val (runWord o q n)+2480 < face (val (topRun o q n))) :
    ∃ i, i ≤ n ∧ Extreme (measures o i) := by
  cases run_decides o q n with
  | inr bad =>
    rw [bad.2] at wide
    exact (Nat.not_lt_of_ge (Nat.le_trans (face_le _).2 (by decide)) wide).elim
  | inl good =>
    rw [good.2.2,top_on_legal o q n good.1,face_clipped] at wide
    obtain ⟨i,le,atI⟩ := peak_attained (tops (measures o)) n
    rw [atI] at wide
    refine ⟨i,le,(large_faces S _).mp ?_⟩
    exact Nat.lt_of_le_of_lt
      (Nat.add_le_add_right ((peak_le (measures o) n _).mp (Nat.le_refl _) i le) 2480) wide

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

def bump16 (x : UInt16) : UInt16 :=
  if x < 58 then x+1 else x

def upperSample16 (x y z : UInt16) : UInt16 :=
  sample16 (bump16 x) (bump16 y) (bump16 z)

def upperStep16 (old q x y z : UInt16) : UInt16 :=
  step16 old q (bump16 x) (bump16 y) (bump16 z)

def bump32 (x : UInt32) : UInt32 :=
  if x < 58 then x+1 else x

def upperSample32 (x y z : UInt32) : UInt32 :=
  sample32 (bump32 x) (bump32 y) (bump32 z)

def upperStep32 (old q x y z : UInt32) : UInt32 :=
  step32 old q (bump32 x) (bump32 y) (bump32 z)

def bump64 (x : UInt64) : UInt64 :=
  if x < 58 then x+1 else x

def upperSample64 (x y z : UInt64) : UInt64 :=
  sample64 (bump64 x) (bump64 y) (bump64 z)

def upperStep64 (old q x y z : UInt64) : UInt64 :=
  step64 old q (bump64 x) (bump64 y) (bump64 z)

theorem bump16_link (x : UInt16) : bump16 x = bump x := rfl

theorem upperSample16_link (x y z : UInt16) :
    upperSample16 x y z = sampleWord (bump x) (bump y) (bump z) := rfl

theorem upperStep16_link (old q x y z : UInt16) :
    upperStep16 old q x y z = stepWord old q (bump x) (bump y) (bump z) := rfl

def top16 (o : Nat → Vec UInt16) (q : Nat → UInt16) : Nat → UInt16
  | 0 => upperSample16 (o 0).x (o 0).y (o 0).z
  | n+1 => upperStep16 (top16 o q n) (q n) (o (n+1)).x (o (n+1)).y (o (n+1)).z

theorem top16_link (o : Nat → Vec UInt16) (q : Nat → UInt16) (n : Nat) :
    top16 o q n = topRun o q n := by
  induction n with
  | zero => exact upperSample16_link _ _ _
  | succ n ih =>
    rw [top16,upperStep16_link,ih]
    rfl

theorem bump32_link (x : UInt32) : bump32 x = bump x := rfl

theorem upperSample32_link (x y z : UInt32) :
    upperSample32 x y z = sampleWord (bump x) (bump y) (bump z) := rfl

theorem upperStep32_link (old q x y z : UInt32) :
    upperStep32 old q x y z = stepWord old q (bump x) (bump y) (bump z) := rfl

def top32 (o : Nat → Vec UInt32) (q : Nat → UInt32) : Nat → UInt32
  | 0 => upperSample32 (o 0).x (o 0).y (o 0).z
  | n+1 => upperStep32 (top32 o q n) (q n) (o (n+1)).x (o (n+1)).y (o (n+1)).z

theorem top32_link (o : Nat → Vec UInt32) (q : Nat → UInt32) (n : Nat) :
    top32 o q n = topRun o q n := by
  induction n with
  | zero => exact upperSample32_link _ _ _
  | succ n ih =>
    rw [top32,upperStep32_link,ih]
    rfl

theorem bump64_link (x : UInt64) : bump64 x = bump x := rfl

theorem upperSample64_link (x y z : UInt64) :
    upperSample64 x y z = sampleWord (bump x) (bump y) (bump z) := rfl

theorem upperStep64_link (old q x y z : UInt64) :
    upperStep64 old q x y z = stepWord old q (bump x) (bump y) (bump z) := rfl

def top64 (o : Nat → Vec UInt64) (q : Nat → UInt64) : Nat → UInt64
  | 0 => upperSample64 (o 0).x (o 0).y (o 0).z
  | n+1 => upperStep64 (top64 o q n) (q n) (o (n+1)).x (o (n+1)).y (o (n+1)).z

theorem top64_link (o : Nat → Vec UInt64) (q : Nat → UInt64) (n : Nat) :
    top64 o q n = topRun o q n := by
  induction n with
  | zero => exact upperSample64_link _ _ _
  | succ n ih =>
    rw [top64,upperStep64_link,ih]
    rfl

theorem open_and_closed :
    sample16 4 55 11 = 31908 ∧ sample16 31 22 4 = 31908 ∧
    upperSample16 4 55 11 = 33500 ∧ upperSample16 31 22 4 = 33501 ∧
    sample16 26 24 25 = 30938 ∧ upperSample16 26 24 25 = 33422 ∧
    upperSample32 4294967295 0 0 = 33501 ∧
    upperStep64 0 38472 18446744073709551615 0 0 = 33501 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem unguarded_raise_fails :
    sample16 ((65535:UInt16)+1) 1 1 = 20 ∧ upperSample16 65535 0 0 = 33501 :=
  ⟨rfl,rfl⟩

theorem width_attained :
    face (upperSample16 26 23 26).toNat = (sample16 26 23 26).toNat + 2484 ∧
    face (upperSample16 26 24 25).toNat = (sample16 26 24 25).toNat + 2484 ∧
    face (upperSample32 26 25 24).toNat = (sample32 26 25 24).toNat + 2484 ∧
    face (upperSample64 26 26 23).toNat = (sample64 26 26 23).toNat + 2484 :=
  ⟨rfl,rfl,rfl,rfl⟩

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

variable [Signs R] [Division R]

theorem combined16 {b : R} (hb : 3*b=8)
    (o : Nat → Vec UInt16) (q : Nat → UInt16) (n : Nat) :
    let l := (run16 o q n).toNat
    let h := (top16 o q n).toNat
    (l,h) = pairTruth hb (measures o) (numbers q) n ∧
    face h ≤ l+2484 ∧
    (l=33501 ↔ ∀ t : R, ¬ Decodes l h t) ∧
    (∀ u : Vec R, Inside u → Records o (trace b (numbers q) 0 u) n →
      ∀ t, IsMaximum (trace b (numbers q) 0 u) n t →
        (Decodes l h t ↔ Stable b (numbers q) n)) ∧
    (∀ [SquareRoots R], ∀ t : R,
      Decodes l h t ↔ Stable b (numbers q) n ∧ Possible o n t) := by
  rw [run16_link,top16_link]
  exact ⟨both_words hb o q n,interval_width R o q n,alarm_iff_empty hb o q n,
    fun u hu read t high => actual_band hb o q n u hu read t high,
    fun t => exact_uncertainty hb o q n t⟩

theorem combined32 {b : R} (hb : 3*b=8)
    (o : Nat → Vec UInt32) (q : Nat → UInt32) (n : Nat) :
    let l := (run32 o q n).toNat
    let h := (top32 o q n).toNat
    (l,h) = pairTruth hb (measures o) (numbers q) n ∧
    face h ≤ l+2484 ∧
    (l=33501 ↔ ∀ t : R, ¬ Decodes l h t) ∧
    (∀ u : Vec R, Inside u → Records o (trace b (numbers q) 0 u) n →
      ∀ t, IsMaximum (trace b (numbers q) 0 u) n t →
        (Decodes l h t ↔ Stable b (numbers q) n)) ∧
    (∀ [SquareRoots R], ∀ t : R,
      Decodes l h t ↔ Stable b (numbers q) n ∧ Possible o n t) := by
  rw [run32_link,top32_link]
  exact ⟨both_words hb o q n,interval_width R o q n,alarm_iff_empty hb o q n,
    fun u hu read t high => actual_band hb o q n u hu read t high,
    fun t => exact_uncertainty hb o q n t⟩

theorem combined64 {b : R} (hb : 3*b=8)
    (o : Nat → Vec UInt64) (q : Nat → UInt64) (n : Nat) :
    let l := (run64 o q n).toNat
    let h := (top64 o q n).toNat
    (l,h) = pairTruth hb (measures o) (numbers q) n ∧
    face h ≤ l+2484 ∧
    (l=33501 ↔ ∀ t : R, ¬ Decodes l h t) ∧
    (∀ u : Vec R, Inside u → Records o (trace b (numbers q) 0 u) n →
      ∀ t, IsMaximum (trace b (numbers q) 0 u) n t →
        (Decodes l h t ↔ Stable b (numbers q) n)) ∧
    (∀ [SquareRoots R], ∀ t : R,
      Decodes l h t ↔ Stable b (numbers q) n ∧ Possible o n t) := by
  rw [run64_link,top64_link]
  exact ⟨both_words hb o q n,interval_width R o q n,alarm_iff_empty hb o q n,
    fun u hu read t high => actual_band hb o q n u hu read t high,
    fun t => exact_uncertainty hb o q n t⟩

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

/-- Nonstationary paths on the third axis. -/
noncomputable def axis (z : R) : Vec R := ⟨0,0,z⟩

noncomputable def drift (b h z : R) := z+h*(0*0-b*z)

theorem axial_step (b h z : R) : euler b h (axis z) = axis (drift b h z) := by
  have x : (0:R)+h*(10*(0-0))=0 := identity (atD (0:R) [h])
      (0+(.var 0 : Expr)*(10*(0-0)))
      (0) rfl
  have y : (0:R)+h*(28*0-0-0*z)=0 := identity (atD (0:R) [h,z])
      (0+(.var 0 : Expr)*(28*0-0-0*(.var 1 : Expr)))
      (0) rfl
  exact congrArg (fun w : Vec R => w) (congr (congr (congrArg (Vec.mk (R:=R)) x) y) rfl)

theorem axial_factor {b h q : R} (hb : 3*b=8) (unit : q*h=1) (z : R) :
    3*q * drift b h z = (3*q-8)*z := by
  unfold drift
  have e : 3*q*(z+h*(0*0-b*z))=3*q*z-(q*h)*(3*b)*z :=
    identity (atD (0:R) [q,z,h,b])
      (3*(.var 0 : Expr)*((.var 1 : Expr)+(.var 2 : Expr)*(0*0-(.var 3 : Expr)*(.var 1 : Expr))))
      (3*(.var 0 : Expr)*(.var 1 : Expr)-((.var 0 : Expr)*(.var 2 : Expr))*(3*(.var 3 : Expr))*(.var 1 : Expr)) rfl
  rw [e,unit,hb]
  exact identity (atD (0:R) [q,z])
      (3*(.var 0 : Expr)*(.var 1 : Expr)-1*8*(.var 1 : Expr))
      ((3*(.var 0 : Expr)-8)*(.var 1 : Expr)) rfl

theorem axial_energy (z : R) : energy 10 28 (axis z) = 10*((56-z)*(56-z)) :=
  identity (atD (0:R) [z])
      (28*(0*0)+10*(0*0)+10*(((.var 0 : Expr)-2*28)*((.var 0 : Expr)-2*28)))
      (10*((56-(.var 0 : Expr))*(56-(.var 0 : Expr)))) rfl

variable [Signs R]

theorem positive_factor {x y : R} (h : Signs.nn x) (t : Signs.pos (x*y)) :
    Signs.pos y := by
  cases Signs.either y with
  | inl yes => exact yes
  | inr no =>
    apply (opposite t _).elim
    rw [show -(x*y)=x*(-y) from identity (atD (0:R) [x,y])
      (-((.var 0 : Expr)*(.var 1 : Expr)))
      ((.var 0 : Expr)*(-(.var 1 : Expr))) rfl]
    exact Signs.mul h no

theorem axial_drop {b h : R} (hb : 3*b=8) {q : Nat}
    (unit : whole q*h=1) (ok : 3 ≤ q) {z : R} (hz : Signs.pos z) :
    Signs.pos (drift b h z) ∧ drift b h z < z := by
  let c : R := 3 * whole q
  have nc : Signs.nn c := Signs.mul (nnInt 3) (whole_nn q)
  have hc : Signs.pos (c-8) := by
    have big : 8 < 3*q := Nat.mul_le_mul_left 3 ok
    have t := whole_strict (R:=R) big
    rw [whole_mul] at t
    exact t
  have eq : c*drift b h z = (c-8)*z := axial_factor hb unit z
  constructor
  · apply positive_factor nc
    rw [eq]
    exact Signs.times hc hz
  · apply positive_factor nc
    let d := drift b h z
    rw [show c*(z-d)=c*z-c*d from identity (atD (0:R) [c,z,d])
      ((.var 0 : Expr)*((.var 1 : Expr)-(.var 2 : Expr)))
      ((.var 0 : Expr)*(.var 1 : Expr)-(.var 0 : Expr)*(.var 2 : Expr)) rfl,eq]
    rw [show c*z-(c-8)*z=8*z from identity (atD (0:R) [c,z])
      ((.var 0 : Expr)*(.var 1 : Expr)-((.var 0 : Expr)-8)*(.var 1 : Expr))
      (8*(.var 1 : Expr)) rfl]
    exact Signs.times (Signs.unit 7) hz

theorem axial_range {z : R} (hz : Signs.pos z) (one : z ≤ 1) :
    Calibrated ⟨0,0,55⟩ (axis z) ∧ energy 10 28 (axis z) < 31360 := by
  have h : (0:R) < 1 := whole_strict (i:=0) (j:=1) (by decide)
  have first : Bin 0 (0:R) := Or.inl ⟨leSelf _,h⟩
  have last : Bin 55 (56-z) := below_integer hz one 55
  constructor
  · refine ⟨first,first,Or.inr ?_⟩
    change (55:R) ≤ -(z-56) ∧ -(z-56) < 56
    rw [show -(z-56)=56-z from identity (atD (0:R) [z])
      (-((.var 0 : Expr)-56))
      (56-(.var 0 : Expr)) rfl]
    show (55:R) ≤ 56-z ∧ 56-z < 56
    constructor
    · show Signs.nn (56-z-55)
      rw [show 56-z-55=1-z from identity (atD (0:R) [z])
      (56-(.var 0 : Expr)-55)
      (1-(.var 0 : Expr)) rfl]
      exact one
    · show Signs.pos (56-(56-z))
      rw [show 56-(56-z)=z from identity (atD (0:R) [z])
      (56-(56-(.var 0 : Expr)))
      ((.var 0 : Expr)) rfl]
      exact hz
  · rw [axial_energy,show (31360:R)=10*(56*56) from identity (atD (0:R) []) 31360 (10*(56*56)) rfl]
    exact strict_scale (Signs.unit 9) (bin_square last)

theorem axial_growth {z w : R} (wz : w < z) (one : z ≤ 1) :
    energy 10 28 (axis z) < energy 10 28 (axis w) := by
  have le : w ≤ 1 := transLe (strictLe wz) one
  have pos : Signs.pos (112-z-w) := by
    rw [show 112-z-w=110+((1-z)+(1-w)) from identity (atD (0:R) [z,w])
      (112-(.var 0 : Expr)-(.var 1 : Expr))
      (110+((1-(.var 0 : Expr))+(1-(.var 1 : Expr)))) rfl]
    exact Signs.plus (Signs.unit 109) (Signs.add one le)
  rw [axial_energy,axial_energy]
  apply strict_scale (Signs.unit 9)
  show Signs.pos ((56-w)*(56-w)-(56-z)*(56-z))
  rw [show (56-w)*(56-w)-(56-z)*(56-z) = (z-w)*(112-z-w) from
    identity (atD (0:R) [w,z])
      ((56-(.var 0 : Expr))*(56-(.var 0 : Expr))-(56-(.var 1 : Expr))*(56-(.var 1 : Expr)))
      (((.var 1 : Expr)-(.var 0 : Expr))*(112-(.var 1 : Expr)-(.var 0 : Expr))) rfl]
  exact Signs.times wz pos

end Lorenz.Sensor

namespace Lorenz.Sensor
open WordRecoveryBasis
open HeatRing (iteTrue iteFalse)
universe u
variable {R : Type u} [Ring R]

def still : Vec Nat := ⟨0,0,55⟩

open Meter
variable {W : Type} [Meter W]

def steady (W : Type) [Meter W] (_ : Nat) : Vec W := encode W still

theorem steady_read (W : Type) [Meter W] (i : Nat) :
    measures (steady W) i = still := unpacks W (Nat.le_of_lt (by decide : 30250 < 33500))

theorem fixed_peak {o : Nat → Vec Nat} {m : Vec Nat} (h : ∀ i, o i = m) (n : Nat) :
    peak o n = level m := by
  obtain ⟨i,_,e⟩ := peak_attained o n
  rw [e,h]

theorem steady_codes (q : Nat → W) (n : Nat) (ok : Legal (numbers q) n) :
    val (runWord (steady W) q n) = 30250 ∧ val (topRun (steady W) q n) = 31398 := by
  have eq := ((run_split (steady W) q n).resolve_right (fun k => k.1 ok)).2
  have high : ∀ i, tops (measures (steady W)) i = raised still :=
    fun i => congrArg raised (steady_read W i)
  rw [eq,top_on_legal _ _ _ ok,fixed_peak (steady_read W),fixed_peak high]
  exact ⟨rfl,rfl⟩

theorem larger_diagonal (a : R) :
    energy 10 28 (diagonal still (1-a)) - 31360 =
    1336*a + (38-2532*a) + 48*(a*a) :=
  identity (atD (0:R) [a])
      (28*((0+(1-(.var 0 : Expr)))*(0+(1-(.var 0 : Expr))))+10*((0+(1-(.var 0 : Expr)))*(0+(1-(.var 0 : Expr))))+
      10*((56+(55+(1-(.var 0 : Expr)))-2*28)*(56+(55+(1-(.var 0 : Expr)))-2*28))-31360)
      (1336*(.var 0 : Expr) + (38-2532*(.var 0 : Expr)) + 48*((.var 0 : Expr)*(.var 0 : Expr))) rfl

variable [Signs R] [Division R]

theorem separated_peak (S : Type u) [Ring S] [Signs S] [Division S]
    (W : Type) [Meter W] (n : Nat) :
    ∃ t : S, Possible (steady W) n t ∧ 31360 < t := by
  obtain ⟨a,pos,le,near⟩ := approach (d:=(38:S)) (Signs.unit 37)
  let r : S := 1-a
  have small : r < 1 := by
    show Signs.pos (1-(1-a))
    rw [show 1-(1-a)=a from identity (atD (0:S) [a]) (1-(1-(.var 0 : Expr))) (.var 0) rfl]
    exact pos
  let v := diagonal still r
  have read : Calibrated still v := on_diagonal still le small
  have hv : Inside v :=
    transLe (strictLe (below_next read)) ((whole_order (R:=S) 31398 33500).mpr (by decide))
  refine ⟨energy 10 28 v,⟨fun _ => v,?_,fun _ _ => hv,
    ⟨n,Nat.le_refl _,rfl⟩,fun _ _ => leSelf _⟩,?_⟩
  · intro i _
    rw [steady_read]
    exact read
  · show Signs.pos (energy 10 28 (diagonal still (1-a)) - 31360)
    rw [larger_diagonal]
    exact Signs.plus (Signs.plus (Signs.times (Signs.unit 1335) pos) near) (Signs.mul (nnInt 48) (Signs.sq a))

theorem along_axis {b : R} (hb : 3*b=8) (q : Nat → Nat) (good : ∀ i, 3 ≤ q i) (n : Nat) :
    ∃ z : R, Signs.pos z ∧ z ≤ 1 ∧ trace b q 0 (axis 1) n = axis z := by
  induction n with
  | zero => exact ⟨1,Signs.unit 0,leSelf _,rfl⟩
  | succ n ih =>
    obtain ⟨z,pos,le,e⟩ := ih
    have low := Nat.lt_of_lt_of_le (by decide : 0 < 3) (good (0+n))
    have step := axial_drop hb (reciprocal_eq low) (good (0+n)) pos
    refine ⟨_,step.1,transLe (strictLe step.2) le,?_⟩
    rw [trace,e,axial_step]

theorem nonstationary {b : R} (hb : 3*b=8) (q : Nat → Nat)
    (good : ∀ i, 3 ≤ q i) (n : Nat) :
    let u := trace b q 0 (axis 1)
    Calibrated still (u n) ∧ energy 10 28 (u n) < 31360 ∧
    energy 10 28 (u n) < energy 10 28 (u (n+1)) := by
  obtain ⟨z,pos,le,e⟩ := along_axis hb q good n
  have low := Nat.lt_of_lt_of_le (by decide : 0 < 3) (good (0+n))
  have step := axial_drop hb (reciprocal_eq low) (good (0+n)) pos
  have t := axial_range pos le
  dsimp only
  rw [trace,e,axial_step]
  exact ⟨t.1,t.2,axial_growth step.2 le⟩

/-- The measured coordinates can stay unchanged forever on a moving path.
An independent sequence with exactly those readings can have a larger peak. -/
theorem resolution_limit {b : R} (hb : 3*b=8) (q : Nat → W)
    (good : ∀ i, 38472 ≤ val (q i)) (n : Nat) :
    let u := trace b (numbers q) 0 (axis 1)
    (Records (steady W) u n ∧ ∀ i, Inside (u i)) ∧
    val (runWord (steady W) q n) = 30250 ∧ val (topRun (steady W) q n) = 31398 ∧
    energy 10 28 (u n) < energy 10 28 (u (n+1)) ∧
    (∃ t : R, Possible (steady W) n t ∧ 31360 < t ∧ ∀ i, energy 10 28 (u i) < t) := by
  have path := nonstationary hb (numbers q)
    (fun i => Nat.le_trans (by decide : 3 ≤ 38472) (good i))
  have eq := steady_codes q n (fun i _ => good i)
  obtain ⟨t,poss,high⟩ := separated_peak R W n
  refine ⟨⟨?_,fun i => transLe (strictLe (path i).2.1)
    ((whole_order (R:=R) 31360 33500).mpr (by decide))⟩,eq.1,eq.2,(path n).2.2,
    ⟨t,poss,high,fun i => ltLeTrans (path i).2.1 (strictLe high)⟩⟩
  intro i _
  rw [steady_read]
  exact (path i).1

theorem moving_maximum {b : R} (hb : 3*b=8) (q : Nat → Nat)
    (good : ∀ i, 3 ≤ q i) (n : Nat) :
    let u := trace b q 0 (axis 1)
    IsMaximum u n (energy 10 28 (u n)) ∧
    30250 ≤ energy 10 28 (u n) ∧ energy 10 28 (u n) < 31360 := by
  let u := trace b q 0 (axis 1)
  have path := nonstationary hb q good
  refine ⟨⟨⟨n,Nat.le_refl _,rfl⟩,?_⟩,?_,(path n).2.1⟩
  · intro i le
    induction le with
    | refl => exact leSelf _
    | @step k _ ih => exact transLe ih (strictLe (path k).2.2)
  · exact read_le_energy (calibrated_observes (path n).1)

/-- The same moving trace can be harmless for q = 3. A restart is not,
so the machine signals immediately after the first attempted step. -/
theorem moving_alarm {b : R} (hb : 3*b=8) (W : Type) [Meter W] (n : Nat) :
    let q : Nat → W := fun _ => word 3
    let u := trace b (numbers q) 0 (axis 1)
    Records (steady W) u (n+1) ∧ Inside (u (n+1)) ∧
    energy 10 28 (u n) < energy 10 28 (u (n+1)) ∧
    val (runWord (steady W) q (n+1)) = 33501 ∧ val (topRun (steady W) q (n+1)) = 33501 := by
  let q : Nat → W := fun _ => word 3
  have eq : ∀ i, numbers q i = 3 := fun _ => fits_number W (by decide)
  have path := nonstationary hb (numbers q) (fun i => Nat.le_of_eq (eq i).symm)
  have bad : ¬ Legal (numbers q) (n+1) := by
    intro ok
    have low := ok 0 (Nat.succ_pos n)
    rw [eq] at low
    exact absurd low (by decide)
  have alarm := ((run_split (steady W) q (n+1)).resolve_left (fun h => bad h.1)).2
  refine ⟨?_,transLe (strictLe (path (n+1)).2.1)
    ((whole_order (R:=R) 31360 33500).mpr (by decide)),(path n).2.2,alarm,top_alarm _ _ _ alarm⟩
  intro i _
  rw [steady_read]
  exact (path i).1

end Lorenz.Sensor

section RationalNumbers
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false
set_option genCtorIdx false
set_option maxRecDepth 16000
set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 0

namespace FLT.Step1

/-! ## 1. Constructive Natural-Number Arithmetic & Structural Euclidean Division -/

theorem ite_prop {P : Prop} [inst : Decidable P] {α : Sort _} {a b : α} (Q : α → Prop)
    (ha : P → Q a) (hb : ¬P → Q b) : Q (ite P a b) := by
  cases inst with | isTrue h => exact ha h | isFalse h => exact hb h

theorem dite_neg_eq {P : Prop} [inst : Decidable P] {α : Sort _} {t : P → α} {e : ¬P → α} (h : ¬P) :
    dite P t e = e h := by
  cases inst with | isTrue hp => exact absurd hp h | isFalse hnp => rfl

theorem nat_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with | zero => rfl | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← nat_mul_assoc, Nat.mul_comm a b, nat_mul_assoc]

theorem nat_add_right_cancel {a b : Nat} (k : Nat) (h : a + k = b + k) : a = b := by
  induction k with | zero => exact h | succ k ih => exact ih (Nat.succ.inj h)

theorem nat_add_left_cancel {a b : Nat} (k : Nat) (h : k + a = k + b) : a = b :=
  nat_add_right_cancel k (by rw [Nat.add_comm a, Nat.add_comm b]; exact h)

theorem nat_succ_ne_zero (n : Nat) : n + 1 ≠ 0 := fun h => Nat.noConfusion h

theorem dvd_refl' (a : Nat) : a ∣ a := ⟨1, (Nat.mul_one a).symm⟩

theorem dvd_trans' {a b c : Nat} : a ∣ b → b ∣ c → a ∣ c
  | ⟨d, hd⟩, ⟨e, he⟩ => ⟨d * e, by rw [he, hd, nat_mul_assoc]⟩

theorem dvd_mul_of_left {a b : Nat} (c : Nat) (h : a ∣ b) : a ∣ b * c := dvd_trans' h (Nat.dvd_mul_right b c)

theorem dvd_add' {a b c : Nat} : a ∣ b → a ∣ c → a ∣ b + c
  | ⟨d, hd⟩, ⟨e, he⟩ => ⟨d + e, by rw [hd, he, Nat.mul_add]⟩

theorem dvd_of_dvd_add {a b c : Nat} (hbc : a ∣ b + c) (hb : a ∣ b) : a ∣ c := by
  obtain ⟨d, hd⟩ := hbc
  obtain ⟨e, he⟩ := hb
  cases a with
  | zero =>
    rw [Nat.zero_mul] at hd he
    rw [he, Nat.zero_add] at hd
    exact ⟨0, hd⟩
  | succ a =>
    have le : e ≤ d := Nat.le_of_mul_le_mul_left (by rw [← he, ← hd]; exact Nat.le_add_right b c) (Nat.succ_pos a)
    obtain ⟨f, hf⟩ := Nat.le.dest le
    refine ⟨f, nat_add_left_cancel b ?_⟩
    rw [hd, ← hf, Nat.mul_add, he]

theorem dvd_le' {a b : Nat} (h : a ∣ b) (hb : 0 < b) : a ≤ b := by
  obtain ⟨c, rfl⟩ := h
  cases c with
  | zero => exact absurd hb (Nat.lt_irrefl 0)
  | succ c => rw [Nat.mul_succ]; exact Nat.le_add_left a (a * c)

theorem dvd_antisymm {a b : Nat} (ha : 0 < a) (hb : 0 < b) (hab : a ∣ b) (hba : b ∣ a) : a = b :=
  Nat.le_antisymm (dvd_le' hab hb) (dvd_le' hba ha)

theorem nat_mul_eq_zero {a b : Nat} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases a with
  | zero => exact Or.inl rfl
  | succ _ =>
    cases b with
    | zero => exact Or.inr rfl
    | succ _ => exact absurd h (nat_succ_ne_zero _)

/-- Structural Euclidean division returns the quotient and the remainder. -/
def natDivModAux (d : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    let qr := natDivModAux d n
    if qr.2 + 1 = d then (qr.1 + 1, 0) else (qr.1, qr.2 + 1)

def natDivMod (a b : Nat) : Nat × Nat :=
  match b with
  | 0 => (0, a)
  | b' + 1 => natDivModAux (b' + 1) a

def natDiv (a b : Nat) : Nat := (natDivMod a b).1
def natMod (a b : Nat) : Nat := (natDivMod a b).2

theorem natDivModAux_spec (d : Nat) (hd : 0 < d) (n : Nat) :
    n = d * (natDivModAux d n).1 + (natDivModAux d n).2 ∧ (natDivModAux d n).2 < d := by
  induction n with
  | zero =>
    show 0 = d * 0 + 0 ∧ 0 < d
    exact ⟨by rw [Nat.mul_zero, Nat.add_zero], hd⟩
  | succ n ih =>
    unfold natDivModAux
    refine ite_prop (fun qr : Nat × Nat => n + 1 = d * qr.1 + qr.2 ∧ qr.2 < d) (fun he => ?_) (fun hne => ?_)
    · refine ⟨?_, hd⟩
      rw [Nat.mul_succ, Nat.add_zero]
      have h1 : n + 1 = d * (natDivModAux d n).1 + ((natDivModAux d n).2 + 1) := by
        rw [← Nat.add_assoc, ← ih.1]
      rw [he] at h1
      exact h1
    · refine ⟨by rw [← Nat.add_assoc, ← ih.1], ?_⟩
      cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt ih.2) with
      | inl hlt => exact hlt
      | inr heq => exact absurd heq hne

theorem natDivMod_eq (a b : Nat) : a = b * natDiv a b + natMod a b := by
  cases b with
  | zero => show a = 0 * 0 + a; rw [Nat.mul_zero, Nat.zero_add]
  | succ b => exact (natDivModAux_spec (b + 1) (Nat.succ_pos b) a).1

theorem natMod_lt (a : Nat) {b : Nat} (hb : 0 < b) : natMod a b < b := by
  cases b with
  | zero => exact absurd hb (Nat.lt_irrefl 0)
  | succ b => exact (natDivModAux_spec (b + 1) (Nat.succ_pos b) a).2

theorem lt_mul_aux {k a b r s : Nat} (hr : r < k) (hab : a < b) : k * a + r < k * b + s :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr (k * a))
    (Nat.le_trans (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k (Nat.succ_le_of_lt hab)) (Nat.le_add_right _ s))

theorem rem_unique {k a b r s : Nat} (hr : r < k) (hs : s < k) (h : k * a + r = k * b + s) : r = s := by
  cases Nat.lt_or_ge a b with
  | inl hab =>
    have h1 : k * a + r < k * b + s := lt_mul_aux hr hab
    rw [h] at h1; exact absurd h1 (Nat.lt_irrefl _)
  | inr hab =>
    cases Nat.eq_or_lt_of_le hab with
    | inl e => rw [e] at h; exact nat_add_left_cancel _ h
    | inr hba =>
      have h1 : k * b + s < k * a + r := lt_mul_aux hs hba
      rw [h] at h1; exact absurd h1 (Nat.lt_irrefl _)

theorem natMod_eq_of_decomp {a b q r : Nat} (hr : r < b) (h : a = b * q + r) : natMod a b = r := by
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  exact rem_unique (natMod_lt a hb) hr ((natDivMod_eq a b).symm.trans h)

theorem natMod_lt_eq {a b : Nat} (h : a < b) : natMod a b = a :=
  natMod_eq_of_decomp h (by rw [Nat.mul_zero, Nat.zero_add])

theorem natMod_add_mul (x k : Nat) {b : Nat} (hb : 0 < b) : natMod (x + b * k) b = natMod x b := by
  refine natMod_eq_of_decomp (q := natDiv x b + k) (natMod_lt x hb) ?_
  have hx := natDivMod_eq x b
  have e : (b * natDiv x b + natMod x b) + b * k = b * (natDiv x b + k) + natMod x b := by
    rw [Nat.mul_add]
    simp only [-eq_self, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> rfl
  rw [← e, ← hx]

theorem natMod_mul_right (b k : Nat) : natMod (b * k) b = 0 := by
  cases b with
  | zero => rw [Nat.zero_mul]; rfl
  | succ b =>
    have h := natMod_add_mul 0 k (Nat.succ_pos b)
    rw [Nat.zero_add] at h
    exact h.trans (natMod_lt_eq (Nat.succ_pos b))

theorem natMod_zero_iff_dvd {a b : Nat} (_hb : 0 < b) : natMod a b = 0 ↔ b ∣ a := by
  refine ⟨fun h => ⟨natDiv a b, ?_⟩, fun ⟨q, hq⟩ => ?_⟩
  · have e := natDivMod_eq a b
    rw [h, Nat.add_zero] at e
    exact e
  · rw [hq]
    exact natMod_mul_right b q

theorem natDiv_mul_of_dvd {a b : Nat} (hb : 0 < b) (h : b ∣ a) : b * natDiv a b = a := by
  have hm : natMod a b = 0 := (natMod_zero_iff_dvd hb).mpr h
  have e := natDivMod_eq a b
  rw [hm, Nat.add_zero] at e
  exact e.symm

/-! ## 2. Balanced-Pair Integers (`Rep`) and `Int` Ring Laws -/

def pp : Int → Nat
  | .ofNat n => n
  | .negSucc _ => 0

def nn : Int → Nat
  | .ofNat _ => 0
  | .negSucc n => n + 1

def Rep (x : Int) (a b : Nat) : Prop := pp x + b = nn x + a

theorem rep_self (x : Int) : Rep x (pp x) (nn x) := Nat.add_comm _ _

theorem rep_split {x : Int} {a b : Nat} (h : Rep x a b) : ∃ k, a = pp x + k ∧ b = nn x + k := by
  cases x with
  | ofNat n => exact ⟨b, (Nat.zero_add a).symm.trans h.symm, (Nat.zero_add b).symm⟩
  | negSucc n => exact ⟨a, (Nat.zero_add a).symm, (Nat.zero_add b).symm.trans h⟩

theorem rep_shift {x : Int} {a b : Nat} (k : Nat) (h : Rep x a b) : Rep x (a + k) (b + k) := by
  unfold Rep at *
  rw [← Nat.add_assoc, h, Nat.add_assoc]

theorem rep_ext {x y : Int} {a b c d : Nat} (hx : Rep x a b) (hy : Rep y c d) (e : a + d = c + b) : x = y := by
  obtain ⟨k, rfl, rfl⟩ := rep_split hx
  obtain ⟨l, rfl, rfl⟩ := rep_split hy
  have e2 : (pp x + nn y) + (k + l) = (pp y + nn x) + (k + l) := by
    simp only [-eq_self, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] at e ⊢
    exact e
  have e3 := nat_add_right_cancel _ e2
  rcases x with m | m <;> rcases y with n | n
  · exact congrArg Int.ofNat e3
  · exact absurd (show m + (n + 1) = 0 + 0 from e3) (nat_succ_ne_zero (m + n))
  · exact absurd (show n + (m + 1) = 0 + 0 from e3.symm) (nat_succ_ne_zero (n + m))
  · rw [Nat.succ.inj ((Nat.zero_add _).symm.trans ((e3 : 0 + (n + 1) = 0 + (m + 1)).trans (Nat.zero_add _)))]

theorem rep_subNatNat (a b : Nat) : Rep (Int.subNatNat a b) a b := by
  induction a generalizing b with
  | zero => cases b with | zero => rfl | succ _ => exact Nat.zero_add _
  | succ a ih =>
    cases b with
    | zero =>
      have e : Int.subNatNat (a + 1) 0 = Int.ofNat (a + 1) := by unfold Int.subNatNat; rw [Nat.zero_sub]; rfl
      rw [e]; exact (Nat.zero_add _).symm
    | succ b =>
      have e : Int.subNatNat (a + 1) (b + 1) = Int.subNatNat a b := by
        unfold Int.subNatNat; rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
      rw [e]; exact congrArg Nat.succ (ih b)

theorem rep_negOfNat (k : Nat) : Rep (Int.negOfNat k) 0 k := by
  cases k with | zero => rfl | succ _ => exact Nat.zero_add _

theorem rep_add_canon (x y : Int) : Rep (x + y) (pp x + pp y) (nn x + nn y) := by
  rcases x with m | m <;> rcases y with n | n
  · exact (Nat.zero_add _).symm
  · show Rep (Int.subNatNat m (n + 1)) (m + 0) (0 + (n + 1)); rw [Nat.add_zero, Nat.zero_add]; exact rep_subNatNat _ _
  · show Rep (Int.subNatNat n (m + 1)) (0 + n) ((m + 1) + 0); rw [Nat.add_zero, Nat.zero_add]; exact rep_subNatNat _ _
  · show 0 + ((m + 1) + (n + 1)) = (m + n + 1 + 1) + (0 + 0); rw [Nat.zero_add, Nat.add_zero, Nat.add_succ, Nat.succ_add]

theorem rep_add {x y : Int} {a b c d : Nat} (hx : Rep x a b) (hy : Rep y c d) : Rep (x + y) (a + c) (b + d) := by
  obtain ⟨k, rfl, rfl⟩ := rep_split hx
  obtain ⟨l, rfl, rfl⟩ := rep_split hy
  have h := rep_shift (k + l) (rep_add_canon x y)
  have e1 : pp x + pp y + (k + l) = pp x + k + (pp y + l) := by
    simp only [-eq_self, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> rfl
  have e2 : nn x + nn y + (k + l) = nn x + k + (nn y + l) := by
    simp only [-eq_self, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> rfl
  rw [e1, e2] at h; exact h

theorem neg_parts (x : Int) : pp (-x) = nn x ∧ nn (-x) = pp x := by
  cases x with
  | ofNat n => cases n with | zero => exact ⟨rfl, rfl⟩ | succ _ => exact ⟨rfl, rfl⟩
  | negSucc _ => exact ⟨rfl, rfl⟩

theorem rep_neg {x : Int} {a b : Nat} (h : Rep x a b) : Rep (-x) b a := by
  unfold Rep at *
  rw [(neg_parts x).1, (neg_parts x).2]; exact h.symm

theorem rep_mul_canon (x y : Int) : Rep (x * y) (pp x * pp y + nn x * nn y) (pp x * nn y + nn x * pp y) := by
  rcases x with m | m <;> rcases y with n | n
  · show m * n + (m * 0 + 0 * n) = 0 + (m * n + 0 * 0)
    rw [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.zero_add]
  · show Rep (Int.negOfNat (m * (n + 1))) (m * 0 + 0 * (n + 1)) (m * (n + 1) + 0 * 0)
    rw [Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.add_zero]; exact rep_negOfNat _
  · show Rep (Int.negOfNat ((m + 1) * n)) (0 * n + (m + 1) * 0) (0 * 0 + (m + 1) * n)
    rw [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.zero_add]; exact rep_negOfNat _
  · show (m + 1) * (n + 1) + (0 * (n + 1) + (m + 1) * 0) = 0 + (0 * 0 + (m + 1) * (n + 1))
    rw [Nat.zero_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.zero_add, Nat.add_zero, Nat.zero_add]

theorem rep_mul {x y : Int} {a b c d : Nat} (hx : Rep x a b) (hy : Rep y c d) :
    Rep (x * y) (a * c + b * d) (a * d + b * c) := by
  obtain ⟨k, rfl, rfl⟩ := rep_split hx
  obtain ⟨l, rfl, rfl⟩ := rep_split hy
  have h := rep_shift (pp x * l + k * pp y + k * l + nn x * l + k * nn y + k * l) (rep_mul_canon x y)
  have e1 : pp x * pp y + nn x * nn y + (pp x * l + k * pp y + k * l + nn x * l + k * nn y + k * l)
      = (pp x + k) * (pp y + l) + (nn x + k) * (nn y + l) := by
    simp only [-eq_self, Nat.mul_add, nat_add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> rfl
  have e2 : pp x * nn y + nn x * pp y + (pp x * l + k * pp y + k * l + nn x * l + k * nn y + k * l)
      = (pp x + k) * (nn y + l) + (nn x + k) * (pp y + l) := by
    simp only [-eq_self, Nat.mul_add, nat_add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> rfl
  rw [e1, e2] at h; exact h

theorem int_add_comm (x y : Int) : x + y = y + x :=
  rep_ext (rep_add (rep_self x) (rep_self y)) (rep_add (rep_self y) (rep_self x))
    (by simp only [-eq_self, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> rfl)

theorem int_add_assoc (x y z : Int) : x + y + z = x + (y + z) :=
  rep_ext (rep_add (rep_add (rep_self x) (rep_self y)) (rep_self z))
    (rep_add (rep_self x) (rep_add (rep_self y) (rep_self z)))
    (by simp only [-eq_self, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> rfl)

theorem int_zero_add (x : Int) : 0 + x = x := by
  cases x with | ofNat n => exact congrArg Int.ofNat (Nat.zero_add n) | negSucc _ => rfl

theorem int_add_zero (x : Int) : x + 0 = x := by rw [int_add_comm, int_zero_add]

theorem int_add_left_neg (x : Int) : -x + x = 0 :=
  rep_ext (rep_add (rep_neg (rep_self x)) (rep_self x)) (rep_self 0)
    (by show nn x + pp x + 0 = 0 + (pp x + nn x); rw [Nat.add_zero, Nat.zero_add, Nat.add_comm])

theorem int_mul_comm (x y : Int) : x * y = y * x :=
  rep_ext (rep_mul (rep_self x) (rep_self y)) (rep_mul (rep_self y) (rep_self x))
    (by simp only [-eq_self, Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> rfl)

theorem int_mul_assoc (x y z : Int) : x * y * z = x * (y * z) :=
  rep_ext (rep_mul (rep_mul (rep_self x) (rep_self y)) (rep_self z))
    (rep_mul (rep_self x) (rep_mul (rep_self y) (rep_self z)))
    (by simp only [-eq_self, Nat.mul_add, nat_add_mul, nat_mul_assoc, Nat.mul_comm, nat_mul_left_comm,
                   Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> rfl)

theorem int_mul_add (x y z : Int) : x * (y + z) = x * y + x * z :=
  rep_ext (rep_mul (rep_self x) (rep_add (rep_self y) (rep_self z)))
    (rep_add (rep_mul (rep_self x) (rep_self y)) (rep_mul (rep_self x) (rep_self z)))
    (by simp only [-eq_self, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> rfl)

theorem int_add_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [int_mul_comm, int_mul_add, int_mul_comm z x, int_mul_comm z y]

theorem int_neg_mul (x y : Int) : -x * y = -(x * y) :=
  rep_ext (rep_mul (rep_neg (rep_self x)) (rep_self y)) (rep_neg (rep_mul (rep_self x) (rep_self y)))
    (by simp only [-eq_self, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> rfl)

theorem int_mul_one (x : Int) : x * 1 = x := by
  cases x with
  | ofNat n => exact congrArg Int.ofNat (Nat.mul_one n)
  | negSucc n => show Int.negOfNat ((n + 1) * 1) = _; rw [Nat.mul_one]; rfl

theorem int_one_mul (x : Int) : 1 * x = x := by rw [int_mul_comm, int_mul_one]
theorem int_mul_zero (x : Int) : x * 0 = 0 := by cases x with | ofNat _ => rfl | negSucc _ => rfl
theorem int_zero_mul (x : Int) : 0 * x = 0 := by rw [int_mul_comm, int_mul_zero]

theorem int_sub_eq_add_neg (x y : Int) : x - y = x + -y := rfl

def intAbs : Int → Nat
  | .ofNat n => n
  | .negSucc n => n + 1

def intSign : Int → Int
  | .ofNat _ => 1
  | .negSucc _ => -1

theorem intAbs_ofNat (n : Nat) : intAbs (Int.ofNat n) = n := rfl

theorem intAbs_eq_zero {x : Int} : intAbs x = 0 ↔ x = 0 := by
  cases x with
  | ofNat n =>
    refine ⟨fun h => congrArg Int.ofNat h, fun h => Int.ofNat.inj h⟩
  | negSucc n =>
    refine ⟨fun h => absurd h (nat_succ_ne_zero n), fun h => Int.noConfusion h⟩

theorem intAbs_pos {x : Int} (hx : x ≠ 0) : 0 < intAbs x :=
  Nat.pos_of_ne_zero (fun h => hx (intAbs_eq_zero.mp h))

theorem intAbs_neg (x : Int) : intAbs (-x) = intAbs x := by
  cases x with
  | ofNat n => cases n with | zero => rfl | succ _ => rfl
  | negSucc _ => rfl

theorem intAbs_negOfNat (k : Nat) : intAbs (Int.negOfNat k) = k := by
  cases k with | zero => rfl | succ _ => rfl

theorem intAbs_mul (x y : Int) : intAbs (x * y) = intAbs x * intAbs y := by
  rcases x with m | m <;> rcases y with n | n
  · rfl
  · exact intAbs_negOfNat (m * (n + 1))
  · exact intAbs_negOfNat ((m + 1) * n)
  · rfl

theorem intSign_mul_abs (x : Int) : intSign x * Int.ofNat (intAbs x) = x := by
  cases x with
  | ofNat n => exact int_one_mul (Int.ofNat n)
  | negSucc n =>
    show (-1 : Int) * Int.ofNat (n + 1) = Int.negSucc n
    rw [int_neg_mul, int_one_mul]
    rfl

theorem intAbs_sign (x : Int) : intAbs (intSign x) = 1 := by
  cases x with | ofNat _ => rfl | negSucc _ => rfl

theorem int_mul_eq_zero {x y : Int} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have habs : intAbs x * intAbs y = 0 := by rw [← intAbs_mul, h]; rfl
  cases nat_mul_eq_zero habs with
  | inl hx => exact Or.inl (intAbs_eq_zero.mp hx)
  | inr hy => exact Or.inr (intAbs_eq_zero.mp hy)

theorem int_one_ne_zero : (1 : Int) ≠ 0 := fun h => nat_succ_ne_zero 0 (Int.ofNat.inj h)

/-! ## 3. Abstract Commutative Rings & Polymorphic Reflective Normaliser `ring_R` -/

universe u v w

class CommRing (R : Type u) extends Zero R, One R, Add R, Neg R, Sub R, Mul R where
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  add_zero : ∀ a : R, a + 0 = a
  add_left_neg : ∀ a : R, -a + a = 0
  sub_eq_add_neg : ∀ a b : R, a - b = a + -b
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, 1 * a = a
  mul_one : ∀ a : R, a * 1 = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : R, (a + b) * c = a * c + b * c

instance instCommRingInt : CommRing Int where
  add_assoc := int_add_assoc
  add_comm := int_add_comm
  zero_add := int_zero_add
  add_zero := int_add_zero
  add_left_neg := int_add_left_neg
  sub_eq_add_neg := int_sub_eq_add_neg
  mul_assoc := int_mul_assoc
  mul_comm := int_mul_comm
  one_mul := int_one_mul
  mul_one := int_mul_one
  left_distrib := int_mul_add
  right_distrib := int_add_mul

section CommRingLaws
variable {R : Type u} [CommRing R]

theorem cr_add_right_neg (a : R) : a + -a = 0 := by
  rw [CommRing.add_comm, CommRing.add_left_neg]

theorem cr_add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (fun t => -a + t) h
  rw [← CommRing.add_assoc, ← CommRing.add_assoc, CommRing.add_left_neg,
      CommRing.zero_add, CommRing.zero_add] at h1
  exact h1

theorem cr_add_left_comm (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← CommRing.add_assoc, CommRing.add_comm a b, CommRing.add_assoc]

theorem cr_mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← CommRing.mul_assoc, CommRing.mul_comm a b, CommRing.mul_assoc]

theorem cr_zero_mul (a : R) : (0 : R) * a = 0 := by
  apply cr_add_left_cancel (a := 0 * a)
  rw [← CommRing.right_distrib, CommRing.add_zero, CommRing.add_zero]

theorem cr_mul_zero (a : R) : a * (0 : R) = 0 := by
  rw [CommRing.mul_comm, cr_zero_mul]

theorem cr_neg_zero : -(0 : R) = 0 := by
  apply cr_add_left_cancel (a := (0 : R))
  rw [cr_add_right_neg, CommRing.add_zero]

theorem cr_neg_eq_of_add_eq_zero {a b : R} (h : a + b = 0) : -a = b := by
  apply cr_add_left_cancel (a := a)
  rw [cr_add_right_neg, h]

theorem cr_neg_neg (a : R) : -(-a) = a :=
  cr_neg_eq_of_add_eq_zero (CommRing.add_left_neg a)

theorem cr_neg_add (a b : R) : -(a + b) = -a + -b := by
  apply cr_neg_eq_of_add_eq_zero
  have e : (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
    simp only [-eq_self, CommRing.add_assoc, CommRing.add_comm, cr_add_left_comm] <;> rfl
  rw [e, cr_add_right_neg, cr_add_right_neg, CommRing.add_zero]

theorem cr_neg_mul (a b : R) : (-a) * b = -(a * b) := by
  symm
  apply cr_neg_eq_of_add_eq_zero
  rw [← CommRing.right_distrib, cr_add_right_neg, cr_zero_mul]

theorem cr_mul_neg (a b : R) : a * (-b) = -(a * b) := by
  rw [CommRing.mul_comm, cr_neg_mul, CommRing.mul_comm]

theorem cr_sub_self (a : R) : a - a = 0 := by
  rw [CommRing.sub_eq_add_neg, cr_add_right_neg]

theorem cr_sub_eq_zero {a b : R} : a - b = 0 ↔ a = b := by
  refine ⟨fun h => ?_, fun h => by rw [h, cr_sub_self]⟩
  have h1 : (a - b) + b = 0 + b := congrArg (fun t => t + b) h
  rw [CommRing.sub_eq_add_neg, CommRing.add_assoc, CommRing.add_left_neg,
      CommRing.add_zero, CommRing.zero_add] at h1
  exact h1

/-- Structural natural exponentiation in any `CommRing`. -/
def rpow (a : R) : Nat → R
  | 0 => 1
  | n + 1 => rpow a n * a

theorem rpow_add (a : R) (m n : Nat) : rpow a (m + n) = rpow a m * rpow a n := by
  induction n with
  | zero => exact (CommRing.mul_one _).symm
  | succ n ih =>
    show rpow a (m + n) * a = rpow a m * (rpow a n * a)
    rw [ih, CommRing.mul_assoc]

/-- Canonical `Nat` embedding into any `CommRing`. -/
def ofNatR : Nat → R
  | 0 => 0
  | n + 1 => ofNatR n + 1

theorem ofNatR_one : (ofNatR 1 : R) = 1 := CommRing.zero_add 1

theorem ofNatR_add (m n : Nat) : (ofNatR (m + n) : R) = ofNatR m + ofNatR n := by
  induction n with
  | zero => exact (CommRing.add_zero _).symm
  | succ n ih =>
    show ofNatR (m + n) + 1 = ofNatR m + (ofNatR n + 1)
    rw [ih, CommRing.add_assoc]

theorem ofNatR_mul (m n : Nat) : (ofNatR (m * n) : R) = ofNatR m * ofNatR n := by
  induction n with
  | zero => rw [Nat.mul_zero]; exact (cr_mul_zero _).symm
  | succ n ih =>
    show ofNatR (m * n + m) = ofNatR m * (ofNatR n + 1)
    rw [ofNatR_add, ih, CommRing.left_distrib, CommRing.mul_one]

theorem ofNatR_subNatNat (a b : Nat) :
    (match Int.subNatNat a b with | .ofNat k => ofNatR k | .negSucc k => -ofNatR (k + 1) : R)
      = ofNatR a + -ofNatR b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => show (0 : R) = 0 + -0; rw [cr_neg_zero, CommRing.add_zero]
    | succ b => show -(ofNatR (b + 1) : R) = 0 + -ofNatR (b + 1); rw [CommRing.zero_add]
  | succ a ih =>
    cases b with
    | zero =>
      have e : Int.subNatNat (a + 1) 0 = Int.ofNat (a + 1) := by unfold Int.subNatNat; rw [Nat.zero_sub]; rfl
      rw [e]; show ofNatR (a + 1) = ofNatR (a + 1) + -(0 : R)
      rw [cr_neg_zero, CommRing.add_zero]
    | succ b =>
      have e : Int.subNatNat (a + 1) (b + 1) = Int.subNatNat a b := by
        unfold Int.subNatNat; rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
      rw [e, ih b]
      show ofNatR a + -ofNatR b = (ofNatR a + 1) + -(ofNatR b + 1)
      rw [cr_neg_add]
      have cancel1 : (ofNatR a + 1 : R) + (-ofNatR b + -1) = (ofNatR a + -ofNatR b) + (1 + -1) := by
        simp only [-eq_self, CommRing.add_assoc, CommRing.add_comm, cr_add_left_comm] <;> rfl
      rw [cancel1, cr_add_right_neg, CommRing.add_zero]

/-- Canonical `Int` embedding into any `CommRing`. -/
def ofInt : Int → R
  | .ofNat n => ofNatR n
  | .negSucc n => -ofNatR (n + 1)

theorem ofInt_zero : (ofInt 0 : R) = 0 := rfl
theorem ofInt_one : (ofInt 1 : R) = 1 := ofNatR_one

theorem ofInt_negOfNat (k : Nat) : (ofInt (Int.negOfNat k) : R) = -ofNatR k := by
  cases k with
  | zero => exact cr_neg_zero.symm
  | succ _ => rfl

theorem ofInt_neg (x : Int) : (ofInt (-x) : R) = -ofInt x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact cr_neg_zero.symm
    | succ _ => rfl
  | negSucc n =>
    show ofNatR (n + 1) = -(-ofNatR (n + 1))
    exact (cr_neg_neg _).symm

theorem ofInt_add (x y : Int) : (ofInt (x + y) : R) = ofInt x + ofInt y := by
  rcases x with m | m <;> rcases y with n | n
  · exact ofNatR_add m n
  · exact ofNatR_subNatNat m (n + 1)
  · show (match Int.subNatNat n (m + 1) with | .ofNat k => ofNatR k | .negSucc k => -ofNatR (k + 1) : R)
      = -ofNatR (m + 1) + ofNatR n
    rw [CommRing.add_comm (-ofNatR (m + 1)) (ofNatR n)]
    exact ofNatR_subNatNat n (m + 1)
  · have hm : m + n + 1 + 1 = (m + 1) + (n + 1) := by
      simp only [-eq_self, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> rfl
    show -(ofNatR (m + n + 1 + 1) : R) = -ofNatR (m + 1) + -ofNatR (n + 1)
    rw [hm, ofNatR_add, cr_neg_add]

theorem ofInt_mul (x y : Int) : (ofInt (x * y) : R) = ofInt x * ofInt y := by
  rcases x with m | m <;> rcases y with n | n
  · exact ofNatR_mul m n
  · show (ofInt (Int.negOfNat (m * (n + 1))) : R) = ofNatR m * -ofNatR (n + 1)
    rw [ofInt_negOfNat, ofNatR_mul, cr_mul_neg]
  · show (ofInt (Int.negOfNat ((m + 1) * n)) : R) = -ofNatR (m + 1) * ofNatR n
    rw [ofInt_negOfNat, ofNatR_mul, cr_neg_mul]
  · show ofNatR ((m + 1) * (n + 1)) = -ofNatR (m + 1) * -ofNatR (n + 1)
    rw [cr_neg_mul, cr_mul_neg, cr_neg_neg, ofNatR_mul]

end CommRingLaws

/-! ### Polymorphic Reflective Polynomial Normaliser over `CommRing R` -/

inductive Ex where
  | var : Nat → Ex
  | cst : Int → Ex
  | add : Ex → Ex → Ex
  | sub : Ex → Ex → Ex
  | mul : Ex → Ex → Ex
  | neg : Ex → Ex
  | pow : Ex → Nat → Ex

def mulMon : List Nat → List Nat → List Nat
  | [], m => m
  | k :: m, [] => k :: m
  | a :: m, b :: n => (a + b) :: mulMon m n

def varMon : Nat → List Nat
  | 0 => [1]
  | i + 1 => 0 :: varMon i

def monLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: m, b :: n => if a = b then monLt m n else Nat.blt a b

def ins (c : Int) (m : List Nat) : List (Int × List Nat) → List (Int × List Nat)
  | [] => if c = 0 then [] else [(c, m)]
  | t :: p =>
    if m = t.2 then (if c + t.1 = 0 then p else (c + t.1, t.2) :: p)
    else if monLt m t.2 = true then (if c = 0 then t :: p else (c, m) :: t :: p)
    else t :: ins c m p

def addP : List (Int × List Nat) → List (Int × List Nat) → List (Int × List Nat)
  | [], q => q
  | t :: p, q => ins t.1 t.2 (addP p q)

def negP : List (Int × List Nat) → List (Int × List Nat)
  | [] => []
  | t :: p => (-t.1, t.2) :: negP p

def mulT (c : Int) (m : List Nat) : List (Int × List Nat) → List (Int × List Nat)
  | [] => []
  | t :: p => ins (c * t.1) (mulMon m t.2) (mulT c m p)

def mulP : List (Int × List Nat) → List (Int × List Nat) → List (Int × List Nat)
  | [], _ => []
  | t :: p, q => addP (mulT t.1 t.2 q) (mulP p q)

def powP (p : List (Int × List Nat)) : Nat → List (Int × List Nat)
  | 0 => [(1, [])]
  | n + 1 => mulP (powP p n) p

def norm : Ex → List (Int × List Nat)
  | .var i => [(1, varMon i)]
  | .cst c => if c = 0 then [] else [(c, [])]
  | .add a b => addP (norm a) (norm b)
  | .sub a b => addP (norm a) (negP (norm b))
  | .mul a b => mulP (norm a) (norm b)
  | .neg a => negP (norm a)
  | .pow a n => powP (norm a) n

section PolyNormSoundness
variable {R : Type u} [CommRing R]

def ctxR : List R → Nat → R
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, n + 1 => ctxR l n

def Ex.evalR (ρ : Nat → R) : Ex → R
  | .var i => ρ i
  | .cst c => ofInt c
  | .add a b => a.evalR ρ + b.evalR ρ
  | .sub a b => a.evalR ρ - b.evalR ρ
  | .mul a b => a.evalR ρ * b.evalR ρ
  | .neg a => -a.evalR ρ
  | .pow a n => rpow (a.evalR ρ) n

def evalMonR : (Nat → R) → List Nat → R
  | _, [] => 1
  | ρ, k :: m => rpow (ρ 0) k * evalMonR (fun i => ρ (i + 1)) m

def evalPR (ρ : Nat → R) : List (Int × List Nat) → R
  | [] => 0
  | t :: p => ofInt t.1 * evalMonR ρ t.2 + evalPR ρ p

theorem evalMonR_mul (m n : List Nat) : ∀ ρ : Nat → R, evalMonR ρ (mulMon m n) = evalMonR ρ m * evalMonR ρ n := by
  induction m generalizing n with
  | nil => intro ρ; exact (CommRing.one_mul _).symm
  | cons a m ih =>
    cases n with
    | nil => intro ρ; exact (CommRing.mul_one _).symm
    | cons b n =>
      intro ρ
      show rpow (ρ 0) (a + b) * evalMonR _ (mulMon m n) = rpow (ρ 0) a * evalMonR _ m * (rpow (ρ 0) b * evalMonR _ n)
      rw [rpow_add, ih]
      simp only [-eq_self, CommRing.mul_assoc, CommRing.mul_comm, cr_mul_left_comm] <;> rfl

theorem evalMonR_var (i : Nat) : ∀ ρ : Nat → R, evalMonR ρ (varMon i) = ρ i := by
  induction i with
  | zero => intro ρ; show (1 * ρ 0) * 1 = ρ 0; rw [CommRing.one_mul, CommRing.mul_one]
  | succ i ih => intro ρ; show 1 * evalMonR _ (varMon i) = _; rw [CommRing.one_mul, ih]

theorem evalPR_ins (ρ : Nat → R) (c : Int) (m : List Nat) (p : List (Int × List Nat)) :
    evalPR ρ (ins c m p) = ofInt c * evalMonR ρ m + evalPR ρ p := by
  induction p with
  | nil =>
    refine ite_prop (fun r => evalPR ρ r = ofInt c * evalMonR ρ m + 0) (fun h => ?_) (fun _ => rfl)
    rw [h, ofInt_zero, cr_zero_mul, CommRing.add_zero]; rfl
  | cons t p ih =>
    refine ite_prop (fun r => evalPR ρ r = ofInt c * evalMonR ρ m + (ofInt t.1 * evalMonR ρ t.2 + evalPR ρ p))
      (fun hm => ?_) (fun _ => ?_)
    · rw [hm]
      refine ite_prop (fun r => evalPR ρ r = ofInt c * evalMonR ρ t.2 + (ofInt t.1 * evalMonR ρ t.2 + evalPR ρ p))
        (fun h0 => ?_) (fun _ => ?_)
      · rw [← CommRing.add_assoc, ← CommRing.right_distrib, ← ofInt_add, h0, ofInt_zero, cr_zero_mul, CommRing.zero_add]
      · show ofInt (c + t.1) * evalMonR ρ t.2 + evalPR ρ p = _
        rw [ofInt_add, CommRing.right_distrib, CommRing.add_assoc]
    · refine ite_prop (fun r => evalPR ρ r = ofInt c * evalMonR ρ m + (ofInt t.1 * evalMonR ρ t.2 + evalPR ρ p))
        (fun _ => ?_) (fun _ => ?_)
      · refine ite_prop (fun r => evalPR ρ r = ofInt c * evalMonR ρ m + (ofInt t.1 * evalMonR ρ t.2 + evalPR ρ p))
          (fun h0 => ?_) (fun _ => rfl)
        rw [h0, ofInt_zero, cr_zero_mul, CommRing.zero_add]; rfl
      · show ofInt t.1 * evalMonR ρ t.2 + evalPR ρ (ins c m p) = _
        rw [ih, cr_add_left_comm]

theorem evalPR_add (ρ : Nat → R) (p q : List (Int × List Nat)) :
    evalPR ρ (addP p q) = evalPR ρ p + evalPR ρ q := by
  induction p with
  | nil => exact (CommRing.zero_add _).symm
  | cons t p ih =>
    show evalPR ρ (ins t.1 t.2 (addP p q)) = (ofInt t.1 * evalMonR ρ t.2 + evalPR ρ p) + evalPR ρ q
    rw [evalPR_ins, ih, CommRing.add_assoc]

theorem evalPR_neg (ρ : Nat → R) (p : List (Int × List Nat)) :
    evalPR ρ (negP p) = -evalPR ρ p := by
  induction p with
  | nil => exact cr_neg_zero.symm
  | cons t p ih =>
    show ofInt (-t.1) * evalMonR ρ t.2 + evalPR ρ (negP p) = -(ofInt t.1 * evalMonR ρ t.2 + evalPR ρ p)
    rw [ofInt_neg, cr_neg_mul, ih, cr_neg_add]

theorem evalPR_mulT (ρ : Nat → R) (c : Int) (m : List Nat) (p : List (Int × List Nat)) :
    evalPR ρ (mulT c m p) = ofInt c * evalMonR ρ m * evalPR ρ p := by
  induction p with
  | nil => exact (cr_mul_zero _).symm
  | cons t p ih =>
    show evalPR ρ (ins (c * t.1) (mulMon m t.2) (mulT c m p)) = _
    rw [evalPR_ins, ih, evalMonR_mul, ofInt_mul]
    show _ = ofInt c * evalMonR ρ m * (ofInt t.1 * evalMonR ρ t.2 + evalPR ρ p)
    rw [CommRing.left_distrib]
    simp only [-eq_self, CommRing.mul_assoc, CommRing.mul_comm, cr_mul_left_comm] <;> rfl

theorem evalPR_mul (ρ : Nat → R) (p q : List (Int × List Nat)) :
    evalPR ρ (mulP p q) = evalPR ρ p * evalPR ρ q := by
  induction p with
  | nil => exact (cr_zero_mul _).symm
  | cons t p ih =>
    show evalPR ρ (addP (mulT t.1 t.2 q) (mulP p q)) = (ofInt t.1 * evalMonR ρ t.2 + evalPR ρ p) * evalPR ρ q
    rw [evalPR_add, evalPR_mulT, ih, CommRing.right_distrib]

theorem evalPR_pow (ρ : Nat → R) (p : List (Int × List Nat)) (n : Nat) :
    evalPR ρ (powP p n) = rpow (evalPR ρ p) n := by
  induction n with
  | zero =>
    show ofInt 1 * 1 + 0 = 1
    rw [ofInt_one, CommRing.mul_one, CommRing.add_zero]
  | succ n ih =>
    show evalPR ρ (mulP (powP p n) p) = rpow (evalPR ρ p) n * evalPR ρ p
    rw [evalPR_mul, ih]

theorem norm_ok_R (ρ : Nat → R) (e : Ex) : evalPR ρ (norm e) = e.evalR ρ := by
  induction e with
  | var i =>
    show ofInt 1 * evalMonR ρ (varMon i) + 0 = ρ i
    rw [ofInt_one, evalMonR_var, CommRing.one_mul, CommRing.add_zero]
  | cst c =>
    refine ite_prop (fun r => evalPR ρ r = ofInt c) (fun h => ?_) (fun _ => ?_)
    · rw [h, ofInt_zero]; rfl
    · show ofInt c * 1 + 0 = ofInt c; rw [CommRing.mul_one, CommRing.add_zero]
  | add a b iha ihb => show evalPR ρ (addP _ _) = _; rw [evalPR_add, iha, ihb]; rfl
  | sub a b iha ihb =>
    show evalPR ρ (addP _ (negP _)) = a.evalR ρ - b.evalR ρ
    rw [evalPR_add, evalPR_neg, iha, ihb, CommRing.sub_eq_add_neg]
  | mul a b iha ihb => show evalPR ρ (mulP _ _) = _; rw [evalPR_mul, iha, ihb]; rfl
  | neg a iha => show evalPR ρ (negP _) = _; rw [evalPR_neg, iha]; rfl
  | pow a n iha => show evalPR ρ (powP _ n) = _; rw [evalPR_pow, iha]; rfl

theorem ring_ok_R (ρ : Nat → R) (a b : Ex) (h : norm a = norm b) : a.evalR ρ = b.evalR ρ := by
  rw [← norm_ok_R ρ a, ← norm_ok_R ρ b, h]

class FindR (l : List R) (x : R) (i : outParam Nat) : Prop where
  ok : ctxR l i = x

instance findRHead (x : R) (l : List R) : FindR (x :: l) x 0 := ⟨rfl⟩
instance findRTail (x y : R) (l : List R) (i : Nat) [f : FindR l x i] : FindR (y :: l) x (i + 1) := ⟨f.ok⟩

class ReifyR (l : List R) (x : R) (e : outParam Ex) : Prop where
  ok : e.evalR (ctxR l) = x

instance (priority := 100) reifyRZero (l : List R) : ReifyR l (0 : R) (.cst 0) := ⟨rfl⟩
instance (priority := 100) reifyROne (l : List R) : ReifyR l (1 : R) (.cst 1) := ⟨ofInt_one⟩

instance (priority := 90) reifyRAdd (l : List R) (a b : R) (ea eb : Ex) [ra : ReifyR l a ea] [rb : ReifyR l b eb] :
    ReifyR l (a + b) (.add ea eb) := ⟨by show ea.evalR (ctxR l) + eb.evalR (ctxR l) = a + b; rw [ra.ok, rb.ok]⟩

instance (priority := 90) reifyRSub (l : List R) (a b : R) (ea eb : Ex) [ra : ReifyR l a ea] [rb : ReifyR l b eb] :
    ReifyR l (a - b) (.sub ea eb) := ⟨by show ea.evalR (ctxR l) - eb.evalR (ctxR l) = a - b; rw [ra.ok, rb.ok]⟩

instance (priority := 90) reifyRMul (l : List R) (a b : R) (ea eb : Ex) [ra : ReifyR l a ea] [rb : ReifyR l b eb] :
    ReifyR l (a * b) (.mul ea eb) := ⟨by show ea.evalR (ctxR l) * eb.evalR (ctxR l) = a * b; rw [ra.ok, rb.ok]⟩

instance (priority := 90) reifyRNeg (l : List R) (a : R) (ea : Ex) [ra : ReifyR l a ea] :
    ReifyR l (-a) (.neg ea) := ⟨by show -ea.evalR (ctxR l) = -a; rw [ra.ok]⟩

instance (priority := 20) reifyRAtom (l : List R) (x : R) (i : Nat) [f : FindR l x i] :
    ReifyR l x (.var i) := ⟨f.ok⟩

/-- Polymorphic commutative-ring identity prover over ANY `CommRing R`. -/
theorem ring_R (l : List R) (a b : R) {ea eb : Ex} [ra : ReifyR l a ea] [rb : ReifyR l b eb]
    (h : decide (norm ea = norm eb) = true) : a = b := by
  rw [← ra.ok, ← rb.ok]
  exact ring_ok_R (ctxR l) ea eb (of_decide_eq_true h)

end PolyNormSoundness

instance (priority := 10) reifyCastMul (l : List Int) (a b : Nat) (ea eb : Ex)
    [ra : ReifyR l (Int.ofNat a) ea] [rb : ReifyR l (Int.ofNat b) eb] :
    ReifyR l (Int.ofNat (a * b)) (.mul ea eb) :=
  ⟨by show ea.evalR (ctxR l) * eb.evalR (ctxR l) = _; rw [ra.ok, rb.ok]; rfl⟩

/-! ## 4. Integral domains and fields -/

/-- A nontrivial commutative ring with no zero divisors. -/
class IntegralDomain (R : Type u) extends CommRing R where
  one_ne_zero : (1 : R) ≠ 0
  eq_zero_or_eq_zero_of_mul_eq_zero : ∀ {a b : R}, a * b = 0 → a = 0 ∨ b = 0

instance instIntegralDomainInt : IntegralDomain Int where
  one_ne_zero := int_one_ne_zero
  eq_zero_or_eq_zero_of_mul_eq_zero := int_mul_eq_zero

section DomainLaws
variable {R : Type u} [IntegralDomain R]

theorem dom_mul_left_cancel {a b c : R} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have hsub : a * (b - c) = 0 := by
    rw [CommRing.sub_eq_add_neg, CommRing.left_distrib, cr_mul_neg, h, cr_add_right_neg]
  cases IntegralDomain.eq_zero_or_eq_zero_of_mul_eq_zero hsub with
  | inl ha0 => exact absurd ha0 ha
  | inr hbc => exact cr_sub_eq_zero.mp hbc

theorem dom_mul_right_cancel {a b c : R} (ha : a ≠ 0) (h : b * a = c * a) : b = c :=
  dom_mul_left_cancel ha (by rw [CommRing.mul_comm a b, CommRing.mul_comm a c]; exact h)

end DomainLaws

/-! ## 5. Extended Euclidean algorithm and divisibility -/

/-- Structural Extended Euclidean Algorithm on `Nat`. -/
def egcdAux : Nat → Nat → Nat → Int × Int × Nat
  | _, a, 0 => (1, 0, a)
  | 0, a, _ + 1 => (1, 0, a)
  | fuel + 1, a, b + 1 =>
    let q := natDiv a (b + 1)
    let r := natMod a (b + 1)
    let res := egcdAux fuel (b + 1) r
    (res.2.1, res.1 - res.2.1 * Int.ofNat q, res.2.2)

def egcdNat (a b : Nat) : Int × Int × Nat := egcdAux b a b
def gcdNat (a b : Nat) : Nat := (egcdNat a b).2.2

theorem egcdAux_spec (fuel : Nat) :
    ∀ a b : Nat, b ≤ fuel →
      let res := egcdAux fuel a b
      res.1 * Int.ofNat a + res.2.1 * Int.ofNat b = Int.ofNat res.2.2 ∧
      res.2.2 ∣ a ∧ res.2.2 ∣ b ∧
      ∀ d : Nat, d ∣ a → d ∣ b → d ∣ res.2.2 := by
  induction fuel with
  | zero =>
    intro a b hb
    cases b with
    | zero =>
      refine ⟨?_, dvd_refl' a, ⟨0, rfl⟩, fun d hda _ => hda⟩
      show 1 * Int.ofNat a + 0 * 0 = Int.ofNat a
      exact ring_R [Int.ofNat a] _ _ (by decide)
    | succ b => exact absurd hb (Nat.not_le_of_gt (Nat.succ_pos b))
  | succ fuel ih =>
    intro a b hb
    cases b with
    | zero =>
      refine ⟨?_, dvd_refl' a, ⟨0, rfl⟩, fun d hda _ => hda⟩
      show 1 * Int.ofNat a + 0 * 0 = Int.ofNat a
      exact ring_R [Int.ofNat a] _ _ (by decide)
    | succ b =>
      unfold egcdAux
      have hbpos : 0 < b + 1 := Nat.succ_pos b
      have hrlt : natMod a (b + 1) < b + 1 := natMod_lt a hbpos
      have hrle : natMod a (b + 1) ≤ fuel := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hrlt hb)
      have hrec := ih (b + 1) (natMod a (b + 1)) hrle
      obtain ⟨hbez, hdvd_b1, hdvd_r, hmax⟩ := hrec
      have ha_eq : a = (b + 1) * natDiv a (b + 1) + natMod a (b + 1) := natDivMod_eq a (b + 1)
      have ha_int : Int.ofNat a = Int.ofNat (b + 1) * Int.ofNat (natDiv a (b + 1)) + Int.ofNat (natMod a (b + 1)) := by
        conv => lhs; rw [ha_eq]
        rfl
      refine ⟨?_, ?_, hdvd_b1, ?_⟩
      · have step_bez :
            (egcdAux fuel (b + 1) (natMod a (b + 1))).2.1 * Int.ofNat a +
              ((egcdAux fuel (b + 1) (natMod a (b + 1))).1 -
                (egcdAux fuel (b + 1) (natMod a (b + 1))).2.1 * Int.ofNat (natDiv a (b + 1))) *
                  Int.ofNat (b + 1)
            = (egcdAux fuel (b + 1) (natMod a (b + 1))).1 * Int.ofNat (b + 1) +
                (egcdAux fuel (b + 1) (natMod a (b + 1))).2.1 * Int.ofNat (natMod a (b + 1)) := by
          conv => lhs; rw [ha_int]
          exact ring_R
            [(egcdAux fuel (b + 1) (natMod a (b + 1))).1,
             (egcdAux fuel (b + 1) (natMod a (b + 1))).2.1,
             Int.ofNat (b + 1), Int.ofNat (natDiv a (b + 1)), Int.ofNat (natMod a (b + 1))]
            _ _ (by decide)
        exact step_bez.trans hbez
      · have hdvd_sum : (egcdAux fuel (b + 1) (natMod a (b + 1))).2.2 ∣
            (b + 1) * natDiv a (b + 1) + natMod a (b + 1) :=
          dvd_add' (dvd_mul_of_left _ hdvd_b1) hdvd_r
        rw [← ha_eq] at hdvd_sum
        exact hdvd_sum
      · intro d hda hdb
        apply hmax d hdb
        apply dvd_of_dvd_add (b := (b + 1) * natDiv a (b + 1))
        · rw [← ha_eq]; exact hda
        · exact dvd_mul_of_left _ hdb

theorem egcdNat_bezout (a b : Nat) :
    (egcdNat a b).1 * Int.ofNat a + (egcdNat a b).2.1 * Int.ofNat b = Int.ofNat (gcdNat a b) :=
  (egcdAux_spec b a b (Nat.le_refl b)).1

theorem gcdNat_dvd_left (a b : Nat) : gcdNat a b ∣ a :=
  (egcdAux_spec b a b (Nat.le_refl b)).2.1

theorem gcdNat_dvd_right (a b : Nat) : gcdNat a b ∣ b :=
  (egcdAux_spec b a b (Nat.le_refl b)).2.2.1

theorem dvd_gcdNat {d a b : Nat} (ha : d ∣ a) (hb : d ∣ b) : d ∣ gcdNat a b :=
  (egcdAux_spec b a b (Nat.le_refl b)).2.2.2 d ha hb

theorem gcdNat_pos_right (a : Nat) {b : Nat} (hb : 0 < b) : 0 < gcdNat a b := by
  cases h : gcdNat a b with
  | zero =>
    obtain ⟨k, hk⟩ := gcdNat_dvd_right a b
    rw [h, Nat.zero_mul] at hk
    rw [hk] at hb
    exact absurd hb (Nat.lt_irrefl 0)
  | succ g => exact Nat.succ_pos g

/-- Gauss's coprime divisibility lemma proved directly from Bezout's identity. -/
theorem coprime_dvd_of_dvd_mul {a b c : Nat} (hcop : gcdNat a b = 1) (hdvd : b ∣ a * c) : b ∣ c := by
  obtain ⟨k, hk⟩ := hdvd
  have hbez := egcdNat_bezout a b
  rw [hcop] at hbez
  let u := (egcdNat a b).1
  let v := (egcdNat a b).2.1
  have hc : Int.ofNat b * (u * Int.ofNat k + v * Int.ofNat c) = Int.ofNat c := by
    have hmul : (u * Int.ofNat a + v * Int.ofNat b) * Int.ofNat c = 1 * Int.ofNat c :=
      congrArg (fun t => t * Int.ofNat c) hbez
    have hprod : Int.ofNat a * Int.ofNat c = Int.ofNat b * Int.ofNat k := by
      show Int.ofNat (a * c) = Int.ofNat (b * k)
      exact congrArg Int.ofNat hk
    have hlhs : (u * Int.ofNat a + v * Int.ofNat b) * Int.ofNat c =
        u * (Int.ofNat a * Int.ofNat c) + Int.ofNat b * (v * Int.ofNat c) :=
      ring_R [u, v, Int.ofNat a, Int.ofNat b, Int.ofNat c] _ _ (by decide)
    rw [hlhs, hprod, int_one_mul] at hmul
    have hrhs : Int.ofNat b * (u * Int.ofNat k + v * Int.ofNat c) =
        u * (Int.ofNat b * Int.ofNat k) + Int.ofNat b * (v * Int.ofNat c) :=
      ring_R [u, v, Int.ofNat b, Int.ofNat k, Int.ofNat c] _ _ (by decide)
    exact hrhs.trans hmul
  have habs := congrArg intAbs hc
  rw [intAbs_mul, intAbs_ofNat, intAbs_ofNat] at habs
  exact ⟨intAbs (u * Int.ofNat k + v * Int.ofNat c), habs.symm⟩

/-! ## 6. Reduced fractions with positive denominator -/

/-- Exact canonical reduced rational number (`den > 0`, `gcd(|num|, den) = 1`, zero `Quot`). -/
structure Rat where
  num : Int
  den : Nat
  den_pos : 0 < den
  reduced : gcdNat (intAbs num) den = 1

theorem Rat.ext {p q : Rat} (hn : p.num = q.num) (hd : p.den = q.den) : p = q := by
  cases p; cases q
  cases hn; cases hd
  rfl

/-- Constructive canonical reduction `(n, d) ↦ mkRat n d hd`. -/
def mkRat (n : Int) (d : Nat) (hd : 0 < d) : Rat :=
  let g := gcdNat (intAbs n) d
  have hg : 0 < g := gcdNat_pos_right (intAbs n) hd
  let n' := natDiv (intAbs n) g
  let d' := natDiv d g
  have hd_eq : g * d' = d := natDiv_mul_of_dvd hg (gcdNat_dvd_right (intAbs n) d)
  have hn_eq : g * n' = intAbs n := natDiv_mul_of_dvd hg (gcdNat_dvd_left (intAbs n) d)
  have hd'_pos : 0 < d' := by
    cases h0 : d' with
    | zero => rw [h0, Nat.mul_zero] at hd_eq; rw [← hd_eq] at hd; exact absurd hd (Nat.lt_irrefl 0)
    | succ k => exact Nat.succ_pos k
  let num' := intSign n * Int.ofNat n'
  have hnum_abs : intAbs num' = n' := by
    show intAbs (intSign n * Int.ofNat n') = n'
    rw [intAbs_mul, intAbs_sign, intAbs_ofNat, Nat.one_mul]
  have hred : gcdNat (intAbs num') d' = 1 := by
    rw [hnum_abs]
    let c := gcdNat n' d'
    have hc_pos : 0 < c := gcdNat_pos_right n' hd'_pos
    obtain ⟨kn, hkn⟩ := gcdNat_dvd_left n' d'
    obtain ⟨kd, hkd⟩ := gcdNat_dvd_right n' d'
    have hgn : g * c ∣ intAbs n := ⟨kn, by rw [← hn_eq, hkn, nat_mul_assoc]⟩
    have hgd : g * c ∣ d := ⟨kd, by rw [← hd_eq, hkd, nat_mul_assoc]⟩
    have hgc : g * c ∣ g := dvd_gcdNat hgn hgd
    have hle : g * c ≤ g * 1 := by rw [Nat.mul_one]; exact dvd_le' hgc hg
    have hc_le : c ≤ 1 := Nat.le_of_mul_le_mul_left hle hg
    exact Nat.le_antisymm hc_le (Nat.succ_le_of_lt hc_pos)
  { num := num', den := d', den_pos := hd'_pos, reduced := hred }

theorem mkRat_cross (n : Int) (d : Nat) (hd : 0 < d) :
    (mkRat n d hd).num * Int.ofNat d = n * Int.ofNat (mkRat n d hd).den := by
  unfold mkRat
  let g := gcdNat (intAbs n) d
  have hg : 0 < g := gcdNat_pos_right (intAbs n) hd
  have hd_eq : g * natDiv d g = d := natDiv_mul_of_dvd hg (gcdNat_dvd_right (intAbs n) d)
  have hn_eq : g * natDiv (intAbs n) g = intAbs n := natDiv_mul_of_dvd hg (gcdNat_dvd_left (intAbs n) d)
  have hn_sign : n = intSign n * Int.ofNat (intAbs n) := (intSign_mul_abs n).symm
  show (intSign n * Int.ofNat (natDiv (intAbs n) g)) * Int.ofNat d =
       n * Int.ofNat (natDiv d g)
  conv => rhs; rw [hn_sign, ← hn_eq]
  conv => lhs; rw [← hd_eq]
  exact ring_R [intSign n, Int.ofNat g, Int.ofNat (natDiv (intAbs n) g), Int.ofNat (natDiv d g)] _ _ (by decide)

theorem rat_eq_of_cross {p q : Rat} (h : p.num * Int.ofNat q.den = q.num * Int.ofNat p.den) : p = q := by
  have habs := congrArg intAbs h
  rw [intAbs_mul, intAbs_mul, intAbs_ofNat, intAbs_ofNat] at habs
  have hd12 : p.den ∣ q.den := by
    apply coprime_dvd_of_dvd_mul (a := intAbs p.num)
    · exact p.reduced
    · exact ⟨intAbs q.num, by rw [Nat.mul_comm p.den (intAbs q.num), ← habs]⟩
  have hd21 : q.den ∣ p.den := by
    apply coprime_dvd_of_dvd_mul (a := intAbs q.num)
    · exact q.reduced
    · exact ⟨intAbs p.num, by rw [Nat.mul_comm q.den (intAbs p.num), habs]⟩
  have hden : p.den = q.den := dvd_antisymm p.den_pos q.den_pos hd12 hd21
  rw [hden] at h
  have hden_ne : Int.ofNat q.den ≠ 0 := fun h0 =>
    Nat.ne_of_gt q.den_pos (Int.ofNat.inj h0)
  have hnum : p.num = q.num := dom_mul_right_cancel hden_ne h
  exact Rat.ext hnum hden

namespace Rat

def zero : Rat := { num := 0, den := 1, den_pos := Nat.zero_lt_one, reduced := rfl }
def one : Rat := { num := 1, den := 1, den_pos := Nat.zero_lt_one, reduced := rfl }

def add (p q : Rat) : Rat :=
  mkRat (p.num * Int.ofNat q.den + q.num * Int.ofNat p.den)
        (p.den * q.den)
        (Nat.mul_pos p.den_pos q.den_pos)

def neg (p : Rat) : Rat :=
  { num := -p.num
    den := p.den
    den_pos := p.den_pos
    reduced := by rw [intAbs_neg]; exact p.reduced }

def sub (p q : Rat) : Rat := add p (neg q)

def mul (p q : Rat) : Rat :=
  mkRat (p.num * q.num) (p.den * q.den) (Nat.mul_pos p.den_pos q.den_pos)

def inv (p : Rat) : Rat :=
  if hp : p.num = 0 then zero
  else mkRat (intSign p.num * Int.ofNat p.den) (intAbs p.num) (intAbs_pos hp)

instance : Zero Rat := ⟨zero⟩
instance : One Rat := ⟨one⟩
instance : Add Rat := ⟨add⟩
instance : Neg Rat := ⟨neg⟩
instance : Sub Rat := ⟨sub⟩
instance : Mul Rat := ⟨mul⟩

theorem add_cross (p q : Rat) :
    (p + q).num * Int.ofNat (p.den * q.den) =
      (p.num * Int.ofNat q.den + q.num * Int.ofNat p.den) * Int.ofNat (p + q).den :=
  mkRat_cross _ _ (Nat.mul_pos p.den_pos q.den_pos)

theorem mul_cross (p q : Rat) :
    (p * q).num * Int.ofNat (p.den * q.den) =
      (p.num * q.num) * Int.ofNat (p * q).den :=
  mkRat_cross _ _ (Nat.mul_pos p.den_pos q.den_pos)

theorem add_comm_rat (p q : Rat) : p + q = q + p := by
  apply rat_eq_of_cross
  have h1 := add_cross p q
  have h2 := add_cross q p
  have hden_ne : Int.ofNat (p.den * q.den) ≠ 0 := fun h0 =>
    Nat.ne_of_gt (Nat.mul_pos p.den_pos q.den_pos) (Int.ofNat.inj h0)
  apply dom_mul_right_cancel hden_ne
  have e1 : ((p + q).num * Int.ofNat (q + p).den) * Int.ofNat (p.den * q.den) =
      ((p + q).num * Int.ofNat (p.den * q.den)) * Int.ofNat (q + p).den :=
    ring_R [(p + q).num, Int.ofNat (q + p).den, Int.ofNat p.den, Int.ofNat q.den] _ _ (by decide)
  have e2 : ((q + p).num * Int.ofNat (p + q).den) * Int.ofNat (p.den * q.den) =
      ((q + p).num * Int.ofNat (q.den * p.den)) * Int.ofNat (p + q).den :=
    ring_R [(q + p).num, Int.ofNat (p + q).den, Int.ofNat p.den, Int.ofNat q.den] _ _ (by decide)
  rw [e1, h1, e2, h2]
  exact ring_R [p.num, q.num, Int.ofNat p.den, Int.ofNat q.den, Int.ofNat (p + q).den, Int.ofNat (q + p).den]
    _ _ (by decide)

theorem add_assoc_rat (p q r : Rat) : p + q + r = p + (q + r) := by
  apply rat_eq_of_cross
  have hpq := add_cross p q
  have hpqr := add_cross (p + q) r
  have hqr := add_cross q r
  have hp_qr := add_cross p (q + r)
  have hd_pq : Int.ofNat (p.den * q.den) ≠ 0 := fun h0 =>
    Nat.ne_of_gt (Nat.mul_pos p.den_pos q.den_pos) (Int.ofNat.inj h0)
  have hd_qr : Int.ofNat (q.den * r.den) ≠ 0 := fun h0 =>
    Nat.ne_of_gt (Nat.mul_pos q.den_pos r.den_pos) (Int.ofNat.inj h0)
  have hd_pqr : Int.ofNat ((p + q).den * r.den) ≠ 0 := fun h0 =>
    Nat.ne_of_gt (Nat.mul_pos (p + q).den_pos r.den_pos) (Int.ofNat.inj h0)
  have hd_p_qr : Int.ofNat (p.den * (q + r).den) ≠ 0 := fun h0 =>
    Nat.ne_of_gt (Nat.mul_pos p.den_pos (q + r).den_pos) (Int.ofNat.inj h0)
  apply dom_mul_right_cancel hd_pq
  apply dom_mul_right_cancel hd_qr
  apply dom_mul_right_cancel hd_pqr
  apply dom_mul_right_cancel hd_p_qr
  have lhs_step1 :
      ((((p + q + r).num * Int.ofNat (p + (q + r)).den) * Int.ofNat (p.den * q.den)) *
          Int.ofNat (q.den * r.den)) * Int.ofNat ((p + q).den * r.den) * Int.ofNat (p.den * (q + r).den) =
      ((p + q + r).num * Int.ofNat ((p + q).den * r.den)) *
        Int.ofNat (p + (q + r)).den * Int.ofNat (p.den * q.den) *
        Int.ofNat (q.den * r.den) * Int.ofNat (p.den * (q + r).den) :=
    ring_R [(p + q + r).num, Int.ofNat (p + (q + r)).den, Int.ofNat p.den, Int.ofNat q.den,
            Int.ofNat r.den, Int.ofNat (p + q).den, Int.ofNat (q + r).den] _ _ (by decide)
  rw [lhs_step1, hpqr]
  have lhs_step2 :
      (((p + q).num * Int.ofNat r.den + r.num * Int.ofNat (p + q).den) * Int.ofNat (p + q + r).den) *
        Int.ofNat (p + (q + r)).den * Int.ofNat (p.den * q.den) *
        Int.ofNat (q.den * r.den) * Int.ofNat (p.den * (q + r).den) =
      (((p + q).num * Int.ofNat (p.den * q.den)) * Int.ofNat r.den +
        r.num * Int.ofNat (p + q).den * Int.ofNat (p.den * q.den)) *
        Int.ofNat (p + q + r).den * Int.ofNat (p + (q + r)).den *
        Int.ofNat (q.den * r.den) * Int.ofNat (p.den * (q + r).den) :=
    ring_R [(p + q).num, r.num, Int.ofNat r.den, Int.ofNat (p + q).den, Int.ofNat (p + q + r).den,
            Int.ofNat (p + (q + r)).den, Int.ofNat p.den, Int.ofNat q.den, Int.ofNat (q + r).den]
      _ _ (by decide)
  rw [lhs_step2, hpq]
  have rhs_step1 :
      ((((p + (q + r)).num * Int.ofNat (p + q + r).den) * Int.ofNat (p.den * q.den)) *
          Int.ofNat (q.den * r.den)) * Int.ofNat ((p + q).den * r.den) * Int.ofNat (p.den * (q + r).den) =
      ((p + (q + r)).num * Int.ofNat (p.den * (q + r).den)) *
        Int.ofNat (p + q + r).den * Int.ofNat (p.den * q.den) *
        Int.ofNat (q.den * r.den) * Int.ofNat ((p + q).den * r.den) :=
    ring_R [(p + (q + r)).num, Int.ofNat (p + q + r).den, Int.ofNat p.den, Int.ofNat q.den,
            Int.ofNat r.den, Int.ofNat (p + q).den, Int.ofNat (q + r).den] _ _ (by decide)
  rw [rhs_step1, hp_qr]
  have rhs_step2 :
      ((p.num * Int.ofNat (q + r).den + (q + r).num * Int.ofNat p.den) * Int.ofNat (p + (q + r)).den) *
        Int.ofNat (p + q + r).den * Int.ofNat (p.den * q.den) *
        Int.ofNat (q.den * r.den) * Int.ofNat ((p + q).den * r.den) =
      (p.num * Int.ofNat (q + r).den * Int.ofNat (q.den * r.den) +
        ((q + r).num * Int.ofNat (q.den * r.den)) * Int.ofNat p.den) *
        Int.ofNat (p + (q + r)).den * Int.ofNat (p + q + r).den *
        Int.ofNat (p.den * q.den) * Int.ofNat ((p + q).den * r.den) :=
    ring_R [p.num, (q + r).num, Int.ofNat p.den, Int.ofNat q.den, Int.ofNat r.den,
            Int.ofNat (q + r).den, Int.ofNat (p + (q + r)).den, Int.ofNat (p + q + r).den,
            Int.ofNat (p + q).den] _ _ (by decide)
  rw [rhs_step2, hqr]
  exact ring_R [p.num, q.num, r.num, Int.ofNat p.den, Int.ofNat q.den, Int.ofNat r.den,
                Int.ofNat (p + q).den, Int.ofNat (q + r).den, Int.ofNat (p + q + r).den,
                Int.ofNat (p + (q + r)).den] _ _ (by decide)

theorem zero_add_rat (p : Rat) : 0 + p = p := by
  apply rat_eq_of_cross
  have h1 := add_cross 0 p
  have hd : Int.ofNat ((0 : Rat).den * p.den) = Int.ofNat p.den := by
    show Int.ofNat (1 * p.den) = Int.ofNat p.den; rw [Nat.one_mul]
  rw [hd] at h1
  have h0num : (0 : Rat).num = 0 := rfl
  have h0den : Int.ofNat (0 : Rat).den = 1 := rfl
  rw [h0num, h0den] at h1
  exact h1.trans (ring_R [p.num, Int.ofNat p.den, Int.ofNat (0 + p).den] _ _ (by decide))

theorem add_zero_rat (p : Rat) : p + 0 = p := by
  rw [add_comm_rat, zero_add_rat]

theorem add_left_neg_rat (p : Rat) : -p + p = 0 := by
  apply rat_eq_of_cross
  have h1 := add_cross (-p) p
  have hsum : (-p).num * Int.ofNat p.den + p.num * Int.ofNat (-p).den = 0 := by
    show (-p.num) * Int.ofNat p.den + p.num * Int.ofNat p.den = 0
    exact ring_R [p.num, Int.ofNat p.den] _ _ (by decide)
  rw [hsum, int_zero_mul] at h1
  have hd : Int.ofNat ((-p).den * p.den) ≠ 0 := fun h0 =>
    Nat.ne_of_gt (Nat.mul_pos p.den_pos p.den_pos) (Int.ofNat.inj h0)
  have hnum0 : (-p + p).num = 0 := dom_mul_right_cancel hd (h1.trans (int_zero_mul _).symm)
  show (-p + p).num * 1 = 0 * Int.ofNat (-p + p).den
  rw [hnum0, int_zero_mul, int_zero_mul]

theorem mul_comm_rat (p q : Rat) : p * q = q * p := by
  apply rat_eq_of_cross
  have h1 := mul_cross p q
  have h2 := mul_cross q p
  have hd : Int.ofNat (p.den * q.den) ≠ 0 := fun h0 =>
    Nat.ne_of_gt (Nat.mul_pos p.den_pos q.den_pos) (Int.ofNat.inj h0)
  apply dom_mul_right_cancel hd
  have e1 : ((p * q).num * Int.ofNat (q * p).den) * Int.ofNat (p.den * q.den) =
      ((p * q).num * Int.ofNat (p.den * q.den)) * Int.ofNat (q * p).den :=
    ring_R [(p * q).num, Int.ofNat (q * p).den, Int.ofNat p.den, Int.ofNat q.den] _ _ (by decide)
  have e2 : ((q * p).num * Int.ofNat (p * q).den) * Int.ofNat (p.den * q.den) =
      ((q * p).num * Int.ofNat (q.den * p.den)) * Int.ofNat (p * q).den :=
    ring_R [(q * p).num, Int.ofNat (p * q).den, Int.ofNat p.den, Int.ofNat q.den] _ _ (by decide)
  rw [e1, h1, e2, h2]
  exact ring_R [p.num, q.num, Int.ofNat (p * q).den, Int.ofNat (q * p).den] _ _ (by decide)

theorem mul_assoc_rat (p q r : Rat) : p * q * r = p * (q * r) := by
  apply rat_eq_of_cross
  have hpq := mul_cross p q
  have hpqr := mul_cross (p * q) r
  have hqr := mul_cross q r
  have hp_qr := mul_cross p (q * r)
  have hd_pq : Int.ofNat (p.den * q.den) ≠ 0 := fun h0 =>
    Nat.ne_of_gt (Nat.mul_pos p.den_pos q.den_pos) (Int.ofNat.inj h0)
  have hd_qr : Int.ofNat (q.den * r.den) ≠ 0 := fun h0 =>
    Nat.ne_of_gt (Nat.mul_pos q.den_pos r.den_pos) (Int.ofNat.inj h0)
  have hd_pqr : Int.ofNat ((p * q).den * r.den) ≠ 0 := fun h0 =>
    Nat.ne_of_gt (Nat.mul_pos (p * q).den_pos r.den_pos) (Int.ofNat.inj h0)
  have hd_p_qr : Int.ofNat (p.den * (q * r).den) ≠ 0 := fun h0 =>
    Nat.ne_of_gt (Nat.mul_pos p.den_pos (q * r).den_pos) (Int.ofNat.inj h0)
  apply dom_mul_right_cancel hd_pq
  apply dom_mul_right_cancel hd_qr
  apply dom_mul_right_cancel hd_pqr
  apply dom_mul_right_cancel hd_p_qr
  have lhs1 :
      ((((p * q * r).num * Int.ofNat (p * (q * r)).den) * Int.ofNat (p.den * q.den)) *
          Int.ofNat (q.den * r.den)) * Int.ofNat ((p * q).den * r.den) * Int.ofNat (p.den * (q * r).den) =
      ((p * q * r).num * Int.ofNat ((p * q).den * r.den)) *
        Int.ofNat (p * (q * r)).den * Int.ofNat (p.den * q.den) *
        Int.ofNat (q.den * r.den) * Int.ofNat (p.den * (q * r).den) :=
    ring_R [(p * q * r).num, Int.ofNat (p * (q * r)).den, Int.ofNat p.den, Int.ofNat q.den,
            Int.ofNat r.den, Int.ofNat (p * q).den, Int.ofNat (q * r).den] _ _ (by decide)
  rw [lhs1, hpqr]
  have lhs2 :
      (((p * q).num * r.num) * Int.ofNat (p * q * r).den) *
        Int.ofNat (p * (q * r)).den * Int.ofNat (p.den * q.den) *
        Int.ofNat (q.den * r.den) * Int.ofNat (p.den * (q * r).den) =
      ((p * q).num * Int.ofNat (p.den * q.den)) * r.num *
        Int.ofNat (p * q * r).den * Int.ofNat (p * (q * r)).den *
        Int.ofNat (q.den * r.den) * Int.ofNat (p.den * (q * r).den) :=
    ring_R [(p * q).num, r.num, Int.ofNat (p * q * r).den, Int.ofNat (p * (q * r)).den,
            Int.ofNat p.den, Int.ofNat q.den, Int.ofNat r.den, Int.ofNat (q * r).den] _ _ (by decide)
  rw [lhs2, hpq]
  have rhs1 :
      ((((p * (q * r)).num * Int.ofNat (p * q * r).den) * Int.ofNat (p.den * q.den)) *
          Int.ofNat (q.den * r.den)) * Int.ofNat ((p * q).den * r.den) * Int.ofNat (p.den * (q * r).den) =
      ((p * (q * r)).num * Int.ofNat (p.den * (q * r).den)) *
        Int.ofNat (p * q * r).den * Int.ofNat (p.den * q.den) *
        Int.ofNat (q.den * r.den) * Int.ofNat ((p * q).den * r.den) :=
    ring_R [(p * (q * r)).num, Int.ofNat (p * q * r).den, Int.ofNat p.den, Int.ofNat q.den,
            Int.ofNat r.den, Int.ofNat (p * q).den, Int.ofNat (q * r).den] _ _ (by decide)
  rw [rhs1, hp_qr]
  have rhs2 :
      ((p.num * (q * r).num) * Int.ofNat (p * (q * r)).den) *
        Int.ofNat (p * q * r).den * Int.ofNat (p.den * q.den) *
        Int.ofNat (q.den * r.den) * Int.ofNat ((p * q).den * r.den) =
      p.num * ((q * r).num * Int.ofNat (q.den * r.den)) *
        Int.ofNat (p * (q * r)).den * Int.ofNat (p * q * r).den *
        Int.ofNat (p.den * q.den) * Int.ofNat ((p * q).den * r.den) :=
    ring_R [p.num, (q * r).num, Int.ofNat (p * (q * r)).den, Int.ofNat (p * q * r).den,
            Int.ofNat p.den, Int.ofNat q.den, Int.ofNat r.den, Int.ofNat (p * q).den] _ _ (by decide)
  rw [rhs2, hqr]
  exact ring_R [p.num, q.num, r.num, Int.ofNat (p * q).den, Int.ofNat (q * r).den,
                Int.ofNat (p * q * r).den, Int.ofNat (p * (q * r)).den,
                Int.ofNat p.den, Int.ofNat q.den, Int.ofNat r.den] _ _ (by decide)

theorem one_mul_rat (p : Rat) : 1 * p = p := by
  apply rat_eq_of_cross
  have h1 := mul_cross 1 p
  have hd : Int.ofNat ((1 : Rat).den * p.den) = Int.ofNat p.den := by
    show Int.ofNat (1 * p.den) = Int.ofNat p.den; rw [Nat.one_mul]
  have h1num : (1 : Rat).num = 1 := rfl
  rw [hd, h1num] at h1
  exact h1.trans (ring_R [p.num, Int.ofNat (1 * p).den] _ _ (by decide))

theorem mul_one_rat (p : Rat) : p * 1 = p := by
  rw [mul_comm_rat, one_mul_rat]

theorem left_distrib_rat (p q r : Rat) : p * (q + r) = p * q + p * r := by
  apply rat_eq_of_cross
  have hqr := add_cross q r
  have hp_qr := mul_cross p (q + r)
  have hpq := mul_cross p q
  have hpr := mul_cross p r
  have hsum := add_cross (p * q) (p * r)
  have hd1 : Int.ofNat (q.den * r.den) ≠ 0 := fun h0 =>
    Nat.ne_of_gt (Nat.mul_pos q.den_pos r.den_pos) (Int.ofNat.inj h0)
  have hd2 : Int.ofNat (p.den * (q + r).den) ≠ 0 := fun h0 =>
    Nat.ne_of_gt (Nat.mul_pos p.den_pos (q + r).den_pos) (Int.ofNat.inj h0)
  have hd3 : Int.ofNat (p.den * q.den) ≠ 0 := fun h0 =>
    Nat.ne_of_gt (Nat.mul_pos p.den_pos q.den_pos) (Int.ofNat.inj h0)
  have hd4 : Int.ofNat (p.den * r.den) ≠ 0 := fun h0 =>
    Nat.ne_of_gt (Nat.mul_pos p.den_pos r.den_pos) (Int.ofNat.inj h0)
  have hd5 : Int.ofNat ((p * q).den * (p * r).den) ≠ 0 := fun h0 =>
    Nat.ne_of_gt (Nat.mul_pos (p * q).den_pos (p * r).den_pos) (Int.ofNat.inj h0)
  apply dom_mul_right_cancel hd1
  apply dom_mul_right_cancel hd2
  apply dom_mul_right_cancel hd3
  apply dom_mul_right_cancel hd4
  apply dom_mul_right_cancel hd5
  have lhs1 :
      (((((p * (q + r)).num * Int.ofNat (p * q + p * r).den) * Int.ofNat (q.den * r.den)) *
          Int.ofNat (p.den * (q + r).den)) * Int.ofNat (p.den * q.den) * Int.ofNat (p.den * r.den)) *
          Int.ofNat ((p * q).den * (p * r).den) =
      ((p * (q + r)).num * Int.ofNat (p.den * (q + r).den)) *
        Int.ofNat (p * q + p * r).den * Int.ofNat (q.den * r.den) *
        Int.ofNat (p.den * q.den) * Int.ofNat (p.den * r.den) * Int.ofNat ((p * q).den * (p * r).den) :=
    ring_R [(p * (q + r)).num, Int.ofNat (p * q + p * r).den, Int.ofNat p.den, Int.ofNat q.den,
            Int.ofNat r.den, Int.ofNat (q + r).den, Int.ofNat (p * q).den, Int.ofNat (p * r).den] _ _ (by decide)
  rw [lhs1, hp_qr]
  have lhs2 :
      ((p.num * (q + r).num) * Int.ofNat (p * (q + r)).den) *
        Int.ofNat (p * q + p * r).den * Int.ofNat (q.den * r.den) *
        Int.ofNat (p.den * q.den) * Int.ofNat (p.den * r.den) * Int.ofNat ((p * q).den * (p * r).den) =
      p.num * ((q + r).num * Int.ofNat (q.den * r.den)) * Int.ofNat (p * (q + r)).den *
        Int.ofNat (p * q + p * r).den * Int.ofNat (p.den * q.den) *
        Int.ofNat (p.den * r.den) * Int.ofNat ((p * q).den * (p * r).den) :=
    ring_R [p.num, (q + r).num, Int.ofNat (p * (q + r)).den, Int.ofNat (p * q + p * r).den,
            Int.ofNat p.den, Int.ofNat q.den, Int.ofNat r.den, Int.ofNat (p * q).den, Int.ofNat (p * r).den]
      _ _ (by decide)
  rw [lhs2, hqr]
  have rhs1 :
      (((((p * q + p * r).num * Int.ofNat (p * (q + r)).den) * Int.ofNat (q.den * r.den)) *
          Int.ofNat (p.den * (q + r).den)) * Int.ofNat (p.den * q.den) * Int.ofNat (p.den * r.den)) *
          Int.ofNat ((p * q).den * (p * r).den) =
      ((p * q + p * r).num * Int.ofNat ((p * q).den * (p * r).den)) *
        Int.ofNat (p * (q + r)).den * Int.ofNat (q.den * r.den) *
        Int.ofNat (p.den * (q + r).den) * Int.ofNat (p.den * q.den) * Int.ofNat (p.den * r.den) :=
    ring_R [(p * q + p * r).num, Int.ofNat (p * (q + r)).den, Int.ofNat p.den, Int.ofNat q.den,
            Int.ofNat r.den, Int.ofNat (q + r).den, Int.ofNat (p * q).den, Int.ofNat (p * r).den] _ _ (by decide)
  rw [rhs1, hsum]
  have rhs2 :
      (((p * q).num * Int.ofNat (p * r).den + (p * r).num * Int.ofNat (p * q).den) *
          Int.ofNat (p * q + p * r).den) *
        Int.ofNat (p * (q + r)).den * Int.ofNat (q.den * r.den) *
        Int.ofNat (p.den * (q + r).den) * Int.ofNat (p.den * q.den) * Int.ofNat (p.den * r.den) =
      (((p * q).num * Int.ofNat (p.den * q.den)) * Int.ofNat (p * r).den * Int.ofNat (p.den * r.den) +
        ((p * r).num * Int.ofNat (p.den * r.den)) * Int.ofNat (p * q).den * Int.ofNat (p.den * q.den)) *
        Int.ofNat (p * q + p * r).den * Int.ofNat (p * (q + r)).den *
        Int.ofNat (q.den * r.den) * Int.ofNat (p.den * (q + r).den) :=
    ring_R [(p * q).num, (p * r).num, Int.ofNat (p * q).den, Int.ofNat (p * r).den,
            Int.ofNat (p * q + p * r).den, Int.ofNat (p * (q + r)).den,
            Int.ofNat p.den, Int.ofNat q.den, Int.ofNat r.den, Int.ofNat (q + r).den] _ _ (by decide)
  rw [rhs2, hpq, hpr]
  exact ring_R [p.num, q.num, r.num, Int.ofNat p.den, Int.ofNat q.den, Int.ofNat r.den,
                Int.ofNat (q + r).den, Int.ofNat (p * q).den, Int.ofNat (p * r).den,
                Int.ofNat (p * (q + r)).den, Int.ofNat (p * q + p * r).den] _ _ (by decide)

theorem right_distrib_rat (p q r : Rat) : (p + q) * r = p * r + q * r := by
  rw [mul_comm_rat, left_distrib_rat, mul_comm_rat r p, mul_comm_rat r q]

theorem num_eq_zero_iff {p : Rat} : p.num = 0 ↔ p = 0 := by
  refine ⟨fun h0 => ?_, fun h => by rw [h]; rfl⟩
  apply rat_eq_of_cross
  rw [h0, int_zero_mul]
  exact (int_zero_mul _).symm

theorem one_ne_zero_rat : (1 : Rat) ≠ 0 := fun h =>
  int_one_ne_zero (congrArg Rat.num h)

theorem mul_eq_zero_rat {p q : Rat} (h : p * q = 0) : p = 0 ∨ q = 0 := by
  have hm := mul_cross p q
  rw [h] at hm
  have h0 : (0 : Rat).num * Int.ofNat (p.den * q.den) = 0 := int_zero_mul _
  rw [h0] at hm
  have hd : Int.ofNat (0 : Rat).den = 1 := rfl
  rw [hd, int_mul_one] at hm
  cases int_mul_eq_zero hm.symm with
  | inl hp => exact Or.inl (num_eq_zero_iff.mp hp)
  | inr hq => exact Or.inr (num_eq_zero_iff.mp hq)

theorem mul_inv_cancel_rat {p : Rat} (hp : p ≠ 0) : p * inv p = 1 := by
  have hnum : p.num ≠ 0 := fun h0 => hp (num_eq_zero_iff.mp h0)
  have hinv_def : inv p = mkRat (intSign p.num * Int.ofNat p.den) (intAbs p.num) (intAbs_pos hnum) :=
    dite_neg_eq hnum
  apply rat_eq_of_cross
  have hm := mul_cross p (inv p)
  have hi : (inv p).num * Int.ofNat (intAbs p.num) =
      (intSign p.num * Int.ofNat p.den) * Int.ofNat (inv p).den := by
    rw [hinv_def]
    exact mkRat_cross _ _ (intAbs_pos hnum)
  have hd : Int.ofNat (p.den * (inv p).den) ≠ 0 := fun h0 =>
    Nat.ne_of_gt (Nat.mul_pos p.den_pos (inv p).den_pos) (Int.ofNat.inj h0)
  have habs_ne : Int.ofNat (intAbs p.num) ≠ 0 := fun h0 =>
    Nat.ne_of_gt (intAbs_pos hnum) (Int.ofNat.inj h0)
  apply dom_mul_right_cancel hd
  apply dom_mul_right_cancel habs_ne
  show ((p * inv p).num * 1) * Int.ofNat (p.den * (inv p).den) * Int.ofNat (intAbs p.num) =
       (1 * Int.ofNat (p * inv p).den) * Int.ofNat (p.den * (inv p).den) * Int.ofNat (intAbs p.num)
  have e1 : ((p * inv p).num * 1) * Int.ofNat (p.den * (inv p).den) * Int.ofNat (intAbs p.num) =
      ((p * inv p).num * Int.ofNat (p.den * (inv p).den)) * Int.ofNat (intAbs p.num) :=
    ring_R [(p * inv p).num, Int.ofNat p.den, Int.ofNat (inv p).den, Int.ofNat (intAbs p.num)] _ _ (by decide)
  rw [e1, hm]
  have e2 : ((p.num * (inv p).num) * Int.ofNat (p * inv p).den) * Int.ofNat (intAbs p.num) =
      p.num * ((inv p).num * Int.ofNat (intAbs p.num)) * Int.ofNat (p * inv p).den :=
    ring_R [p.num, (inv p).num, Int.ofNat (p * inv p).den, Int.ofNat (intAbs p.num)] _ _ (by decide)
  rw [e2, hi]
  have hp_sign : p.num = intSign p.num * Int.ofNat (intAbs p.num) := (intSign_mul_abs p.num).symm
  have hs_sq : intSign p.num * intSign p.num = 1 := by cases p.num <;> rfl
  let sg := intSign p.num
  have e3 : p.num * ((sg * Int.ofNat p.den) * Int.ofNat (inv p).den) * Int.ofNat (p * inv p).den =
      (sg * sg) * Int.ofNat (intAbs p.num) *
        Int.ofNat p.den * Int.ofNat (inv p).den * Int.ofNat (p * inv p).den := by
    have e0 : (sg * Int.ofNat (intAbs p.num)) * ((sg * Int.ofNat p.den) * Int.ofNat (inv p).den) * Int.ofNat (p * inv p).den =
        (sg * sg) * Int.ofNat (intAbs p.num) *
          Int.ofNat p.den * Int.ofNat (inv p).den * Int.ofNat (p * inv p).den :=
      ring_R [sg, Int.ofNat (intAbs p.num), Int.ofNat p.den, Int.ofNat (inv p).den, Int.ofNat (p * inv p).den]
        _ _ (by decide)
    conv => lhs; arg 1; arg 1; rw [hp_sign]
    exact e0
  change p.num * ((sg * Int.ofNat p.den) * Int.ofNat (inv p).den) * Int.ofNat (p * inv p).den = _
  rw [e3]
  change (intSign p.num * intSign p.num) * Int.ofNat (intAbs p.num) *
      Int.ofNat p.den * Int.ofNat (inv p).den * Int.ofNat (p * inv p).den = _
  rw [hs_sq]
  exact ring_R [Int.ofNat (intAbs p.num), Int.ofNat p.den, Int.ofNat (inv p).den, Int.ofNat (p * inv p).den]
    _ _ (by decide)

end Rat

instance instCommRingRat : CommRing Rat where
  add_assoc := Rat.add_assoc_rat
  add_comm := Rat.add_comm_rat
  zero_add := Rat.zero_add_rat
  add_zero := Rat.add_zero_rat
  add_left_neg := Rat.add_left_neg_rat
  sub_eq_add_neg := fun _ _ => rfl
  mul_assoc := Rat.mul_assoc_rat
  mul_comm := Rat.mul_comm_rat
  one_mul := Rat.one_mul_rat
  mul_one := Rat.mul_one_rat
  left_distrib := Rat.left_distrib_rat
  right_distrib := Rat.right_distrib_rat

end FLT.Step1

end RationalNumbers

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 800000
set_option maxRecDepth 32000

namespace Lorenz.RationalCase
open FLT.Step1
open Lorenz.Sensor

/-- A concrete carrier with positive denominators and reduced numerators. -/
abbrev Scalar := FLT.Step1.Rat

def Nonnegative (x : Int) := ∃ k : Nat, x = Int.ofNat k

def PosCone (a : Scalar) := Nonnegative a.num

def StrictCone (a : Scalar) := PosCone a ∧ a ≠ 0

theorem nonnegative_sum {x y : Int} (hx : Nonnegative x) (hy : Nonnegative y) :
    Nonnegative (x+y) := by
  obtain ⟨i,e⟩ := hx
  obtain ⟨j,f⟩ := hy
  rw [e,f]
  exact ⟨i+j,rfl⟩

theorem nonnegative_product {x y : Int} (hx : Nonnegative x) (hy : Nonnegative y) :
    Nonnegative (x*y) := by
  obtain ⟨i,e⟩ := hx
  obtain ⟨j,f⟩ := hy
  rw [e,f]
  exact ⟨i*j,rfl⟩

theorem cancel_positive {x : Int} {d : Nat} (hd : 0 < d)
    (h : Nonnegative (x*Int.ofNat d)) : Nonnegative x := by
  cases x with
  | ofNat i => exact ⟨i,rfl⟩
  | negSucc i =>
    obtain ⟨k,e⟩ := h
    cases d with
    | zero => exact (Nat.not_lt_zero _ hd).elim
    | succ n =>
      change Int.negSucc ((i+1)*n+i) = Int.ofNat k at e
      cases e

theorem cone_add {a b : Scalar} (ha : PosCone a) (hb : PosCone b) : PosCone (a+b) := by
  apply cancel_positive (Nat.mul_pos a.den_pos b.den_pos)
  rw [FLT.Step1.Rat.add_cross]
  exact nonnegative_product (nonnegative_sum
    (nonnegative_product ha ⟨_,rfl⟩) (nonnegative_product hb ⟨_,rfl⟩)) ⟨_,rfl⟩

theorem cone_mul {a b : Scalar} (ha : PosCone a) (hb : PosCone b) : PosCone (a*b) := by
  apply cancel_positive (Nat.mul_pos a.den_pos b.den_pos)
  rw [FLT.Step1.Rat.mul_cross]
  exact nonnegative_product (nonnegative_product ha hb) ⟨_,rfl⟩

theorem cone_either (a : Scalar) : StrictCone a ∨ PosCone (-a) := by
  cases e : a.num with
  | ofNat n =>
    cases n with
    | zero =>
      apply Or.inr
      change Nonnegative (-a.num)
      rw [e]
      exact ⟨0,rfl⟩
    | succ n =>
      refine Or.inl ⟨⟨_,e⟩,?_⟩
      intro h
      have z := FLT.Step1.Rat.num_eq_zero_iff.mpr h
      rw [e] at z
      exact Nat.not_succ_le_zero _ (Nat.le_of_eq (Int.ofNat.inj z))
  | negSucc n =>
    apply Or.inr
    change Nonnegative (-a.num)
    rw [e]
    exact ⟨n+1,rfl⟩

theorem cone_proper {a : Scalar} (h : PosCone a) (g : PosCone (-a)) : a=0 := by
  obtain ⟨k,e⟩ := h
  obtain ⟨j,f⟩ := g
  change -a.num = Int.ofNat j at f
  rw [e] at f
  apply FLT.Step1.Rat.num_eq_zero_iff.mp
  cases k with
  | zero => exact e
  | succ k =>
    change Int.negSucc k = Int.ofNat j at f
    cases f

theorem strict_plus {a b : Scalar} (ha : StrictCone a) (hb : PosCone b) :
    StrictCone (a+b) := by
  refine ⟨cone_add ha.1 hb,?_⟩
  intro h
  have en : -a=b := cr_neg_eq_of_add_eq_zero h
  exact ha.2 (cone_proper ha.1 (by rw [en]; exact hb))

theorem cone_sq (a : Scalar) : PosCone (a*a) := by
  cases cone_either a with
  | inl yes => exact cone_mul yes.1 yes.1
  | inr no =>
    have t := cone_mul no no
    rw [cr_neg_mul,cr_mul_neg,cr_neg_neg] at t
    exact t

theorem cast_pos (n : Nat) : StrictCone (ofInt (.ofNat (n+1))) := by
  induction n with
  | zero =>
    rw [show Int.ofNat (0+1) = 1 from rfl,ofInt_one]
    exact ⟨⟨1,rfl⟩,FLT.Step1.Rat.one_ne_zero_rat⟩
  | succ n ih =>
    rw [show Int.ofNat (n+1+1) = Int.ofNat (n+1)+1 from rfl,ofInt_add,ofInt_one]
    exact strict_plus ih ⟨1,rfl⟩

end Lorenz.RationalCase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 800000
set_option maxRecDepth 32000

namespace Lorenz.RationalCase
open FLT.Step1
open Lorenz.Sensor

theorem negation (a : Scalar) : ofInt (-1) * a = -a := by
  rw [ofInt_neg,ofInt_one,cr_neg_mul,FLT.Step1.Rat.one_mul_rat]

/-- Concrete evidence that the hypotheses of the unscaled step theorem hold together.
The instances are named so no default number system is changed. -/
abbrev arithmetic : Ring Scalar where
  z := ofInt
  za := ofInt_add
  zm := ofInt_mul
  ac := FLT.Step1.Rat.add_comm_rat
  aa := FLT.Step1.Rat.add_assoc_rat
  az := FLT.Step1.Rat.add_zero_rat
  mc := FLT.Step1.Rat.mul_comm_rat
  ma := FLT.Step1.Rat.mul_assoc_rat
  mo := by
    intro a
    change a*ofInt 1=a
    rw [ofInt_one,FLT.Step1.Rat.mul_one_rat]
  mz := cr_mul_zero
  dist := FLT.Step1.Rat.left_distrib_rat
  negOne := by
    intro a
    change a+ofInt (-1)*a=0
    rw [negation,cr_add_right_neg]

attribute [local instance] arithmetic

abbrev order : Signs Scalar where
  nn := PosCone
  pos := StrictCone
  incl := And.left
  strict := And.right
  either := by
    intro a
    change StrictCone a ∨ PosCone (ofInt (-1)*a)
    rw [negation]
    exact cone_either a
  sign := by
    intro a
    change PosCone a ∨ PosCone (ofInt (-1)*a)
    rw [negation]
    exact (cone_either a).elim (fun h => Or.inl h.1) Or.inr
  proper := by
    intro a h g
    change PosCone (ofInt (-1)*a) at g
    rw [negation] at g
    exact cone_proper h g
  add := cone_add
  plus := strict_plus
  mul := cone_mul
  times := by
    intro a b ha hb
    exact ⟨cone_mul ha.1 hb.1,fun e =>
      (FLT.Step1.Rat.mul_eq_zero_rat e).elim ha.2 hb.2⟩
  sq := cone_sq
  sqPos := by
    intro a ha
    exact ⟨cone_sq a, fun e => (FLT.Step1.Rat.mul_eq_zero_rat e).elim ha ha⟩
  unit := cast_pos
  zero := ⟨0,rfl⟩
  domain := FLT.Step1.Rat.mul_eq_zero_rat

abbrev quotients : Division Scalar where
  quotient := fun x y => FLT.Step1.Rat.inv y*x
  clear := by
    intro a b h
    change b*(FLT.Step1.Rat.inv b*a)=a
    rw [← FLT.Step1.Rat.mul_assoc_rat,FLT.Step1.Rat.mul_inv_cancel_rat h,
        FLT.Step1.Rat.one_mul_rat]

noncomputable def beta : Scalar := @Division.quotient Scalar arithmetic quotients
    (ofInt 8) (ofInt 3)

theorem beta_eq : ofInt 3 * beta = ofInt 8 :=
  @Division.clear Scalar arithmetic quotients _ _ (cast_pos 2).2

theorem realized : ∃ (S : Type) (_ : Ring S) (_ : Signs S) (_ : Division S) (b : S), 3*b=8 :=
  ⟨Scalar,arithmetic,order,quotients,beta,beta_eq⟩

end Lorenz.RationalCase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 800000
set_option maxRecDepth 32000

namespace Lorenz.RationalCase
open FLT.Step1
open Lorenz.Sensor

attribute [local instance] arithmetic order quotients

theorem parameters : 3 * beta = 8 := beta_eq

/-- An inhabited instance of the sharp threshold in the original coordinates. -/
theorem threshold (q : Nat) : Preserves beta q ↔ 38472 ≤ q :=
  standard_threshold parameters q

theorem sharp : Preserves beta 38472 ∧ ¬ Preserves beta 38471 :=
  standard_sharp parameters

theorem complete {W : Type} [Meter W] (o : Nat → Vec W) (q : Nat → W) (n : Nat) :
    (Meter.val (runWord o q n),Meter.val (topRun o q n)) =
      pairTruth parameters (measures o) (numbers q) n ∧
    ((∃ t : Scalar, Decodes (Meter.val (runWord o q n)) (Meter.val (topRun o q n)) t) ↔
      Certified beta (measures o) (numbers q) n) :=
  ⟨both_words parameters o q n,band_exists parameters o q n⟩

theorem rational_uncertainty (t : Scalar) :
    (∀ m : Vec Nat, ∀ v : Vec Scalar, Inside v → Calibrated m v →
      energy 10 28 v < whole (level m) + t) ↔ 2484 ≤ t :=
  sharp_resolution t

/-- No scalar, division or order hypothesis is left in this example. -/
theorem concrete_run (n : Nat) :
    let q : Nat → UInt16 := fun _ => 38472
    let u := trace beta (numbers q) 0 (axis 1)
    IsMaximum u n (energy 10 28 (u n)) ∧
    (Records (steady UInt16) u n ∧ ∀ i, Inside (u i)) ∧
    (run16 (steady UInt16) q n).toNat = 30250 ∧
    (top16 (steady UInt16) q n).toNat = 31398 ∧
    energy 10 28 (u n) < energy 10 28 (u (n+1)) ∧
    (∃ t : Scalar, Possible (steady UInt16) n t ∧ 31360 < t ∧
      ∀ i, energy 10 28 (u i) < t) := by
  let q : Nat → UInt16 := fun _ => 38472
  have good : ∀ i, 38472 ≤ Meter.val (q i) := fun _ => Nat.le_refl _
  have law := resolution_limit parameters q good n
  dsimp only
  rw [run16_link,top16_link]
  exact ⟨(moving_maximum parameters (numbers q)
    (fun i => Nat.le_trans (by decide : 3 ≤ 38472) (good i)) n).1,law⟩

theorem concrete_alarm (n : Nat) :
    let q : Nat → UInt16 := fun _ => 3
    let u := trace beta (numbers q) 0 (axis 1)
    Records (steady UInt16) u (n+1) ∧ Inside (u (n+1)) ∧
    energy 10 28 (u n) < energy 10 28 (u (n+1)) ∧
    (run16 (steady UInt16) q (n+1)).toNat = 33501 ∧
    (top16 (steady UInt16) q (n+1)).toNat = 33501 := by
  dsimp only
  rw [run16_link,top16_link]
  exact moving_alarm parameters UInt16 n

end Lorenz.RationalCase
