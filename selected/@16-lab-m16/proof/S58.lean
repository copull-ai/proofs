set_option genInjectivity false
/-!
EXACT DECLARATION-LEVEL EXTRACT of a larger zero-import source (2290 lines; source sha256 prefixes: 7aa5be0005f3be7a).
Kept: 125 target theorems and every declaration that their statements and proofs use.
Removed: all other declarations. The statement fingerprint of every target equals the one in the source.
Prose below was written for the full source and may mention declarations that are no longer present.
-/

set_option autoImplicit false
set_option genCtorIdx false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000
namespace ClockFacts
namespace Kit

/-! ### Decidable branching -/

theorem difPos {c : Prop} {h : Decidable c} {α : Sort _} {t : c → α} {e : ¬c → α} (hc : c) :
    @dite α c h t e = t hc :=
  match h with
  | .isTrue _ => rfl
  | .isFalse hn => absurd hc hn

theorem difNeg {c : Prop} {h : Decidable c} {α : Sort _} {t : c → α} {e : ¬c → α} (hc : ¬c) :
    @dite α c h t e = e hc :=
  match h with
  | .isTrue h' => absurd h' hc
  | .isFalse _ => rfl

theorem ifPos {c : Prop} {h : Decidable c} {α : Sort _} {t e : α} (hc : c) :
    @ite α c h t e = t :=
  match h with
  | .isTrue _ => rfl
  | .isFalse hn => absurd hc hn

theorem ifNeg {c : Prop} {h : Decidable c} {α : Sort _} {t e : α} (hc : ¬c) :
    @ite α c h t e = e :=
  match h with
  | .isTrue h' => absurd h' hc
  | .isFalse _ => rfl

/-! ### Ring laws of `Nat` -/

theorem addMul (a b c : Nat) : (a + b) * c = a * c + b * c :=
  calc (a + b) * c = c * (a + b) := Nat.mul_comm _ _
    _ = c * a + c * b := Nat.left_distrib _ _ _
    _ = a * c + b * c := by rw [Nat.mul_comm c a, Nat.mul_comm c b]

theorem mulAssoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.mul_succ, Nat.mul_succ, ih, Nat.left_distrib]

theorem mulLeftComm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← mulAssoc, Nat.mul_comm a b, mulAssoc]

theorem mulRightComm (a b c : Nat) : a * b * c = a * c * b := by
  rw [mulAssoc, Nat.mul_comm b c, ← mulAssoc]

theorem addOneMul (a b : Nat) : (a + 1) * b = a * b + b := Nat.succ_mul a b

theorem twoMul (a : Nat) : 2 * a = a + a := Nat.two_mul a

/-! ### Cancellation and order -/

theorem addRightCancel {a b : Nat} : ∀ {c : Nat}, a + c = b + c → a = b
  | 0, h => h
  | c+1, h => addRightCancel (c := c) (Nat.succ.inj h)

theorem addLeftCancel {a b c : Nat} (h : c + a = c + b) : a = b :=
  addRightCancel (c := c) (by rw [Nat.add_comm a c, Nat.add_comm b c]; exact h)

theorem leOfAddLeAddRight {a b : Nat} : ∀ {c : Nat}, a + c ≤ b + c → a ≤ b
  | 0, h => h
  | c+1, h => leOfAddLeAddRight (c := c) (Nat.le_of_succ_le_succ h)

theorem leOfAddLeAddLeft {a b c : Nat} (h : c + a ≤ c + b) : a ≤ b :=
  leOfAddLeAddRight (c := c) (by rw [Nat.add_comm a c, Nat.add_comm b c]; exact h)

theorem ltOfAddLtAddRight {a b c : Nat} (h : a + c < b + c) : a < b :=
  leOfAddLeAddRight (c := c) (by rw [Nat.succ_add]; exact h)

theorem leAddRight (a b : Nat) : a ≤ a + b := Nat.le_add_right a b

theorem leAddLeft (a b : Nat) : a ≤ b + a := by
  rw [Nat.add_comm]; exact Nat.le_add_right a b

theorem notLtOfLe {a b : Nat} (h : a ≤ b) : ¬ b < a :=
  fun h' => Nat.lt_irrefl a (Nat.lt_of_le_of_lt h h')

theorem notLeOfLt {a b : Nat} (h : a < b) : ¬ b ≤ a :=
  fun h' => Nat.lt_irrefl a (Nat.lt_of_lt_of_le h h')

theorem leOfNotLt {a b : Nat} (h : ¬ a < b) : b ≤ a :=
  match Nat.lt_or_ge a b with
  | Or.inl h' => absurd h' h
  | Or.inr h' => h'

theorem ltOfNotLe {a b : Nat} (h : ¬ a ≤ b) : b < a :=
  match Nat.lt_or_ge b a with
  | Or.inl h' => h'
  | Or.inr h' => absurd h' h

theorem exAddOfLe {a b : Nat} (h : a ≤ b) : ∃ k, b = a + k :=
  match Nat.le.dest h with
  | ⟨k, hk⟩ => ⟨k, hk.symm⟩

theorem mulLeMulLeft {a b : Nat} (k : Nat) (h : a ≤ b) : k * a ≤ k * b :=
  Nat.mul_le_mul_left k h

theorem mulLeMulRight {a b : Nat} (k : Nat) (h : a ≤ b) : a * k ≤ b * k :=
  Nat.mul_le_mul_right k h

theorem leOfMulLeMulLeft {a b c : Nat} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b :=
  Nat.le_of_mul_le_mul_left h hc

theorem ltOfMulLtMulLeft {a b c : Nat} (h : c * a < c * b) : a < b :=
  match Nat.lt_or_ge a b with
  | Or.inl h' => h'
  | Or.inr h' => absurd h (notLtOfLe (Nat.mul_le_mul_left c h'))

theorem ltOfMulLtMulRight {a b c : Nat} (h : a * c < b * c) : a < b :=
  ltOfMulLtMulLeft (c := c) (by rw [Nat.mul_comm c a, Nat.mul_comm c b]; exact h)

theorem mulLtMulLeft {a b c : Nat} (hc : 0 < c) (h : a < b) : c * a < c * b :=
  Nat.mul_lt_mul_of_pos_left h hc

theorem leAntisymm {a b : Nat} (h₁ : a ≤ b) (h₂ : b ≤ a) : a = b := Nat.le_antisymm h₁ h₂

/-! ### Truncated subtraction -/

theorem subAddCancel : ∀ (x y : Nat), y ≤ x → x - y + y = x
  | _, 0, _ => rfl
  | 0, _+1, h => absurd h (Nat.not_succ_le_zero _)
  | x+1, y+1, h => by
    rw [Nat.succ_sub_succ]
    exact congrArg Nat.succ (subAddCancel x y (Nat.le_of_succ_le_succ h))

theorem addSubCancel : ∀ (x y : Nat), x + y - y = x
  | _, 0 => rfl
  | x, y+1 => by
    show (x + y) + 1 - (y + 1) = x
    rw [Nat.succ_sub_succ]
    exact addSubCancel x y

theorem subEqOfEqAdd {x y z : Nat} (h : x = z + y) : x - y = z := by
  rw [h]; exact addSubCancel z y

/-! ### Division with remainder

`Nat.mod` is reduced to its fuelled core loop; the decomposition is proved by
recursion on the fuel. -/

theorem zeroDecomp (x y : Nat) : x = 0 * y + x :=
  (Nat.zero_add x).symm.trans (congrArg (· + x) (Nat.zero_mul y).symm)

theorem goStep {y : Nat} (hy : 0 < y) (fuel x : Nat) (h : x < fuel + 1) :
    Nat.modCore.go y hy (fuel+1) x h =
      dite (y ≤ x) (fun h' => Nat.modCore.go y hy fuel (x - y) (Nat.div_rec_fuel_lemma hy h' h))
        (fun _ => x) := rfl

theorem goDecomp {y : Nat} (hy : 0 < y) : ∀ (fuel x : Nat) (h : x < fuel),
    ∃ q, x = q * y + Nat.modCore.go y hy fuel x h
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | fuel+1, x, h => by
    rw [goStep]
    cases Nat.decLe y x with
    | isTrue hyx =>
      rw [difPos hyx]
      have ⟨q, hq⟩ := goDecomp hy fuel (x - y) (Nat.div_rec_fuel_lemma hy hyx h)
      refine ⟨q+1, ?_⟩
      rw [Nat.succ_mul, Nat.add_right_comm, ← hq]
      exact (subAddCancel x y hyx).symm
    | isFalse hyx =>
      rw [difNeg hyx]
      exact ⟨0, zeroDecomp x y⟩

theorem coreStep (x y : Nat) (hy : 0 < y) :
    Nat.modCore x y = Nat.modCore.go y hy (x+1) x (Nat.lt_succ_self _) := by
  unfold Nat.modCore
  exact difPos hy

/-- Every number is a multiple of `y` plus its remainder `x % y`. -/
theorem modDecomp (x y : Nat) (hy : 0 < y) : ∃ q, x = q * y + x % y :=
  match x with
  | 0 => ⟨0, show 0 = 0 * y + 0 from (Nat.zero_mul y).symm⟩
  | n+1 => by
    show ∃ q, n+1 = q * y + (ite (y ≤ n+1) (Nat.modCore (n+1) y) (n+1))
    cases Nat.decLe y (n+1) with
    | isTrue hle =>
      rw [ifPos hle, coreStep _ _ hy]
      exact goDecomp hy _ _ _
    | isFalse hn =>
      rw [ifNeg hn]
      exact ⟨0, zeroDecomp _ y⟩

theorem modLt (x : Nat) {y : Nat} (hy : 0 < y) : x % y < y := Nat.mod_lt x hy

/-- Quotient and remainder are unique. -/
theorem decompUnique {b q r q' r' : Nat} (hr : r < b) (hr' : r' < b)
    (h : q * b + r = q' * b + r') : q = q' ∧ r = r' := by
  match Nat.lt_or_ge q q' with
  | Or.inl hlt =>
    have ⟨d, hd⟩ := exAddOfLe hlt
    -- q' = q + 1 + d
    have big : q * b + b ≤ q' * b + r' := by
      rw [hd, addMul, addOneMul]
      exact Nat.le_trans (Nat.le_add_right _ (d * b)) (Nat.le_add_right _ r')
    exact absurd (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr _) (h ▸ big)) (Nat.lt_irrefl _)
  | Or.inr hge =>
    match Nat.eq_or_lt_of_le hge with
    | Or.inl heq =>
      exact ⟨heq.symm, addLeftCancel (heq ▸ h)⟩
    | Or.inr hlt =>
      have ⟨d, hd⟩ := exAddOfLe hlt
      have big : q' * b + b ≤ q * b + r := by
        rw [hd, addMul, addOneMul]
        exact Nat.le_trans (Nat.le_add_right _ (d * b)) (Nat.le_add_right _ r)
      exact absurd (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr' _) (h ▸ big)) (Nat.lt_irrefl _)

/-- The remainder is determined by any decomposition. -/
theorem modOfDecomp {x b q r : Nat} (hr : r < b) (h : x = q * b + r) : x % b = r := by
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  have ⟨q', hq'⟩ := modDecomp x b hb
  exact (decompUnique (modLt x hb) hr (hq'.symm.trans h)).2

theorem modOfLt {x b : Nat} (h : x < b) : x % b = x :=
  modOfDecomp h (zeroDecomp x b)

/-- Adding a multiple of the modulus does not change the remainder. -/
theorem addMulMod (x q b : Nat) (hb : 0 < b) : (x + q * b) % b = x % b := by
  have ⟨q', hq'⟩ := modDecomp x b hb
  apply modOfDecomp (modLt x hb)
  calc x + q * b = (q' * b + x % b) + q * b := congrArg (· + q * b) hq'
    _ = (q' + q) * b + x % b := by rw [addMul, Nat.add_right_comm]

end Kit

/-! ### Polynomial identities over `Nat` by normalisation

An expression tree is evaluated in an environment of variables. It is sent to
a list of monomials with coefficients. The soundness theorem says that the
evaluation of the normal form equals the evaluation of the tree, so two trees
with the same normal form have equal values in every environment. The
equality of normal forms is a closed computation. -/
namespace Poly

set_option genInjectivity false in
set_option genCtorIdx false in
inductive Expr where
  | var : Nat → Expr
  | const : Nat → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr

instance : Add Expr := ⟨Expr.add⟩
instance : Mul Expr := ⟨Expr.mul⟩

/-- Variable lookup with default `0`. -/
noncomputable def env : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i+1 => env xs i

noncomputable def Expr.eval (ρ : Nat → Nat) : Expr → Nat
  | .var i => ρ i
  | .const n => n
  | .add a b => a.eval ρ + b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ

/-- A monomial is a list of variable indices (with repetition). -/
noncomputable def evalMono (ρ : Nat → Nat) : List Nat → Nat
  | [] => 1
  | i :: m => ρ i * evalMono ρ m

/-- Sorted insertion of an index into a monomial. -/
noncomputable def insIdx (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: m => if i ≤ j then i :: j :: m else j :: insIdx i m

noncomputable def mulMono : List Nat → List Nat → List Nat
  | [], m => m
  | i :: m₁, m => insIdx i (mulMono m₁ m)

/-- Strict lexicographic order on monomials. -/
noncomputable def monoLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | i :: m, j :: n => if i < j then true else if j < i then false else monoLt m n

abbrev Term := List Nat × Nat
abbrev Pol := List Term

noncomputable def evalPol (ρ : Nat → Nat) : Pol → Nat
  | [] => 0
  | t :: p => t.2 * evalMono ρ t.1 + evalPol ρ p

noncomputable def insTerm (t : Term) : Pol → Pol
  | [] => [t]
  | s :: p =>
    if t.1 = s.1 then (s.1, t.2 + s.2) :: p
    else if monoLt t.1 s.1 then t :: s :: p
    else s :: insTerm t p

noncomputable def addPol : Pol → Pol → Pol
  | [], q => q
  | t :: p, q => insTerm t (addPol p q)

noncomputable def mulTerm (t : Term) : Pol → Pol
  | [] => []
  | s :: p => insTerm (mulMono t.1 s.1, t.2 * s.2) (mulTerm t p)

noncomputable def mulPol : Pol → Pol → Pol
  | [], _ => []
  | t :: p, q => addPol (mulTerm t q) (mulPol p q)

noncomputable def norm : Expr → Pol
  | .var i => [([i], 1)]
  | .const 0 => []
  | .const (n+1) => [([], n+1)]
  | .add a b => addPol (norm a) (norm b)
  | .mul a b => mulPol (norm a) (norm b)

theorem insIdxEval (ρ : Nat → Nat) (i : Nat) : ∀ m, evalMono ρ (insIdx i m) = ρ i * evalMono ρ m
  | [] => rfl
  | j :: m => by
    unfold insIdx
    cases Nat.decLe i j with
    | isTrue h => rw [Kit.ifPos h]; rfl
    | isFalse h =>
      rw [Kit.ifNeg h]
      show ρ j * evalMono ρ (insIdx i m) = ρ i * (ρ j * evalMono ρ m)
      rw [insIdxEval ρ i m, Kit.mulLeftComm]

theorem mulMonoEval (ρ : Nat → Nat) : ∀ m₁ m₂,
    evalMono ρ (mulMono m₁ m₂) = evalMono ρ m₁ * evalMono ρ m₂
  | [], m₂ => (Nat.one_mul _).symm
  | i :: m₁, m₂ => by
    show evalMono ρ (insIdx i (mulMono m₁ m₂)) = (ρ i * evalMono ρ m₁) * evalMono ρ m₂
    rw [insIdxEval, mulMonoEval ρ m₁ m₂, Kit.mulAssoc]

theorem insTermEval (ρ : Nat → Nat) (t : Term) : ∀ p,
    evalPol ρ (insTerm t p) = t.2 * evalMono ρ t.1 + evalPol ρ p
  | [] => rfl
  | s :: p => by
    unfold insTerm
    cases decEq t.1 s.1 with
    | isTrue h =>
      rw [Kit.ifPos h]
      show (t.2 + s.2) * evalMono ρ s.1 + evalPol ρ p = t.2 * evalMono ρ t.1 + (s.2 * evalMono ρ s.1 + evalPol ρ p)
      rw [h, Kit.addMul, Nat.add_assoc]
    | isFalse h =>
      rw [Kit.ifNeg h]
      cases monoLt t.1 s.1 with
      | true => rfl
      | false =>
        show s.2 * evalMono ρ s.1 + evalPol ρ (insTerm t p) = t.2 * evalMono ρ t.1 + (s.2 * evalMono ρ s.1 + evalPol ρ p)
        rw [insTermEval ρ t p, Nat.add_left_comm]

theorem addPolEval (ρ : Nat → Nat) : ∀ p q, evalPol ρ (addPol p q) = evalPol ρ p + evalPol ρ q
  | [], q => (Nat.zero_add _).symm
  | t :: p, q => by
    show evalPol ρ (insTerm t (addPol p q)) = (t.2 * evalMono ρ t.1 + evalPol ρ p) + evalPol ρ q
    rw [insTermEval, addPolEval ρ p q, Nat.add_assoc]

theorem mulTermEval (ρ : Nat → Nat) (t : Term) : ∀ q,
    evalPol ρ (mulTerm t q) = (t.2 * evalMono ρ t.1) * evalPol ρ q
  | [] => rfl
  | s :: q => by
    show evalPol ρ (insTerm (mulMono t.1 s.1, t.2 * s.2) (mulTerm t q)) =
      (t.2 * evalMono ρ t.1) * (s.2 * evalMono ρ s.1 + evalPol ρ q)
    rw [insTermEval, mulTermEval ρ t q, Nat.left_distrib]
    show (t.2 * s.2) * evalMono ρ (mulMono t.1 s.1) + _ = _
    rw [mulMonoEval]
    apply congrArg (· + (t.2 * evalMono ρ t.1) * evalPol ρ q)
    rw [Kit.mulAssoc, Kit.mulAssoc, Kit.mulLeftComm s.2 (evalMono ρ t.1)]

theorem mulPolEval (ρ : Nat → Nat) : ∀ p q, evalPol ρ (mulPol p q) = evalPol ρ p * evalPol ρ q
  | [], q => (Nat.zero_mul _).symm
  | t :: p, q => by
    show evalPol ρ (addPol (mulTerm t q) (mulPol p q)) = (t.2 * evalMono ρ t.1 + evalPol ρ p) * evalPol ρ q
    rw [addPolEval, mulTermEval, mulPolEval ρ p q, Kit.addMul]

theorem normEval (ρ : Nat → Nat) : ∀ e, evalPol ρ (norm e) = e.eval ρ
  | .var i => by
    show 1 * (ρ i * 1) + 0 = ρ i
    rw [Nat.one_mul, Nat.mul_one, Nat.add_zero]
  | .const 0 => rfl
  | .const (n+1) => by
    show (n+1) * 1 + 0 = n+1
    rw [Nat.mul_one]
  | .add a b => by
    show evalPol ρ (addPol (norm a) (norm b)) = a.eval ρ + b.eval ρ
    rw [addPolEval, normEval ρ a, normEval ρ b]
  | .mul a b => by
    show evalPol ρ (mulPol (norm a) (norm b)) = a.eval ρ * b.eval ρ
    rw [mulPolEval, normEval ρ a, normEval ρ b]

/-- Two expressions with the same normal form agree in every environment. -/
theorem identity (ρ : Nat → Nat) (e₁ e₂ : Expr) (h : norm e₁ = norm e₂) :
    e₁.eval ρ = e₂.eval ρ := by
  rw [← normEval ρ e₁, ← normEval ρ e₂, h]

/-- Named variables for writing expressions. -/
noncomputable def x0 : Expr := .var 0
noncomputable def x1 : Expr := .var 1
noncomputable def x2 : Expr := .var 2
noncomputable def x3 : Expr := .var 3
noncomputable def x4 : Expr := .var 4

end Poly

namespace Kit

/-- Remainder of a sum. -/
theorem addMod (x y b : Nat) (hb : 0 < b) : (x + y) % b = (x % b + y % b) % b := by
  have ⟨qx, hx⟩ := modDecomp x b hb
  have ⟨qy, hy⟩ := modDecomp y b hb
  calc (x + y) % b = ((x % b + y % b) + (qx + qy) * b) % b := by
        apply congrArg (· % b)
        calc x + y = (qx * b + x % b) + (qy * b + y % b) := by rw [← hx, ← hy]
          _ = (x % b + y % b) + (qx + qy) * b :=
            Poly.identity (Poly.env [qx, b, x % b, qy, y % b])
              ((Poly.x0 * Poly.x1 + Poly.x2) + (Poly.x3 * Poly.x1 + Poly.x4))
              ((Poly.x2 + Poly.x4) + (Poly.x0 + Poly.x3) * Poly.x1) (by decide)
    _ = (x % b + y % b) % b := addMulMod _ _ _ hb

/-- Remainder of a product by a natural number. -/
theorem mulModLeft (c x b : Nat) (hb : 0 < b) : (c * x) % b = (c * (x % b)) % b := by
  have ⟨qx, hx⟩ := modDecomp x b hb
  calc (c * x) % b = (c * (x % b) + (c * qx) * b) % b := by
        apply congrArg (· % b)
        calc c * x = c * (qx * b + x % b) := congrArg (c * ·) hx
          _ = c * (x % b) + (c * qx) * b := by
            rw [Nat.left_distrib, Nat.add_comm, mulAssoc]
    _ = (c * (x % b)) % b := addMulMod _ _ _ hb

end Kit

namespace LonelyRunner
/-- At time a/b the runner with integer speed v is at circular distance >= 1/k from the start. -/
noncomputable def farAt (k a b v : Nat) : Prop := b ≤ k * ((a * v) % b) ∧ k * ((a * v) % b) ≤ (k - 1) * b

/-- At time `a/b` all runners with speeds in the list are at circular distance `≥ 1/k`
from the start. -/
noncomputable def allFar (k a b : Nat) : List Nat → Prop
  | [] => True
  | v :: vs => farAt k a b v ∧ allFar k a b vs

/-- The runner at rest is lonely at time `a/b` (with `b > 0`): every runner with a speed in `vs`
is at circular distance `≥ 1/k` from it. -/
noncomputable def lonelyAt (k a b : Nat) (vs : List Nat) : Prop := 0 < b ∧ allFar k a b vs

/-- The runner at rest is lonely at some rational time `a/b`. -/
noncomputable def lonely (k : Nat) (vs : List Nat) : Prop := ∃ a b, lonelyAt k a b vs
end LonelyRunner
end ClockFacts

namespace RaceClock
private theorem addRightCancel {a b : Nat} : (c : Nat) → a + c = b + c → a = b
  | 0, h => h
  | c + 1, h => addRightCancel c (Nat.succ.inj h)
class Tally (α : Type) where
  zero : α
  add : α → α → α
  assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  comm : ∀ a b : α, add a b = add b a
  zero_add : ∀ a : α, add zero a = a
  cancel : ∀ a b c : α, add a c = add b c → a = b

instance natTally : Tally Nat where
  zero := 0
  add := Nat.add
  assoc := Nat.add_assoc
  comm := Nat.add_comm
  zero_add := Nat.zero_add
  cancel := fun _ _ c h => addRightCancel c h

def sumTo {α : Type} [Tally α] : Nat → (Nat → α) → α
  | 0, _ => Tally.zero
  | n + 1, f => Tally.add (sumTo n f) (f n)
def Balanced {A : Type} [Tally A] (s debit credit : Nat → A) (n : Nat) : Prop :=
  Tally.add (s n) (sumTo n debit) = Tally.add (s 0) (sumTo n credit)

theorem finite_balance {A : Type} [Tally A] (s debit credit : Nat → A) (N : Nat) :
    (∀ i, i<N → Tally.add (s (i+1)) (debit i) = Tally.add (s i) (credit i)) ↔
    (∀ n, n≤N → Balanced s debit credit n) := by
  constructor
  · intro step n
    induction n with
    | zero => intro; rfl
    | succ i ih =>
      intro hi
      have q := ih (Nat.le_of_succ_le hi)
      unfold Balanced at q ⊢
      rw [sumTo, sumTo, Tally.comm (sumTo i debit), ← Tally.assoc,
          step i hi, Tally.assoc (s i), Tally.comm (credit i), ← Tally.assoc,
          q, Tally.assoc]
  · intro total i hi
    have a := total i (Nat.le_of_lt hi)
    have b := total (i+1) hi
    unfold Balanced at a b
    rw [sumTo, sumTo, Tally.comm (sumTo i debit), ← Tally.assoc,
        ← Tally.assoc (s 0), ← a, Tally.assoc (s i), Tally.comm (sumTo i debit),
        ← Tally.assoc (s i)] at b
    exact Tally.cancel _ _ _ b
end RaceClock

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace RaceClock
open ClockFacts ClockFacts.Kit ClockFacts.LonelyRunner
section
def top (x : UInt64) : UInt64 :=
  if x < 9223372036854775808 then 0 else 1
def turn (x : UInt64) : UInt64 := x + x
def enter (m x y : UInt64) : UInt64 :=
  if x < m then (if y < m then 1 else if y = m then 1 else 0) else 0
def pass (m x y : UInt64) : UInt64 :=
  if x < m - y then x + y else x - (m - y)
def wrap (m x y : UInt64) : UInt64 :=
  if x < m - y then 0 else 1
def previous (m z y : UInt64) : UInt64 :=
  if z < y then m - (y - z) else z - y
def undo (z y : UInt64) : UInt64 :=
  if z < y then 1 else 0
def crown (k v h r q x : UInt64) : UInt64 :=
  pass k (pass k h q) (wrap v r x)
def debit (k v h r q x : UInt64) : UInt64 :=
  wrap k h q + wrap k (pass k h q) (wrap v r x)
def rewind (k a b q x : UInt64) : UInt64 :=
  previous k (previous k a (undo b x)) q
def scope (k v h r : UInt64) : UInt64 :=
  if k < 2 then 0 else if h < k then (if r < v then 1 else 0) else 0
def distant (k h r : UInt64) : UInt64 :=
  if h = 0 then 0 else if h < k - 1 then 1 else if r = 0 then 1 else 0
def middle (v j : UInt64) : UInt64 :=
  if j < v then (if j < v - j then 1 else 0) else 0
def tick (j : UInt64) : UInt64 := j + 1
def count (m x : UInt64) : UInt64 :=
  if x < m then 1 else 0
end
end RaceClock

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace RaceClock
open ClockFacts ClockFacts.Kit ClockFacts.LonelyRunner
section
abbrev U := UInt64

theorem word_read {x : Nat} (ok : x < UInt64.size) : (UInt64.ofNat x).toNat = x :=
  modOfLt ok

theorem word_add {s r : U} (ok : s.toNat+r.toNat < UInt64.size) :
    (s+r).toNat=s.toNat+r.toNat := modOfLt ok

theorem word_diff {s r : U} (ok : r.toNat≤s.toNat) :
    (s-r).toNat=s.toNat-r.toNat := by
  let M:=UInt64.size
  let a:=s.toNat
  let b:=r.toNat
  have ha:a<M:=UInt64.toNat_lt _
  have hb : b ≤ M := Nat.le_trans ok (Nat.le_of_lt ha)
  have x : (a-b)+(M-b+b)=M-b+(a-b+b) := by
    rw [←Nat.add_assoc,Nat.add_comm (a-b),Nat.add_assoc]
  have ba : a-b+b = a := subAddCancel _ _ ok
  rw [subAddCancel _ _ hb,ba] at x
  change (M-b+a)%M=a-b
  apply modOfDecomp (q:=1) (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)
  rw [←x,Nat.one_mul,Nat.add_comm]

theorem tick_ok {m j : U} (h : j.toNat<m.toNat) : (tick j).toNat=j.toNat+1 :=
  word_add (Nat.lt_of_le_of_lt h (UInt64.toNat_lt _))

theorem count_ok (m x : U) : count m x=1 ↔ x.toNat<m.toNat := by
  unfold count
  split
  · rename_i h; exact ⟨fun _=>h, fun _=>rfl⟩
  · rename_i h; exact ⟨fun e=>False.elim ((by decide : (0:U)≠1) e),fun q=>False.elim (h q)⟩

theorem enter_ok (m x y : U) : enter m x y=1 ↔ x.toNat<m.toNat ∧ y.toNat≤m.toNat := by
  unfold enter
  split
  · rename_i h
    split
    · rename_i p; exact ⟨fun _=>⟨h,Nat.le_of_lt p⟩,fun _=>rfl⟩
    · rename_i p
      split
      · rename_i e; subst y; exact ⟨fun _=>⟨h,Nat.le_refl _⟩,fun _=>rfl⟩
      · rename_i e
        refine ⟨fun q=>False.elim ((by decide : (0:U)≠1) q),fun q=>?_⟩
        exact False.elim (e (UInt64.toNat_inj.mp (leAntisymm q.2 (leOfNotLt p))))
  · rename_i h
    exact ⟨fun q=>False.elim ((by decide : (0:U)≠1) q),fun q=>False.elim (h q.1)⟩

theorem middle_ok (v j : U) : middle v j=1 ↔ 2*j.toNat<v.toNat := by
  rw [twoMul]
  unfold middle
  split
  · rename_i h
    have le : j.toNat≤v.toNat:=Nat.le_of_lt h
    have eq : (v-j).toNat+j.toNat=v.toNat:=by rw [word_diff le,subAddCancel _ _ le]
    split
    · rename_i p
      exact ⟨fun _=>eq ▸ Nat.add_lt_add_right (show j.toNat<(v-j).toNat from p) j.toNat,fun _=>rfl⟩
    · rename_i p
      refine ⟨fun q=>False.elim ((by decide : (0:U)≠1) q),fun q=>?_⟩
      exact False.elim (p (ltOfAddLtAddRight (a:=j.toNat) (b:=(v-j).toNat) (c:=j.toNat) (by rw [eq]; exact q)))
  · rename_i p
    exact ⟨fun q=>False.elim ((by decide : (0:U)≠1) q),
      fun q=>False.elim (p (Nat.lt_of_le_of_lt (leAddRight _ _) q))⟩
end
end RaceClock

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace RaceClock
open ClockFacts ClockFacts.Kit ClockFacts.LonelyRunner
section
def RightStep (m x y : U) : Prop :=
  (pass m x y).toNat<m.toNat ∧ (wrap m x y).toNat≤1 ∧
  (pass m x y).toNat+(wrap m x y).toNat*m.toNat=x.toNat+y.toNat

theorem single_digit {m x y : U} (hx : x.toNat<m.toNat) (hy : y.toNat≤m.toNat) :
    RightStep m x y := by
  have E : (m-y).toNat+y.toNat=m.toNat:=by rw [word_diff hy,subAddCancel _ _ hy]
  unfold RightStep pass wrap
  by_cases a : x<m-y
  · have s:x.toNat+y.toNat<m.toNat:=by
      have := Nat.add_lt_add_right (show x.toNat<(m-y).toNat from a) y.toNat
      rw [E] at this
      exact this
    rw [ifPos a,ifPos a,word_add (Nat.lt_trans s (UInt64.toNat_lt _))]
    change _ ∧ 0≤1 ∧ _+0*m.toNat=_
    rw [Nat.zero_mul]
    exact ⟨s,by decide,rfl⟩
  · have s:(m-y).toNat≤x.toNat:=leOfNotLt a
    rw [ifNeg a,ifNeg a,word_diff s]
    change _ ∧ 1≤1 ∧ _+1*m.toNat=_
    refine ⟨Nat.lt_of_le_of_lt (Nat.sub_le _ _) hx, Nat.le_refl _, ?_⟩
    rw [Nat.one_mul,←E,←Nat.add_assoc,subAddCancel _ _ s]

theorem single_iff {m x y : U} (hx : x.toNat<m.toNat) :
    RightStep m x y ↔ y.toNat≤m.toNat := by
  refine ⟨?_,single_digit hx⟩
  intro step
  by_cases ok : y.toNat≤m.toNat
  · exact ok
  · have too:=ltOfNotLe ok
    have q: UInt64.size-y.toNat+m.toNat<UInt64.size:=by
      have j:=Nat.add_lt_add_left too (UInt64.size-y.toNat)
      rw [subAddCancel _ _ (Nat.le_of_lt (UInt64.toNat_lt y))] at j
      exact j
    have a:x<m-y:=by
      change x.toNat<(UInt64.size-y.toNat+m.toNat)%UInt64.size
      rw [modOfLt q]
      exact Nat.lt_of_lt_of_le hx (leAddLeft _ _)
    have h:=step.2.2
    have c: (wrap m x y).toNat=0:=by unfold wrap; rw [ifPos a]; rfl
    rw [c,Nat.zero_mul,Nat.add_zero] at h
    exact False.elim (notLeOfLt (Nat.lt_trans step.1 too) (h.symm ▸ leAddLeft y.toNat x.toNat))

theorem single_residue {m x y : U} (hx : x.toNat<m.toNat) (hy : y.toNat≤m.toNat) :
    (pass m x y).toNat=(x.toNat+y.toNat)%m.toNat := by
  have a:=single_digit hx hy
  exact (modOfDecomp (q:=(wrap m x y).toNat) a.1 (by rw [←a.2.2,Nat.add_comm])).symm
end
end RaceClock

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace RaceClock
open ClockFacts ClockFacts.Kit ClockFacts.LonelyRunner
section
theorem digit_inverse {m x y : U} (hx : x.toNat<m.toNat) (hy : y.toNat≤m.toNat) :
    previous m (pass m x y) y = x ∧ undo (pass m x y) y = wrap m x y := by
  let z:=pass m x y
  let c:=wrap m x y
  have B:z.toNat+c.toNat*m.toNat=x.toNat+y.toNat:=(single_digit hx hy).2.2
  have H:c.toNat≤1:=(single_digit hx hy).2.1
  change previous m z y=x ∧ undo z y=c
  unfold previous undo
  cases Nat.eq_zero_or_pos c.toNat with
  | inl e =>
    rw [e,Nat.zero_mul,Nat.add_zero] at B
    have le:y.toNat≤z.toNat:=by rw [B];exact leAddLeft _ _
    have n:¬z<y:=notLtOfLe le
    rw [ifNeg n,ifNeg n]
    refine ⟨UInt64.toNat_inj.mp ?_,UInt64.toNat_inj.mp e.symm⟩
    rw [word_diff le, B,addSubCancel]
  | inr h =>
    have e:c.toNat=1:=leAntisymm H h
    rw [e,Nat.one_mul] at B
    have zy:z.toNat<y.toNat:=by
      apply ltOfAddLtAddRight (c:=m.toNat)
      rw [B,Nat.add_comm y.toNat]
      exact Nat.add_lt_add_right hx _
    have test:z<y:=zy
    rw [ifPos test,ifPos test]
    refine ⟨UInt64.toNat_inj.mp ?_,UInt64.toNat_inj.mp e.symm⟩
    have le:(y-z).toNat≤m.toNat:=by
      rw [word_diff (Nat.le_of_lt zy)]
      exact Nat.le_trans (Nat.sub_le _ _) hy
    rw [word_diff le,word_diff (Nat.le_of_lt zy)]
    apply subEqOfEqAdd
    apply ClockFacts.Kit.addRightCancel (c:=z.toNat)
    rw [Nat.add_comm m.toNat z.toNat,B,Nat.add_assoc (x.toNat),subAddCancel _ _ (Nat.le_of_lt zy)]

theorem full_carry {m x : U} (hx : x.toNat<m.toNat) :
    pass m x m=x ∧ wrap m x m=1 := by
  have zero:(m-m).toNat=0:=by rw [word_diff (Nat.le_refl _),Nat.sub_self]
  have no:¬x<m-m:=notLtOfLe (show (m-m).toNat≤x.toNat from zero.symm ▸ Nat.zero_le _)
  unfold pass wrap
  rw [ifNeg no,ifNeg no]
  refine ⟨UInt64.toNat_inj.mp ?_,rfl⟩
  rw [word_diff (leOfNotLt no),zero,Nat.sub_zero]
end
end RaceClock

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace RaceClock
open ClockFacts ClockFacts.Kit ClockFacts.LonelyRunner
section
abbrev Cell := U × U

def Ready (k v : U) : Prop := 2≤k.toNat ∧ 0<v.toNat
def Inside (k v : U) (x : Cell) : Prop := x.1.toNat<k.toNat ∧ x.2.toNat<v.toNat
def Input (k v : U) (x : Cell) : Prop := x.1.toNat<k.toNat ∧ x.2.toNat≤v.toNat
def value (v : U) (x : Cell) := x.1.toNat*v.toNat+x.2.toNat
def modulus (k v : U) := k.toNat*v.toNat

def advance (k v : U) (a b : Cell) : Cell :=
  (crown k v a.1 a.2 b.1 b.2,pass v a.2 b.2)
def spend (k v : U) (a b : Cell) := debit k v a.1 a.2 b.1 b.2
def reverseStep (k v : U) (z b : Cell) : Cell :=
  (rewind k z.1 z.2 b.1 b.2, previous v z.2 b.2)

variable {k v : U} {a b : Cell}

theorem Ready.pos (r : Ready k v) : 0<k.toNat := Nat.lt_of_lt_of_le (by decide : 0<2) r.1
theorem Ready.width (r : Ready k v) : 0<modulus k v := Nat.mul_pos r.pos r.2

theorem Inside.input (h : Inside k v a) : Input k v a := ⟨h.1,Nat.le_of_lt h.2⟩

theorem Inside.bound (h : Inside k v a) : value v a < modulus k v := by
  have P:=mulLeMulRight v.toNat h.1
  rw [Nat.succ_mul] at P
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h.2 _) P

theorem Input.bound (h : Input k v a) : value v a ≤ modulus k v := by
  have P:=mulLeMulRight v.toNat h.1
  rw [Nat.succ_mul] at P
  exact Nat.le_trans (Nat.add_le_add_left h.2 _) P

theorem unique_pair (ha : Inside k v a) (hb : Inside k v b) (e : value v a=value v b) :
    a=b := by
  have d:=decompUnique ha.2 hb.2 e
  have p:=UInt64.toNat_inj.mp d.1
  have q:=UInt64.toNat_inj.mp d.2
  change (a.1, a.2) = (b.1, b.2)
  rw [p,q]

theorem scope_ok (k v h r : U) : scope k v h r = 1 ↔ 2≤k.toNat ∧ Inside k v (h,r) := by
  unfold scope
  split
  · rename_i no
    exact ⟨fun q=>False.elim ((by decide : (0:U)≠1) q),fun q=>False.elim (notLeOfLt no q.1)⟩
  · rename_i yes
    have e:2≤k.toNat:=leOfNotLt yes
    split
    · rename_i p
      split
      · rename_i q; exact ⟨fun _=>⟨e,p,q⟩,fun _=>rfl⟩
      · rename_i n
        exact ⟨fun q=>False.elim ((by decide : (0:U)≠1) q),fun q=>False.elim (n q.2.2)⟩
    · rename_i n
      exact ⟨fun q=>False.elim ((by decide : (0:U)≠1) q),fun q=>False.elim (n q.2.1)⟩
end
end RaceClock

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace RaceClock
open ClockFacts ClockFacts.Kit ClockFacts.LonelyRunner
section
private theorem cross4 (a b c d : Nat) : (a+b)+(c+d)=(a+c)+(b+d) := by
  rw [Nat.add_assoc a b,←Nat.add_assoc b, Nat.add_comm b c,Nat.add_assoc c,
      ←Nat.add_assoc a]

private theorem join_digits {v k h r q x u y z d f g : Nat}
    (l : z+d*v=r+x) (p : u+f*k=h+q) (t : y+g*k=u+d) :
    y*v+z+(f+g)*(k*v)=h*v+r+(q*v+x) := by
  have two:y+(f+g)*k=h+q+d:=by
    rw [addMul,Nat.add_comm (f*k),←Nat.add_assoc,t,Nat.add_right_comm u d,p]
  rw [cross4 (h*v),←l,←addMul,Nat.add_comm z (d*v),←Nat.add_assoc ((h+q)*v),
      ←addMul,←two,addMul y,mulAssoc _ k v,Nat.add_right_comm (y*v)]

variable {k v : U} {a b : Cell}

theorem mixed_balance (r : Ready k v) (ha : Inside k v a) (hb : Input k v b) :
    Inside k v (advance k v a b) ∧
    value v (advance k v a b)+(spend k v a b).toNat*modulus k v=value v a+value v b := by
  have l:=single_digit ha.2 hb.2
  have p:=single_digit ha.1 (Nat.le_of_lt hb.1)
  have t:=single_digit p.1 (Nat.le_trans l.2.1 r.pos)
  refine ⟨⟨t.1,l.1⟩,?_⟩
  have d:=Nat.lt_of_le_of_lt (Nat.add_le_add p.2.1 t.2.1) (by decide : 1+1<UInt64.size)
  unfold spend debit
  rw [word_add d]
  exact join_digits l.2.2 p.2.2 t.2.2

theorem mixed_carry (r : Ready k v) (ha : Inside k v a) (hb : Input k v b) :
    (spend k v a b).toNat≤1 := by
  have bound:=Nat.add_lt_add_of_lt_of_le ha.bound hb.bound
  have E:=(mixed_balance r ha hb).2
  have small:=Nat.lt_of_le_of_lt (leAddLeft ((spend k v a b).toNat*modulus k v) (value v (advance k v a b)))
    (E.symm ▸ bound : value v (advance k v a b)+(spend k v a b).toNat*modulus k v<modulus k v+modulus k v)
  rw [←twoMul] at small
  exact Nat.le_of_lt_succ (ltOfMulLtMulRight small)

theorem mixed_residue (r : Ready k v) (ha : Inside k v a) (hb : Input k v b) :
    value v (advance k v a b)=(value v a+value v b)%modulus k v := by
  have Z:=mixed_balance r ha hb
  exact (modOfDecomp (q:=(spend k v a b).toNat) Z.1.bound (by rw [←Z.2,Nat.add_comm])).symm

theorem mixed_inverse (r : Ready k v) (ha : Inside k v a) (hb : Input k v b) :
    reverseStep k v (advance k v a b) b=a := by
  have l:=single_digit ha.2 hb.2
  have p:=single_digit ha.1 (Nat.le_of_lt hb.1)
  have il:=digit_inverse ha.2 hb.2
  have ip:=digit_inverse ha.1 (Nat.le_of_lt hb.1)
  have it:=digit_inverse p.1 (Nat.le_trans l.2.1 r.pos)
  unfold reverseStep advance
  dsimp only [rewind,crown]
  rw [il.2,it.1,ip.1,il.1]
end
end RaceClock

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace RaceClock
open ClockFacts ClockFacts.Kit ClockFacts.LonelyRunner
section
def Recorded (k v : U) (s b : Nat → Cell) (d : Nat → U) (N : Nat) : Prop :=
  ∀ n,n≤N → Balanced (fun i=>value v (s i)) (fun i=>(d i).toNat*modulus k v)
    (fun i=>value v (b i)) n

def Scheduled (k v : U) (s b : Nat → Cell) (d : Nat → U) (N : Nat) : Prop :=
  ∀ i,i<N → s (i+1)=advance k v (s i) (b i) ∧ d i=spend k v (s i) (b i)

variable {k v : U} {s b : Nat → Cell} {d : Nat → U} {N : Nat}

theorem reconstructed (r : Ready k v) (hs : ∀ i,i≤N → Inside k v (s i))
    (hb : ∀ i,i<N → Input k v (b i)) :
    Scheduled k v s b d N ↔ Recorded k v s b d N := by
  have B:=finite_balance (fun i=>value v (s i)) (fun i=>(d i).toNat*modulus k v)
    (fun i=>value v (b i)) N
  constructor
  · intro step
    apply B.mp
    intro i hi
    have H:=step i hi
    change value v (s (i+1))+(d i).toNat*modulus k v=value v (s i)+value v (b i)
    rw [H.1,H.2]
    exact (mixed_balance r (hs i (Nat.le_of_lt hi)) (hb i hi)).2
  · intro T i hi
    have eq:=B.mpr T i hi
    change value v (s (i+1))+(d i).toNat*modulus k v=value v (s i)+value v (b i) at eq
    have P:=mixed_balance r (hs i (Nat.le_of_lt hi)) (hb i hi)
    have J:=hs (i+1) hi
    have uq:=decompUnique (q:=(d i).toNat) (q':=(spend k v (s i) (b i)).toNat)
      J.bound P.1.bound (by rw [Nat.add_comm,eq,←P.2,Nat.add_comm])
    exact ⟨unique_pair J P.1 uq.2, UInt64.toNat_inj.mp uq.1⟩

def walk (k v : U) (a : Cell) (b : Nat → Cell) : Nat → Cell
  | 0 => a
  | i+1 => advance k v (walk k v a b i) (b i)

theorem walk_inside {a : Cell} (r : Ready k v) (ha : Inside k v a)
    (hb : ∀ i,Input k v (b i)) (n : Nat) : Inside k v (walk k v a b n) := by
  induction n with
  | zero => exact ha
  | succ i ih => exact (mixed_balance r ih (hb i)).1

theorem walk_all {a : Cell} (r : Ready k v) (ha : Inside k v a)
    (hb : ∀ i,Input k v (b i)) (N : Nat) :
    Recorded k v (walk k v a b) b (fun i=>spend k v (walk k v a b i) (b i)) N :=
  (reconstructed r (fun i _=>walk_inside r ha hb i) (fun i _=>hb i)).mp
    (fun _ _ => ⟨rfl,rfl⟩)

theorem retrace (r : Ready k v) (hs : ∀ i,i≤N → Inside k v (s i))
    (hb : ∀ i,i<N → Input k v (b i)) (h : Recorded k v s b d N) (i : Nat) (hi : i<N) :
    reverseStep k v (s (i+1)) (b i) = s i := by
  rw [((reconstructed r hs hb).mpr h i hi).1]
  exact mixed_inverse r (hs i (Nat.le_of_lt hi)) (hb i hi)
end
end RaceClock

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace RaceClock
open ClockFacts ClockFacts.Kit ClockFacts.LonelyRunner
section
theorem read_top (w : U) : top w=0 ∨ top w=1 := by
  unfold top
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem low_half {m h n : Nat} (e : h+h=m) (d : n<h) :
    0*m+(n+n)%m=n+n := by
  have sm:n+n<m:=by rw [←e];exact Nat.add_lt_add d d
  rw [Nat.zero_mul,Nat.zero_add,modOfLt sm]

private theorem high_half {m h n : Nat} (e : h+h=m) (d : h≤n) (bn : n<m) :
    1*m+(n+n)%m=n+n := by
  have a:m≤n+n:=by rw [←e];exact Nat.add_le_add d d
  have small:n+n-m<m:=by
    apply ltOfAddLtAddRight (c:=m)
    rw [subAddCancel _ _ a]
    exact Nat.add_lt_add bn bn
  have left:n+n=1*m+(n+n-m):=by
    rw [Nat.one_mul,Nat.add_comm m,subAddCancel _ _ a]
  rw [modOfDecomp small left]
  exact left.symm

theorem turn_balance (w : U) :
    (top w).toNat*UInt64.size+(turn w).toNat=w.toNat+w.toNat := by
  have E:9223372036854775808+9223372036854775808=UInt64.size:=by decide
  unfold top
  split
  · rename_i e; exact low_half (n:=w.toNat) E e
  · rename_i e; exact high_half (n:=w.toNat) E (leOfNotLt e) (UInt64.toNat_lt _)

def trailing (w : U) : Nat → U
  | 0 => w
  | n+1 => turn (trailing w n)

def leading (w : U) : Nat → Nat
  | 0 => 0
  | n+1 => leading w n+leading w n+(top (trailing w n)).toNat

theorem bits_read (w : U) (n : Nat) :
    leading w n*UInt64.size+(trailing w n).toNat=2^n*w.toNat := by
  induction n with
  | zero =>
    rw [leading,trailing,Nat.zero_mul,Nat.zero_add,Nat.pow_zero,Nat.one_mul]
  | succ n ih =>
    rw [leading,trailing,addMul,Nat.add_assoc,turn_balance,addMul,
        Nat.pow_succ,Nat.mul_comm _ 2,mulAssoc 2, twoMul,←ih]
    have q : ∀ a b : Nat, a+a+(b+b)=a+b+(a+b):=by
      intro a b
      rw [Nat.add_assoc a a, Nat.add_left_comm a b b,←Nat.add_assoc a b (a+b)]
    exact q _ _

private theorem close_word (n : Nat) (ok : 2^n=UInt64.size) (w : U) :
    leading w n=w.toNat ∧ trailing w n=0 := by
  have p:=bits_read w n
  rw [ok,Nat.mul_comm UInt64.size w.toNat,←Nat.add_zero (w.toNat*UInt64.size)] at p
  have j:=decompUnique (b:=UInt64.size) (q:=leading w n) (q':=w.toNat)
    (UInt64.toNat_lt (trailing w n)) (by decide : 0<UInt64.size) p
  exact ⟨j.1,UInt64.toNat_inj.mp j.2⟩

theorem whole_word (w : U) : leading w 64=w.toNat ∧ trailing w 64=0 :=
  close_word 64 (by decide) w
end
end RaceClock

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace RaceClock
open ClockFacts ClockFacts.Kit ClockFacts.LonelyRunner
section
def Represents (k v : U) (x : Cell) (n : Nat) : Prop :=
  Inside k v x ∧ value v x=n%modulus k v

def bits (k v : U) (b : Cell) (w : U) : Nat → Cell
  | 0 => (0,0)
  | i+1 =>
    let t:=bits k v b w i
    let twice:=advance k v t t
    if top (trailing w i)=0 then twice else advance k v twice b

def scale (k v : U) (b : Cell) (w : U) := bits k v b w 64

variable {k v w : U} {a b : Cell} {p q : Nat}

theorem mixed_add (r : Ready k v) (A : Represents k v a p) (B : Input k v b)
    (E : value v b%modulus k v=q%modulus k v) :
    Represents k v (advance k v a b) (p+q) := by
  refine ⟨(mixed_balance r A.1 B).1,?_⟩
  rw [mixed_residue r A.1 B,addMod p q _ r.width,←A.2,←E]
  rw [addMod (value v a) (value v b) _ r.width,modOfLt A.1.bound]

theorem Represents.sum (r : Ready k v) (A : Represents k v a p) (B : Represents k v b q) :
    Represents k v (advance k v a b) (p+q) :=
  mixed_add r A B.1.input ((modOfLt B.1.bound).trans B.2)

theorem bits_acc (r : Ready k v) (B : Input k v b) (w : U) (n : Nat) :
    Represents k v (bits k v b w n) (leading w n*value v b) := by
  induction n with
  | zero =>
    rw [bits,leading,Nat.zero_mul]
    refine ⟨⟨r.pos,r.2⟩,?_⟩
    change 0*v.toNat+0=0%modulus k v
    rw [Nat.zero_mul,modOfLt r.width]
  | succ n ih =>
    have twice:=Represents.sum r ih ih
    rw [bits,leading,addMul,addMul]
    cases read_top (trailing w n) with
    | inl z =>
      rw [z,ifPos rfl]
      change Represents k v _ (_+0*value v b)
      rw [Nat.zero_mul,Nat.add_zero]
      exact twice
    | inr o =>
      rw [o,ifNeg (by decide : (1:U)≠0)]
      change Represents k v _ (_+1*value v b)
      rw [Nat.one_mul]
      exact mixed_add r twice B rfl

theorem exact_scale (r : Ready k v) (B : Input k v b) (w : U) :
    Represents k v (scale k v b w) (w.toNat*value v b) := by
  have E:=bits_acc r B w 64
  rw [(whole_word w).1] at E
  exact E

theorem scale_congr (r : Ready k v) (B : Represents k v b p) (w : U) :
    Represents k v (scale k v b w) (w.toNat*p) := by
  have e:=exact_scale r B.1.input w
  refine ⟨e.1, e.2.trans ?_⟩
  rw [mulModLeft _ p _ r.width,←B.2]
end
end RaceClock

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace RaceClock
open ClockFacts ClockFacts.Kit ClockFacts.LonelyRunner
section
variable {k v h r : U}

theorem distant_reads (K : Ready k v) (A : Inside k v (h,r)) :
    distant k h r=1 ↔ v.toNat≤h.toNat*v.toNat+r.toNat ∧
                        h.toNat*v.toNat+r.toNat≤(k.toNat-1)*v.toNat := by
  have P: h.toNat<k.toNat:=A.1
  have Q: r.toNat<v.toNat:=A.2
  have M:(k-1).toNat=k.toNat-1:=word_diff K.pos
  unfold distant
  split
  · rename_i e; subst h
    change (0:U)=1 ↔ v.toNat≤0*v.toNat+r.toNat ∧ _
    rw [Nat.zero_mul,Nat.zero_add]
    exact ⟨fun q=>False.elim ((by decide : (0:U)≠1) q),fun q=>False.elim (notLeOfLt Q q.1)⟩
  · rename_i pn
    have H:0<h.toNat:=Nat.pos_of_ne_zero (fun e=>pn (UInt64.toNat_inj.mp e))
    have L:=mulLeMulRight v.toNat (show 1≤h.toNat from H)
    rw [Nat.one_mul] at L
    have low:=Nat.le_trans L (leAddRight _ r.toNat)
    split
    · rename_i strict
      have p:h.toNat<(k-1).toNat:=strict
      rw [M] at p
      have s:=mulLeMulRight v.toNat p
      rw [Nat.succ_mul] at s
      exact ⟨fun _=>⟨low,Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt Q) _) s⟩,fun _=>rfl⟩
    · rename_i no
      have q:(k-1).toNat≤h.toNat:=leOfNotLt no
      rw [M] at q
      have E:h.toNat=k.toNat-1:=by
        apply leAntisymm _ q
        apply leOfAddLeAddRight (c:=1)
        rw [subAddCancel _ _ K.pos]
        exact P
      split
      · rename_i z; subst r
        exact ⟨fun _=>⟨low,E.symm ▸ Nat.le_refl _⟩,fun _=>rfl⟩
      · rename_i z
        refine ⟨fun e=>False.elim ((by decide : (0:U)≠1) e),fun q=>?_⟩
        have bad:=q.2
        rw [←E] at bad
        have small:r.toNat≤0:=leOfAddLeAddLeft (c:=h.toNat*v.toNat) bad
        exact False.elim (z (UInt64.toNat_inj.mp (leAntisymm small (Nat.zero_le _))))

theorem far_unscaled {k a v w : Nat} (K : 0<k) :
    farAt k a (k*v) w ↔
      v≤(a*w)%(k*v) ∧ (a*w)%(k*v)≤(k-1)*v := by
  unfold farAt
  rw [mulLeftComm (k-1) k v]
  exact ⟨fun q=>⟨leOfMulLeMulLeft K q.1,leOfMulLeMulLeft K q.2⟩,
    fun q=>⟨mulLeMulLeft k q.1,mulLeMulLeft k q.2⟩⟩

theorem read_clock {a w : Nat} {s : Cell} (K : Ready k v)
    (Q : Represents k v s (a*w)) :
    distant k s.1 s.2=1 ↔ farAt k.toNat a (modulus k v) w := by
  apply (distant_reads (h:=s.1) (r:=s.2) K Q.1).trans
  change v.toNat≤value v s ∧ value v s ≤ _ ↔ _
  rw [Q.2]
  exact (far_unscaled (a:=a) (v:=v.toNat) (w:=w) K.pos).symm
end
end RaceClock

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace RaceClock
open ClockFacts ClockFacts.Kit ClockFacts.LonelyRunner
section
def seed (k v w : U) := scale k v (0,1) w
def jump (k v w : U) := scale k v (seed k v w) k
def point (k v j w : U) := advance k v (seed k v w) (scale k v (jump k v w) j)
def orbit (k v w : U) (n : Nat) := walk k v (seed k v w) (fun _=>jump k v w) n

variable {k v : U}

theorem seed_rep (K : Ready k v) (w : U) : Represents k v (seed k v w) w.toNat := by
  have P:=exact_scale K (b:=(0,1)) ⟨K.pos,K.2⟩ w
  have E:value v (0,1)=1:=by change 0*v.toNat+1=1;rw [Nat.zero_mul]
  rw [E,Nat.mul_one] at P
  exact P

theorem jump_rep (K : Ready k v) (w : U) :
    Represents k v (jump k v w) (k.toNat*w.toNat) :=
  scale_congr K (seed_rep K w) k

theorem point_rep (K : Ready k v) (j w : U) :
    Represents k v (point k v j w) ((k.toNat*j.toNat+1)*w.toNat) := by
  rw [Nat.succ_mul,Nat.add_comm, Nat.mul_comm k.toNat j.toNat, mulAssoc]
  exact Represents.sum K (seed_rep K w) (scale_congr K (jump_rep K w) j)

theorem orbit_rep (K : Ready k v) (w : U) (n : Nat) :
    Represents k v (orbit k v w n) ((k.toNat*n+1)*w.toNat) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero,Nat.one_mul]
    exact seed_rep K w
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_right_comm _ k.toNat 1,addMul]
    exact Represents.sum K ih (jump_rep K w)

theorem sample_same (K : Ready k v) (j w : U) :
    point k v j w=orbit k v w j.toNat := by
  have p:=point_rep K j w
  have q:=orbit_rep K w j.toNat
  exact unique_pair p.1 q.1 (p.2.trans q.2.symm)

theorem sample_back (K : Ready k v) (j w : U) :
    reverseStep k v (orbit k v w (j.toNat+1)) (jump k v w)=point k v j w := by
  rw [sample_same K]
  exact mixed_inverse K (orbit_rep K w j.toNat).1 (jump_rep K w).1.input

theorem sample_all (K : Ready k v) (w : U) (n : Nat) :
    Recorded k v (orbit k v w) (fun _=>jump k v w)
      (fun i=>spend k v (orbit k v w i) (jump k v w)) n :=
  walk_all K (seed_rep K w).1 (fun _=>(jump_rep K w).1.input) n

theorem landing (K : Ready k v) (j w : U) :
    distant k (point k v j w).1 (point k v j w).2=1 ↔
      farAt k.toNat (k.toNat*j.toNat+1) (k.toNat*v.toNat) w.toNat :=
  read_clock K (point_rep K j w)

theorem repeated (K : Ready k v) (w : U) (n : Nat) :
    distant k (orbit k v w n).1 (orbit k v w n).2=1 ↔
      farAt k.toNat (k.toNat*n+1) (k.toNat*v.toNat) w.toNat :=
  read_clock K (orbit_rep K w n)
end
end RaceClock

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace RaceClock
open ClockFacts ClockFacts.Kit ClockFacts.LonelyRunner
section
def Before (a b c d : Nat) : Prop := a*d ≤ c*b

variable {a b c d p e k q w : Nat}

theorem before_id (a b : Nat) : Before a b a b := Nat.le_refl _

theorem before_total (a b c d : Nat) : Before a b c d ∨ Before c d a b :=
  Nat.le_total _ _

theorem before_trans (hd : 0<d) (A : Before a b c d) (B : Before c d p e) :
    Before a b p e := by
  apply leOfMulLeMulLeft hd
  unfold Before at *
  have s:=mulLeMulRight e A
  have t:=mulLeMulRight b B
  rw [mulRightComm c b e] at s
  rw [mulAssoc c, mulAssoc p] at t
  rw [mulAssoc a,mulAssoc c] at s
  rw [mulLeftComm d a e,mulLeftComm d p b]
  exact Nat.le_trans s t

theorem positive_speed (hb : 0<b) (ok : farAt k a b w) : 0<w := by
  apply Nat.pos_of_ne_zero
  intro z
  have p:=ok.1
  rw [z,Nat.mul_zero,modOfLt hb,Nat.mul_zero] at p
  exact notLeOfLt hb p

theorem speed_band (hb : 0<b) (ok : farAt k a b w) :
    ∃ q, Before (k*q+1) (k*w) a b ∧ Before a b (k*q+(k-1)) (k*w) := by
  obtain ⟨q,h⟩:=modDecomp (a*w) b hb
  refine ⟨q,?_⟩
  have hkey : a*(k*w)=k*q*b+k*((a*w)%b):=by
    rw [mulLeftComm,mulAssoc k q,←Nat.left_distrib,←h]
  unfold Before
  rw [hkey,Nat.succ_mul,addMul]
  exact ⟨Nat.add_le_add_left ok.1 _,Nat.add_le_add_left ok.2 _⟩

theorem band_speed (hk : 0<k) (hb : 0<b)
    (L : Before (k*q+1) (k*w) a b) (R : Before a b (k*q+(k-1)) (k*w)) :
    farAt k a b w := by
  unfold Before at *
  rw [Nat.succ_mul,mulAssoc k q,mulLeftComm a] at L
  rw [addMul,mulAssoc k q,mulLeftComm a] at R
  have le:q*b≤a*w:=leOfMulLeMulLeft hk (Nat.le_trans (leAddRight _ b) L)
  let r:=a*w-q*b
  have h:a*w=q*b+r:=by
    unfold r
    rw [Nat.add_comm,subAddCancel _ _ le]
  rw [h,Nat.left_distrib] at L R
  have lo : b≤k*r:=leOfAddLeAddLeft L
  have hi : k*r≤(k-1)*b:=leOfAddLeAddLeft R
  have short:r<b:=by
    apply ltOfMulLtMulLeft (c:=k)
    apply Nat.lt_of_le_of_lt hi
    have e:k=(k-1)+1:=(subAddCancel _ _ hk).symm
    have y:(k-1+1)*b=k*b:=congrArg (fun t=> t*b) e.symm
    rw [←y,Nat.succ_mul]
    exact Nat.lt_add_of_pos_right hb
  unfold farAt
  rw [modOfDecomp short h]
  exact ⟨lo,hi⟩

theorem interval_to_anchor (hk : 0<k) (hb : 0<b) (ok : farAt k a b w) :
    ∃ q, Before (k*q+1) (k*w) a b ∧
       ∀ c d, 0<d → Before (k*q+1) (k*w) c d → Before c d a b → farAt k c d w := by
  obtain ⟨q,L,R⟩:=speed_band hb ok
  exact ⟨q,L,fun _ _ hd lo hi=>band_speed hk hd lo (before_trans hb hi R)⟩
end
end RaceClock

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace RaceClock
open ClockFacts ClockFacts.Kit ClockFacts.LonelyRunner
section
variable {a b k w : Nat}
private theorem mirror_sum (hb : 0<b) (ha : a<b) (ok : farAt k a b w) :
    (a*w)%b+((b-a)*w)%b=b := by
  let r:=(a*w)%b
  have P:0<r:=by
    apply Nat.pos_of_ne_zero
    intro z
    have e:b≤k*r:=ok.1
    rw [z,Nat.mul_zero] at e
    exact notLeOfLt hb e
  have lt:r<b:=modLt _ hb
  obtain ⟨q,h⟩:=modDecomp (a*w) b hb
  have fw:=positive_speed hb ok
  have less:q<w:=by
    apply ltOfMulLtMulRight (c:=b)
    have l:=mulLtMulLeft fw ha
    rw [Nat.mul_comm w a,h] at l
    exact Nat.lt_of_le_of_lt (leAddRight _ _) l
  obtain ⟨u,F⟩:=exAddOfLe less
  have left : b-r+r=b:=subAddCancel _ _ (Nat.le_of_lt lt)
  have short:b-r<b:=by
    have q:b-r<b-r+r:=Nat.lt_add_of_pos_right P
    rw [left] at q
    exact q
  have eq:(b-a)*w=u*b+(b-r):=by
    apply ClockFacts.Kit.addRightCancel (c:=a*w)
    rw [←addMul,subAddCancel _ _ (Nat.le_of_lt ha),Nat.mul_comm b w,h]
    have full:w*b=(q+1)*b+u*b:=by rw [F,addMul]
    rw [full,Nat.succ_mul,Nat.add_comm (u*b),Nat.add_right_comm _ (u*b)]
    change q*b+b+u*b=(b-r+(q*b+r))+u*b
    rw [Nat.add_left_comm (b-r) (q*b) r,left]
  rw [modOfDecomp short eq]
  exact (Nat.add_comm r (b-r)).trans left

theorem flip_far (hk : 0<k) (hb : 0<b) (ha : a<b) (ok : farAt k a b w) :
    farAt k (b-a) b w := by
  have M:=mirror_sum hb ha ok
  have H:k*((a*w)%b)+k*(((b-a)*w)%b)=(k-1)*b+b:=by
    rw [←Nat.left_distrib,M,←Nat.succ_mul]
    exact congrArg (fun c=>c*b) (subAddCancel _ _ hk).symm
  constructor
  · apply leOfAddLeAddLeft (c:=k*((a*w)%b))
    rw [H]
    exact Nat.add_le_add_right ok.2 _
  · apply leOfAddLeAddLeft (c:=k*((a*w)%b))
    rw [H,Nat.add_comm ((k-1)*b) b]
    exact Nat.add_le_add_right ok.1 _

theorem cycle_far (hb : 0<b) (ok : farAt k a b w) : farAt k (a%b) b w := by
  have E: ((a%b)*w)%b=(a*w)%b:=by
    rw [Nat.mul_comm (a%b) w,Nat.mul_comm a w,←mulModLeft _ _ _ hb]
  unfold farAt
  rw [E]
  exact ok

theorem map_far {a b c d k : Nat} {xs : List Nat}
    (h : ∀ w, farAt k a b w → farAt k c d w) (A : allFar k a b xs) :
    allFar k c d xs := by
  induction xs with
  | nil => exact True.intro
  | cons w t ih => exact ⟨h w A.1, ih A.2⟩

theorem cycle_half {xs : List Nat} (hk : 0<k) (hb : 0<b) (ok : allFar k a b xs) :
    ∃ c,2*c≤b ∧ allFar k c b xs := by
  have t:=map_far (fun _=>cycle_far hb) ok
  by_cases p : 2*(a%b)≤b
  · exact ⟨_,p,t⟩
  have lt:=modLt a hb
  refine ⟨b-a%b,?_,map_far (fun _=>flip_far hk hb lt) t⟩
  have S:=subAddCancel b (a%b) (Nat.le_of_lt lt)
  have E:b-a%b≤a%b:=by
    apply leOfAddLeAddRight (c:=a%b)
    rw [S,←twoMul]
    exact Nat.le_of_lt (ltOfNotLe p)
  rw [twoMul]
  exact Nat.le_trans (Nat.add_le_add_left E _) (Nat.le_of_eq S)
end
end RaceClock

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace RaceClock
open ClockFacts ClockFacts.Kit ClockFacts.LonelyRunner
section
def Latest (k a b : Nat) (xs : List Nat) : Prop :=
  ∃ v j, v∈xs ∧ 0<v ∧ Before (k*j+1) (k*v) a b ∧
    ∀ c d, 0<d → Before (k*j+1) (k*v) c d → Before c d a b → allFar k c d xs

def Windows (k : Nat) (xs : List Nat) : Prop :=
  ∃ v j, v∈xs ∧ 2*j<v ∧ allFar k (k*j+1) (k*v) xs

variable {xs : List Nat} {a b k q v : Nat}

theorem latest_step (hk : 0<k) (hb : 0<b) (ok : farAt k a b v)
    (tail : Latest k a b xs) : Latest k a b (v::xs) := by
  obtain ⟨x,j,xm,xp,bx,rest⟩:=tail
  obtain ⟨i,bv,near⟩:=interval_to_anchor hk hb ok
  have vp:=positive_speed hb ok
  cases before_total (k*i+1) (k*v) (k*j+1) (k*x) with
  | inl h =>
    refine ⟨x,j,List.Mem.tail v xm,xp,bx,?_⟩
    intro c d hd lo hi
    exact ⟨near c d hd (before_trans (Nat.mul_pos hk xp) h lo) hi, rest c d hd lo hi⟩
  | inr h =>
    refine ⟨v,i,List.Mem.head _,vp,bv,?_⟩
    intro c d hd lo hi
    exact ⟨near c d hd lo hi,rest c d hd (before_trans (Nat.mul_pos hk vp) h lo) hi⟩

theorem latest_exists (hk : 0<k) (hb : 0<b) (h : xs≠[]) (ok : allFar k a b xs) :
    Latest k a b xs := by
  induction xs with
  | nil => exact False.elim (h rfl)
  | cons v xs ih =>
    cases xs with
    | nil =>
      obtain ⟨i,bv,near⟩:=interval_to_anchor hk hb (show farAt k a b v from ok.1)
      refine ⟨v,i,List.Mem.head _,positive_speed hb ok.1,bv,?_⟩
      intro c d hd lo hi
      exact ⟨near c d hd lo hi,True.intro⟩
    | cons w us =>
      exact latest_step hk hb ok.1 (ih (fun h=>nomatch h) ok.2)

theorem half_anchor {j : Nat} (hk : 2≤k) : 2*(k*j+1)≤k*v ↔ 2*j<v := by
  have E:2*(k*j+1)=k*(2*j)+2:=by rw [Nat.mul_succ,mulLeftComm]
  rw [E]
  constructor
  · intro l
    exact ltOfMulLtMulLeft (Nat.lt_of_lt_of_le
      (Nat.lt_add_of_pos_right (by decide : 0<2)) l)
  · intro h
    have q:=mulLeMulLeft k h
    rw [Nat.mul_succ] at q
    exact Nat.le_trans (Nat.add_le_add_left hk _) q

theorem finite_test (hk : 2≤k) (h : xs≠[]) : lonely k xs ↔ Windows k xs := by
  have K:0<k:=Nat.lt_of_lt_of_le (by decide : 0<2) hk
  constructor
  · intro H
    obtain ⟨a,b,hb,A⟩:=H
    obtain ⟨c,half,S⟩:=cycle_half K hb A
    obtain ⟨x,j,xm,xp,le,R⟩:=latest_exists K hb h S
    refine ⟨x,j,xm,(half_anchor hk).mp ?_,R _ _ (Nat.mul_pos K xp) (before_id _ _) le⟩
    have B : Before c b 1 2:=by unfold Before; rw [Nat.one_mul,Nat.mul_comm]; exact half
    have p:=before_trans hb le B
    unfold Before at p
    rw [Nat.one_mul,Nat.mul_comm _ 2] at p
    exact p
  · intro H
    obtain ⟨x,j,_,mid,A⟩:=H
    exact ⟨k*j+1,k*x,Nat.mul_pos K (Nat.lt_of_le_of_lt (Nat.zero_le _) mid),A⟩
end
end RaceClock

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace RaceClock
open ClockFacts ClockFacts.Kit ClockFacts.LonelyRunner
section
def words : List U → List Nat
  | [] => []
  | x::xs => x.toNat::words xs

def panel (k v j : U) : List U → U
  | [] => 1
  | w::ws =>
    let s:=orbit k v w j.toNat
    if distant k s.1 s.2=1 then panel k v j ws else 0

def Found (k : U) (xs : List U) : Prop :=
  ∃ (v j : U), v∈xs ∧ middle v j=1 ∧ panel k v j xs=1

variable {xs : List U} {k v : U}

theorem projected {v : U} (h : v∈xs) : v.toNat∈words xs := by
  induction xs with
  | nil => nomatch h
  | cons w t ih =>
    cases h with
    | head => exact List.Mem.head _
    | tail _ hm => exact List.Mem.tail _ (ih hm)

theorem lifted {n : Nat} (h : n∈words xs) : ∃ v:U, v∈xs ∧ v.toNat=n := by
  induction xs with
  | nil => nomatch h
  | cons w t ih =>
    rw [words] at h
    cases h with
    | head => exact ⟨w,List.Mem.head _,rfl⟩
    | tail _ hm =>
      obtain ⟨u,mem,eq⟩:=ih hm
      exact ⟨u,List.Mem.tail _ mem,eq⟩

theorem words_nonempty (h : xs≠[]) : words xs≠[] := by
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons _ _ => intro e;nomatch e

theorem panel_exact (K : Ready k v) (j : U) (xs : List U) :
    panel k v j xs=1 ↔
      allFar k.toNat (k.toNat*j.toNat+1) (k.toNat*v.toNat) (words xs) := by
  induction xs with
  | nil => exact ⟨fun _=>True.intro,fun _=>rfl⟩
  | cons w t ih =>
    have H:=repeated K w j.toNat
    rw [panel,words]
    split
    · rename_i h; exact ⟨fun q=>⟨H.mp h,ih.mp q⟩,fun q=>ih.mpr q.2⟩
    · rename_i h
      exact ⟨fun q=>False.elim ((by decide : (0:U)≠1) q),fun q=>False.elim (h (H.mpr q.1))⟩

theorem index_fits {n m : Nat} (h : 2*n<m) : n<m := by
  rw [twoMul] at h
  exact Nat.lt_of_le_of_lt (leAddRight _ _) h

theorem clock_iff (hk : 2≤k.toNat) (h : xs≠[]) :
    lonely k.toNat (words xs) ↔ Found k xs := by
  apply (finite_test hk (words_nonempty h)).trans
  constructor
  · intro H
    obtain ⟨v,j,mem,mid,A⟩:=H
    obtain ⟨u,hm,eq⟩:=lifted mem
    subst v
    have read:=(word_read (Nat.lt_trans (index_fits mid) (UInt64.toNat_lt u)))
    have K:Ready k u:=⟨hk,Nat.lt_of_le_of_lt (Nat.zero_le _) mid⟩
    refine ⟨u,UInt64.ofNat j,hm,(middle_ok _ _).mpr ?_,(panel_exact K _ _).mpr ?_⟩
    · rw [read];exact mid
    · rw [read];exact A
  · intro H
    obtain ⟨u,j,mem,mid,A⟩:=H
    have m:=(middle_ok _ _).mp mid
    have K:Ready k u:=⟨hk,Nat.lt_of_le_of_lt (Nat.zero_le _) m⟩
    exact ⟨u.toNat,j.toNat,projected mem,m,(panel_exact K _ _).mp A⟩
end
end RaceClock

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace RaceClock
open ClockFacts ClockFacts.Kit ClockFacts.LonelyRunner
section
theorem race_five (u x y z : U) :
    lonely 5 [u.toNat,x.toNat,y.toNat,z.toNat] ↔ Found 5 [u,x,y,z] :=
  clock_iff (k:=5) (xs:=[u,x,y,z]) (by decide) (fun h=>nomatch h)

theorem race_six (u x y z w : U) :
    lonely 6 [u.toNat,x.toNat,y.toNat,z.toNat,w.toNat] ↔ Found 6 [u,x,y,z,w] :=
  clock_iff (k:=6) (xs:=[u,x,y,z,w]) (by decide) (fun h=>nomatch h)

theorem mechanical_reading {k v j : U} {xs : List U}
    (hk : 2≤k.toNat) (mid : middle v j=1) (win : panel k v j xs=1) :
    lonelyAt k.toNat (k.toNat*j.toNat+1) (k.toNat*v.toNat) (words xs) := by
  have K:Ready k v:=⟨hk,Nat.lt_of_le_of_lt (Nat.zero_le _) ((middle_ok _ _).mp mid)⟩
  exact ⟨K.width,(panel_exact K j xs).mp win⟩

theorem point_interval {k v j : U} (hk : 2≤k.toNat) :
    middle v j=1 ↔ 2*(k.toNat*j.toNat+1)≤k.toNat*v.toNat :=
  (middle_ok _ _).trans (half_anchor hk).symm

theorem next_index {v j : U} (h : middle v j=1) :
    (tick j).toNat=j.toNat+1 ∧ (tick j).toNat≤9223372036854775808 := by
  have q:=(middle_ok _ _).mp h
  have t:=tick_ok (m:=v) (index_fits q)
  have f:2*j.toNat<2*9223372036854775808:=
    Nat.lt_trans q (UInt64.toNat_lt _)
  rw [t]
  exact ⟨rfl,ltOfMulLtMulLeft f⟩

theorem next_attempt {quota used : U} (h : count quota used=1) :
    (tick used).toNat=used.toNat+1 ∧ (tick used).toNat≤quota.toNat := by
  have q:=(count_ok _ _).mp h
  rw [tick_ok (m:=quota) q]
  exact ⟨rfl,q⟩
end
end RaceClock

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace RaceClock
open ClockFacts ClockFacts.Kit ClockFacts.LonelyRunner
section
def slots : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => slots n+1

def required : List U → Nat
  | [] => 0
  | v::xs => slots v.toNat+required xs

theorem slots_interval (n : Nat) : n≤2*slots n ∧ 2*slots n≤n+1 := by
  match n with
  | 0 => exact ⟨Nat.le_refl _,Nat.zero_le _⟩
  | 1 => exact ⟨by decide,by decide⟩
  | n+2 =>
    have H:=slots_interval n
    rw [slots,Nat.mul_succ]
    exact ⟨Nat.add_le_add_right H.1 2,Nat.add_le_add_right H.2 2⟩

theorem slots_exact {j n : Nat} : j<slots n ↔ 2*j<n := by
  have H:=slots_interval n
  constructor
  · intro l
    have q:=Nat.le_trans (mulLeMulLeft 2 l) H.2
    rw [Nat.mul_succ] at q
    exact Nat.le_of_succ_le_succ q
  · intro l
    exact ltOfMulLtMulLeft (Nat.lt_of_lt_of_le l H.1)

theorem slots_unique {a n : Nat} (l : n≤2*a) (r : 2*a≤n+1) : slots n=a := by
  apply leAntisymm
  · apply leOfNotLt
    intro h
    exact notLeOfLt (slots_exact.mp h) l
  · apply leOfNotLt
    intro h
    have q:=Nat.le_trans (mulLeMulLeft 2 h) r
    rw [Nat.mul_succ] at q
    have u:2*slots n<n:=Nat.le_of_succ_le_succ q
    exact notLeOfLt u (slots_interval n).1

theorem slots_limit (v : U) : slots v.toNat≤9223372036854775808 := by
  apply leOfNotLt
  intro h
  have bad:=slots_exact.mp h
  exact notLeOfLt bad (Nat.le_of_lt (UInt64.toNat_lt v))

theorem quota_can_fail :
    UInt64.size=required [18446744073709551615,18446744073709551615] := by
  have card : slots (18446744073709551615:U).toNat=9223372036854775808:=
    slots_unique (by decide) (by decide)
  rw [required,required,required,card]

theorem max_window (xs : List U) (h : xs.length≤6) :
    required xs≤6*9223372036854775808 := by
  suffices q: required xs≤xs.length*9223372036854775808 from
    Nat.le_trans q (mulLeMulRight _ h)
  clear h
  induction xs with
  | nil => exact Nat.le_refl _
  | cons w t ih =>
    rw [required,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (slots_limit w)
end
end RaceClock

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace RaceClock
open ClockFacts ClockFacts.Kit ClockFacts.LonelyRunner
section
def fill (v : U) (start : Nat) (rest : List Cell) : Nat → List Cell
  | 0 => rest
  | m+1 => (v,UInt64.ofNat start)::fill v (start+1) rest m

def tickets : List U → List Cell
  | [] => []
  | v::xs => fill v 0 (tickets xs) (slots v.toNat)

theorem fill_size (v : U) (rest : List Cell) (start m : Nat) :
    (fill v start rest m).length=m+rest.length := by
  induction m generalizing start with
  | zero => rw [fill,Nat.zero_add]
  | succ m ih => rw [fill,List.length_cons,ih,Nat.succ_add]

theorem work_size (xs : List U) : (tickets xs).length=required xs := by
  induction xs with
  | nil => rfl
  | cons v t ih => rw [tickets,fill_size,ih,required]

theorem fill_indices {z : Cell} {v : U} {rest : List Cell} {start m : Nat} :
    z∈fill v start rest m ↔
    z∈rest ∨ ∃ i:Nat, start≤i ∧ i<start+m ∧ z=(v,UInt64.ofNat i) := by
  induction m generalizing start with
  | zero =>
    rw [fill]
    constructor
    · exact Or.inl
    · intro R
      cases R with
      | inl h => exact h
      | inr h =>
        obtain ⟨_,l,t,_⟩:=h
        exact False.elim (notLeOfLt t l)
  | succ m ih =>
    rw [fill]
    have same : start+m.succ=(start+1)+m:=by rw [Nat.add_succ,Nat.succ_add]
    rw [same]
    constructor
    · intro h
      cases h with
      | head => exact Or.inr ⟨start,Nat.le_refl _,leAddRight (start+1) m,rfl⟩
      | tail _ mem =>
        cases ih.mp mem with
        | inl r => exact Or.inl r
        | inr q =>
          obtain ⟨i,l,t,e⟩:=q
          exact Or.inr ⟨i,Nat.le_trans (Nat.le_succ _) l,t,e⟩
    · intro h
      cases h with
      | inl r => exact List.Mem.tail _ (ih.mpr (Or.inl r))
      | inr q =>
        obtain ⟨i,l,t,e⟩:=q
        cases Nat.eq_or_lt_of_le l with
        | inl f =>
          subst i
          rw [e]
          exact List.Mem.head _
        | inr x => exact List.Mem.tail _ (ih.mpr (Or.inr ⟨i,x,t,e⟩))

theorem ticket_iff {v j : U} {xs : List U} :
    (v,j)∈tickets xs ↔ v∈xs ∧ middle v j=1 := by
  induction xs with
  | nil =>
    constructor
    · intro h;nomatch h
    · intro h;nomatch h.1
  | cons w t ih =>
    rw [tickets]
    apply fill_indices.trans
    constructor
    · intro H
      cases H with
      | inl old =>
        obtain ⟨h,m⟩:=ih.mp old
        exact ⟨List.Mem.tail _ h,m⟩
      | inr latest =>
        obtain ⟨i,_,hi,e⟩:=latest
        rw [Nat.zero_add] at hi
        cases e
        have A:=slots_exact.mp hi
        refine ⟨List.Mem.head _,(middle_ok _ _).mpr ?_⟩
        rw [word_read (Nat.lt_trans (index_fits A) (UInt64.toNat_lt _))]
        exact A
    · intro H
      obtain ⟨mem,mid⟩:=H
      cases mem with
      | head =>
        refine Or.inr ⟨j.toNat,Nat.zero_le _,?_,?_⟩
        · rw [Nat.zero_add];exact slots_exact.mpr ((middle_ok _ _).mp mid)
        · rw [show UInt64.ofNat j.toNat=j from UInt64.toNat_inj.mp (word_read (UInt64.toNat_lt _))]
      | tail _ hm => exact Or.inl (ih.mpr ⟨hm,mid⟩)
end
end RaceClock

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace RaceClock
open ClockFacts ClockFacts.Kit ClockFacts.LonelyRunner
section
def observes (k : U) (xs : List U) (z : Cell) : U :=
  panel k z.1 z.2 xs

def SomeHit (test : Cell → U) (xs : List Cell) : Prop :=
  ∃ z, z∈xs ∧ test z=1

theorem witnessed {k : U} {xs : List U} :
    SomeHit (observes k xs) (tickets xs) ↔ Found k xs := by
  constructor
  · intro H
    obtain ⟨⟨v,j⟩,mem,t⟩:=H
    have r:=ticket_iff.mp mem
    exact ⟨v,j,r.1,r.2,t⟩
  · intro H
    obtain ⟨v,j,mem,mid,t⟩:=H
    exact ⟨(v,j),ticket_iff.mpr ⟨mem,mid⟩,t⟩

inductive Verdict where
  | none
  | unseen
  | seen (v j : U)

def marker : Verdict → Nat
  | .none => 0
  | .unseen => 1
  | .seen _ _ => 2

def observedCell : Verdict → Cell
  | .none => (0,0)
  | .unseen => (0,0)
  | .seen v j => (v,j)

def scan (test : Cell → U) : List Cell → Nat → Verdict
  | [],_ => .none
  | _::_,0 => .unseen
  | z::zs,n+1 => if test z=1 then .seen z.1 z.2 else scan test zs n

variable {test : Cell → U} {zs : List Cell} {n : Nat} {v j : U}

theorem seen_sound (h : scan test zs n=.seen v j) : (v,j)∈zs ∧ test (v,j)=1 := by
  induction zs generalizing n with
  | nil => exact False.elim ((by decide : (0:Nat)≠2) (congrArg marker h))
  | cons z zs ih =>
    cases n with
    | zero => exact False.elim ((by decide : (1:Nat)≠2) (congrArg marker h))
    | succ n =>
      rw [scan] at h
      split at h
      · rename_i e
        have q:z=(v,j):=congrArg observedCell h
        rw [←q]
        exact ⟨List.Mem.head _,e⟩
      · have q:=ih h
        exact ⟨List.Mem.tail _ q.1,q.2⟩

theorem none_exact : scan test zs n=.none ↔ zs.length≤n ∧ ¬SomeHit test zs := by
  induction zs generalizing n with
  | nil =>
    refine ⟨fun _=>⟨Nat.zero_le _,?_⟩,fun _=>rfl⟩
    intro H
    obtain ⟨z,e,h⟩:=H
    nomatch e
  | cons z zs ih =>
    cases n with
    | zero =>
      constructor
      · intro l;have e:=congrArg marker l;nomatch e
      · intro H
        exact False.elim (Nat.not_succ_le_zero _ H.1)
    | succ n =>
      rw [scan,List.length_cons]
      split
      · rename_i hit
        constructor
        · intro l;have e:=congrArg marker l;nomatch e
        · intro H
          exact False.elim (H.2 ⟨z,List.Mem.head _,hit⟩)
      · rename_i miss
        apply ih.trans
        constructor
        · intro H
          refine ⟨Nat.succ_le_succ H.1,?_⟩
          intro Q
          obtain ⟨x,mem,f⟩:=Q
          cases mem with
          | head => exact miss f
          | tail _ hm => exact H.2 ⟨x,hm,f⟩
        · intro H
          refine ⟨Nat.le_of_succ_le_succ H.1,?_⟩
          intro Q
          obtain ⟨x,mem,f⟩:=Q
          exact H.2 ⟨x,List.Mem.tail _ mem,f⟩

theorem unseen_bound (h : scan test zs n=.unseen) : n<zs.length := by
  induction zs generalizing n with
  | nil => exact False.elim ((by decide : (0:Nat)≠1) (congrArg marker h))
  | cons z zs ih =>
    cases n with
    | zero => exact Nat.succ_pos _
    | succ n =>
      rw [scan] at h
      split at h
      · exact False.elim ((by decide : (2:Nat)≠1) (congrArg marker h))
      · exact Nat.succ_lt_succ (ih h)

theorem scan_iff (room : zs.length≤n) :
    (∃ v j, scan test zs n=.seen v j) ↔ SomeHit test zs := by
  constructor
  · intro h
    obtain ⟨v,j,t⟩:=h
    exact ⟨(v,j),seen_sound t⟩
  · intro h
    cases t : scan test zs n with
    | none => exact False.elim ((none_exact.mp t).2 h)
    | unseen => exact False.elim (notLeOfLt (unseen_bound t) room)
    | seen v j => exact ⟨v,j,rfl⟩
end
end RaceClock

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace RaceClock
open ClockFacts ClockFacts.Kit ClockFacts.LonelyRunner
section
def dispatch (test : Cell → U) (cap : U) : List Cell → U → Verdict
  | [],_ => .none
  | z::zs,used =>
    if count cap used=1 then
      if test z=1 then .seen z.1 z.2 else dispatch test cap zs (tick used)
    else .unseen

def report (k cap : U) (xs : List U) : Verdict :=
  dispatch (observes k xs) cap (tickets xs) 0

def Completed (k cap : U) (xs : List U) : Prop :=
  ∃ v j, report k cap xs=.seen v j

variable {k cap v j : U} {xs : List U}

theorem finite_dispatch (test : Cell → U) (zs : List Cell) (used : U) (n : Nat)
    (e : used.toNat+n=cap.toNat) :
    dispatch test cap zs used=scan test zs n := by
  induction zs generalizing n used with
  | nil => rfl
  | cons z zs ih =>
    cases n with
    | zero =>
      have spent:count cap used≠1:=by
        intro h
        have q:=(count_ok _ _).mp h
        rw [←e] at q
        exact Nat.lt_irrefl _ q
      rw [dispatch,ifNeg spent,scan]
    | succ n =>
      have openCap:count cap used=1:=by
        apply (count_ok _ _).mpr
        rw [←e]
        exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
      rw [dispatch,ifPos openCap,scan]
      split
      · rfl
      · apply ih
        rw [(next_attempt openCap).1,Nat.succ_add]
        exact e

theorem report_read (k cap : U) (xs : List U) :
    report k cap xs=scan (observes k xs) (tickets xs) cap.toNat :=
  finite_dispatch _ _ _ _ (Nat.zero_add _)

theorem completed_only (h : report k cap xs=.seen v j) :
    v∈xs ∧ middle v j=1 ∧ panel k v j xs=1 := by
  rw [report_read] at h
  have E:=seen_sound h
  have G:=ticket_iff.mp E.1
  exact ⟨G.1,G.2,E.2⟩

theorem certificate (hk : 2≤k.toNat) (h : report k cap xs=.seen v j) :
    v∈xs ∧ 2*(k.toNat*j.toNat+1)≤k.toNat*v.toNat ∧
    lonelyAt k.toNat (k.toNat*j.toNat+1) (k.toNat*v.toNat) (words xs) := by
  obtain ⟨mem,mid,P⟩:=completed_only h
  exact ⟨mem,(point_interval hk).mp mid,mechanical_reading hk mid P⟩

theorem exhausted (h : report k cap xs=.unseen) : cap.toNat<required xs := by
  rw [report_read] at h
  rw [←work_size]
  exact unseen_bound h
end
end RaceClock

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace RaceClock
open ClockFacts ClockFacts.Kit ClockFacts.LonelyRunner
section
variable {k cap v j : U} {xs : List U}

theorem completion (hk : 2≤k.toNat) (p : xs≠[]) (room : required xs≤cap.toNat) :
    Completed k cap xs ↔ lonely k.toNat (words xs) := by
  have E: (tickets xs).length≤cap.toNat:=by rw [work_size];exact room
  have R:=report_read k cap xs
  unfold Completed
  rw [R]
  exact (scan_iff E).trans (witnessed.trans (clock_iff hk p).symm)

theorem no_time (hk : 2≤k.toNat) (p : xs≠[]) :
    report k cap xs=.none ↔ required xs≤cap.toNat ∧ ¬lonely k.toNat (words xs) := by
  rw [report_read]
  apply none_exact.trans
  rw [work_size]
  have E:=witnessed.trans (clock_iff hk p).symm
  exact ⟨fun h=>⟨h.1,fun t=>h.2 (E.mpr t)⟩,fun h=>⟨h.1,fun t=>h.2 (E.mp t)⟩⟩

theorem sufficient (hk : 2≤k.toNat) (p : xs≠[]) (h : lonely k.toNat (words xs)) :
    Completed k cap xs ∨ (report k cap xs=.unseen ∧ cap.toNat<required xs) := by
  cases E:report k cap xs with
  | none => exact False.elim (((no_time hk p).mp E).2 h)
  | unseen => exact Or.inr ⟨rfl,exhausted E⟩
  | seen v j => exact Or.inl ⟨v,j,E⟩

theorem stable {test : Cell → U} {zs : List Cell} {m n : Nat}
    (h : scan test zs n=.seen v j) (more : n≤m) :
    scan test zs m=.seen v j := by
  induction zs generalizing n m with
  | nil => exact False.elim ((by decide : (0:Nat)≠2) (congrArg marker h))
  | cons z zs ih =>
    cases n with
    | zero => exact False.elim ((by decide : (1:Nat)≠2) (congrArg marker h))
    | succ n =>
      cases m with
      | zero => exact False.elim (Nat.not_succ_le_zero _ more)
      | succ m =>
        rw [scan] at h ⊢
        split at h
        · rename_i hit; rw [ifPos hit]; exact h
        · rename_i miss; rw [ifNeg miss];exact ih h (Nat.le_of_succ_le_succ more)

theorem stable_point {extra : U} (h : report k cap xs=.seen v j)
    (more : cap.toNat≤extra.toNat) : report k extra xs=.seen v j := by
  rw [report_read] at h ⊢
  exact stable h more

theorem budget_limit (v : U) : v.toNat<required [18446744073709551615,18446744073709551615] :=
  Nat.lt_of_lt_of_eq (UInt64.toNat_lt v) quota_can_fail
end
end RaceClock

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace RaceClock
open ClockFacts ClockFacts.Kit ClockFacts.LonelyRunner
section
def verify (k a b : Nat) : List Nat → U
  | [] => 1
  | w::ws =>
    if b≤k*((a*w)%b) ∧ k*((a*w)%b)≤(k-1)*b then verify k a b ws else 0

def testTicket (k : U) (xs : List U) (z : Cell) :=
  verify k.toNat (k.toNat*z.2.toNat+1) (k.toNat*z.1.toNat) (words xs)
def direct (k cap : U) (xs : List U) := scan (testTicket k xs) (tickets xs) cap.toNat

theorem verify_reads (k a b : Nat) (xs : List Nat) :
    verify k a b xs=1 ↔ allFar k a b xs := by
  induction xs with
  | nil => exact ⟨fun _=>True.intro,fun _=>rfl⟩
  | cons w t ih =>
    rw [verify]
    split
    · rename_i h; exact ⟨fun q=>⟨h,ih.mp q⟩,fun q=>ih.mpr q.2⟩
    · rename_i n
      exact ⟨fun q=>False.elim ((by decide : (0:U)≠1) q),fun q=>False.elim (n q.1)⟩

theorem scan_matches {left right : Cell → U} {zs : List Cell}
    (eq : ∀ z,z∈zs → (left z=1 ↔ right z=1)) (n : Nat) :
    scan left zs n=scan right zs n := by
  induction zs generalizing n with
  | nil => rfl
  | cons z zs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have t:=eq z (List.Mem.head _)
      rw [scan,scan]
      by_cases good:left z=1
      · rw [ifPos good,ifPos (t.mp good)]
      · rw [ifNeg good,ifNeg (fun h=>good (t.mpr h))]
        exact ih (fun w h=>eq w (List.Mem.tail _ h)) n

theorem direct_exact {k : U} (hk : 2≤k.toNat) (cap : U) (xs : List U) :
    report k cap xs=direct k cap xs := by
  rw [report_read]
  apply scan_matches
  intro z H
  obtain ⟨v,j⟩:=z
  have P:=(middle_ok _ _).mp (ticket_iff.mp H).2
  have K:Ready k v:=⟨hk,Nat.lt_of_le_of_lt (Nat.zero_le _) P⟩
  exact (panel_exact K j xs).trans (verify_reads _ _ _ _).symm

theorem marker_none (d : Verdict) (h : marker d=0) : d=.none := by
  cases d with
  | none => rfl
  | unseen => exact False.elim ((by decide : (1:Nat)≠0) h)
  | seen _ _ => exact False.elim ((by decide : (2:Nat)≠0) h)

theorem direct_exclusion {k cap : U} {xs : List U} (hk : 2≤k.toNat) (h : xs≠[])
    (denied : marker (direct k cap xs)=0) : ¬lonely k.toNat (words xs) :=
  ((no_time (cap:=cap) hk h).mp ((direct_exact hk cap xs).trans (marker_none _ denied))).2
end
end RaceClock

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace RaceClock
open ClockFacts ClockFacts.Kit ClockFacts.LonelyRunner
section
theorem correct_six_count : ¬ lonely 6 [1,2,3,4,5,6] :=
  direct_exclusion (k:=6) (cap:=12) (xs:=[1,2,3,4,5,6])
    (by decide) (fun h=>nomatch h) (by decide +kernel)

theorem second_obstruction : ¬ lonely 6 [1,2,5,6,7,8] :=
  direct_exclusion (k:=6) (cap:=16) (xs:=[1,2,5,6,7,8])
    (by decide) (fun h=>nomatch h) (by decide +kernel)

theorem change_bound : lonelyAt 7 1 7 [1,2,3,4,5,6] :=
  ⟨by decide,(verify_reads _ _ _ _).mp (by decide +kernel)⟩

theorem second_recovery : lonelyAt 7 8 35 [1,2,5,6,7,8] :=
  ⟨by decide,(verify_reads _ _ _ _).mp (by decide +kernel)⟩

theorem first_gap5 : report 5 4 [1,1,1,5]=.unseen :=
  (direct_exact (k:=5) (by decide) _ _).trans rfl

theorem first_hit5 : report 5 5 [1,1,1,5]=.seen 5 1 :=
  (direct_exact (k:=5) (by decide) _ _).trans rfl

theorem first_gap6 : report 6 5 [1,1,1,1,6]=.unseen :=
  (direct_exact (k:=6) (by decide) _ _).trans rfl

theorem first_hit6 : report 6 6 [1,1,1,1,6]=.seen 6 1 :=
  (direct_exact (k:=6) (by decide) _ _).trans rfl

theorem gap_ambiguous :
    report 6 5 [1,1,1,1,6]=.unseen ∧ lonely 6 [1,1,1,1,6] ∧
    report 6 5 [1,2,3,4,5,6]=.unseen ∧ ¬lonely 6 [1,2,3,4,5,6] :=
  ⟨first_gap6,⟨7,36,(certificate (k:=6) (by decide) first_hit6).2.2⟩,
    (direct_exact (k:=6) (by decide) _ _).trans rfl,correct_six_count⟩

theorem no_zero_time {k : Nat} {xs : List Nat} : ¬lonely k (0::xs) := by
  intro h
  obtain ⟨a,b,hb,A⟩:=h
  exact Nat.lt_irrefl _ (positive_speed hb A.1)

theorem empty_exception (k : Nat) : lonely k [] ∧ ¬Windows k [] := by
  refine ⟨⟨0,1,by decide,True.intro⟩,?_⟩
  intro h
  obtain ⟨v,j,mem,_⟩:=h
  nomatch mem
end
end RaceClock

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace RaceClock
open ClockFacts ClockFacts.Kit ClockFacts.LonelyRunner
section
theorem guard_high :
    pass 18446744073709551615 18446744073709551614 18446744073709551614=18446744073709551613 ∧
    wrap 18446744073709551615 18446744073709551614 18446744073709551614=1 ∧
    (18446744073709551614:U)+18446744073709551614=18446744073709551612 :=
  ⟨rfl,rfl,rfl⟩

theorem bad_column : ¬RightStep 5 0 6 := by
  intro bad
  exact (by decide : ¬ (6:U).toNat≤(5:U).toNat)
    ((single_iff (m:=5) (x:=0) (by decide)).mp bad)

theorem split_requires_canonical :
    value 5 (0,5)=value 5 (1,0) ∧ ((0,5):Cell)≠(1,0) ∧ ¬Inside 6 5 (0,5) := by
  refine ⟨rfl,?_,?_⟩
  · intro e; exact (by decide : (0:U)≠1) (congrArg Prod.fst e)
  · intro h; exact Nat.lt_irrefl _ h.2

theorem carry_cannot_use_only_next :
    advance 6 5 (0,0) (0,0)=advance 6 5 (5,4) (0,1) ∧
    spend 6 5 (0,0) (0,0)≠spend 6 5 (5,4) (0,1) :=
  ⟨rfl, by decide +kernel⟩

def tampered : Nat → Cell
  | 0 => (0,0)
  | 1 => (0,1)
  | _+2 => (0,0)

theorem only_last_too_weak :
    Balanced (fun i=>value 5 (tampered i)) (fun _=>0) (fun _=>0) 2 ∧
    ¬Recorded 6 5 tampered (fun _=>(0,0)) (fun _=>0) 2 := by
  refine ⟨rfl,?_⟩
  intro h
  exact (by decide : (1:Nat)≠0) (h 1 (by decide))

theorem reading_not_unique :
    verify 6 7 36 [1,1,1,1,6]=1 ∧ verify 6 13 36 [1,1,1,1,6]=1 ∧
    verify 6 1 36 [1,1,1,1,6]=0 ∧ verify 6 31 36 [1,1,1,1,6]=0 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem upper_endpoint :
    distant 6 5 0=1 ∧ distant 6 5 1=0 ∧ distant 6 0 1=0 ∧ distant 6 1 0=1 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem aperture :
    middle 5 2=1 ∧ middle 6 3=0 ∧ middle 5 18446744073709551615=0 ∧
    middle 18446744073709551615 9223372036854775807=1 ∧
    middle 18446744073709551615 9223372036854775808=0 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩
end
end RaceClock
