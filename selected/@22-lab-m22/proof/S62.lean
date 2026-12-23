set_option genInjectivity false
/-!
EXACT DECLARATION-LEVEL EXTRACT of a larger zero-import source (4687 lines; source sha256 prefixes: 956227f17394af73).
Kept: 295 target theorems and every declaration that their statements and proofs use.
Removed: all other declarations. The statement fingerprint of every target equals the one in the source.
Prose below was written for the full source and may mention declarations that are no longer present.
-/

set_option autoImplicit false
set_option genCtorIdx false
set_option maxHeartbeats 3600000
set_option maxRecDepth 100000
namespace CubeFacts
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

/-- Case split on a decidable proposition, producing a disjunction. -/
theorem em' (p : Prop) [h : Decidable p] : p ∨ ¬p :=
  match h with
  | .isTrue hp => Or.inl hp
  | .isFalse hn => Or.inr hn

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

theorem ltOfAddLtAddLeft {a b c : Nat} (h : c + a < c + b) : a < b :=
  ltOfAddLtAddRight (c := c) (by rw [Nat.add_comm a c, Nat.add_comm b c]; exact h)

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

theorem leOfEqAdd {a b k : Nat} (h : b = a + k) : a ≤ b := h ▸ Nat.le_add_right a k

theorem mulLeMulLeft {a b : Nat} (k : Nat) (h : a ≤ b) : k * a ≤ k * b :=
  Nat.mul_le_mul_left k h

theorem mulLeMulRight {a b : Nat} (k : Nat) (h : a ≤ b) : a * k ≤ b * k :=
  Nat.mul_le_mul_right k h

theorem leOfMulLeMulLeft {a b c : Nat} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b :=
  Nat.le_of_mul_le_mul_left h hc

theorem mulLtMulLeft {a b c : Nat} (hc : 0 < c) (h : a < b) : c * a < c * b :=
  Nat.mul_lt_mul_of_pos_left h hc

theorem posOfNeZero {a : Nat} (h : a ≠ 0) : 0 < a := Nat.pos_of_ne_zero h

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

section
/-! Polynomial approximation of parity on the sign cube over the three-element field. -/
set_option genInjectivity false
set_option genCtorIdx false
noncomputable section
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Smolensky

namespace NaturalProof

private theorem subAdd {a b : Nat} (h : b≤a) : a-b+b=a := by
  obtain ⟨k,hk⟩ := Nat.le.dest h
  subst a
  induction b generalizing k with
  | zero => rw [Nat.zero_add]; rfl
  | succ b ih =>
    rw [Nat.succ_add,Nat.succ_sub_succ_eq_sub]
    exact congrArg Nat.succ (ih k (Nat.le_add_right _ _))

private theorem modSmall (x y : Nat) (h : x<y) : Nat.modCore x y=x := by
  unfold Nat.modCore
  split
  · rw [Nat.modCore.go]
    split
    · exact False.elim (Nat.not_le_of_gt h (by assumption))
    · rfl
  · rfl

private theorem modCore (x y : Nat) (hy : 0<y) : Nat.modCore x y=x%y := by
  cases x with
  | zero => exact modSmall 0 y hy
  | succ n =>
    change Nat.modCore (n+1) y = (if y≤n+1 then Nat.modCore (n+1) y else n+1)
    split
    · rfl
    · exact modSmall _ _ (Nat.lt_of_not_ge (by assumption))

private theorem pairGo (y : Nat) (hy : 0<y) (f x : Nat) (hf : x<f) :
    y * Nat.div.go y hy f x hf + Nat.modCore.go y hy f x hf = x := by
  induction f generalizing x with
  | zero => exact False.elim (Nat.not_succ_le_zero x hf)
  | succ f ih =>
    rw [Nat.div.go, Nat.modCore.go]
    split
    · rename_i hx
      rw [Nat.mul_succ,Nat.add_right_comm,ih,subAdd hx]
    · exact Nat.zero_add x

private theorem division (x y : Nat) (hy : 0<y) : y*(x/y)+x%y=x := by
  rw [←modCore x y hy]
  change y*Nat.div x y+Nat.modCore x y=x
  unfold Nat.div Nat.modCore
  split
  · apply pairGo
  · contradiction

private theorem remainder_lt (x y : Nat) (hy : 0<y) : x%y<y := by
  rw [←modCore _ _ hy]
  exact Nat.modCore_lt hy

end NaturalProof

inductive F | origin (u : Unit) | one | minus
@[match_pattern] abbrev F.zero : F := .origin ()
private noncomputable def fieldIndex : F → Nat | .origin _ => 0 | .one => 1 | .minus => 2
theorem distinctIndices (a b : F) (h : fieldIndex a ≠ fieldIndex b) : a ≠ b :=
  fun eq => h (congrArg fieldIndex eq)
noncomputable instance : DecidableEq F := fun a b => by
  cases a <;> cases b <;> first
  | exact isTrue rfl
  | apply isFalse; apply distinctIndices; dsimp only [fieldIndex]; decide
open F

noncomputable def plus : F → F → F
  | zero,b => b | a,zero => a | one,one => minus | minus,minus => one | _,_ => zero
noncomputable def times : F → F → F
  | zero,_ | _,zero => zero | one,b => b | a,one => a | minus,minus => one
noncomputable def opp : F → F | zero => zero | one => minus | minus => one
theorem pa (a b c : F) : plus (plus a b) c = plus a (plus b c) := by cases a <;> cases b <;> cases c <;> rfl
theorem pc (a b : F) : plus a b = plus b a := by cases a <;> cases b <;> rfl
theorem ma (a b c : F) : times (times a b) c = times a (times b c) := by cases a <;> cases b <;> cases c <;> rfl
theorem mc (a b : F) : times a b = times b a := by cases a <;> cases b <;> rfl
theorem dist (a b c : F) : times a (plus b c) = plus (times a b) (times a c) := by cases a <;> cases b <;> cases c <;> rfl
theorem times_one (a : F) : times a one = a := by cases a <;> rfl
theorem one_times (a : F) : times one a = a := by cases a <;> rfl
theorem times_zero (a : F) : times a zero = zero := by cases a <;> rfl
theorem zero_times (a : F) : times zero a = zero := by cases a <;> rfl
theorem plus_zero (a : F) : plus a zero = a := by cases a <;> rfl
private theorem swap_add (a b c : F) : plus a (plus b c) = plus b (plus a c) :=
  (pa _ _ _).symm.trans ((congrArg (fun t => plus t c) (pc _ _)).trans (pa _ _ _))
private theorem swap_mul (a b c : F) : times a (times b c) = times b (times a c) :=
  (ma _ _ _).symm.trans ((congrArg (fun t => times t c) (mc _ _)).trans (ma _ _ _))

/-- A false coordinate is +1 and a true coordinate is -1. A true mask bit selects its coordinate. -/
@[reducible] noncomputable def Cube : Nat → Type | 0 => Unit | n+1 => Bool × Cube n
noncomputable def cubeEq : (n : Nat) → DecidableEq (Cube n)
  | 0 => fun _ _ => isTrue rfl
  | n+1 => @instDecidableEqProd Bool (Cube n) inferInstance (cubeEq n)

noncomputable def bitChar : Bool → Bool → F | true,true => minus | _,_ => one
noncomputable def character : (n : Nat) → Cube n → Cube n → F
  | 0,_,_ => one
  | n+1,u,x => times (bitChar u.1 x.1) (character n u.2 x.2)
noncomputable def weight : (n : Nat) → Cube n → Nat
  | 0,_ => 0
  | n+1,u => if u.1 then (weight n u.2).succ else weight n u.2
noncomputable def flip : (n : Nat) → Cube n → Cube n
  | 0,_ => ()
  | n+1,u => (!u.1,flip n u.2)
noncomputable def full : (n : Nat) → Cube n
  | 0 => ()
  | n+1 => (true,full n)
noncomputable def symDiff : (n : Nat) → Cube n → Cube n → Cube n
  | 0,_,_ => ()
  | n+1,u,v => (u.1 ^^ v.1,symDiff n u.2 v.2)

private theorem bits_product (a b c : Bool) : bitChar (a ^^ b) c = times (bitChar a c) (bitChar b c) := by
  cases a <;> cases b <;> cases c <;> rfl
private theorem char_product (n : Nat) (u v x : Cube n) :
    character n (symDiff n u v) x = times (character n u x) (character n v x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change times (bitChar (u.1 ^^ v.1) x.1) (character n (symDiff n u.2 v.2) x.2) = times (times _ _) (times _ _)
    rw [bits_product,ih,ma,ma,swap_mul (bitChar v.1 x.1) (character n u.2 x.2)]
theorem complement_mask (n : Nat) (u : Cube n) : symDiff n (full n) (flip n u) = u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,t⟩ := u
    change (true ^^ !b, symDiff n (full n) (flip n t)) = (b,t)
    rw [ih]; cases b <;> rfl
theorem weight_flip (n : Nat) (u : Cube n) : weight n u + weight n (flip n u) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,t⟩ := u
    cases b
    · exact congrArg Nat.succ (ih t)
    · exact (Nat.succ_add _ _).trans (congrArg Nat.succ (ih t))
private theorem weight_product (n : Nat) (a b : Cube n) :
    weight n (symDiff n a b) ≤ weight n a + weight n b := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨u,s⟩ := a; obtain ⟨v,t⟩ := b
    cases u <;> cases v
    · exact ih s t
    · exact Nat.succ_le_succ (ih s t)
    · exact (Nat.succ_add _ _).symm ▸ Nat.succ_le_succ (ih s t)
    · exact Nat.le_trans (ih s t) (Nat.add_le_add (Nat.le_succ _) (Nat.le_succ _))

abbrev Polynomial (n : Nat) := List (F × Cube n)
noncomputable def eval {n : Nat} (x : Cube n) : Polynomial n → F
  | [] => zero
  | (c,u)::tail => plus (times c (character n u x)) (eval x tail)
noncomputable def DegreeLE {n : Nat} (d : Nat) (p : Polynomial n) := ∀ t ∈ p, weight n t.2 ≤ d
noncomputable def parity {n : Nat} (x : Cube n) := character n (full n) x

theorem eval_append {n : Nat} (x : Cube n) (p q : Polynomial n) :
    eval x (p++q) = plus (eval x p) (eval x q) := by
  induction p with
  | nil => rfl
  | cons h t ih => exact (congrArg (plus _) ih).trans (pa _ _ _).symm

private noncomputable def liftPoly {n : Nat} (b : Bool) (p : Polynomial n) : Polynomial (n+1) :=
  p.map fun (c,u) => (c,(b,u))
private theorem eval_lift {n : Nat} (b z : Bool) (x : Cube n) (p : Polynomial n) :
    eval (n:=n+1) (z,x) (liftPoly b p) = times (bitChar b z) (eval x p) := by
  induction p with
  | nil => exact (times_zero _).symm
  | cons h t ih =>
    change plus (times _ (times _ _)) (eval _ (liftPoly b t)) = times _ (plus _ _)
    rw [ih,dist,swap_mul h.1 (bitChar b z)]

private noncomputable def evenPart (a b : F) := opp (plus a b)
private noncomputable def oddPart (a b : F) := opp (plus a (opp b))
private theorem interpolate_step (a b : F) (z : Bool) :
    plus (times (bitChar false z) (evenPart a b)) (times (bitChar true z) (oddPart a b)) =
    (if z then b else a) := by cases a <;> cases b <;> cases z <;> rfl

/-- Walsh interpolation, with division by two equal to negation in the field. -/
noncomputable def interpolate : (n : Nat) → (Cube n → F) → Polynomial n
  | 0,f => [(f (),())]
  | n+1,f =>
    liftPoly false (interpolate n (fun x => evenPart (f (false,x)) (f (true,x)))) ++
    liftPoly true (interpolate n (fun x => oddPart (f (false,x)) (f (true,x))))

theorem interpolate_exact (n : Nat) (f : Cube n → F) (x : Cube n) : eval x (interpolate n f) = f x := by
  induction n with
  | zero => exact (plus_zero _).trans (times_one _)
  | succ n ih =>
    obtain ⟨z,x⟩ := x
    rw [interpolate,eval_append (n:=n+1),eval_lift,eval_lift,ih,ih,interpolate_step]
    cases z <;> rfl

private noncomputable def shift {n : Nat} (c : F) (u : Cube n) (p : Polynomial n) : Polynomial n :=
  p.map fun (a,v) => (times c a,symDiff n u v)
private theorem eval_shift {n : Nat} (c : F) (u x : Cube n) (p : Polynomial n) :
    eval x (shift c u p) = times c (times (character n u x) (eval x p)) := by
  induction p with
  | nil => exact ((congrArg (times c) (times_zero _)).trans (times_zero _)).symm
  | cons h t ih =>
    change plus (times (times _ _) (character n (symDiff n _ _) _)) (eval _ (shift _ _ t)) =
      times _ (times _ (plus (times _ _) _))
    rw [char_product,ih,dist (character n u x),dist c,ma,swap_mul h.1 (character n u x)]

theorem in_map {A B : Type} (f : A → B) (s : List A) {y : B} (h : y ∈ s.map f) :
    ∃ a ∈ s, f a = y := by
  induction s with
  | nil => cases h
  | cons a t ih =>
    cases h with
    | head => exact ⟨a,.head _,rfl⟩
    | tail _ h => obtain ⟨u,hu,eq⟩ := ih h; exact ⟨u,.tail _ hu,eq⟩
private theorem map_in {A B : Type} (f : A → B) {s : List A} {a : A} (h : a ∈ s) : f a ∈ s.map f := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih
theorem append_in {A : Type} {a : A} (s t : List A) :
    a ∈ s++t ↔ a ∈ s ∨ a ∈ t := by
  induction s with
  | nil => exact ⟨Or.inr,fun h => h.elim (fun e => by cases e) id⟩
  | cons h s ih =>
    constructor
    · intro e; cases e with
      | head => exact .inl (.head _)
      | tail _ e => exact (ih.mp e).elim (fun k => .inl (.tail _ k)) Or.inr
    · intro e; cases e with
      | inl e => cases e with
        | head => exact .head _
        | tail _ k => exact .tail _ (ih.mpr (.inl k))
      | inr e => exact .tail _ (ih.mpr (.inr e))

private noncomputable def replaceTerm {n : Nat} (m : Nat) (p : Polynomial n) (t : F × Cube n) : Polynomial n :=
  if weight n t.2 ≤ m then [t] else shift t.1 (flip n t.2) p

private theorem term_agrees {n : Nat} (m : Nat) (p : Polynomial n) (t : F × Cube n) (x : Cube n)
    (hx : eval x p = parity x) :
    eval x (replaceTerm m p t) = times t.1 (character n t.2 x) := by
  unfold replaceTerm; split
  · exact plus_zero _
  · rw [eval_shift,hx,mc (character n (flip n t.2) x),parity,←char_product,complement_mask]

private theorem term_low {n : Nat} (m d : Nat) (p : Polynomial n) (hp : DegreeLE d p)
    (cut : ∀ u : Cube n, m < weight n u → weight n (flip n u) + d ≤ m) (t : F × Cube n) :
    DegreeLE m (replaceTerm m p t) := by
  intro v hv; unfold replaceTerm at hv; split at hv
  · rename_i ht; cases hv with
    | head => exact ht
    | tail _ e => cases e
  · rename_i ht
    obtain ⟨a,ha,rfl⟩ := in_map _ _ hv
    exact Nat.le_trans (weight_product n _ _) (Nat.le_trans (Nat.add_le_add_left (hp _ ha) _) (cut _ (Nat.lt_of_not_ge ht)))

noncomputable def compress {n : Nat} (m : Nat) (p : Polynomial n) : Polynomial n → Polynomial n
  | [] => []
  | t::s => replaceTerm m p t ++ compress m p s

theorem compress_agrees {n : Nat} (m : Nat) (p q : Polynomial n) (x : Cube n) (h : eval x p = parity x) :
    eval x (compress m p q) = eval x q := by
  induction q with
  | nil => rfl
  | cons t s ih => rw [compress,eval_append,term_agrees _ _ _ _ h,ih]; rfl

theorem compress_degree {n : Nat} (m d : Nat) (p q : Polynomial n) (hp : DegreeLE d p)
    (cut : ∀ u : Cube n, m < weight n u → weight n (flip n u) + d ≤ m) : DegreeLE m (compress m p q) := by
  induction q with
  | nil => intro t h; cases h
  | cons t s ih =>
    intro v h; exact ((append_in _ _).mp h).elim (term_low m d p hp cut t v) (ih v)

/-- The mask enumeration includes precisely the character labels up to a degree cutoff. -/
noncomputable def masks : (n : Nat) → Nat → List (Cube n)
  | 0,_ => [()]
  | n+1,0 => (masks n 0).map fun u => (false,u)
  | n+1,k+1 => (masks n (k+1)).map (fun u => (false,u)) ++ (masks n k).map (fun u => (true,u))

private theorem masks_cover (n k : Nat) (u : Cube n) (hu : weight n u ≤ k) : u ∈ masks n k := by
  induction n generalizing k with
  | zero => exact .head _
  | succ n ih =>
    obtain ⟨b,t⟩ := u
    cases k with
    | zero =>
      cases b
      · exact map_in (fun v => (false,v)) (ih 0 t hu)
      · exact False.elim (Nat.not_succ_le_zero _ hu)
    | succ k =>
      cases b
      · exact (append_in _ _).mpr (.inl (map_in (fun v => (false,v)) (ih (k+1) t hu)))
      · exact (append_in _ _).mpr (.inr (map_in (fun v => (true,v)) (ih k t (Nat.le_of_succ_le_succ hu))))

theorem map_len {A B : Type} (f : A → B) (s : List A) : (s.map f).length = s.length := by
  induction s with
  | nil => rfl
  | cons _ s ih => exact congrArg Nat.succ ih

theorem join_len {A : Type} (s t : List A) : (s++t).length = s.length+t.length := by
  induction s with
  | nil => exact (Nat.zero_add _).symm
  | cons _ s ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

/-- Pascal recurrence for the sum of the binomial coefficients through k. -/
noncomputable def binSum : Nat → Nat → Nat
  | 0,_ => 1
  | _+1,0 => 1
  | n+1,k+1 => binSum n (k+1) + binSum n k

theorem count_masks (n k : Nat) : (masks n k).length = binSum n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => exact (map_len _ _).trans ((ih 0).trans (by cases n <;> rfl))
    | succ k => rw [masks,join_len,map_len,map_len,ih,ih]; rfl

/-- All vectors of field coefficients of a specified length. -/
noncomputable def configs : Nat → List (List F)
  | 0 => [[]]
  | k+1 => (configs k).map (one :: ·) ++ ((configs k).map (minus :: ·) ++ (configs k).map (zero :: ·))

private theorem config_length (k : Nat) (v : List F) : v ∈ configs k ↔ v.length=k := by
  induction k generalizing v with
  | zero =>
    constructor
    · intro h; cases h with | head => rfl | tail _ e => cases e
    · intro h; cases v with | nil => exact .head _ | cons _ _ => cases h
  | succ k ih =>
    constructor
    · intro h
      have block (a : F) (e : v ∈ (configs k).map (a :: ·)) : v.length=k+1 := by
        obtain ⟨s,hs,rfl⟩ := in_map _ _ e
        exact congrArg Nat.succ ((ih _).mp hs)
      exact ((append_in _ _).mp h).elim (block one) (fun u => ((append_in _ _).mp u).elim (block minus) (block zero))
    · intro h
      cases v with
      | nil => cases h
      | cons a t =>
        have ht := (ih t).mpr (Nat.succ.inj h)
        apply (append_in _ _).mpr
        cases a
        · exact .inr ((append_in _ _).mpr (.inr (map_in (zero :: ·) ht)))
        · exact .inl (map_in (one :: ·) ht)
        · exact .inr ((append_in _ _).mpr (.inl (map_in (minus :: ·) ht)))

theorem count_configs (n : Nat) : (configs n).length = 3^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [configs,join_len,join_len,map_len,map_len,map_len,ih,Nat.pow_succ,Nat.mul_succ,Nat.mul_succ,Nat.mul_one,Nat.add_assoc]

/-- Pairwise-distinct entries, defined by insertion at a fresh head. -/
inductive Distinct {A : Type} : List A → Prop
  | nil : Distinct []
  | cons {x : A} {s : List A} : (¬ x ∈ s) → Distinct s → Distinct (x::s)

private theorem distinct_map {A B : Type} (f : A → B) (hf : ∀ a b, f a = f b → a=b)
    {s : List A} (h : Distinct s) : Distinct (s.map f) := by
  induction h with
  | nil => exact .nil
  | @cons x s hn _ ih =>
    apply Distinct.cons _ ih
    intro e; obtain ⟨u,hu,eq⟩ := in_map _ _ e
    exact hn (hf _ _ eq ▸ hu)

private theorem distinct_append {A : Type} {s t : List A} (h : Distinct s) (k : Distinct t)
    (disj : ∀ x ∈ s, x ∈ t → False) : Distinct (s++t) := by
  induction h with
  | nil => exact k
  | @cons x s hn _ ih =>
    refine .cons (fun e => ((append_in _ _).mp e).elim hn (disj x (.head _))) ?_
    exact ih fun u hu => disj u (.tail x hu)

private theorem block_disjoint (a b : F) (hne : a ≠ b) (s : List (List F)) :
    ∀ x ∈ s.map (a :: ·), x ∈ s.map (b :: ·) → False := by
  intro x h k
  obtain ⟨y,_,rfl⟩ := in_map _ _ h
  obtain ⟨z,_,e⟩ := in_map _ _ k
  exact hne (List.cons.inj e).1.symm

private theorem distinct_configs (n : Nat) : Distinct (configs n) := by
  induction n with
  | zero => exact .cons (fun e => by cases e) .nil
  | succ k ih =>
    have block (a : F) := distinct_map (a :: ·) (fun _ _ h => (List.cons.inj h).2) ih
    apply distinct_append (block one)
    · apply distinct_append (block minus) (block zero)
      exact block_disjoint _ _ (by decide) _
    · intro x hx h; apply ((append_in _ _).mp h).elim
      · exact block_disjoint one minus (by decide) _ x hx
      · exact block_disjoint one zero (by decide) _ x hx

private theorem delete_one {A : Type} {x : A} {s : List A} (h : x ∈ s) :
    ∃ t : List A, t.length+1=s.length ∧ ∀ y, y≠x → y ∈ s → y ∈ t := by
  induction h with
  | head s =>
    refine ⟨s,rfl,?_⟩
    intro y ne e; cases e with
    | head => exact False.elim (ne rfl)
    | tail _ h => exact h
  | @tail a s _ ih =>
    obtain ⟨t,ht,hu⟩ := ih
    refine ⟨a::t,congrArg Nat.succ ht,?_⟩
    intro y ne e; cases e with
    | head => exact .head _
    | tail _ e => exact .tail _ (hu _ ne e)

theorem pigeon {A : Type} {s t : List A} (hs : Distinct s)
    (h : ∀ x ∈ s, x ∈ t) : s.length ≤ t.length := by
  induction hs generalizing t with
  | nil => exact Nat.zero_le _
  | @cons a s hn _ ih =>
    obtain ⟨u,hu,keep⟩ := delete_one (h a (.head _))
    have step := ih (t:=u) (fun v hv => keep v (fun eq => hn (eq ▸ hv)) (h _ (.tail _ hv)))
    exact hu ▸ Nat.succ_le_succ step

private noncomputable def vectorEval {n : Nat} (x : Cube n) : List (Cube n) → List F → F
  | u::s,c::v => plus (times c (character n u x)) (vectorEval x s v)
  | _,_ => zero
private noncomputable def bump {n : Nat} (u : Cube n) (c : F) : List (Cube n) → List F → List F
  | a::s,b::v => @ite _ (a=u) (cubeEq n a u) (plus c b::v) (b::bump u c s v)
  | _,v => v
private theorem bump_len {n : Nat} (u : Cube n) (c : F) (s : List (Cube n)) (v : List F) :
    (bump u c s v).length = v.length := by
  induction s generalizing v with
  | nil => cases v <;> rfl
  | cons a s ih =>
    cases v with
    | nil => rfl
    | cons b v =>
      rw [bump]; split
      · rfl
      · exact congrArg Nat.succ (ih v)

private theorem eval_bump {n : Nat} (u x : Cube n) (c : F) (s : List (Cube n)) (v : List F)
    (hu : u ∈ s) (len : v.length=s.length) :
    vectorEval x s (bump u c s v) = plus (times c (character n u x)) (vectorEval x s v) := by
  induction s generalizing v with
  | nil => cases hu
  | cons a s ih =>
    cases v with
    | nil => cases len
    | cons b v =>
      rw [bump]
      split
      · rename_i eq; subst a
        change plus (times (plus c b) _) _ = plus _ (plus _ _)
        rw [mc (plus c b),dist,mc _ c,mc _ b,pa]
      · rename_i ne
        have hmem : u ∈ s := by cases hu with | head => exact False.elim (ne rfl) | tail _ h => exact h
        change plus _ (vectorEval x s (bump u c s v)) = _
        rw [ih _ hmem (Nat.succ.inj len),swap_add]; rfl

private noncomputable def coefficients {n : Nat} (s : List (Cube n)) : Polynomial n → List F
  | [] => s.map fun _ => zero
  | (c,u)::tail => bump u c s (coefficients s tail)
private theorem coeff_len {n : Nat} (s : List (Cube n)) (p : Polynomial n) : (coefficients s p).length = s.length := by
  induction p with
  | nil => exact map_len _ _
  | cons h t ih => exact (bump_len _ _ _ _).trans ih

private theorem eval_coeff {n : Nat} (s : List (Cube n)) (p : Polynomial n)
    (cover : ∀ a ∈ p, a.2 ∈ s) (x : Cube n) : vectorEval x s (coefficients s p) = eval x p := by
  induction p with
  | nil =>
    change vectorEval x s (s.map (fun _ => zero)) = zero
    induction s with
    | nil => rfl
    | cons a s ih =>
      change plus (times zero _) (vectorEval x s _) = _
      rw [zero_times]
      exact ih (fun _ e => by cases e)
  | cons h t ih =>
    rw [coefficients,eval_bump _ _ _ _ _ (cover h (.head _)) (coeff_len _ _),ih (fun u hu => cover u (.tail _ hu))]
    rfl

private theorem same_cons {A : Type} {a b : A} {s t : List A} (h : a=b) (k : s=t) : a::s=b::t := by
  cases h; cases k; rfl

private theorem trace_congr {A : Type} (s : List A) (f g : A → F) (h : ∀ a ∈ s, f a = g a) : s.map f = s.map g := by
  induction s with
  | nil => rfl
  | cons a t ih => exact same_cons (h a (.head _)) (ih fun v hv => h v (.tail _ hv))

private theorem extend_values {n : Nat} (s : List (Cube n)) (v : List F)
    (hs : Distinct s) (hv : v.length=s.length) : ∃ f : Cube n → F, s.map f = v := by
  induction hs generalizing v with
  | nil => cases v with | nil => exact ⟨fun _ => zero,rfl⟩ | cons _ _ => cases hv
  | @cons a s hn _ ih =>
    cases v with
    | nil => cases hv
    | cons b v =>
      obtain ⟨g,hg⟩ := ih v (Nat.succ.inj hv)
      let f (z : Cube n) := @ite _ (z=a) (cubeEq n z a) b (g z)
      have atHead : f a=b := by unfold f; split <;> first | rfl | contradiction
      refine ⟨f,same_cons atHead ((trace_congr s f g ?_).trans hg)⟩
      intro z hz; unfold f; split
      · rename_i eq; exact False.elim (hn (eq ▸ hz))
      · rfl

/-- Each of the 3^|S| value vectors is the image of one of 3^B coefficient vectors,
where B counts the character masks of degree at most m. -/
theorem hilbert_count {n : Nat} (d m : Nat) (p : Polynomial n) (hp : DegreeLE d p)
    (s : List (Cube n)) (hs : Distinct s) (agree : ∀ x ∈ s, eval x p = parity x)
    (cut : ∀ u : Cube n, m < weight n u → weight n (flip n u) + d ≤ m) :
    3 ^ s.length ≤ 3 ^ binSum n m := by
  let base := masks n m
  let image (w : List F) := s.map fun x => vectorEval x base w
  have covers (v : List F) (hv : v ∈ configs s.length) : v ∈ (configs base.length).map image := by
    obtain ⟨f,hf⟩ := extend_values s v hs ((config_length _ _).mp hv)
    let poly := compress m p (interpolate n f)
    have low := compress_degree m d p (interpolate n f) hp cut
    let w := coefficients base poly
    have mem := map_in image ((config_length _ w).mpr (coeff_len _ _))
    have same : image w=v := (trace_congr s _ f (fun x hx =>
      (eval_coeff base poly (fun a ha => masks_cover n m a.2 (low a ha)) x).trans
      ((compress_agrees m p _ x (agree x hx)).trans (interpolate_exact n f x)))).trans hf
    exact same ▸ mem
  have h := pigeon (distinct_configs s.length) covers
  rw [count_configs,map_len,count_configs] at h
  exact (count_masks n m) ▸ h

private theorem power_reflect {a b : Nat} (h : 3^a ≤ 3^b) : a ≤ b := by
  apply Nat.le_of_not_gt; intro ha
  have h₁ : 3^(b+1) ≤ 3^a := Nat.pow_le_pow_right (by decide) ha
  have pos : 0 < 3^b := Nat.pow_pos (by decide)
  have grow : 3^b < 3^(b+1) := by
    rw [Nat.pow_succ,Nat.mul_succ,Nat.mul_succ,Nat.mul_one]
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) (Nat.le_add_right _ _)
  exact Nat.not_lt_of_ge (Nat.le_trans h₁ h) grow

private theorem strip_left {a b c : Nat} (h : a+b ≤ a+c) : b ≤ c := by
  induction a with
  | zero => rw [Nat.zero_add,Nat.zero_add] at h; exact h
  | succ a ih => rw [Nat.succ_add,Nat.succ_add] at h; exact ih (Nat.le_of_succ_le_succ h)

private theorem half_cut (n d : Nat) (u : Cube n) (h : (n+d)/2 < weight n u) :
    weight n (flip n u) + d ≤ (n+d)/2 := by
  let m := (n+d)/2
  let k := weight n u
  let c := weight n (flip n u)
  have decomp : k+c=n := weight_flip n u
  have top : n+d ≤ m+m+1 := by
    have div := NaturalProof.division (n+d) 2 (by decide)
    have rem := NaturalProof.remainder_lt (n+d) 2 (by decide)
    rw [←div]
    change 2*m + (n+d)%2 ≤ m+m+1
    rw [Nat.mul_comm 2 m,Nat.mul_succ,Nat.mul_one]
    exact Nat.add_le_add_left (Nat.le_of_succ_le_succ rem) _
  apply strip_left (a:=m+1)
  have z : (m+1)+(c+d) ≤ k+(c+d) := Nat.add_le_add_right h _
  have bound : k+(c+d) ≤ (m+1)+m := by
    rw [←Nat.add_assoc,decomp,Nat.succ_add]
    exact top
  exact Nat.le_trans z bound

/-- Agreement bound in its binomial-sum form. The cutoff works for every n and d,
including exact representations of parity at d >= n. -/
theorem smolensky {n : Nat} (d : Nat) (p : Polynomial n) (hp : DegreeLE d p)
    (s : List (Cube n)) (hs : Distinct s) (agree : ∀ x ∈ s, eval x p = parity x) :
    s.length ≤ binSum n ((n+d)/2) :=
  power_reflect (hilbert_count _ _ p hp s hs agree (half_cut n d))

end Smolensky

namespace Smolensky
open F

theorem positive_power (n : Nat) : 0 < 2^n := Nat.pow_pos (by decide)
theorem capped_sum (n k : Nat) (h : n ≤ k) : binSum n k = 2^n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => cases h
    | succ k =>
      have t := Nat.le_of_succ_le_succ h
      rw [binSum,ih _ (Nat.le_trans t (Nat.le_succ _)),ih _ t,Nat.pow_succ,Nat.mul_succ,Nat.mul_one]

theorem boundary_sum (n : Nat) : binSum (n+1) n+1=2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [binSum,capped_sum _ _ (Nat.le_refl _),Nat.add_assoc,ih,Nat.pow_succ 2 (n+1),Nat.mul_succ,Nat.mul_one]

private theorem add_four (a b c d : Nat) : (a+b)+(c+d)=(a+d)+(b+c) := by
  rw [Nat.add_assoc,Nat.add_assoc,Nat.add_comm d (b+c),Nat.add_assoc]

/-- Reflection of the two opposite tails of Pascal's triangle. -/
theorem tails (a b : Nat) : binSum (a+b+1) a + binSum (a+b+1) b = 2^(a+b+1) := by
  induction a generalizing b with
  | zero =>
    rw [Nat.zero_add]; change 1 + binSum (b+1) b=_
    rw [Nat.add_comm]; exact boundary_sum b
  | succ a ih =>
    induction b with
    | zero => exact boundary_sum _
    | succ b hb =>
      let N := a+b+2
      have ea : a+1+b+1=N := by unfold N; rw [Nat.succ_add]
      have h₁ : binSum N a + binSum N (b+1)=2^N := ih (b+1)
      have h₂ : binSum N (a+1) + binSum N b=2^N := ea ▸ hb
      rw [Nat.succ_add]
      change binSum (N+1) (a+1) + binSum (N+1) (b+1)=_
      change (binSum N (a+1)+binSum N a)+(binSum N (b+1)+binSum N b)=2^(N+1)
      rw [add_four,h₁,h₂,Nat.pow_succ 2 N,Nat.mul_succ,Nat.mul_one]

private theorem rem_unique {a b e f : Nat} (h : 2*a+e=2*b+f) (he : e<2) (hf : f<2) : a=b := by
  have mono {u v i j : Nat} (eq : 2*u+i=2*v+j) (hj : j<2) : u≤v := by
    apply Nat.le_of_not_gt; intro hv
    have low : 2*(v+1) ≤ 2*u+i := Nat.le_trans (Nat.mul_le_mul_left 2 hv) (Nat.le_add_right _ _)
    rw [eq,Nat.mul_succ] at low
    have bad : 2 ≤ j := strip_left low
    exact Nat.not_lt_of_ge bad hj
  exact Nat.le_antisymm (mono h hf) (mono h.symm he)
private theorem half_add_even (v h : Nat) : (v+2*h)/2=v/2+h := by
  have alt : 2*(v/2+h)+v%2=v+2*h := by
    rw [Nat.mul_add,Nat.add_right_comm,NaturalProof.division _ _ (by decide)]
  exact rem_unique ((NaturalProof.division _ 2 (by decide)).trans alt.symm)
    (NaturalProof.remainder_lt _ _ (by decide)) (NaturalProof.remainder_lt _ _ (by decide))

private theorem halves (n : Nat) : (n+1)/2+n/2=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (n+2*1)/2+(n+1)/2=n+1
    rw [half_add_even,Nat.succ_add,Nat.add_comm (n/2),ih]

private theorem subtract_right (a b : Nat) : a+b-b=a := by
  induction b with
  | zero => rfl
  | succ b ih => exact (Nat.succ_sub_succ_eq_sub _ _).trans ih

theorem tail_indices {n d : Nat} (hd : d<n) : (n+d)/2 + (n-d-1)/2 + 1 = n := by
  obtain ⟨r,hr⟩ := Nat.le.dest hd
  subst n
  have et : d.succ+r-d-1=r := by
    have eq : d.succ+r=r.succ+d := (Nat.succ_add _ _).trans ((congrArg Nat.succ (Nat.add_comm _ _)).trans (Nat.succ_add _ _).symm)
    rw [eq,subtract_right]; rfl
  have es : d.succ+r+d=(r+1)+2*d := by
    rw [Nat.succ_add,Nat.succ_add, Nat.mul_comm 2 d,Nat.mul_succ,Nat.mul_one,Nat.succ_add]
    rw [Nat.add_assoc, Nat.add_left_comm]
  rw [et,es,half_add_even,Nat.add_right_comm ((r+1)/2) d (r/2),halves,Nat.succ_add,Nat.add_comm d r]

noncomputable def points : (n : Nat) → List (Cube n)
  | 0 => [()]
  | n+1 => (points n).map (fun u => (false,u)) ++ (points n).map (fun u => (true,u))

theorem points_size (n : Nat) : (points n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [points,join_len,map_len,map_len,ih,Nat.pow_succ,Nat.mul_succ,Nat.mul_one]

theorem points_distinct (n : Nat) : Distinct (points n) := by
  induction n with
  | zero => exact .cons (fun h => by cases h) .nil
  | succ n ih =>
    have block (b : Bool) := distinct_map (fun v : Cube n => (b,v)) (fun _ _ h => congrArg Prod.snd h) ih
    refine distinct_append (block false) (block true) ?_
    intro x h k; obtain ⟨a,_,rfl⟩ := in_map _ _ h
    obtain ⟨b,_,h⟩ := in_map _ _ k
    exact Bool.noConfusion (congrArg Prod.fst h)

noncomputable def keep {A : Type} (f : A → Bool) : List A → List A
  | [] => []
  | a::s => if f a then a::keep f s else keep f s

theorem keep_mem {A : Type} (f : A → Bool) (s : List A) {v : A} (h : v ∈ keep f s) : v ∈ s ∧ f v=true := by
  induction s with
  | nil => cases h
  | cons a t ih =>
    rw [keep] at h; split at h
    · rename_i eq; cases h with
      | head => exact ⟨.head _,eq⟩
      | tail _ h => exact ⟨.tail _ (ih h).1,(ih h).2⟩
    · exact ⟨.tail _ (ih h).1,(ih h).2⟩

theorem distinct_keep {A : Type} (f : A → Bool) {s : List A} (h : Distinct s) : Distinct (keep f s) := by
  induction h with
  | nil => exact .nil
  | cons fresh _ ih =>
    rw [keep]; split
    · exact .cons (fun h => fresh (keep_mem _ _ h).1) ih
    · exact ih

noncomputable def agreement {n : Nat} (p : Polynomial n) := keep (fun x => decide (eval x p=parity x)) (points n)

theorem agreement_bound {n : Nat} (d : Nat) (p : Polynomial n) (hp : DegreeLE d p) :
    (agreement p).length ≤ binSum n ((n+d)/2) :=
  smolensky _ p hp _ (distinct_keep _ (points_distinct _)) fun _ h => of_decide_eq_true (keep_mem _ _ h).2

theorem error_tail {n : Nat} (d : Nat) (hd : d<n) (p : Polynomial n) (hp : DegreeLE d p) :
    (agreement p).length + binSum n ((n-d-1)/2) ≤ 2^n := by
  have h := tails ((n+d)/2) ((n-d-1)/2)
  rw [tail_indices hd] at h
  exact h ▸ Nat.add_le_add_right (agreement_bound d p hp) _

end Smolensky
namespace Smolensky

/-- Binomial coefficients and the inclusive partial sums in the agreement bound. -/
noncomputable def choose : Nat → Nat → Nat
  | 0,0 => 1
  | 0,_+1 => 0
  | _+1,0 => 1
  | n+1,k+1 => choose n k + choose n (k+1)

theorem next_partial (n k : Nat) : binSum n (k+1)=binSum n k+choose n (k+1) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero =>
      have z : binSum n 0=1 := by cases n <;> rfl
      have c : choose n 0=1 := by cases n <;> rfl
      change binSum n 1+binSum n 0 = 1+(choose n 0+choose n 1)
      rw [ih 0,z,c,Nat.add_comm (1+choose n 1)]
    | succ k =>
      change binSum n (k+2)+binSum n (k+1)=(binSum n (k+1)+binSum n k)+(choose n (k+1)+choose n (k+2))
      rw [ih (k+1)]
      have eq := ih k
      calc
        (binSum n (k+1)+choose n (k+2))+binSum n (k+1)
            = (binSum n (k+1)+choose n (k+2))+(binSum n k+choose n (k+1)) :=
              congrArg ((binSum n (k+1)+choose n (k+2))+·) eq
        _ = _ := by simp only [-eq_self,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] <;> rfl

end Smolensky

end
namespace Smolensky

/-- An empty low-degree tail has size zero. This convention covers every degree. -/
noncomputable def lowerTail (n d : Nat) : Nat := if d<n then binSum n ((n-d-1)/2) else 0

theorem error_tail_all {n : Nat} (d : Nat) (p : Polynomial n) (hp : DegreeLE d p) :
    (agreement p).length+lowerTail n d≤2^n := by
  unfold lowerTail
  split
  · exact error_tail d (by assumption) p hp
  · have sub : ∀ x, x ∈ agreement p → x ∈ points n := fun _ h => (keep_mem _ _ h).1
    exact (points_size n) ▸ pigeon (distinct_keep _ (points_distinct _)) sub

end Smolensky
end
end CubeFacts
namespace CubeMeter
private theorem tallyRightCancel {a b : Nat} : (c : Nat) → a + c = b + c → a = b
  | 0, h => h
  | c + 1, h => tallyRightCancel c (Nat.succ.inj h)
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
  cancel := fun _ _ c h => tallyRightCancel c h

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

open CubeFacts.Kit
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

end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
def bit (b : UInt64) : UInt64 := if b < 2 then 1 else 0
def trit (t : UInt64) : UInt64 := if t < 3 then 1 else 0
def plus (a b : UInt64) : UInt64 := if a+b < 3 then a+b else a+b-3
def times (a b : UInt64) : UInt64 := if a*b < 3 then a*b else a*b-3
def opp (a : UInt64) : UInt64 := if a=0 then 0 else 3-a
def phase (mask x : UInt64) : UInt64 := if mask*x=1 then 2 else 1
def sieve (n d k : UInt64) : UInt64 :=
  if d<n then if k<n-d then if k<n-d-k then 1 else 0 else 0 else 0
def first (a b : UInt64) : UInt64 := if a < b then 1 else 0
def larger (a b : UInt64) : UInt64 := if a < b then b else a
def equal (a b : UInt64) : UInt64 := if a=b then 1 else 0
def valid (all test : UInt64) : UInt64 := if test=1 then all else 0
def flip (b : UInt64) : UInt64 := if b=0 then 1 else 0
def carry (x y : UInt64) : UInt64 := if x+y<x then 1 else 0
def sum (x y : UInt64) : UInt64 := x+y
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
theorem one_iff (P : Prop) [Decidable P] :
    (if P then (1:U) else 0)=1 ↔ P := by
  constructor
  · intro h
    rcases em' P with yes|no
    · exact yes
    rw [ifNeg no] at h
    exact False.elim ((by decide : (0:U)≠1) h)
  · exact fun h => ifPos h

theorem bit_ok (s : U) : bit s=1 ↔ s.toNat<2 := one_iff (s<(2:U))
theorem trit_ok (s : U) : trit s=1 ↔ s.toNat<3 := one_iff (s<(3:U))
theorem index_ok (n i : U) : first i n=1 ↔ i.toNat<n.toNat := one_iff (i<n)
theorem equal_ok (x y : U) : equal x y=1 ↔ x=y := one_iff (x=y)
theorem both_ok (x y : U) : valid x y=1 ↔ x=1 ∧ y=1 := by
  unfold valid
  constructor
  · intro h
    rcases em' (y=1) with yes|no
    · rw [ifPos yes] at h
      exact ⟨h,yes⟩
    rw [ifNeg no] at h
    exact False.elim ((by decide : (0:U)≠1) h)
  · rintro ⟨rfl,rfl⟩
    rfl

theorem bit_cases {s : U} (ok : s.toNat<2) : s=0 ∨ s=1 := by
  rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ ok) with h|h
  · exact Or.inl (UInt64.toNat_inj.mp (leAntisymm (Nat.le_of_succ_le_succ h) (Nat.zero_le _)))
  · exact Or.inr (UInt64.toNat_inj.mp h)

theorem flip_restore {s : U} (ok : s.toNat<2) : flip (flip s)=s := by
  rcases bit_cases ok with rfl|rfl <;> rfl

theorem sum_mod (x y : U) : (sum x y).toNat=(x.toNat+y.toNat)%UInt64.size := rfl

theorem signal_clean {x y : U} (h : x.toNat+y.toNat<UInt64.size) :
    (sum x y).toNat=x.toNat+y.toNat ∧ carry x y=0 := by
  have v:=word_add h
  have safe : ¬x+y<x := by
    change ¬(x+y).toNat<x.toNat
    rw [v]
    exact notLtOfLe (leAddRight _ _)
  exact ⟨v,ifNeg safe⟩

theorem signal_lost {x y : U} (h : UInt64.size≤x.toNat+y.toNat) :
    UInt64.size+(sum x y).toNat=x.toNat+y.toNat ∧ carry x y=1 := by
  obtain ⟨r,e⟩:=exAddOfLe h
  have hr : r<x.toNat := by
    have low : UInt64.size+r<UInt64.size+x.toNat := by
      rw [←e,Nat.add_comm]
      exact Nat.add_lt_add_right (UInt64.toNat_lt y) _
    exact ltOfAddLtAddLeft low
  have eqn : (x+y).toNat=r :=
    modOfDecomp (q:=1) (Nat.lt_trans hr (UInt64.toNat_lt x))
      (show x.toNat+y.toNat=1*UInt64.size+r by rw [Nat.one_mul,e])
  have flag : x+y<x := by
    change (x+y).toNat<x.toNat
    rw [eqn]
    exact hr
  refine ⟨?_,ifPos flag⟩
  rw [sum,eqn,←e]

theorem carry_capture (x y : U) : carry x y=1 ↔ UInt64.size≤x.toNat+y.toNat :=
  ⟨fun h => leOfNotLt fun k => (by decide : (0:U)≠1) ((signal_clean k).2.symm.trans h),
    fun h => (signal_lost h).2⟩

theorem no_carry (x y : U) : flip (carry x y)=1 ↔ x.toNat+y.toNat<UInt64.size := by
  constructor
  · intro h
    apply ltOfNotLe
    intro k
    rw [(signal_lost k).2] at h
    exact (by decide : flip 1≠1) h
  · intro h
    rw [(signal_clean h).2];rfl

structure Count where
  low : U
  ok : U

def addCount (x y : Count) : Count :=
  ⟨sum x.low y.low,valid (valid x.ok y.ok) (flip (carry x.low y.low))⟩

def reports (z : Count) (n : Nat) : Prop :=
  z.low.toNat=n%UInt64.size ∧ (z.ok=1 ↔ n<UInt64.size)

theorem read_count {n : Nat} {x : Count} (h : reports x n) (cap : n<UInt64.size) :
    x.low.toNat=n := h.1.trans (modOfLt cap)

theorem combine_count {a b : Nat} {x y : Count} (ha : reports x a) (hb : reports y b) :
    reports (addCount x y) (a+b) := by
  constructor
  · change (sum x.low y.low).toNat=_
    rw [sum_mod,ha.1,hb.1]
    exact (addMod _ _ _ (by decide)).symm
  constructor
  · intro ok
    obtain ⟨both,flag⟩:=(both_ok _ _).mp ok
    obtain ⟨u,v⟩:=(both_ok _ _).mp both
    have h:=(no_carry _ _).mp flag
    rw [read_count ha (ha.2.mp u),read_count hb (hb.2.mp v)] at h
    exact h
  · intro cap
    have u:=Nat.lt_of_le_of_lt (leAddRight a b) cap
    have v:=Nat.lt_of_le_of_lt (leAddLeft b a) cap
    refine (both_ok _ _).mpr ⟨(both_ok _ _).mpr ⟨ha.2.mpr u,hb.2.mpr v⟩,(no_carry _ _).mpr ?_⟩
    rw [read_count ha u,read_count hb v]
    exact cap
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
open CubeFacts.Smolensky.F
local infixl:65 " ⊞ " => CubeFacts.Smolensky.plus
local infixl:70 " ⊠ " => CubeFacts.Smolensky.times
local prefix:75 "∼" => CubeFacts.Smolensky.opp

theorem involute_bit (b : Bool) (x : F) :
    bitChar true b ⊠ (bitChar true b ⊠ x)=x := by
  cases b <;> cases x <;> rfl

theorem bit_cancel (b : Bool) (x y : F) :
    bitChar true b ⊠ x = bitChar true b ⊠ y ↔ x=y :=
  ⟨fun h => (involute_bit b x).symm.trans
    ((congrArg (CubeFacts.Smolensky.times (bitChar true b)) h).trans (involute_bit b y)),
   fun h => congrArg (CubeFacts.Smolensky.times (bitChar true b)) h⟩

theorem negative_product (x y : F) : (∼x) ⊠ y = ∼(x ⊠ y) := by
  cases x <;> cases y <;> rfl

theorem erase_sign (x : F) : x ⊞ ∼x=zero := by
  cases x <;> rfl

theorem plus_minus_solve (x y : F) : x ⊞ ∼y=zero ↔ x=y := by
  constructor
  · intro h
    have e : (x ⊞ ∼y) ⊞ y=x := by rw [pa,pc (∼y),erase_sign,plus_zero]
    exact e.symm.trans ((congrArg (fun t => t ⊞ y) h).trans ((pc zero y).trans (plus_zero y)))
  · intro h
    rw [h,erase_sign]

theorem flip_sum (x y : F) : ∼(x ⊞ y)=(∼x) ⊞ (∼y) := by
  cases x <;> cases y <;> rfl

theorem sum_permute (x y z : F) : x ⊞ (y ⊞ z)=y ⊞ (x ⊞ z) := by
  rw [←pa,pc x,pa]

theorem prod_permute (x y z : F) : x ⊠ (y ⊠ z)=y ⊠ (x ⊠ z) := by
  rw [←ma,mc x,ma]

theorem cross_sum (x y z r : F) : (x ⊞ y) ⊞ (z ⊞ r)=(x ⊞ z) ⊞ (y ⊞ r) := by
  rw [pa,sum_permute y,pa]

theorem cross_prod (x y z r : F) : (x ⊠ y) ⊠ (z ⊠ r)=(x ⊠ z) ⊠ (y ⊠ r) := by
  rw [ma,prod_permute y,ma]

theorem prepend_char {n : Nat} (a b : Bool) (u x : Cube n) :
    character (n+1) (a,u) (b,x)=bitChar a b ⊠ character n u x := rfl

theorem prepend_sign {n : Nat} (b : Bool) (x : Cube n) :
    parity (n:=n+1) (b,x)=bitChar true b ⊠ parity x := rfl

theorem sign_square {n : Nat} (x : Cube n) : parity x ⊠ parity x=one := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,x⟩:=x
    rw [prepend_sign,cross_prod,ih,times_one]
    cases b <;> rfl
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
open CubeFacts.Smolensky.F
local infixl:65 " ⊞ " => CubeFacts.Smolensky.plus
local infixl:70 " ⊠ " => CubeFacts.Smolensky.times
local prefix:75 "∼" => CubeFacts.Smolensky.opp

def faceCoeff {n : Nat} (b : Bool) (t : F × Cube (n+1)) : F × Cube n :=
  (bitChar true b ⊠ (t.1 ⊠ bitChar t.2.1 b),t.2.2)

def face {n : Nat} (b : Bool) (p : Polynomial (n+1)) : Polynomial n :=
  p.map (faceCoeff b)

theorem face_weight {n : Nat} (b : Bool) (p : Polynomial (n+1)) {d : Nat} (hp : DegreeLE d p) :
    DegreeLE d (face b p) := by
  intro t h
  obtain ⟨⟨c,m,x⟩,hm,rfl⟩:=in_map _ _ h
  have bound:=hp _ hm
  change weight n x≤d
  cases m with
  | false => exact bound
  | true => exact Nat.le_trans (Nat.le_succ _) bound

theorem face_eval {n : Nat} (b : Bool) (p : Polynomial (n+1)) (x : Cube n) :
    eval x (face b p)=bitChar true b ⊠ eval (n:=n+1) (b,x) p := by
  induction p with
  | nil => exact (times_zero _).symm
  | cons t p ih =>
    obtain ⟨c,m,u⟩:=t
    change (bitChar true b ⊠ (c ⊠ bitChar m b)) ⊠ character n u x ⊞ eval x (face b p) =
      bitChar true b ⊠ (c ⊠ (bitChar m b ⊠ character n u x) ⊞ eval (n:=n+1) (b,x) p)
    rw [ih,dist,ma,ma c]

theorem face_exact {n : Nat} (b : Bool) (p : Polynomial (n+1)) (x : Cube n) :
    eval x (face b p)=parity x ↔ eval (n:=n+1) (b,x) p=parity (n:=n+1) (b,x) := by
  rw [face_eval,prepend_sign]
  constructor
  · intro h
    exact (involute_bit b _).symm.trans (congrArg (CubeFacts.Smolensky.times (bitChar true b)) h)
  · intro h
    rw [h,involute_bit]

theorem face_iff {n : Nat} (b : Bool) (p : Polynomial (n+1)) (x : Cube n) :
    decide (eval x (face b p)=parity x) =
    decide (eval (n:=n+1) (b,x) p=parity (n:=n+1) (b,x)) := by
  rcases em' (eval x (face b p)=parity x) with h|h
  · exact (decide_eq_true h).trans (decide_eq_true ((face_exact b p x).mp h)).symm
  · exact (decide_eq_false h).trans (decide_eq_false (fun q => h ((face_exact b p x).mpr q))).symm
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
theorem keep_join {A : Type} (f : A → Bool) (x y : List A) :
    keep f (x++y)=keep f x ++ keep f y := by
  induction x with
  | nil => rfl
  | cons a t ih =>
    change keep f (a::(t++y))=_
    rw [keep,keep]
    split
    · exact congrArg (a::·) ih
    · exact ih

theorem keep_image {A B : Type} (f : A → Bool) (g : B → Bool) (i : A → B)
    (test : ∀ a, f a=g (i a)) (s : List A) :
    (keep f s).map i=keep g (s.map i) := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    change _=keep g (i a::t.map i)
    rw [keep,keep,test]
    split
    · exact congrArg (i a::·) ih
    · exact ih

theorem split_agreement {n : Nat} (p : Polynomial (n+1)) :
    agreement p=((agreement (face false p)).map fun x => (false,x))++
      ((agreement (face true p)).map fun x => (true,x)) := by
  unfold agreement
  let f : Cube (n+1) → Bool := fun x => decide (eval x p=parity x)
  have part (b : Bool) := keep_image (fun x => decide (eval x (face b p)=parity x))
    f (fun x => (b,x)) (face_iff b p) (points n)
  rw [points,keep_join,part false,part true]

theorem split_card {n : Nat} (p : Polynomial (n+1)) :
    (agreement p).length=(agreement (face false p)).length+(agreement (face true p)).length := by
  rw [split_agreement,join_len,map_len,map_len]

theorem sum_faces {n d : Nat} (p : Polynomial (n+1)) (h : DegreeLE d p)
    {k : Nat} (bound : ∀ q : Polynomial n, DegreeLE d q → (agreement q).length+k≤2^n) :
    (agreement p).length+2*k≤2^(n+1) := by
  have a:=bound _ (face_weight false p h)
  have b:=bound _ (face_weight true p h)
  rw [split_card,twoMul,Nat.add_assoc,Nat.add_left_comm _ k,←Nat.add_assoc,Nat.pow_succ,Nat.mul_comm,twoMul]
  exact Nat.add_le_add a b
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
def high (x y : Nat) := if x<y then y else x

theorem high_first (x y : Nat) : x≤high x y := by
  unfold high;split
  · exact Nat.le_of_lt (by assumption)
  · exact Nat.le_refl _

theorem high_second (x y : Nat) : y≤high x y := by
  unfold high;split
  · exact Nat.le_refl _
  · exact leOfNotLt (by assumption)

theorem high_le {x y z : Nat} (a : x≤z) (b : y≤z) : high x y≤z := by
  unfold high;split
  · exact b
  · exact a

def best (n d : Nat) := high (lowerTail n d) (2*lowerTail (n-1) d)

theorem best_base (n d : Nat) : lowerTail n d≤best n d := high_first _ _

theorem best_prev (n d : Nat) : 2*lowerTail n d≤best (n+1) d := high_second _ _

theorem no_tail {n d : Nat} (h : n≤d) : lowerTail n d=0 := ifNeg (notLtOfLe h)

theorem no_exclusion {n d : Nat} (h : n≤d) : best n d=0 := by
  rw [best,no_tail h,no_tail (Nat.le_trans (Nat.sub_le n 1) h)];rfl

theorem sub_reflex (x : Nat) : x-x=0 := subEqOfEqAdd (Nat.zero_add x).symm

theorem shift_diff {m n : Nat} (h : m≤n) : n+1-m=n-m+1 :=
  subEqOfEqAdd (by rw [Nat.succ_add,subAddCancel _ _ h])

theorem projected_bound {m n d : Nat} (h : m≤n) (p : Polynomial n) (hp : DegreeLE d p) :
    (agreement p).length+2^(n-m)*lowerTail m d≤2^n := by
  induction n with
  | zero =>
    have e:=leAntisymm h (Nat.zero_le m)
    subst m
    rw [sub_reflex,Nat.pow_zero,Nat.one_mul]
    exact error_tail_all d p hp
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with hm|hm
    · have step:=Nat.le_of_succ_le_succ hm
      rw [shift_diff step,Nat.pow_succ,Nat.mul_comm _ 2,mulAssoc]
      exact sum_faces p hp (ih step)
    · subst m
      rw [sub_reflex,Nat.pow_zero,Nat.one_mul]
      exact error_tail_all d p hp

theorem best_agreement {n d : Nat} (p : Polynomial n) (h : DegreeLE d p) :
    (agreement p).length+best n d≤2^n := by
  have raw:=error_tail_all d p h
  cases n with
  | zero =>
    rw [no_exclusion (Nat.zero_le d)]
    rw [no_tail (Nat.zero_le d)] at raw
    exact raw
  | succ n =>
    unfold best high
    split
    · exact sum_faces p h (error_tail_all d)
    · exact raw
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
theorem row_initial (n : Nat) : binSum n 0=1 := by cases n <;> rfl
theorem slice_initial (n : Nat) : choose n 0=1 := by cases n <;> rfl

theorem slice_first (n : Nat) : choose n 1=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change choose n 0+choose n 1=_
    rw [slice_initial,ih,Nat.add_comm]

theorem slice_pos {n k : Nat} (h : k≤n) : choose n k>0 := by
  induction n generalizing k with
  | zero =>
    have w:=leAntisymm h (Nat.zero_le k)
    rw [w];exact Nat.succ_pos _
  | succ n ih =>
    cases k with
    | zero => exact Nat.succ_pos _
    | succ k =>
      exact Nat.lt_of_lt_of_le (ih (Nat.le_of_succ_le_succ h)) (leAddRight _ _)

theorem adjacent_balance (n k : Nat) :
    (k+1)*choose n (k+1)+k*choose n k=n*choose n k := by
  induction n generalizing k with
  | zero =>
    rw [show choose 0 (k+1)=0 by rfl,Nat.mul_zero,Nat.zero_mul]
    cases k with
    | zero => rfl
    | succ k => rw [show choose 0 (k+1)=0 by rfl,Nat.mul_zero]
  | succ n ih =>
    cases k with
    | zero => rw [slice_first,slice_initial,Nat.one_mul,Nat.zero_mul,Nat.mul_one]
    | succ k =>
      let a:=choose n k
      let b:=choose n (k+1)
      let c:=choose n (k+2)
      change (k+2)*(b+c)+(k+1)*(a+b)=(n+1)*(a+b)
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_add]
      calc
        _=((k+1)*b+k*a)+a+(((k+2)*c+(k+1)*b)+b) := by
          rw [Nat.succ_mul (k+1) b,Nat.succ_mul k a]
          simp only [-eq_self,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] <;> rfl
        _=(n+1)*a+(n+1)*b := by
          rw [ih k,ih (k+1),Nat.succ_mul n a,Nat.succ_mul n b]

theorem adjacent_inc {n k : Nat} (h : k+k+1≤n) : choose n k≤choose n (k+1) := by
  have t:=mulLeMulRight (choose n k) h
  rw [←adjacent_balance,show k+k+1=k+1+k by rw [Nat.succ_add],addMul] at t
  exact leOfMulLeMulLeft (Nat.succ_pos k) (leOfAddLeAddRight t)

theorem partial_inc {j k : Nat} (n : Nat) (u : j≤k) : binSum n j≤binSum n k := by
  induction k with
  | zero =>
    rw [leAntisymm u (Nat.zero_le j)]; exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le u with h|h
    · rw [next_partial]
      exact Nat.le_trans (ih (Nat.le_of_succ_le_succ h)) (leAddRight _ _)
    · rw [h];exact Nat.le_refl _
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
private theorem goTest {y : Nat} (hy : 0<y) (fuel x : Nat) (h : x<fuel+1) :
    Nat.div.go y hy (fuel+1) x h =
      dite (y≤x) (fun h' => Nat.div.go y hy fuel (x-y) (Nat.div_rec_fuel_lemma hy h' h) + 1)
        (fun _ => 0) := rfl

private theorem goBound {y : Nat} (hy : 0<y) (fuel x : Nat) (h : x<fuel) :
    ∃ r, r<y ∧ x=Nat.div.go y hy fuel x h*y+r := by
  induction fuel generalizing x with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ f ih =>
    rw [goTest]
    cases Nat.decLe y x with
    | isTrue t =>
      rw [difPos t]
      obtain ⟨r,hr,u⟩:=ih (x-y) (Nat.div_rec_fuel_lemma hy t h)
      refine ⟨r,hr,?_⟩
      rw [Nat.succ_mul,Nat.add_right_comm,←u,subAddCancel x y t]
    | isFalse t =>
      rw [difNeg t]
      exact ⟨x,ltOfNotLe t,zeroDecomp x y⟩

theorem digits_split (x : Nat) {y : Nat} (hy : 0<y) : x=x/y*y+x%y := by
  change x=Nat.div x y*y+x%y
  unfold Nat.div
  rw [difPos hy]
  obtain ⟨r,hr,u⟩:=goBound hy (x+1) x (Nat.lt_succ_self _)
  rw [modOfDecomp hr u]
  exact u

theorem read_digits {x y q r : Nat} (hr : r<y) (u : x=q*y+r) :
    x/y=q ∧ x%y=r :=
  decompUnique (modLt x (Nat.lt_of_le_of_lt (Nat.zero_le _) hr)) hr
    ((digits_split x (Nat.lt_of_le_of_lt (Nat.zero_le _) hr)).symm.trans u)

theorem floor_bounded {n b q : Nat} (hb : 0<b) : q≤n/b ↔ q*b≤n := by
  have t:=digits_split n hb
  constructor
  · intro h
    exact Nat.le_trans (mulLeMulRight b h) (leOfEqAdd t)
  · intro h
    apply leOfNotLt
    intro e
    have hh:=mulLeMulRight b (show n/b+1≤q from e)
    rw [Nat.succ_mul] at hh
    exact notLeOfLt (Nat.add_lt_add_left (modLt n hb) (n/b*b)) (Nat.le_trans hh (Nat.le_trans h (Nat.le_of_eq t)))

theorem row_step (n k : Nat) :
    binSum (n+1) (k+1)=binSum n (k+1)+binSum n k := rfl

theorem left_step (n k : Nat) :
    binSum (n+1) k+choose n k=2*binSum n k := by
  cases k with
  | zero => rw [row_initial,slice_initial,row_initial]
  | succ k =>
    rw [row_step n k,Nat.add_assoc,twoMul]
    exact congrArg (binSum n (k+1)+·) (next_partial n k).symm

theorem right_step (n k : Nat) :
    binSum (n+1) (k+1)=2*binSum n k+choose n (k+1) := by
  rw [row_step n k,next_partial n k,twoMul,Nat.add_right_comm]

theorem double_step {n k : Nat} (h : k+k+1≤n) :
    2*(2*binSum n k)≤binSum (n+2) (k+1) := by
  rw [row_step (n+1) k,right_step n k,twoMul (2*_),Nat.add_assoc]
  apply Nat.add_le_add (Nat.le_refl _)
  rw [Nat.add_comm (choose _ _),←left_step]
  exact Nat.add_le_add (Nat.le_refl _) (adjacent_inc h)

theorem half_step (x : Nat) : (x+2)/2=x/2+1 := by
  apply (read_digits (r:=x%2) (modLt x (by decide)) _).1
  rw [Nat.succ_mul,Nat.add_right_comm,←digits_split x (by decide : 0<2)]

theorem gap_split {n d : Nat} (h : d<n) : n=n-d-1+1+d := by
  obtain ⟨k,e⟩:=exAddOfLe h
  have shape : n=k+1+d := e.trans (by rw [Nat.add_comm d.succ,Nat.succ_add];rfl)
  rw [subEqOfEqAdd shape,addSubCancel]
  exact shape

theorem step_bound {n d : Nat} (h : d<n) : (n-d-1)/2+(n-d-1)/2+1≤n := by
  have t:=(floor_bounded (n:=n-d-1) (q:=(n-d-1)/2) (by decide : 0<2)).mp (Nat.le_refl _)
  rw [Nat.mul_comm,twoMul] at t
  exact Nat.le_trans (Nat.succ_le_succ t) (leOfEqAdd (gap_split h))

theorem double_tail (n d : Nat) :
    2*(2*lowerTail n d)≤lowerTail (n+2) d := by
  rcases Nat.lt_or_ge d n with h|h
  · have a:=Nat.lt_trans h (Nat.lt_succ_self _)
    have b:=Nat.lt_trans a (Nat.lt_succ_self _)
    have e : n+2-d-1=n-d-1+2 := by
      have u : n+2=n-d-1+1+d+2 := congrArg (fun t => t+2) (gap_split h)
      have v : n+2=(n-d-1+2)+1+d :=
        u.trans (by rw [Nat.add_right_comm _ d,Nat.add_right_comm _ 1])
      rw [subEqOfEqAdd v,addSubCancel]
    rw [lowerTail,ifPos h,lowerTail,ifPos b,e,half_step]
    exact double_step (step_bound h)
  · rw [no_tail h,Nat.mul_zero]
    exact Nat.zero_le _
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
theorem adjacent_high (n d : Nat) : 2*best n d≤best (n+1) d := by
  cases n with
  | zero =>
    rw [no_exclusion (Nat.zero_le d)]
    exact Nat.zero_le _
  | succ n =>
    change 2*high (lowerTail (n+1) d) (2*lowerTail n d)≤_
    unfold high
    split
    · exact Nat.le_trans (double_tail n d) (best_base _ _)
    · exact best_prev _ _

theorem no_better_face {m n : Nat} (h : m≤n) (d : Nat) :
    2^(n-m)*lowerTail m d≤best n d := by
  induction n with
  | zero =>
    have e:=leAntisymm h (Nat.zero_le m)
    subst m
    rw [sub_reflex,Nat.pow_zero,Nat.one_mul]
    exact best_base _ _
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with hm|hm
    · have step:=Nat.le_of_succ_le_succ hm
      rw [shift_diff step,Nat.pow_succ,Nat.mul_comm _ 2,mulAssoc]
      exact Nat.le_trans (mulLeMulLeft 2 (ih step)) (adjacent_high _ _)
    · subst m
      rw [sub_reflex,Nat.pow_zero,Nat.one_mul]
      exact best_base _ _

theorem optimum_face (n d : Nat) :
    ∃ m, m≤n ∧ n≤m+1 ∧ best n d=2^(n-m)*lowerTail m d := by
  cases n with
  | zero =>
    refine ⟨0,Nat.le_refl _,Nat.zero_le _,?_⟩
    rw [no_exclusion (Nat.zero_le d),no_tail (Nat.zero_le d)]
  | succ n =>
    change ∃ m, m≤n+1 ∧ n+1≤m+1 ∧ high (lowerTail (n+1) d) (2*lowerTail n d)=_
    rcases em' (lowerTail (n+1) d<2*lowerTail n d) with e|e
    · refine ⟨n,Nat.le_succ _,Nat.le_refl _,?_⟩
      rw [high,ifPos e,shift_diff (Nat.le_refl n),sub_reflex]
    · refine ⟨n+1,Nat.le_refl _,Nat.le_succ _,?_⟩
      rw [high,ifNeg e,sub_reflex,Nat.pow_zero,Nat.one_mul]

theorem all_projections {n d : Nat} (p : Polynomial n) (hp : DegreeLE d p) :
    (agreement p).length+best n d≤2^n ∧
    (∀ m, m≤n → 2^(n-m)*lowerTail m d≤best n d) ∧
    (∃ m, m≤n ∧ n≤m+1 ∧ best n d=2^(n-m)*lowerTail m d) :=
  ⟨best_agreement p hp,fun _ h => no_better_face h d,optimum_face n d⟩
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
theorem bin_half {n k : Nat} (h : k+k<n) : 2*binSum n k≤2^n := by
  obtain ⟨m,e⟩:=exAddOfLe h
  have t:=tails k (k+m)
  have f : k+(k+m)+1=n := by rw [←Nat.add_assoc,Nat.add_right_comm];exact e.symm
  rw [f] at t
  rw [twoMul]
  exact Nat.le_trans (Nat.add_le_add (Nat.le_refl _) (partial_inc n (leAddRight k m))) (Nat.le_of_eq t)

theorem tail_half (n d : Nat) : 2*lowerTail n d≤2^n := by
  rcases Nat.lt_or_ge d n with h|h
  · rw [lowerTail,ifPos h]
    exact bin_half (step_bound h)
  · rw [no_tail h];exact Nat.zero_le _

theorem best_half (n d : Nat) : 2*best n d≤2^n := by
  cases n with
  | zero =>
    rw [no_exclusion (Nat.zero_le d)]
    exact Nat.zero_le _
  | succ n =>
    change 2*high (lowerTail (n+1) d) (2*lowerTail n d)≤_
    unfold high;split
    · rw [Nat.pow_succ,Nat.mul_comm _ 2]
      exact mulLeMulLeft 2 (tail_half n d)
    · exact tail_half _ _

theorem half_power (n d : Nat) : best (n+1) d≤2^n := by
  have h:=best_half (n+1) d
  rw [Nat.pow_succ,Nat.mul_comm _ 2] at h
  exact leOfMulLeMulLeft (by decide : 0<2) h

theorem best_positive (n d : Nat) : 0<best n d ↔ d<n := by
  constructor
  · intro h
    exact ltOfNotLe (fun u => Nat.lt_irrefl _ (show (0:Nat)<0 from Nat.lt_of_lt_of_le h (Nat.le_of_eq (no_exclusion u))))
  · intro h
    apply Nat.lt_of_lt_of_le _ (best_base n d)
    rw [lowerTail,ifPos h]
    exact Nat.lt_of_lt_of_le (show 0<binSum n 0 by rw [row_initial];decide) (partial_inc n (Nat.zero_le _))

theorem zero_degree (n : Nat) : best (n+1) 0=2^n := by
  apply leAntisymm (half_power n 0)
  have h:=no_better_face (m:=1) (n:=n+1) (Nat.succ_le_succ (Nat.zero_le _)) 0
  have u : n+1-1=n := rfl
  rw [u,show lowerTail 1 0=1 by rfl,Nat.mul_one] at h
  exact h

theorem word_ceiling {n d : Nat} (hn : n≤64) : best n d<UInt64.size := by
  have h:=Nat.le_trans (best_half n d) (Nat.pow_le_pow_right (by decide : 0<2) hn)
  have e : 2*best n d≤2*2^63 :=h
  exact Nat.lt_of_le_of_lt (leOfMulLeMulLeft (by decide) e) (by decide)
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
theorem odd_tail (k d : Nat) :
    lowerTail (k*2+1+d) d=binSum (k*2+1+d) k := by
  have h : d<k*2+1+d := by
    rw [Nat.add_comm _ d]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
  have f : k*2/2=k := (read_digits (r:=0) (by decide : 0<2) rfl).1
  rw [lowerTail,ifPos h,addSubCancel,addSubCancel,f]

theorem even_tail (k d : Nat) :
    lowerTail (k*2+1+d+1) d=binSum (k*2+1+d+1) k := by
  have h : d<k*2+1+d+1 := Nat.succ_le_succ (leAddLeft d _)
  have diff : k*2+1+d+1-d=k*2+1+1 := subEqOfEqAdd (Nat.add_right_comm _ _ _)
  have f : (k*2+1)/2=k := (read_digits (r:=1) (by decide : 1<2) rfl).1
  rw [lowerTail,ifPos h,diff,addSubCancel,f]

theorem odd_best (k d : Nat) :
    best (k*2+1+d) d=lowerTail (k*2+1+d) d := by
  apply leAntisymm _ (best_base _ _)
  refine high_le (Nat.le_refl _) ?_
  cases k with
  | zero =>
    have u : 0*2+1+d=d+1 := Nat.one_add _
    rw [u,addSubCancel,no_tail (Nat.le_refl _)]
    exact Nat.zero_le _
  | succ k =>
    rw [odd_tail]
    have u : (k+1)*2+1+d=k*2+1+d+1+1 := by rw [Nat.succ_mul,Nat.succ_add,Nat.succ_add]
    rw [u,addSubCancel,even_tail,right_step]
    exact leAddRight _ _

theorem even_increment (k d : Nat) :
    lowerTail (k*2+1+d+1) d+choose (k*2+1+d) k = best (k*2+1+d+1) d := by
  rw [even_tail,left_step,best,addSubCancel,odd_tail]
  apply leAntisymm (high_second _ _)
  refine high_le ?_ (Nat.le_refl _)
  rw [even_tail,←left_step]
  exact leAddRight _ _

theorem strict_gain (n d : Nat) :
    lowerTail n d<best n d ↔ ∃ k, n=k*2+1+d+1 := by
  constructor
  · intro h
    have dn : d<n := (best_positive n d).mp (Nat.lt_of_le_of_lt (Nat.zero_le _) h)
    let k:=(n-d-1)/2
    have e : n-d-1=k*2+(n-d-1)%2 := digits_split _ (by decide)
    have s:=gap_split dn
    rw [e] at s
    have j:=(modLt (n-d-1) (by decide : 0<2))
    rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ j) with t|t
    · have r:=leAntisymm (Nat.le_of_succ_le_succ t) (Nat.zero_le _)
      rw [r,Nat.add_zero] at s
      rw [s,odd_best] at h
      exact False.elim (Nat.lt_irrefl _ h)
    · refine ⟨k,s.trans ?_⟩
      rw [t,Nat.add_right_comm _ 1 d]
  · rintro ⟨k,e⟩
    rw [e,←even_increment]
    apply Nat.lt_add_of_pos_right
    apply slice_pos
    exact Nat.le_trans (show k≤k*2 by rw [Nat.mul_comm,twoMul];exact leAddRight _ _)
      (Nat.le_trans (Nat.le_succ _) (leAddRight _ _))
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
open CubeFacts.Smolensky.F
local infixl:65 " ⊞ " => CubeFacts.Smolensky.plus
local infixl:70 " ⊠ " => CubeFacts.Smolensky.times
local prefix:75 "∼" => CubeFacts.Smolensky.opp

def liftMask {n : Nat} (b : Bool) (p : Polynomial n) : Polynomial (n+1) :=
  p.map fun t => (t.1,(b,t.2))

def twined : (n : Nat) → Polynomial n × Polynomial n
  | 0 => ([],[])
  | n+1 =>
    let p:=twined n
    (liftMask true p.1 ++ liftMask false p.2,
     liftMask true p.2 ++ (liftMask false p.1 ++ [(minus,(false,full n))]))

def nearOne (n : Nat) : Polynomial n := (twined n).1++(twined n).2
def nearTwo (n : Nat) : Polynomial n := (twined n).1

def gapDegree {n : Nat} (k : Nat) (p : Polynomial n) :=
    ∀ t∈p, weight n t.2+k≤n

theorem grade_append {n k : Nat} {p q : Polynomial n} (a : gapDegree k p) (b : gapDegree k q) :
    gapDegree k (p++q) := by
  intro t h
  exact ((append_in _ _).mp h).elim (a t) (b t)

theorem grade_extend {n k : Nat} {p : Polynomial n} (a : gapDegree k p) :
    gapDegree k (liftMask true p) := by
  intro t h
  obtain ⟨s,u,rfl⟩:=in_map _ _ h
  change (weight n s.2).succ+k≤n+1
  rw [Nat.succ_add]
  exact Nat.succ_le_succ (a _ u)

theorem grade_keep {n k : Nat} {p : Polynomial n} (a : gapDegree k p) :
    gapDegree (k+1) (liftMask false p) := by
  intro t h
  obtain ⟨s,u,rfl⟩:=in_map _ _ h
  exact Nat.succ_le_succ (a _ u)

theorem grade_weaken {n a b : Nat} {p : Polynomial n} (h : a≤b) (d : gapDegree b p) :
    gapDegree a p := fun t ht => Nat.le_trans (Nat.add_le_add (Nat.le_refl _) h) (d t ht)

theorem top_weight (n : Nat) : weight n (full n)=n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem twin_degrees (n : Nat) : gapDegree 2 (twined n).1 ∧ gapDegree 1 (twined n).2 := by
  induction n with
  | zero =>
    constructor <;> intro t h <;> cases h
  | succ n ih =>
    refine ⟨grade_append (grade_extend ih.1) (grade_keep ih.2),
      grade_append (grade_extend ih.2)
       (grade_append (grade_weaken (by decide : 1≤3) (grade_keep ih.1)) ?_)⟩
    intro t h
    cases h with
    | head =>
      change weight n (full n)+1≤n+1
      rw [top_weight]; exact Nat.le_refl _
    | tail _ h => cases h

theorem minus_one_degree (n : Nat) : DegreeLE n (nearOne (n+1)) := by
  have t:=twin_degrees (n+1)
  have d:=grade_append (grade_weaken (by decide : 1≤2) t.1) t.2
  exact fun v h => Nat.le_of_succ_le_succ (d v h)

theorem minus_two_degree (n : Nat) : DegreeLE n (nearTwo (n+2)) :=
  fun v h => Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ ((twin_degrees _).1 v h))
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
open CubeFacts.Smolensky.F
local infixl:65 " ⊞ " => CubeFacts.Smolensky.plus
local infixl:70 " ⊠ " => CubeFacts.Smolensky.times
local prefix:75 "∼" => CubeFacts.Smolensky.opp

theorem extend_eval {n : Nat} (a b : Bool) (x : Cube n) (p : Polynomial n) :
    eval (n:=n+1) (b,x) (liftMask a p)=bitChar a b ⊠ eval x p := by
  induction p with
  | nil => exact (times_zero _).symm
  | cons t p ih =>
    change t.1 ⊠ (bitChar a b ⊠ character n t.2 x) ⊞ eval (n:=n+1) (b,x) (liftMask a p) =
      bitChar a b ⊠ (t.1 ⊠ character n t.2 x ⊞ eval x p)
    rw [ih,dist,prod_permute t.1]

theorem drop_eval {n : Nat} (b : Bool) (x : Cube n) (p : Polynomial n) :
    eval (n:=n+1) (b,x) (liftMask false p)=eval x p := by
  rw [extend_eval]
  cases b <;> exact one_times _

theorem drop_full {n : Nat} (b : Bool) (x : Cube n) :
    eval (n:=n+1) (b,x) [(minus,(false,full n))]=∼(parity x) := by
  change minus ⊠ (bitChar false b ⊠ parity x) ⊞ zero=_
  cases b <;> cases parity x <;> rfl

def excess {n : Nat} (x : Cube n) := parity x ⊞ ∼(eval x (twined n).1)
def shadow {n : Nat} (x : Cube n) := ∼(eval x (twined n).2)

theorem signed_product (x y : F) : ∼(x ⊠ y)=x ⊠ ∼y := by
  cases x <;> cases y <;> rfl

theorem next_excess {n : Nat} (b : Bool) (x : Cube n) :
    excess (n:=n+1) (b,x)=bitChar true b ⊠ excess x ⊞ shadow x := by
  unfold excess shadow
  change bitChar true b ⊠ parity x ⊞ ∼(eval (n:=n+1) (b,x)
    (liftMask true (twined n).1++liftMask false (twined n).2))=_
  rw [eval_append,extend_eval,drop_eval,flip_sum,signed_product,dist,pa]

theorem next_shadow {n : Nat} (b : Bool) (x : Cube n) :
    shadow (n:=n+1) (b,x)=bitChar true b ⊠ shadow x ⊞ excess x := by
  unfold excess shadow
  change ∼(eval (n:=n+1) (b,x)
    (liftMask true (twined n).2++(liftMask false (twined n).1++[(minus,(false,full n))])))=_
  rw [eval_append,eval_append,extend_eval,drop_eval,drop_full,flip_sum,signed_product,flip_sum]
  have z : ∼(∼(parity x))=parity x := by cases parity x <;> rfl
  rw [z,pc (∼(eval x _))]

theorem dependent_pair {n : Nat} (b : Bool) (x : Cube n) :
    shadow (n:=n+1) (b,x)=bitChar true b ⊠ excess (n:=n+1) (b,x) := by
  rw [next_excess,next_shadow,dist,involute_bit,pc]
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
open CubeFacts.Smolensky.F
local infixl:65 " ⊞ " => CubeFacts.Smolensky.plus
local infixl:70 " ⊠ " => CubeFacts.Smolensky.times
local prefix:75 "∼" => CubeFacts.Smolensky.opp

def fixedRow : (n : Nat) → Bool → Cube n
  | 0,_ => ()
  | n+1,b => (b,fixedRow n b)

theorem opposite_sign (a b : Bool) (x : F) (ne : a≠b) :
    bitChar true a ⊠ x ⊞ bitChar true b ⊠ x=zero := by
  cases a <;> cases b <;> first | exact False.elim (ne rfl) | cases x <;> rfl

theorem on_edge {n : Nat} (b : Bool) (x : Cube n)
    (miss : excess (n:=n+1) (b,x)≠zero) : x=fixedRow n b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    obtain ⟨c,w⟩:=x
    rw [next_excess (n:=n+1) b (c,w),dependent_pair c w] at miss
    have same : b=c := by
      rcases em' (b=c) with q|q
      · exact q
      · exact False.elim (miss (opposite_sign b c _ q))
    subst c
    have nz : excess (n:=n+1) (b,w)≠zero := by
      intro h;apply miss
      rw [h,times_zero];rfl
    exact congrArg (Prod.mk b) (ih b w nz)

theorem two_only (n : Nat) (x : Cube (n+1)) (h : eval x (nearTwo (n+1))≠parity x) :
    x∈[fixedRow (n+1) false,fixedRow (n+1) true] := by
  have bad : excess x≠zero := fun e => h ((plus_minus_solve _ _).mp e).symm
  obtain ⟨b,w⟩:=x
  have hit:=on_edge b w bad
  subst w
  cases b
  · exact .head _
  · exact .tail _ (.head _)

theorem one_only (n : Nat) (x : Cube (n+1)) (h : eval x (nearOne (n+1))≠parity x) :
    x∈[fixedRow (n+1) false] := by
  have bad : excess x ⊞ shadow x≠zero := by
    intro e
    apply h;apply Eq.symm;apply (plus_minus_solve _ _).mp
    unfold nearOne
    rw [eval_append,flip_sum,←pa]
    exact e
  obtain ⟨b,w⟩:=x
  rw [dependent_pair] at bad
  have nz : excess (n:=n+1) (b,w)≠zero := by
    intro e;apply bad;rw [e,times_zero];rfl
  have hit:=on_edge b w nz
  subst w
  cases b with
  | false => exact .head _
  | true =>
    apply False.elim;apply bad
    cases excess (n:=n+1) (true,fixedRow n true) <;> rfl
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
def exceptions {n : Nat} (p : Polynomial n) :=
  keep (fun x => !(decide (eval x p=parity x))) (points n)

theorem split_length {A : Type} (f : A → Bool) (x : List A) :
    (keep f x).length+(keep (fun t => !(f t)) x).length=x.length := by
  induction x with
  | nil => rfl
  | cons a t ih =>
    rw [keep,keep]
    cases h:f a with
    | false =>
      change (keep f t).length+((keep (fun t => !(f t)) t).length+1)=t.length+1
      exact congrArg Nat.succ ih
    | true =>
      change (keep f t).length.succ+(keep (fun t => !(f t)) t).length=t.length+1
      rw [Nat.succ_add,ih]

theorem partition_size {n : Nat} (p : Polynomial n) :
    (agreement p).length+(exceptions p).length=2^n :=
  (split_length (fun x => decide (eval x p=parity x)) (points n)).trans (points_size _)

theorem lower_misses {n d : Nat} (p : Polynomial n) (h : DegreeLE d p) :
    best n d≤(exceptions p).length :=
  leOfAddLeAddLeft (Nat.le_trans (best_agreement p h) (Nat.le_of_eq (partition_size p).symm))

theorem miss_at {n : Nat} (p : Polynomial n) (x : Cube n) (h : x∈exceptions p) :
    eval x p≠parity x := by
  intro e
  have t:=(keep_mem _ _ h).2
  change (!decide (eval x p=parity x))=true at t
  rw [decide_eq_true e] at t
  exact (by decide : (!true)≠true) t

theorem upper_misses {n : Nat} (p : Polynomial n) (s : List (Cube n))
    (h : ∀ x, eval x p≠parity x → x∈s) :
    (exceptions p).length≤s.length :=
  pigeon (distinct_keep _ (points_distinct _)) (fun x hx => h _ (miss_at p x hx))

theorem one_exact (n : Nat) : best (n+1) n=1 := by
  have e:=odd_best 0 n
  rw [odd_tail,row_initial,show 0*2+1+n=n+1 from Nat.one_add _] at e
  exact e

theorem two_exact (n : Nat) : best (n+2) n=2 := by
  have e:=even_increment 0 n
  rw [even_tail,row_initial,slice_initial,show 0*2+1+n=n+1 from Nat.one_add _] at e
  exact e.symm

theorem witness_one (n : Nat) :
    DegreeLE n (nearOne (n+1)) ∧ (exceptions (nearOne (n+1))).length=1 ∧
    ∀ p : Polynomial (n+1), DegreeLE n p → 1≤(exceptions p).length := by
  have a : ∀ p : Polynomial (n+1), DegreeLE n p → 1≤(exceptions p).length := by
    intro p hp
    exact Nat.le_trans (Nat.le_of_eq (one_exact _).symm) (lower_misses p hp)
  exact ⟨minus_one_degree _,leAntisymm (upper_misses _ _ (one_only n)) (a _ (minus_one_degree _)),a⟩

theorem witness_two (n : Nat) :
    DegreeLE n (nearTwo (n+2)) ∧ (exceptions (nearTwo (n+2))).length=2 ∧
    ∀ p : Polynomial (n+2), DegreeLE n p → 2≤(exceptions p).length := by
  have a : ∀ p : Polynomial (n+2), DegreeLE n p → 2≤(exceptions p).length := by
    intro p hp
    exact Nat.le_trans (Nat.le_of_eq (two_exact _).symm) (lower_misses p hp)
  exact ⟨minus_two_degree _,leAntisymm (upper_misses _ _ (two_only (n+1))) (a _ (minus_two_degree _)),a⟩
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
open CubeFacts.Smolensky.F
local infixl:65 " ⊞ " => CubeFacts.Smolensky.plus
local infixl:70 " ⊠ " => CubeFacts.Smolensky.times
local prefix:75 "∼" => CubeFacts.Smolensky.opp

def encode : F → U | .origin _ => 0 | .one => 1 | .minus => 2
def digit : Bool → U | false => 0 | true => 1
def fieldOf (a : U) : F := if a=0 then zero else if a=1 then one else minus
def boolOf (a : U) : Bool := decide (a=1)

theorem restore_trit (u : F) : fieldOf (encode u)=u := by cases u <;> rfl
theorem restore_bit (b : Bool) : boolOf (digit b)=b := by cases b <;> rfl
theorem encode_ok (u : F) : trit (encode u)=1 := by cases u <;> rfl
theorem digit_ok (b : Bool) : bit (digit b)=1 := by cases b <;> rfl

theorem trit_cases {s : U} (ok : s.toNat<3) : s=0 ∨ s=1 ∨ s=2 := by
  rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ ok) with h|h
  · rcases bit_cases h with h|h
    · exact .inl h
    · exact .inr (.inl h)
  · exact .inr (.inr (UInt64.toNat_inj.mp h))

theorem trit_complete (u : U) : trit u=1 ↔ encode (fieldOf u)=u := by
  constructor
  · intro h
    rcases trit_cases ((trit_ok u).mp h) with h|h|h <;> rw [h] <;> rfl
  · intro h
    rw [←h];exact encode_ok _

theorem bit_complete (u : U) : bit u=1 ↔ digit (boolOf u)=u := by
  constructor
  · intro h
    rcases bit_cases ((bit_ok u).mp h) with h|h <;> rw [h] <;> rfl
  · intro h
    rw [←h];exact digit_ok _

theorem same_encode {x y : F} (h : encode x=encode y) : x=y :=
  (restore_trit x).symm.trans ((congrArg fieldOf h).trans (restore_trit y))

theorem tri_plus (x y : F) : CubeMeter.plus (encode x) (encode y)=encode (x ⊞ y) := by
  cases x <;> cases y <;> rfl

theorem tri_times (x y : F) : CubeMeter.times (encode x) (encode y)=encode (x ⊠ y) := by
  cases x <;> cases y <;> rfl

theorem tri_opposite (x : F) : CubeMeter.opp (encode x)=encode (∼x) := by
  cases x <;> rfl

theorem tri_sign (x y : Bool) : phase (digit x) (digit y)=encode (bitChar x y) := by
  cases x <;> cases y <;> rfl

theorem tri_test (x y : F) : equal (encode x) (encode y)=digit (decide (x=y)) := by
  cases x <;> cases y <;> rfl

theorem tri_negate (x : Bool) : CubeMeter.flip (digit x)=digit (!x) := by
  cases x <;> rfl

theorem tri_valid (x y : Bool) : valid (digit x) (digit y)=digit (x&&y) := by
  cases x <;> cases y <;> rfl

theorem digit_nat (b : Bool) : (digit b).toNat=(if b then 1 else 0) := by
  cases b <;> rfl
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
open CubeFacts.Smolensky.F
local infixl:65 " ⊞ " => CubeFacts.Smolensky.plus
local infixl:70 " ⊠ " => CubeFacts.Smolensky.times
local prefix:75 "∼" => CubeFacts.Smolensky.opp

def wire : (n : Nat) → Cube n → List U
  | 0,_ => []
  | n+1,x => digit x.1::wire n x.2

def acceptWire : Nat → List U → U
  | 0,x => match x with | [] => 1 | _::_ => 0
  | n+1,x => match x with | [] => 0 | b::t => valid (bit b) (acceptWire n t)

def unwire : (n : Nat) → List U → Cube n
  | 0,_ => ()
  | n+1,x => match x with | [] => (false,unwire n []) | b::t => (boolOf b,unwire n t)

theorem wire_restore {n : Nat} (x : Cube n) : unwire n (wire n x)=x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,x⟩:=x
    change (boolOf (digit b),unwire n (wire n x))=_
    rw [restore_bit,ih]

theorem wire_valid {n : Nat} (x : Cube n) : acceptWire n (wire n x)=1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (both_ok _ _).mpr ⟨digit_ok x.1,ih x.2⟩

theorem wire_lift (n : Nat) (x : List U) : acceptWire n x=1 ↔ wire n (unwire n x)=x := by
  constructor
  · intro h
    induction n generalizing x with
    | zero =>
      cases x
      · rfl
      · exact False.elim ((by decide : (0:U)≠1) h)
    | succ n ih =>
      cases x with
      | nil => exact False.elim ((by decide : (0:U)≠1) h)
      | cons b x =>
        obtain ⟨hb,ht⟩:=(both_ok _ _).mp (show valid (bit b) (acceptWire n x)=1 from h)
        change digit (boolOf b)::wire n (unwire n x)=_
        rw [(bit_complete b).mp hb,ih x ht]
  · intro h
    rw [←h]
    exact wire_valid _

theorem wire_width {n : Nat} (x : Cube n) : (wire n x).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih x.2)

def runTerm (c : U) : List U → List U → U
  | [],_ => c
  | u::v,x => match x with
    | [] => c
    | b::w => runTerm (CubeMeter.times c (phase u b)) v w

theorem run_term_ok {n : Nat} (c : F) (u x : Cube n) :
    runTerm (encode c) (wire n u) (wire n x)=encode (c ⊠ character n u x) := by
  induction n generalizing c with
  | zero => exact congrArg encode (times_one c).symm
  | succ n ih =>
    change runTerm (CubeMeter.times (encode c) (phase (digit u.1) (digit x.1))) (wire n u.2) (wire n x.2)=_
    rw [tri_sign,tri_times,ih,ma]
    rfl

theorem run_sign_ok {n : Nat} (x : Cube n) :
    runTerm 1 (wire n (full n)) (wire n x)=encode (parity x) := by
  have t:=run_term_ok one (full n) x
  rw [one_times] at t
  exact t
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
open CubeFacts.Smolensky.F
local infixl:65 " ⊞ " => CubeFacts.Smolensky.plus
local infixl:70 " ⊠ " => CubeFacts.Smolensky.times
local prefix:75 "∼" => CubeFacts.Smolensky.opp

def dot : List Bool → List F → F
  | [],_ => zero
  | b::t,v => match v with
    | [] => zero
    | a::w => if b then a ⊞ dot t w else dot t w

def dotWord (acc : U) : List U → List U → U
  | [],_ => acc
  | b::t,v => match v with
    | [] => acc
    | a::w => dotWord (if b=1 then CubeMeter.plus acc a else acc) t w

theorem dot_word (acc : F) (s : List Bool) (v : List F) :
    dotWord (encode acc) (s.map digit) (v.map encode)=encode (acc ⊞ dot s v) := by
  induction s generalizing acc v with
  | nil => exact congrArg encode (plus_zero _).symm
  | cons b t ih =>
    cases v with
    | nil => exact congrArg encode (plus_zero _).symm
    | cons a w =>
      cases b
      · exact ih acc w
      · change dotWord (CubeMeter.plus (encode acc) (encode a)) (t.map digit) (w.map encode)=
          encode (acc ⊞ (a ⊞ dot t w))
        rw [tri_plus,ih,pa]

def missesAll (v : List F) : List (List Bool) → Bool
  | [] => true
  | s::r => decide (dot s v=zero) && missesAll v r

def acceptAny : List F → Bool
  | [] => false
  | a::v => !(decide (a=zero)) || acceptAny v

def missWord (v : List U) : List (List U) → U
  | [] => 1
  | s::r => valid (equal (dotWord 0 s v) 0) (missWord v r)

def zeroWord : List U → U
  | [] => 1
  | a::v => valid (equal a 0) (zeroWord v)

theorem sample_word (v : List F) (r : List (List Bool)) :
    missWord (v.map encode) (r.map (List.map digit))=digit (missesAll v r) := by
  induction r with
  | nil => rfl
  | cons s r ih =>
    change valid (equal (dotWord (encode zero) (s.map digit) (v.map encode)) (encode zero))
      (missWord (v.map encode) (r.map (List.map digit)))=_
    rw [dot_word,pc zero,plus_zero,tri_test,ih,tri_valid];rfl

theorem full_word (v : List F) : zeroWord (v.map encode)=digit (!acceptAny v) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change valid (equal (encode a) (encode zero)) (zeroWord (v.map encode))=_
    rw [tri_test,ih,tri_valid,acceptAny]
    cases a <;> cases acceptAny v <;> rfl

theorem inactive_dot (v : List F) (s : List Bool) (h : acceptAny v=false) :
    dot s v=zero := by
  induction v generalizing s with
  | nil => cases s <;> rfl
  | cons a t ih =>
    have e : a=zero ∧ acceptAny t=false := by
      unfold acceptAny at h
      cases a <;> cases k:acceptAny t <;> rw [k] at h <;> first | exact ⟨rfl,rfl⟩ | cases h
    obtain ⟨rfl,ht⟩:=e
    cases s with
    | nil => rfl
    | cons b r =>
      have q:=ih r ht
      cases b <;> exact q

theorem no_false_signal (v : List F) (s : List (List Bool)) (h : acceptAny v=false) :
    missWord (v.map encode) (s.map (List.map digit))=1 := by
  rw [sample_word]
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [missesAll,inactive_dot _ _ h]
    exact ih
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
open CubeFacts.Smolensky.F
local infixl:65 " ⊞ " => CubeFacts.Smolensky.plus
local infixl:70 " ⊠ " => CubeFacts.Smolensky.times
local prefix:75 "∼" => CubeFacts.Smolensky.opp

def maskSpace : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (maskSpace n).map (false::·) ++ (maskSpace n).map (true::·)

theorem mask_count (n : Nat) : (maskSpace n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [maskSpace,join_len,map_len,map_len,ih,Nat.pow_succ,Nat.mul_comm,twoMul]

def hitCount {A : Type} (f : A → Bool) : List A → Nat
  | [] => 0
  | a::s => (if f a then 1 else 0)+hitCount f s

theorem hit_join {A : Type} (f : A → Bool) (x y : List A) :
    hitCount f (x++y)=hitCount f x+hitCount f y := by
  induction x with
  | nil => exact (Nat.zero_add _).symm
  | cons a t ih => exact (congrArg (fun u => (if f a then 1 else 0)+u) ih).trans (Nat.add_assoc _ _ _).symm

theorem hit_image {A B : Type} (f : A → Bool) (g : B → Bool) (i : A → B)
    (test : ∀ a, f a=g (i a)) (s : List A) :
    hitCount g (s.map i)=hitCount f s := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    change (if g (i a) then 1 else 0)+hitCount g (t.map i)=_
    rw [←test,ih]
    rfl

theorem twin_hits {A : Type} (f g : A → Bool)
    (one : ∀ a, (if f a then 1 else 0)+(if g a then 1 else 0)≤1) (s : List A) :
    hitCount f s+hitCount g s≤s.length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons a s ih =>
    rw [hitCount,hitCount,Nat.add_assoc,Nat.add_left_comm (hitCount f s),←Nat.add_assoc]
    have h:=Nat.add_le_add (one a) ih
    rw [Nat.one_add] at h
    exact h

def testZero (v : List F) (s : List Bool) := decide (dot s v=zero)
def testShift (a : F) (v : List F) (s : List Bool) := decide (a ⊞ dot s v=zero)

theorem pivot_misses (a : F) (v : List F) (h : a≠zero) (r : List (List Bool)) :
    hitCount (testZero v) r+hitCount (testShift a v) r≤r.length := by
  apply twin_hits
  intro s
  unfold testZero testShift
  cases a <;> cases dot s v <;> first | exact False.elim (h rfl) | exact Nat.le_refl 1 | exact Nat.zero_le _

def vanishCount (v : List F) := hitCount (testZero v) (maskSpace v.length)

theorem add_coordinate (a : F) (v : List F) : vanishCount (a::v)=
    vanishCount v+hitCount (testShift a v) (maskSpace v.length) := by
  change hitCount (testZero (a::v)) (maskSpace (v.length+1))=_
  rw [maskSpace,hit_join,
    hit_image (testZero v) (testZero (a::v)) (false::·) (fun _ => rfl),
    hit_image (testShift a v) (testZero (a::v)) (true::·) (fun _ => rfl)]
  rfl

theorem half_trials (v : List F) (live : acceptAny v=true) :
    2*vanishCount v≤2^v.length := by
  induction v with
  | nil => cases live
  | cons a v ih =>
    rw [add_coordinate]
    change 2*_≤2^(v.length+1)
    rw [Nat.pow_succ,Nat.mul_comm _ 2]
    apply mulLeMulLeft
    rcases em' (a=zero) with q|q
    · subst a
      have h:=ih live
      rw [twoMul] at h
      exact h
    · have h:=pivot_misses a v q (maskSpace v.length)
      rw [mask_count] at h
      exact h
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
open CubeFacts.Smolensky.F
local infixl:65 " ⊞ " => CubeFacts.Smolensky.plus
local infixl:70 " ⊠ " => CubeFacts.Smolensky.times
local prefix:75 "∼" => CubeFacts.Smolensky.opp

def cart {A : Type} (tails : List (List A)) : List A → List (List A)
  | [] => []
  | a::r => tails.map (a::·) ++ cart tails r

def independent {A : Type} (base : List A) : Nat → List (List A)
  | 0 => [[]]
  | t+1 => cart (independent base t) base

theorem cart_size {A : Type} (r : List (List A)) (s : List A) :
    (cart r s).length=r.length*s.length := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    rw [cart,join_len,map_len,ih,Nat.add_comm]
    exact (Nat.mul_succ _ _).symm

theorem trial_size (n t : Nat) :
    (independent (maskSpace n) t).length=(2^n)^t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [independent,cart_size,ih,mask_count,Nat.pow_succ]

theorem hit_chain {A : Type} (d : Bool) (f : A → Bool) (s : List A) :
    hitCount (fun a => d && f a) s=hitCount f s*(if d then 1 else 0) := by
  cases d
  · rw [ifNeg (by decide : ¬ false=true),Nat.mul_zero]
    induction s with
    | nil => rfl
    | cons a t ih =>
      change 0+hitCount (fun a => false && f a) t=_
      rw [ih]
  · rw [ifPos (show true=true from rfl),Nat.mul_one];rfl

theorem count_cons {A : Type} (f : A → Bool) (x : A) (s : List A) :
    hitCount f (x::s)=(if f x then 1 else 0)+hitCount f s := rfl

theorem hits_cart (v : List F) (tails : List (List (List Bool))) (s : List (List Bool)) :
    hitCount (missesAll v) (cart tails s)=hitCount (missesAll v) tails*hitCount (testZero v) s := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    rw [cart,hit_join,ih,count_cons (testZero v),Nat.mul_add]
    have h:=hit_image (fun b => testZero v a && missesAll v b) (missesAll v) (a::·) (fun _ => rfl) tails
    rw [h,hit_chain]

def fails (v : List F) (masks : List (List Bool)) :=
  boolOf (missWord (v.map encode) (masks.map (List.map digit)))

theorem all_trials (v : List F) (t : Nat) :
    hitCount (missesAll v) (independent (maskSpace v.length) t)=(vanishCount v)^t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [independent,hits_cart,ih,Nat.pow_succ];rfl

theorem physical_trials (v : List F) (s : List (List (List Bool))) :
    hitCount (fails v) s=hitCount (missesAll v) s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have h : fails v a=missesAll v a := by rw [fails,sample_word,restore_bit]
    rw [count_cons,count_cons (missesAll v),h,ih]

theorem trial_rate (v : List F) (t : Nat) (live : acceptAny v=true) :
    let rows:=independent (maskSpace v.length) t
    2^t*hitCount (fails v) rows≤rows.length := by
  dsimp only
  rw [physical_trials,all_trials,trial_size]
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [Nat.pow_succ 2 t,Nat.pow_succ (vanishCount v),Nat.pow_succ (2^v.length)]
    rw [mulAssoc,mulLeftComm 2,←mulAssoc]
    exact Nat.le_trans (mulLeMulRight _ ih) (mulLeMulLeft _ (half_trials v live))

theorem biased_test_exceeds_half :
    let r:=[[ [false], [false] ], [ [false], [false] ]]
    r.length<2*hitCount (fails [one]) r := by decide

theorem correlation_breaks_rate :
    let r:=[[ [false], [false] ], [ [true], [true] ]]
    r.length<2^2*hitCount (fails [one]) r := by decide

theorem fair_singleton_tight (t : Nat) :
    let r:=independent (maskSpace 1) t
    2^t*hitCount (fails [one]) r=r.length := by
  dsimp only
  rw [physical_trials]
  have h:=all_trials [one] t
  change hitCount (missesAll [one]) (independent (maskSpace 1) t)=1^t at h
  rw [h,trial_size,Nat.one_pow,Nat.mul_one]
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
open CubeFacts.Smolensky.F
local infixl:65 " ⊞ " => CubeFacts.Smolensky.plus
local infixl:70 " ⊠ " => CubeFacts.Smolensky.times
local prefix:75 "∼" => CubeFacts.Smolensky.opp

abbrev Sheet := List (U × List U)

def record {n : Nat} (p : Polynomial n) : Sheet :=
  p.map fun t => (encode t.1,wire n t.2)

def restore (n : Nat) (p : Sheet) : Polynomial n :=
  p.map fun t => (fieldOf t.1,unwire n t.2)

def acceptSheet (n : Nat) : Sheet → U
  | [] => 1
  | (a,u)::p => valid (valid (trit a) (acceptWire n u)) (acceptSheet n p)

theorem sheet_restore {n : Nat} (p : Polynomial n) : restore n (record p)=p := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨c,u⟩:=a
    change (fieldOf (encode c),unwire n (wire n u))::restore n (record t)=_
    rw [restore_trit,wire_restore,ih]

theorem sheet_valid {n : Nat} (p : Polynomial n) : acceptSheet n (record p)=1 := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    exact (both_ok _ _).mpr ⟨(both_ok _ _).mpr ⟨encode_ok _,wire_valid _⟩,ih⟩

theorem sheet_iff (n : Nat) (p : Sheet) :
    acceptSheet n p=1 ↔ record (restore n p)=p := by
  constructor
  · intro h
    induction p with
    | nil => rfl
    | cons a t ih =>
      obtain ⟨c,u⟩:=a
      rw [acceptSheet] at h
      obtain ⟨pair,tail⟩:=(both_ok _ _).mp h
      obtain ⟨hc,hu⟩:=(both_ok _ _).mp pair
      change (encode (fieldOf c),wire n (unwire n u))::record (restore n t)=_
      rw [(trit_complete c).mp hc,(wire_lift n u).mp hu,ih tail]
  · intro h
    rw [←h]
    exact sheet_valid _

def reading (x : List U) (v : U) : Sheet → U
  | [] => v
  | (c,m)::t => reading x (CubeMeter.plus v (runTerm c m x)) t

theorem scan_sheet {n : Nat} (x : Cube n) (p : Polynomial n) (a : F) :
    reading (wire n x) (encode a) (record p)=encode (a ⊞ eval x p) := by
  induction p generalizing a with
  | nil => exact congrArg encode (plus_zero _).symm
  | cons h t ih =>
    obtain ⟨c,m⟩:=h
    change reading (wire n x)
      (CubeMeter.plus (encode a) (runTerm (encode c) (wire n m) (wire n x))) (record t)=
      encode (a ⊞ (c ⊠ character n m x ⊞ eval x t))
    rw [run_term_ok,tri_plus,ih,pa]

theorem word_eval {n : Nat} (x : Cube n) (p : Polynomial n) :
    reading (wire n x) 0 (record p)=encode (eval x p) :=
  scan_sheet x p zero

def signal (n : Nat) (p : Sheet) (x : List U) :=
  equal (reading x 0 p) (runTerm 1 (wire n (full n)) x)

theorem signal_meaning {n : Nat} (x : Cube n) (p : Polynomial n) :
    signal n (record p) (wire n x)=digit (decide (eval x p=parity x)) := by
  rw [signal,word_eval,run_sign_ok,tri_test]

theorem signal_at {n : Nat} (p : Sheet) (x : List U)
    (hp : acceptSheet n p=1) (hx : acceptWire n x=1) :
    signal n p x=digit (decide (eval (unwire n x) (restore n p)=parity (unwire n x))) := by
  have h:=signal_meaning (unwire n x) (restore n p)
  rw [(sheet_iff _ _).mp hp,(wire_lift _ _).mp hx] at h
  exact h
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
def zeroCount : Count := ⟨0,1⟩
def oneCount : Count := ⟨1,1⟩
def bitCount (x : U) : Count := ⟨x,1⟩

theorem plain_count (v : U) : reports (bitCount v) v.toNat :=
  ⟨(modOfLt (UInt64.toNat_lt _)).symm,⟨fun _ => UInt64.toNat_lt _, fun _ => rfl⟩⟩
theorem zero_report : reports zeroCount 0 := plain_count 0
theorem one_report : reports oneCount 1 := plain_count 1

def sumBits : List U → Count
  | [] => zeroCount
  | u::v => addCount (bitCount u) (sumBits v)

theorem weight_read {n : Nat} (x : Cube n) : reports (sumBits (wire n x)) (weight n x) := by
  induction n with
  | zero => exact zero_report
  | succ n ih =>
    obtain ⟨b,t⟩:=x
    have h:=combine_count (plain_count (digit b)) (ih t)
    rw [Nat.add_comm] at h
    cases b <;> exact h

theorem larger_ceiling (v w : U) (t : Nat) :
    (larger v w).toNat≤t ↔ v.toNat≤t ∧ w.toNat≤t := by
  unfold larger
  split
  · rename_i h
    exact ⟨fun b => ⟨Nat.le_trans (Nat.le_of_lt h) b,b⟩,fun p => p.2⟩
  · rename_i h
    exact ⟨fun b => ⟨b,Nat.le_trans (leOfNotLt h) b⟩,fun p => p.1⟩

def takeMax (a b : Count) : Count :=
  ⟨larger a.low b.low,valid a.ok b.ok⟩

def capped (d a : U) := CubeMeter.flip (first d a)
def within (d : U) (a : Count) := valid a.ok (capped d a.low)

theorem capped_iff (d a : U) : capped d a=1 ↔ a.toNat≤d.toNat := by
  unfold capped first
  split
  · rename_i h
    exact ⟨fun h1 => False.elim ((by decide : CubeMeter.flip 1≠1) h1),
      fun u => False.elim (notLeOfLt h u)⟩
  · rename_i h
    exact ⟨fun _ => leOfNotLt h, fun _ => rfl⟩

theorem limit_iff (d : U) {a : Count} {k : Nat} (h : reports a k) :
    within d a=1 ↔ k≤d.toNat := by
  constructor
  · intro test
    obtain ⟨ok,u⟩:=(both_ok _ _).mp test
    exact Nat.le_trans (Nat.le_of_eq (read_count h (h.2.mp ok)).symm) ((capped_iff _ _).mp u)
  · intro test
    have v:=Nat.lt_of_le_of_lt test (UInt64.toNat_lt d)
    refine (both_ok _ _).mpr ⟨h.2.mpr v,(capped_iff _ _).mpr ?_⟩
    rw [read_count h v];exact test

theorem maximum_iff (d : U) (a b : Count) :
    within d (takeMax a b)=1 ↔ within d a=1 ∧ within d b=1 := by
  constructor
  · intro h
    obtain ⟨ok,lo⟩:=(both_ok _ _).mp h
    obtain ⟨u,v⟩:=(both_ok _ _).mp ok
    obtain ⟨oa,ob⟩:=(larger_ceiling _ _ _).mp ((capped_iff _ _).mp lo)
    exact ⟨(both_ok _ _).mpr ⟨u,(capped_iff _ _).mpr oa⟩,(both_ok _ _).mpr ⟨v,(capped_iff _ _).mpr ob⟩⟩
  · rintro ⟨l,r⟩
    obtain ⟨a1,a2⟩:=(both_ok _ _).mp l
    obtain ⟨b1,b2⟩:=(both_ok _ _).mp r
    exact (both_ok _ _).mpr ⟨(both_ok _ _).mpr ⟨a1,b1⟩,
      (capped_iff _ _).mpr ((larger_ceiling _ _ _).mpr ⟨(capped_iff _ _).mp a2,(capped_iff _ _).mp b2⟩)⟩

def maxGrade (acc : Count) : Sheet → Count
  | [] => acc
  | t::p => maxGrade (takeMax acc (sumBits t.2)) p

theorem scan_degree {n : Nat} (p : Polynomial n) (d : U) (acc : Count) :
    within d (maxGrade acc (record p))=1 ↔ within d acc=1 ∧ DegreeLE d.toNat p := by
  induction p generalizing acc with
  | nil => exact ⟨fun h => ⟨h,fun _ e => by cases e⟩,fun h => h.1⟩
  | cons a t ih =>
    change within d (maxGrade (takeMax acc (sumBits (wire n a.2))) (record t))=1 ↔ _
    constructor
    · intro h
      obtain ⟨x,y⟩:=(ih _).mp h
      obtain ⟨ha,hb⟩:=(maximum_iff _ _ _).mp x
      refine ⟨ha,?_⟩
      intro b e
      cases e with
      | head => exact (limit_iff d (weight_read a.2)).mp hb
      | tail _ h => exact y _ h
    · rintro ⟨ha,hp⟩
      exact (ih _).mpr ⟨(maximum_iff _ _ _).mpr ⟨ha,(limit_iff d (weight_read a.2)).mpr (hp _ (.head _))⟩,
        fun _ h => hp _ (.tail _ h)⟩
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
def approved (n : Nat) (d : U) (sheet : Sheet) :=
  valid (acceptSheet n sheet) (within d (maxGrade zeroCount sheet))

theorem approved_canonical {n : Nat} (d : U) (p : Polynomial n) :
    approved n d (record p)=1 ↔ DegreeLE d.toNat p :=
  ⟨fun h => ((scan_degree p d zeroCount).mp ((both_ok _ _).mp h).2).2,
   fun h => (both_ok _ _).mpr ⟨sheet_valid p,(scan_degree p d zeroCount).mpr
    ⟨(limit_iff d zero_report).mpr (Nat.zero_le _),h⟩⟩⟩

theorem approved_iff (n : Nat) (d : U) (p : Sheet) :
    approved n d p=1 ↔ record (restore n p)=p ∧ DegreeLE d.toNat (restore n p) := by
  constructor
  · intro h
    have e:=(sheet_iff n p).mp ((both_ok _ _).mp h).1
    refine ⟨e,(approved_canonical d _).mp ?_⟩
    rw [e];exact h
  · rintro ⟨e,h⟩
    have t:=(approved_canonical d _).mpr h
    rw [e] at t
    exact t

theorem certified_sheet (n : Nat) (d : U) (p : Sheet) :
    approved n d p=1 ↔ ∃ q : Polynomial n, p=record q ∧ DegreeLE d.toNat q :=
  ⟨fun h => ⟨_,((approved_iff n d p).mp h).1.symm,((approved_iff n d p).mp h).2⟩,
   by rintro ⟨q,rfl,h⟩;exact (approved_canonical _ _).mpr h⟩

theorem hit_report {A : Type} (f : A → Bool) (x : List A) :
    reports (sumBits (x.map (fun a => digit (f a)))) (keep f x).length := by
  induction x with
  | nil => exact zero_report
  | cons a t ih =>
    have h:=combine_count (plain_count (digit (f a))) ih
    rw [Nat.add_comm] at h
    change reports (addCount (bitCount (digit (f a))) (sumBits (t.map (fun b => digit (f b))))) _
    rw [keep]
    cases e:f a <;> rw [e] at h <;> exact h

def wordRows (n : Nat) := (points n).map (wire n)
def lossWords (n : Nat) (p : Sheet) :=
  (wordRows n).map (fun x => CubeMeter.flip (signal n p x))
def errorsRead (n : Nat) (p : Sheet) := sumBits (lossWords n p)

theorem loss_vector {n : Nat} (p : Polynomial n) (x : List (Cube n)) :
    (x.map (wire n)).map (fun z => CubeMeter.flip (signal n (record p) z))=
    x.map (fun z => digit (!decide (eval z p=parity z))) := by
  induction x with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,signal_meaning,tri_negate,ih]

theorem loss_complete {n : Nat} (p : Polynomial n) :
    reports (errorsRead n (record p)) (exceptions p).length := by
  rw [errorsRead,lossWords,wordRows,loss_vector]
  exact hit_report _ _

theorem loss_guard {n : Nat} (d : U) (p : Sheet) (h : approved n d p=1) :
    best n d.toNat≤(exceptions (restore n p)).length ∧
    reports (errorsRead n p) (exceptions (restore n p)).length := by
  obtain ⟨e,g⟩:=(approved_iff n d p).mp h
  have t:=loss_complete (restore n p)
  rw [e] at t
  exact ⟨lower_misses _ g,t⟩
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
theorem difference_test (x y z : U) :
    y<z ∧ x<z-y ↔ x.toNat+y.toNat<z.toNat := by
  constructor
  · rintro ⟨h,u⟩
    change y.toNat<z.toNat at h
    change x.toNat<(z-y).toNat at u
    rw [word_diff (Nat.le_of_lt h)] at u
    have t:=Nat.add_lt_add_right u y.toNat
    rw [subAddCancel _ _ (Nat.le_of_lt h)] at t
    exact t
  · intro h
    have u:=Nat.lt_of_le_of_lt (leAddLeft y.toNat x.toNat) h
    refine ⟨u,?_⟩
    change x.toNat<(z-y).toNat
    rw [word_diff (Nat.le_of_lt u)]
    apply ltOfAddLtAddRight (c:=y.toNat)
    rw [subAddCancel _ _ (Nat.le_of_lt u)]
    exact h

theorem nested_test (p : Prop) [Decidable p] (x : U) :
    (if p then x else 0)=1 ↔ p ∧ x=1 := by
  constructor
  · intro h
    rcases em' p with hp|hp
    · rw [ifPos hp] at h;exact ⟨hp,h⟩
    rw [ifNeg hp] at h;exact False.elim ((by decide : (0:U)≠1) h)
  · rintro ⟨hp,h⟩;rw [ifPos hp];exact h

theorem sieve_test (n d k : U) :
    sieve n d k=1 ↔ k.toNat+k.toNat+d.toNat<n.toNat := by
  unfold sieve
  constructor
  · intro h
    obtain ⟨u,q⟩:=(nested_test _ _).mp h
    obtain ⟨v,w⟩:=(nested_test _ _).mp q
    change d.toNat<n.toNat at u
    have p:=(difference_test k k (n-d)).mp ⟨v,(one_iff _).mp w⟩
    have t:=Nat.add_lt_add_right p d.toNat
    rw [word_diff (Nat.le_of_lt u),subAddCancel _ _ (Nat.le_of_lt u)] at t
    exact t
  · intro h
    have u:=Nat.lt_of_le_of_lt (leAddLeft _ _) h
    have p : k.toNat+k.toNat<(n-d).toNat := by
      rw [word_diff (Nat.le_of_lt u)]
      apply ltOfAddLtAddRight (c:=d.toNat)
      rw [subAddCancel _ _ (Nat.le_of_lt u)]
      exact h
    obtain ⟨a,b⟩:=(difference_test k k _).mpr p
    exact (nested_test _ _).mpr ⟨u,(nested_test _ _).mpr ⟨a,(one_iff _).mpr b⟩⟩

theorem threshold (n d k : Nat) (h : d<n) :
    k+k+d<n ↔ k≤(n-d-1)/2 := by
  have eq:=gap_split h
  have u : k+k+d+1=(k+k+1)+d := Nat.add_right_comm _ _ _
  constructor
  · intro hc
    have v : k+k+1+d≤n-d-1+1+d :=
      Nat.le_trans (Nat.le_of_eq u.symm) (Nat.le_trans hc (Nat.le_of_eq eq))
    apply (floor_bounded (by decide : 0<2)).mpr
    rw [Nat.mul_comm,twoMul]
    exact Nat.le_of_succ_le_succ (leOfAddLeAddRight v)
  · intro hc
    have v:=(floor_bounded (by decide : 0<2)).mp hc
    rw [Nat.mul_comm,twoMul] at v
    exact Nat.le_trans (Nat.le_of_eq u)
      (Nat.le_trans (Nat.add_le_add (Nat.succ_le_succ v) (Nat.le_refl d)) (Nat.le_of_eq eq.symm))
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
abbrev radix := UInt64.size

def column (x y c : U) : U × U :=
  (sum (sum x y) c,sum (carry x y) (carry (sum x y) c))

theorem column_law (x y c : U) (small : c.toNat≤1) :
    (column x y c).2.toNat≤1 ∧
    (column x y c).1.toNat+radix*(column x y c).2.toNat=x.toNat+y.toNat+c.toNat := by
  change (sum (carry x y) (carry (sum x y) c)).toNat≤1 ∧
    (sum (sum x y) c).toNat+UInt64.size*(sum (carry x y) (carry (sum x y) c)).toNat=_
  rcases Nat.lt_or_ge (x.toNat+y.toNat) UInt64.size with h|h
  · obtain ⟨eq,a⟩:=signal_clean h
    rw [a,←eq]
    rcases Nat.lt_or_ge ((sum x y).toNat+c.toNat) UInt64.size with g|g
    · obtain ⟨e,b⟩:=signal_clean g
      rw [e,b];exact ⟨by decide,rfl⟩
    · obtain ⟨e,b⟩:=signal_lost g
      rw [b,←e,show (sum 0 1).toNat=1 from rfl,Nat.mul_one,Nat.add_comm]
      exact ⟨Nat.le_refl _,rfl⟩
  · obtain ⟨e,a⟩:=signal_lost h
    have low : (sum x y).toNat+1≤x.toNat := by
      have v : UInt64.size+(sum x y).toNat<UInt64.size+x.toNat := by
        rw [e,Nat.add_comm]
        exact Nat.add_lt_add_right (UInt64.toNat_lt y) _
      exact ltOfAddLtAddLeft v
    have cap:=Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add (Nat.le_refl _) small) low)
      (UInt64.toNat_lt x)
    obtain ⟨e2,b⟩:=signal_clean cap
    rw [a,b,e2,←e,show (sum 1 0).toNat=1 from rfl,Nat.mul_one,Nat.add_comm,Nat.add_assoc]
    exact ⟨Nat.le_refl _,rfl⟩

def number : List U → Nat
  | [] => 0
  | x::xs => x.toNat+radix*number xs

def digitAdd (c : U) : List U → List U → List U × U
  | [],_ => ([],c)
  | x::xs,y => match y with
    | [] => ([],c)
    | b::t =>
      let w:=column x b c
      let z:=digitAdd w.2 xs t
      (w.1::z.1,z.2)

theorem number_space (x : List U) : number x<radix^x.length := by
  induction x with
  | nil => exact Nat.succ_pos _
  | cons a t ih =>
    change a.toNat+radix*number t<radix^(t.length+1)
    rw [Nat.pow_succ,Nat.mul_comm _ radix]
    apply Nat.lt_of_lt_of_le _ (mulLeMulLeft radix ih)
    rw [Nat.mul_succ,Nat.add_comm (_*_) radix]
    exact Nat.add_lt_add_right (UInt64.toNat_lt a) _

theorem digits_width (x y : List U) (c : U) (w : x.length=y.length) :
    (digitAdd c x y).1.length=x.length := by
  induction x generalizing y c with
  | nil => rfl
  | cons a t ih =>
    cases y with
    | nil => cases w
    | cons b r => exact congrArg Nat.succ (ih r (column a b c).2 (Nat.succ.inj w))

theorem number_coupling (x y c p q z r t a k : Nat)
    (col : z+radix*r=x+y+c) (tail : t+radix^k*a=p+q+r) :
    z+radix*t+radix^(k+1)*a=x+radix*p+(y+radix*q)+c := by
  rw [Nat.pow_succ,Nat.mul_comm (radix^k),mulAssoc,Nat.add_assoc,←Nat.mul_add,tail,Nat.mul_add,
    Nat.add_left_comm z]
  rw [col,Nat.mul_add]
  simp only [-eq_self,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] <;> rfl

theorem digits_exact (x y : List U) (c : U) (w : x.length=y.length) (h : c.toNat≤1) :
    (digitAdd c x y).2.toNat≤1 ∧
    number (digitAdd c x y).1+radix^x.length*(digitAdd c x y).2.toNat=
      number x+number y+c.toNat := by
  induction x generalizing y c with
  | nil =>
    cases y with
    | nil =>
      change c.toNat≤1 ∧ 0+1*c.toNat=0+0+c.toNat
      rw [Nat.one_mul];exact ⟨h,rfl⟩
    | cons => cases w
  | cons a t ih =>
    cases y with
    | nil => cases w
    | cons b r =>
      have u:=column_law a b c h
      have v:=ih r _ (Nat.succ.inj w) u.1
      exact ⟨v.1,number_coupling _ _ _ _ _ _ _ _ _ _ u.2 v.2⟩

theorem carry_complete (x y : List U) (c : U) (w : x.length=y.length) (h : c.toNat≤1) :
    (digitAdd c x y).2=0 ↔ number x+number y+c.toNat<radix^x.length := by
  obtain ⟨small,eqn⟩:=digits_exact x y c w h
  have room:=number_space (digitAdd c x y).1
  rw [digits_width _ _ _ w] at room
  rw [←eqn]
  constructor
  · intro z;rw [z];exact room
  · intro v
    rcases bit_cases (Nat.succ_le_succ small) with z|z
    · exact z
    rw [z,show (1:U).toNat=1 from rfl,Nat.mul_one] at v
    exact False.elim (notLeOfLt v (leAddLeft _ _))

theorem modular_digits (x y : List U) (c : U) (w : x.length=y.length) (h : c.toNat≤1) :
    number (digitAdd c x y).1=(number x+number y+c.toNat)%(radix^x.length) := by
  have room:=number_space (digitAdd c x y).1
  rw [digits_width _ _ _ w] at room
  apply Eq.symm;apply modOfDecomp (q:=(digitAdd c x y).2.toNat) room
  rw [Nat.mul_comm,Nat.add_comm (_*_)]
  exact (digits_exact _ _ _ w h).2.symm
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
def advance (row : Nat → Count) : Nat → Count
  | 0 => oneCount
  | k+1 => addCount (row (k+1)) (row k)

def pascal : Nat → Nat → Count
  | 0 => fun _ => oneCount
  | n+1 => advance (pascal n)

theorem advance_read {n : Nat} {row : Nat → Count} (h : ∀ i, reports (row i) (binSum n i)) (k : Nat) :
    reports (advance row k) (binSum (n+1) k) := by
  cases k
  · exact one_report
  · exact combine_count (h _) (h _)

theorem pascal_read (n k : Nat) : reports (pascal n k) (binSum n k) := by
  induction n generalizing k with
  | zero => exact one_report
  | succ n ih => exact advance_read ih k

def lastIndex (n d : U) : Nat → Option Nat
  | 0 => none
  | k+1 => if sieve n d (UInt64.ofNat k)=1 then some k else lastIndex n d k

theorem test_cell (n d : U) (k : Nat) (w : k<radix) :
    sieve n d (UInt64.ofNat k)=1 ↔ k+k+d.toNat<n.toNat := by
  have t:=sieve_test n d (UInt64.ofNat k)
  rw [word_read w] at t
  exact t

theorem last_absent (n d : U) (k : Nat) (h : n.toNat≤d.toNat) :
    lastIndex n d k=none := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [lastIndex,ifNeg]
    · exact ih
    intro e
    have u:=(sieve_test _ _ _).mp e
    exact notLeOfLt u (Nat.le_trans h (leAddLeft _ _))

theorem last_present (n d : U) (j k : Nat) (hs : d.toNat<n.toNat)
    (hj : j=(n.toNat-d.toNat-1)/2) (hk : j<k) (fit : k≤radix) :
    lastIndex n d k=some j := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero _ hk)
  | succ k ih =>
    have t:=test_cell n d k fit
    rw [lastIndex]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hk) with a|a
    · have off : ¬ sieve n d (UInt64.ofNat k)=1 := by
        intro e
        have u:=(threshold _ _ k hs).mp (t.mp e)
        rw [←hj] at u
        exact notLeOfLt a u
      rw [ifNeg off]
      exact ih a (Nat.le_trans (Nat.le_succ _) fit)
    · rw [ifPos (t.mpr ((threshold _ _ k hs).mpr (Nat.le_of_eq (a.symm.trans hj)))),a]

def partialWord (n d : U) (k : Nat) :=
  match lastIndex n d k with
  | none => zeroCount
  | some i => pascal n.toNat i

theorem cut_row (n d : U) (k : Nat) (cover : n.toNat≤k+k) (fit : k≤radix) :
    reports (partialWord n d k) (lowerTail n.toNat d.toNat) := by
  unfold partialWord
  rcases Nat.lt_or_ge d.toNat n.toNat with h|h
  · have u : (n.toNat-d.toNat-1)/2<k := by
      apply ltOfNotLe;intro z
      exact notLeOfLt (step_bound h) (Nat.le_trans cover (Nat.add_le_add z z))
    rw [last_present n d _ k h rfl u fit,lowerTail,ifPos h]
    exact pascal_read _ _
  · rw [last_absent _ _ _ h,no_tail h]
    exact zero_report
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
theorem power_small {n : Nat} (h : n<64) : 2^n<radix := by
  have t : n≤63 := Nat.le_of_succ_le_succ h
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0<2) t) (by decide)

theorem partial_capped (n k : Nat) : binSum n k≤2^n := by
  rcases Nat.lt_or_ge k n with h|h
  · have t:=partial_inc n (Nat.le_of_lt h)
    rw [capped_sum n n (Nat.le_refl _)] at t
    exact t
  · exact Nat.le_of_eq (capped_sum n k h)

theorem table_capacity {n k : Nat} (hn : n≤64) (hk : k<32) :
    binSum n k<radix := by
  rcases Nat.lt_or_eq_of_le hn with h|h
  · exact Nat.lt_of_le_of_lt (partial_capped n k) (power_small h)
  · subst n
    have e:=Nat.le_of_succ_le_succ (show k+1≤31+1 from hk)
    have t : k+k<64 := Nat.lt_of_le_of_lt (Nat.add_le_add e e) (by decide)
    have q : 2*binSum 64 k≤2*2^63 := bin_half t
    exact Nat.lt_of_le_of_lt (leOfMulLeMulLeft (by decide) q) (by decide)

theorem table_exact {n k : Nat} (hn : n≤64) (hk : k<32) :
    (pascal n k).ok=1 ∧ (pascal n k).low.toNat=binSum n k :=
  ⟨(pascal_read _ _).2.mpr (table_capacity hn hk),
   read_count (pascal_read _ _) (table_capacity hn hk)⟩

theorem larger_value (x y : U) : (larger x y).toNat=high x.toNat y.toNat := by
  unfold larger high
  rcases em' (x<y) with h|h
  · rw [ifPos h,ifPos (show x.toNat<y.toNat from h)]
  · rw [ifNeg h,ifNeg (show ¬x.toNat<y.toNat from h)]

theorem maximum_read (x y : Count) {s t : Nat} (a : reports x s) (b : reports y t)
    (room : high s t<radix) :
    (takeMax x y).ok=1 ∧ (takeMax x y).low.toNat=high s t := by
  have r:=Nat.lt_of_le_of_lt (high_first s t) room
  have q:=Nat.lt_of_le_of_lt (high_second s t) room
  refine ⟨(both_ok _ _).mpr ⟨a.2.mpr r,b.2.mpr q⟩,?_⟩
  change (larger x.low y.low).toNat=_
  rw [larger_value,read_count a r,read_count b q]

def preceding (n : U) := if n<1 then 0 else n-1

theorem previous_value (n : U) :
    (preceding n).toNat=n.toNat-1 := by
  unfold preceding
  split
  · rename_i h
    change n.toNat<1 at h
    rw [leAntisymm (Nat.le_of_succ_le_succ h) (Nat.zero_le _)]
    rfl
  · rename_i h
    exact word_diff (s:=n) (r:=1) (leOfNotLt h)

def meter (n d : U) :=
  let v:=partialWord (preceding n) d 32
  takeMax (partialWord n d 32) (addCount v v)

theorem meter_value (n d : U) (cap : n.toNat≤64) :
    (meter n d).ok=1 ∧ (meter n d).low.toNat=best n.toNat d.toNat := by
  have p : (preceding n).toNat≤64 := by
    rw [previous_value];exact Nat.le_trans (Nat.sub_le _ _) cap
  have a:=cut_row n d 32 cap (by decide)
  have b:=cut_row (preceding n) d 32 p (by decide)
  rw [previous_value] at b
  have e:=combine_count b b
  rw [←twoMul] at e
  exact maximum_read _ _ a e (word_ceiling cap)
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
def powers : Nat → Count
  | 0 => oneCount
  | n+1 => addCount (powers n) (powers n)

theorem power_report (n : Nat) : reports (powers n) (2^n) := by
  induction n with
  | zero => exact one_report
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_comm,twoMul]
    exact combine_count ih ih

theorem end_low : (powers 64).low.toNat=0 :=
  (power_report _).1.trans (modOfDecomp (q:=1) (by decide : 0<radix) (by decide))

theorem best_space (n d : Nat) : best n d≤2^n := by
  have t:=best_half n d
  rw [twoMul] at t
  exact Nat.le_trans (leAddRight _ _) t

theorem diff_limit {b : Nat} (h : b≤radix) :
    radix-b<radix ↔ 0<b := by
  constructor
  · intro a
    apply posOfNeZero;intro e
    rw [e] at a
    exact Nat.lt_irrefl _ a
  · intro a
    have q:=Nat.lt_add_of_pos_right (n:=radix-b) a
    exact Nat.lt_of_lt_of_le q (Nat.le_of_eq (subAddCancel _ _ h))

theorem wrap_difference (x y : U) (hx : x.toNat=0) :
    (x-y).toNat=(radix-y.toNat)%radix := by
  change (radix-y.toNat+x.toNat)%radix=_
  rw [hx,Nat.add_zero]

def upperWord (n : Nat) (loss : U) : Count :=
  ⟨(powers n).low-loss, if n<64 then 1 else first 0 loss⟩

theorem upper_report {n d : Nat} (cap : n≤64) (v : U) (hv : v.toNat=best n d) :
    reports (upperWord n v) (2^n-best n d) := by
  have room:=best_space n d
  change ((powers n).low-v).toNat=(2^n-best n d)%radix ∧
    ((if n<64 then (1:U) else first 0 v)=1 ↔ 2^n-best n d<radix)
  rcases Nat.lt_or_eq_of_le cap with h|h
  · have fit:=power_small h
    have valid:=Nat.lt_of_le_of_lt (Nat.sub_le _ (best n d)) fit
    have q:=read_count (power_report n) fit
    have w : v.toNat≤(powers n).low.toNat := by rw [q,hv];exact room
    rw [word_diff w,q,hv,modOfLt valid,ifPos h]
    exact ⟨rfl,⟨fun _ => valid,fun _ => rfl⟩⟩
  · subst n
    rw [ifNeg (Nat.lt_irrefl _),wrap_difference _ _ end_low,hv]
    refine ⟨rfl,?_⟩
    have c:=(index_ok v 0)
    rw [hv] at c
    exact c.trans (diff_limit room).symm

def agreementMeter (n d : U) := upperWord n.toNat (meter n d).low

theorem upper_complete (n d : U) (cap : n.toNat≤64) :
    reports (agreementMeter n d) (2^n.toNat-best n.toNat d.toNat) :=
  upper_report cap _ (meter_value n d cap).2

theorem upper_is_exact (n d : U) (cap : n.toNat≤64) :
    (agreementMeter n d).ok=1 ↔ n.toNat<64 ∨ d.toNat<n.toNat := by
  have r:=(upper_complete n d cap).2
  rcases Nat.lt_or_eq_of_le cap with h|h
  · have v:=Nat.lt_of_le_of_lt (Nat.sub_le _ (best n.toNat d.toNat)) (power_small h)
    exact ⟨fun _ => Or.inl h,fun _ => r.mpr v⟩
  · rw [h] at r
    rw [h]
    have b:=r.trans ((diff_limit (best_space 64 d.toNat)).trans (best_positive 64 d.toNat))
    exact ⟨fun k => .inr (b.mp k),fun k => k.elim (fun e => False.elim (Nat.lt_irrefl _ e)) b.mpr⟩
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
theorem combined_loss {f t a b s w e : Nat}
    (cut : a+b≤f) (correct : t≤a+e) (cost : w*f≤w*t+s*f) :
    w*b≤s*f+w*e := by
  have v:=Nat.le_trans (mulLeMulLeft w cut) (Nat.le_trans cost
    (Nat.add_le_add (mulLeMulLeft w correct) (Nat.le_refl _)))
  rw [Nat.mul_add,Nat.mul_add w a e,Nat.add_assoc,Nat.add_comm (w*e)] at v
  exact leOfAddLeAddLeft v

theorem network_tolerant {n d : Nat} (p : Polynomial n) (degree : DegreeLE d p)
    (r t s e : Nat) (correct : t≤(agreement p).length+e)
    (cost : 2^(r+1)*2^n≤2^(r+1)*t+s*2^n) :
    2^(r+1)*best n d≤s*2^n+2^(r+1)*e :=
  combined_loss (best_agreement p degree) correct cost

theorem network_exact {n d : Nat} (p : Polynomial n) (degree : DegreeLE d p)
    (r t s : Nat) (correct : t≤(agreement p).length)
    (cost : 2^(r+1)*2^n≤2^(r+1)*t+s*2^n) :
    2^(r+1)*best n d≤s*2^n :=
  network_tolerant p degree r t s 0 correct cost

theorem power_add (m k : Nat) : 2^(m+k)=2^m*2^k := by
  induction k with
  | zero => exact (Nat.mul_one _).symm
  | succ k ih => rw [←Nat.add_assoc,Nat.pow_succ _ (m+k),ih,Nat.pow_succ,mulAssoc]

theorem size_condition {n m t s : Nat} (h : m≤n) :
    2^m*t≤s*2^n ↔ t≤s*2^(n-m) := by
  have e : 2^n=2^m*2^(n-m) := by
    rw [←power_add,Nat.add_comm m,subAddCancel _ _ h]
  rw [e,mulLeftComm s]
  exact ⟨leOfMulLeMulLeft (positive_power m),mulLeMulLeft _⟩

theorem adjusted_size {n d m s e : Nat} (h : m≤n) :
    2^m*best n d≤s*2^n+2^m*e ↔ best n d≤s*2^(n-m)+e := by
  have t : s*2^n=2^m*(s*2^(n-m)) := by
    rw [mulLeftComm,←power_add,Nat.add_comm m,subAddCancel _ _ h]
  rw [t,←Nat.mul_add]
  exact ⟨leOfMulLeMulLeft (positive_power m),mulLeMulLeft _⟩
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
def nextTrial (f k j b : Nat) :=
  if (b+2^j)*2^k<f then b+2^j else b

def roundSearch (f k : Nat) : Nat → Nat → Nat
  | 0,b => b+1
  | j+1,b => roundSearch f k j (nextTrial f k j b)

theorem split_radius (b j : Nat) : b+2^j+2^j=b+2^(j+1) := by
  rw [Nat.add_assoc,Nat.pow_succ,Nat.mul_comm _ 2,twoMul]

theorem search_band (f k j b : Nat) (lo : b*2^k<f) (hi : f≤(b+2^j)*2^k) (s : Nat) :
    roundSearch f k j b≤s ↔ f≤s*2^k := by
  induction j generalizing b with
  | zero =>
    change b+1≤s ↔ _
    constructor
    · exact fun h => Nat.le_trans hi (mulLeMulRight (2^k) h)
    · intro v
      exact ltOfNotLe (fun h => notLeOfLt lo (Nat.le_trans v (mulLeMulRight _ h)))
  | succ j ih =>
    rw [roundSearch,nextTrial];split
    · rename_i h
      rw [←split_radius] at hi
      exact ih _ h hi
    · rename_i h
      exact ih _ lo (leOfNotLt h)

def rounding (n d m : Nat) :=
  if d<n then roundSearch (best n d) (n-m) m 0 else 0

theorem rounded_lower (n d m s : Nat) (hm : m≤n) :
    rounding n d m≤s ↔ 2^m*best n d≤s*2^n := by
  unfold rounding
  split
  · rename_i h
    have low : 0*2^(n-m)<best n d := by rw [Nat.zero_mul];exact (best_positive n d).mpr h
    have up : best n d≤(0+2^m)*2^(n-m) := by
      rw [Nat.zero_add,←power_add,Nat.add_comm m,subAddCancel _ _ hm]
      exact best_space _ _
    exact (search_band _ _ _ _ low up s).trans (size_condition hm).symm
  · rename_i h
    rw [no_exclusion (leOfNotLt h)]
    exact ⟨fun _ => Nat.zero_le _,fun _ => Nat.zero_le _⟩

theorem rounded_two_sides (n d m : Nat) (h : m≤n) :
    2^m*best n d≤rounding n d m*2^n ∧
    ∀ q, q<rounding n d m → q*2^n<2^m*best n d := by
  refine ⟨(rounded_lower _ _ _ _ h).mp (Nat.le_refl _),?_⟩
  intro q hq
  exact ltOfNotLe (fun v => notLeOfLt hq ((rounded_lower _ _ _ _ h).mpr v))
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
def scaled : Nat → U → U
  | 0,x => x
  | j+1,x => scaled j (sum x x)

theorem scaled_mod (j : Nat) (x : U) : (scaled j x).toNat=(x.toNat*2^j)%radix := by
  induction j generalizing x with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one]
    exact (modOfLt (UInt64.toNat_lt x)).symm
  | succ j ih =>
    rw [scaled,ih,sum_mod,Nat.pow_succ,Nat.mul_comm (2^j),←mulAssoc,Nat.mul_comm x.toNat,twoMul]
    rw [Nat.mul_comm (_%_),Nat.mul_comm (_+_),mulModLeft _ (_+_) radix (by decide)]

theorem scaled_exact (j : Nat) (x : U) (cap : x.toNat*2^j<radix) :
    (scaled j x).toNat=x.toNat*2^j := (scaled_mod j x).trans (modOfLt cap)

theorem payload_max (j : Nat) (h : j<64) : (scaled j 1).toNat=2^j := by
  have t:=scaled_mod j 1
  rw [show (1:U).toNat=1 from rfl,Nat.one_mul,modOfLt (power_small h)] at t
  exact t

theorem packed_limit {j i k : Nat} (h : j<2^i) (cap : i+k≤64) : j*2^k<radix := by
  have q:2^i*2^k≤radix := by
    rw [←power_add]
    exact Nat.pow_le_pow_right (by decide : 0<2) cap
  rw [Nat.mul_comm]
  rw [Nat.mul_comm] at q
  exact Nat.lt_of_lt_of_le (mulLtMulLeft (positive_power _) h) q

def chooseWord (f : U) (k j : Nat) (x : U) :=
  let v:=sum x (scaled j 1)
  if first (scaled k v) f=1 then v else x

theorem midpoint_below {b j m : Nat} (h : b+2^(j+1)≤2^m) : b+2^j<2^m := by
  rw [←split_radius] at h
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (positive_power j)) h

theorem shifted_midpoint {m j : Nat} (hm : m<64) (x : U)
    (h : x.toNat+2^(j+1)≤2^m) : (sum x (scaled j 1)).toNat=x.toNat+2^j := by
  have t:=Nat.lt_trans (midpoint_below h) (power_small hm)
  have room : 2^j<radix := Nat.lt_of_le_of_lt (leAddLeft _ _) t
  have p : (scaled j 1).toNat=2^j := by
    rw [scaled_mod,show (1:U).toNat=1 from rfl,Nat.one_mul,modOfLt room]
  rw [sum_mod,p,modOfLt t]

theorem choice_exact {m j k : Nat} (hm : m<64) (cap : m+k≤64) (f x : U)
    (h : x.toNat+2^(j+1)≤2^m) :
    (chooseWord f k j x).toNat=nextTrial f.toNat k j x.toNat := by
  let v:=sum x (scaled j 1)
  have e : v.toNat=x.toNat+2^j:=shifted_midpoint hm x h
  have a : v.toNat*2^k<radix := by rw [e];exact packed_limit (midpoint_below h) cap
  have b:=index_ok f (scaled k v)
  rw [scaled_exact k v a,e] at b
  unfold nextTrial
  change (if first (scaled k v) f=1 then v else x).toNat=_
  rcases em' (first (scaled k v) f=1) with r|r
  · rw [ifPos r,ifPos (b.mp r),e]
  · have off : ¬(x.toNat+2^j)*2^k<f.toNat := fun u => r (b.mpr u)
    rw [ifNeg r,ifNeg off]
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
def gateScan (f : U) (k : Nat) : Nat → U → U
  | 0,x => sum x 1
  | j+1,x => gateScan f k j (chooseWord f k j x)

theorem scan_invariant {k m : Nat} (f : U) (hm : m<64) (cap : m+k≤64)
    (j : Nat) (x : U) (band : x.toNat+2^j≤2^m) :
    (gateScan f k j x).toNat=roundSearch f.toNat k j x.toNat ∧
    (gateScan f k j x).toNat≤2^m := by
  induction j generalizing x with
  | zero =>
    have room:=Nat.lt_of_le_of_lt band (power_small hm)
    change (sum x 1).toNat=x.toNat+1 ∧ (sum x 1).toNat≤_
    have e : (sum x 1).toNat=x.toNat+1:=word_add room
    rw [e]
    exact ⟨rfl,band⟩
  | succ j ih =>
    have v:=choice_exact hm cap f x band
    have next : (chooseWord f k j x).toNat+2^j≤2^m := by
      rw [v,nextTrial]
      split
      · rw [split_radius];exact band
      · exact Nat.le_of_lt (midpoint_below band)
    obtain ⟨a,b⟩:=ih _ next
    rw [v] at a
    exact ⟨a,b⟩

def gateWord (n d : U) (m : Nat) :=
  if first d n=1 then gateScan (meter n d).low (n.toNat-m) m 0 else 0

theorem gate_read {m : Nat} (n d : U) (hm : m<64) (small : m≤n.toNat) (cap : n.toNat≤64) :
    (gateWord n d m).toNat=rounding n.toNat d.toNat m := by
  have room : m+(n.toNat-m)≤64 := by
    rw [Nat.add_comm,subAddCancel _ _ small];exact cap
  have bound : (0:U).toNat+2^m≤2^m := Nat.le_of_eq (Nat.zero_add _)
  have f:=(scan_invariant (meter n d).low hm room m 0 bound).1
  rw [(meter_value n d cap).2] at f
  unfold gateWord rounding
  rcases Nat.lt_or_ge d.toNat n.toNat with h|h
  · rw [ifPos ((index_ok _ _).mpr h),ifPos h];exact f
  · have off : ¬first d n=1:=fun e => notLtOfLe h ((index_ok _ _).mp e)
    rw [ifNeg off,ifNeg (notLtOfLe h)]
    rfl

theorem threshold_iff {m : Nat} (n d : U) (hm : m<64) (small : m≤n.toNat) (cap : n.toNat≤64)
    (s : Nat) :
    (gateWord n d m).toNat≤s ↔ 2^m*best n.toNat d.toNat≤s*2^n.toNat := by
  rw [gate_read n d hm small cap]
  exact rounded_lower _ _ _ _ small

theorem threshold_strict {m : Nat} (n d : U) (hm : m<64) (small : m≤n.toNat) (cap : n.toNat≤64)
    (s : Nat) (short : s<(gateWord n d m).toNat) :
    s*2^n.toNat<2^m*best n.toNat d.toNat :=
  ltOfNotLe (fun v => notLeOfLt short ((threshold_iff _ _ hm small cap s).mpr v))
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
def repeatAdd (x : U) : Nat → U
  | 0 => 0
  | j+1 => sum (repeatAdd x j) x

theorem repeated_ok (x : U) (j : Nat) (room : x.toNat*j<radix) :
    (repeatAdd x j).toNat=x.toNat*j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ] at room
    have h:=Nat.lt_of_le_of_lt (leAddRight _ _) room
    rw [repeatAdd,sum_mod,ih h,modOfLt room,Nat.mul_succ]

def restrictDepth (n x : Nat) := if x<n then x else n
def budget (r h : Nat) := (2*(r+1))^h
def gradeStep (n r x : U) :=
  if first x n=1 then
    if first r 32=1 then
      let g:=repeatAdd x (2*(r.toNat+1))
      if first g n=1 then g else n
    else n
  else n

def budgetWord (n r : U) : Nat → U
  | 0 => if first 0 n=1 then 1 else 0
  | t+1 => gradeStep n r (budgetWord n r t)

theorem power_next (r h : Nat) : budget r (h+1)=budget r h*(2*(r+1)) :=
  Nat.pow_succ _ _

theorem power_monotone (r h : Nat) : budget r h≤budget r (h+1) :=
  Nat.pow_le_pow_right (Nat.mul_pos (by decide : 0<2) (Nat.succ_pos _)) (Nat.le_succ _)

theorem power_exceeds (r h : Nat) : 2*(r+1)≤budget r (h+1) := by
  have t:=(Nat.pow_le_pow_right (Nat.mul_pos (by decide : 0<2) (Nat.succ_pos r)) (show 1≤h+1 from Nat.succ_pos _))
  rw [Nat.pow_succ _ 0,Nat.pow_zero,Nat.one_mul] at t;exact t

theorem early_stop (r h : Nat) {n : Nat} (cap : n≤64) (large : 32≤r) :
    n≤budget r (h+1) := by
  have a:=mulLeMulLeft 2 (Nat.succ_le_succ large)
  exact Nat.le_trans cap (Nat.le_trans (by decide : 64≤2*33) (Nat.le_trans a (power_exceeds r h)))

theorem budget_value (n r : U) (h : Nat) (cap : n.toNat≤64) :
    (budgetWord n r h).toNat=restrictDepth n.toNat (budget r.toNat h) := by
  induction h with
  | zero =>
    change (if first 0 n=1 then (1:U) else 0).toNat=if 1<n.toNat then 1 else n.toNat
    rcases Nat.lt_or_ge 0 n.toNat with pos|z
    · have h0 : first 0 n=1:=(index_ok _ _).mpr pos
      rw [ifPos h0]
      split
      · rfl
      · rename_i h
        exact leAntisymm pos (leOfNotLt h)
    · have h0 : ¬first 0 n=1:=fun e => notLtOfLe z ((index_ok _ _).mp e)
      rw [ifNeg h0,leAntisymm z (Nat.zero_le _)]
      rfl
  | succ h ih =>
    let x:=budgetWord n r h
    change (gradeStep n r x).toNat=_
    have v : x.toNat=restrictDepth n.toNat (budget r.toNat h):=ih
    unfold restrictDepth at v ⊢
    unfold gradeStep
    rcases Nat.lt_or_ge (budget r.toNat h) n.toNat with small|large
    · rw [ifPos small] at v
      have low : x.toNat<n.toNat := Nat.lt_of_le_of_lt (Nat.le_of_eq v) small
      rw [ifPos ((index_ok n x).mpr low)]
      rcases Nat.lt_or_ge r.toNat 32 with live|early
      · have allow : first r 32=1 := (index_ok _ _).mpr live
        rw [ifPos allow]
        let g:=repeatAdd x (2*(r.toNat+1))
        have a:=Nat.le_trans (Nat.le_of_lt low) cap
        have b : 2*(r.toNat+1)≤64:=mulLeMulLeft 2 live
        have room:=Nat.lt_of_le_of_lt (Nat.le_trans (mulLeMulRight (2*(r.toNat+1)) a)
          (mulLeMulLeft _ b)) (by decide : 64*64<radix)
        have eqn : g.toNat=budget r.toNat (h+1) := by
          unfold g
          rw [repeated_ok _ _ room,v,power_next]
        change (if first g n=1 then g else n).toNat=_
        rw [←eqn]
        rcases em' (g.toNat<n.toNat) with a|a
        · rw [ifPos a,ifPos ((index_ok _ _).mpr a)]
        · rw [ifNeg a,ifNeg (show ¬first g n=1 from fun p => a ((index_ok _ _).mp p))]
      · have off : ¬first r 32=1 := fun e => notLtOfLe early ((index_ok _ _).mp e)
        rw [ifNeg off,ifNeg (notLtOfLe (early_stop _ h cap early))]
    · rw [ifNeg (notLtOfLe large)] at v
      have off : ¬first x n=1 := fun e => notLtOfLe (Nat.le_of_eq v.symm) ((index_ok _ _).mp e)
      rw [ifNeg off,ifNeg (notLtOfLe (Nat.le_trans large (power_monotone _ _)))]
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
def selected (r : Nat) : Nat → Nat
  | 0 => 0
  | _+1 => r

def quantum (r t : Nat) := selected r t+1
def requirement (n r : U) (t : Nat) :=
  gateWord n (budgetWord n r t) (quantum r.toNat t)

theorem selected_power (r t : Nat) : budget (selected r t) t = budget r t := by
  cases t <;> rfl

theorem cap_does_not_change_bound (n d : Nat) :
    best n (restrictDepth n d)=best n d := by
  unfold restrictDepth
  split
  · rfl
  · rename_i h
    rw [no_exclusion (Nat.le_refl n),no_exclusion (leOfNotLt h)]

theorem installed_bound (n r : U) (t : Nat) (cap : n.toNat≤64) :
    (meter n (budgetWord n r t)).low.toNat=best n.toNat (budget r.toNat t) := by
  rw [(meter_value n _ cap).2,budget_value _ _ _ cap,cap_does_not_change_bound]

theorem quantum_le (r t : Nat) : quantum r t≤budget r t := by
  cases t with
  | zero => exact Nat.le_refl _
  | succ t =>
    apply Nat.le_trans _ (power_exceeds r t)
    rw [twoMul]
    exact leAddRight _ _

theorem necessary_exact (n r : U) (t s : Nat) (cap : n.toNat≤64) :
    (requirement n r t).toNat≤s ↔
      2^(quantum r.toNat t)*best n.toNat (budget r.toNat t)≤s*2^n.toNat := by
  let d:=budgetWord n r t
  have v : d.toNat=restrictDepth n.toNat (budget r.toNat t):=budget_value n r t cap
  unfold restrictDepth at v
  rcases Nat.lt_or_ge (budget r.toNat t) n.toNat with h|h
  · rw [ifPos h] at v
    have low:=Nat.lt_of_le_of_lt (quantum_le r.toNat t) h
    have th:=threshold_iff n d (Nat.lt_of_lt_of_le low cap) (Nat.le_of_lt low) cap s
    rw [v] at th
    exact th
  · rw [ifNeg (notLtOfLe h)] at v
    have e : ¬first d n=1:=fun p => notLtOfLe (Nat.le_of_eq v.symm) ((index_ok _ _).mp p)
    change (gateWord n d _).toNat≤s ↔ _
    rw [gateWord,ifNeg e,no_exclusion h]
    exact ⟨fun _ => Nat.zero_le _,fun _ => Nat.zero_le _⟩

theorem first_adequate (n r : U) (t : Nat) (cap : n.toNat≤64) :
    let a:=(requirement n r t).toNat
    let need:=2^(quantum r.toNat t)*best n.toNat (budget r.toNat t)
    need≤a*2^n.toNat ∧ ∀ j, j<a → j*2^n.toNat<need := by
  dsimp only
  refine ⟨(necessary_exact n r t _ cap).mp (Nat.le_refl _),?_⟩
  intro j hj
  exact ltOfNotLe (fun v => notLeOfLt hj ((necessary_exact _ _ _ _ cap).mpr v))

theorem size_from_row (n r : U) (t s u : Nat) (cap : n.toNat≤64) (p : Polynomial n.toNat)
    (degree : DegreeLE (budget r.toNat t) p) (correct : u≤(agreement p).length)
    (cost : 2^(quantum r.toNat t)*2^n.toNat≤2^(quantum r.toNat t)*u+s*2^n.toNat) :
    (requirement n r t).toNat≤s :=
  (necessary_exact _ _ _ _ cap).mpr (network_exact p degree (selected r.toNat t) u s correct cost)
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
theorem power_strong {i j : Nat} (h : i<j) : 2^i<2^j := by
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0<2) h)
  rw [Nat.pow_succ,Nat.mul_comm _ 2,twoMul]
  exact Nat.lt_add_of_pos_right (positive_power _)

theorem stack_size (w : Nat) : radix^w=2^(64*w) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [Nat.pow_succ,ih,Nat.mul_succ 64 w,power_add]

theorem stack_room {N n k w : Nat} (fit : N≤64*w) (row : n≤N) (col : k+k<N) :
    binSum n k<radix^w := by
  rw [stack_size]
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0<2) fit)
  rcases Nat.lt_or_eq_of_le row with h|h
  · exact Nat.lt_of_le_of_lt (partial_capped n k) (power_strong h)
  · subst n
    have e:=bin_half col
    rw [twoMul] at e
    have p : 0<binSum N k :=
      Nat.lt_of_lt_of_le (show 0<binSum N 0 by rw [row_initial];decide) (partial_inc _ (Nat.zero_le _))
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right p) e

def spells (w n : Nat) (x : List U) : Prop := x.length=w ∧ number x=n

theorem words_merge {w a b : Nat} {x y : List U} (u : spells w a x) (v : spells w b y)
    (room : a+b<radix^w) :
    (digitAdd 0 x y).2=0 ∧ spells w (a+b) (digitAdd 0 x y).1 := by
  have shape:=u.1.trans v.1.symm
  have h : number x+number y+(0:U).toNat<radix^x.length := by
    rw [u.2,v.2,u.1];exact room
  have c:=(carry_complete _ _ _ shape (by decide : (0:U).toNat≤1)).mpr h
  have r:=(digits_exact _ _ _ shape (by decide : (0:U).toNat≤1)).2
  rw [c,u.2,v.2] at r
  exact ⟨c,(digits_width _ _ _ shape).trans u.1,r⟩

def nilWords : Nat → List U
  | 0 => []
  | k+1 => 0::nilWords k

def unitWords : Nat → List U
  | 0 => []
  | k+1 => 1::nilWords k

theorem preserved_zero (w : Nat) : spells w 0 (nilWords w) := by
  induction w with
  | zero => exact ⟨rfl,rfl⟩
  | succ w ih =>
    refine ⟨congrArg Nat.succ ih.1,?_⟩
    change 0+radix*number (nilWords w)=0
    rw [ih.2];rfl

theorem preserved_one {w : Nat} (h : 0<w) : spells w 1 (unitWords w) := by
  cases w with
  | zero => cases h
  | succ w =>
    have u:=preserved_zero w
    refine ⟨congrArg Nat.succ u.1,?_⟩
    change 1+radix*number (nilWords w)=1
    rw [u.2];rfl
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
def wideStep (row : Nat → List U) : Nat → List U
  | 0 => row 0
  | j+1 => (digitAdd 0 (row (j+1)) (row j)).1

def widePascal (w : Nat) : Nat → Nat → List U
  | 0 => fun _ => unitWords w
  | n+1 => wideStep (widePascal w n)

theorem wide_step_ok {N n k w : Nat} (fit : N≤64*w) (row : n+1≤N) (col : k+1+(k+1)<N)
    (x : Nat → List U)
    (v : spells w (binSum n (k+1)) (x (k+1))) (u : spells w (binSum n k) (x k)) :
    (digitAdd 0 (x (k+1)) (x k)).2=0 ∧ spells w (binSum (n+1) (k+1)) (wideStep x (k+1)) :=
  words_merge v u (stack_room fit row col)

theorem wide_pascal {N n k w : Nat} (fit : N≤64*w) (row : n≤N) (col : k+k<N) :
    spells w (binSum n k) (widePascal w n k) := by
  induction n generalizing k with
  | zero =>
    have p : 0<w := by
      cases w with
      | zero => exact False.elim (notLtOfLe fit (Nat.lt_of_le_of_lt (Nat.zero_le _) col))
      | succ => exact Nat.succ_pos _
    exact preserved_one p
  | succ n ih =>
    have r:=Nat.le_trans (Nat.le_succ _) row
    cases k with
    | zero =>
      have u:=ih r col
      rw [row_initial] at u
      exact u
    | succ k =>
      have a:=Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_succ k) (Nat.le_succ k)) col
      exact (wide_step_ok fit row col _ (ih r col) (ih r a)).2

def wideCell (n d : U) (k w : Nat) :=
  match lastIndex n d k with
  | none => nilWords w
  | some i => widePascal w n.toNat i

theorem wide_cell_value (n d : U) (k w : Nat) (cover : n.toNat≤k+k)
    (fit : k≤radix) (space : n.toNat≤64*w) :
    spells w (lowerTail n.toNat d.toNat) (wideCell n d k w) := by
  unfold wideCell
  rcases Nat.lt_or_ge d.toNat n.toNat with h|h
  · have u : (n.toNat-d.toNat-1)/2<k := by
      apply ltOfNotLe;intro z
      exact notLeOfLt (step_bound h) (Nat.le_trans cover (Nat.add_le_add z z))
    rw [last_present n d _ k h rfl u fit,lowerTail,ifPos h]
    exact wide_pascal space (Nat.le_refl _) (step_bound h)
  · rw [last_absent _ _ _ h,no_tail h]
    exact preserved_zero _

theorem room_best {n w : Nat} (fit : n≤64*w) (d : Nat) :
    best n d<radix^w := by
  rw [stack_size]
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0<2) fit)
  cases n with
  | zero =>
    rw [no_exclusion (Nat.zero_le _)]
    exact Nat.succ_pos _
  | succ n => exact Nat.lt_of_le_of_lt (half_power n d) (power_strong (Nat.lt_succ_self _))

theorem stack_double (n d : U) (k w : Nat) (cover : n.toNat≤k+k)
    (fit : k≤radix) (space : n.toNat≤64*w) :
    let v:=wideCell (preceding n) d k w
    (digitAdd 0 v v).2=0 ∧ spells w (2*lowerTail (n.toNat-1) d.toNat) (digitAdd 0 v v).1 := by
  have t : (preceding n).toNat≤n.toNat := by rw [previous_value];exact Nat.sub_le _ _
  have x:=wide_cell_value (preceding n) d k w (Nat.le_trans t cover) fit (Nat.le_trans t space)
  rw [previous_value] at x
  have room:=Nat.lt_of_le_of_lt (high_second _ _) (room_best space d.toNat)
  rw [twoMul] at room ⊢
  exact words_merge x x room
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
def switchLow (d a b : U) := if equal a b=1 then d else first a b

def compareWords (d : U) : List U → List U → U
  | [],_ => d
  | a::x,y => match y with
    | [] => d
    | b::t => compareWords (switchLow d a b) x t

theorem beyond_column (a b : U) (x y : Nat) (lt : x<y) :
    a.toNat+radix*x<b.toNat+radix*y := by
  apply Nat.lt_of_lt_of_le _ (leAddLeft (radix*y) b.toNat)
  apply Nat.lt_of_lt_of_le _ (mulLeMulLeft radix lt)
  rw [Nat.mul_succ,Nat.add_comm (_*_) radix]
  exact Nat.add_lt_add_right (UInt64.toNat_lt a) _

theorem order_words (x y : List U) (h : x.length=y.length) (d : U) :
    compareWords d x y=(if number x=number y then d else if number x<number y then 1 else 0) := by
  induction x generalizing y d with
  | nil =>
    cases y with
    | nil => rfl
    | cons => cases h
  | cons a t ih =>
    cases y with
    | nil => cases h
    | cons b r =>
      change compareWords (switchLow d a b) t r=_
      rw [ih r (Nat.succ.inj h)]
      change _=if a.toNat+radix*number t=b.toNat+radix*number r then d else
        if a.toNat+radix*number t<b.toNat+radix*number r then 1 else 0
      rcases Nat.lt_trichotomy (number t) (number r) with e|e|e
      · have v:=beyond_column a b _ _ e
        rw [ifNeg (Nat.ne_of_lt e),ifPos e,ifNeg (Nat.ne_of_lt v),ifPos v]
      · rw [ifPos e,e]
        rcases em' (a=b) with q|q
        · rw [q,switchLow,ifPos ((equal_ok _ _).mpr rfl),ifPos rfl]
        · have u : a.toNat+radix*number r≠b.toNat+radix*number r :=
            fun p => q (UInt64.toNat_inj.mp (addRightCancel p))
          rw [ifNeg u,switchLow,ifNeg (show ¬equal a b=1 from fun p => q ((equal_ok _ _).mp p))]
          rcases Nat.lt_or_ge a.toNat b.toNat with p|p
          · rw [ifPos (Nat.add_lt_add_right p _)]
            exact (index_ok b a).mpr p
          · rw [ifNeg (notLtOfLe (Nat.add_le_add p (Nat.le_refl _)))]
            exact ifNeg (show ¬a<b from notLtOfLe p)
      · have v:=beyond_column b a _ _ e
        rw [ifNeg (Nat.ne_of_gt e),ifNeg (notLtOfLe (Nat.le_of_lt e)),
          ifNeg (Nat.ne_of_gt v),ifNeg (notLtOfLe (Nat.le_of_lt v))]

def chooseStack (x y : List U) :=
  if compareWords 0 x y=1 then y else x

theorem high_spelled {w a b : Nat} {x y : List U} (u : spells w a x) (v : spells w b y) :
    spells w (high a b) (chooseStack x y) := by
  rw [chooseStack,order_words _ _ (u.1.trans v.1.symm),u.2,v.2,high]
  rcases Nat.lt_or_ge a b with h|h
  · rw [ifPos h,ifNeg (Nat.ne_of_lt h),ifPos h]
    exact v
  · rw [ifNeg (notLtOfLe h),ifNeg (notLtOfLe h)]
    split
    · exact u
    · exact u

def wideMeter (n d : U) (k w : Nat) :=
  let v:=wideCell (preceding n) d k w
  chooseStack (wideCell n d k w) (digitAdd 0 v v).1

theorem wide_exact (n d : U) (k w : Nat) (cover : n.toNat≤k+k)
    (fit : k≤radix) (space : n.toNat≤64*w) :
    spells w (best n.toNat d.toNat) (wideMeter n d k w) :=
  high_spelled (wide_cell_value _ _ _ _ cover fit space) (stack_double _ _ _ _ cover fit space).2
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
def oneMiss {n : Nat} (p : Polynomial n) (x : Cube n) :=
  if eval x p=parity x then 0 else 1

def measured (n : Nat) (p : Sheet) (x : List U) :=
  CubeMeter.flip (signal n p x)

theorem measured_miss {n : Nat} (p : Polynomial n) (x : Cube n) :
    (measured n (record p) (wire n x)).toNat=oneMiss p x := by
  rw [measured,signal_meaning,tri_negate,oneMiss]
  rcases em' (eval x p=parity x) with h|h
  · rw [decide_eq_true h,ifPos h];rfl
  · rw [decide_eq_false h,ifNeg h];rfl

theorem pulse_correction (n : Nat) (p : Nat → Polynomial n) (x : Nat → Cube n)
    (level remove : Nat → Nat) (N : Nat) :
    (∀ i, i<N → level (i+1)+remove i=level i+oneMiss (p i) (x i)) ↔
      (∀ j, j≤N → level j+sumTo j remove=level 0+sumTo j (fun i => oneMiss (p i) (x i))) :=
  finite_balance level remove (fun i => oneMiss (p i) (x i)) N

def observed (n : Nat) (p : Nat → Sheet) (x : Nat → List U) : Nat → Count
  | 0 => zeroCount
  | j+1 => addCount (observed n p x j) (bitCount (measured n (p j) (x j)))

theorem stream_bound (n : Nat) (p : Nat → Polynomial n) (x : Nat → Cube n) (N : Nat) :
    sumTo N (fun i => oneMiss (p i) (x i))≤N := by
  induction N with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    have u : oneMiss (p j) (x j)≤1 := by
      unfold oneMiss
      split
      · exact Nat.zero_le _
      · exact Nat.le_refl _
    exact Nat.add_le_add ih u

theorem stream_report (n : Nat) (p : Nat → Polynomial n) (x : Nat → Cube n) (N : Nat) :
    reports (observed n (fun i => record (p i)) (fun i => wire n (x i)) N)
       (sumTo N (fun i => oneMiss (p i) (x i))) := by
  induction N with
  | zero => exact zero_report
  | succ j ih =>
    have t:=plain_count (measured n (record (p j)) (wire n (x j)))
    rw [measured_miss] at t
    exact combine_count ih t

theorem period_exact (n : Nat) (p : Nat → Polynomial n) (x : Nat → Cube n) (N : Nat) (fit : N<radix) :
    let a:=observed n (fun i => record (p i)) (fun i => wire n (x i)) N
    a.ok=1 ∧ a.low.toNat=sumTo N (fun i => oneMiss (p i) (x i)) := by
  have room:=Nat.lt_of_le_of_lt (stream_bound n p x N) fit
  have h:=stream_report n p x N
  exact ⟨h.2.mpr room,read_count h room⟩

theorem total_valid {v : Count} {n : Nat} (h : reports v n) :
    v.low.toNat=n ↔ v.ok=1 :=
  ⟨fun e => h.2.mpr (Nat.lt_of_le_of_lt (Nat.le_of_eq e.symm) (UInt64.toNat_lt _)),
   fun a => read_count h (h.2.mp a)⟩

theorem period_at_limit (n : Nat) (p : Nat → Polynomial n) (x : Nat → Cube n) (N : Nat) :
    let a:=observed n (fun i => record (p i)) (fun i => wire n (x i)) N
    a.low.toNat=sumTo N (fun i => oneMiss (p i) (x i)) ↔ a.ok=1 :=
  total_valid (stream_report n p x N)
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
open CubeFacts.Smolensky.F
local infixl:65 " ⊞ " => CubeFacts.Smolensky.plus
local infixl:70 " ⊠ " => CubeFacts.Smolensky.times
local prefix:75 "∼" => CubeFacts.Smolensky.opp

def monomial : (n : Nat) → Cube n → Cube n → F
  | 0,_,_ => one
  | n+1,u,x => if u.1 then (if x.1 then monomial n u.2 x.2 else zero) else monomial n u.2 x.2

def fieldTotal : List F → F
  | [] => zero
  | a::t => a ⊞ fieldTotal t

theorem packed_sum (v w : List F) :
    fieldTotal (v++w)=fieldTotal v ⊞ fieldTotal w := by
  induction v with
  | nil => rfl
  | cons a t ih => exact (congrArg (CubeFacts.Smolensky.plus _) ih).trans (pa _ _ _).symm

def evaluateLayer {n : Nat} (x : Cube n) (masks : List (Cube n)) :=
  masks.map fun u => monomial n u x

theorem branch_total {n : Nat} (b c : Bool) (x : Cube n) (rows : List (Cube n)) :
    fieldTotal (evaluateLayer (n:=n+1) (b,x) (rows.map fun u => (c,u))) =
      (if c then (if b then fieldTotal (evaluateLayer x rows) else zero) else fieldTotal (evaluateLayer x rows)) := by
  induction rows with
  | nil => cases c <;> cases b <;> rfl
  | cons a t ih =>
    change monomial (n+1) (c,a) (b,x) ⊞
      fieldTotal (evaluateLayer (n:=n+1) (b,x) (t.map fun u => (c,u)))=_
    rw [ih]
    cases c <;> cases b <;> rfl

theorem layer_join {n : Nat} (x : Cube n) (s t : List (Cube n)) :
    evaluateLayer x (s++t)=evaluateLayer x s++evaluateLayer x t := by
  induction s with
  | nil => rfl
  | cons a s ih => exact congrArg (monomial n a x::·) ih

theorem combine_layer (b : Bool) (v : F) :
    v ⊞ (if b then v else zero)=bitChar true b ⊠ v := by
  cases b <;> cases v <;> rfl

theorem total_rows {n : Nat} (x : Cube n) :
    fieldTotal (evaluateLayer x (points n))=parity x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,t⟩:=x
    rw [points,layer_join,packed_sum,branch_total b false,branch_total b true]
    change fieldTotal (evaluateLayer t (points n)) ⊞
      (if b then fieldTotal (evaluateLayer t (points n)) else zero)=_
    rw [combine_layer,ih];rfl

theorem even_or_odd {n : Nat} (x : Cube n) : parity x=one ∨ parity x=minus := by
  have t:=sign_square x
  cases h:parity x with
  | origin u =>
    rw [h] at t
    exact False.elim ((by decide : zero≠one) t)
  | one => exact Or.inl rfl
  | minus => exact Or.inr rfl

def paritySwitch {n : Nat} (x : Cube n) :=
  decide (one ⊞ fieldTotal (evaluateLayer x (points n))=zero)

theorem second_layer {n : Nat} (x : Cube n) :
    paritySwitch x=decide (parity x=minus) := by
  rw [paritySwitch,total_rows]
  rcases even_or_odd x with h|h <;> rw [h] <;> rfl

theorem without_constant {n : Nat} (x : Cube n) :
    decide (fieldTotal (evaluateLayer x (points n))=zero)=false := by
  rw [total_rows]
  rcases even_or_odd x with h|h <;> rw [h] <;> rfl

def monomialWord : List U → List U → U
  | [],_ => 1
  | a::r,s => match s with
    | [] => 0
    | b::t => if a=1 then valid (monomialWord r t) b else monomialWord r t

theorem conjunction_value {n : Nat} (u x : Cube n) :
    monomialWord (wire n u) (wire n x)=encode (monomial n u x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,u⟩:=u
    obtain ⟨b,x⟩:=x
    cases a <;> cases b <;> first | rfl | exact ih u x

def levelScan (x : List U) : List (List U) → U
  | [] => 0
  | m::t => CubeMeter.plus (monomialWord m x) (levelScan x t)

theorem level_value {n : Nat} (x : Cube n) (s : List (Cube n)) :
    levelScan (wire n x) (s.map (wire n))=encode (fieldTotal (evaluateLayer x s)) := by
  induction s with
  | nil => rfl
  | cons u t ih =>
    change CubeMeter.plus (monomialWord (wire n u) (wire n x))
      (levelScan (wire n x) (t.map (wire n)))=_
    rw [conjunction_value,ih,tri_plus];rfl

theorem duplicate_empty {n : Nat} (x : Cube n) :
    equal (CubeMeter.plus 1 (levelScan (wire n x) (wordRows n))) 0=digit (decide (parity x=minus)) := by
  change equal (CubeMeter.plus (encode one) (levelScan (wire n x) (wordRows n))) (encode zero)=_
  rw [wordRows,level_value,tri_plus,tri_test,←second_layer]
  rfl
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
theorem full_statement (n d : U) (cap : n.toNat≤64) (sheet : Sheet) (ok : approved n.toNat d sheet=1) :
    let p:=restore n.toNat sheet
    let loss:=errorsRead n.toNat sheet
    let budgetLeft:=agreementMeter n d
    record p=sheet ∧ DegreeLE d.toNat p ∧
    (∀ x, acceptWire n.toNat x=1 →
      signal n.toNat sheet x=digit (decide (eval (unwire n.toNat x) p=parity (unwire n.toNat x)))) ∧
    (meter n d).ok=1 ∧ (meter n d).low.toNat=best n.toNat d.toNat ∧
    (meter n d).low.toNat≤(exceptions p).length ∧
    reports loss (exceptions p).length ∧
    (loss.low.toNat=(exceptions p).length ↔ loss.ok=1) ∧
    reports budgetLeft (2^n.toNat-best n.toNat d.toNat) ∧
    (budgetLeft.low.toNat=2^n.toNat-best n.toNat d.toNat ↔ n.toNat<64 ∨ d.toNat<n.toNat) := by
  obtain ⟨eq,hp⟩:=(approved_iff _ _ _).mp ok
  obtain ⟨bound,loss⟩:=loss_guard _ _ ok
  obtain ⟨flag,model⟩:=meter_value n d cap
  have highOk:=upper_complete n d cap
  exact ⟨eq,hp,fun x => signal_at _ x ((both_ok _ _).mp ok).1,flag,model,
    Nat.le_trans (Nat.le_of_eq model) bound,loss,total_valid loss,highOk,
    (total_valid highOk).trans (upper_is_exact n d cap)⟩

theorem error_comparison (n d : U) (cap : n.toNat≤64) (sheet : Sheet)
    (ok : approved n.toNat d sheet=1) (room : (errorsRead n.toNat sheet).ok=1) :
    (meter n d).low.toNat≤(errorsRead n.toNat sheet).low.toNat := by
  have v:=loss_guard _ _ ok
  rw [(meter_value n d cap).2,(total_valid v.2).mpr room]
  exact v.1

theorem no_counter_loss {n : Nat} (small : n<64) (p : Polynomial n) :
    (errorsRead n (record p)).ok=1 ∧
    (errorsRead n (record p)).low.toNat=(exceptions p).length := by
  have cap:=power_small small
  have room:=Nat.lt_of_le_of_lt (leAddLeft (exceptions p).length (agreement p).length)
    (Nat.lt_of_le_of_lt (Nat.le_of_eq (partition_size p)) cap)
  have q:=(loss_complete p).2.mpr room
  exact ⟨q,(total_valid (loss_complete p)).mpr q⟩

theorem both_true_when_small (n d : U) (small : n.toNat<64) (p : Polynomial n.toNat)
    (degree : DegreeLE d.toNat p) :
    let low:=(meter n d).low.toNat
    let err:=(errorsRead n.toNat (record p)).low.toNat
    let hit:=(agreementMeter n d).low.toNat
    low≤err ∧ low+hit=2^n.toNat ∧
    (agreement p).length+err=2^n.toNat ∧ (agreement p).length≤hit := by
  have cap:=Nat.le_of_lt small
  have err:=no_counter_loss small p
  have hi:=upper_complete n d cap
  have hit:=(total_valid hi).mpr ((upper_is_exact _ _ cap).mpr (.inl small))
  have top : (meter n d).low.toNat+(agreementMeter n d).low.toNat=2^n.toNat := by
    rw [(meter_value n d cap).2,hit,Nat.add_comm,subAddCancel _ _ (best_space _ _)]
  have split : (agreement p).length+(errorsRead n.toNat (record p)).low.toNat=2^n.toNat := by
    rw [err.2,partition_size]
  refine ⟨error_comparison n d cap _ ((approved_canonical _ _).mpr degree) err.1,top,split,?_⟩
  apply leOfAddLeAddLeft (c:=(meter n d).low.toNat)
  rw [top,(meter_value n d cap).2,Nat.add_comm]
  exact best_agreement p degree
end
end CubeMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CubeMeter
open CubeFacts CubeFacts.Kit CubeFacts.Smolensky
noncomputable section
open CubeFacts.Smolensky.F
local infixl:65 " ⊞ " => CubeFacts.Smolensky.plus
local infixl:70 " ⊠ " => CubeFacts.Smolensky.times
local prefix:75 "∼" => CubeFacts.Smolensky.opp

def fullSign (n : Nat) : Polynomial n := [(one,full n)]

theorem full_grade (n : Nat) : DegreeLE n (fullSign n) := by
  intro t h
  cases h with
  | head => exact Nat.le_of_eq (top_weight n)
  | tail _ h => cases h

theorem none_keep {A : Type} (f : A → Bool) (x : List A) (h : ∀ a, f a=false) :
    keep f x=[] := by
  induction x with
  | nil => rfl
  | cons a t ih => rw [keep,h];exact ih

theorem full_eval {n : Nat} (x : Cube n) : eval x (fullSign n)=parity x := by
  change one ⊠ parity x ⊞ zero=_
  rw [one_times,plus_zero]

theorem literal_exact (n : Nat) : (exceptions (fullSign n)).length=0 := by
  unfold exceptions
  have t : ∀ x : Cube n, (!decide (eval x (fullSign n)=parity x))=false := by
    intro x;rw [full_eval,decide_eq_true rfl];rfl
  rw [none_keep _ _ t];rfl

theorem empty_bad (n : Nat) : (exceptions (n:=n) []).length=2^n := by
  have e : agreement (n:=n) []=[] := by
    apply none_keep
    intro x
    change decide (zero=parity x)=false
    rcases even_or_odd x with h|h <;> rw [h] <;> rfl
  have h:=partition_size (n:=n) []
  rw [e] at h
  exact (Nat.zero_add _).symm.trans h

theorem valid_empty (n : Nat) (d : U) : approved n d []=1 :=
  (approved_canonical d (n:=n) []).mpr (fun _ h => by cases h)

theorem low_collision {a b : Count} (ha : reports a 0) (hb : reports b radix) :
    a.low.toNat=b.low.toNat ∧ a.ok=1 ∧ b.ok≠1 := by
  have v : radix%radix=0:=modOfDecomp (q:=1) (by decide : 0<radix) (by decide)
  refine ⟨?_,ha.2.mpr (by decide),fun k => Nat.lt_irrefl _ (hb.2.mp k)⟩
  rw [ha.1,hb.1,v]
  rfl

theorem counters_collide (n : Nat) (atLimit : 2^n=radix) :
    let a:=errorsRead n (record (fullSign n))
    let b:=errorsRead n (record (n:=n) [])
    a.low.toNat=b.low.toNat ∧ a.ok=1 ∧ b.ok≠1 := by
  have u:=loss_complete (fullSign n)
  have v:=loss_complete (n:=n) []
  rw [literal_exact] at u
  rw [empty_bad,atLimit] at v
  exact low_collision u v

theorem first_wide : best 65 0=radix := zero_degree 64

theorem classification_window (n : Nat) :
    (∀ d, best n d<radix) ↔ n≤64 := by
  constructor
  · intro h
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      have t:=h 0
      rw [zero_degree] at t
      exact ltOfNotLe (fun u => notLeOfLt t (Nat.pow_le_pow_right (by decide : 0<2) u))
  · exact fun h _ => word_ceiling h

theorem cancellation_does_not_remove_mask :
    let p : Polynomial 1 := [(one,(true,())),(minus,(true,()))]
    (∀ x, eval x p=zero) ∧ ¬DegreeLE 0 p := by
  constructor
  · intro x
    obtain ⟨b,v⟩:=x
    cases b <;> rfl
  · intro h
    exact Nat.not_succ_le_zero _ (h _ (.head _))

theorem malformed_zero_row :
    let p : Sheet := [(0,[2])]
    reading [1] 0 p=0 ∧ approved 1 1 p≠1 := by decide

theorem no_shortcut :
    let n:U:=18446744073709551615
    let d:U:=18446744073709551615
    let k:U:=1
    k+k+d<n ∧ sieve n d k=0 := by decide
end
end CubeMeter
