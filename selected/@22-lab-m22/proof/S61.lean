set_option genInjectivity false
/-!
EXACT DECLARATION-LEVEL EXTRACT of a larger zero-import source (2486 lines; source sha256 prefixes: 7a223008c6f4dd63).
Kept: 195 target theorems and every declaration that their statements and proofs use.
Removed: all other declarations. The statement fingerprint of every target equals the one in the source.
Prose below was written for the full source and may mention declarations that are no longer present.
-/

set_option autoImplicit false
set_option genCtorIdx false
set_option maxHeartbeats 3600000
set_option maxRecDepth 100000
namespace CircuitFacts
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

end Kit

end CircuitFacts
namespace CircuitMeter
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

open CircuitFacts.Kit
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

end CircuitMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CircuitMeter
open CircuitFacts CircuitFacts.Kit
section
def state (s : UInt64) : UInt64 := if s < 5 then 1 else 0
def bit (b : UInt64) : UInt64 := if b < 2 then 1 else 0
def code (t : UInt64) : UInt64 := if t < 3125 then 1 else 0
def limit (n i : UInt64) : UInt64 := if i < n then 1 else 0
def push (t d : UInt64) : UInt64 := 5*t+d
def peel (v p : UInt64) : UInt64 :=
  if v < p then 0 else if v < p+p then 1 else if v < 3*p then 2 else if v < p+p+(p+p) then 3 else 4
def cut (v p d : UInt64) : UInt64 := v - p*d
def apply (s a b c d e : UInt64) : UInt64 :=
  if s=0 then a else if s=1 then b else if s=2 then c else if s=3 then d else if s=4 then e else 5
def find (s a b c d e : UInt64) : UInt64 :=
  if s=a then 0 else if s=b then 1 else if s=c then 2 else if s=d then 3 else if s=e then 4 else 5
def choose (b t f : UInt64) : UInt64 := if b=0 then f else t
def same (x y : UInt64) : UInt64 := if x=y then 1 else 0
def valid (all test : UInt64) : UInt64 := if test=1 then all else 0
def flip (b : UInt64) : UInt64 := if b=0 then 1 else 0
def carry (x y : UInt64) : UInt64 := if x+y<x then 1 else 0
def sum (x y : UInt64) : UInt64 := x+y
end
end CircuitMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CircuitMeter
open CircuitFacts CircuitFacts.Kit
section
theorem one_iff (P : Prop) [Decidable P] :
    (if P then (1:U) else 0)=1 ↔ P := by
  constructor
  · intro h
    rcases em' P with yes|no
    · exact yes
    rw [ifNeg no] at h
    exact False.elim ((by decide : (0:U)≠1) h)
  · exact fun h => ifPos h

theorem state_ok (s : U) : state s=1 ↔ s.toNat<5 := one_iff (s<(5:U))
theorem bit_ok (s : U) : bit s=1 ↔ s.toNat<2 := one_iff (s<(2:U))
theorem code_ok (s : U) : code s=1 ↔ s.toNat<3125 := one_iff (s<(3125:U))
theorem index_ok (n i : U) : limit n i=1 ↔ i.toNat<n.toNat := one_iff (i<n)
theorem same_ok (x y : U) : same x y=1 ↔ x=y := one_iff (x=y)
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

theorem five_cases {i : Nat} (hi : i<5) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by
  rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hi) with hi|t
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hi) with hi|t
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hi) with hi|t
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hi) with hi|t
        · exact Or.inl (leAntisymm (Nat.le_of_succ_le_succ hi) (Nat.zero_le _))
        · exact Or.inr (Or.inl t)
      · exact Or.inr (Or.inr (Or.inl t))
    · exact Or.inr (Or.inr (Or.inr (Or.inl t)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr t)))

theorem lane_cases {s : U} (ok : s.toNat<5) : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 := by
  rcases five_cases ok with h|h|h|h|h
  · exact Or.inl (UInt64.toNat_inj.mp h)
  · exact Or.inr (Or.inl (UInt64.toNat_inj.mp h))
  · exact Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (UInt64.toNat_inj.mp h))))

theorem bit_cases {s : U} (ok : s.toNat<2) : s=0 ∨ s=1 := by
  rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ ok) with h|h
  · exact Or.inl (UInt64.toNat_inj.mp (leAntisymm (Nat.le_of_succ_le_succ h) (Nat.zero_le _)))
  · exact Or.inr (UInt64.toNat_inj.mp h)

theorem flip_restore {s : U} (ok : s.toNat<2) : flip (flip s)=s := by
  rcases bit_cases ok with rfl|rfl <;> rfl

theorem choose_flip {s : U} (ok : s.toNat<2) (yes no : U) :
    choose (flip s) yes no=choose s no yes := by
  rcases bit_cases ok with rfl|rfl <;> rfl

theorem choose_ok {s : U} (ok : s.toNat<2) (yes no : U) :
    choose s yes no=if s=1 then yes else no := by
  rcases bit_cases ok with rfl|rfl <;> rfl

theorem multiply_word {a b : U} (ok : a.toNat*b.toNat<UInt64.size) :
    (a*b).toNat=a.toNat*b.toNat := modOfLt ok
end
end CircuitMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CircuitMeter
open CircuitFacts CircuitFacts.Kit
section
theorem radix_cap {v r p q : Nat} (hr : r<p) (idn : v=q*p+r) (k : Nat) :
    v<k*p ↔ q<k := by
  constructor
  · intro h
    apply ltOfNotLe
    intro low
    exact notLeOfLt h (Nat.le_trans (mulLeMulRight p low) (leOfEqAdd idn))
  · intro h
    have e:=mulLeMulRight p (show q+1≤k from h)
    rw [addOneMul] at e
    rw [idn]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr _) e

theorem small_power {p : Nat} (hp : p≤625) {k : Nat} (hk : k≤5) :
    k*p<UInt64.size :=
  Nat.lt_of_le_of_lt (Nat.le_trans (mulLeMulRight p hk) (mulLeMulLeft 5 hp))
    (by decide : 5*625<UInt64.size)

theorem power_exact {p : U} (hp : p.toNat≤625) :
    (p+p).toNat=2*p.toNat ∧ ((3:U)*p).toNat=3*p.toNat ∧
    (p+p+(p+p)).toNat=4*p.toNat := by
  have two : p.toNat+p.toNat<UInt64.size := by
    rw [←twoMul]
    exact small_power hp (by decide)
  have read : (p+p).toNat=2*p.toNat := (word_add two).trans (twoMul _).symm
  have four : (p+p).toNat+(p+p).toNat=4*p.toNat := by
    rw [read,←addMul]
  refine ⟨read,multiply_word (small_power hp (by decide : (3:U).toNat≤5)),?_⟩
  apply Eq.trans (word_add ?_) four
  rw [four]
  exact small_power hp (by decide)

theorem peel_boundaries {p v : U} (hp : p.toNat≤625) {q r : Nat} (hr : r<p.toNat)
    (idn : v.toNat=q*p.toNat+r) :
    (v<p ↔ q<1) ∧ (v<p+p ↔ q<2) ∧ (v<3*p ↔ q<3) ∧ (v<p+p+(p+p) ↔ q<4) := by
  have h:=power_exact hp
  have a:=radix_cap hr idn 1
  have b:=radix_cap hr idn 2
  have c:=radix_cap hr idn 3
  have d:=radix_cap hr idn 4
  rw [Nat.one_mul] at a
  rw [←h.1] at b
  rw [←h.2.1] at c
  rw [←h.2.2] at d
  exact ⟨a,b,c,d⟩

theorem peel_exact {p v : U} (hp : p.toNat≤625) {q r : Nat} (hq : q<5)
    (hr : r<p.toNat) (idn : v.toNat=q*p.toNat+r) : (peel v p).toNat=q := by
  have h:=peel_boundaries hp hr idn
  unfold peel
  rcases five_cases hq with rfl|rfl|rfl|rfl|rfl
  · rw [ifPos (h.1.mpr (by decide))]; rfl
  · rw [ifNeg (fun e => notLtOfLe (by decide) (h.1.mp e)),ifPos (h.2.1.mpr (by decide))]; rfl
  · rw [ifNeg (fun e => notLtOfLe (by decide) (h.1.mp e)),ifNeg (fun e => notLtOfLe (by decide) (h.2.1.mp e)),ifPos (h.2.2.1.mpr (by decide))]; rfl
  · rw [ifNeg (fun e => notLtOfLe (by decide) (h.1.mp e)),ifNeg (fun e => notLtOfLe (by decide) (h.2.1.mp e)),ifNeg (fun e => notLtOfLe (by decide) (h.2.2.1.mp e)),ifPos (h.2.2.2.mpr (by decide))]; rfl
  · rw [ifNeg (fun e => notLtOfLe (by decide) (h.1.mp e)),ifNeg (fun e => notLtOfLe (by decide) (h.2.1.mp e)),ifNeg (fun e => notLtOfLe (by decide) (h.2.2.1.mp e)),ifNeg (fun e => notLtOfLe (by decide) (h.2.2.2.mp e))]; rfl
end
end CircuitMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CircuitMeter
open CircuitFacts CircuitFacts.Kit
section
def rest (v p : U) : U := cut v p (peel v p)

theorem cut_exact {p v d : U} {r : Nat} (idn : v.toNat=d.toNat*p.toNat+r) :
    (cut v p d).toNat=r := by
  have h : p.toNat*d.toNat≤v.toNat := by rw [Nat.mul_comm]; exact leOfEqAdd idn
  have mul := multiply_word (a:=p) (b:=d) (Nat.lt_of_le_of_lt h (UInt64.toNat_lt _))
  have ok : (p*d).toNat≤v.toNat := by rw [mul];exact h
  rw [cut,word_diff ok,mul,Nat.mul_comm]
  exact subEqOfEqAdd (idn.trans (Nat.add_comm _ _))

theorem split_exact {p v : U} (hp : p.toNat≤625) {q r : Nat} (hq : q<5)
    (hr : r<p.toNat) (idn : v.toNat=q*p.toNat+r) :
    (peel v p).toNat=q ∧ (rest v p).toNat=r := by
  have pe:=peel_exact hp hq hr idn
  revert idn
  intro eqn
  have ex : v.toNat=(peel v p).toNat*p.toNat+r := by rw [pe,eqn]
  exact ⟨pe,cut_exact ex⟩

theorem split_ok {p v : U} (hp : p.toNat≤625) (bound : v.toNat<5*p.toNat) :
    (peel v p).toNat<5 ∧ (rest v p).toNat<p.toNat ∧
    v.toNat=(peel v p).toNat*p.toNat+(rest v p).toNat := by
  have op : 0<p.toNat := posOfNeZero (by
    intro e
    rw [e,Nat.mul_zero] at bound
    exact Nat.not_lt_zero _ bound)
  obtain ⟨q,h⟩:=modDecomp v.toNat _ op
  have hr:=modLt v.toNat op
  have hq:=(radix_cap hr h 5).mp bound
  obtain ⟨a,b⟩:=split_exact hp hq hr h
  rw [a,b]
  exact ⟨hq,hr,h⟩

theorem push_ok {t d : U} (ht : t.toNat<625) (hd : d.toNat<5) :
    (push t d).toNat=t.toNat*5+d.toNat := by
  have p := multiply_word (a:=5) (b:=t)
    (small_power (Nat.le_of_lt ht) (by decide : (5:U).toNat≤5))
  have h : ((5:U)*t).toNat=t.toNat*5 := p.trans (Nat.mul_comm _ _)
  have o : ((5:U)*t).toNat+d.toNat<UInt64.size := by
    rw [h]
    exact Nat.lt_trans ((radix_cap hd rfl 625).mpr ht) (by decide)
  rw [push,word_add o,h]

theorem push_bound {t d : U} {k : Nat} (cap : k≤625)
    (ht : t.toNat<k) (hd : d.toNat<5) :
    (push t d).toNat<k*5 :=
  (radix_cap hd (push_ok (Nat.lt_of_lt_of_le ht cap) hd) k).mpr ht
end
end CircuitMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CircuitMeter
open CircuitFacts CircuitFacts.Kit
section
structure Pad where
  a : U
  b : U
  c : U
  d : U
  e : U

def Ready (t : Pad) : Prop :=
  t.a.toNat<5 ∧ t.b.toNat<5 ∧ t.c.toNat<5 ∧ t.d.toNat<5 ∧ t.e.toNat<5

def magnitude (t : Pad) : Nat :=
  t.e.toNat*625+(t.d.toNat*125+(t.c.toNat*25+(t.b.toNat*5+t.a.toNat)))

def pack (t : Pad) : U := push (push (push (push t.e t.d) t.c) t.b) t.a

def unpack (n : U) : Pad :=
  let v:=rest n 625
  let w:=rest v 125
  let y:=rest w 25
  ⟨rest y 5,peel y 5,peel w 25,peel v 125,peel n 625⟩

theorem radix_arithmetic (e d c b a : Nat) :
    (((e*5+d)*5+c)*5+b)*5+a=e*625+(d*125+(c*25+(b*5+a))) := by
  repeat' rw [mulAssoc]
  repeat' rw [addMul]
  repeat' rw [mulAssoc]
  repeat' rw [Nat.add_assoc]

theorem pack_ok (t : Pad) (h : Ready t) : (pack t).toNat<3125 ∧ (pack t).toNat=magnitude t := by
  obtain ⟨a,b,c,d,e⟩:=h
  have x : (push t.e t.d).toNat<25 := push_bound (by decide : 5≤625) e d
  have y : (push (push t.e t.d) t.c).toNat<125 := push_bound (by decide : 25≤625) x c
  have z : (push (push (push t.e t.d) t.c) t.b).toNat<625 := push_bound (by decide : 125≤625) y b
  refine ⟨push_bound (by decide : 625≤625) z a,?_⟩
  rw [pack,push_ok z a,push_ok (Nat.lt_trans y (by decide)) b,push_ok (Nat.lt_trans x (by decide)) c,
    push_ok (Nat.lt_trans e (by decide)) d]
  exact radix_arithmetic _ _ _ _ _

theorem unpack_ok (n : U) (cap : n.toNat<3125) :
    Ready (unpack n) ∧ magnitude (unpack n)=n.toNat := by
  let v:=rest n 625
  let w:=rest v 125
  let y:=rest w 25
  obtain ⟨e,l,h₀⟩:=split_ok (p:=625) (v:=n) (by decide) cap
  obtain ⟨d,k,h₁⟩:=split_ok (p:=125) (v:=v) (by decide) l
  obtain ⟨c,j,h₂⟩:=split_ok (p:=25) (v:=w) (by decide) k
  obtain ⟨b,a,h₃⟩:=split_ok (p:=5) (v:=y) (by decide) j
  refine ⟨⟨a,b,c,d,e⟩,?_⟩
  have x := h₀
  change n.toNat=(peel n 625).toNat*625+v.toNat at x
  rw [h₁] at x
  change n.toNat=(peel n 625).toNat*625+((peel v 125).toNat*125+w.toNat) at x
  rw [h₂] at x
  change n.toNat=(peel n 625).toNat*625+((peel v 125).toNat*125+((peel w 25).toNat*25+y.toNat)) at x
  rw [h₃] at x
  exact x.symm

theorem pack_unpack_word (n : U) (cap : n.toNat<3125) : pack (unpack n)=n := by
  obtain ⟨r,h⟩:=unpack_ok n cap
  exact UInt64.toNat_inj.mp ((pack_ok _ r).2.trans h)
end
end CircuitMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CircuitMeter
open CircuitFacts CircuitFacts.Kit
section
theorem pad_equal {p q : Pad} (a : p.a=q.a) (b : p.b=q.b) (c : p.c=q.c)
    (d : p.d=q.d) (e : p.e=q.e) : p=q := by
  cases p; cases q
  exact congrArg₂' a b c d e
where
  congrArg₂' {a b c d e u v w x y : U} (f : a=u) (g : b=v) (h : c=w)
      (i : d=x) (j : e=y) : Pad.mk a b c d e = Pad.mk u v w x y := by
    cases f; cases g; cases h; cases i; cases j; rfl

theorem digits_unique {p q : Pad} (r : Ready p) (s : Ready q)
    (e : magnitude p=magnitude q) : p=q := by
  unfold magnitude at e
  rw [←radix_arithmetic,←radix_arithmetic] at e
  obtain ⟨eq,a⟩:=decompUnique r.1 s.1 e
  obtain ⟨eq,b⟩:=decompUnique r.2.1 s.2.1 eq
  obtain ⟨eq,c⟩:=decompUnique r.2.2.1 s.2.2.1 eq
  obtain ⟨eq,d⟩:=decompUnique r.2.2.2.1 s.2.2.2.1 eq
  exact pad_equal (UInt64.toNat_inj.mp a) (UInt64.toNat_inj.mp b) (UInt64.toNat_inj.mp c)
    (UInt64.toNat_inj.mp d) (UInt64.toNat_inj.mp eq)

theorem unpack_pack_word (p : Pad) (r : Ready p) : unpack (pack p)=p := by
  have cap:=pack_ok p r
  have h:=unpack_ok _ cap.1
  exact digits_unique h.1 r (h.2.trans cap.2)

theorem no_alias {p q : Pad} (r : Ready p) (s : Ready q) : pack p=pack q ↔ p=q := by
  constructor
  · intro h
    exact (unpack_pack_word p r).symm.trans ((congrArg unpack h).trans (unpack_pack_word q s))
  · exact congrArg pack

theorem canonical_word (v : U) : code v=1 ↔ ∃ p, Ready p ∧ pack p=v := by
  constructor
  · intro h
    have cap:=(code_ok v).mp h
    exact ⟨unpack v,(unpack_ok v cap).1,pack_unpack_word v cap⟩
  · rintro ⟨p,h,rfl⟩
    exact (code_ok _).mpr (pack_ok p h).1

def read (p : Pad) (s : U) : U := CircuitMeter.apply s p.a p.b p.c p.d p.e
def prior (p : Pad) (s : U) : U := find s p.a p.b p.c p.d p.e
def fromStates (f : U → U) : Pad := ⟨f 0,f 1,f 2,f 3,f 4⟩

theorem read_entry (f : U → U) {s : U} (hs : s.toNat<5) : read (fromStates f) s=f s := by
  rcases lane_cases hs with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem read_total (p : Pad) : Ready p ↔ ∀ s : U, s.toNat<5 → (read p s).toNat<5 := by
  constructor
  · rintro ⟨a,b,c,d,e⟩ s hs
    rcases lane_cases hs with rfl|rfl|rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
    · exact d
    · exact e
  · intro h
    exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide)⟩

theorem read_unique {p q : Pad} (h : ∀ s : U, s.toNat<5 → read p s=read q s) : p=q :=
  pad_equal (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide)) (h 4 (by decide))

theorem outside_state (p : Pad) (s : U) (out : 5≤s.toNat) : read p s=5 := by
  unfold read CircuitMeter.apply
  split
  · rename_i h; rw [h] at out; exact False.elim ((by decide : ¬5≤(0:U).toNat) out)
  split
  · rename_i h; rw [h] at out; exact False.elim ((by decide : ¬5≤(1:U).toNat) out)
  split
  · rename_i h; rw [h] at out; exact False.elim ((by decide : ¬5≤(2:U).toNat) out)
  split
  · rename_i h; rw [h] at out; exact False.elim ((by decide : ¬5≤(3:U).toNat) out)
  split
  · rename_i h; rw [h] at out; exact False.elim ((by decide : ¬5≤(4:U).toNat) out)
  rfl
end
end CircuitMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CircuitMeter
open CircuitFacts CircuitFacts.Kit
section
def exchange (a b x : Nat) : Nat := if x=a then b else if x=b then a else x

theorem exchange_self (a b : Nat) : exchange a b a=b := ifPos rfl

theorem exchange_right (a b : Nat) : exchange a b b=a := by
  unfold exchange
  split
  · assumption
  · exact ifPos rfl

theorem restore_exchange (a b x : Nat) : exchange a b (exchange a b x)=x := by
  rcases em' (x=a) with h|h
  · rw [h,exchange_self,exchange_right]
  · rcases em' (x=b) with k|k
    · rw [k,exchange_right,exchange_self]
    · have stay : exchange a b x=x := by rw [exchange,ifNeg h,ifNeg k]
      rw [stay,stay]

theorem exchange_range {n a b x : Nat} (ha : a<n) (hb : b<n) (hx : x<n) :
    exchange a b x<n := by
  unfold exchange;split
  · exact hb
  · split
    · exact ha
    · exact hx

theorem finite_surjection {n : Nat} (f : Nat → Nat)
    (ends : ∀ i, i<n → f i<n)
    (inj : ∀ i j, i<n → j<n → f i=f j → i=j) :
    ∀ x, x<n → ∃ y, y<n ∧ f y=x := by
  induction n generalizing f with
  | zero => intro x hx; exact False.elim (Nat.not_lt_zero _ hx)
  | succ n ih =>
    let g (i : Nat) := exchange (f n) n (f i)
    have h : n<n+1 := Nat.lt_succ_self n
    have gh (i) (hi : i<n+1) : g i<n+1 := exchange_range (ends n h) h (ends i hi)
    have gi (i j) (hi : i<n+1) (hj : j<n+1) (e : g i=g j) : i=j := by
      have u:= congrArg (exchange (f n) n) e
      unfold g at u
      rw [restore_exchange,restore_exchange] at u
      exact inj i j hi hj u
    have gn : g n=n := exchange_self _ _
    have small (i) (hi : i<n) : g i<n := by
      have hs:=Nat.lt_succ_of_lt hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ (gh i hs)) with e|e
      · exact e
      · exact False.elim (notLeOfLt hi (Nat.le_of_eq (gi i n hs h (e.trans gn.symm)).symm))
    intro x hx
    let x' := exchange (f n) n x
    have z : x'<n+1 := exchange_range (ends n h) h hx
    have u : ∃ y, y<n+1 ∧ g y=x' := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ z) with lo|eq
      · obtain ⟨y,hy,r⟩:=ih g small
          (fun i j a b => gi i j (Nat.lt_succ_of_lt a) (Nat.lt_succ_of_lt b)) x' lo
        exact ⟨y,Nat.lt_succ_of_lt hy,r⟩
      · exact ⟨n,h,gn.trans eq.symm⟩
    obtain ⟨y,hy,r⟩:=u
    have e:=congrArg (exchange (f n) n) r
    unfold g x' at e
    rw [restore_exchange,restore_exchange] at e
    exact ⟨y,hy,e⟩

def Separate (p : Pad) : Prop :=
  ∀ s t : U, s.toNat<5 → t.toNat<5 → read p s=read p t → s=t

def GroupTable (p : Pad) : Prop := Ready p ∧ Separate p

theorem map_onto {p : Pad} (h : GroupTable p) {s : U} (hs : s.toNat<5) :
    ∃ t : U, t.toNat<5 ∧ read p t=s := by
  let f (i : Nat) := (read p (UInt64.ofNat i)).toNat
  have cap (i : Nat) (hi : i<5) : (UInt64.ofNat i).toNat=i := word_read (Nat.lt_trans hi (by decide))
  have small (i : Nat) (hi : i<5) : (UInt64.ofNat i).toNat<5 := by rw [cap i hi]; exact hi
  have ends (i) (hi : i<5) : f i<5 := (read_total _).mp h.1 _ (small i hi)
  have inj (i j) (hi : i<5) (hj : j<5) (e : f i=f j) : i=j := by
    have r:=h.2 _ _ (small i hi) (small j hj) (UInt64.toNat_inj.mp e)
    exact (cap i hi).symm.trans ((congrArg UInt64.toNat r).trans (cap j hj))
  obtain ⟨i,hi,e⟩:=finite_surjection f ends inj s.toNat hs
  exact ⟨UInt64.ofNat i,small i hi,UInt64.toNat_inj.mp e⟩
end
end CircuitMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CircuitMeter
open CircuitFacts CircuitFacts.Kit
section
theorem prior_complete {p : Pad} {s : U}
    (present : ∃ t : U, t.toNat<5 ∧ read p t=s) :
    (prior p s).toNat<5 ∧ read p (prior p s)=s := by
  unfold prior find
  split
  · rename_i h; exact ⟨by decide,h.symm⟩
  split
  · rename_i h; exact ⟨by decide,h.symm⟩
  split
  · rename_i h; exact ⟨by decide,h.symm⟩
  split
  · rename_i h; exact ⟨by decide,h.symm⟩
  split
  · rename_i h; exact ⟨by decide,h.symm⟩
  rename_i a b c d e
  obtain ⟨t,ht,u⟩:=present
  apply False.elim
  rcases lane_cases ht with rfl|rfl|rfl|rfl|rfl
  · exact a u.symm
  · exact b u.symm
  · exact c u.symm
  · exact d u.symm
  · exact e u.symm

theorem prior_after {p : Pad} {s : U} (h : Separate p) (ok : s.toNat<5) :
    prior p (read p s)=s := by
  have t:=prior_complete (p:=p) (s:=read p s) ⟨s,ok,rfl⟩
  exact h _ _ t.1 ok t.2

theorem prior_before {p : Pad} {s : U} (h : GroupTable p) (ok : s.toNat<5) :
    (prior p s).toNat<5 ∧ read p (prior p s)=s := prior_complete (map_onto h ok)

theorem left_exact (p : Pad) :
    Separate p ↔ ∀ s : U, s.toNat<5 → prior p (read p s)=s := by
  constructor
  · exact fun h s cap => prior_after h cap
  · intro l s t hs ht eqn
    exact (l s hs).symm.trans ((congrArg (prior p) eqn).trans (l t ht))

def every (f : U → U) : U :=
  valid (valid (valid (valid (valid 1 (f 0)) (f 1)) (f 2)) (f 3)) (f 4)

theorem every_exact (f : U → U) : every f=1 ↔ ∀ s : U, s.toNat<5 → f s=1 := by
  constructor
  · intro h
    obtain ⟨x,e⟩:=(both_ok _ _).mp h
    obtain ⟨x,d⟩:=(both_ok _ _).mp x
    obtain ⟨x,c⟩:=(both_ok _ _).mp x
    obtain ⟨x,b⟩:=(both_ok _ _).mp x
    obtain ⟨_,a⟩:=(both_ok _ _).mp x
    intro s cap
    rcases lane_cases cap with rfl|rfl|rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
    · exact d
    · exact e
  · intro h
    rw [every,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide)]
    rfl

def clean (p : Pad) : U := every fun s => same (prior p (read p s)) s
def perm (n : U) : U := valid (code n) (clean (unpack n))

theorem clean_exact (p : Pad) : clean p=1 ↔ Separate p := by
  constructor
  · intro h
    exact (left_exact p).mpr fun s ok => (same_ok _ _).mp ((every_exact _).mp h s ok)
  · intro h
    exact (every_exact _).mpr fun s ok => (same_ok _ _).mpr (prior_after h ok)

theorem perm_exact (n : U) : perm n=1 ↔ n.toNat<3125 ∧ GroupTable (unpack n) := by
  constructor
  · intro h
    obtain ⟨a,b⟩:=(both_ok _ _).mp h
    have hc:=(code_ok n).mp a
    exact ⟨hc,(unpack_ok n hc).1,(clean_exact _).mp b⟩
  · rintro ⟨a,_,s⟩
    exact (both_ok _ _).mpr ⟨(code_ok n).mpr a,(clean_exact _).mpr s⟩

theorem perm_canonical (n : U) : perm n=1 ↔ ∃ p, GroupTable p ∧ pack p=n := by
  constructor
  · intro h
    obtain ⟨cap,g⟩:=(perm_exact n).mp h
    exact ⟨unpack n,g,pack_unpack_word n cap⟩
  · rintro ⟨p,h,rfl⟩
    apply (perm_exact _).mpr
    rw [unpack_pack_word _ h.1]
    exact ⟨(pack_ok _ h.1).1,h⟩

def back (p : Pad) : Pad := fromStates (prior p)
def prod (p q : Pad) : Pad := fromStates (fun s => read p (read q s))
def unit : Pad := fromStates id

theorem reverse_read (p : Pad) {s : U} (ok : s.toNat<5) : read (back p) s=prior p s := read_entry _ ok
theorem prod_read (p q : Pad) {s : U} (ok : s.toNat<5) :
    read (prod p q) s=read p (read q s) := read_entry _ ok
theorem unit_read {s : U} (ok : s.toNat<5) : read unit s=s := read_entry _ ok

theorem output {p : Pad} (r : GroupTable p) {s : U} (cap : s.toNat<5) :
    (read p s).toNat<5 := (read_total _).mp r.1 s cap
end
end CircuitMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CircuitMeter
open CircuitFacts CircuitFacts.Kit
section
theorem unit_group : GroupTable unit := by
  constructor
  · exact (read_total _).mpr fun _ h => (unit_read h).symm ▸ h
  · intro s t hs ht eqn
    exact (unit_read hs).symm.trans (eqn.trans (unit_read ht))

theorem back_group {p : Pad} (r : GroupTable p) : GroupTable (back p) := by
  constructor
  · apply (read_total _).mpr
    intro s h
    rw [reverse_read _ h]
    exact (prior_before r h).1
  · intro s t h g e
    rw [reverse_read _ h,reverse_read _ g] at e
    exact (prior_before r h).2.symm.trans ((congrArg (read p) e).trans (prior_before r g).2)

theorem product_group {p q : Pad} (a : GroupTable p) (b : GroupTable q) :
    GroupTable (prod p q) := by
  constructor
  · apply (read_total _).mpr
    intro s h
    rw [prod_read _ _ h]
    exact output a (output b h)
  · intro s t h g e
    rw [prod_read _ _ h,prod_read _ _ g] at e
    exact b.2 s t h g (a.2 _ _ (output b h) (output b g) e)

structure Switch where
  pad : Pad
  ok : GroupTable pad

def noop : Switch := ⟨unit,unit_group⟩
def turn (p : Switch) : Switch := ⟨back p.pad,back_group p.ok⟩
def join (p q : Switch) : Switch := ⟨prod p.pad q.pad,product_group p.ok q.ok⟩
def pulse (p : Switch) (s : U) : U := read p.pad s
def token (p : Switch) : U := pack p.pad

theorem pulse_ok (p : Switch) {s : U} (h : s.toNat<5) : (pulse p s).toNat<5 := output p.ok h

theorem switch_ext {p q : Switch} (h : p.pad=q.pad) : p=q := by
  obtain ⟨a,ok⟩:=p
  obtain ⟨b,good⟩:=q
  change a=b at h
  cases h
  rfl

theorem pulse_ext {p q : Switch}
    (h : ∀ s : U, s.toNat<5 → pulse p s=pulse q s) : p=q := switch_ext (read_unique h)

theorem token_unique {p q : Switch} : token p=token q ↔ p=q :=
  ⟨fun h => switch_ext ((no_alias p.ok.1 q.ok.1).mp h),congrArg token⟩

theorem token_ok (p : Switch) : perm (token p)=1 :=
  (perm_canonical _).mpr ⟨p.pad,p.ok,rfl⟩

theorem token_image (n : U) : perm n=1 ↔ ∃ p, token p=n := by
  constructor
  · intro h
    obtain ⟨p,r,e⟩:=(perm_canonical n).mp h
    exact ⟨⟨p,r⟩,e⟩
  · rintro ⟨p,rfl⟩;exact token_ok p

theorem packed_read (p : Switch) (s : U) : read (unpack (token p)) s=pulse p s := by
  rw [token,unpack_pack_word _ p.ok.1]
  rfl

theorem packed_back (p : Switch) {s : U} (h : s.toNat<5) :
    prior (unpack (token p)) s=pulse (turn p) s := by
  rw [token,unpack_pack_word _ p.ok.1]
  exact (reverse_read _ h).symm

theorem act_noop {s : U} (h : s.toNat<5) : pulse noop s=s := unit_read h

theorem act_join (p q : Switch) {s : U} (h : s.toNat<5) :
    pulse (join p q) s=pulse p (pulse q s) := prod_read _ _ h

theorem act_turn (p : Switch) {s : U} (h : s.toNat<5) :
    pulse (turn p) (pulse p s)=s := (reverse_read _ (pulse_ok p h)).trans (prior_after p.ok.2 h)

theorem act_return (p : Switch) {s : U} (h : s.toNat<5) :
    pulse p (pulse (turn p) s)=s :=
  (congrArg (read p.pad) (reverse_read p.pad h)).trans (prior_before p.ok h).2

theorem join_unit (p : Switch) : join p noop=p := by
  apply pulse_ext;intro s h
  rw [act_join _ _ h,act_noop h]

theorem unit_join (p : Switch) : join noop p=p := by
  apply pulse_ext;intro s h
  rw [act_join _ _ h,act_noop (pulse_ok _ h)]

theorem join_assoc (p q t : Switch) : join (join p q) t=join p (join q t) := by
  apply pulse_ext;intro s h
  rw [act_join _ _ h,act_join _ _ (pulse_ok t h),act_join _ _ h,act_join _ _ h]

theorem turn_join (p : Switch) : join (turn p) p=noop := by
  apply pulse_ext;intro s h
  rw [act_join _ _ h,act_turn _ h,act_noop h]

theorem join_turn (p : Switch) : join p (turn p)=noop := by
  apply pulse_ext;intro s h
  rw [act_join _ _ h,act_return _ h,act_noop h]

theorem turn_unique {p q : Switch} (h : join q p=noop) : q=turn p := by
  calc
    q=join q noop := (join_unit _).symm
    _=join q (join p (turn p)) := congrArg (join q) (join_turn _).symm
    _=turn p := by rw [←join_assoc,h,unit_join]

theorem turn_reverse (p q : Switch) : turn (join p q)=join (turn q) (turn p) := by
  symm
  apply turn_unique
  rw [join_assoc,←join_assoc (turn p),turn_join,unit_join,turn_join]

theorem turn_twice (p : Switch) : turn (turn p)=p := (turn_unique (join_turn p)).symm

theorem turn_noop : turn noop=noop := (turn_unique (join_unit _)).symm
end
end CircuitMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CircuitMeter
open CircuitFacts CircuitFacts.Kit
section
structure Test (I : Type) where
  wire : I
  yes : Switch
  no : Switch

def select (b : Bool) (x y : Switch) : Switch := if b then x else y
def pick {I : Type} (x : I → Bool) (i : Test I) : Switch := select (x i.wire) i.yes i.no

def run {I : Type} (x : I → Bool) : List (Test I) → Switch
  | [] => noop
  | i::p => join (pick x i) (run x p)

def undo {I : Type} (x : I → Bool) : List (Test I) → U → U
  | [],s => s
  | i::p,s => undo x p (pulse (turn (pick x i)) s)

def execute {I : Type} (x : I → Bool) : List (Test I) → U → U
  | [],s => s
  | i::p,s => pulse (pick x i) (execute x p s)

theorem execute_ok {I : Type} (x : I → Bool) (p : List (Test I)) {s : U} (h : s.toNat<5) :
    execute x p s=pulse (run x p) s := by
  induction p with
  | nil => exact (act_noop h).symm
  | cons i p ih => rw [run,execute,ih,act_join _ _ h]

theorem undo_ok {I : Type} (x : I → Bool) (p : List (Test I)) {s : U} (h : s.toNat<5) :
    undo x p s=pulse (turn (run x p)) s := by
  induction p generalizing s with
  | nil => rw [run,turn_noop,act_noop h,undo]
  | cons i p ih => rw [run,undo,turn_reverse,act_join _ _ h,ih (pulse_ok _ h)]

theorem recover_state {I : Type} (x : I → Bool) (p : List (Test I)) {s : U} (h : s.toNat<5) :
    undo x p (execute x p s)=s ∧ execute x p (undo x p s)=s := by
  rw [execute_ok _ _ h,undo_ok _ _ h,undo_ok _ _ (pulse_ok _ h),execute_ok _ _ (pulse_ok _ h)]
  exact ⟨act_turn _ h,act_return _ h⟩

theorem append_run {I : Type} (x : I → Bool) (p q : List (Test I)) :
    run x (p++q)=join (run x p) (run x q) := by
  induction p with
  | nil => exact (unit_join _).symm
  | cons i p ih => exact (congrArg (join (pick x i)) ih).trans (join_assoc _ _ _).symm

theorem join_length {A : Type} (p q : List A) : (p++q).length=p.length+q.length := by
  induction p with
  | nil => exact (Nat.zero_add _).symm
  | cons i p ih =>
    change (p++q).length+1=p.length.succ+q.length
    rw [ih,Nat.succ_add]

def invert {I : Type} : List (Test I) → List (Test I)
  | [] => []
  | i::p => invert p ++ [⟨i.wire,turn i.yes,turn i.no⟩]

theorem run_inverse {I : Type} (x : I → Bool) (p : List (Test I)) :
    run x (invert p)=turn (run x p) := by
  induction p with
  | nil => exact turn_noop.symm
  | cons i p ih =>
    rw [invert,append_run,run,run,join_unit,ih,run,turn_reverse]
    unfold pick select;cases x i.wire <;> rfl

theorem invert_length {I : Type} (p : List (Test I)) : (invert p).length=p.length := by
  induction p with
  | nil => rfl
  | cons i p ih => rw [invert,join_length,ih];rfl

def premultiply {I : Type} (g : Switch) : List (Test I) → List (Test I)
  | [] => []
  | i::p => ⟨i.wire,join g i.yes,join g i.no⟩::p

theorem premultiply_run {I : Type} (x : I → Bool) (g : Switch) (p : List (Test I)) (hp : 0<p.length) :
    run x (premultiply g p)=join g (run x p) := by
  cases p with
  | nil => exact False.elim (Nat.not_lt_zero _ hp)
  | cons i p =>
    rw [premultiply,run,run]
    unfold pick select
    cases x i.wire <;> exact join_assoc _ _ _

theorem premultiply_length {I : Type} (g : Switch) (p : List (Test I)) :
    (premultiply g p).length=p.length := by cases p <;> rfl
end
end CircuitMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CircuitMeter
open CircuitFacts CircuitFacts.Kit
section
structure Line where
  wire : U
  high : U
  low : U

def check (w : U) (t : Line) : U :=
  valid (valid (limit w t.wire) (perm t.high)) (perm t.low)

def guardTape (w : U) : List Line → U
  | [] => 1
  | t::p => valid (check w t) (guardTape w p)

def emit {n : Nat} (i : Test (Fin n)) : Line := ⟨UInt64.ofNat i.wire.val,token i.yes,token i.no⟩
def encode {n : Nat} : List (Test (Fin n)) → List Line
  | [] => []
  | i::p => emit i::encode p

theorem encoded_length {n : Nat} (p : List (Test (Fin n))) : (encode p).length=p.length := by
  induction p with
  | nil => rfl
  | cons i p ih => exact congrArg Nat.succ ih

theorem emitted_ok {n : Nat} {w : U} (ok : w.toNat=n) (i : Test (Fin n)) : check w (emit i)=1 := by
  apply (both_ok _ _).mpr
  refine ⟨(both_ok _ _).mpr ⟨?_,token_ok i.yes⟩,token_ok i.no⟩
  apply (index_ok _ _).mpr
  have a : i.wire.val<w.toNat := by rw [ok];exact i.wire.isLt
  change (UInt64.ofNat i.wire.val).toNat<w.toNat
  rw [word_read (Nat.lt_trans a (UInt64.toNat_lt _))]
  exact a

theorem decode_line {n : Nat} {w : U} (ok : w.toNat=n) (t : Line) :
    check w t=1 ↔ ∃ i : Test (Fin n), emit i=t := by
  constructor
  · intro h
    obtain ⟨z,l⟩:=(both_ok _ _).mp h
    obtain ⟨a,b⟩:=(both_ok _ _).mp z
    have cap:= (index_ok _ _).mp a
    rw [ok] at cap
    obtain ⟨p,hp⟩:=(token_image _).mp b
    obtain ⟨q,hq⟩:=(token_image _).mp l
    refine ⟨⟨⟨t.wire.toNat,cap⟩,p,q⟩,?_⟩
    change Line.mk (UInt64.ofNat t.wire.toNat) (token p) (token q)=t
    rw [hp,hq,show UInt64.ofNat t.wire.toNat=t.wire from UInt64.toNat_inj.mp (word_read (UInt64.toNat_lt _))]
  · rintro ⟨i,rfl⟩;exact emitted_ok ok i

theorem guard_exact {n : Nat} {w : U} (ok : w.toNat=n) (p : List Line) :
    guardTape w p=1 ↔ ∃ q : List (Test (Fin n)), encode q=p := by
  constructor
  · induction p with
    | nil => intro;exact ⟨[],rfl⟩
    | cons t p ih =>
      intro h
      obtain ⟨a,b⟩:=(both_ok _ _).mp h
      obtain ⟨i,rfl⟩:=(decode_line ok t).mp a
      obtain ⟨q,rfl⟩:=ih b
      exact ⟨i::q,rfl⟩
  · rintro ⟨q,rfl⟩
    induction q with
    | nil => rfl
    | cons i p ih => exact (both_ok _ _).mpr ⟨emitted_ok ok i,ih⟩

theorem emit_unique {n : Nat} (cap : n<UInt64.size) {i j : Test (Fin n)}
    (e : emit i=emit j) : i=j := by
  have y:= token_unique (p:=i.yes) (q:=j.yes) |>.mp (congrArg Line.high e)
  have f:= token_unique (p:=i.no) (q:=j.no) |>.mp (congrArg Line.low e)
  have z : (UInt64.ofNat i.wire.val).toNat=(UInt64.ofNat j.wire.val).toNat :=
    congrArg UInt64.toNat (congrArg Line.wire e)
  rw [word_read (Nat.lt_trans i.wire.isLt cap),word_read (Nat.lt_trans j.wire.isLt cap)] at z
  have w : i.wire=j.wire := Fin.ext z
  cases i; cases j
  dsimp only at y f w
  cases y;cases f;cases w
  rfl

theorem encode_unique {n : Nat} (cap : n<UInt64.size) {p q : List (Test (Fin n))}
    (e : encode p=encode q) : p=q := by
  induction p generalizing q with
  | nil => cases q with
    | nil => rfl
    | cons i q => exact False.elim ((by decide : (0:Nat)≠1) (congrArg (fun z => match z with | [] => 0 | _::_ => 1) e))
  | cons i p ih =>
    cases q with
    | nil => exact False.elim ((by decide : (0:Nat)≠1) (congrArg (fun z => match z with | [] => 0 | _::_ => 1) e.symm))
    | cons j q =>
      have u : emit i=emit j := congrArg (fun z => match z with | [] => emit i | a::_ => a) e
      have r : encode p=encode q := congrArg List.tail e
      rw [emit_unique cap u,ih r]
end
end CircuitMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CircuitMeter
open CircuitFacts CircuitFacts.Kit
section
def digit (b : Bool) : U := if b then 1 else 0
def guardBits (x : U → U) : Nat → U
  | 0 => 1
  | n+1 => valid (guardBits x n) (bit (x (UInt64.ofNat n)))

def Mirrors {n : Nat} (x : U → U) (v : Fin n → Bool) : Prop :=
  ∀ i, x (UInt64.ofNat i.val)=digit (v i)

theorem bool_digit (b : Bool) : (digit b).toNat<2 := by cases b <;> decide

theorem bool_cancel {a b : Bool} (h : digit a=digit b) : a=b := by
  cases a <;> cases b
  · rfl
  · exact False.elim ((by decide : (0:U)≠1) h)
  · exact False.elim ((by decide : (0:U)≠1) h.symm)
  · rfl

theorem guard_each (x : U → U) (n : Nat) :
    guardBits x n=1 ↔ ∀ i : Nat, i<n → (x (UInt64.ofNat i)).toNat<2 := by
  induction n with
  | zero =>
    exact ⟨fun _ i hi => False.elim (Nat.not_lt_zero i hi),fun _ => rfl⟩
  | succ n ih =>
    constructor
    · intro h i hi
      obtain ⟨a,b⟩:=(both_ok _ _).mp h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hi) with k|k
      · exact ih.mp a i k
      · rw [k]; exact (bit_ok _).mp b
    · intro h
      exact (both_ok _ _).mpr ⟨ih.mpr fun i hi => h i (Nat.lt_succ_of_lt hi),
        (bit_ok _).mpr (h n (Nat.lt_succ_self _))⟩

theorem bit_image (x : U → U) (n : Nat) :
    guardBits x n=1 ↔ ∃ v : Fin n → Bool, Mirrors x v := by
  constructor
  · intro h
    refine ⟨fun i => if x (UInt64.ofNat i.val)=0 then false else true,?_⟩
    intro i
    dsimp only
    rcases bit_cases ((guard_each _ _).mp h _ i.isLt) with eqn|eqn <;> rw [eqn] <;> rfl
  · rintro ⟨v,h⟩
    apply (guard_each _ _).mpr
    intro i hi
    have e : x (UInt64.ofNat i)=digit (v ⟨i,hi⟩) := h ⟨i,hi⟩
    rw [e]
    exact bool_digit _

theorem mirrors_unique {n : Nat} {x : U → U} {v u : Fin n → Bool}
    (h : Mirrors x v) (k : Mirrors x u) (i : Fin n) : v i=u i :=
  bool_cancel ((h i).symm.trans (k i))

def bits {n : Nat} (v : Fin n → Bool) (x : U) : U :=
  if h : x.toNat<n then digit (v ⟨x.toNat,h⟩) else 0

theorem any_input {n : Nat} (cap : n<UInt64.size) (v : Fin n → Bool) : Mirrors (bits v) v := by
  intro i
  have e:=word_read (Nat.lt_trans i.isLt cap)
  have he : (UInt64.ofNat i.val).toNat<n := by rw [e];exact i.isLt
  rw [bits,difPos he]
  exact congrArg digit (congrArg v (Fin.ext e))

def fetch (x : U → U) (t : Line) : U := choose (x t.wire) t.high t.low

def scan (x : U → U) : List Line → U → U
  | [],s => s
  | t::p,s => read (unpack (fetch x t)) (scan x p s)

def rewind (x : U → U) : List Line → U → U
  | [],s => s
  | t::p,s => rewind x p (prior (unpack (fetch x t)) s)

theorem fetch_ok {n : Nat} {x : U → U} {v : Fin n → Bool} (h : Mirrors x v)
    (i : Test (Fin n)) : fetch x (emit i)=token (pick v i) := by
  change choose (x (UInt64.ofNat i.wire.val)) (token i.yes) (token i.no)=_
  rw [h];unfold pick select;cases v i.wire <;> rfl

theorem scan_ok {n : Nat} {x : U → U} {v : Fin n → Bool} (h : Mirrors x v)
    (p : List (Test (Fin n))) {s : U} (ok : s.toNat<5) :
    scan x (encode p) s=pulse (run v p) s := by
  induction p with
  | nil => exact (act_noop ok).symm
  | cons i p ih =>
    rw [encode,scan,ih,fetch_ok h,packed_read,run,act_join _ _ ok]

theorem rewind_ok {n : Nat} {x : U → U} {v : Fin n → Bool} (h : Mirrors x v)
    (p : List (Test (Fin n))) {s : U} (ok : s.toNat<5) :
    rewind x (encode p) s=pulse (turn (run v p)) s := by
  induction p generalizing s with
  | nil => rw [run,turn_noop,act_noop ok];rfl
  | cons i p ih =>
    rw [encode,rewind,fetch_ok h,packed_back _ ok,ih (pulse_ok _ ok),run,turn_reverse,act_join _ _ ok]

theorem guarded_both (w : U) (x : U → U) (p : List Line) (s : U)
    (tape : guardTape w p=1) (source : guardBits x w.toNat=1) (lane : state s=1) :
    state (scan x p s)=1 ∧ state (rewind x p s)=1 ∧
    rewind x p (scan x p s)=s ∧ scan x p (rewind x p s)=s := by
  obtain ⟨q,rfl⟩:=(guard_exact (w:=w) rfl p).mp tape
  obtain ⟨v,h⟩:=(bit_image x w.toNat).mp source
  have ok:=(state_ok _).mp lane
  rw [scan_ok h _ ok,rewind_ok h _ ok,rewind_ok h _ (pulse_ok _ ok),scan_ok h _ (pulse_ok _ ok)]
  exact ⟨(state_ok _).mpr (pulse_ok _ ok),(state_ok _).mpr (pulse_ok _ ok),act_turn _ ok,act_return _ ok⟩
end
end CircuitMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CircuitMeter
open CircuitFacts CircuitFacts.Kit
section
def transport (p q : Switch) : Switch := join p (join q (turn p))
def commutator (p q : Switch) : Switch := join p (join q (join (turn p) (turn q)))

theorem transport_join (g p q : Switch) :
    transport g (join p q)=join (transport g p) (transport g q) := by
  unfold transport
  repeat' rw [join_assoc]
  rw [←join_assoc (turn g),turn_join,unit_join]

theorem transport_twice (p q g : Switch) :
    transport (join p q) g=transport p (transport q g) := by
  unfold transport
  rw [turn_reverse]
  repeat' rw [join_assoc]

theorem transport_unit (p : Switch) : transport p noop=noop := by
  rw [transport,unit_join,join_turn]

theorem transport_turn (p q : Switch) : transport p (turn q)=turn (transport p q) := by
  apply turn_unique
  rw [←transport_join,turn_join,transport_unit]

theorem transport_commutator (r p q : Switch) :
    transport r (commutator p q)=commutator (transport r p) (transport r q) := by
  rw [commutator,commutator,transport_join,transport_join,transport_join,transport_turn,transport_turn]

theorem comm_unit (p : Switch) : commutator noop p=noop := by
  rw [commutator,unit_join,turn_noop,unit_join,join_turn]

theorem unit_comm (p : Switch) : commutator p noop=noop := by
  rw [commutator,unit_join,turn_noop,join_unit,join_turn]

def checkedPad (p : Pad) (h : Ready p) (ok : clean p=1) : Switch := ⟨p,h,(clean_exact _).mp ok⟩

def rotate : Switch := checkedPad ⟨1,2,3,4,0⟩ ⟨by decide,by decide,by decide,by decide,by decide⟩ rfl
def leftKey : Switch := checkedPad ⟨0,2,1,4,3⟩ ⟨by decide,by decide,by decide,by decide,by decide⟩ rfl
def rightKey : Switch := checkedPad ⟨0,1,4,2,3⟩ ⟨by decide,by decide,by decide,by decide,by decide⟩ rfl
def leftArm : Switch := checkedPad ⟨2,4,1,0,3⟩ ⟨by decide,by decide,by decide,by decide,by decide⟩ rfl
def rightArm : Switch := checkedPad ⟨1,4,3,0,2⟩ ⟨by decide,by decide,by decide,by decide,by decide⟩ rfl

theorem concrete_codes :
    token noop=2930 ∧ token rotate=586 ∧ token leftKey=2410 ∧ token rightKey=2230 ∧
    token leftArm=1922 ∧ token rightArm=1346 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem arm_left : transport leftKey rotate=leftArm :=
  switch_ext (pad_equal rfl rfl rfl rfl rfl)
theorem arm_right : transport rightKey rotate=rightArm :=
  switch_ext (pad_equal rfl rfl rfl rfl rfl)
theorem arm_comm : commutator leftArm rightArm=rotate :=
  switch_ext (pad_equal rfl rfl rfl rfl rfl)

def label (p : Switch) : Switch := transport p rotate

theorem nontrivial {s : U} (h : s.toNat<5) : pulse rotate s≠s := by
  rcases lane_cases h with rfl|rfl|rfl|rfl|rfl <;> decide

theorem transport_at (p q : Switch) {s : U} (h : s.toNat<5) :
    pulse (transport p q) (pulse p s)=pulse p (pulse q s) := by
  rw [transport,act_join _ _ (pulse_ok _ h),act_join _ _ (pulse_ok _ h),act_turn _ h]

theorem label_motion (p : Switch) {s : U} (h : s.toNat<5) :
    pulse (label p) s≠s := by
  let t:=pulse (turn p) s
  have ht:=pulse_ok (turn p) h
  have e : pulse p t=s := act_return p h
  rw [←e,label,transport_at _ _ ht]
  intro eqn
  exact nontrivial ht (p.ok.2 _ _ (pulse_ok rotate ht) ht eqn)

theorem label_comm (p : Switch) :
    commutator (label (join p leftKey)) (label (join p rightKey))=label p := by
  unfold label
  rw [transport_twice,transport_twice,arm_left,arm_right,←transport_commutator,arm_comm]

theorem and_gate (p : Switch) (a b : Bool) :
    commutator (select a (label (join p leftKey)) noop) (select b (label (join p rightKey)) noop)=
    select (a && b) (label p) noop := by
  cases a <;> cases b
  · exact comm_unit _
  · exact comm_unit _
  · exact unit_comm _
  · exact label_comm p

theorem not_gate (p : Switch) (a : Bool) :
    join (label p) (turn (select a (label p) noop))=select (!a) (label p) noop := by
  cases a
  · exact (congrArg (join (label p)) turn_noop).trans (join_unit _)
  · exact join_turn _
end
end CircuitMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CircuitMeter
open CircuitFacts CircuitFacts.Kit
section
inductive Circuit (I : Type)
  | leaf (i : I)
  | neg (a : Circuit I)
  | meet (a b : Circuit I)
  | either (a b : Circuit I)

def evaluate {I : Type} (x : I → Bool) : Circuit I → Bool
  | .leaf i => x i
  | .neg a => !(evaluate x a)
  | .meet a b => evaluate x a && evaluate x b
  | .either a b => evaluate x a || evaluate x b

def slots (a b : Nat) : Nat := a+(b+(a+b))

def cost {I : Type} : Circuit I → Nat
  | .leaf _ => 1
  | .neg a => cost a
  | .meet a b => slots (cost a) (cost b)
  | .either a b => slots (cost a) (cost b)

def opposite {I : Type} (r : Switch) (p : List (Test I)) := premultiply (label r) (invert p)
def weave {I : Type} (p q : List (Test I)) := p ++ (q ++ (invert p ++ invert q))

def build {I : Type} : Circuit I → Switch → List (Test I)
  | .leaf i,r => [⟨i,label r,noop⟩]
  | .neg a,r => opposite r (build a r)
  | .meet a b,r => weave (build a (join r leftKey)) (build b (join r rightKey))
  | .either a b,r =>
    let l:=join r leftKey
    let h:=join r rightKey
    opposite r (weave (opposite l (build a l)) (opposite h (build b h)))

theorem opposite_length {I : Type} (r : Switch) (p : List (Test I)) : (opposite r p).length=p.length := by
  rw [opposite,premultiply_length,invert_length]

theorem weave_length {I : Type} (p q : List (Test I)) :
    (weave p q).length=slots p.length q.length := by
  rw [weave,join_length,join_length,join_length,invert_length,invert_length];rfl

theorem slots_nonempty {a : Nat} (h : 0<a) (b : Nat) : 0<slots a b :=
  Nat.lt_of_lt_of_le h (leAddRight _ _)

theorem cost_positive {I : Type} (c : Circuit I) : 0<cost c := by
  induction c with
  | leaf => exact Nat.zero_lt_succ _
  | neg _ ih => exact ih
  | meet _ _ ih _ => exact slots_nonempty ih _
  | either _ _ ih _ => exact slots_nonempty ih _

theorem build_length {I : Type} (c : Circuit I) (r : Switch) : (build c r).length=cost c := by
  induction c generalizing r with
  | leaf => rfl
  | neg a ih => rw [build,opposite_length,ih,cost]
  | meet a b l h => rw [build,weave_length,l,h,cost]
  | either a b l h => rw [build,opposite_length,weave_length,opposite_length,opposite_length,l,h,cost]

theorem build_nonempty {I : Type} (c : Circuit I) (r : Switch) : 0<(build c r).length := by
  rw [build_length];exact cost_positive _

theorem opposite_value {I : Type} (r : Switch) (p : List (Test I)) (x : I → Bool) (a : Bool)
    (h : 0<p.length) (ok : run x p=select a (label r) noop) :
    run x (opposite r p)=select (!a) (label r) noop := by
  have cap : 0<(invert p).length := by rw [invert_length];exact h
  rw [opposite,premultiply_run _ _ _ cap,run_inverse,ok,not_gate]

theorem weave_value {I : Type} (x : I → Bool) (p q : List (Test I)) :
    run x (weave p q)=commutator (run x p) (run x q) := by
  rw [weave,append_run,append_run,append_run,run_inverse,run_inverse];rfl

theorem de_morgan (a b : Bool) : (!(!a && !b))=(a || b) := by cases a <;> cases b <;> rfl

theorem compile_exact {I : Type} (x : I → Bool) (c : Circuit I) (r : Switch) :
    run x (build c r)=select (evaluate x c) (label r) noop := by
  induction c generalizing r with
  | leaf i => exact join_unit _
  | neg a ih => exact opposite_value r _ _ _ (build_nonempty a r) (ih r)
  | meet a b l h => rw [build,weave_value,l,h,and_gate,evaluate]
  | either a b l h =>
    let g:=join r leftKey
    let k:=join r rightKey
    have low:=opposite_value g _ _ _ (build_nonempty a g) (l g)
    have high:=opposite_value k _ _ _ (build_nonempty b k) (h k)
    let w:=weave (opposite g (build a g)) (opposite k (build b k))
    have cap : 0<w.length := by
      rw [weave_length,opposite_length]
      exact slots_nonempty (build_nonempty a g) _
    have seen : run x w=select (!evaluate x a && !evaluate x b) (label r) noop := by
      rw [weave_value,low,high]
      exact and_gate r _ _
    have u:=opposite_value r w x _ cap seen
    rw [de_morgan] at u
    exact u
end
end CircuitMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CircuitMeter
open CircuitFacts CircuitFacts.Kit
section
def taller (a b : Nat) : Nat := if a≤b then b else a

theorem taller_bounds (a b : Nat) : a≤taller a b ∧ b≤taller a b := by
  unfold taller
  split
  · rename_i h;exact ⟨h,Nat.le_refl _⟩
  · rename_i h;exact ⟨Nat.le_refl _,Nat.le_of_lt (ltOfNotLe h)⟩

def height {I : Type} : Circuit I → Nat
  | .leaf _ => 0
  | .neg a => height a+1
  | .meet a b => taller (height a) (height b)+1
  | .either a b => taller (height a) (height b)+1

theorem four_steps (a : Nat) : slots a a=a*4 := by
  rw [slots,←Nat.add_assoc]
  exact ((addMul 2 2 a).trans (by rw [twoMul])).symm.trans (Nat.mul_comm 4 a)

theorem power_order {a b : Nat} (h : a≤b) : 4^a≤4^b := Nat.pow_le_pow_right (by decide) h

theorem slots_bound {a b l r : Nat} (x : a≤4^l) (y : b≤4^r) :
    slots a b≤4^(taller l r+1) := by
  have g:=taller_bounds l r
  have u:=Nat.le_trans x (power_order g.1)
  have v:=Nat.le_trans y (power_order g.2)
  rw [Nat.pow_succ,←four_steps]
  exact Nat.add_le_add u (Nat.add_le_add v (Nat.add_le_add u v))

theorem cost_bound {I : Type} (c : Circuit I) : cost c≤4^height c := by
  induction c with
  | leaf => exact Nat.le_refl _
  | neg a ih => exact Nat.le_trans ih (power_order (Nat.le_succ _))
  | meet _ _ x y => exact slots_bound x y
  | either _ _ x y => exact slots_bound x y

def fullTree {I : Type} (i : I) : Nat → Circuit I
  | 0 => .leaf i
  | d+1 => .meet (fullTree i d) (fullTree i d)

theorem height_full {I : Type} (i : I) (d : Nat) : height (fullTree i d)=d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [fullTree,height,ih,taller,ifPos (Nat.le_refl _)]

theorem cost_full {I : Type} (i : I) (d : Nat) : cost (fullTree i d)=4^d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [fullTree,cost,ih,four_steps,Nat.pow_succ]

theorem truth_full {I : Type} (x : I → Bool) (i : I) (d : Nat) :
    evaluate x (fullTree i d)=x i := by
  induction d with
  | zero => rfl
  | succ d ih => rw [fullTree,evaluate,ih];cases x i <;> rfl

def strand {I : Type} (i : I) : Nat → Circuit I
  | 0 => .leaf i
  | d+1 => .neg (strand i d)

theorem slim_cost {I : Type} (i : I) (d : Nat) :
    height (strand i d)=d ∧ cost (strand i d)=1 := by
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih => exact ⟨congrArg Nat.succ ih.1,ih.2⟩

theorem size_window {I : Type} (i : I) (d capacity stride : Nat) :
    (∀ c : Circuit I, height c≤d → cost c*stride<capacity) ↔ 4^d*stride<capacity := by
  constructor
  · intro h
    have e:= h (fullTree i d) (Nat.le_of_eq (height_full i d))
    rw [cost_full] at e
    exact e
  · intro h c k
    exact Nat.lt_of_le_of_lt (mulLeMulRight stride (Nat.le_trans (cost_bound c) (power_order k))) h

theorem exact_threshold {capacity stride k : Nat} (fits : 4^k*stride<capacity)
    (miss : capacity≤4^(k+1)*stride) (d : Nat) : 4^d*stride<capacity ↔ d≤k := by
  constructor
  · intro h
    apply leOfNotLt
    intro e
    exact notLeOfLt h (Nat.le_trans miss (mulLeMulRight stride (power_order e)))
  · intro h
    exact Nat.lt_of_le_of_lt (mulLeMulRight stride (power_order h)) fits

theorem count_range (d : Nat) : 4^d<UInt64.size ↔ d≤31 := by
  have h:= exact_threshold (capacity:=UInt64.size) (stride:=1) (k:=31) (by decide) (by decide) d
  rw [Nat.mul_one] at h;exact h

theorem byte_range (d : Nat) : 4^d*24<UInt64.size ↔ d≤29 :=
  exact_threshold (by decide) (by decide) d

theorem byte_range32 (d : Nat) : 4^d*24<4294967296 ↔ d≤13 :=
  exact_threshold (by decide) (by decide) d
end
end CircuitMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CircuitMeter
open CircuitFacts CircuitFacts.Kit
section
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

def mergeCount (a b : Count) : Count :=
  let t:=addCount a b
  addCount t t

theorem merge_exact {a b : Nat} {x y : Count} (ha : reports x a) (hb : reports y b) :
    reports (mergeCount x y) (slots a b) := by
  have k:=combine_count ha hb
  rw [slots,←Nat.add_assoc]
  exact combine_count k k

def plan {I : Type} : Circuit I → Count
  | .leaf _ => ⟨1,1⟩
  | .neg a => plan a
  | .meet a b => mergeCount (plan a) (plan b)
  | .either a b => mergeCount (plan a) (plan b)

theorem plan_exact {I : Type} (c : Circuit I) : reports (plan c) (cost c) := by
  induction c with
  | leaf => exact ⟨rfl,⟨fun _ => (by decide : 1<UInt64.size),fun _ => rfl⟩⟩
  | neg _ ih => exact ih
  | meet _ _ ih k => exact merge_exact ih k
  | either _ _ ih k => exact merge_exact ih k

theorem plan_true {I : Type} (c : Circuit I) :
    (plan c).low.toNat=cost c ↔ (plan c).ok=1 := by
  have h:=plan_exact c
  constructor
  · intro e
    apply h.2.mpr
    rw [←e]
    exact UInt64.toNat_lt _
  exact fun e => read_count h (h.2.mp e)
end
end CircuitMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CircuitMeter
open CircuitFacts CircuitFacts.Kit
section
def evolve {A : Type} (op : A → A → A) (a : A) (v : Nat → A) : Nat → A
  | 0 => a
  | n+1 => op (v n) (evolve op a v n)

theorem ordered_balance {A : Type} (op : A → A → A) (one : A)
    (base : ∀ a, op one a=a) (associative : ∀ a b c, op (op a b) c=op a (op b c))
    (p v : Nat → A) (N : Nat) :
    (∀ i, i<N → p (i+1)=op (v i) (p i)) ↔
    ∀ n, n≤N → p n=op (evolve op one v n) (p 0) := by
  constructor
  · intro step n
    induction n with
    | zero => intro; exact (base _).symm
    | succ n ih =>
      intro h
      rw [step n h,evolve,associative,←ih (Nat.le_of_succ_le h)]
  · intro all i hi
    have q:=all (i+1) hi
    rw [evolve,associative,←all i (Nat.le_of_lt hi)] at q
    exact q

theorem action_balance (s : Nat → U) (v : Nat → Switch) (N : Nat) (ok : (s 0).toNat<5) :
    (∀ i, i<N → s (i+1)=pulse (v i) (s i)) ↔
    ∀ n, n≤N → s n=pulse (evolve join noop v n) (s 0) := by
  constructor
  · intro step n
    induction n with
    | zero => intro;exact (act_noop ok).symm
    | succ n ih =>
      intro h
      rw [step n h,evolve,act_join _ _ ok,←ih (Nat.le_of_succ_le h)]
  · intro all i hi
    have q:=all (i+1) hi
    rw [evolve,act_join _ _ ok,←all i (Nat.le_of_lt hi)] at q
    exact q

theorem path_switch (p v : Nat → Switch) (N : Nat) :
    (∀ i, i<N → p (i+1)=join (v i) (p i)) ↔
    ∀ n, n≤N → p n=join (evolve join noop v n) (p 0) :=
  ordered_balance join noop unit_join join_assoc p v N

theorem state_recovery (s : Nat → U) (v : Nat → Switch) (N : Nat) (ok : (s 0).toNat<5)
    (path : ∀ i, i<N → s (i+1)=pulse (v i) (s i)) :
    ∀ n, n≤N → (s n).toNat<5 ∧ pulse (turn (evolve join noop v n)) (s n)=s 0 := by
  intro n h
  have u:=(action_balance s v N ok).mp path n h
  constructor
  · rw [u];exact pulse_ok _ ok
  · rw [u];exact act_turn _ ok

theorem observed_wire {p q : Switch} {s : U}
    (apart : pulse p s≠pulse q s) (a b : Bool) :
    pulse (select a p q) s=pulse (select b p q) s ↔ a=b := by
  constructor
  · intro e
    cases a <;> cases b
    · rfl
    · exact False.elim (apart e.symm)
    · exact False.elim (apart e)
    · rfl
  · intro e;rw [e]

theorem invisible_wire {p q : Switch} {s : U} (sameStep : pulse p s=pulse q s) (a b : Bool) :
    pulse (select a p q) s=pulse (select b p q) s := by
  cases a <;> cases b
  · rfl
  · exact sameStep.symm
  · exact sameStep
  · rfl

theorem wire_test (p q : Switch) (s : U) :
    (∀ a b, pulse (select a p q) s=pulse (select b p q) s → a=b) ↔ pulse p s≠pulse q s := by
  constructor
  · intro separate e
    exact (by decide : true≠false) (separate true false e)
  · intro h a b
    exact (observed_wire h a b).mp

def changed (s t : U) : U := flip (same s t)

theorem changed_truth (r : Switch) (s : U) (h : s.toNat<5) (b : Bool) :
    changed s (pulse (select b (label r) noop) s)=digit b := by
  cases b
  · change changed s (pulse noop s)=_
    rw [act_noop h,changed,same,ifPos rfl];rfl
  · change changed s (pulse (label r) s)=_
    rw [changed,same,ifNeg (fun e => label_motion r h e.symm)];rfl

theorem concrete_truth {n : Nat} {x : U → U} {v : Fin n → Bool} (h : Mirrors x v)
    (c : Circuit (Fin n)) (r : Switch) {s : U} (ok : s.toNat<5) :
    changed s (scan x (encode (build c r)) s)=digit (evaluate v c) := by
  rw [scan_ok h _ ok,compile_exact]
  exact changed_truth _ _ ok _
end
end CircuitMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CircuitMeter
open CircuitFacts CircuitFacts.Kit
section
def doubles (x : Count) : Count := addCount x x
def bytes (x : Count) : Count := doubles (doubles (doubles (addCount (doubles x) x)))

theorem twice_report {x : Count} {n : Nat} (h : reports x n) : reports (doubles x) (n*2) := by
  have two : n*2=n+n := (Nat.mul_comm _ _).trans (twoMul _)
  rw [two]
  exact combine_count h h

theorem size_report {x : Count} {n : Nat} (h : reports x n) : reports (bytes x) (n*24) := by
  have t:=twice_report (twice_report (twice_report (combine_count (twice_report h) h)))
  rw [←Nat.mul_succ,mulAssoc,mulAssoc,mulAssoc] at t
  exact t

theorem byte_guard {n : Nat} {x : Count} (h : reports x n) (capacity : U) :
    (bytes x).ok=1 ∧ (bytes x).low.toNat≤capacity.toNat ↔ n*24≤capacity.toNat := by
  have q:=size_report h
  constructor
  · rintro ⟨a,b⟩
    rw [read_count q (q.2.mp a)] at b;exact b
  · intro b
    have cap:=Nat.lt_of_le_of_lt b (UInt64.toNat_lt _)
    rw [read_count q cap]
    exact ⟨q.2.mpr cap,b⟩

def sequenceCount (x : Count) (w : Nat → Count) : Nat → Count
  | 0 => x
  | k+1 => addCount (sequenceCount x w k) (w k)

theorem flow_count {start : Nat} {x : Count} {f : Nat → Nat} {w : Nat → Count} (k : Nat)
    (source : reports x start) (line : ∀ i, i<k → reports (w i) (f i)) :
    reports (sequenceCount x w k) (start+sumTo k f) := by
  induction k with
  | zero => exact source
  | succ k ih =>
    change reports _ (start+(sumTo k f+f k))
    rw [←Nat.add_assoc]
    exact combine_count (ih fun i h => line i (Nat.lt_succ_of_lt h)) (line k (Nat.lt_succ_self _))

theorem all_le {f : Nat → Nat} {i j : Nat} (h : i≤j) : sumTo i f≤sumTo j f := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (leAddRight _ _)

theorem final_covers_all {start : Nat} {x : Count} {f : Nat → Nat} {w : Nat → Count} (k : Nat)
    (source : reports x start) (line : ∀ i, i<k → reports (w i) (f i)) :
    (sequenceCount x w k).ok=1 ↔
      ∀ j, j≤k → (sequenceCount x w j).low.toNat=start+sumTo j f := by
  constructor
  · intro h j hj
    have top:=((flow_count k source line).2.mp h)
    have cap:=Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_refl _) (all_le hj)) top
    exact read_count (flow_count j source (fun i hi => line i (Nat.lt_of_lt_of_le hi hj))) cap
  · intro h
    apply (flow_count k source line).2.mpr
    rw [←h k (Nat.le_refl _)]
    exact UInt64.toNat_lt _

theorem sequence_inverse {start : Nat} {x : Count} {f : Nat → Nat} {w : Nat → Count} (k : Nat)
    (source : reports x start) (line : ∀ i, i<k → reports (w i) (f i))
    (ok : (sequenceCount x w k).ok=1) :
    (sequenceCount x w k).low.toNat-sumTo k f=start :=
  subEqOfEqAdd ((final_covers_all k source line).mp ok k (Nat.le_refl _))

theorem circuit_volume {n : Nat} (c : Circuit (Fin n)) (r : Switch) :
    reports (plan c) (encode (build c r)).length ∧
    reports (bytes (plan c)) ((encode (build c r)).length*24) := by
  rw [encoded_length,build_length]
  exact ⟨plan_exact _,size_report (plan_exact _)⟩

theorem volume_iff {n : Nat} (c : Circuit (Fin n)) (r : Switch) (capacity : U) :
    (bytes (plan c)).ok=1 ∧ (bytes (plan c)).low.toNat≤capacity.toNat ↔
    (encode (build c r)).length*24≤capacity.toNat := byte_guard (circuit_volume c r).1 capacity
end
end CircuitMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CircuitMeter
open CircuitFacts CircuitFacts.Kit
section
theorem simultaneous {n : Nat} {w : U} (ok : w.toNat=n) (v : Fin n → Bool)
    (c : Circuit (Fin n)) (r : Switch) (s : U) (cap : s.toNat<5) :
    let q:=encode (build c r)
    let x:=bits v
    guardTape w q=1 ∧ guardBits x n=1 ∧
    changed s (scan x q s)=digit (evaluate v c) ∧
    rewind x q (scan x q s)=s ∧ scan x q (rewind x q s)=s ∧
    q.length≤4^height c ∧
    (plan c).low.toNat=q.length%UInt64.size ∧
    ((plan c).ok=1 ↔ q.length<UInt64.size) ∧
    ((bytes (plan c)).ok=1 ↔ q.length*24<UInt64.size) := by
  have within : n<UInt64.size := by rw [←ok];exact UInt64.toNat_lt _
  have x:=any_input within v
  have t : guardTape w (encode (build c r))=1 := (guard_exact ok _).mpr ⟨_,rfl⟩
  have b : guardBits (bits v) n=1 := (bit_image _ _).mpr ⟨v,x⟩
  have u : guardBits (bits v) w.toNat=1 := by rw [ok];exact b
  have z:=guarded_both _ _ _ _ t u ((state_ok _).mpr cap)
  have size:=circuit_volume c r
  refine ⟨t,b,concrete_truth x c r cap,z.2.2.1,z.2.2.2,?_,size.1.1,size.1.2,size.2.2⟩
  rw [encoded_length,build_length];exact cost_bound c

theorem admissible {w : U} {p : List Line} {x : U → U} :
    guardTape w p=1 ∧ guardBits x w.toNat=1 ↔
    ∃ q : List (Test (Fin w.toNat)), ∃ v : Fin w.toNat → Bool, encode q=p ∧ Mirrors x v ∧
      (∀ s : U, s.toNat<5 → scan x p s=pulse (run v q) s ∧ rewind x p s=pulse (turn (run v q)) s) ∧
      (∀ z : List (Test (Fin w.toNat)), encode z=p → z=q) ∧
      (∀ b : Fin w.toNat → Bool, Mirrors x b → ∀ i, b i=v i) := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨q,rfl⟩:=(guard_exact (w:=w) rfl _).mp t
    obtain ⟨v,s⟩:=(bit_image _ _).mp h
    exact ⟨q,v,rfl,s,fun _ k => ⟨scan_ok s _ k,rewind_ok s _ k⟩,
      fun _ e => encode_unique (UInt64.toNat_lt _) e,fun _ e => mirrors_unique e s⟩
  · rintro ⟨q,v,e,h,_⟩
    exact ⟨(guard_exact (w:=w) rfl _).mpr ⟨q,e⟩,(bit_image _ _).mpr ⟨v,h⟩⟩

theorem same_result {n : Nat} (cap : n<UInt64.size) (r : Switch)
    (a b : Circuit (Fin n)) {s : U} (h : s.toNat<5) :
    (∀ v, evaluate v a=evaluate v b) ↔
    (∀ v : Fin n → Bool, scan (bits v) (encode (build a r)) s=scan (bits v) (encode (build b r)) s) := by
  constructor
  · intro eqn v
    rw [scan_ok (any_input cap v) _ h,scan_ok (any_input cap v) _ h,compile_exact,compile_exact,eqn]
  · intro eqn v
    have e:=congrArg (changed s) (eqn v)
    rw [concrete_truth (any_input cap v) _ _ h,concrete_truth (any_input cap v) _ _ h] at e
    exact bool_cancel e

theorem full_resource {I : Type} (i : I) (d : Nat) :
    ((plan (fullTree i d)).ok=1 ↔ d≤31) ∧ ((bytes (plan (fullTree i d))).ok=1 ↔ d≤29) := by
  have own:=plan_exact (fullTree i d)
  rw [cost_full] at own
  exact ⟨own.2.trans (count_range d),(size_report own).2.trans (byte_range d)⟩

theorem height_guarantee (n : Nat) (i : Fin n) (d : Nat) (r : Switch) :
    (∀ c : Circuit (Fin n), height c≤d → (encode (build c r)).length*24<UInt64.size) ↔ d≤29 := by
  constructor
  · intro h
    have v:=h (fullTree i d) (Nat.le_of_eq (height_full i d))
    rw [encoded_length,build_length,cost_full] at v
    exact (byte_range d).mp v
  · intro ok c g
    rw [encoded_length,build_length]
    exact (size_window i d _ _).mpr ((byte_range d).mpr ok) c g
end
end CircuitMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CircuitMeter
open CircuitFacts CircuitFacts.Kit
section
def atStep {I : Type} (x : I → Bool) : List (Test I) → Nat → Switch
  | [],_ => noop
  | i::p,k => if k<p.length then atStep x p k else pick x i

theorem step_prefix {I : Type} (x : I → Bool) (i : Test I) (p : List (Test I)) {k : Nat}
    (cap : k≤p.length) :
    evolve join noop (atStep x (i::p)) k=evolve join noop (atStep x p) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have u : atStep x (i::p) k=atStep x p k := ifPos (show k<p.length from cap)
    rw [evolve,evolve,u,ih (Nat.le_of_succ_le cap)]

theorem full_clock {I : Type} (x : I → Bool) (p : List (Test I)) :
    evolve join noop (atStep x p) p.length=run x p := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    have u : atStep x (i::p) p.length=pick x i := ifNeg (notLtOfLe (Nat.le_refl _))
    change join (atStep x (i::p) p.length) (evolve join noop (atStep x (i::p)) p.length)=_
    rw [u,step_prefix _ _ _ (Nat.le_refl _),ih,run]

theorem clock_cut {I : Type} (x : I → Bool) (p : List (Test I)) {k : Nat}
    (cap : k≤p.length) :
    ∃ a b, p=a++b ∧ b.length=k ∧ evolve join noop (atStep x p) k=run x b := by
  induction p with
  | nil =>
    have nz:=leAntisymm cap (Nat.zero_le _)
    rw [nz]
    exact ⟨[],[],rfl,rfl,rfl⟩
  | cons i p ih =>
    rcases Nat.lt_or_eq_of_le cap with less|eqn
    · have h : k≤p.length := Nat.le_of_succ_le_succ less
      obtain ⟨a,b,e,f,g⟩:=ih h
      exact ⟨i::a,b,congrArg (List.cons i) e,f,(step_prefix _ _ _ h).trans g⟩
    · rw [eqn]
      exact ⟨[],i::p,rfl,rfl,full_clock _ _⟩

def occupied (lane stateWord : U) : Nat := (same lane stateWord).toNat

theorem occupancy_step (a b c : U) :
    c=b ↔ ∀ t : U, occupied t c+occupied t a=occupied t a+occupied t b := by
  constructor
  · intro h t;rw [h,Nat.add_comm]
  · intro h
    have e:= h c
    rw [Nat.add_comm (occupied c a)] at e
    have u:= addRightCancel e
    have eqn : same c b=same c c := UInt64.toNat_inj.mp u.symm
    have w : same c b=1 := eqn.trans ((same_ok _ _).mpr rfl)
    exact (same_ok _ _).mp w

theorem occupancy_balance (s : Nat → U) (v : Nat → Switch) (N : Nat) :
    (∀ i, i<N → s (i+1)=pulse (v i) (s i)) ↔
    ∀ t : U, ∀ k, k≤N →
      Balanced (fun j => occupied t (s j)) (fun j => occupied t (s j))
        (fun j => occupied t (pulse (v j) (s j))) k := by
  constructor
  · intro step t
    apply (finite_balance _ _ _ _).mp
    intro i hi
    exact (occupancy_step _ _ _).mp (step i hi) t
  · intro h i hi
    apply (occupancy_step (s i) _ _).mpr
    intro t
    exact (finite_balance _ _ _ _).mpr (h t) i hi

theorem clock_read {n : Nat} {x : U → U} {v : Fin n → Bool} (h : Mirrors x v)
    (p : List (Test (Fin n))) (s : Nat → U) (h0 : (s 0).toNat<5)
    (path : ∀ i, i<p.length → s (i+1)=pulse (atStep v p i) (s i)) :
    ∀ k, k≤p.length → ∃ a b, p=a++b ∧ b.length=k ∧
      scan x (encode b) (s 0)=s k ∧ rewind x (encode b) (s k)=s 0 := by
  intro k hk
  obtain ⟨a,b,e,f,g⟩:=clock_cut v p hk
  have pos:= (action_balance _ _ _ h0).mp path k hk
  have backAt :=state_recovery _ _ _ h0 path k hk
  rw [g] at pos backAt
  exact ⟨a,b,e,f,(scan_ok h b h0).trans pos.symm,(rewind_ok h b backAt.1).trans backAt.2⟩
end
end CircuitMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CircuitMeter
open CircuitFacts CircuitFacts.Kit
section
theorem swap_warning :
    pulse (join rotate leftKey) 0=1 ∧ pulse (join leftKey rotate) 0=2 := ⟨rfl,rfl⟩

theorem equal_lane_warning :
    token leftKey≠token rightKey ∧ pulse leftKey 0=pulse rightKey 0 ∧ pulse leftKey 1≠pulse rightKey 1 := by
  refine ⟨?_,rfl,?_⟩
  · exact (by decide : (2410:U)≠2230)
  · exact (by decide : (2:U)≠1)

theorem repeated_warning :
    commutator rotate rotate=noop := by
  unfold commutator
  rw [←join_assoc rotate (turn rotate),join_turn,unit_join,join_turn]

theorem duplicate_warning :
    code 0=1 ∧ clean ⟨0,0,0,0,0⟩=0 ∧ prior ⟨0,0,0,0,0⟩ 1=5 := ⟨rfl,rfl,rfl⟩

theorem outside_warning :
    code 3124=1 ∧ code 3125=0 ∧ state 4=1 ∧ state 5=0 ∧ limit 1 1=0 ∧
    choose 2 17 42=17 ∧ bit 2=0 ∧ flip (flip 2)=1 := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem empty_ok (w : U) (x : U → U) (s : U) :
    guardTape w []=1 ∧ scan x [] s=s ∧ rewind x [] s=s := ⟨rfl,rfl,rfl⟩

theorem empty_only (p : List Line) : guardTape 0 p=1 ↔ p=[] := by
  constructor
  · intro h
    obtain ⟨q,rfl⟩:=(guard_exact (w:=0) (n:=0) rfl _).mp h
    cases q with
    | nil => rfl
    | cons i _ => exact False.elim (Nat.not_lt_zero i.wire.val i.wire.isLt)
  · intro e;rw [e];rfl

theorem mask_warning :
    sum 18446744073709551615 1=0 ∧ carry 18446744073709551615 1=1 ∧
    sum 0 0=0 ∧ carry 0 0=0 := ⟨rfl,rfl,rfl,rfl⟩

theorem wrap_example {I : Type} (i : I) :
    (plan (fullTree i 32)).low=0 ∧ (plan (fullTree i 32)).ok≠1 ∧
    (plan (strand i 32)).low=1 ∧ (plan (strand i 32)).ok=1 := by
  have large:=plan_exact (fullTree i 32)
  rw [cost_full] at large
  have small:=plan_exact (strand i 32)
  rw [(slim_cost i 32).2] at small
  refine ⟨UInt64.toNat_inj.mp ?_,fun h => ?_,UInt64.toNat_inj.mp ?_,small.2.mpr (by decide)⟩
  · exact large.1.trans (by decide : 4^32%UInt64.size=(0:U).toNat)
  · exact (by decide : ¬4^32<UInt64.size) (large.2.mp h)
  · exact read_count small (by decide)

theorem no_cost_inference {I : Type} (i : I) :
    (∀ x, evaluate x (fullTree i 32)=evaluate x (.leaf i)) ∧
    cost (fullTree i 32)≠cost (.leaf i) := by
  refine ⟨fun x => truth_full x i 32,?_⟩
  rw [cost_full,cost]
  decide

theorem target_all (r : Switch) {s : U} (h : s.toNat<5) :
    pulse (label r) (pulse (label r) (pulse (label r) (pulse (label r) (pulse (label r) s))))=s := by
  have u : ∀ s : U, s.toNat<5 →
      pulse rotate (pulse rotate (pulse rotate (pulse rotate (pulse rotate s))))=s := by
    intro z hz
    rcases lane_cases hz with rfl|rfl|rfl|rfl|rfl <;> rfl
  have g : ∀ t : U, t.toNat<5 →
      pulse (label r) (pulse r t)=pulse r (pulse rotate t) := fun _ j => transport_at r rotate j
  have p := pulse_ok (turn r) h
  have a:=pulse_ok rotate p
  have b:=pulse_ok rotate a
  have c:=pulse_ok rotate b
  have d:=pulse_ok rotate c
  rw [←act_return r h,g _ p,g _ a,g _ b,g _ c,g _ d,u _ p]
end
end CircuitMeter
