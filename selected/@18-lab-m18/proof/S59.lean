set_option genInjectivity false
/-!
EXACT DECLARATION-LEVEL EXTRACT of a larger zero-import source (2549 lines; source sha256 prefixes: 17c89173553305db).
Kept: 150 target theorems and every declaration that their statements and proofs use.
Removed: all other declarations. The statement fingerprint of every target equals the one in the source.
Prose below was written for the full source and may mention declarations that are no longer present.
-/

set_option autoImplicit false
set_option genCtorIdx false
set_option maxHeartbeats 3600000
set_option maxRecDepth 100000
namespace ShellFacts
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

end Kit

namespace IntegerProof
theorem nCancel {a b : Nat} : (t : Nat) → a + t = b + t → a = b
  | 0, h => h | t + 1, h => nCancel t (Nat.succ.inj h)
theorem nMulAssoc (a b : Nat) : (c : Nat) → a * b * c = a * (b * c)
  | 0 => rfl | c + 1 => by rw [Nat.mul_succ, Nat.mul_succ, Nat.left_distrib, nMulAssoc a b c]
theorem nRightDistrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]
theorem nMulLeftComm (a b c : Nat) : a * (b * c) = b * (a * c) := by rw [← nMulAssoc, Nat.mul_comm a b, nMulAssoc]
local macro "nac" : tactic => `(tactic| (simp only [-eq_self, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]; rfl))
local macro "nring" : tactic => `(tactic| (simp only [-eq_self, Nat.left_distrib, nRightDistrib, nMulAssoc,
  Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_comm, nMulLeftComm, Nat.mul_zero, Nat.zero_mul,
  Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.one_mul]; rfl))

/-- Positive and negative parts; `Rep x a b` says `x = a - b`. -/
def pp : Int → Nat
  | .ofNat n => n | .negSucc _ => 0
def nn : Int → Nat
  | .ofNat _ => 0 | .negSucc n => n + 1
def Rep (x : Int) (a b : Nat) : Prop := pp x + b = nn x + a
theorem repSelf (x : Int) : Rep x (pp x) (nn x) := Nat.add_comm _ _
theorem rep0 : Rep 0 0 0 := rfl
theorem repSubNatNat : (a b : Nat) → Rep (Int.subNatNat a b) a b
  | 0, 0 => rfl
  | 0, b + 1 => Nat.zero_add (b + 1)
  | a + 1, 0 => by unfold Int.subNatNat; rw [Nat.zero_sub]; exact (Nat.zero_add (a + 1)).symm
  | a + 1, b + 1 => by
    have e : Int.subNatNat (a + 1) (b + 1) = Int.subNatNat a b := by
      unfold Int.subNatNat; rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
    rw [e]; exact congrArg Nat.succ (repSubNatNat a b)
theorem repMove {x : Int} {a b c d : Nat} (h : Rep x a b) (e : a + d = c + b) : Rep x c d :=
  nCancel b (by calc pp x + d + b = pp x + b + d := by nac
                  _ = nn x + (a + d) := by rw [h]; nac
                  _ = nn x + c + b := by rw [e]; nac)
theorem repAdd {x y : Int} {a b c d : Nat} (hx : Rep x a b) (hy : Rep y c d) : Rep (x + y) (a + c) (b + d) := by
  have h0 : Rep (x + y) (pp x + pp y) (nn x + nn y) := by
    cases x with
    | ofNat m => cases y with
      | ofNat n => exact (Nat.zero_add _).symm
      | negSucc n => show Rep (Int.subNatNat m (n + 1)) (m + 0) (0 + (n + 1)); rw [Nat.zero_add]; exact repSubNatNat _ _
    | negSucc m => cases y with
      | ofNat n => show Rep (Int.subNatNat n (m + 1)) (0 + n) ((m + 1) + 0); rw [Nat.zero_add]; exact repSubNatNat _ _
      | negSucc n => show 0 + ((m + 1) + (n + 1)) = (m + n + 1 + 1) + (0 + 0); nring
  apply repMove h0
  calc pp x + pp y + (b + d) = (pp x + b) + (pp y + d) := by nac
    _ = a + c + (nn x + nn y) := by rw [hx, hy]; nac
theorem repMul {x y : Int} {a b c d : Nat} (hx : Rep x a b) (hy : Rep y c d) :
    Rep (x * y) (a * c + b * d) (a * d + b * c) := by
  have pN (k : Nat) : pp (Int.negOfNat k) = 0 := by cases k <;> rfl
  have nN (k : Nat) : nn (Int.negOfNat k) = k := by cases k <;> rfl
  have h0 : Rep (x * y) (pp x * pp y + nn x * nn y) (pp x * nn y + nn x * pp y) := by
    cases x with
    | ofNat m => cases y with
      | ofNat n => show m * n + (m * 0 + 0 * n) = 0 + (m * n + 0 * 0); nring
      | negSucc n =>
        show pp (Int.negOfNat (m * (n + 1))) + (m * (n + 1) + 0 * 0) = nn (Int.negOfNat (m * (n + 1))) + (m * 0 + 0 * (n + 1))
        rw [pN, nN]; nring
    | negSucc m => cases y with
      | ofNat n =>
        show pp (Int.negOfNat ((m + 1) * n)) + (0 * 0 + (m + 1) * n) = nn (Int.negOfNat ((m + 1) * n)) + (0 * n + (m + 1) * 0)
        rw [pN, nN]; nring
      | negSucc n => show (m + 1) * (n + 1) + (0 * (n + 1) + (m + 1) * 0) = 0 + (0 * 0 + (m + 1) * (n + 1)); nring
  apply repMove h0
  apply nCancel (b * pp y + a * nn y)
  calc pp x * pp y + nn x * nn y + (a * d + b * c) + (b * pp y + a * nn y)
        = (pp x + b) * pp y + (nn x + a) * nn y + a * d + b * c := by nring
    _ = (nn x + a) * pp y + (pp x + b) * nn y + a * d + b * c := by rw [hx]
    _ = nn x * pp y + pp x * nn y + a * (pp y + d) + b * (nn y + c) := by nring
    _ = nn x * pp y + pp x * nn y + a * (nn y + c) + b * (pp y + d) := by rw [hy]
    _ = a * c + b * d + (pp x * nn y + nn x * pp y) + (b * pp y + a * nn y) := by nring
theorem repEq {x y : Int} {a b c d : Nat} (hx : Rep x a b) (hy : Rep y c d) (e : a + d = c + b) : x = y := by
  have canon : (x y : Int) → pp x + nn y = pp y + nn x → x = y
    | .ofNat _, .ofNat _, h => congrArg Int.ofNat h
    | .ofNat a, .negSucc b, h => Nat.noConfusion h
    | .negSucc a, .ofNat b, h => Nat.noConfusion h.symm
    | .negSucc a, .negSucc b, h =>
      congrArg Int.negSucc ((Nat.zero_add a).symm.trans ((Nat.succ.inj h).symm.trans (Nat.zero_add b)))
  apply canon x y (nCancel (b + c) _)
  calc pp x + nn y + (b + c) = (pp x + b) + (nn y + c) := by nac
    _ = (nn x + a) + (pp y + d) := by rw [hx, hy]
    _ = nn x + pp y + (c + b) := by rw [← e]; nac
    _ = pp y + nn x + (b + c) := by nac

end IntegerProof
end ShellFacts
namespace ShellMeter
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

open ShellFacts.Kit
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

end ShellMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace ShellMeter
open ShellFacts ShellFacts.Kit ShellFacts.IntegerProof
section
def top (x : UInt64) : UInt64 :=
  if x < 9223372036854775808 then 0 else 1
def turn (x : UInt64) : UInt64 := x + x
def magnitude (x : UInt64) : UInt64 :=
  if x < 9223372036854775808 then x else 0 - x
def narrow (x : UInt64) : UInt64 :=
  if magnitude x < 4294967296 then 1 else 0
def area (a b : UInt64) : UInt64 := a * b
def shiftAdd (z a bit : UInt64) : UInt64 :=
  if bit = 0 then z + z else z + z + a
def room (cap z d : UInt64) : UInt64 :=
  if cap < z then 0 else if cap - z < d then 0 else 1
def grow (z d : UInt64) : UInt64 := z + d
def retreat (z d : UInt64) : UInt64 := z - d
def parallel (x y d : UInt64) : UInt64 :=
  if top x = top y then d else 0
def opposed (x y d : UInt64) : UInt64 :=
  if top x = top y then 0 else d
def residual (a b : UInt64) : UInt64 :=
  if a < b then b - a else a - b
def radius (s z : UInt64) : UInt64 :=
  if s = 0 then 0 else if s = z then 1 else 0
def relation (s p q : UInt64) : UInt64 :=
  if p < q then 0 else
    let d := p - q
    if s < d then 2 else
      let r := s - d
      if d = r then 1 else if d < r then 0 else 2
def allowed (a : UInt64) : UInt64 :=
  if a < 2 then 1 else 0
def contact (a : UInt64) : UInt64 :=
  if a = 1 then 1 else 0
end
end ShellMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace ShellMeter
open ShellFacts ShellFacts.Kit ShellFacts.IntegerProof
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
end ShellMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace ShellMeter
open ShellFacts ShellFacts.Kit ShellFacts.IntegerProof
section
abbrev mag (x : U) := (magnitude x).toNat

theorem badBit : (0 : U) ≠ 1 := by decide

theorem square_cut (x : Nat) : x < 4294967296 ↔ x*x < UInt64.size := by
  change x < 4294967296 ↔ x*x < 4294967296*4294967296
  refine ⟨fun h=>?_,fun h=>?_⟩
  · exact Nat.lt_of_le_of_lt (mulLeMulRight x (Nat.le_of_lt h))
      (mulLtMulLeft (by decide : 0<4294967296) h)
  · apply Nat.lt_of_not_ge
    intro hn
    exact Nat.not_le_of_lt h (Nat.mul_le_mul hn hn)

theorem narrow_iff (x : U) : narrow x = 1 ↔ mag x * mag x < UInt64.size := by
  refine Iff.trans ?_ (square_cut _)
  unfold narrow
  split
  · rename_i h; exact ⟨fun _=>h, fun _=>rfl⟩
  · rename_i h; exact ⟨fun e=>False.elim (badBit e),fun q=>False.elim (h q)⟩

theorem difference (s r : U) (le : r.toNat ≤ s.toNat) :
    (s-r).toNat + r.toNat = s.toNat := by rw [word_diff le,subAddCancel _ _ le]

theorem room_iff (s z d : U) : room s z d=1 ↔ z.toNat + d.toNat ≤ s.toNat := by
  unfold room
  split
  · rename_i h
    exact ⟨fun q=>False.elim (badBit q),fun q=>False.elim (Nat.not_le_of_lt h (Nat.le_trans (leAddRight _ _) q))⟩
  · rename_i h
    have e:z.toNat+(s-z).toNat=s.toNat:=by rw [Nat.add_comm];exact difference _ _ (leOfNotLt h)
    split
    · rename_i p
      refine ⟨fun q=>False.elim (badBit q),fun q=>False.elim (Nat.not_le_of_lt p ?_)⟩
      exact leOfAddLeAddLeft (c:=z.toNat) (a:=d.toNat) (b:=(s-z).toNat) (by rw [e];exact q)
    · rename_i p
      exact ⟨fun _=>e ▸ Nat.add_le_add (Nat.le_refl z.toNat) (show d.toNat≤(s-z).toNat from leOfNotLt p),fun _=>rfl⟩

theorem grow_step (s z d : U) (h : room s z d=1) :
    (grow z d).toNat=z.toNat+d.toNat ∧ retreat (grow z d) d=z := by
  have b := word_add (s:=z) (r:=d) (Nat.lt_of_le_of_lt ((room_iff _ _ _).mp h) (UInt64.toNat_lt _))
  refine ⟨b, UInt64.toNat_inj.mp ?_⟩
  unfold retreat grow
  rw [word_diff (by rw [b];exact leAddLeft _ _),b,addSubCancel]

theorem read_residual (x y : U) :
    (residual x y).toNat + x.toNat = y.toNat ∨ (residual x y).toNat + y.toNat = x.toNat := by
  unfold residual
  split
  · rename_i h; exact Or.inl (difference _ _ (Nat.le_of_lt h))
  · rename_i h; exact Or.inr (difference _ _ (leOfNotLt h))

theorem radius_iff (s z : U) : radius s z=1 ↔ s≠0 ∧ z.toNat=s.toNat := by
  unfold radius
  split
  · rename_i h; exact ⟨fun e=>False.elim (badBit e),fun p=>False.elim (p.1 h)⟩
  · rename_i h
    split
    · rename_i e; subst z; exact ⟨fun _=>⟨h,rfl⟩,fun _=>rfl⟩
    · rename_i e; exact ⟨fun q=>False.elim (badBit q),fun p=>False.elim (e (UInt64.toNat_inj.mp p.2.symm))⟩
end
end ShellMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace ShellMeter
open ShellFacts ShellFacts.Kit ShellFacts.IntegerProof
section
def decode (x : U) : Int :=
  if top x=0 then Int.ofNat (mag x) else Int.negOfNat (mag x)
def encode : Int → U
  | .ofNat n => UInt64.ofNat n
  | .negSucc n => 0 - UInt64.ofNat (n+1)
def amplitude : Int → Nat
  | .ofNat n => n
  | .negSucc n => n+1

theorem flip_word {x : U} (h : 0 < x.toNat) :
    (0-x).toNat = UInt64.size-x.toNat := by
  change (UInt64.size-x.toNat+0)%UInt64.size=_
  rw [Nat.add_zero]
  apply modOfLt
  have b:=subAddCancel _ _ (Nat.le_of_lt (UInt64.toNat_lt x))
  exact Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right h) b

theorem undo_flip (x : U) : 0-(0-x)=x := by
  cases Nat.eq_zero_or_pos x.toNat with
  | inl z =>
    have e:x=0:=UInt64.toNat_inj.mp z
    subst x; rfl
  | inr h =>
    have d:=flip_word h
    have e:(0-x).toNat+x.toNat=UInt64.size:=by
      rw [d,subAddCancel _ _ (Nat.le_of_lt (UInt64.toNat_lt _))]
    have b:0<(0-x).toNat:=by
      apply ltOfAddLtAddRight (c:=x.toNat)
      rw [Nat.zero_add,e]
      exact UInt64.toNat_lt _
    apply UInt64.toNat_inj.mp
    rw [flip_word b]
    exact subEqOfEqAdd (by rw [Nat.add_comm];exact e.symm)

theorem code_roundtrip (x : U) : encode (decode x)=x := by
  have u (k : U) : UInt64.ofNat k.toNat=k :=
    UInt64.toNat_inj.mp (word_read (UInt64.toNat_lt _))
  have neg (k : Nat) : encode (Int.negOfNat k) = 0-UInt64.ofNat k := by cases k <;>rfl
  unfold decode top mag magnitude
  split
  · exact u x
  · rw [ifNeg (by decide : (1:U)≠0),neg, u,undo_flip]

theorem signed_roundtrip (x : Int) (h : amplitude x < 4294967296) : decode (encode x)=x := by
  have k: amplitude x<9223372036854775808:=Nat.lt_trans h (by decide)
  have lim : amplitude x<UInt64.size:=Nat.lt_trans k (by decide)
  cases x with
  | ofNat n =>
    have f:(UInt64.ofNat n).toNat=n:=word_read lim
    have b: UInt64.ofNat n < 9223372036854775808:= show (UInt64.ofNat n).toNat<9223372036854775808 from by rw [f];exact k
    change decode (UInt64.ofNat n)=_
    unfold decode top mag magnitude
    rw [ifPos b,ifPos rfl,ifPos b,f]
  | negSucc n =>
    let w := UInt64.ofNat (n+1)
    have f:w.toNat=n+1:=word_read lim
    have p:0<w.toNat:=by rw [f];exact Nat.succ_pos _
    have g:(0-w).toNat+w.toNat=UInt64.size:=by rw [flip_word p,subAddCancel _ _ (Nat.le_of_lt (UInt64.toNat_lt _))]
    have b:¬ (0-w : U) < 9223372036854775808:=by
      intro lt
      have c : (0-w).toNat+w.toNat<9223372036854775808+9223372036854775808 :=
        Nat.add_lt_add lt (by rw [f];exact k)
      rw [g] at c
      exact (by decide: ¬ UInt64.size<9223372036854775808+9223372036854775808) c
    change decode (0-w)=_
    unfold decode top mag magnitude
    rw [ifNeg b,ifNeg (by decide : (1:U)≠0),ifNeg b,undo_flip,f]
    rfl

theorem abs_square (x : Int) : x*x=Int.ofNat (amplitude x*amplitude x) := by cases x <;>rfl
theorem abs_decode (x : U) : amplitude (decode x)=mag x := by
  unfold decode
  split
  · rfl
  · cases mag x <;>rfl

theorem natural_rep (n : Nat) : Rep (.ofNat n) n 0 := repSelf _
theorem minus_rep (n : Nat) : Rep (Int.negOfNat n) 0 n := by
  cases n
  · exact rep0
  · exact repSelf _

theorem nonnegative_rep {x : Int} {p q : Nat} (h : Rep x p q) :
    (∃ n : Nat, x = .ofNat n) ↔ q ≤ p := by
  constructor
  · intro ⟨k,e⟩
    subst x
    change k+q=0+p at h
    rw [Nat.zero_add] at h
    exact h ▸ leAddLeft _ _
  · intro e
    obtain ⟨r,er⟩:=exAddOfLe e
    exact ⟨r,repEq h (natural_rep _) (by rw [Nat.add_zero,Nat.add_comm r,er])⟩
end
end ShellMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace ShellMeter
open ShellFacts ShellFacts.Kit ShellFacts.IntegerProof
section
def serial (a b : U) : Nat → U
  | 0 => 0
  | i+1 => shiftAdd (serial a b i) a (top (trailing b i))

theorem rem_add (z a : U) (x y : Nat)
    (hz : z.toNat=x%UInt64.size) (ha : a.toNat=y%UInt64.size) :
    (z+a).toNat=(x+y)%UInt64.size := by
  change (z.toNat+a.toNat)%UInt64.size=_
  rw [hz,ha,←addMod x y _ (by decide : 0<UInt64.size)]

theorem shift_prefix (z a bit : U) (h : bit=0 ∨ bit=1) (k : Nat)
    (hz : z.toNat=(k*a.toNat)%UInt64.size) :
    (shiftAdd z a bit).toNat=((k+k+bit.toNat)*a.toNat)%UInt64.size := by
  rw [addMul (k+k),addMul k k]
  have p := rem_add z z _ _ hz hz
  cases h with
  | inl e =>
    subst bit
    change (z+z).toNat=(k*a.toNat+k*a.toNat+0*a.toNat)%UInt64.size
    rw [Nat.zero_mul,Nat.add_zero]
    exact p
  | inr e =>
    subst bit
    change (z+z+a).toNat=(k*a.toNat+k*a.toNat+1*a.toNat)%UInt64.size
    rw [Nat.one_mul]
    exact rem_add _ _ _ _ p (modOfLt (UInt64.toNat_lt _)).symm

theorem serial_prefix (a b : U) (n : Nat) :
    (serial a b n).toNat=(leading b n*a.toNat)%UInt64.size := by
  induction n with
  | zero =>
    change 0=0*a.toNat%UInt64.size
    rw [Nat.zero_mul];rfl
  | succ i ih => exact shift_prefix _ _ _ (read_top _) _ ih

theorem full_product (a b : U) : serial a b 64=area a b := by
  apply UInt64.toNat_inj.mp
  rw [serial_prefix,(whole_word b).1,Nat.mul_comm]
  rfl

theorem exact_area (a b : U) : (area a b).toNat=a.toNat*b.toNat ↔ a.toNat*b.toNat<UInt64.size :=
  ⟨fun h=> h ▸ (UInt64.toNat_lt (area a b)),fun h=>modOfLt h⟩

theorem prefix_small (b : U) {i j : Nat} (h : i≤j) : leading b i≤leading b j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (Nat.le_trans (leAddRight _ _) (leAddRight _ _))

theorem serial_exact (a b : U) (h : a.toNat*b.toNat<UInt64.size) (i : Nat) (hi : i≤64) :
    (serial a b i).toNat=leading b i*a.toNat := by
  have l:=prefix_small b hi
  rw [(whole_word b).1] at l
  rw [serial_prefix]
  exact modOfLt (Nat.lt_of_le_of_lt (mulLeMulRight _ l) (by rw [Nat.mul_comm];exact h))
end
end ShellMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace ShellMeter
open ShellFacts ShellFacts.Kit ShellFacts.IntegerProof
section
def posMass (x y : U) : Nat := if top x=top y then mag x * mag y else 0
def negMass (x y : U) : Nat := if top x=top y then 0 else mag x * mag y
def weight (x : U) := mag x * mag x
def areaTerm (x y : U) := area (magnitude x) (magnitude y)
def posTerm (x y : U) := parallel x y (areaTerm x y)
def negTerm (x y : U) := opposed x y (areaTerm x y)

theorem weight_decode (x : U) : decode x*decode x=Int.ofNat (weight x) := by
  rw [abs_square,abs_decode];rfl

theorem signs_partition (x y : U) : posMass x y + negMass x y=mag x*mag y := by
  unfold posMass negMass
  split
  · rfl
  · exact Nat.zero_add _

theorem symmetric_masses (x y : U) :
    posMass x y=posMass y x ∧ negMass x y=negMass y x := by
  unfold posMass negMass
  cases em' (top x=top y) with
  | inl e =>
    rw [ifPos e,ifPos e.symm,Nat.mul_comm,ifPos e,ifPos e.symm]
    exact ⟨rfl,rfl⟩
  | inr e =>
    have d:top y≠top x := fun q=>e q.symm
    rw [ifNeg e,ifNeg d,ifNeg e,ifNeg d,Nat.mul_comm]
    exact ⟨rfl,rfl⟩

theorem decode_mass (x y : U) :
    Rep (decode x*decode y) (posMass x y) (negMass x y) := by
  unfold decode posMass negMass
  cases read_top x with
  | inl h =>
    cases read_top y with
    | inl k =>
      rw [h,k]
      have r:=repMul (natural_rep (mag x)) (natural_rep (mag y))
      rw [Nat.zero_mul,Nat.mul_zero,Nat.zero_mul] at r
      exact r
    | inr k =>
      rw [h,k]
      have r:=repMul (natural_rep (mag x)) (minus_rep (mag y))
      rw [Nat.zero_mul,Nat.mul_zero,Nat.zero_mul] at r
      exact r
  | inr h =>
    cases read_top y with
    | inl k =>
      rw [h,k]
      have r:=repMul (minus_rep (mag x)) (natural_rep (mag y))
      rw [Nat.zero_mul,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.zero_add] at r
      exact r
    | inr k =>
      rw [h,k]
      have r:=repMul (minus_rep (mag x)) (minus_rep (mag y))
      rw [Nat.zero_mul,Nat.zero_mul,Nat.mul_zero,Nat.zero_add] at r
      exact r

theorem prod_bound {a b : Nat} (ha : a<4294967296) (hb : b<4294967296) :
    a*b<UInt64.size :=
  Nat.lt_of_le_of_lt (mulLeMulRight b (Nat.le_of_lt ha)) (mulLtMulLeft (by decide : 0<4294967296) hb)

theorem terms_read (x y : U) :
    (posTerm x y).toNat = posMass x y % UInt64.size ∧
    (negTerm x y).toNat = negMass x y % UInt64.size := by
  unfold posTerm negTerm parallel opposed posMass negMass
  split <;> exact ⟨rfl,rfl⟩

theorem terms_ok (x y : U) (hx : narrow x=1) (hy : narrow y=1) :
    (posTerm x y).toNat=posMass x y ∧ (negTerm x y).toNat=negMass x y := by
  have b:=prod_bound ((square_cut _).mpr ((narrow_iff _).mp hx))
    ((square_cut _).mpr ((narrow_iff _).mp hy))
  rw [←signs_partition] at b
  rw [(terms_read x y).1,(terms_read x y).2]
  exact ⟨modOfLt (Nat.lt_of_le_of_lt (leAddRight _ _) b),modOfLt (Nat.lt_of_le_of_lt (leAddLeft _ _) b)⟩
end
end ShellMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace ShellMeter
open ShellFacts ShellFacts.Kit ShellFacts.IntegerProof
section
abbrev Ray := Nat → U
abbrev Cloud := Nat → Ray
def tally (f : Nat → Nat) (n : Nat) := sumTo n f
def meter (g : Ray) : Nat → U
  | 0 => 0
  | n+1 => grow (meter g n) (g n)
def en (x : Ray) : Nat → Nat := tally fun i=>weight (x i)
def up (x y : Ray) : Nat → Nat := tally fun i=>posMass (x i) (y i)
def dn (x y : Ray) : Nat → Nat := tally fun i=>negMass (x i) (y i)

def cost (x y : Ray) : Nat → Nat :=
  tally fun i=>let r:=(residual (magnitude (x i)) (magnitude (y i))).toNat; r*r
def reading (x : Ray) : Nat → U := meter fun i=>areaTerm (x i) (x i)
def positive (x y : Ray) : Nat → U := meter fun i=>posTerm (x i) (y i)
def negative (x y : Ray) : Nat → U := meter fun i=>negTerm (x i) (y i)

theorem tally_step (f : Nat → Nat) (i : Nat) : tally f (i+1)=tally f i + f i := rfl
theorem tally_mono (f : Nat → Nat) {i j : Nat} (h : i≤j) : tally f i≤tally f j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (leAddRight _ _)

theorem tally_term (f : Nat → Nat) {i n : Nat} (h : i<n) : f i≤tally f n :=
  Nat.le_trans (show f i≤tally f (i+1) from leAddLeft _ _) (tally_mono _ h)

theorem tally_equal {f g : Nat → Nat} (n : Nat) (same : ∀ i, i<n → f i=g i) :
    tally f n=tally g n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [tally_step,tally_step,ih (fun j h=>same j (Nat.lt_succ_of_lt h)),same i (Nat.lt_succ_self _)]

def Mirrors (g : Ray) (f : Nat → Nat) : Prop := ∀ i, (g i).toNat=f i%UInt64.size
theorem machine_read {g : Ray} {f : Nat → Nat} (h : Mirrors g f) (n : Nat) :
    (meter g n).toNat=tally f n%UInt64.size := by
  induction n with
  | zero => rfl
  | succ i ih => exact rem_add _ _ _ _ ih (h i)

theorem machine_exact {g : Ray} {f : Nat → Nat} (h : Mirrors g f) (n : Nat) :
    (meter g n).toNat=tally f n ↔ tally f n<UInt64.size := by
  refine ⟨fun e=>?_,fun b=>(machine_read h n).trans (modOfLt b)⟩
  rw [←e];exact UInt64.toNat_lt _

theorem low_read (x y : Ray) (n : Nat) :
    (reading x n).toNat=en x n%UInt64.size ∧
    (positive x y n).toNat=up x y n%UInt64.size ∧
    (negative x y n).toNat=dn x y n%UInt64.size :=
  ⟨machine_read (fun _=>rfl) n,machine_read (fun i=>(terms_read (x i) (y i)).1) n,
    machine_read (fun i=>(terms_read (x i) (y i)).2) n⟩

theorem energy_ok (x : Ray) (n : Nat) : (reading x n).toNat=en x n ↔ en x n<UInt64.size :=
  machine_exact (fun _=>rfl) n

theorem energy_mono (x : Ray) {a b : Nat} (h : a≤b) : en x a≤en x b := tally_mono _ h

theorem weight_bound (x : Ray) {i n : Nat} (h : i<n) : weight (x i)≤en x n :=
  tally_term (fun k=>weight (x k)) h

theorem pair_symmetric (x y : Ray) (n : Nat) :
    up x y n=up y x n ∧ dn x y n=dn y x n :=
  ⟨tally_equal n (fun i _=>(symmetric_masses (x i) (y i)).1),
   tally_equal n (fun i _=>(symmetric_masses (x i) (y i)).2)⟩
end
end ShellMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace ShellMeter
open ShellFacts ShellFacts.Kit ShellFacts.IntegerProof
section
private theorem core_square (u v r : Nat) (e : r+u=v) : u*u+v*v=2*(u*v)+r*r := by
  subst v
  rw [twoMul]
  simp only [-eq_self, Nat.left_distrib, addMul, Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rfl

def fee (x y : U) : Nat := let r:=(residual (magnitude x) (magnitude y)).toNat; r*r

theorem square_split (x y : U) :
    weight x+weight y=2*(posMass x y+negMass x y)+fee x y := by
  rw [signs_partition]
  cases read_residual (magnitude x) (magnitude y) with
  | inl h => exact core_square _ _ _ h
  | inr h =>
    rw [Nat.add_comm (weight x),Nat.mul_comm (mag x)]
    exact core_square _ _ _ h

theorem energy_step (x : Ray) (n : Nat) : en x (n+1)=en x n+weight (x n) := rfl
theorem up_step (x y : Ray) (n : Nat) : up x y (n+1)=up x y n+posMass (x n) (y n) := rfl
theorem dn_step (x y : Ray) (n : Nat) : dn x y (n+1)=dn x y n+negMass (x n) (y n) := rfl
theorem cost_step (x y : Ray) (n : Nat) : cost x y (n+1)=cost x y n+fee (x n) (y n) := rfl
end
end ShellMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace ShellMeter
open ShellFacts ShellFacts.Kit ShellFacts.IntegerProof
section
variable {A : Type} [Tally A]
def startAt (a : A) (f : Nat → A) (n : Nat) := Tally.add a (sumTo n f)
def liability (p q z : A) :=
  Tally.add (Tally.add (Tally.add p q) (Tally.add p q)) z
def Reconciled (a b p q z : A) : Prop := Tally.add a b=liability p q z

private theorem combine_pairs (a b c d : A) :
    Tally.add (Tally.add a b) (Tally.add c d)=Tally.add (Tally.add a c) (Tally.add b d) := by
  rw [Tally.assoc a b,←Tally.assoc b c,Tally.comm b c,Tally.assoc c b,←Tally.assoc]

theorem pool_accounts (p q z r t u : A) :
    liability (Tally.add p r) (Tally.add q t) (Tally.add z u)=
      Tally.add (liability p q z) (liability r t u) := by
  unfold liability
  rw [combine_pairs p r q t,combine_pairs (Tally.add p q) (Tally.add r t)
    (Tally.add p q) (Tally.add r t),combine_pairs]

theorem reconcile_step {a b p q z : A} (valid : Reconciled a b p q z) (x y r t e : A) :
    Reconciled (Tally.add a x) (Tally.add b y) (Tally.add p r)
      (Tally.add q t) (Tally.add z e) ↔ Reconciled x y r t e := by
  unfold Reconciled at valid ⊢
  rw [combine_pairs,pool_accounts,valid]
  constructor
  · intro h
    rw [Tally.comm (liability p q z),Tally.comm (liability p q z)] at h
    exact Tally.cancel _ _ _ h
  · intro h; rw [h]

theorem start_zero (a : A) (f : Nat → A) : startAt a f 0=a :=
  (Tally.comm _ _).trans (Tally.zero_add _)
theorem start_step (a : A) (f : Nat → A) (i : Nat) :
    startAt a f (i+1)=Tally.add (startAt a f i) (f i) := (Tally.assoc _ _ _).symm

theorem general_reconciliation (a b p q z : A) (x y r t e : Nat → A) (N : Nat) :
    (Reconciled a b p q z ∧ ∀ i, i<N → Reconciled (x i) (y i) (r i) (t i) (e i)) ↔
    (∀ n, n≤N → Reconciled (startAt a x n) (startAt b y n)
       (startAt p r n) (startAt q t n) (startAt z e n)) := by
  constructor
  · intro ok n
    induction n with
    | zero =>
      intro _
      rw [start_zero,start_zero,start_zero,start_zero,start_zero]
      exact ok.1
    | succ i ih =>
      intro h
      rw [start_step,start_step,start_step,start_step,start_step]
      exact (reconcile_step (ih (Nat.le_of_succ_le h)) _ _ _ _ _).mpr (ok.2 i h)
  · intro h
    constructor
    · have v:=h 0 (Nat.zero_le _)
      rw [start_zero,start_zero,start_zero,start_zero,start_zero] at v
      exact v
    · intro i hi
      have v:=h (i+1) hi
      rw [start_step,start_step,start_step,start_step,start_step] at v
      exact (reconcile_step (h i (Nat.le_of_lt hi)) _ _ _ _ _).mp v
end
end ShellMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace ShellMeter
open ShellFacts ShellFacts.Kit ShellFacts.IntegerProof
section
theorem squared_account (a b p q z : Nat) :
    Reconciled a b p q z ↔ a+b=2*(p+q)+z := by
  rw [twoMul]
  exact Iff.rfl

theorem extended_balance {a b p q z : Nat} (h : a+b=2*(p+q)+z) (x y : Ray) (n : Nat) :
    a+en x n+(b+en y n) =
    2*(p+up x y n+(q+dn x y n))+(z+cost x y n) := by
  have v:=(general_reconciliation a b p q z
    (fun i=>weight (x i)) (fun i=>weight (y i)) (fun i=>posMass (x i) (y i))
    (fun i=>negMass (x i) (y i)) (fun i=>fee (x i) (y i)) n).mp
    ⟨(squared_account _ _ _ _ _).mpr h,fun i _=>(squared_account _ _ _ _ _).mpr (square_split _ _)⟩ n (Nat.le_refl _)
  exact (squared_account _ _ _ _ _).mp v

theorem initial_capacity {a b p q z s : Nat} (h : a+b=2*(p+q)+z)
    {x y : Ray} {n : Nat} (ha : a+en x n≤s) (hb : b+en y n≤s) :
    p+up x y n+(q+dn x y n)≤s := by
  have g:=Nat.add_le_add ha hb
  rw [extended_balance h,←twoMul s] at g
  exact leOfMulLeMulLeft (by decide : 0<2) (Nat.le_trans (leAddRight _ _) g)

def continueAt (u : U) (f : Ray) : Nat → U
  | 0 => u
  | i+1 => grow (continueAt u f i) (f i)

theorem low_stream {f : Ray} {g : Nat → Nat} (u : U) (h : Mirrors f g) (n : Nat) :
    (continueAt u f n).toNat=(u.toNat+tally g n)%UInt64.size := by
  induction n with
  | zero => exact (modOfLt (UInt64.toNat_lt u)).symm
  | succ i ih =>
    rw [tally_step,←Nat.add_assoc]
    exact rem_add _ _ _ _ ih (h i)

theorem from_zero (f : Ray) (n : Nat) : continueAt 0 f n=meter f n := by
  induction n with
  | zero => rfl
  | succ i ih => rw [continueAt,meter,ih]

theorem stream_iff {f : Ray} {g : Nat → Nat} (u : U) (h : Mirrors f g) (n : Nat) :
    (continueAt u f n).toNat=u.toNat+tally g n ↔ u.toNat+tally g n<UInt64.size := by
  refine ⟨fun e=>?_,fun b=>(low_stream u h n).trans (modOfLt b)⟩
  rw [←e];exact UInt64.toNat_lt _

theorem reverse_stream {f : Ray} {g : Nat → Nat} (u : U) (h : Mirrors f g) (n : Nat)
    (b : u.toNat+tally g (n+1)<UInt64.size) :
    retreat (continueAt u f (n+1)) (f n)=continueAt u f n := by
  rw [tally_step,←Nat.add_assoc] at b
  have a:=Nat.lt_of_le_of_lt (leAddRight _ _) b
  have f0:=Nat.lt_of_le_of_lt (leAddLeft _ _) b
  have cz : (continueAt u f n).toNat+(f n).toNat<UInt64.size:=by
    rw [(stream_iff _ h _).mpr a,h n,modOfLt f0];exact b
  apply (grow_step 18446744073709551615 _ _ _).2
  exact (room_iff _ _ _).mpr (Nat.le_of_succ_le_succ cz)
end
end ShellMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace ShellMeter
open ShellFacts ShellFacts.Kit ShellFacts.IntegerProof
section
theorem gram_balance (x y : Ray) (n : Nat) :
    en x n+en y n=2*(up x y n+dn x y n)+cost x y n := by
  have e:=extended_balance (a:=0) (b:=0) (p:=0) (q:=0) (z:=0) rfl x y n
  rw [Nat.zero_add,Nat.zero_add,Nat.zero_add,Nat.zero_add,Nat.zero_add] at e
  exact e

theorem balance_of_cost (x y : Ray) (N : Nat) (s : Nat → Nat) :
    (∀ i, i<N → s (i+1)+2*(posMass (x i) (y i)+negMass (x i) (y i))=
      s i+(weight (x i)+weight (y i))) ↔
    (∀ n, n≤N → Balanced s (fun i=>2*(posMass (x i) (y i)+negMass (x i) (y i)))
      (fun i=>weight (x i)+weight (y i)) n) :=
  finite_balance _ _ _ _

theorem cost_account (x y : Ray) (N : Nat) :
    ∀ n, n≤N → Balanced (cost x y) (fun i=>2*(posMass (x i) (y i)+negMass (x i) (y i)))
      (fun i=>weight (x i)+weight (y i)) n := by
  apply (balance_of_cost x y N _).mp
  intro i _
  rw [cost_step,square_split,Nat.add_assoc,Nat.add_comm (fee _ _)]
end
end ShellMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace ShellMeter
open ShellFacts ShellFacts.Kit ShellFacts.IntegerProof
section
def gap2 (x y : Ray) (n : Nat) : Nat := cost x y n + 4*dn x y n

theorem pair_capacity {s : Nat} {x y : Ray} {n : Nat}
    (a : en x n≤s) (b : en y n≤s) : up x y n+dn x y n≤s := by
  apply leOfMulLeMulLeft (by decide : 0<2)
  rw [twoMul s]
  have e:=Nat.add_le_add a b
  rw [gram_balance] at e
  exact Nat.le_trans (leAddRight _ _) e

theorem slack_identity {s : Nat} {x y : Ray} {n : Nat}
    (a : en x n=s) (b : en y n=s) : cost x y n = 2*(s-(up x y n+dn x y n)) := by
  have e:=gram_balance x y n
  rw [a,b,←twoMul] at e
  have c:=pair_capacity (x:=x) (y:=y) (n:=n) (Nat.le_of_eq a) (Nat.le_of_eq b)
  apply addLeftCancel (c:=2*(up x y n+dn x y n))
  rw [←e,←Nat.left_distrib,Nat.add_comm (_+_),subAddCancel _ _ c]

theorem distance_law (x y : Ray) (n : Nat) :
    gap2 x y n + 2*up x y n=en x n+en y n+2*dn x y n := by
  have e : 4*dn x y n=2*dn x y n+2*dn x y n := addMul 2 2 _
  unfold gap2
  rw [gram_balance,e,Nat.left_distrib]
  simp only [-eq_self,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm];rfl

theorem clearance {s : Nat} {x y : Ray} {n : Nat} (a : en x n=s) (b : en y n=s) :
    (s ≤ gap2 x y n ↔ 2*up x y n≤s+2*dn x y n) ∧
    (s = gap2 x y n ↔ 2*up x y n=s+2*dn x y n) := by
  have he:=distance_law x y n
  rw [a,b,Nat.add_assoc] at he
  constructor
  · constructor
    · intro h
      apply leOfAddLeAddLeft (c:=s)
      rw [←he]
      exact Nat.add_le_add h (Nat.le_refl _)
    · intro h
      apply leOfAddLeAddRight (c:=2*up x y n)
      rw [he]
      exact Nat.add_le_add (Nat.le_refl _) h
  · constructor
    · intro h
      apply addLeftCancel (c:=s)
      rw [←he,←h]
    · intro h
      apply ShellFacts.Kit.addRightCancel (c:=2*up x y n)
      rw [he,h]
end
end ShellMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace ShellMeter
open ShellFacts ShellFacts.Kit ShellFacts.IntegerProof
section
def both (a b : U) : U := if a=1 then b else 0
theorem both_true (a b : U) : both a b=1 ↔ a=1 ∧ b=1 := by
  unfold both
  split
  · rename_i h;exact ⟨fun p=>⟨h,p⟩,fun p=>p.2⟩
  · rename_i h;exact ⟨fun p=>False.elim (badBit p),fun p=>False.elim (h p.1)⟩

def every (f : Ray) : Nat → U
  | 0 => 1
  | i+1 => both (every f i) (f i)

theorem every_true (f : Ray) (n : Nat) : every f n=1 ↔ ∀ i, i<n → f i=1 := by
  induction n with
  | zero => exact ⟨fun _ i h=>False.elim (Nat.not_lt_zero _ h),fun _=>rfl⟩
  | succ i ih =>
    refine Iff.trans (both_true _ _) ?_
    constructor
    · intro p j hj
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with
      | inl h => exact h.symm ▸ p.2
      | inr h => exact ih.mp p.1 j h
    · intro h
      exact ⟨ih.mpr (fun k hk=>h k (Nat.lt_succ_of_lt hk)), h i (Nat.lt_succ_self _)⟩

def vertex (s : U) (x : Ray) (i : Nat) : U :=
  both (narrow (x i)) (room s (reading x i) (areaTerm (x i) (x i)))
def onSphere (s : U) (x : Ray) (n : Nat) : U :=
  both (every (vertex s x) n) (radius s (reading x n))

theorem safe_weight {s : U} {x : Ray} {i : Nat} (h : en x (i+1)≤s.toNat) :
    narrow (x i)=1 :=
  (narrow_iff _).mpr (Nat.lt_of_le_of_lt (Nat.le_trans (weight_bound x (Nat.lt_succ_self _)) h)
    (UInt64.toNat_lt _))

theorem step_true (s : U) (x : Ray) (i : Nat) :
    en x (i+1)≤s.toNat ↔ en x i≤s.toNat ∧ vertex s x i=1 := by
  constructor
  · intro h
    have e:=Nat.le_trans (energy_mono x (Nat.le_succ i)) h
    have b:=safe_weight h
    refine ⟨e,(both_true _ _).mpr ⟨b,(room_iff _ _ _).mpr ?_⟩⟩
    rw [(energy_ok x i).mpr (Nat.lt_of_le_of_lt e (UInt64.toNat_lt _))]
    unfold areaTerm
    rw [(exact_area _ _).mpr ((narrow_iff _).mp b)]
    exact h
  · intro p
    have r:=(both_true _ _).mp p.2
    have q:=(room_iff _ _ _).mp r.2
    rw [(energy_ok x i).mpr (Nat.lt_of_le_of_lt p.1 (UInt64.toNat_lt _))] at q
    unfold areaTerm at q
    rw [(exact_area _ _).mpr ((narrow_iff _).mp r.1)] at q
    exact q

theorem sphere_capacity (s : U) (x : Ray) (n : Nat) :
    every (vertex s x) n=1 ↔ en x n≤s.toNat := by
  induction n with
  | zero => exact ⟨fun _=>Nat.zero_le _,fun _=>rfl⟩
  | succ i ih =>
    refine Iff.trans (both_true _ _) (Iff.trans ?_ (step_true _ _ _).symm)
    exact ⟨fun p=>⟨ih.mp p.1,p.2⟩,fun p=>⟨ih.mpr p.1,p.2⟩⟩

theorem sphere_true (s : U) (x : Ray) (n : Nat) :
    onSphere s x n=1 ↔ s≠0 ∧ en x n=s.toNat := by
  refine Iff.trans (both_true _ _) ?_
  constructor
  · intro p
    have e:=(energy_ok _ _).mpr (Nat.lt_of_le_of_lt ((sphere_capacity _ _ _).mp p.1) (UInt64.toNat_lt _))
    have r:=(radius_iff _ _).mp p.2
    exact ⟨r.1,e.symm.trans r.2⟩
  · intro p
    exact ⟨(sphere_capacity _ _ _).mpr (Nat.le_of_eq p.2),(radius_iff _ _).mpr
          ⟨p.1,((energy_ok _ _).mpr (Nat.lt_of_le_of_lt (Nat.le_of_eq p.2) (UInt64.toNat_lt _))).trans p.2⟩⟩
end
end ShellMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace ShellMeter
open ShellFacts ShellFacts.Kit ShellFacts.IntegerProof
section
def Ledger (x y : Ray) (n : Nat) : Prop :=
  (reading x n).toNat=en x n ∧ (reading y n).toNat=en y n ∧
  (positive x y n).toNat=up x y n ∧ (negative x y n).toNat=dn x y n

theorem ledger_iff (x y : Ray) (n : Nat) :
    Ledger x y n ↔ en x n<UInt64.size ∧ en y n<UInt64.size := by
  constructor
  · intro l
    exact ⟨(energy_ok _ _).mp l.1,(energy_ok _ _).mp l.2.1⟩
  · intro p
    have cap:=pair_capacity (s:=UInt64.size-1) (x:=x) (y:=y) (n:=n)
      (Nat.le_pred_of_lt p.1) (Nat.le_pred_of_lt p.2)
    have h:up x y n+dn x y n<UInt64.size :=
      Nat.lt_of_le_of_lt cap (by decide)
    have r:=(low_read x y n).2
    exact ⟨(energy_ok _ _).mpr p.1,(energy_ok _ _).mpr p.2,
      r.1.trans (modOfLt (Nat.lt_of_le_of_lt (leAddRight _ _) h)),
      r.2.trans (modOfLt (Nat.lt_of_le_of_lt (leAddLeft _ _) h))⟩

theorem ledger_prefix (x y : Ray) (n : Nat) :
    Ledger x y n ↔ ∀ i, i≤n → Ledger x y i := by
  constructor
  · intro e i h
    have p:=(ledger_iff _ _ _).mp e
    exact (ledger_iff _ _ _).mpr ⟨Nat.lt_of_le_of_lt (energy_mono x h) p.1,
      Nat.lt_of_le_of_lt (energy_mono y h) p.2⟩
  · exact fun p=> p n (Nat.le_refl _)

theorem bounded_ledger {s : U} {x y : Ray} {i : Nat}
    (a : en x i≤s.toNat) (b : en y i≤s.toNat) : Ledger x y i :=
  (ledger_iff _ _ _).mpr ⟨Nat.lt_of_le_of_lt a (UInt64.toNat_lt _),Nat.lt_of_le_of_lt b (UInt64.toNat_lt _)⟩

theorem ledger_room {s : U} {x y : Ray} {i : Nat}
    (a : en x i≤s.toNat) (b : en y i≤s.toNat) :
    room s (positive x y i) (negative x y i)=1 := by
  have e:=(bounded_ledger a b).2.2
  apply (room_iff _ _ _).mpr
  rw [e.1,e.2]
  exact pair_capacity a b

def CheckExtra (s : U) (x y : Ray) (i : Nat) : Prop :=
  room s (positive x y i) (posTerm (x i) (y i))=1 ∧
  room s (negative x y i) (negTerm (x i) (y i))=1 ∧
  room s (positive x y (i+1)) (negative x y (i+1))=1 ∧
  retreat (positive x y (i+1)) (posTerm (x i) (y i))=positive x y i ∧
  retreat (negative x y (i+1)) (negTerm (x i) (y i))=negative x y i

theorem check_extra {s : U} {x y : Ray} {i : Nat}
    (a : en x (i+1)≤s.toNat) (b : en y (i+1)≤s.toNat) : CheckExtra s x y i := by
  have k := ((ledger_prefix _ _ _).mp (bounded_ledger a b) i (Nat.le_succ i)).2.2
  have t:=terms_ok (x i) (y i) (safe_weight a) (safe_weight b)
  have bothFit:=pair_capacity a b
  rw [up_step,dn_step] at bothFit
  have hp:room s (positive x y i) (posTerm (x i) (y i))=1:=by
    apply (room_iff _ _ _).mpr
    rw [k.1,t.1]
    exact Nat.le_trans (leAddRight _ _) bothFit
  have hq:room s (negative x y i) (negTerm (x i) (y i))=1:=by
    apply (room_iff _ _ _).mpr
    rw [k.2,t.2]
    exact Nat.le_trans (leAddLeft _ _) bothFit
  exact ⟨hp,hq,ledger_room a b,(grow_step _ _ _ hp).2,(grow_step _ _ _ hq).2⟩
end
end ShellMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace ShellMeter
open ShellFacts ShellFacts.Kit ShellFacts.IntegerProof
section
def SafeRun (s : U) (x y : Ray) (n : Nat) : Prop :=
  ∀ i, i<n → vertex s x i=1 ∧ vertex s y i=1 ∧ CheckExtra s x y i
def TraceFits (s : U) (x y : Ray) (n : Nat) : Prop :=
  ∀ i, i≤n → Ledger x y i ∧ (reading x i).toNat≤s.toNat ∧ (reading y i).toNat≤s.toNat

theorem safe_run (s : U) (x y : Ray) (n : Nat) :
    SafeRun s x y n ↔ en x n≤s.toNat ∧ en y n≤s.toNat := by
  constructor
  · intro h
    exact ⟨(sphere_capacity _ _ _).mp ((every_true _ _).mpr (fun i hi=>(h i hi).1)),
      (sphere_capacity _ _ _).mp ((every_true _ _).mpr (fun i hi=>(h i hi).2.1))⟩
  · intro h i hi
    have a:=Nat.le_trans (energy_mono x hi) h.1
    have b:=Nat.le_trans (energy_mono y hi) h.2
    exact ⟨((step_true _ _ _).mp a).2,((step_true _ _ _).mp b).2,check_extra a b⟩

theorem exact_at_cap (s : U) (x y : Ray) (n : Nat) :
    SafeRun s x y n ↔ TraceFits s x y n := by
  refine Iff.trans (safe_run _ _ _ _) ?_
  constructor
  · intro h i hi
    have a:=Nat.le_trans (energy_mono x hi) h.1
    have b:=Nat.le_trans (energy_mono y hi) h.2
    have c:=bounded_ledger a b
    exact ⟨c,by rw [c.1];exact a,by rw [c.2.1];exact b⟩
  · intro h
    obtain ⟨c,a,b⟩:=h n (Nat.le_refl _)
    rw [c.1] at a
    rw [c.2.1] at b
    exact ⟨a,b⟩

theorem exact_max (x y : Ray) (n : Nat) :
    SafeRun 18446744073709551615 x y n ↔ Ledger x y n := by
  refine Iff.trans (safe_run _ _ _ _) (Iff.trans ?_ (ledger_iff _ _ _).symm)
  exact ⟨fun p=>⟨Nat.succ_le_succ p.1,Nat.succ_le_succ p.2⟩,fun p=>
    ⟨Nat.le_of_succ_le_succ p.1,Nat.le_of_succ_le_succ p.2⟩⟩

def slack (s : U) (x y : Ray) (n : Nat) :=
  retreat s (grow (positive x y n) (negative x y n))

theorem slack_read {s : U} {x y : Ray} {n : Nat}
    (a : en x n≤s.toNat) (b : en y n≤s.toNat) :
    (slack s x y n).toNat=s.toNat-(up x y n+dn x y n) := by
  have e:=(bounded_ledger a b).2.2
  have z:=(grow_step _ _ _ (ledger_room a b)).1
  rw [e.1,e.2] at z
  unfold slack retreat
  rw [word_diff (by rw [z];exact pair_capacity a b),z]

theorem slack_exact {s : U} {x y : Ray} {n : Nat}
    (a : en x n=s.toNat) (b : en y n=s.toNat) :
    2*(slack s x y n).toNat=cost x y n := by
  rw [slack_read (Nat.le_of_eq a) (Nat.le_of_eq b)]
  exact (slack_identity a b).symm

theorem recover_masses {p q r t : Nat} (a : p+q=r+t) (b : p+t=r+q) : p=r ∧ q=t := by
  have f:p+p+(q+t)=r+r+(q+t):=by
    calc
      _ = p+q+(p+t) := by simp only [-eq_self,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm];rfl
      _ = r+t+(r+q) := by rw [a,b]
      _ = _ := by simp only [-eq_self,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm];rfl
  have e:=ShellFacts.Kit.addRightCancel f
  rw [←twoMul,←twoMul] at e
  have h:p=r:=leAntisymm (leOfMulLeMulLeft (by decide : 0<2) (Nat.le_of_eq e))
     (leOfMulLeMulLeft (by decide : 0<2) (Nat.le_of_eq e.symm))
  rw [h] at a
  exact ⟨h,addLeftCancel a⟩
end
end ShellMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace ShellMeter
open ShellFacts ShellFacts.Kit ShellFacts.IntegerProof
section
def Trichotomy (k : U) (a b : Nat) : Prop :=
  (k=0 ∧ a<b) ∨ (k=1 ∧ a=b) ∨ (k=2 ∧ b<a)

private theorem translation {k : U} {a b : Nat} (h : Trichotomy k a b) (c : Nat) :
    Trichotomy k (a+c) (b+c) := by
  cases h with
  | inl p => exact Or.inl ⟨p.1,Nat.add_lt_add_right p.2 c⟩
  | inr p =>
    cases p with
    | inl e => exact Or.inr (Or.inl ⟨e.1,by rw [e.2]⟩)
    | inr e => exact Or.inr (Or.inr ⟨e.1,Nat.add_lt_add_right e.2 c⟩)

private theorem twice_minus (d s : U) :
    Trichotomy (if s < d then 2 else
      if d = s - d then 1 else if d < s - d then 0 else 2) (2*d.toNat) s.toNat := by
  rw [twoMul]
  split
  · rename_i h;exact Or.inr (Or.inr ⟨rfl,Nat.lt_of_lt_of_le h (leAddRight _ _)⟩)
  · rename_i h
    have e:=(difference s d (leOfNotLt h))
    split
    · rename_i k
      exact Or.inr (Or.inl ⟨rfl,by rw [←k] at e;exact e⟩)
    · rename_i ne
      split
      · rename_i l
        exact Or.inl ⟨rfl,Nat.lt_of_lt_of_eq (Nat.add_lt_add_right l d.toNat) e⟩
      · rename_i l
        have r:(s-d).toNat<d.toNat:=by
          apply ltOfNotLe
          intro h
          exact ne (UInt64.toNat_inj.mp (leAntisymm h (leOfNotLt l)))
        have g:=Nat.add_lt_add_right r d.toNat
        rw [e] at g
        exact Or.inr (Or.inr ⟨rfl,g⟩)

theorem relation_correct (s p q : U) :
    Trichotomy (relation s p q) (2*p.toNat) (s.toNat+2*q.toNat) := by
  unfold relation
  split
  · rename_i l
    exact Or.inl ⟨rfl,Nat.lt_of_lt_of_le (mulLtMulLeft (by decide : 0<2) l) (leAddLeft _ _)⟩
  · rename_i l
    have e:=difference p q (leOfNotLt l)
    have a:=translation (twice_minus (p-q) s) (2*q.toNat)
    rw [←Nat.left_distrib,e] at a
    exact a

theorem allowed_iff {k : U} {a b : Nat} (h : Trichotomy k a b) :
    allowed k=1 ↔ a≤b := by
  cases h with
  | inl p => rw [p.1];exact ⟨fun _=>Nat.le_of_lt p.2,fun _=>rfl⟩
  | inr p =>
    cases p with
    | inl q => rw [q.1];exact ⟨fun _=>Nat.le_of_eq q.2,fun _=>rfl⟩
    | inr q =>
      rw [q.1]
      exact ⟨fun e=>False.elim (badBit e),fun v=>False.elim (Nat.not_le_of_lt q.2 v)⟩

theorem contact_iff {k : U} {a b : Nat} (h : Trichotomy k a b) :
    contact k=1 ↔ a=b := by
  cases h with
  | inl p =>
    rw [p.1]
    exact ⟨fun e=>False.elim (badBit e),fun v=>False.elim (Nat.ne_of_lt p.2 v)⟩
  | inr p =>
    cases p with
    | inl q => rw [q.1];exact ⟨fun _=>q.2,fun _=>rfl⟩
    | inr q =>
      rw [q.1]
      exact ⟨fun e=>False.elim (badBit e),fun v=>False.elim (Nat.ne_of_lt q.2 v.symm)⟩

def observation (s : U) (x y : Ray) (n : Nat) :=
  relation s (positive x y n) (negative x y n)

theorem read_order {s : U} {x y : Ray} {n : Nat} (h : Ledger x y n) :
    Trichotomy (observation s x y n) (2*up x y n) (s.toNat+2*dn x y n) := by
  have g:=relation_correct s (positive x y n) (negative x y n)
  rw [h.2.2.1,h.2.2.2] at g
  exact g

theorem gap_check {s : U} {x y : Ray} {n : Nat} (a : en x n=s.toNat) (b : en y n=s.toNat) :
    (allowed (observation s x y n)=1 ↔ s.toNat≤gap2 x y n) ∧
    (contact (observation s x y n)=1 ↔ s.toNat=gap2 x y n) := by
  have h:=read_order (s:=s) (bounded_ledger (Nat.le_of_eq a) (Nat.le_of_eq b))
  exact ⟨Iff.trans (allowed_iff h) (clearance a b).1.symm,
         Iff.trans (contact_iff h) (clearance a b).2.symm⟩
end
end ShellMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace ShellMeter
open ShellFacts ShellFacts.Kit ShellFacts.IntegerProof
section
abbrev Vec := Nat → Int
abbrev Family := Nat → Vec
def unpack (x : Ray) (i : Nat) := decode (x i)
def unpackCloud (x : Cloud) (i : Nat) := unpack (x i)
def pack (z : Vec) (i : Nat) := encode (z i)
def packCloud (z : Family) (i : Nat) := pack (z i)

noncomputable def rawDot (n : Nat) (x y : Vec) : Int :=
  Nat.rec (Int.ofNat 0) (fun i a=>a+x i*y i) n
def rawBelow (s : Nat) (t : Int) : Prop :=
  ∃ k : Nat, Int.ofNat s+(-1 : Int)*(2*t)=Int.ofNat k
def RawConfiguration (d m s : Nat) (x : Family) : Prop :=
  (∃ n : Nat, Int.ofNat s=Int.ofNat (n+1)) ∧
  (∀ i, i<m → rawDot d (x i) (x i)=Int.ofNat s) ∧
  ∀ i, i<m → ∀ j, j<m → i≠j → rawBelow s (rawDot d (x i) (x j))

theorem dot_step (x y : Vec) (n : Nat) :
    rawDot (n+1) x y=rawDot n x y+x n*y n := rfl
theorem dot_masses (x y : Ray) (n : Nat) :
    Rep (rawDot n (unpack x) (unpack y)) (up x y n) (dn x y n) := by
  induction n with
  | zero => exact rep0
  | succ i ih => exact repAdd ih (decode_mass _ _)

theorem dot_energy (x : Ray) (n : Nat) :
    rawDot n (unpack x) (unpack x)=Int.ofNat (en x n) := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [dot_step,ih]
    unfold unpack
    rw [weight_decode]
    rfl

theorem raw_iff {t : Int} {a b : Nat} (h : Rep t a b) (s : Nat) :
    rawBelow s t ↔ 2*a≤s+2*b := by
  have neg : Rep (-1) 0 1:=repSelf _
  have g : Rep (2*t) (2*a) (2*b) := by
    have z:=repMul (natural_rep 2) h
    rw [Nat.zero_mul,Nat.zero_mul] at z
    exact z
  have r:=repMul neg g
  rw [Nat.zero_mul,Nat.one_mul,Nat.zero_add,Nat.zero_mul,Nat.one_mul,Nat.zero_add] at r
  have f:=repAdd (natural_rep s) r
  rw [Nat.zero_add] at f
  exact nonnegative_rep f

theorem dot_comparison (x y : Ray) (n s : Nat) :
    rawBelow s (rawDot n (unpack x) (unpack y)) ↔ 2*up x y n≤s+2*dn x y n :=
  raw_iff (dot_masses _ _ _) _

theorem dot_screen {s : U} {x y : Ray} {n : Nat} (h : Ledger x y n) :
    allowed (observation s x y n)=1 ↔ rawBelow s.toNat (rawDot n (unpack x) (unpack y)) :=
  Iff.trans (allowed_iff (read_order h)) (dot_comparison _ _ _ _).symm

theorem dot_symmetric (x y : Ray) (n : Nat) : rawDot n (unpack x) (unpack y)=rawDot n (unpack y) (unpack x) := by
  have e:=pair_symmetric x y n
  exact repEq (dot_masses _ _ _) (dot_masses _ _ _) (by rw [e.1,e.2])

theorem cast_eq {a b : Nat} (h : Int.ofNat a=Int.ofNat b) : a=b := congrArg pp h

theorem s_positive (s : U) : s≠0 ↔ ∃ n : Nat, Int.ofNat s.toNat=Int.ofNat (n+1) := by
  constructor
  · intro hn
    cases p:s.toNat with
    | zero => exact False.elim (hn (UInt64.toNat_inj.mp p))
    | succ i => exact ⟨i,rfl⟩
  · intro ⟨n,h⟩ e
    subst s
    exact Nat.noConfusion (show 0=n+1 from cast_eq h)
end
end ShellMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace ShellMeter
open ShellFacts ShellFacts.Kit ShellFacts.IntegerProof
section
def side (s : U) (x : Cloud) (d i j : Nat) : U :=
  if i<j then allowed (observation s (x i) (x j) d) else 1
def testPairs (s : U) (x : Cloud) (d m : Nat) : U :=
  every (fun i=>every (side s x d i) m) m
def testRows (s : U) (x : Cloud) (d m : Nat) : U :=
  every (fun i=>onSphere s (x i) d) m
def run (s : U) (x : Cloud) (d m : Nat) : U :=
  if s=0 then 0 else both (testRows s x d m) (testPairs s x d m)

theorem rows_iff {s : U} (nz : s≠0) (x : Cloud) (d m : Nat) :
    testRows s x d m=1 ↔ ∀ i, i<m → en (x i) d=s.toNat := by
  refine Iff.trans (every_true _ _) ?_
  exact ⟨fun h i hi=>((sphere_true _ _ _).mp (h i hi)).2,fun h i hi=>
    (sphere_true _ _ _).mpr ⟨nz,h i hi⟩⟩

theorem upper_triangle (s : U) (x : Cloud) (d m : Nat) :
    testPairs s x d m=1 ↔
    ∀ i, i<m → ∀ j, j<m → i<j → allowed (observation s (x i) (x j) d)=1 := by
  refine Iff.trans (every_true _ _) ?_
  constructor
  · intro p i hi j hj lt
    have e:side s x d i j=1:=(every_true _ _).mp (p i hi) j hj
    unfold side at e
    rw [ifPos lt] at e
    exact e
  · intro p i hi
    apply (every_true _ _).mpr
    intro j hj
    change side s x d i j=1
    unfold side
    split
    · exact p i hi j hj (by assumption)
    · rfl

theorem pair_test {s : U} {x : Cloud} {d m : Nat} (rows : ∀ i, i<m → en (x i) d=s.toNat) :
    testPairs s x d m=1 ↔ ∀ i, i<m → ∀ j, j<m → i≠j →
      rawBelow s.toNat (rawDot d (unpack (x i)) (unpack (x j))) := by
  have ref (i : Nat) (hi : i<m) (j : Nat) (hj : j<m) : Ledger (x i) (x j) d :=
    bounded_ledger (Nat.le_of_eq (rows i hi)) (Nat.le_of_eq (rows j hj))
  refine Iff.trans (upper_triangle _ _ _ _) ?_
  constructor
  · intro p i hi j hj ne
    cases em' (i<j) with
    | inl l => exact (dot_screen (ref i hi j hj)).mp (p i hi j hj l)
    | inr l =>
      have lt:j<i:=Nat.lt_of_le_of_ne (leOfNotLt l) (fun e=>ne e.symm)
      rw [dot_symmetric]
      exact (dot_screen (ref j hj i hi)).mp (p j hj i hi lt)
  · intro p i hi j hj lt
    exact (dot_screen (ref i hi j hj)).mpr (p i hi j hj (Nat.ne_of_lt lt))

theorem diagonal_iff (d m : Nat) (s : U) (x : Cloud) :
    (∀ i, i<m → en (x i) d=s.toNat) ↔
    (∀ i, i<m → rawDot d (unpackCloud x i) (unpackCloud x i)=Int.ofNat s.toNat) := by
  constructor
  · intro p i hi
    exact (dot_energy _ _).trans (congrArg Int.ofNat (p i hi))
  · intro p i hi
    exact cast_eq ((dot_energy _ _).symm.trans (p i hi))

theorem screen_iff (s : U) (x : Cloud) (d m : Nat) :
    run s x d m=1 ↔ RawConfiguration d m s.toNat (unpackCloud x) := by
  unfold run
  split
  · rename_i h
    exact ⟨fun e=>False.elim (badBit e),fun c=>False.elim (((s_positive s).mpr c.1) h)⟩
  · rename_i nz
    refine Iff.trans (both_true _ _) ?_
    constructor
    · intro p
      have r:=(rows_iff nz x d m).mp p.1
      exact ⟨(s_positive s).mp nz,(diagonal_iff _ _ _ _).mp r,(pair_test r).mp p.2⟩
    · intro p
      have r:=(diagonal_iff _ _ _ _).mpr p.2.1
      exact ⟨(rows_iff nz x d m).mpr r,(pair_test r).mpr p.2.2⟩
end
end ShellMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace ShellMeter
open ShellFacts ShellFacts.Kit ShellFacts.IntegerProof
section
def diff (x y : U) := decode x+(-1 : Int)*decode y
def disp (x y : Ray) (i : Nat) := diff (x i) (y i)
private theorem square_rule (x y : Int) :
    (x+(-1 : Int)*y)*(x+(-1 : Int)*y) + (2 : Int)*(x*y) = x*x+y*y := by
  have v:Rep (-1) 0 1:=repSelf _
  have u:=repSelf x
  have w:=repSelf y
  have h:=repAdd u (repMul v w)
  apply repEq (repAdd (repMul h h) (repMul (natural_rep 2) (repMul u w))) (repAdd (repMul u u) (repMul w w))
  simp only [-eq_self, twoMul, Nat.left_distrib, nRightDistrib, nMulAssoc,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_comm, nMulLeftComm, Nat.mul_zero,
    Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.one_mul];rfl

theorem difference_mass (x y : U) : Rep (diff x y*diff x y) (fee x y + 4*negMass x y) 0 := by
  let t:=amplitude (diff x y)
  let a:=posMass x y
  let b:=negMass x y
  have e : diff x y*diff x y=Int.ofNat (t*t):=abs_square _
  have f : diff x y*diff x y+Int.ofNat 2*(decode x*decode y) =
      decode x*decode x+decode y*decode y:=square_rule _ _
  rw [e,weight_decode,weight_decode] at f
  have v:=repMul (natural_rep 2) (decode_mass x y)
  rw [Nat.zero_mul,Nat.zero_mul] at v
  have h:=repAdd (natural_rep (t*t)) v
  rw [f] at h
  change weight x+weight y+(0+(2*b+0)) = 0+(t*t+(2*a+0)) at h
  rw [Nat.zero_add,Nat.zero_add,Nat.add_zero,Nat.add_zero,square_split,Nat.left_distrib] at h
  have g : t*t=fee x y + 4*negMass x y:=by
    apply ShellFacts.Kit.addRightCancel (c:=2*a)
    rw [←h,show 4*negMass x y=2*b+2*b from addMul 2 2 b]
    unfold b a
    simp only [-eq_self,Nat.add_zero,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm];rfl
  rw [e,g]
  exact natural_rep _

theorem measured_distance (x y : Ray) (n : Nat) :
    rawDot n (disp x y) (disp x y)=Int.ofNat (gap2 x y n) := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [dot_step,ih]
    apply repEq (repAdd (natural_rep _) (difference_mass _ _)) (natural_rep _)
    unfold gap2
    rw [dn_step,cost_step,Nat.left_distrib]
    simp only [-eq_self,Nat.add_zero,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm];rfl

theorem geometry_iff (s : U) (x : Cloud) (d m : Nat) :
    run s x d m=1 ↔ s≠0 ∧ (∀ i, i<m → en (x i) d=s.toNat) ∧
      ∀ i, i<m → ∀ j, j<m → i<j → s.toNat≤gap2 (x i) (x j) d := by
  unfold run
  split
  · rename_i h;exact ⟨fun e=>False.elim (badBit e),fun p=>False.elim (p.1 h)⟩
  · rename_i h
    refine Iff.trans (both_true _ _) ?_
    constructor
    · intro p
      have r:=(rows_iff h x d m).mp p.1
      exact ⟨h,r,fun i hi j hj lt=>(gap_check (r i hi) (r j hj)).1.mp
        ((upper_triangle _ _ _ _).mp p.2 i hi j hj lt)⟩
    · intro p
      have r:=p.2.1
      exact ⟨(rows_iff h x d m).mpr r,(upper_triangle _ _ _ _).mpr
        (fun i hi j hj lt=>(gap_check (r i hi) (r j hj)).1.mpr (p.2.2 i hi j hj lt))⟩
end
end ShellMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace ShellMeter
open ShellFacts ShellFacts.Kit ShellFacts.IntegerProof
section
def rawEnergy (x : Vec) : Nat → Nat :=
  tally fun i=>amplitude (x i)*amplitude (x i)

theorem integer_energy (x : Vec) (d : Nat) :
    rawDot d x x=Int.ofNat (rawEnergy x d) := by
  induction d with
  | zero => rfl
  | succ i ih =>
    rw [dot_step,ih,abs_square]
    rfl

theorem small_input {d s : Nat} {x : Vec} (e : rawDot d x x=Int.ofNat s)
    (b : s<UInt64.size) {i : Nat} (h : i<d) :
    amplitude (x i)<4294967296 := by
  apply (square_cut _).mpr
  have g : rawEnergy x d=s:=cast_eq ((integer_energy _ _).symm.trans e)
  rw [←g] at b
  exact Nat.lt_of_le_of_lt (tally_term (fun k=>amplitude (x k)*amplitude (x k)) h) b

theorem dot_transport {d : Nat} {x y a b : Vec} (hx : ∀ i, i<d → x i=a i)
    (hy : ∀ i, i<d → y i=b i) :
    rawDot d x y=rawDot d a b := by
  induction d with
  | zero => rfl
  | succ i ih =>
    rw [dot_step,dot_step,ih (fun k hk=>hx k (Nat.lt_succ_of_lt hk))
      (fun k hk=>hy k (Nat.lt_succ_of_lt hk)),hx i (Nat.lt_succ_self _),hy i (Nat.lt_succ_self _)]

def Rectangle (d m : Nat) (x y : Family) : Prop :=
  ∀ i, i<m → ∀ j, j<d → x i j=y i j

theorem transport {d m s : Nat} {x y : Family}
    (cfg : RawConfiguration d m s x) (h : Rectangle d m x y) :
    RawConfiguration d m s y := by
  refine ⟨cfg.1,fun i hi=>?_,fun i hi j hj ne=>?_⟩
  · rw [←dot_transport (h i hi) (h i hi)]
    exact cfg.2.1 i hi
  · rw [←dot_transport (h i hi) (h j hj)]
    exact cfg.2.2 i hi j hj ne

theorem no_domain_loss {d m s : Nat} {z : Family}
    (cfg : RawConfiguration d m s z) (cap : s<UInt64.size) :
    Rectangle d m z (unpackCloud (packCloud z)) ∧
    run (UInt64.ofNat s) (packCloud z) d m=1 := by
  have eq:Rectangle d m z (unpackCloud (packCloud z)):=fun i hi j hj=>
    (signed_roundtrip (z i j) (small_input (cfg.2.1 i hi) cap hj)).symm
  refine ⟨eq,(screen_iff _ _ _ _).mpr ?_⟩
  rw [word_read cap]
  exact transport cfg eq

theorem full_input_iff (d m s : Nat) (z : Family) :
    (RawConfiguration d m s z ∧ s<UInt64.size) ↔
    ∃ (r : U) (x : Cloud), r.toNat=s ∧ Rectangle d m z (unpackCloud x) ∧ run r x d m=1 := by
  constructor
  · intro ⟨cfg,cap⟩
    exact ⟨_,_,word_read cap,no_domain_loss cfg cap⟩
  · intro ⟨r,x,eq,same,passed⟩
    subst s
    exact ⟨transport ((screen_iff _ _ _ _).mp passed)
      (fun i hi j hj=>(same i hi j hj).symm),UInt64.toNat_lt _⟩
end
end ShellMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace ShellMeter
open ShellFacts ShellFacts.Kit ShellFacts.IntegerProof
section
def atIndex {α : Type} (fallback : α) : List α → Nat → α
  | [] => fun _=>fallback
  | h::t => fun k=>match k with | 0=>h | j+1=>atIndex fallback t j

def block (t : U) : List (List U) := [
  [t,t,0,0],[0-t,t,0,0],[t,0-t,0,0],[0-t,0-t,0,0],
  [t,0,t,0],[0-t,0,t,0],[t,0,0-t,0],[0-t,0,0-t,0],
  [0,t,t,0],[0,0-t,t,0],[0,t,0-t,0],[0,0-t,0-t,0],
  [t,0,0,t],[0-t,0,0,t],[t,0,0,0-t],[0-t,0,0,0-t],
  [0,t,0,t],[0,0-t,0,t],[0,t,0,0-t],[0,0-t,0,0-t],
  [0,0,t,t],[0,0,0-t,t],[0,0,t,0-t],[0,0,0-t,0-t]]
def roots (t : U) : Cloud :=
  fun i j=>atIndex 0 (atIndex [] (block t) i) j
def hits (s : U) (x : Cloud) (d i j : Nat) : Nat :=
  if i<j then (contact (observation s (x i) (x j) d)).toNat else 0
def contacts (s : U) (x : Cloud) (d m : Nat) : Nat :=
  tally (fun i=>tally (hits s x d i) m) m

theorem hit_exact (s : U) (x : Cloud) (d m i j : Nat)
    (ok : run s x d m=1) (hi : i<m) (hj : j<m) :
    hits s x d i j=1 ↔ i<j ∧ s.toNat=gap2 (x i) (x j) d := by
  have r:=((geometry_iff _ _ _ _).mp ok).2.1
  have h:=(gap_check (r i hi) (r j hj)).2
  unfold hits
  split
  · rename_i e; exact ⟨fun p=>⟨e,h.mp (UInt64.toNat_inj.mp p)⟩,fun p=>by rw [h.mpr p.2];rfl⟩
  · rename_i e; exact ⟨fun p=>False.elim ((by decide : (0:Nat)≠1) p),fun p=>False.elim (e p.1)⟩

theorem sum_limit (f : Nat → Nat) (k : Nat) (h : ∀ i, f i≤k) (n : Nat) :
    tally f n≤n*k := by
  induction n with
  | zero => rw [Nat.zero_mul];exact Nat.le_refl _
  | succ i ih =>
    rw [addOneMul]
    exact Nat.add_le_add ih (h i)

theorem contact_capacity (s : U) (x : Cloud) (d m : Nat) (h : m<4294967296) :
    contacts s x d m<UInt64.size := by
  apply Nat.lt_of_le_of_lt _ ((square_cut _).mp h)
  apply sum_limit
  intro i
  have bound (j : Nat) : hits s x d i j≤1:=by
    unfold hits contact
    split
    · split
      · exact Nat.le_refl _
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  exact Nat.le_trans (sum_limit _ 1 bound m) (Nat.le_of_eq (Nat.mul_one _))

theorem scaled_size (t : Nat) : 2*(t*t)<UInt64.size ↔ t≤3037000499 := by
  constructor
  · intro h
    apply leOfNotLt
    intro g
    have e:UInt64.size≤2*(3037000500*3037000500):=by decide
    exact Nat.not_le_of_lt h (Nat.le_trans e (mulLeMulLeft 2 (Nat.mul_le_mul g g)))
  · intro h
    exact Nat.lt_of_le_of_lt (mulLeMulLeft 2 (Nat.mul_le_mul h h)) (by decide)

theorem scaled_word (t : U) (h : t.toNat≤3037000499) :
    (turn (area t t)).toNat=2*(t.toNat*t.toNat) := by
  have b:=(scaled_size _).mpr h
  rw [twoMul] at b ⊢
  have g:=(exact_area t t).mpr (Nat.lt_of_le_of_lt (leAddRight _ _) b)
  unfold turn
  rw [word_add (by rw [g];exact b),g]
end
end ShellMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace ShellMeter
open ShellFacts ShellFacts.Kit ShellFacts.IntegerProof
section
theorem cubic_shell : run 2 (roots 1) 3 12=1 := by decide
theorem four_shell : run 2 (roots 1) 4 24=1 := by decide
theorem cubic_count : contacts 2 (roots 1) 3 12=24 := by decide
theorem four_count : contacts 2 (roots 1) 4 24=96 := by decide

theorem cubic_shell_integer : RawConfiguration 3 12 2 (unpackCloud (roots 1)) :=
  (screen_iff 2 (roots 1) 3 12).mp cubic_shell

theorem four_shell_integer : RawConfiguration 4 24 2 (unpackCloud (roots 1)) :=
  (screen_iff 2 (roots 1) 4 24).mp four_shell
end
end ShellMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace ShellMeter
open ShellFacts ShellFacts.Kit ShellFacts.IntegerProof
section
def pairMark (s : U) : U :=
  if s=0 then 1 else if s=1 then 1 else if s=18446744073709551615 then 1 else 0
def spread (t s : U) : U := if s=0 then 0 else if s=1 then t else 0-t

theorem at_map {α β : Type} (f : α → β) (z : α) (u : List α) (j : Nat) :
    atIndex (f z) (u.map f) j=f (atIndex z u j) := by
  induction u generalizing j with
  | nil => rfl
  | cons h t ih =>
    cases j with
    | zero => rfl
    | succ k => exact ih k

theorem at_table (f : U → U) (t : U) (i j : Nat) :
    atIndex (f 0) (atIndex [] ((block t).map (List.map f)) i) j=f (roots t i j) := by
  have eq:=at_map (List.map f) [] (block t) i
  change atIndex [] _ i=_ at eq
  rw [eq,at_map];rfl

theorem all_signs (i j : Nat) : pairMark (roots 1 i j)=1 := by
  have same:(block 1).map (List.map pairMark)=(block 1).map (List.map (fun _=>(1:U))):=rfl
  rw [←at_table pairMark 1 i j,same]
  exact at_table (fun _=>1) 1 i j

theorem scaled_roots (t : U) (i j : Nat) :
    roots t i j=spread t (roots 1 i j) :=
  at_table (spread t) 1 i j

theorem high_sign {t : U} (h : 0<t.toNat) (k : t.toNat≤3037000499) :
    top (0-t)=1 ∧ mag (0-t)=t.toNat := by
  have f : (0-t).toNat+t.toNat=UInt64.size:=by
    rw [flip_word h,subAddCancel _ _ (Nat.le_of_lt (UInt64.toNat_lt _))]
  have b : ¬ (0-t : U)<9223372036854775808:=by
    intro lt
    have d : (0-t).toNat+t.toNat<9223372036854775808+9223372036854775808:=
      Nat.add_lt_add lt (Nat.lt_of_le_of_lt k (by decide))
    rw [f] at d
    exact (by decide: ¬ UInt64.size<9223372036854775808+9223372036854775808) d
  constructor
  · unfold top;exact ifNeg b
  · unfold mag magnitude;rw [ifNeg b,undo_flip]

theorem spread_signs {t x : U} (h : 0<t.toNat) (k : t.toNat≤3037000499)
    (ok : pairMark x=1) :
    top (spread t x)=top x ∧ mag (spread t x)=t.toNat*mag x := by
  unfold pairMark at ok
  split at ok
  · rename_i z;subst x;exact ⟨rfl,(Nat.mul_zero _).symm⟩
  · split at ok
    · rename_i z;subst x
      have b : t<9223372036854775808:=Nat.lt_of_le_of_lt k (by decide : 3037000499<9223372036854775808)
      change top t=0 ∧ mag t=t.toNat*1
      unfold top mag magnitude
      rw [ifPos b,ifPos b,Nat.mul_one]
      exact ⟨rfl,rfl⟩
    · split at ok
      · rename_i z;subst x
        change top (0-t)=1 ∧ mag (0-t)=t.toNat*1
        rw [Nat.mul_one]
        exact high_sign h k
      · exact False.elim (badBit ok)
end
end ShellMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace ShellMeter
open ShellFacts ShellFacts.Kit ShellFacts.IntegerProof
section
def Stretched (x y : Ray) (t : Nat) := ∀ i, top (y i)=top (x i) ∧ mag (y i)=t*mag (x i)

theorem radial_scale {t : U} (h : 0<t.toNat) (k : t.toNat≤3037000499) (i : Nat) :
    Stretched (roots 1 i) (roots t i) t.toNat := by
  intro j
  rw [scaled_roots]
  exact spread_signs h k (all_signs _ _)

theorem tally_scale {f g : Nat → Nat} (t : Nat) (h : ∀ i, g i=t*f i) (n : Nat) :
    tally g n=t*tally f n := by
  induction n with
  | zero => exact (Nat.mul_zero _).symm
  | succ i ih => rw [tally_step,tally_step,ih,h,Nat.left_distrib]

private theorem scaled_mass (t a b : Nat) : t*a*(t*b)=t*t*(a*b) := by
  rw [←mulAssoc, mulRightComm t a t, mulAssoc]

theorem en_stretched {x a : Ray} {t : Nat} (h : Stretched x a t) (n : Nat) :
    en a n=t*t*en x n := by
  apply tally_scale
  intro i
  change weight (a i)=t*t*weight (x i)
  unfold weight
  rw [(h i).2,scaled_mass]

theorem up_stretched {x a y b : Ray} {t : Nat}
    (h : Stretched x a t) (g : Stretched y b t) (n : Nat) :
    up a b n=t*t*up x y n := by
  apply tally_scale
  intro i
  change posMass (a i) (b i)=t*t*posMass (x i) (y i)
  unfold posMass
  rw [(h i).1,(g i).1,(h i).2,(g i).2,scaled_mass]
  split
  · rfl
  · exact (Nat.mul_zero _).symm

theorem dn_stretched {x a y b : Ray} {t : Nat}
    (h : Stretched x a t) (g : Stretched y b t) (n : Nat) :
    dn a b n=t*t*dn x y n := by
  apply tally_scale
  intro i
  change negMass (a i) (b i)=t*t*negMass (x i) (y i)
  unfold negMass
  rw [(h i).1,(g i).1,(h i).2,(g i).2,scaled_mass]
  split
  · exact (Nat.mul_zero _).symm
  · rfl

theorem gap_stretched {x a y b : Ray} {t : Nat}
    (h : Stretched x a t) (g : Stretched y b t) (n : Nat) :
    gap2 a b n=t*t*gap2 x y n := by
  apply ShellFacts.Kit.addRightCancel (c:=2*up a b n)
  rw [distance_law,en_stretched h,en_stretched g,up_stretched h g,dn_stretched h g]
  rw [nMulLeftComm 2 (t*t),nMulLeftComm 2 (t*t)]
  rw [←Nat.left_distrib,←Nat.left_distrib,←Nat.left_distrib,distance_law]
end
end ShellMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace ShellMeter
open ShellFacts ShellFacts.Kit ShellFacts.IntegerProof
section
def radial (t : U) := turn (area t t)
theorem radial_read {t : U} (k : t.toNat≤3037000499) : (radial t).toNat=t.toNat*t.toNat*2 :=
  (scaled_word _ k).trans (Nat.mul_comm _ _)

theorem radial_screen {t : U} {d m : Nat} (h : 0<t.toNat) (k : t.toNat≤3037000499)
    (ok : run 2 (roots 1) d m=1) : run (radial t) (roots t) d m=1 := by
  obtain ⟨_,r,g⟩:=(geometry_iff _ _ _ _).mp ok
  have e:=radial_scale h k
  apply (geometry_iff _ _ _ _).mpr
  rw [radial_read k]
  refine ⟨?_, fun i hi=>?_, fun i hi j hj l=>?_⟩
  · have p:0<(radial t).toNat:=by
      rw [radial_read k]
      exact Nat.mul_pos (Nat.mul_pos h h) (by decide)
    intro z;rw [z] at p
    exact Nat.lt_irrefl _ p
  · rw [en_stretched (e i),r i hi];rfl
  · rw [gap_stretched (e i) (e j)]
    exact mulLeMulLeft _ (g i hi j hj l)

theorem radial_count {t : U} {d m : Nat} (h : 0<t.toNat) (k : t.toNat≤3037000499)
    (ok : run 2 (roots 1) d m=1) :
    contacts (radial t) (roots t) d m=contacts 2 (roots 1) d m := by
  have p:=radial_screen h k ok
  have e:=radial_scale h k
  have test (u : U) (x : Cloud) (i j : Nat) :
      hits u x d i j=0 ∨ hits u x d i j=1:=by
    unfold hits contact
    split
    · split
      · exact Or.inr rfl
      · exact Or.inl rfl
    · exact Or.inl rfl
  apply tally_equal
  intro i hi
  apply tally_equal
  intro j hj
  have iff : hits (radial t) (roots t) d i j=1 ↔ hits 2 (roots 1) d i j=1 := by
    refine Iff.trans (hit_exact _ _ _ _ _ _ p hi hj)
      (Iff.trans ?_ (hit_exact _ _ _ _ _ _ ok hi hj).symm)
    rw [gap_stretched (e i) (e j),radial_read k]
    have pos:=Nat.mul_pos h h
    exact ⟨fun g=>⟨g.1,leAntisymm (leOfMulLeMulLeft pos (Nat.le_of_eq g.2))
      (leOfMulLeMulLeft pos (Nat.le_of_eq g.2.symm))⟩,fun g=>⟨g.1,congrArg (fun z=>t.toNat*t.toNat*z) g.2⟩⟩
  cases test (radial t) (roots t) i j with
  | inl z =>
    cases test 2 (roots 1) i j with
    | inl w => exact z.trans w.symm
    | inr w => exact (iff.mpr w).trans w.symm
  | inr z => exact z.trans (iff.mp z).symm

theorem cubic_scale (t : U) (h : 0<t.toNat) (k : t.toNat≤3037000499) :
    run (radial t) (roots t) 3 12=1 ∧ contacts (radial t) (roots t) 3 12=24 :=
  ⟨radial_screen h k cubic_shell,(radial_count h k cubic_shell).trans cubic_count⟩

theorem four_scale (t : U) (h : 0<t.toNat) (k : t.toNat≤3037000499) :
    run (radial t) (roots t) 4 24=1 ∧ contacts (radial t) (roots t) 4 24=96 :=
  ⟨radial_screen h k four_shell,(radial_count h k four_shell).trans four_count⟩
end
end ShellMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace ShellMeter
open ShellFacts ShellFacts.Kit ShellFacts.IntegerProof
section
def History (a b p q : U) (x y : Ray) (n : Nat) : Prop :=
  (continueAt a (fun i=>areaTerm (x i) (x i)) n).toNat = a.toNat+en x n ∧
  (continueAt b (fun i=>areaTerm (y i) (y i)) n).toNat = b.toNat+en y n ∧
  (continueAt p (fun i=>posTerm (x i) (y i)) n).toNat = p.toNat+up x y n ∧
  (continueAt q (fun i=>negTerm (x i) (y i)) n).toNat = q.toNat+dn x y n

theorem any_start_iff (a b p q : U) (x y : Ray) (n : Nat) :
    History a b p q x y n ↔
      a.toNat+en x n<UInt64.size ∧ b.toNat+en y n<UInt64.size ∧
      p.toNat+up x y n<UInt64.size ∧ q.toNat+dn x y n<UInt64.size := by
  have E (v : U) (z : Ray) :
      (continueAt v (fun i=>areaTerm (z i) (z i)) n).toNat=v.toNat+en z n ↔
      v.toNat+en z n<UInt64.size:=stream_iff _ (fun _=>rfl) _
  have P := stream_iff p (g:=fun i=>posMass (x i) (y i)) (f:=fun i=>posTerm (x i) (y i))
    (fun i=>(terms_read _ _).1) n
  have Q := stream_iff q (g:=fun i=>negMass (x i) (y i)) (f:=fun i=>negTerm (x i) (y i))
    (fun i=>(terms_read _ _).2) n
  constructor
  · intro ⟨j,k,r,t⟩
    exact ⟨(E _ _).mp j,(E _ _).mp k,P.mp r,Q.mp t⟩
  · intro ⟨j,k,r,t⟩
    exact ⟨(E _ _).mpr j,(E _ _).mpr k,P.mpr r,Q.mpr t⟩

theorem contract (a b p q : U) (x y : Ray) (n : Nat)
    (start : 2*(p.toNat+q.toNat)≤a.toNat+b.toNat) :
    (a.toNat+en x n<UInt64.size ∧ b.toNat+en y n<UInt64.size) ↔
    (∀ i, i≤n → History a b p q x y i) := by
  constructor
  · intro h i hi
    have ax:=Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_refl _) (energy_mono x hi)) h.1
    have byy:=Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_refl _) (energy_mono y hi)) h.2
    obtain ⟨z,e⟩:=exAddOfLe start
    have c:=initial_capacity e (x:=x) (y:=y) (n:=i) (s:=UInt64.size-1)
      (Nat.le_pred_of_lt ax) (Nat.le_pred_of_lt byy)
    have cap:=Nat.lt_of_le_of_lt c (by decide : UInt64.size-1<UInt64.size)
    exact (any_start_iff _ _ _ _ _ _ _).mpr ⟨ax,byy,Nat.lt_of_le_of_lt (leAddRight _ _) cap,
      Nat.lt_of_le_of_lt (leAddLeft _ _) cap⟩
  · intro h
    have k:=(any_start_iff _ _ _ _ _ _ _).mp (h n (Nat.le_refl _))
    exact ⟨k.1,k.2.1⟩

theorem zero_history (x y : Ray) (n : Nat) : History 0 0 0 0 x y n ↔ Ledger x y n := by
  unfold History
  change _=0+_ ∧ _=0+_ ∧ _=0+_ ∧ _=0+_ ↔ _
  rw [from_zero,from_zero,from_zero,from_zero,Nat.zero_add,Nat.zero_add,Nat.zero_add,Nat.zero_add]
  exact Iff.rfl
end
end ShellMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace ShellMeter
open ShellFacts ShellFacts.Kit ShellFacts.IntegerProof
section
theorem twice_overflow :
    let s : U := 9223372036854775808
    turn s=0 ∧ relation s s 0=2 ∧ allowed (relation s s 0)=0 ∧
    run s (fun _ _=>2147483648) 2 2=0 := by decide

theorem cube_boundary :
    radial 3037000499=18446744061852498002 ∧
    radial 3037000500=290948384 ∧
    2*(3037000500*3037000500)≥UInt64.size := by decide

theorem hidden_square :
    let x : Ray := fun _=>9223372036854775808
    reading x 1=0 ∧ narrow (x 0)=0 ∧ every (vertex 2 x) 1=0 ∧
    (2:Nat)<en x 1 := by decide

theorem wrong_side :
    relation 2 0 1=0 ∧ contact (relation 2 1 0)=1 ∧
    relation 2 (0-1) 0=2 := by decide

theorem equal_output :
    let a : Ray := fun _=>1
    let b : Ray := fun _=>18446744073709551615
    a 0≠b 0 ∧ observation 2 a a 2=observation 2 b b 2 ∧
    positive a a 2=positive b b 2 ∧ negative a a 2=negative b b 2 ∧
    slack 2 a a 2=slack 2 b b 2 := by decide

theorem empty_rows : run 0 (roots 1) 3 0=0 ∧ run 1 (roots 1) 3 0=1 ∧
    run 1 (roots 1) 0 1=0 := by decide

theorem invalid_start :
    let x : Ray := fun _=>1
    let p : U := 18446744073709551615
    (0:Nat)+en x 1<UInt64.size ∧
    ¬ History 0 0 p 0 x x 1 := by
  intro x p
  refine ⟨by decide,fun h=>?_⟩
  have g:=(any_start_iff _ _ _ _ _ _ _).mp h
  exact (by decide : ¬ (18446744073709551615:Nat)+1<UInt64.size) g.2.2.1

theorem capacity_matters :
    let x : Ray := fun _=>2
    Ledger x x 1 ∧ ¬ SafeRun 3 x x 1 := by
  intro x
  exact ⟨(ledger_iff _ _ _).mpr ⟨by decide, by decide⟩,
    fun h=>(by decide : ¬ (4:Nat)≤3) ((safe_run _ _ _ _).mp h).1⟩
end
end ShellMeter
