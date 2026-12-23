set_option genInjectivity false
/-!
EXACT DECLARATION-LEVEL EXTRACT of a larger zero-import source (3350 lines; source sha256 prefixes: a83026379e4abce4).
Kept: 208 target theorems and every declaration that their statements and proofs use.
Removed: all other declarations. The statement fingerprint of every target equals the one in the source.
Prose below was written for the full source and may mention declarations that are no longer present.
-/

set_option autoImplicit false
set_option genCtorIdx false
set_option maxHeartbeats 3600000
set_option maxRecDepth 100000
namespace SignalFacts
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

/-! ### Truncated subtraction -/

theorem subAddCancel : ∀ (x y : Nat), y ≤ x → x - y + y = x
  | _, 0, _ => rfl
  | 0, _+1, h => absurd h (Nat.not_succ_le_zero _)
  | x+1, y+1, h => by
    rw [Nat.succ_sub_succ]
    exact congrArg Nat.succ (subAddCancel x y (Nat.le_of_succ_le_succ h))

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

namespace FiniteCodes

universe u v
variable {V : Type u} {W : Type v}

/-- Two vertices are apart when they are distinct and nonadjacent. -/
noncomputable def independent (apart : V → V → Bool) : List V → Bool
  | [] => true
  | x :: xs => xs.all (apart x) && independent apart xs

theorem both {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> cases h <;> exact ⟨rfl,rfl⟩

theorem andTrue {a b : Bool} (h : a = true) (g : b = true) : (a && b) = true := by
  cases h; cases g; rfl

theorem allIff (f : V → Bool) (xs : List V) :
    xs.all f = true ↔ ∀ x, x ∈ xs → f x = true := by
  induction xs with
  | nil => exact ⟨(fun _ _ h => nomatch h), fun _ => rfl⟩
  | cons a xs ih =>
    constructor
    · intro h x mem
      change (f a && xs.all f) = true at h
      cases mem with
      | head => exact (both h).1
      | tail _ hm => exact ih.mp (both h).2 _ hm
    · intro h
      exact andTrue (h a (.head _)) (ih.mpr fun x hx => h x (.tail _ hx))

private theorem memMap {f : V → W} {x : V} {xs : List V} (h : x ∈ xs) :
    f x ∈ xs.map f := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

private noncomputable def subsets : List V → List (List V)
  | [] => [[]]
  | x::xs => let ss := subsets xs; ss ++ ss.map (x::·)

private theorem subset_mem {xs ys : List V} (h : xs.Sublist ys) : xs ∈ subsets ys := by
  induction h with
  | slnil => exact .head _
  | cons x _ ih => exact List.mem_append_left _ ih
  | cons_cons x _ ih => exact List.mem_append_right _ (memMap ih)

private noncomputable def best (ok : List V → Bool) : List (List V) → List V
  | [] => []
  | s::ss => if ok s = true ∧ (best ok ss).length ≤ s.length then s else best ok ss

private theorem best_good (ok : List V → Bool) (h0 : ok [] = true) (ss : List (List V)) :
    ok (best ok ss) = true := by
  induction ss with
  | nil => exact h0
  | cons s ss ih =>
    unfold best
    split
    · rename_i h; exact h.1
    · exact ih

private theorem best_largest (ok : List V → Bool) {xs : List V} (hs : ok xs = true)
    {ss : List (List V)} (hm : xs ∈ ss) : xs.length ≤ (best ok ss).length := by
  induction hm with
  | head =>
    unfold best
    split
    · exact Nat.le_refl _
    · rename_i h
      exact (Nat.le_total _ _).elim id (fun e => False.elim (h ⟨hs,e⟩))
  | tail x _ ih =>
    unfold best
    split
    · rename_i h; exact Nat.le_trans ih h.2
    · exact ih

noncomputable def maximumCode (apart : V → V → Bool) (vertices : List V) : List V :=
  best (independent apart) (subsets vertices)

/-- The maximum size of an independent sublist of the given finite vertex list. -/
noncomputable def alpha (apart : V → V → Bool) (vertices : List V) : Nat := (maximumCode apart vertices).length

theorem independence_lower_bound {apart : V → V → Bool} {code vertices : List V}
    (sub : code.Sublist vertices) (ok : independent apart code = true) : code.length ≤ alpha apart vertices :=
  best_largest _ ok (subset_mem sub)

theorem maximum_good (apart : V → V → Bool) (vs : List V) :
    independent apart (maximumCode apart vs) = true := best_good _ rfl _

end FiniteCodes
namespace CycleSeven

/-- Descending enumeration gives a canonical vertex order for each power. -/
noncomputable def vertices : Nat → List Nat
  | 0 => []
  | n+1 => n :: vertices n

noncomputable def apart : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k+1, x, y =>
    let a := x%7
    let b := y%7
    let d := a-b+(b-a)
    (decide (2 ≤ d) && decide (d ≤ 5)) || apart k (x/7) (y/7)

noncomputable def independenceNumber (k : Nat) := FiniteCodes.alpha (apart k) (vertices (7^k))

noncomputable def ordered : Nat → List Nat → Bool
  | _, [] => true
  | n, x::xs => decide (x<n) && ordered x xs

private theorem initialSegment {m n : Nat} (h : m ≤ n) : (vertices m).Sublist (vertices n) := by
  induction h with
  | refl => exact List.Sublist.refl _
  | step _ ih => exact .cons _ ih

private theorem order_sub {n : Nat} {xs : List Nat} (h : ordered n xs = true) : xs.Sublist (vertices n) := by
  induction xs generalizing n with
  | nil => exact List.nil_sublist _
  | cons x xs ih =>
    have u := FiniteCodes.both h
    have le : x+1 ≤ n := of_decide_eq_true u.1
    exact (List.Sublist.cons_cons x (ih u.2)).trans (initialSegment le)

/-- A finite certificate gives an integer-power Shannon bound at dimension k. -/
theorem certified_bound (k : Nat) (xs : List Nat) (range : ordered (7^k) xs = true)
    (separated : FiniteCodes.independent (apart k) xs = true) : xs.length ≤ independenceNumber k :=
  FiniteCodes.independence_lower_bound (order_sub range) separated

noncomputable def code2 : List Nat := [
    44, 39, 34, 29, 24, 19, 14, 9, 4, 0]

theorem dimension_2_lower : 10 ≤ independenceNumber 2 :=
  certified_bound 2 code2 (by decide +kernel) (by decide +kernel)

end CycleSeven
end SignalFacts
namespace SignalMeter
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

open SignalFacts.Kit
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

end SignalMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace SignalMeter
open SignalFacts SignalFacts.Kit SignalFacts.FiniteCodes SignalFacts.CycleSeven
section
def top (x : UInt64) : UInt64 :=
  if x < 9223372036854775808 then 0 else 1
def turn (x : UInt64) : UInt64 := x + x
def test (r bit : UInt64) : UInt64 := r + r + bit
def tail (n : UInt64) : UInt64 := if n < 7 then n else n - 7
def quotient (q n : UInt64) : UInt64 :=
  if n < 7 then q + q else q + q + 1
def digit (x : UInt64) : UInt64 := if x < 7 then 1 else 0
def allow (x r : UInt64) : UInt64 :=
  if r < 7 then
    if x < 2635249153387078802 then 1 else
      if x = 2635249153387078802 then if r < 2 then 1 else 0 else 0
  else 0
def encode (x r : UInt64) : UInt64 := 7*x+r
def reveal (x bit : UInt64) : UInt64 :=
  if bit = 0 then x else if x = 6 then 0 else x + 1
def admits (x y : UInt64) : UInt64 :=
  if y = x then 1 else
    if x = 6 then if y = 0 then 1 else 0
    else if y = x+1 then 1 else 0
def span (x y : UInt64) : UInt64 :=
  if x < y then y-x else x-y
def disjoint (d : UInt64) : UInt64 :=
  if d < 2 then 0 else if d < 6 then 1 else 0
def witness (x y : UInt64) : UInt64 :=
  if x=6 then if y=0 then y else x
  else if y=x+1 then y else x
def ordered (n x : UInt64) : UInt64 := if x < n then 1 else 0
def found (seen now : UInt64) : UInt64 := if now=1 then 1 else seen
def valid (all now : UInt64) : UInt64 := if now=1 then all else 0
def count (s hit : UInt64) : UInt64 := if hit=1 then s+1 else s
def select (v x hit : UInt64) : UInt64 := if hit=1 then x else v
end
end SignalMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace SignalMeter
open SignalFacts SignalFacts.Kit SignalFacts.FiniteCodes SignalFacts.CycleSeven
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
end SignalMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace SignalMeter
open SignalFacts SignalFacts.Kit SignalFacts.FiniteCodes SignalFacts.CycleSeven
section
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

theorem index_tail {n b count : Nat} (hb : 0<b) :
    n/b<count ↔ n<count*b :=
  ⟨fun h => ltOfNotLe (fun f => notLeOfLt h ((floor_bounded hb).mpr f)),
   fun h => ltOfNotLe (fun f => notLeOfLt h ((floor_bounded hb).mp f))⟩

theorem power_order {i j : Nat} (h : i≤j) : 7^i≤7^j :=
  Nat.pow_le_pow_right (by decide : 0<7) h

theorem fits_seven (k : Nat) : 7^k<UInt64.size ↔ k≤22 := by
  constructor
  · intro h
    apply leOfNotLt
    intro e
    exact notLeOfLt h (Nat.le_trans (by decide : UInt64.size≤7^23) (power_order e))
  · intro h
    exact Nat.lt_of_le_of_lt (power_order h) (by decide)

theorem whole_alphabet (k : Nat) : (∀ x, x<7^k → x<UInt64.size) ↔ k≤22 := by
  constructor
  · intro all
    apply leOfNotLt
    intro g
    have hi:=Nat.lt_of_lt_of_le (by decide : UInt64.size<7^23) (power_order g)
    exact Nat.lt_irrefl _ (all _ hi)
  · intro h x h'
    exact Nat.lt_trans h' ((fits_seven k).mpr h)
end
end SignalMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace SignalMeter
open SignalFacts SignalFacts.Kit SignalFacts.FiniteCodes SignalFacts.CycleSeven
section
def join (q r : Nat) := q*7+r

theorem number_inverse (n : Nat) : join (n/7) (n%7)=n :=
  (digits_split n (by decide : 0<7)).symm

theorem split_inverse (q r : Nat) (d : r<7) :
    join q r / 7=q ∧ join q r % 7=r := read_digits d rfl

theorem digit_bound {k n : Nat} (h : n<7^(k+1)) : n/7<7^k :=
  (index_tail (by decide)).mpr (by rw [Nat.pow_succ] at h;exact h)

theorem join_bound {k x r : Nat} (h : x<7^k) (d : r<7) : join x r < 7^(k+1) := by
  rw [Nat.pow_succ]
  apply (index_tail (by decide : 0<7)).mp
  rw [(split_inverse x r d).1]
  exact h

theorem test_read {r b : U} (h : r.toNat<7) (bit : b.toNat<2) :
    (test r b).toNat=r.toNat+r.toNat+b.toNat ∧ (test r b).toNat<14 := by
  have a:r.toNat+r.toNat+b.toNat≤6+6+1:=
    Nat.add_le_add (Nat.add_le_add (Nat.le_of_succ_le_succ h) (Nat.le_of_succ_le_succ h))
      (Nat.le_of_succ_le_succ bit)
  have f:=Nat.lt_of_le_of_lt a (by decide : 6+6+1<UInt64.size)
  have g : (r+r).toNat=r.toNat+r.toNat :=
    word_add (Nat.lt_of_le_of_lt (leAddRight _ _) f)
  unfold test
  rw [word_add (show (r+r).toNat+b.toNat < UInt64.size by rw [g];exact f),g]
  exact ⟨rfl,Nat.succ_le_succ a⟩

def carry (z : U) : Nat := if z<7 then 0 else 1

theorem tail_reduction (z : U) (h : z.toNat<14) :
    z.toNat=join (carry z) (tail z).toNat ∧ (tail z).toNat<7 := by
  unfold join carry tail
  cases (inferInstance : Decidable (z<7)) with
  | isTrue d =>
    rw [ifPos d,ifPos d,Nat.zero_mul,Nat.zero_add]
    exact ⟨rfl,d⟩
  | isFalse d =>
    have hz : 7≤z.toNat:=leOfNotLt d
    rw [ifNeg d,ifNeg d,word_diff (s:=z) (r:=7) hz]
    change z.toNat=7+(z.toNat-7) ∧ z.toNat-7<7
    have x:=subAddCancel z.toNat 7 hz
    refine ⟨by rw [Nat.add_comm,x],?_⟩
    exact ltOfAddLtAddRight (c:=7) (by rw [x];exact h)

theorem quotient_read (u z : U) {q : Nat} (ok : u.toNat=q%UInt64.size) :
    (quotient u z).toNat=(q+q+carry z)%UInt64.size := by
  have a : (u+u).toNat=(q+q)%UInt64.size:=by
    change (u.toNat+u.toNat)%UInt64.size=_
    rw [ok]
    exact (addMod q q _ (by decide)).symm
  unfold quotient carry
  cases (inferInstance : Decidable (z<7)) with
  | isTrue d => rw [ifPos d,ifPos d];exact a
  | isFalse d =>
    rw [ifNeg d,ifNeg d]
    change ((u+u).toNat+1)%UInt64.size=_
    rw [a]
    exact (addMod (q+q) 1 _ (by decide)).symm

theorem reform (q r b c s : Nat) (z : r+r+b=join c s) :
    join q r + join q r + b=join (q+q+c) s := by
  unfold join at z ⊢
  rw [addMul (q+q) c,addMul q q, Nat.add_assoc _ (c*7), ←z,
      Nat.add_assoc (q*7) r, Nat.add_left_comm r (q*7), ←Nat.add_assoc (q*7) (q*7),
      Nat.add_assoc]
end
end SignalMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace SignalMeter
open SignalFacts SignalFacts.Kit SignalFacts.FiniteCodes SignalFacts.CycleSeven
section
def Doubling {A : Type} [Tally A] (s bits : Nat → A) (n : Nat) : Prop :=
  Balanced s (fun _ => Tally.zero) (fun i => Tally.add (s i) (bits i)) n

theorem serial_balance {A : Type} [Tally A] (s bits : Nat → A) (n : Nat) :
    (∀ i, i<n → s (i+1)=Tally.add (Tally.add (s i) (s i)) (bits i)) ↔
    (∀ j, j≤n → Doubling s bits j) := by
  have t:=finite_balance s (fun _ => Tally.zero) (fun i => Tally.add (s i) (bits i)) n
  constructor
  · intro step
    apply t.mp
    intro i hi
    rw [Tally.comm,Tally.zero_add,step i hi,Tally.assoc]
  · intro h i hi
    have e:=t.mpr h i hi
    rw [Tally.comm (s (i+1)),Tally.zero_add,←Tally.assoc] at e
    exact e

def widen (x : Nat) (bits : Nat → Nat) : Nat → Nat
 | 0 => x
 | i+1 => widen x bits i + widen x bits i + bits i

theorem widens (x : Nat) (bits : Nat → Nat) {i j : Nat} (h : i≤j) :
    widen x bits i ≤ widen x bits j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    rw [widen]
    exact Nat.le_trans ih (Nat.le_trans (leAddRight _ _) (leAddRight _ _))

theorem all_prefixes (x : Nat) (bits : Nat → Nat) (n : Nat) :
    Doubling (widen x bits) bits n :=
  (serial_balance _ _ n).mp (fun _ _ => rfl) _ (Nat.le_refl _)

def advance (q r b : U) : U × U := (quotient q (test r b),tail (test r b))

def reflect (u : U × U) (x : Nat) : Prop :=
  u.1.toNat=(x/7)%UInt64.size ∧ u.2.toNat=x%7

theorem advance_modulo {u : U × U} {x : Nat} {b : U} (h : reflect u x) (hb : b.toNat<2) :
    reflect (advance u.1 u.2 b) (x+x+b.toNat) := by
  have hr : u.2.toNat<7 := h.2.symm ▸ (modLt x (by decide : 0<7))
  have a:=test_read hr hb
  have t:=tail_reduction (test u.2 b) a.2
  have f:=reform (x/7) (x%7) b.toNat _ _ (by rw [←h.2,←a.1];exact t.1)
  rw [number_inverse] at f
  have g:=read_digits t.2 f
  unfold reflect advance
  rw [g.1,g.2]
  exact ⟨quotient_read _ _ h.1,rfl⟩

def ticks (q r : U) (bs : Nat → U) : Nat → U × U
  | 0 => (q,r)
  | i+1 => let u:=ticks q r bs i; advance u.1 u.2 (bs i)

def whole (q r : U) (bs : Nat → U) := widen (join q.toNat r.toNat) (fun i => (bs i).toNat)

def Binary (bs : Nat → U) (n : Nat) := ∀ i, i<n → (bs i).toNat<2

theorem scan_balance (q r : U) (hr : r.toNat<7) (bs : Nat → U) {n : Nat} (p : Binary bs n) :
    reflect (ticks q r bs n) (whole q r bs n) := by
  induction n with
  | zero =>
    unfold whole
    rw [ticks,widen]
    have z:=split_inverse q.toNat _ hr
    unfold reflect
    rw [z.1,z.2,modOfLt (UInt64.toNat_lt _)]
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    exact advance_modulo (ih fun i hi => p i (Nat.lt_succ_of_lt hi)) (p n (Nat.lt_succ_self _))

theorem arbitrary_origin {q r : U} (hr : r.toNat<7) {bs : Nat → U} {n : Nat} (p : Binary bs n)
    (x : Nat → Nat) :
    (x 0=join q.toNat r.toNat ∧ ∀ j, j≤n → Doubling x (fun i => (bs i).toNat) j) ↔
    (∀ i, i≤n → x i=whole q r bs i ∧ reflect (ticks q r bs i) (x i)) := by
  have h:=serial_balance x (fun i => (bs i).toNat) n
  constructor
  · intro a i hi
    have eq:x i=whole q r bs i:=by
      induction i with
      | zero => exact a.1
      | succ i ih =>
        rw [h.mpr a.2 i hi,ih (Nat.le_of_succ_le hi)]
        rfl
    rw [eq]
    exact ⟨rfl,scan_balance _ _ hr _ fun j hj => p _ (Nat.lt_of_lt_of_le hj hi)⟩
  · intro a
    refine ⟨(a 0 (Nat.zero_le _)).1,h.mp ?_⟩
    intro i hi
    rw [(a (i+1) hi).1,(a i (Nat.le_of_lt hi)).1]
    rfl
end
end SignalMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace SignalMeter
open SignalFacts SignalFacts.Kit SignalFacts.FiniteCodes SignalFacts.CycleSeven
section
def correct (u : U × U) (x : Nat) : Prop :=
  u.1.toNat=x/7 ∧ u.2.toNat=x%7

theorem read_window {u : U × U} {x : Nat} (a : reflect u x) :
    correct u x ↔ x<UInt64.size*7 := by
  constructor
  · intro h
    apply (index_tail (by decide : 0<7)).mp
    rw [←h.1]
    exact UInt64.toNat_lt _
  · intro h
    exact ⟨a.1.trans (modOfLt ((index_tail (by decide)).mpr h)),a.2⟩

theorem all_stages {q r : U} (hr : r.toNat<7) {bs : Nat → U} {n : Nat} (p : Binary bs n) :
    (∀ i, i≤n → correct (ticks q r bs i) (whole q r bs i)) ↔ whole q r bs n < UInt64.size*7 := by
  constructor
  · intro f
    exact (read_window (scan_balance _ _ hr _ p)).mp (f _ (Nat.le_refl _))
  · intro h i hi
    have e:=scan_balance q r hr bs (n:=i) (fun j hj => p _ (Nat.lt_of_lt_of_le hj hi))
    exact (read_window e).mpr (Nat.lt_of_le_of_lt (widens _ _ hi) h)

def tape (w : U) (i : Nat) := top (trailing w i)
def divide (w : U) := ticks 0 0 (tape w) 64

theorem readers (w : U) (n : Nat) : Binary (tape w) n := by
  intro i hi
  unfold tape
  cases read_top (trailing w i) with
  | inl h => rw [h];decide
  | inr h => rw [h];decide

theorem written (w : U) (i : Nat) : whole 0 0 (tape w) i = leading w i := by
  induction i with
  | zero => rfl
  | succ i h =>
    change whole 0 0 (tape w) i+whole 0 0 (tape w) i+(tape w i).toNat=_
    rw [h,leading]
    rfl

theorem full_stages (w : U) {i : Nat} (hi : i≤64) :
    correct (ticks 0 0 (tape w) i) (leading w i) := by
  have a:=all_stages (q:=0) (r:=0) (by decide) (readers w 64)
  have f:whole 0 0 (tape w) 64 < UInt64.size*7:=by
    rw [written,(whole_word w).1]
    exact Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (by decide)
  rw [←written]
  exact a.mpr f i hi

theorem whole_read (w : U) : correct (divide w) w.toNat := by
  have h:=full_stages w (Nat.le_refl _)
  rw [(whole_word w).1] at h
  exact h

theorem reversible (w : U) :
    join (divide w).1.toNat (divide w).2.toNat=w.toNat ∧ (divide w).2.toNat<7 := by
  rw [(whole_read w).1,(whole_read w).2]
  exact ⟨number_inverse _, modLt _ (by decide)⟩

theorem pack_word (x r : U) :
    (encode x r).toNat=join x.toNat r.toNat%UInt64.size := by
  change ((7*x.toNat)%UInt64.size+r.toNat)%UInt64.size=(x.toNat*7+r.toNat)%UInt64.size
  rw [Nat.mul_comm 7]
  have h:=addMod (x.toNat*7) r.toNat UInt64.size (by decide)
  rw [modOfLt (UInt64.toNat_lt r)] at h
  exact h.symm

theorem final_read_exact (x r : U) :
    (encode x r).toNat=join x.toNat r.toNat ↔ join x.toNat r.toNat<UInt64.size := by
  constructor
  · intro eq;rw [←eq];exact UInt64.toNat_lt _
  · intro b; exact (pack_word _ _).trans (modOfLt b)

theorem restore (w : U) : encode (divide w).1 (divide w).2=w := by
  apply UInt64.toNat_inj.mp
  rw [pack_word,(reversible w).1,modOfLt (UInt64.toNat_lt _)]
end
end SignalMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace SignalMeter
open SignalFacts SignalFacts.Kit SignalFacts.FiniteCodes SignalFacts.CycleSeven
section
theorem prior_digit {a b d e : Nat} (h : a<b) (ok : d<7) : join a d < join b e := by
  apply Nat.lt_of_lt_of_le _ (leAddRight (b*7) e)
  apply (index_tail (by decide : 0<7)).mp
  rw [(split_inverse a d ok).1]
  exact h

theorem join_compare {a b d e : Nat} (x : d<7) (y : e<7) :
    join a d<join b e ↔ a<b ∨ (a=b ∧ d<e) := by
  constructor
  · intro h
    cases Nat.lt_or_ge a b with
    | inl t => exact .inl t
    | inr t =>
      cases Nat.lt_or_eq_of_le t with
      | inl g => exact False.elim (notLtOfLe (Nat.le_of_lt (prior_digit g y)) h)
      | inr g =>
        rw [g] at h
        exact .inr ⟨g.symm,ltOfAddLtAddLeft h⟩
  · intro h
    cases h with
    | inl t => exact prior_digit t x
    | inr t => rw [t.1];exact Nat.add_lt_add_left t.2 _

theorem one_iff {a : Prop} (d : Decidable a) : (@ite U a d 1 0)=1 ↔ a := by
  constructor
  · intro h
    cases d with
    | isTrue t => exact t
    | isFalse t => exact False.elim ((by decide : (0:U)≠1) h)
  · intro h; exact ifPos h

theorem digit_iff (d : U) : digit d=1 ↔ d.toNat<7 := one_iff _

theorem allowed (q r : U) :
    allow q r=1 ↔ r.toNat<7 ∧ join q.toNat r.toNat<UInt64.size := by
  have E:UInt64.size=join 2635249153387078802 2:=by decide
  unfold allow
  constructor
  · intro h
    split at h
    · rename_i d
      have z:r.toNat<7:=d
      refine ⟨z,?_⟩
      rw [E]
      apply (join_compare z (by decide)).mpr
      split at h
      · rename_i e;exact .inl e
      · split at h
        · rename_i e;rw [e];exact .inr ⟨rfl,(one_iff _).mp h⟩
        · exact False.elim ((by decide : (0:U)≠1) h)
    · exact False.elim ((by decide : (0:U)≠1) h)
  · intro h
    rw [ifPos (show r<7 from h.1)]
    have g:=h.2
    rw [E] at g
    cases (join_compare h.1 (by decide)).mp g with
    | inl t => rw [ifPos (show q<2635249153387078802 from t)]
    | inr t =>
      have e:q=2635249153387078802:=UInt64.toNat_inj.mp t.1
      rw [e,ifNeg (by decide : ¬ (2635249153387078802:U)<2635249153387078802),
          ifPos rfl,ifPos (show r<2 from t.2)]

theorem accept_iff_recover (q r : U) :
    allow q r=1 ↔ (divide (encode q r)).1=q ∧ (divide (encode q r)).2=r := by
  constructor
  · intro h
    have d:=(allowed q r).mp h
    have g:=whole_read (encode q r)
    have a:=(final_read_exact q r).mpr d.2
    unfold correct at g
    have t:=split_inverse q.toNat r.toNat d.1
    rw [a,t.1,t.2] at g
    exact ⟨UInt64.toNat_inj.mp g.1,UInt64.toNat_inj.mp g.2⟩
  · intro h
    have g:=reversible (encode q r)
    rw [h.1,h.2] at g
    exact (allowed q r).mpr ⟨g.2,(final_read_exact q r).mp g.1.symm⟩

theorem accepts_split (x : U) : allow (divide x).1 (divide x).2=1 := by
  apply (accept_iff_recover _ _).mpr
  rw [restore]
  exact ⟨rfl,rfl⟩
end
end SignalMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace SignalMeter
open SignalFacts SignalFacts.Kit SignalFacts.FiniteCodes SignalFacts.CycleSeven
section
abbrev Seven (f : Nat → Prop) : Prop :=
  f 0 ∧ f 1 ∧ f 2 ∧ f 3 ∧ f 4 ∧ f 5 ∧ f 6

theorem seven_cases {f : Nat → Prop} (h : Seven f) {i : Nat} (hi : i<7) : f i := by
  rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hi) with hi|t
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hi) with hi|t
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hi) with hi|t
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hi) with hi|t
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hi) with hi|t
          · rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hi) with hi|t
            · have e:=Nat.le_antisymm (Nat.le_of_succ_le_succ hi) (Nat.zero_le i)
              rw [e];exact h.1
            · rw [t];exact h.2.1
          · rw [t];exact h.2.2.1
        · rw [t];exact h.2.2.2.1
      · rw [t];exact h.2.2.2.2.1
    · rw [t];exact h.2.2.2.2.2.1
  · rw [t];exact h.2.2.2.2.2.2

def next (x : Nat) := if x=6 then 0 else x+1

def Hop (x y : Nat) : Prop := y=x ∨ y=next x

def center (x y : Nat) := if y=next x then y else x

def gap (x y : Nat) : Bool :=
  let d:=x-y+(y-x)
  decide (2≤d) && decide (d≤5)

theorem next_bound {x : Nat} (h : x<7) : next x<7 ∧ next x≠x ∧ next x=(x+1)%7 :=
  seven_cases (f:=fun i => next i<7 ∧ next i≠i ∧ next i=(i+1)%7) (by decide) h

theorem hop_bound {x y : Nat} (h : x<7) (g : Hop x y) : y<7 :=
  g.elim (fun t => t.symm ▸ h) (fun t => t.symm ▸ (next_bound h).1)

theorem center_bound {x y : Nat} (h : x<7) : center x y<7 := by
  unfold center
  split
  · rename_i e; rw [e]; exact (next_bound h).1
  · exact h

theorem shared_symbol {x y : Nat} (h : x<7) (g : y<7) (z : gap x y=false) :
    Hop x (center x y) ∧ Hop y (center x y) := by
  let v (i j : Nat) :=
    gap i j=false → (center i j=i ∨ center i j=next i) ∧ (center i j=j ∨ center i j=next j)
  have f:Seven (fun a => Seven (v a)):=by
    unfold v
    exact ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩⟩
  exact seven_cases (f:=v x) (seven_cases (f:=fun i => Seven (v i)) f h) g z

theorem overlap_symbol {x y r : Nat} (h : x<7) (g : y<7) (e : Hop x r) (d : Hop y r) :
    gap x y=false := by
  let v (i j : Nat) := gap i j=true → i≠j ∧ i≠next j ∧ next i≠j ∧ next i≠next j
  have f:Seven (fun a => Seven (v a)):=by
    unfold v
    exact ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩⟩
  have s:=seven_cases (f:=v x) (seven_cases (f:=fun i => Seven (v i)) f h) g
  cases t:gap x y with
  | false => rfl
  | true =>
    have u:=s t
    apply False.elim
    cases e with
    | inl a => exact d.elim (fun b => u.1 (a.symm.trans b)) (fun b => u.2.1 (a.symm.trans b))
    | inr a => exact d.elim (fun b => u.2.2.1 (a.symm.trans b)) (fun b => u.2.2.2 (a.symm.trans b))

theorem symbol_law {x y : Nat} (h : x<7) (g : y<7) :
    gap x y=false ↔ ∃ z, z<7 ∧ Hop x z ∧ Hop y z := by
  constructor
  · intro p;exact ⟨_,center_bound h,shared_symbol h g p⟩
  · rintro ⟨z,_,a,b⟩;exact overlap_symbol h g a b

theorem gap_symmetric (x y : Nat) : gap x y=gap y x := by
  unfold gap
  rw [Nat.add_comm (x-y)]
end
end SignalMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace SignalMeter
open SignalFacts SignalFacts.Kit SignalFacts.FiniteCodes SignalFacts.CycleSeven
section
def flag (b : Bool) : U := if b then 1 else 0

def seen (x y : Nat) : Bool := if y=x then true else decide (y=next x)

theorem flag_one (b : Bool) : flag b=1 ↔ b=true := one_iff _

theorem flag_zero (b : Bool) : flag b=0 ↔ b=false := by
  cases b <;> decide

theorem observed (x y : Nat) : seen x y=true ↔ Hop x y := by
  unfold seen Hop
  split
  · rename_i h; exact ⟨fun _ => .inl h,fun _ => rfl⟩
  · rename_i h
    exact ⟨fun e => .inr (of_decide_eq_true e),
      fun e => e.elim (fun a => False.elim (h a)) (fun a => decide_eq_true a)⟩

theorem mark_found (b c : Bool) : found (flag b) (flag c)=flag (c||b) := by
  cases c <;> cases b <;> rfl

theorem mark_valid (b c : Bool) : valid (flag b) (flag c)=flag (c&&b) := by
  cases c <;> cases b <;> rfl

theorem span_true (x y : U) : (span x y).toNat=x.toNat-y.toNat+(y.toNat-x.toNat) := by
  have t:∀ a b : Nat, a≤b → a-b=0:=by
    intro a b h
    induction b generalizing a with
    | zero => rw [Nat.le_antisymm h (Nat.zero_le _)]
    | succ b ih =>
      cases a with
      | zero => exact Nat.zero_sub _
      | succ a => rw [Nat.succ_sub_succ_eq_sub];exact ih a (Nat.le_of_succ_le_succ h)
  unfold span
  split
  · rename_i e
    have d:x.toNat≤y.toNat:=Nat.le_of_lt e
    rw [word_diff d,t _ _ d,Nat.zero_add]
  · rename_i e
    have d:y.toNat≤x.toNat:=leOfNotLt e
    rw [word_diff d,t _ _ d,Nat.add_zero]

theorem low_bit {p : Prop} [Decidable p] (h : ¬p) : decide p=false := by
  exact decide_eq_false h

theorem separated_digit (x y : U) : disjoint (span x y) = flag (gap x.toNat y.toNat) := by
  unfold gap
  rw [←span_true]
  generalize span x y=d
  change disjoint d=flag (decide (2≤d.toNat) && decide (d.toNat≤5))
  unfold disjoint
  split
  · rename_i e
    have f:¬2≤d.toNat:=notLeOfLt e
    rw [low_bit f];rfl
  · rename_i e
    have f:2≤d.toNat:=leOfNotLt e
    rw [decide_eq_true f]
    split
    · rename_i h
      rw [decide_eq_true (show d.toNat≤5 from Nat.le_of_succ_le_succ h)];rfl
    · rename_i h
      rw [low_bit (show ¬d.toNat≤5 from fun d => h (Nat.succ_le_succ d))];rfl

theorem step_word {x : U} (h : x.toNat<7) :
    (if x=6 then (0:U) else x+1).toNat=next x.toNat := by
  unfold next
  split
  · rename_i e; rw [e];rfl
  · rename_i e
    have t:x.toNat≠6:=fun g => e (UInt64.toNat_inj.mp g)
    rw [ifNeg t]
    apply word_add
    exact Nat.lt_trans (Nat.succ_lt_succ h) (by decide : 7+1<UInt64.size)

theorem deliver {x : U} (h : x.toNat<7) (b : U) :
    (reveal x b).toNat = if b=0 then x.toNat else next x.toNat := by
  unfold reveal
  split
  · rfl
  · exact step_word h

theorem eq_read (x y : U) : (if y=x then (1:U) else 0)=flag (decide (y.toNat=x.toNat)) := by
  split
  · rename_i h;rw [h,decide_eq_true rfl];rfl
  · rename_i h;rw [low_bit (show y.toNat≠x.toNat from fun e => h (UInt64.toNat_inj.mp e))];rfl

theorem label_admit {x : U} (h : x.toNat<7) (y : U) :
    admits x y=flag (seen x.toNat y.toNat) := by
  unfold admits seen
  rw [←step_word h]
  split
  · rename_i e; rw [e,ifPos rfl];rfl
  · rename_i e
    rw [ifNeg (show y.toNat≠x.toNat from fun z => e (UInt64.toNat_inj.mp z))]
    split <;> exact eq_read _ _

theorem observation_word {x : U} (h : x.toNat<7) (y : U) :
    admits x y=1 ↔ Hop x.toNat y.toNat := by
  rw [label_admit h]
  exact (flag_one _).trans (observed _ _)

theorem label_witness {x : U} (h : x.toNat<7) (y : U) :
    (witness x y).toNat=center x.toNat y.toNat := by
  have t:∀ a : U, (if y=a then y else x).toNat=(if y.toNat=a.toNat then y.toNat else x.toNat):=by
    intro a
    split
    · rename_i e;rw [e,ifPos rfl]
    · rename_i e;rw [ifNeg (show y.toNat≠a.toNat from fun z => e (UInt64.toNat_inj.mp z))]
  unfold center witness
  rw [←step_word h]
  split <;> exact t _
end
end SignalMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace SignalMeter
open SignalFacts SignalFacts.Kit SignalFacts.FiniteCodes SignalFacts.CycleSeven
section
def fits : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | k+1,x,y => seen (x%7) (y%7) && fits k (x/7) (y/7)

def common : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | k+1,x,y => join (common k (x/7) (y/7)) (center (x%7) (y%7))

theorem common_bound (k x y : Nat) : common k x y<7^k := by
  induction k generalizing x y with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    rw [common]
    exact join_bound (ih _ _) (center_bound (modLt x (by decide)))

theorem apart_head (k x y : Nat) :
    apart (k+1) x y=(gap (x%7) (y%7) || apart k (x/7) (y/7)) := rfl

theorem apart_symmetric (k x y : Nat) : apart k x y=apart k y x := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih => rw [apart_head,apart_head,gap_symmetric,ih (x/7)]

theorem reflexive_read (k x : Nat) : fits k x x=true := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact andTrue ((observed _ _).mpr (.inl rfl)) (ih _)

theorem fits_one {k x r : Nat} (a : fits (k+1) x r=true) :
    Hop (x%7) (r%7) ∧ fits k (x/7) (r/7)=true :=
  ⟨(observed _ _).mp (both a).1,(both a).2⟩

theorem fits_join {k x r d : Nat} (h : Hop (x%7) d) (v : fits k (x/7) r=true) :
    fits (k+1) x (join r d)=true := by
  have t:=split_inverse r d (hop_bound (modLt x (by decide)) h)
  rw [fits,t.1,t.2]
  exact andTrue ((observed _ _).mpr h) v

theorem overlap_not_apart {k x y r : Nat} (a : fits k x r=true) (b : fits k y r=true) :
    apart k x y=false := by
  induction k generalizing x y r with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h,f⟩:=fits_one a
    obtain ⟨g,e⟩:=fits_one b
    rw [apart_head,overlap_symbol (modLt _ (by decide)) (modLt _ (by decide)) h g,ih f e]
    rfl

theorem attained_collision {k x y : Nat} (e : apart k x y=false) :
    fits k x (common k x y)=true ∧ fits k y (common k x y)=true := by
  induction k generalizing x y with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have t : ∀ a b : Bool, (a||b)=false → a=false ∧ b=false:=by
      intro a b h
      cases a <;> cases b <;> cases h <;> exact ⟨rfl,rfl⟩
    rw [apart_head] at e
    have d:=t _ _ e
    have u:=shared_symbol (modLt _ (by decide)) (modLt _ (by decide)) d.1
    have v:=ih d.2
    exact ⟨fits_join u.1 v.1,fits_join u.2 v.2⟩

theorem collision_iff (k x y : Nat) :
    apart k x y=false ↔ ∃ z, z<7^k ∧ fits k x z=true ∧ fits k y z=true := by
  constructor
  · intro h
    exact ⟨common k x y,common_bound k x y,attained_collision h⟩
  · rintro ⟨z,_,p,q⟩
    exact overlap_not_apart p q

theorem separated_iff (k x y : Nat) :
    apart k x y=true ↔ ∀ z, z<7^k → fits k x z=true → fits k y z=true → False := by
  constructor
  · intro h z _ a b
    exact Bool.noConfusion (h.symm.trans (overlap_not_apart a b))
  · intro bad
    cases t:apart k x y with
    | true => rfl
    | false =>
      obtain ⟨z,p,a,b⟩:=(collision_iff k x y).mp t
      exact False.elim (bad z p a b)
end
end SignalMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace SignalMeter
open SignalFacts SignalFacts.Kit SignalFacts.FiniteCodes SignalFacts.CycleSeven
section
def scans : Nat → U → U → U → U → U × U
  | 0,_,_,a,b => (a,b)
  | k+1,x,y,a,b =>
    let u:=divide x
    let v:=divide y
    scans k u.1 v.1 (found a (disjoint (span u.2 v.2))) (valid b (admits u.2 v.2))

def combine : Nat → U → U → U
  | 0,_,_ => 0
  | k+1,x,y =>
    let u:=divide x
    let v:=divide y
    encode (combine k u.1 v.1) (witness u.2 v.2)

private theorem burn (s : U) (x y : Bool) :
    found (found s (flag x)) (flag y)=found s (flag (x||y)) := by
  cases x <;> cases y <;> rfl

private theorem dim (s : U) (x y : Bool) :
    valid (valid s (flag x)) (flag y)=valid s (flag (x&&y)) := by
  cases x <;> cases y <;> rfl

theorem starting_flags (k : Nat) (x y a b : U) :
    scans k x y a b=(found a (flag (apart k x.toNat y.toNat)),valid b (flag (fits k x.toNat y.toNat))) := by
  induction k generalizing x y a b with
  | zero => rfl
  | succ k ih =>
    rw [scans,ih,separated_digit,label_admit (reversible x).2,
        (whole_read x).1,(whole_read y).1,(whole_read x).2,(whole_read y).2,burn,dim]
    rfl

theorem pair_bits (k : Nat) (x y : U) :
    (scans k x y 0 1).1=flag (apart k x.toNat y.toNat) ∧
    (scans k x y 0 1).2=flag (fits k x.toNat y.toNat) := by
  rw [starting_flags]
  cases apart k x.toNat y.toNat <;> cases fits k x.toNat y.toNat <;> exact ⟨rfl,rfl⟩

theorem pair_apart (k : Nat) (x y : U) :
    (scans k x y 0 1).1=1 ↔ apart k x.toNat y.toNat=true := by
  rw [(pair_bits k x y).1]
  exact flag_one _

theorem pair_seen (k : Nat) (x y : U) :
    (scans k x y 0 1).2=1 ↔ fits k x.toNat y.toNat=true := by
  rw [(pair_bits k x y).2]
  exact flag_one _

theorem common_exact {k : Nat} (hi : k≤22) (x y : U) :
    (combine k x y).toNat=common k x.toNat y.toNat := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    have u:=(whole_alphabet _).mpr hi _ (common_bound (k+1) x.toNat y.toNat)
    rw [combine,pack_word,ih (Nat.le_of_succ_le hi),label_witness (reversible x).2,
        (whole_read x).1,(whole_read y).1,(whole_read x).2,(whole_read y).2]
    exact modOfLt u

theorem collision_read {k : Nat} (hi : k≤22) (x y : U) :
    (scans k x y 0 1).1=0 ↔
      (combine k x y).toNat<7^k ∧ (scans k x (combine k x y) 0 1).2=1 ∧
      (scans k y (combine k x y) 0 1).2=1 := by
  rw [(pair_bits k x y).1]
  constructor
  · intro h
    have d:=attained_collision ((flag_zero _).mp h)
    refine ⟨?_,(pair_seen _ _ _).mpr ?_,(pair_seen _ _ _).mpr ?_⟩
    · rw [common_exact hi]; exact common_bound _ _ _
    · rw [common_exact hi]; exact d.1
    · rw [common_exact hi]; exact d.2
  · intro h
    exact (flag_zero _).mpr (overlap_not_apart
      ((pair_seen _ _ _).mp h.2.1) ((pair_seen _ _ _).mp h.2.2))
end
end SignalMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace SignalMeter
open SignalFacts SignalFacts.Kit SignalFacts.FiniteCodes SignalFacts.CycleSeven
section
abbrev Pulse := Nat → Bool

def drop (p : Pulse) : Pulse := fun i => p (i+1)

def feed (bit : Bool) (p : Pulse) : Pulse
  | 0 => bit
  | i+1 => p i

def step (x : Nat) (b : Bool) := if b then next x else x

def sent : Nat → Nat → Pulse → Nat
 | 0,_,_ => 0
 | k+1,x,p => join (sent k (x/7) (drop p)) (step (x%7) (p 0))

def send : Nat → U → Pulse → U
 | 0,_,_ => 0
 | k+1,x,p => encode (send k (divide x).1 (drop p)) (reveal (divide x).2 (flag (p 0)))

theorem reads_step {x : U} (h : x.toNat<7) (b : Bool) :
    (reveal x (flag b)).toNat=step x.toNat b := by
  rw [deliver h]
  cases b <;>rfl

theorem step_hop (x : Nat) (b : Bool) : Hop x (step x b) := by
  cases b with
  | false => exact .inl rfl
  | true => exact .inr rfl

theorem step_choice {x r : Nat} (h : Hop x r) : ∃ b, step x b=r :=
  h.elim (fun e => ⟨false,e.symm⟩) (fun e => ⟨true,e.symm⟩)

theorem step_distinct {x : Nat} (h : x<7) {a b : Bool} (e : step x a=step x b) : a=b := by
  cases a <;> cases b
  · rfl
  · exact False.elim ((next_bound h).2.1 e.symm)
  · exact False.elim ((next_bound h).2.1 e)
  · rfl

theorem sent_valid (k x : Nat) (p : Pulse) :
    sent k x p<7^k ∧ fits k x (sent k x p)=true := by
  induction k generalizing x p with
  | zero => exact ⟨Nat.zero_lt_one,rfl⟩
  | succ k ih =>
    have d:=step_hop (x%7) (p 0)
    have t:=ih (x/7) (drop p)
    exact ⟨join_bound t.1 (hop_bound (modLt _ (by decide)) d),fits_join d t.2⟩

theorem sent_all (k x r : Nat) :
    (r<7^k ∧ fits k x r=true) ↔ ∃ p, sent k x p=r := by
  constructor
  · intro h
    induction k generalizing x r with
    | zero =>
      have t:=Nat.le_antisymm (Nat.le_of_succ_le_succ (show r<1 from h.1)) (Nat.zero_le _)
      exact ⟨fun _ => false,t.symm⟩
    | succ k ih =>
      have t:=fits_one h.2
      obtain ⟨b,e⟩:=step_choice t.1
      obtain ⟨p,f⟩:=ih (x/7) (r/7) ⟨digit_bound h.1,t.2⟩
      refine ⟨feed b p,?_⟩
      change join (sent k (x/7) p) (step (x%7) b)=r
      rw [e,f,number_inverse]
  · rintro ⟨p,rfl⟩
    exact sent_valid k x p

theorem sent_inputs (k x : Nat) (a b : Pulse) (e : sent k x a=sent k x b) :
    ∀ i, i<k → a i=b i := by
  induction k generalizing x a b with
  | zero => intro i hi;exact False.elim (Nat.not_lt_zero i hi)
  | succ k ih =>
    have ra:=hop_bound (modLt _ (by decide : 0<7)) (step_hop (x%7) (a 0))
    have rb:=hop_bound (modLt _ (by decide : 0<7)) (step_hop (x%7) (b 0))
    rw [sent,sent] at e
    unfold join at e
    have d:=decompUnique ra rb e
    intro i hi
    cases i with
    | zero => exact step_distinct (modLt _ (by decide)) d.2
    | succ i => exact ih _ (drop a) (drop b) d.1 i (Nat.le_of_succ_le_succ hi)

theorem sent_word {k : Nat} (hi : k≤22) (x : U) (p : Pulse) :
    (send k x p).toNat=sent k x.toNat p := by
  induction k generalizing x p with
  | zero => rfl
  | succ k ih =>
    have d:=(whole_alphabet _).mpr hi _ (sent_valid (k+1) x.toNat p).1
    rw [send,pack_word,ih (Nat.le_of_succ_le hi),reads_step (reversible x).2,
        (whole_read x).1,(whole_read x).2]
    exact modOfLt d
end
end SignalMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace SignalMeter
open SignalFacts SignalFacts.Kit SignalFacts.FiniteCodes SignalFacts.CycleSeven
section
theorem separated_send (k x y : Nat) :
    apart k x y=true ↔ ∀ a b, sent k x a≠sent k y b := by
  constructor
  · intro h a b e
    have u:=sent_valid k x a
    have v:=sent_valid k y b
    rw [e] at u
    exact (separated_iff k x y).mp h _ v.1 u.2 v.2
  · intro h
    apply (separated_iff _ _ _).mpr
    intro z hz a b
    obtain ⟨p,hp⟩:=(sent_all k x z).mp ⟨hz,a⟩
    obtain ⟨q,hq⟩:=(sent_all k y z).mp ⟨hz,b⟩
    exact h p q (hp.trans hq.symm)

theorem word_separated {k : Nat} (hi : k≤22) (x y : U) :
    (scans k x y 0 1).1=1 ↔ ∀ a b, send k x a≠send k y b := by
  have t:=(pair_apart k x y).trans (separated_send k _ _)
  constructor
  · intro h a b e
    have u:=congrArg UInt64.toNat e
    rw [sent_word hi,sent_word hi] at u
    exact t.mp h a b u
  · intro g
    apply t.mpr
    intro a b e
    apply g a b
    apply UInt64.toNat_inj.mp
    rw [sent_word hi,sent_word hi,e]

theorem receive_send {k : Nat} (hi : k≤22) (x r : U) :
    (r.toNat<7^k ∧ (scans k x r 0 1).2=1) ↔ ∃ b, send k x b=r := by
  constructor
  · rintro ⟨g,e⟩
    obtain ⟨p,eq⟩:=(sent_all _ _ _).mp ⟨g,(pair_seen _ _ _).mp e⟩
    exact ⟨p,UInt64.toNat_inj.mp ((sent_word hi x p).trans eq)⟩
  · rintro ⟨b,rfl⟩
    have t:=sent_valid k x.toNat b
    rw [←sent_word hi x b] at t
    exact ⟨t.1,(pair_seen _ _ _).mpr t.2⟩

theorem word_bits {k : Nat} (hi : k≤22) (x : U) (a b : Pulse) (e : send k x a=send k x b) :
    ∀ i, i<k → a i=b i := by
  have t:=congrArg UInt64.toNat e
  rw [sent_word hi,sent_word hi] at t
  exact sent_inputs k x.toNat a b t

theorem append_mod {x r : U} {n : Nat} (a : x.toNat=n%UInt64.size) :
    (encode x r).toNat=(join n r.toNat)%UInt64.size := by
  rw [pack_word,a]
  have F:∀ t, (t*7+r.toNat)%UInt64.size=((t*7)%UInt64.size+r.toNat)%UInt64.size:=by
    intro t
    have v:=addMod (t*7) r.toNat UInt64.size (by decide)
    rw [modOfLt (UInt64.toNat_lt r)] at v
    exact v
  have K:(n*7)%UInt64.size=(n%UInt64.size*7)%UInt64.size:=by
    rw [Nat.mul_comm n,Nat.mul_comm (n%UInt64.size)]
    exact mulModLeft 7 n _ (by decide)
  unfold join
  exact (F _).trans ((congrArg (fun z => (z+r.toNat)%UInt64.size) K.symm).trans (F n).symm)

theorem all_lengths (k : Nat) (x : U) (a : Pulse) :
    (send k x a).toNat=sent k x.toNat a%UInt64.size := by
  induction k generalizing x a with
  | zero => rfl
  | succ k ih =>
    rw [send,append_mod (ih _ _),reads_step (reversible x).2,
        (whole_read x).1,(whole_read x).2]
    rfl

theorem final_transmit_exact (k : Nat) (x : U) (a : Pulse) :
    (send k x a).toNat=sent k x.toNat a ↔ sent k x.toNat a<UInt64.size := by
  constructor
  · intro h;rw [←h];exact UInt64.toNat_lt _
  · intro h;exact (all_lengths _ _ _).trans (modOfLt h)

def width : Nat → U
  | 0 => 1
  | k+1 => encode (width k) 0

theorem all_widths (k : Nat) : (width k).toNat=7^k%UInt64.size := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [width,append_mod ih,Nat.pow_succ]
    rfl

theorem width_exact (k : Nat) : (width k).toNat=7^k ↔ k≤22 := by
  constructor
  · intro h;apply (fits_seven k).mp;rw [←h];exact UInt64.toNat_lt _
  · intro h;exact (all_widths k).trans (modOfLt ((fits_seven k).mpr h))
end
end SignalMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace SignalMeter
open SignalFacts SignalFacts.Kit SignalFacts.FiniteCodes SignalFacts.CycleSeven
section
def read : List U → List Nat
  | [] => []
  | x::xs => x.toNat::read xs

def pack : List Nat → List U
  | [] => []
  | x::xs => UInt64.ofNat x :: pack xs

def orderScan : U → List U → U
  | _, [] => 1
  | n,x::xs => valid (orderScan x xs) (SignalMeter.ordered n x)

def testRow (k : Nat) (x : U) : List U → U
  | [] => 1
  | y::ys => valid (testRow k x ys) (scans k x y 0 1).1

def testPairs (k : Nat) : List U → U
  | [] => 1
  | x::xs => valid (testPairs k xs) (testRow k x xs)

def checkBook (k : Nat) (xs : List U) : U :=
  if k≤22 then valid (testPairs k xs) (orderScan (width k) xs) else 0

def ListCode (k : Nat) (xs : List Nat) : Prop :=
  CycleSeven.ordered (7^k) xs=true ∧ independent (apart k) xs=true

theorem order_digit (n x : U) : SignalMeter.ordered n x=1 ↔ x.toNat<n.toNat := one_iff _

theorem validate (x y : U) : valid x y=1 ↔ y=1 ∧ x=1 := by
  unfold valid
  split
  · rename_i h;exact ⟨fun g => ⟨h,g⟩,fun g => g.2⟩
  · rename_i h
    exact ⟨fun g => False.elim ((by decide : (0:U)≠1) g),fun g => False.elim (h g.1)⟩

theorem read_length (xs : List U) : (read xs).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ ih

theorem order_iff (n : U) (xs : List U) :
    orderScan n xs=1 ↔ CycleSeven.ordered n.toNat (read xs)=true := by
  induction xs generalizing n with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | cons x xs ih =>
    rw [orderScan]
    constructor
    · intro h
      have g:=(validate _ _).mp h
      exact andTrue (decide_eq_true ((order_digit _ _).mp g.1)) ((ih x).mp g.2)
    · intro h
      have g:=both h
      exact (validate _ _).mpr ⟨(order_digit _ _).mpr (of_decide_eq_true g.1),(ih x).mpr g.2⟩

theorem row_iff (k : Nat) (x : U) (xs : List U) :
    testRow k x xs=1 ↔ (read xs).all (apart k x.toNat)=true := by
  induction xs with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | cons y ys ih =>
    rw [testRow]
    constructor
    · intro h
      have g:=(validate _ _).mp h
      exact andTrue ((pair_apart _ _ _).mp g.1) (ih.mp g.2)
    · intro h
      have g:=both h
      exact (validate _ _).mpr ⟨(pair_apart _ _ _).mpr g.1,ih.mpr g.2⟩

theorem pairs_iff (k : Nat) (xs : List U) :
    testPairs k xs=1 ↔ independent (apart k) (read xs)=true := by
  induction xs with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | cons x xs ih =>
    rw [testPairs]
    constructor
    · intro h
      have g:=(validate _ _).mp h
      exact andTrue ((row_iff _ _ _).mp g.1) (ih.mp g.2)
    · intro h
      have g:=both h
      exact (validate _ _).mpr ⟨(row_iff _ _ _).mpr g.1,ih.mpr g.2⟩

theorem screen_iff (k : Nat) (xs : List U) : checkBook k xs=1 ↔ k≤22 ∧ ListCode k (read xs) := by
  unfold checkBook
  split
  · rename_i e
    have d:=order_iff (width k) xs
    rw [(width_exact k).mpr e] at d
    constructor
    · intro h
      have f:=(validate _ _).mp h
      exact ⟨e,d.mp f.1,(pairs_iff _ _).mp f.2⟩
    · intro h
      exact (validate _ _).mpr ⟨d.mpr h.2.1,(pairs_iff _ _).mpr h.2.2⟩
  · rename_i e
    exact ⟨fun g => False.elim ((by decide : (0:U)≠1) g),fun h => False.elim (e h.1)⟩

theorem natural_read {n : Nat} {xs : List Nat} (h : CycleSeven.ordered n xs=true) (cap : n≤UInt64.size) :
    read (pack xs)=xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    have t:=both h
    have g:=Nat.lt_of_lt_of_le (show x<n from of_decide_eq_true t.1) cap
    rw [pack,read,word_read g,ih t.2 (Nat.le_of_lt g)]

theorem full_input_iff (k : Nat) (xs : List Nat) :
    k≤22 ∧ ListCode k xs ↔ ∃ us, read us=xs ∧ checkBook k us=1 := by
  constructor
  · intro h
    have e:=natural_read h.2.1 (Nat.le_of_lt ((fits_seven k).mpr h.1))
    refine ⟨pack xs,e,(screen_iff _ _).mpr ?_⟩
    rw [e];exact h
  · rintro ⟨us,rfl,h⟩
    exact (screen_iff _ _).mp h

theorem certified_length {k : Nat} {xs : List U} (h : checkBook k xs=1) :
    xs.length≤independenceNumber k := by
  have t:=((screen_iff _ _).mp h).2
  rw [←read_length]
  exact certified_bound k (read xs) t.1 t.2
end
end SignalMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace SignalMeter
open SignalFacts SignalFacts.Kit SignalFacts.FiniteCodes SignalFacts.CycleSeven
section
def candidates (k z : Nat) : List Nat → List Nat
  | [] => []
  | x::xs => if fits k x z then x :: candidates k z xs else candidates k z xs

def recent : List Nat → Nat → Nat
  | [],v => v
  | x::xs,_ => recent xs x

def loop (k : Nat) (r : U) : List U → U → U → U × U
  | [],s,v => (s,v)
  | x::xs,s,v =>
    let hit := (scans k x r 0 1).2
    loop k r xs (count s hit) (SignalMeter.select v x hit)

def decode (k : Nat) (r : U) (xs : List U) : U × U := loop k r xs 0 0

theorem hits_mem (k z : Nat) (xs : List Nat) (x : Nat) :
    x ∈ candidates k z xs ↔ x ∈ xs ∧ fits k x z=true := by
  induction xs with
  | nil => exact ⟨(fun h => nomatch h),(fun h => nomatch h.1)⟩
  | cons y ys ih =>
    rw [candidates]
    split
    · rename_i d
      constructor
      · intro h
        cases h with
        | head => exact ⟨.head _,d⟩
        | tail _ g => exact ⟨.tail _ (ih.mp g).1,(ih.mp g).2⟩
      · rintro ⟨g,f⟩
        cases g with
        | head => exact .head _
        | tail _ t => exact .tail _ (ih.mpr ⟨t,f⟩)
    · rename_i d
      constructor
      · intro g;exact ⟨.tail _ (ih.mp g).1,(ih.mp g).2⟩
      · rintro ⟨g,f⟩
        cases g with
        | head => exact False.elim (d f)
        | tail _ t => exact ih.mpr ⟨t,f⟩

theorem hit_count (k z : Nat) (xs : List Nat) :
    (candidates k z xs).length≤xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    rw [candidates]
    split
    · exact Nat.succ_le_succ ih
    · exact Nat.le.step ih

theorem prior_hits (k z : Nat) (xs ys : List Nat) :
    (candidates k z xs).length≤(candidates k z (xs++ys)).length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons y ys ih =>
    rw [List.cons_append,candidates,candidates]
    split
    · exact Nat.succ_le_succ ih
    · exact ih

theorem tick_count (s : U) {d : Nat} (h : s.toNat=d%UInt64.size) :
    (count s 1).toNat=(d+1)%UInt64.size := by
  change (s.toNat+1)%UInt64.size=(d+1)%UInt64.size
  rw [h];exact (addMod d 1 _ (by decide)).symm

theorem decode_all (k : Nat) (r : U) (xs : List U) (s v : U) {d : Nat}
    (h : s.toNat=d%UInt64.size) :
    (loop k r xs s v).1.toNat=(d+(candidates k r.toNat (read xs)).length)%UInt64.size ∧
    (loop k r xs s v).2.toNat=recent (candidates k r.toNat (read xs)) v.toNat := by
  induction xs generalizing s v d with
  | nil => exact ⟨h,rfl⟩
  | cons x xs ih =>
    rw [loop,(pair_bits k x r).2,read,candidates]
    cases t:fits k x.toNat r.toNat with
    | false => exact ih s v h
    | true =>
      rw [ifPos rfl,List.length_cons,Nat.add_succ,←Nat.succ_add,recent]
      exact ih _ x (tick_count s h)

theorem read_hits (k : Nat) (r : U) (xs : List U) :
    (decode k r xs).1.toNat=(candidates k r.toNat (read xs)).length%UInt64.size ∧
    (decode k r xs).2.toNat=recent (candidates k r.toNat (read xs)) 0 := by
  have t:=decode_all k r xs 0 0 (d:=0) rfl
  rw [Nat.zero_add] at t
  exact t

theorem decode_threshold (k : Nat) (r : U) (xs : List U) (s v : U) :
    (loop k r xs s v).1.toNat=s.toNat+(candidates k r.toNat (read xs)).length ↔
    s.toNat+(candidates k r.toNat (read xs)).length<UInt64.size := by
  constructor
  · intro h;rw [←h];exact UInt64.toNat_lt _
  · intro h
    exact (decode_all k r xs s v (d:=s.toNat) (modOfLt (UInt64.toNat_lt s)).symm).1.trans (modOfLt h)

private theorem append_empty (xs : List U) : xs=xs++[] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

theorem all_counts (k : Nat) (r : U) (xs : List U) (s v : U) :
    (∀ a b, xs=a++b →
      (loop k r a s v).1.toNat=s.toNat+(candidates k r.toNat (read a)).length) ↔
    s.toNat+(candidates k r.toNat (read xs)).length<UInt64.size := by
  constructor
  · intro h;exact (decode_threshold k r xs s v).mp (h xs [] (append_empty _))
  · intro h a b e
    have d:read (a++b)=read a++read b:=by
      clear e
      induction a with
      | nil => rfl
      | cons x a ih =>
        rw [List.cons_append,read,read,List.cons_append]
        exact congrArg (List.cons _) ih
    rw [e,d] at h
    exact (decode_threshold _ _ _ _ _).mpr
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (prior_hits _ _ _ _) _) h)
end
end SignalMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace SignalMeter
open SignalFacts SignalFacts.Kit SignalFacts.FiniteCodes SignalFacts.CycleSeven
section
def UniqueRead (k : Nat) (xs : List Nat) : Prop :=
  ∀ r, r<7^k → (candidates k r xs).length≤1

private theorem not_two {x : Nat} {xs : List Nat} (e : x∈xs) (h : xs.length≤0) : False := by
  cases xs with
  | nil => cases e
  | cons a as => exact Nat.not_succ_le_zero _ h

theorem single_place {x : Nat} {xs : List Nat} (e : x∈xs) (h : xs.length≤1) : xs=[x] := by
  cases xs with
  | nil => cases e
  | cons a as =>
    cases as with
    | nil =>
      cases e with
      | head => rfl
      | tail _ d => cases d
    | cons b bs => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h))

theorem uniqueness (k : Nat) (xs : List Nat) :
    independent (apart k) xs=true ↔ UniqueRead k xs := by
  induction xs with
  | nil => exact ⟨fun _ _ _ => Nat.zero_le _,fun _ => rfl⟩
  | cons x xs ih =>
    constructor
    · intro h r hr
      have u:=both h
      rw [candidates]
      split
      · rename_i d
        have empty:∀ y, y∈candidates k r xs → False:=by
          intro y hy
          have z:=(hits_mem k r xs y).mp hy
          have ok:=(allIff _ _).mp u.1 y z.1
          exact (separated_iff _ _ _).mp ok r hr d z.2
        cases st:candidates k r xs with
        | nil => exact Nat.le_refl _
        | cons a ys => exact False.elim (empty a (by rw [st];exact .head _))
      · exact ih.mp u.2 r hr
    · intro h
      apply andTrue
      · apply (allIff _ _).mpr
        intro y hy
        apply (separated_iff _ _ _).mpr
        intro r hr e v
        have d:=h r hr
        rw [candidates,ifPos e] at d
        exact not_two ((hits_mem k r xs y).mpr ⟨hy,v⟩) (Nat.le_of_succ_le_succ d)
      · apply ih.mpr
        intro r hr
        have d:=h r hr
        rw [candidates] at d
        split at d
        · exact Nat.le_trans (Nat.le_succ _) d
        · exact d

theorem read_entry {x : U} {xs : List U} (h : x∈xs) : x.toNat∈read xs := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem unique_hit {k : Nat} {xs : List U} {r x : U} (h : r.toNat<7^k)
    (g : independent (apart k) (read xs)=true) (a : x∈xs)
    (e : fits k x.toNat r.toNat=true) : decode k r xs=(1,x) := by
  have t:=single_place ((hits_mem _ _ _ _).mpr ⟨read_entry a,e⟩) ((uniqueness _ _).mp g _ h)
  have f:=read_hits k r xs
  rw [t] at f
  exact Prod.ext (UInt64.toNat_inj.mp f.1) (UInt64.toNat_inj.mp f.2)

theorem physical_recovery {k : Nat} {xs : List U} {x : U} (h : checkBook k xs=1) (a : x∈xs) (p : Pulse) :
    decode k (send k x p) xs=(1,x) := by
  have g:=(screen_iff _ _).mp h
  have d:=(receive_send g.1 x (send k x p)).mpr ⟨p,rfl⟩
  exact unique_hit d.1 g.2.2 a ((pair_seen _ _ _).mp d.2)

theorem count_exact {xs : List U} (cap : xs.length<UInt64.size) (k : Nat) (r : U) :
    (decode k r xs).1.toNat=(candidates k r.toNat (read xs)).length := by
  have h:=hit_count k r.toNat (read xs)
  rw [read_length] at h
  exact (read_hits k r xs).1.trans (modOfLt (Nat.lt_of_le_of_lt h cap))

theorem uniqueness_word {xs : List U} (cap : xs.length<UInt64.size) {k : Nat} (hi : k≤22) :
    testPairs k xs=1 ↔ ∀ r : U, r.toNat<7^k → (decode k r xs).1.toNat≤1 := by
  have t:=(pairs_iff k xs).trans (uniqueness _ _)
  constructor
  · intro h r hr
    rw [count_exact cap]
    exact t.mp h _ hr
  · intro h
    apply t.mpr
    intro z hz
    have d:=word_read ((whole_alphabet k).mpr hi _ hz)
    have g:=h (UInt64.ofNat z) (by rw [d];exact hz)
    rw [count_exact cap,d] at g
    exact g
end
end SignalMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace SignalMeter
open SignalFacts SignalFacts.Kit SignalFacts.FiniteCodes SignalFacts.CycleSeven
section
variable {A B : Type}

def fiber (take : A → Bool) (out : A → B) : List A → List B
  | [] => []
  | x::xs => if take x then out x :: fiber take out xs else fiber take out xs

theorem fiber_mem (take : A → Bool) (out : A → B) (xs : List A) (y : B) :
    y∈fiber take out xs ↔ ∃ x, x∈xs ∧ take x=true ∧ out x=y := by
  induction xs with
  | nil =>
    constructor
    · intro h;cases h
    · rintro ⟨x,h,_⟩;cases h
  | cons a xs ih =>
    rw [fiber]
    split
    · rename_i e
      constructor
      · intro h;cases h with
        | head => exact ⟨a,.head _,e,rfl⟩
        | tail _ g =>
          obtain ⟨x,h,t⟩:=ih.mp g
          exact ⟨x,.tail _ h,t⟩
      · rintro ⟨x,h,t,rfl⟩
        cases h with
        | head => exact .head _
        | tail _ g => exact .tail _ (ih.mpr ⟨x,g,t,rfl⟩)
    · rename_i e
      constructor
      · intro g
        obtain ⟨x,h,t⟩:=ih.mp g
        exact ⟨x,.tail _ h,t⟩
      · rintro ⟨x,h,t,rfl⟩
        cases h with
        | head => exact False.elim (e t)
        | tail _ g => exact ih.mpr ⟨x,g,t,rfl⟩

theorem fiber_independent {before : A → A → Bool} {after : B → B → Bool}
    (take : A → Bool) (out : A → B)
    (link : ∀ x y, take x=true → take y=true → before x y=true → after (out x) (out y)=true)
    (xs : List A) (h : independent before xs=true) :
    independent after (fiber take out xs)=true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨q,g⟩:=both h
    rw [fiber]
    split
    · rename_i t
      apply andTrue _ (ih g)
      apply (allIff _ _).mpr
      intro b hb
      obtain ⟨x,hx,p,rfl⟩:=(fiber_mem _ _ _ _).mp hb
      exact link a x t p ((allIff _ _).mp q x hx)
    · exact ih g

def score (b : Bool) : Nat := if b then 1 else 0

def degree (take : Nat → A → Bool) (t : Nat) (x : A) :=
  sumTo t (fun i => score (take i x))

def total (take : Nat → A → Bool) (out : A → B) (t : Nat) (xs : List A) :=
  sumTo t (fun i => (fiber (take i) out xs).length)

theorem one_more (take : Nat → A → Bool) (out : A → B) (t : Nat) (x : A) (xs : List A) :
    total take out t (x::xs) = total take out t xs+degree take t x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change total take out t (x::xs)+(fiber (take t) out (x::xs)).length=
      total take out t xs+(fiber (take t) out xs).length+(degree take t x+score (take t x))
    rw [ih,fiber]
    have shuffle:∀ a b c d : Nat,a+b+(c+d)=a+c+(b+d):=by
      intro a b c d;rw [Nat.add_assoc,Nat.add_left_comm b c,←Nat.add_assoc]
    rw [shuffle _ (fiber _ _ _).length (degree _ _ _) _]
    cases take t x <;>rfl

theorem count_balanced (take : Nat → A → Bool) (out : A → B) (t m : Nat)
    (hm : ∀ x, degree take t x=m) (xs : List A) :
    total take out t xs=xs.length*m := by
  induction xs with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    clear hm
    induction t with
    | zero => rfl
    | succ t ih =>
      change total take out t []+(fiber (take t) out []).length=0
      exact ih
  | cons x xs ih => rw [one_more,ih,hm,List.length_cons,Nat.succ_mul]

theorem total_budget (take : Nat → A → Bool) (out : A → B) (t b : Nat) (xs : List A)
    (cap : ∀ i, i<t → (fiber (take i) out xs).length≤b) :
    total take out t xs≤t*b := by
  induction t with
  | zero => rw [Nat.zero_mul];exact Nat.le_refl _
  | succ t ih =>
    rw [Nat.succ_mul]
    exact Nat.add_le_add (ih fun i hi => cap i (Nat.lt_succ_of_lt hi)) (cap t (Nat.lt_succ_self _))
theorem transmission_bound (before : A → A → Bool) (after : B → B → Bool)
    (take : Nat → A → Bool) (out : A → B) (t m b : Nat)
    (positive : 0<m) (cover : ∀ x, degree take t x=m)
    (link : ∀ i, i<t → ∀ x y, take i x=true → take i y=true → before x y=true → after (out x) (out y)=true)
    (small : ∀ ys, independent after ys=true → ys.length≤b) (xs : List A) (h : independent before xs=true) :
    xs.length≤t*b/m := by
  apply (floor_bounded positive).mpr
  rw [←count_balanced take out _ _ cover xs]
  apply total_budget
  intro i hi
  exact small _ (fiber_independent _ _ (link i hi) _ h)
end
end SignalMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace SignalMeter
open SignalFacts SignalFacts.Kit SignalFacts.FiniteCodes SignalFacts.CycleSeven
section
def LastSlot (f : Nat → Nat) (n b : Nat) : Prop :=
  ∃ i, i<n ∧ f i+1=b ∧ ∀ j, j<n → j≠i → f j=b

theorem on_budget {f : Nat → Nat} {n b : Nat} (cap : ∀ i, i<n → f i≤b) :
    sumTo n f≤n*b := by
  induction n with
  | zero => rw [Nat.zero_mul];exact Nat.le_refl _
  | succ n ih =>
    rw [Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => cap i (Nat.lt_succ_of_lt hi))) (cap _ (Nat.lt_succ_self _))

theorem tight_budget {f : Nat → Nat} {n b : Nat}
    (cap : ∀ i, i<n → f i≤b) (tight : sumTo n f=n*b) :
    ∀ i, i<n → f i=b := by
  induction n with
  | zero => intro i hi;exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    have prev:∀ i, i<n → f i≤b:=fun i hi => cap i (Nat.lt_succ_of_lt hi)
    have a:=on_budget prev
    have d:=cap n (Nat.lt_succ_self _)
    change sumTo n f+f n=(n+1)*b at tight
    rw [Nat.succ_mul] at tight
    have hn:f n=b:=by
      apply Nat.le_antisymm d
      apply leOfAddLeAddLeft (c:=n*b)
      rw [←tight]
      exact Nat.add_le_add_right a _
    rw [hn] at tight
    intro i hi
    cases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hi) with
    | inl t => exact ih prev (addRightCancel tight) i t
    | inr t => rw [t];exact hn

theorem one_short {f : Nat → Nat} {n b : Nat}
    (cap : ∀ i, i<n → f i≤b) (tight : sumTo n f+1=n*b) :
    LastSlot f n b := by
  induction n with
  | zero =>
    rw [Nat.zero_mul] at tight
    exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_eq tight))
  | succ n ih =>
    have prev:∀ i, i<n → f i≤b:=fun i hi => cap i (Nat.lt_succ_of_lt hi)
    have a:=on_budget prev
    have d:=cap n (Nat.lt_succ_self _)
    change sumTo n f+f n+1=(n+1)*b at tight
    rw [Nat.succ_mul] at tight
    cases Nat.lt_or_eq_of_le d with
    | inl t =>
      rw [Nat.add_assoc] at tight
      have hn:f n+1=b:=by
        apply Nat.le_antisymm t
        apply leOfAddLeAddLeft (c:=n*b)
        rw [←tight]
        exact Nat.add_le_add_right a _
      rw [hn] at tight
      refine ⟨n,Nat.lt_succ_self _,hn,?_⟩
      intro i hi ne
      have g:=Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hi)
      exact tight_budget prev (addRightCancel tight) i (g.elim id fun e => False.elim (ne e))
    | inr t =>
      rw [t,Nat.add_right_comm] at tight
      obtain ⟨i,hi,e,g⟩:=ih prev (addRightCancel tight)
      refine ⟨i,Nat.lt_succ_of_lt hi,e,?_⟩
      intro j hj ne
      cases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hj) with
      | inl w => exact g j w ne
      | inr w => rw [w];exact t
end
end SignalMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace SignalMeter
open SignalFacts SignalFacts.Kit SignalFacts.FiniteCodes SignalFacts.CycleSeven
section
def takes (r x : Nat) := seen (x%7) r
def rest (x : Nat) := x/7
def sizes (xs : List Nat) (r : Nat) := (fiber (takes r) rest xs).length

theorem two_letters (x : Nat) : degree takes 7 x=2 := by
  have t:Seven (fun a => sumTo 7 (fun r => score (seen a r))=2):=by decide
  exact seven_cases (f:=fun a => sumTo 7 (fun r => score (seen a r))=2) t (modLt x (by decide))

theorem shared_head (k r x y : Nat) (a : takes r x=true) (b : takes r y=true)
    (h : apart (k+1) x y=true) : apart k (rest x) (rest y)=true := by
  have g:=overlap_symbol (modLt x (by decide : 0<7)) (modLt y (by decide))
    ((observed _ _).mp a) ((observed _ _).mp b)
  rw [apart_head,g] at h
  exact h

theorem one_position {k : Nat} {xs : List Nat} (h : independent (apart (k+1)) xs=true) (r : Nat) :
    independent (apart k) (fiber (takes r) rest xs)=true :=
  fiber_independent _ _ (shared_head k r) _ h

theorem double_count (xs : List Nat) : sumTo 7 (sizes xs)=xs.length*2 :=
  count_balanced takes rest 7 2 two_letters xs

def capacity : Nat → Nat
  | 0 => 1
  | k+1 => 7*capacity k/2

theorem all_messages (k : Nat) (xs : List Nat) (h : independent (apart k) xs=true) :
    xs.length≤capacity k := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons x xs =>
      cases xs with
      | nil => exact Nat.le_refl _
      | cons y ys =>
        have t:apart 0 x y=true:=(allIff _ _).mp (both h).1 y (.head _)
        exact Bool.noConfusion (show false=true from t)
  | succ k ih =>
    exact transmission_bound (apart (k+1)) (apart k) takes rest 7 2 (capacity k)
      (by decide) two_letters (fun r _ => shared_head k r) ih xs h

theorem fiber_bound {k : Nat} {xs : List Nat} (h : independent (apart (k+1)) xs=true)
    (r : Nat) : sizes xs r≤capacity k := all_messages _ _ (one_position h r)

theorem one_gap {k : Nat} {xs : List Nat} (h : independent (apart (k+1)) xs=true)
    (e : xs.length*2+1=7*capacity k) : LastSlot (sizes xs) 7 (capacity k) :=
  one_short (fun i _ => fiber_bound h i) (by rw [double_count,e])

theorem square_tight {xs : List Nat} (h : independent (apart 2) xs=true) (e : xs.length=10) :
    ∃ r, r<7 ∧ sizes xs r=2 ∧ ∀ j, j<7 → j≠r → sizes xs j=3 := by
  have u:=one_gap (k:=1) h (by rw [e];decide)
  obtain ⟨r,d,b,c⟩:=u
  exact ⟨r,d,Nat.succ.inj b,c⟩

theorem all_equal {k : Nat} {xs : List Nat} (h : independent (apart (k+1)) xs=true)
    (e : xs.length*2=7*capacity k) :
    ∀ i, i<7 → sizes xs i=capacity k :=
  tight_budget (fun i _ => fiber_bound h i) (by rw [double_count,e])
end
end SignalMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace SignalMeter
open SignalFacts SignalFacts.Kit SignalFacts.FiniteCodes SignalFacts.CycleSeven
section
def concatenate : Nat → Nat → Nat → Nat
 | 0,_,y => y
 | k+1,x,y => join (concatenate k (x/7) y) (x%7)

theorem concatenation (k j x y u v : Nat) :
    apart (j+k) (concatenate k x u) (concatenate k y v)=
      (apart k x y || apart j u v) := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    have a:=split_inverse (concatenate k (x/7) u) _ (modLt x (by decide : 0<7))
    have b:=split_inverse (concatenate k (y/7) v) _ (modLt y (by decide : 0<7))
    rw [Nat.add_succ,concatenate,concatenate,apart_head,a.1,a.2,b.1,b.2,ih,apart_head]
    cases gap (x%7) (y%7) <;>rfl

theorem packed_limit {j y : Nat} (h : y<7^j) (k x : Nat) : concatenate k x y<7^(j+k) := by
  induction k generalizing x with
  | zero => exact h
  | succ k ih =>
    rw [Nat.add_succ,concatenate]
    exact join_bound (ih _) (modLt _ (by decide))

def projection (k x : Nat) := concatenate k x 0

theorem projected_bound (k x : Nat) : projection k x<7^k := by
  have t:=packed_limit (j:=0) (y:=0) (by decide) k x
  rw [Nat.zero_add] at t
  exact t

theorem projected (k x y : Nat) : apart k (projection k x) (projection k y)=apart k x y := by
  have t:=concatenation k 0 x y 0 0
  rw [Nat.zero_add] at t
  unfold projection
  rw [t]
  cases apart k x y <;>rfl

theorem irreflexive (k x : Nat) : apart k x x=false :=
  overlap_not_apart (reflexive_read _ _) (reflexive_read _ _)

theorem enlarge_order {m n : Nat} {xs : List Nat} (h : CycleSeven.ordered m xs=true) (e : m≤n) :
    CycleSeven.ordered n xs=true := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have t:=both h
    exact andTrue (decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true t.1) e)) t.2

theorem place {k n x : Nat} {xs : List Nat} (hx : x<n)
    (bounds : CycleSeven.ordered n xs=true) (seenAll : xs.all (apart k x)=true)
    (clear : independent (apart k) xs=true) :
    ∃ ys : List Nat, ys.length=xs.length+1 ∧ CycleSeven.ordered n ys=true ∧
      independent (apart k) ys=true ∧ ∀ z, z∈ys → z=x ∨ z∈xs := by
  induction xs generalizing n with
  | nil =>
    refine ⟨[x],rfl,andTrue (decide_eq_true hx) rfl,rfl,?_⟩
    intro z h;cases h with
    | head => exact .inl rfl
    | tail _ g => cases g
  | cons y ys ih =>
    obtain ⟨v,u⟩:=both bounds
    obtain ⟨w,d⟩:=both clear
    obtain ⟨f,g⟩:=both seenAll
    cases Nat.lt_or_ge y x with
    | inl t =>
      refine ⟨x::y::ys,rfl,andTrue (decide_eq_true hx) (andTrue (decide_eq_true t) u),
        andTrue seenAll clear,?_⟩
      intro z h
      cases h with
      | head => exact .inl rfl
      | tail _ j => exact .inr j
    | inr t =>
      have lt:x<y:=by
        cases Nat.lt_or_eq_of_le t with
        | inl e => exact e
        | inr e =>
          have bad:apart k x y=true:=f
          rw [e,irreflexive] at bad
          exact Bool.noConfusion bad
      obtain ⟨ys',a,b,c,p⟩:=ih lt u g d
      have m:ys'.all (apart k y)=true:=by
        apply (allIff _ _).mpr
        intro z hz
        cases p z hz with
        | inl e => rw [e,apart_symmetric];exact f
        | inr e => exact (allIff _ _).mp w z e
      refine ⟨y::ys',congrArg Nat.succ a,andTrue v b,andTrue m c,?_⟩
      intro z hz
      cases hz with
      | head => exact .inr (.head _)
      | tail _ j => exact (p z j).elim (.inl ·) (fun u => .inr (.tail _ u))
end
end SignalMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace SignalMeter
open SignalFacts SignalFacts.Kit SignalFacts.FiniteCodes SignalFacts.CycleSeven
section
theorem canonical {k : Nat} {xs : List Nat} (h : independent (apart k) xs=true) :
    ∃ ys : List Nat, ys.length=xs.length ∧ ListCode k ys ∧
        ∀ z, z∈ys → ∃ x, x∈xs ∧ z=projection k x := by
  induction xs with
  | nil =>
    refine ⟨[],rfl,⟨rfl,rfl⟩,?_⟩
    intro z hz;cases hz
  | cons x xs ih =>
    have u:=both h
    obtain ⟨ys,he,hb,hp⟩:=ih u.2
    have d:ys.all (apart k (projection k x))=true:=by
      apply (allIff _ _).mpr
      intro z hz
      obtain ⟨w,hw,rfl⟩:=hp z hz
      rw [projected]
      exact (allIff _ _).mp u.1 w hw
    obtain ⟨zs,ha,hr,hs,hm⟩:=place (projected_bound _ _) hb.1 d hb.2
    refine ⟨zs,ha.trans (congrArg Nat.succ he),⟨hr,hs⟩,?_⟩
    intro z hz
    cases hm z hz with
    | inl e => exact ⟨x,.head _,e⟩
    | inr e =>
      obtain ⟨w,hw,f⟩:=hp z e
      exact ⟨w,.tail _ hw,f⟩

theorem fundamental (k : Nat) (xs : List Nat) (h : independent (apart k) xs=true) :
    xs.length≤independenceNumber k := by
  obtain ⟨ys,g,d,_⟩:=canonical h
  rw [←g]
  exact certified_bound k ys d.1 d.2

noncomputable def best (k : Nat) := maximumCode (apart k) (vertices (7^k))

theorem best_code (k : Nat) : independent (apart k) (best k)=true := maximum_good _ _

theorem each_dimension (k : Nat) : independenceNumber k≤capacity k :=
  all_messages k (best k) (best_code k)

theorem slice_bound (k : Nat) : independenceNumber (k+1)≤7*independenceNumber k/2 :=
  transmission_bound (apart (k+1)) (apart k) takes rest 7 2 (independenceNumber k)
    (by decide) two_letters (fun r _ => shared_head k r) (fundamental k) (best (k+1)) (best_code _)

theorem attained_list (k : Nat) :
    ∃ xs : List Nat, ListCode k xs ∧ xs.length=independenceNumber k := by
  obtain ⟨xs,d,g,_⟩:=canonical (best_code k)
  exact ⟨xs,g,d⟩

theorem attained_word {k : Nat} (hi : k≤22) :
    ∃ xs : List U, checkBook k xs=1 ∧ xs.length=independenceNumber k := by
  obtain ⟨xs,g,d⟩:=attained_list k
  obtain ⟨u,v,ok⟩:=(full_input_iff k xs).mp ⟨hi,g⟩
  exact ⟨u,ok,by rw [←read_length,v,d]⟩

theorem machine_exact {k m : Nat} (hi : k≤22) :
    independenceNumber k≤m ↔ ∀ xs : List U, checkBook k xs=1 → xs.length≤m := by
  constructor
  · intro p _ h
    exact Nat.le_trans (certified_length h) p
  · intro h
    obtain ⟨xs,ok,e⟩:=attained_word hi
    rw [←e];exact h xs ok
end
end SignalMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace SignalMeter
open SignalFacts SignalFacts.Kit SignalFacts.FiniteCodes SignalFacts.CycleSeven
section
def block (k x : Nat) (ys : List Nat) := fiber (fun _ => true) (concatenate k x) ys

def weave (k : Nat) : List Nat → List Nat → List Nat
  | [],_ => []
  | x::xs,ys => block k x ys ++ weave k xs ys

private theorem from_concat {xs ys : List Nat} {z : Nat} (h : z∈xs++ys) : z∈xs ∨ z∈ys := by
  induction xs with
  | nil => exact .inr h
  | cons x xs ih =>
    cases h with
    | head => exact .inl (.head _)
    | tail _ g => exact (ih g).elim (fun f => .inl (.tail _ f)) Or.inr

private theorem concat_length (xs ys : List Nat) : (xs++ys).length=xs.length+ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem block_length (k x : Nat) (ys : List Nat) : (block k x ys).length=ys.length := by
  induction ys with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ ih

theorem weave_length (k : Nat) (xs ys : List Nat) : (weave k xs ys).length=xs.length*ys.length := by
  induction xs with
  | nil => exact (Nat.zero_mul _).symm
  | cons x xs ih =>
    rw [weave,concat_length,block_length,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem weave_member {k z : Nat} {xs ys : List Nat} (h : z∈weave k xs ys) :
    ∃ x, x∈xs ∧ ∃ y, y∈ys ∧ concatenate k x y=z := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    cases from_concat h with
    | inl t =>
      obtain ⟨y,d,_,eq⟩:=(fiber_mem _ _ _ _).mp t
      exact ⟨x,.head _,y,d,eq⟩
    | inr t =>
      obtain ⟨w,d,e⟩:=ih t
      exact ⟨w,.tail _ d,e⟩

private theorem independent_concat {k : Nat} {xs ys : List Nat}
    (a : independent (apart k) xs=true) (b : independent (apart k) ys=true)
    (link : ∀ x, x∈xs → ∀ y, y∈ys → apart k x y=true) :
    independent (apart k) (xs++ys)=true := by
  induction xs with
  | nil => exact b
  | cons x xs ih =>
    have t:=both a
    apply andTrue
    · apply (allIff _ _).mpr
      intro z hz
      exact (from_concat hz).elim ((allIff _ _).mp t.1 z) (link x (.head _) z)
    · exact ih t.2 (fun w h => link w (.tail _ h))

theorem weave_separated {k j : Nat} {xs ys : List Nat}
    (a : independent (apart k) xs=true) (b : independent (apart j) ys=true) :
    independent (apart (j+k)) (weave k xs ys)=true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have g:=both a
    refine independent_concat ?_ (ih g.2) ?_
    · refine fiber_independent (fun _ => true) (concatenate k x) ?_ _ b
      intro u v _ _ e
      rw [concatenation,irreflexive,e]
      rfl
    · intro w hw z hz
      obtain ⟨u,_,_,rfl⟩:=(fiber_mem _ _ _ _).mp hw
      obtain ⟨y,hy,v,_,rfl⟩:=weave_member hz
      rw [concatenation,(allIff _ _).mp g.1 y hy]
      rfl

theorem product_law (k j : Nat) :
    independenceNumber k*independenceNumber j≤independenceNumber (k+j) := by
  have t:=fundamental _ _ (weave_separated (best_code k) (best_code j))
  rw [weave_length,Nat.add_comm j k] at t
  exact t
end
end SignalMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace SignalMeter
open SignalFacts SignalFacts.Kit SignalFacts.FiniteCodes SignalFacts.CycleSeven
section
theorem nonempty_codes (k : Nat) : 1≤independenceNumber k :=
  fundamental k [0] rfl

theorem capacity_increases (i j : Nat) (h : i≤j) : capacity i≤capacity j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    apply Nat.le_trans ih
    rw [capacity]
    apply (floor_bounded (by decide : 0<2)).mpr
    rw [Nat.mul_comm]
    exact mulLeMulRight _ (by decide)

theorem index_monotone (i j : Nat) (h : i≤j) :
    independenceNumber i≤independenceNumber j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j h ih =>
    apply Nat.le_trans ih
    have d:=mulLeMulLeft (independenceNumber j) (nonempty_codes 1)
    rw [Nat.mul_one] at d
    exact Nat.le_trans d (product_law j 1)

theorem stacked_lower {k m : Nat} (h : m≤independenceNumber k) (t : Nat) :
    m^t≤independenceNumber (t*k) := by
  induction t with
  | zero =>
    rw [Nat.zero_mul,Nat.pow_zero]
    exact nonempty_codes _
  | succ t ih =>
    rw [Nat.succ_mul,Nat.pow_succ]
    exact Nat.le_trans (Nat.mul_le_mul ih h) (product_law _ _)

theorem stacked_upper (k t : Nat) :
    2^t*independenceNumber (k+t) ≤ 7^t*independenceNumber k := by
  induction t with
  | zero => rw [Nat.pow_zero];exact Nat.le_refl _
  | succ t ih =>
    have h:=(floor_bounded (by decide : 0<2)).mp (slice_bound (k+t))
    rw [Nat.mul_comm _ 2] at h
    rw [Nat.add_succ,Nat.pow_succ,mulAssoc,Nat.pow_succ,Nat.mul_comm _ 7,mulAssoc]
    apply Nat.le_trans (mulLeMulLeft _ h)
    rw [mulLeftComm (2^t)]
    exact mulLeMulLeft _ ih

theorem at_zero : independenceNumber 0=1 :=
  Nat.le_antisymm (each_dimension 0) (nonempty_codes 0)

theorem at_one : independenceNumber 1=3 :=
  Nat.le_antisymm (each_dimension 1)
    (fundamental 1 [4,2,0] (by decide))

theorem square_exact : independenceNumber 2=10 :=
  Nat.le_antisymm (each_dimension 2) dimension_2_lower

theorem stacked_square (t : Nat) :
    10^t≤independenceNumber (t*2) ∧ 2^(t*2)*independenceNumber (t*2)≤7^(t*2) := by
  have v:=stacked_upper 0 (t*2)
  rw [Nat.zero_add,at_zero,Nat.mul_one] at v
  exact ⟨stacked_lower dimension_2_lower t,v⟩

theorem supply {k j m n : Nat} (a : m≤independenceNumber k) (b : n≤independenceNumber j) :
    m*n≤independenceNumber (k+j) :=
  Nat.le_trans (Nat.mul_le_mul a b) (product_law _ _)
end
end SignalMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace SignalMeter
open SignalFacts SignalFacts.Kit SignalFacts.FiniteCodes SignalFacts.CycleSeven
section
theorem total_caps : capacity 3=35 ∧ capacity 4=122 ∧ capacity 5=427 ∧
    capacity 16=412111241 ∧ capacity 17=1442389343 ∧ capacity 18=5048362700 ∧
    capacity 22=757569927667 := by decide

theorem upper_work {k : Nat} {xs : List U} (ok : checkBook k xs=1) :
    xs.length≤757569927667 := by
  have p:=(screen_iff _ _).mp ok
  have w:=capacity_increases k 22 p.1
  rw [total_caps.2.2.2.2.2.2] at w
  exact Nat.le_trans (certified_length ok) (Nat.le_trans (each_dimension k) w)

theorem no_counter_wrap {k : Nat} {xs : List U} (ok : checkBook k xs=1) (r : U) :
    (decode k r xs).1.toNat=(candidates k r.toNat (read xs)).length :=
  count_exact (Nat.lt_of_le_of_lt (upper_work ok) (by decide)) _ _

theorem cutoff_32 {k : Nat} (hi : k≤17) : independenceNumber k<4294967296 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (each_dimension k) (capacity_increases k 17 hi)) (by decide)

theorem array_32 {k : Nat} (hi : k≤16) : independenceNumber k*8<4294967296 :=
  Nat.lt_of_le_of_lt (mulLeMulRight 8 (Nat.le_trans (each_dimension k)
    (capacity_increases k 16 hi))) (by decide)

theorem index_profile {b k : Nat} (hi : k≤22) :
    independenceNumber k<b ↔ ∀ xs : List U, checkBook k xs=1 → xs.length<b := by
  constructor
  · intro h xs ok; exact Nat.lt_of_le_of_lt (certified_length ok) h
  · intro h
    obtain ⟨xs,g,t⟩:=attained_word hi
    rw [←t];exact h xs g

theorem bound_19 (a : 108≤independenceNumber 4) (b : 365≤independenceNumber 5) :
    5251729500≤independenceNumber 19 :=
  supply (stacked_lower b 3) a

theorem bound_18 (a : 33≤independenceNumber 3) (b : 365≤independenceNumber 5) :
    1604695125≤independenceNumber 18 :=
  supply (stacked_lower b 3) a

theorem overflow_band (a : 108≤independenceNumber 4) (b : 365≤independenceNumber 5) {k : Nat}
    (lo : 19≤k) (hi : k≤22) :
    ∃ xs : List U, checkBook k xs=1 ∧ 4294967296≤xs.length := by
  obtain ⟨xs,g,t⟩:=attained_word hi
  refine ⟨xs,g,?_⟩
  rw [t]
  exact Nat.le_trans (by decide : 4294967296≤5251729500)
     (Nat.le_trans (bound_19 a b) (index_monotone _ _ lo))

theorem array_band (a : 33≤independenceNumber 3) (b : 365≤independenceNumber 5) {k : Nat}
    (lo : 18≤k) (hi : k≤22) :
    ∃ xs : List U, checkBook k xs=1 ∧ 4294967296≤xs.length*8 := by
  obtain ⟨xs,g,t⟩:=attained_word hi
  refine ⟨xs,g,?_⟩
  rw [t]
  exact Nat.le_trans (by decide : 4294967296≤1604695125*8)
     (mulLeMulRight _ (Nat.le_trans (bound_18 a b) (index_monotone _ _ lo)))

def pairCount : Nat → Nat
 | 0 => 0
 | i+1 => pairCount i+i

theorem pair_work (n : Nat) : pairCount n*2+n=n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairCount,addMul,Nat.succ_mul,Nat.mul_succ n n,
        Nat.mul_comm n 2,twoMul,←Nat.add_assoc (pairCount n*2),ih]

theorem pair_capacity {n : Nat} (h : n<4294967296) : pairCount n<UInt64.size := by
  have t:=Nat.le_of_succ_le_succ (show n<4294967295+1 from h)
  have f:=Nat.mul_le_mul t t
  rw [←pair_work] at f
  have e:pairCount n≤pairCount n*2 :=
    Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (mulLeMulLeft _ (by decide : 1≤2))
  exact Nat.lt_of_le_of_lt (Nat.le_trans e (Nat.le_trans (leAddRight _ _) f)) (by decide)
theorem ordered_length {xs : List Nat} {n : Nat} (o : CycleSeven.ordered n xs=true) :
    xs.length≤n := by
  induction xs generalizing n with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨a,b⟩:=both o
    exact Nat.le_trans (Nat.succ_le_succ (ih b)) (show x<n from of_decide_eq_true a)

theorem order_limit {k : Nat} {xs : List U} (hi : k≤22) (o : orderScan (width k) xs=1) :
    xs.length≤7^k ∧ xs.length<UInt64.size := by
  have t:=ordered_length ((order_iff _ _).mp o)
  rw [read_length,(width_exact _).mpr hi] at t
  exact ⟨t,Nat.lt_of_le_of_lt t ((fits_seven k).mpr hi)⟩
end
end SignalMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace SignalMeter
open SignalFacts SignalFacts.Kit SignalFacts.FiniteCodes SignalFacts.CycleSeven
section
theorem read_back {u : Nat} {xs : List U} (a : u∈read xs) :
    ∃ x, x∈xs ∧ x.toNat=u := by
  induction xs with
  | nil => cases a
  | cons x xs ih =>
    cases a with
    | head => exact ⟨x,.head _,rfl⟩
    | tail _ g =>
      obtain ⟨y,e,f⟩:=ih g
      exact ⟨y,.tail _ e,f⟩

def Delivered (k : Nat) (xs : List U) (r : U) : Prop :=
  ∃ x, x∈xs ∧ ∃ p, send k x p=r

theorem reach {k : Nat} (hi : k≤22) {xs : List U} (o : orderScan (width k) xs=1)
    {r : U} (hr : r.toNat<7^k) :
    Delivered k xs r ↔ 0<(decode k r xs).1.toNat := by
  rw [count_exact (order_limit hi o).2]
  constructor
  · rintro ⟨x,h,p,e⟩
    have d:=(receive_send hi x r).mpr ⟨p,e⟩
    have t:=(hits_mem k r.toNat (read xs) x.toNat).mpr ⟨read_entry h,(pair_seen _ _ _).mp d.2⟩
    cases g:candidates k r.toNat (read xs) with
    | nil => rw [g] at t;cases t
    | cons u us => exact Nat.succ_pos _
  · intro h
    have t:∃ z, z∈candidates k r.toNat (read xs):=by
      cases g:candidates k r.toNat (read xs) with
      | nil => rw [g] at h;exact False.elim (Nat.lt_irrefl _ h)
      | cons x xs => exact ⟨x,.head _⟩
    obtain ⟨z,hz⟩:=t
    obtain ⟨q,f⟩:=(hits_mem _ _ _ _).mp hz
    obtain ⟨x,w,rfl⟩:=read_back q
    exact ⟨x,w,(receive_send hi x r).mp ⟨hr,(pair_seen _ _ _).mpr f⟩⟩

theorem clean_counts {k : Nat} {xs : List U} (ok : checkBook k xs=1)
    {r : U} (hr : r.toNat<7^k) :
    (decode k r xs).1.toNat≤1 := by
  have t:=(screen_iff _ _).mp ok
  rw [no_counter_wrap ok]
  exact (uniqueness _ _).mp t.2.2 _ hr

theorem erase_iff {k : Nat} (hi : k≤22) {xs : List U} (o : orderScan (width k) xs=1)
    {r : U} (hr : r.toNat<7^k) :
    (decode k r xs).1=0 ↔ ¬Delivered k xs r := by
  constructor
  · intro g d
    have v:=(reach hi o hr).mp d
    rw [g] at v
    exact Nat.lt_irrefl _ v
  · intro h
    apply UInt64.toNat_inj.mp
    exact Nat.le_antisymm (leOfNotLt fun u => h ((reach hi o hr).mpr u)) (Nat.zero_le _)

theorem legal_book (k : Nat) (xs : List U) :
    checkBook k xs=1 ↔ k≤22 ∧ orderScan (width k) xs=1 ∧ testPairs k xs=1 := by
  unfold checkBook
  split
  · rename_i h
    exact ⟨fun g => ⟨h,(validate _ _).mp g⟩,fun g => (validate _ _).mpr g.2⟩
  · rename_i h
    exact ⟨fun g => False.elim ((by decide : (0:U)≠1) g),fun g => False.elim (h g.1)⟩

theorem machine_contract (k : Nat) (xs : List U) :
    checkBook k xs=1 ↔ k≤22 ∧ orderScan (width k) xs=1 ∧
      ∀ x, x∈xs → ∀ p, decode k (send k x p) xs=(1,x) := by
  constructor
  · intro h
    have g:=(legal_book k xs).mp h
    exact ⟨g.1,g.2.1,fun _ e => physical_recovery h e⟩
  · rintro ⟨hi,o,g⟩
    apply (legal_book _ _).mpr
    refine ⟨hi,o,(uniqueness_word (order_limit hi o).2 hi).mpr ?_⟩
    intro r hr
    cases Nat.lt_or_ge 0 (decode k r xs).1.toNat with
    | inl t =>
      obtain ⟨x,u,p,e⟩:=(reach hi o hr).mpr t
      rw [←e,g x u p]
      exact Nat.le_refl _
    | inr t => exact Nat.le.step t

theorem no_false_read {k : Nat} {xs : List U} (ok : checkBook k xs=1)
    {r x : U} (hr : r.toNat<7^k) :
    decode k r xs=(1,x) ↔ x∈xs ∧ ∃ p, send k x p=r := by
  constructor
  · intro h
    have t:=(legal_book _ _).mp ok
    have d:0<(decode k r xs).1.toNat:=by rw [h];exact Nat.zero_lt_one
    obtain ⟨v,u,p,e⟩:=(reach t.1 t.2.1 hr).mpr d
    have a:=physical_recovery ok u p
    rw [e,h] at a
    have g:x=v:=congrArg Prod.snd a
    rw [g];exact ⟨u,p,e⟩
  · rintro ⟨g,p,rfl⟩
    exact physical_recovery ok g p
end
end SignalMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace SignalMeter
open SignalFacts SignalFacts.Kit SignalFacts.FiniteCodes SignalFacts.CycleSeven
section
theorem backward_bit {x y a b : Nat} (ha : a<2) (hb : b<2)
    (e : x+x+a=y+y+b) : x=y ∧ a=b := by
  apply decompUnique ha hb
  rw [Nat.mul_comm x 2,Nat.mul_comm y 2,twoMul,twoMul]
  exact e

theorem backward_path {x y : Nat} {a b : Nat → Nat} {n : Nat}
    (va : ∀ i, i<n → a i<2) (vb : ∀ i, i<n → b i<2)
    (e : widen x a n=widen y b n) :
    x=y ∧ ∀ i, i<n → a i=b i := by
  induction n with
  | zero =>
    exact ⟨e,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ n ih =>
    rw [widen,widen] at e
    have d:=backward_bit (va n (Nat.lt_succ_self _)) (vb n (Nat.lt_succ_self _)) e
    have u:=ih (fun _ h => va _ (Nat.lt_succ_of_lt h)) (fun _ h => vb _ (Nat.lt_succ_of_lt h)) d.1
    refine ⟨u.1,?_⟩
    intro i hi
    cases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hi) with
    | inl t => exact u.2 i t
    | inr t => rw [t];exact d.2

theorem correct_rejoin {u : U × U} {x : Nat} (h : correct u x) :
    join u.1.toNat u.2.toNat=x := by
  rw [h.1,h.2,number_inverse]

theorem data_recovery {q r s t : U} {a b : Nat → U} {n : Nat}
    (hr : r.toNat<7) (ht : t.toNat<7) (ha : Binary a n) (hb : Binary b n)
    (xa : whole q r a n<UInt64.size*7) (xb : whole s t b n<UInt64.size*7)
    (e : ticks q r a n=ticks s t b n) :
    q=s ∧ r=t ∧ ∀ i, i<n → a i=b i := by
  have i:=correct_rejoin ((all_stages hr ha).mpr xa _ (Nat.le_refl _))
  have j:=correct_rejoin ((all_stages ht hb).mpr xb _ (Nat.le_refl _))
  rw [e] at i
  have f:=backward_path (a:=fun k => (a k).toNat) (b:=fun k => (b k).toNat) ha hb
    (i.symm.trans j)
  have z:=decompUnique hr ht f.1
  exact ⟨UInt64.toNat_inj.mp z.1,UInt64.toNat_inj.mp z.2,
    fun k hk => UInt64.toNat_inj.mp (f.2 _ hk)⟩

theorem full_recovery (x y : U) (e : divide x=divide y) : x=y := by
  rw [←restore x,e,restore]

theorem received_pulses {k : Nat} {xs : List U} {x y : U}
    (ok : checkBook k xs=1) (hx : x∈xs) (hy : y∈xs)
    (a b : Pulse) (e : send k x a=send k y b) :
    x=y ∧ ∀ i, i<k → a i=b i := by
  have h:=physical_recovery ok hx a
  rw [e,physical_recovery ok hy b] at h
  have eq:x=y:=congrArg Prod.snd h.symm
  rw [eq] at e
  exact ⟨eq,word_bits ((screen_iff _ _).mp ok).1 y a b e⟩
end
end SignalMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace SignalMeter
open SignalFacts SignalFacts.Kit SignalFacts.FiniteCodes SignalFacts.CycleSeven
section
def Room (k : Nat) (xs : List U) (bytes : Nat) :=
  k≤22 ∧ xs.length<4294967296 ∧ xs.length*8≤bytes

theorem concrete_iff (k : Nat) (ys : List Nat) (bytes : Nat) :
    (k≤22 ∧ ys.length<4294967296 ∧ ys.length*8≤bytes ∧ ListCode k ys) ↔
    ∃ xs : List U, read xs=ys ∧ Room k xs bytes ∧ checkBook k xs=1 := by
  constructor
  · rintro ⟨hi,len,cap,g⟩
    obtain ⟨u,v,t⟩:=(full_input_iff k ys).mp ⟨hi,g⟩
    rw [←v,read_length] at len cap
    exact ⟨u,v,⟨hi,len,cap⟩,t⟩
  · rintro ⟨u,rfl,d,h⟩
    rw [read_length]
    exact ⟨d.1,d.2.1,d.2.2,((screen_iff _ _).mp h).2⟩

theorem full_operation {k bytes : Nat} {xs : List U}
    (mem : Room k xs bytes) (ok : checkBook k xs=1) :
    xs.length≤independenceNumber k ∧ pairCount xs.length<UInt64.size ∧
    (∀ x, x∈xs → ∀ p, decode k (send k x p) xs=(1,x)) ∧
    ∀ r : U, r.toNat<7^k →
      ((decode k r xs).1=0 ↔ ¬Delivered k xs r) ∧ (decode k r xs).1.toNat≤1 := by
  have t:=(legal_book k xs).mp ok
  exact ⟨certified_length ok,pair_capacity mem.2.1,((machine_contract _ _).mp ok).2.2,
    fun r hr => ⟨erase_iff t.1 t.2.1 hr,clean_counts ok hr⟩⟩

theorem compact_region {k : Nat} {xs : List U} (hi : k≤5) (ok : checkBook k xs=1) :
    xs.length<65535 ∧ 7^k≤16807 ∧ 2^k≤32 ∧ Room k xs 134456 := by
  have t:=(legal_book _ _).mp ok
  have chars:7^k≤16807:=power_order hi
  have len:=Nat.le_trans (order_limit t.1 t.2.1).1 chars
  exact ⟨Nat.lt_of_le_of_lt len (by decide),chars,Nat.pow_le_pow_right (by decide) hi,
    t.1,Nat.lt_of_le_of_lt len (by decide),mulLeMulRight 8 len⟩

theorem certified_square :
    checkBook 2 (pack code2)=1 ∧ (pack code2).length=independenceNumber 2 := by
  have t:ListCode 2 code2:=⟨by decide,by decide⟩
  have eq:=natural_read t.1 (by decide)
  refine ⟨(screen_iff _ _).mpr ?_,?_⟩
  · rw [eq];exact ⟨by decide,t⟩
  · rw [←read_length,eq,square_exact];rfl

theorem square_decoder {x : U} (h : x∈pack code2) (p : Pulse) :
    decode 2 (send 2 x p) (pack code2)=(1,x) :=
  physical_recovery certified_square.1 h p

theorem square_slots (xs : List U) (ok : checkBook 2 xs=1) (maximal : xs.length=independenceNumber 2) :
    ∃ r, r<7 ∧ sizes (read xs) r=2 ∧ ∀ j, j<7 → j≠r → sizes (read xs) j=3 :=
  square_tight ((screen_iff _ _).mp ok).2.2 (by rw [read_length,maximal,square_exact])
end
end SignalMeter

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace SignalMeter
open SignalFacts SignalFacts.Kit SignalFacts.FiniteCodes SignalFacts.CycleSeven
section
theorem append_edges :
    allow 2635249153387078802 1=1 ∧ encode 2635249153387078802 1=18446744073709551615 ∧
    allow 2635249153387078802 2=0 ∧ encode 2635249153387078802 2=0 ∧
    allow 0 7=0 ∧ encode 0 7=encode 1 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem origin_loss :
    ticks 9223372036854775808 0 (fun _ => 0) 1=ticks 0 0 (fun _ => 0) 1 ∧
    whole 9223372036854775808 0 (fun _ => 0) 1=UInt64.size*7 ∧
    (9223372036854775808:U)≠0 :=
  ⟨rfl,rfl,by decide⟩

theorem ring_collision :
    apart 1 6 0=false ∧ (candidates 1 0 [6,0]).length=2 ∧ fits 1 6 0=true ∧
    fits 1 0 6=false ∧ apart 1 2 0=true ∧ fits 1 0 1=true ∧ step 1 true=2 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem unordered_example :
    independent (apart 1) [0,2,4]=true ∧ CycleSeven.ordered 7 [0,2,4]=false ∧
    CycleSeven.ordered 7 [2,2]=false ∧ independent (apart 1) [2,2]=false ∧
    CycleSeven.ordered 7 [7]=false ∧ independent (apart 1) [7]=true :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem extra_prefix {k x y : Nat} (h : apart k x y=true) : apart (k+1) x y=true := by
  induction k generalizing x y with
  | zero => exact Bool.noConfusion (show false=true from h)
  | succ k ih =>
    rw [apart_head] at h ⊢
    cases t:gap (x%7) (y%7) with
    | true => rfl
    | false =>
      rw [t] at h
      exact ih h

theorem wide_conflict {k : Nat} (lo : 23≤k) : apart k 0 18446744073709551615=true := by
  induction lo with
  | refl => rfl
  | step h ih => exact extra_prefix ih

theorem wide_delivery {k : Nat} (lo : 23≤k) :
    fits k 18446744073709551615 UInt64.size=true := by
  cases k with
  | zero => exact False.elim (Nat.not_succ_le_zero _ lo)
  | succ k =>
    rw [fits]
    exact andTrue rfl (reflexive_read k 2635249153387078802)

theorem lost_width {k : Nat} (lo : 23≤k) :
    (scans k 0 18446744073709551615 0 1).1=1 ∧
    ∃ a b, send k 0 a=send k 18446744073709551615 b := by
  refine ⟨(pair_apart _ _ _).mpr (wide_conflict lo),?_⟩
  have t:=Nat.lt_of_lt_of_le (by decide : UInt64.size<7^23) (power_order lo)
  obtain ⟨a,u⟩:=(sent_all k 0 0).mp ⟨Nat.lt_trans (by decide : 0<UInt64.size) t,reflexive_read _ _⟩
  obtain ⟨b,v⟩:=(sent_all k 18446744073709551615 UInt64.size).mp ⟨t,wide_delivery lo⟩
  refine ⟨a,b,UInt64.toNat_inj.mp ?_⟩
  rw [all_lengths,all_lengths]
  change sent k 0 a%UInt64.size=sent k 18446744073709551615 b%UInt64.size
  rw [u,v]
  rfl

theorem separation_boundary (k : Nat) :
    (∀ x y : U, (scans k x y 0 1).1=1 → ∀ a b, send k x a≠send k y b) ↔ k≤22 := by
  constructor
  · intro g
    apply leOfNotLt
    intro t
    obtain ⟨h,a,b,e⟩:=lost_width t
    exact g _ _ h a b e
  · intro h x y;exact (word_separated h x y).mp
end
end SignalMeter
