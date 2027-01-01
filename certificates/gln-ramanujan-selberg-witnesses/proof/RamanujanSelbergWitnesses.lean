set_option genInjectivity false

/- SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
   Copyright (c) 2027 Natsuki Yamaguchi, Copull
   https://copull.ai   https://github.com/copull-ai/proofs

   Reflections, ordered differential operators, constant terms and the
   local quadratic of the weight-twelve discriminant. The proofs use
   homogeneous coordinates, finite product cells and exact coefficients.
   The final theorems identify the output on every finite input prefix. -/
namespace Arithmetic

theorem distribute (a b c : Nat) : (a + b) * c = a*c + b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c, Nat.mul_comm c]

theorem times (a b : Nat) : (c : Nat) → a*b*c = a*(b*c)
  | 0 => rfl
  | k+1 => (congrArg (· + a*b) (times a b k)).trans (Nat.mul_add _ _ _).symm

theorem cancel (a : Nat) {b c : Nat} (h : a + b = a + c) : b = c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ a ih => rw [Nat.succ_add, Nat.succ_add] at h; exact ih (Nat.succ.inj h)

theorem power {x : Nat} (hx : 0 < x) : ∀ n : Nat, 0 < x^n
  | 0 => Nat.zero_lt_succ _
  | n+1 => Nat.mul_pos (power hx n) hx

end Arithmetic

namespace HalfPlane

/-- Homogeneous coordinates avoid division. The two rows of g are u and v.
    The second numerator is corrected by the sign of the determinant. -/
structure Row (F : Type) where
  x : F
  y : F

structure Point (F : Type) where
  horizontal : F
  vertical : F
  denominator : F

class Signs (F : Type) [Add F] [Mul F] [Neg F] : Prop where
  undo (x : F) : - -x = x
  both (x y : F) : -x + -y = -(x+y)
  left (x y : F) : (-x)*y = -(x*y)
  right (x y : F) : x*(-y) = -(x*y)

variable {F : Type} [Add F] [Mul F] [Neg F] [Signs F]

def dot (u v : Row F) := u.x*v.x + u.y*v.y
def turn (u : Row F) : Row F := ⟨u.y,-u.x⟩
def det (u v : Row F) := dot u (turn v)
def reverse (u : Row F) : Row F := ⟨u.x,-u.y⟩
def opposite (u : Row F) : Row F := ⟨-u.x,-u.y⟩
def orient (b : Bool) (x : F) := if b then -x else x

def chart (b : Bool) (u v : Row F) : Point F :=
  ⟨dot u v, orient b (det u v), dot v v⟩

def mirror (z : Point F) : Point F := ⟨-z.horizontal, z.vertical, z.denominator⟩

def dilate (c : F) (z : Point F) : Point F :=
  ⟨c*z.horizontal, c*z.vertical, c*z.denominator⟩

theorem flip (b : Bool) (x : F) : orient (!b) (-x) = orient b x := by
  cases b with
  | false => exact Signs.undo x
  | true => rfl

theorem preserve (u v : Row F) : dot (reverse u) (reverse v) = dot u v := by
  change u.x*v.x + (-u.y)*(-v.y) = _
  rw [Signs.left, Signs.right, Signs.undo]
  rfl

theorem negate (u v : Row F) : dot u (opposite v) = -dot u v := by
  change u.x*(-v.x) + u.y*(-v.y) = _
  rw [Signs.right, Signs.right, Signs.both]
  rfl

theorem rightJ (b : Bool) (u v : Row F) :
    chart (!b) (reverse u) (reverse v) = chart b u v := by
  have e : turn (reverse v) = opposite (reverse (turn v)) := by
    change Row.mk (-v.y) (-v.x) = Row.mk (-v.y) (- - -v.x)
    rw [Signs.undo]
  unfold chart det
  rw [e, negate, preserve, preserve, preserve, flip]

theorem leftJ (b : Bool) (u v : Row F) :
    chart (!b) u (opposite v) = mirror (chart b u v) := by
  have e : dot (opposite v) (opposite v) = dot v v := by
    rw [negate]
    change -((-v.x)*v.x + (-v.y)*v.y) = _
    rw [Signs.left, Signs.left, Signs.both, Signs.undo]
    rfl
  unfold chart mirror det
  change Point.mk (dot u (opposite v)) (orient (!b) (dot u (opposite (turn v)))) _ = _
  rw [e, negate, negate, flip]

/-- An orientation-preserving similitude preserves the projective chart.
    Its row action commutes with the quarter turn. -/
theorem similitude (A : Row F → Row F) (c : F)
    (orthogonal : ∀ u v, dot (A u) (A v) = c * dot u v)
    (rotation : ∀ v, turn (A v) = A (turn v)) (b : Bool) (u v : Row F) :
    chart b (A u) (A v) = dilate c (chart b u v) := by
  unfold chart dilate det
  rw [rotation, orthogonal, orthogonal, orthogonal]
  cases b with
  | false => rfl
  | true =>
    change Point.mk _ (-(c * dot u (turn v))) _ = Point.mk _ (c * (-dot u (turn v))) _
    rw [Signs.right]

theorem twice (z : Point F) : mirror (mirror z) = z := by
  unfold mirror
  change Point.mk (- -z.horizontal) z.vertical z.denominator = z
  rw [Signs.undo]

end HalfPlane

namespace Parity
variable {X Y : Type}

def Above (f : X → Y) (F : Bool → X → Y) := ∀ x, F false x = f x
def Right (F : Bool → X → Y) := ∀ b x, F (!b) x = F b x
def Left (t : X → X) (F : Bool → X → Y) := ∀ b x, F (!b) (t x) = F b x

def copy (f : X → Y) (_ : Bool) (x : X) := f x
def twist (t : X → X) (f : X → Y) (b : Bool) (x : X) :=
  if b then f (t x) else f x

theorem classical (f : X → Y) (F : Bool → X → Y) :
    Above f F ∧ Right F ↔ ∀ b x, F b x = copy f b x := by
  constructor
  · intro h b x
    cases b with
    | false => exact h.1 x
    | true => exact (h.2 false x).trans (h.1 x)
  · intro h
    exact ⟨h false, fun b x => (h (!b) x).trans (h b x).symm⟩

theorem reflected (t : X → X) (ht : ∀ x, t (t x) = x) (f : X → Y) (F : Bool → X → Y) :
    Above f F ∧ Left t F ↔ ∀ b x, F b x = twist t f b x := by
  constructor
  · intro h b x
    cases b with
    | false => exact h.1 x
    | true =>
      have e := h.2 false (t x)
      rw [ht] at e
      exact e.trans (h.1 _)
  · intro h
    refine ⟨h false, fun b x => ?_⟩
    rw [h, h]
    cases b with
    | false => exact congrArg f (ht _)
    | true => rfl

/-- On the level-one slice the finite part of the rational reflection
    can be removed on the right. Only its action at the chosen point is used. -/
theorem finite_part {K : Type} (t : X → X) (u j : K) (P : Bool → X → K → Y)
    (rational : ∀ b x, P (!b) (t x) j = P b x u)
    (compact : ∀ b x, P b x j = P b x u) : Left t (fun b x => P b x u) :=
  fun b x => (compact _ _).symm.trans (rational b x)

/-- A congruence action or a unipotent translation on the left
    commutes with the right identification of the two sheets. -/
theorem left_transport (f : X → Y) (F : Bool → X → Y) (h : Above f F) (hr : Right F)
    (g : X → X) (b : Bool) (x : X) : F b (g x) = f (g x) :=
  (classical f F).mp ⟨h,hr⟩ b (g x)

theorem both (t : X → X) (f : X → Y) :
    (∃ F, Above f F ∧ Right F ∧ Left t F) ↔ ∀ x, f (t x) = f x := by
  constructor
  · rintro ⟨F,h,r,l⟩ x
    exact (h _).symm.trans ((r false _).symm.trans ((l false x).trans (h x)))
  · intro h
    exact ⟨copy f, fun _ => rfl, fun _ _ => rfl, fun _ x => h x⟩

def Possible (l r : Bool) (t : X → X) (f : X → Y) : Prop :=
  ∃ F, Above f F ∧ (l = true → Left t F) ∧ (r = true → Right F)

/-- Necessary and sufficient conditions for any nonzero odd restriction.
    l and r indicate the extra left and right reflections. -/
theorem survives [Neg Y] [Zero Y] (t : X → X) (ht : ∀ x, t (t x) = x)
    (f : X → Y) (odd : ∀ x, f (t x) = -f x)
    (separate : ∀ y : Y, -y = y → y = 0) (nz : ∃ x, f x ≠ 0)
    (l r : Bool) : Possible l r t f ↔ l = false ∨ r = false := by
  constructor
  · intro h
    cases l with
    | false => exact Or.inl rfl
    | true =>
      cases r with
      | false => exact Or.inr rfl
      | true =>
        obtain ⟨F,a,hl,hr⟩ := h
        obtain ⟨x,hx⟩ := nz
        have even := (both t f).mp ⟨F,a,hr rfl,hl rfl⟩
        exact False.elim (hx (separate _ ((odd x).symm.trans (even x))))
  · intro h
    cases h with
    | inl he =>
      exact ⟨copy f, fun _ => rfl, fun p => by rw [he] at p; contradiction, fun _ _ _ => rfl⟩
    | inr he =>
      have ok := (reflected t ht f (twist t f)).mpr (fun _ _ => rfl)
      exact ⟨_, ok.1, fun _ => ok.2, fun p => by rw [he] at p; contradiction⟩

theorem forced_zero [Zero Y] [Neg Y] (t : X → X) (F : Bool → X → Y)
    (hr : Right F) (hl : Left t F) (odd : ∀ x, F false (t x) = -F false x)
    (separate : ∀ y : Y, -y = y → y = 0) (b : Bool) (x : X) : F b x = 0 := by
  have above : Above (F false) F := fun _ => rfl
  have e := (both t (F false)).mp ⟨F,above,hr,hl⟩ x
  exact ((classical _ _).mp ⟨above,hr⟩ b x).trans (separate _ ((odd x).symm.trans e))

end Parity

namespace Parity
open HalfPlane

/-- This conclusion applies before taking any quotient by a congruence
    group. A nonzero value rules out simultaneous reflection invariance. -/
theorem chart_criterion {F Y : Type} [Add F] [Mul F] [Neg F] [Signs F] [Neg Y] [Zero Y]
    (f : Point F → Y) (odd : ∀ z, f (mirror z) = -f z)
    (sep : ∀ y : Y, -y = y → y = 0) (nz : ∃ z, f z ≠ 0) (l r : Bool) :
    Possible l r mirror f ↔ l = false ∨ r = false :=
  survives mirror twice f odd sep nz l r

/-- Quarter-period samples of a first harmonic. -/
inductive Phase where
  | east | north | west | south

open Phase

noncomputable def forward : Phase → Phase
  | east => north
  | north => west
  | west => south
  | south => east

noncomputable def reflect : Phase → Phase
  | east => east
  | north => south
  | west => west
  | south => north

noncomputable def sine : Phase → Int
  | east => 0
  | north => 1
  | west => 0
  | south => -1

/-- The noncommuting reflection and translation, with their full
    dihedral relations. Translation acts inversely under conjugation. -/
theorem dihedral (x : Phase) :
    forward (forward (forward (forward x))) = x ∧ reflect (reflect x) = x ∧
    reflect (forward (reflect x)) = forward (forward (forward x)) ∧
    reflect (forward x) ≠ forward (reflect x) := by
  cases x <;> exact ⟨rfl,rfl,rfl,fun h => by contradiction⟩

theorem harmonic (x : Phase) :
    sine (reflect x) = -sine x ∧ sine x + sine (forward (forward x)) = 0 := by
  cases x <;> exact ⟨rfl,rfl⟩

theorem odd_example (l r : Bool) : Possible l r reflect sine ↔ l = false ∨ r = false := by
  have separate (y : Int) (h : -y = y) : y = 0 := by
    cases y with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n => contradiction
    | negSucc n => contradiction
  exact survives reflect (fun x => (dihedral x).2.1) sine (fun x => (harmonic x).1)
    separate ⟨north, by intro h; contradiction⟩ l r

end Parity

namespace Differential

class Factors (R : Type) [Mul R] [One R] : Prop where
  assoc (x y z : R) : x*y*z = x*(y*z)
  swap (x y : R) : x*y = y*x
  unit (x : R) : 1*x = x

variable {I R : Type} [Mul R] [One R] [Factors R]
open Factors

noncomputable def weight (d : I → R) : List I → R
  | [] => 1
  | i::xs => d i * weight d xs

theorem exchange (a b c : R) : a*(b*c) = b*(a*c) := by
  rw [← assoc, swap a b, assoc]

theorem reorder (d : I → R) {xs ys : List I} (p : xs.Perm ys) :
    weight d xs = weight d ys := by
  induction p with
  | nil => rfl
  | cons i _ ih => exact congrArg (d i * ·) ih
  | swap a b xs => exact exchange _ _ _
  | trans _ _ left right => exact left.trans right

theorem pair_product (d e : I → R) : ∀ xs : List I,
    weight (fun i => d i * e i) xs = weight d xs * weight e xs
  | [] => (unit _).symm
  | i::xs => by
    rw [weight, pair_product, weight, weight, assoc, exchange (e i), assoc]

theorem reciprocal (d e : I → R) (h : ∀ i, d i * e i = 1) : ∀ xs,
    weight d xs * weight e xs = 1
  | [] => unit _
  | i::xs => by rw [← pair_product, weight, h, unit, pair_product, reciprocal d e h xs]

omit [Factors R] in
theorem mapped (d : I → R) (s : I → I) : ∀ xs,
    weight (fun j => d (s j)) xs = weight d (xs.map s)
  | [] => rfl
  | i::xs => congrArg (d (s i) * ·) (mapped d s xs)

/-- Each row and each column occurs once. No two operators have
    been interchanged, only their scalar multipliers. -/
theorem cancel_diagonal (d e : I → R) (h : ∀ i, d i * e i = 1)
    (s : I → I) (xs : List I) (perm : (xs.map s).Perm xs) :
    weight (fun i => d (s i)*e i) xs = 1 := by
  rw [pair_product (fun i => d (s i)) e, mapped, reorder d perm, reciprocal d e h]

end Differential

namespace Differential

/-- Abstract the chain rule, scalar linearity, and the conjugation
    law for one elementary derivative. The remaining operator
    identities below follow for any order and any diagonal shifts. -/
structure System (I R V : Type) [Mul R] [One R] [Add V] [Zero V] [SMul R V] where
  d : I → R
  e : I → R
  op : I → I → V → V
  change : V → V
  invert : ∀ i, d i * e i = 1
  one : ∀ v : V, (1 : R) • v = v
  compose : ∀ a b : R, ∀ v : V, a • b • v = (a*b) • v
  dist : ∀ a : R, ∀ u v : V, a • (u+v) = a • u + a • v
  linear : ∀ i j (a : R) (v : V), op i j (a • v) = a • op i j v
  vanishes : change 0 = 0
  sum : ∀ u v : V, change (u+v) = change u + change v
  scale : ∀ (a : R) (v : V), change (a • v) = a • change v
  conjugate : ∀ i j v, change (op i j v) = (d i * e j) • op i j (change v)

variable {I R V : Type} [Mul R] [One R] [Add V] [Zero V] [SMul R V]
variable (G : System I R V)
open Factors

variable [DecidableEq I]

def column (c : I → R) (i j : I) (v : V) :=
  if i = j then G.op i j v + c j • v else G.op i j v

noncomputable def ordered (c : I → R) (s : I → I) : List I → V → V
  | [], v => v
  | i::xs, v => column G c (s i) i (ordered c s xs v)

theorem covariance (c : I → R) (i j : I) (v : V) :
    G.change (column G c i j v) = (G.d i*G.e j) • column G c i j (G.change v) := by
  unfold column
  split
  · rename_i h
    rw [h, G.sum, G.conjugate, G.scale, G.invert, G.one, G.one]
  · exact G.conjugate _ _ _

variable [Factors R]

theorem homogeneous (c : I → R) (i j : I) (a : R) (v : V) :
    column G c i j (a • v) = a • column G c i j v := by
  unfold column
  split
  · rw [G.dist, G.linear, G.compose, G.compose, swap]
  · exact G.linear _ _ _ _

theorem distribute_order (c : I → R) (s : I → I) (v : V) : ∀ xs : List I,
    G.change (ordered G c s xs v) =
      weight (fun j => G.d (s j)*G.e j) xs • ordered G c s xs (G.change v)
  | [] => (G.one _).symm
  | i::xs => by
    rw [ordered, covariance, distribute_order, homogeneous, G.compose, weight, ordered]

theorem capelli_term (c : I → R) (s : I → I) (v : V)
    (xs : List I) (perm : (xs.map s).Perm xs) :
    G.change (ordered G c s xs v) = ordered G c s xs (G.change v) := by
  rw [distribute_order, cancel_diagonal G.d G.e G.invert _ _ perm, G.one]

noncomputable def capelli (c : I → R) (xs : List I) (v : V) :
    List ((I → I) × R) → V
  | [] => 0
  | a::rest => a.2 • ordered G c a.1 xs v + capelli c xs v rest

/-- Includes the signed sum, with each column shift present precisely
    at fixed points of the permutation. -/
theorem capelli_commutes (c : I → R) (xs : List I) (v : V)
    (terms : List ((I → I) × R)) (h : ∀ a, a ∈ terms → (xs.map a.1).Perm xs) :
    G.change (capelli G c xs v terms) = capelli G c xs (G.change v) terms := by
  induction terms with
  | nil => exact G.vanishes
  | cons a rest ih =>
    rw [capelli, G.sum, G.scale, capelli_term _ _ _ _ _ (h a (.head _)),
      ih (fun t ht => h t (.tail _ ht)), capelli]

omit [DecidableEq I] in
theorem casimir_pair (i j : I) (v : V) :
    G.change (G.op i j (G.op j i v)) = G.op i j (G.op j i (G.change v)) := by
  have e : G.d i * G.e j * (G.d j * G.e i) = 1 := by
    rw [assoc, exchange (G.e j), ← assoc (G.d j), G.invert, unit, G.invert]
  rw [G.conjugate, G.conjugate, G.linear, G.compose, e, G.one]

omit [DecidableEq I] in
noncomputable def laplace (v : V) : List (I × I) → V
  | [] => 0
  | p::xs => G.op p.1 p.2 (G.op p.2 p.1 v) + laplace v xs

omit [DecidableEq I] in
theorem laplace_commutes (v : V) (a : R) (xs : List (I × I)) :
    G.change (a • laplace G v xs) = a • laplace G (G.change v) xs := by
  rw [G.scale]
  apply congrArg (a • ·)
  induction xs with
  | nil => exact G.vanishes
  | cons p rest ih => rw [laplace, G.sum, casimir_pair, ih, laplace]

end Differential

namespace Differential

variable {I R : Type} [DecidableEq I] [Zero R] [One R] [Mul R]

def matrixUnit (i j a b : I) : R :=
  if a = i then (if b = j then 1 else 0) else 0

/-- Left and right diagonal multiplication of a single matrix unit,
    before applying the chain rule. -/
theorem adjoint (d e : I → R) (unit : ∀ x : R, x*1 = x)
    (left : ∀ x : R, 0*x = 0) (right : ∀ x : R, x*0 = 0) (i j a b : I) :
    d a * matrixUnit i j a b * e b = (d i*e j) * matrixUnit i j a b := by
  unfold matrixUnit
  split
  · rename_i h
    split
    · rename_i k
      rw [h, k, unit, unit]
    · rw [right, left, right]
  · rw [right, left, right]

end Differential

namespace ConstantTerm

variable {F : Type} [Zero F] [Add F] [Mul F] [Neg F]

class Entry (F : Type) [Zero F] [Add F] [Mul F] [Neg F] : Prop where
  left (x : F) : 0*x = 0
  right (x : F) : x*0 = 0
  neutral (x : F) : x+0 = x
  opposite : -(0 : F) = 0
  undo (x y : F) : x + (-y) + y = x
  redo (x y : F) : x + y + (-y) = x

variable [Entry F]

/-- Row and column indices are read on [0,n). The cut is the first
    column of the upper right rectangle. -/
def blk (i : Nat) (x : Nat → Nat → F) (a b : Nat) :=
  if a < i then (if b < i then 0 else x a b) else 0

noncomputable def sum (f : Nat → F) : Nat → F
  | 0 => 0
  | n+1 => sum f n + f n

noncomputable def action (n i : Nat) (x : Nat → Nat → F) (v : Nat → F) (a : Nat) :=
  sum (fun k => blk i x a k * v k) n

theorem zeroSum (f : Nat → F) (h : ∀ k, f k = 0) : ∀ n, sum f n = 0
  | 0 => rfl
  | n+1 => by rw [sum, h n, Entry.neutral, zeroSum f h n]

omit [Add F] [Mul F] [Neg F] [Entry F] in
theorem outside {a i : Nat} (h : i ≤ a) (x : Nat → Nat → F) (b : Nat) :
    blk i x a b = 0 := ite_eq_right (Nat.not_lt.mpr h)

omit [Add F] [Mul F] [Neg F] [Entry F] in
theorem inside {b i : Nat} (h : b < i) (x : Nat → Nat → F) (a : Nat) :
    blk i x a b = 0 := by
  unfold blk
  rw [ite_eq_left h]
  split <;> rfl

/-- Entrywise matrix product. Each shared index misses one support. -/
theorem blk_mul (n i : Nat) (x y : Nat → Nat → F) (a b : Nat) :
    action n i x (fun k => blk i y k b) a = 0 := by
  apply zeroSum
  intro k
  change blk i x a k * blk i y k b = 0
  cases Nat.lt_or_ge k i with
  | inl l => rw [inside l, Entry.left]
  | inr r => rw [outside r, Entry.right]

noncomputable def uni (n i : Nat) (x : Nat → Nat → F) (v : Nat → F) (a : Nat) :=
  v a + action n i x v a

noncomputable def inverse (n i : Nat) (x : Nat → Nat → F) (v : Nat → F) (a : Nat) :=
  v a + -action n i x v a

theorem unchanged (n i : Nat) (x : Nat → Nat → F) (u v : Nat → F)
    (h : ∀ j, i ≤ j → u j = v j) (a : Nat) : action n i x u a = action n i x v a := by
  unfold action
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum, sum, ih]
    cases Nat.lt_or_ge n i with
    | inl l => rw [inside l, Entry.left, Entry.left]
    | inr r => rw [h _ r]

theorem tail_fixed (n i : Nat) (x : Nat → Nat → F) (v : Nat → F)
    (a : Nat) (h : i ≤ a) : action n i x v a = 0 :=
  zeroSum _ (fun j => by rw [outside h, Entry.left]) _

/-- Both orders of (I+B) and (I-B), tested on every vector and row. -/
theorem unipotent (n i : Nat) (x : Nat → Nat → F) (v : Nat → F) (a : Nat) :
    uni n i x (inverse n i x v) a = v a ∧ inverse n i x (uni n i x v) a = v a := by
  have sm (j : Nat) (hj : i ≤ j) : inverse n i x v j = v j := by
    rw [inverse, tail_fixed _ _ _ _ _ hj, Entry.opposite, Entry.neutral]
  have sp (j : Nat) (hj : i ≤ j) : uni n i x v j = v j := by
    rw [uni, tail_fixed _ _ _ _ _ hj, Entry.neutral]
  constructor
  · rw [uni, unchanged _ _ _ _ _ sm, inverse, Entry.undo]
  · rw [inverse, unchanged _ _ _ _ _ sp, uni, Entry.redo]

end ConstantTerm

namespace Arithmetic

theorem restore {x y : Nat} (h : y ≤ x) : x - y + y = x := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  rw [Nat.add_comm y]
  have sub : ∀ t, k+t-t = k := by
    intro t; induction t with
    | zero => rfl
    | succ t ih => exact (Nat.succ_sub_succ_eq_sub _ _).trans ih
  rw [sub]

/-- Recover both parts from the same structural division. -/
theorem core (x : Nat) {m : Nat} (h : 0 < m) : Nat.modCore x m = x % m := by
  have small : ∀ u, u < m → Nat.modCore u m = u := by
    intro u u_lt
    unfold Nat.modCore
    split
    · rw [Nat.modCore.go]
      split
      · exact False.elim (Nat.not_le_of_gt u_lt (by assumption))
      · rfl
    · contradiction
  cases x with
  | zero => exact small 0 h
  | succ x =>
    change Nat.modCore (x+1) m = if m ≤ x+1 then Nat.modCore (x+1) m else x+1
    split
    · rfl
    · exact small _ (Nat.lt_of_not_ge (by assumption))

theorem splitNat (x : Nat) {m : Nat} (h : 0 < m) : m*(x/m) + x%m = x := by
  have step : ∀ t u (e : u < t),
      m * Nat.div.go m h t u e + Nat.modCore.go m h t u e = u := by
    intro t; induction t with
    | zero => exact fun u e => False.elim (Nat.not_succ_le_zero _ e)
    | succ t ih =>
      intro u e
      rw [Nat.div.go, Nat.modCore.go]
      split
      · rename_i hu
        rw [Nat.mul_succ, Nat.add_right_comm, ih, restore hu]
      · exact Nat.zero_add _
  rw [← core x h]
  change m * Nat.div x m + Nat.modCore x m = x
  unfold Nat.div Nat.modCore
  split
  · exact step _ _ _
  · contradiction

theorem parts {x m r : Nat} (q : Nat) (hr : r < m) (e : m*q + r = x) :
    x/m = q ∧ x%m = r := by
  have hm := Nat.lt_of_le_of_lt (Nat.zero_le _) hr
  have gap {a b c d : Nat} (hc : c < m) (hab : a < b) : m*a+c ≠ m*b+d := by
    have low := Nat.add_lt_add_left hc (m*a)
    rw [← Nat.mul_succ] at low
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le low
      (Nat.le_trans (Nat.mul_le_mul_left m hab) (Nat.le_add_right _ _)))
  have he := (splitNat x hm).trans e.symm
  have hq : x/m = q := Nat.le_antisymm
    (Nat.le_of_not_gt fun h => gap hr h he.symm)
    (Nat.le_of_not_gt fun h => gap (Nat.mod_lt x hm) h he)
  rw [hq] at he
  exact ⟨hq, cancel _ he⟩

theorem small {x m : Nat} (h : x < m) : x % m = x :=
  (parts 0 h (Nat.zero_add _)).2

theorem unroll (x q : Nat) {m : Nat} (h : 0 < m) : (m*q+x)%m = x%m :=
  (parts (q+x/m) (Nat.mod_lt x h) (by rw [Nat.mul_add, Nat.add_assoc, splitNat x h])).2

theorem combine {m : Nat} (h : 0 < m) (x y : Nat) : (x+y)%m = (x%m+y)%m := by
  calc
    _ = (m*(x/m)+(x%m+y))%m := by rw [← Nat.add_assoc, splitNat x h]
    _ = _ := unroll _ _ h

theorem plus {m x y u v : Nat} (h : 0 < m) (p : x%m = y%m) (q : u%m = v%m) :
    (x+u)%m = (y+v)%m := by
  rw [combine h x, p, ← combine h y, Nat.add_comm y, combine h u, q,
    ← combine h v, Nat.add_comm]

theorem scale {m x y : Nat} (h : 0 < m) (t : Nat) (p : x%m = y%m) :
    (x*t)%m = (y*t)%m := by
  have lift (z : Nat) : (z*t)%m = (z%m*t)%m := by
    calc
      _ = (m*(z/m*t)+z%m*t)%m := by rw [← times, ← distribute, splitNat z h]
      _ = _ := unroll _ _ h
  rw [lift x, p, ← lift y]

theorem quotients (x : Nat) {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    x / a / b = x / (a*b) := by
  have t := Nat.add_lt_add_left (Nat.mod_lt x ha) (a * (x/a%b))
  rw [← Nat.mul_succ] at t
  exact (parts (x/a/b) (Nat.lt_of_lt_of_le t (Nat.mul_le_mul_left a (Nat.mod_lt _ hb)))
    (by rw [times, ← Nat.add_assoc, ← Nat.mul_add, splitNat _ hb, splitNat _ ha])).1.symm

end Arithmetic

namespace Delta
open Arithmetic

/-- Shift the series by one power of the indeterminate. -/
def shift (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => f k

noncomputable def delay (f : Nat → Nat) : Nat → Nat → Nat
  | 0 => f
  | m+1 => shift (delay f m)

noncomputable def encode (x : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => x^n * f n + encode x f n

theorem linear (x : Nat) (f g : Nat → Nat) : ∀ n,
    encode x (fun k => f k + g k) n = encode x f n + encode x g n
  | 0 => rfl
  | n+1 => by
    rw [encode, encode, encode, Nat.mul_add, linear, Nat.add_assoc,
      ← Nat.add_assoc (x^n*g n), Nat.add_comm (x^n*g n), Nat.add_assoc, Nat.add_assoc]

theorem timesX (x : Nat) (f : Nat → Nat) : ∀ n,
    encode x (shift f) (n+1) = encode x f n * x
  | 0 => (Nat.zero_mul x).symm
  | n+1 => by
    rw [encode, timesX, encode, distribute, Nat.pow_succ, times, times, Nat.mul_comm x]
    rfl

theorem delayed (x : Nat) (hx : 0 < x) (f : Nat → Nat) (n : Nat) : ∀ m,
    encode x (delay f m) n % x^n = (encode x f n * x^m) % x^n := by
  intro m; induction m with
  | zero => rw [Nat.pow_zero, Nat.mul_one]; rfl
  | succ m ih =>
    rw [Nat.pow_succ, ← times, ← scale (power hx _) x ih]
    cases n with
    | zero => rw [encode, encode, Nat.zero_mul]
    | succ k =>
      rw [delay, timesX, encode, distribute, times,
        Nat.mul_comm (delay f m k), ← times, ← Nat.pow_succ, unroll _ _ (power hx _)]

theorem unambiguous (x n : Nat) (f : Nat → Nat)
    (h : ∀ k, k < n → f k < x) : encode x f n < x^n := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    rw [encode, Nat.pow_succ]
    have low := Nat.add_lt_add_left (ih fun k hk => h k (Nat.lt_succ_of_lt hk)) (x^n*f n)
    rw [← Nat.mul_succ] at low
    exact Nat.lt_of_lt_of_le low (Nat.mul_le_mul_left _ (h n (Nat.lt_succ_self _)))

theorem horner (x : Nat) (f : Nat → Nat) : ∀ n,
    encode x f (n+1) = x*encode x (fun k => f (k+1)) n + f 0
  | 0 => by rw [encode, encode, encode, Nat.pow_zero, Nat.one_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
  | n+1 => by
    rw [encode, horner, encode, Nat.mul_add, Nat.pow_succ, Nat.mul_comm (x^n), times,
      Nat.add_assoc]

theorem slice (x n k : Nat) (f : Nat → Nat) (hk : k < n)
    (h : ∀ j, j < n → f j < x) : encode x f n / x^k % x = f k := by
  induction n generalizing k f with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hk)
  | succ n ih =>
    have hz := h 0 (Nat.zero_lt_succ _)
    have hx := Nat.lt_of_le_of_lt (Nat.zero_le _) hz
    have readout := parts _ hz (horner x f n).symm
    cases k with
    | zero =>
      have one (u : Nat) : u/1 = u :=
        (parts u (Nat.zero_lt_succ 0) (Nat.one_mul u)).1
      rw [Nat.pow_zero, one, readout.2]
    | succ k =>
      rw [Nat.pow_succ, Nat.mul_comm (x^k), ← quotients _ hx (power hx _), readout.1]
      exact ih k (fun j => f (j+1)) (Nat.le_of_succ_le_succ hk)
        (fun j hj => h _ (Nat.succ_le_succ hj))

end Delta

namespace Delta
open Arithmetic

/-- A signed coefficient is the false lane minus the true lane. -/
abbrev Series := Bool → Nat → Nat

def origin : Series := fun b k => if b then 0 else if k < 1 then 1 else 0

/-- Multiply by X^m - 1. The constant term exchanges signs. -/
noncomputable def factor (f : Series) (m : Nat) : Series :=
  fun b k => delay (f b) m k + f (!b) k

noncomputable def product (f : Series) : Nat → Series
  | 0 => f
  | m+1 => factor (product f m) (m+1)

/-- The coefficient of X^(p-1) after 24 passes is tau(p).
    (X^m - 1)^24 = (1 - X^m)^24. Larger factors cannot reach p-1. -/
noncomputable def passes (width : Nat) : Nat → Series
  | 0 => origin
  | r+1 => product (passes width r) width

def budget (r k : Nat) := 2^r * 3^k

theorem delayed_sum {f g : Nat → Nat} (h : ∀ k, f k ≤ g k + g k) (m k : Nat) :
    delay f m k ≤ delay g m k + delay g m k := by
  induction m generalizing k with
  | zero => exact h k
  | succ m ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k => exact ih k

theorem spare (r m k : Nat) :
    let a := delay (budget r) (m+1) k
    a + a + a ≤ delay (budget r) m k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      change budget r k + budget r k + budget r k ≤ budget r (k+1)
      unfold budget
      rw [Nat.pow_succ, ← times, Nat.mul_succ, Nat.mul_succ, Nat.mul_one]
      exact Nat.le_refl _
  | succ m ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k => exact ih k

/-- A geometric majorant pays for every shift in one pass. The unused
    amount is kept in the induction so the bound is independent of m. -/
theorem one_pass (f : Series) (r : Nat) (h : ∀ b k, f b k ≤ budget r k)
    (m : Nat) : ∀ b k, product f m b k + delay (budget r) m k ≤ budget r k + budget r k := by
  induction m with
  | zero => exact fun b k => Nat.add_le_add (h b k) (Nat.le_refl _)
  | succ m ih =>
    intro b k
    have prev (j : Nat) := Nat.le_trans (Nat.le_add_right _ _) (ih b j)
    have pay := Nat.le_trans (Nat.add_le_add (delayed_sum prev (m+1) k)
      (Nat.le_refl _)) (spare r m k)
    change delay (product f m b) (m+1) k + product f m (!b) k +
      delay (budget r) (m+1) k ≤ _
    rw [Nat.add_comm _ (product f m (!b) k), Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add (Nat.le_refl _) pay) (ih (!b) k)

theorem coefficient_bound (m r : Nat) : ∀ b k, passes m r b k ≤ budget r k := by
  induction r with
  | zero =>
    intro b k
    have h : 0 < budget 0 k := Nat.mul_pos (Nat.zero_lt_succ _) (power (Nat.zero_lt_succ _) _)
    change origin b k ≤ _
    unfold origin
    split
    · exact Nat.zero_le _
    · split
      · exact h
      · exact Nat.zero_le _
  | succ r ih =>
    intro b k
    have h := Nat.le_trans (Nat.le_add_right _ _) (one_pass _ r ih m b k)
    change _ ≤ 2^(r+1)*3^k
    rw [Nat.pow_succ, Nat.mul_succ, Nat.mul_one, distribute]
    exact h

theorem beyond (f : Nat → Nat) {m k : Nat} (h : k < m) : delay f m k = 0 := by
  induction m generalizing k with
  | zero => exact False.elim (Nat.not_succ_le_zero _ h)
  | succ m ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih (Nat.le_of_succ_le_succ h)

theorem local_factor (f : Series) {m k : Nat} (h : k < m) (b : Bool) :
    factor f m b k = f (!b) k := by
  rw [factor, beyond _ h, Nat.zero_add]

end Delta

namespace Delta

theorem delayed_eq {f g : Nat → Nat} {n : Nat}
    (h : ∀ j, j ≤ n → f j = g j) (m k : Nat) (hk : k ≤ n) :
    delay f m k = delay g m k := by
  induction m generalizing k with
  | zero => exact h k hk
  | succ m ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k (Nat.le_of_succ_le hk)

/-- Transport a signed initial segment across one extra Euler factor. -/
theorem one_more {f g : Series} {n w : Nat} (nw : n ≤ w)
    (s : Bool → Bool) (hs : ∀ b, s (!b) = !(s b))
    (h : ∀ b j, j ≤ n → f b j = g (s b) j) (b : Bool) (k : Nat) (hk : k ≤ n) :
    product f (w+1) b k = product g w (s (!b)) k := by
  have pass : ∀ m a j, j ≤ n → product f m a j = product g m (s a) j := by
    intro m; induction m with
    | zero => exact h
    | succ m ih =>
      intro a j hj
      rw [product, product, factor, factor, delayed_eq (ih a) _ _ hj, ih (!a) j hj, hs]
  rw [product, local_factor _ (Nat.lt_succ_of_le (Nat.le_trans hk nw)), pass w (!b) k hk]

theorem even_passes {n w : Nat} (nw : n ≤ w) (r : Nat) :
    ∀ b k, k ≤ n → passes (w+1) (2*r) b k = passes w (2*r) b k := by
  induction r with
  | zero => exact fun _ _ _ => rfl
  | succ r ih =>
    have step : ∀ b k, k ≤ n → passes (w+1) (2*r+1) b k = passes w (2*r+1) (!b) k :=
      one_more nw (fun a => a) (fun _ => rfl) ih
    intro b k hk
    rw [Nat.mul_succ]
    have endStep := one_more nw Bool.not (fun _ => rfl) step b k hk
    rw [Bool.not_not] at endStep
    exact endStep

/-- Truncating the infinite product at any width covering the index
    gives the very same two coefficients, before taking their difference. -/
theorem stable {n w : Nat} (hn : n ≤ 96) (hw : 96 ≤ w) (b : Bool) :
    passes w 24 b n = passes 96 24 b n := by
  induction hw with
  | refl => rfl
  | @step w hw ih => exact (even_passes (Nat.le_trans hn hw) 12 b n (Nat.le_refl _)).trans ih

end Delta

namespace Delta
open Arithmetic

/-- Only powers below n survive in the evaluation modulo x^n. -/
def Represents (x n : Nat) (f : Series) (u : Nat) : Prop :=
  encode x (f false) n % x^n = (encode x (f true) n + u) % x^n

theorem flip_sign (m : Nat) (hm : 0 < m) (p q u a : Nat) (ha : 0 < a)
    (h : p % m = (q + u) % m) :
    (p*a + q) % m = (q*a + p + u*(a-1)) % m := by
  have move : (q+u)*a + q = q*a + (q+u) + u*(a-1) := by
    have e : u*(a-1) + u = u*a := by
      rw [← Nat.mul_succ]
      exact congrArg (u * ·) (restore ha)
    rw [distribute, ← e, Nat.add_assoc, Nat.add_assoc (q*a),
      Nat.add_comm (u*(a-1)+u), Nat.add_assoc q, Nat.add_comm (u*(a-1))]
  exact (plus hm (scale hm a h) (Eq.refl (q%m))).trans
    ((congrArg (· % m) move).trans
      (plus hm (plus hm (Eq.refl (q*a%m)) h.symm) (Eq.refl (u*(a-1)%m))))

theorem advance {x n : Nat} (hx : 0 < x) {f : Series} {u : Nat}
    (h : Represents x n f u) (k : Nat) :
    Represents x n (factor f k) (u*(x^k-1)) := by
  have hm := power hx n
  have process (b : Bool) : encode x (factor f k b) n % x^n =
      (encode x (f b) n*x^k + encode x (f (!b)) n) % x^n := by
    unfold factor
    rw [linear]
    exact plus hm (delayed x hx (f b) n k) rfl
  exact (process false).trans
    ((flip_sign _ hm _ _ _ _ (power hx k) h).trans (plus hm (process true).symm rfl))

/-- The arithmetic evaluation is split into short rows to keep reduction shallow. -/
noncomputable def row (x m start : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => (row x m start n * (x^(start+n+1)-1)) % m

noncomputable def rows (x m : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => (rows x m n * row x m (8*n) 8) % m

theorem transport {x n : Nat} (hx : 0 < x) {f : Series} {u v : Nat}
    (h : Represents x n f u) (e : u % x^n = v % x^n) : Represents x n f v :=
  Eq.trans h (plus (power hx n) rfl e)

theorem reduceProd {x n : Nat} (hx : 0 < x) (u v : Nat) :
    (u*(v%x^n)) % x^n = (u*v) % x^n := by
  rw [Nat.mul_comm u, Nat.mul_comm u v]
  exact scale (power hx n) u (small (Nat.mod_lt v (power hx n)))

theorem one_row {x n : Nat} (hx : 0 < x) (f : Series) (s u : Nat)
    (h : Represents x n (product f s) u) : ∀ i,
    Represents x n (product f (s+i)) (u*row x (x^n) s i)
  | 0 => by rw [row, Nat.mul_one]; exact h
  | i+1 => by
    rw [← Nat.add_assoc s i 1, product, row]
    apply transport hx (advance hx (one_row hx f s u h i) _)
    rw [times, reduceProd hx]

theorem all_rows {x n : Nat} (hx : 0 < x) (f : Series) (u : Nat)
    (h : Represents x n f u) : ∀ i,
    Represents x n (product f (8*i)) (u*rows x (x^n) i)
  | 0 => by rw [rows, Nat.mul_one]; exact h
  | i+1 => by
    rw [Nat.mul_succ, rows]
    apply transport hx (one_row hx f (8*i) _ (all_rows hx f u h i) 8)
    rw [times u, reduceProd hx]

theorem start (x n : Nat) : Represents x (n+1) origin 1 := by
  have zeros : ∀ i, encode x (origin true) i = 0 := by
    intro i; induction i with
    | zero => rfl
    | succ i ih =>
      rw [encode, ih]
      exact Nat.add_zero _
  have one : encode x (origin false) (n+1) = 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have e : origin false (n+1) = 0 := by
        change (if n+1 < 1 then 1 else 0 : Nat) = 0
        exact ite_eq_right (fun h => Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h))
      rw [encode, e, Nat.mul_zero, Nat.zero_add, ih]
  rw [Represents, zeros, one]

theorem evaluated (x : Nat) (hx : 0 < x) (i n : Nat) : ∀ r,
    Represents x (n+1) (passes (8*i) r) (rows x (x^(n+1)) i ^ r)
  | 0 => start x n
  | r+1 => all_rows hx _ _ (evaluated x hx i n r) i

end Delta

namespace Delta
open Arithmetic

theorem strip {m a b c : Nat} (hm : 0 < m) (h : (a+b)%m = (a+c)%m) : b%m = c%m := by
  let t := m - a%m
  have shiftBy (z : Nat) : (t+(a+z))%m = z%m := by
    rw [← Nat.add_assoc, Nat.add_comm t, Nat.add_assoc, combine hm a, ← Nat.add_assoc, Nat.add_comm _ t,
      restore (Nat.le_of_lt (Nat.mod_lt a hm))]
    have e := unroll z 1 hm
    rw [Nat.mul_one] at e
    exact e
  exact (shiftBy b).symm.trans ((plus hm (Eq.refl (t%m)) h).trans (shiftBy c))

theorem sameLow {x n : Nat} (f g : Nat → Nat) (h : ∀ k, k < n → f k = g k) :
    encode x f n = encode x g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [encode, encode, h n (Nat.lt_succ_self _), ih (fun k hk => h k (Nat.lt_succ_of_lt hk))]

def base : Nat := 2^180
def offset : Nat := 2^179

noncomputable def balanced (k : Nat) :=
  passes 96 24 false k + offset - passes 96 24 true k

theorem safe (b : Bool) {k : Nat} (h : k < 97) : passes 96 24 b k < offset := by
  have lift := Nat.mul_le_mul_left (2^24) (Nat.pow_le_pow_right (Nat.zero_lt_succ 2)
    (show k ≤ 96 from Nat.le_of_lt_succ h))
  exact Nat.lt_of_le_of_lt (Nat.le_trans (coefficient_bound _ _ _ _) lift)
    (of_decide_eq_true rfl)

theorem fits (k : Nat) (hk : k < 97) : balanced k < base :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_lt_of_le
    (Nat.add_lt_add_right (safe false hk) offset) (Nat.le_refl (offset+offset)))

theorem unbias {k : Nat} (hk : k < 97) :
    passes 96 24 true k + balanced k = passes 96 24 false k + offset :=
  (Nat.add_comm _ _).trans (restore (Nat.le_trans (Nat.le_of_lt (safe true hk))
    (Nat.le_add_left _ _)))

/-- A single evaluation at base 2^180, with a bias in every digit. -/
noncomputable def sample : Nat :=
  (rows base (base^97) 12 ^ 24 + encode base (fun _ => offset) 97) % base^97

theorem compensate {x n : Nat} (hx : 0 < x) (f : Series) (u off : Nat) (a : Nat → Nat)
    (rep : Represents x n f u) (ha : ∀ k, k < n → a k < x)
    (hs : ∀ k, k < n → f true k + a k = f false k + off) :
    encode x a n = (u + encode x (fun _ => off) n) % x^n := by
  have hm := power hx n
  have e : encode x (fun k => f true k + a k) n =
      encode x (fun k => f false k + off) n := sameLow _ _ hs
  rw [linear, linear (g := fun _ => off)] at e
  unfold Represents at rep
  have t := plus hm rep (Eq.refl (encode x (fun _ => off) n % x^n))
  rw [Nat.add_assoc] at t
  have w := strip hm ((congrArg (· % x^n) e).trans t)
  rw [small (unambiguous _ _ _ ha)] at w
  exact w

theorem packed : encode base balanced 97 = sample :=
  compensate (x := base) (power (Nat.zero_lt_succ _) _) (passes 96 24) _ offset balanced
    (evaluated base (power (Nat.zero_lt_succ _) _) 12 96 24) fits (fun _ h => unbias h)

noncomputable def digit (u k : Nat) := u / base^k % base

theorem coefficient {k w : Nat} (hk : k < 97) (hw : 96 ≤ w) :
    passes w 24 false k + offset = passes w 24 true k + digit sample k := by
  rw [stable (Nat.le_of_lt_succ hk) hw, stable (Nat.le_of_lt_succ hk) hw,
    digit, ← packed, slice _ _ _ _ hk fits]
  exact (unbias hk).symm

end Delta

namespace Delta
def magnitude (a b : Nat) := (a-b)+(b-a)
def diameter (p : Nat) := 4 * p^11
noncomputable def test (u k : Nat) : Bool :=
  let t := magnitude (digit u k) offset
  Nat.blt (t*t) (diameter (k+1))
noncomputable def scan (u : Nat) : Nat → Bool
  | 0 => true
  | k+1 => test u k && scan u k
theorem actual : scan sample 97 = true := rfl

theorem lookup (u n k : Nat) (h : scan u n = true) (hk : k < n) :
    test u k = true := by
  induction n with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hk)
  | succ n ih =>
    rw [scan] at h
    cases t : test u n with
    | false => rw [t] at h; contradiction
    | true =>
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
      | inl he => exact he.symm ▸ t
      | inr hlt => rw [t] at h; exact ih h hlt

theorem signed {a b c d : Nat} (h : a+d=b+c) : a-b = c-d := by
  have drop (x y z : Nat) : (x+z)-(y+z) = x-y := by
    induction z with
    | zero => rfl
    | succ z ih => exact (Nat.succ_sub_succ_eq_sub _ _).trans ih
  rw [← drop a b d, h, Nat.add_comm b c, Nat.add_comm b d, drop]

noncomputable def tauAbs (w k : Nat) :=
  magnitude (passes w 24 false k) (passes w 24 true k)

/-- Includes every prime through 97. No primality test is needed:
    the strict comparison holds on the whole initial segment. -/
theorem elliptic {k w : Nat} (hk : k < 97) (hw : 96 ≤ w) :
    tauAbs w k * tauAbs w k < diameter (k+1) := by
  have h := coefficient hk hw
  have e : tauAbs w k = magnitude (digit sample k) offset := by
    unfold tauAbs magnitude
    rw [signed h, signed h.symm]
  rw [e]
  exact Nat.le_of_ble_eq_true (lookup sample 97 k actual hk)

theorem one_word {k w : Nat} (hk : k < 29) (hw : 96 ≤ w) :
    tauAbs w k * tauAbs w k < 2^56 := by
  have g : k < 97 := Nat.lt_trans hk (of_decide_eq_true rfl)
  have d : diameter (k+1) ≤ diameter 29 :=
    Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hk 11)
  exact Nat.lt_trans (elliptic g hw) (Nat.lt_of_le_of_lt d (of_decide_eq_true rfl))

/-- The two columns are literal base-2^64 words. This also covers
    31 through 97, without assuming that either product fits one word. -/
def Rebuilt (x hi lo : Nat) : Prop :=
  hi < 2^64 ∧ lo < 2^64 ∧ (2^64)*hi + lo = x

theorem split_product (n : Nat) (h : n < 2^128) :
    Rebuilt n (n/2^64) (n%2^64) := by
  have hp : 0 < 2^64 := of_decide_eq_true rfl
  have e := Arithmetic.splitNat n hp
  have hi : n/2^64 < 2^64 := by
    apply Nat.lt_of_not_ge
    intro low
    have le := Nat.le_trans (Nat.mul_le_mul_left (2^64) low)
      (Nat.le_add_right _ (n%2^64))
    rw [e] at le
    exact Nat.not_le_of_gt h le
  exact ⟨hi, Nat.mod_lt n hp, e⟩

theorem comparison {k w : Nat} (hk : k < 97) (hw : 96 ≤ w) :
    let a := tauAbs w k * tauAbs w k
    let d := diameter (k+1)
    Rebuilt a (a/2^64) (a%2^64) ∧ Rebuilt d (d/2^64) (d%2^64) ∧ a < d := by
  have h := elliptic hk hw
  have bound : diameter (k+1) < 2^128 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hk 11))
      (of_decide_eq_true rfl)
  exact ⟨split_product _ (Nat.lt_trans h bound), split_product _ bound, h⟩

end Delta

namespace Delta
variable {F : Type} [Zero F] [Add F] [Neg F] [Mul F]

/-- Real-coordinate interface. Only positive *integer* square roots
    are requested. There is no analytic input about modular forms. -/
structure Line (F : Type) [Zero F] [Add F] [Neg F] [Mul F] where
  cast : Nat → F
  castAdd : ∀ a b, cast (a+b) = cast a + cast b
  castMul : ∀ a b, cast (a*b) = cast a * cast b
  nonzero : ∀ n, 0 < n → cast n ≠ 0
  half : ∀ a : F, ∃ b : F, b+b = a
  radical : ∀ n, 0 < n → ∃ b : F, b*b = cast n
  twice : ∀ a b : F, a+a = b+b → a=b
  assoc : ∀ a b c : F, a+b+c = a+(b+c)
  swap : ∀ a b : F, a+b = b+a
  drop : ∀ a b : F, a+b+(-b) = a
  cancel : ∀ a : F, a+(-a) = 0
  commute : ∀ a b : F, a*b = b*a
  distribute : ∀ a b c : F, (a+b)*c = a*c+b*c
  neg : ∀ a b : F, (-a)*(-b) = a*b
  zero : (0 : F)*0 = 0

variable (L : Line F)

noncomputable def trace (w k : Nat) :=
  L.cast (passes w 24 false k) + -L.cast (passes w 24 true k)

theorem signed_square (a b : Nat) :
    (L.cast a + -L.cast b)*(L.cast a + -L.cast b) = L.cast (magnitude a b * magnitude a b) := by
  have sub (x y : Nat) (h : y ≤ x) : L.cast x + -L.cast y = L.cast (x-y) := by
    have e := congrArg L.cast (Arithmetic.restore h)
    rw [L.castAdd] at e
    rw [← e, L.drop]
  have zero {x y : Nat} (h : x ≤ y) : x - y = 0 := by
    obtain ⟨k, hk⟩ := Nat.le.dest h
    rw [← hk]
    clear hk h
    have z (m : Nat) : 0 - m = 0 := by
      induction m with
      | zero => rfl
      | succ m ih => exact congrArg Nat.pred ih
    induction x with
    | zero => rw [Nat.zero_add]; exact z k
    | succ x ih => rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub]; exact ih
  unfold magnitude
  rw [L.castMul]
  cases Nat.lt_or_ge a b with
  | inl l =>
    have h := Nat.le_of_lt l
    have e := congrArg L.cast (Arithmetic.restore h)
    rw [Nat.add_comm, L.castAdd] at e
    have f : L.cast a + -L.cast b = -L.cast (b-a) := by
      rw [← e]
      have r : ∀ x y : F, x + -(x+y) = -y := by
        intro x y
        calc
          _ = (x+y + -(x+y)) + -y := by
            rw [L.assoc x, L.swap y, ← L.assoc x, L.drop]
          _ = -y := by
            rw [L.cancel]
            have id0 (z : F) : z+0=z := by
              rw [← L.cancel z, ← L.assoc, L.drop]
            rw [L.swap, id0]
      exact r _ _
    rw [zero h, Nat.zero_add, f, L.neg]
  | inr h => rw [zero h, Nat.add_zero, sub a b h]

def double (a : F) := a+a

include L in
theorem doubles (a b : F) : double (a+b) = double a + double b := by
  unfold double
  rw [L.assoc, ← L.assoc b, L.swap b a, L.assoc a b, L.assoc a a]

include L in
theorem four_square (a : F) : double a * double a = double (double (a*a)) := by
  unfold double
  rw [L.distribute, L.commute a, L.distribute]

def Root (t m x y : F) := x*x + m = y*y + t*x ∧ x*y + y*x = t*y

include L in
theorem coordinate (x y t m : F) (ht : x+x = t) (hn : x*x+y*y = m) : Root t m x y := by
  unfold Root
  rw [← ht, ← hn, L.distribute, L.distribute, L.commute y x, ← L.assoc, L.swap (y*y)]
  exact ⟨rfl,rfl⟩

/-- t is the signed trace. The two real-coordinate roots have opposite,
    distinct imaginary parts, and squared norm m. -/
theorem roots_of_gap (t m : F) (gap : Nat) (pos : 0 < gap)
    (e : t*t + L.cast gap = double (double m)) :
    ∃ x y : F, y ≠ -y ∧ x+x = t ∧ x*x+y*y = m ∧ Root t m x y ∧ Root t m x (-y) := by
  obtain ⟨z,hz⟩ := L.radical gap pos
  obtain ⟨x,hx⟩ := L.half t
  obtain ⟨y,hy⟩ := L.half z
  have ne : y ≠ -y := by
    intro he
    have ez : z = 0 := hy.symm.trans ((congrArg (y + ·) he).trans (L.cancel y))
    rw [ez, L.zero] at hz
    exact L.nonzero gap pos hz.symm
  have norm : x*x + y*y = m := by
    apply L.twice
    apply L.twice
    change double (double (x*x+y*y)) = _
    rw [doubles L, doubles L, ← four_square L, ← four_square L]
    change (x+x)*(x+x)+(y+y)*(y+y) = _
    rw [hx, hy, hz, e]
    rfl
  exact ⟨x,y,ne,hx,norm,coordinate L _ _ _ _ hx norm,
    coordinate L _ _ _ _ hx (by rw [L.neg,norm])⟩

theorem conjugate_roots {w k : Nat} (hw : 96 ≤ w) (hk : k < 97) :
    let t := trace L w k
    let m := L.cast ((k+1)^11)
    ∃ x y : F, y ≠ -y ∧ x+x = t ∧ x*x+y*y = m ∧ Root t m x y ∧ Root t m x (-y) := by
  have h := elliptic hk hw
  obtain ⟨r,hr⟩ := Nat.le.dest h
  apply roots_of_gap L _ _ (r+1) (Nat.zero_lt_succ _)
  have rearrange : tauAbs w k * tauAbs w k + (r+1) = diameter (k+1) := by
    rw [← hr, Nat.succ_add]
    rfl
  unfold trace
  rw [signed_square L, ← L.castAdd]
  have four (z : Nat) : L.cast (4*z) = double (double (L.cast z)) := by
    change L.cast ((1+1+(1+1))*z) = _
    rw [Arithmetic.distribute, Arithmetic.distribute, Nat.one_mul, L.castAdd, L.castAdd]
    rfl
  exact (congrArg L.cast rearrange).trans (four _)

end Delta

namespace Evidence
open Delta Arithmetic

/-- 0 keeps the previous observation. 1 checks a constant of given rank.
    2 compares a small local polynomial. 3 compares two supplied word
    pairs, most significant limb first. Every other tag rejects. -/
def update (s tag a b c d : UInt64) : UInt64 :=
  if s < 2 then
    if tag < 1 then s
    else if tag < 2 then
      if a < 1 then 2 else if a < 2 then (if b < 1 then 2 else 1) else 2
    else if tag < 3 then
      if a < 2 then 2 else if a < 30 then
        if b < 268435456 then
          let q := a*a
          let r := q*q
          let t := r*r*q*a
          let u := t+t
          if b*b < u+u then 1 else 2
        else 2
      else 2
    else if tag < 4 then
      if a < c then 1 else if c < a then 2 else if b < d then 1 else 2
    else 2
  else 2

def rankCode (n v : Nat) : Nat :=
  if n < 1 then 2 else if n < 2 then (if v < 1 then 2 else 1) else 2

def smallCode (a b : Nat) : Nat :=
  if a < 2 then 2 else if a < 30 then
    if b < 268435456 then (if b*b < diameter a then 1 else 2) else 2
  else 2

def pairCode (a b c d : Nat) : Nat :=
  if a < c then 1 else if c < a then 2 else if b < d then 1 else 2

def decision (tag a b c d : Nat) : Nat :=
  if tag < 2 then rankCode a b
  else if tag < 3 then smallCode a b else if tag < 4 then pairCode a b c d else 2

def observe (tag a b c d : Nat) : Nat :=
  if tag < 1 then 0 else decision tag a b c d

/-- The arithmetic view of the single scalar update. -/
theorem scalar (s tag a b c d : UInt64) : update s tag a b c d =
    if s < 2 then
      if tag < 1 then s
      else if tag < 2 then
        if a < 1 then 2 else if a < 2 then (if b < 1 then 2 else 1) else 2
      else if tag < 3 then
        if a < 2 then 2 else if a < 30 then
          if b < 268435456 then
            let t := a*a*(a*a)*(a*a*(a*a))*(a*a)*a
            let u := t+t
            if b*b < u+u then 1 else 2
          else 2
        else 2
      else if tag < 4 then
        if a < c then 1 else if c < a then 2 else if b < d then 1 else 2
      else 2
    else 2 := rfl

theorem readBranch (x y a b : UInt64) :
    (if x < y then a else b).toNat = if x.toNat < y.toNat then a.toNat else b.toNat := by
  cases UInt64.decLt x y with
  | isTrue h => rw [ite_eq_left h, ite_eq_left (UInt64.lt_iff_toNat_lt.mp h)]
  | isFalse h => rw [ite_eq_right h, ite_eq_right (fun k => h (UInt64.lt_iff_toNat_lt.mpr k))]

def modulus : Nat := 2^64

theorem basic (x : UInt64) : x.toNat = x.toNat % modulus :=
  (small x.toNat_lt).symm

theorem multiply {a b : UInt64} {x y : Nat} (ha : a.toNat = x % modulus)
    (hb : b.toNat = y % modulus) : (a*b).toNat = x*y % modulus := by
  have hp : 0 < modulus := of_decide_eq_true rfl
  rw [UInt64.toNat_mul, ha, hb]
  change ((x%modulus)*(y%modulus)) % modulus = _
  rw [scale hp _ (small (Nat.mod_lt x hp)), Nat.mul_comm x, Nat.mul_comm x,
    scale hp _ (small (Nat.mod_lt y hp)), Nat.mul_comm y]

theorem doubling {a : UInt64} {x : Nat} (h : a.toNat = x % modulus) :
    (a+a).toNat = (x+x) % modulus := by
  have hp : 0 < modulus := of_decide_eq_true rfl
  have e : a.toNat % modulus = x % modulus := (basic _).symm.trans h
  rw [UInt64.toNat_add]
  exact plus hp e e

theorem eleven (a : UInt64) (ha : a.toNat < 30) :
    let t := a*a*(a*a)*(a*a*(a*a))*(a*a)*a
    let u := t+t
    (u+u).toNat = diameter a.toNat := by
  have two := multiply (basic a) (basic a)
  have four := multiply two two
  have rearrange (x : Nat) : x*x*(x*x)*(x*x*(x*x))*(x*x)*x = x^11 := by
    repeat rw [← times]
    change _ = 1*x*x*x*x*x*x*x*x*x*x*x
    rw [Nat.one_mul]
  have raw := multiply (multiply (multiply four four) two) (basic a)
  rw [rearrange] at raw
  have fit : diameter a.toNat < modulus :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4
      (Nat.pow_le_pow_left (Nat.le_of_lt_succ ha) 11)) (of_decide_eq_true rfl)
  have combine (v : Nat) : v+v+(v+v) = 4*v := by
    rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, Nat.mul_one, Nat.add_assoc (v+v)]
  have out := doubling (doubling raw)
  rw [combine] at out
  exact out.trans (small fit)

theorem square (b : UInt64) (hb : b.toNat < 268435456) :
    (b*b).toNat = b.toNat*b.toNat := by
  have fit : b.toNat*b.toNat < modulus := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul (Nat.le_of_lt hb) (Nat.le_of_lt hb)) (of_decide_eq_true rfl)
  exact (multiply (basic b) (basic b)).trans (small fit)

end Evidence

namespace Evidence

def peak (s e : Nat) : Nat := if s < e then e else s
def decode (s : Nat) : Nat := if s < 2 then s else 2

theorem bounded (tag a b c d : Nat) :
    1 ≤ decision tag a b c d ∧ decision tag a b c d ≤ 2 := by
  let ok (z : Nat) := 1 ≤ z ∧ z ≤ 2
  have one : ok 1 := ⟨Nat.le_refl _, Nat.le_succ _⟩
  have two : ok 2 := ⟨Nat.le_succ _, Nat.le_refl _⟩
  have branch {p : Prop} [Decidable p] {x y : Nat} (hx : ok x) (hy : ok y) :
      ok (if p then x else y) := by
    split
    · exact hx
    · exact hy
  change ok (decision tag a b c d)
  unfold decision rankCode smallCode pairCode
  repeat' first | exact one | exact two | apply branch

theorem branches {a b x y : UInt64} {u v : Nat}
    (l : a.toNat < b.toNat → x.toNat = u) (r : ¬a.toNat < b.toNat → y.toNat = v) :
    (if a < b then x else y).toNat = if a.toNat < b.toNat then u else v := by
  rw [readBranch]
  split
  · exact l (by assumption)
  · exact r (by assumption)

theorem inspect (s tag a b c d : UInt64) :
    (update s tag a b c d).toNat =
    if s.toNat < 2 then
      (if tag.toNat < 1 then s.toNat else decision tag.toNat a.toNat b.toNat c.toNat d.toNat)
    else 2 := by
  rw [scalar]
  apply branches
  · intro _
    apply branches
    · exact fun _ => rfl
    · intro _
      unfold decision
      apply branches
      · intro _
        unfold rankCode
        repeat' first | rfl | intro _ | apply branches
      · intro _
        apply branches
        · intro _
          unfold smallCode
          apply branches
          · exact fun _ => rfl
          · intro _
            apply branches
            · intro ha
              apply branches
              · intro hb
                have e := eleven a ha
                have q := square b hb
                dsimp only at e ⊢
                rw [readBranch, q, e]
                rfl
              · exact fun _ => rfl
            · exact fun _ => rfl
        · intro _
          unfold pairCode
          repeat' first | rfl | intro _ | apply branches
  · exact fun _ => rfl

theorem clipped (s : Nat) : decode s ≤ 2 := by
  unfold decode; split
  · exact Nat.le_of_lt (by assumption)
  · exact Nat.le_refl _

theorem idle (x : Nat) : peak x 0 = x :=
  ite_eq_right (Nat.not_lt.mpr (Nat.zero_le x))

theorem reading (s tag a b c d : UInt64) :
    (update s tag a b c d).toNat =
      peak (decode s.toNat) (observe tag.toNat a.toNat b.toNat c.toNat d.toNat) := by
  rw [inspect]
  change _ = peak (decode s.toNat)
    (if tag.toNat < 1 then 0 else decision tag.toNat a.toNat b.toNat c.toNat d.toNat)
  have bound := bounded tag.toNat a.toNat b.toNat c.toNat d.toNat
  cases Nat.decLt tag.toNat 1 with
  | isTrue h =>
    rw [ite_eq_left h, ite_eq_left h, idle]
    rfl
  | isFalse h =>
    rw [ite_eq_right h, ite_eq_right h, decode]
    cases Nat.decLt s.toNat 2 with
    | isTrue ok =>
      rw [ite_eq_left ok, ite_eq_left ok, peak]
      cases Nat.lt_or_ge s.toNat (decision tag.toNat a.toNat b.toNat c.toNat d.toNat) with
      | inl l => rw [ite_eq_left l]
      | inr r =>
        rw [ite_eq_right (Nat.not_lt.mpr r)]
        exact Nat.le_antisymm r (Nat.le_trans (Nat.le_of_lt_succ ok) bound.1)
    | isFalse no =>
      rw [ite_eq_right no, ite_eq_right no, peak, ite_eq_right (Nat.not_lt.mpr bound.2)]

end Evidence

namespace Evidence

theorem upper (a b k : Nat) : peak a b ≤ k ↔ a ≤ k ∧ b ≤ k := by
  unfold peak
  cases Nat.lt_or_ge a b with
  | inl h =>
    rw [ite_eq_left h]
    exact ⟨fun p => ⟨Nat.le_trans (Nat.le_of_lt h) p, p⟩, fun p => p.2⟩
  | inr h =>
    rw [ite_eq_right (Nat.not_lt.mpr h)]
    exact ⟨fun p => ⟨p, Nat.le_trans h p⟩, fun p => p.1⟩

noncomputable def history (s : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => s
  | n+1 => peak (history s f n) (f n)

/-- At every time the displayed score is the least upper bound of
    the seed and the observations already read. -/
theorem ceiling (s : Nat) (f : Nat → Nat) (n k : Nat) :
    history s f n ≤ k ↔ s ≤ k ∧ ∀ i, i < n → f i ≤ k := by
  induction n with
  | zero =>
    exact ⟨fun e => ⟨e, fun i h => False.elim (Nat.not_succ_le_zero _ h)⟩, fun e => e.1⟩
  | succ n ih =>
    rw [history]
    apply Iff.trans (upper _ _ _)
    constructor
    · intro h
      have prev := ih.mp h.1
      refine ⟨prev.1, fun i hi => ?_⟩
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
      | inl he => exact he.symm ▸ h.2
      | inr lt => exact prev.2 _ lt
    · intro h
      exact ⟨ih.mpr ⟨h.1, fun i hi => h.2 i (Nat.lt_succ_of_lt hi)⟩, h.2 n (Nat.lt_succ_self _)⟩

structure Record where
  tag : UInt64
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64

noncomputable def score (r : Record) :=
  observe r.tag.toNat r.a.toNat r.b.toNat r.c.toNat r.d.toNat

theorem admissible (r : Record) : score r ≤ 2 := by
  change (if r.tag.toNat < 1 then 0
    else decision r.tag.toNat r.a.toNat r.b.toNat r.c.toNat r.d.toNat) ≤ 2
  split
  · exact Nat.zero_le _
  · exact (bounded ..).2

noncomputable def run (s : UInt64) (f : Nat → Record) : Nat → UInt64
  | 0 => if s < 2 then s else 2
  | n+1 => update (run s f n) (f n).tag (f n).a (f n).b (f n).c (f n).d

theorem fixed {a : Nat} (h : a ≤ 2) : decode a = a := by
  unfold decode
  cases Nat.eq_or_lt_of_le h with
  | inl e => rw [e]; rfl
  | inr l => rw [ite_eq_left l]

/-- Every input word is allowed. At time zero invalid seeds already
    display rejection. The history bound justifies reuse of each output. -/
theorem faithful (s : UInt64) (f : Nat → Record) (n : Nat) :
    (run s f n).toNat = history (decode s.toNat) (fun i => score (f i)) n := by
  induction n with
  | zero => rw [run, readBranch]; rfl
  | succ n ih =>
    have h := (ceiling (decode s.toNat) (fun i => score (f i)) n 2).mpr
      ⟨clipped _, fun i _ => admissible (f i)⟩
    rw [run, reading, ih, fixed h]
    rfl

theorem audit (s : UInt64) (f : Nat → Record) (n k : Nat) :
    (run s f n).toNat ≤ k ↔
      decode s.toNat ≤ k ∧ ∀ i, i < n → score (f i) ≤ k := by
  rw [faithful]
  exact ceiling _ _ _ _

theorem accepted (s : UInt64) (f : Nat → Record) (n : Nat) :
    (run s f n).toNat = 1 ↔
      (decode s.toNat ≤ 1 ∧ ∀ i, i < n → score (f i) ≤ 1) ∧
        ¬(decode s.toNat ≤ 0 ∧ ∀ i, i < n → score (f i) ≤ 0) := by
  constructor
  · intro h
    exact ⟨(audit s f n 1).mp (Nat.le_of_eq h), fun low =>
      Nat.not_succ_le_zero 0 (Nat.le_trans (Nat.le_of_eq h.symm) ((audit s f n 0).mpr low))⟩
  · intro h
    exact Nat.le_antisymm ((audit _ _ _ _).mpr h.1)
      (Nat.lt_of_not_ge fun l => h.2 ((audit _ _ _ _).mp l))

theorem irreversible (s : UInt64) (f : Nat → Record) (i n : Nat)
    (hi : i < n) (h : score (f i) = 2) : (run s f n).toNat = 2 := by
  have a := (audit s f n 2).mpr ⟨clipped _, fun j _ => admissible (f j)⟩
  have b := ((audit s f n _).mp (Nat.le_refl _)).2 i hi
  rw [h] at b
  exact Nat.le_antisymm a b

end Evidence

namespace Evidence
open Delta

theorem wide_order {a b c d : Nat} (hb : b < modulus) (hd : d < modulus) :
    pairCode a b c d = 1 ↔ modulus*a+b < modulus*c+d := by
  have gap {i j u v : Nat} (hu : u < modulus) (hij : i < j) : modulus*i+u < modulus*j+v := by
    have low := Nat.add_lt_add_left hu (modulus*i)
    rw [← Nat.mul_succ] at low
    exact Nat.lt_of_lt_of_le low (Nat.le_trans (Nat.mul_le_mul_left _ hij) (Nat.le_add_right _ _))
  unfold pairCode
  cases Nat.lt_or_ge a c with
  | inl l => rw [ite_eq_left l]; exact ⟨fun _ => gap hb l, fun _ => rfl⟩
  | inr r =>
    rw [ite_eq_right (Nat.not_lt.mpr r)]
    cases Nat.eq_or_lt_of_le r with
    | inr h =>
      rw [ite_eq_left h]
      exact ⟨fun h => by contradiction, fun h' => False.elim (Nat.not_le_of_gt h' (Nat.le_of_lt (gap hd h)))⟩
    | inl he =>
      rw [he, ite_eq_right (Nat.lt_irrefl _)]
      cases Nat.lt_or_ge b d with
      | inl h => rw [ite_eq_left h]; exact ⟨fun _ => Nat.add_lt_add_left h _, fun _ => rfl⟩
      | inr h =>
        rw [ite_eq_right (Nat.not_lt.mpr h)]
        exact ⟨fun h => by contradiction, fun l => False.elim (Nat.not_lt.mpr h (Nat.lt_of_add_lt_add_left l))⟩

theorem small_order (a b : Nat) :
    smallCode a b = 1 ↔ 2 ≤ a ∧ a < 30 ∧ b < 268435456 ∧ b*b < diameter a := by
  unfold smallCode
  constructor
  · intro h
    split at h
    · contradiction
    · rename_i lo
      split at h
      · rename_i hi
        split at h
        · rename_i hb
          split at h
          · exact ⟨Nat.le_of_not_gt lo, hi, hb, by assumption⟩
          · contradiction
        · contradiction
      · contradiction
  · intro h
    rw [ite_eq_right (Nat.not_lt.mpr h.1), ite_eq_left h.2.1, ite_eq_left h.2.2.1,
      ite_eq_left h.2.2.2]

theorem narrow {k w : Nat} (h : k < 29) (hw : 96 ≤ w) : tauAbs w k < 268435456 := by
  apply Nat.lt_of_not_ge
  intro l
  exact Nat.not_le_of_gt (one_word h hw) (show 268435456 * 268435456 ≤ tauAbs w k * tauAbs w k from Nat.mul_le_mul l l)

noncomputable def twoWords {x y : Nat} (h : Rebuilt x (x/2^64) (x%2^64))
    (g : Rebuilt y (y/2^64) (y%2^64)) : Record :=
  ⟨3, .ofNatLT _ h.1, .ofNatLT _ h.2.1, .ofNatLT _ g.1, .ofNatLT _ g.2.1⟩

theorem twoWords_exact {x y : Nat} (h : Rebuilt x (x/2^64) (x%2^64))
    (g : Rebuilt y (y/2^64) (y%2^64)) :
    score (twoWords h g) = 1 ↔ x < y := by
  change pairCode (x/2^64) (x%2^64) (y/2^64) (y%2^64) = 1 ↔ x < y
  apply Iff.trans (wide_order h.2.1 g.2.1)
  unfold modulus
  rw [h.2.2, g.2.2]

/-- k is the degree in the product, so the input index is k+1.
    The narrow branch sends the absolute coefficient itself. -/
noncomputable def localRecord (w k : Nat) (hw : 96 ≤ w) (hk : k < 97) : Record :=
  if h : k < 29 then
    ⟨2, .ofNatLT (k+1) (Nat.lt_trans (Nat.succ_lt_succ h) (of_decide_eq_true rfl)),
      .ofNatLT (tauAbs w k) (Nat.lt_trans (narrow h hw) (of_decide_eq_true rfl)), 0, 0⟩
  else
    twoWords (comparison hk hw).1 (comparison hk hw).2.1

theorem local_valid (w k : Nat) (hw : 96 ≤ w) (hk : k < 97) (hk' : 0 < k) :
    score (localRecord w k hw hk) = 1 := by
  unfold localRecord
  split
  · rename_i h
    exact (small_order (k+1) (tauAbs w k)).mpr
      ⟨Nat.succ_le_succ hk', Nat.succ_lt_succ h, narrow h hw, elliptic hk hw⟩
  · exact (twoWords_exact _ _).mpr (comparison hk hw).2.2

theorem valid_stream (s : UInt64) (hs : s.toNat ≤ 1) (f : Nat → Record)
    (n : Nat) (hf : ∀ i, i ≤ n → score (f i) = 1) : (run s f (n+1)).toNat = 1 := by
  apply (accepted ..).mpr
  have e : decode s.toNat = s.toNat := fixed (Nat.le_trans hs (Nat.le_succ _))
  constructor
  · exact ⟨Nat.le_trans (Nat.le_of_eq e) hs,
      fun i hi => Nat.le_of_eq (hf i (Nat.le_of_lt_succ hi))⟩
  · intro h
    have low := h.2 n (Nat.lt_succ_self _)
    rw [hf n (Nat.le_refl _)] at low
    exact Nat.not_succ_le_zero _ low

/-- All streams of admissible indices, either word width, every nonempty
    prefix. The series width is an arbitrary cutoff at least 96. -/
theorem local_stream (w : Nat) (hw : 96 ≤ w) (k : Nat → Nat)
    (lo : ∀ i, 0 < k i) (hi : ∀ i, k i < 97) (n : Nat) :
    (run 0 (fun i => localRecord w (k i) hw (hi i)) (n+1)).toNat = 1 :=
  valid_stream _ (Nat.zero_le _) _ _ (fun i _ => local_valid _ _ hw (hi i) (lo i))

end Evidence

namespace ConstantTerm
open Arithmetic

/-- Count the allowed columns in one of the first i rows. -/
noncomputable def columns (i : Nat) := sum (fun k => if k < i then 0 else 1 : Nat → Nat)

theorem column_count {n i : Nat} (h : i ≤ n) : columns i n = n-i := by
  have empty (m : Nat) (hm : m ≤ i) : columns i m = 0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      unfold columns at *
      rw [sum, ite_eq_left (show m < i from hm), ih (Nat.le_of_succ_le hm)]
  induction h with
  | refl =>
    have e := restore (Nat.le_refl i)
    have z := cancel i (by rw [Nat.add_comm] at e; exact e : i + (i-i) = i + 0)
    exact (empty i (Nat.le_refl _)).trans z.symm
  | @step n le ih =>
    unfold columns at *
    rw [sum, ite_eq_right (Nat.not_lt.mpr le), ih]
    apply cancel i
    rw [← Nat.add_assoc, Nat.add_comm i, restore le, Nat.add_comm i, restore (Nat.le.step le)]

noncomputable def dimension (n i : Nat) := sum (fun _ => columns i n) i

theorem repeated (v n : Nat) : sum (fun _ => v) n = n*v := by
  induction n with
  | zero => exact (Nat.zero_mul _).symm
  | succ n ih => rw [sum, ih, Nat.succ_mul]

theorem rectangle {n i : Nat} (h : i ≤ n) : dimension n i = i*(n-i) := by
  rw [dimension, repeated, column_count h]

/-- Iterated sum of a constant on a product of v unit cells per entry. -/
noncomputable def fiber (v c : Nat) : Nat → Nat
  | 0 => c
  | d+1 => sum (fun _ => fiber v c d) v

theorem mass (v c d : Nat) : fiber v c d = v^d*c := by
  induction d with
  | zero => exact (Nat.one_mul _).symm
  | succ d ih =>
    rw [fiber, repeated, ih, Nat.pow_succ, Nat.mul_comm (v^d) v, times]

/-- The two widths need not coincide. A continuous analogue uses
    the positive mass of each coordinate with product measure. -/
theorem constant_term {n i v : Nat} (hn : i < n) (hv : 0 < v) :
    fiber v 1 (dimension n i) = v^(i*(n-i)) ∧ 0 < fiber v 1 (dimension n i) := by
  rw [rectangle (Nat.le_of_lt hn), mass, Nat.mul_one]
  exact ⟨rfl, power hv _⟩

def Qualifies (v n c : Nat) : Prop :=
  c ≠ 0 ∧ ∀ i, 0 < i → i < n → fiber v c (dimension n i) = 0

theorem rank {n v c : Nat} (hn : 0 < n) (hv : 0 < v) :
    Qualifies v n c ↔ n = 1 ∧ c ≠ 0 := by
  constructor
  · intro h
    refine ⟨Nat.le_antisymm (Nat.le_of_not_gt (fun many => ?_)) hn, h.1⟩
    have e := h.2 1 (Nat.zero_lt_succ _) many
    rw [mass] at e
    exact (Nat.ne_of_gt (Nat.mul_pos (power hv _) (Nat.pos_of_ne_zero h.1))) e
  · intro h
    refine ⟨h.2, fun i pos low => ?_⟩
    rw [h.1] at low
    exact False.elim (Nat.not_lt.mpr pos low)

/-- The cut i=1 witnesses both failures in every rank at least two. -/
theorem rejected {n v w : Nat} (hn : 2 ≤ n) (hv : 0 < v) (hw : 0 < w) :
    ¬Qualifies v n 1 ∧ ¬Qualifies w n 1 :=
  ⟨fun h => Nat.ne_of_gt (constant_term (i := 1) hn hv).2 (h.2 1 (Nat.zero_lt_succ _) hn),
   fun h => Nat.ne_of_gt (constant_term (i := 1) hn hw).2 (h.2 1 (Nat.zero_lt_succ _) hn)⟩

theorem rank_one (v : Nat) (hv : 0 < v) :
    Qualifies v 1 1 ∧ ¬Qualifies v 1 0 :=
  ⟨(rank (Nat.zero_lt_succ _) hv).mpr ⟨rfl, Nat.noConfusion⟩, fun h => h.1 rfl⟩

/-- In rank one every left translate of tK is tK. The witness
    for membership in that right coset is the very same k. -/
theorem single_coset {G : Type} [Mul G] (comm : ∀ a b : G, a*b = b*a)
    (K : G → Prop) (t k : G) (hk : K k) : ∃ u, K u ∧ k*t = t*u :=
  ⟨k, hk, comm _ _⟩

def elementary (a i : Nat) := if i < 1 then 1 else a

/-- A one-term orbit sum and the Satake equations for the singleton.
    The parameter is forced by the coefficient at index one. -/
theorem singleton (q a : Nat) :
    (∀ i, i ≤ 1 → sum (fun _ => 1) 1 = q^(i*(1-i)) * elementary a i * 1) ↔ a = 1 := by
  constructor
  · intro h
    have e := h 1 (Nat.le_refl _)
    change 1 = 1 * a * 1 at e
    rw [Nat.one_mul, Nat.mul_one] at e
    exact e.symm
  · intro h i hi
    rw [h]
    cases Nat.eq_or_lt_of_le hi with
    | inl he => rw [he]; rfl
    | inr l => rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ l)]; rfl

theorem read_rank (n c : UInt64) {v : Nat} (hv : 0 < v) (hn : 0 < n.toNat) :
    Evidence.score ⟨1,n,c,0,0⟩ = 1 ↔ Qualifies v n.toNat c.toNat := by
  change Evidence.rankCode n.toNat c.toNat = 1 ↔ _
  apply Iff.trans _ (rank hn hv).symm
  unfold Evidence.rankCode
  rw [ite_eq_right (Nat.not_lt.mpr hn)]
  cases Nat.lt_or_ge n.toNat 2 with
  | inl ok =>
    rw [ite_eq_left ok]
    have he := Nat.le_antisymm (Nat.le_of_lt_succ ok) hn
    cases Nat.lt_or_ge c.toNat 1 with
    | inl z =>
      rw [ite_eq_left z]
      exact ⟨fun h => by contradiction, fun h => False.elim (h.2 (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ z)))⟩
    | inr p =>
      rw [ite_eq_right (Nat.not_lt.mpr p)]
      exact ⟨fun _ => ⟨he, Nat.ne_of_gt p⟩, fun _ => rfl⟩
  | inr many =>
    rw [ite_eq_right (Nat.not_lt.mpr many)]
    exact ⟨fun h => by contradiction, fun h => False.elim (Nat.ne_of_gt (show 1 < n.toNat from many) h.1)⟩

end ConstantTerm
