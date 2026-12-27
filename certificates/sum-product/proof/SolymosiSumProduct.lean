-- SPDX-License-Identifier: MIT
-- Copyright (c) 2026 Natsuki Yamaguchi (Copull) | https://copull.ai | https://github.com/copull-ai/proofs
set_option genInjectivity false
set_option autoImplicit false

/-!
# Solymosi's sum-product theorem over the positive integers

For a finite set `A` of `n` positive integers let `E` be its multiplicative energy, the number of
pairs of points `(x,y)`, `(z,w)` of `A × A` on one line through the origin. Then

* `n^4 ≤ |A·A| E`                                       (`productBound`, Cauchy-Schwarz)
* `E ≤ n^2 + (H_n - 1) |A+A| (|A+A| - 1)`               (`solymosi_energy_bound`)
* `n^4 ≤ |A·A| (n^2 + log2 n * |A+A| (|A+A| - 1))`      (`solymosi_sets`)
* `n^4 ≤ (1 + log2 n) m^3` when `|A+A|, |A·A| ≤ m`      (`solymosi_four_thirds`)

The harmonic number is the exact fraction `harmNum / harmDen`; everything is natural-number
arithmetic. The theorem is due to J. Solymosi, *Bounding multiplicative energy by the sumset*
(Adv. Math. 222, 2009). The proof uses every level set of the ray count, adds each rich point to
itself and to the points of the next rich ray, and recovers both summands from the sum.
-/

namespace SumProduct

/-! ## Arithmetic of natural numbers -/

theorem ite_t {α : Type} {p : Prop} [inst : Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

theorem ite_f {α : Type} {p : Prop} [inst : Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by
  cases inst with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

theorem cancelL (a : Nat) {b c : Nat} (h : a + b = a + c) : b = c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ a ih => rw [Nat.succ_add, Nat.succ_add] at h; exact ih (Nat.succ.inj h)

theorem cancelR {a b : Nat} (c : Nat) (h : a + c = b + c) : a = b :=
  cancelL c ((Nat.add_comm c a).trans (h.trans (Nat.add_comm b c)))

theorem rdistrib (a b c : Nat) : (a + b) * c = a * c + b * c :=
  (Nat.mul_comm _ _).trans
    ((Nat.mul_add _ _ _).trans
      (congr (congrArg Nat.add (Nat.mul_comm c a)) (Nat.mul_comm c b)))

theorem mulA (a b : Nat) : (c : Nat) → (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 => (congrArg (· + a * b) (mulA a b c)).trans (Nat.mul_add _ _ _).symm

theorem subTail (x : Nat) : (m : Nat) → (x + m) - m = x
  | 0 => rfl
  | m + 1 => (Nat.succ_sub_succ_eq_sub ..).trans (subTail x m)

theorem putBack {m x : Nat} (h : m ≤ x) : (x - m) + m = x := by
  obtain ⟨k, hk⟩ := Nat.le.dest h
  rw [← hk, Nat.add_comm m k, subTail]

theorem le_trans_w {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih

theorem le_of_add_le_l (a : Nat) {b c : Nat} (h : a + b ≤ a + c) : b ≤ c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ a ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

theorem add_le_add_w {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans_w (Nat.add_le_add_right h1 c) (Nat.add_le_add_left h2 b)

theorem mul_le_mul_w {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  le_trans_w (Nat.mul_le_mul_right c h1) (Nat.mul_le_mul_left b h2)

theorem lt_trichotomy_w (a b : Nat) : a < b ∨ a = b ∨ b < a := by
  cases Nat.lt_or_ge a b with
  | inl h => exact Or.inl h
  | inr h =>
    cases Nat.lt_or_ge b a with
    | inl h2 => exact Or.inr (Or.inr h2)
    | inr h2 => exact Or.inr (Or.inl (Nat.le_antisymm h2 h))

theorem pow2_pos : (k : Nat) → 0 < 2 ^ k
  | 0 => Nat.zero_lt_succ 0
  | _ + 1 => Nat.mul_pos (pow2_pos _) (Nat.zero_lt_succ 1)

theorem pow_add_w (b a : Nat) : (c : Nat) → b ^ a * b ^ c = b ^ (a + c)
  | 0 => Nat.mul_one _
  | c + 1 => by
    change b ^ a * (b ^ c * b) = b ^ (a + c) * b
    rw [← mulA, pow_add_w b a c]

variable {α β : Type}

def total : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + total xs f

def Clean : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ Clean xs

theorem distribute (a b c d : Nat) :
    a + b + (c + d) = a + c + (b + d) := by
  rw [← Nat.add_assoc, Nat.add_right_comm a b, Nat.add_assoc]

theorem totalConst (xs : List α) (k : Nat) :
    total xs (fun _ => k) = xs.length * k := by
  induction xs with
  | nil => exact (Nat.zero_mul _).symm
  | cons x xs ih =>
    change k + total xs (fun _ => k) = (xs.length + 1) * k
    rw [ih, rdistrib, Nat.one_mul, Nat.add_comm]

theorem totalAdd (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x + g x + total xs _ = f x + total xs f + (g x + total xs g)
    rw [ih, distribute]

theorem totalMul (xs : List α) (k : Nat) (f : α → Nat) :
    total xs (fun x => k * f x) = k * total xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change k * f x + total xs _ = k * (f x + total xs f)
    rw [ih, Nat.mul_add]

theorem totalEnd (xs : List α) (f : α → Nat) (k : Nat) :
    total xs (fun x => f x * k) = total xs f * k := by
  induction xs with
  | nil => exact (Nat.zero_mul _).symm
  | cons x xs ih =>
    change f x * k + total xs _ = (f x + total xs f) * k
    rw [ih, rdistrib]

theorem totalLe {xs : List α} {f g : α → Nat}
    (h : ∀ x, x ∈ xs → f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    exact add_le_add_w (h x (.head ..)) (ih fun y hy => h y (.tail _ hy))

theorem totalEq {xs : List α} {f g : α → Nat}
    (h : ∀ x, x ∈ xs → f x = g x) : total xs f = total xs g :=
  Nat.le_antisymm (totalLe fun x hx => Nat.le_of_eq (h x hx))
    (totalLe fun x hx => Nat.le_of_eq (h x hx).symm)

theorem totalZero {xs : List α} {f : α → Nat}
    (h : ∀ x, x ∈ xs → f x = 0) : total xs f = 0 :=
  (totalEq (g := fun _ => 0) h).trans ((totalConst xs 0).trans rfl)

theorem exchange (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) =
    total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => exact (totalZero fun _ _ => rfl).symm
  | cons x xs ih =>
    change total ys (f x) + total xs _ =
      total ys (fun y => f x y + total xs (fun z => f z y))
    rw [ih, totalAdd]

theorem singleLe {x : α} {xs : List α} (hx : x ∈ xs) (f : α → Nat) :
    f x ≤ total xs f := by
  induction hx with
  | head => exact Nat.le_add_right _ _
  | tail y _ ih => exact le_trans_w ih (Nat.le_add_left _ (f y))

theorem totalOne {xs : List α} {f : α → Nat} {y : α}
    (clean : Clean xs) (mem : y ∈ xs) (zero : ∀ x, x ∈ xs → x ≠ y → f x = 0) :
    total xs f = f y := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    change f x + total xs f = f y
    cases mem with
    | head =>
      rw [totalZero (f := f) (xs := xs) (fun z hz => zero z (.tail _ hz) (fun e => clean.1 (e ▸ hz))), Nat.add_zero]
    | tail _ hy =>
      have ne : x ≠ y := fun e => clean.1 (e.symm ▸ hy)
      rw [zero x (.head ..) ne, Nat.zero_add]
      exact ih clean.2 hy (fun z hz => zero z (.tail _ hz))

theorem memUnion {x : α} {xs ys : List α} :
    x ∈ xs ++ ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil =>
    constructor
    · exact fun h => .inr h
    · rintro (h|h)
      · cases h
      · exact h
  | cons z zs ih =>
    constructor
    · intro h
      change x ∈ z :: (zs ++ ys) at h
      cases h with
      | head => exact .inl (.head ..)
      | tail _ h =>
        exact (ih.mp h).elim (fun k => .inl (.tail _ k)) (fun k => .inr k)
    · rintro (h|h)
      · cases h with
        | head => exact .head ..
        | tail _ h => exact .tail _ (ih.mpr (.inl h))
      · exact .tail _ (ih.mpr (.inr h))

theorem cleanUnion {xs ys : List α} (x : Clean xs) (y : Clean ys)
    (disj : ∀ a, a ∈ xs → a ∈ ys → False) : Clean (xs ++ ys) := by
  induction xs with
  | nil => exact y
  | cons a xs ih =>
    exact ⟨fun h => (memUnion.mp h).elim x.1 (disj a (.head ..)),
      ih x.2 fun b hb => disj b (.tail a hb)⟩

theorem totalUnion (xs ys : List α) (f : α → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    exact (congrArg (f x + ·) ih).trans (Nat.add_assoc ..).symm

def row (x : α) : List β → List (α × β)
  | [] => []
  | y :: ys => (x,y) :: row x ys

theorem rowMem {p : α × β} {x : α} {ys : List β} :
    p ∈ row x ys ↔ p.1 = x ∧ p.2 ∈ ys := by
  induction ys with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h.2
  | cons y ys ih =>
    constructor
    · intro h
      change p ∈ (x,y) :: row x ys at h
      cases h with
      | head => exact ⟨rfl, .head ..⟩
      | tail _ h => exact ⟨(ih.mp h).1, .tail y (ih.mp h).2⟩
    · cases p with
      | mk u v =>
        rintro ⟨rfl,h⟩
        change v ∈ y :: ys at h
        cases h with
        | head => exact .head ..
        | tail _ h => exact .tail _ (ih.mpr ⟨rfl,h⟩)

theorem cleanRow (x : α) {ys : List β} (hy : Clean ys) : Clean (row x ys) := by
  induction ys with
  | nil => exact True.intro
  | cons y ys ih => exact ⟨fun h => hy.1 (rowMem.mp h).2, ih hy.2⟩

theorem totalRow (x : α) (ys : List β) (f : α × β → Nat) :
    total (row x ys) f = total ys (fun y => f (x,y)) := by
  induction ys with
  | nil => rfl
  | cons y ys ih => exact congrArg (f (x,y) + ·) ih

def grid : List α → List β → List (α × β)
  | [], _ => []
  | x :: xs, ys => row x ys ++ grid xs ys

theorem gridMem {p : α × β} {xs : List α} {ys : List β} :
    p ∈ grid xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h.1
  | cons x xs ih =>
    constructor
    · intro h
      cases memUnion.mp h with
      | inl h => exact ⟨(rowMem.mp h).1.symm ▸ (List.Mem.head ..), (rowMem.mp h).2⟩
      | inr h => exact ⟨.tail x (ih.mp h).1, (ih.mp h).2⟩
    · rintro ⟨h,k⟩
      apply memUnion.mpr
      cases h with
      | head => exact .inl (rowMem.mpr ⟨rfl,k⟩)
      | tail _ h => exact .inr (ih.mpr ⟨h,k⟩)

theorem cleanGrid {xs : List α} {ys : List β} (hx : Clean xs) (hy : Clean ys) :
    Clean (grid xs ys) := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    exact cleanUnion (cleanRow x hy) (ih hx.2)
      (fun p h k => hx.1 ((rowMem.mp h).1 ▸ (gridMem.mp k).1))

theorem totalGrid (xs : List α) (ys : List β) (f : α × β → Nat) :
    total (grid xs ys) f = total xs (fun x => total ys (fun y => f (x,y))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact (totalUnion ..).trans (congr (congrArg Nat.add (totalRow x ys f)) ih)

theorem gridLength (xs : List α) (ys : List β) :
    (grid xs ys).length = xs.length * ys.length := by
  have eq := totalGrid xs ys (fun _ => 1)
  have c := (totalConst ys 1).trans (Nat.mul_one _)
  rw [totalConst, Nat.mul_one] at eq
  exact eq.trans ((totalEq (g := fun _ => ys.length) fun _ _ => c).trans (totalConst ..))

def tick (P : Prop) [Decidable P] : Nat := if P then 1 else 0

theorem yes {P : Prop} [Decidable P] (h : P) : tick P = 1 := ite_t h 1 0

theorem no {P : Prop} [Decidable P] (h : ¬P) : tick P = 0 := ite_f h 1 0

theorem tickIff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    tick P = tick Q := by
  by_cases hp : P
  · exact (yes hp).trans (yes (h.mp hp)).symm
  · exact (no hp).trans (no (fun hq => hp (h.mpr hq))).symm

theorem tickLe {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) :
    tick P ≤ tick Q := by
  by_cases hp : P
  · exact Nat.le_of_eq ((yes hp).trans (yes (h hp)).symm)
  · rw [no hp]; exact Nat.zero_le _

theorem tickCompl (P : Prop) [Decidable P] :
    tick (¬ P) + tick P = 1 := by
  by_cases h : P
  · rw [yes h, no (fun hn => hn h)]
  · rw [yes h, no h]

theorem countUnique {xs : List α} (d : Clean xs)
    (H : α → Prop) [DecidablePred H]
    (he : ∀ a, a ∈ xs → H a → ∀ b, b ∈ xs → H b → a = b) :
    total xs (fun x => tick (H x)) ≤ 1 := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    change tick (H a) + total xs _ ≤ 1
    by_cases h : H a
    · have h0 := totalZero (xs := xs) (f := fun b => tick (H b)) fun b hb =>
        no fun k => d.1 ((he b (.tail a hb) k a (.head ..) h) ▸ hb)
      rw [yes h, h0]
      exact Nat.le_refl _
    · rw [no h, Nat.zero_add]
      exact ih d.2 fun u hu iu v hv iv => he u (.tail a hu) iu v (.tail a hv) iv

theorem countMap [DecidableEq β] {xs : List α} {ys : List β} (dx : Clean xs)
    (H : α → Prop) [DecidablePred H] (K : β → Prop) [DecidablePred K] (f : α → β)
    (into : ∀ a, a ∈ xs → H a → f a ∈ ys ∧ K (f a))
    (inj : ∀ a, a ∈ xs → H a → ∀ b, b ∈ xs → H b → f a = f b → a = b) :
    total xs (fun x => tick (H x)) ≤ total ys (fun y => tick (K y)) := by
  let pair := fun a b => tick (H a ∧ f a = b)
  have lower : total xs (fun x => tick (H x)) ≤ total xs (fun a => total ys (pair a)) := by
    apply totalLe
    intro a ha
    by_cases h : H a
    · have q : pair a (f a) = 1 := yes ⟨h,rfl⟩
      rw [yes h, ← q]
      exact singleLe (into a ha h).1 _
    · rw [no h]; exact Nat.zero_le _
  rw [exchange] at lower
  apply le_trans_w lower
  apply totalLe
  intro b _
  by_cases k : K b
  · rw [yes k]
    exact countUnique dx (fun a => H a ∧ f a = b)
      fun u hu i v hv j => inj u hu i.1 v hv j.1 (i.2.trans j.2.symm)
  · have eq : total xs (fun a => pair a b) = 0 := totalZero fun a ha =>
      no fun h => k (h.2 ▸ (into a ha h.1).2)
    rw [eq]; exact Nat.zero_le _

theorem countBound [DecidableEq β] {xs : List α} {ys : List β} (dx : Clean xs)
    (H : α → Prop) [DecidablePred H] (f : α → β)
    (into : ∀ a, a ∈ xs → H a → f a ∈ ys)
    (inj : ∀ a, a ∈ xs → H a → ∀ b, b ∈ xs → H b → f a = f b → a = b) :
    total xs (fun x => tick (H x)) ≤ ys.length := by
  have h := countMap (ys := ys) dx H (fun _ => True) f
    (fun a ha i => ⟨into a ha i, True.intro⟩) inj
  rw [totalConst, yes True.intro, Nat.mul_one] at h
  exact h

theorem squareBound (x y : Nat) (h : x ≤ y) : x*y + x*y ≤ x*x + y*y := by
  obtain ⟨d,r⟩ := Nat.le.dest h
  have a : x*y = x*x + x*d := (congrArg (x * ·) r.symm).trans (Nat.mul_add ..)
  have b : y*y = y*x + y*d := (congrArg (y * ·) r.symm).trans (Nat.mul_add ..)
  calc
    x*y + x*y = x*x + (y*x + x*d) := by
      exact (congr (congrArg Nat.add a) (Nat.mul_comm x y)).trans (by
        change x*x + x*d + y*x = x*x + (y*x + x*d)
        rw [Nat.add_assoc, Nat.add_comm (x*d)])
    _ ≤ x*x + (y*x + y*d) := Nat.add_le_add_left
      (Nat.add_le_add_left (Nat.mul_le_mul_right d h) _) _
    _ = x*x + y*y := congrArg (x*x + ·) b.symm

theorem twoSquares (x y : Nat) : x*y + x*y ≤ x*x + y*y := by
  cases Nat.le_total x y with
  | inl h => exact squareBound x y h
  | inr h =>
    rw [Nat.mul_comm x y, Nat.add_comm (x*x)]
    exact squareBound y x h

theorem halveLe {a b : Nat} (h : a+a ≤ b+b) : a ≤ b := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.zero_lt_succ 1)
  · rw [Nat.two_mul, Nat.two_mul]; exact h

theorem cauchyTotal (xs : List α) (f : α → Nat) :
    total xs f * total xs f ≤ xs.length * total xs (fun x => f x * f x) := by
  let e := fun x => f x * f x
  have a : ∀ x, f x * total xs f + f x * total xs f ≤ xs.length * e x + total xs e := by
    intro x
    have h : total xs (fun y => f x * f y + f x * f y) ≤
        total xs (fun y => e x + e y) := totalLe fun y _ => twoSquares (f x) (f y)
    rw [totalAdd, totalMul, totalAdd, totalConst] at h
    exact h
  have b : total xs (fun x => f x * total xs f + f x * total xs f) ≤
      total xs (fun x => xs.length * e x + total xs e) := totalLe fun x _ => a x
  rw [totalAdd, totalEnd, totalAdd, totalMul, totalConst] at b
  exact halveLe b

def frequency [DecidableEq β] (xs : List α) (f : α → β) (y : β) : Nat :=
  total xs (fun x => tick (y = f x))

theorem weighted [DecidableEq β] {xs : List α} {ys : List β} {f : α → β}
    (d : Clean ys) (into : ∀ x, x ∈ xs → f x ∈ ys) (g : β → Nat) :
    total ys (fun y => frequency xs f y * g y) = total xs (fun x => g (f x)) := by
  let term := fun y x => tick (y = f x) * g y
  have e : total ys (fun y => frequency xs f y * g y) =
      total ys (fun y => total xs (term y)) :=
    totalEq fun _ _ => (totalEnd ..).symm
  rw [e, exchange]
  apply totalEq
  intro x hx
  have a := totalOne (f := fun y => term y x) d (into x hx)
    (fun y _ h => by unfold term; rw [no h, Nat.zero_mul])
  rw [a]
  unfold term
  rw [yes rfl, Nat.one_mul]

theorem collisionBound [DecidableEq β] {xs : List α} {ys : List β} {f : α → β}
    (d : Clean ys) (into : ∀ x, x ∈ xs → f x ∈ ys) :
    xs.length * xs.length ≤ ys.length * total xs (fun x => frequency xs f (f x)) := by
  have h := cauchyTotal ys (frequency xs f)
  have a := weighted d into (fun _ => 1)
  rw [totalEnd, Nat.mul_one, totalConst, Nat.mul_one] at a
  rw [a, weighted d into (frequency xs f)] at h
  exact h

abbrev Point := Nat × Nat
abbrev points (a : List Nat) := grid a a

def Positive (a : List Nat) : Prop := ∀ x, x ∈ a → 0 < x

def Pos (p : Point) : Prop := 0 < p.1 ∧ 0 < p.2

def cross (p q : Point) : Nat := p.2 * q.1
abbrev Parallel (p q : Point) : Prop := cross p q = cross q p
abbrev Before (p q : Point) : Prop := cross p q < cross q p
abbrev Precedes (p q : Point) : Prop := cross p q ≤ cross q p

def hits (a : List Nat) (p : Point) : Nat :=
  total (points a) (fun q => tick (Parallel p q))

def energy (a : List Nat) : Nat := total (points a) (hits a)

def product (p : Point) : Nat := p.1 * p.2

def Covers (a : List Nat) (op : Nat → Nat → Nat) (s : List Nat) : Prop :=
  ∀ x, x ∈ a → ∀ y, y ∈ a → op x y ∈ s

theorem pointPos {a : List Nat} (h : Positive a) {p : Point} (hp : p ∈ points a) :
    Pos p := ⟨h _ (gridMem.mp hp).1, h _ (gridMem.mp hp).2⟩

theorem transposeGrid (a : List Nat) (f : Point → Nat) :
    total (points a) f = total (points a) (fun p => f p.swap) := by
  rw [totalGrid, totalGrid]
  exact exchange a a (fun x y => f (x,y))

theorem hitsSwap (a : List Nat) (p : Point) : hits a p.swap = hits a p := by
  unfold hits
  rw [transposeGrid a (fun q => tick (Parallel p.swap q))]
  apply totalEq
  intro q _
  apply tickIff
  change p.1 * q.2 = q.1 * p.2 ↔ p.2 * q.1 = q.2 * p.1
  rw [Nat.mul_comm p.1, Nat.mul_comm q.1]
  exact ⟨Eq.symm, Eq.symm⟩

theorem crossSum (a : List Nat) (f : Nat → Nat → Nat → Nat → Nat) :
    total (points a) (fun p => total (points a) (fun q => f p.1 p.2 q.1 q.2)) =
    total (points a) (fun p => total (points a) (fun q => f p.1 q.2 p.2 q.1)) := by
  rw [totalGrid, totalGrid]
  apply totalEq
  intro x _
  change total a (fun y => total (points a) (fun q => f x y q.1 q.2)) =
    total a (fun z => total (points a) (fun q => f x q.2 z q.1))
  rw [exchange a (points a) (fun y q => f x y q.1 q.2), totalGrid]
  apply totalEq
  intro z _
  exact (totalGrid a a (fun q => f x q.2 z q.1)).symm

theorem energyEq (a : List Nat) :
    total (points a) (fun p => frequency (points a) product (product p)) = energy a := by
  have e := crossSum a (fun x y z w => tick (x*y = z*w))
  apply e.trans
  apply totalEq
  intro p _
  apply totalEq
  intro q _
  apply tickIff
  change p.1 * q.2 = p.2 * q.1 ↔ p.2 * q.1 = q.2 * p.1
  rw [Nat.mul_comm p.1]
  exact ⟨Eq.symm, Eq.symm⟩

theorem productBound {a b : List Nat} (db : Clean b) (cover : Covers a Nat.mul b) :
    (a.length * a.length) * (a.length * a.length) ≤ b.length * energy a := by
  have ic : ∀ p, p ∈ points a → product p ∈ b :=
    fun p h => cover _ (gridMem.mp h).1 _ (gridMem.mp h).2
  have e := collisionBound db ic
  rw [energyEq, gridLength] at e
  exact e

theorem turn (a b c : Nat) : a*b*c = a*c*b := by
  rw [mulA, Nat.mul_comm b, mulA]

theorem cancelFactor {u x y : Nat} (h : 0 < u) (e : x*u = y*u) : x = y := by
  rw [Nat.mul_comm x, Nat.mul_comm y] at e
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq e) h)
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq e.symm) h)

variable {p q r : Point}

theorem orderTrans (hq : Pos q) (a : Precedes p q) (b : Precedes q r) :
    Precedes p r := by
  have x := Nat.mul_le_mul_right r.1 a
  have y := Nat.mul_le_mul_right p.1 b
  unfold cross at x y
  rw [turn p.2, turn q.2] at x
  rw [turn r.2] at y
  have e := le_trans_w x y
  rw [Nat.mul_comm _ q.1, Nat.mul_comm _ q.1] at e
  exact Nat.le_of_mul_le_mul_left e hq.1

theorem earlier (hr : Pos r) (a : Before p q) (b : Precedes q r) :
    Before p r :=
  Nat.lt_of_not_ge fun h => Nat.not_le_of_gt a (orderTrans hr b h)

theorem later (hp : Pos p) (a : Precedes p q) (b : Before q r) :
    Before p r :=
  Nat.lt_of_not_ge fun h => Nat.not_le_of_gt b (orderTrans hp h a)

theorem parallelTrans (hq : Pos q) (a : Parallel p q) (b : Parallel q r) :
    Parallel p r :=
  Nat.le_antisymm (orderTrans hq (Nat.le_of_eq a) (Nat.le_of_eq b))
    (orderTrans hq (Nat.le_of_eq b.symm) (Nat.le_of_eq a.symm))

theorem samePoint (hp : Pos p) (a : Parallel p q) (b : p.1 = q.1) : p = q := by
  unfold Parallel cross at a
  rw [← b] at a
  have e := cancelFactor hp.1 a
  exact congr (congrArg Prod.mk b) e

theorem parallelOn {x : Nat} (h : 0 < x) : Parallel (x,x) p ↔ p.1 = p.2 := by
  change x * p.1 = p.2 * x ↔ p.1 = p.2
  rw [Nat.mul_comm x]
  exact ⟨cancelFactor h, fun e => congrArg (· * x) e⟩

abbrev Low (p : Point) : Prop := p.2 < p.1

theorem lowDiag {x : Nat} (h : 0 < x) : Before p (x,x) ↔ Low p := by
  change p.2 * x < x * p.1 ↔ p.2 < p.1
  rw [Nat.mul_comm x]
  exact ⟨fun a => Nat.lt_of_not_ge fun k => Nat.not_le_of_gt a (Nat.mul_le_mul_right _ k),
    fun b => Nat.mul_lt_mul_of_pos_right b h⟩

def plus (p q : Point) : Point := (p.1+q.1,p.2+q.2)

theorem between (a : Before p q) : Before p (plus p q) ∧ Before (plus p q) q := by
  constructor
  · change p.2 * (p.1 + q.1) < (p.2 + q.2) * p.1
    rw [Nat.mul_add, rdistrib]
    exact Nat.add_lt_add_left a _
  · change (p.2 + q.2) * q.1 < q.2 * (p.1 + q.1)
    rw [rdistrib, Nat.mul_add]
    exact Nat.add_lt_add_right a _

theorem doubleRay (p : Point) : Parallel p (plus p p) := by
  change p.2*(p.1+p.1) = (p.2+p.2)*p.1
  rw [rdistrib, Nat.mul_add]

theorem sumPos (hp : Pos p) (q : Point) : Pos (plus p q) :=
  ⟨Nat.lt_of_lt_of_le hp.1 (Nat.le_add_right ..), Nat.lt_of_lt_of_le hp.2 (Nat.le_add_right ..)⟩

/-! Splitting a square into its diagonal and two equal triangles. -/

theorem diagonal {a : List Nat} (d : Clean a) (f : Point → Nat) :
    total (points a) (fun p => tick (p.1 = p.2) * f p) = total a (fun x => f (x,x)) := by
  rw [totalGrid]
  apply totalEq
  intro x hx
  apply (totalOne (f := fun y => tick (x = y) * f (x,y)) d hx
    (fun y _ ne => by rw [no (fun e => ne e.symm), Nat.zero_mul])).trans
  rw [yes rfl, Nat.one_mul]

theorem trichotomy (x y : Nat) : tick (x = y) + (tick (y < x) + tick (x < y)) = 1 := by
  cases lt_trichotomy_w x y with
  | inl h => rw [no (Nat.ne_of_lt h), no (fun k => Nat.lt_irrefl _ (Nat.lt_trans h k)), yes h]
  | inr k =>
    cases k with
    | inl h => rw [yes h, no (fun k => Nat.lt_irrefl _ (h ▸ k)), no (fun k => Nat.lt_irrefl _ (h ▸ k))]
    | inr h => rw [no (fun e => Nat.lt_irrefl _ (e ▸ h)), yes h,
        no (fun k => Nat.lt_irrefl _ (Nat.lt_trans h k))]

def lower (a : List Nat) (f : Point → Nat) : Nat :=
  total (points a) (fun p => tick (Low p) * f p)

theorem split {a : List Nat} (d : Clean a) {f : Point → Nat} (sym : ∀ p, f p.swap = f p) :
    total (points a) f = total a (fun x => f (x,x)) + (lower a f + lower a f) := by
  have flip : lower a f = total (points a) (fun p => tick (Low p.swap) * f p) :=
    (transposeGrid a _).trans (totalEq fun p _ => congrArg (tick (Low p.swap) * ·) (sym p))
  have e : total (points a) f = total (points a) (fun p =>
      tick (p.1 = p.2) * f p + (tick (Low p) * f p + tick (Low p.swap) * f p)) :=
    totalEq fun p _ => by
      rw [← rdistrib, ← rdistrib]
      exact ((congrArg (· * f p) (trichotomy p.1 p.2)).trans (Nat.one_mul _)).symm
  rw [e, totalAdd, totalAdd, diagonal d, ← flip]
  rfl

theorem predMul : (m : Nat) → m + m * (m-1) = m * m
  | 0 => rfl
  | m+1 => (Nat.add_comm ..).trans (Nat.mul_succ (m+1) m).symm

/-- The open lower triangle of an `m` by `m` square holds `m(m-1)/2` points. -/
theorem triangle {s : List Nat} (d : Clean s) :
    lower s (fun _ => 1) + lower s (fun _ => 1) = s.length * (s.length - 1) := by
  have e := split d (f := fun _ => 1) (fun _ => rfl)
  rw [totalConst, totalConst, Nat.mul_one, Nat.mul_one, gridLength] at e
  exact cancelL _ (e.symm.trans (predMul _).symm)

/-! Rays: the number of points on a ray, and the next rich ray. -/

theorem hitsDiag {a : List Nat} (d : Clean a) {x : Nat} (hx : 0 < x) :
    hits a (x,x) = a.length := by
  have e : hits a (x,x) = total (points a) (fun p => tick (p.1 = p.2) * 1) :=
    totalEq fun q _ => (tickIff (parallelOn hx)).trans (Nat.mul_one _).symm
  rw [e, diagonal d, totalConst, Nat.mul_one]

variable {a : List Nat} {u v : Point}

theorem hitsParallel (hp : Pos p) (hq : Pos q) (e : Parallel p q) :
    hits a p = hits a q :=
  totalEq fun _ _ => tickIff ⟨parallelTrans hp e.symm, parallelTrans hq e⟩

theorem least : (a : List Nat) → {x : Nat} → x ∈ a → ∃ y, y ∈ a ∧ ∀ z, z ∈ a → y ≤ z
  | [], _, h => nomatch h
  | [x], _, _ => ⟨x, .head .., fun z hz => by
      cases hz with
      | head => exact Nat.le_refl _
      | tail _ h => cases h⟩
  | x :: w :: ws, _, _ => by
    obtain ⟨y, hy, low⟩ := least (w :: ws) (.head ..)
    cases Nat.le_total x y with
    | inl h =>
      refine ⟨x, .head .., fun z hz => ?_⟩
      cases hz with
      | head => exact Nat.le_refl _
      | tail _ k => exact le_trans_w h (low z k)
    | inr h =>
      refine ⟨y, .tail _ hy, fun z hz => ?_⟩
      cases hz with
      | head => exact h
      | tail _ k => exact low z k

theorem lowParallel (hq : Pos q) (e : Parallel p q) (h : Low p) : Low q :=
  (lowDiag (Nat.zero_lt_succ 0)).mp
    (later hq (Nat.le_of_eq e.symm) ((lowDiag (Nat.zero_lt_succ 0)).mpr h))

/-- A ray strictly below the diagonal misses the column of the least element. -/
theorem hitsLow (d : Clean a) (h : Positive a) (hp : p ∈ points a) (l : Low p) :
    hits a p + 1 ≤ a.length := by
  obtain ⟨x, hx, low⟩ := least a (gridMem.mp hp).1
  have pp := pointPos h hp
  have b : hits a p ≤ total a (fun y => tick (¬ y = x)) :=
    countMap (cleanGrid d d) (Parallel p) (fun y => ¬ y = x) (fun q => q.1)
      (fun q hq e => ⟨(gridMem.mp hq).1, fun k =>
        Nat.not_le_of_gt (lowParallel (pointPos h hq) e l)
          (k.symm ▸ low q.2 (gridMem.mp hq).2)⟩)
      (fun q hq e r hr k same =>
        samePoint (pointPos h hq) (parallelTrans pp e.symm k) same)
  have one : total a (fun y => tick (y = x)) = 1 :=
    (totalOne d hx (fun _ _ ne => no ne)).trans (yes rfl)
  have all : total a (fun y => tick (¬ y = x)) + total a (fun y => tick (y = x)) = a.length := by
    rw [← totalAdd, totalEq (fun y _ => tickCompl (y = x)), totalConst, Nat.mul_one]
  rw [one] at all
  exact le_trans_w (Nat.add_le_add_right b 1) (Nat.le_of_eq all)

/-- A point on or below the diagonal whose ray holds at least `t` points. -/
abbrev Rich (a : List Nat) (t : Nat) (p : Point) : Prop := t ≤ hits a p ∧ p.2 ≤ p.1

/-- The least steep rich point above `p`; the diagonal direction if there is none. -/
def next (a : List Nat) (t : Nat) (p : Point) : List Point → Point
  | [] => (1,1)
  | w :: ws => if Rich a t w ∧ Before p w ∧ Before w (next a t p ws) then w else next a t p ws

theorem nextSpec (d : Clean a) {t : Nat} (ht : t ≤ a.length) (l : Low p) (ws : List Point)
    (pos : ∀ w, w ∈ ws → Pos w) :
    Pos (next a t p ws) ∧ Rich a t (next a t p ws) ∧ Before p (next a t p ws) ∧
      ∀ w, w ∈ ws → Rich a t w → Before p w → Precedes (next a t p ws) w := by
  induction ws with
  | nil =>
    have o := Nat.zero_lt_succ 0
    exact ⟨⟨o,o⟩, ⟨le_trans_w ht (Nat.le_of_eq (hitsDiag d o).symm), Nat.le_refl _⟩,
      (lowDiag o).mpr l, fun _ h => nomatch h⟩
  | cons w ws ih =>
    obtain ⟨i, j, k, m⟩ := ih fun z hz => pos z (.tail _ hz)
    by_cases h : Rich a t w ∧ Before p w ∧ Before w (next a t p ws)
    · rw [show next a t p (w :: ws) = w from ite_t h _ _]
      refine ⟨pos w (.head ..), h.1, h.2.1, fun z hz rich up => ?_⟩
      cases hz with
      | head => exact Nat.le_refl _
      | tail _ hz => exact Nat.le_of_lt (earlier (pos z (.tail _ hz)) h.2.2 (m z hz rich up))
    · rw [show next a t p (w :: ws) = next a t p ws from ite_f h _ _]
      refine ⟨i, j, k, fun z hz rich up => ?_⟩
      cases hz with
      | head => exact Nat.le_of_not_gt fun n => h ⟨rich, up, n⟩
      | tail _ hz => exact m z hz rich up

/-! Two pairs taken from the same two rays are recovered from their sum. -/

theorem balance {x y b c : Nat} (h : b < c) (e : b*x + c*y = c*x + b*y) : x = y := by
  obtain ⟨k, rfl⟩ := Nat.le.dest (Nat.le_of_lt h)
  have pos : 0 < k := Nat.lt_of_not_ge fun z => Nat.not_le_of_gt h (Nat.add_le_add_left z b)
  rw [rdistrib, rdistrib, Nat.add_right_comm (b*x), Nat.add_assoc (b*x)] at e
  have f := cancelL _ (cancelL _ e)
  rw [Nat.mul_comm k, Nat.mul_comm k] at f
  exact (cancelFactor pos f).symm

theorem recover (hp : Pos p) (hq : Pos q) (b : Before p q) (e : Parallel p u) (f : Parallel q v)
    (same : plus p q = plus u v) : p = u ∧ q = v := by
  have x : p.1 + q.1 = u.1 + v.1 := congrArg Prod.fst same
  have y : p.2 + q.2 = u.2 + v.2 := congrArg Prod.snd same
  have g : p.2*p.1 + p.2*q.1 = p.2*u.1 + p.2*v.1 := by
    rw [← Nat.mul_add, ← Nat.mul_add, x]
  have h : p.2*p.1 + q.2*p.1 = u.2*p.1 + v.2*p.1 := by
    rw [← rdistrib, ← rdistrib, y]
  have e' : p.2*u.1 = u.2*p.1 := e
  have f' : q.2*v.1 = v.2*q.1 := f
  -- the determinants of (p,q) and (p,v) agree
  have k : p.2*q.1 + v.2*p.1 = q.2*p.1 + p.2*v.1 := by
    apply cancelL (p.2*p.1)
    rw [← Nat.add_assoc, g, ← Nat.add_assoc, h, e', Nat.add_right_comm]
  have m : p.2*q.1*q.1 + q.2*p.1*v.1 = q.2*p.1*q.1 + p.2*q.1*v.1 := by
    have n := congrArg (· * q.1) k
    change (p.2*q.1 + v.2*p.1)*q.1 = (q.2*p.1 + p.2*v.1)*q.1 at n
    rw [rdistrib, rdistrib, turn v.2, ← f', turn q.2 v.1, turn p.2 v.1] at n
    exact n
  have c := balance b m
  exact ⟨samePoint hp e (cancelR q.1 (x.trans (congrArg (u.1 + ·) c.symm))), samePoint hq f c⟩

/-- `q` is the point `p` itself or lies on the next rich ray above `p`. -/
abbrev Pair (a : List Nat) (t : Nat) (p q : Point) : Prop :=
  q = p ∨ Parallel (next a t p (points a)) q

/-- The sum of a pair lies on the ray of `p` or above it, and strictly below the next rich ray. -/
theorem sector (hp : Pos p) (hr : Pos r) (up : Before p r) (e : q = p ∨ Parallel r q)
    (hq : Pos q) : Precedes p (plus p q) ∧ Before (plus p q) r := by
  cases e with
  | inl e =>
    rw [e]
    exact ⟨Nat.le_of_eq (doubleRay p), later (sumPos hp p) (Nat.le_of_eq (doubleRay p).symm) up⟩
  | inr e =>
    have b := between (earlier hq up (Nat.le_of_eq e))
    exact ⟨Nat.le_of_lt b.1, earlier hr b.2 (Nat.le_of_eq e.symm)⟩

theorem injective (d : Clean a) (h : Positive a) {t : Nat} (ht : t ≤ a.length)
    (hp : p ∈ points a) (hq : q ∈ points a) (hu : u ∈ points a) (hv : v ∈ points a)
    (lp : Low p) (tp : t ≤ hits a p) (e : Pair a t p q)
    (lu : Low u) (tu : t ≤ hits a u) (f : Pair a t u v)
    (same : plus p q = plus u v) : p = u ∧ q = v := by
  have pos : ∀ w, w ∈ points a → Pos w := fun _ => pointPos h
  have pp := pos p hp
  have pq := pos q hq
  have pu := pos u hu
  have pv := pos v hv
  obtain ⟨i, j, k, m⟩ := nextSpec d ht lp _ pos
  obtain ⟨i', j', k', m'⟩ := nextSpec d ht lu _ pos
  have g := sector pp i k e pq
  have g' := sector pu i' k' f pv
  rw [← same] at g'
  have ps := sumPos pp q
  have ray : Parallel p u := Nat.le_antisymm
    (Nat.le_of_not_gt fun b => Nat.lt_irrefl _
      (earlier ps g'.2 (orderTrans pp (m' p hp ⟨tp, Nat.le_of_lt lp⟩ b) g.1)))
    (Nat.le_of_not_gt fun b => Nat.lt_irrefl _
      (earlier ps g.2 (orderTrans pu (m u hu ⟨tu, Nat.le_of_lt lu⟩ b) g'.1)))
  cases e with
  | inl e =>
    cases f with
    | inl f =>
      rw [e, f] at same ⊢
      have x : p.1 + p.1 = u.1 + u.1 := congrArg Prod.fst same
      have z := samePoint pp ray (Nat.le_antisymm (halveLe (Nat.le_of_eq x))
        (halveLe (Nat.le_of_eq x.symm)))
      exact ⟨z, z⟩
    | inr f =>
      have b := (between (earlier pv k' (Nat.le_of_eq f))).1
      rw [← same, e] at b
      exact (Nat.lt_irrefl _ (Nat.lt_of_lt_of_eq (later pp (Nat.le_of_eq ray) b) (doubleRay p).symm)).elim
  | inr e =>
    have up := earlier pq k (Nat.le_of_eq e)
    cases f with
    | inl f =>
      have b := (between up).1
      rw [same, f] at b
      exact (Nat.lt_irrefl _ (Nat.lt_of_lt_of_eq (later pu (Nat.le_of_eq ray.symm) b) (doubleRay u).symm)).elim
    | inr f =>
      have up' := earlier pv k' (Nat.le_of_eq f)
      have rich : ∀ {r w : Point}, Pos r → Pos w → Rich a t r → Parallel r w → Rich a t w :=
        fun pr pw n z => ⟨le_trans_w n.1 (Nat.le_of_eq (hitsParallel pr pw z)), by
          have y := orderTrans (r := (1,1)) pr (Nat.le_of_eq z.symm)
            (by change _ * 1 ≤ 1 * _; rw [Nat.mul_one, Nat.one_mul]; exact n.2)
          change _ * 1 ≤ 1 * _ at y
          rw [Nat.mul_one, Nat.one_mul] at y
          exact y⟩
      have x := m v hv (rich i' pv j' f) (later pp (Nat.le_of_eq ray) up')
      have y := m' q hq (rich i pq j e) (later pu (Nat.le_of_eq ray.symm) up)
      exact recover pp pq up ray (Nat.le_antisymm
        (orderTrans i (Nat.le_of_eq e.symm) x) (orderTrans i' (Nat.le_of_eq f.symm) y)) same

/-! Level sets of the ray count. -/

/-- The number of points below the diagonal whose ray holds at least `t` points. -/
def level (a : List Nat) (t : Nat) : Nat :=
  total (points a) (fun p => tick (Low p ∧ t ≤ hits a p))

theorem tickOr {P Q : Prop} [Decidable P] [Decidable Q] (h : P → ¬ Q) :
    tick P + tick Q ≤ tick (P ∨ Q) := by
  by_cases p : P
  · rw [yes p, no (h p), yes (.inl p)]; exact Nat.le_refl _
  · rw [no p, Nat.zero_add]; exact tickLe .inr

theorem levelBound (d : Clean a) (h : Positive a) {s : List Nat}
    (cover : Covers a Nat.add s) {t : Nat} (ht : t ≤ a.length) :
    level a t * (t+1) ≤ lower s (fun _ => 1) := by
  have pos : ∀ w, w ∈ points a → Pos w := fun _ => pointPos h
  have dp := cleanGrid d d
  have few := countMap (xs := grid (points a) (points a)) (ys := points s) (cleanGrid dp dp)
    (fun z => (Low z.1 ∧ t ≤ hits a z.1) ∧ Pair a t z.1 z.2) Low (fun z => plus z.1 z.2)
    (fun z hz i => by
      have h1 := (gridMem.mp hz).1
      have h2 := (gridMem.mp hz).2
      refine ⟨gridMem.mpr ⟨cover _ (gridMem.mp h1).1 _ (gridMem.mp h2).1,
        cover _ (gridMem.mp h1).2 _ (gridMem.mp h2).2⟩, ?_⟩
      obtain ⟨j, k, l, _⟩ := nextSpec d ht i.1.1 _ pos
      have g := (sector (pos _ h1) j l i.2 (pos _ h2)).2
      exact (lowDiag (Nat.zero_lt_succ 0)).mp (earlier ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩ g
        (by change _ * 1 ≤ 1 * _; rw [Nat.mul_one, Nat.one_mul]; exact k.2)))
    (fun z hz i w hw j same => by
      have g := injective d h ht (gridMem.mp hz).1 (gridMem.mp hz).2 (gridMem.mp hw).1
        (gridMem.mp hw).2 i.1.1 i.1.2 i.2 j.1.1 j.1.2 j.2 same
      exact congr (congrArg Prod.mk g.1) g.2)
  rw [totalGrid] at few
  have many : level a t * (t+1) ≤ total (points a) (fun p => total (points a) (fun q =>
      tick ((Low p ∧ t ≤ hits a p) ∧ Pair a t p q))) := by
    unfold level
    rw [← totalEnd]
    apply totalLe
    intro p hp
    by_cases l : Low p ∧ t ≤ hits a p
    · obtain ⟨i, j, k, _⟩ := nextSpec d ht l.1 _ pos
      have one : 1 ≤ total (points a) (fun q => tick (q = p)) :=
        le_trans_w (Nat.le_of_eq (yes rfl).symm) (singleLe hp (fun q => tick (q = p)))
      have sum := add_le_add_w j.1 one
      unfold hits at sum
      rw [← totalAdd] at sum
      rw [yes l, Nat.one_mul]
      refine le_trans_w sum (totalLe fun q _ => ?_)
      rw [Nat.add_comm]
      refine le_trans_w (tickOr fun e f => ?_) (tickLe fun e => ⟨l, e⟩)
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_eq k (e ▸ f))
    · rw [no l, Nat.zero_mul]; exact Nat.zero_le _
  exact le_trans_w (le_trans_w many few) (Nat.le_of_eq (totalEq fun _ _ => (Nat.mul_one _).symm))

def upTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => upTo f t + f t

theorem totalUpTo {α : Type} (xs : List α) (f : α → Nat → Nat) : (t : Nat) →
    total xs (fun x => upTo (f x) t) = upTo (fun j => total xs (fun x => f x j)) t
  | 0 => totalZero fun _ _ => rfl
  | t+1 => (totalAdd xs (fun x => upTo (f x) t) (fun x => f x t)).trans
      (congrArg (· + _) (totalUpTo xs f t))

theorem upToLe {f g : Nat → Nat} (h : ∀ j, f j ≤ g j) : (t : Nat) → upTo f t ≤ upTo g t
  | 0 => Nat.le_refl 0
  | t+1 => add_le_add_w (upToLe h t) (h t)

theorem layers (h : Nat) : (t : Nat) →
    (t ≤ h → t ≤ upTo (fun j => tick (j+1 ≤ h)) t) ∧ (h ≤ t → h ≤ upTo (fun j => tick (j+1 ≤ h)) t)
  | 0 => ⟨fun _ => Nat.le_refl 0, fun k => k⟩
  | t+1 => by
    have ih := layers h t
    have full : t+1 ≤ h → t+1 ≤ upTo (fun j => tick (j+1 ≤ h)) (t+1) := fun k =>
      add_le_add_w (ih.1 (Nat.le_of_succ_le k)) (Nat.le_of_eq (yes k).symm)
    refine ⟨full, fun k => ?_⟩
    cases Nat.lt_or_ge t h with
    | inl l => exact le_trans_w k (full l)
    | inr l => exact le_trans_w (ih.2 l) (Nat.le_add_right _ _)

theorem lowerEnergy (d : Clean a) (h : Positive a) :
    lower a (hits a) ≤ upTo (fun j => level a (j+1)) (a.length - 1) := by
  unfold level
  rw [← totalUpTo]
  apply totalLe
  intro p hp
  by_cases l : Low p
  · rw [yes l, Nat.one_mul]
    have b := (layers (hits a p) (a.length - 1)).2 (Nat.pred_le_pred (hitsLow d h hp l))
    exact le_trans_w b (upToLe (fun j => tickLe fun k => ⟨l, k⟩) _)
  · rw [no l, Nat.zero_mul]; exact Nat.zero_le _

/-! The harmonic sum as an exact pair of integers. -/

/-- `harmDen k = (k+1)!`. -/
def harmDen : Nat → Nat
  | 0 => 1
  | t+1 => (t+2) * harmDen t

/-- `harmNum k / harmDen k = 1/2 + 1/3 + ... + 1/(k+1)`. -/
def harmNum : Nat → Nat
  | 0 => 0
  | t+1 => (t+2) * harmNum t + harmDen t

theorem harmDen_pos : (k : Nat) → 0 < harmDen k
  | 0 => Nat.zero_lt_succ 0
  | k+1 => Nat.mul_pos (Nat.zero_lt_succ _) (harmDen_pos k)

theorem harmonicSum {f : Nat → Nat} {m : Nat} : (k : Nat) →
    (∀ j, j < k → f j * (j+2) ≤ m) → harmDen k * upTo f k ≤ harmNum k * m
  | 0, _ => Nat.zero_le _
  | k+1, h => by
    change (k+2) * harmDen k * (upTo f k + f k) ≤ ((k+2) * harmNum k + harmDen k) * m
    rw [Nat.mul_add, rdistrib _ _ m, mulA (k+2) (harmDen k) (upTo f k), mulA (k+2) (harmNum k)]
    refine add_le_add_w (Nat.mul_le_mul_left _
      (harmonicSum k fun j l => h j (Nat.lt_succ_of_lt l))) ?_
    rw [Nat.mul_comm (k+2), mulA, Nat.mul_comm (k+2)]
    exact Nat.mul_le_mul_left _ (h k (Nat.lt_succ_self k))

/-- **Solymosi's bound for the multiplicative energy**, with `H_n - 1` as an exact fraction. -/
theorem solymosi_energy_bound {a s : List Nat} (d : Clean a) (h : Positive a) (ds : Clean s)
    (cover : Covers a Nat.add s) :
    harmDen (a.length - 1) * energy a ≤ harmDen (a.length - 1) * (a.length * a.length) +
      harmNum (a.length - 1) * (s.length * (s.length - 1)) := by
  have diag : total a (fun x => hits a (x,x)) = a.length * a.length :=
    (totalEq fun x hx => hitsDiag d (h x hx)).trans (totalConst a _)
  have half := le_trans_w (Nat.mul_le_mul_left (harmDen (a.length - 1)) (lowerEnergy d h))
    (harmonicSum (m := lower s (fun _ => 1)) (a.length - 1) fun j l =>
      levelBound d h cover (le_trans_w l (Nat.pred_le _)))
  unfold energy
  rw [split d (hitsSwap a), diag, ← triangle ds, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  exact Nat.add_le_add_left (add_le_add_w half half) _

/-- **Solymosi's sum-product theorem** in exact integers: for every finite set `a` of positive
integers, `s` covering the sums and `p` covering the products. -/
theorem solymosi_sum_product {a s p : List Nat} (d : Clean a) (h : Positive a) (ds : Clean s)
    (sums : Covers a Nat.add s) (dp : Clean p) (products : Covers a Nat.mul p) :
    harmDen (a.length - 1) * ((a.length * a.length) * (a.length * a.length)) ≤
      p.length * (harmDen (a.length - 1) * (a.length * a.length) +
        harmNum (a.length - 1) * (s.length * (s.length - 1))) := by
  refine le_trans_w (Nat.mul_le_mul_left _ (productBound dp products)) ?_
  rw [← mulA, Nat.mul_comm _ p.length, mulA]
  exact Nat.mul_le_mul_left _ (solymosi_energy_bound d h ds sums)

/-! The harmonic sum is at most the binary logarithm. -/

theorem dyadicBlock {q c k : Nat} (hq : q ≤ k+2) (h : q * harmNum k ≤ c * harmDen k) :
    (i : Nat) → q * harmNum (k+i) ≤ (c+i) * harmDen (k+i)
  | 0 => h
  | i+1 => by
    change q * ((k+i+2) * harmNum (k+i) + harmDen (k+i)) ≤ (c+i+1) * ((k+i+2) * harmDen (k+i))
    rw [Nat.mul_add, rdistrib (c+i), Nat.one_mul, ← mulA, ← mulA,
      Nat.mul_comm q, Nat.mul_comm (c+i), mulA, mulA]
    exact add_le_add_w (Nat.mul_le_mul_left _ (dyadicBlock hq h i))
      (Nat.mul_le_mul_right _ (le_trans_w hq (Nat.add_le_add_right (Nat.le_add_right k i) 2)))

theorem harmonicLog : (j k : Nat) → k+2 ≤ 2^(j+1) → harmNum k ≤ j * harmDen k
  | 0, 0, _ => Nat.zero_le _
  | 0, k+1, h => (Nat.not_succ_le_zero k (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))).elim
  | j+1, k, h => by
    cases Nat.le_total (k+2) (2^(j+1)) with
    | inl l => exact le_trans_w (harmonicLog j k l) (Nat.mul_le_mul_right _ (Nat.le_succ j))
    | inr l =>
      have two : 2 ≤ 2^(j+1) := Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (Nat.succ_le_succ (Nat.zero_le j))
      obtain ⟨b, hb⟩ := Nat.le.dest two
      rw [Nat.add_comm] at hb
      obtain ⟨i, rfl⟩ := Nat.le.dest (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (hb.symm ▸ l : b+2 ≤ k+2)))
      have small : i ≤ 2^(j+1) := by
        apply le_of_add_le_l (2^(j+1))
        rw [← Nat.mul_two, ← hb, Nat.add_right_comm, hb]
        exact h
      have base := harmonicLog j b (Nat.le_of_eq hb)
      have grow := dyadicBlock (Nat.le_of_eq hb.symm)
        (le_trans_w (Nat.mul_le_mul_left (2^(j+1)) base) (Nat.le_of_eq (mulA ..).symm)) i
      refine Nat.le_of_mul_le_mul_left (le_trans_w grow ?_) (pow2_pos (j+1))
      rw [← mulA]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_left small _)

theorem halfGo : (f u : Nat) → (hf : u < f) →
    Nat.div.go 2 (Nat.zero_lt_succ 1) f u hf * 2 ≤ u ∧
      u < (Nat.div.go 2 (Nat.zero_lt_succ 1) f u hf + 1) * 2
  | 0, u, hf => (Nat.not_succ_le_zero u hf).elim
  | f+1, u, hf => by
    rw [Nat.div.go]
    split
    · rename_i h
      have less : (u-2)+2 ≤ f := Nat.le_of_succ_le_succ ((putBack h).symm ▸ hf)
      have k := halfGo f (u-2) (Nat.le_of_succ_le less)
      rw [Nat.succ_mul (_ + 1), Nat.succ_mul]
      rw [Nat.succ_mul] at k
      exact ⟨le_trans_w (Nat.add_le_add_right k.1 2) (Nat.le_of_eq (putBack h)),
        Nat.lt_of_le_of_lt (Nat.le_of_eq (putBack h).symm) (Nat.add_lt_add_right k.2 2)⟩
    · exact ⟨Nat.zero_le _, Nat.lt_of_not_ge (by assumption)⟩

theorem half (n : Nat) : n / 2 * 2 ≤ n ∧ n < (n / 2 + 1) * 2 := by
  change Nat.div n 2 * 2 ≤ n ∧ n < (Nat.div n 2 + 1) * 2
  unfold Nat.div
  exact halfGo (n+1) n (Nat.lt_succ_self n)

theorem logStep : (k n : Nat) → n ≤ k → n < 2 ^ (Nat.rec (motive := fun _ => Nat → Nat)
    (fun _ => 0) (fun _ ih n => Bool.rec 0 (ih (n / 2)).succ (Nat.ble 2 n)) k n + 1)
  | 0, n, h => Nat.lt_of_le_of_lt h (Nat.zero_lt_succ 1)
  | k+1, n, h => by
    dsimp only
    cases e : Nat.ble 2 n with
    | false =>
      exact Nat.lt_of_not_ge fun l => Bool.noConfusion (e.symm.trans (Nat.ble_eq_true_of_le l))
    | true =>
      have small : n / 2 ≤ k := Nat.le_of_not_gt fun l => by
        have g := le_trans_w (Nat.mul_le_mul_right 2 l) (le_trans_w (half n).1 h)
        rw [Nat.mul_two] at g
        exact Nat.not_succ_le_zero k (le_of_add_le_l (k+1) g)
      have ih := logStep k (n/2) small
      refine Nat.lt_of_lt_of_le (half n).2 ?_
      exact Nat.mul_le_mul_right 2 ih

theorem logSpec (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := logStep n n (Nat.le_refl n)

theorem square (n : Nat) : n ^ 2 = n * n := congrArg (· * n) (Nat.one_mul n)

theorem fourth (n : Nat) : n ^ 4 = n * n * (n * n) := by
  rw [← square n, pow_add_w]

/-- **The logarithmic form**: `n^4 ≤ |P| (n^2 + log2 n * |S| (|S| - 1))` for every size `n`. -/
theorem solymosi_dyadic_sum_product {a s p : List Nat} (d : Clean a) (h : Positive a)
    (ds : Clean s) (sums : Covers a Nat.add s) (dp : Clean p) (products : Covers a Nat.mul p) :
    a.length ^ 4 ≤ p.length * (a.length ^ 2 +
      Nat.log2 a.length * (s.length * (s.length - 1))) := by
  have log : harmNum (a.length - 1) ≤ Nat.log2 a.length * harmDen (a.length - 1) := by
    have spec := logSpec a.length
    generalize Nat.log2 a.length = l at spec ⊢
    cases e : a.length with
    | zero => exact Nat.zero_le _
    | succ t => exact harmonicLog l t (by rw [e] at spec; exact spec)
  rw [fourth, square]
  refine Nat.le_of_mul_le_mul_left (le_trans_w (solymosi_sum_product d h ds sums dp products) ?_)
    (harmDen_pos (a.length - 1))
  rw [← mulA _ p.length, Nat.mul_comm _ p.length, mulA, Nat.mul_add (harmDen _),
    ← mulA (harmDen _) (Nat.log2 _), Nat.mul_comm (harmDen _) (Nat.log2 _)]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ log) _)

/-- **The Erdős–Szemerédi exponent `4/3`**: if at most `m` sums and at most `m` products occur
then `n^4 ≤ (1 + log2 n) m^3`. -/
theorem solymosi_four_thirds {a s p : List Nat} {m : Nat} (d : Clean a) (h : Positive a)
    (ds : Clean s) (sums : Covers a Nat.add s) (dp : Clean p) (products : Covers a Nat.mul p)
    (hs : s.length ≤ m) (hp : p.length ≤ m) :
    a.length ^ 4 ≤ (1 + Nat.log2 a.length) * m ^ 3 := by
  have size : a.length ≤ s.length := by
    have b := countBound d (fun _ => True) (fun x => x + x) (fun x hx _ => sums x hx x hx)
      (fun x _ _ y _ _ e => Nat.le_antisymm (halveLe (Nat.le_of_eq e)) (halveLe (Nat.le_of_eq e.symm)))
    rw [totalConst, yes True.intro, Nat.mul_one] at b
    exact b
  have n := le_trans_w size hs
  have e : (1 + Nat.log2 a.length) * m ^ 3 =
      m * (m * m + Nat.log2 a.length * (m * m)) := by
    change _ * (m ^ 2 * m) = _
    rw [← mulA, Nat.mul_comm _ m, square, rdistrib, Nat.one_mul]
  rw [e]
  refine le_trans_w (solymosi_dyadic_sum_product d h ds sums dp products) (mul_le_mul_w hp ?_)
  rw [square]
  exact add_le_add_w (mul_le_mul_w n n)
    (Nat.mul_le_mul_left _ (mul_le_mul_w hs (le_trans_w (Nat.pred_le _) hs)))

/-! The exact sets of sums and products, and two evaluated examples. -/

def put (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x = y then y :: ys else y :: put x ys

theorem putMem {x z : Nat} : {l : List Nat} → (z ∈ put x l ↔ z = x ∨ z ∈ l)
  | [] => ⟨fun h => by cases h with
      | head => exact .inl rfl
      | tail _ h => exact .inr h, fun h => by
      cases h with
      | inl h => exact h ▸ .head ..
      | inr h => cases h⟩
  | y :: ys => by
    by_cases e : x = y
    · rw [show put x (y :: ys) = y :: ys from ite_t e _ _]
      exact ⟨.inr, fun h => h.elim (fun k => k.trans e ▸ .head ..) id⟩
    · rw [show put x (y :: ys) = y :: put x ys from ite_f e _ _]
      constructor
      · intro h
        cases h with
        | head => exact .inr (.head ..)
        | tail _ h => exact (putMem.mp h).imp id (.tail _)
      · intro h
        cases h with
        | inl h => exact .tail _ (putMem.mpr (.inl h))
        | inr h =>
          cases h with
          | head => exact .head ..
          | tail _ h => exact .tail _ (putMem.mpr (.inr h))

theorem putClean {x : Nat} : {l : List Nat} → Clean l → Clean (put x l)
  | [], _ => ⟨(fun h => nomatch h : x ∉ []), True.intro⟩
  | y :: ys, h => by
    by_cases e : x = y
    · rw [show put x (y :: ys) = y :: ys from ite_t e _ _]; exact h
    · rw [show put x (y :: ys) = y :: put x ys from ite_f e _ _]
      exact ⟨fun k => (putMem.mp k).elim (fun i => e i.symm) h.1, putClean h.2⟩

def collect (op : Nat → Nat → Nat) : List Point → List Nat
  | [] => []
  | p :: ps => put (op p.1 p.2) (collect op ps)

/-- The set of all `op x y` with `x` and `y` in `a`, without repetition. -/
def image (op : Nat → Nat → Nat) (a : List Nat) : List Nat := collect op (points a)

theorem collectClean (op : Nat → Nat → Nat) : (ps : List Point) → Clean (collect op ps)
  | [] => True.intro
  | _ :: ps => putClean (collectClean op ps)

theorem imageClean (op : Nat → Nat → Nat) (a : List Nat) : Clean (image op a) :=
  collectClean op (points a)

theorem collectMem {op : Nat → Nat → Nat} {p : Point} {ps : List Point} (h : p ∈ ps) :
    op p.1 p.2 ∈ collect op ps := by
  induction h with
  | head => exact putMem.mpr (.inl rfl)
  | tail _ _ ih => exact putMem.mpr (.inr ih)

theorem imageCovers (op : Nat → Nat → Nat) (a : List Nat) : Covers a op (image op a) :=
  fun x hx y hy => collectMem (p := (x,y)) (gridMem.mpr ⟨hx, hy⟩)

/-- **Sum-product for the sets themselves**: `|A|^4 ≤ |A·A| (|A|^2 + log2 |A| · |A+A| (|A+A| - 1))`. -/
theorem solymosi_sets {a : List Nat} (d : Clean a) (h : Positive a) :
    a.length ^ 4 ≤ (image Nat.mul a).length * (a.length ^ 2 +
      Nat.log2 a.length * ((image Nat.add a).length * ((image Nat.add a).length - 1))) :=
  solymosi_dyadic_sum_product d h (imageClean ..) (imageCovers Nat.add a)
    (imageClean ..) (imageCovers Nat.mul a)

/-- The energy bound is an equality for one point. -/
theorem example_sharp : harmDen 0 * energy [1] = harmDen 0 * (1 * 1) + harmNum 0 * (1 * (1 - 1)) := rfl

/-- Positivity cannot be dropped: the energy bound fails for `{0, 1}`. -/
theorem boundary_zero : ¬ harmDen 1 * energy [0,1] ≤ harmDen 1 * (2 * 2) +
    harmNum 1 * ((image Nat.add [0,1]).length * ((image Nat.add [0,1]).length - 1)) := by
  decide +kernel

/-- The progression `1, ..., 8`: the energy, the product `|A·A| E` (at least `8^4 = 4096`), and the
exact slack of the energy bound with `|A+A| = 15`. -/
theorem example_ap : energy [1,2,3,4,5,6,7,8] = 160 ∧
    (image Nat.mul [1,2,3,4,5,6,7,8]).length * energy [1,2,3,4,5,6,7,8] = 30 * 160 ∧
    harmDen 7 * energy [1,2,3,4,5,6,7,8] + 10674720 =
      harmDen 7 * (8 * 8) + harmNum 7 *
        ((image Nat.add [1,2,3,4,5,6,7,8]).length * ((image Nat.add [1,2,3,4,5,6,7,8]).length - 1)) := by
  decide +kernel

/-- The geometric progression `1, 2, ..., 128`, with `|A·A| = 15` and `|A+A| = 36`. -/
theorem example_gp : energy [1,2,4,8,16,32,64,128] = 344 ∧
    (image Nat.mul [1,2,4,8,16,32,64,128]).length * energy [1,2,4,8,16,32,64,128] = 15 * 344 ∧
    harmDen 7 * energy [1,2,4,8,16,32,64,128] + 75983040 =
      harmDen 7 * (8 * 8) + harmNum 7 *
        ((image Nat.add [1,2,4,8,16,32,64,128]).length *
          ((image Nat.add [1,2,4,8,16,32,64,128]).length - 1)) := by
  decide +kernel

end SumProduct
