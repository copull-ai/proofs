set_option genInjectivity false
-- SPDX-License-Identifier: MIT

namespace Exchange

def digit (x : Bool) : Nat := bif x then 1 else 0

def toggle (x y a : Bool) : Bool := a ^^ (x && y)

theorem restore (x y a : Bool) : toggle x y (toggle x y a) = a := by
  cases x <;> cases y <;> cases a <;> rfl

theorem relativePhase (x y a : Bool) :
    digit a + digit (a ^^ x ^^ y) + 2 * (digit x * digit y) =
      digit (a ^^ x) + digit (a ^^ y) + 4 * (digit x * digit y * digit a) := by
  cases x <;> cases y <;> cases a <;> rfl

def first (a b c : Bool) := toggle b (a ^^ c) c

def second (b c d : Bool) := !(toggle c (b ^^ d) d ^^ c)

theorem firstSelect (a b c : Bool) : first a b c = (bif b then a else c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem secondSelect (b c d : Bool) : second b c d = (bif c then b else !d) := by
  cases b <;> cases c <;> cases d <;> rfl

theorem balanced (a b c d : Bool) :
    digit d + digit (bif b then a else c) + digit (bif c then b else !d) =
      1 + digit a * digit b + digit c * digit d := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem pairedPhase (n : Nat) (a b c d : Bool) :
    n * digit d + n * digit (first a b c) + n * digit (second b c d) =
      n + n * (digit a * digit b) + n * (digit c * digit d) := by
  rw [firstSelect, secondSelect, ← Nat.mul_add, ← Nat.mul_add, balanced,
    Nat.mul_add, Nat.mul_add, Nat.mul_one]

abbrev Label := List (Bool × Bool)

def join (p q : Label) : Label :=
  match p with
  | [] => q
  | a :: ps =>
    match q with
    | [] => a :: ps
    | b :: qs => (a.1 ^^ b.1, a.2 ^^ b.2) :: join ps qs

def sign (p q : Label) : Bool :=
  match p with
  | [] => false
  | a :: ps =>
    match q with
    | [] => false
    | b :: qs => (a.2 && b.1) ^^ sign ps qs

def cross (p q : Label) := sign p q ^^ sign q p

theorem swapBits (x y : Bool) : (x ^^ y) = (y ^^ x) := by
  cases x <;> cases y <;> rfl

theorem nestBits (x y z : Bool) : (x ^^ y ^^ z) = (x ^^ (y ^^ z)) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem shuffle (x y z t : Bool) :
    ((x ^^ y) ^^ (z ^^ t)) = ((x ^^ z) ^^ (y ^^ t)) := by
  rw [nestBits, ← nestBits y, swapBits y z, nestBits z y, ← nestBits]

theorem distributeRight (x y z : Bool) : ((x ^^ y) && z) = ((x && z) ^^ (y && z)) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem distributeLeft (x y z : Bool) : (x && (y ^^ z)) = ((x && y) ^^ (x && z)) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem voidRight (p : Label) : join p [] = p := by cases p <;> rfl

theorem signVoid (p : Label) : sign p [] = false := by cases p <;> rfl

theorem exchange (p q : Label) : join p q = join q p := by
  induction p generalizing q with
  | nil => exact (voidRight q).symm
  | cons a ps ih =>
    cases q with
    | nil => rfl
    | cons b qs =>
      change (a.1 ^^ b.1, a.2 ^^ b.2) :: join ps qs =
        (b.1 ^^ a.1, b.2 ^^ a.2) :: join qs ps
      rw [swapBits, swapBits a.2, ih]

theorem joinAssoc (p q r : Label) : join (join p q) r = join p (join q r) := by
  induction p generalizing q r with
  | nil => rfl
  | cons a ps ih =>
    cases q with
    | nil => rfl
    | cons b qs =>
      cases r with
      | nil => rw [voidRight, voidRight]
      | cons c rs =>
        change (a.1 ^^ b.1 ^^ c.1, a.2 ^^ b.2 ^^ c.2) :: join (join ps qs) rs =
          (a.1 ^^ (b.1 ^^ c.1), a.2 ^^ (b.2 ^^ c.2)) :: join ps (join qs rs)
        rw [nestBits, nestBits a.2, ih]

theorem evenLeft (x : Bool) : (false ^^ x) = x := by cases x <;> rfl

theorem evenRight (x : Bool) : (x ^^ false) = x := by cases x <;> rfl

theorem signJoin (p q r : Label) : sign (join p q) r = (sign p r ^^ sign q r) := by
  induction p generalizing q r with
  | nil => exact (evenLeft _).symm
  | cons a ps ih =>
    cases q with
    | nil => exact (evenRight _).symm
    | cons b qs =>
      cases r with
      | nil => rw [signVoid, signVoid, signVoid]; rfl
      | cons c rs =>
        change (((a.2 ^^ b.2) && c.1) ^^ sign (join ps qs) rs) =
          (((a.2 && c.1) ^^ sign ps rs) ^^ ((b.2 && c.1) ^^ sign qs rs))
        rw [distributeRight, ih, shuffle]

theorem joinSign (p q r : Label) : sign p (join q r) = (sign p q ^^ sign p r) := by
  induction p generalizing q r with
  | nil => rfl
  | cons a ps ih =>
    cases q with
    | nil => exact (evenLeft _).symm
    | cons b qs =>
      cases r with
      | nil => rw [voidRight, signVoid, evenRight]
      | cons c rs =>
        change ((a.2 && (b.1 ^^ c.1)) ^^ sign ps (join qs rs)) =
          (((a.2 && b.1) ^^ sign ps qs) ^^ ((a.2 && c.1) ^^ sign ps rs))
        rw [distributeLeft, ih, shuffle]

theorem crossJoin (p q r : Label) : cross p (join q r) = (cross p q ^^ cross p r) := by
  unfold cross
  rw [joinSign, signJoin, shuffle]

abbrev Signed := Label × Bool

def product (a b : Signed) : Signed := (join a.1 b.1, a.2 ^^ b.2 ^^ sign a.1 b.1)

theorem signs (a b c d e f : Bool) :
    (a ^^ b ^^ d ^^ c ^^ (e ^^ f)) = (a ^^ (b ^^ c ^^ f) ^^ (d ^^ e)) := by
  rw [nestBits (a ^^ b), swapBits d c, ← nestBits (a ^^ b), nestBits (a ^^ b ^^ c),
      swapBits e f, ← nestBits d, swapBits d f, nestBits f d, ← nestBits (a ^^ b ^^ c),
      nestBits a b, nestBits a]

theorem productAssoc (a b c : Signed) : product (product a b) c = product a (product b c) := by
  change (join (join a.1 b.1) c.1, a.2 ^^ b.2 ^^ sign a.1 b.1 ^^ c.2 ^^ sign (join a.1 b.1) c.1) =
    (join a.1 (join b.1 c.1), a.2 ^^ (b.2 ^^ c.2 ^^ sign b.1 c.1) ^^ sign a.1 (join b.1 c.1))
  rw [joinAssoc, signJoin, joinSign, signs]

theorem swapSign (x y d f : Bool) : (x ^^ y ^^ d) = (y ^^ x ^^ f ^^ (d ^^ f)) := by
  cases x <;> cases y <;> cases d <;> cases f <;> rfl

theorem productSwap (a b : Signed) :
    product a b = ((product b a).1, (product b a).2 ^^ cross a.1 b.1) := by
  change (join a.1 b.1, a.2 ^^ b.2 ^^ sign a.1 b.1) =
    (join b.1 a.1, b.2 ^^ a.2 ^^ sign b.1 a.1 ^^ (sign a.1 b.1 ^^ sign b.1 a.1))
  rw [exchange, swapSign a.2 b.2 _ (sign b.1 a.1)]

def bracket {A : Type} (mul sub : A → A → A) (a b : A) := sub (mul a b) (mul b a)

def Basis {A : Type} (mul sub : A → A → A) (onAxis : Label → A → Prop) : Prop :=
  (∀ p q a b, onAxis p a → onAxis q b → onAxis (join p q) (mul a b)) ∧
  (∀ p a b, onAxis p a → onAxis p b → onAxis p (sub a b)) ∧
  (∀ p q a b, onAxis p a → onAxis q b → cross p q = false → mul a b = mul b a)

def Bounds {A : Type} (mul sub : A → A → A) (weight : A → Nat) : Prop :=
  (∀ a, weight (sub a a) = 0) ∧
  (∀ a b, weight (sub a b) ≤ weight a + weight b) ∧
  (∀ a b, weight (mul a b) ≤ weight a * weight b)

def charge (p q : Label) (s t : Nat) : Nat := bif cross p q then 2 * (s * t) else 0

theorem single {A : Type} {mul sub : A → A → A} {onAxis : Label → A → Prop}
    {weight : A → Nat} (rep : Basis mul sub onAxis) (size : Bounds mul sub weight)
    {p q : Label} {a b : A} (ha : onAxis p a) (hb : onAxis q b)
    {t : Nat} (ht : weight b ≤ t) :
    onAxis (join p q) (bracket mul sub a b) ∧
      weight (bracket mul sub a b) ≤ charge p q (weight a) t := by
  unfold bracket charge
  constructor
  · apply rep.2.1
    · exact rep.1 p q a b ha hb
    · rw [exchange]
      exact rep.1 q p b a hb ha
  · cases h : cross p q with
    | false =>
      rw [rep.2.2 p q a b ha hb h, size.1]
      exact Nat.le_refl 0
    | true =>
      change weight (sub (mul a b) (mul b a)) ≤ 2 * (weight a * t)
      rw [Nat.two_mul]
      have h' := Nat.mul_le_mul_left (weight a) ht
      apply Nat.le_trans (size.2.1 _ _)
      apply Nat.add_le_add (Nat.le_trans (size.2.2 a b) h')
      rw [Nat.mul_comm]
      exact Nat.le_trans (size.2.2 b a) (Nat.mul_le_mul_right _ ht)

def Linear {A : Type} (zero : A) (add : A → A → A) (f : A → A) : Prop :=
  f zero = zero ∧ ∀ a b, f (add a b) = add (f a) (f b)

def Bilinear {A : Type} (zero : A) (add op : A → A → A) : Prop :=
  (∀ b, Linear zero add (fun a => op a b)) ∧ (∀ a, Linear zero add (op a))

def complete {A : Type} (zero : A) (add : A → A → A) : List (Label × A) → A
  | [] => zero
  | x :: xs => add x.2 (complete zero add xs)

def evolve {A : Type} (zero : A) (add op : A → A → A) :
    List (List (Label × A)) → A → A
  | [], b => b
  | xs :: tail, b => evolve zero add op tail (op (complete zero add xs) b)

theorem cascadeLinear {A : Type} {zero : A} {add op : A → A → A}
    (bil : Bilinear zero add op) (rows : List (List (Label × A))) :
    Linear zero add (evolve zero add op rows) := by
  induction rows with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons xs tail ih =>
    have step := bil.2 (complete zero add xs)
    constructor
    · change evolve zero add op tail (op (complete zero add xs) zero) = zero
      rw [step.1, ih.1]
    · intro a b
      change evolve zero add op tail (op (complete zero add xs) (add a b)) = _
      rw [step.2, ih.2]
      rfl

def total {A : Type} (cost : Label → A → Nat) : List (Label × A) → Nat
  | [] => 0
  | x :: xs => cost x.1 x.2 + total cost xs

def budget {A : Type} (weight : A → Nat) :
    List (List (Label × A)) → Label → Nat → Nat
  | [], _, t => t
  | xs :: tail, q, t => total
      (fun p a => budget weight tail (join p q) (charge p q (weight a) t)) xs

def admissible {A : Type} (onAxis : Label → A → Prop) (xs : List (Label × A)) : Prop :=
  ∀ x, x ∈ xs → onAxis x.1 x.2

theorem linearEstimate {A : Type} {zero : A} {add : A → A → A}
    {weight : A → Nat} (hz : weight zero = 0)
    (triangle : ∀ a b, weight (add a b) ≤ weight a + weight b)
    {f : A → A} (lin : Linear zero add f) {cost : Label → A → Nat}
    (xs : List (Label × A)) (localBound : ∀ x, x ∈ xs → weight (f x.2) ≤ cost x.1 x.2) :
    weight (f (complete zero add xs)) ≤ total cost xs := by
  induction xs with
  | nil =>
    change weight (f zero) ≤ 0
    rw [lin.1, hz]
    exact Nat.le_refl _
  | cons x xs ih =>
    change weight (f (add x.2 (complete zero add xs))) ≤ cost x.1 x.2 + total cost xs
    rw [lin.2]
    exact Nat.le_trans (triangle _ _) (Nat.add_le_add
      (localBound x (.head _)) (ih fun y hy => localBound y (.tail _ hy)))

theorem cascadeBound {A : Type} {zero : A} {add mul sub : A → A → A}
    {weight : A → Nat} {onAxis : Label → A → Prop}
    (rep : Basis mul sub onAxis) (size : Bounds mul sub weight)
    (bil : Bilinear zero add (bracket mul sub))
    (hz : weight zero = 0) (triangle : ∀ a b, weight (add a b) ≤ weight a + weight b)
    (rows : List (List (Label × A))) (valid : ∀ xs, xs ∈ rows → admissible onAxis xs)
    {q : Label} {b : A} (hb : onAxis q b) {t : Nat} (ht : weight b ≤ t) :
    weight (evolve zero add (bracket mul sub) rows b) ≤ budget weight rows q t := by
  induction rows generalizing q b t with
  | nil => exact ht
  | cons xs tail ih =>
    let follow := evolve zero add (bracket mul sub) tail
    have chain : Linear zero add follow := cascadeLinear bil tail
    have lin : Linear zero add (fun a => follow (bracket mul sub a b)) := by
      have l := bil.1 b
      constructor
      · change follow (bracket mul sub zero b) = zero
        exact (congrArg follow l.1).trans chain.1
      · intro a u
        change follow (bracket mul sub (add a u) b) = _
        exact (congrArg follow (l.2 a u)).trans (chain.2 _ _)
    let cost := fun (p : Label) (a : A) =>
      budget weight tail (join p q) (charge p q (weight a) t)
    apply linearEstimate hz triangle lin (cost := cost) xs
    intro x hx
    have hs := single rep size (valid xs (.head _) x hx) hb ht
    exact ih (fun ys hy => valid ys (.tail _ hy)) hs.1 hs.2

theorem nestedBound {A : Type} {zero : A} {add mul sub : A → A → A}
    {weight : A → Nat} {onAxis : Label → A → Prop}
    (rep : Basis mul sub onAxis) (size : Bounds mul sub weight)
    (bil : Bilinear zero add (bracket mul sub))
    (hz : weight zero = 0) (triangle : ∀ a b, weight (add a b) ≤ weight a + weight b)
    (rows : List (List (Label × A))) (valid : ∀ xs, xs ∈ rows → admissible onAxis xs)
    (seed : List (Label × A)) (h : admissible onAxis seed) :
    weight (evolve zero add (bracket mul sub) rows (complete zero add seed)) ≤
      total (fun q b => budget weight rows q (weight b)) seed :=
  linearEstimate hz triangle (cascadeLinear bil rows) seed fun x hx =>
    cascadeBound rep size bil hz triangle rows valid (h x hx) (Nat.le_refl _)

def repeatStep {A : Type} (f : A → A) (initial : A) : Nat → A
  | 0 => initial
  | n+1 => f (repeatStep f initial n)

def Close {A : Type} (d : A → A → Nat) (f g : A → A) (k : Nat) : Prop :=
  ∀ x, d (f x) (g x) ≤ k

def Triangle {A : Type} (d : A → A → Nat) : Prop :=
  ∀ x y z, d x z ≤ d x y + d y z

theorem chainClose {A : Type} {d : A → A → Nat} {f g h : A → A} {a b : Nat}
    (triangle : Triangle d) (firstBound : Close d f g a) (lastBound : Close d g h b) :
    Close d f h (a + b) :=
  fun x => Nat.le_trans (triangle _ (g x) _) (Nat.add_le_add (firstBound x) (lastBound x))

theorem telescope {A : Type} {d : A → A → Nat} {f g : A → A} {k : Nat}
    (triangle : Triangle d) (diagonal : ∀ x, d x x = 0)
    (stable : ∀ x y, d (f x) (f y) ≤ d x y)
    (row : Close d f g k) (x : A) (n : Nat) :
    d (repeatStep f x n) (repeatStep g x n) ≤ k * n := by
  induction n with
  | zero =>
    change d x x ≤ 0
    rw [diagonal]
    exact Nat.le_refl _
  | succ n ih =>
    rw [Nat.mul_succ]
    exact Nat.le_trans (triangle _ (f (repeatStep g x n)) _)
      (Nat.add_le_add (Nat.le_trans (stable _ _) ih) (row _))

def localCap (paired : Bool) : Nat := bif paired then 20018025877 else 15017197146

def cap (paired : Bool) : Nat := (177292993108 + 10375780077 + localCap paired) * 4240

theorem capValues : cap true = 880592028022880 ∧ cap false = 859388514203440 :=
  ⟨rfl, rfl⟩

theorem spinError {A : Type} {d : A → A → Nat} {ideal formula words circuit : A → A}
    (triangle : Triangle d) (diagonal : ∀ x, d x x = 0)
    (stable : ∀ x y, d (ideal x) (ideal y) ≤ d x y)
    (paired : Bool) (split : Close d ideal formula 177292993108)
    (onsite : Close d formula words 10375780077)
    (bonds : Close d words circuit (localCap paired)) (x : A) :
    d (repeatStep ideal x 4240) (repeatStep circuit x 4240) ≤ cap paired ∧
      cap paired ≤ 1000000000000000 := by
  constructor
  · exact telescope triangle diagonal stable
      (chainClose triangle (chainClose triangle split onsite) bonds) x 4240
  · cases paired
    · rw [capValues.2]
      decide
    · rw [capValues.1]
      decide

def pairUse (w : Nat) : Nat × Nat := (3*w + 16, 2*(w+4))

def parallelUse (w : Nat) : Nat × Nat := (w+8, w+4)

def bonds (paired : Bool) (w : Nat) : Nat × Nat :=
  bif paired then (25 * (pairUse w).1, (pairUse w).2)
  else (50 * (parallelUse w).1, (parallelUse w).2)

def tally (paired : Bool) : List Nat → Nat × Nat
  | [] => (2 * (10608 + 10613 + 10537), 2 * (113 + 109 + 109))
  | w :: ws =>
    let k := tally paired ws
    let r := bonds paired w
    (r.1 + k.1, r.2 + k.2)

def exchangeWords : List Nat :=
  [107,107,105,104,109,109,109,104,107,105,107,104,109,109,109,104,105,107,107]

def ledger (paired : Bool) : Nat × Nat :=
  let step := tally paired exchangeWords
  (4240 * step.1, 4240 * step.2)

theorem tallyExact : ledger true = (946117840, 20640320) ∧
    ledger false = (731255840, 11723600) := ⟨rfl, rfl⟩

def axis {K A : Type} (value : K → Label → A) (p : Label) (a : A) : Prop :=
  ∃ c, value c p = a

theorem equalSigns {p q : Label} (h : cross p q = false) : sign p q = sign q p := by
  unfold cross at h
  cases h₁ : sign p q <;> cases h₂ : sign q p <;> rw [h₁, h₂] at h <;> first | rfl | cases h

theorem representation {K A : Type} (value : K → Label → A) (twist : K → K → Bool → K)
    (minus : K → K → K) (mul sub : A → A → A)
    (sym : ∀ c d b, twist c d b = twist d c b)
    (times : ∀ c d p q, mul (value c p) (value d q) =
      value (twist c d (sign p q)) (join p q))
    (diff : ∀ c d p, sub (value c p) (value d p) = value (minus c d) p) :
    Basis mul sub (axis value) := by
  constructor
  · intro p q a b ha hb
    obtain ⟨c, rfl⟩ := ha
    obtain ⟨d, rfl⟩ := hb
    exact ⟨_, (times c d p q).symm⟩
  constructor
  · intro p a b ha hb
    obtain ⟨c, rfl⟩ := ha
    obtain ⟨d, rfl⟩ := hb
    exact ⟨_, (diff c d p).symm⟩
  · intro p q a b ha hb h
    obtain ⟨c, rfl⟩ := ha
    obtain ⟨d, rfl⟩ := hb
    rw [times, times, sym c d, equalSigns h, exchange]

theorem commutatorBound {K A : Type} {zero : A} {add mul sub : A → A → A}
    {weight : A → Nat} (value : K → Label → A)
    (twist : K → K → Bool → K) (minus : K → K → K)
    (sym : ∀ c d b, twist c d b = twist d c b)
    (times : ∀ c d p q, mul (value c p) (value d q) =
      value (twist c d (sign p q)) (join p q))
    (diff : ∀ c d p, sub (value c p) (value d p) = value (minus c d) p)
    (size : Bounds mul sub weight) (bil : Bilinear zero add (bracket mul sub))
    (hz : weight zero = 0) (triangle : ∀ a b, weight (add a b) ≤ weight a + weight b)
    (rows : List (List (Label × A))) (valid : ∀ xs, xs ∈ rows → admissible (axis value) xs)
    (seed : List (Label × A)) (h : admissible (axis value) seed) :
    weight (evolve zero add (bracket mul sub) rows (complete zero add seed)) ≤
      total (fun q b => budget weight rows q (weight b)) seed :=
  nestedBound (representation value twist minus mul sub sym times diff)
    size bil hz triangle rows valid seed h

end Exchange
