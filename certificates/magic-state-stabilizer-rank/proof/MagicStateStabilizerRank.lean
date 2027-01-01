set_option genInjectivity false

/- Natsuki Yamaguchi (Copull) | https://copull.ai
   https://github.com/copull-ai/proofs
   SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
   No patent license is granted. -/

/- Frames, scaled rays and finite dictionary rank -/

namespace MagicRank
noncomputable section

/-- Ternary addition describes an affine binary space without an origin. -/
abbrev Frame (X : Type) := X → X → X → X

def Affine {X Y : Type} (p : Frame X) (q : Frame Y) (j : Y → X) : Prop :=
  ∀ a b c, j (q a b c) = p (j a) (j b) (j c)

/-- The four even and four odd vertices of a binary cube have equal
    amplitude products on the support. Repeated directions are allowed. -/
def Cube {X K : Type} [Mul K] (p : Frame X) (f : X → K) (a b c d : X) : Prop :=
  (f a * f (p a b c)) * (f (p a b d) * f (p a c d)) =
    (f b * f c) * (f d * f (p b c d))

/-- Scaled quadratic rays, including the zero column for padding. -/
def Ray {X K : Type} [Zero K] [Mul K] (p : Frame X) (f : X → K) : Prop :=
  (∀ a b c, f a ≠ 0 → f b ≠ 0 → f c ≠ 0 → f (p a b c) ≠ 0) ∧
  ∀ a b c d, f a ≠ 0 → f b ≠ 0 → f c ≠ 0 → f d ≠ 0 → Cube p f a b c d

/-- The dictionary includes the coefficient of each column.
    The equalities are pointwise, including at a missing support point. -/
def Fits {X K : Type} [Zero K] [Add K] (D : (X → K) → Prop) :
    Nat → (X → K) → Prop :=
  Nat.rec (motive := fun _ => (X → K) → Prop) (fun f => ∀ x, f x = 0)
    (fun _ prev f => ∃ a b, D a ∧ prev b ∧ ∀ x, f x = a x + b x)

def Exact {X K : Type} [Zero K] [Add K] (D : (X → K) → Prop)
    (n : Nat) (f : X → K) : Prop :=
  Fits D (n+1) f ∧ ¬ Fits D n f

def Image {X Y K : Type} (D : (X → K) → Prop) (P : (X → K) → Y → K)
    (f : Y → K) : Prop :=
  ∃ a, D a ∧ ∀ y, f y = P a y

def Linear {X Y K : Type} [Zero K] [Add K] (P : (X → K) → Y → K) : Prop :=
  (∀ f, (∀ x, f x = 0) → ∀ y, P f y = 0) ∧
  ∀ f a b, (∀ x, f x = a x + b x) → ∀ y, P f y = P a y + P b y

end
end MagicRank

/- Linear images, quotient lifting and affine slices -/

namespace MagicRank
noncomputable section
variable {X Y K : Type} [Zero K] [Add K] {D E : (X → K) → Prop}

theorem image_exact (P : (X → K) → Y → K) (hp : Linear P)
    (n : Nat) (g : Y → K) :
    Fits (Image D P) n g ↔ ∃ f, Fits D n f ∧ ∀ y, g y = P f y := by
  induction n generalizing g with
  | zero =>
    constructor
    · intro hg
      exact ⟨fun _ => 0, fun _ => rfl,
        fun y => (hg y).trans (hp.1 _ (fun _ => rfl) y).symm⟩
    · rintro ⟨f, hf, he⟩ y
      exact (he y).trans (hp.1 f hf y)
  | succ n ih =>
    constructor
    · rintro ⟨a, b, ⟨u, hu, ha⟩, hb, he⟩
      obtain ⟨v, hv, h⟩ := (ih b).mp hb
      refine ⟨fun x => u x + v x, ⟨u, v, hu, hv, fun _ => rfl⟩, ?_⟩
      intro y
      rw [he y, ha y, h y]
      exact (hp.2 _ u v (fun _ => rfl) y).symm
    · rintro ⟨f, ⟨u, v, hu, hv, h⟩, he⟩
      exact ⟨P u, P v, ⟨u, hu, fun _ => rfl⟩,
        (ih _).mpr ⟨v, hv, fun _ => rfl⟩, fun y => (he y).trans (hp.2 f u v h y)⟩

/-- Each kernel contains one direction of the dictionary, and all
    directions are tested. The reverse implication lifts the residual. -/
theorem exclusion {I : Type} (P : I → (X → K) → Y → K)
    (hp : ∀ i, Linear (P i)) (left : ∀ a : K, 0 + a = a)
    (hit : ∀ a, D a → ∃ i, ∀ y, P i a y = 0)
    (fiber : ∀ i f b, (∀ y, P i f y = P i b y) → ∃ a, D a ∧ ∀ x, f x = a x + b x)
    (n : Nat) (f : X → K) :
    (¬ Fits D (n+1) f) ↔ ∀ i, ¬ Fits (Image D (P i)) n (P i f) := by
  constructor
  · intro no i hi
    obtain ⟨b, hb, eq⟩ := (image_exact _ (hp i) _ _).mp hi
    obtain ⟨a, ha, he⟩ := fiber i f b eq
    exact no ⟨a, b, ha, hb, he⟩
  · rintro all ⟨a, b, ha, hb, he⟩
    obtain ⟨i, hi⟩ := hit a ha
    apply all i
    apply (image_exact _ (hp i) _ _).mpr
    refine ⟨b, hb, ?_⟩
    intro y
    rw [(hp i).2 f a b he y, hi y, left]

theorem widen (h : ∀ v, D v → E v) (n : Nat) (f : X → K)
    (hf : Fits D n f) : Fits E n f := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih =>
    obtain ⟨u, v, hu, hv, he⟩ := hf
    exact ⟨u, v, h u hu, ih v hv, he⟩

variable [Mul K] {p : Frame X} {q : Frame Y}

omit [Add K] in
theorem ray_pull {j : Y → X} (hj : Affine p q j)
    {f : X → K} (hf : Ray p f) {g : Y → K} (hg : ∀ y, g y = f (j y)) :
    Ray q g := by
  have move (y : Y) (ne : g y ≠ 0) : f (j y) ≠ 0 :=
    fun e => ne ((hg y).trans e)
  constructor
  · intro a b c ha hb hc
    rw [hg, hj]
    exact hf.1 _ _ _ (move _ ha) (move _ hb) (move _ hc)
  · intro a b c d ha hb hc hd
    unfold Cube
    rw [hg a, hg (q a b c), hg (q a b d), hg (q a c d), hg b, hg c, hg d,
        hg (q b c d), hj, hj, hj, hj]
    exact hf.2 _ _ _ _ (move _ ha) (move _ hb) (move _ hc) (move _ hd)

/-- Pulling back an arbitrary number of summands loses no upper bound. -/
theorem slice {j : Y → X} (hj : Affine p q j) {f : X → K} {n : Nat}
    (h : Fits (Ray p) n f) : Fits (Ray q) n (fun y => f (j y)) := by
  let P (v : X → K) (y : Y) := v (j y)
  have lin : Linear P := ⟨fun _ e y => e (j y), fun _ _ _ e y => e (j y)⟩
  have hr : ∀ g, Image (Ray p) P g → Ray q g := by
    rintro g ⟨u, hu, he⟩
    exact ray_pull hj hu he
  exact widen hr n _ ((image_exact P lin n _).mpr ⟨f, h, fun _ => rfl⟩)

theorem one_ray (right : ∀ a : K, a + 0 = a) {f : X → K}
    (h : Fits (Ray p) 1 f) : Ray p f := by
  obtain ⟨a, b, ha, hb, he⟩ := h
  have same (x : X) : f x = a x := by rw [he x, hb x, right]
  exact ray_pull (p := p) (j := fun x => x) (fun _ _ _ => rfl) ha same

end
end MagicRank

/- Gaussian amplitudes and the two elementary ranks -/

namespace MagicRank
noncomputable section

def Gaussian := Int × Int

noncomputable def gauss (a b : Int) : Gaussian := (a, b)

noncomputable instance : Zero Gaussian := ⟨gauss 0 0⟩
noncomputable instance : Add Gaussian :=
  ⟨fun a b => gauss (a.1 + b.1) (a.2 + b.2)⟩
noncomputable instance : Mul Gaussian :=
  ⟨fun a b => gauss (a.1 * b.1 - a.2 * b.2) (a.1 * b.2 + a.2 * b.1)⟩

theorem add_zero (a : Gaussian) : a + 0 = a := by
  change gauss (a.1 + 0) (a.2 + 0) = a
  rw [Int.add_zero, Int.add_zero]
  rfl

variable {X Y : Type}

noncomputable def join (p : Frame X) (q : Frame Y) : Frame (X × Y) :=
  fun a b c => (p a.1 b.1 c.1, q a.2 b.2 c.2)

noncomputable def bit : Frame Bool := fun a b c => (a ^^ b) ^^ c

def Flat (p : Frame X) (s : X → Bool) : Prop :=
  ∀ a b c, s a = true → s b = true → s c = true → s (p a b c) = true

noncomputable def level (s : X → Bool) (k : Gaussian) (x : X) : Gaussian :=
  if s x then k else 0

theorem level_ray {p : Frame X} {s : X → Bool} (hs : Flat p s) (k : Gaussian) :
    Ray p (level s k) := by
  have inside (x : X) (h : level s k x ≠ 0) : s x = true := by
    cases t : s x with
    | false => exact False.elim (h (by unfold level; rw [t]; rfl))
    | true => rfl
  have mass (x : X) (h : s x = true) : level s k x = k := by
    unfold level
    rw [h]
    rfl
  constructor
  · intro a b c ha hb hc
    have e := inside _ ha
    rw [mass _ (hs _ _ _ e (inside _ hb) (inside _ hc)), ← mass _ e]
    exact ha
  · intro a b c d ha hb hc hd
    have i := inside _ ha
    have j := inside _ hb
    have l := inside _ hc
    have r := inside _ hd
    unfold Cube
    rw [mass _ i, mass _ j, mass _ l, mass _ r, mass _ (hs _ _ _ i j l),
        mass _ (hs _ _ _ i j r), mass _ (hs _ _ _ i l r), mass _ (hs _ _ _ j l r)]

theorem full_ray (p : Frame X) (k : Gaussian) : Ray p (fun _ => k) :=
  level_ray (p := p) (s := fun _ => true) (fun _ _ _ _ _ _ => rfl) k

theorem term {p : Frame X} {f : X → Gaussian} (hf : Ray p f) :
    Fits (Ray p) 1 f :=
  ⟨f, fun _ => 0, hf, fun _ => rfl, fun x => (add_zero (f x)).symm⟩

noncomputable def plane : Frame (Bool × Bool) := join bit bit
noncomputable def space : Frame (Bool × Bool × Bool) := join bit plane
noncomputable def pair (x : Bool × Bool) : Bool := x.1 && x.2
noncomputable def triple (x : Bool × Bool × Bool) : Bool := x.1 && pair x.2

theorem both {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b
  · cases h
  · cases h
  · cases h
  · exact ⟨rfl, rfl⟩

theorem cross_flat {p : Frame X} {q : Frame Y} {s : X → Bool} {t : Y → Bool}
    (hs : Flat p s) (ht : Flat q t) :
    Flat (join p q) (fun z => s z.1 && t z.2) := by
  intro a b c ha hb hc
  change (s (p a.1 b.1 c.1) && t (q a.2 b.2 c.2)) = true
  rw [hs _ _ _ (both ha).1 (both hb).1 (both hc).1,
      ht _ _ _ (both ha).2 (both hb).2 (both hc).2]
  rfl

theorem bit_flat : Flat bit (fun a => a) := by
  intro a b c ha hb hc
  cases ha
  cases hb
  cases hc
  rfl

theorem pair_flat : Flat plane pair := cross_flat bit_flat bit_flat
theorem triple_flat : Flat space triple := cross_flat bit_flat pair_flat

noncomputable def cs (x : Bool × Bool) : Gaussian := if pair x then gauss 0 1 else gauss 1 0
noncomputable def ccz (x : Bool × Bool × Bool) : Gaussian := if triple x then gauss (-1) 0 else gauss 1 0

theorem first_ne (b : Int) : gauss 1 b ≠ 0 := by
  intro h
  have e : (1 : Int) = 0 := congrArg (fun x : Gaussian => x.1) h
  cases e

theorem opposite : gauss 1 0 ≠ gauss (-1) 0 := by
  intro h
  have e : (1 : Int) = -1 := congrArg (fun x : Gaussian => x.1) h
  cases e

theorem cs_rank : Exact (Ray plane) 1 cs := by
  constructor
  · refine ⟨fun _ => gauss 1 0, level pair (gauss (-1) 1), full_ray _ _,
      term (level_ray pair_flat _), ?_⟩
    intro x
    unfold cs level
    cases pair x <;> rfl
  · intro h
    have bad := (one_ray add_zero h).2 (false,false) (true,false)
      (true,false) (false,true) (first_ne 0) (first_ne 0) (first_ne 0) (first_ne 0)
    exact opposite bad.symm

theorem ccz_rank : Exact (Ray space) 1 ccz := by
  constructor
  · refine ⟨fun _ => gauss 1 0, level triple (gauss (-2) 0), full_ray _ _,
      term (level_ray triple_flat _), ?_⟩
    intro x
    unfold ccz level
    cases triple x <;> rfl
  · intro h
    have bad := (one_ray add_zero h).2 (false,false,false) (true,false,false)
      (false,true,false) (false,false,true) (first_ne 0) (first_ne 0) (first_ne 0) (first_ne 0)
    exact opposite bad

end
end MagicRank

/- Two-copy Gaussian identities -/

namespace MagicRank
noncomputable section

noncomputable def evenFour (a b c d : Bool) : Bool := (a ^^ b) ^^ (c ^^ d)

def Balanced {X : Type} (p : Frame X) (s : X → Bool) : Prop :=
  ∀ a b c d,
    evenFour (s a) (s (p a b c)) (s (p a b d)) (s (p a c d)) =
    evenFour (s b) (s c) (s d) (s (p b c d))

theorem pair_balance : Balanced plane pair := by
  have h : ∀ a b c d e f g h : Bool,
      evenFour (pair (a,b)) (pair (plane (a,b) (c,d) (e,f)))
        (pair (plane (a,b) (c,d) (g,h))) (pair (plane (a,b) (e,f) (g,h))) =
      evenFour (pair (c,d)) (pair (e,f)) (pair (g,h))
        (pair (plane (c,d) (e,f) (g,h))) := by decide
  exact fun a b c d => h a.1 a.2 b.1 b.2 c.1 c.2 d.1 d.2

theorem distribute : ∀ a b c d u v w z : Bool,
    evenFour (a ^^ u) (b ^^ v) (c ^^ w) (d ^^ z) =
    (evenFour a b c d ^^ evenFour u v w z) := by decide

noncomputable def signed (a : Bool) : Gaussian := if a then gauss (-1) 1 else gauss 1 (-1)

theorem signs (a b c d : Bool) :
    (signed a * signed b) * (signed c * signed d) =
      (if evenFour a b c d then gauss 4 0 else gauss (-4) 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

variable {X Y : Type} {p : Frame X} {q : Frame Y}

theorem signed_product {s : X → Bool} {t : Y → Bool}
    (hs : Balanced p s) (ht : Balanced q t) :
    Ray (join p q) (fun u => signed (s u.1 ^^ t u.2)) := by
  constructor
  · intro a b c _ _ _
    have nz (r : Bool) : signed r ≠ 0 := by
      cases r
      · exact first_ne _
      · intro e
        have h : (-1 : Int) = 0 := congrArg (fun x : Gaussian => x.1) e
        cases h
    exact nz _
  · intro a b c d _ _ _ _
    unfold Cube
    dsimp only [join]
    rw [signs, signs, distribute, distribute, hs, ht]

noncomputable def csPair (x : (Bool × Bool) × (Bool × Bool)) : Gaussian :=
  gauss 2 0 * (cs x.1 * cs x.2)

noncomputable def cczPair (x : (Bool × Bool × Bool) × (Bool × Bool × Bool)) : Gaussian :=
  ccz x.1 * ccz x.2

theorem cs_three : Fits (Ray (join plane plane)) 3 csPair := by
  let a := fun x : (Bool × Bool) × (Bool × Bool) => signed (pair x.1 ^^ pair x.2)
  let b := level (fun x : (Bool × Bool) × (Bool × Bool) => pair x.1 && pair x.2) (gauss (-4) 0)
  refine ⟨fun _ => gauss 1 1, fun x => a x + b x, full_ray _ _,
    ⟨a, b, signed_product pair_balance pair_balance,
      term (level_ray (cross_flat pair_flat pair_flat) _), fun _ => rfl⟩, ?_⟩
  intro x
  have row (i j : Bool) :
      gauss 2 0 * ((if i then gauss 0 1 else gauss 1 0) *
        (if j then gauss 0 1 else gauss 1 0)) =
      gauss 1 1 + (signed (i ^^ j) + (if i && j then gauss (-4) 0 else 0)) := by
    cases i <;> cases j <;> rfl
  exact row (pair x.1) (pair x.2)

theorem ccz_four : Fits (Ray (join space space)) 4 cczPair := by
  let a := level (fun x : (Bool × Bool × Bool) × (Bool × Bool × Bool) =>
    triple x.1 && true) (gauss (-2) 0)
  let b := level (fun x : (Bool × Bool × Bool) × (Bool × Bool × Bool) =>
    true && triple x.2) (gauss (-2) 0)
  let c := level (fun x : (Bool × Bool × Bool) × (Bool × Bool × Bool) =>
    triple x.1 && triple x.2) (gauss 4 0)
  have constant : Flat space (fun _ => true) := fun _ _ _ _ _ _ => rfl
  refine ⟨fun _ => gauss 1 0, fun x => a x + (b x + c x), full_ray _ _,
    ⟨a, fun x => b x + c x, level_ray (cross_flat triple_flat constant) _,
      ⟨b, c, level_ray (cross_flat constant triple_flat) _,
        term (level_ray (cross_flat triple_flat triple_flat) _), fun _ => rfl⟩,
      fun _ => rfl⟩, ?_⟩
  intro x
  have row (i j : Bool) :
      (if i then gauss (-1) 0 else gauss 1 0) *
      (if j then gauss (-1) 0 else gauss 1 0) = gauss 1 0 +
      ((if i && true then gauss (-2) 0 else 0) +
      ((if true && j then gauss (-2) 0 else 0) +
      (if i && j then gauss 4 0 else 0))) := by
    cases i <;> cases j <;> rfl
  exact row (triple x.1) (triple x.2)

end
end MagicRank

/- The bounded comparison and its exact interpretation -/

namespace MagicRank

/-- Status two marks an input outside the proved product range.
    Status one proves strict dominance, status zero includes equality. -/
def rowStatus (d k b : UInt64) : UInt64 :=
  if d < 65536 then
    if k < 65536 then
      if b < 65536 then
        if k * k * b < d * d then 1 else 0
      else 2
    else 2
  else 2

noncomputable section

noncomputable def verdict (d k b : Nat) : UInt64 :=
  if d < 65536 then
    if k < 65536 then
      if b < 65536 then
        if k * k * b < d * d then 1 else 0
      else 2
    else 2
  else 2

theorem remainder {a b : Nat} (h : a < b) : a % b = a := by
  cases a with
  | zero => rfl
  | succ a =>
    change (if b ≤ Nat.succ a then Nat.modCore (Nat.succ a) b else Nat.succ a) = _
    exact ite_eq_right (Nat.not_le_of_lt h)

theorem product_exact {u v : UInt64} (h : u.toNat * v.toNat < 18446744073709551616) :
    (u * v).toNat = u.toNat * v.toNat :=
  (UInt64.toNat_mul u v).trans (remainder h)

theorem square_exact {x : UInt64} (hx : x.toNat < 65536) :
    (x * x).toNat = x.toNat * x.toNat := by
  have le : x.toNat ≤ 65536 := Nat.le_of_lt hx
  exact product_exact (Nat.lt_of_le_of_lt (Nat.mul_le_mul le le) (by decide))

theorem cost_exact {k b : UInt64} (hk : k.toNat < 65536) (hb : b.toNat < 65536) :
    (k * k * b).toNat = k.toNat * k.toNat * b.toNat := by
  have le := Nat.le_of_lt hk
  have h : (k*k).toNat * b.toNat < 18446744073709551616 := by
    rw [square_exact hk]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul le le) (Nat.le_of_lt hb))
      (by decide)
  rw [product_exact h, square_exact hk]

theorem test_word {u v : UInt64} {a b : Nat} (hu : u.toNat = a) (hv : v.toNat = b)
    (yes no : UInt64) :
    (if u < v then yes else no) = (if a < b then yes else no) := by
  have h : u < v ↔ a < b := by
    cases hu
    cases hv
    exact UInt64.lt_iff_toNat_lt
  cases (inferInstance : Decidable (u < v)) with
  | isTrue t => rw [ite_eq_left t, ite_eq_left (h.mp t)]
  | isFalse f => rw [ite_eq_right f, ite_eq_right (fun e => f (h.mpr e))]

theorem row_truth (d k b : UInt64) :
    rowStatus d k b = verdict d.toNat k.toNat b.toNat := by
  unfold rowStatus verdict
  rw [test_word (u := d) rfl (v := 65536) (b := 65536) rfl,
      test_word (u := k) rfl (v := 65536) (b := 65536) rfl,
      test_word (u := b) rfl (v := 65536) (b := 65536) rfl]
  cases (inferInstance : Decidable (d.toNat < 65536)) with
  | isFalse hd => rw [ite_eq_right hd, ite_eq_right hd]
  | isTrue hd =>
    rw [ite_eq_left hd, ite_eq_left hd]
    cases (inferInstance : Decidable (k.toNat < 65536)) with
    | isFalse hk => rw [ite_eq_right hk, ite_eq_right hk]
    | isTrue hk =>
      rw [ite_eq_left hk, ite_eq_left hk]
      cases (inferInstance : Decidable (b.toNat < 65536)) with
      | isFalse hb => rw [ite_eq_right hb, ite_eq_right hb]
      | isTrue hb =>
        rw [ite_eq_left hb, ite_eq_left hb]
        exact test_word (cost_exact hk hb) (square_exact hd) _ _

end
end MagicRank

/- Finite row sums over an ordered additive type -/

namespace MagicRank
noncomputable section

/-- Order properties used by the squared row test. -/
structure OrderedSum (R : Type) [Zero R] [Add R] [LE R] : Prop where
  neutral : ∀ a : R, a + 0 = a
  regroup : ∀ a b c : R, a + (b + c) = (a + b) + c
  refl : ∀ a : R, a ≤ a
  chain : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  plus : ∀ {a b c d : R}, a ≤ b → c ≤ d → a + c ≤ b + d
  drop : ∀ {a b c : R}, a + b ≤ a + c → b ≤ c
  half : ∀ {a b : R}, a + a ≤ b + b → a ≤ b

variable {R : Type} [Zero R] [Add R]

noncomputable def total (n : Nat) (v : Nat → R) : R :=
  Nat.rec 0 (fun i a => a + v i) n

noncomputable def times (n : Nat) (a : R) : R := total n (fun _ => a)

variable [LE R]

theorem times_add (law : OrderedSum R) (n k : Nat) (a : R) :
    times (n+k) a = times n a + times k a := by
  induction k with
  | zero => exact (law.neutral _).symm
  | succ k ih =>
    change times (n+k) a + a = times n a + (times k a + a)
    rw [ih, law.regroup]

theorem times_mul (law : OrderedSum R) (n k : Nat) (a : R) :
    times (n*k) a = times k (times n a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, times_add law, ih]
    rfl

theorem times_order (law : OrderedSum R) {m : R} (hm : 0 ≤ m)
    {i j : Nat} (h : i ≤ j) : times i m ≤ times j m := by
  induction h with
  | refl => exact law.refl _
  | step h ih =>
    have e := law.plus ih hm
    rw [law.neutral] at e
    exact e

theorem times_strict (law : OrderedSum R) {m : R} (hm : 0 ≤ m) (hp : ¬ m ≤ 0)
    {i j : Nat} (h : i < j) : ¬ times j m ≤ times i m := by
  intro le
  have e : times i m + m ≤ times i m := law.chain (times_order law hm h) le
  exact hp (law.drop (c := 0) (law.chain e (by rw [law.neutral]; exact law.refl _)))

theorem total_le (law : OrderedSum R) {n : Nat} {f : Nat → R} {b : R}
    (h : ∀ i, i < n → f i ≤ b) : total n f ≤ times n b := by
  induction n with
  | zero => exact law.refl _
  | succ n ih =>
    exact law.plus (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self _))

theorem square_bound (law : OrderedSum R) {n b : Nat} {m : R}
    {a : Nat → R} {c : Nat → Nat → R}
    (diag : ∀ i, i < n → a i ≤ times b m)
    (pairwise : ∀ i, i < n → ∀ j, j < n → c i j + c i j ≤ a i + a j) :
    total n (fun i => total n (c i)) ≤ times (n*n*b) m := by
  rw [Nat.mul_comm (n*n) b, times_mul law, times_mul law]
  apply total_le law
  intro i hi
  apply total_le law
  intro j hj
  exact law.half (law.chain (pairwise i hi j hj) (law.plus (diag i hi) (diag j hj)))

end
end MagicRank

/- From matrix rows to word verdicts -/

namespace MagicRank
noncomputable section

theorem row_equation (d k b : UInt64) :
    rowStatus d k b =
    (if d < 65536 then
      if k < 65536 then
        if b < 65536 then
          if k * k * b < d * d then 1 else 0
        else 2
      else 2
    else 2) := rfl

def StrictRow (d k b : Nat) : Prop :=
  d < 65536 ∧ k < 65536 ∧ b < 65536 ∧ k*k*b < d*d

theorem accepted (d k b : UInt64) :
    rowStatus d k b = 1 ↔ StrictRow d.toNat k.toNat b.toNat := by
  rw [row_truth]
  generalize d.toNat = i
  generalize k.toNat = j
  generalize b.toNat = l
  unfold verdict
  constructor
  · intro h
    cases (inferInstance : Decidable (i < 65536)) with
    | isFalse e => rw [ite_eq_right e] at h; exact False.elim ((by decide : (2 : UInt64) ≠ 1) h)
    | isTrue e =>
      rw [ite_eq_left e] at h
      cases (inferInstance : Decidable (j < 65536)) with
      | isFalse f => rw [ite_eq_right f] at h; exact False.elim ((by decide : (2 : UInt64) ≠ 1) h)
      | isTrue f =>
        rw [ite_eq_left f] at h
        cases (inferInstance : Decidable (l < 65536)) with
        | isFalse g => rw [ite_eq_right g] at h; exact False.elim ((by decide : (2 : UInt64) ≠ 1) h)
        | isTrue g =>
          rw [ite_eq_left g] at h
          cases (inferInstance : Decidable (j*j*l < i*i)) with
          | isFalse s =>
            rw [ite_eq_right s] at h
            exact False.elim ((by decide : (0 : UInt64) ≠ 1) h)
          | isTrue s => exact ⟨e, f, g, s⟩
  · rintro ⟨e, f, g, s⟩
    rw [ite_eq_left e, ite_eq_left f, ite_eq_left g, ite_eq_left s]

variable {R : Type} [Zero R] [Add R] [LE R]

/-- At a largest nonzero coordinate, m is its squared modulus.
    Use a i = |z i|^2 and c i j = Re (z i * conj (z j)) for the
    off-diagonal terms of the scaled row. -/
def NullRow (R : Type) [Zero R] [Add R] [LE R] (d k b : Nat) : Prop :=
  ∃ (m : R) (a : Nat → R) (c : Nat → Nat → R),
    0 ≤ m ∧ ¬ m ≤ 0 ∧
    (∀ i, i < k → a i ≤ times b m) ∧
    (∀ i, i < k → ∀ j, j < k → c i j + c i j ≤ a i + a j) ∧
    times (d*d) m ≤ total k (fun i => total k (c i))

theorem dominant (law : OrderedSum R) {d k b : Nat} (margin : k*k*b < d*d) :
    ¬ NullRow R d k b := by
  rintro ⟨m, a, c, hm, hp, diag, pairs, eq⟩
  exact times_strict law hm hp margin (law.chain eq (square_bound law diag pairs))

theorem rank_from_word {X K : Type} [Zero K] [Add K] {D : (X → K) → Prop}
    {f : X → K} (law : OrderedSum R) {d k b : UInt64}
    (extract : Fits D (k.toNat+1) f → NullRow R d.toNat k.toNat b.toNat)
    (test : rowStatus d k b = 1) : ¬ Fits D (k.toNat+1) f :=
  fun h => dominant law ((accepted d k b).mp test).2.2.2 (extract h)

/-- Every prefix of any stream has the same interpretation, including
    the empty prefix and out-of-range words. -/
def Prefix (n : Nat) (p : Nat → Prop) : Prop :=
  Nat.rec (motive := fun _ => Prop) True (fun i r => r ∧ p i) n

theorem all_steps (d k b : Nat → UInt64) (n : Nat) :
    Prefix n (fun i => rowStatus (d i) (k i) (b i) = 1) ↔
      ∀ i, i < n → StrictRow (d i).toNat (k i).toNat (b i).toNat := by
  induction n with
  | zero => exact ⟨fun _ _ h => False.elim (Nat.not_lt_zero _ h), fun _ => True.intro⟩
  | succ n ih =>
    constructor
    · rintro ⟨earlier, last⟩ i hi
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl h => exact ih.mp earlier i h
      | inr h => cases h; exact (accepted _ _ _).mp last
    · intro h
      exact ⟨ih.mpr (fun i e => h i (Nat.lt_succ_of_lt e)),
        (accepted _ _ _).mpr (h n (Nat.lt_succ_self _))⟩

theorem four_copy_rows (law : OrderedSum R) :
    (¬ NullRow R 96 6 212) ∧ (¬ NullRow R 224 8 441) :=
  ⟨dominant law ((accepted 96 6 212).mp rfl).2.2.2,
    dominant law ((accepted 224 8 441).mp rfl).2.2.2⟩

end
end MagicRank

/- Normalized pivot elimination -/

namespace MagicRank
noncomputable section

variable {X I K : Type} [Zero K] [Add K] [Sub K]

/-- A direction with its coefficient, normalized at a chosen coordinate. -/
def Lines (v : I → K → X → K) (f : X → K) : Prop :=
  ∃ i a, ∀ x, f x = v i a x

noncomputable def residual (v : I → K → X → K) (p : I → X) (i : I)
    (f : X → K) (x : X) : K := f x - v i (f (p i)) x

structure Differences (K : Type) [Zero K] [Add K] [Sub K] : Prop where
  left : ∀ a : K, 0 + a = a
  zero : ∀ a : K, a - a = 0
  split : ∀ a b c d : K, (a + b) - (c + d) = (a - c) + (b - d)
  solve : ∀ a b c d : K, a - c = b - d → a = (c - d) + b

structure Coordinates (v : I → K → X → K) (p : I → X) : Prop where
  pivot : ∀ i c, v i c (p i) = c
  origin : ∀ i x, v i 0 x = 0
  plus : ∀ i a b x, v i (a+b) x = v i a x + v i b x
  minus : ∀ i a b x, v i (a-b) x = v i a x - v i b x

/-- A quotient test requiring no division and no choice of a basis for
    the quotient. A pivot of value one works over the Gaussian integers. -/
theorem rank_test (law : Differences K) {v : I → K → X → K} {p : I → X}
    (h : Coordinates v p) (n : Nat) (f : X → K) :
    (¬ Fits (Lines v) (n+1) f) ↔
      ∀ i, ¬ Fits (Image (Lines v) (residual v p i)) n (residual v p i f) := by
  apply exclusion _ _ law.left
  · rintro a ⟨i, c, e⟩
    refine ⟨i, ?_⟩
    intro x
    unfold residual
    rw [e x, e (p i), h.pivot, law.zero]
  · intro i u b e
    refine ⟨v i (u (p i) - b (p i)), ⟨i, _, fun _ => rfl⟩, ?_⟩
    intro x
    rw [h.minus]
    exact law.solve _ _ _ _ (e x)
  · intro i
    constructor
    · intro u e x
      unfold residual
      rw [e, e, h.origin, law.zero]
    · intro u a b e x
      unfold residual
      rw [e x, e (p i), h.plus, law.split]

end
end MagicRank

/- Elementary signed addition by cancellation of offsets -/

namespace MagicRank
noncomputable section

/-- Subtracting a common unit keeps the same integer. -/
noncomputable def diff (a b : Nat) : Int := Int.subNatNat a b

theorem peel (a b : Nat) : diff (a+1) (b+1) = diff a b := by
  unfold diff Int.subNatNat
  rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]

theorem whole (a : Nat) : diff a 0 = Int.ofNat a := by
  unfold diff Int.subNatNat
  rw [Nat.zero_sub]
  rfl

theorem parts (x : Int) : ∃ a b, x = diff a b := by
  cases x with
  | ofNat a => exact ⟨a, 0, (whole a).symm⟩
  | negSucc b => exact ⟨0, b+1, rfl⟩

theorem add_diff (a b c d : Nat) : diff a b + diff c d = diff (a+c) (b+d) := by
  induction a generalizing b with
  | succ a ih =>
    cases b with
    | succ b => rw [peel, Nat.succ_add, Nat.succ_add b, peel, ih]
    | zero =>
      clear ih
      rw [whole, Nat.zero_add]
      induction c generalizing d with
      | zero =>
        cases d with
        | zero => rw [whole, whole]; rfl
        | succ d => rfl
      | succ c ihc =>
        cases d with
        | zero => rw [whole, whole]; rfl
        | succ d => rw [peel, Nat.add_succ (a+1) c, peel, ihc]
  | zero =>
    rw [Nat.zero_add]
    induction c generalizing d with
    | succ c ih =>
      cases d with
      | succ d => rw [peel, Nat.add_succ b d, peel, ih]
      | zero =>
        rw [whole, Nat.add_zero]
        cases b with
        | zero => exact (congrArg Int.ofNat (Nat.zero_add _)).trans (whole _).symm
        | succ b => rfl
    | zero =>
      cases b with
      | zero => rw [Nat.zero_add]; cases d <;> rfl
      | succ b =>
        cases d with
        | zero => rfl
        | succ d => rw [Nat.add_succ, Nat.succ_add]; rfl

theorem minus_diff (a b : Nat) : -(diff a b) = diff b a := by
  induction a generalizing b with
  | zero => cases b <;> rw [whole] <;> rfl
  | succ a ih =>
    cases b with
    | zero => rw [whole]; rfl
    | succ b => rw [peel, peel, ih]

theorem plus_symm (x y : Int) : x + y = y + x := by
  obtain ⟨a,b,rfl⟩ := parts x
  obtain ⟨c,d,rfl⟩ := parts y
  rw [add_diff, add_diff, Nat.add_comm a, Nat.add_comm b]

theorem linked (x y z : Int) : x + y + z = x + (y + z) := by
  obtain ⟨a,b,rfl⟩ := parts x
  obtain ⟨c,d,rfl⟩ := parts y
  obtain ⟨e,f,rfl⟩ := parts z
  rw [add_diff, add_diff, add_diff, add_diff, Nat.add_assoc, Nat.add_assoc]

theorem reverse_sum (x y : Int) : -(x + y) = -x + -y := by
  obtain ⟨a,b,rfl⟩ := parts x
  obtain ⟨c,d,rfl⟩ := parts y
  rw [add_diff, minus_diff, minus_diff, minus_diff, add_diff]

theorem clear (x : Int) : -x + x = 0 := by
  obtain ⟨a,b,rfl⟩ := parts x
  rw [minus_diff, add_diff, Nat.add_comm b]
  have z (n : Nat) : diff n n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact (peel n n).trans ih
  exact z _

end
end MagicRank

/- Quarter turns and Gaussian pivot tests -/

namespace MagicRank
noncomputable section

theorem int_laws : Differences Int := by
  constructor
  · intro a
    rw [plus_symm, Int.add_zero]
  · intro a
    rw [Int.sub_eq_add_neg, plus_symm, clear]
  · intro a b c d
    rw [Int.sub_eq_add_neg, reverse_sum, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      linked, ← linked b, plus_symm b, linked, linked a]
  · intro a b c d e
    have r : a - c + c = a := by
      rw [Int.sub_eq_add_neg, linked, clear, Int.add_zero]
    rw [← r, e, Int.sub_eq_add_neg, Int.sub_eq_add_neg, plus_symm b,
        linked, plus_symm b, ← linked, plus_symm (-d)]

noncomputable instance : Sub Gaussian := ⟨fun a b => gauss (a.1 - b.1) (a.2 - b.2)⟩

theorem components {x y : Gaussian} (p : x.1 = y.1) (q : x.2 = y.2) : x = y := by
  change gauss x.1 x.2 = gauss y.1 y.2
  rw [p, q]

theorem gaussian_laws : Differences Gaussian := by
  constructor
  · intro a
    exact components (int_laws.left _) (int_laws.left _)
  · intro a
    exact components (int_laws.zero _) (int_laws.zero _)
  · intro a b c d
    exact components (int_laws.split _ _ _ _) (int_laws.split _ _ _ _)
  · intro a b c d h
    exact components
      (int_laws.solve _ _ _ _ (congrArg (fun z : Gaussian => z.1) h))
      (int_laws.solve _ _ _ _ (congrArg (fun z : Gaussian => z.2) h))

/-- The gap in the support or one of four quarter turns. -/
abbrev Phase := Option (Bool × Bool)

noncomputable def turn (s : Phase) (z : Gaussian) : Gaussian :=
  match s with
  | none => 0
  | some t =>
    if t.1 then
      if t.2 then gauss z.2 (-z.1) else gauss (-z.1) (-z.2)
    else
      if t.2 then gauss (-z.2) z.1 else z

theorem turn_zero (s : Phase) : turn s 0 = 0 := by
  cases s with
  | none => rfl
  | some t => cases t with | mk a b => cases a <;> cases b <;> rfl

theorem turn_plus (s : Phase) (x y : Gaussian) :
    turn s (x+y) = turn s x + turn s y := by
  cases s with
  | none => rfl
  | some t =>
    obtain ⟨a,b⟩ := t
    cases a <;> cases b
    · rfl
    · exact components (reverse_sum _ _) rfl
    · exact components (reverse_sum _ _) (reverse_sum _ _)
    · exact components rfl (reverse_sum _ _)

theorem turn_minus (s : Phase) (x y : Gaussian) :
    turn s (x-y) = turn s x - turn s y := by
  cases s with
  | none => rfl
  | some t =>
    obtain ⟨a,b⟩ := t
    cases a <;> cases b
    · rfl
    · exact components (reverse_sum _ _) rfl
    · exact components (reverse_sum _ _) (reverse_sum _ _)
    · exact components rfl (reverse_sum _ _)

variable {I X : Type}

noncomputable def column (s : I → X → Phase) (i : I) (a : Gaussian) (x : X) :=
  turn (s i x) a

theorem normalized {s : I → X → Phase} {p : I → X} (h : ∀ i, s i (p i) = some (false,false)) :
    Coordinates (column s) p := by
  refine ⟨?_, fun _ _ => turn_zero _, fun _ _ _ _ => turn_plus _ _ _,
    fun _ _ _ _ => turn_minus _ _ _⟩
  intro i c
  unfold column
  rw [h]
  rfl

theorem gaussian_test {s : I → X → Phase} {p : I → X}
    (h : ∀ i, s i (p i) = some (false,false)) (n : Nat) (f : X → Gaussian) :
    (¬ Fits (Lines (column s)) (n+1) f) ↔
      ∀ i, ¬ Fits (Image (Lines (column s)) (residual (column s) p i)) n
        (residual (column s) p i f) :=
  rank_test gaussian_laws (normalized h) _ _

end
end MagicRank

/- Outcome screens and separating coordinates -/

namespace MagicRank
noncomputable section

variable {X Y I K : Type} [Zero K] [Add K] {D E : (X → K) → Prop}

def Exchange (K : Type) [Add K] : Prop :=
  ∀ a b c : K, a + (b + c) = b + (a + c)

/-- A term in any position can be tested at the front of the sum. -/
theorem refine_terms (swap : Exchange K) {n : Nat} {f : X → K} (h : Fits D (n+1) f)
    (test : ∀ a b, D a → Fits D n b → (∀ x, f x = a x + b x) → E a) :
    Fits E (n+1) f := by
  induction n generalizing f with
  | zero =>
    obtain ⟨a,b,ha,hb,e⟩ := h
    exact ⟨a,b,test a b ha hb e,hb,e⟩
  | succ n ih =>
    obtain ⟨a,b,ha,hb,e⟩ := h
    refine ⟨a,b,test a b ha hb e,ih hb ?_,e⟩
    intro u v hu hv r
    refine test u (fun x => a x + v x) hu ⟨a,v,ha,hv,fun _ => rfl⟩ ?_
    intro x
    rw [e x, r x, swap]

def Survives (D : (X → K) → Prop) (G : I → (Y → K) → Prop)
    (P : I → (X → K) → Y → K) (n : Nat) (f a : X → K) : Prop :=
  D a ∧ ∀ i, (∀ y, P i a y = 0) → Fits (G i) n (P i f)

/-- Every outcome that kills a proposed term leaves a smaller problem.
    A superset of the image dictionary suffices, so this test iterates. -/
theorem postselect (swap : Exchange K) (left : ∀ a : K, 0 + a = a)
    {G : I → (Y → K) → Prop} {P : I → (X → K) → Y → K} (hp : ∀ i, Linear (P i))
    (keep : ∀ i g, Image D (P i) g → G i g)
    {n : Nat} {f : X → K} (h : Fits D (n+1) f) :
    Fits (Survives D G P n f) (n+1) f := by
  apply refine_terms swap h
  intro a b ha hb e
  refine ⟨ha, ?_⟩
  intro i hit
  apply widen (keep i)
  apply (image_exact _ (hp i) _ _).mpr
  refine ⟨b,hb,?_⟩
  intro y
  rw [(hp i).2 _ _ _ e, hit, left]

theorem equal_rows {x y : X} (same : ∀ a, E a → a x = a y)
    {n : Nat} {f : X → K} (h : Fits E n f) : f x = f y := by
  induction n generalizing f with
  | zero => exact (h x).trans (h y).symm
  | succ n ih =>
    obtain ⟨a,b,ha,hb,e⟩ := h
    rw [e x, e y, same _ ha, ih hb]

theorem separation (swap : Exchange K) (left : ∀ a : K, 0 + a = a)
    {G : I → (Y → K) → Prop} {P : I → (X → K) → Y → K} (hp : ∀ i, Linear (P i))
    (keep : ∀ i g, Image D (P i) g → G i g)
    {n : Nat} {f : X → K} {x y : X} (differs : f x ≠ f y)
    (same : ∀ a, Survives D G P n f a → a x = a y) :
    ¬ Fits D (n+1) f :=
  fun h => differs (equal_rows same (postselect swap left hp keep h))

theorem exchange_gaussian : Exchange Gaussian := by
  have move (a b c : Int) : a + (b+c) = b + (a+c) := by
    rw [← linked, plus_symm a, linked]
  exact fun _ _ _ => components (move _ _ _) (move _ _ _)

end
end MagicRank

/- The support-dimension recurrence -/

namespace MagicRank
noncomputable section

/-- Count by support dimension. The new digit can be constant in two
    ways, or free with one relative translation and one linear phase. -/
noncomputable def layers : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun k => if k = 0 then 1 else 0)
    (fun n old k => 2 * old k +
      Nat.casesOn k 0 (fun j => (4 * 2^n) * old j))

noncomputable def rayCount (n : Nat) : Nat := total (n+1) (layers n)

theorem no_large_support (n k : Nat) (h : n < k) : layers n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k =>
      change 2 * layers n (k+1) + 4 * 2^n * layers n k = 0
      rw [ih _ (Nat.lt_of_succ_lt h), ih _ (Nat.lt_of_succ_lt_succ h)]
      rfl

theorem layer_sum (n k : Nat) :
    total (k+1) (layers (n+1)) =
      2 * total (k+1) (layers n) + 4 * 2^n * total k (layers n) := by
  induction k with
  | zero =>
    change 0 + (2 * layers n 0 + 0) = 2 * (0 + layers n 0) + _ * 0
    rw [Nat.zero_add, Nat.zero_add, Nat.mul_zero]
  | succ k ih =>
    change total (k+1) (layers (n+1)) +
      (2 * layers n (k+1) + 4 * 2^n * layers n k) =
        2 * (total (k+1) (layers n) + layers n (k+1)) +
        4 * 2^n * (total k (layers n) + layers n k)
    rw [ih, Nat.mul_add, Nat.mul_add (4 * 2^n)]
    rw [Nat.add_assoc, ← Nat.add_assoc (4 * 2^n * _), Nat.add_comm (4 * 2^n * _),
      Nat.add_assoc (2 * layers n (k+1)), ← Nat.add_assoc]

theorem ray_recurrence (n : Nat) :
    rayCount (n+1) = 2 * rayCount n + (4 * 2^n) * rayCount n := by
  unfold rayCount
  rw [layer_sum]
  change 2 * (total (n+1) (layers n) + layers n (n+1)) + _ = _
  rw [no_large_support n _ (Nat.lt_succ_self _), Nat.add_zero]

theorem small_counts :
    rayCount 1 = 6 ∧ rayCount 2 = 60 ∧ rayCount 3 = 1080 ∧ rayCount 4 = 36720 :=
  ⟨rfl, rfl, rfl, rfl⟩

end
end MagicRank

/- Residual tests for the two-copy identities -/

namespace MagicRank
noncomputable section

variable {X : Type} {p : Frame X}

theorem close_gap (a b : Gaussian) : (a-b) + b = a := by
  have undo (u v : Int) : (u-v) + v = u := by
    rw [Int.sub_eq_add_neg, linked, clear, Int.add_zero]
  exact components (undo _ _) (undo _ _)

theorem subtract_back (a b : Gaussian) : (a+b)-b = a := by
  have e := gaussian_laws.split a b 0 b
  rw [gaussian_laws.left, gaussian_laws.zero, add_zero] at e
  have z : a - 0 = a := by
    change gauss (a.1 + 0) (a.2 + 0) = a
    rw [Int.add_zero, Int.add_zero]
    rfl
  exact e.trans z

/-- After removing n scaled columns, support closure and the cube
    identity are together necessary and sufficient on the residual. -/
theorem ray_residual (f : X → Gaussian) (n : Nat) :
    (¬ Fits (Ray p) (n+1) f) ↔
      ∀ b, Fits (Ray p) n b → ¬ Ray p (fun x => f x - b x) := by
  constructor
  · intro no b hb ray
    exact no ⟨_, b, ray, hb, fun x => (close_gap _ _).symm⟩
  · rintro no ⟨a,b,ha,hb,e⟩
    apply no b hb
    apply ray_pull (p := p) (j := fun x => x) (fun _ _ _ => rfl) ha
    intro x
    rw [e x, subtract_back]

theorem controlled_pair_test :
    Exact (Ray (join plane plane)) 2 csPair ↔
      ∀ b, Ray (join plane plane) b → ¬ Ray (join plane plane) (fun x => csPair x - b x) :=
  ⟨fun h b rb => (ray_residual csPair 1).mp h.2 b (term rb),
   fun t => ⟨cs_three, (ray_residual csPair 1).mpr
     (fun b hb => t b (one_ray add_zero hb))⟩⟩

theorem triple_pair_test :
    Exact (Ray (join space space)) 3 cczPair ↔
      ∀ a b, Ray (join space space) a → Ray (join space space) b →
        ¬ Ray (join space space) (fun x => cczPair x - (a x + b x)) := by
  constructor
  · intro h a b ha hb
    exact (ray_residual cczPair 2).mp h.2 (fun x => a x + b x)
      ⟨a,b,ha,term hb,fun _ => rfl⟩
  · intro t
    refine ⟨ccz_four, (ray_residual cczPair 2).mpr ?_⟩
    rintro u ⟨a,b,ha,hb,e⟩ r
    apply t a b ha (one_ray add_zero hb)
    apply ray_pull (p := join space space) (j := fun x => x) (fun _ _ _ => rfl) r
    intro x
    rw [e x]

end
end MagicRank

/- Norm bounds and square completion -/

namespace MagicRank
noncomputable section

variable {R : Type} [Zero R] [Add R] [LE R]

theorem norm_conflict (law : OrderedSum R) {s t : Nat} {m q : R}
    (hm : 0 ≤ m) (hp : ¬ m ≤ 0) (lo : times s m ≤ q) (hi : q ≤ times t m)
    (margin : t < s) : False :=
  times_strict law hm hp margin (law.chain lo hi)

theorem five_copy_gap (law : OrderedSum R) {m q : R}
    (hm : 0 ≤ m) (hp : ¬ m ≤ 0)
    (gram : times (1000-7*90) m ≤ q)
    (overlap : q ≤ times (8*41) m) : False :=
  norm_conflict law hm hp gram overlap (by decide)

variable [Mul R]

def Positive (a : R) : Prop := 0 ≤ a ∧ ¬ a ≤ 0

structure SquareOrder (R : Type) [Zero R] [LE R] [Mul R] : Prop where
  sq : ∀ a : R, 0 ≤ a * a
  strict : ∀ a : R, a * a ≤ 0 → a = 0
  above : ∀ {d : R}, Positive d → ∀ a : R, 0 ≤ d * a ↔ 0 ≤ a
  below : ∀ {d : R}, Positive d → ∀ a : R, d * a ≤ 0 ↔ a ≤ 0

/-- A reversed sequence of fraction-free square completions.
    At step i the current pivot is a i and the preceding divisor b i. -/
def Pivots (n : Nat) (a b z q : Nat → R) : Prop :=
  q 0 = 0 ∧ ∀ i, i < n →
    Positive (a i) ∧ Positive (b i) ∧ a i * q (i+1) = z i * z i + b i * q i

theorem pivot_trace (ord : OrderedSum R) (sq : SquareOrder R)
    {n : Nat} {a b z q : Nat → R} (h : Pivots n a b z q) :
    0 ≤ q n ∧ (q n ≤ 0 → ∀ i, i < n → z i = 0) := by
  induction n with
  | zero =>
    have e := h.1
    rw [e]
    exact ⟨ord.refl _, fun _ _ i => False.elim (Nat.not_lt_zero _ i)⟩
  | succ n ih =>
    obtain ⟨low, old⟩ := ih ⟨h.1, fun i e => h.2 i (Nat.lt_succ_of_lt e)⟩
    obtain ⟨pa, pb, eq⟩ := h.2 n (Nat.lt_succ_self _)
    have r := (sq.above pb _).mpr low
    have l := sq.sq (z n)
    constructor
    · apply (sq.above pa _).mp
      rw [eq]
      have p := ord.plus l r
      rw [ord.neutral] at p
      exact p
    · intro top i hi
      have e := (sq.below pa _).mpr top
      rw [eq] at e
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl lt =>
        have p := ord.chain (ord.plus l (ord.refl _)) e
        have u : 0 + (b n * q n) ≤ 0 + 0 :=
          ord.chain p (by rw [ord.neutral]; exact ord.refl _)
        exact old ((sq.below pb _).mp (ord.drop u)) i lt
      | inr equal =>
        cases equal
        have p := ord.chain (ord.plus (ord.refl _) r) e
        rw [ord.neutral] at p
        exact sq.strict _ p

theorem gram_exclusion (ord : OrderedSum R) (sq : SquareOrder R)
    {n : Nat} {a b z q : Nat → R} (h : Pivots n a b z q)
    {j : Nat} (hj : j < n) (nonzero : z j ≠ 0) : Positive (q n) :=
  ⟨(pivot_trace ord sq h).1, fun e => nonzero ((pivot_trace ord sq h).2 e j hj)⟩

end
end MagicRank

/- Binary refinements and six-site purity -/

namespace MagicRank
noncomputable section

/-- Count imaginary probes over z for a fixed nonzero translation.
    The bits u and v are its coefficients in the affine function of z. -/
noncomputable def flag (a : Bool) : Nat := if a then 1 else 0
noncomputable def sector (u v c : Bool) : Nat :=
  flag c + flag (c ^^ u) + flag (c ^^ v) + flag (c ^^ u ^^ v)

theorem sector_formula : ∀ u v c : Bool,
    sector u v c = (if u || v then 2 else 4 * flag c) := by decide

/-- For q(x,z) = x.z + a.z + b.x, sum over x = 10, 01, 11. -/
noncomputable def imaginary (a b c d : Bool) : Nat :=
  sector (!a) b c + sector a (!b) d + sector (!a) (!b) (c ^^ d)

theorem imaginary_cases : ∀ a b c d : Bool,
    imaginary a b c d = 4 ∨ imaginary a b c d = 6 ∨ imaginary a b c d = 8 := by decide

noncomputable def transition (j : Nat) := (18-j)*(18-j) + j*j

theorem refinement_bound (a b c d : Bool) : transition (imaginary a b c d) ≤ 212 := by
  rcases imaginary_cases a b c d with e | e | e <;> rw [e] <;> decide

theorem strict_transition (a b c d : Bool) :
    6*6*transition (imaginary a b c d) < 96*96 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_refl _) (refinement_bound a b c d))
    (by decide)

variable {R : Type} [Zero R] [Add R] [LE R]

theorem refined_rows (ord : OrderedSum R) (a b c d : Bool) :
    ¬ NullRow R 96 6 (transition (imaginary a b c d)) :=
  dominant ord (strict_transition a b c d)

theorem row_controls :
    rowStatus 96 6 212 = 1 ∧ rowStatus 96 6 324 = 0 ∧ rowStatus 224 8 441 = 1 ∧
    rowStatus 65535 1 1 = 1 ∧ rowStatus 65536 1 1 = 2 ∧ rowStatus 1 65536 1 = 2 ∧
    rowStatus 1 1 65536 = 2 ∧ rowStatus 3 3 1 = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem purity_floor {a b e : Nat} (pairs : b ≤ 15) (balance : 45 + 10*a = e + 2*b) :
    15 ≤ e := by
  cases Nat.lt_or_ge e 15 with
  | inr h => exact h
  | inl h =>
    have u : e + 2*b ≤ 14 + 2*15 :=
      Nat.add_le_add (Nat.le_of_lt_succ h) (Nat.mul_le_mul (Nat.le_refl _) pairs)
    have l : 45 ≤ e + 2*b := balance ▸ Nat.le_add_right 45 (10*a)
    exact False.elim ((by decide : ¬45 ≤ 14 + 2*15) (Nat.le_trans l u))

end
end MagicRank

/- Support bounds after postselection -/

namespace MagicRank
noncomputable section

variable {X Y I K : Type} [Zero K] [Add K] [DecidableEq K]

noncomputable def occupied (v : K) : Nat := if v = 0 then 0 else 1

theorem occupy_add (x y : K) (e : (0 : K) + 0 = 0) :
    occupied (x+y) ≤ occupied x + occupied y := by
  unfold occupied
  cases (inferInstance : Decidable (x+y = 0)) with
  | isTrue t => rw [ite_eq_left t]; exact Nat.zero_le _
  | isFalse t =>
    rw [ite_eq_right t]
    cases (inferInstance : Decidable (x = 0)) with
    | isFalse h => rw [ite_eq_right h]; exact Nat.le_add_right _ _
    | isTrue h =>
      have s : y ≠ 0 := by
        intro a
        exact t (by rw [h, a, e])
      rw [ite_eq_left h, ite_eq_right s]
      exact Nat.le_refl _

noncomputable def support (w : Nat → X) (m : Nat) (f : X → K) :=
  total m (fun i => occupied (f (w i)))

theorem support_add {f a b : X → K} (e : (0 : K) + 0 = 0) (h : ∀ x, f x = a x + b x)
    (w : Nat → X) (m : Nat) : support w m f ≤ support w m a + support w m b := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    change support w m f + occupied (f (w m)) ≤
      support w m a + occupied (a (w m)) + (support w m b + occupied (b (w m)))
    rw [h, Nat.add_assoc, ← Nat.add_assoc (occupied _), Nat.add_comm (occupied _),
        Nat.add_assoc (support w m b), ← Nat.add_assoc]
    exact Nat.add_le_add ih (occupy_add _ _ e)

theorem cover {D : (X → K) → Prop} (e : (0 : K) + 0 = 0) (w : Nat → X) (m b : Nat)
    (thin : ∀ a, D a → support w m a ≤ b) {n : Nat} {f : X → K}
    (h : Fits D n f) : support w m f ≤ b * n := by
  induction n generalizing f with
  | zero =>
    change support w m f ≤ 0
    clear thin
    induction m with
    | zero => exact Nat.le_refl _
    | succ m ih =>
      change support w m f + occupied (f (w m)) ≤ 0
      rw [h, show occupied (0 : K) = 0 from ite_eq_left rfl]
      exact ih
  | succ n ih =>
    obtain ⟨a,v,ha,hv,r⟩ := h
    rw [Nat.mul_succ, Nat.add_comm]
    exact Nat.le_trans (support_add e r w m) (Nat.add_le_add (thin a ha) (ih hv))

theorem filtered_cover (swap : Exchange K) (left : ∀ a : K, 0 + a = a)
    {D : (X → K) → Prop} {G : I → (Y → K) → Prop}
    {P : I → (X → K) → Y → K} (hp : ∀ i, Linear (P i))
    (keep : ∀ i g, Image D (P i) g → G i g)
    {n : Nat} {f : X → K} (w : Nat → X) (m b : Nat)
    (thin : ∀ a, Survives D G P n f a → support w m a ≤ b)
    (many : b * (n+1) < support w m f) : ¬ Fits D (n+1) f :=
  fun h => Nat.not_le_of_lt many (cover (left 0) w m b thin (postselect swap left hp keep h))

end
end MagicRank

/- Applications with explicit finite-screen premises -/

namespace MagicRank
noncomputable section

abbrev Two := Bool × Bool
abbrev Three := Bool × Two
abbrev Four := Two × Two
abbrev Six := Three × Three

variable {I Y : Type}

theorem cs_pair_screen {P : I → (Four → Gaussian) → Y → Gaussian}
    {q : Frame Y} (hp : ∀ i, Linear (P i))
    (keep : ∀ i g, Image (Ray (join plane plane)) (P i) g → Ray q g)
    (hit : ∀ a, Ray (join plane plane) a → ∃ i, ∀ y, P i a y = 0)
    (screen : ∀ i, ¬ Ray q (P i csPair)) :
    Exact (Ray (join plane plane)) 2 csPair := by
  refine ⟨cs_three, ?_⟩
  intro h
  have t := postselect (G := fun _ => Ray q) exchange_gaussian gaussian_laws.left hp keep
    (n := 1) h
  obtain ⟨a, _, ⟨ha, survive⟩, _⟩ := t
  obtain ⟨i, kills⟩ := hit a ha
  exact screen i (one_ray add_zero (survive i kills))

noncomputable def four_sites (j : Nat) : Six :=
  ((false, false, false), (false, decide (j ≥ 2), (j == 1 || j == 3)))

theorem occupied_pair [DecidableEq Gaussian] (w : Nat → Six) (n : Nat) :
    support w n cczPair = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ne : cczPair (w n) ≠ 0 := by
      unfold cczPair ccz
      have neg : gauss (-1) 0 ≠ 0 := by
        intro e
        have u : (-1 : Int) = 0 := congrArg (fun z : Gaussian => z.1) e
        cases u
      cases triple (w n).1 <;> cases triple (w n).2
      · exact first_ne 0
      · exact neg
      · exact neg
      · exact first_ne 0
    change support w n cczPair + occupied (cczPair (w n)) = n + 1
    unfold occupied
    rw [ih, ite_eq_right ne]

theorem ccz_pair_screen [DecidableEq Gaussian] {P : I → (Six → Gaussian) → Y → Gaussian}
    {q : Frame Y} (hp : ∀ i, Linear (P i))
    (keep : ∀ i g, Image (Ray (join space space)) (P i) g → Ray q g)
    (thin : ∀ a, Survives (Ray (join space space)) (fun _ => Ray q) P 2 cczPair a →
      support four_sites 4 a ≤ 1) :
    Exact (Ray (join space space)) 3 cczPair :=
  ⟨ccz_four, filtered_cover exchange_gaussian gaussian_laws.left hp keep four_sites 4 1
    thin (by rw [occupied_pair]; decide)⟩

/-- Simultaneous Gaussian columns use one ray, with a separate
    coefficient for each component in the extension basis. -/
def Joint (f : Six × Two → Gaussian) : Prop :=
  ∃ a : Six → Gaussian, Ray (join space space) a ∧
    ∀ j, ∃ c : Gaussian, ∀ x, f (x,j) = a x * c

noncomputable def weight3 (x : Three) : Nat := flag x.1 + flag x.2.1 + flag x.2.2

noncomputable def sheets (v : Six × Two) : Gaussian :=
  let w := weight3 v.1.1 + weight3 v.1.2
  if w % 4 = 2 * flag v.2.1 + flag v.2.2 then
    if w < 4 then gauss 1 0 else gauss 0 1
  else 0

noncomputable def light : Six × Two :=
  (((true,false,false),(false,false,false)),(false,true))
noncomputable def heavy : Six × Two :=
  (((true,true,true),(true,true,false)),(false,true))

theorem sheet_gap : sheets light ≠ sheets heavy := by
  intro e
  have bad : (1 : Int) = 0 := congrArg (fun z : Gaussian => z.1) e
  cases bad

theorem six_copy_screen {G : I → (Y → Gaussian) → Prop}
    {P : I → (Six × Two → Gaussian) → Y → Gaussian} (hp : ∀ i, Linear (P i))
    (keep : ∀ i g, Image Joint (P i) g → G i g)
    (same : ∀ a, Survives Joint G P 6 sheets a → a light = a heavy) :
    ¬ Fits Joint 7 sheets :=
  separation exchange_gaussian gaussian_laws.left hp keep sheet_gap same

noncomputable def csFour (x : Four × Four) := csPair x.1 * csPair x.2
noncomputable def cczFour (x : Six × Six) := cczPair x.1 * cczPair x.2

variable {R : Type} [Zero R] [Add R] [LE R]

theorem cs_four_lower (ord : OrderedSum R)
    (row : Fits (Ray (join (join plane plane) (join plane plane))) 7 csFour →
      NullRow R 96 6 212) :
    ¬ Fits (Ray (join (join plane plane) (join plane plane))) 7 csFour :=
  rank_from_word (d := 96) (k := 6) (b := 212) ord row rfl

theorem ccz_four_lower (ord : OrderedSum R)
    (row : Fits (Ray (join (join space space) (join space space))) 9 cczFour →
      NullRow R 224 8 441) :
    ¬ Fits (Ray (join (join space space) (join space space))) 9 cczFour :=
  rank_from_word (d := 224) (k := 8) (b := 441) ord row rfl

end
end MagicRank
