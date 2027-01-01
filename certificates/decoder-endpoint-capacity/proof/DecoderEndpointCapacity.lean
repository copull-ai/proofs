set_option genInjectivity false

/-!
# Retained mass with a capacity allowance
Copull. Natsuki Yamaguchi, https://copull.ai, https://github.com/copull-ai/proofs
SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0

A collision between logical labels can use only the residual capacity of a
pattern. Integer weights represent arbitrary finite rational distributions.
The affine estimates below avoid division and square roots.
-/

namespace EndpointCapacity

theorem group (x y z : Nat) : (x*y)*z = x*(y*z) := by
  induction z with
  | zero => rfl
  | succ z ih => rw [Nat.mul_succ, Nat.mul_succ y, Nat.mul_add, ih]

theorem distribute (x y z : Nat) : (x+y)*z = x*z + y*z := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm z x, Nat.mul_comm z y]

theorem exchange (x y z w : Nat) : (x*y)*(z*w) = (x*z)*(y*w) := by
  rw [group x, group x z, ← group y, Nat.mul_comm y z, group z]

theorem difference {x y : Nat} (h : x ≤ y) : ∃ d, x+d = y := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨d,hd⟩ := ih
    exact ⟨d+1, congrArg Nat.succ hd⟩

theorem gap_identity (x d : Nat) :
    (x+d)*(x+d) = x*(d+(x+d)) + d*d := by
  rw [distribute, Nat.mul_add d, Nat.mul_comm d x, ← Nat.add_assoc,
      Nat.add_comm (x*(x+d)) (x*d), Nat.mul_add x d]

theorem ordered {x y t : Nat} (xy : x ≤ y) (bound : t*t ≤ x*y) :
    t+t ≤ x+y := by
  apply Nat.le_of_not_lt
  intro bad
  have lt : x < t := Nat.lt_of_not_ge (fun h =>
    Nat.not_le_of_gt bad (Nat.add_le_add h (Nat.le_trans h xy)))
  obtain ⟨d,hd⟩ := difference (Nat.le_of_lt lt)
  have dp : 0 < d := Nat.lt_of_not_ge (fun h => Nat.not_le_of_gt lt
    (hd ▸ Nat.add_le_add (Nat.le_refl x) h))
  have small : y < d+t := Nat.lt_of_not_ge (fun h =>
    Nat.not_le_of_gt bad (by
      have p := Nat.add_le_add (Nat.le_refl x) h
      rw [← Nat.add_assoc, hd] at p
      exact p))
  have grow : x*y < x*(d+t) + d*d := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul (Nat.le_refl x) (Nat.le_of_lt small))
    (Nat.add_lt_add_left (Nat.mul_pos dp dp) _)
  have e := gap_identity x d
  rw [hd] at e
  exact Nat.not_le_of_gt grow (e ▸ bound)

theorem twice {x y t : Nat} (bound : t*t ≤ x*y) : t+t ≤ x+y := by
  cases Nat.le_total x y with
  | inl h => exact ordered h bound
  | inr h =>
    rw [Nat.add_comm x y]
    rw [Nat.mul_comm x] at bound
    exact ordered h bound

theorem tilted {a b d : Nat} (square : d*d ≤ a*b) (l k : Nat) :
    d*(l*k) + d*(l*k) ≤ (a*l)*l + (b*k)*k := by
  apply twice
  rw [exchange d, exchange l k l]
  have h := Nat.mul_le_mul square (Nat.le_refl ((l*l)*(k*k)))
  rw [exchange a b (l*l), ← group a l l, ← group b k k] at h
  exact h

end EndpointCapacity


namespace EndpointCapacity

theorem cancel {x y z : Nat} (h : x+y ≤ x+z) : y ≤ z :=
  Nat.le_of_not_lt (fun lt => Nat.not_le_of_gt (Nat.add_lt_add_left lt x) h)

theorem scale_order {x y b : Nat} (hb : 0 < b) (h : x*b ≤ y*b) : x ≤ y :=
  Nat.le_of_not_lt (fun lt => Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right lt hb) h)

theorem shuffle (a b c d : Nat) : a+b+(c+d) = a+c+(b+d) := by
  rw [Nat.add_assoc a, Nat.add_assoc a c, ← Nat.add_assoc b, Nat.add_comm b c, Nat.add_assoc c]

/-- At one endpoint, l units of an attempted match are lost, k retained.
The competing load times the attempted mass is p. The load unit is b and
c is a certified lower bound on unused capacity in these units. -/
def Feasible (b c l k p : Nat) : Prop :=
  l = 0 ∨ (b*l+c*k)*(l+k) ≤ p*k

/-- If the total load is b+e, the proportional rule loses e parts
for every b parts kept. Rounding toward greater retention also suffices. -/
theorem proportional {b c l k r x e : Nat} (room : r+c ≤ b)
    (load : r+x = b+e) (ratio : b*l ≤ e*k) :
    Feasible b c l k (x*(l+k)) := by
  have limit : e+c ≤ x := cancel (x := r) (by
    rw [Nat.add_comm e, ← Nat.add_assoc, load]
    exact Nat.add_le_add room (Nat.le_refl e))
  have step : b*l+c*k ≤ x*k := Nat.le_trans (Nat.add_le_add ratio (Nat.le_refl _))
    (by rw [← distribute]; exact Nat.mul_le_mul limit (Nat.le_refl k))
  apply Or.inr
  rw [group x, Nat.mul_comm (l+k), ← group x]
  exact Nat.mul_le_mul step (Nat.le_refl _)

theorem cross_cost {a b d l k p : Nat} (hk : 0 < k)
    (balance : d*d ≤ a*b) (constraint : (a*l+b*k)*(l+k) ≤ p*k) :
    (a+b+(d+d))*l ≤ p := by
  have e : a*(l*k)+b*(l*k)+((a*l)*l+(b*k)*k) = (a*l+b*k)*(l+k) := by
    rw [← group a, Nat.mul_comm l k, ← group b, shuffle,
        Nat.add_comm (a*l*k), ← Nat.mul_add, ← Nat.mul_add, ← distribute]
  apply scale_order hk
  rw [group, distribute, distribute a, distribute d]
  exact Nat.le_trans (Nat.add_le_add (Nat.le_refl _) (tilted balance l k))
    (by rw [e]; exact constraint)

/-- An affine majorant of loss. The two parameters m and q allow a
nonzero intercept when the mean is past the contact point. -/
theorem plane {b c l k p m q d : Nat} (hb : 0 < b) (legal : Feasible b c l k p)
    (balance : d*d ≤ (m*b)*(m*c+q)) :
    (m*b+(m*c+q)+(d+d))*l ≤ m*p+q*(l+k) := by
  cases Nat.eq_zero_or_pos l with
  | inl z => rw [z, Nat.mul_zero]; exact Nat.zero_le _
  | inr hl =>
    have data := Or.resolve_left legal (Nat.ne_of_gt hl)
    have hk : 0 < k := by
      apply Nat.lt_of_not_ge
      intro h
      rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero, Nat.add_zero, Nat.add_zero] at data
      exact Nat.not_le_of_gt (Nat.mul_pos (Nat.mul_pos hb hl) hl) data
    apply cross_cost hk balance
    have e : (m*b*l+(m*c+q)*k) = m*(b*l+c*k)+q*k := by
      rw [distribute, ← Nat.add_assoc, group m b, group m c, ← Nat.mul_add]
    rw [e, distribute, distribute (m*p), group m, group m, group q, group q,
        Nat.mul_comm k (l+k)]
    exact Nat.add_le_add (Nat.mul_le_mul (Nat.le_refl _) data) (Nat.le_refl _)

end EndpointCapacity


namespace EndpointCapacity

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => total f i + f i

theorem plane_sum {b c m q d : Nat} (hb : 0 < b)
    (test : d*d ≤ (m*b)*(m*c+q)) (l k p : Nat → Nat) (n : Nat)
    (valid : ∀ i, i < n → Feasible b c (l i) (k i) (p i)) :
    (m*b+(m*c+q)+(d+d))*total l n ≤ m*total p n+q*(total l n+total k n) := by
  induction n with
  | zero => rw [total, total, total, Nat.add_zero, Nat.mul_zero, Nat.mul_zero,
      Nat.mul_zero, Nat.add_zero]; exact Nat.le_refl _
  | succ i ih =>
    have prev := ih (fun j hj => valid j (Nat.lt_succ_of_lt hj))
    have step := plane hb (valid i (Nat.lt_succ_self i)) test
    rw [total, total, total, Nat.mul_add, Nat.mul_add m,
        shuffle (total l i), Nat.mul_add q, shuffle (m * total p i)]
    exact Nat.add_le_add prev step

theorem recover {b r l k x y : Nat} (hx : 0 < x)
    (bound : x*l ≤ y*(l+k)) (claim : r*x + b*y ≤ b*x) :
    r*(l+k) ≤ b*k := by
  have full := Nat.mul_le_mul claim (Nat.le_refl (l+k))
  rw [distribute, group b y] at full
  have part := Nat.le_trans (Nat.add_le_add (Nat.le_refl (r*x*(l+k)))
    (Nat.mul_le_mul (Nat.le_refl b) bound)) full
  rw [← group b x, Nat.mul_add (b*x) l, Nat.add_comm (r*x*(l+k))] at part
  have limit := cancel part
  rw [group r, Nat.mul_comm x, ← group r, group b, Nat.mul_comm x, ← group b] at limit
  exact scale_order hx limit

theorem under_budget {b c m q d u r : Nat} (hb : 0 < b)
    (test : d*d ≤ (m*b)*(m*c+q)) (l k p : Nat → Nat) (n : Nat)
    (valid : ∀ i, i < n → Feasible b c (l i) (k i) (p i))
    (budget : total p n ≤ u*(total l n+total k n))
    (pos : 0 < m*b+(m*c+q)+(d+d))
    (claim : r*(m*b+(m*c+q)+(d+d))+b*(m*u+q) ≤ b*(m*b+(m*c+q)+(d+d))) :
    r*(total l n+total k n) ≤ b*total k n := by
  apply recover pos _ claim
  have h := plane_sum hb test l k p n valid
  rw [distribute (m*u), group m u]
  exact Nat.le_trans h (Nat.add_le_add (Nat.mul_le_mul (Nat.le_refl m) budget) (Nat.le_refl _))

/-- The line through zero loss uses any certified lower square root t.
The assessed mean u can include losses from arbitrarily dependent events. -/
theorem line {b c t u r : Nat} (hb : 0 < b) (root : t*t ≤ b*c)
    (l k p : Nat → Nat) (n : Nat)
    (valid : ∀ i, i < n → Feasible b c (l i) (k i) (p i))
    (budget : total p n ≤ u*(total l n+total k n))
    (claim : r*(b+c+(t+t))+b*u ≤ b*(b+c+(t+t))) :
    r*(total l n+total k n) ≤ b*total k n := by
  have test : t*t ≤ (1*b)*(1*c+0) := by rw [Nat.one_mul, Nat.one_mul]; exact root
  apply under_budget hb test l k p n valid budget
  · rw [Nat.one_mul]
    exact Nat.lt_of_lt_of_le hb (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  · rw [Nat.one_mul, Nat.one_mul, Nat.one_mul]
    exact claim

theorem square_sum (x y : Nat) :
    x*x+y*y+(x*y+x*y) = (x+y)*(x+y) := by
  rw [distribute x y, Nat.mul_add, Nat.mul_add y, Nat.mul_comm y x,
      shuffle (x*x), Nat.add_comm (y*y)]

/-- Beyond contact the support line touches the reciprocal at c+t.
Any u up to this value is covered by the same certificate. -/
theorem curve {b c t u r : Nat} (hb : 0 < b) (root : b*c ≤ t*t)
    (l k p : Nat → Nat) (n : Nat)
    (valid : ∀ i, i < n → Feasible b c (l i) (k i) (p i))
    (budget : total p n ≤ u*(total l n+total k n))
    (limit : u ≤ c+t) (claim : r*(b+t) ≤ b*b) :
    r*(total l n+total k n) ≤ b*total k n := by
  obtain ⟨q,hq⟩ := difference root
  have test : (b*t)*(b*t) ≤ (b*b)*(b*c+q) := by
    rw [hq, exchange b t b t]
    exact Nat.le_refl _
  apply under_budget hb test l k p n valid budget
  · rw [hq, square_sum]
    have pos := Nat.lt_of_lt_of_le hb (Nat.le_add_right b t)
    exact Nat.mul_pos pos pos
  · have step : b*u+q ≤ t*(b+t) := by
      have up := Nat.add_le_add (Nat.mul_le_mul (Nat.le_refl b) limit) (Nat.le_refl q)
      rw [Nat.mul_add, Nat.add_comm (b*c), Nat.add_assoc, hq, Nat.mul_comm b t, ← Nat.mul_add] at up
      exact up
    rw [hq, square_sum, ← group r, Nat.mul_add (b+t) b]
    have u1 := Nat.add_le_add (Nat.mul_le_mul claim (Nat.le_refl (b+t)))
      (Nat.mul_le_mul (Nat.le_refl b) step)
    rw [group b b, ← Nat.mul_add, ← distribute, Nat.mul_add (b+t) b] at u1
    exact u1

end EndpointCapacity


namespace EndpointCapacity

def Guaranteed (b c u r : Nat) : Prop :=
  ∀ (l k p : Nat → Nat) (n : Nat),
    (∀ i, i < n → Feasible b c (l i) (k i) (p i)) →
    total p n ≤ u*(total l n+total k n) →
    r*(total l n+total k n) ≤ b*total k n

def pair (x y : Nat) : Nat → Nat
  | 0 => x
  | _+1 => y

theorem pair_sum (x y : Nat) : total (pair x y) 2 = x+y := by
  change 0+x+y = x+y
  rw [Nat.zero_add]

theorem test_pair {b c u r l k p w : Nat} (h : Guaranteed b c u r)
    (one : Feasible b c l k p) (price : p = u*(l+(k+w))) :
    r*(l+(k+w)) ≤ b*(k+w) := by
  have valid : ∀ i, i < 2 →
      Feasible b c (pair l 0 i) (pair k w i) (pair p 0 i) := by
    intro i _
    cases i with
    | zero => exact one
    | succ _ => exact Or.inl rfl
  have bound := h (pair l 0) (pair k w) (pair p 0) 2 valid
  rw [pair_sum, pair_sum, pair_sum, Nat.add_zero, Nat.add_zero] at bound
  exact bound (Nat.le_of_eq price)

/-- A positive load at contact can be repeated with arbitrary multiplicity v. -/
theorem atom (b c t v : Nat) :
    Feasible b c (t*v) (b*v) ((c+t)*(t*v+b*v)) := by
  apply Or.inr
  rw [← group b t, Nat.mul_comm b t, group t b, Nat.add_comm (t*(b*v)),
      ← distribute, group (c+t), group (c+t), Nat.mul_comm (b*v) (t*v+b*v)]
  exact Nat.le_refl _

theorem contact {b c t : Nat} (root : t*t = b*c) :
    (b+c+(t+t))*t = (t+b)*(c+t) := by
  rw [distribute, distribute b, distribute t t, distribute t b,
      Nat.mul_add t, Nat.mul_add b, Nat.mul_comm t c, ← root,
      Nat.add_comm (b*t) (c*t), shuffle (c*t) (b*t), Nat.add_comm (b*t)]

/-- The worst distribution on the line uses no load and the contact load.
Here s and u are their respective multiplicities. -/
theorem line_iff {b c t u r : Nat} (hb : 0 < b) (ht : 0 < t)
    (root : t*t = b*c) (small : u ≤ c+t) :
    Guaranteed b c u r ↔ r*(b+c+(t+t))+b*u ≤ b*(b+c+(t+t)) := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := difference small
    have mass : t*u+(b*u+(t+b)*s) = (t+b)*(c+t) := by
      rw [← Nat.add_assoc, ← distribute t b, ← Nat.mul_add, hs]
    have price : (c+t)*(t*u+b*u) = u*(t*u+(b*u+(t+b)*s)) := by
      rw [mass, ← distribute, Nat.mul_comm u, Nat.mul_comm (t+b) (c+t), group]
    have bound := test_pair h (atom b c t u) price
    have term := Nat.add_le_add bound (Nat.le_refl (b*(t*u)))
    rw [← Nat.mul_add b, Nat.add_comm (b*u+(t+b)*s), mass, ← contact root] at term
    apply scale_order ht
    rw [distribute, group r, group b u, Nat.mul_comm u t, group b]
    exact term
  · intro claim l k p n valid budget
    exact line hb (Nat.le_of_eq root) l k p n valid budget claim

/-- Beyond contact the constant load is extremal. This includes zero slack. -/
theorem curve_iff {b c t r : Nat} (hb : 0 < b) (big : b*c ≤ t*t) :
    Guaranteed b c (c+t) r ↔ r*(b+t) ≤ b*b := by
  constructor
  · intro h
    have one : Feasible b c t b ((c+t)*(t+b)) := by
      have s := atom b c t 1
      rw [Nat.mul_one, Nat.mul_one] at s
      exact s
    have result := test_pair (w:=0) h one rfl
    rw [Nat.add_comm t] at result
    exact result
  · intro claim l k p n valid budget
    exact curve hb big l k p n valid budget (Nat.le_refl _) claim

end EndpointCapacity


namespace EndpointCapacity
universe u

theorem aligned {x y s t : Nat} (a : y ≤ x) (b : t ≤ s) :
    x*t+y*s ≤ x*s+y*t := by
  obtain ⟨z,h⟩ := difference a
  rw [← h, distribute, distribute, Nat.add_comm (y*t+z*t),
      ← Nat.add_assoc, Nat.add_comm (y*s+z*s), ← Nat.add_assoc, Nat.add_comm (y*t) (y*s)]
  exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul (Nat.le_refl z) b)

theorem cells (p q a b c d : Nat) :
    (p*a+q*b)*(p*c+q*d) = p*p*(a*c)+q*q*(b*d)+p*q*(a*d+b*c) := by
  rw [distribute, Nat.mul_add, Nat.mul_add (q*b), exchange p a p c, exchange p a q d,
      exchange q b p c, exchange q b q d, Nat.mul_comm q p, Nat.add_comm (p*q*(b*c)),
      shuffle, ← Nat.mul_add]

theorem two_slices {x y s t n v w : Nat} (a : y ≤ x) (b : t ≤ s)
    (left : x*s ≤ n*v) (right : y*t ≤ n*w) (p q : Nat) :
    (p*x+q*y)*(p*s+q*t) ≤ (p*n+q*n)*(p*v+q*w) := by
  have mixed := Nat.le_trans (aligned a b) (Nat.add_le_add left right)
  rw [Nat.add_comm (n*v)] at mixed
  rw [cells, cells p q n n]
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul (Nat.le_refl _) left) (Nat.mul_le_mul (Nat.le_refl _) right))
    (Nat.mul_le_mul (Nat.le_refl _) mixed)

def Falling {X : Type u} (before : X → X → Prop) (f : X → Nat) : Prop :=
  ∀ x y, before x y → f y ≤ f x

def Associated {X : Type u} (before : X → X → Prop) (mass : (X → Nat) → Nat) : Prop :=
  (∀ x, before x x) ∧
  (∀ f g, (∀ x, f x ≤ g x) → mass f ≤ mass g) ∧
  ∀ f g, Falling before f → Falling before g →
    mass f * mass g ≤ mass (fun _ => 1) * mass (fun x => f x * g x)

theorem initial {X : Type u} (x : X) (before : X → X → Prop) (refl : ∀ y, before y y) :
    Associated before (fun f => f x) := by
  refine ⟨refl, fun _ _ h => h x, ?_⟩
  intro f g _ _
  rw [Nat.one_mul]
  exact Nat.le_refl _

def lifted {X : Type u} (before : X → X → Prop) (x y : Bool × X) : Prop :=
  (x.1 = true → y.1 = true) ∧ before x.2 y.2

noncomputable def branch {X : Type u} (mass : (X → Nat) → Nat) (p q : Nat)
    (f : Bool × X → Nat) : Nat :=
  p*mass (fun x => f (false,x)) + q*mass (fun x => f (true,x))

theorem section_falls {X : Type u} {before : X → X → Prop} {f : Bool × X → Nat}
    (h : Falling (lifted before) f) (s : Bool) :
    Falling before (fun x => f (s,x)) :=
  fun x y e => h (s,x) (s,y) ⟨fun z => z, e⟩

theorem sections_ordered {X : Type u} {before : X → X → Prop} {mass : (X → Nat) → Nat}
    (law : Associated before mass) {f : Bool × X → Nat} (h : Falling (lifted before) f) :
    mass (fun x => f (true,x)) ≤ mass (fun x => f (false,x)) :=
  law.2.1 _ _ (fun x => h (false,x) (true,x) ⟨fun _ => rfl, law.1 x⟩)

/-- One independent bit with arbitrary integer weights preserves association.
The two observables may depend on all the same bits. -/
theorem insert_bit {X : Type u} {before : X → X → Prop} {mass : (X → Nat) → Nat}
    (law : Associated before mass) (p q : Nat) :
    Associated (lifted before) (branch mass p q) := by
  refine ⟨fun x => ⟨fun z => z, law.1 x.2⟩, ?_, ?_⟩
  · intro f g h
    exact Nat.add_le_add
      (Nat.mul_le_mul (Nat.le_refl p) (law.2.1 _ _ (fun x => h (false,x))))
      (Nat.mul_le_mul (Nat.le_refl q) (law.2.1 _ _ (fun x => h (true,x))))
  · intro f g hf hg
    have piece := fun s => law.2.2 _ _ (section_falls hf s) (section_falls hg s)
    exact two_slices (sections_ordered law hf) (sections_ordered law hg)
      (piece false) (piece true) p q

end EndpointCapacity


namespace EndpointCapacity
universe u

theorem take_left {A : Type u} {p : Prop} [d : Decidable p] (hp : p) (a b : A) :
    (if p then a else b) = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse h => exact (h hp).elim

theorem take_right {A : Type u} {p : Prop} [d : Decidable p] (hp : ¬ p) (a b : A) :
    (if p then a else b) = b := by
  cases d with
  | isTrue h => exact (hp h).elim
  | isFalse _ => rfl

theorem read_branch (a b x y : UInt64) :
    (if a < b then x else y).toNat =
    if a.toNat < b.toNat then x.toNat else y.toNat := by
  cases (inferInstance : Decidable (a < b)) with
  | isTrue e =>
    have h : a.toNat < b.toNat := e
    rw [take_left e, take_left h]
  | isFalse e =>
    have h : ¬ a.toNat < b.toNat := e
    rw [take_right e, take_right h]

theorem reduce_small {n m : Nat} (h : n < m) : n % m = n := by
  cases n with
  | zero => rfl
  | succ n =>
    change (if m ≤ n + 1 then _ else _) = _
    split
    next k => exact (Nat.not_le_of_gt h k).elim
    next => rfl

def Stores (x : UInt64) (n v : Nat) : Prop := x.toNat = n ∧ n ≤ v

theorem put_sum {x y : UInt64} {i j a b : Nat} (hx : Stores x i a) (hy : Stores y j b)
    (room : a+b < 18446744073709551616) : Stores (x+y) (i+j) (a+b) := by
  have limit := Nat.add_le_add hx.2 hy.2
  refine ⟨?_, limit⟩
  change (x.toNat + y.toNat) % 18446744073709551616 = _
  rw [hx.1, hy.1]
  exact reduce_small (Nat.lt_of_le_of_lt limit room)

theorem put_product {x y : UInt64} {i j a b : Nat} (hx : Stores x i a) (hy : Stores y j b)
    (room : a*b < 18446744073709551616) : Stores (x*y) (i*j) (a*b) := by
  have limit := Nat.mul_le_mul hx.2 hy.2
  refine ⟨?_, limit⟩
  change (x.toNat * y.toNat) % 18446744073709551616 = _
  rw [hx.1, hy.1]
  exact reduce_small (Nat.lt_of_le_of_lt limit room)

/-- Accept 1, reject 0, return 2 for an unsupported input.
The scale is 2^30. The fourth input is a proposed retention numerator. -/
def screen (c t u r : UInt64) : UInt64 :=
  if 1073741824 < c then 2 else if 4294967295 < t then 2 else
  if 1073741824 < r then 2 else if c+t < u then 2 else
  if 1073741824*c < t*t then
    if 1152921504606846976 < r*(1073741824+t) then 0 else 1
  else
    let d := 1073741824+c+(t+t)
    if 1073741824*d < r*d+1073741824*u then 0 else 1

theorem screen_code (c t u r : UInt64) :
    screen c t u r =
    (if 1073741824 < c then 2 else if 4294967295 < t then 2 else
     if 1073741824 < r then 2 else if c+t < u then 2 else
     if 1073741824*c < t*t then
       if 1152921504606846976 < r*(1073741824+t) then 0 else 1
     else
       let d := 1073741824+c+(t+t)
       if 1073741824*d < r*d+1073741824*u then 0 else 1) := rfl

def criterion (c t u r : Nat) : Nat :=
  if 1073741824 < c then 2 else if 4294967295 < t then 2 else
  if 1073741824 < r then 2 else if c+t < u then 2 else
  if 1073741824*c < t*t then
    if 1152921504606846976 < r*(1073741824+t) then 0 else 1
  else
    let d := 1073741824+c+(t+t)
    if 1073741824*d < r*d+1073741824*u then 0 else 1

/-- All four input words, including values outside the supported grid. -/
theorem screen_exact (c t u r : UInt64) :
    (screen c t u r).toNat = criterion c.toNat t.toNat u.toNat r.toNat := by
  rw [screen_code]
  dsimp only [criterion]
  rw [read_branch, read_branch, read_branch, read_branch, read_branch, read_branch, read_branch,
      show (1073741824 : UInt64).toNat = 1073741824 from rfl,
      show (4294967295 : UInt64).toNat = 4294967295 from rfl,
      show (1152921504606846976 : UInt64).toNat = 1152921504606846976 from rfl]
  split
  next => rfl
  next hc =>
    split
    next => rfl
    next ht =>
      split
      next => rfl
      next hr =>
        have a : Stores c c.toNat 1073741824 := ⟨rfl,Nat.le_of_not_lt hc⟩
        have v : Stores t t.toNat 4294967295 := ⟨rfl,Nat.le_of_not_lt ht⟩
        have w : Stores r r.toNat 1073741824 := ⟨rfl,Nat.le_of_not_lt hr⟩
        have b : Stores 1073741824 1073741824 1073741824 := ⟨rfl,Nat.le_refl _⟩
        have top := put_sum a v (by decide)
        rw [top.1]
        split
        next => rfl
        next hu =>
          have z : Stores u u.toNat 5368709119 := ⟨rfl,Nat.le_trans (Nat.le_of_not_lt hu) top.2⟩
          have d := put_sum (put_sum b a (by decide)) (put_sum v v (by decide)) (by decide)
          have rhs := put_sum (put_product w d (by decide)) (put_product b z (by decide)) (by decide)
          rw [(put_product b a (by decide)).1, (put_product v v (by decide)).1,
              (put_product w (put_sum b v (by decide)) (by decide)).1,
              (put_product b d (by decide)).1, rhs.1]
          split <;> split <;> rfl

end EndpointCapacity


namespace EndpointCapacity

theorem approved {c t u r : Nat} (ok : criterion c t u r = 1) :
    Guaranteed 1073741824 c u r := by
  dsimp only [criterion] at ok
  split at ok
  next => exact (Nat.ne_of_gt (show 1 < 2 from by decide) ok).elim
  next =>
    split at ok
    next => exact (Nat.ne_of_gt (show 1 < 2 from by decide) ok).elim
    next =>
      split at ok
      next => exact (Nat.ne_of_gt (show 1 < 2 from by decide) ok).elim
      next =>
        split at ok
        next => exact (Nat.ne_of_gt (show 1 < 2 from by decide) ok).elim
        next mean =>
          intro l k p n valid budget
          split at ok
          next high =>
            split at ok
            next => exact (Nat.zero_ne_one ok).elim
            next pay =>
              exact curve (by decide) (Nat.le_of_lt high) l k p n valid budget
                (Nat.le_of_not_lt mean) (Nat.le_of_not_lt pay)
          next low =>
            split at ok
            next => exact (Nat.zero_ne_one ok).elim
            next pay =>
              exact line (by decide) (Nat.le_of_not_lt low) l k p n valid budget
                (Nat.le_of_not_lt pay)

/-- A successful word test controls the retained mass over every
finite stream meeting the local constraints and the single mean bound. -/
theorem live {c t u r : UInt64} (ok : screen c t u r = 1)
    (l k p : Nat → Nat) (n : Nat)
    (valid : ∀ i, i < n → Feasible 1073741824 c.toNat (l i) (k i) (p i))
    (budget : total p n ≤ u.toNat*(total l n+total k n)) :
    r.toNat*(total l n+total k n) ≤ 1073741824*total k n := by
  have eq := screen_exact c t u r
  rw [ok] at eq
  exact approved eq.symm l k p n valid budget

/-- At the indicated sharp inputs the word test is complete as well.
The first case is an exact positive square. The second uses u = c+t. -/
theorem sharp_screen (c t u r : UInt64)
    (room : c.toNat ≤ 1073741824)
    (width : t.toNat ≤ 4294967295)
    (range : r.toNat ≤ 1073741824)
    (fit : u.toNat ≤ c.toNat+t.toNat)
    (exactness : (0 < t.toNat ∧ t.toNat*t.toNat = 1073741824*c.toNat) ∨
      (1073741824*c.toNat < t.toNat*t.toNat ∧ u.toNat = c.toNat+t.toNat)) :
    (screen c t u r).toNat = 1 ↔ Guaranteed 1073741824 c.toNat u.toNat r.toNat := by
  rw [screen_exact]
  constructor
  · exact approved
  · intro h
    dsimp only [criterion]
    rw [take_right (Nat.not_lt_of_ge room), take_right (Nat.not_lt_of_ge width),
        take_right (Nat.not_lt_of_ge range), take_right (Nat.not_lt_of_ge fit)]
    cases exactness with
    | inl a =>
      have bound := (line_iff (by decide) a.1 a.2 fit).mp h
      rw [take_right (Nat.not_lt_of_ge (Nat.le_of_eq a.2)),
          take_right (Nat.not_lt_of_ge bound)]
    | inr a =>
      rw [a.2] at h
      have bound := (curve_iff (by decide) (Nat.le_of_lt a.1)).mp h
      rw [take_left a.1, take_right (Nat.not_lt_of_ge bound)]

end EndpointCapacity


namespace EndpointCapacity
universe u

/-- The measured side is represented by a finite list in a common unit.
A list can carry integer weights in its entries, without repeating rows. -/
def Represented {X : Type u} (mass : (X → Nat) → Nat) (f : X → Nat)
    (z c u : Nat) : Prop :=
  ∃ (l k p : Nat → Nat) (n : Nat),
    (∀ i, i < n → Feasible 1073741824 c (l i) (k i) (p i)) ∧
    total p n ≤ u*(total l n+total k n) ∧
    total l n+total k n = z*mass (fun _ => 1) ∧ total k n = mass f

theorem side {X : Type u} {mass : (X → Nat) → Nat} {f : X → Nat}
    {z : Nat} {c t u r : UInt64} (ok : screen c t u r = 1)
    (run : Represented mass f z c.toNat u.toNat) :
    r.toNat*(z*mass (fun _ => 1)) ≤ 1073741824*mass f := by
  obtain ⟨l,k,p,n,h,v,w,e⟩ := run
  rw [← w, ← e]
  exact live ok l k p n h v

theorem paired {X : Type u} {before : X → X → Prop} {mass : (X → Nat) → Nat}
    (law : Associated before mass) {f g w : X → Nat} {z : Nat}
    (hf : Falling before f) (hg : Falling before g)
    (lf : ∀ x, f x ≤ z) (lg : ∀ x, g x ≤ z)
    (worst : ∀ x, f x ≤ w x ∨ g x ≤ w x) :
    mass f * mass g ≤ mass (fun _ => 1) * mass (fun x => z*w x) := by
  apply Nat.le_trans (law.2.2 f g hf hg)
  apply Nat.mul_le_mul (Nat.le_refl _)
  apply law.2.1
  intro x
  cases worst x with
  | inl a =>
    rw [Nat.mul_comm (f x)]
    exact Nat.mul_le_mul (lg x) a
  | inr a => exact Nat.mul_le_mul (lf x) a

theorem normalize {r s z n b x y v : Nat}
    (pos : 0 < n) (left : r*(z*n) ≤ b*x) (right : s*(z*n) ≤ b*y)
    (corr : x*y ≤ n*v) :
    r*s*(z*z*n) ≤ b*b*v := by
  have bound := Nat.mul_le_mul left right
  rw [exchange r, exchange z n z n, exchange b x b y] at bound
  have step := Nat.le_trans bound (Nat.mul_le_mul (Nat.le_refl (b*b)) corr)
  rw [← group (z*z), ← group (r*s), Nat.mul_comm n v, ← group (b*b)] at step
  exact scale_order pos step

/-- Two accepted estimates, expressed in the same mass units, control
the joint match even if both endpoints use the very same outside bits.
Taking w to be the smaller of the two retentions satisfies the last test. -/
theorem simultaneous {X : Type u} {before : X → X → Prop} {mass : (X → Nat) → Nat}
    (law : Associated before mass) (pos : 0 < mass (fun _ => 1))
    {f g w : X → Nat} {z : Nat} {c t u r a d v s : UInt64}
    (ok : screen c t u r = 1) (other : screen a d v s = 1)
    (first : Represented mass f z c.toNat u.toNat)
    (second : Represented mass g z a.toNat v.toNat)
    (hf : Falling before f) (hg : Falling before g)
    (lf : ∀ x, f x ≤ z) (lg : ∀ x, g x ≤ z)
    (worst : ∀ x, f x ≤ w x ∨ g x ≤ w x) :
    r.toNat*s.toNat*(z*z*mass (fun _ => 1)) ≤
      1152921504606846976*mass (fun x => z*w x) :=
  normalize pos (side ok first) (side other second) (paired law hf hg lf lg worst)

end EndpointCapacity
