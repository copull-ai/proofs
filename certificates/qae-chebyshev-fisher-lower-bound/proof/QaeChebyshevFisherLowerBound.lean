set_option genInjectivity false

/-!
# Odd rotations, Fisher information and binary separation

Copull. Natsuki Yamaguchi, https://copull.ai, https://github.com/copull-ai/proofs
SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0

A depth is charged once at zero and at face value elsewhere.
The algebra uses a formal angular tangent on the unit circle.
All statistical masses below share a common integer unit.
-/

namespace Qae

def degree (n : Nat) := 2*n + 1
def weight (n : Nat) := degree n * degree n
def cost (n : Nat) := if n < 1 then 1 else n

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => total f i + f i

def bill (d s : Nat → Nat) := total (fun i => cost (d i) * s i)
def power (d s : Nat → Nat) := total (fun i => weight (d i) * s i)

theorem left {A : Type} {p : Prop} [dec : Decidable p] (h : p) (x y : A) :
    (if p then x else y) = x := by
  cases dec with
  | isTrue _ => rfl
  | isFalse e => exact (e h).elim

theorem right {A : Type} {p : Prop} [dec : Decidable p] (h : ¬p) (x y : A) :
    (if p then x else y) = y := by
  cases dec with
  | isTrue e => exact (h e).elim
  | isFalse _ => rfl

theorem group (a b c : Nat) : (a*b)*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ b, Nat.mul_add, ih]

theorem dist (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem interchange (a b c : Nat) : a*(b*c) = b*(a*c) := by
  rw [← group, Nat.mul_comm a b, group]

end Qae

namespace Qae

theorem erase (a b : Nat) : a+b-b = a := by
  induction b with
  | zero => rfl
  | succ b ih => exact (Nat.succ_sub_succ (a+b) b).trans ih

theorem remainder {a b : Nat} (h : a ≤ b) : b-a+a = b := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  rw [Nat.add_comm a, erase]

theorem total_le {f g : Nat → Nat} (n : Nat) (h : ∀ i, f i ≤ g i) :
    total f n ≤ total g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add ih (h n)

theorem concat (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i+g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [total, total, total, ih, Nat.add_assoc, Nat.add_left_comm (total g i), Nat.add_assoc]

theorem shift (f : Nat → Nat) (n k : Nat) :
    total (fun i => f (i+k)) n ≤ total f (n+k) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [Nat.succ_add, total, total]
    exact Nat.add_le_add ih (Nat.le_refl _)

theorem extend (f : Nat → Nat) (n k : Nat) : total f n ≤ total f (n+k) := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

def overlap (p q : Nat) := if p < q then p else q
def loss (p q : Nat) (decision : Bool) := if decision then p else q

theorem smaller (p q : Nat) : overlap p q ≤ p ∧ overlap p q ≤ q := by
  unfold overlap
  split
  next h => exact ⟨Nat.le_refl _, Nat.le_of_lt h⟩
  next h => exact ⟨Nat.le_of_not_lt h, Nat.le_refl _⟩

/-- An observation-dependent test attains the overlap, including ties. -/
theorem binary_optimum (p q : Nat → Nat) (n : Nat) :
    ∃ best : Nat → Bool,
      total (fun i => loss (p i) (q i) (best i)) n = total (fun i => overlap (p i) (q i)) n ∧
      ∀ test : Nat → Bool, total (fun i => overlap (p i) (q i)) n ≤
        total (fun i => loss (p i) (q i) (test i)) n := by
  refine ⟨fun i => if p i < q i then true else false, ?_, ?_⟩
  · induction n with
    | zero => rfl
    | succ i ih =>
      rw [total, total, ih]
      dsimp only [overlap]
      split <;> rfl
  · intro test
    apply total_le
    intro i
    cases test i with
    | false => exact (smaller (p i) (q i)).2
    | true => exact (smaller (p i) (q i)).1

/-- e is twice the estimate in lattice units. Both boundary ties count. -/
def high (r a e p : Nat) := if 2*a+r ≤ e then p else 0
def low (r a e p : Nat) := if e+r ≤ 2*a then p else 0
def miss (r a e p : Nat) := if 2*a+r ≤ e then p else low r a e p

theorem disjoint {r : Nat} (pos : 0 < r) (a e p : Nat) :
    high r a e p + low r a e p = miss r a e p := by
  unfold high miss
  split
  next h =>
    have bad : ¬ e+r ≤ 2*a := Nat.not_le_of_gt (Nat.lt_trans
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) h) (Nat.lt_add_of_pos_right pos))
    exact congrArg (fun z => p+z) (right bad _ _)
  next => exact Nat.zero_add _

/-- Le Cam's two-point argument, in one-sided form so that overlapping
pairs on a lattice may be summed without paying an extra factor of two. -/
theorem two_point {r g : Nat} (le : r ≤ g) (a e p q : Nat) :
    overlap p q ≤ high r a e p + low r (a+g) e q := by
  unfold high
  split
  next => exact Nat.le_trans (smaller p q).1 (Nat.le_add_right _ _)
  next h =>
    have l : e+r ≤ 2*(a+g) := by
      rw [Nat.mul_add, Nat.two_mul g]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt (Nat.lt_of_not_ge h)) r)
        (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.add_le_add le le) _)
    unfold low
    rw [left l, Nat.zero_add]
    exact (smaller p q).2

theorem columns (p : Nat → Nat) (e n : Nat) {r g : Nat} (pos : 0 < r) (le : r ≤ g) :
    total (fun a => overlap (p a) (p (a+g))) n ≤
    total (fun a => miss r a e (p a)) (n+g) := by
  let u := fun a => high r a e (p a)
  let v := fun a => low r a e (p a)
  calc
    _ ≤ total (fun a => u a + v (a+g)) n := total_le n (fun a => two_point le a e _ _)
    _ = total u n + total (fun a => v (a+g)) n := concat _ _ _
    _ ≤ total u (n+g) + total v (n+g) := Nat.add_le_add (extend u n g) (shift v n g)
    _ = total (fun a => u a + v a) (n+g) := (concat _ _ _).symm
    _ ≤ _ := total_le _ (fun a => Nat.le_of_eq (disjoint pos a e (p a)))

/-- Joint masses p x a include the prior. x may encode a complete
adaptive transcript. A shift beyond the last grid point has zero mass. -/
def pairs (p : Nat → Nat → Nat) (X N g : Nat) :=
  if g ≤ N then total (fun x => total (fun a => overlap (p x a) (p x (a+g))) (N-g)) X else 0

def tail (p : Nat → Nat → Nat) (estimate : Nat → Nat) (X N r : Nat) :=
  total (fun x => total (fun a => miss r a (estimate x) (p x a)) N) X

theorem shifted_bound (p : Nat → Nat → Nat) (estimate : Nat → Nat)
    (X N : Nat) {r g : Nat} (pos : 0 < r) (le : r ≤ g) :
    pairs p X N g ≤ tail p estimate X N r := by
  unfold pairs
  split
  next h =>
    apply total_le
    intro x
    have result := columns (p x) (estimate x) (N-g) pos le
    rw [remainder h] at result
    exact result
  next => exact Nat.zero_le _

end Qae

namespace Qae

theorem product_square (a b : Nat) : (a*b)*(a*b) = (a*a)*(b*b) := by
  rw [group, interchange b a, ← group]

theorem sum_square (a b : Nat) : (a+b)*(a+b) = (a*a+b*b)+(a*b+a*b) := by
  rw [Nat.mul_add, dist, dist, Nat.mul_comm b a, Nat.add_right_comm, Nat.add_comm (a*b) (b*b),
      Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc]

theorem square_order {a b : Nat} (h : a*a ≤ b*b) : a ≤ b := by
  apply Nat.le_of_not_lt
  intro lt
  exact Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt lt) (Nat.le_refl b))
    (Nat.mul_lt_mul_of_pos_left lt (Nat.lt_of_le_of_lt (Nat.zero_le b) lt))) h

theorem rearrange {a b : Nat} (h : a ≤ b) : a*b + a*b ≤ a*a + b*b := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  conv =>
    lhs
    rhs
    rw [Nat.mul_comm]
  rw [Nat.mul_add a a k, Nat.add_assoc, Nat.add_comm (a*k), Nat.mul_add (a+k)]
  exact Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.mul_le_mul (Nat.le_add_right a k) (Nat.le_refl k)) _) _

theorem twice {a b x : Nat} (h : x*x ≤ a*b) : x+x ≤ a+b := by
  have bal : a*b+a*b ≤ a*a+b*b := by
    cases Nat.le_total a b with
    | inl l => exact rearrange l
    | inr l => rw [Nat.mul_comm a b, Nat.add_comm (a*a)]; exact rearrange l
  have step := Nat.add_le_add h h
  apply square_order
  rw [sum_square, sum_square a b]
  exact Nat.add_le_add (Nat.le_trans step bal) step

theorem accumulate {a b x u v y : Nat} (h : x*x ≤ a*b) (k : y*y ≤ u*v) :
    (x+y)*(x+y) ≤ (a+u)*(b+v) := by
  have t : x*y*(x*y) ≤ a*v*(u*b) := by
    rw [product_square, Nat.mul_comm u b, group a v, interchange v b, Nat.mul_comm v u, ← group a b]
    exact Nat.mul_le_mul h k
  rw [sum_square, Nat.mul_add, dist, dist, Nat.add_comm (a*v), Nat.add_add_add_comm (a*b),
      Nat.add_comm (u*b) (a*v)]
  exact Nat.add_le_add (Nat.add_le_add h k) (twice t)

def larger (a b : Nat) := if a < b then b else a

theorem ordered_pair (a b : Nat) :
    overlap a b + larger a b = a+b ∧ overlap a b * larger a b = a*b := by
  unfold overlap larger
  split
  next => exact ⟨rfl,rfl⟩
  next => exact ⟨Nat.add_comm _ _, Nat.mul_comm _ _⟩

/-- Integer lower approximations to square roots can be rounded down
independently on each transcript. No normalization is required. -/
theorem affinity (p q f : Nat → Nat) (n : Nat) (hf : ∀ i, i < n → f i*f i ≤ p i*q i) :
    let S := total (fun i => overlap (p i) (q i)) n
    let T := total (fun i => larger (p i) (q i)) n
    S+T = total p n + total q n ∧ total f n * total f n ≤ S*T := by
  induction n with
  | zero => exact ⟨rfl,Nat.le_refl _⟩
  | succ n ih =>
    have prev := ih (fun i h => hf i (Nat.lt_succ_of_lt h))
    have step := ordered_pair (p n) (q n)
    have h := hf n (Nat.lt_succ_self n)
    rw [← step.2] at h
    refine ⟨?_, accumulate prev.2 h⟩
    dsimp only [total]
    rw [Nat.add_add_add_comm, prev.1, step.1, Nat.add_add_add_comm]

end Qae

namespace Qae

theorem expanded (n : Nat) : weight n = (4*n+4)*n + 1 := by
  have sq : (2*n)*(2*n) = (4*n)*n := by
    rw [group, interchange n 2, ← group 2 2, ← group]
  have twice : 2*n + 2*n = 4*n := (dist 2 2 n).symm
  unfold weight degree
  rw [Nat.mul_add, dist, Nat.one_mul, Nat.mul_one, sq, ← Nat.add_assoc,
      Nat.add_assoc _ (2*n) (2*n), twice, dist (4*n)]

theorem cross (m n : Nat) : n * weight m = (4*m+4)*(m*n)+n := by
  rw [expanded, Nat.mul_add, Nat.mul_one, interchange, Nat.mul_comm n m]

theorem charge {m : Nat} (hm : 0 < m) : cost m = m :=
  right (Nat.not_lt_of_ge hm) _ _

/-- Adding k positive depth units gains k*(4*m*n-1) after cross multiplication. -/
theorem gain {n m : Nat} (hn : 0 < n) (lt : n < m) :
    m * weight n < n * weight m := by
  obtain ⟨k, hk⟩ := Nat.le.dest (Nat.le_of_lt lt)
  have kp : 0 < k := Nat.lt_of_add_lt_add_left (show n+0 < n+k from hk.symm ▸ lt)
  have extra : k < 4*k*(m*n) := by
    have e : 1*k*1 < 4*k*1 := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right (by decide) kp) (by decide)
    rw [Nat.mul_one, Nat.one_mul] at e
    exact Nat.lt_of_lt_of_le e (Nat.mul_le_mul (Nat.le_refl _) (Nat.mul_pos (Nat.lt_trans hn lt) hn))
  have slope : 4*m + 4 = 4*n + 4 + 4*k := by
    rw [← hk, Nat.mul_add, Nat.add_right_comm]
  rw [cross, cross m, Nat.mul_comm n m, slope, dist (4*n+4), Nat.add_assoc _ (4*k*(m*n)),
    Nat.add_comm (4*k*(m*n)) n]
  exact Nat.add_lt_add_left (hk ▸ Nat.add_lt_add_left extra n) _

theorem strict {m n : Nat} (lt : n < m) : m * weight n < weight m * cost n := by
  cases n with
  | zero =>
    change m * 1 < weight m * 1
    rw [Nat.mul_one, Nat.mul_one, expanded]
    have h : 1*m ≤ (4*m+4)*m :=
      Nat.mul_le_mul (Nat.le_trans (show 1 ≤ 4 from by decide) (Nat.le_add_left _ _)) (Nat.le_refl _)
    rw [Nat.one_mul] at h
    exact Nat.lt_succ_of_le h
  | succ n =>
    rw [charge (Nat.zero_lt_succ n), Nat.mul_comm (weight m)]
    exact gain (Nat.zero_lt_succ n) lt

/-- A single over-cap shot reverses the bound strictly. -/
theorem outside {m n : Nat} (hm : 0 < m) (lt : m < n) :
    weight m * cost n < m * weight n := by
  rw [charge (Nat.lt_trans hm lt), Nat.mul_comm]
  exact gain hm lt

theorem efficiency_iff {m : Nat} (hm : 0 < m) (n : Nat) :
    m * weight n ≤ weight m * cost n ↔ n ≤ m := by
  constructor
  · intro h
    exact Nat.le_of_not_lt (fun lt => Nat.not_le_of_gt (outside hm lt) h)
  · intro le
    cases Nat.lt_trichotomy n m with
    | inl lt => exact Nat.le_of_lt (strict lt)
    | inr h =>
      cases h with
      | inl eq => rw [eq, charge hm, Nat.mul_comm]; exact Nat.le_refl _
      | inr lt => exact (Nat.not_le_of_gt lt le).elim

def Within (m : Nat) (d s : Nat → Nat) (t : Nat) :=
  ∀ i, i < t → 0 < s i → d i ≤ m

theorem match_sum {a b x y : Nat} (l : a ≤ b) (r : x ≤ y) :
    a + x = b + y ↔ a = b ∧ x = y := by
  constructor
  · intro h
    exact ⟨Nat.le_antisymm l (Nat.le_of_not_lt (fun lt => Nat.ne_of_lt
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_right lt x) (Nat.add_le_add_left r b)) h)),
      Nat.le_antisymm r (Nat.le_of_not_lt (fun lt => Nat.ne_of_lt
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt a) (Nat.add_le_add_right l y)) h))⟩
  · rintro ⟨e, f⟩
    rw [e, f]

theorem block {m n s : Nat} (hm : 0 < m) (cap : 0 < s → n ≤ m) :
    m * (weight n * s) ≤ weight m * (cost n * s) ∧
    (m * (weight n * s) = weight m * (cost n * s) ↔ (0 < s → n = m)) := by
  cases s with
  | zero =>
    exact ⟨Nat.le_refl 0, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ => rfl⟩
  | succ k =>
    have pos := Nat.zero_lt_succ k
    have le := cap pos
    rw [← group, ← group]
    refine ⟨Nat.mul_le_mul ((efficiency_iff hm n).mpr le) (Nat.le_refl _), ?_, ?_⟩
    · intro e _
      exact Nat.le_antisymm le (Nat.le_of_not_lt (fun lt =>
        Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_right (strict lt) pos) e))
    · intro e
      rw [e pos, charge hm, Nat.mul_comm m]

/-- Every prefix, including empty batches. Equality requires every active
depth to be the cap, even when the initial query and weight are nonzero. -/
theorem trajectory {m q w : Nat} (hm : 0 < m) (init : m*w ≤ weight m*q)
    (d s : Nat → Nat) (t : Nat) (cap : Within m d s t) :
    m*(w + power d s t) ≤ weight m*(q + bill d s t) ∧
    (m*(w + power d s t) = weight m*(q + bill d s t) ↔
      m*w = weight m*q ∧ ∀ i, i < t → 0 < s i → d i = m) := by
  induction t with
  | zero =>
    exact ⟨init, fun h => ⟨h, fun i e => (Nat.not_lt_zero i e).elim⟩, fun h => h.1⟩
  | succ t ih =>
    have a := ih (fun i hi => cap i (Nat.lt_succ_of_lt hi))
    have b := block hm (cap t (Nat.lt_succ_self t))
    change m*(w+(power d s t+weight (d t)*s t)) ≤ weight m*(q+(bill d s t+cost (d t)*s t)) ∧
      (m*(w+(power d s t+weight (d t)*s t)) = weight m*(q+(bill d s t+cost (d t)*s t)) ↔ _)
    rw [← Nat.add_assoc w, ← Nat.add_assoc q, Nat.mul_add m, Nat.mul_add (weight m)]
    refine ⟨Nat.add_le_add a.1 b.1, ?_⟩
    constructor
    · intro eq
      have parts := (match_sum a.1 b.1).mp eq
      have last := a.2.mp parts.1
      refine ⟨last.1, ?_⟩
      intro i hi
      cases Nat.lt_trichotomy i t with
      | inl lt => exact last.2 i lt
      | inr h =>
        cases h with
        | inl e => rw [e]; exact b.2.mp parts.2
        | inr gt => exact (Nat.not_le_of_gt gt (Nat.le_of_lt_succ hi)).elim
    · intro all
      exact (match_sum a.1 b.1).mpr
        ⟨a.2.mpr ⟨all.1, fun i hi => all.2 i (Nat.lt_succ_of_lt hi)⟩,
         b.2.mpr (all.2 t (Nat.lt_succ_self t))⟩

theorem limit {m : Nat} (hm : 0 < m) {d s : Nat → Nat} {t : Nat} (h : Within m d s t) :
    m * power d s t ≤ weight m * bill d s t := by
  have a := (trajectory (q:=0) (w:=0) hm (Nat.le_refl 0) d s t h).1
  rw [Nat.zero_add, Nat.zero_add] at a
  exact a

/-- The ceiling is necessary and sufficient for a uniform guarantee.
An individual mixed schedule need not satisfy the converse. -/
theorem cap_iff {m : Nat} (hm : 0 < m) (k : Nat) :
    (∀ d s t, Within k d s t → m*power d s t ≤ weight m*bill d s t) ↔ k ≤ m := by
  constructor
  · intro h
    have one := h (fun _ => k) (fun _ => 1) 1 (fun _ _ _ => Nat.le_refl _)
    change m*(0+weight k*1) ≤ weight m*(0+cost k*1) at one
    rw [Nat.zero_add, Nat.zero_add, Nat.mul_one, Nat.mul_one] at one
    exact (efficiency_iff hm k).mp one
  · intro le d s t h
    exact limit hm (d:=d) (s:=s) (fun i hi hs => Nat.le_trans (h i hi hs) le)

theorem mixed_boundary :
    let d := fun i : Nat => if i < 1 then 2 else 0
    let s := fun _ : Nat => 1
    1*power d s 2 < weight 1*bill d s 2 ∧ ¬ Within 1 d s 2 := by
  exact ⟨by decide, fun h => Nat.not_succ_le_self 1 (h 0 (by decide) (by decide))⟩

end Qae

namespace Qae

/-- After clearing one common denominator, a clipped affinity factor. -/
def factor (D t w : Nat) := D-t*w

theorem rectangle {a b D : Nat} (ha : a ≤ D) (hb : b ≤ D) :
    (D-a)*(D-b) + D*(a+b) = D*D + a*b := by
  have split : D*b = (D-a)*b+a*b := (congrArg (fun z => z*b) (remainder ha).symm).trans
    (dist _ _ _)
  rw [Nat.add_comm a b, Nat.mul_add D b, split, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.mul_add,
      remainder hb, Nat.add_right_comm, Nat.mul_comm D a, ← dist, remainder ha]

theorem empty_side {a D : Nat} (h : D ≤ a) : D-a = 0 := by
  obtain ⟨k,rfl⟩ := Nat.le.dest h
  clear h
  induction k with
  | zero => exact (congrArg (fun z => z-D) (Nat.zero_add D).symm).trans (erase 0 D)
  | succ k ih =>
    rw [Nat.add_succ, Nat.sub_succ, ih]
    rfl

theorem rectangle_le {a b p q D : Nat}
    (l : a ≤ p) (r : b ≤ p) (s : a+b ≤ p+q) (m : p*q ≤ a*b) :
    (D-p)*(D-q) ≤ (D-a)*(D-b) := by
  cases Nat.le_total D p with
  | inl hp => rw [empty_side hp, Nat.zero_mul]; exact Nat.zero_le _
  | inr hp =>
    cases Nat.le_total D q with
    | inl hq => rw [empty_side hq, Nat.mul_zero]; exact Nat.zero_le _
    | inr hq =>
      have upper := Nat.add_le_add_left m (D*D)
      rw [← rectangle hp hq, ← rectangle (Nat.le_trans l hp) (Nat.le_trans r hp)] at upper
      exact Nat.le_of_not_lt (fun lt => Nat.not_le_of_gt (Nat.lt_of_lt_of_le
        (Nat.add_lt_add_right lt _) (Nat.add_le_add_left (Nat.mul_le_mul (Nat.le_refl D) s) _)) upper)

theorem product_drop {a b p q : Nat} (l : a ≤ p) (r : b ≤ p)
    (s : a+b ≤ p+q) (m : p*q ≤ a*b) (D t : Nat) :
    factor D t p * factor D t q ≤ factor D t a * factor D t b := by
  have link (x y : Nat) : t*x*(t*y) = t*t*(x*y) := by
    rw [group, interchange x t, ← group t t]
  apply rectangle_le (Nat.mul_le_mul (Nat.le_refl t) l) (Nat.mul_le_mul (Nat.le_refl t) r)
  · rw [← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul (Nat.le_refl t) s
  · rw [link,link]
    exact Nat.mul_le_mul (Nat.le_refl _) m

end Qae

namespace Qae

theorem degree_mono {n m : Nat} (h : n ≤ m) : degree n ≤ degree m :=
  Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_refl _) h) _

theorem weight_mono {n m : Nat} (h : n ≤ m) : weight n ≤ weight m :=
  Nat.mul_le_mul (degree_mono h) (degree_mono h)

theorem advance (n : Nat) : degree (n+1) = degree n+2 := by
  unfold degree
  rw [Nat.mul_succ, Nat.add_right_comm]

theorem increment (n : Nat) : weight (n+1) = weight n + (4*degree n+4) := by
  unfold weight
  rw [advance, Nat.mul_add, dist, dist, Nat.mul_comm (degree n) 2,
      Nat.add_assoc, ← Nat.add_assoc (2*degree n), ← dist 2 2]

theorem push_sum {n m : Nat} (h : n ≤ m) :
    weight (n+1)+weight m ≤ weight n+weight (m+1) := by
  rw [increment, increment, Nat.add_right_comm, Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_refl _) (degree_mono h)) _) _) _

theorem push_product {n m : Nat} (h : n ≤ m) :
    weight n * weight (m+1) ≤ weight (n+1) * weight m := by
  have e : degree n * degree (m+1) ≤ degree (n+1) * degree m := by
    rw [advance, advance, Nat.mul_add, dist, Nat.mul_comm (degree n) 2]
    exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.le_refl _) (degree_mono h)) _
  unfold weight
  rw [← product_square, ← product_square]
  exact Nat.mul_le_mul e e

/-- Transferring one unit from the smaller positive depth to the larger
one raises Fisher weight and lowers the product of clipped factors. -/
theorem push {n m : Nat} (h : n ≤ m) (D t : Nat) :
    weight (n+1) + weight m ≤ weight n + weight (m+1) ∧
    factor D t (weight n) * factor D t (weight (m+1)) ≤
      factor D t (weight (n+1)) * factor D t (weight m) := by
  refine ⟨push_sum h, ?_⟩
  rw [Nat.mul_comm]
  apply product_drop (weight_mono (Nat.succ_le_succ h)) (weight_mono (Nat.le_succ m))
  · rw [Nat.add_comm (weight (m+1))]
    exact push_sum h
  · rw [Nat.mul_comm]
    exact push_product h

theorem merge_sum {n m : Nat} (hn : 0 < n) (hm : 0 < m) :
    weight n + weight m ≤ weight (n+m) := by
  have rising {i j : Nat} (h : i < j) : 4*i+4 < 4*j+4 :=
    Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h (by decide)) _
  have lt := Nat.mul_lt_mul_of_pos_right (rising (i:=n) (Nat.lt_add_of_pos_right hm)) hn
  have le := Nat.mul_le_mul (Nat.le_of_lt (rising (i:=m) (Nat.lt_add_of_pos_left hn))) (Nat.le_refl m)
  rw [expanded, expanded, expanded, Nat.mul_add (4*(n+m)+4) n, Nat.add_assoc ((4*(n+m)+4)*n) _ 1]
  exact Nat.add_le_add lt (Nat.add_le_add_right le _)

/-- Merging two positive depths removes one factor. The extra D
puts both products over the same denominator. -/
theorem merge {n m : Nat} (hn : 0 < n) (hm : 0 < m) (D t : Nat) :
    weight n + weight m ≤ weight (n+m) ∧
    factor D t (weight (n+m))*D ≤ factor D t (weight n)*factor D t (weight m) := by
  have s := merge_sum hn hm
  exact ⟨s, product_drop (q:=0) (weight_mono (Nat.le_add_right _ _))
    (weight_mono (Nat.le_add_left _ _)) s (Nat.zero_le _) D t⟩

end Qae

namespace Qae

/-- Angles are measured in units of pi/T. A period is a full turn of
the doubled phase, hence one period of the squared cosine. -/
def Period (T x : Nat) := ∃ k, T*k = x
def Primitive (d e : Nat) := ∀ p, Period p d → Period p e → p ≤ 1
def Adjacent (d e : Nat) := ∃ u v, d*u = e*v+1 ∧ u ≤ e ∧ v ≤ d
def Bezout (d e : Nat) := Adjacent d e ∨ Adjacent e d
def Separates (d e : Nat) :=
  ∀ T z, 0 < T → Period T (d*z) → Period T (e*z) → Period T z

theorem cancel {a b c : Nat} (h : a+b = a+c) : b = c := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_lt (fun lt => Nat.ne_of_lt (Nat.add_lt_add_left lt a) h.symm)
  · exact Nat.le_of_not_lt (fun lt => Nat.ne_of_lt (Nat.add_lt_add_left lt a) h)

theorem period_sum {T x y : Nat} (a : Period T x) (b : Period T y) : Period T (x+y) := by
  obtain ⟨i, rfl⟩ := a
  obtain ⟨j, rfl⟩ := b
  exact ⟨i+j, Nat.mul_add _ _ _⟩

theorem period_scale {T x : Nat} (a : Period T x) (n : Nat) : Period T (x*n) := by
  obtain ⟨i, rfl⟩ := a
  exact ⟨i*n, (group _ _ _).symm⟩

theorem period_drop {T x y : Nat} (pos : 0 < T) (a : Period T x)
    (b : Period T (x+y)) : Period T y := by
  obtain ⟨i, rfl⟩ := a
  obtain ⟨j, hj⟩ := b
  have le : i ≤ j := Nat.le_of_not_lt (fun lt => Nat.not_le_of_gt
    (Nat.mul_lt_mul_of_pos_left lt pos) (Nat.le.intro hj.symm))
  obtain ⟨k, rfl⟩ := Nat.le.dest le
  rw [Nat.mul_add] at hj
  exact ⟨k, cancel hj⟩

theorem period_size {T x : Nat} (pos : 0 < x) (h : Period T x) : T ≤ x := by
  obtain ⟨k, rfl⟩ := h
  cases k with
  | zero => exact (Nat.not_lt_zero _ pos).elim
  | succ k =>
    rw [Nat.mul_succ]
    exact Nat.le_add_left _ _

/-- A common translation by pi/p survives both probes whenever
p > 1 divides both degrees. -/
theorem shared_shift {d e p : Nat} (hp : 1 < p) (a : Period p d) (b : Period p e) :
    ¬ Separates d e := by
  intro sep
  have step := sep p 1 (Nat.lt_trans (by decide) hp)
    ((Nat.mul_one d).symm ▸ a) ((Nat.mul_one e).symm ▸ b)
  exact Nat.not_le_of_gt hp (period_size (by decide) step)

/-- One oriented integer relation suffices for every modulus. -/
theorem recover {d e u v : Nat} (eq : d*u = e*v+1) : Separates d e := by
  intro T z pos a b
  have h := period_scale a u
  have k := period_scale b v
  rw [group, Nat.mul_comm z, ← group, eq, dist, Nat.one_mul] at h
  rw [group, Nat.mul_comm z, ← group] at k
  exact period_drop pos k h

theorem lift {d e : Nat} (h : Bezout d e) : Bezout d (d+e) := by
  cases h with
  | inl a =>
    obtain ⟨u,v,eq,hu,hv⟩ := a
    refine Or.inl ⟨v+u,v,?_,Nat.add_le_add hv hu,hv⟩
    rw [Nat.mul_add, dist, eq, Nat.add_assoc]
  | inr b =>
    obtain ⟨u,v,eq,hu,hv⟩ := b
    refine Or.inr ⟨u,u+v,?_,hu,Nat.add_le_add hu hv⟩
    rw [Nat.mul_add, dist, eq, Nat.add_assoc]

/-- Subtractive Euclidean descent with an explicit decreasing fuel bound. -/
theorem descend (k d e : Nat) (size : d+e ≤ k) (hd : 0 < d) (he : 0 < e)
    (h : Primitive d e) : Bezout d e := by
  induction k generalizing d e with
  | zero => exact (Nat.not_le_of_gt (Nat.lt_of_lt_of_le hd (Nat.le_add_right _ _)) size).elim
  | succ k ih =>
    have step {a b : Nat} (pos : 0 < a) (lt : a < b) (sz : a+b ≤ k+1)
        (prim : Primitive a b) : Bezout a b := by
      obtain ⟨c, rfl⟩ := Nat.le.dest (Nat.le_of_lt lt)
      have cp : 0 < c := Nat.lt_of_add_lt_add_left lt
      have small : a+c ≤ k := Nat.le_of_lt_succ
        (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left pos) sz)
      exact lift (ih a c small pos cp (fun p u v => prim p u (period_sum u v)))
    cases Nat.lt_trichotomy d e with
    | inl lt => exact step hd lt size h
    | inr r =>
      cases r with
      | inl eq =>
        have unit := Nat.le_antisymm (h d ⟨1, Nat.mul_one d⟩ ⟨1, (Nat.mul_one d).trans eq⟩) hd
        exact Or.inl ⟨1,0,(Nat.mul_one d).trans unit,he,Nat.zero_le _⟩
      | inr lt =>
        rw [Nat.add_comm] at size
        exact Or.symm (step he lt size (fun p a b => h p b a))

/-- The order of the two supplied probes may be fixed in advance. -/
theorem orient {d e : Nat} (h : Adjacent e d) : Adjacent d e := by
  obtain ⟨u,v,eq,hu,hv⟩ := h
  obtain ⟨x,hx⟩ := Nat.le.dest hv
  obtain ⟨y,hy⟩ := Nat.le.dest hu
  refine ⟨x,y,?_,hx ▸ Nat.le_add_left _ _,hy ▸ Nat.le_add_left _ _⟩
  apply cancel (a:=d*v)
  calc d*v+d*x = d*e := by rw [← Nat.mul_add,hx]
       _ = e*d := Nat.mul_comm _ _
       _ = e*u+e*y := by rw [← Nat.mul_add,hy]
       _ = d*v+(e*y+1) := by rw [eq,Nat.add_right_comm,Nat.add_assoc]

theorem cofactors {d e : Nat} (hd : 0 < d) (he : 0 < e) (h : Primitive d e) :
    Adjacent d e := by
  cases descend (d+e) d e (Nat.le_refl _) hd he h with
  | inl a => exact a
  | inr b => exact orient b

/-- Coprimality is necessary and sufficient for all common translations.
The converse tests the period p itself with offset one. -/
theorem translation_iff {d e : Nat} (hd : 0 < d) (he : 0 < e) :
    Separates d e ↔ Primitive d e := by
  constructor
  · intro sep p a b
    exact Nat.le_of_not_lt (fun hp => shared_shift hp a b sep)
  · intro h
    obtain ⟨u,v,eq,_⟩ := cofactors hd he h
    exact recover eq

/-- Squared observations also allow reflection, independently by depth.
The two phases have numerators a and a+g. -/
def Fold (T a g d : Nat) :=
  Period T (d*g) ∨ Period T (d*(a+a+g))

def Identifies (d e : Nat) :=
  ∀ T a g, 0 < g → a+a+g+g ≤ T → Fold T a g d → Fold T a g e → False

theorem interior {T a g : Nat} (hg : 0 < g) (ht : a+a+g+g ≤ T) :
    (0 < g ∧ g < T) ∧ (0 < a+a+g ∧ a+a+g < T) := by
  have pos := Nat.lt_of_lt_of_le hg (Nat.le_add_left g (a+a))
  exact ⟨⟨hg, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left pos) ht⟩,
    pos, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hg) ht⟩

theorem anchor {T a g : Nat} (hg : 0 < g) (ht : a+a+g+g ≤ T) : ¬ Fold T a g 1 := by
  have h := interior hg ht
  intro f
  cases f with
  | inl p =>
    rw [Nat.one_mul] at p
    exact Nat.not_le_of_gt h.1.2 (period_size hg p)
  | inr p =>
    rw [Nat.one_mul] at p
    exact Nat.not_le_of_gt h.2.2 (period_size h.2.1 p)

theorem collision {d e : Nat} (hd : 2 ≤ d) (le : d ≤ e) : ¬ Identifies d e := by
  obtain ⟨a, ha⟩ := Nat.le.dest le
  have s : a+a+(d+d) = e+e := by
    rw [← ha, Nat.add_assoc, Nat.add_left_comm a d, ← Nat.add_assoc a d, Nat.add_comm a d]
  have h : a+a+(d+d)+(d+d) ≤ (e+e)*d := by
    rw [s]
    exact Nat.le_trans (Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add le le))
      (show (e+e)+(e+e) ≤ (e+e)*d from by
        have u := Nat.mul_le_mul (Nat.le_refl (e+e)) hd
        rw [Nat.mul_succ, Nat.mul_one] at u
        exact u)
  intro x
  apply x ((e+e)*d) a (d+d) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide) hd)
    (Nat.le_add_right _ _)) h
  · exact Or.inr ⟨1, by rw [Nat.mul_one, s, Nat.mul_comm]⟩
  · exact Or.inl ⟨1, by rw [Nat.mul_one, dist, Nat.mul_add]⟩

/-- Two odd probes identify the entire half circle on all grids
exactly when one is the depth-zero probe. -/
theorem folded_pair_iff (n j : Nat) :
    Identifies (degree n) (degree j) ↔ n = 0 ∨ j = 0 := by
  constructor
  · intro z
    cases n with
    | zero => exact Or.inl rfl
    | succ n =>
      cases j with
      | zero => exact Or.inr rfl
      | succ j =>
        have large (k : Nat) : 2 ≤ degree (k+1) :=
          Nat.succ_le_succ (Nat.mul_pos (by decide) (Nat.zero_lt_succ k))
        cases Nat.le_total (degree (n+1)) (degree (j+1)) with
        | inl le => exact (collision (large n) le z).elim
        | inr le => exact (collision (large j) le (fun T a g p h x y => z T a g p h y x)).elim
  · intro h T a g pos bd x y
    cases h with
    | inl e => rw [e] at x; exact anchor pos bd x
    | inr e => rw [e] at y; exact anchor pos bd y

theorem exclude {T z d e : Nat} (size : 0 < z ∧ z < T) (s : Separates d e)
    (x : Period T (d*z)) (y : Period T (e*z)) : False :=
  Nat.not_le_of_gt size.2 (period_size size.1 (s T z (Nat.lt_trans size.1 size.2) x y))

/-- Three pairwise coprime degrees force two equal sign choices. -/
theorem three_probes {d e f T a g : Nat} (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (de : Primitive d e) (df : Primitive d f) (ef : Primitive e f)
    (hg : 0 < g) (ht : a+a+g+g ≤ T)
    (x : Fold T a g d) (y : Fold T a g e) : ¬ Fold T a g f := by
  have p := interior hg ht
  have r := (translation_iff hd he).mpr de
  have s := (translation_iff hd hf).mpr df
  have t := (translation_iff he hf).mpr ef
  intro z
  cases x with
  | inl u =>
    cases y with
    | inl v => exact exclude p.1 r u v
    | inr v =>
      cases z with
      | inl w => exact exclude p.1 s u w
      | inr w => exact exclude p.2 t v w
  | inr u =>
    cases y with
    | inr v => exact exclude p.2 r u v
    | inl v =>
      cases z with
      | inl w => exact exclude p.1 t v w
      | inr w => exact exclude p.2 s u w

end Qae

namespace Qae

/-- Slot zero represents absence. An actual depth zero is charged one
unit and contributes weight one, which is bounded by the unit slot. -/
def energy (a : Nat) := if 0 < a then weight a else 0
def keep (D t a : Nat) := factor D t (energy a)

theorem present {a : Nat} (h : 0 < a) : energy a = weight a := left h _ _

theorem single {m a : Nat} (hm : 0 < m) (ha : a ≤ m) :
    cost a ≤ m ∧ weight a ≤ energy (cost a) := by
  cases a with
  | zero => exact ⟨hm,by decide⟩
  | succ a =>
    rw [charge (Nat.zero_lt_succ a), present (Nat.zero_lt_succ a)]
    exact ⟨ha,Nat.le_refl _⟩

theorem collect (n m D t : Nat) :
    energy n + energy m ≤ energy (n+m) ∧
    keep D t (n+m)*D ≤ keep D t n*keep D t m := by
  cases n with
  | zero =>
    rw [Nat.zero_add]
    change 0+energy m ≤ energy m ∧ keep D t m*D ≤ D*keep D t m
    rw [Nat.zero_add, Nat.mul_comm]
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ n =>
    cases m with
    | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    | succ m => exact merge (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) D t

theorem shift_units {r m : Nat} (k D t : Nat) (order : r+k ≤ m) :
    weight (r+k) + weight m ≤ weight r + weight (m+k) ∧
    factor D t (weight r) * factor D t (weight (m+k)) ≤
      factor D t (weight (r+k)) * factor D t (weight m) := by
  induction k generalizing m with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ k ih =>
    have le := Nat.le_trans (Nat.le_succ (r+k)) order
    have step := push le D t
    have rest := ih (Nat.le_trans le (Nat.le_succ m))
    rw [Nat.succ_add m k] at rest
    exact ⟨Nat.le_trans step.1 rest.1,Nat.le_trans rest.2 step.2⟩

theorem move_right {x y M r : Nat} (lt : 0 < r) (balance : M+r=x+y)
    (xy : x ≤ y) (ym : y ≤ M) (D t : Nat) :
    energy x + energy y ≤ weight M + energy r ∧
    keep D t M * keep D t r ≤ keep D t x * keep D t y := by
  obtain ⟨k, rfl⟩ := Nat.le.dest ym
  rw [Nat.add_assoc, Nat.add_comm k, Nat.add_comm x y] at balance
  have eq := cancel balance
  rw [← eq] at xy ⊢
  have px := Nat.lt_of_lt_of_le lt (Nat.le_add_right r k)
  have py := Nat.lt_of_lt_of_le px xy
  have pm := Nat.lt_of_lt_of_le py (Nat.le_add_right y k)
  unfold keep
  rw [present px, present py, present lt, present pm, Nat.add_comm (weight (y+k)), Nat.mul_comm]
  exact shift_units k D t xy

theorem carry {x y M : Nat} (lx : x < M) (ly : y ≤ M) (ge : M ≤ x+y) (D t : Nat) :
    ∃ r, r < M ∧ M+r=x+y ∧ energy x + energy y ≤ weight M + energy r ∧
      keep D t M * keep D t r ≤ keep D t x * keep D t y := by
  obtain ⟨r,e⟩ := Nat.le.dest ge
  have small : r < M := Nat.lt_of_add_lt_add_left (show M+r < M+M from by
    rw [e]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right lx y) (Nat.add_le_add_left ly M))
  refine ⟨r,small,e,?_⟩
  cases r with
  | zero =>
    have pm := Nat.lt_of_le_of_lt (Nat.zero_le x) lx
    have prev := collect x y D t
    rw [← e, Nat.add_zero, present pm] at prev
    exact prev
  | succ r =>
    cases Nat.le_total x y with
    | inl l => exact move_right (Nat.zero_lt_succ _) e l ly D t
    | inr l =>
      rw [Nat.add_comm (energy x), Nat.mul_comm (keep D t x)]
      exact move_right (Nat.zero_lt_succ _) (e.trans (Nat.add_comm _ _)) l (Nat.le_of_lt lx) D t

end Qae

namespace Qae

def raised (x : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => raised x k * x

def product (v : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k+1 => product v k * v k

/-- k full slots and a remainder r. The j extra factors D put
both products over the same denominator, even if r is zero. -/
def Concentrated (M D t n q w P : Nat) :=
  ∃ k r j, r < M ∧ M*k+r=q ∧ k+j=n ∧ w ≤ weight M*k+energy r ∧
    raised (keep D t M) k * raised D j * keep D t r ≤ D*P

theorem shrink {v z : Nat} (h : v ≤ z) (D t : Nat) : factor D t z ≤ factor D t v := by
  unfold factor
  have le := Nat.mul_le_mul (Nat.le_refl t) h
  cases Nat.le_total D (t*z) with
  | inl bd => rw [empty_side bd]; exact Nat.zero_le _
  | inr bd =>
    apply Nat.le_of_not_lt
    intro lt
    have e := Nat.lt_of_lt_of_le (Nat.add_lt_add_right lt (t*v))
      (Nat.add_le_add_left le _)
    rw [remainder bd, remainder (Nat.le_trans le bd)] at e
    exact Nat.lt_irrefl _ e

theorem combine_factors {A x y z D w P : Nat} (bound : A*x ≤ D*P) (step : y ≤ x*z)
    (last : z ≤ w) : A*y ≤ D*(P*w) := by
  apply Nat.le_trans (Nat.mul_le_mul (Nat.le_refl _) step)
  rw [← group, ← group D]
  exact Nat.mul_le_mul bound last

theorem compress_step {M D t n q w P a b : Nat}
    (prev : Concentrated M D t n q w P) (ha : a ≤ M) (hb : b ≤ energy a) :
    Concentrated M D t (n+1) (q+a) (w+b) (P*factor D t b) := by
  obtain ⟨k,r,j,hr,hq,hn,hw,prod⟩ := prev
  have gain := Nat.add_le_add hw hb
  rw [Nat.add_assoc (weight M*k)] at gain
  have step : keep D t a ≤ factor D t b := shrink hb D t
  cases Nat.lt_or_ge (r+a) M with
  | inl lt =>
    have link := collect r a D t
    refine ⟨k,r+a,j+1,lt,?_,?_,Nat.le_trans gain (Nat.add_le_add_left link.1 _),?_⟩
    · rw [← Nat.add_assoc,hq]
    · rw [Nat.add_succ, hn]
    · rw [raised, ← group, group _ D, Nat.mul_comm D (keep D t (r+a))]
      exact combine_factors prod link.2 step
  | inr ge =>
    obtain ⟨z,hz,eq,add,mul⟩ := carry hr ha ge D t
    refine ⟨k+1,z,j,hz,?_,?_,?_,?_⟩
    · rw [Nat.mul_succ, Nat.add_assoc, eq, ← Nat.add_assoc, hq]
    · rw [Nat.succ_add, hn]
    · rw [Nat.mul_succ, Nat.add_assoc]
      exact Nat.le_trans gain (Nat.add_le_add_left add _)
    · rw [raised, group _ (keep D t M), Nat.mul_comm (keep D t M) (raised D j),
          ← group _ (raised D j), group _ (keep D t M)]
      exact combine_factors prod mul step

/-- All lengths and all inputs, including padding slots with declared
cost and zero information. For actual shots use b=weight and a=cost. -/
theorem concentrate {M : Nat} (pos : 0 < M) (D t n : Nat) (a b : Nat → Nat)
    (ok : ∀ i, i < n → a i ≤ M ∧ b i ≤ energy (a i)) :
    Concentrated M D t n (total a n) (total b n) (product (fun i => factor D t (b i)) n) := by
  induction n with
  | zero =>
    refine ⟨0,0,0,pos,rfl,rfl,Nat.le_refl _,?_⟩
    change 1*1*D ≤ D*1
    rw [Nat.one_mul, Nat.mul_one]
    exact Nat.le_refl _
  | succ n ih =>
    have last := ok n (Nat.lt_succ_self _)
    exact compress_step (ih (fun i lt => ok i (Nat.lt_succ_of_lt lt))) last.1 last.2

theorem shot_extrema {M : Nat} (pos : 0 < M) (D t n : Nat) (d : Nat → Nat)
    (cap : ∀ i, i < n → d i ≤ M) :
    ∃ k r j, r < M ∧ M*k+r=total (fun i => cost (d i)) n ∧ k+j=n ∧
      total (fun i => weight (d i)) n ≤ weight M*k+energy r ∧
      raised (keep D t M) k * raised D j * keep D t r ≤
        D*product (fun i => factor D t (weight (d i))) n :=
  concentrate pos D t n (fun i => cost (d i)) (fun i => weight (d i))
    (fun i lt => single pos (cap i lt))

end Qae

namespace Qae
universe u

/-- Only the elementary laws of a commutative ring are needed.
In particular, division and characteristic assumptions are absent. -/
class Laws (R : Type u) [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] : Prop where
  assoc (a b c : R) : a+b+c = a+(b+c)
  switchAdd (a b : R) : a+b = b+a
  empty (a : R) : a+0 = a
  inverse (a : R) : a + -a = 0
  mul (a b c : R) : a*b*c = a*(b*c)
  swap (a b : R) : a*b = b*a
  unit (a : R) : a*1 = a
  spread (a b c : R) : a*(b+c) = a*b+a*c

namespace Circle
open Laws
variable {R : Type u} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Laws R]

theorem zero_add (a : R) : 0+a = a := by rw [switchAdd, empty]
theorem one_mul (a : R) : 1*a = a := by rw [swap, unit]

theorem permute (a b c d : R) : (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [assoc, ← assoc b, switchAdd b c, assoc c, ← assoc]

theorem sole {a b : R} (h : a+b = 0) : b = -a := by
  calc b = 0+b := (zero_add b).symm
       _ = (-a+a)+b := by rw [switchAdd (-a), inverse]
       _ = -a := by rw [assoc, h, empty]

theorem neg_zero : -(0:R) = 0 := (sole (empty (0:R))).symm
theorem neg_neg (a : R) : - -a = a := (sole ((switchAdd (-a) a).trans (inverse a))).symm

theorem neg_add (a b : R) : -(a+b) = -a + -b := by
  apply Eq.symm
  apply sole
  rw [permute, inverse, inverse, empty]

theorem mul_zero (a : R) : a*0 = 0 := by
  have e : a*0+a*0 = a*0 := (spread a 0 0).symm.trans (congrArg (fun z => a*z) (empty 0))
  calc a*0 = (a*0 + a*0) + -(a*0) := by rw [assoc, inverse, empty]
       _ = 0 := by rw [e, inverse]

theorem mul_neg (a b : R) : a*(-b) = -(a*b) := by
  apply sole
  rw [← spread, inverse, mul_zero]

theorem neg_mul (a b : R) : (-a)*b = -(a*b) := by rw [swap, mul_neg, swap b]
theorem reverse (a b c : R) : a*(b*c) = b*(a*c) := by rw [← mul, swap a b, mul]
theorem spread_right (a b c : R) : (a+b)*c = a*c+b*c := by
  rw [swap, spread, swap c a, swap c b]
theorem shuffle (a b c d : R) : (a*b)*(c*d) = (a*c)*(b*d) := by
  rw [mul, reverse b, ← mul]

noncomputable def number (R : Type u) [Add R] [OfNat R 0] [OfNat R 1] : Nat → R :=
  Nat.rec 0 (fun _ a => a+1)

theorem number_add (a b : Nat) :
    number R (a+b) = number R a + number R b := by
  induction b with
  | zero => exact (empty _).symm
  | succ b ih =>
    change number R (a+b) + 1 = number R a + (number R b + 1)
    rw [ih, assoc]

theorem number_mul (a b : Nat) :
    number R (a*b) = number R a * number R b := by
  induction b with
  | zero => exact (mul_zero _).symm
  | succ b ih =>
    change number R (a*b+a) = number R a * (number R b + 1)
    rw [number_add, ih, spread, unit]

/-- Rotate by the base pair. The two entries at k are cos(k theta)
and sin(k theta) on the real unit circle. -/
noncomputable def turn (x y : R) (z : R × R) :=
  (x*z.1 + -(y*z.2), y*z.1 + x*z.2)

noncomputable def point (x y : R) : Nat → R × R :=
  Nat.rec (1,0) (fun _ z => turn x y z)

/-- The differential of a product, with base tangent (-y,x). -/
noncomputable def velocity (x y : R) : Nat → R × R :=
  Nat.rec (0,0) (fun i v =>
    let z := point x y i
    let w := turn x y v
    (w.1 + (-(y*z.1) + -(x*z.2)), w.2 + (x*z.1 + -(y*z.2))))

theorem backward {x y : R} (h : x*x+y*y=1) (a b : R) :
    x*(x*a + -(y*b)) + y*(y*a + x*b) = a := by
  rw [spread, spread y, mul_neg, reverse x y b, permute, switchAdd (-_), inverse, empty,
      ← mul x x, ← mul y y, ← spread_right, h, one_mul]

theorem transverse {x y : R} (h : x*x+y*y=1) (a b : R) :
    x*(y*a+x*b) + -(y*(x*a + -(y*b))) = b := by
  rw [spread, spread y, mul_neg, neg_add, neg_neg, reverse x y a, permute, inverse,
      zero_add, ← mul x x, ← mul y y, ← spread_right, h, one_mul]

theorem adjoint (x y a b c d : R) :
    (x*a + -(y*b))*c + (y*a+x*b)*d = a*(x*c+y*d) + b*(x*d + -(y*c)) := by
  rw [spread_right, spread_right, neg_mul, permute, spread a, spread b, mul_neg,
      switchAdd (-(y*b*c)), mul, mul, mul, mul, reverse x a, reverse y a, reverse x b, reverse y b]

theorem norm_step {x y : R} (h : x*x+y*y=1) (z : R × R) :
    (turn x y z).1*(turn x y z).1 + (turn x y z).2*(turn x y z).2 = z.1*z.1+z.2*z.2 := by
  exact (adjoint x y z.1 z.2 (turn x y z).1 (turn x y z).2).trans
    (by dsimp only [turn]; rw [backward h, transverse h])

theorem norm {x y : R} (h : x*x+y*y=1) (i : Nat) :
    (point x y i).1*(point x y i).1 + (point x y i).2*(point x y i).2 = 1 := by
  induction i with
  | zero =>
    change (1:R)*1+0*0=1
    rw [unit, mul_zero, empty]
  | succ i ih => exact (norm_step h (point x y i)).trans ih

theorem next_cosine {x y : R} (h : x*x+y*y=1) (z : R × R) :
    (turn x y (turn x y z)).1 + z.1 = (x+x)*(turn x y z).1 := by
  let c := (turn x y z).1
  let s := (turn x y z).2
  have rev : x*c+y*s = z.1 := backward h z.1 z.2
  change (x*c + -(y*s)) + z.1 = (x+x)*c
  exact (congrArg (fun a => (x*c + -(y*s)) + a) rev.symm).trans (by
    rw [permute, switchAdd (-_), inverse, empty, spread_right])

/-- T(0)=1, T(1)=x and T(k+2)+T(k)=2x T(k+1). -/
theorem chebyshev {x y : R} (h : x*x+y*y=1) :
    (point x y 0).1 = 1 ∧ (point x y 1).1 = x ∧
    ∀ k, (point x y (k+2)).1 + (point x y k).1 = (x+x)*(point x y (k+1)).1 := by
  refine ⟨rfl, ?_, fun k => next_cosine h (point x y k)⟩
  change x*1 + -(y*0) = x
  rw [unit, mul_zero, neg_zero, empty]

theorem tangent {x y : R} (i : Nat) :
    (velocity x y i).1 = -(number R i*(point x y i).2) ∧
    (velocity x y i).2 = number R i*(point x y i).1 := by
  induction i with
  | zero =>
    change (0:R) = -(0*0) ∧ (0:R) = 0*1
    rw [mul_zero, neg_zero, unit]
    exact ⟨rfl,rfl⟩
  | succ i ih =>
    let a := (point x y i).1
    let b := (point x y i).2
    let k := number R i
    change x*(velocity x y i).1 + -(y*(velocity x y i).2) + (-(y*a) + -(x*b)) =
        -((k+1)*(y*a+x*b)) ∧
      y*(velocity x y i).1 + x*(velocity x y i).2 + (x*a + -(y*b)) =
        (k+1)*(x*a + -(y*b))
    rw [ih.1, ih.2]
    constructor
    · change x*(-(k*b)) + -(y*(k*a)) + (-(y*a) + -(x*b)) = _
      rw [mul_neg, reverse x k, reverse y k, switchAdd (-(k*(x*b))),
          ← neg_add, ← neg_add (y*a), ← neg_add, ← spread, spread_right, one_mul]
    · change y*(-(k*b)) + x*(k*a) + (x*a + -(y*b)) = _
      rw [mul_neg, reverse y k, reverse x k, switchAdd (-(k*(y*b))),
          spread_right, one_mul, spread k, mul_neg]

end Circle
end Qae

namespace Qae.Circle
open Laws
universe u
variable {R : Type u} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Laws R]

noncomputable def hit (x y : R) (n : Nat) :=
  let c := (point x y (degree n)).1
  c*c

noncomputable def slope (x y : R) (n : Nat) :=
  let c := (point x y (degree n)).1
  let v := (velocity x y (degree n)).1
  v*c+c*v

noncomputable def noise (p : R) := p*(1 + -p)

theorem complement (p : R) : p+(1 + -p) = 1 := by
  rw [switchAdd 1, ← assoc, inverse, zero_add]

theorem square_neg (a : R) : (-a)*(-a) = a*a := by rw [mul_neg, neg_mul, neg_neg]

theorem count_four : number R 4 = (1+1:R)*(1+1) := by
  have two : number R 2 = 1+1 := by
    change (0:R)+1+1 = 1+1
    rw [zero_add]
  exact (number_mul (R:=R) 2 2).trans (by rw [two])

theorem square_slope {a b k : R} (h : a*a+b*b=1) :
    (-(k*b)*a + a*(-(k*b)))*(-(k*b)*a + a*(-(k*b))) =
      ((1+1)*(1+1)*(k*k))*noise (a*a) := by
  have c : 1 + -(a*a) = b*b := by
    rw [← h, switchAdd (a*a), assoc, inverse, empty]
  have e : -(k*b)*a + a*(-(k*b)) = -((1+1)*(k*(a*b))) := by
    rw [swap a, neg_mul, mul, swap b a, spread_right, one_mul, neg_add]
  rw [e, square_neg, shuffle, shuffle k, shuffle a, ← mul]
  unfold noise
  rw [c]

/-- At every grid point, including a zero denominator. Dividing by the
Bernoulli variance requires a regular point in the statistical model. -/
theorem fisher_identity {x y : R} (h : x*x+y*y=1) (n : Nat) :
    slope x y n * slope x y n = number R (4*weight n) * noise (hit x y n) := by
  dsimp only [slope, hit]
  rw [(tangent (x:=x) (y:=y) (degree n)).1, number_mul, count_four, weight, number_mul]
  exact square_slope (norm h (degree n))

noncomputable def mean (p q a b : R) := p*a + q*b

theorem mean_add (p q a b c d : R) :
    mean p q (a+c) (b+d) = mean p q a b + mean p q c d := by
  unfold mean
  rw [spread, spread, permute]

theorem mean_scale (p q k a b : R) : mean p q (k*a) (k*b) = k*mean p q a b := by
  unfold mean
  rw [reverse p k, reverse q k, ← spread]

theorem mean_same {p q : R} (h : p+q=1) (a : R) : mean p q a a = a := by
  unfold mean
  rw [← spread_right, h, one_mul]

theorem centered (p q v : R) : mean p q (q*v) (-(p*v)) = 0 := by
  unfold mean
  rw [mul_neg, reverse p q, inverse]

theorem second {p q : R} (h : p+q=1) (v : R) :
    mean p q ((q*v)*(q*v)) ((-(p*v))*(-(p*v))) = (p*q)*(v*v) := by
  unfold mean
  rw [square_neg, shuffle, shuffle p v, ← mul p (q*q), ← mul q (p*p), ← spread_right,
      ← mul p q, ← mul q p, swap q p, ← spread, switchAdd q p, h, unit]

theorem binomial (a b : R) : (a+b)*(a+b) = a*a+(a+a)*b+b*b := by
  rw [spread, spread_right, spread_right, swap b a, ← assoc, assoc (a*a), spread_right a a]

/-- Centering removes the mixed term, even with a nonzero previous score. -/
theorem mean_square {p q : R} (h : p+q=1) (a v z : R) :
    mean p q ((a+q*v)*(a+q*v)+z) ((a+ -(p*v))*(a+ -(p*v))+z) =
    a*a+(p*q)*(v*v)+z := by
  rw [mean_add, mean_same h, binomial, binomial a (-(p*v)), mean_add, mean_add,
      mean_same h, mean_scale, centered, mul_zero, empty, second h]

end Qae.Circle

namespace Qae.Circle
open Laws
universe u
variable {R : Type u} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Laws R]

/-- A and L represent the score A/L. A fresh observation multiplies
the denominator by D and adds either q*v/D or -p*v/D, where v=p'.
The last register appends a bit for each observed branch. -/
noncomputable def observe (x y : R) (n : Nat) (F : R → R → Nat → R) (A L : R) (z : Nat) : R :=
  let p := hit x y n
  let q := 1 + -p
  let D := noise p
  let V := L*slope x y n
  mean p q (F (D*A + q*V) (D*L) (2*z+1)) (F (D*A + -(p*V)) (D*L) (2*z))

def Quadratic (F : R → R → Nat → R) (c : R) (w : Nat) :=
  ∀ A L z, F A L z = (c*c)*(A*A + (L*L)*number R (4*w))

theorem factor_step {D g : R} {n : Nat} (e : g*g = number R (4*n)*D)
    (A L c : R) (w : Nat) :
    (c*c)*((D*A)*(D*A) + D*((L*g)*(L*g)) + (D*L)*(D*L)*number R (4*w)) =
    (D*c)*(D*c)*(A*A+(L*L)*number R (4*(w+n))) := by
  have b : D*((L*g)*(L*g)) = (D*D)*((L*L)*number R (4*n)) := by
    rw [shuffle, e, swap (number R (4*n)) D, reverse (L*L), ← mul]
  rw [b, shuffle D A, shuffle D L, mul (D*D) (L*L), ← spread, ← spread,
      assoc (A*A), ← spread (L*L), switchAdd (number R (4*n)),
      ← number_add, ← Nat.mul_add, shuffle D c, ← mul, swap (c*c)]

theorem observe_step {x y : R} (h : x*x+y*y=1) (n : Nat)
    {F : R → R → Nat → R} {c : R} {w : Nat} (law : Quadratic F c w) :
    Quadratic (observe x y n F) (noise (hit x y n)*c) (w+weight n) := by
  intro A L z
  dsimp only [observe]
  rw [law, law, mean_scale, mean_square (complement (hit x y n))]
  exact factor_step (fisher_identity h n) A L c w

noncomputable def repeatShot (x y : R) (n : Nat) (F : R → R → Nat → R) : Nat → R → R → Nat → R :=
  Nat.rec F (fun _ f => observe x y n f)

noncomputable def scale (x y : R) (n : Nat) : Nat → R :=
  Nat.rec 1 (fun _ c => noise (hit x y n)*c)

theorem batch {x y : R} (h : x*x+y*y=1) (n s : Nat)
    {F : R → R → Nat → R} {c : R} {w : Nat} (law : Quadratic F c w) :
    Quadratic (repeatShot x y n F s) (scale x y n s*c) (w+weight n*s) := by
  induction s with
  | zero =>
    change Quadratic F (1*c) w
    rw [one_mul]
    exact law
  | succ s ih =>
    change Quadratic (observe x y n (repeatShot x y n F s))
      (noise (hit x y n)*scale x y n s*c) (w+(weight n*s+weight n))
    rw [mul, ← Nat.add_assoc]
    exact observe_step h n ih

/-- Backward evaluation of a terminal statistic on the full binary tree. -/
noncomputable def trials (x y : R) (d s : Nat → Nat) :
    Nat → (R → R → Nat → R) → R → R → Nat → R :=
  Nat.rec (fun f => f) (fun i prev f => prev (repeatShot x y (d i) f (s i)))

noncomputable def denominator (x y : R) (d s : Nat → Nat) : Nat → R :=
  Nat.rec 1 (fun i z => z * scale x y (d i) (s i))

theorem accumulated {x y : R} (h : x*x+y*y=1) (d s : Nat → Nat) (t : Nat)
    {F : R → R → Nat → R} {c : R} {w : Nat} (law : Quadratic F c w) :
    Quadratic (trials x y d s t F) (denominator x y d s t*c) (w+power d s t) := by
  induction t generalizing F c w with
  | zero =>
    change Quadratic F (1*c) w
    rw [one_mul]
    exact law
  | succ t ih =>
    change Quadratic (trials x y d s t (repeatShot x y (d t) F (s t)))
      (denominator x y d s t*scale x y (d t) (s t)*c)
      (w+(power d s t + weight (d t)*s t))
    rw [mul, Nat.add_comm (power d s t), ← Nat.add_assoc]
    exact ih (batch h (d t) (s t) law)

/-- The expected square of the cleared joint score equals four times
the schedule weight times the square of the common denominator. -/
theorem fisher_sum {x y : R} (h : x*x+y*y=1) (d s : Nat → Nat) (t : Nat) :
    trials x y d s t (fun A _ _ => A*A) 0 1 0 =
      (denominator x y d s t * denominator x y d s t)*number R (4*power d s t) := by
  have base : Quadratic (fun A _ _ => A*A) (1:R) 0 := by
    intro A L z
    change A*A = 1*1*(A*A+L*L*0)
    rw [unit, one_mul, mul_zero, empty]
  have e := accumulated h d s t base 0 1 0
  rw [unit, Nat.zero_add, mul_zero, zero_add, unit, one_mul] at e
  exact e

end Qae.Circle

namespace Qae.Circle
open Laws
universe u
variable {R : Type u} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Laws R]

def LinearForm (f g h k : R → R → Nat → R) (a b c : R) :=
  ∀ A L z, f A L z = a*g A L z + b*h A L z + c*k A L z

theorem mix (x y : R) (n : Nat) {f g h k : R → R → Nat → R} {a b c : R}
    (law : LinearForm f g h k a b c) :
    LinearForm (observe x y n f) (observe x y n g) (observe x y n h) (observe x y n k) a b c := by
  intro A L z
  dsimp only [observe]
  rw [law, law, mean_add, mean_add, mean_scale, mean_scale, mean_scale]

theorem mix_batch (x y : R) (n s : Nat) {f g h k : R → R → Nat → R} {a b c : R}
    (law : LinearForm f g h k a b c) :
    let E := fun v => repeatShot x y n v s
    LinearForm (E f) (E g) (E h) (E k) a b c := by
  induction s with
  | zero => exact law
  | succ s ih => exact mix x y n ih

theorem linearity (x y : R) (d s : Nat → Nat) (t : Nat)
    {f g h k : R → R → Nat → R} {a b c : R} (law : LinearForm f g h k a b c) :
    let E := trials x y d s t
    LinearForm (E f) (E g) (E h) (E k) a b c := by
  induction t generalizing f g h k with
  | zero => exact law
  | succ t ih => exact ih (mix_batch x y (d t) (s t) law)

/-- Square of the determinant of two (error, score) rows. -/
noncomputable def wedge (e A r B : R) := (e*B + -(A*r))*(e*B + -(A*r))

theorem polarize (e A r B : R) :
    wedge e A r B = (e*e)*(B*B)+(A*A)*(r*r)+ (-(e*A+e*A))*(r*B) := by
  unfold wedge
  rw [binomial, square_neg, shuffle e B, shuffle A r, assoc, switchAdd _ (A*A*(r*r)),
      ← assoc, mul_neg, spread_right, shuffle e B A r, swap B r, neg_mul, spread_right]

end Qae.Circle

namespace Qae.Circle
open Laws
universe u
variable {R : Type u} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Laws R]

noncomputable def risk (x y : R) (d s : Nat → Nat) (t : Nat) (e : Nat → R) :=
  trials x y d s t (fun _ _ i => e i * e i) 0 1 0

noncomputable def response (x y : R) (d s : Nat → Nat) (t : Nat) (e : Nat → R) :=
  trials x y d s t (fun A _ i => e i * A) 0 1 0

noncomputable def pairRisk (x y : R) (d s : Nat → Nat) (t : Nat) (e : Nat → R) :=
  trials x y d s t (fun A _ i =>
    trials x y d s t (fun B _ j => wedge (e i) A (e j) B) 0 1 0) 0 1 0

theorem conditioned (x y : R) (d s : Nat → Nat) (t : Nat) (e : Nat → R) (A : R) (i : Nat) :
    trials x y d s t (fun B _ j => wedge (e i) A (e j) B) 0 1 0 =
      trials x y d s t (fun B _ _ => B*B) 0 1 0 * (e i * e i) +
      risk x y d s t e * (A*A) + -(response x y d s t e + response x y d s t e) * (e i * A) := by
  have law : LinearForm (fun B _ j => wedge (e i) A (e j) B) (fun B _ _ => B*B)
      (fun _ _ j => e j * e j) (fun B _ j => e j * B) (e i * e i) (A*A) (-(e i*A+e i*A)) :=
    fun B _ j => polarize (e i) A (e j) B
  rw [linearity x y d s t law, swap (e i * e i), swap (A*A), neg_mul, spread_right,
      swap (e i * A)]
  unfold response risk
  rw [neg_mul, spread_right]

theorem determinant (x y : R) (d s : Nat → Nat) (t : Nat) (e : Nat → R) :
    let I := trials x y d s t (fun A _ _ => A*A) 0 1 0
    let V := risk x y d s t e
    let C := response x y d s t e
    pairRisk x y d s t e = I*V + V*I + -(C+C)*C :=
  linearity x y d s t
    (f:=fun A _ i => trials x y d s t (fun B _ j => wedge (e i) A (e j) B) 0 1 0)
    (g:=fun _ _ i => e i * e i) (h:=fun A _ _ => A*A) (k:=fun A _ i => e i*A)
    (a:=trials x y d s t (fun A _ _ => A*A) 0 1 0) (b:=risk x y d s t e)
    (c:=-(response x y d s t e + response x y d s t e))
    (fun A _ i => conditioned x y d s t e A i) 0 1 0

/-- Twice the cleared information gap equals a mean of squares on two
independent observation histories. At a regular real point v is the
local derivative of the estimator mean. The error may use every bit. -/
theorem cramer_rao {x y : R} (h : x*x+y*y=1) (d s : Nat → Nat) (t : Nat)
    (e : Nat → R) (v : R) (sensitivity : response x y d s t e = denominator x y d s t * v) :
    let D := denominator x y d s t
    let J := number R (4*power d s t)
    let V := risk x y d s t e
    pairRisk x y d s t e = D*D*((J*V + J*V) + -(v*v + v*v)) := by
  dsimp only
  rw [determinant, fisher_sum h, sensitivity, swap (risk x y d s t e), neg_mul, spread_right,
      shuffle, mul, ← spread, ← spread _ (v*v) (v*v), ← mul_neg, ← spread]

end Qae.Circle

namespace Qae

/-- At fixed m the key carries the bill q, the low digit b of W, the
index c of a margin interval of width 65536*m, and a witness u.
The other digits are redundant by the checked conservation equation.
Zero signals rejection. -/
def stamp (m q b h c gap i j u v : UInt64) : UInt64 :=
  if 0 < m ∧ m < 1001 ∧ q < 65536 ∧ b < 65536 ∧ h < 65536 ∧ c < 65536 ∧
     gap < 4294967296000 ∧ ¬m < i ∧ ¬m < j ∧ u < 65536 ∧ v < 65536 then
    let d := 2*m+1
    let paid := d*d*q
    let used := m*(b+65536*h)+gap
    let width := m*65536
    let lo := width*c
    let lhs := (2*i+1)*u
    let rhs := (2*j+1)*v+1
    if (¬used < paid) ∧ (¬paid < used) ∧ (¬gap < lo) ∧ gap < lo+width ∧
       (¬lhs < rhs) ∧ (¬rhs < lhs) then
      q + 65536*(b + 65536*(c + 65536*u))
    else 0
  else 0

theorem stamp_code (m q b h c gap i j u v : UInt64) :
    stamp m q b h c gap i j u v =
  (if 0 < m ∧ m < 1001 ∧ q < 65536 ∧ b < 65536 ∧ h < 65536 ∧ c < 65536 ∧
     gap < 4294967296000 ∧ ¬m < i ∧ ¬m < j ∧ u < 65536 ∧ v < 65536 then
    let d := 2*m+1
    let paid := d*d*q
    let used := m*(b+65536*h)+gap
    let width := m*65536
    let lo := width*c
    let lhs := (2*i+1)*u
    let rhs := (2*j+1)*v+1
    if (¬used < paid) ∧ (¬paid < used) ∧ (¬gap < lo) ∧ gap < lo+width ∧
       (¬lhs < rhs) ∧ (¬rhs < lhs) then
      q + 65536*(b + 65536*(c + 65536*u))
    else 0
  else 0) := rfl

end Qae

namespace Qae

/-- Each arithmetic instruction carries a proof of its reading and of
an upper bound. Reduction below the modulus leaves the value unchanged. -/
def Reads (x : UInt64) (n b : Nat) := x.toNat = n ∧ n ≤ b

theorem small_mod {n m : Nat} (h : n < m) : n % m = n := by
  cases n with
  | zero => rfl
  | succ k =>
    change (if m ≤ k+1 then _ else _) = _
    split
    next p => exact (Nat.not_le_of_gt h p).elim
    next => rfl

theorem add_read {x y : UInt64} {a b s t : Nat} (u : Reads x a s) (v : Reads y b t)
    (ok : s+t < 18446744073709551616) : Reads (x+y) (a+b) (s+t) := by
  have tight := Nat.add_le_add u.2 v.2
  refine ⟨?_, tight⟩
  change (x.toNat+y.toNat)%18446744073709551616 = a+b
  rw [u.1, v.1, small_mod (Nat.lt_of_le_of_lt tight ok)]

theorem mul_read {x y : UInt64} {a b s t : Nat} (u : Reads x a s) (v : Reads y b t)
    (ok : s*t < 18446744073709551616) : Reads (x*y) (a*b) (s*t) := by
  have tight := Nat.mul_le_mul u.2 v.2
  refine ⟨?_, tight⟩
  change (x.toNat*y.toNat)%18446744073709551616 = a*b
  rw [u.1, v.1, small_mod (Nat.lt_of_le_of_lt tight ok)]

theorem literal (x : UInt64) : Reads x x.toNat x.toNat := ⟨rfl, Nat.le_refl _⟩

theorem digit {x : UInt64} (h : x.toNat < 65536) : Reads x x.toNat 65535 :=
  ⟨rfl, Nat.le_of_lt_succ h⟩

theorem odd_read {x : UInt64} (h : x.toNat < 1001) : Reads (2*x+1) (degree x.toNat) 2001 :=
  add_read (mul_read (literal 2) (show Reads x x.toNat 1000 from ⟨rfl, Nat.le_of_lt_succ h⟩)
    (by decide)) (literal 1) (by decide)

theorem append_digit {x y : UInt64} {a b : Nat} (hx : x.toNat < 65536) (hy : Reads y a b)
    (fit : 65535 + 65536*b < 18446744073709551616) :
    Reads (x+65536*y) (x.toNat+65536*a) (65535+65536*b) :=
  add_read (digit hx) (mul_read (literal 65536) hy
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fit)) fit

def pack (q b c u : Nat) := q + 65536*(b+65536*(c+65536*u))

theorem pack_read {q b c u : UInt64} (hq : q.toNat < 65536) (hb : b.toNat < 65536)
    (hc : c.toNat < 65536) (hu : u.toNat < 65536) :
    (q + 65536*(b+65536*(c+65536*u))).toNat = pack q.toNat b.toNat c.toNat u.toNat :=
  (append_digit hq (append_digit hb (append_digit hc (digit hu) (by decide)) (by decide))
    (by decide)).1

theorem paid_read {m q : UInt64} (hm : m.toNat < 1001) (hq : q.toNat < 65536) :
    ((2*m+1)*(2*m+1)*q).toNat = weight m.toNat*q.toNat :=
  (mul_read (mul_read (odd_read hm) (odd_read hm) (by decide)) (digit hq) (by decide)).1

theorem used_read {m b h gap : UInt64} (hm : m.toNat < 1001) (hb : b.toNat < 65536)
    (hh : h.toNat < 65536) (hg : gap.toNat < 4294967296000) :
    (m*(b+65536*h)+gap).toNat = m.toNat*(b.toNat+65536*h.toNat)+gap.toNat := by
  have x : Reads m m.toNat 1000 := ⟨rfl, Nat.le_of_lt_succ hm⟩
  have y : Reads gap gap.toNat 4294967295999 := ⟨rfl, Nat.le_of_lt_succ hg⟩
  exact (add_read (mul_read x (append_digit hb (digit hh) (by decide))
    (by decide)) y (by decide)).1

theorem bin_read {m c : UInt64} (hm : m.toNat < 1001) (hc : c.toNat < 65536) :
    (m*65536*c).toNat = m.toNat*65536*c.toNat ∧
    (m*65536*c+m*65536).toNat = m.toNat*65536*c.toNat+m.toNat*65536 := by
  have x : Reads m m.toNat 1000 := ⟨rfl, Nat.le_of_lt_succ hm⟩
  have w := mul_read x (literal 65536) (by decide)
  have t := mul_read w (digit hc) (by decide)
  exact ⟨t.1, (add_read t w (by decide)).1⟩

end Qae

namespace Qae

def Domain (m q b h c gap i j u v : Nat) :=
  0 < m ∧ m < 1001 ∧ q < 65536 ∧ b < 65536 ∧ h < 65536 ∧ c < 65536 ∧
  gap < 4294967296000 ∧ ¬m < i ∧ ¬m < j ∧ u < 65536 ∧ v < 65536

def Bin (m c gap : Nat) := m*65536*c ≤ gap ∧ gap < m*65536*c + m*65536

def Accounting (m q b h c gap i j u v : Nat) :=
  m*(b+65536*h)+gap = weight m*q ∧ Bin m c gap ∧ degree i*u = degree j*v+1

def Valid (m q b h c gap i j u v : Nat) :=
  Domain m q b h c gap i j u v ∧ Accounting m q b h c gap i j u v

def Checks (paid used lo hi gap lhs rhs : Nat) :=
  (¬used < paid) ∧ (¬paid < used) ∧ (¬gap < lo) ∧ gap < hi ∧ (¬lhs < rhs) ∧ (¬rhs < lhs)

theorem order_test (paid used lo hi gap lhs rhs : Nat) :
    Checks paid used lo hi gap lhs rhs ↔
    used = paid ∧ (lo ≤ gap ∧ gap < hi) ∧ lhs = rhs := by
  constructor
  · rintro ⟨a,b,c,d,e,f⟩
    exact ⟨Nat.le_antisymm (Nat.le_of_not_lt b) (Nat.le_of_not_lt a),
      ⟨Nat.le_of_not_lt c,d⟩, Nat.le_antisymm (Nat.le_of_not_lt f) (Nat.le_of_not_lt e)⟩
  · rintro ⟨rfl,⟨c,d⟩,rfl⟩
    exact ⟨Nat.lt_irrefl _, Nat.lt_irrefl _, Nat.not_lt_of_ge c, d, Nat.lt_irrefl _, Nat.lt_irrefl _⟩

theorem arithmetic {m q b h c gap i j u v : UInt64}
    (box : Domain m.toNat q.toNat b.toNat h.toNat c.toNat gap.toNat
      i.toNat j.toNat u.toNat v.toNat) :
    Checks ((2*m+1)*(2*m+1)*q).toNat (m*(b+65536*h)+gap).toNat
      (m*65536*c).toNat (m*65536*c+m*65536).toNat gap.toNat
      ((2*i+1)*u).toNat ((2*j+1)*v+1).toNat ↔
    Accounting m.toNat q.toNat b.toNat h.toNat c.toNat gap.toNat
      i.toNat j.toNat u.toNat v.toNat := by
  obtain ⟨_,hm,hq,hb,hh,hc,hg,hi,hj,hu,hv⟩ := box
  have t := bin_read hm hc
  have a := mul_read (odd_read (Nat.lt_of_le_of_lt (Nat.le_of_not_lt hi) hm)) (digit hu) (by decide)
  have z := mul_read (odd_read (Nat.lt_of_le_of_lt (Nat.le_of_not_lt hj) hm)) (digit hv) (by decide)
  have l := add_read z (literal 1) (by decide)
  rw [paid_read hm hq, used_read hm hb hh hg, t.1, t.2, a.1, l.1]
  exact order_test _ _ _ _ _ _ _

def Readout (valid : Prop) (key value : Nat) :=
  (valid ∧ value = key) ∨ (¬valid ∧ value = 0)

/-- All ten input words are arbitrary. Acceptance reads the exact
four digits. Every failed guard or equation returns the reserved zero. -/
theorem stamp_exact (m q b h c gap i j u v : UInt64) :
    Readout (Valid m.toNat q.toNat b.toNat h.toNat c.toNat gap.toNat
      i.toNat j.toNat u.toNat v.toNat) (pack q.toNat b.toNat c.toNat u.toNat)
      (stamp m q b h c gap i j u v).toNat := by
  rw [stamp_code]
  split
  next ok =>
    have box : Domain m.toNat q.toNat b.toNat h.toNat c.toNat gap.toNat
        i.toNat j.toNat u.toNat v.toNat := ok
    have e := arithmetic box
    dsimp only
    split
    next good =>
      refine Or.inl ⟨⟨box, e.mp good⟩,?_⟩
      obtain ⟨_,_,hq,hb,_,hc,_,_,_,hu,_⟩ := box
      exact pack_read hq hb hc hu
    next bad => exact Or.inr ⟨fun z => bad (e.mpr z.2), rfl⟩
  next bad => exact Or.inr ⟨fun z => bad z.1, rfl⟩

theorem nonzero_key {m q b h c gap i j u v : Nat} (ok : Valid m q b h c gap i j u v) :
    0 < pack q b c u := by
  have pos : 0 < u := by
    cases u with
    | zero => exact (Nat.not_succ_le_zero _ (Nat.le_of_eq ok.2.2.2.symm)).elim
    | succ k => exact Nat.zero_lt_succ k
  have lift {z : Nat} (p : 0 < z) (n : Nat) : 0 < n+65536*z :=
    Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) p) (Nat.le_add_left _ _)
  exact lift (lift (lift pos c) b) q

theorem accepted_iff (m q b h c gap i j u v : UInt64) :
    0 < (stamp m q b h c gap i j u v).toNat ↔
    Valid m.toNat q.toNat b.toNat h.toNat c.toNat gap.toNat i.toNat j.toNat u.toNat v.toNat := by
  cases stamp_exact m q b h c gap i j u v with
  | inl yes =>
    rw [yes.2]
    exact ⟨fun _ => yes.1, fun h => nonzero_key h⟩
  | inr no =>
    rw [no.2]
    exact ⟨fun e => (Nat.not_lt_zero _ e).elim, fun h => (no.1 h).elim⟩

end Qae

namespace Qae

theorem gap_strict {p a b i j : Nat} (ha : a < p) (e : i < j) : a+p*i < b+p*j := by
  calc a+p*i = p*i+a := Nat.add_comm _ _
       _ < p*i+p := Nat.add_lt_add_left ha _
       _ = p*(i+1) := (Nat.mul_succ _ _).symm
       _ ≤ p*j := Nat.mul_le_mul (Nat.le_refl _) e
       _ ≤ _ := Nat.le_add_left _ _

theorem unjoin {a b x y p : Nat} (ha : a < p) (hb : b < p) (k : a+p*x=b+p*y) :
    a = b ∧ x = y := by
  have le : x ≤ y := Nat.le_of_not_lt (fun lt => Nat.ne_of_lt (gap_strict hb lt) k.symm)
  have ge : y ≤ x := Nat.le_of_not_lt (fun lt => Nat.ne_of_lt (gap_strict ha lt) k)
  have e := Nat.le_antisymm le ge
  rw [e, Nat.add_comm, Nat.add_comm b] at k
  exact ⟨cancel k,e⟩

/-- Two full-width quantities share two digits. Once the low digit of
the weight is removed, an increase of one in its high digit costs a
whole margin interval. The residuals inside a single interval cannot
hide that change. -/
theorem bin_unique {m c x y g k b : Nat} (u : Bin m c g) (v : Bin m c k)
    (e : m*(b+65536*x)+g = m*(b+65536*y)+k) : x = y ∧ g = k := by
  obtain ⟨r, hr⟩ := Nat.le.dest u.1
  obtain ⟨s, hs⟩ := Nat.le.dest v.1
  have upper {a z : Nat} (h : m*65536*c+a = z) (bd : Bin m c z) : a < m*65536 :=
    Nat.lt_of_add_lt_add_left (Nat.lt_of_le_of_lt (Nat.le_of_eq h) bd.2)
  rw [Nat.mul_add, Nat.mul_add m b, ← group m 65536 x, ← group m 65536 y,
      Nat.add_assoc, Nat.add_assoc (m*b) _ k] at e
  have f := cancel e
  rw [← hr, ← hs, Nat.add_comm _ (m*65536*c+r), Nat.add_comm _ (m*65536*c+s),
      Nat.add_assoc, Nat.add_assoc (m*65536*c) s] at f
  have pair := unjoin (upper hr u) (upper hs v) (cancel f)
  exact ⟨pair.2, hr.symm.trans ((congrArg (fun z => m*65536*c+z) pair.1).trans hs)⟩

theorem product_cancel {a b m : Nat} (pos : 0 < m) (e : m*a = m*b) : a = b := by
  exact Nat.le_antisymm
    (Nat.le_of_not_lt (fun lt => Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left lt pos) e.symm))
    (Nat.le_of_not_lt (fun lt => Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left lt pos) e))

/-- The ceiling and probe depths are side information. Equality of valid
keys then recovers every other field, including the omitted high digit,
the exact margin and the second coefficient. -/
theorem decode_iff {m i j q b h c g u v Q B H C G U V : Nat}
    (a : Valid m q b h c g i j u v) (z : Valid m Q B H C G i j U V) :
    pack q b c u = pack Q B C U ↔
      q = Q ∧ b = B ∧ h = H ∧ c = C ∧ g = G ∧ u = U ∧ v = V := by
  constructor
  · intro key
    obtain ⟨_,_,hq,hb,_,hc,_⟩ := a.1
    obtain ⟨_,_,hQ,hB,_,hC,_⟩ := z.1
    have q0 := unjoin hq hQ key
    have b0 := unjoin hb hB q0.2
    have c0 := unjoin hc hC b0.2
    have zz := z.2
    rw [← q0.1, ← b0.1, ← c0.1, ← c0.2] at zz
    have hk := bin_unique a.2.2.1 zz.2.1 (a.2.1.trans zz.1.symm)
    have ev := Nat.succ.inj (a.2.2.2.symm.trans zz.2.2)
    exact ⟨q0.1, b0.1, hk.1, c0.1, hk.2, c0.2,
      product_cancel (Nat.zero_lt_succ (2*j)) ev⟩
  · rintro ⟨rfl,rfl,_,rfl,_,rfl,_⟩
    rfl

theorem read_key {m q b h c gap i j u v : UInt64}
    (ok : Valid m.toNat q.toNat b.toNat h.toNat c.toNat gap.toNat
      i.toNat j.toNat u.toNat v.toNat) :
    (stamp m q b h c gap i j u v).toNat = pack q.toNat b.toNat c.toNat u.toNat := by
  cases stamp_exact m q b h c gap i j u v with
  | inl yes => exact yes.2
  | inr no => exact (no.1 ok).elim

/-- A nonzero word determines all field values with the given public
parameters. This includes malformed inputs on the comparison side. -/
theorem decode_word {m i j q b h c g u v Q B H C G U V : UInt64}
    (pos : 0 < (stamp m q b h c g i j u v).toNat)
    (eq : (stamp m q b h c g i j u v).toNat = (stamp m Q B H C G i j U V).toNat) :
    q.toNat=Q.toNat ∧ b.toNat=B.toNat ∧ h.toNat=H.toNat ∧ c.toNat=C.toNat ∧
    g.toNat=G.toNat ∧ u.toNat=U.toNat ∧ v.toNat=V.toNat := by
  have a := (accepted_iff _ _ _ _ _ _ _ _ _ _).mp pos
  have z := (accepted_iff m Q B H C G i j U V).mp (Nat.lt_of_lt_of_eq pos eq)
  exact (decode_iff a z).mp ((read_key a).symm.trans (eq.trans (read_key z)))

end Qae

namespace Qae

/-- Running maximum of the inspected shifts in [r,k). -/
def valley (A : Nat → Nat) (r : Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let v := valley A r k
    if r ≤ k then (if v < A k then A k else v) else v

theorem top_le (a b y : Nat) : (if a < b then b else a) ≤ y ↔ a ≤ y ∧ b ≤ y := by
  split
  next h => exact ⟨fun l => ⟨Nat.le_trans (Nat.le_of_lt h) l, l⟩, fun h => h.2⟩
  next h => exact ⟨fun l => ⟨l, Nat.le_trans (Nat.le_of_not_lt h) l⟩, fun h => h.1⟩

theorem envelope_iff (A : Nat → Nat) (r k y : Nat) :
    valley A r k ≤ y ↔ ∀ i, r ≤ i → i < k → A i ≤ y := by
  induction k with
  | zero => exact ⟨fun _ i _ h => (Nat.not_lt_zero i h).elim, fun _ => Nat.zero_le _⟩
  | succ k ih =>
    rw [valley]
    constructor
    · intro bound i ri ik
      cases Nat.lt_or_ge i k with
      | inl lt =>
        apply ih.mp _ i ri lt
        split at bound
        next => exact ((top_le _ _ _).mp bound).1
        next => exact bound
      | inr ge =>
        have e := Nat.le_antisymm (Nat.le_of_lt_succ ik) ge
        rw [left (Nat.le_trans ri (Nat.le_of_eq e))] at bound
        rw [e]
        exact ((top_le _ _ _).mp bound).2
    · intro h
      have prior := ih.mpr (fun i a b => h i a (Nat.lt_succ_of_lt b))
      split
      next le => exact (top_le _ _ _).mpr ⟨prior, h k le (Nat.lt_succ_self k)⟩
      next => exact prior

/-- Smaller radii or more tested shifts can only increase the envelope. -/
theorem valley_monotone (A : Nat → Nat) {r s k t : Nat} (rs : r ≤ s) (kt : k ≤ t) :
    valley A s k ≤ valley A r t := by
  apply (envelope_iff _ _ _ _).mpr
  intro i si ik
  exact (envelope_iff A r t _).mp (Nat.le_refl _) i (Nat.le_trans rs si)
    (Nat.lt_of_lt_of_le ik kt)

/-- The least nonincreasing majorant is below the actual absolute-error
tail at every positive radius, for all truncations of the gap search. -/
theorem ziv_zakai (p : Nat → Nat → Nat) (estimate : Nat → Nat) (X N r k : Nat)
    (pos : 0 < r) :
    valley (pairs p X N) r k ≤ tail p estimate X N r :=
  (envelope_iff _ _ _ _).mpr (fun _ le _ => shifted_bound p estimate X N pos le)

end Qae

namespace Qae

def margin (m q w : Nat) := weight m*q - m*w

theorem digits {p : Nat} (pos : 0 < p) (w : Nat) :
    ∃ b h, w = b+p*h ∧ b < p := by
  induction w with
  | zero => exact ⟨0,0,rfl,pos⟩
  | succ w ih =>
    obtain ⟨b,h,e,hb⟩ := ih
    rw [e]
    cases Nat.lt_or_ge (b+1) p with
    | inl lt => exact ⟨b+1,h,(Nat.succ_add b (p*h)).symm,lt⟩
    | inr ge =>
      refine ⟨0,h+1,?_,pos⟩
      have l : b+1=p := Nat.le_antisymm hb ge
      rw [Nat.zero_add, Nat.mul_succ, Nat.add_comm b, Nat.add_assoc, l]

theorem bin_exists {m : Nat} (hm : 0 < m) (g : Nat) : ∃ c, Bin m c g := by
  obtain ⟨r,c,eq,h⟩ := digits (Nat.mul_pos hm (show 0 < 65536 from by decide)) g
  rw [eq, Nat.add_comm r]
  exact ⟨c, Nat.le_add_right _ _, Nat.add_lt_add_left h _⟩

/-- 4*m+4+1/m is at most 4005 in the supported box. This leaves
ample room for the quotient and the margin interval. -/
theorem capacity {m q : Nat} (hm : 0 < m) (hi : m < 1001) (hq : q < 65536) :
    weight m*q < m*65536*65536 := by
  have a : 4*m+4 ≤ 4004 := Nat.add_le_add_right
    (Nat.mul_le_mul (Nat.le_refl 4) (Nat.le_of_lt_succ hi)) 4
  have b : weight m ≤ 4005*m := by
    rw [expanded]
    have z := Nat.add_le_add (Nat.mul_le_mul a (Nat.le_refl m)) hm
    exact Nat.le_trans z (Nat.le_of_eq (Nat.succ_mul 4004 m).symm)
  have c : 4005*q < 65536*65536 := Nat.lt_trans
    (Nat.mul_lt_mul_of_pos_left hq (show 0 < 4005 from by decide)) (by decide)
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul b (Nat.le_refl _))
  rw [Nat.mul_comm 4005 m, group, group m 65536]
  exact Nat.mul_lt_mul_of_pos_left c hm

theorem limb_fit {w a b l : Nat} (h : w*a ≤ b) (e : b < w*l) : a < l :=
  Nat.lt_of_not_ge (fun ge => Nat.not_le_of_gt e (Nat.le_trans
    (Nat.mul_le_mul (Nat.le_refl _) ge) h))

theorem prepare {m q w i j : Nat} (hm : 0 < m) (hi : m < 1001) (hq : q < 65536)
    (bound : m*w ≤ weight m*q) (a : i ≤ m) (b : j ≤ m)
    (prim : Primitive (degree i) (degree j)) :
    ∃ r h c u v, w=r+65536*h ∧ Valid m q r h c (margin m q w) i j u v := by
  obtain ⟨r,h,eq,hr⟩ := digits (show 0 < 65536 from by decide) w
  obtain ⟨c,hc⟩ := bin_exists hm (margin m q w)
  obtain ⟨u,v,adj,hu,hv⟩ := cofactors (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) prim
  have budget := capacity hm hi hq
  have paid : m*w+margin m q w = weight m*q := (Nat.add_comm _ _).trans (remainder bound)
  have lg : margin m q w ≤ weight m*q :=
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq paid)
  have top : m*65536*65536 ≤ 4294967296000 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_lt_succ hi) (Nat.le_refl _)) (Nat.le_refl _)
  have lo : m*65536*h ≤ weight m*q := by
    rw [group]
    apply Nat.le_trans _ bound
    rw [eq]
    exact Nat.mul_le_mul (Nat.le_refl _) (Nat.le_add_left _ _)
  have size {k : Nat} (e : k ≤ m) : degree k < 65536 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.mul_le_mul (Nat.le_refl 2) (Nat.le_trans e (Nat.le_of_lt_succ hi))) 1) (by decide)
  refine ⟨r,h,c,u,v,eq,⟨hm,hi,hq,hr,limb_fit lo budget,
    limb_fit (Nat.le_trans hc.1 lg) budget, Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt lg budget) top,
    Nat.not_lt_of_ge a, Nat.not_lt_of_ge b, Nat.lt_of_le_of_lt hu (size b),
    Nat.lt_of_le_of_lt hv (size a)⟩, ?_,hc,adj⟩
  rw [← eq]
  exact paid

/-- Any valid mathematical record can be entered through the machine
ports at the same ceiling and observed probe depths. -/
theorem enter {m i j : UInt64} {q b h c g u v : Nat}
    (ok : Valid m.toNat q b h c g i.toNat j.toNat u v) :
    ∃ Q B H C G U V : UInt64, Q.toNat=q ∧ B.toNat=b ∧ H.toNat=h ∧ C.toNat=c ∧
      G.toNat=g ∧ U.toNat=u ∧ V.toNat=v ∧ 0 < (stamp m Q B H C G i j U V).toNat := by
  obtain ⟨_,_,hq,hb,hh,hc,hg,_,_,hu,hv⟩ := ok.1
  have cast {x : Nat} (a : x < 65536) : (UInt64.ofNat x).toNat=x :=
    small_mod (Nat.lt_trans a (show 65536 < 18446744073709551616 from by decide))
  have gap : (UInt64.ofNat g).toNat = g :=
    small_mod (Nat.lt_trans hg (show 4294967296000 < 18446744073709551616 from by decide))
  refine ⟨_,_,_,_,_,_,_,cast hq,cast hb,cast hh,cast hc,gap,cast hu,cast hv,?_⟩
  apply (accepted_iff _ _ _ _ _ _ _ _ _ _).mpr
  rw [cast hq, cast hb, cast hh, cast hc, gap, cast hu, cast hv]
  exact ok

end Qae

namespace Qae
universe u

def Active (d s : Nat → Nat) (t n : Nat) :=
  ∃ k, k < t ∧ 0 < s k ∧ d k = n

theorem active_bound {d s : Nat → Nat} {m t n : Nat}
    (cap : Within m d s t) (h : Active d s t n) : n ≤ m := by
  obtain ⟨k,lt,pos,rfl⟩ := h
  exact cap k lt pos

/-- At every prefix with a representable bill, the physical inequality
alone supplies room for both omitted fields. The two witnesses must be
depths actually used along that prefix. No weight bound is assumed. -/
theorem live_stamp (m i j : UInt64) (d s : Nat → Nat) (t : Nat)
    (pos : 0 < m.toNat) (ceiling : m.toNat < 1001)
    (cap : Within m.toNat d s t) (budget : bill d s t < 65536)
    (a : Active d s t i.toNat) (b : Active d s t j.toNat)
    (coprime : Primitive (degree i.toNat) (degree j.toNat)) :
    ∃ Q B H C G U V : UInt64,
      0 < (stamp m Q B H C G i j U V).toNat ∧
      Q.toNat = bill d s t ∧ B.toNat+65536*H.toNat = power d s t ∧
      G.toNat = margin m.toNat (bill d s t) (power d s t) := by
  obtain ⟨r,h,c,f,g,eq,valid⟩ := prepare pos ceiling budget (limit pos cap)
    (active_bound cap a) (active_bound cap b) coprime
  obtain ⟨Q,B,H,C,G,U,V,hq,hb,hh,_,hg,_,_,ok⟩ := enter (m:=m) (i:=i) (j:=j) valid
  refine ⟨Q,B,H,C,G,U,V,ok,hq,?_,hg⟩
  rw [hb,hh,eq]

/-- A matching read at known ceiling and probe depths gives the
score law over every ring, even if the angle was unknown when writing. -/
theorem reading {m i j Q B H C G U V : UInt64} {d s : Nat → Nat} {t : Nat}
    (info : 0 < (stamp m Q B H C G i j U V).toNat ∧
      Q.toNat = bill d s t ∧ B.toNat+65536*H.toNat = power d s t ∧
      G.toNat = margin m.toNat (bill d s t) (power d s t)) :
    ∀ q r h c g u v : UInt64,
        (stamp m Q B H C G i j U V).toNat = (stamp m q r h c g i j u v).toNat →
        q.toNat = bill d s t ∧ r.toNat+65536*h.toNat = power d s t ∧
        g.toNat = margin m.toNat (bill d s t) (power d s t) ∧
        degree i.toNat*u.toNat = degree j.toNat*v.toNat+1 ∧
        Separates (degree i.toNat) (degree j.toNat) ∧
        ∀ (R : Type u) [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Laws R]
          (x y : R), x*x+y*y=1 →
          Circle.trials x y d s t (fun A _ _ => A*A) 0 1 0 =
            (Circle.denominator x y d s t * Circle.denominator x y d s t) *
              Circle.number R (4*(r.toNat+65536*h.toNat)) := by
  intro q r h c g u v e
  have ok := info.1
  have read := decode_word ok e
  have adj := ((accepted_iff m q r h c g i j u v).mp (Nat.lt_of_lt_of_eq ok e)).2.2.2
  have w : r.toNat+65536*h.toNat = power d s t := by
    rw [← read.2.1, ← read.2.2.1, info.2.2.1]
  refine ⟨read.1.symm.trans info.2.1,w,read.2.2.2.2.1.symm.trans info.2.2.2,adj,recover adj,?_⟩
  intro R _ _ _ _ _ _ x y circle
  rw [w]
  exact Circle.fisher_sum circle d s t

/-- The issued word is chosen before the observer supplies a ring or
an angle. Every matching reading identifies the exact bill, weight,
margin, common-period witness and cleared Fisher second moment. -/
theorem recorded_information (m i j : UInt64) (d s : Nat → Nat) (t : Nat)
    (pos : 0 < m.toNat) (ceiling : m.toNat < 1001)
    (cap : Within m.toNat d s t) (budget : bill d s t < 65536)
    (a : Active d s t i.toNat) (b : Active d s t j.toNat)
    (coprime : Primitive (degree i.toNat) (degree j.toNat)) :
    ∃ Q B H C G U V : UInt64,
      0 < (stamp m Q B H C G i j U V).toNat ∧
      ∀ q r h c g u v : UInt64,
        (stamp m Q B H C G i j U V).toNat = (stamp m q r h c g i j u v).toNat →
        q.toNat = bill d s t ∧ r.toNat+65536*h.toNat = power d s t ∧
        g.toNat = margin m.toNat (bill d s t) (power d s t) ∧
        degree i.toNat*u.toNat = degree j.toNat*v.toNat+1 ∧
        Separates (degree i.toNat) (degree j.toNat) ∧
        ∀ (R : Type u) [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Laws R]
          (x y : R), x*x+y*y=1 →
          Circle.trials x y d s t (fun A _ _ => A*A) 0 1 0 =
            (Circle.denominator x y d s t * Circle.denominator x y d s t) *
              Circle.number R (4*(r.toNat+65536*h.toNat)) := by
  have fresh := live_stamp m i j d s t pos ceiling cap budget a b coprime
  refine fresh.elim fun Q yes => yes.elim fun B yes => yes.elim fun H yes =>
    yes.elim fun C yes => yes.elim fun G yes => yes.elim fun U yes =>
    yes.elim fun V info => ⟨Q,B,H,C,G,U,V,info.1,reading info⟩

end Qae

namespace Qae.Circle
open Laws
universe u
variable {R : Type u} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Laws R]

theorem normalized {D b g L : R} (unitD : D*b=1) (sq : g*g=L*D) :
    D*((b*g)*(b*g)) = L := by
  rw [shuffle, sq, ← mul D, ← mul D, unitD, one_mul, swap L D, ← mul, swap b D, unitD, one_mul]

theorem branching {x y b : R} (h : x*x+y*y=1) (n : Nat) (A U V : R)
    (inv : noise (hit x y n)*b=1) :
    let p := hit x y n
    let q := 1 + -p
    let z := b*slope x y n
    mean p q ((A+q*z)*(A+q*z)+U) ((A + -(p*z))*(A + -(p*z))+V) =
      A*A+(number R (4*weight n)+mean p q U V) := by
  have eq := mean_square (complement (hit x y n)) A (b*slope x y n) 0
  rw [empty, empty, empty] at eq
  dsimp only
  rw [mean_add, eq, ← assoc]
  exact congrArg (fun t => A*A+t+mean (hit x y n) (1 + -hit x y n) U V)
    (normalized inv (fisher_identity h n))

/-- The controller sees remaining time and the recorded history. None
stops immediately. Regularity is needed only along the chosen tree. -/
def Regular (x y : R) (plan : Nat → Nat → Option Nat) (b : Nat → R) :
    Nat → Nat → Prop :=
  Nat.rec (fun _ => True) (fun t prev i =>
    match plan t i with
    | none => True
    | some n => noise (hit x y n)*b n=1 ∧ prev (2*i+1) ∧ prev (2*i))

noncomputable def terminal (x y : R) (plan : Nat → Nat → Option Nat) (b : Nat → R) :
    Nat → Nat → R → R :=
  Nat.rec (fun _ A => A*A) (fun t prev i A =>
    match plan t i with
    | none => A*A
    | some n =>
      let p := hit x y n
      let q := 1 + -p
      let z := b n*slope x y n
      mean p q (prev (2*i+1) (A+q*z)) (prev (2*i) (A + -(p*z))))

noncomputable def forecast (x y : R) (plan : Nat → Nat → Option Nat) :
    Nat → Nat → R :=
  Nat.rec (fun _ => 0) (fun t prev i =>
    match plan t i with
    | none => 0
    | some n =>
      let p := hit x y n
      number R (4*weight n) + mean p (1 + -p) (prev (2*i+1)) (prev (2*i)))

/-- Every finite adaptive controller, including early exits. The final
score square averages to the starting square plus four times expected
weight. No deterministic total cost or depth list is required. -/
theorem adaptive_fisher {x y : R} (h : x*x+y*y=1)
    (plan : Nat → Nat → Option Nat) (b : Nat → R) (t i : Nat) (A : R)
    (reg : Regular x y plan b t i) :
    terminal x y plan b t i A = A*A + forecast x y plan t i := by
  induction t generalizing i A with
  | zero => exact (empty _).symm
  | succ t ih =>
    dsimp only [Regular] at reg
    dsimp only [terminal, forecast] at ih ⊢
    cases e : plan t i with
    | none => exact (empty _).symm
    | some n =>
      rw [e] at reg
      dsimp only at reg ⊢
      rw [ih _ _ reg.2.1, ih _ _ reg.2.2]
      exact branching h n A _ _ reg.1

end Qae.Circle

namespace Qae

theorem period_cases {T : Nat} (pos : 0 < T) (x : Nat) : Period T x ∨ ¬ Period T x := by
  obtain ⟨b,h,e,hb⟩ := digits pos x
  cases b with
  | zero =>
    rw [Nat.zero_add] at e
    exact Or.inl ⟨h,e.symm⟩
  | succ b =>
    right
    rintro ⟨v,hv⟩
    have eq : b+1+T*h=0+T*v := by rw [Nat.zero_add, hv, ← e]
    exact Nat.noConfusion (unjoin hb pos eq).1

theorem first_return {T : Nat} (pos : 0 < T) (z n : Nat) :
    (∃ k, 0 < k ∧ Period T (k*z) ∧ ∀ j, 0 < j → j < k → ¬ Period T (j*z)) ∨
    (∀ i, 0 < i → i ≤ n → ¬ Period T (i*z)) := by
  induction n with
  | zero => exact Or.inr (fun i a b => (Nat.not_le_of_gt a b).elim)
  | succ n ih =>
    cases ih with
    | inl l => exact Or.inl l
    | inr absent =>
      cases period_cases pos ((n+1)*z) with
      | inl hit => exact Or.inl ⟨n+1,Nat.zero_lt_succ _,hit,
          fun j a b => absent j a (Nat.le_of_lt_succ b)⟩
      | inr miss =>
        right
        intro i a b
        cases Nat.lt_or_ge i (n+1) with
        | inl l => exact absent i a (Nat.le_of_lt_succ l)
        | inr l => rw [Nat.le_antisymm b l]; exact miss

/-- At every nonzero displacement strictly below the full period, the
degrees that return to phase are precisely the multiples of one k > 1. -/
theorem period_class {T z : Nat} (size : 0 < z ∧ z < T) :
    ∃ k, 1 < k ∧ ∀ d, Period T (d*z) ↔ Period k d := by
  have pos := Nat.lt_trans size.1 size.2
  obtain ⟨k,hk,p,first⟩ := (first_return pos z T).resolve_right
    (fun no => no T pos (Nat.le_refl _) ⟨z,rfl⟩)
  have gt : 1 < k := by
    apply Nat.lt_of_not_ge
    intro le
    rw [Nat.le_antisymm le hk, Nat.one_mul] at p
    exact Nat.not_le_of_gt size.2 (period_size size.1 p)
  have multiple (h : Nat) : Period T (k*h*z) := by
    rw [group, Nat.mul_comm h z, ← group]
    exact period_scale p h
  refine ⟨k,gt,?_⟩
  intro d
  constructor
  · intro step
    obtain ⟨b,h,rfl,hb⟩ := digits hk d
    rw [dist, Nat.add_comm] at step
    have r := period_drop pos (multiple h) step
    cases b with
    | zero => exact ⟨h,(Nat.zero_add _).symm⟩
    | succ b => exact (first _ (Nat.zero_lt_succ b) hb r).elim
  · rintro ⟨h,rfl⟩
    exact multiple h

end Qae

namespace Qae

/-- S is a predicate on the active degrees. Each degree may choose
either sign, independently of all other degrees. -/
def Distinguishes (S : Nat → Prop) :=
  ∀ T a g, 0 < g → a+a+g+g ≤ T → (∀ d, S d → Fold T a g d) → False

def Covered (S : Nat → Prop) :=
  ∃ p q, 1 < p ∧ 1 < q ∧ ∀ d, S d → Period p d ∨ Period q d

theorem amplify {T a g p d : Nat} (h : Fold T a g p) (e : Period p d) : Fold T a g d := by
  obtain ⟨k,rfl⟩ := e
  have step {z : Nat} (u : Period T (p*z)) : Period T (p*k*z) := by
    rw [group, Nat.mul_comm k z, ← group]
    exact period_scale u k
  exact Or.imp step step h

/-- Exact classification for arbitrary sets of probes. Failure occurs
when two proper divisibility classes cover the support. -/
theorem folded_family_iff (S : Nat → Prop) : Distinguishes S ↔ ¬ Covered S := by
  constructor
  · rintro clear ⟨p,q,hp,hq,cover⟩
    have sep : Identifies p q := by
      intro T a g hg ht h k
      exact clear T a g hg ht (fun d hd => (cover d hd).elim (amplify h) (amplify k))
    cases Nat.le_total p q with
    | inl le => exact collision hp le sep
    | inr le => exact collision hq le (fun T a g h k x y => sep T a g h k y x)
  · intro no T a g hg ht folded
    have small := interior hg ht
    obtain ⟨p,hp,x⟩ := period_class small.1
    obtain ⟨q,hq,y⟩ := period_class small.2
    exact no ⟨p,q,hp,hq,fun d hd => Or.imp (x d).mp (y d).mp (folded d hd)⟩

theorem pair_required {d e f : Nat} (hf : 1 < f)
    (clear : Distinguishes (fun k => k=d ∨ k=e ∨ k=f)) : Primitive d e := by
  intro p h k
  apply Nat.le_of_not_lt
  intro l
  apply (folded_family_iff _).mp clear
  refine ⟨p,f,l,hf,?_⟩
  rintro i (rfl | rfl | rfl)
  · exact Or.inl h
  · exact Or.inl k
  · exact Or.inr ⟨1,Nat.mul_one _⟩

/-- With three positive depths, pairwise coprimality is also necessary.
The depth-zero anchor is handled separately by the two-probe result. -/
theorem folded_triple_iff {d e f : Nat} (hd : 1 < d) (he : 1 < e) (hf : 1 < f) :
    Distinguishes (fun k => k=d ∨ k=e ∨ k=f) ↔ Primitive d e ∧ Primitive d f ∧ Primitive e f := by
  constructor
  · intro clear
    refine ⟨pair_required hf clear, pair_required he ?_, pair_required hd ?_⟩
    · intro T a g x y z
      apply clear T a g x y
      intro i w
      exact z i (w.imp id Or.symm)
    · intro T a g x y z
      apply clear T a g x y
      intro i w
      exact z i (w.elim (fun h => Or.inr (Or.inr h)) (fun k => k.imp id Or.inl))
  · rintro ⟨de,df,ef⟩ T a g x y z
    have pos {k : Nat} (h : 1 < k) := Nat.lt_trans (show 0 < 1 from by decide) h
    exact three_probes (pos hd) (pos he) (pos hf) de df ef x y
      (z d (Or.inl rfl)) (z e (Or.inr (Or.inl rfl))) (z f (Or.inr (Or.inr rfl)))

end Qae

namespace Qae

theorem finite_circle {a b n f : Nat} (le : a ≤ n) (bal : a+b = n+n) (cs : f*f ≤ a*b) :
    f*f + (n-a)*(n-a) ≤ n*n := by
  obtain ⟨k, rfl⟩ := Nat.le.dest le
  have e : b = a+k+k := cancel (a:=a) (by rw [bal, Nat.add_assoc a k, Nat.add_left_comm k a,
    ← Nat.add_assoc, Nat.add_assoc a a, Nat.add_assoc a k])
  rw [e] at cs
  have t : a*(a+k+k)+k*k = (a+k)*(a+k) := by
    rw [Nat.mul_add a (a+k), dist a k, Nat.mul_add k, Nat.mul_comm k a, Nat.add_assoc]
  rw [Nat.add_comm a k, erase, Nat.add_comm k a, ← t]
  exact Nat.add_le_add_right cs _

theorem scale_circle {n a f x v H : Nat}
    (unit : f*f+a*a ≤ n*n) (lb : x*n ≤ H*f) (ub : H*H ≤ x*x+v*v) :
    H*a ≤ v*n := by
  apply square_order
  have e : x*n*(x*n)+H*a*(H*a) ≤ x*n*(x*n)+v*n*(v*n) := calc
    _ ≤ H*f*(H*f)+H*a*(H*a) := Nat.add_le_add_right (Nat.mul_le_mul lb lb) _
    _ = H*H*(f*f+a*a) := by rw [product_square, product_square H a, Nat.mul_add]
    _ ≤ H*H*(n*n) := Nat.mul_le_mul (Nat.le_refl _) unit
    _ ≤ (x*x+v*v)*(n*n) := Nat.mul_le_mul ub (Nat.le_refl _)
    _ = _ := by rw [dist, product_square x n, product_square v n]
  exact Nat.le_of_not_lt (fun lt => Nat.not_le_of_gt (Nat.add_lt_add_left lt _) e)

/-- H ticks represent unit mass. Given a lower affinity tick x and an
upper distance tick v on the circle, u = H-v certifies test overlap. -/
theorem overlap_ticks (p q f : Nat → Nat) (k n x u v H : Nat)
    (hp : total p k = n) (hq : total q k = n)
    (parts : ∀ i, i < k → f i*f i ≤ p i*q i)
    (lb : x*n ≤ H*total f k) (ub : H*H ≤ x*x+v*v) (ticks : u+v=H) :
    u*n ≤ H*total (fun i => overlap (p i) (q i)) k := by
  let a := total (fun i => overlap (p i) (q i)) k
  have le : a ≤ n := Nat.le_trans (total_le k (fun i => (smaller (p i) (q i)).1))
    (Nat.le_of_eq hp)
  have pair := affinity p q f k parts
  have tv : H*(n-a) ≤ v*n := scale_circle
    (finite_circle le (pair.1.trans (by rw [hp,hq])) pair.2) lb ub
  have e : u*n + v*n = H*(n-a)+H*a := by rw [← dist, ticks, ← Nat.mul_add, remainder le]
  apply Nat.le_of_not_lt
  intro bad
  exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right tv _)
    (by rw [Nat.add_comm (v*n)]; exact Nat.add_lt_add_right bad _)) e.symm

end Qae

namespace Qae

theorem finite_le {f g : Nat → Nat} (n : Nat) (h : ∀ i, i < n → f i ≤ g i) :
    total f n ≤ total g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (ih (fun i l => h i (Nat.lt_succ_of_lt l))) (h n (Nat.lt_succ_self n))

theorem total_scale (z : Nat) (f : Nat → Nat) (n : Nat) :
    total (fun i => z*f i) n = z*total f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, total, ih, Nat.mul_add]

theorem switch_total (a : Nat → Nat → Nat) (n k : Nat) :
    total (fun i => total (a i) k) n = total (fun j => total (fun i => a i j) n) k := by
  induction n with
  | zero =>
    change 0 = total (fun _ => 0) k
    induction k with
    | zero => rfl
    | succ k ih => exact ih
  | succ n ih =>
    rw [total, ih, ← concat]
    rfl

def Cell (p q : Nat → Nat) (X n H u : Nat) :=
  ∃ (f : Nat → Nat) (x v : Nat),
    (∀ i, i < X → f i*f i ≤ p i*q i) ∧ x*n ≤ H*total f X ∧ H*H ≤ x*x+v*v ∧ u+v=H

/-- Each gap and each location may have a separate rounded overlap.
Only inspected cells of the uniform lattice require witnesses. -/
theorem certified_tail (p : Nat → Nat → Nat) (estimate : Nat → Nat) (u : Nat → Nat → Nat)
    (X N n r k H : Nat) (pos : 0 < r)
    (mass : ∀ a, a < N → total (fun x => p x a) X = n)
    (cells : ∀ g, r ≤ g → g < k → ∀ a, a < N-g →
      Cell (fun x => p x a) (fun x => p x (a+g)) X n H (u g a)) :
    valley (fun g => if g ≤ N then total (fun a => u g a*n) (N-g) else 0) r k ≤
      H*tail p estimate X N r := by
  apply (envelope_iff _ _ _ _).mpr
  intro g rg gk
  split
  next size =>
    apply Nat.le_trans _ (Nat.mul_le_mul (Nat.le_refl H) (shifted_bound p estimate X N pos rg))
    unfold pairs
    rw [left size, switch_total (fun x a => overlap (p x a) (p x (a+g))), ← total_scale]
    apply finite_le
    intro a ha
    have ag : a+g < N := Nat.lt_of_lt_of_eq (Nat.add_lt_add_right ha g) (remainder size)
    obtain ⟨f,x,v,hf,hx,hv,eq⟩ := cells g rg gk a ha
    exact overlap_ticks (fun i => p i a) (fun i => p i (a+g)) f X n x (u g a) v H
      (mass a (Nat.lt_of_le_of_lt (Nat.le_add_right a g) ag)) (mass (a+g) ag) hf hx hv eq
  next => exact Nat.zero_le _

end Qae

namespace Qae

/-- Subtract m*b before Euclidean division by the interval width.
The quotient gives h+c, and the remainder is also the margin residue. -/
theorem quotient_read {m q b h c g i j u v : Nat} (ok : Valid m q b h c g i j u v) :
    ∃ r, r < m*65536 ∧ weight m*q = m*b + m*65536*(h+c) + r ∧ g = m*65536*c+r := by
  obtain ⟨eq,⟨lo,hi⟩,_⟩ := ok.2
  obtain ⟨r, hr⟩ := Nat.le.dest lo
  refine ⟨r, Nat.lt_of_add_lt_add_left (Nat.lt_of_le_of_lt (Nat.le_of_eq hr) hi), ?_, hr.symm⟩
  rw [← eq, ← hr, Nat.mul_add m b, ← group m 65536, Nat.mul_add (m*65536),
      ← Nat.add_assoc, ← Nat.add_assoc]

/-- At every capped prefix with the designated probes, the exact
obstructions to issuing a word are the bill and the common divisor. -/
theorem issuable_iff (m i j : UInt64) (d s : Nat → Nat) (t : Nat)
    (pos : 0 < m.toNat) (ceiling : m.toNat < 1001)
    (cap : Within m.toNat d s t)
    (a : Active d s t i.toNat) (b : Active d s t j.toNat) :
    (∃ Q B H C G U V : UInt64,
      0 < (stamp m Q B H C G i j U V).toNat ∧
      Q.toNat = bill d s t ∧ B.toNat+65536*H.toNat = power d s t ∧
      G.toNat = margin m.toNat (bill d s t) (power d s t)) ↔
    bill d s t < 65536 ∧ Primitive (degree i.toNat) (degree j.toNat) := by
  constructor
  · rintro ⟨Q,B,H,C,G,U,V,ok,bill_eq,_⟩
    have z := (accepted_iff m Q B H C G i j U V).mp ok
    exact ⟨bill_eq ▸ z.1.2.2.1, (translation_iff (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)).mp
      (recover z.2.2.2)⟩
  · rintro ⟨budget,coprime⟩
    exact live_stamp m i j d s t pos ceiling cap budget a b coprime

end Qae
