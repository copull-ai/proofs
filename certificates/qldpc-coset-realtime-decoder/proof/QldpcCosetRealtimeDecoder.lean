set_option genInjectivity false

/-!
# Logical recovery and two-path likelihoods
Copull. Natsuki Yamaguchi, https://copull.ai, https://github.com/copull-ai/proofs
SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0

A binary pattern is observed through two linear maps, one recording
detectors and the other recording logical flips. All comparisons of
patterns are pointwise. Scores are nonnegative masses in a common unit.
The two function-valued pattern operations are specification only.
The sole fixed-width execution entry is vote.
-/

namespace CosetMemory

universe u v w

noncomputable def toggle {I : Type u} (e c : I → Bool) (i : I) := Bool.xor (e i) (c i)

def Linear {I : Type u} {J : Type v} (h : (I → Bool) → J → Bool) : Prop :=
  ∀ x y j, h (toggle x y) j = Bool.xor (h x j) (h y j)

def Null {I : Type u} {J : Type v} (h : (I → Bool) → J → Bool) (c : I → Bool) : Prop :=
  ∀ j, h c j = false

def Same {I : Type u} {J : Type v} (h : (I → Bool) → J → Bool) (x y : I → Bool) : Prop :=
  ∀ j, h x j = h y j

theorem flip_zero (a b : Bool) : Bool.xor a b = false ↔ a = b := by
  cases a <;> cases b <;> constructor <;> intro h <;> cases h <;> rfl

theorem at_rest (a b : Bool) : Bool.xor a b = a ↔ b = false := by
  cases a <;> cases b <;> constructor <;> intro h <;> cases h <;> rfl

theorem fiber {I : Type u} {J : Type v} {h : (I → Bool) → J → Bool} (hl : Linear h)
    (x y : I → Bool) : Same h x y ↔ Null h (toggle x y) := by
  constructor
  · intro eq j
    exact (hl x y j).trans ((flip_zero _ _).mpr (eq j))
  · intro hn j
    exact (flip_zero _ _).mp ((hl x y j).symm.trans (hn j))

theorem fixed {I : Type u} {J : Type v} {h : (I → Bool) → J → Bool} (hl : Linear h)
    (x c : I → Bool) : Same h (toggle x c) x ↔ Null h c := by
  constructor
  · intro eq j
    exact (at_rest _ _).mp ((hl x c j).symm.trans (eq j))
  · intro hn j
    exact (hl x c j).trans ((at_rest _ _).mpr (hn j))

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

end CosetMemory


namespace CosetMemory
universe u v w

/-- A table must answer the empty pattern as well as each listed fault. -/
def Recovers {S : Type u} {O : Type v} (zero : S) (idle : O)
    (h : Nat → S) (l : Nat → O) (n : Nat) (dec : S → O) : Prop :=
  dec zero = idle ∧ ∀ i, i < n → dec (h i) = l i

def Separable {S : Type u} {O : Type v} (zero : S) (idle : O)
    (h : Nat → S) (l : Nat → O) (n : Nat) : Prop :=
  (∀ i, i < n → h i ≠ zero ∨ l i = idle) ∧
  ∀ i, i < n → ∀ j, j < n → h i = h j → l i = l j

/-- A repeated detector key may replace an older entry only with the same effect. -/
theorem insert_case {S : Type u} {O : Type v} [DecidableEq S]
    {zero : S} {idle : O} {h : Nat → S} {l : Nat → O} {n : Nat}
    (good : Separable zero idle h l (n+1)) {dec : S → O} (prior : Recovers zero idle h l n dec) :
    Recovers zero idle h l (n+1) (fun s => if s = h n then l n else dec s) := by
  constructor
  · cases (inferInstance : Decidable (zero = h n)) with
    | isTrue e =>
      apply (take_left e _ _).trans
      cases good.1 n (Nat.lt_succ_self n) with
      | inl bad => exact (bad e.symm).elim
      | inr ok => exact ok
    | isFalse e => exact (take_right e _ _).trans prior.1
  · intro i hi
    cases (inferInstance : Decidable (h i = h n)) with
    | isTrue e => exact (take_left e _ _).trans (good.2 n (Nat.lt_succ_self n) i hi e.symm)
    | isFalse e =>
      have lt : i < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) (fun eq => e (congrArg h eq))
      exact (take_right e _ _).trans (prior.2 i lt)

/-- Exact recovery on the empty word and every single column is possible
precisely when no observed key, including zero, needs conflicting labels. -/
theorem single_fault_iff {S : Type u} {O : Type v} [DecidableEq S]
    (zero : S) (idle : O) (h : Nat → S) (l : Nat → O) (n : Nat) :
    (∃ dec, Recovers zero idle h l n dec) ↔ Separable zero idle h l n := by
  constructor
  · intro ok
    cases ok with
    | intro dec r =>
      constructor
      · intro i hi
        cases (inferInstance : Decidable (h i = zero)) with
        | isTrue e => exact Or.inr ((r.2 i hi).symm.trans ((congrArg dec e).trans r.1))
        | isFalse e => exact Or.inl e
      · intro i hi j hj e
        exact (r.2 i hi).symm.trans ((congrArg dec e).trans (r.2 j hj))
  · induction n with
    | zero =>
      intro _
      exact ⟨fun _ => idle, rfl, fun i hlt => (Nat.not_lt_zero i hlt).elim⟩
    | succ n ih =>
      intro good
      have sub : Separable zero idle h l n :=
        ⟨fun i hi => good.1 i (Nat.lt_succ_of_lt hi),
         fun i hi j hj => good.2 i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj)⟩
      cases ih sub with
      | intro dec r => exact ⟨_, insert_case good r⟩

end CosetMemory


namespace CosetMemory
universe u v w

noncomputable def evolve {I : Type u} (x : I → Bool) (step : Nat → I → Bool) : Nat → I → Bool
  | 0 => x
  | n+1 => toggle (evolve x step n) (step n)

/-- At every time the original observation is recovered exactly when
every update belongs to its kernel. This includes the empty history. -/
theorem history_iff {I : Type u} {J : Type v} {h : (I → Bool) → J → Bool}
    (hl : Linear h) (x : I → Bool) (step : Nat → I → Bool) :
    (∀ n, Same h (evolve x step n) x) ↔ (∀ n, Null h (step n)) := by
  constructor
  · intro steady n
    apply (fixed hl (evolve x step n) (step n)).mp
    intro j
    exact (steady (n+1) j).trans (steady n j).symm
  · intro stable n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro j
      exact ((fixed hl (evolve x step n) (step n)).mpr (stable n) j).trans (ih j)

/-- Two different latent histories can be added as disjoint events.
The strict margin below excludes a tie with the competing mass. -/
def Advantage {I : Type u} {J : Type v} {K : Type w}
    (h : (I → Bool) → J → Bool) (l : (I → Bool) → K → Bool)
    (x y : I → Bool) (mass : (I → Bool) → Nat) (rival : Nat) : Prop :=
  Same h y x ∧ Same l y x ∧ y ≠ x ∧
  mass x < rival ∧ mass y < rival ∧ rival < mass x + mass y

/-- A base path trails by gap units. A distinct path in its logical
class contributes more than this gap, without winning on its own. -/
theorem aggregate {I : Type u} {J : Type v} {K : Type w}
    {h : (I → Bool) → J → Bool} {l : (I → Bool) → K → Bool}
    (hl : Linear h) (ll : Linear l) (x : I → Bool) (step : Nat → I → Bool)
    (silent : ∀ i, Null h (step i)) (neutral : ∀ i, Null l (step i))
    (n : Nat) (j : I) (diff : evolve x step n j ≠ x j)
    (mass : (I → Bool) → Nat) (gap : Nat) (pos : 0 < gap)
    (closes : gap < mass (evolve x step n)) (order : mass (evolve x step n) ≤ mass x) :
    Advantage h l x (evolve x step n) mass (mass x + gap) := by
  have loses := Nat.lt_add_of_pos_right (n := mass x) pos
  exact ⟨(history_iff hl x step).mpr silent n, (history_iff ll x step).mpr neutral n,
    fun eq => diff (congrFun eq j), loses, Nat.lt_of_le_of_lt order loses,
    Nat.add_lt_add_left closes (mass x)⟩

def penalty (guess truth : Bool) (p : Nat) : Nat :=
  if guess = truth then 0 else p

def overlap (p q : Nat) : Nat := if p < q then p else q

theorem pair_risk {a b : Bool} (different : a ≠ b) (guess : Bool) (p q : Nat) :
    overlap p q ≤ penalty guess a p + penalty guess b q := by
  have hp : overlap p q ≤ p := by
    unfold overlap
    split
    next => exact Nat.le_refl p
    next e => exact Nat.le_of_not_lt e
  have hq : overlap p q ≤ q := by
    unfold overlap
    split
    next e => exact Nat.le_of_lt e
    next => exact Nat.le_refl q
  unfold penalty
  cases (inferInstance : Decidable (guess = a)) with
  | isTrue e =>
    have ne : guess ≠ b := fun k => different (e.symm.trans k)
    rw [take_left e, take_right ne, Nat.zero_add]
    exact hq
  | isFalse e =>
    rw [take_right e]
    exact Nat.le_trans hp (Nat.le_add_right p _)

/-- Any prediction based only on the detectors incurs at least the
smaller mass on a pair with equal syndrome and opposite logical bit. -/
theorem hidden_pair_bound {I : Type u} {J : Type v} {K : Type w}
    {h : (I → Bool) → J → Bool} {l : (I → Bool) → K → Bool}
    (hl : Linear h) (ll : Linear l) (x y : I → Bool)
    (zero : Null h (toggle x y)) (k : K) (flip : l (toggle x y) k = true)
    (guess : (I → Bool) → Bool) (blind : ∀ a b, Same h a b → guess a = guess b)
    (p q : Nat) :
    overlap p q ≤ penalty (guess x) (l x k) p + penalty (guess y) (l y k) q := by
  have ne : l x k ≠ l y k := by
    intro eq
    have e := flip.symm.trans ((ll x y k).trans ((flip_zero _ _).mpr eq))
    cases e
  rw [blind x y ((fiber hl x y).mpr zero)]
  exact pair_risk ne (guess y) p q

end CosetMemory


namespace CosetMemory

/-- Four base-65536 coordinates, least significant first. -/
def pack (a b c d : Nat) : Nat := a + 65536 * (b + 65536 * (c + 65536 * d))

theorem below_modulus {n m : Nat} (h : n < m) : n % m = n := by
  cases n with
  | zero => rfl
  | succ n =>
    change (if m ≤ n + 1 then _ else _) = _
    split
    next k => exact (Nat.not_le_of_gt h k).elim
    next => rfl

theorem join_lane {a b : UInt64} {m : Nat}
    (ha : a.toNat ≤ 65535) (hb : b.toNat ≤ m) (hm : m ≤ 281474976710655) :
    (a + 65536*b).toNat = a.toNat + 65536*b.toNat ∧
    (a + 65536*b).toNat ≤ 65535 + 65536*m := by
  have tight := Nat.add_le_add ha (Nat.mul_le_mul (Nat.le_refl 65536) hb)
  have bound : 65535 + 65536*m < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_refl 65535)
      (Nat.mul_le_mul (Nat.le_refl 65536) hm)) (by decide)
  have total := Nat.lt_of_le_of_lt tight bound
  have small := Nat.lt_of_le_of_lt (Nat.le_add_left (65536*b.toNat) a.toNat) total
  have eq : (a + 65536*b).toNat = a.toNat + 65536*b.toNat := by
    change (a.toNat + (65536*b.toNat)%18446744073709551616)%18446744073709551616 = _
    rw [below_modulus small, below_modulus total]
  exact ⟨eq, Nat.le_trans (Nat.le_of_eq eq) tight⟩

theorem pack_exact {a b c d : UInt64}
    (ha : a.toNat ≤ 65535) (hb : b.toNat ≤ 65535) (hc : c.toNat ≤ 65535)
    (hd : d.toNat ≤ 65535) :
    (a + 65536*(b + 65536*(c + 65536*d))).toNat = pack a.toNat b.toNat c.toNat d.toNat := by
  have s := join_lane hc hd (by decide)
  have t := join_lane hb s.2 (by decide)
  have u := join_lane ha t.2 (by decide)
  rw [u.1, t.1, s.1]
  rfl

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

/-- Result 3 rejects an invalid lane or an oversized summand.
Result 2 rejects a syndrome mismatch. Result 1 is strict preference
for the two-path class. A tie goes to the rival, with result 0. -/
def vote (a b c d target p q rival : UInt64) : UInt64 :=
  if 65535 < a then 3 else if 65535 < b then 3 else
  if 65535 < c then 3 else if 65535 < d then 3 else
  if 9223372036854775807 < p then 3 else if 9223372036854775807 < q then 3 else
  let key := a + 65536*(b + 65536*(c + 65536*d))
  if key < target then 2 else if target < key then 2 else if rival < p+q then 1 else 0

theorem vote_code (a b c d target p q rival : UInt64) :
    vote a b c d target p q rival =
    (if 65535 < a then 3 else if 65535 < b then 3 else
     if 65535 < c then 3 else if 65535 < d then 3 else
     if 9223372036854775807 < p then 3 else if 9223372036854775807 < q then 3 else
     let key := a + 65536*(b + 65536*(c + 65536*d))
     if key < target then 2 else if target < key then 2 else if rival < p+q then 1 else 0) := rfl

def score (a b c d target p q rival : Nat) : Nat :=
  if 65535 < a then 3 else if 65535 < b then 3 else
  if 65535 < c then 3 else if 65535 < d then 3 else
  if 9223372036854775807 < p then 3 else if 9223372036854775807 < q then 3 else
  if pack a b c d = target then (if rival < p+q then 1 else 0) else 2

/-- All input words, including malformed lanes and the two boundary masses. -/
theorem vote_exact (a b c d target p q rival : UInt64) :
    (vote a b c d target p q rival).toNat =
    score a.toNat b.toNat c.toNat d.toNat target.toNat p.toNat q.toNat rival.toNat := by
  rw [vote_code]
  dsimp only [score]
  rw [read_branch, read_branch, read_branch, read_branch, read_branch, read_branch,
      read_branch, read_branch, read_branch]
  rw [show (65535 : UInt64).toNat = 65535 from rfl,
      show (9223372036854775807 : UInt64).toNat = 9223372036854775807 from rfl]
  split
  next => rfl
  next ha =>
    split
    next => rfl
    next hb =>
      split
      next => rfl
      next hc =>
        split
        next => rfl
        next hd =>
          split
          next => rfl
          next hp =>
            split
            next => rfl
            next hq =>
              have fit : p.toNat + q.toNat < 18446744073709551616 :=
                Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_not_lt hp) (Nat.le_of_not_lt hq)) (by decide)
              have add : (p+q).toNat = p.toNat + q.toNat := below_modulus fit
              rw [pack_exact (Nat.le_of_not_lt ha) (Nat.le_of_not_lt hb)
                  (Nat.le_of_not_lt hc) (Nat.le_of_not_lt hd), add]
              split
              next e => rw [take_right (Nat.ne_of_lt e)]; rfl
              next e =>
                split
                next f => rw [take_right (Nat.ne_of_gt f)]; rfl
                next f =>
                  rw [take_left (Nat.le_antisymm (Nat.le_of_not_lt f) (Nat.le_of_not_lt e))]
                  split <;> rfl

end CosetMemory


namespace CosetMemory
universe u v w

theorem lane_strict {a x y b : Nat} (ha : a < 65536) (h : x < y) :
    a + 65536*x < b + 65536*y := by
  have lift : a + 65536*x < 65536*(x+1) := by
    rw [Nat.mul_succ, Nat.add_comm a]
    exact Nat.add_lt_add_left ha _
  exact Nat.lt_of_lt_of_le lift
    (Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 65536) h) (Nat.le_add_left _ _))

theorem equal_base {x y : Nat} (c : Nat) (eq : x+c = y+c) : x = y := by
  induction c with
  | zero => exact eq
  | succ c ih => exact ih (Nat.succ.inj eq)

theorem split_lane {a b x y : Nat} (ha : a < 65536) (hb : b < 65536)
    (eq : a + 65536*x = b + 65536*y) : a = b ∧ x = y := by
  have le : x ≤ y := Nat.le_of_not_lt (fun e => Nat.ne_of_lt (lane_strict hb e) eq.symm)
  have ge : y ≤ x := Nat.le_of_not_lt (fun e => Nat.ne_of_lt (lane_strict ha e) eq)
  have last := Nat.le_antisymm le ge
  rw [last] at eq
  exact ⟨equal_base _ eq, last⟩

/-- Within the checked box a successful key comparison recovers every lane. -/
theorem pack_injective {a b c d x y z t : Nat}
    (ha : a < 65536) (hb : b < 65536) (hc : c < 65536)
    (hx : x < 65536) (hy : y < 65536) (hz : z < 65536)
    (eq : pack a b c d = pack x y z t) :
    a = x ∧ b = y ∧ c = z ∧ d = t := by
  have u := split_lane ha hx eq
  have v := split_lane hb hy u.2
  exact ⟨u.1, v.1, split_lane hc hz v.2⟩

theorem digit (b : Bool) : (if b then (1 : UInt64) else 0).toNat = b.toNat := by
  cases b <;> rfl

theorem bit_fits (b : Bool) : ¬ 65535 < b.toNat :=
  Nat.not_lt_of_ge (Nat.le_trans (Bool.toNat_le b) (by decide))

theorem certified_score (a b c d : Bool) {p q r : Nat} (bound : p ≤ 9223372036854775807)
    (order : q ≤ p) (win : r < p+q) :
    score a.toNat b.toNat c.toNat d.toNat
      (pack a.toNat b.toNat c.toNat d.toNat) p q r = 1 := by
  unfold score
  rw [take_right (bit_fits a), take_right (bit_fits b), take_right (bit_fits c),
      take_right (bit_fits d), take_right (Nat.not_lt_of_ge bound),
      take_right (Nat.not_lt_of_ge (Nat.le_trans order bound)), take_left (Eq.refl (pack a.toNat b.toNat c.toNat d.toNat)), take_left win]

/-- Every time and every neutral history. The detector key is set at time
zero. Both summands are certified by a single bound on the leading path. -/
theorem live_vote {I : Type u} {J : Type v} {K : Type w}
    {h : (I → Bool) → J → Bool} {l : (I → Bool) → K → Bool}
    (hl : Linear h) (ll : Linear l) (x : I → Bool) (step : Nat → I → Bool)
    (silent : ∀ i, Null h (step i)) (neutral : ∀ i, Null l (step i))
    (n : Nat) (j : I) (diff : evolve x step n j ≠ x j)
    (mass : (I → Bool) → Nat) (gap : Nat) (pos : 0 < gap)
    (closes : gap < mass (evolve x step n)) (order : mass (evolve x step n) ≤ mass x)
    (bound : mass x ≤ 9223372036854775807)
    (a b c d : J) (target p q rival : UInt64)
    (key : target.toNat = pack (h x a).toNat (h x b).toNat (h x c).toNat (h x d).toNat)
    (px : p.toNat = mass x) (qy : q.toNat = mass (evolve x step n))
    (total : rival.toNat = mass x + gap) :
    Advantage h l x (evolve x step n) mass (mass x + gap) ∧
    (vote (if h (evolve x step n) a then 1 else 0)
          (if h (evolve x step n) b then 1 else 0)
          (if h (evolve x step n) c then 1 else 0)
          (if h (evolve x step n) d then 1 else 0) target p q rival).toNat = 1 := by
  have adv := aggregate hl ll x step silent neutral n j diff mass gap pos closes order
  refine ⟨adv, ?_⟩
  rw [vote_exact, digit, digit, digit, digit, adv.1 a, adv.1 b, adv.1 c, adv.1 d, key, px, qy, total]
  exact certified_score _ _ _ _ bound order adv.2.2.2.2.2

end CosetMemory


namespace CosetMemory

/-- Each column supplies two integer numerators with the same denominator.
A product over the first n columns is a joint mass in the common unit. -/
def joint (weight : Nat → Bool → Nat) (path : Nat → Bool) : Nat → Nat
  | 0 => 1
  | n+1 => weight n (path n) * joint weight path n

def keep (active : Nat → Bool) (weight : Nat → Bool → Nat) (i : Nat) (bit : Bool) :=
  if active i then weight i bit else 1

theorem regroup (a b c : Nat) : (a*b)*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ b, Nat.mul_add, ih]

theorem reorder (a b c d : Nat) : (a*b)*(c*d) = (a*c)*(b*d) := by
  rw [regroup a, regroup a c, ← regroup b, Nat.mul_comm b c, regroup c]

theorem joint_pos (w : Nat → Bool → Nat) (pos : ∀ i b, 0 < w i b)
    (x : Nat → Bool) (n : Nat) : 0 < joint w x n := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ i ih => exact Nat.mul_pos (pos i (x i)) ih

theorem joint_cell (active a b : Bool) (w : Bool → Nat) (same : active = false → a = b) :
    w a = (if !active then w b else 1) * (if active then w a else 1) := by
  cases active with
  | false =>
    rw [same rfl]
    exact (Nat.mul_one _).symm
  | true => exact (Nat.one_mul _).symm

theorem split_joint (active : Nat → Bool) (w : Nat → Bool → Nat)
    (x ref : Nat → Bool) (n : Nat) (same : ∀ i, i < n → active i = false → x i = ref i) :
    joint w x n = joint (keep (fun i => !(active i)) w) ref n * joint (keep active w) x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [joint, joint, joint, reorder, ih (fun i hi => same i (Nat.lt_succ_of_lt hi))]
    have h : w n (x n) =
        keep (fun i => !(active i)) w n (ref n) * keep active w n (x n) := by
      exact joint_cell (active n) (x n) (ref n) (w n) (same n (Nat.lt_succ_self n))
    exact congrArg (fun z => z * _) h

theorem cancel_positive {c x y : Nat} (pos : 0 < c) : c*x < c*y ↔ x < y := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge (fun ge => Nat.not_le_of_gt h (Nat.mul_le_mul (Nat.le_refl _) ge))
  · intro h
    exact Nat.mul_lt_mul_of_pos_left h pos

/-- Exact odds test for two competing classes of two paths each.
Factors outside a region containing all differences cancel even when
the two members of a class carry unequal mass. No logarithm is rounded. -/
theorem odds_iff (active : Nat → Bool) (w : Nat → Bool → Nat) (pos : ∀ i b, 0 < w i b)
    (x y z t : Nat → Bool) (n : Nat)
    (same : ∀ i, i < n → active i = false → y i = x i ∧ z i = x i ∧ t i = x i) :
    joint w x n + joint w y n < joint w z n + joint w t n ↔
    joint (keep active w) x n + joint (keep active w) y n <
    joint (keep active w) z n + joint (keep active w) t n := by
  have hp : ∀ i b, 0 < keep (fun j => !(active j)) w i b := by
    intro i b
    unfold keep
    split
    next => exact pos i b
    next => exact Nat.zero_lt_succ _
  rw [split_joint active w x x n (fun _ _ _ => rfl),
      split_joint active w y x n (fun i h e => (same i h e).1),
      split_joint active w z x n (fun i h e => (same i h e).2.1),
      split_joint active w t x n (fun i h e => (same i h e).2.2),
      ← Nat.mul_add, ← Nat.mul_add]
  exact cancel_positive (joint_pos _ hp x n)

end CosetMemory


namespace CosetMemory
universe u v

/-- With extra information identifying the pair, one can attain its
overlap. The first outcome wins ties. -/
theorem sharp_pair {a b : Bool} (diff : a ≠ b) (p q : Nat) :
    let guess := if p < q then b else a
    penalty guess a p + penalty guess b q = overlap p q := by
  dsimp only [overlap]
  split
  next =>
    unfold penalty
    rw [take_right (Ne.symm diff), take_left (Eq.refl b)]
    rfl
  next =>
    unfold penalty
    rw [take_left (Eq.refl a), take_right diff, Nat.zero_add]

def tally (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => tally f i + f i

/-- A bound for an entire list of hidden pairs under independent
integer likelihoods. For a probability bound use disjoint pairs, then
divide the tally by the common denominator. Each pair can be witnessed
by a different observed logical coordinate. -/
theorem weighted_floor {J : Type u} {K : Type v}
    {h : (Nat → Bool) → J → Bool} {l : (Nat → Bool) → K → Bool}
    (hl : Linear h) (ll : Linear l) (w : Nat → Bool → Nat) (m : Nat)
    (x y : Nat → Nat → Bool) (k : Nat → K) (n : Nat)
    (zero : ∀ i, i < n → Null h (toggle (x i) (y i)))
    (flip : ∀ i, i < n → l (toggle (x i) (y i)) (k i) = true)
    (guess : (Nat → Bool) → K → Bool)
    (blind : ∀ a b, Same h a b → ∀ j, guess a j = guess b j) :
    tally (fun i => overlap (joint w (x i) m) (joint w (y i) m)) n ≤
    tally (fun i =>
      penalty (guess (x i) (k i)) (l (x i) (k i)) (joint w (x i) m) +
      penalty (guess (y i) (k i)) (l (y i) (k i)) (joint w (y i) m)) n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have prev := ih (fun i hi => zero i (Nat.lt_succ_of_lt hi))
      (fun i hi => flip i (Nat.lt_succ_of_lt hi))
    have step := hidden_pair_bound hl ll (x n) (y n) (zero n (Nat.lt_succ_self n))
      (k n) (flip n (Nat.lt_succ_self n)) (fun e => guess e (k n))
      (fun a b eq => blind a b eq (k n)) (joint w (x n) m) (joint w (y n) m)
    exact Nat.add_le_add prev step

end CosetMemory
