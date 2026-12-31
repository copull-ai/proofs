set_option genInjectivity false

/-
SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
Copyright (c) 2026 Natsuki Yamaguchi. "Copull"
https://copull.ai
https://github.com/copull-ai/proofs
Academic noncommercial evaluation. No patent license is granted.

Rank, height and marked places
The two-mark flag computes a greatest maximizer, including ties.
Three complementary marks of common degree d reduce to the doubled price 3d.
Loss of a single intersection condition already invalidates the pair estimate.
The optional construction by spaces of sections explains the sharp constant.
The numerical certificate uses only ranks and heights in a common unit.
-/

namespace Marked

/-- Additive comparisons shared by the ordered scalars and the integer budget. -/
class Amount (K : Type) extends Zero K, Add K, LE K where
  assoc (x y z : K) : x + y + z = x + (y + z)
  comm (x y : K) : x + y = y + x
  zeroAdd (x : K) : 0 + x = x
  refl (x : K) : x ≤ x
  chain {x y z : K} : x ≤ y → y ≤ z → x ≤ z
  antisymm {x y : K} : x ≤ y → y ≤ x → x = y
  total (x y : K) : x ≤ y ∨ y ≤ x
  translate (x y z : K) : x + z ≤ y + z ↔ x ≤ y

open Amount

section
variable {K : Type} [Amount K] {a b c d : K}

def twice (x : K) := x + x
def triple (x : K) := twice x + x

theorem addZero (x : K) : x + 0 = x :=
  (comm x 0).trans (zeroAdd x)

theorem shift (h : a ≤ b) (z : K) : a + z ≤ b + z :=
  (translate _ _ _).mpr h

theorem liftL (z : K) (h : a ≤ b) : z + a ≤ z + b := by
  rw [comm z, comm z]
  exact shift h z

theorem combine (h : a ≤ b) (k : c ≤ d) : a + c ≤ b + d :=
  chain (shift h c) (liftL b k)

theorem swap (x y z : K) : x + (y + z) = y + (x + z) := by
  rw [← assoc, comm x y, assoc]

theorem shuffle (w x y z : K) : w + x + (y + z) = w + y + (x + z) := by
  rw [assoc, swap x y, ← assoc]

end
end Marked

namespace Marked
open Amount

section
variable {K : Type} [Amount K] {a b c d : K}

theorem cancelL (h : c + a ≤ c + b) : a ≤ b := by
  rw [comm c, comm c] at h
  exact (translate _ _ _).mp h

theorem grow (h : 0 ≤ b) (x : K) : x ≤ x + b := by
  have t := liftL x h
  rw [addZero] at t
  exact t

theorem twiceAdd (x y : K) : twice (x+y) = twice x + twice y :=
  shuffle x y x y

theorem tripleAdd (x y : K) : triple (x+y) = triple x + triple y := by
  unfold triple
  rw [twiceAdd, shuffle]

theorem twiceMono (h : a ≤ b) : twice a ≤ twice b := combine h h

theorem tripleMono (h : a ≤ b) : triple a ≤ triple b :=
  combine (twiceMono h) h

theorem cancelTwice (h : twice a ≤ twice b) : a ≤ b := by
  cases total a b with
  | inl t => exact t
  | inr t => exact (translate _ _ b).mp (chain (liftL a t) h)

theorem cancelTriple (h : triple a ≤ triple b) : a ≤ b := by
  cases total a b with
  | inl t => exact t
  | inr t => exact cancelL (chain (shift (twiceMono t) a) h)

theorem cyclicSum (x y z : K) :
    (x+y) + (y+z) + (z+x) = twice (x+y+z) := by
  rw [assoc (x+y), comm y z, shuffle z y z x, comm y x,
      comm (z+z), ← assoc, twiceAdd]
  rfl

theorem threePairs (ab : a+b ≤ d) (bc : b+c ≤ d) (ca : c+a ≤ d) :
    twice (a+b+c) ≤ triple d := by
  rw [← cyclicSum]
  exact combine (combine ab bc) ca

/-- The nonnegative local increments and the total budget. -/
structure Costs (p z h base i j k : K) : Prop where
  baseFree : 0 ≤ base
  first : 0 ≤ i
  second : 0 ≤ j
  third : 0 ≤ k
  pairAB : p ≤ base + (i+j)
  pairBC : p ≤ base + (j+k)
  pairCA : p ≤ base + (k+i)
  budget : base + (i+j+k) ≤ h
  allSites : twice (triple p) ≤ twice (i+j+k) + triple z

def Bounds (p z h : K) := p ≤ h ∧ twice (twice p) ≤ twice h + z

variable {p z h base i j k : K}

theorem Costs.floor (s : Costs p z h base i j k) : triple p ≤ base + twice h := by
  have t := combine (combine s.pairAB s.pairBC) s.pairCA
  rw [shuffle base (i+j), shuffle (base+base), cyclicSum,
    comm (base+base) base, assoc base (base+base)] at t
  have q := twiceMono s.budget
  rw [twiceAdd] at q
  exact chain t (liftL base q)

theorem Costs.project (s : Costs p z h base i j k) : Bounds p z h := by
  have nonneg : 0 ≤ i+j+k :=
    chain s.first (chain (grow s.second i) (grow s.third (i+j)))
  have bh := chain (grow nonneg base) s.budget
  have f := s.floor
  constructor
  · apply cancelTriple
    have t := chain f (shift bh (twice h))
    rw [comm h (twice h)] at t
    exact t
  · apply cancelTriple
    have t := combine (twiceMono f) s.allSites
    rw [twiceAdd, shuffle (twice base), ← twiceAdd base] at t
    have q := chain t (shift (twiceMono s.budget) _)
    have e (x : K) : triple (twice x) = twice (triple x) :=
      shuffle (twice x) (twice x) x x
    rw [e (twice p), e p, tripleAdd]
    change _ ≤ (twice (twice h) + twice h) + triple z
    rw [comm (twice (twice h)) (twice h), assoc (twice h)]
    exact q

end
end Marked

/-! ## Projection to nonnegative integers -/

namespace Marked

theorem removeTail {a b k : Nat} (h : a+k ≤ b+k) : a ≤ b := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (Nat.le_of_succ_le_succ h)

instance natCosts : Amount Nat where
  assoc := Nat.add_assoc
  comm := Nat.add_comm
  zeroAdd := Nat.zero_add
  refl := Nat.le_refl
  chain := Nat.le_trans
  antisymm := Nat.le_antisymm
  total := Nat.le_total
  translate := fun _ _ z => ⟨removeTail, fun h => Nat.add_le_add_right h z⟩

open Amount

theorem remainder {a b : Nat} (h : a ≤ b) : ∃ t, b = a+t := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨t+1, congrArg Nat.succ ht⟩

def OptimalBudget (p z h : Nat) :=
  ∃ base i j k, Costs p z h base i j k ∧ (base = 0 ∨ base + twice h = triple p)

theorem freeBudget {p z h i j : Nat} (hz : p ≤ z) (pair : p = i+j)
    (wide : p ≤ twice j) (fits : i+j+j ≤ h) : OptimalBudget p z h := by
  have t : triple p ≤ twice (i+j+j) := by
    rw [twiceAdd, ← pair]
    exact liftL _ wide
  refine ⟨0, i, j, j, ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    ?_, ?_, ?_, ?_, combine t (tripleMono hz)⟩, Or.inl rfl⟩
  · rw [zeroAdd, ← pair]
    exact refl _
  · rw [zeroAdd]
    exact wide
  · rw [zeroAdd, comm j i, ← pair]
    exact refl _
  · rw [zeroAdd]
    exact fits

theorem tightBudget {p z l : Nat} (small : twice l ≤ p)
    (bound : twice (twice p) ≤ twice (p+l) + z) : OptimalBudget p z (p+l) := by
  obtain ⟨base, e⟩ := remainder small
  have paid : base + (l+l) = p := (comm _ _).trans e.symm
  have q : p ≤ base + (l+l) := paid.symm ▸ refl p
  have all : twice p ≤ twice l + z := by
    rw [twiceAdd, assoc] at bound
    exact cancelL bound
  have t := tripleMono all
  rw [tripleAdd] at t
  have exchange (x : Nat) : triple (twice x) = twice (triple x) :=
    shuffle (twice x) (twice x) x x
  rw [exchange, exchange] at t
  refine ⟨base, l, l, l, ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    q, q, q, ?_, t⟩, Or.inr ?_⟩
  · rw [← assoc base, paid]
    exact refl _
  · rw [twiceAdd, swap]
    change twice p + (base + (l+l)) = _
    rw [paid]
    rfl

/-- Elimination over the integers, with a least possible base included. -/
theorem budget_iff {p z h : Nat} (hz : p ≤ z) :
    Bounds p z h ↔ OptimalBudget p z h := by
  constructor
  · intro test
    obtain ⟨l, rfl⟩ := remainder test.1
    cases total (twice l) p with
    | inl t => exact tightBudget t test.2
    | inr t =>
      cases total l p with
      | inl lp =>
        obtain ⟨i, hi⟩ := remainder lp
        have pair := hi.trans (comm _ _)
        exact freeBudget hz pair t (by rw [← pair]; exact refl _)
      | inr pl =>
        apply freeBudget (i := 0) (j := p) hz (zeroAdd p).symm (Nat.le_add_right p p)
        rw [zeroAdd]
        exact liftL p pl
  · rintro ⟨_, _, _, _, cost, _⟩
    exact cost.project

theorem exact_projection {p z h : Nat} (hz : p ≤ z) :
    (∃ base i j k, Costs p z h base i j k) ↔ Bounds p z h := by
  constructor
  · rintro ⟨_, _, _, _, s⟩
    exact s.project
  · intro test
    obtain ⟨b, i, j, k, s, _⟩ := (budget_iff hz).mp test
    exact ⟨b, i, j, k, s⟩

end Marked

namespace Marked
open Amount

/-- Under strict gain the least base absorbs exactly the doubled gain. -/
theorem least_base {p z h : Nat} (hz : p ≤ z) (valid : Bounds p z h) :
    ∃ b i j k, Costs p z h b i j k ∧
      (b = 0 ∨ b + twice h = triple p) ∧
      ∀ a x y w, Costs p z h a x y w → b ≤ a := by
  obtain ⟨b, i, j, k, c, hb⟩ := (budget_iff hz).mp valid
  refine ⟨b, i, j, k, c, hb, ?_⟩
  intro a x y w s
  cases hb with
  | inl e => rw [e]; exact Nat.zero_le _
  | inr e =>
    apply (translate _ _ (twice h)).mp
    rw [e]
    exact s.floor

/-- Only the constraint on the first two overlaps is omitted. -/
def Breach (x a b c : Nat) :=
  b+c ≤ x ∧ c+a ≤ x ∧ ¬ twice (a+b+c) ≤ triple x

theorem least_overlap :
    Breach 1 1 1 0 ∧
    ∀ x a b c, Breach x a b c → 1 ≤ x ∧ 1 ≤ a ∧ 1 ≤ b ∧ 0 ≤ c := by
  constructor
  · exact ⟨by decide, by decide, by decide⟩
  · rintro x a b c ⟨bc, ca, violation⟩
    have fail : ¬ a+b ≤ x := fun ab => violation (threePairs ab bc ca)
    have a1 : 0 < a := by
      cases a with
      | zero =>
        rw [Nat.zero_add] at fail
        exact False.elim (fail (Nat.le_trans (Nat.le_add_right b c) bc))
      | succ _ => exact Nat.zero_lt_succ _
    have b1 : 0 < b := by
      cases b with
      | zero => exact False.elim (fail (Nat.le_trans (Nat.le_add_left _ _) ca))
      | succ _ => exact Nat.zero_lt_succ _
    exact ⟨Nat.lt_of_lt_of_le a1 (Nat.le_trans (Nat.le_add_left _ _) ca), a1, b1, Nat.zero_le _⟩

end Marked

/-! ## Prices and the rank budget -/

namespace Marked

/-- Only order, addition and a positive bilinear product are used.
The comparison law resolves a tie at the upper end of a flag. -/
class Scale (K : Type) extends Amount K, Neg K, Mul K where
  opp (x : K) : x + -x = 0
  cut (x y : K) : x ≤ y ∨ ¬ x ≤ y
  mulComm (x y : K) : x*y = y*x
  distrib (x y z : K) : x*(y+z) = x*y + x*z
  positive {x y : K} : ¬ x ≤ 0 → ¬ y ≤ 0 → ¬ x*y ≤ 0

open Amount Scale

instance {K : Type} [Scale K] : Sub K := ⟨fun x y => x + -y⟩

section
variable {K : Type} [Scale K] {a b c d : K}

theorem flip (h : ¬ a ≤ b) : b ≤ a := (total a b).resolve_left h

theorem cancelSum (e : a+c = b+c) : a = b := by
  apply antisymm
  · exact (translate _ _ c).mp (e ▸ refl (a+c))
  · exact (translate _ _ c).mp (e ▸ refl (a+c))

theorem restore (x y : K) : (x-y)+y = x := by
  change x + -y + y = x
  rw [assoc, comm (-y), opp, addZero]

theorem subEq (h : a = b+c) : a-c = b :=
  cancelSum ((restore _ _).trans h)

theorem subSelf (x : K) : x-x = 0 := opp x

theorem subZero (x : K) : x-0 = x := subEq (addZero x).symm

theorem subAdd (x y z w : K) : (x-y)+(z-w) = (x+z)-(y+w) :=
  (subEq (by rw [shuffle, restore, restore])).symm

theorem subLe (x y z : K) : x-y ≤ z ↔ x ≤ z+y := by
  constructor
  · intro h
    have q := shift h y
    rw [restore] at q
    exact q
  · intro h
    apply (translate _ _ y).mp
    rw [restore]
    exact h

theorem leSub (x y z : K) : z ≤ x-y ↔ z+y ≤ x := by
  constructor
  · intro h
    have q := shift h y
    rw [restore] at q
    exact q
  · intro h
    apply (translate _ _ y).mp
    rw [restore]
    exact h

theorem diffOrder (x y : K) : x-y ≤ 0 ↔ x ≤ y := by
  have t := subLe x y 0
  rw [zeroAdd] at t
  exact t

theorem nonnegDiff (h : b ≤ a) : 0 ≤ a-b :=
  (leSub _ _ _).mpr (by rw [zeroAdd]; exact h)

theorem sumMul (x y z : K) : (x+y)*z = x*z + y*z := by
  rw [mulComm, distrib, mulComm z x, mulComm z y]

theorem mulZero (x : K) : x*0 = 0 := by
  apply cancelSum (c := x*0)
  rw [← distrib, zeroAdd, zeroAdd]

theorem zeroMul (x : K) : 0*x = 0 := (mulComm _ _).trans (mulZero x)

theorem mulDiff (x y z : K) : x*(y-z) = x*y-x*z :=
  (subEq (by rw [← distrib, restore])).symm

theorem diffMul (x y z : K) : (x-y)*z = x*z-y*z := by
  rw [mulComm, mulDiff, mulComm z x, mulComm z y]

theorem mulNonneg (x : 0 ≤ a) (y : 0 ≤ b) : 0 ≤ a*b := by
  cases cut a 0 with
  | inl h => rw [antisymm h x, zeroMul]; exact refl _
  | inr h =>
    cases cut b 0 with
    | inl j => rw [antisymm j y, mulZero]; exact refl _
    | inr j => exact flip (positive h j)

theorem scaleLe (x : 0 ≤ a) (y : b ≤ c) : a*b ≤ a*c := by
  have q := mulNonneg x (nonnegDiff y)
  rw [mulDiff] at q
  have t := (leSub _ _ _).mp q
  rw [zeroAdd] at t
  exact t

theorem twiceMul (x y : K) : twice x * y = twice (x*y) := sumMul x x y

theorem mulTwice (x y : K) : x * twice y = twice (x*y) := distrib x y y

theorem tripleMul (x y : K) : triple x * y = triple (x*y) := by
  unfold triple
  rw [sumMul, twiceMul]

theorem mulTriple (x y : K) : x * triple y = triple (x*y) := by
  unfold triple
  rw [distrib, mulTwice]

theorem twiceSub (x y : K) : twice (x-y) = twice x - twice y :=
  subAdd x y x y

end
end Marked

namespace Marked
open Amount Scale

section
variable {K : Type} [Scale K] {u v x y a b : K}

def pay (u x a : K) := u*x-a

theorem reprice (u v x a : K) :
    pay u x a + (v-u)*x = pay v x a := by
  unfold pay
  symm
  apply subEq
  rw [assoc, comm _ a, ← assoc, restore, ← sumMul, comm, restore]

theorem swing (u v x a y b : K) :
    pay v y b - pay v x a =
    (pay u y b - pay u x a) + (v-u)*(y-x) := by
  rw [mulDiff, subAdd, reprice, reprice]

theorem rising (uv : u ≤ v) (xy : x ≤ y) :
    pay u y b - pay u x a ≤ pay v y b - pay v x a := by
  rw [swing u v]
  exact grow (mulNonneg (nonnegDiff uv) (nonnegDiff xy)) _

theorem later (uv : u ≤ v) (xy : x ≤ y) (old : pay u x a ≤ pay u y b) :
    pay v x a ≤ pay v y b := by
  have t := chain (nonnegDiff old) (rising uv xy)
  have q := (leSub _ _ _).mp t
  rw [zeroAdd] at q
  exact q

theorem earlier (uv : u ≤ v) (xy : x ≤ y) (new : pay v y b ≤ pay v x a) :
    pay u y b ≤ pay u x a :=
  (diffOrder _ _).mp (chain (rising uv xy) ((diffOrder _ _).mpr new))

theorem crossing (old : pay u x a ≤ pay u y b) (new : pay v y b ≤ pay v x a) :
    (v-u)*(y-x) ≤ 0 := by
  have t := (diffOrder _ _).mpr new
  rw [swing u v, comm] at t
  exact chain (grow (nonnegDiff old) _) t

theorem strictOrder (uv : ¬ v ≤ u) (old : pay u x a ≤ pay u y b)
    (new : pay v y b ≤ pay v x a) : y ≤ x := by
  cases cut y x with
  | inl h => exact h
  | inr h =>
    exact False.elim (positive (fun t => uv ((diffOrder _ _).mp t))
      (fun t => h ((diffOrder _ _).mp t)) (crossing old new))

/-- The two maxima and a challenger at the second price. -/
theorem gain_window {w c : K} (old : pay u y b ≤ pay u x a)
    (new : pay v x a ≤ pay v y b) (challenger : pay v w c ≤ pay v y b) :
    let gain := pay v y b - pay v x a
    0 ≤ gain ∧ pay v w c - pay v x a ≤ gain ∧ gain ≤ (v-u)*(y-x) := by
  refine ⟨nonnegDiff new, shift challenger _, ?_⟩
  rw [swing u v]
  have t := shift ((diffOrder _ _).mpr old) ((v-u)*(y-x))
  rw [zeroAdd] at t
  exact t

/-- Each paid increment is measured in units of rank.
The charge is bounded by the change at each successive optimum. -/
theorem rank_budget (price rank fee spent : Nat → K)
    (time : ∀ i, ¬ price (i+1) ≤ price i)
    (best : ∀ i j, pay (price i) (rank j) (fee j) ≤ pay (price i) (rank i) (fee i))
    (cost : ∀ i, (price (i+1)-price i)*(spent (i+1)-spent i) ≤
      pay (price (i+1)) (rank (i+1)) (fee (i+1)) -
        pay (price (i+1)) (rank i) (fee i)) (t : Nat) :
    spent t - spent 0 ≤ rank t - rank 0 := by
  induction t with
  | zero => rw [subSelf, subSelf]; exact refl _
  | succ t ih =>
    have step := chain (cost t)
      (gain_window (best t (t+1)) (best (t+1) t) (best (t+1) t)).2.2
    have le : spent (t+1) - spent t ≤ rank (t+1) - rank t := by
      cases cut (spent (t+1) - spent t) (rank (t+1) - rank t) with
      | inl p => exact p
      | inr p =>
        have bad := positive (fun h => time t ((diffOrder _ _).mp h))
          (fun h => p ((diffOrder _ _).mp h))
        rw [mulDiff] at bad
        exact False.elim (bad ((diffOrder _ _).mpr step))
    have telescope (r : Nat → K) :
        (r (t+1) - r t) + (r t - r 0) = r (t+1) - r 0 := by
      symm
      apply subEq
      rw [assoc, restore, restore]
    have totalPaid := combine le ih
    rw [telescope spent, telescope rank] at totalPaid
    exact totalPaid

end
end Marked

/-! ## Layers, saturation and ideals -/

namespace Marked

/-- Order data for the comparison objects. Here ∩ and ∪ denote meet and join.
No general distributive law is required. -/
class Frame (L : Type) extends LE L, Inter L, Union L where
  floor : L
  roof : L
  selfLe (x : L) : x ≤ x
  trans {x y z : L} : x ≤ y → y ≤ z → x ≤ z
  unique {x y : L} : x ≤ y → y ≤ x → x = y
  least (x : L) : floor ≤ x
  greatest (x : L) : x ≤ roof
  left (x y : L) : x ∩ y ≤ x
  right (x y : L) : x ∩ y ≤ y
  below {x y z : L} : z ≤ x → z ≤ y → z ≤ x ∩ y
  west (x y : L) : x ≤ x ∪ y
  east (x y : L) : y ≤ x ∪ y
  above {x y z : L} : x ≤ z → y ≤ z → x ∪ y ≤ z

open Frame

section
variable {L : Type} [Frame L] {x y z w : L}

theorem meetLe (h : x ≤ y) : x ∩ y = x :=
  unique (left _ _) (below (selfLe _) h)

theorem meetGe (h : x ≤ y) : y ∩ x = x :=
  unique (right _ _) (below h (selfLe _))

theorem joinLe (h : x ≤ y) : x ∪ y = y :=
  unique (above h (selfLe _)) (east _ _)

theorem meetSwap (x y : L) : x ∩ y = y ∩ x :=
  unique (below (right _ _) (left _ _)) (below (right _ _) (left _ _))

theorem joinSwap (x y : L) : x ∪ y = y ∪ x :=
  unique (above (east _ _) (west _ _)) (above (east _ _) (west _ _))

theorem nest (x y z : L) : x ∩ y ∩ z = x ∩ (y ∩ z) :=
  unique (below (trans (left _ _) (left _ _))
      (below (trans (left _ _) (right _ _)) (right _ _)))
    (below (below (left _ _) (trans (right _ _) (left _ _)))
      (trans (right _ _) (right _ _)))

theorem merge (x y z : L) : x ∪ y ∪ z = x ∪ (y ∪ z) :=
  unique (above (above (west _ _) (trans (west _ _) (east _ _)))
      (trans (east _ _) (east _ _)))
    (above (trans (west _ _) (west _ _))
      (above (trans (east _ _) (west _ _)) (east _ _)))

theorem restrict (a : x ≤ y) (b : z ≤ w) : x ∩ z ≤ y ∩ w :=
  below (trans (left _ _) a) (trans (right _ _) b)

theorem meetCross (x y z w : L) : (x ∩ y) ∩ (z ∩ w) = (x ∩ z) ∩ (y ∩ w) := by
  rw [nest x y, ← nest y, meetSwap y z, nest z, ← nest]

/-- Separation on all restrictions is a sufficient test for the site laws. -/
def Separate (i j : L) := ∀ g, (g ∩ i) ∪ (g ∩ j) = g

theorem Separate.pair (a : Separate x z) (b : Separate y z) : Separate (x ∩ y) z := by
  intro g
  apply unique (above (left _ _) (left _ _))
  have h : g ∩ x ≤ (g ∩ (x ∩ y)) ∪ (g ∩ z) := by
    have t := above (west (g ∩ x ∩ y) (g ∩ z))
      (trans (restrict (left g x) (selfLe z)) (east _ _))
    rw [b, nest] at t
    exact t
  have t := above h (east _ _)
  rw [a] at t
  exact t

end
end Marked

namespace Marked
open Frame Amount

/-- Heights are antitone only along inclusions with identical saturation.
Comparable layers of equal rank have the same saturation. -/
structure Geometry (L K : Type) [Frame L] [Scale K] where
  rank : L → K
  height : L → K
  sat : L → L
  rankFloor : rank floor = 0
  heightFloor : height floor = 0
  heightRoof : height roof = 0
  nonneg (x : L) : 0 ≤ height x
  mono {x y : L} : x ≤ y → rank x ≤ rank y
  rankLaw (x y : L) : rank (x ∪ y) + rank (x ∩ y) = rank x + rank y
  heightLaw (x y : L) : height (x ∪ y) + height (x ∩ y) = height x + height y
  extend (x : L) : x ≤ sat x
  rankSat (x : L) : rank (sat x) = rank x
  satEq {x y : L} : x ≤ y → rank x = rank y → sat x = sat y
  anti {x y : L} : x ≤ y → sat x = sat y → height y ≤ height x
  tight {x y : L} : x ≤ y → rank x = rank y → height x = height y → x = y

namespace Geometry
variable {L K : Type} [Frame L] [Scale K] (m : Geometry L K)
  {x y z i j : L} {a b : K}

def Full (g : L) := m.rank g = m.rank roof

def Neutral (g : L) := m.height g = 0

def value (u : K) (g : L) := pay u (m.rank g) (m.height g)

theorem rankNonneg (x : L) : 0 ≤ m.rank x := by
  have t := m.mono (least x)
  rw [m.rankFloor] at t
  exact t

theorem heightLe (p : x ≤ y) (q : m.rank x = m.rank y) :
    m.height y ≤ m.height x := m.anti p (m.satEq p q)

theorem satId (x : L) : m.sat (m.sat x) = m.sat x :=
  (m.satEq (m.extend x) (m.rankSat x).symm).symm

theorem closed (h : m.Neutral x) : m.sat x = x := by
  have t := m.heightLe (m.extend x) (m.rankSat x).symm
  exact (m.tight (m.extend x) (m.rankSat x).symm
    (antisymm (by rw [show m.height x = 0 from h]; exact m.nonneg _) t)).symm

theorem neutralPair (p : m.Neutral x) (q : m.Neutral y) :
    m.Neutral (x ∩ y) ∧ m.Neutral (x ∪ y) := by
  unfold Neutral at *
  have e := m.heightLaw x y
  rw [p, q, zeroAdd] at e
  have t := grow (m.nonneg (x ∩ y)) (m.height (x ∪ y))
  rw [e] at t
  have u := grow (m.nonneg (x ∪ y)) (m.height (x ∩ y))
  rw [comm _ (m.height (x ∪ y)), e] at u
  exact ⟨antisymm u (m.nonneg _), antisymm t (m.nonneg _)⟩

theorem fullUp (p : m.Full x) (q : x ≤ y) : m.Full y := by
  have t := m.mono q
  rw [show m.rank x = m.rank roof from p] at t
  exact antisymm (m.mono (greatest y)) t

theorem fullMeet (p : m.Full y) (x : L) : m.rank (x ∩ y) = m.rank x := by
  have t := m.rankLaw x y
  have j := m.fullUp p (east x y)
  unfold Full at p j
  rw [j, p, comm] at t
  exact cancelSum t

theorem fullPair (p : m.Full x) (q : m.Full y) : m.Full (x ∩ y) :=
  (m.fullMeet q x).trans p

theorem satMeet (p : m.Full y) (x : L) : m.sat (x ∩ y) = m.sat x :=
  m.satEq (left _ _) (m.fullMeet p x)

/-- Independence is only needed on saturated layers. -/
def Independent (i j : L) := ∀ g, m.sat g = g → (g ∩ i) ∪ (g ∩ j) = g

theorem Independent.enlarge {m : Geometry L K} (h : m.Independent i j)
    (a : i ≤ x) (b : j ≤ y) : m.Independent x y := by
  intro g hg
  apply unique (above (left _ _) (left _ _))
  have p := above (trans (restrict (selfLe g) a) (west (g ∩ x) (g ∩ y)))
    (trans (restrict (selfLe g) b) (east _ _))
  rw [h g hg] at p
  exact p

theorem Independent.total {m : Geometry L K} (h : m.Independent x y) : x ∪ y = roof := by
  have t := h roof (m.closed m.heightRoof)
  rw [meetGe (greatest x), meetGe (greatest y)] at t
  exact t

theorem splitFee (sep : m.Independent i j) (x : L) (hx : m.sat x = x) :
    m.height x + m.height (x ∩ (i ∩ j)) =
      m.height (x ∩ i) + m.height (x ∩ j) := by
  have t := m.heightLaw (x ∩ i) (x ∩ j)
  rw [sep x hx, meetCross, meetLe (selfLe x)] at t
  exact t

/-- The ideal height formula is required only on saturated objects. -/
structure Ideal (i : L) (a : K) : Prop where
  full : m.Full i
  exactFee : ∀ x, m.sat x = x → m.height (x ∩ i) = m.height x + a*m.rank x

theorem trivialIdeal : m.Ideal roof 0 := by
  refine ⟨rfl, ?_⟩
  intro x _
  rw [meetLe (greatest _), zeroMul, addZero]

theorem idealPair (u : m.Ideal i a) (v : m.Ideal j b) (sep : m.Independent i j) :
    m.Ideal (i ∩ j) (a+b) := by
  refine ⟨m.fullPair u.full v.full, ?_⟩
  intro x hx
  have e := m.splitFee sep x hx
  rw [u.exactFee x hx, v.exactFee x hx, shuffle, ← sumMul, assoc,
    comm (m.height x) (m.height (x ∩ (i ∩ j))), comm (m.height x) (_ + _)] at e
  exact cancelSum e

/-- Independence is equivalent to the additive ideal law for the intersection.
This form can be checked using just the dimensions of evaluation images. -/
theorem ideal_pair_iff (u : m.Ideal i a) (v : m.Ideal j b) :
    m.Independent i j ↔ m.Ideal (i ∩ j) (a+b) := by
  refine ⟨m.idealPair u v, ?_⟩
  intro pair x hx
  have law := m.heightLaw (x ∩ i) (x ∩ j)
  rw [meetCross, meetLe (selfLe x), pair.exactFee x hx, u.exactFee x hx, v.exactFee x hx,
    shuffle (m.height x) (a*m.rank x), ← sumMul, assoc (m.height x)] at law
  have le := above (left x i) (left x j)
  apply m.tight le _ (cancelSum law)
  apply antisymm (m.mono le)
  have lower := m.mono (west (x ∩ i) (x ∩ j))
  rw [m.fullMeet u.full] at lower
  exact lower

/-- Inclusion in the saturation keeps the extra rank payment visible. -/
theorem idealFloor (u : m.Ideal i a) (x : L) :
    m.height (m.sat x) + a*m.rank x ≤ m.height (x ∩ i) := by
  have t := m.heightLe (restrict (m.extend x) (selfLe i))
    (by rw [m.fullMeet u.full, m.fullMeet u.full, m.rankSat])
  rw [u.exactFee _ (m.satId x), m.rankSat] at t
  exact t

theorem joinFee (u : m.Ideal i a) (n : m.Neutral z) :
    m.height (z ∪ i) + a*m.rank z = m.height i := by
  have t := m.heightLaw z i
  rw [u.exactFee z (m.closed n), show m.height z = 0 from n, zeroAdd, zeroAdd] at t
  exact t

end Geometry
end Marked

namespace Marked.Geometry
open Frame Amount Scale

variable {L K : Type} [Frame L] [Scale K] (m : Geometry L K)
  {x y z i j g n : L} {a b : K}

theorem valueLaw (u : K) (x y : L) :
    m.value u (x ∪ y) + m.value u (x ∩ y) = m.value u x + m.value u y := by
  unfold value pay
  rw [subAdd, ← distrib, m.rankLaw, m.heightLaw, distrib, ← subAdd]

theorem fullFee (u : m.Ideal i a) : m.height i = a*m.rank roof := by
  have t := u.exactFee roof (m.closed m.heightRoof)
  rw [meetGe (greatest i), m.heightRoof, zeroAdd] at t
  exact t

/-- Adding the ideal and intersecting with it controls every layer under n. -/
theorem idealEstimate (u : m.Ideal i a) (ip : i ≤ n) (gp : g ≤ n) :
    m.height n + (m.height (m.sat g) + a*m.rank g) ≤ m.height g + m.height i := by
  have both := above gp ip
  have f := m.fullUp u.full (east g i)
  have e : m.rank (g ∪ i) = m.rank n :=
    Eq.trans f (Eq.symm (m.fullUp u.full ip))
  rw [← m.heightLaw]
  exact combine (m.heightLe both e) (m.idealFloor u g)

theorem barrier (u : m.Ideal i a) (ip : i ≤ n) (gp : g ≤ n)
    (neutral : m.Neutral z) (bill : m.height n + a*m.rank z = m.height i) :
    m.value a g ≤ m.value a z := by
  have q := m.idealEstimate u ip gp
  have t := liftL (m.height n) (shift (m.nonneg (m.sat g)) (a*m.rank g))
  rw [zeroAdd] at t
  have r := chain t q
  rw [← bill, swap] at r
  unfold value pay
  rw [show m.height z = 0 from neutral, subZero]
  exact (subLe _ _ _).mpr (by rw [comm]; exact cancelL r)

theorem onMark (u : m.Ideal i a) (p : m.Neutral x) (q : m.Neutral z) :
    m.height (x ∩ (z ∪ i)) = a*(m.rank x - m.rank (x ∩ z)) := by
  have t := m.heightLaw x (z ∪ i)
  rw [← merge, show m.height x = 0 from p, zeroAdd] at t
  have e := m.joinFee u q
  rw [← t, assoc, ← m.joinFee u (m.neutralPair p q).2] at e
  have f := cancelSum ((comm _ _).trans (e.trans (comm _ _)))
  have rank : m.rank (x ∪ z) = (m.rank x - m.rank (x ∩ z)) + m.rank z := by
    apply cancelSum (c := m.rank (x ∩ z))
    rw [m.rankLaw, assoc, comm (m.rank z), ← assoc, restore]
  rw [rank, distrib] at f
  exact cancelSum f

theorem onPair (u : m.Ideal i a) (v : m.Ideal j b) (sep : m.Independent i j)
    (p : m.Neutral z) (q : m.Neutral x) (r : m.Neutral y) :
    m.height (z ∩ ((x ∪ i) ∩ (y ∪ j))) =
      a*(m.rank z - m.rank (z ∩ x)) + b*(m.rank z - m.rank (z ∩ y)) := by
  have t := m.splitFee (sep.enlarge (east x i) (east y j)) z (m.closed p)
  rw [show m.height z = 0 from p, zeroAdd, m.onMark u p q, m.onMark v p r] at t
  exact t

theorem bothFee (u : m.Ideal i a) (v : m.Ideal j b) (sep : m.Independent i j)
    (p : m.Neutral z) :
    m.height ((z ∪ i) ∩ (z ∪ j)) + (a+b)*m.rank z = m.height (i ∩ j) := by
  have t := m.heightLaw (z ∪ i) (z ∪ j)
  have q := m.heightLaw i j
  rw [(sep.enlarge (east z i) (east z j)).total, m.heightRoof, zeroAdd] at t
  rw [sep.total, m.heightRoof, zeroAdd] at q
  rw [t, q, sumMul, shuffle, m.joinFee u p, m.joinFee v p]

theorem markedFull (u : m.Ideal i a) (v : m.Ideal j b) (x y : L) :
    m.Full ((x ∪ i) ∩ (y ∪ j)) :=
  m.fullPair (m.fullUp u.full (east _ _)) (m.fullUp v.full (east _ _))

end Marked.Geometry

/-! ## Four links, in order of increasing price -/

namespace Marked.Geometry
open Frame Amount Scale

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {x y z g n i s : L} {a u : K}

/-- A price controls all layers of this interval and is attained by its ends. -/
structure Link (m : Geometry L K) (x y : L) (a : K) : Prop where
  incl : x ≤ y
  charge : ∀ g, g ≤ y → m.value a g ≤ m.value a (g ∩ x)
  exactPrice : m.value a y = m.value a x

/-- A maximum including the rank condition that resolves ties. -/
structure Peak (m : Geometry L K) (u : K) (n x : L) : Prop where
  member : x ≤ n
  wins : ∀ g, g ≤ n → m.value u g ≤ m.value u x
  last : ∀ g, g ≤ n → m.value u x ≤ m.value u g → m.rank g ≤ m.rank x

/-- A greatest maximizing layer. -/
structure Step (m : Geometry L K) (u : K) (n s : L) : Prop where
  member : s ≤ n
  wins : ∀ g, g ≤ n → m.value u g ≤ m.value u s
  last : ∀ g, g ≤ n → m.value u s ≤ m.value u g → g ≤ s

theorem Peak.core (p : m.Peak u n x) (t : m.Step u n s) : m.sat s = m.sat x := by
  have xs := t.last _ p.member (p.wins _ t.member)
  exact (m.satEq xs (antisymm (m.mono xs) (p.last _ t.member (t.wins _ p.member)))).symm

theorem Link.buy (link : m.Link x y a) (low : a ≤ u) (h : m.Peak u x x) :
    m.Peak u y y := by
  refine ⟨selfLe _, ?_, fun _ ge _ => m.mono ge⟩
  intro g ge
  have j := above ge link.incl
  have q := link.charge _ j
  rw [meetGe (east g x), ← link.exactPrice] at q
  have t : m.value u (g ∪ x) ≤ m.value u y := later low (m.mono j) q
  have both := combine t (h.wins (g ∩ x) (right _ _))
  rw [m.valueLaw] at both
  exact (translate _ _ _).mp both

theorem Link.skip (link : m.Link x y a) (high : ¬ a ≤ u) (h : m.Peak u x s) :
    m.Peak u y s := by
  refine ⟨trans h.member link.incl, ?_, ?_⟩
  · intro g ge
    exact chain (earlier (flip high) (m.mono (left _ _)) (link.charge g ge))
      (h.wins _ (right _ _))
  · intro g ge win
    have old := chain (h.wins (g ∩ x) (right _ _)) win
    have bound := strictOrder high old (link.charge g ge)
    have tied := chain win (earlier (flip high) (m.mono (left _ _)) (link.charge g ge))
    exact chain bound (h.last _ (right _ _) tied)

theorem origin (m : Geometry L K) (u : K) : m.Peak u floor floor := by
  refine ⟨selfLe _, ?_, fun _ e _ => m.mono e⟩
  intro g ge
  rw [unique ge (least _)]
  exact refl _

theorem freeLink (q : m.Neutral x) : m.Link floor x 0 := by
  have eq (y : L) (p : m.Neutral y) : m.value 0 y = 0 := by
    unfold value pay
    rw [zeroMul, show m.height y = 0 from p, subSelf]
  refine ⟨least _, ?_, (eq _ q).trans (eq _ m.heightFloor).symm⟩
  intro g _
  rw [meetGe (least g), eq _ m.heightFloor]
  apply (diffOrder _ _).mpr
  rw [zeroMul]
  exact m.nonneg g

theorem pricedLink (u : m.Ideal i a) (nZ : m.Neutral z)
    (ip : i ≤ n) (zp : z ≤ n) (yp : y ≤ n)
    (bill : m.height n + a*m.rank z = m.height i)
    (cutAt : y ∩ z = x) (paid : m.value a y = m.value a x) :
    m.Link x y a := by
  refine ⟨cutAt ▸ left y z, ?_, paid⟩
  intro g ge
  have h := m.barrier u ip (above (trans ge yp) zp) nZ bill
  have t := shift h (m.value a (g ∩ z))
  rw [m.valueLaw, comm (m.value a z)] at t
  rw [← cutAt, ← nest, meetLe ge]
  exact (translate _ _ _).mp t

end Marked.Geometry

namespace Marked
open Frame Amount Scale

theorem telescope {K : Type} [Scale K] (x y z : K) :
    (x-y)+(y-z) = x-z := by
  symm
  apply subEq
  rw [assoc, restore, restore]

namespace Geometry
variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {x y i j : L} {a b : K}

theorem evenPrice (paid : m.height y = a*(m.rank y - m.rank x) + m.height x) :
    m.value a y = m.value a x := by
  unfold value pay
  apply subEq
  rw [paid, mulDiff, comm _ (m.height x), ← assoc, restore, comm, restore]

structure Pair (m : Geometry L K) (x y i j : L) (a b : K) : Prop where
  first : m.Neutral x
  second : m.Neutral y
  firstIdeal : m.Ideal i a
  secondIdeal : m.Ideal j b
  apart : m.Independent i j

theorem Pair.full (p : m.Pair x y i j a b) : m.Full ((x ∪ i) ∩ (y ∪ j)) :=
  m.markedFull p.firstIdeal p.secondIdeal x y

theorem Pair.fee (p : m.Pair x y i j a b) {z : L} (hz : m.Neutral z) :
    m.height (z ∩ ((x ∪ i) ∩ (y ∪ j))) =
      a*(m.rank z - m.rank (z ∩ x)) + b*(m.rank z - m.rank (z ∩ y)) :=
  m.onPair p.firstIdeal p.secondIdeal p.apart hz p.first p.second

theorem Pair.leftFee (p : m.Pair x y i j a b) :
    m.height (x ∩ ((x ∪ i) ∩ (y ∪ j))) = b*(m.rank x - m.rank (x ∩ y)) := by
  rw [p.fee p.first, meetLe (selfLe x), subSelf, mulZero, zeroAdd]

theorem Pair.joinFee (p : m.Pair x y i j a b) :
    m.height ((x ∪ y) ∩ ((x ∪ i) ∩ (y ∪ j))) =
      a*(m.rank (x ∪ y) - m.rank x) + b*(m.rank (x ∪ y) - m.rank y) := by
  rw [p.fee (m.neutralPair p.first p.second).2, meetGe (west x y), meetGe (east x y)]

theorem Pair.wholeFee (p : m.Pair x y i j a b) :
    m.height ((x ∪ i) ∩ (y ∪ j)) =
      a*(m.rank roof - m.rank x) + b*(m.rank roof - m.rank y) := by
  have t := p.fee (z := roof) m.heightRoof
  rw [meetGe (greatest _), meetGe (greatest _), meetGe (greatest _)] at t
  exact t

theorem Pair.secondLink (p : m.Pair x y i j a b) :
    m.Link (x ∩ y) (x ∩ ((x ∪ i) ∩ (y ∪ j))) b := by
  apply pricedLink p.secondIdeal p.second (east y j) (west y j)
    (trans (right _ _) (right _ _)) (m.joinFee p.secondIdeal p.second)
  · rw [meetSwap x ((x ∪ i) ∩ (y ∪ j)), nest, meetGe (below (trans (left x y) (west x i)) (trans (right x y) (west y j)))]
  · apply evenPrice
    rw [m.fullMeet p.full, p.leftFee,
      show m.height (x ∩ y) = 0 from (m.neutralPair p.first p.second).1, addZero]

theorem Pair.thirdLink (p : m.Pair x y i j a b) :
    m.Link (x ∩ ((x ∪ i) ∩ (y ∪ j))) ((x ∪ y) ∩ ((x ∪ i) ∩ (y ∪ j))) a := by
  apply pricedLink p.firstIdeal p.first (east x i) (west x i)
    (trans (right _ _) (left _ _)) (m.joinFee p.firstIdeal p.first)
  · rw [meetSwap (x ∪ y), nest, meetGe (west x y), meetSwap]
  · have same : m.rank (x ∪ y) - m.rank y = m.rank x - m.rank (x ∩ y) := by
      apply subEq
      apply cancelSum (c := m.rank (x ∩ y))
      rw [m.rankLaw, assoc, comm (m.rank y), ← assoc, restore]
    apply evenPrice
    rw [m.fullMeet p.full, m.fullMeet p.full, p.joinFee, p.leftFee, same]

theorem Pair.fourthLink (p : m.Pair x y i j a b) :
    m.Link ((x ∪ y) ∩ ((x ∪ i) ∩ (y ∪ j))) ((x ∪ i) ∩ (y ∪ j)) (a+b) := by
  have n := (m.neutralPair p.first p.second).2
  have ij := m.idealPair p.firstIdeal p.secondIdeal p.apart
  have bill := m.bothFee p.firstIdeal p.secondIdeal p.apart n
  apply pricedLink ij n (restrict (east _ _) (east _ _)) (below (west _ _) (west _ _))
    (restrict (above (trans (west x y) (west _ _)) (east _ _))
      (above (trans (east x y) (west _ _)) (east _ _))) bill
  · exact meetSwap _ _
  · apply evenPrice
    rw [m.fullMeet p.full, show m.rank ((x ∪ i) ∩ (y ∪ j)) = m.rank roof from p.full,
        p.wholeFee, p.joinFee, sumMul, shuffle, ← distrib, ← distrib, telescope, telescope]

end Geometry
end Marked

namespace Marked.Geometry
open Frame Amount Scale

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {x y i j : L} {a b d : K}

/-- The last affordable point, including every tied layer. -/
def Flag (u a b : K) (x y w : L) :=
  (¬ 0 ≤ u ∧ w = floor) ∨
  (0 ≤ u ∧ ¬ b ≤ u ∧ w = x ∩ y) ∨
  (b ≤ u ∧ ¬ a ≤ u ∧ w = x) ∨
  (a ≤ u ∧ ¬ a+b ≤ u ∧ w = x ∪ y) ∨
  (a+b ≤ u ∧ w = roof)

/-- Each cut includes its lower endpoint. Consecutive cuts may coincide. -/
theorem Pair.pick (p : m.Pair x y i j a b) (b0 : 0 ≤ b) (ab : b ≤ a) (u : K) :
    let n := (x ∪ i) ∩ (y ∪ j)
    ∃ w, Flag u a b x y w ∧ m.Neutral w ∧ m.Peak u n (w ∩ n) := by
  intro n
  obtain ⟨nm, nj⟩ := m.neutralPair p.first p.second
  have one := freeLink nm
  have two := p.secondLink
  have three := p.thirdLink
  have four := p.fourthLink
  have start := origin m u
  have endPrice := grow b0 a
  cases cut 0 u with
  | inr h =>
    have h2 := fun t => h (chain b0 t)
    have h3 := fun t => h2 (chain ab t)
    have h4 := fun t => h3 (chain endPrice t)
    refine ⟨floor, Or.inl ⟨h, rfl⟩, m.heightFloor, ?_⟩
    rw [meetLe (least _)]
    exact four.skip h4 (three.skip h3 (two.skip h2 (one.skip h start)))
  | inl h =>
    have f := one.buy h start
    cases cut b u with
    | inr h2 =>
      have h3 := fun t => h2 (chain ab t)
      have h4 := fun t => h3 (chain endPrice t)
      refine ⟨x ∩ y, Or.inr (Or.inl ⟨h, h2, rfl⟩), nm, ?_⟩
      rw [meetLe (trans two.incl (trans three.incl four.incl))]
      exact four.skip h4 (three.skip h3 (two.skip h2 f))
    | inl h2 =>
      have g := two.buy h2 f
      cases cut a u with
      | inr h3 =>
        have h4 := fun t => h3 (chain endPrice t)
        exact ⟨x, Or.inr (Or.inr (Or.inl ⟨h2, h3, rfl⟩)), p.first,
          four.skip h4 (three.skip h3 g)⟩
      | inl h3 =>
        have r := three.buy h3 g
        cases cut (a+b) u with
        | inr h4 =>
          exact ⟨x ∪ y, Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h4, rfl⟩))), nj, four.skip h4 r⟩
        | inl h4 =>
          refine ⟨roof, Or.inr (Or.inr (Or.inr (Or.inr ⟨h4, rfl⟩))), m.heightRoof, ?_⟩
          rw [meetGe (greatest _)]
          exact four.buy h4 r

/-- The challenger g is arbitrary. The two marks are neutral. -/
theorem two_marks (p : m.Pair x y i j a b) (b0 : 0 ≤ b) (ab : b ≤ a) (u : K) :
    let n := (x ∪ i) ∩ (y ∪ j)
    ∃ w, Flag u a b x y w ∧ m.Neutral w ∧
      (∀ g, g ≤ n → m.value u g ≤ pay u (m.rank w)
        (a*(m.rank w - m.rank (w ∩ x)) + b*(m.rank w - m.rank (w ∩ y)))) ∧
      (∀ s, m.Step u n s → m.sat s = w) := by
  intro n
  obtain ⟨w, flag, nw, peak⟩ := p.pick b0 ab u
  refine ⟨w, flag, nw, ?_, ?_⟩
  · intro g ge
    have t := peak.wins g ge
    unfold value at t
    rw [p.fee nw, m.fullMeet p.full] at t
    exact t
  · intro s step
    exact (peak.core step).trans ((m.satMeet p.full w).trans (m.closed nw))

theorem one_mark (q : m.Neutral x) (t : m.Ideal i a) (a0 : 0 ≤ a) (u : K) :
    ∃ w, ((¬ 0 ≤ u ∧ w = floor) ∨ (0 ≤ u ∧ ¬ a ≤ u ∧ w = x) ∨
      (a ≤ u ∧ w = roof)) ∧ m.Neutral w ∧
      (∀ g, g ≤ x ∪ i → m.value u g ≤ pay u (m.rank w) (a*(m.rank w - m.rank (w ∩ x)))) ∧
      (∀ s, m.Step u (x ∪ i) s → m.sat s = w) := by
  have sep : m.Independent i roof := by
    intro g _
    rw [meetLe (greatest _), joinLe (left _ _)]
  have p : m.Pair x roof i roof a 0 := ⟨q, m.heightRoof, t, m.trivialIdeal, sep⟩
  obtain ⟨w, h, nw, win, step⟩ := two_marks p (refl _) a0 u
  rw [joinLe (selfLe roof), meetLe (greatest _), zeroMul, addZero] at win
  rw [joinLe (selfLe roof), meetLe (greatest _)] at step
  refine ⟨w, ?_, nw, win, step⟩
  unfold Flag at h
  rw [addZero] at h
  rcases h with z | ⟨yes, no, _⟩ | middle | ⟨yes, no, _⟩ | last
  · exact Or.inl z
  · exact False.elim (no yes)
  · exact Or.inr (Or.inl middle)
  · exact False.elim (no yes)
  · exact Or.inr (Or.inr last)

theorem Pair.priceFloor (p : m.Pair x y i j d d) (d0 : 0 ≤ d)
    (apart : m.rank (x ∩ y) = 0) {g : L} (h : g ≤ (x ∪ i) ∩ (y ∪ j)) :
    d*m.rank g ≤ m.height g := by
  have q := (p.thirdLink.buy (refl d) (p.secondLink.buy (refl d)
    ((freeLink (m.neutralPair p.first p.second).1).buy d0 (origin m d))))
  have t := earlier (grow d0 d) (m.mono (left _ _)) (p.fourthLink.charge g h)
  have f := chain t (q.wins _ (right _ _))
  rw [p.thirdLink.exactPrice, p.secondLink.exactPrice] at f
  unfold value pay at f
  rw [apart, mulZero, show m.height (x ∩ y) = 0 from (m.neutralPair p.first p.second).1, subSelf] at f
  exact (diffOrder _ _).mp f

end Marked.Geometry

/-! ## Attainment and the increments of the flag -/

namespace Marked.Geometry
open Frame Amount Scale

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {x y i j g n : L} {a b u : K}

theorem paidValue (m : Geometry L K) (u : K) (x y : L) :
    m.height x + u*(m.rank y - m.rank x) + m.value u x = u*m.rank y := by
  rw [assoc, comm _ (m.value u x), ← assoc]
  have payback : m.height x + m.value u x = u*m.rank x := by
    rw [comm]
    exact restore _ _
  rw [payback, mulDiff, comm, restore]

/-- A rank-maximal winner already contains every tied layer. -/
theorem Peak.step (p : m.Peak u n x) : m.Step u n x := by
  refine ⟨p.member, p.wins, ?_⟩
  intro g h win
  have top := above h p.member
  have equal : m.value u x ≤ m.value u (g ∪ x) := by
    apply (translate _ _ (m.value u (g ∩ x))).mp
    rw [m.valueLaw]
    exact combine win (p.wins _ (trans (left _ _) h))
  have rk := antisymm (m.mono (east g x)) (p.last _ top equal)
  have payEq := antisymm equal (p.wins _ top)
  have fees : m.height x = m.height (g ∪ x) := by
    apply cancelSum (c := m.value u x)
    have back : m.value u x + m.height x = u*m.rank x := restore _ _
    have endPaid : m.value u (g ∪ x) + m.height (g ∪ x) = u*m.rank (g ∪ x) := restore _ _
    rw [comm, comm (m.height (g ∪ x)), back, rk, payEq, endPaid]
  have ok := m.tight (east g x) rk fees
  exact trans (west g x) (ok ▸ selfLe x)

/-- Width, lower bound and exact full-layer price for one link. -/
theorem Link.band (p : m.Link x y a) (h : g ≤ y) :
    let change := m.rank g - m.rank (g ∩ x)
    0 ≤ change ∧ change ≤ m.rank y - m.rank x ∧
    m.height (g ∩ x) + a*change ≤ m.height g ∧
    m.height x + a*(m.rank y-m.rank x) = m.height y := by
  intro change
  refine ⟨nonnegDiff (m.mono (left _ _)), ?_, ?_, ?_⟩
  · have eq : change + m.rank x = m.rank (g ∪ x) := by
      apply cancelSum (c := m.rank (g ∩ x))
      rw [m.rankLaw, assoc, comm (m.rank x), ← assoc]
      exact congrArg (· + m.rank x) (restore _ _)
    apply (leSub _ _ _).mpr
    rw [eq]
    exact m.mono (above h p.incl)
  · apply (translate _ _ (m.value a (g ∩ x))).mp
    unfold change
    rw [m.paidValue, comm (m.height g)]
    exact (subLe _ _ _).mp (p.charge g h)
  · apply cancelSum (c := m.value a x)
    rw [m.paidValue, comm (m.height y), ← p.exactPrice]
    exact (restore _ _).symm

theorem Pair.filtration (p : m.Pair x y i j a b) :
    let n := (x ∪ i) ∩ (y ∪ j)
    m.Link floor (x ∩ y) 0 ∧ m.Link (x ∩ y) (x ∩ n) b ∧
    m.Link (x ∩ n) ((x ∪ y) ∩ n) a ∧ m.Link ((x ∪ y) ∩ n) n (a+b) :=
  ⟨freeLink (m.neutralPair p.first p.second).1, p.secondLink, p.thirdLink, p.fourthLink⟩

theorem Pair.greatest (p : m.Pair x y i j a b) (b0 : 0 ≤ b) (ab : b ≤ a) (u : K) :
    let n := (x ∪ i) ∩ (y ∪ j)
    ∃ w, Flag u a b x y w ∧ m.Neutral w ∧ m.Step u n (w ∩ n) ∧
      ∀ s, m.Step u n s → s = w ∩ n := by
  obtain ⟨w, flag, nw, peak⟩ := p.pick b0 ab u
  refine ⟨w, flag, nw, peak.step, ?_⟩
  intro s q
  exact unique (peak.step.last _ q.member (q.wins _ peak.member))
    (q.last _ peak.member (peak.wins _ q.member))

end Marked.Geometry

/-! ## Local costs for three complementary marks -/

namespace Marked.Geometry
open Frame Amount Scale

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {x y z i j : L} {d : K}

def extra (m : Geometry L K) (x i : L) := m.height (x ∩ i) - m.height x

theorem restoreFee (m : Geometry L K) (x i : L) :
    m.height x + m.extra x i = m.height (x ∩ i) := by
  rw [comm]
  exact restore _ _

theorem extraNonneg (h : m.Full i) (x : L) : 0 ≤ m.extra x i :=
  nonnegDiff (m.heightLe (left _ _) (m.fullMeet h x))

theorem extraAdd (m : Geometry L K) (s : m.Independent i j) (x : L) (hx : m.sat x = x) :
    m.extra x (i ∩ j) = m.extra x i + m.extra x j := by
  apply cancelSum (c := m.height x)
  rw [comm, m.restoreFee, comm _ (m.height x), ← assoc, m.restoreFee]
  apply cancelSum (c := m.height x)
  rw [comm, m.splitFee s x hx, assoc, comm _ (m.height x), m.restoreFee]

theorem disjointRank (m : Geometry L K) (p : m.rank (x ∩ y) = 0) (z : L) :
    m.rank (z ∩ x) + m.rank (z ∩ y) ≤ m.rank z := by
  have t := m.rankLaw (z ∩ x) (z ∩ y)
  have f : m.rank (z ∩ (x ∩ y)) = 0 :=
    antisymm (chain (m.mono (right _ _)) (p ▸ refl _)) (m.rankNonneg _)
  rw [meetCross, meetLe (selfLe z), f, addZero] at t
  rw [← t]
  exact m.mono (above (left _ _) (left _ _))

/-- The joint restriction is explicit. The three pairwise identities
on all layers imply the required four identities on saturated layers. -/
structure Sites (m : Geometry L K) (i j k : L) : Prop where
  ij : m.Independent i j
  jk : m.Independent j k
  ki : m.Independent k i
  joint : m.Independent (i ∩ j) k

theorem sites_of_separation (m : Geometry L K) {k : L}
    (a : Separate i j) (b : Separate j k) (c : Separate k i) : m.Sites i j k :=
  ⟨fun g _ => a g, fun g _ => b g, fun g _ => c g,
    fun g _ => Separate.pair (fun w => (joinSwap _ _).trans (c w)) b g⟩

theorem sites_iff (m : Geometry L K) {k : L} {a b e : K}
    (u : m.Ideal i a) (v : m.Ideal j b) (w : m.Ideal k e) :
    m.Sites i j k ↔ m.Ideal (i ∩ j) (a+b) ∧ m.Ideal (j ∩ k) (b+e) ∧
      m.Ideal (k ∩ i) (e+a) ∧ m.Ideal (i ∩ j ∩ k) (a+b+e) := by
  constructor
  · intro s
    have ij := m.idealPair u v s.ij
    exact ⟨ij, m.idealPair v w s.jk, m.idealPair w u s.ki, m.idealPair ij w s.joint⟩
  · rintro ⟨ij, jk, ki, all⟩
    exact ⟨(m.ideal_pair_iff u v).mpr ij, (m.ideal_pair_iff v w).mpr jk,
      (m.ideal_pair_iff w u).mpr ki, (m.ideal_pair_iff ij w).mpr all⟩

/-- The three sites, the three marks and their common positive degree. -/
structure Three (m : Geometry L K) (d : K) where
  x : L
  y : L
  z : L
  i : L
  j : L
  k : L
  positive : ¬ d ≤ 0
  nx : m.Neutral x
  ny : m.Neutral y
  nz : m.Neutral z
  hx : twice (m.rank x) = m.rank roof
  hy : twice (m.rank y) = m.rank roof
  hz : twice (m.rank z) = m.rank roof
  xy : m.rank (x ∩ y) = 0
  yz : m.rank (y ∩ z) = 0
  zx : m.rank (z ∩ x) = 0
  ci : m.Ideal i d
  cj : m.Ideal j d
  ck : m.Ideal k d
  sites : m.Sites i j k

namespace Three
variable (c : m.Three d)

def A := c.x ∪ c.i
def B := c.y ∪ c.j
def C := c.z ∪ c.k
def marked := c.A ∩ c.B ∩ c.C
def ideal := c.i ∩ c.j ∩ c.k

theorem ab : m.Pair c.x c.y c.i c.j d d := ⟨c.nx, c.ny, c.ci, c.cj, c.sites.ij⟩
theorem bc : m.Pair c.y c.z c.j c.k d d := ⟨c.ny, c.nz, c.cj, c.ck, c.sites.jk⟩
theorem ca : m.Pair c.z c.x c.k c.i d d := ⟨c.nz, c.nx, c.ck, c.ci, c.sites.ki⟩

theorem abFree : m.Independent c.A c.B := c.sites.ij.enlarge (east _ _) (east _ _)

theorem full : m.Full c.marked :=
  m.fullPair c.ab.full (m.fullUp c.ck.full (east _ _))

theorem summed : m.Ideal c.ideal (triple d) :=
  m.idealPair (m.idealPair c.ci c.cj c.sites.ij) c.ck c.sites.joint

theorem inside : c.ideal ≤ c.marked :=
  restrict (restrict (east _ _) (east _ _)) (east _ _)

theorem fee (w : L) (hw : m.sat w = w) : m.height (w ∩ c.marked) =
    m.height w + (m.extra w c.A + m.extra w c.B + m.extra w c.C) := by
  have sep : m.Independent (c.A ∩ c.B) c.C :=
    c.sites.joint.enlarge (restrict (east _ _) (east _ _)) (east _ _)
  rw [← m.restoreFee, marked, m.extraAdd sep w hw, m.extraAdd c.abFree w hw]

theorem neutralFee (w : L) (nw : m.Neutral w) :
    m.height (w ∩ c.marked) =
      d*(triple (m.rank w) - (m.rank (w ∩ c.x) + m.rank (w ∩ c.y) + m.rank (w ∩ c.z))) := by
  rw [c.fee w (m.closed nw), show m.height w = 0 from nw, zeroAdd]
  unfold extra A B C
  rw [show m.height w = 0 from nw, subZero, subZero, subZero,
    m.onMark c.ci nw c.nx, m.onMark c.cj nw c.ny, m.onMark c.ck nw c.nz,
    ← distrib, ← distrib, subAdd, subAdd]
  rfl

theorem totalFee : twice (m.height c.marked) = triple (d*m.rank roof) := by
  have t := c.neutralFee roof m.heightRoof
  rw [meetGe (greatest _), meetGe (greatest _), meetGe (greatest _), meetGe (greatest _)] at t
  rw [t, ← mulTwice, twiceSub, twiceAdd, twiceAdd, c.hx, c.hy, c.hz]
  have cut (x : K) : twice (triple x) - (x+x+x) = triple x :=
    subEq rfl
  rw [cut, mulTriple]

theorem pairSum (w : L) :
    twice (m.rank (w ∩ c.x) + m.rank (w ∩ c.y) + m.rank (w ∩ c.z)) ≤ triple (m.rank w) :=
  threePairs (m.disjointRank c.xy w) (m.disjointRank c.yz w) (m.disjointRank c.zx w)

theorem neutralFloor {w : L} (nw : m.Neutral w) :
    triple d * m.rank w ≤ twice (m.height (w ∩ c.marked)) := by
  rw [c.neutralFee w nw, ← mulTwice, twiceSub, tripleMul, ← mulTriple]
  apply scaleLe (flip c.positive)
  apply (leSub _ _ _).mpr
  exact liftL _ (c.pairSum w)

end Three
end Marked.Geometry

namespace Marked.Geometry.Three
open Frame Amount Scale

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {x y i j w g : L} {d : K} (c : m.Three d)

theorem localPair (p : m.Pair x y i j d d) (d0 : 0 ≤ d)
    (apart : m.rank (x ∩ y) = 0) (w : L) (hw : m.sat w = w) :
    d*m.rank w ≤ m.height w +
      (m.extra w (x ∪ i) + m.extra w (y ∪ j)) := by
  have t := p.priceFloor d0 apart (right w ((x ∪ i) ∩ (y ∪ j)))
  rw [m.fullMeet p.full, ← m.restoreFee, m.extraAdd (p.apart.enlarge (east x i) (east y j)) w hw] at t
  exact t

theorem allSites (w : L) (closed : m.sat w = w) :
    twice (triple (d*m.rank w)) ≤
      twice (m.extra w c.A + m.extra w c.B + m.extra w c.C) + triple (d*m.rank roof) := by
  have e := m.idealEstimate c.summed c.inside (right w c.marked)
  rw [m.satMeet c.full, closed, m.fullMeet c.full, c.fee w closed, m.fullFee c.summed,
    tripleMul, tripleMul, swap, assoc (m.height w)] at e
  have q := twiceMono (cancelL e)
  rw [twiceAdd, twiceAdd, c.totalFee, comm (triple (d*m.rank roof))] at q
  exact (translate _ _ _).mp (chain q (by
    change _ + (_ + _) ≤ _ + _
    rw [← assoc]
    exact refl _))

theorem cheapest (inside : g ≤ c.marked) : m.height (m.sat g ∩ c.marked) ≤ m.height g := by
  have le := below (m.extend g) inside
  exact m.heightLe le (by rw [m.fullMeet c.full, m.rankSat])

/-- The budget used by the integer test is a consequence of two-mark exclusion,
the ideal law and the local decomposition on the very same saturation. -/
theorem costs (inside : g ≤ c.marked) :
    Costs (d*m.rank g) (d*m.rank roof) (m.height g) (m.height (m.sat g))
      (m.extra (m.sat g) c.A) (m.extra (m.sat g) c.B) (m.extra (m.sat g) c.C) := by
  have d0 := flip c.positive
  have p := localPair c.ab d0 c.xy (m.sat g) (m.satId g)
  have q := localPair c.bc d0 c.yz (m.sat g) (m.satId g)
  have r := localPair c.ca d0 c.zx (m.sat g) (m.satId g)
  have z := c.allSites (m.sat g) (m.satId g)
  rw [m.rankSat] at p q r z
  exact ⟨m.nonneg _, extraNonneg (m.fullUp c.ci.full (east _ _)) _,
    extraNonneg (m.fullUp c.cj.full (east _ _)) _,
    extraNonneg (m.fullUp c.ck.full (east _ _)) _, p, q, r,
    (by rw [← c.fee (m.sat g) (m.satId g)]; exact c.cheapest inside), z⟩

end Marked.Geometry.Three

namespace Marked
open Amount Scale Frame

section
variable {K : Type} [Scale K] {p z h base i j k : K}

def margin (p h : K) := triple p - twice h

theorem Costs.limits (s : Costs p z h base i j k) :
    margin p h ≤ base ∧ margin p h ≤ p ∧ margin p h + p ≤ z ∧ twice (margin p h) ≤ z := by
  obtain ⟨floor, wall⟩ := s.project
  have lower : margin p h ≤ p := by
    apply (subLe _ _ _).mpr
    rw [comm p (twice h)]
    exact shift (twiceMono floor) p
  have upper : margin p h + p ≤ z := by
    apply (translate _ _ (twice h)).mp
    unfold margin
    rw [assoc, comm p (twice h), ← assoc, restore, comm z]
    have eq : triple p + p = twice (twice p) := assoc (twice p) p p
    rw [eq]
    exact wall
  exact ⟨(subLe _ _ _).mpr s.floor, lower, upper, chain (liftL _ lower) upper⟩

theorem Costs.equality (s : Costs p z h base i j k) :
    twice (margin p h) = z ↔ twice p = z ∧ h = p ∧ base = p := by
  obtain ⟨mb, mp, mz, _⟩ := s.limits
  constructor
  · intro sharp
    rw [← sharp] at mz
    have same := antisymm mp (cancelL mz)
    have t : margin p h + twice h = triple p := restore _ _
    rw [same, comm p] at t
    have eq := cancelSum t
    have hp := cancelTwice (a := h) (b := p) (by rw [eq]; exact refl _)
    have bh := chain (grow (chain s.first (chain (grow s.second i) (grow s.third (i+j)))) base)
      s.budget
    rw [same] at mb sharp
    exact ⟨sharp, antisymm hp s.project.1, antisymm (chain bh hp) mb⟩
  · rintro ⟨hp, he, _⟩
    have e : margin p p = p := subEq (comm (twice p) p)
    rw [he, e, hp]

theorem cancelPositive {x y d : K} (pos : ¬ d ≤ 0) (h : d*x ≤ d*y) : x ≤ y := by
  cases cut x y with
  | inl t => exact t
  | inr t =>
    have bad : ¬ d*(x-y) ≤ 0 := positive pos (fun e => t ((diffOrder _ _).mp e))
    rw [mulDiff] at bad
    exact False.elim (bad ((diffOrder _ _).mpr h))

end

namespace Geometry.Three
variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K} {d : K}
  (c : m.Three d) {g : L}

/-- Equality fixes both the generic rank and the layer. -/
theorem sharp (inside : g ≤ c.marked) :
    twice (margin (d*m.rank g) (m.height g)) = d*m.rank roof ↔
      twice (m.rank g) = m.rank roof ∧ m.height g = d*m.rank g ∧ g = m.sat g := by
  have e := (c.costs inside).equality
  constructor
  · intro cap
    obtain ⟨p, h, b⟩ := e.mp cap
    rw [← mulTwice] at p
    have both : d*twice (m.rank g) ≤ d*m.rank roof := by rw [p]; exact refl _
    have back : d*m.rank roof ≤ d*twice (m.rank g) := by rw [p]; exact refl _
    exact ⟨antisymm (cancelPositive c.positive both) (cancelPositive c.positive back),
      h, m.tight (m.extend g) (m.rankSat g).symm (h.trans b.symm)⟩
  · rintro ⟨r, h, sat⟩
    exact e.mpr ⟨by rw [← mulTwice, r], h, by rw [← sat]; exact h⟩

end Geometry.Three
end Marked

/-! ## The test at the breakpoint and the sharp envelope -/

namespace Marked.Geometry
open Frame Amount Scale

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {d u t : K} {g w : L}

/-- A doubled price allows odd degrees without a division operation. -/
def bid (m : Geometry L K) (t : K) (g : L) :=
  pay t (m.rank g) (twice (m.height g))

theorem bidValue (m : Geometry L K) (u : K) (g : L) :
    m.bid (twice u) g = twice (m.value u g) := by
  unfold bid value pay
  rw [twiceMul, twiceSub]

theorem bidZero (m : Geometry L K) (t : K) : m.bid t floor = 0 := by
  unfold bid pay twice
  rw [m.rankFloor, m.heightFloor, mulZero, zeroAdd, subSelf]

namespace Three
variable (c : m.Three d)

def Beats (t : K) (g : L) := ∀ w, m.Neutral w → ¬ m.bid t g ≤ m.bid t (w ∩ c.marked)

theorem atRoof : m.bid (triple d) c.marked = 0 := by
  unfold bid pay
  rw [show m.rank c.marked = m.rank roof from c.full, c.totalFee, tripleMul, subSelf]

theorem atTurn (nw : m.Neutral w) : m.bid (triple d) (w ∩ c.marked) ≤ 0 := by
  apply (diffOrder _ _).mpr
  rw [m.fullMeet c.full]
  exact c.neutralFloor nw

/-- Each branch is attained by a neutral candidate, including the tie. -/
theorem neutral_envelope (nw : m.Neutral w) (t : K) :
    (t ≤ triple d → m.bid t (w ∩ c.marked) ≤ m.bid t floor) ∧
    (triple d ≤ t → m.bid t (w ∩ c.marked) ≤ m.bid t c.marked) := by
  constructor
  · intro h
    apply earlier h (m.mono (least _))
    change m.bid (triple d) _ ≤ m.bid (triple d) floor
    rw [m.bidZero]
    exact c.atTurn nw
  · intro h
    apply later h (m.mono (right _ _))
    have z := c.atTurn nw
    rw [← c.atRoof] at z
    exact z

theorem turn_positive (pos : ¬ d ≤ 0) : ¬ triple d ≤ 0 := by
  have t := shift (combine (flip pos) (flip pos)) d
  rw [zeroAdd, zeroAdd] at t
  exact fun h => pos (chain t h)

theorem dominates (win : c.Beats t g) :
    ¬ triple (d*m.rank g) ≤ twice (m.height g) := by
  intro fail
  have h : m.bid (triple d) g ≤ 0 := by
    apply (diffOrder _ _).mpr
    rw [tripleMul]
    exact fail
  cases total t (triple d) with
  | inl low =>
    have bot := win floor m.heightFloor
    rw [meetLe (least _)] at bot
    have e : m.bid (triple d) g ≤ m.bid (triple d) floor := by
      rw [m.bidZero]
      exact h
    exact bot (earlier low (m.mono (least g)) e)
  | inr high =>
    have top := win roof m.heightRoof
    rw [meetGe (greatest _)] at top
    have e : m.bid (triple d) g ≤ m.bid (triple d) c.marked := by
      rw [c.atRoof]
      exact h
    have rank := m.mono (greatest g)
    rw [← show m.rank c.marked = m.rank roof from c.full] at rank
    exact top (later high rank e)

theorem at_turn_iff (g : L) :
    c.Beats (triple d) g ↔ ¬ triple (d*m.rank g) ≤ twice (m.height g) := by
  refine ⟨fun h => c.dominates h, ?_⟩
  intro good y ny fail
  have q := (diffOrder _ _).mp (chain fail (c.atTurn ny))
  rw [tripleMul] at q
  exact good q

/-- For each fixed challenger, the best test is at doubled price 3d. -/
theorem single_threshold (g : L) :
    (∃ t, ¬ t ≤ 0 ∧ c.Beats t g) ↔ ¬ triple (d*m.rank g) ≤ twice (m.height g) := by
  constructor
  · rintro ⟨_, _, winner⟩
    exact c.dominates winner
  · intro good
    exact ⟨triple d, turn_positive c.positive, (c.at_turn_iff g).mpr good⟩

theorem equality_excluded (tie : twice (m.height g) = triple (d*m.rank g)) :
    ∀ t, ¬ c.Beats t g :=
  fun _ win => c.dominates win (by rw [tie]; exact refl _)

/-- Conversion back to an ordinary positive threshold when its half exists. -/
theorem ordinary_price (half : twice u = triple d) (g : L) :
    (∃ v, ¬ v ≤ 0 ∧ ∀ w, m.Neutral w →
      ¬ m.value v g ≤ m.value v (w ∩ c.marked)) ↔ c.Beats (twice u) g := by
  constructor
  · rintro ⟨v, _, wins⟩
    have good : c.Beats (twice v) g := by
      intro w nw h
      rw [m.bidValue, m.bidValue] at h
      exact wins w nw (cancelTwice h)
    rw [half]
    exact (c.at_turn_iff g).mpr (c.dominates good)
  · intro good
    have pos : ¬ u ≤ 0 := by
      intro h
      have t := twiceMono h
      rw [half, twice, zeroAdd] at t
      exact turn_positive c.positive t
    refine ⟨u, pos, ?_⟩
    intro w nw fail
    apply good w nw
    rw [m.bidValue, m.bidValue]
    exact twiceMono fail

end Three
end Marked.Geometry

namespace Marked.Geometry.Three
open Frame Amount Scale

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {d u : K} (c : m.Three d) {g s : L}

def Profitable (g : L) := ¬ triple (d*m.rank g) ≤ twice (m.height g)

theorem bundle_test :
    (∃ g, g ≤ c.marked ∧ Profitable (m := m) (d := d) g) ↔
    ∃ w, m.sat w = w ∧
      ¬ triple (d*m.rank w) ≤ twice (m.height w +
        (m.extra w c.A + m.extra w c.B + m.extra w c.C)) := by
  constructor
  · rintro ⟨g, inside, h⟩
    refine ⟨m.sat g, m.satId g, ?_⟩
    rw [m.rankSat, ← c.fee (m.sat g) (m.satId g)]
    exact fun bad => h (chain bad (twiceMono (c.cheapest inside)))
  · rintro ⟨w, hw, h⟩
    refine ⟨w ∩ c.marked, right _ _, ?_⟩
    unfold Profitable
    rw [m.fullMeet c.full, c.fee w hw]
    exact h

theorem bidAt (m : Geometry L K) (d : K) (x : L) :
    m.bid (triple d) x = margin (d*m.rank x) (m.height x) := by
  unfold bid pay margin
  rw [tripleMul]

theorem positiveMargin (good : Profitable (m := m) (d := d) g) :
    ¬ margin (d*m.rank g) (m.height g) ≤ 0 := fun h => good ((diffOrder _ _).mp h)

theorem optimum (half : twice u = triple d) (opt : m.Step u c.marked s)
    (inside : g ≤ c.marked) :
    margin (d*m.rank g) (m.height g) ≤ margin (d*m.rank s) (m.height s) := by
  rw [← bidAt, ← bidAt, ← half, m.bidValue, m.bidValue]
  exact twiceMono (opt.wins g inside)

theorem force (half : twice u = triple d) (opt : m.Step u c.marked s)
    (inside : g ≤ c.marked) (good : Profitable (m := m) (d := d) g) :
    ¬ m.Neutral (m.sat s) := by
  have t := chain (c.optimum half opt inside) (c.costs opt.member).limits.1
  intro zero
  rw [show m.height (m.sat s) = 0 from zero] at t
  exact positiveMargin good t

theorem alternative (half : twice u = triple d) (opt : m.Step u c.marked s)
    (small : m.sat s ≠ roof) : Profitable (m := m) (d := d) s := by
  intro fail
  have t : m.bid (triple d) s ≤ m.bid (triple d) c.marked := by
    rw [c.atRoof, bidAt]
    exact (diffOrder _ _).mpr fail
  rw [← half, m.bidValue, m.bidValue] at t
  have eq := unique opt.member (opt.last _ (selfLe _) (cancelTwice t))
  apply small
  rw [eq, m.satEq (greatest c.marked) c.full, m.closed m.heightRoof]

/-- At the single ordinary price the existence test, strict inequality,
failure of full saturation and non-neutrality are equivalent. -/
theorem four_conditions (half : twice u = triple d) (opt : m.Step u c.marked s) :
    let gain := ∃ g, g ≤ c.marked ∧ ∃ t, ¬ t ≤ 0 ∧ c.Beats t g
    let test := ∃ g, g ≤ c.marked ∧ Profitable (m := m) (d := d) g
    (gain ↔ test) ∧ (test ↔ m.sat s ≠ roof) ∧ (m.sat s ≠ roof ↔ ¬ m.Neutral (m.sat s)) := by
  have proper : ¬ m.Neutral (m.sat s) → m.sat s ≠ roof :=
    fun h e => h (by rw [e]; exact m.heightRoof)
  have f := c.alternative half opt
  refine ⟨⟨?_, ?_⟩, ⟨?_, fun h => ⟨s, opt.member, f h⟩⟩,
    ⟨fun h => c.force half opt opt.member (f h), proper⟩⟩
  · rintro ⟨g, a, t⟩
    exact ⟨g, a, (c.single_threshold g).mp t⟩
  · rintro ⟨g, a, t⟩
    exact ⟨g, a, (c.single_threshold g).mpr t⟩
  · rintro ⟨g, a, t⟩
    exact proper (c.force half opt a t)

/-- Realization in a prescribed image must be supplied at this very optimum. -/
theorem read_core {Q : Type} (sub : Q → L) (half : twice u = triple d)
    (opt : m.Step u c.marked s) (image : ∃ q, sub q = m.sat s)
    (inside : g ≤ c.marked) (good : Profitable (m := m) (d := d) g) :
    let gain := margin (d*m.rank g) (m.height g)
    ∃ q, sub q = m.sat s ∧ ¬ gain ≤ 0 ∧ gain ≤ m.height (sub q) ∧
      gain ≤ d*m.rank (sub q) ∧ gain + d*m.rank (sub q) ≤ d*m.rank roof := by
  intro gain
  obtain ⟨q, e⟩ := image
  have h := c.optimum half opt inside
  obtain ⟨a, b, cost, _⟩ := (c.costs opt.member).limits
  refine ⟨q, e, positiveMargin good, ?_⟩
  rw [e, m.rankSat]
  exact ⟨chain h a, chain h b, chain (shift h _) cost⟩

end Marked.Geometry.Three

namespace Marked.Geometry.Three
open Frame Amount Scale

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {d u : K} (c : m.Three d) {g s : L}

theorem firstPrice (h : g ≤ c.marked) : m.value d g ≤ 0 :=
  (diffOrder _ _).mpr (c.costs h).project.1

theorem lastPrice (h : g ≤ c.marked) : twice (m.value (twice d) g) ≤ d*m.rank roof := by
  unfold value pay
  rw [twiceMul, twiceSub]
  apply (subLe _ _ _).mpr
  rw [comm]
  exact (c.costs h).project.2

theorem fullPrice : twice (m.value (twice d) c.marked) = d*m.rank roof := by
  unfold value pay
  rw [show m.rank c.marked = m.rank roof from c.full, twiceMul, twiceSub, c.totalFee]
  apply subEq
  rw [comm]
  exact (assoc _ _ _).symm

theorem middlePrice (h : g ≤ c.marked) (lo : d ≤ u) (hi : u ≤ twice d) :
    twice (m.value u g) ≤ (u-d)*m.rank roof := by
  cases total (twice (m.rank g)) (m.rank roof) with
  | inl small =>
    have t := shift (c.firstPrice h) ((u-d)*m.rank g)
    unfold value at t
    rw [reprice, zeroAdd] at t
    have q := twiceMono t
    rw [← mulTwice] at q
    exact chain q (scaleLe (nonnegDiff lo) small)
  | inr large =>
    have e : (u-d)*m.rank roof + (twice d-u)*m.rank roof = d*m.rank roof := by
      have sub : twice d-d = d := subEq rfl
      rw [← sumMul, comm (u-d), telescope, sub]
    apply (translate _ _ ((twice d-u)*m.rank roof)).mp
    rw [e]
    have t := liftL (twice (m.value u g)) (scaleLe (nonnegDiff hi) large)
    unfold value at t
    rw [mulTwice, ← twiceAdd, reprice] at t
    exact chain t (c.lastPrice h)

/-- The three affine pieces bound every price, even without an equality case. -/
theorem envelope (h : g ≤ c.marked) (u : K) :
    (u ≤ d → m.value u g ≤ m.value u floor) ∧
    (d ≤ u → u ≤ twice d → twice (m.value u g) ≤ (u-d)*m.rank roof) ∧
    (twice d ≤ u → m.value u g ≤ m.value u c.marked) := by
  refine ⟨?_, fun a b => c.middlePrice h a b, ?_⟩
  · intro l
    have bot : m.value d floor = 0 := by
      unfold value pay
      rw [m.rankFloor, m.heightFloor, mulZero, subSelf]
    have q : m.value d g ≤ m.value d floor := by rw [bot]; exact c.firstPrice h
    exact earlier l (m.mono (least g)) q
  · intro l
    have q := c.lastPrice h
    rw [← c.fullPrice] at q
    exact later l (m.mono h) (cancelTwice q)

theorem outer_cores (opt : m.Step u c.marked s) :
    (¬ d ≤ u → m.sat s = floor) ∧ (twice d ≤ u → s = c.marked) := by
  constructor
  · intro early
    have new : m.value d s ≤ m.value d floor := (c.envelope opt.member d).1 (refl _)
    have old := opt.wins floor (least _)
    have eq := antisymm (m.mono (least s)) (strictOrder early old new)
    exact (m.satEq (least s) eq).symm.trans (m.closed m.heightFloor)
  · intro late
    exact unique opt.member (opt.last _ (selfLe _) ((c.envelope opt.member u).2.2 late))

end Marked.Geometry.Three

namespace Marked.Geometry
open Frame Amount Scale

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {n g : L} {d : K}

/-- Gains on a sequence of actual optimizers charge a single rank budget.
A zero increment requires no profitable challenger. -/
theorem step_budget (price spent : Nat → K) (s candidate : Nat → L)
    (time : ∀ i, ¬ price (i+1) ≤ price i)
    (opt : ∀ i, m.Step (price i) n (s i))
    (inside : ∀ i, candidate i ≤ n)
    (charge : ∀ i, spent (i+1) = spent i ∨
      (price (i+1) - price i)*(spent (i+1)-spent i) ≤
        m.value (price (i+1)) (candidate i) - m.value (price (i+1)) (s i)) (t : Nat) :
    spent t - spent 0 ≤ m.rank (m.sat (s t)) - m.rank (m.sat (s 0)) := by
  rw [m.rankSat, m.rankSat]
  apply rank_budget price (fun i => m.rank (s i)) (fun i => m.height (s i))
    spent time (fun i j => (opt i).wins _ (opt j).member) _ t
  intro i
  cases charge i with
  | inl stay =>
    rw [stay, subSelf, mulZero]
    exact nonnegDiff ((opt (i+1)).wins _ (opt i).member)
  | inr earn => exact chain earn (shift ((opt (i+1)).wins _ (inside i)) _)

namespace Three
variable (c : m.Three d)

theorem location (h : g ≤ c.marked) (win : Profitable (m := m) (d := d) g) :
    ¬ m.rank g ≤ 0 ∧ ¬ m.rank roof ≤ m.rank g ∧
    ¬ m.height (m.sat g) ≤ 0 ∧ m.sat g ≠ roof := by
  have pos := positiveMargin win
  obtain ⟨floor, lo, hi, _⟩ := (c.costs h).limits
  have nn : ¬ m.Neutral (m.sat g) := fun z => pos (by
    rw [show m.height (m.sat g) = 0 from z] at floor
    exact floor)
  refine ⟨?_, ?_, fun t => pos (chain floor t), fun e => nn (by rw [e]; exact m.heightRoof)⟩
  · intro small
    have q := chain lo (scaleLe (flip c.positive) small)
    rw [mulZero] at q
    exact pos q
  · intro large
    have q := chain hi (scaleLe (flip c.positive) large)
    apply pos
    apply (translate _ _ (d*m.rank g)).mp
    rw [zeroAdd]
    exact q

/-- The upper envelope is attained throughout when the cap is attained once. -/
theorem sharp_steps (h : g ≤ c.marked)
    (attain : twice (margin (d*m.rank g) (m.height g)) = d*m.rank roof) (u : K) :
    (¬ d ≤ u → m.Step u c.marked floor) ∧
    (d ≤ u → ¬ twice d ≤ u → m.Step u c.marked g) ∧
    (twice d ≤ u → m.Step u c.marked c.marked) := by
  obtain ⟨half, paid, _⟩ := (c.sharp h).mp attain
  have mid (v : K) (l : d ≤ v) (r : v ≤ twice d) (x : L) (hx : x ≤ c.marked) :
      m.value v x ≤ m.value v g := by
    apply cancelTwice
    have eq : twice (m.value v g) = (v-d)*m.rank roof := by
      unfold value pay
      rw [paid, ← diffMul, ← mulTwice, half]
    rw [eq]
    exact c.middlePrice hx l r
  refine ⟨?_, ?_, ?_⟩
  · intro low
    apply Peak.step
    exact ⟨least _, fun _ hx => (c.envelope hx u).1 (flip low),
      fun _ hx old => strictOrder low old ((c.envelope hx d).1 (refl _))⟩
  · intro lo hi
    apply Peak.step
    exact ⟨h, mid u lo (flip hi), fun x hx old =>
      strictOrder hi old (mid (twice d) (grow (flip c.positive) d) (refl _) x hx)⟩
  · intro high
    exact ⟨selfLe _, fun _ hx => (c.envelope hx u).2.2 high, fun _ hx _ => hx⟩

theorem middle_core {u : K} {s : L} (h : g ≤ c.marked)
    (attain : twice (margin (d*m.rank g) (m.height g)) = d*m.rank roof)
    (lo : d ≤ u) (hi : ¬ twice d ≤ u) (opt : m.Step u c.marked s) : m.sat s = g := by
  have mid := (c.sharp_steps h attain u).2.1 lo hi
  have eq := unique (mid.last _ opt.member (opt.wins _ h)) (opt.last _ h (mid.wins _ opt.member))
  rw [eq]
  exact ((c.sharp h).mp attain).2.2.symm

end Three
end Marked.Geometry

/-! ## Testing the actual optimizers at varying prices -/

namespace Marked.Geometry
open Frame Amount Scale

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {n s t z : L} {d u v w q : K}

theorem Step.rank_mono (a : m.Step u n s) (b : m.Step v n t) (uv : u ≤ v) :
    m.rank s ≤ m.rank t := by
  cases cut v u with
  | inl rev =>
    have win := a.wins _ b.member
    rw [antisymm uv rev] at win
    exact m.mono (b.last _ a.member win)
  | inr high => exact strictOrder high (a.wins _ b.member) (b.wins _ a.member)

theorem Step.doubled (a : m.Step u n s) (h : t ≤ n) : m.bid (twice u) t ≤ m.bid (twice u) s := by
  rw [m.bidValue, m.bidValue]
  exact twiceMono (a.wins _ h)

namespace Three
variable (c : m.Three d)

/-- As the price increases the gain measured at the fixed breakpoint
first increases weakly, then decreases weakly. -/
theorem gain_along_steps (a : m.Step u c.marked s) (b : m.Step v c.marked t) (uv : u ≤ v) :
    let first := margin (d*m.rank s) (m.height s)
    let second := margin (d*m.rank t) (m.height t)
    (twice v ≤ triple d → first ≤ second) ∧ (triple d ≤ twice u → second ≤ first) := by
  dsimp only
  rw [← bidAt, ← bidAt]
  have rank := a.rank_mono b uv
  exact ⟨fun h => later h rank (b.doubled a.member), fun h => earlier h rank (a.doubled b.member)⟩

theorem interval (a : m.Step u c.marked s) (b : m.Step v c.marked t)
    (e : m.Step w c.marked z) (uv : u ≤ v) (vw : v ≤ w)
    (first : ¬ margin (d*m.rank s) (m.height s) ≤ q)
    (last : ¬ margin (d*m.rank z) (m.height z) ≤ q) :
    ¬ margin (d*m.rank t) (m.height t) ≤ q := by
  intro gap
  cases total (twice v) (triple d) with
  | inl early => exact first (chain ((c.gain_along_steps a b uv).1 early) gap)
  | inr late => exact last (chain ((c.gain_along_steps b e vw).2 late) gap)

end Three
end Marked.Geometry

/-! ## A construction from two ranked lattices -/

namespace Marked
open Frame Amount Scale

/-- A strictly increasing modular dimension. -/
structure Dimension (X K : Type) [Frame X] [Scale K] where
  size : X → K
  bottom : size floor = 0
  mono {x y : X} : x ≤ y → size x ≤ size y
  strict {x y : X} : x ≤ y → size x = size y → x = y
  law (x y : X) : size (x ∪ y) + size (x ∩ y) = size x + size y

/-- Generic objects and their available spaces of sections. The space at a
join can strictly contain the sum. This permits positive saturated height. -/
structure Sections (X V K : Type) [Frame X] [Frame V] [Scale K] where
  rank : Dimension X K
  dim : Dimension V K
  unit : K
  space : X → V
  whole : space roof = roof
  meet (x y : X) : space (x ∩ y) = space x ∩ space y
  bound (x : X) : dim.size (space x) ≤ unit*rank.size x
  full : dim.size roof = unit*rank.size roof

namespace Sections
variable {X V K : Type} [Frame X] [Frame V] [Scale K] (f : Sections X V K)

theorem mono {x y : X} (h : x ≤ y) : f.space x ≤ f.space y := by
  have t := right (f.space x) (f.space y)
  rw [← f.meet, meetLe h] at t
  exact t

structure Layer where
  base : X
  part : V
  fits : part ≤ f.space base

theorem same {x y : f.Layer} (h : x.base = y.base) (p : x.part = y.part) : x = y := by
  cases x
  cases y
  cases h
  cases p
  rfl

noncomputable instance layerFrame : Frame f.Layer where
  le x y := x.base ≤ y.base ∧ x.part ≤ y.part
  inter x y := ⟨x.base ∩ y.base, x.part ∩ y.part,
    by rw [f.meet]; exact restrict x.fits y.fits⟩
  union x y := ⟨x.base ∪ y.base, x.part ∪ y.part,
    above (trans x.fits (f.mono (west _ _))) (trans y.fits (f.mono (east _ _)))⟩
  floor := ⟨floor, floor, least _⟩
  roof := ⟨roof, roof, by rw [f.whole]; exact selfLe _⟩
  selfLe x := ⟨selfLe x.base, selfLe x.part⟩
  trans h p := ⟨trans h.1 p.1, trans h.2 p.2⟩
  unique h p := f.same (unique h.1 p.1) (unique h.2 p.2)
  least x := ⟨least x.base, least x.part⟩
  greatest x := ⟨greatest x.base, greatest x.part⟩
  left x y := ⟨left x.base y.base, left x.part y.part⟩
  right x y := ⟨right x.base y.base, right x.part y.part⟩
  below h p := ⟨below h.1 p.1, below h.2 p.2⟩
  west x y := ⟨west x.base y.base, west x.part y.part⟩
  east x y := ⟨east x.base y.base, east x.part y.part⟩
  above h p := ⟨above h.1 p.1, above h.2 p.2⟩

noncomputable def bundle (x : X) : f.Layer := ⟨x, f.space x, selfLe _⟩

noncomputable def site (v : V) : f.Layer :=
  ⟨roof, v, by rw [f.whole]; exact greatest _⟩

theorem subtractOrder {x y z : K} (h : x ≤ y) : z-y ≤ z-x := by
  apply (subLe _ _ _).mpr
  have t := liftL (z-x) h
  rw [restore] at t
  exact t

theorem paidEq {x y z : K} (h : z-x = z-y) : x = y := by
  apply cancelSum (c := z-x)
  rw [comm, comm y, restore, h, restore]

/-- Every such pair of lattices yields a heighted lattice of layers. -/
noncomputable def geometry : Geometry f.Layer K where
  rank x := f.rank.size x.base
  height x := f.unit*f.rank.size x.base - f.dim.size x.part
  sat x := f.bundle x.base
  rankFloor := f.rank.bottom
  heightFloor := by
    change f.unit*f.rank.size floor - f.dim.size floor = 0
    rw [f.rank.bottom, f.dim.bottom, mulZero, subSelf]
  heightRoof := by
    change f.unit*f.rank.size roof - f.dim.size roof = 0
    rw [f.full, subSelf]
  nonneg x := nonnegDiff (chain (f.dim.mono x.fits) (f.bound _))
  mono h := f.rank.mono h.1
  rankLaw x y := f.rank.law x.base y.base
  heightLaw x y := by
    change (f.unit*f.rank.size (x.base ∪ y.base) - f.dim.size (x.part ∪ y.part)) +
      (f.unit*f.rank.size (x.base ∩ y.base) - f.dim.size (x.part ∩ y.part)) = _
    rw [subAdd, ← distrib, f.rank.law, f.dim.law, distrib, ← subAdd]
  extend x := ⟨selfLe _, x.fits⟩
  rankSat _ := rfl
  satEq h q := congrArg f.bundle (f.rank.strict h.1 q)
  anti := by
    intro x y le eq
    have e := congrArg (fun w : f.Layer => w.base) eq
    change x.base = y.base at e
    rw [e]
    exact subtractOrder (f.dim.mono le.2)
  tight := by
    intro x y le eq height
    have e := f.rank.strict le.1 eq
    rw [e] at height
    exact f.same e (f.dim.strict le.2 (paidEq height))

end Sections
end Marked

namespace Marked.Sections
open Frame Amount Scale

variable {X V K : Type} [Frame X] [Frame V] [Scale K] (f : Sections X V K)
  {i j k : V} {d : K}

def Loss (i : V) (d : K) :=
  ∀ x, f.dim.size (f.space x ∩ i) + d*f.rank.size x = f.dim.size (f.space x)

theorem loss_eq (u a b c : K) : u-a = u-b+c ↔ a+c = b := by
  constructor
  · intro h
    apply cancelSum (c := u-b)
    rw [comm, comm b, restore, comm a c, ← assoc, ← h, restore]
  · intro h
    apply subEq
    rw [assoc, comm c a, h, restore]

theorem site_meet (i j : V) : f.site i ∩ f.site j = f.site (i ∩ j) :=
  f.same (meetLe (selfLe roof)) rfl

theorem ideal_iff (i : V) (d : K) :
    f.geometry.Ideal (f.site i) d ↔ f.Loss i d := by
  have law (x : X) :
      f.geometry.height (f.bundle x ∩ f.site i) =
        f.geometry.height (f.bundle x) + d*f.geometry.rank (f.bundle x) ↔
      f.dim.size (f.space x ∩ i) + d*f.rank.size x = f.dim.size (f.space x) := by
    change f.unit*f.rank.size (x ∩ roof) - f.dim.size (f.space x ∩ i) =
      f.unit*f.rank.size x - f.dim.size (f.space x) + d*f.rank.size x ↔ _
    rw [meetLe (greatest x)]
    exact loss_eq _ _ _ _
  constructor
  · exact fun h x => (law x).mp (h.exactFee _ rfl)
  · intro h
    refine ⟨rfl, ?_⟩
    intro w hw
    rw [← hw]
    exact (law w.base).mpr (h w.base)

/-- Seven rank checks on the evaluation maps suffice. -/
theorem evaluation_sites (a : f.Loss i d) (b : f.Loss j d) (c : f.Loss k d)
    (ab : f.Loss (i ∩ j) (twice d)) (bc : f.Loss (j ∩ k) (twice d))
    (ca : f.Loss (k ∩ i) (twice d)) (abc : f.Loss (i ∩ j ∩ k) (triple d)) :
    f.geometry.Sites (f.site i) (f.site j) (f.site k) := by
  apply (f.geometry.sites_iff ((f.ideal_iff i d).mpr a)
    ((f.ideal_iff j d).mpr b) ((f.ideal_iff k d).mpr c)).mpr
  rw [f.site_meet, f.site_meet, f.site_meet, f.site_meet]
  exact ⟨(f.ideal_iff _ _).mpr ab, (f.ideal_iff _ _).mpr bc, (f.ideal_iff _ _).mpr ca,
    (f.ideal_iff _ _).mpr abc⟩

/-- A half-rank object filling its section capacity. -/
structure Mark (x : X) : Prop where
  free : f.dim.size (f.space x) = f.unit*f.rank.size x
  half : twice (f.rank.size x) = f.rank.size roof

theorem Mark.neutral {f : Sections X V K} {x : X} (h : f.Mark x) :
    f.geometry.Neutral (f.bundle x) := by
  change f.unit*f.rank.size x - f.dim.size (f.space x) = 0
  rw [h.free, subSelf]

/-- Concrete inputs for the three marked places. -/
structure Diagram (d : K) where
  x : X
  y : X
  z : X
  i : V
  j : V
  k : V
  positive : ¬ d ≤ 0
  mx : f.Mark x
  my : f.Mark y
  mz : f.Mark z
  xy : f.rank.size (x ∩ y) = 0
  yz : f.rank.size (y ∩ z) = 0
  zx : f.rank.size (z ∩ x) = 0
  a : f.Loss i d
  b : f.Loss j d
  c : f.Loss k d
  ab : f.Loss (i ∩ j) (twice d)
  bc : f.Loss (j ∩ k) (twice d)
  ca : f.Loss (k ∩ i) (twice d)
  abc : f.Loss (i ∩ j ∩ k) (triple d)

namespace Diagram
variable {f : Sections X V K} (p : f.Diagram d)

noncomputable def marks : f.geometry.Three d where
  x := f.bundle p.x
  y := f.bundle p.y
  z := f.bundle p.z
  i := f.site p.i
  j := f.site p.j
  k := f.site p.k
  positive := p.positive
  nx := p.mx.neutral
  ny := p.my.neutral
  nz := p.mz.neutral
  hx := p.mx.half
  hy := p.my.half
  hz := p.mz.half
  xy := p.xy
  yz := p.yz
  zx := p.zx
  ci := (f.ideal_iff _ _).mpr p.a
  cj := (f.ideal_iff _ _).mpr p.b
  ck := (f.ideal_iff _ _).mpr p.c
  sites := f.evaluation_sites p.a p.b p.c p.ab p.bc p.ca p.abc

theorem incidence {x w : X} {v : V} :
    f.bundle w ≤ f.bundle x ∪ f.site v ↔ f.space w ≤ f.space x ∪ v :=
  ⟨fun h => h.2, fun h => ⟨trans (greatest w) (east x roof), h⟩⟩

theorem inside {w : X} (a : f.space w ≤ f.space p.x ∪ p.i)
    (b : f.space w ≤ f.space p.y ∪ p.j) (c : f.space w ≤ f.space p.z ∪ p.k) :
    f.bundle w ≤ p.marks.marked :=
  below (below (incidence.mpr a) (incidence.mpr b)) (incidence.mpr c)

/-- A fourth section matching all three targets and missing precisely one
degree times its rank attains the cap and wins strictly. -/
theorem fourth {w : X} (pos : ¬ f.rank.size w ≤ 0)
    (half : twice (f.rank.size w) = f.rank.size roof)
    (cost : f.dim.size (f.space w) + d*f.rank.size w = f.unit*f.rank.size w)
    (a : f.space w ≤ f.space p.x ∪ p.i) (b : f.space w ≤ f.space p.y ∪ p.j)
    (c : f.space w ≤ f.space p.z ∪ p.k) :
    f.bundle w ≤ p.marks.marked ∧ p.marks.Beats (triple d) (f.bundle w) ∧
    twice (margin (d*f.rank.size w) (f.geometry.height (f.bundle w))) = d*f.rank.size roof := by
  have h := p.inside a b c
  have bill : f.geometry.height (f.bundle w) = d*f.rank.size w :=
    subEq (cost.symm.trans (comm _ _))
  refine ⟨h, ?_, (p.marks.sharp h).mpr ⟨half, bill, rfl⟩⟩
  apply (p.marks.at_turn_iff _).mpr
  intro err
  have bad : margin (d*f.rank.size w) (f.geometry.height (f.bundle w)) ≤ 0 :=
    (diffOrder _ _).mpr err
  have e (x : K) : margin x x = x := subEq (comm (twice x) x)
  rw [bill, e] at bad
  exact Scale.positive p.positive pos bad

end Diagram
end Marked.Sections

/-! ## Exact integers and the range of a single measurement -/

namespace Marked.Measurement
open Frame Amount

/-- Natural-number specification. No machine wrap is used here. -/
def admitted (n d r h : Nat) :=
  (1 ≤ n ∧ n ≤ 2147483647) ∧ (1 ≤ d ∧ d ≤ 2147483647) ∧
  r ≤ n ∧ h ≤ 9223372036854775807

def Header (n d : Nat) := (1 ≤ n ∧ n ≤ 2147483647) ∧ (1 ≤ d ∧ d ≤ 2147483647)

/-- An arithmetic value and an upper bound, both outside the word. -/
structure Fits (x : UInt64) (v limit : Nat) : Prop where
  read : x.toNat = v
  bound : v ≤ limit

namespace Fits

theorem reduce {v : Nat} (h : v < 18446744073709551616) :
    v % 18446744073709551616 = v := by
  cases v with
  | zero => rfl
  | succ v => exact ite_eq_right (Nat.not_le.mpr h)

variable {x y : UInt64} {v w m k : Nat}

theorem init (h : x.toNat ≤ m) : Fits x x.toNat m := ⟨rfl, h⟩

theorem add (a : Fits x v m) (b : Fits y w k) (p : m+k < 18446744073709551616) :
    Fits (x+y) (v+w) (m+k) := by
  have t := Nat.add_le_add a.bound b.bound
  refine ⟨?_, t⟩
  rw [UInt64.toNat_add, a.read, b.read, reduce (Nat.lt_of_le_of_lt t p)]

theorem mul (a : Fits x v m) (b : Fits y w k) (p : m*k < 18446744073709551616) :
    Fits (x*y) (v*w) (m*k) := by
  have t := Nat.mul_le_mul a.bound b.bound
  refine ⟨?_, t⟩
  rw [UInt64.toNat_mul, a.read, b.read, reduce (Nat.lt_of_le_of_lt t p)]

theorem lt (a : Fits x v m) (b : Fits y w k) : x < y ↔ v < w := by
  have t := UInt64.lt_iff_toNat_lt (a := x) (b := y)
  rw [a.read, b.read] at t
  exact t

end Fits

theorem checked (n d r h : UInt64) :
    ((1 ≤ n ∧ n ≤ 2147483647) ∧ (1 ≤ d ∧ d ≤ 2147483647) ∧
      r ≤ n ∧ h ≤ 9223372036854775807) ↔ admitted n.toNat d.toNat r.toNat h.toNat := Iff.rfl

/-- An exact common unit for height and degree times rank.
Only addition and reflection of order on the encoded grid are needed. -/
structure UnitScale (K : Type) [Scale K] where
  read : Nat → K
  add (x y : Nat) : read (x+y) = read x + read y
  order (x y : Nat) : read x ≤ read y ↔ x ≤ y

namespace UnitScale
variable {K : Type} [Scale K] (e : UnitScale K)

theorem double (x : Nat) : e.read (twice x) = twice (e.read x) := e.add x x

theorem three (x : Nat) : e.read (triple x) = triple (e.read x) := by
  unfold triple
  rw [e.add, e.double]

theorem reflects {p z h : Nat} (q : Bounds (e.read p) (e.read z) (e.read h)) :
    Bounds p z h := by
  refine ⟨(e.order _ _).mp q.1, (e.order _ _).mp ?_⟩
  rw [e.double, e.double, e.add, e.double]
  exact q.2

end UnitScale

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {a : K} (c : m.Three a) (e : UnitScale K)

/-- These are representability conditions. No cost lower bound is an input. -/
def Sample (g : L) (n d r h : Nat) :=
  g ≤ c.marked ∧ r ≤ n ∧ h ≤ 9223372036854775807 ∧
  e.read (d*r) = a*m.rank g ∧ e.read h = m.height g

theorem encoded {g : L} {n d r h : Nat} (head : Header n d)
    (unit : e.read (d*n) = a*m.rank roof) (sample : Sample c e g n d r h) :
    admitted n d r h ∧ Bounds (d*r) (d*n) h := by
  obtain ⟨inside, rank, ht, p, fee⟩ := sample
  refine ⟨⟨head.1, head.2, rank, ht⟩, e.reflects ?_⟩
  rw [unit, p, fee]
  exact (c.costs inside).project

theorem at_sample {g : L} {n d r h : Nat} (sample : Sample c e g n d r h) :
    twice h < triple (d*r) ↔ ∃ t, ¬ t ≤ 0 ∧ c.Beats t g := by
  have cmp : e.read (triple (d*r)) ≤ e.read (twice h) ↔ triple (d*r) ≤ twice h :=
    e.order _ _
  rw [e.three, e.double, sample.2.2.2.1, sample.2.2.2.2] at cmp
  constructor
  · intro test
    exact (c.single_threshold g).mpr (fun fail => Nat.not_le.mpr test (cmp.mp fail))
  · intro gain
    exact Nat.lt_of_not_le (fun fail => (c.single_threshold g).mp gain (cmp.mpr fail))

end Marked.Measurement

/-! ## Quantitative testing away from the breakpoint -/

namespace Marked.Geometry.Three
open Amount Frame Scale

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {d u v : K} (c : m.Three d)

/-- Require more than q units of excess at the doubled price t. -/
def Exceeds (t q : K) (g : L) :=
  ∀ w, m.Neutral w → ¬ m.bid t g ≤ q + m.bid t (w ∩ c.marked)

theorem endpoints (t q : K) (g : L) :
    c.Exceeds t q g ↔ (¬ m.bid t g ≤ q) ∧ ¬ m.bid t g ≤ q + m.bid t c.marked := by
  constructor
  · intro test
    have low := test floor m.heightFloor
    have high := test roof m.heightRoof
    rw [meetLe (least _), m.bidZero, addZero] at low
    rw [meetGe (greatest _)] at high
    exact ⟨low, high⟩
  · rintro ⟨low, high⟩ w nw h
    obtain ⟨a, b⟩ := c.neutral_envelope nw t
    cases total t (triple d) with
    | inl l =>
      have limit := chain h (liftL q (a l))
      rw [m.bidZero, addZero] at limit
      exact low limit
    | inr r => exact high (chain h (liftL q (b r)))

theorem lowSide (m : Geometry L K) (g : L) (t d q : K) :
    m.bid t g ≤ q ↔ margin (d*m.rank g) (m.height g) ≤ q+(triple d-t)*m.rank g := by
  have e := translate (m.bid t g) q ((triple d-t)*m.rank g)
  have r : m.bid t g + (triple d-t)*m.rank g = m.bid (triple d) g := reprice _ _ _ _
  rw [r, bidAt] at e
  exact e.symm

theorem highSide (t q : K) (g : L) :
    m.bid t g ≤ q + m.bid t c.marked ↔
      margin (d*m.rank g) (m.height g) ≤ q+(t-triple d)*(m.rank roof-m.rank g) := by
  have e := translate (m.bid (triple d) g) (q+(t-triple d)*(m.rank roof-m.rank g))
    ((t-triple d)*m.rank g)
  have a : m.bid (triple d) g + (t-triple d)*m.rank g = m.bid t g := reprice _ _ _ _
  have b : m.bid (triple d) c.marked + (t-triple d)*m.rank c.marked =
      m.bid t c.marked := reprice _ _ _ _
  rw [c.atRoof, zeroAdd, show m.rank c.marked = m.rank roof from c.full] at b
  rw [a, assoc, ← distrib, restore, b, bidAt] at e
  exact e

/-- Two strict linear comparisons give the entire winning price interval. -/
theorem exact_band (g : L) (t q : K) :
    c.Exceeds t q g ↔
      (¬ margin (d*m.rank g) (m.height g) ≤ q+(triple d-t)*m.rank g) ∧
      (¬ margin (d*m.rank g) (m.height g) ≤ q+(t-triple d)*(m.rank roof-m.rank g)) := by
  refine Iff.trans (c.endpoints t q g) ?_
  have l := lowSide m g t d q
  have r := c.highSide t q g
  exact ⟨fun h => ⟨fun p => h.1 (l.mpr p), fun p => h.2 (r.mpr p)⟩,
    fun h => ⟨fun p => h.1 (l.mp p), fun p => h.2 (r.mp p)⟩⟩

theorem price_test (g : L) (q : K) :
    (∃ t, ¬ t ≤ 0 ∧ c.Exceeds t q g) ↔ ¬ margin (d*m.rank g) (m.height g) ≤ q := by
  constructor
  · rintro ⟨t, _, test⟩ h
    obtain ⟨l, r⟩ := (c.exact_band _ _ _).mp test
    cases total t (triple d) with
    | inl a => exact l (chain h (grow (mulNonneg (nonnegDiff a) (m.rankNonneg g)) _))
    | inr a => exact r (chain h (grow (mulNonneg (nonnegDiff a)
        (nonnegDiff (m.mono (greatest g)))) _))
  · intro win
    refine ⟨triple d, turn_positive c.positive, (c.exact_band _ _ _).mpr ?_⟩
    rw [subSelf, zeroMul, zeroMul, addZero]
    exact ⟨win, win⟩

/-- Uniform success on a closed price interval requires only the left
floor test and the right full-rank test. -/
theorem closed_band (g : L) (q : K) (order : u ≤ v) :
    (∀ t, u ≤ t → t ≤ v → c.Exceeds t q g) ↔
      (¬ margin (d*m.rank g) (m.height g) ≤ q+(triple d-u)*m.rank g) ∧
      (¬ margin (d*m.rank g) (m.height g) ≤ q+(v-triple d)*(m.rank roof-m.rank g)) := by
  constructor
  · intro all
    exact ⟨((c.exact_band _ _ _).mp (all u (refl _) order)).1,
      ((c.exact_band _ _ _).mp (all v order (refl _))).2⟩
  · rintro ⟨left, right⟩ t low high
    have shiftRight : t-triple d ≤ v-triple d := shift high (-(triple d))
    have l := scaleLe (m.rankNonneg g) (Sections.subtractOrder (z := triple d) low)
    have r := scaleLe (nonnegDiff (m.mono (greatest g))) shiftRight
    rw [mulComm, mulComm (m.rank g)] at l
    rw [mulComm, mulComm (m.rank roof - m.rank g)] at r
    exact (c.exact_band _ _ _).mpr ⟨fun e => left (chain e (liftL q l)),
      fun e => right (chain e (liftL q r))⟩

end Marked.Geometry.Three

/-! ## The sharp integer bound for any fixed denominator -/

namespace Marked.Measurement
open Amount

def Qualifies (n d r h q : Nat) :=
  admitted n d r h ∧ Bounds (d*r) (d*n) h ∧ twice h + q < triple (d*r)

/-- k is the lower middle rank, including an odd numerator range. -/
def Middle (n k : Nat) := twice k ≤ n ∧ n ≤ twice k + 1

theorem middle_exists (n : Nat) : ∃ k, Middle n k := by
  induction n with
  | zero => exact ⟨0, Nat.le_refl _, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨k, a, b⟩ := ih
    cases Nat.eq_or_lt_of_le b with
    | inr h => exact ⟨k, Nat.le.step a, h⟩
    | inl h =>
      refine ⟨k+1, ?_⟩
      unfold Middle
      rw [h, twiceAdd]
      exact ⟨Nat.le_refl _, Nat.le_succ _⟩

theorem marginBound {K : Type} [Amount K] {p z h w : K} (ok : Bounds p z h)
    (side : p ≤ w ∨ z ≤ p+w) : triple p ≤ twice h+w := by
  cases side with
  | inl a => exact combine (twiceMono ok.1) a
  | inr b =>
    apply (translate _ _ p).mp
    unfold triple
    rw [assoc, assoc, comm w]
    exact chain ok.2 (liftL _ b)

variable {n d k r h q : Nat}

theorem grid_bound (cut : n ≤ twice k + 1) (ok : Bounds (d*r) (d*n) h) :
    triple (d*r) ≤ twice h + d*k := by
  apply marginBound ok
  cases Nat.lt_or_ge k r with
  | inr a => exact Or.inl (Nat.mul_le_mul_left _ a)
  | inl b =>
    have t : n ≤ r+k := by
      apply Nat.le_trans cut
      show k+k+1 ≤ r+k
      rw [Nat.add_comm r k, Nat.add_assoc]
      exact Nat.add_le_add_left b k
    exact Or.inr (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left d t)

theorem fitsMiddle (head : Header n d) (low : twice k ≤ n) :
    admitted n d k (d*k) ∧ Bounds (d*k) (d*n) (d*k) := by
  have rank := Nat.le_trans (Nat.le_add_right k k) low
  have lim := Nat.mul_le_mul head.2.2 (Nat.le_trans rank head.1.2)
  have size := Nat.mul_le_mul_left d low
  unfold twice at size
  rw [Nat.mul_add] at size
  exact ⟨⟨head.1, head.2, rank, Nat.le_trans lim (by decide)⟩, Nat.le_refl _, liftL _ size⟩

theorem clearsMiddle (head : Header n d) (low : twice k ≤ n) (win : q < d*k) :
    Qualifies n d k (d*k) q := by
  have facts := fitsMiddle head low
  exact ⟨facts.1, facts.2, Nat.add_lt_add_left win _⟩

/-- Attainment here is in the projection of the five cost inequalities.
It does not assert existence of a layer. -/
theorem grid_maximum (head : Header n d) (mid : Middle n k) (q : Nat) :
    (∃ r h, admitted n d r h ∧ (∃ b i j l, Costs (d*r) (d*n) h b i j l) ∧
      twice h + q < triple (d*r)) ↔ q < d*k := by
  constructor
  · rintro ⟨r, h, _, ⟨_, _, _, _, model⟩, win⟩
    exact Nat.lt_of_not_le (fun bad => Nat.not_lt.mpr
      (chain (grid_bound mid.2 model.project) (liftL _ bad)) win)
  · intro test
    have facts := clearsMiddle head mid.1 test
    exact ⟨k, d*k, facts.1, (exact_projection (Nat.mul_le_mul_left d facts.1.2.2.1)).mpr facts.2.1,
      facts.2.2⟩

end Marked.Measurement

namespace Marked.Measurement
open Frame Amount

variable {n d k : UInt64}

theorem middle_word (head : Header n.toNat d.toNat) :
    ∃ k : UInt64, Middle n.toNat k.toNat := by
  obtain ⟨i, mid⟩ := middle_exists n.toNat
  have b := Nat.le_trans (Nat.le_add_right i i) (Nat.le_trans mid.1 head.1.2)
  have e : (UInt64.ofNat i).toNat = i :=
    Fits.reduce (Nat.lt_of_le_of_lt b (by decide))
  exact ⟨UInt64.ofNat i, by rw [e]; exact mid⟩

theorem middle_product (head : Header n.toNat d.toNat) (low : twice k.toNat ≤ n.toNat) :
    (d*k).toNat = d.toNat*k.toNat := by
  have l := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans low head.1.2)
  exact ((Fits.init head.2.2).mul (Fits.init l) (by decide)).read

/-- On a valid header the same integer row works for every feasible request. -/
theorem one_row (head : Header n.toNat d.toNat) (mid : Middle n.toNat k.toNat) (q : Nat) :
    ((∃ r h : UInt64, Qualifies n.toNat d.toNat r.toNat h.toNat q) ↔
      q < d.toNat*k.toNat) ∧
    (Qualifies n.toNat d.toNat k.toNat (d*k).toNat q ↔ q < d.toNat*k.toNat) := by
  have upper : ∀ r h : UInt64, Qualifies n.toNat d.toNat r.toNat h.toNat q →
      q < d.toNat*k.toNat := by
    rintro r h ⟨a, budget, win⟩
    exact (grid_maximum head mid q).mp ⟨r.toNat, h.toNat, a,
      (exact_projection (Nat.mul_le_mul_left d.toNat a.2.2.1)).mpr budget, win⟩
  have lower : q < d.toNat*k.toNat → Qualifies n.toNat d.toNat k.toNat (d*k).toNat q := by
    rw [middle_product head mid.1]
    exact clearsMiddle head mid.1
  exact ⟨⟨fun ⟨r, h, yes⟩ => upper r h yes, fun yes => ⟨k, d*k, lower yes⟩⟩,
    ⟨upper _ _, lower⟩⟩

/-- A fixed denominator refines the geometric bound when the rank grid
contains no exact half. This estimate concerns every representable layer. -/
theorem measured_ceiling {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
    {a : K} (c : m.Three a) (e : UnitScale K) {g : L} {n d r h k : Nat}
    (unit : e.read (d*n) = a*m.rank roof) (sample : Sample c e g n d r h)
    (mid : Middle n k) : margin (a*m.rank g) (m.height g) ≤ e.read (d*k) := by
  have bounds : Bounds (e.read (d*r)) (e.read (d*n)) (e.read h) := by
    rw [unit, sample.2.2.2.1, sample.2.2.2.2]
    exact (c.costs sample.1).project
  have h := (e.order _ _).mpr (grid_bound mid.2 (e.reflects bounds))
  rw [e.three, e.add, e.double, sample.2.2.2.1, sample.2.2.2.2, comm] at h
  exact (subLe _ _ _).mpr h

end Marked.Measurement

/-! ## Recovering optimizers and comparing all prices -/

namespace Marked.Geometry
open Frame Amount Scale

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {n s t x y i j : L} {a b d u v : K}

theorem Step.identical (p : m.Step u n s) (q : m.Step u n t) : s = t :=
  unique (q.last _ p.member (p.wins _ q.member)) (p.last _ q.member (q.wins _ p.member))

/-- The saturation together with the original upper constraint recovers
the whole maximizing layer, without a full-rank hypothesis. -/
theorem Step.recover (p : m.Step u n s) : m.sat s ∩ n = s := by
  have up := below (m.extend s) p.member
  have rank := antisymm (m.mono up) (chain (m.mono (left _ _)) (by rw [m.rankSat]; exact refl _))
  apply unique _ up
  apply p.last _ (right _ _)
  unfold value pay
  rw [← rank]
  exact Sections.subtractOrder (m.heightLe up rank)

/-- Raising the price preserves the entire layer already bought. -/
theorem Step.nested (p : m.Step u n s) (q : m.Step v n t) (uv : u ≤ v) : s ≤ t := by
  have old := p.wins (s ∩ t) (trans (left _ _) p.member)
  have pay : m.value v (s ∩ t) ≤ m.value v s := later uv (m.mono (left _ _)) old
  have good : m.value v t ≤ m.value v (s ∪ t) := by
    apply (translate _ _ (m.value v (s ∩ t))).mp
    rw [m.valueLaw, comm (m.value v t)]
    exact shift pay _
  exact trans (west _ _) (q.last _ (above p.member q.member) good)

theorem Step.same_rank (p : m.Step u n s) (q : m.Step v n t) :
    (m.rank s = m.rank t ↔ s = t) ∧ (m.sat s = m.sat t ↔ s = t) := by
  have recover : m.sat s = m.sat t → s = t := by
    intro eq
    exact p.recover.symm.trans ((congrArg (fun z => z ∩ n) eq).trans q.recover)
  refine ⟨⟨?_, congrArg m.rank⟩, recover, congrArg m.sat⟩
  intro eq
  apply recover
  cases total u v with
  | inl l => exact m.satEq (p.nested q l) eq
  | inr h => exact (m.satEq (q.nested p h) eq.symm).symm

/-- At every price, the flag computes both the saturated object and
the constrained layer of a given optimizer. -/
theorem Pair.read_step (p : m.Pair x y i j a b) (b0 : 0 ≤ b) (ab : b ≤ a)
    (opt : m.Step u ((x ∪ i) ∩ (y ∪ j)) s) :
    Flag u a b x y (m.sat s) ∧ m.Neutral (m.sat s) ∧
      m.sat s ∩ ((x ∪ i) ∩ (y ∪ j)) = s ∧
      m.height s = a*(m.rank (m.sat s) - m.rank (m.sat s ∩ x)) +
        b*(m.rank (m.sat s) - m.rank (m.sat s ∩ y)) := by
  obtain ⟨w, flag, zero, _, eq⟩ := two_marks p b0 ab u
  have nw : m.Neutral (m.sat s) := by rw [eq s opt]; exact zero
  have fee := p.fee nw
  rw [opt.recover] at fee
  exact ⟨by rw [eq s opt]; exact flag, nw, opt.recover, fee⟩

end Marked.Geometry

namespace Marked.Geometry.Three
open Frame Amount Scale

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {d u v w : K} {s t g : L} (c : m.Three d)

theorem endpoints_only (opt : m.Step u c.marked s)
    (low : triple (d*m.rank s) ≤ twice (m.height s)) :
    (¬ triple d ≤ twice u → s = floor) ∧ (triple d ≤ twice u → s = c.marked) := by
  have fail : m.bid (triple d) s ≤ 0 := by
    rw [bidAt]
    exact (diffOrder _ _).mpr low
  constructor
  · intro early
    have q : m.bid (triple d) s ≤ m.bid (triple d) floor := by rw [m.bidZero]; exact fail
    have e := antisymm (m.mono (least s)) (strictOrder early (opt.doubled (least _)) q)
    have empty := (m.satEq (least s) e).symm.trans (m.closed m.heightFloor)
    have inc := m.extend s
    rw [empty] at inc
    exact unique inc (least s)
  · intro late
    have q : m.bid (triple d) s ≤ m.bid (triple d) c.marked := by rw [c.atRoof]; exact fail
    have max : m.bid (twice u) s ≤ m.bid (twice u) c.marked := later late (m.mono opt.member) q
    rw [m.bidValue, m.bidValue] at max
    exact unique opt.member (opt.last _ (selfLe _) (cancelTwice max))

/-- The measured strict test detects the saturation of the given optimizer
at any price. The price at which it was obtained need not be the breakpoint. -/
theorem core_test (opt : m.Step u c.marked s) :
    (m.Neutral (m.sat s) ↔ triple (d*m.rank s) ≤ twice (m.height s)) ∧
    (m.Neutral (m.sat s) ↔
      ((¬ triple d ≤ twice u) ∧ s = floor) ∨ (triple d ≤ twice u ∧ s = c.marked)) := by
  have f : m.Neutral (m.sat s) → triple (d*m.rank s) ≤ twice (m.height s) := by
    intro z
    have t := (c.costs opt.member).limits.1
    rw [show m.height (m.sat s) = 0 from z] at t
    exact (diffOrder _ _).mp t
  have g : triple (d*m.rank s) ≤ twice (m.height s) →
      ((¬ triple d ≤ twice u) ∧ s = floor) ∨ (triple d ≤ twice u ∧ s = c.marked) := by
    intro low
    cases cut (triple d) (twice u) with
    | inl l => exact Or.inr ⟨l, (c.endpoints_only opt low).2 l⟩
    | inr h => exact Or.inl ⟨h, (c.endpoints_only opt low).1 h⟩
  have h : ((¬ triple d ≤ twice u) ∧ s = floor) ∨ (triple d ≤ twice u ∧ s = c.marked) →
      m.Neutral (m.sat s) := by
    rintro (⟨_, eq⟩ | ⟨_, eq⟩)
    · rw [eq, m.closed m.heightFloor]
      exact m.heightFloor
    · rw [eq, m.satEq (greatest c.marked) c.full, m.closed m.heightRoof]
      exact m.heightRoof
  exact ⟨⟨f, fun t => h (g t)⟩, fun t => g (f t), h⟩

theorem positive_core (opt : m.Step u c.marked s) :
    (¬ m.Neutral (m.sat s)) ↔ ∃ t, ¬ t ≤ 0 ∧ c.Beats t s := by
  have h := (c.core_test opt).1
  exact Iff.trans ⟨fun no x => no (h.mpr x), fun no x => no (h.mp x)⟩ (c.single_threshold s).symm

/-- If the strict test fails everywhere, the two endpoint layers supply
all greatest optimizers. The full layer wins the tie. -/
theorem zero_schedule (none : ∀ g, g ≤ c.marked → triple (d*m.rank g) ≤ twice (m.height g))
    (u : K) :
    (¬ triple d ≤ twice u → m.Step u c.marked floor) ∧
    (triple d ≤ twice u → m.Step u c.marked c.marked) := by
  have atPivot (g : L) (h : g ≤ c.marked) : m.bid (triple d) g ≤ 0 := by
    rw [bidAt]
    exact (diffOrder _ _).mpr (none g h)
  constructor
  · intro early
    have low (g : L) (h : g ≤ c.marked) : m.bid (triple d) g ≤ m.bid (triple d) floor := by
      rw [m.bidZero]
      exact atPivot g h
    apply Peak.step
    refine ⟨least _, ?_, ?_⟩
    · intro g h
      have q : m.bid (twice u) g ≤ m.bid (twice u) floor :=
        earlier (flip early) (m.mono (least g)) (low g h)
      rw [m.bidValue, m.bidValue] at q
      exact cancelTwice q
    · intro g h tied
      have q : m.bid (twice u) floor ≤ m.bid (twice u) g := by
        rw [m.bidValue, m.bidValue]
        exact twiceMono tied
      exact strictOrder early q (low g h)
  · intro late
    refine ⟨selfLe _, ?_, fun _ h _ => h⟩
    intro g h
    have high : m.bid (triple d) g ≤ m.bid (triple d) c.marked := by
      rw [c.atRoof]
      exact atPivot g h
    have q : m.bid (twice u) g ≤ m.bid (twice u) c.marked := later late (m.mono h) high
    rw [m.bidValue, m.bidValue] at q
    exact cancelTwice q

/-- One measured optimum at the pivot determines whether non-neutral
saturations occur at any price. In the zero case it fixes every step. -/
theorem all_prices (half : twice v = triple d) (pivot : m.Step v c.marked t) :
    (m.Neutral (m.sat t) ↔ ∀ u s, m.Step u c.marked s → m.Neutral (m.sat s)) ∧
    (m.Neutral (m.sat t) ↔ ∀ u,
      (¬ triple d ≤ twice u → m.Step u c.marked floor) ∧
      (triple d ≤ twice u → m.Step u c.marked c.marked)) := by
  have predict : m.Neutral (m.sat t) → ∀ u,
      (¬ triple d ≤ twice u → m.Step u c.marked floor) ∧
      (triple d ≤ twice u → m.Step u c.marked c.marked) := by
    intro z
    apply c.zero_schedule
    intro g h
    cases cut (triple (d*m.rank g)) (twice (m.height g)) with
    | inl ok => exact ok
    | inr good => exact False.elim (c.force half pivot h good z)
  have f : m.Neutral (m.sat t) → ∀ u s, m.Step u c.marked s → m.Neutral (m.sat s) := by
    intro z u s opt
    apply (c.core_test opt).2.mpr
    cases cut (triple d) (twice u) with
    | inl hi => exact Or.inr ⟨hi, opt.identical ((predict z u).2 hi)⟩
    | inr lo => exact Or.inl ⟨lo, opt.identical ((predict z u).1 lo)⟩
  have hi : triple d ≤ twice v := by rw [half]; exact refl _
  exact ⟨⟨f, fun h => h v t pivot⟩, predict,
    fun h => (c.core_test pivot).2.mpr (Or.inr ⟨hi, pivot.identical ((h v).2 hi)⟩)⟩

end Marked.Geometry.Three

/-! ## Local costs of a profitable layer -/

namespace Marked
open Amount

variable {K : Type} [Amount K] {p z h base i j k : K}

theorem Costs.each (s : Costs p z h base i j k) : p+i ≤ h ∧ p+j ≤ h ∧ p+k ≤ h := by
  have a := shift s.pairBC i
  have b := shift s.pairCA j
  have c := shift s.pairAB k
  rw [assoc base, comm (j+k), ← assoc i] at a
  rw [assoc base, comm k i, assoc i, comm k j, ← assoc i] at b
  rw [assoc base] at c
  exact ⟨chain a s.budget, chain b s.budget, chain c s.budget⟩

theorem atLimit (tight : base + twice h ≤ triple p)
    (pair : p ≤ base + (i+j)) (low : p+i ≤ h) (high : p+j ≤ h) : p+i = h := by
  have t := chain (shift pair (twice h)) (by
    rw [assoc base, comm (i+j), ← assoc base]
    exact shift tight (i+j))
  unfold triple at t
  rw [comm p (twice h), assoc (twice p), comm p (i+j), ← assoc] at t
  have q := (translate _ _ p).mp t
  change h+h ≤ p+p+(i+j) at q
  rw [shuffle] at q
  exact antisymm low ((translate _ _ h).mp (chain q (liftL _ high)))

/-- The least possible base is attained in the strict region precisely
when all three local costs coincide with the unused height above p. -/
theorem Costs.rigidity (s : Costs p z h base i j k) :
    base + twice h = triple p ↔ p+i = h ∧ p+j = h ∧ p+k = h := by
  constructor
  · intro eq
    have low : base + twice h ≤ triple p := by rw [eq]; exact refl _
    obtain ⟨a, b, c⟩ := s.each
    exact ⟨atLimit low s.pairAB a b, atLimit low s.pairBC b c, atLimit low s.pairCA c a⟩
  · rintro ⟨a, b, c⟩
    have sum : triple h = triple p + (i+j+k) := by
      unfold triple twice
      rw [shuffle (p+p), shuffle p p i j, a, b, c]
    have t := shift s.budget (twice h)
    rw [assoc base, comm (i+j+k), ← assoc base, comm h (twice h)] at t
    exact antisymm ((translate _ _ (i+j+k)).mp (chain t (by rw [← sum]; exact refl _))) s.floor

end Marked

namespace Marked.Geometry.Three
open Amount Scale Frame

variable {K L : Type} [Scale K] [Frame L] {m : Geometry L K}
  {p h i j d : K} {g x y a b : L} (c : m.Three d)

theorem localLimit (a : p+i ≤ h) (b : p+j ≤ h) : margin p h + (i+j) ≤ p := by
  have q := combine a b
  rw [shuffle] at q
  have t := shift q p
  rw [assoc (p+p), comm (i+j), ← assoc, comm (h+h)] at t
  apply (translate _ _ (twice h)).mp
  unfold margin
  rw [assoc, comm (i+j), ← assoc, restore]
  exact t

/-- Comparison with the fee one would pay by the overlap formula for
a neutral layer. This difference is allowed to be negative. -/
def saving (m : Geometry L K) (d : K) (w x i : L) :=
  d*(m.rank w-m.rank (w ∩ x)) - m.extra w (x ∪ i)

theorem savedPair (pos : ¬ d ≤ 0) (apart : m.rank (x ∩ y) = 0)
    (l : d*m.rank g + m.extra (m.sat g) (x ∪ a) ≤ m.height g)
    (r : d*m.rank g + m.extra (m.sat g) (y ∪ b) ≤ m.height g) :
    margin (d*m.rank g) (m.height g) ≤
      saving m d (m.sat g) x a + saving m d (m.sat g) y b := by
  unfold saving
  rw [subAdd, ← distrib, subAdd]
  apply (leSub _ _ _).mpr
  apply chain (localLimit l r)
  apply scaleLe (flip pos)
  apply (leSub _ _ _).mpr
  have t := m.disjointRank apart (m.sat g)
  rw [m.rankSat] at t ⊢
  exact liftL _ t

/-- Each pair must together save at least the doubled gain. -/
theorem pair_savings (inside : g ≤ c.marked) :
    let w := m.sat g
    let gain := margin (d*m.rank g) (m.height g)
    let a := saving m d w c.x c.i
    let b := saving m d w c.y c.j
    let z := saving m d w c.z c.k
    gain ≤ a+b ∧ gain ≤ b+z ∧ gain ≤ z+a := by
  obtain ⟨i, j, k⟩ := (c.costs inside).each
  exact ⟨savedPair c.positive c.xy i j, savedPair c.positive c.yz j k,
    savedPair c.positive c.zx k i⟩

/-- Strict gain requires savings at two or more distinct places. -/
theorem two_savings (inside : g ≤ c.marked) (win : Profitable (m := m) (d := d) g) :
    let w := m.sat g
    let a := ¬ saving m d w c.x c.i ≤ 0
    let b := ¬ saving m d w c.y c.j ≤ 0
    let z := ¬ saving m d w c.z c.k ≤ 0
    (a ∧ b) ∨ (b ∧ z) ∨ (z ∧ a) := by
  have one {s t : K} (h : margin (d*m.rank g) (m.height g) ≤ s+t) (l : s ≤ 0) (r : t ≤ 0) : False := by
    have q := chain h (combine l r)
    rw [zeroAdd] at q
    exact positiveMargin win q
  obtain ⟨ab, bc, ca⟩ := c.pair_savings inside
  cases cut (saving m d (m.sat g) c.x c.i) 0 with
  | inl a => exact Or.inr (Or.inl ⟨one ab a, fun z => one ca z a⟩)
  | inr a =>
    cases cut (saving m d (m.sat g) c.y c.j) 0 with
    | inl b => exact Or.inr (Or.inr ⟨one bc b, a⟩)
    | inr b => exact Or.inl ⟨a, b⟩

end Marked.Geometry.Three

namespace Marked.Geometry
open Frame Amount

/-- If two optimal ranks agree, the same greatest layer is optimal
at every price in between. No existence premise at an interior price. -/
theorem Step.constant_interval {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
    {n s t : L} {u w : K} (l : m.Step u n s) (r : m.Step w n t)
    (rank : m.rank s = m.rank t) :
    ∀ v, u ≤ v → v ≤ w → m.Step v n s := by
  have eq := l.same_rank r
  have same := eq.1.mp rank
  rw [← same] at r
  intro v uv vw
  apply Peak.step
  refine ⟨l.member, ?_, ?_⟩
  · intro g h
    cases total (m.rank g) (m.rank s) with
    | inl a => exact later uv a (l.wins g h)
    | inr b => exact earlier vw b (r.wins g h)
  · intro g h tie
    cases total (m.rank g) (m.rank s) with
    | inl a => exact a
    | inr b => exact m.mono (r.last g h (later vw b tie))

end Marked.Geometry

namespace Marked.Geometry.Three
open Frame Amount Scale

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {a u v w : K} {s t z : L} (c : m.Three a)

/-- Read the actual layer and its three local costs from a realization
of the saturation at the same price. -/
theorem realized_layer {Q : Type} (sub : Q → L)
    (opt : m.Step u c.marked s) (image : ∃ q, sub q = m.sat s) :
    ∃ q, sub q = m.sat s ∧ sub q ∩ c.marked = s ∧ m.rank (sub q) = m.rank s ∧
      m.height s = m.height (sub q) +
        (m.extra (sub q) c.A + m.extra (sub q) c.B + m.extra (sub q) c.C) ∧
      (m.height (sub q) = 0 ↔
        ((¬ triple a ≤ twice u) ∧ s = floor) ∨ (triple a ≤ twice u ∧ s = c.marked)) ∧
      ((¬ m.height (sub q) ≤ 0) ↔ ∃ r, ¬ r ≤ 0 ∧ c.Beats r s) := by
  obtain ⟨q, eq⟩ := image
  refine ⟨q, eq, ?_⟩
  rw [eq]
  have h := c.fee (m.sat s) (m.satId s)
  rw [opt.recover] at h
  refine ⟨opt.recover, m.rankSat _, h, (c.core_test opt).2, ?_⟩
  exact Iff.trans ⟨fun no zero => no (by rw [show m.height (m.sat s) = 0 from zero]; exact refl _),
    fun no low => no (antisymm low (m.nonneg _))⟩ (c.positive_core opt)

/-- If two optimizers have non-neutral saturations, so does every
optimizer between their prices. -/
theorem core_interval (l : m.Step u c.marked s) (b : m.Step v c.marked t)
    (r : m.Step w c.marked z) (uv : u ≤ v) (vw : v ≤ w)
    (first : ¬ m.Neutral (m.sat s)) (last : ¬ m.Neutral (m.sat z)) :
    ¬ m.Neutral (m.sat t) := by
  have good := c.interval l b r uv vw
    (positiveMargin ((c.single_threshold _).mp ((c.positive_core l).mp first)))
    (positiveMargin ((c.single_threshold _).mp ((c.positive_core r).mp last)))
  exact fun zero => good ((diffOrder _ _).mpr ((c.core_test b).1.mp zero))

/-- At the cap there is only one possible layer, even before saturation. -/
theorem unique_sharp (left : s ≤ c.marked) (right : t ≤ c.marked)
    (p : twice (margin (a*m.rank s) (m.height s)) = a*m.rank roof)
    (q : twice (margin (a*m.rank t) (m.height t)) = a*m.rank roof) : s = t := by
  have h : ¬ twice a ≤ a := by
    intro low
    apply c.positive
    apply (translate _ _ a).mp
    rw [zeroAdd]
    exact low
  exact ((c.sharp_steps left p a).2.1 (refl _) h).identical
    ((c.sharp_steps right q a).2.1 (refl _) h)

end Marked.Geometry.Three

namespace Marked.Sections.Diagram
open Frame Amount Scale

variable {X V K : Type} [Frame X] [Frame V] [Scale K]
  {f : Sections X V K} {d : K} (p : f.Diagram d)

theorem three_targets (w : X) :
    f.bundle w ≤ p.marks.marked ↔
      f.space w ≤ f.space p.x ∪ p.i ∧ f.space w ≤ f.space p.y ∪ p.j ∧
      f.space w ≤ f.space p.z ∪ p.k := by
  constructor
  · intro valid
    exact ⟨incidence.mp (Frame.trans valid (Frame.trans (left _ _) (left _ _))),
      incidence.mp (Frame.trans valid (Frame.trans (left _ _) (right _ _))),
      incidence.mp (Frame.trans valid (right _ _))⟩
  · exact fun ⟨a,b,c⟩ => p.inside a b c

theorem full_cost (w : X) :
    f.geometry.height (f.bundle w) = d*f.rank.size w ↔
      f.dim.size (f.space w) + d*f.rank.size w = f.unit*f.rank.size w := by
  have bill := restore (f.unit*f.rank.size w) (f.dim.size (f.space w))
  change f.unit*f.rank.size w - f.dim.size (f.space w) = _ ↔ _
  exact ⟨fun cost => by rw [cost, comm] at bill; exact bill,
    fun cost => subEq (cost.symm.trans (comm _ _))⟩

/-- For a saturated layer the cap is exactly a rank, a dimension
and three incidence tests. Saturation is necessary by the sharp bound. -/
theorem incidence_iff (w : X) :
    (f.bundle w ≤ p.marks.marked ∧
      twice (margin (d*f.rank.size w) (f.geometry.height (f.bundle w))) = d*f.rank.size roof) ↔
      twice (f.rank.size w) = f.rank.size roof ∧
      f.dim.size (f.space w) + d*f.rank.size w = f.unit*f.rank.size w ∧
      f.space w ≤ f.space p.x ∪ p.i ∧ f.space w ≤ f.space p.y ∪ p.j ∧
      f.space w ≤ f.space p.z ∪ p.k := by
  constructor
  · rintro ⟨within, cap⟩
    obtain ⟨half, cost, _⟩ := (p.marks.sharp within).mp cap
    exact ⟨half, (full_cost _).mp cost, (p.three_targets _).mp within⟩
  · rintro ⟨half, bill, i, j, k⟩
    have within := p.inside i j k
    exact ⟨within, (p.marks.sharp within).mpr ⟨half, (full_cost _).mpr bill, rfl⟩⟩

end Marked.Sections.Diagram

namespace Marked
open Amount

variable {K : Type} [Amount K] {p z h base i j k : K}

theorem tripleTwice (x : K) : triple (twice x) = twice (triple x) :=
  shuffle (twice x) (twice x) x x

/-- At the second wall both the pair and total estimates are exact. -/
theorem Costs.tightWall (s : Costs p z h base i j k) (wall : twice (twice p) = twice h+z) :
    base+twice h = triple p := by
  have t := liftL (twice base) s.allSites
  rw [← assoc, ← twiceAdd base (i+j+k)] at t
  have q := liftL (twice (twice h)) (chain t (shift (twiceMono s.budget) _))
  have eq : twice (twice h) + (twice h + triple z) = twice (twice (triple p)) := by
    rw [← assoc]
    change triple (twice h) + triple z = _
    rw [← tripleAdd, ← wall, tripleTwice, tripleTwice]
  rw [eq, ← assoc, comm (twice (twice h)), ← twiceAdd] at q
  exact antisymm (cancelTwice ((translate _ _ (twice (triple p))).mp q)) s.floor

/-- At either lower height bound the local decomposition is unique. -/
theorem Costs.boundary (s : Costs p z h base i j k)
    (edge : p = h ∨ twice (twice p) = twice h+z) :
    base+twice h = triple p ∧ p+i = h ∧ p+j = h ∧ p+k = h := by
  have eq : base+twice h = triple p := by
    cases edge with
    | inr wall => exact s.tightWall wall
    | inl same =>
      obtain ⟨a,b,c⟩ := s.each
      have upper : h ≤ p := by rw [same]; exact refl _
      exact s.rigidity.mpr ⟨antisymm a (chain upper (grow s.first p)),
        antisymm b (chain upper (grow s.second p)), antisymm c (chain upper (grow s.third p))⟩
  exact ⟨eq, s.rigidity.mp eq⟩

theorem Costs.boundary_unique {v x y w : K} (s : Costs p z h base i j k) (other : Costs p z h v x y w)
    (edge : p = h ∨ twice (twice p) = twice h+z) :
    base = v ∧ i = x ∧ j = y ∧ k = w := by
  obtain ⟨a,b,c,d⟩ := s.boundary edge
  obtain ⟨e,f,g,l⟩ := other.boundary edge
  have cancel {x y z : K} (t : x+z = y+z) : x = y := by
    apply antisymm
    · exact (translate _ _ z).mp (by rw [t]; exact refl _)
    · exact (translate _ _ z).mp (by rw [t]; exact refl _)
  have both {x y : K} (u : p+x = h) (v : p+y = h) : x = y :=
    cancel ((comm x p).trans (u.trans (v.symm.trans (comm _ _))))
  exact ⟨cancel (a.trans e.symm), both b f, both c g, both d l⟩

end Marked

namespace Marked
open Amount

/-- Attainment of the base bound also eliminates all budget slack. -/
theorem Costs.exhausted {K : Type} [Scale K] {p z h base i j k : K}
    (s : Costs p z h base i j k) (eq : base + twice h = triple p) : base+(i+j+k) = h := by
  obtain ⟨a,b,c⟩ := s.rigidity.mp eq
  have sum : triple h = triple p + (i+j+k) := by
    unfold triple twice
    rw [shuffle (p+p), shuffle p p i j, a, b, c]
  apply cancelSum (c := twice h)
  rw [assoc base, comm (i+j+k), ← assoc, eq, ← sum, comm h]
  rfl

namespace Geometry.Three
open Frame Scale

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {a : K} {g : L} (c : m.Three a)

/-- At either lower height bound the candidate is the complete restriction
of its saturation, and the three local costs agree. -/
theorem boundary_layer (inside : g ≤ c.marked)
    (edge : a*m.rank g = m.height g ∨
      twice (twice (a*m.rank g)) = twice (m.height g) + a*m.rank roof) :
    let w := m.sat g
    let p := a*m.rank g
    g = w ∩ c.marked ∧ m.height w = margin p (m.height g) ∧
      p + m.extra w c.A = m.height g ∧ p + m.extra w c.B = m.height g ∧
      p + m.extra w c.C = m.height g := by
  have cost := c.costs inside
  obtain ⟨eq,i,j,k⟩ := cost.boundary edge
  have fee := (c.fee (m.sat g) (m.satId g)).trans (cost.exhausted eq)
  have size := (m.fullMeet c.full (m.sat g)).trans (m.rankSat _)
  exact ⟨m.tight (below (m.extend g) inside) size.symm fee.symm, (subEq eq.symm).symm, i, j, k⟩

theorem first_wall (inside : g ≤ c.marked) (edge : a*m.rank g = m.height g) :
    g = m.sat g ∧
      m.extra (m.sat g) c.A = 0 ∧ m.extra (m.sat g) c.B = 0 ∧ m.extra (m.sat g) c.C = 0 := by
  obtain ⟨_, eq, i, j, k⟩ := c.boundary_layer inside (Or.inl edge)
  have same (x : K) : margin x x = x := subEq (comm _ _)
  rw [edge, same] at eq
  have zero {x : K} (t : a*m.rank g + x = m.height g) : x = 0 :=
    cancelSum ((comm _ _).trans (t.trans (edge.symm.trans (zeroAdd _).symm)))
  exact ⟨m.tight (m.extend _) (m.rankSat _).symm eq.symm,
    zero i, zero j, zero k⟩

end Geometry.Three

namespace Measurement
open Frame Scale

theorem UnitScale.inject {K : Type} [Scale K] (e : UnitScale K)
    {r s : Nat} (h : e.read r = e.read s) : r = s :=
  Nat.le_antisymm ((e.order r s).mp (by rw [h]; exact refl _))
    ((e.order s r).mp (by rw [h]; exact refl _))

theorem UnitScale.quantum {K : Type} [Scale K] (e : UnitScale K) :
    e.read 0 = 0 ∧ ¬ e.read 1 ≤ 0 := by
  have t := e.add 0 0
  have z : e.read 0 = 0 := cancelSum (c := e.read 0) (t.symm.trans (zeroAdd _).symm)
  exact ⟨z, fun low => Nat.not_succ_le_self 0 ((e.order 1 0).mp (by rw [z]; exact low))⟩

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {a : K} (c : m.Three a) (e : UnitScale K) {n d r h k : Nat} {g : L}

/-- A strict gain has an exact positive integer size in the specified unit. -/
theorem integer_gain (unit : e.read (d*n) = a*m.rank roof)
    (read : Sample c e g n d r h) (mid : Middle n k) (win : twice h < triple (d*r)) :
    ∃ delta, 1 ≤ delta ∧ delta ≤ d*k ∧ twice h+delta = triple (d*r) ∧
      e.read delta = margin (a*m.rank g) (m.height g) ∧
      e.read 1 ≤ e.read delta ∧ e.read delta ≤ m.height (m.sat g) := by
  obtain ⟨delta, eq⟩ := remainder (Nat.le_of_lt win)
  have pos : 1 ≤ delta := by
    cases delta with
    | zero => rw [eq] at win; exact False.elim (Nat.lt_irrefl _ win)
    | succ _ => exact Nat.zero_lt_succ _
  have amount : e.read delta = margin (a*m.rank g) (m.height g) := by
    have bill := congrArg e.read eq
    rw [e.three, e.add, e.double, read.2.2.2.1, read.2.2.2.2, comm] at bill
    exact (subEq bill).symm
  have upper := measured_ceiling c e unit read mid
  have lower := (c.costs read.1).limits.1
  rw [← amount] at upper lower
  exact ⟨delta, pos, (e.order _ _).mp upper, eq.symm, amount, (e.order _ _).mpr pos, lower⟩

/-- The continuous cap on an exact grid forces an even denominator. -/
theorem measured_sharp (positive : 0 < d) (unit : e.read (d*n) = a*m.rank roof)
    (read : Sample c e g n d r h) :
    twice (margin (a*m.rank g) (m.height g)) = a*m.rank roof ↔
      twice r = n ∧ h = d*r := by
  have p := read.2.2.2.1
  have fee := read.2.2.2.2
  have shift : e.read (d*twice r) = twice (a*m.rank g) := by
    unfold twice
    rw [Nat.mul_add, e.add, p]
  constructor
  · intro test
    obtain ⟨rank, height, _⟩ := ((c.costs read.1).equality).mp test
    exact ⟨Nat.eq_of_mul_eq_mul_left positive (e.inject (shift.trans (rank.trans unit.symm))),
      e.inject (fee.trans (height.trans p.symm))⟩
  · rintro ⟨half, paid⟩
    rw [half, unit] at shift
    rw [paid, p] at fee
    have eq (x : K) : margin x x = x := subEq (comm _ _)
    rw [← fee, eq, ← shift]

end Measurement
end Marked

namespace Marked.Measurement
open Frame Amount Scale

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {a : K} (c : m.Three a) (e : UnitScale K)
  {n d r h k : Nat} {s : L}

/-- A successful row bounds every possible realization of its saturation
in the same measurement unit. No optimality assumption is needed. -/
theorem calibrated_image {Q : Type} (sub : Q → L) (image : ∃ q, sub q = m.sat s)
    (unit : e.read (d*n) = a*m.rank roof) (read : Sample c e s n d r h)
    (mid : Middle n k) (win : twice h < triple (d*r)) :
    ∃ q delta, sub q = m.sat s ∧ 1 ≤ delta ∧ delta ≤ d*k ∧ twice h+delta = triple (d*r) ∧
      e.read delta = margin (a*m.rank s) (m.height s) ∧
      (¬ e.read 1 ≤ 0) ∧ e.read 1 ≤ e.read delta ∧ e.read delta ≤ m.height (sub q) ∧
      e.read delta ≤ a*m.rank (sub q) ∧ e.read delta + a*m.rank (sub q) ≤ a*m.rank roof := by
  obtain ⟨q, eq⟩ := image
  obtain ⟨v, low, high, sum, exact, bound, height⟩ := integer_gain c e unit read mid win
  refine ⟨q, v, eq, low, high, sum, exact, e.quantum.2, bound, ?_⟩
  rw [eq, m.rankSat]
  refine ⟨height, ?_⟩
  rw [exact]
  obtain ⟨_, a, b, _⟩ := (c.costs read.1).limits
  exact ⟨a,b⟩

/-- Equal rank measurements at two prices certify constancy throughout
the price interval. The heights then agree on the same grid. -/
theorem equal_measurements {x y : L} {u v : K} {h' : Nat}
    (l : m.Step u c.marked x) (b : m.Step v c.marked y)
    (left : Sample c e x n d r h) (right : Sample c e y n d r h') :
    x = y ∧ h = h' ∧ ∀ t, u ≤ t → t ≤ v → m.Step t c.marked x := by
  have eq := left.2.2.2.1.symm.trans right.2.2.2.1
  have rank : m.rank x = m.rank y := antisymm (cancelPositive c.positive (by rw [eq]; exact refl _))
    (cancelPositive c.positive (by rw [eq]; exact refl _))
  have whole := (l.same_rank b).1.mp rank
  have fee := left.2.2.2.2.trans ((congrArg m.height whole).trans right.2.2.2.2.symm)
  exact ⟨whole, e.inject fee, l.constant_interval b rank⟩

end Marked.Measurement

namespace Marked.Measurement
open Frame Amount Scale

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {a : K} (c : m.Three a) (e : UnitScale K)
  {n d r h : Nat} {s : L}

theorem one_unit (read : Sample c e s n d r h) :
    twice h < triple (d*r) ↔ e.read 1 ≤ margin (a*m.rank s) (m.height s) := by
  have cmp := e.order (twice h + 1) (triple (d*r))
  rw [e.add, e.double, e.three, read.2.2.2.1, read.2.2.2.2, comm] at cmp
  exact cmp.symm.trans (leSub _ _ _).symm

/-- A rank budget valid for the actual sequence of maximizing layers.
A current excess has to fit in the rank still unspent. -/
theorem rank_reserve {q : K} (p spent : Nat → K) (layers rivals : Nat → L)
    (time : ∀ i, ¬ p (i+1) ≤ p i)
    (opt : ∀ i, m.Step (p i) c.marked (layers i))
    (inside : ∀ i, rivals i ≤ c.marked)
    (charge : ∀ i, spent (i+1) = spent i ∨
      (p (i+1)-p i)*(spent (i+1)-spent i) ≤
        m.value (p (i+1)) (rivals i) - m.value (p (i+1)) (layers i))
    (t : Nat) (win : q ≤ margin (a*m.rank (layers t)) (m.height (layers t))) :
    q + (a*(spent t - spent 0) + a*m.rank (layers 0)) ≤ a*m.rank roof := by
  have budget := Geometry.step_budget p spent layers rivals time opt inside charge t
  rw [m.rankSat, m.rankSat] at budget
  have used := scaleLe (flip c.positive) budget
  rw [mulDiff a (m.rank (layers t))] at used
  exact chain (combine win ((leSub _ _ _).mp used)) (c.costs (opt t).member).limits.2.2.1

end Marked.Measurement

namespace Marked.Geometry.Three
open Frame Amount Scale

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {a u v : K} (c : m.Three a) {s t : L}

/-- A neutral optimizer before a non-neutral one is the bottom layer.
After a non-neutral optimizer, a neutral one is the full constraint. -/
theorem adjacent_prices (left : m.Step u c.marked s) (right : m.Step v c.marked t) (order : u ≤ v) :
    (m.Neutral (m.sat s) → ¬ m.Neutral (m.sat t) → (¬ triple a ≤ twice u) ∧ s = floor) ∧
    ((¬ m.Neutral (m.sat s)) → m.Neutral (m.sat t) → triple a ≤ twice v ∧ t = c.marked) := by
  have nested := left.nested right order
  constructor
  · intro l r
    rcases (c.core_test left).2.mp l with ok | ⟨_, full⟩
    · exact ok
    · rw [full] at nested
      have eq := unique right.member nested
      exact False.elim (r (by
        rw [eq, m.satEq (greatest c.marked) c.full, m.closed m.heightRoof]
        exact m.heightRoof))
  · intro l r
    rcases (c.core_test right).2.mp r with ⟨_, empty⟩ | ok
    · rw [empty] at nested
      exact False.elim (l (by rw [unique nested (least s), m.closed m.heightFloor]; exact m.heightFloor))
    · exact ok

end Marked.Geometry.Three

/-! ## Heights on a prescribed image -/

namespace Marked
open Frame Amount Scale

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {Q E : Type} [Zero E] [LE E]

/-- A fixed image with an extended height. Agreement is required
only where the image is saturated. No surjectivity is assumed. -/
structure HeightMap (m : Geometry L K) (Q E : Type) [Zero E] [LE E] where
  sub : Q → L
  ht : Q → E
  lift : K → E
  infinity : E
  zero : lift 0 = 0
  finite {x : K} : 0 ≤ x → lift x ≠ infinity
  order {x y : K} : 0 ≤ x → 0 ≤ y → (lift x ≤ lift y ↔ x ≤ y)
  agrees (q : Q) : m.sat (sub q) = sub q → ht q = lift (m.height (sub q))

namespace HeightMap
variable (f : HeightMap m Q E) {q : Q} {s : L} {a b u : K}

theorem at_core (image : f.sub q = m.sat s) :
    f.ht q = f.lift (m.height (m.sat s)) := by
  rw [f.agrees q (by rw [image, m.satId]), image]

theorem zero_iff (image : f.sub q = m.sat s) :
    f.ht q = 0 ↔ m.Neutral (m.sat s) := by
  rw [f.at_core image, ← f.zero]
  have low := m.nonneg (m.sat s)
  constructor
  · intro eq
    refine antisymm ((f.order low (refl 0)).mp ?_) low
    rw [eq]
    exact (f.order (refl 0) (refl 0)).mpr (refl _)
  · intro eq
    exact congrArg f.lift eq

theorem single_zero {x i : L} (nx : m.Neutral x) (site : m.Ideal i a) (free : 0 ≤ a)
    (opt : m.Step u (x ∪ i) s) (image : f.sub q = m.sat s) : f.ht q = 0 := by
  obtain ⟨_, _, neutral, _, core⟩ := Geometry.one_mark nx site free u
  exact (f.zero_iff image).mpr (by rw [core s opt]; exact neutral)

theorem pair_zero {x y i j : L} (p : m.Pair x y i j a b) (free : 0 ≤ b) (ord : b ≤ a)
    (opt : m.Step u ((x ∪ i) ∩ (y ∪ j)) s) (image : f.sub q = m.sat s) :
    f.ht q = 0 :=
  (f.zero_iff image).mpr (p.read_step free ord opt).2.1

variable (c : m.Three a)

/-- The only image needed for the existence criterion is the
saturation of the specified optimum at the breakpoint. -/
theorem gain_iff (half : twice u = triple a) (opt : m.Step u c.marked s)
    (image : f.sub q = m.sat s) :
    (∃ g, g ≤ c.marked ∧ ∃ t, ¬ t ≤ 0 ∧ c.Beats t g) ↔ f.ht q ≠ 0 := by
  have p := c.four_conditions half opt
  exact p.1.trans (p.2.1.trans (p.2.2.trans ⟨fun win zero => win ((f.zero_iff image).mp zero),
    fun win neutral => win ((f.zero_iff image).mpr neutral)⟩))

theorem optimizer_zero (opt : m.Step u c.marked s) (image : f.sub q = m.sat s) :
    f.ht q = 0 ↔ ((¬ triple a ≤ twice u) ∧ s = floor) ∨ (triple a ≤ twice u ∧ s = c.marked) :=
  (f.zero_iff image).trans (c.core_test opt).2

/-- A positive comparison gives a finite nonzero height and bounds
both sides of the rank of the very same image. -/
theorem at_pivot {g : L} (half : twice u = triple a)
    (opt : m.Step u c.marked s) (image : f.sub q = m.sat s)
    (inside : g ≤ c.marked) (win : Geometry.Three.Profitable (m := m) (d := a) g) :
    let gain := margin (a*m.rank g) (m.height g)
    let best := margin (a*m.rank s) (m.height s)
    f.ht q ≠ 0 ∧ f.ht q ≠ f.infinity ∧ ¬ gain ≤ 0 ∧ gain ≤ best ∧
      f.lift best ≤ f.ht q ∧ best ≤ a*m.rank (f.sub q) ∧
      best + a*m.rank (f.sub q) ≤ a*m.rank roof := by
  intro gain best
  have nonzero := (f.gain_iff c half opt image).mp ⟨g, inside, (c.single_threshold _).mpr win⟩
  have order := c.optimum half opt inside
  have lo : ¬ gain ≤ 0 := Geometry.Three.positiveMargin win
  have cap := (c.costs opt.member).limits
  refine ⟨nonzero, ?_, lo, order, ?_, ?_⟩
  · rw [f.at_core image]
    exact f.finite (m.nonneg _)
  · rw [f.at_core image]
    exact (f.order (chain (flip lo) order) (m.nonneg _)).mpr cap.1
  · rw [image, m.rankSat]
    exact ⟨cap.2.1, cap.2.2.1⟩

end HeightMap
end Marked

namespace Marked.HeightMap
open Frame Amount Scale Measurement

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {Q E : Type} [Zero E] [LE E] (f : HeightMap m Q E)
  {q : Q} {s g : L} {a u : K} (c : m.Three a)

/-- An image of zero height at the breakpoint controls every optimizer,
even those whose saturations have no known preimage. -/
theorem zero_prices (half : twice u = triple a) (opt : m.Step u c.marked s)
    (image : f.sub q = m.sat s) :
    f.ht q = 0 ↔ ∀ v x, m.Step v c.marked x → m.Neutral (m.sat x) :=
  (f.zero_iff image).trans (c.all_prices half opt).1

/-- Only one competing layer must lie on the measurement grid. The
optimum and the reported height may both lie off it. -/
theorem lower_bound (e : UnitScale K) {n d r h k : Nat}
    (unit : e.read (d*n) = a*m.rank roof) (sample : Sample c e g n d r h)
    (mid : Middle n k) (win : twice h < triple (d*r))
    (half : twice u = triple a) (opt : m.Step u c.marked s)
    (image : f.sub q = m.sat s) :
    ∃ delta, 1 ≤ delta ∧ delta ≤ d*k ∧ twice h+delta = triple (d*r) ∧
      e.read delta = margin (a*m.rank g) (m.height g) ∧
      f.ht q ≠ 0 ∧ f.ht q ≠ f.infinity ∧ f.lift (e.read delta) ≤ f.ht q ∧
      e.read delta ≤ a*m.rank (f.sub q) ∧ e.read delta + a*m.rank (f.sub q) ≤ a*m.rank roof := by
  obtain ⟨delta, data⟩ := integer_gain c e unit sample mid win
  have good := (c.single_threshold _).mp ((at_sample c e sample).mp win)
  have prices := f.at_pivot c half opt image sample.1 good
  have charge := prices.2.2
  have eq := data.2.2.2.1
  refine ⟨delta, data.1, data.2.1, data.2.2.1, eq, prices.1, prices.2.1, ?_⟩
  rw [eq]
  have low := chain charge.2.1 (c.costs opt.member).limits.1
  refine ⟨?_, chain charge.2.1 charge.2.2.2.1, chain (shift charge.2.1 _) charge.2.2.2.2⟩
  rw [f.at_core image]
  exact (f.order (flip charge.1) (m.nonneg _)).mpr low

end Marked.HeightMap

namespace Marked.HeightMap
open Frame Amount

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {Q E : Type} [Zero E] [LE E] (f : HeightMap m Q E)
  {q : Q} {s n g : L} {a b u : K}

/-- A comparison restricted to neutral members of this particular image. -/
def WinsOn (n : L) (u : K) (g : L) :=
  ∀ y, m.Neutral (f.sub y) → ¬ m.value u g ≤ m.value u (f.sub y ∩ n)

/-- At any price it suffices to beat the neutral members of the
specified image, provided it contains this optimizer's saturation. -/
theorem witness (opt : m.Step u n s) (image : f.sub q = m.sat s)
    (inside : g ≤ n) (win : f.WinsOn n u g) : f.ht q ≠ 0 := by
  intro zero
  have neutral := (f.zero_iff image).mp zero
  apply win q (by rw [image]; exact neutral)
  rw [image, opt.recover]
  exact opt.wins g inside

theorem single_exclusion {x i : L} (nx : m.Neutral x) (site : m.Ideal i a) (free : 0 ≤ a)
    (opt : m.Step u (x ∪ i) s) (image : f.sub q = m.sat s) (inside : g ≤ x ∪ i) :
    ¬ f.WinsOn (x ∪ i) u g :=
  fun win => f.witness opt image inside win (f.single_zero nx site free opt image)

theorem pair_exclusion {x y i j : L} (p : m.Pair x y i j a b) (free : 0 ≤ b) (ord : b ≤ a)
    (opt : m.Step u ((x ∪ i) ∩ (y ∪ j)) s) (image : f.sub q = m.sat s)
    (inside : g ≤ (x ∪ i) ∩ (y ∪ j)) : ¬ f.WinsOn ((x ∪ i) ∩ (y ∪ j)) u g :=
  fun win => f.witness opt image inside win (f.pair_zero p free ord opt image)

variable (c : m.Three a)

/-- At the breakpoint no image hypotheses on either endpoint are needed.
The optimizer alone suffices for the existential test. -/
theorem image_criterion (half : twice u = triple a) (opt : m.Step u c.marked s)
    (image : f.sub q = m.sat s) :
    (∃ g, g ≤ c.marked ∧ f.WinsOn c.marked u g) ↔ f.ht q ≠ 0 := by
  constructor
  · rintro ⟨g, inside, win⟩
    exact f.witness opt image inside win
  · intro nonzero
    have test := (c.positive_core opt).mp (fun z => nonzero ((f.zero_iff image).mpr z))
    have strong := (c.at_turn_iff s).mpr ((c.single_threshold s).mp test)
    rw [← half] at strong
    refine ⟨s, opt.member, ?_⟩
    intro y neutral bad
    apply strong (f.sub y) neutral
    rw [m.bidValue, m.bidValue]
    exact twiceMono bad

/-- At each individual price it even suffices for the image to
contain the relevant endpoint of the neutral envelope. -/
theorem endpoint_test
    (early : twice u ≤ triple a → ∃ z, f.sub z = floor)
    (late : ¬ twice u ≤ triple a → ∃ z, f.sub z = roof) :
    f.WinsOn c.marked u g ↔ c.Beats (twice u) g := by
  constructor
  · intro win y neutral bad
    have check (z : Q) (zero : m.Neutral (f.sub z)) (cap : m.bid (twice u) (y ∩ c.marked) ≤
        m.bid (twice u) (f.sub z ∩ c.marked)) : False := by
      have cmp := chain bad cap
      rw [m.bidValue, m.bidValue] at cmp
      exact win z zero (cancelTwice cmp)
    have bound := c.neutral_envelope neutral (twice u)
    cases Scale.cut (twice u) (triple a) with
    | inl l =>
      obtain ⟨z, eq⟩ := early l
      exact check z (by rw [eq]; exact m.heightFloor) (by rw [eq, meetLe (least _)]; exact bound.1 l)
    | inr r =>
      obtain ⟨z, eq⟩ := late r
      exact check z (by rw [eq]; exact m.heightRoof) (by
        rw [eq, meetGe (greatest _)]; exact bound.2 (flip r))
  · intro win z neutral bad
    apply win (f.sub z) neutral
    rw [m.bidValue, m.bidValue]
    exact twiceMono bad

end Marked.HeightMap

namespace Marked.Measurement.Fits

theorem peel (a b : Nat) : a+b-a = b := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    exact (Nat.succ_sub_succ_eq_sub _ _).trans ih

theorem stop_small {k m v : Nat} {p : 0 < m} (fuel : v < k+1) (small : v < m) :
    Nat.modCore.go m p (k+1) v fuel = v := by
  rw [Nat.modCore.go, dite_eq_right (Nat.not_le.mpr small)]

theorem one_reduction {m t : Nat} (p : 0 < m) (small : t < m) : (m+t) % m = t := by
  have bound := Nat.le_add_right m t
  cases h : m+t with
  | zero =>
    rw [h] at bound
    exact False.elim (Nat.not_le.mpr p bound)
  | succ u =>
    rw [h] at bound
    have cut : (u+1) - m = t := by rw [← h, peel]
    change (if m ≤ u+1 then Nat.modCore (u+1) m else u+1) = _
    rw [ite_eq_left bound]
    unfold Nat.modCore
    rw [dite_eq_left p]
    rw [Nat.modCore.go, dite_eq_left bound]
    exact (stop_small _ (by rw [cut]; exact small)).trans cut

theorem subtract {x y : UInt64} {v w m k : Nat} (a : Fits x v m) (b : Fits y w k)
    (low : w ≤ v) (cap : m < 18446744073709551616) : Fits (x-y) (v-w) m := by
  obtain ⟨r, hr⟩ := remainder low
  obtain ⟨t, ht⟩ := remainder (Nat.le_trans low (Nat.le_trans a.bound (Nat.le_of_lt cap)))
  have exact : 2^64 - w + v = 2^64 + (v-w) := by
    change 18446744073709551616 - w + v = 18446744073709551616 + (v-w)
    rw [ht, hr, peel, peel, ← Nat.add_assoc, Nat.add_comm t w]
  have small := Nat.le_trans (Nat.sub_le v w) a.bound
  refine ⟨?_, small⟩
  rw [UInt64.toNat_sub, a.read, b.read, exact]
  exact one_reduction (by decide) (Nat.lt_of_le_of_lt small cap)

end Marked.Measurement.Fits

namespace Marked.Measurement

/-- Subtract the baseline once. The same translation serves the price
test, its requested margin, and the second height bound. -/
theorem gap_iff {p h : Nat} (low : p ≤ h) (q x : Nat) :
    twice (h-p) + q < x ↔ twice h + q < twice p + x := by
  have cmp (r : Nat) : r < x ↔ twice p + r < twice p + x :=
    ⟨fun t => Nat.add_lt_add_left t _, fun t => Nat.lt_of_not_le (fun bad =>
      Nat.not_lt.mpr (Nat.add_le_add_left bad _) t)⟩
  have restore : p + (h-p) = h := by
    obtain ⟨_, eq⟩ := remainder low
    rw [eq, Fits.peel]
  have result := cmp (twice (h-p) + q)
  rw [← Nat.add_assoc, ← twiceAdd, restore] at result
  exact result

end Marked.Measurement

namespace Marked.HeightMap
open Frame Amount

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {Q E : Type} [Zero E] [LE E] (f : HeightMap m Q E)
  {a u : K} (c : m.Three a)

/-- If both endpoints occur in the image, the comparison restricted
to that image is exact for each challenger, even with no optimizer
given. Only the degree needs a representable breakpoint. -/
theorem image_prices (bottom : ∃ q, f.sub q = floor) (top : ∃ q, f.sub q = roof)
    (half : twice u = triple a) (g : L) :
    (∃ v, ¬ v ≤ 0 ∧ f.WinsOn c.marked v g) ↔ ∃ t, ¬ t ≤ 0 ∧ c.Beats t g := by
  constructor
  · rintro ⟨v, positive, test⟩
    have pos : ¬ twice v ≤ 0 := by
      intro low
      exact positive (cancelTwice (by change twice v ≤ 0+0; rw [zeroAdd]; exact low))
    exact ⟨twice v, pos, (f.endpoint_test c (fun _ => bottom) (fun _ => top)).mp test⟩
  · intro test
    have win := (c.at_turn_iff g).mpr ((c.single_threshold g).mp test)
    rw [← half] at win
    obtain ⟨v, pos, yes⟩ := (c.ordinary_price half g).mpr win
    exact ⟨v, pos, fun z => yes (f.sub z)⟩

end Marked.HeightMap

/-! ## When the three-mark comparison is exact -/

namespace Marked.Geometry
open Frame Amount Scale

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {x y z w i j k n : L} {d : K}

/-- Exactness on every layer under a given constraint. -/
def Threshold (m : Geometry L K) (n : L) (d : K) :=
  ∀ g, g ≤ n →
    ((∃ t, ¬ t ≤ 0 ∧ ∀ v, m.Neutral v → ¬ m.bid t g ≤ m.bid t (v ∩ n)) ↔
      ¬ triple (d*m.rank g) ≤ twice (m.height g))

/-- If a positive-rank neutral layer need only pay for one remaining
site, its restriction passes the strict inequality but ties itself
as a neutral comparator at every price. -/
theorem one_fee_obstruction (positive : ¬ d ≤ 0) (nw : m.Neutral w) (nz : m.Neutral z)
    (site : m.Ideal k d) (cover : w ∩ (z ∪ k) ≤ n) (pos : ¬ m.rank w ≤ 0) :
    let g := w ∩ n
    m.rank g = m.rank w ∧ m.sat g = w ∧ m.height g ≤ d*m.rank g ∧
      (¬ triple (d*m.rank g) ≤ twice (m.height g)) ∧
      ∀ t, ¬ (∀ v, m.Neutral v → ¬ m.bid t g ≤ m.bid t (v ∩ n)) := by
  intro g
  have cmp : w ∩ (z ∪ k) ≤ g := below (left _ _) cover
  have rank := m.fullMeet (m.fullUp site.full (east z k)) w
  have same : m.rank g = m.rank w := antisymm (m.mono (left _ _))
    (by rw [← rank]; exact m.mono cmp)
  have pay := m.heightLe cmp (rank.trans same.symm)
  rw [m.onMark site nw nz] at pay
  have low : m.height g ≤ d*m.rank g := by
    rw [same]
    exact chain pay (scaleLe (flip positive) ((subLe _ _ _).mpr (grow (m.rankNonneg _) _)))
  refine ⟨same, (m.satEq (left w n) same).trans (m.closed nw), low, ?_, ?_⟩
  · intro bad
    have high := Scale.positive positive (show ¬ m.rank g ≤ 0 by rw [same]; exact pos)
    exact high (cancelL (c := twice (d*m.rank g)) (by rw [addZero]; exact chain bad (twiceMono low)))
  · intro t wins
    exact wins w nw (refl _)

theorem Threshold.no_overlap (test : m.Threshold n d) (positive : ¬ d ≤ 0)
    (nw : m.Neutral w) (nz : m.Neutral z) (site : m.Ideal k d)
    (cover : w ∩ (z ∪ k) ≤ n) : m.rank w = 0 := by
  cases cut (m.rank w) 0 with
  | inl low => exact antisymm low (m.rankNonneg _)
  | inr high =>
    have bad := one_fee_obstruction positive nw nz site cover high
    obtain ⟨t, _, win⟩ := (test _ (right w n)).mpr bad.2.2.2.1
    exact False.elim (bad.2.2.2.2 t win)

/-- Among three neutral half-rank marks at independent sites, pairwise
rank-zero intersections are necessary and sufficient for exactness
of the numerical comparison on all admissible layers. -/
theorem threshold_iff (positive : ¬ d ≤ 0) (nx : m.Neutral x) (ny : m.Neutral y) (nz : m.Neutral z)
    (hx : twice (m.rank x) = m.rank roof) (hy : twice (m.rank y) = m.rank roof)
    (hz : twice (m.rank z) = m.rank roof)
    (ci : m.Ideal i d) (cj : m.Ideal j d) (ck : m.Ideal k d) (sites : m.Sites i j k) :
    m.Threshold ((x ∪ i) ∩ (y ∪ j) ∩ (z ∪ k)) d ↔
      m.rank (x ∩ y) = 0 ∧ m.rank (y ∩ z) = 0 ∧ m.rank (z ∩ x) = 0 := by
  constructor
  · intro test
    refine ⟨test.no_overlap positive (m.neutralPair nx ny).1 nz ck ?_,
      test.no_overlap positive (m.neutralPair ny nz).1 nx ci ?_,
      test.no_overlap positive (m.neutralPair nz nx).1 ny cj ?_⟩
    · exact below (trans (left _ _) (restrict (west x i) (west y j))) (right _ _)
    · exact below (below (right _ _) (trans (left _ _) (trans (left _ _) (west y j))))
        (trans (left _ _) (trans (right _ _) (west z k)))
    · exact below (below (trans (left _ _) (trans (right _ _) (west x i))) (right _ _))
        (trans (left _ _) (trans (left _ _) (west z k)))
  · rintro ⟨xy, yz, zx⟩ g _
    let c : m.Three d := ⟨x, y, z, i, j, k, positive, nx, ny, nz, hx, hy, hz,
      xy, yz, zx, ci, cj, ck, sites⟩
    exact c.single_threshold g

end Marked.Geometry

namespace Marked.Geometry
open Frame Amount Scale

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {x z k : L} {d : K}

/-- Repeat the first mark and leave the third transverse. The restricted
first mark reaches the numerical cap, yet its saturation is neutral.
The other two site layers may be arbitrary. -/
theorem repeated_mark (i j : L) (positive : ¬ d ≤ 0) (nx : m.Neutral x) (nz : m.Neutral z)
    (pos : ¬ m.rank x ≤ 0) (half : twice (m.rank x) = m.rank roof)
    (apart : m.rank (x ∩ z) = 0) (site : m.Ideal k d) :
    let n := (x ∪ i) ∩ (x ∪ j) ∩ (z ∪ k)
    let g := x ∩ n
    m.rank g = m.rank x ∧ m.sat g = x ∧ m.height g = d*m.rank g ∧
      twice (margin (d*m.rank g) (m.height g)) = d*m.rank roof ∧
      (¬ triple (d*m.rank g) ≤ twice (m.height g)) ∧
      ∀ t, ¬ (∀ v, m.Neutral v → ¬ m.bid t g ≤ m.bid t (v ∩ n)) := by
  intro n g
  have inside : x ∩ (z ∪ k) ≤ n :=
    below (trans (left _ _) (below (west x i) (west x j))) (right _ _)
  have test := one_fee_obstruction positive nx nz site inside pos
  have meet : g = x ∩ (z ∪ k) :=
    unique (below (left _ _) (trans (right x n) (right _ _))) (below (left _ _) inside)
  have size : m.rank g = m.rank x := test.1
  have cost : m.height g = d*m.rank g := by
    rw [size, meet, m.onMark site nx nz, apart, subZero]
  refine ⟨size, test.2.1, cost, ?_, test.2.2.2⟩
  have same (a : K) : margin a a = a := subEq (comm _ _)
  rw [cost, same, size, ← mulTwice, half]

/-- In positive ambient rank, duplicating one mark destroys exactness
even when all site laws are preserved. -/
theorem Three.duplicate_failure (c : m.Three d) (pos : ¬ m.rank roof ≤ 0) :
    ¬ m.Threshold (c.A ∩ (c.x ∪ c.j) ∩ c.C) d := by
  intro full
  have bad := (threshold_iff c.positive c.nx c.nx c.nz c.hx c.hx c.hz
    c.ci c.cj c.ck c.sites).mp full
  have eq := bad.1
  rw [meetLe (selfLe _)] at eq
  have top := c.hx
  rw [eq, twice, zeroAdd] at top
  exact pos (by rw [← top]; exact refl _)

end Marked.Geometry

namespace Marked.Geometry.Three
open Frame Amount Scale

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {d : K} (c : m.Three d) {g : L}

/-- Given a genuine equality case, keeping the sites and changing
just the second mark produces identical rank and height but the
opposite answer to the strict comparison. -/
theorem same_numbers (inside : g ≤ c.marked) (pos : ¬ m.rank g ≤ 0)
    (cap : twice (margin (d*m.rank g) (m.height g)) = d*m.rank roof) :
    let n := c.A ∩ (c.x ∪ c.j) ∩ c.C
    let other := c.x ∩ n
    m.rank g = m.rank other ∧ m.height g = m.height other ∧
      c.Beats (triple d) g ∧
      (∀ t, ¬ (∀ w, m.Neutral w → ¬ m.bid t other ≤ m.bid t (w ∩ n))) := by
  intro n other
  have sharp := (c.sharp inside).mp cap
  have twiceSame := sharp.1.trans c.hx.symm
  have rank := antisymm (cancelTwice (a := m.rank g) (b := m.rank c.x)
    (by rw [twiceSame]; exact refl _)) (cancelTwice (by rw [twiceSame]; exact refl _))
  have positive : ¬ m.rank c.x ≤ 0 := by rw [← rank]; exact pos
  have repeatCase := repeated_mark c.i c.j c.positive c.nx c.nz positive c.hx
    (by rw [meetSwap]; exact c.zx) c.ck
  have eq : m.rank g = m.rank other := rank.trans repeatCase.1.symm
  have paid : m.height g = m.height other :=
    sharp.2.1.trans ((congrArg (d * ·) eq).trans repeatCase.2.2.1.symm)
  refine ⟨eq, paid, (c.at_turn_iff g).mpr ?_, repeatCase.2.2.2.2.2⟩
  rw [eq, paid]
  exact repeatCase.2.2.2.2.1

end Marked.Geometry.Three

/-! ## A strict lower bound on twice the gain -/

namespace Marked.Measurement

/-- Decide whether twice the gain strictly exceeds the requested lower bound q.
All five arguments refer to the same candidate. -/
def clears (n d r h q : UInt64) : UInt64 :=
  if (1 ≤ n ∧ n ≤ 2147483647) ∧ (1 ≤ d ∧ d ≤ 2147483647) ∧
      r ≤ n ∧ h ≤ 9223372036854775807 then
    let p := d*r
    if h < p then 0 else
    if p < q then 0 else
    let surplus := h-p
    let t := surplus+surplus
    if t < p then
      if t+d*n < p+p then 0 else
      if t+q < p then 1 else 0
    else 0
  else 0

theorem clears_eq (n d r h q : UInt64) :
    clears n d r h q =
    if (1 ≤ n ∧ n ≤ 2147483647) ∧ (1 ≤ d ∧ d ≤ 2147483647) ∧
        r ≤ n ∧ h ≤ 9223372036854775807 then
      if h < d*r then 0 else
      if d*r < q then 0 else
      if (h-d*r)+(h-d*r) < d*r then
        if (h-d*r)+(h-d*r)+d*n < d*r+d*r then 0 else
        if (h-d*r)+(h-d*r)+q < d*r then 1 else 0
      else 0
    else 0 := rfl

/-- Both possible results are specified, including out-of-range arguments. -/
def Answers (v : Nat) (p : Prop) := (v = 1 ∧ p) ∨ (v = 0 ∧ ¬ p)

theorem Answers.yes {v : Nat} {p : Prop} (h : Answers v p) : v = 1 ↔ p := by
  rcases h with ⟨eq, a⟩ | ⟨eq, a⟩
  · exact ⟨fun _ => a, fun _ => eq⟩
  · rw [eq]
    exact ⟨fun e => False.elim (Nat.noConfusion e), fun k => False.elim (a k)⟩

theorem Answers.no {v : Nat} {p : Prop} (h : Answers v p) : v = 0 ↔ ¬ p := by
  rcases h with ⟨eq, a⟩ | ⟨eq, a⟩
  · rw [eq]
    exact ⟨fun e => False.elim (Nat.noConfusion e), fun k => False.elim (k a)⟩
  · exact ⟨fun _ => a, fun _ => eq⟩

theorem restrictGoal {n d r h q : Nat} (yes : Qualifies n d r h q) : q ≤ d*r := by
  cases Nat.le_total q (d*r) with
  | inl ok => exact ok
  | inr high =>
    exact False.elim (Nat.not_lt.mpr (Nat.add_le_add (twiceMono yes.2.1.1) high) yes.2.2)

theorem compareCandidate {n d r h : UInt64} (q : UInt64)
    (a : admitted n.toNat d.toNat r.toNat h.toNat) :
    Answers (clears n d r h q).toNat (Qualifies n.toNat d.toNat r.toNat h.toNat q.toNat) := by
  rw [clears_eq, ite_eq_left ((checked n d r h).mpr a)]
  have rank := Fits.init (Nat.le_trans a.2.2.1 a.1.2)
  have degree := Fits.init a.2.1.2
  have height := Fits.init a.2.2.2
  have p := degree.mul rank (by decide)
  by_cases small : h < d*r
  · rw [ite_eq_left small]
    exact Or.inr ⟨rfl, fun good => Nat.not_le.mpr ((height.lt p).mp small) good.2.1.1⟩
  rw [ite_eq_right small]
  have low := Nat.le_of_not_gt (fun t => small ((height.lt p).mpr t))
  by_cases large : d*r < q
  · rw [ite_eq_left large]
    have gt := (UInt64.lt_iff_toNat_lt).mp large
    rw [p.read] at gt
    exact Or.inr ⟨rfl, fun good => Nat.not_le.mpr gt (restrictGoal good)⟩
  rw [ite_eq_right large]
  have range : q.toNat ≤ (d*r).toNat := Nat.le_of_not_gt large
  rw [p.read] at range
  have gap := height.subtract p low (by decide)
  have budget := gap.add gap (by decide)
  have test : (h-d*r)+(h-d*r) < d*r ↔ twice h.toNat < triple (d.toNat*r.toNat) :=
    (budget.lt p).trans (gap_iff low 0 _)
  by_cases win : (h-d*r)+(h-d*r) < d*r
  · rw [ite_eq_left win]
    have cap := Nat.le_trans (Nat.le_of_lt ((budget.lt p).mp win)) p.bound
    have short : Fits ((h-d*r)+(h-d*r)) (twice (h.toNat - d.toNat*r.toNat))
        (2147483647*2147483647) := ⟨budget.read, cap⟩
    have z := degree.mul (Fits.init a.1.2) (by decide)
    have sum := short.add z (by decide)
    have two := p.add p (by decide)
    have wallTest := (sum.lt two).trans (gap_iff low _ _)
    by_cases bad : (h-d*r)+(h-d*r)+d*n < d*r+d*r
    · rw [ite_eq_left bad]
      exact Or.inr ⟨rfl, fun good => Nat.not_le.mpr (wallTest.mp bad) good.2.1.2⟩
    rw [ite_eq_right bad]
    have wall := Nat.le_of_not_gt (fun t => bad (wallTest.mpr t))
    have full := short.add (Fits.init (Nat.le_trans range p.bound)) (by decide)
    have strict := (full.lt p).trans (gap_iff low _ _)
    by_cases rich : (h-d*r)+(h-d*r)+q < d*r
    · rw [ite_eq_left rich]
      exact Or.inl ⟨rfl, a, ⟨low, wall⟩, strict.mp rich⟩
    · rw [ite_eq_right rich]
      exact Or.inr ⟨rfl, fun good => rich (strict.mpr good.2.2)⟩
  · rw [ite_eq_right win]
    exact Or.inr ⟨rfl, fun good => win (test.mpr
      (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) good.2.2))⟩

/-- Agreement on every unsigned input with the unbounded natural-number test. -/
theorem all_words (n d r h q : UInt64) :
    Answers (clears n d r h q).toNat (Qualifies n.toNat d.toNat r.toNat h.toNat q.toNat) := by
  by_cases a : (1 ≤ n ∧ n ≤ 2147483647) ∧ (1 ≤ d ∧ d ≤ 2147483647) ∧
        r ≤ n ∧ h ≤ 9223372036854775807
  · exact compareCandidate q ((checked _ _ _ _).mp a)
  · rw [clears_eq, ite_eq_right a]
    exact Or.inr ⟨rfl, fun good => a ((checked _ _ _ _).mpr good.1)⟩

end Marked.Measurement

namespace Marked.Measurement
open Frame Amount Scale

theorem cost_test (n d r h q : UInt64) :
    let p := d.toNat*r.toNat
    let z := d.toNat*n.toNat
    let target := admitted n.toNat d.toNat r.toNat h.toNat ∧
      (∃ base i j k, Costs p z h.toNat base i j k) ∧ twice h.toNat + q.toNat < triple p
    ((clears n d r h q).toNat = 1 ↔ target) ∧
    ((clears n d r h q).toNat = 0 ↔ ¬ target) := by
  intro p z target
  have e := all_words n d r h q
  have rule : Qualifies n.toNat d.toNat r.toNat h.toNat q.toNat ↔ target := by
    constructor
    · rintro ⟨ok, valid, win⟩
      exact ⟨ok, (exact_projection (Nat.mul_le_mul_left d.toNat ok.2.2.1)).mpr valid, win⟩
    · rintro ⟨ok, ⟨_, _, _, _, model⟩, win⟩
      exact ⟨ok, model.project, win⟩
  exact ⟨e.yes.trans rule, e.no.trans ⟨fun f t => f (rule.mpr t), fun f t => f (rule.mp t)⟩⟩

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {a : K} (c : m.Three a) (e : UnitScale K)
  {n d r h : UInt64} {g : L}

theorem margin_test (head : Header n.toNat d.toNat) (unit : e.read (d.toNat*n.toNat) = a*m.rank roof)
    (sample : Sample c e g n.toNat d.toNat r.toNat h.toNat) (q : UInt64) :
    (clears n d r h q).toNat = 1 ↔ ¬ margin (a*m.rank g) (m.height g) ≤ e.read q.toNat := by
  have order := e.order (triple (d.toNat*r.toNat)) (twice h.toNat + q.toNat)
  rw [e.three, e.add, e.double, sample.2.2.2.1, sample.2.2.2.2, comm (twice _)] at order
  have rule := (all_words n d r h q).yes
  constructor
  · intro test fail
    exact Nat.not_le.mpr (rule.mp test).2.2 (order.mp ((subLe _ _ _).mp fail))
  · intro win
    have facts := encoded c e head unit sample
    exact rule.mpr ⟨facts.1, facts.2, Nat.lt_of_not_le (fun bad =>
      win ((subLe _ _ _).mpr (order.mpr bad)))⟩

theorem single_price_test (head : Header n.toNat d.toNat)
    (unit : e.read (d.toNat*n.toNat) = a*m.rank roof)
    (sample : Sample c e g n.toNat d.toNat r.toNat h.toNat) :
    (clears n d r h 0).toNat = 1 ↔ ∃ t, ¬ t ≤ 0 ∧ c.Beats t g := by
  have rule := (all_words n d r h 0).yes
  have facts := encoded c e head unit sample
  refine Iff.trans ?_ (at_sample c e sample)
  exact ⟨fun h => (rule.mp h).2.2, fun gain => rule.mpr ⟨facts.1, facts.2, gain⟩⟩

/-- A numerical lower bound on twice the gain transfers to any supplied
realization of the optimal core in this same configuration. -/
theorem image_bound {Q : Type} {s : L} {u : K} {q : UInt64} (sub : Q → L)
    (half : twice u = triple a) (opt : m.Step u c.marked s) (image : ∃ x, sub x = m.sat s)
    (head : Header n.toNat d.toNat) (unit : e.read (d.toNat*n.toNat) = a*m.rank roof)
    (sample : Sample c e g n.toNat d.toNat r.toNat h.toNat) (yes : (clears n d r h q).toNat = 1) :
    ∃ x, sub x = m.sat s ∧ ¬ m.height (sub x) ≤ e.read q.toNat ∧
      ¬ a*m.rank (sub x) ≤ e.read q.toNat ∧
      ¬ a*m.rank roof ≤ e.read q.toNat + a*m.rank (sub x) := by
  have good := (margin_test c e head unit sample q).mp yes
  have strict := ((all_words _ _ _ _ _).yes.mp yes).2.2
  have gain := (at_sample c e sample).mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) strict)
  obtain ⟨x, hx, _, base, lo, hi⟩ := c.read_core sub half opt image sample.1 ((c.single_threshold g).mp gain)
  exact ⟨x, hx, fun t => good (chain base t), fun t => good (chain lo t),
    fun t => good ((translate _ _ _).mp (chain hi t))⟩

/-- For any sequence of prices in increasing order and any fixed requested
margin, the qualifying optimal layers occupy an interval of indices. -/
theorem interval_test (q : UInt64) (price : Nat → K) (layers : Nat → L) (ranks heights : Nat → UInt64)
    (head : Header n.toNat d.toNat) (unit : e.read (d.toNat*n.toNat) = a*m.rank roof)
    (rising : ∀ i j, i ≤ j → price i ≤ price j)
    (opt : ∀ i, m.Step (price i) c.marked (layers i))
    (exact : ∀ i, Sample c e (layers i) n.toNat d.toNat (ranks i).toNat (heights i).toNat)
    (i j k : Nat) (ij : i ≤ j) (jk : j ≤ k) :
    let yes := fun t => (clears n d (ranks t) (heights t) q).toNat = 1
    yes i → yes k → yes j := by
  intro yes first last
  have link (p : Nat) := margin_test c e head unit (exact p) q
  exact (link j).mpr (c.interval (opt i) (opt j) (opt k) (rising _ _ ij)
    (rising _ _ jk) ((link i).mp first) ((link k).mp last))

end Marked.Measurement

namespace Marked.Measurement
open Frame Amount

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {a : K} (c : m.Three a) (e : UnitScale K)
  {n d r h : UInt64} {g : L}

/-- A single test answers the quantitative question over every positive price. -/
theorem at_any_price (head : Header n.toNat d.toNat)
    (unit : e.read (d.toNat*n.toNat) = a*m.rank roof)
    (sample : Sample c e g n.toNat d.toNat r.toNat h.toNat) (q : UInt64) :
    (clears n d r h q).toNat = 1 ↔ ∃ t, ¬ t ≤ 0 ∧ c.Exceeds t (e.read q.toNat) g :=
  (margin_test c e head unit sample q).trans (c.price_test g _).symm

/-- Two endpoint tests certify an entire price interval whenever the two
required margins are represented in the given unit. -/
theorem throughout (head : Header n.toNat d.toNat)
    (unit : e.read (d.toNat*n.toNat) = a*m.rank roof)
    (sample : Sample c e g n.toNat d.toNat r.toNat h.toNat)
    {u v q : K} (order : u ≤ v) (left right : UInt64)
    (low : e.read left.toNat = q+(triple a-u)*m.rank g)
    (high : e.read right.toNat = q+(v-triple a)*(m.rank roof-m.rank g)) :
    ((clears n d r h left).toNat = 1 ∧ (clears n d r h right).toNat = 1) ↔
      ∀ t, u ≤ t → t ≤ v → c.Exceeds t q g := by
  have l := margin_test c e head unit sample left
  have b := margin_test c e head unit sample right
  rw [low] at l
  rw [high] at b
  exact Iff.trans ⟨fun h => ⟨l.mp h.1, b.mp h.2⟩,
    fun h => ⟨l.mpr h.1, b.mpr h.2⟩⟩ (c.closed_band g q order).symm

/-- A numerical extremum over the entire input rectangle. A valid header
has one common maximizer for every requested lower bound. -/
theorem best_row (head : Header n.toNat d.toNat) :
    ∃ k : UInt64, Middle n.toNat k.toNat ∧ ∀ q : UInt64,
      ((∃ x y, (clears n d x y q).toNat = 1) ↔ q.toNat < d.toNat*k.toNat) ∧
      ((clears n d k (d*k) q).toNat = 1 ↔ q.toNat < d.toNat*k.toNat) := by
  obtain ⟨k, mid⟩ := middle_word head
  refine ⟨k, mid, ?_⟩
  intro q
  obtain ⟨all, single⟩ := one_row head mid q.toNat
  refine ⟨⟨?_, ?_⟩, (all_words _ _ _ _ _).yes.trans single⟩
  · rintro ⟨x, y, win⟩
    exact all.mp ⟨x, y, (all_words _ _ _ _ _).yes.mp win⟩
  · intro test
    exact ⟨k, d*k, (all_words _ _ _ _ _).yes.mpr (single.mpr test)⟩

end Marked.Measurement

/-! ## Testing a measured maximizing layer -/

namespace Marked.Measurement
open Frame Amount Scale

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {a u : K} (c : m.Three a) (e : UnitScale K)
  {n d r h : UInt64} {s : L}

/-- A supplied optimizer is tested at its own price, with no division
and no assumption that the breakpoint lies on the price grid. -/
theorem optimizer_test (head : Header n.toNat d.toNat)
    (unit : e.read (d.toNat*n.toNat) = a*m.rank roof) (opt : m.Step u c.marked s)
    (read : Sample c e s n.toNat d.toNat r.toNat h.toNat) :
    ((clears n d r h 0).toNat = 1 ↔ ¬ m.Neutral (m.sat s)) ∧
    ((clears n d r h 0).toNat = 0 ↔
      ((¬ triple a ≤ twice u) ∧ s = floor) ∨ (triple a ≤ twice u ∧ s = c.marked)) := by
  have yes := single_price_test c e head unit read
  have valid := encoded c e head unit read
  refine ⟨yes.trans (c.positive_core opt).symm, ?_⟩
  refine Iff.trans (all_words _ _ _ _ _).no (Iff.trans ?_ (c.core_test opt).2)
  constructor
  · intro no
    apply (c.core_test opt).1.mpr
    cases cut (triple (a*m.rank s)) (twice (m.height s)) with
    | inl h => exact h
    | inr h =>
      have win := (at_sample c e read).mpr ((c.single_threshold _).mpr h)
      exact False.elim (no ⟨valid.1, valid.2, win⟩)
  · intro neutral test
    exact (c.positive_core opt).mpr (yes.mp ((all_words _ _ _ _ _).yes.mpr test)) neutral

/-- At the breakpoint a single measurement decides the complete zero-height case. -/
theorem zero_everywhere (head : Header n.toNat d.toNat)
    (unit : e.read (d.toNat*n.toNat) = a*m.rank roof) (half : twice u = triple a)
    (opt : m.Step u c.marked s) (read : Sample c e s n.toNat d.toNat r.toNat h.toNat) :
    let zero := (clears n d r h 0).toNat = 0
    (zero ↔ ∀ v x, m.Step v c.marked x → m.Neutral (m.sat x)) ∧
    (zero ↔ ∀ v,
      (¬ triple a ≤ twice v → m.Step v c.marked floor) ∧
      (triple a ≤ twice v → m.Step v c.marked c.marked)) := by
  have eq := (optimizer_test c e head unit opt read).2.trans (c.core_test opt).2.symm
  obtain ⟨f, g⟩ := c.all_prices half opt
  exact ⟨eq.trans f, eq.trans g⟩

/-- The measured strict excess gives three simultaneous lower bounds
on pairs of local savings at the saturation of the very same row. -/
theorem savings_test {q : UInt64} (head : Header n.toNat d.toNat)
    (unit : e.read (d.toNat*n.toNat) = a*m.rank roof)
    (read : Sample c e s n.toNat d.toNat r.toNat h.toNat) (win : (clears n d r h q).toNat = 1) :
    let w := m.sat s
    let x := Geometry.Three.saving m a w c.x c.i
    let y := Geometry.Three.saving m a w c.y c.j
    let z := Geometry.Three.saving m a w c.z c.k
    (¬ x+y ≤ e.read q.toNat) ∧ (¬ y+z ≤ e.read q.toNat) ∧ (¬ z+x ≤ e.read q.toNat) := by
  have excess := (margin_test c e head unit read q).mp win
  obtain ⟨l, b, r⟩ := c.pair_savings read.1
  exact ⟨fun h => excess (chain l h), fun h => excess (chain b h), fun h => excess (chain r h)⟩

end Marked.Measurement

namespace Marked.Measurement
open Frame Amount

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {a : K} (c : m.Three a) (e : UnitScale K)
  {n d r h : UInt64} {g : L}

/-- Quantitative readback for the same saturation. The image is an
explicit input. The integer difference is recovered without rounding. -/
theorem exact_result {Q : Type} (sub : Q → L) (image : ∃ x, sub x = m.sat g)
    (head : Header n.toNat d.toNat) (unit : e.read (d.toNat*n.toNat) = a*m.rank roof)
    (read : Sample c e g n.toNat d.toNat r.toNat h.toNat)
    (k : Nat) (mid : Middle n.toNat k) (q : UInt64) :
    (clears n d r h q).toNat = 1 ↔
      ∃ x delta, sub x = m.sat g ∧ q.toNat < delta ∧ delta ≤ d.toNat*k ∧
        twice h.toNat+delta = triple (d.toNat*r.toNat) ∧
        e.read delta = margin (a*m.rank g) (m.height g) ∧
        (¬ e.read 1 ≤ 0) ∧ e.read 1 ≤ e.read delta ∧ e.read delta ≤ m.height (sub x) ∧
        e.read delta ≤ a*m.rank (sub x) ∧ e.read delta + a*m.rank (sub x) ≤ a*m.rank roof := by
  have yes := (all_words n d r h q).yes
  constructor
  · intro test
    have rich := (yes.mp test).2.2
    have low := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) rich
    obtain ⟨x, delta, info⟩ := calibrated_image c e sub image unit read mid low
    rw [← info.2.2.2.1] at rich
    exact ⟨x, delta, info.1, Nat.lt_of_not_le (fun bad =>
      Nat.not_lt.mpr (Nat.add_le_add_left bad _) rich), info.2.2⟩
  · rintro ⟨_, delta, info⟩
    have facts := encoded c e head unit read
    apply yes.mpr
    exact ⟨facts.1, facts.2, by rw [← info.2.2.2.1]; exact Nat.add_lt_add_left info.2.1 _⟩

/-- A positive answer leaves strictly more than the requested amount in
the scaled rank budget, even after charging all earlier steps. -/
theorem reserve_test {q : UInt64} (head : Header n.toNat d.toNat)
    (unit : e.read (d.toNat*n.toNat) = a*m.rank roof) (p spent : Nat → K) (layers rivals : Nat → L)
    (time : ∀ i, ¬ p (i+1) ≤ p i)
    (opt : ∀ i, m.Step (p i) c.marked (layers i))
    (inside : ∀ i, rivals i ≤ c.marked)
    (charge : ∀ i, spent (i+1) = spent i ∨
      (p (i+1)-p i)*(spent (i+1)-spent i) ≤
        m.value (p (i+1)) (rivals i) - m.value (p (i+1)) (layers i))
    (t : Nat) (read : Sample c e (layers t) n.toNat d.toNat r.toNat h.toNat)
    (yes : (clears n d r h q).toNat = 1) :
    ¬ a*m.rank roof ≤ (a*(spent t - spent 0) + a*m.rank (layers 0)) + e.read q.toNat := by
  intro bad
  have limit := rank_reserve c p spent layers rivals time opt inside charge t
    (refl (margin (a*m.rank (layers t)) (m.height (layers t))))
  rw [comm] at limit
  exact (margin_test c e head unit read q).mp yes (cancelL (chain limit bad))

end Marked.Measurement

/-! ## Numerical certificates for a specified image -/

namespace Marked.Measurement
open Frame Amount

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {Q E : Type} [Zero E] [LE E] (f : HeightMap m Q E)
  {x : Q} {g s : L} {a u : K} (c : m.Three a) (e : UnitScale K)
  {n d r h : UInt64}

/-- With an optimizer on the grid, zero height of an actual preimage
is decidable by one comparison. This holds at every price. -/
theorem height_test (head : Header n.toNat d.toNat) (unit : e.read (d.toNat*n.toNat) = a*m.rank roof)
    (opt : m.Step u c.marked s) (image : f.sub x = m.sat s)
    (read : Sample c e s n.toNat d.toNat r.toNat h.toNat) :
    ((clears n d r h 0).toNat = 0 ↔ f.ht x = 0) ∧
    ((clears n d r h 0).toNat = 1 ↔ f.ht x ≠ 0) := by
  have rule := optimizer_test c e head unit opt read
  have eq := f.zero_iff image
  exact ⟨rule.2.trans (f.optimizer_zero c opt image).symm,
    rule.1.trans ⟨fun win zero => win (eq.mp zero), fun win neutral => win (eq.mpr neutral)⟩⟩

/-- A measured competitor at the breakpoint can certify a distinct
image. Only the competitor needs an exact pair of word measurements. -/
theorem height_certificate (head : Header n.toNat d.toNat)
    (unit : e.read (d.toNat*n.toNat) = a*m.rank roof)
    (half : twice u = triple a) (opt : m.Step u c.marked s) (image : f.sub x = m.sat s)
    (read : Sample c e g n.toNat d.toNat r.toNat h.toNat)
    (k : Nat) (mid : Middle n.toNat k) (q : UInt64) :
    (clears n d r h q).toNat = 1 ↔
      ∃ delta, q.toNat < delta ∧ delta ≤ d.toNat*k ∧ twice h.toNat+delta = triple (d.toNat*r.toNat) ∧
        e.read delta = margin (a*m.rank g) (m.height g) ∧
        f.ht x ≠ 0 ∧ f.ht x ≠ f.infinity ∧ f.lift (e.read delta) ≤ f.ht x ∧
        e.read delta ≤ a*m.rank (f.sub x) ∧ e.read delta + a*m.rank (f.sub x) ≤ a*m.rank roof := by
  have yes := (all_words n d r h q).yes
  constructor
  · intro test
    have rich := (yes.mp test).2.2
    have low := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) rich
    obtain ⟨delta, info⟩ := f.lower_bound c e unit read mid low half opt image
    rw [← info.2.2.1] at rich
    exact ⟨delta, Nat.lt_of_not_le (fun bad =>
      Nat.not_lt.mpr (Nat.add_le_add_left bad _) rich), info.2⟩
  · rintro ⟨_, info⟩
    have facts := encoded c e head unit read
    apply yes.mpr
    exact ⟨facts.1, facts.2, by rw [← info.2.2.1]; exact Nat.add_lt_add_left info.1 _⟩

end Marked.Measurement

namespace Marked.Measurement
open Frame Amount

variable {L K : Type} [Frame L] [Scale K] {m : Geometry L K}
  {Q E : Type} [Zero E] [LE E] (f : HeightMap m Q E)
  {x : Q} {g s : L} {a u : K} (c : m.Three a) (e : UnitScale K)
  {n d r h : UInt64}
  (head : Header n.toNat d.toNat) (unit : e.read (d.toNat*n.toNat) = a*m.rank roof)

include head unit

/-- A fixed comparison layer needs only the endpoints in the image. -/
theorem image_test (bottom : ∃ q, f.sub q = floor) (top : ∃ q, f.sub q = roof)
    (half : twice u = triple a) (read : Sample c e g n.toNat d.toNat r.toNat h.toNat) :
    (clears n d r h 0).toNat = 1 ↔ ∃ v, ¬ v ≤ 0 ∧ f.WinsOn c.marked v g :=
  (single_price_test c e head unit read).trans (f.image_prices c bottom top half g).symm

/-- For an existence test, a single preimage of a measured maximizing
layer suffices, without separate assumptions on either endpoint. -/
theorem existence_test (half : twice u = triple a) (opt : m.Step u c.marked s)
    (image : f.sub x = m.sat s) (read : Sample c e s n.toNat d.toNat r.toNat h.toNat) :
    (clears n d r h 0).toNat = 1 ↔ ∃ y, y ≤ c.marked ∧ f.WinsOn c.marked u y :=
  (height_test f c e head unit opt image read).2.trans (f.image_criterion c half opt image).symm

end Marked.Measurement
