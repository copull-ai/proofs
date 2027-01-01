set_option genInjectivity false
-- SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
-- SPDX-FileCopyrightText: 2027 Natsuki Yamaguchi
-- Copull  https://copull.ai  https://github.com/copull-ai/proofs

/- A price bound for the inverse map in a configuration degeneration.
   The geometric input is the squared trace bound and the size bound.
   All powers, comparisons and stream updates below use integers or
   nonnegative quantities with the displayed algebraic laws. -/

namespace Budget

class Weights (R : Type) [LE R] [Mul R] [Add R] where
  num : Nat → R
  refl : ∀ x : R, x ≤ x
  trans : ∀ {x y z : R}, x ≤ y → y ≤ z → x ≤ z
  liftLe : ∀ {i j : Nat}, i ≤ j → num i ≤ num j
  reflect : ∀ {i j : Nat}, num i ≤ num j → i ≤ j
  liftAdd : ∀ i j, num (i+j) = num i + num j
  liftMul : ∀ i j, num (i*j) = num i * num j
  unit : ∀ x : R, num 1 * x = x
  comm : ∀ x y : R, x * y = y * x
  assoc : ∀ x y z : R, x * y * z = x * (y * z)
  dist : ∀ x y z : R, x * (y + z) = x * y + x * z
  addLe : ∀ {x y u v : R}, x ≤ y → u ≤ v → x + u ≤ y + v
  mulLe : ∀ {x y u v : R}, x ≤ y → u ≤ v → x * u ≤ y * v
  cancelAdd : ∀ {x y z : R}, x + z ≤ y + z → x ≤ y
  cancelScale : ∀ {i : Nat} {x y : R}, 0 < i → num i * x ≤ num i * y → x ≤ y
  compareSq : ∀ {x y : R}, x*x ≤ y*y → x ≤ y

open Weights
variable {R : Type} [LE R] [Mul R] [Add R] [Weights R]

noncomputable def power (x : R) : Nat → R
  | 0 => num 1
  | k+1 => power x k * x

def upper (x : R) (k u : Nat) : Prop :=
  num 10000 * power x k ≤ num u

/-- Here m is the relative number of available product terms.
    A success guarantee of at least two to the negative s accounts
    for the first factor in the final inequality. -/
def inputs (r w m : R) (p s t : Nat) : Prop :=
  r*r = num 2 ∧ w + num 2 * r = num 4 ∧
  power (num 2) (27*p) * power m 32 ≤ num 1 ∧
  num 1 ≤ power (num 2) s * power w t * m

end Budget

namespace Budget
open Weights

variable {R : Type} [LE R] [Mul R] [Add R] [Weights R]

theorem rightUnit (x : R) : x * num 1 = x := by rw [comm, unit]

theorem regroup (a b c d : R) : a * b * (c * d) = a * c * (b * d) := by
  rw [assoc, ← assoc b, comm b c, assoc c, ← assoc]

theorem next (x : R) (k : Nat) : power x (k+1) = power x k * x := rfl

theorem join (x : R) (a b : Nat) :
    power x (a+b) = power x a * power x b := by
  induction b with
  | zero => exact (rightUnit (power x a)).symm
  | succ b ih =>
    rw [Nat.add_succ, next, ih, next x b, assoc]

theorem block (x : R) (a b : Nat) :
    power (power x a) b = power x (a*b) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [next, ih, Nat.mul_succ, join]

theorem splitPower (x y : R) (k : Nat) :
    power (x*y) k = power x k * power y k := by
  induction k with
  | zero => exact (unit (num 1 : R)).symm
  | succ k ih => rw [next, ih, next x, next y, regroup]

theorem raise {x y : R} (k : Nat) (h : x ≤ y) : power x k ≤ power y k := by
  induction k with
  | zero => exact refl _
  | succ k ih => exact mulLe ih h

theorem embed (a k : Nat) : power (num a : R) k = num (a^k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [next, ih, Nat.pow_succ, liftMul]

theorem twoLe {a b : Nat} (h : a ≤ b) :
    power (num 2 : R) a ≤ power (num 2) b := by
  rw [embed, embed]
  exact liftLe (Nat.pow_le_pow_right (by decide) h)

theorem erase {x y : R} (k : Nat)
    (h : power (num 2) k * x ≤ power (num 2) k * y) : x ≤ y := by
  rw [embed] at h
  exact cancelScale (Nat.pow_pos (by decide)) h

theorem scaled (a b : Nat) (x : R) :
    num a * (num b * x) = num (a*b) * x := by rw [← assoc, ← liftMul]

/-- Clear the square root before doing any integer rounding. -/
theorem first {r w : R} (sq : r*r = num 2) (defn : w + num 2 * r = num 4) :
    upper w 1 11716 := by
  have bound : num 7071 ≤ num 5000 * r := by
    apply compareSq
    rw [regroup, sq, ← liftMul, ← liftMul, ← liftMul]
    exact liftLe (by decide)
  have cut : num 28284 ≤ num 10000 * (num 2 * r) := by
    have d := mulLe (refl (num 4 : R)) bound
    rw [← liftMul, scaled] at d
    rw [scaled]
    exact d
  have value : num 10000 * w + num 10000 * (num 2 * r) = num 40000 := by
    rw [← dist, defn, ← liftMul]
  change num 10000 * (num 1 * w) ≤ num 11716
  rw [unit]
  apply cancelAdd (z := num 28284)
  have h := addLe (refl (num 10000 * w)) cut
  rw [value] at h
  rw [← liftAdd]
  exact h

theorem advance {w : R} {i j a b c : Nat} (x : upper w i a) (y : upper w j b)
    (ok : a*b ≤ 10000*c) : upper w (i+j) c := by
  have h := trans (mulLe x y) (show (num a : R) * num b ≤ num 10000 * num c by
    rw [← liftMul, ← liftMul]
    exact liftLe ok)
  rw [regroup, ← join, assoc] at h
  exact cancelScale (by decide) h

/-- A directed upper bound. Each row is checked on natural numbers. -/
theorem price {r w : R} (sq : r*r = num 2) (defn : w + num 2 * r = num 4) :
    upper w 35 2557201 := by
  have a := first sq defn
  have b := advance (c:=13727) a a (by decide)
  have c := advance (c:=18844) b b (by decide)
  have d := advance (c:=35510) c c (by decide)
  have e := advance (c:=126097) d d (by decide)
  have f := advance (c:=1590046) e e (by decide)
  have g := advance (c:=2182657) f b (by decide)
  exact advance g a (by decide)

theorem prices {w : R} (paid : upper w 35 2557201) :
    power w 35 ≤ power (num 2) 8 ∧ ¬ power (num 2) 8 ≤ power w 35 := by
  have check : num 10000 * power (num 2 : R) 8 = num 2560000 := by
    rw [embed, ← liftMul]
  constructor
  · apply cancelScale (i:=10000) (by decide)
    rw [check]
    exact trans paid (liftLe (by decide))
  · intro h
    have d := trans (mulLe (refl (num 10000 : R)) h) paid
    rw [check] at d
    exact (by decide : ¬ 2560000 ≤ 2557201) (reflect d)

theorem volume {x m d : R} (size : d * power m 32 ≤ num 1)
    (pay : num 1 ≤ x * m) : d ≤ power x 32 := by
  have h := raise 32 pay
  rw [embed, splitPower] at h
  have s : d * num 1 ≤ d * (power x 32 * power m 32) := mulLe (refl d) h
  rw [rightUnit, ← assoc, comm d, assoc] at s
  have a := trans s (mulLe (refl _) size)
  rw [rightUnit] at a
  exact a

theorem reassoc (a b c : Nat) : (a*b)*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

theorem times (a b k : Nat) : (a*k)*b = (b*a)*k := by
  rw [Nat.mul_comm (a*k), reassoc]

/-- At least one strictly underpriced factor forces a strict comparison
    of exponents. The other factors need only weak inequalities. -/
theorem strict {v : R} {d s t : Nat}
    (cheap : v ≤ power (num 2) 8 ∧ ¬ power (num 2) 8 ≤ v)
    (pay : power (num 2) d ≤ power (num 2) s * power v t)
    (nz : 0 < t) : d < s + 8*t := by
  apply Nat.lt_of_not_ge
  intro bad
  have h := trans (twoLe bad) pay
  rw [join, ← block] at h
  have g := erase s h
  cases t with
  | zero => exact False.elim (Nat.not_lt_zero _ nz)
  | succ k =>
    rw [next _ k, next v k] at g
    have c := trans g (mulLe (raise k cheap.1) (refl v))
    rw [block] at c
    exact cheap.2 (erase (8*k) c)

/-- A success probability of at least two to the negative s yields
    an explicit tradeoff, whenever the paid success loss alone is
    insufficient. No logarithms or floating point operations enter. -/
theorem tariff {p s t : Nat} {r w m : R} (data : inputs r w m p s t)
    (small : 32*s < 27*p) : 945*p < 1120*s + 256*t := by
  have h := volume data.2.2.1 data.2.2.2
  rw [splitPower, block, block, Nat.mul_comm s 32, Nat.mul_comm t 32] at h
  have nz : 0 < 32*t := by
    cases t with
    | zero =>
      change power (num 2 : R) (27*p) ≤ power (num 2) (32*s) * num 1 at h
      rw [rightUnit] at h
      have l := trans (twoLe small) h
      have v : power (num 2 : R) (32*s) * num 2 ≤ power (num 2) (32*s) * num 1 := by
        rw [rightUnit]
        exact l
      exact False.elim ((by decide : ¬ 2 ≤ 1) (reflect (erase (32*s) v)))
    | succ k => exact Nat.mul_pos (by decide) (Nat.succ_pos k)
  have f := raise 35 h
  rw [splitPower, block, block, block, times 27, times 32 35 s,
      Nat.mul_comm (32*t) 35, ← block w] at f
  have result := strict (prices (price data.1 data.2.1)) f nz
  rw [← reassoc 8] at result
  exact result

/-- The three data words encode the next bits of the size, loss
    and gate count, most significant bit first. Nonzero means one.
    Saturation makes both endpoints permanent. -/
def step (z p s t : UInt64) : UInt64 :=
  let k := (if p < 1 then 945 else 0) +
           ((if s < 1 then 0 else 1120) + (if t < 1 then 0 else 256))
  if z < 2321 then
    if z+z < k then 0 else if z+z < 2321+k then z+z-k else 2321
  else 2321

theorem rebuild {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    cases a with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ a =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

theorem strip (n m : Nat) : n + m - m = n := by
  induction m with
  | zero => rfl
  | succ m ih => exact (Nat.succ_sub_succ_eq_sub ..).trans ih

theorem once (m r : Nat) (h : r < m) : (m+r) % m = r := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le r) h
  have le : m ≤ m + r := Nat.le_add_right _ _
  have sub : m + r - m = r := (congrArg (fun n => n - m) (Nat.add_comm m r)).trans (strip r m)
  generalize he : m + r = u at *
  cases u with
  | zero => exact False.elim (Nat.not_le_of_gt hm le)
  | succ u =>
    change (if m ≤ u+1 then Nat.modCore (u+1) m else u+1) = r
    rw [ite_eq_left le]
    unfold Nat.modCore
    split
    · rw [Nat.modCore.go]
      split
      · rw [Nat.modCore.go]
        split
        · rename_i hle
          rw [sub] at hle
          exact False.elim (Nat.not_le_of_gt h hle)
        · exact sub
      · exact False.elim ((by assumption : ¬ m ≤ u + 1) le)
    · exact False.elim ((by assumption : ¬ 0 < m) hm)

theorem wrapped (b a m : Nat) (h : b ≤ a) (lt : a < m) :
    (m - b + a) % m = a - b := by
  have t := Nat.lt_of_le_of_lt (Nat.sub_le a b) lt
  have rb := rebuild (Nat.le_of_lt (Nat.lt_of_le_of_lt h lt))
  have e : m - b + a = m + (a - b) := by
    calc
      _ = m - b + (a - b + b) := congrArg (fun u => m - b + u) (rebuild h).symm
      _ = _ := by rw [← Nat.add_assoc, Nat.add_right_comm, rb]
  rw [e]
  exact once _ _ t

theorem small {x m : Nat} (h : x < m) : x % m = x := by
  cases x with
  | zero => rfl
  | succ x =>
    change (if m ≤ x+1 then _ else _) = _
    rw [ite_eq_right (Nat.not_le_of_gt h)]

noncomputable def cut (z k : Nat) : Nat :=
  if z < 2321 then
    if z+z < k then 0 else if z+z < 2321+k then z+z-k else 2321
  else 2321

theorem exactCut (z k : UInt64) (bound : k.toNat ≤ 2321) :
    (if z < 2321 then
       if z+z < k then (0 : UInt64) else if z+z < 2321+k then z+z-k else 2321
     else 2321).toNat = cut z.toNat k.toNat := by
  unfold cut
  cases Nat.lt_or_ge z.toNat 2321 with
  | inr h =>
    rw [ite_eq_right (show ¬ z < 2321 from Nat.not_lt_of_ge h),
        ite_eq_right (Nat.not_lt_of_ge h)]
    rfl
  | inl h =>
    have zz : z.toNat + z.toNat < 2^64 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add h h) (by decide)
    have ck : 2321 + k.toNat < 2^64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left bound 2321) (by decide)
    have a : (z+z).toNat = z.toNat + z.toNat := (UInt64.toNat_add z z).trans (small zz)
    have b : (2321+k).toNat = 2321 + k.toNat := (UInt64.toNat_add 2321 k).trans (small ck)
    rw [ite_eq_left (show z < 2321 from h), ite_eq_left h]
    cases Nat.lt_or_ge (z.toNat+z.toNat) k.toNat with
    | inl low =>
      have d : z+z < k := (show (z+z).toNat < k.toNat by rw [a]; exact low)
      rw [ite_eq_left d, ite_eq_left low]
      rfl
    | inr high =>
      have d : ¬ z+z < k := (show ¬ (z+z).toNat < k.toNat by rw [a]; exact Nat.not_lt_of_ge high)
      rw [ite_eq_right d, ite_eq_right (Nat.not_lt_of_ge high)]
      cases Nat.lt_or_ge (z.toNat+z.toNat) (2321+k.toNat) with
      | inl mid =>
        have q : z+z < 2321+k :=
          (show (z+z).toNat < (2321+k).toNat by rw [a,b]; exact mid)
        rw [ite_eq_left q, ite_eq_left mid, UInt64.toNat_sub, a]
        exact wrapped _ _ _ high zz
      | inr endCase =>
        have q : ¬ z+z < 2321+k :=
          (show ¬ (z+z).toNat < (2321+k).toNat by rw [a,b]; exact Nat.not_lt_of_ge endCase)
        rw [ite_eq_right q, ite_eq_right (Nat.not_lt_of_ge endCase)]
        rfl

noncomputable def bit (p : UInt64) : Nat := if p < 1 then 0 else 1

noncomputable def spare (p : UInt64) : Nat := if p < 1 then 945 else 0

noncomputable def fee (p s t : UInt64) := spare p + (1120*bit s + 256*bit t)

theorem oneBit (p : UInt64) : bit p ≤ 1 := by
  unfold bit
  split <;> decide

theorem credit (p : UInt64) : 945 * bit p + spare p = 945 := by
  unfold bit spare
  by_cases h : p < 1
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

theorem ceiling (p s t : UInt64) : fee p s t ≤ 2321 := by
  have a : spare p ≤ 945 := by unfold spare; split <;> decide
  exact Nat.add_le_add a (Nat.add_le_add
    (Nat.mul_le_mul_left 1120 (oneBit s)) (Nat.mul_le_mul_left 256 (oneBit t)))

theorem part (p : UInt64) : (if p < 1 then (945 : UInt64) else 0).toNat = spare p := by
  unfold spare
  by_cases h : p < 1
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

theorem takeBit (x u : UInt64) :
    (if x < 1 then (0 : UInt64) else u).toNat = u.toNat * bit x := by
  unfold bit
  by_cases h : x < 1
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h, Nat.mul_one]

theorem readFee (p s t : UInt64) :
    ((if p < 1 then (945 : UInt64) else 0) +
     ((if s < 1 then 0 else 1120) + (if t < 1 then 0 else 256))).toNat =
    fee p s t := by
  have v := Nat.add_le_add (Nat.mul_le_mul_left 1120 (oneBit s))
      (Nat.mul_le_mul_left 256 (oneBit t))
  have a : 1120 * bit s + 256 * bit t < 2^64 := Nat.lt_of_le_of_lt v (by decide)
  have b : fee p s t < 2^64 := Nat.lt_of_le_of_lt (ceiling _ _ _) (by decide)
  rw [UInt64.toNat_add, UInt64.toNat_add, part, takeBit, takeBit]
  change (spare p + (1120 * bit s + 256 * bit t) % (2^64)) % (2^64) = _
  rw [small a]
  exact small b

theorem decode (z p s t : UInt64) :
    (step z p s t).toNat = cut z.toNat (fee p s t) := by
  unfold step
  dsimp only
  rw [exactCut, readFee]
  rw [readFee]
  exact ceiling _ _ _

/-- z represents the difference between two naturals, clipped at both
    ends. A surplus initial word is interpreted on the upper plateau. -/
def track (z a b : Nat) : Prop :=
  (z = 0 ∧ a ≤ b) ∨ z + b = a ∨ (2321 ≤ z ∧ 2321 + b ≤ a)

theorem shuffle (a b c d : Nat) : (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [Nat.add_assoc, ← Nat.add_assoc b, Nat.add_comm b c, Nat.add_assoc c,
      ← Nat.add_assoc]

theorem over {z a b k : Nat} (high : 2321 ≤ z) (pos : 2321+b ≤ a)
    (bound : k ≤ 2321) : track (cut z k) (a+a) (b+b+k) := by
  unfold cut
  rw [ite_eq_right (Nat.not_lt_of_ge high)]
  refine Or.inr (Or.inr ⟨Nat.le_refl _, ?_⟩)
  have u := Nat.add_le_add pos pos
  rw [shuffle] at u
  rw [Nat.add_comm (b+b) k, ← Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left bound 2321) _) u

theorem move {z a b k : Nat} (ok : track z a b) (bound : k ≤ 2321) :
    track (cut z k) (a+a) (b+b+k) := by
  cases ok with
  | inl low =>
    rw [low.1]
    have c : cut 0 k = 0 := by
      unfold cut
      rw [ite_eq_left (show 0 < 2321 by decide)]
      split
      · rfl
      · rw [ite_eq_left (Nat.lt_of_lt_of_le (by decide : 0 < 2321) (Nat.le_add_right 2321 k))]
        exact Nat.zero_sub k
    exact Or.inl ⟨c,Nat.le_trans (Nat.add_le_add low.2 low.2) (Nat.le_add_right _ _)⟩
  | inr rest =>
    cases rest with
    | inr high => exact over high.1 high.2 bound
    | inl value =>
      rw [← value]
      cases Nat.lt_or_ge z 2321 with
      | inr big => exact over big (Nat.add_le_add_right big b) bound
      | inl smallWord =>
        unfold cut
        rw [ite_eq_left smallWord, shuffle, Nat.add_comm (b+b) k]
        cases Nat.lt_or_ge (z+z) k with
        | inl lo =>
          rw [ite_eq_left lo]
          exact Or.inl ⟨rfl,Nat.add_le_add_right (Nat.le_of_lt lo) _⟩
        | inr lo =>
          rw [ite_eq_right (Nat.not_lt_of_ge lo)]
          cases Nat.lt_or_ge (z+z) (2321+k) with
          | inl mid =>
            rw [ite_eq_left mid]
            exact Or.inr (Or.inl (by rw [← Nat.add_assoc, rebuild lo]))
          | inr hi =>
            rw [ite_eq_right (Nat.not_lt_of_ge hi)]
            exact Or.inr (Or.inr ⟨Nat.le_refl _, by
              rw [← Nat.add_assoc]
              exact Nat.add_le_add_right hi _⟩)

theorem drop {x y : Nat} (b : Nat) (h : x+b ≤ y+b) : x ≤ y := by
  induction b with
  | zero => exact h
  | succ b ih => exact ih (Nat.le_of_succ_le_succ h)

theorem shift {z a b : Nat} (c : Nat) (h : track z (a+c) (b+c)) : track z a b := by
  cases h with
  | inl l => exact Or.inl ⟨l.1,drop c l.2⟩
  | inr h =>
    cases h with
    | inl v =>
      rw [← Nat.add_assoc] at v
      exact Or.inr (Or.inl (Nat.le_antisymm (drop c (Nat.le_of_eq v))
        (drop c (Nat.le_of_eq v.symm))))
    | inr r =>
      have d := r.2
      rw [← Nat.add_assoc] at d
      exact Or.inr (Or.inr ⟨r.1,drop c d⟩)

def demand (p : Nat) := 945 + 945*p

def supply (s t : Nat) := 1120*s + 256*t

noncomputable def push (n : Nat) (u : UInt64) := n+n+bit u

theorem newDemand (a : Nat) (p : UInt64) :
    demand (push a p) + spare p = demand a + demand a := by
  unfold demand push
  rw [Nat.mul_add, Nat.mul_add, Nat.add_assoc, Nat.add_assoc, credit, shuffle]
  rw [Nat.add_comm _ 945, Nat.add_assoc]

theorem newSupply (b c : Nat) (p s t : UInt64) :
    supply (push b s) (push c t) + spare p = supply b c + supply b c + fee p s t := by
  unfold supply push fee
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add 256, Nat.mul_add 256,
      shuffle, shuffle (1120*b), Nat.add_assoc, Nat.add_comm _ (spare p)]

theorem paired {z p s t : UInt64} {a b c : Nat} (ok : track z.toNat (demand a) (supply b c)) :
    track (step z p s t).toNat (demand (push a p)) (supply (push b s) (push c t)) := by
  apply shift (spare p)
  rw [decode, newDemand, newSupply]
  exact move ok (ceiling _ _ _)

theorem read {z a b : Nat} (h : track z a b) : z < 945 ↔ a < 945+b := by
  cases h with
  | inl l =>
    rw [l.1]
    exact ⟨fun _ => Nat.lt_of_le_of_lt l.2
              (Nat.lt_add_of_pos_left (show 0 < 945 by decide)), fun _ => by decide⟩
  | inr h =>
    cases h with
    | inl v =>
      rw [← v]
      exact ⟨fun lo => Nat.add_lt_add_right lo b,
        fun hi => by
          apply Nat.lt_of_not_ge
          intro bad
          exact Nat.not_le_of_lt hi (Nat.add_le_add_right bad b)⟩
    | inr r =>
      have u : 945 ≤ 2321 := by decide
      exact ⟨fun lo => False.elim (Nat.not_le_of_lt lo (Nat.le_trans u r.1)),
        fun hi => False.elim (Nat.not_le_of_lt hi (Nat.le_trans (Nat.add_le_add_right u b) r.2))⟩

theorem threshold {z a b c : Nat} (h : track z (demand a) (supply b c)) :
    z < 945 ↔ 945*a < 1120*b + 256*c := by
  refine Iff.trans (read h) ?_
  unfold demand supply
  constructor
  · intro l
    apply Nat.lt_of_not_ge
    intro bad
    exact Nat.not_le_of_lt l (Nat.add_le_add_left bad 945)
  · intro l
    exact Nat.add_lt_add_left l _

abbrev Digit := UInt64 × UInt64 × UInt64

noncomputable def scan (z : UInt64) : List Digit → UInt64
  | [] => z
  | d :: xs => scan (step z d.1 d.2.1 d.2.2) xs

theorem single (z p s t : UInt64) : scan z [(p,s,t)] = step z p s t := rfl

theorem combine (z : UInt64) (xs ys : List Digit) :
    scan z (xs ++ ys) = scan (scan z xs) ys := by
  induction xs generalizing z with
  | nil => rfl
  | cons d xs ih => exact ih (step z d.1 d.2.1 d.2.2)

noncomputable def left (a : Nat) : List Digit → Nat
  | [] => a
  | _ :: xs => left (a+a) xs

noncomputable def right (b : Nat) : List Digit → Nat
  | [] => b
  | d :: xs => right (b+b+fee d.1 d.2.1 d.2.2) xs

theorem history (xs : List Digit) {z : UInt64} {a b : Nat} (ok : track z.toNat a b) :
    track (scan z xs).toNat (left a xs) (right b xs) := by
  induction xs generalizing z a b with
  | nil => exact ok
  | cons d xs ih =>
    apply ih (z:=scan z [(d.1,d.2.1,d.2.2)]) (a:=a+a) (b:=b+b+fee d.1 d.2.1 d.2.2)
    rw [single, decode]
    exact move ok (ceiling _ _ _)

/-- Exact reading at every time, including the empty history and
    arbitrary initial words. The right side uses unbounded naturals. -/
theorem every (z : UInt64) (xs : List Digit) :
    (scan z xs).toNat < 945 ↔ left z.toNat xs < 945+right 0 xs :=
  read (history xs (z:=z) (Or.inr (Or.inl rfl)))

noncomputable def parse (f : Digit → UInt64) (a : Nat) : List Digit → Nat
  | [] => a
  | d :: xs => parse f (push a (f d)) xs

noncomputable def size (xs : List Digit) := parse (fun d => d.1) 0 xs

noncomputable def loss (xs : List Digit) := parse (fun d => d.2.1) 0 xs

noncomputable def count (xs : List Digit) := parse (fun d => d.2.2) 0 xs

/-- Process the three coordinates together, retaining only the clipped
    difference. Both directions hold from any consistent initial data. -/
theorem stream (xs : List Digit) {z : UInt64} {a b c : Nat}
    (ok : track z.toNat (demand a) (supply b c)) :
    (scan z xs).toNat < 945 ↔
      945 * parse (fun d => d.1) a xs <
      1120 * parse (fun d => d.2.1) b xs + 256 * parse (fun d => d.2.2) c xs := by
  induction xs generalizing z a b c with
  | nil => exact threshold ok
  | cons d xs ih =>
    exact ih (paired (p:=d.1) (s:=d.2.1) (t:=d.2.2) ok)

theorem exactPrice (xs : List Digit) : (scan 945 xs).toNat < 945 ↔
    945*size xs < 1120*loss xs + 256*count xs :=
  stream xs (z:=945) (a:=0) (b:=0) (c:=0) (Or.inr (Or.inl rfl))

theorem boundary {xs : List Digit} (eq : 945*size xs = 1120*loss xs + 256*count xs) :
    ¬ (scan 945 xs).toNat < 945 := by
  intro pass
  exact Nat.not_lt_of_ge (Nat.le_of_eq eq.symm) ((exactPrice xs).mp pass)

/-- The price obstruction applies to every prefix followed by an
    arbitrary continuation. Loss zero includes the clean case. -/
theorem certificate (xs ys : List Digit) {r w m : R}
    (data : inputs r w m (size (xs ++ ys)) (loss (xs ++ ys)) (count (xs ++ ys)))
    (smallLoss : 32*loss (xs ++ ys) < 27*size (xs ++ ys)) :
    (scan (scan 945 xs) ys).toNat < 945 := by
  rw [← combine]
  exact (exactPrice _).mpr (tariff data smallLoss)

theorem clean (xs : List Digit) {r w m : R}
    (data : inputs r w m (size xs) 0 (count xs))
    (nz : 0 < size xs) (zero : loss xs = 0) :
    945 * size xs < 256 * count xs := by
  have good : 32*loss xs < 27*size xs := by
    rw [zero]
    exact Nat.mul_pos (by decide) nz
  have obs : inputs r w m (size xs) (loss xs) (count xs) := by rw [zero]; exact data
  have pass : (scan 945 xs).toNat < 945 := certificate [] xs obs good
  have cost := (exactPrice xs).mp pass
  rw [zero, Nat.mul_zero, Nat.zero_add] at cost
  exact cost

/-- The state read after any prefix excludes all normalized inputs
    on a failing continuation in the range of the price test. -/
theorem exclude (xs ys : List Digit)
    (lossBound : 32*loss (xs ++ ys) < 27*size (xs ++ ys))
    (stop : 945 ≤ (scan (scan 945 xs) ys).toNat) (r w m : R) :
    ¬ inputs r w m (size (xs ++ ys)) (loss (xs ++ ys)) (count (xs ++ ys)) :=
  fun data => Nat.not_lt_of_ge stop (certificate xs ys data lossBound)
end Budget
