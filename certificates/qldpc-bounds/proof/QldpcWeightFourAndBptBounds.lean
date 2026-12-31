set_option genInjectivity false
/-!
SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
Copyright (c) 2026 Natsuki Yamaguchi, "Copull"
https://copull.ai
https://github.com/copull-ai/proofs
No patent rights are granted.

# Exact finite bounds for qubit stabilizer codes
-/

namespace QuantumBounds

theorem distribute (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a+b), Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem reassoc (a b : Nat) : (c : Nat) → a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => (congrArg (· + a*b) (reassoc a b c)).trans (Nat.mul_add _ _ _).symm

theorem cancelSum (a : Nat) {b c : Nat} (h : a+b ≤ a+c) : b ≤ c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ a ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

end QuantumBounds

namespace QuantumBounds

theorem weave (a b c d : Nat) : a + b + (c + d) = a + c + (b + d) := by
  rw [← Nat.add_assoc, Nat.add_right_comm a b c, Nat.add_assoc (a+c)]

theorem exchange (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← reassoc, Nat.mul_comm a b, reassoc]

theorem reverseProduct (a b c : Nat) : a * (b * c) = c * (b * a) := by
  rw [exchange, Nat.mul_comm a c, exchange b]

theorem rearrange {a b c d : Nat} (hb : b ≤ a) (hd : d ≤ c) :
    b*c + a*d ≤ a*c + b*d := by
  obtain ⟨x, hx⟩ := Nat.le.dest hb
  rw [← hx, distribute, distribute, Nat.add_assoc (b*c) (x*c),
    Nat.add_comm (x*c) (b*d), ← Nat.add_assoc, ← Nat.add_assoc (b*c)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left x hd) _

/-- Sum of the first n observations, indexed from zero. -/
def total (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec 0 (fun i acc => acc + f i) n

theorem totalAdd (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total n (fun i => f i + g i) + (f n + g n) = total n f + f n + (total n g + g n)
    exact (congrArg (· + (f n + g n)) ih).trans (weave _ _ _ _)

theorem totalMul (n a : Nat) (f : Nat → Nat) :
    total n (fun i => a * f i) = a * total n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total n (fun i => a * f i) + a * f n = a * (total n f + f n)
    rw [ih, Nat.mul_add]

theorem totalConst (n c : Nat) : total n (fun _ => c) = c * n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + c) ih

theorem totalLe {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.le.step hi))) (h n (Nat.le_refl _))

theorem totalEq {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    total n f = total n g :=
  Nat.le_antisymm (totalLe fun i hi => Nat.le_of_eq (h i hi))
    (totalLe fun i hi => Nat.le_of_eq (h i hi).symm)

theorem totalStrict {n : Nat} {f g : Nat → Nat} (first : f 0 < g 0)
    (rest : ∀ i, i < n → f (i+1) ≤ g (i+1)) :
    total (n+1) f < total (n+1) g := by
  induction n with
  | zero => exact Nat.add_lt_add_left first 0
  | succ n ih =>
    exact Nat.lt_of_lt_of_le
      (Nat.add_lt_add_right (ih (fun i hi => rest i (Nat.le.step hi))) (f (n+1)))
      (Nat.add_le_add_left (rest n (Nat.le_refl _)) _)

theorem totalSwap (r c : Nat) (f : Nat → Nat → Nat) :
    total r (fun i => total c (f i)) = total c (fun j => total r (fun i => f i j)) := by
  induction r with
  | zero => exact (totalConst c 0).trans (Nat.zero_mul c) |>.symm
  | succ r ih =>
    change total r (fun i => total c (f i)) + total c (f r) =
      total c (fun j => total r (fun i => f i j) + f r j)
    rw [totalAdd, ih]

end QuantumBounds

namespace QuantumBounds

/-! ## Dual certificates without signed overflow

P and N hold the positive and negative contributions of K. A multiplier is
u - v. A stabilizer distribution A has normalizer distribution B. Index zero
is included, so the transform on an n-qubit code has n + 1 rows.
-/

def transform (r : Nat) (P : Nat → Nat → Nat) (A : Nat → Nat) (j : Nat) : Nat :=
  total r (fun i => P j i * A i)

def adjoint (r : Nat) (u : Nat → Nat) (P : Nat → Nat → Nat) (i : Nat) : Nat :=
  total r (fun j => u j * P j i)

theorem transpose (r : Nat) (A u : Nat → Nat) (P : Nat → Nat → Nat) :
    total r (fun i => A i * adjoint r u P i) =
    total r (fun j => u j * transform r P A j) := by
  apply Eq.trans (b := total r (fun i => total r (fun j => A i * (u j * P j i))))
  · exact totalEq fun i _ => (totalMul _ _ _).symm
  rw [totalSwap]
  apply totalEq
  intro j _
  unfold transform
  rw [← totalMul]
  exact totalEq fun i _ => by rw [exchange, Nat.mul_comm (A i)]

def price (r S : Nat) (P N : Nat → Nat → Nat) (u v : Nat → Nat) (i : Nat) : Nat :=
  adjoint r u P i + adjoint r v N i + S * v i

def bill (r S : Nat) (P N : Nat → Nat → Nat) (A u v : Nat → Nat) (j : Nat) : Nat :=
  u j * transform r P A j + v j * (transform r N A j + S * A j)

theorem transposePrice (r S : Nat) (P N : Nat → Nat → Nat) (A u v : Nat → Nat) :
    total r (fun i => A i * price r S P N u v i) =
    total r (bill r S P N A u v) := by
  apply Eq.trans (b := total r (fun i => A i * adjoint r u P i +
    (A i * adjoint r v N i + v i * (S * A i))))
  · exact totalEq fun i _ => by
      unfold price
      rw [Nat.mul_add, Nat.mul_add, reverseProduct (A i) S, Nat.add_assoc]
  rw [totalAdd, totalAdd, transpose, transpose, ← totalAdd, ← totalAdd]
  exact totalEq fun j _ => by unfold bill; rw [Nat.mul_add]

/-- Row-wise MacWilliams identities, written as equalities of natural numbers. -/
def Spectrum (r S d : Nat) (P N : Nat → Nat → Nat) (A B : Nat → Nat) : Prop :=
  A 0 = 1 ∧ ∀ j, j < r →
    transform r P A j = transform r N A j + S * B j ∧
    A j ≤ B j ∧ (j < d → A j = B j)

theorem billLe {r S d : Nat} {P N : Nat → Nat → Nat} {A B u v : Nat → Nat}
    (spec : Spectrum r S d P N A B)
    (tail : ∀ j, d ≤ j → j < r → v j ≤ u j) :
    total r (bill r S P N A v u) ≤ total r (bill r S P N A u v) := by
  apply totalLe
  intro j hj
  obtain ⟨eq,ab,nearby⟩ := spec.2 j hj
  unfold bill
  rw [eq]
  cases Nat.lt_or_ge j d with
  | inl h =>
    rw [nearby h, Nat.add_comm]
    exact Nat.le_refl _
  | inr h =>
    exact rearrange (tail j h hj) (Nat.add_le_add_left (Nat.mul_le_mul_left S ab) _)

/-- An integer dual certificate may have negative multipliers below d.
The strict row has fixed positive mass. Every other row may be tight. -/
theorem spectralExclusion {n S d : Nat} {P N : Nat → Nat → Nat} {u v : Nat → Nat}
    (tail : ∀ j, d ≤ j → j < n+1 → v j ≤ u j)
    (origin : price (n+1) S P N u v 0 < price (n+1) S P N v u 0)
    (rest : ∀ i, i < n →
      price (n+1) S P N u v (i+1) ≤ price (n+1) S P N v u (i+1))
    {A B : Nat → Nat} (spec : Spectrum (n+1) S d P N A B) : False := by
  have h := billLe spec tail
  rw [← transposePrice, ← transposePrice] at h
  apply Nat.not_le_of_lt _ h
  apply totalStrict
  · rw [spec.1, Nat.one_mul, Nat.one_mul]
    exact origin
  · exact fun i hi => Nat.mul_le_mul_left _ (rest i hi)

/-- Nonpositive multipliers with support below d can be reused at every
smaller stabilizer size. This gives a k upper bound without extrapolating
a numerical optimization. -/
theorem excludedSize {n d S cap : Nat} {P N : Nat → Nat → Nat} {g : Nat → Nat}
    (support : ∀ j, d ≤ j → j < n+1 → g j = 0)
    (origin : adjoint (n+1) g N 0 + cap*g 0 < adjoint (n+1) g P 0)
    (rest : ∀ i, i < n →
      adjoint (n+1) g N (i+1) + cap*g (i+1) ≤ adjoint (n+1) g P (i+1))
    {A B : Nat → Nat} (spec : Spectrum (n+1) S d P N A B) : cap < S := by
  cases Nat.lt_or_ge cap S with
  | inl h => exact h
  | inr h =>
    have zero : ∀ (M : Nat → Nat → Nat) i, adjoint (n+1) (fun _ => 0) M i = 0 := by
      intro M i
      exact (totalEq (g := fun _ => 0) (f := fun j => 0 * M j i)
        (n := n+1) fun _ _ => Nat.zero_mul _).trans ((totalConst (n+1) 0).trans (Nat.zero_mul _))
    apply False.elim
    apply spectralExclusion (u := fun _ => 0) (v := g) _ _ _ spec
    · exact fun j hd hj => Nat.le_of_eq (support j hd hj)
    · unfold price
      rw [zero, zero, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.add_zero]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _) origin
    · intro i hi
      unfold price
      rw [zero, zero, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.add_zero]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _) (rest i hi)

end QuantumBounds

namespace QuantumBounds

/-! ## Comparison and reflection

There is one executable step. Its first input carries a previous
decision or a packed coordinate. The second and third inputs are
compared. On a strict increase the fourth input is reflected.
Equality retains the first input.

The definitions marked noncomputable below describe mathematical
objects, including finite sums over every Pauli word. They have
transparent bodies and are reduced by the kernel. This annotation
keeps list traversals and arbitrary precision operations out of the
machine interface. No choice principle is used.
-/

def wordStep (s a b z : UInt64) : UInt64 :=
  if a < b then 0 else if b < a then 18446744073709551615 - z else s

theorem wordBody (s a b z : UInt64) :
    wordStep s a b z = (if a < b then 0 else if b < a then 18446744073709551615 - z else s) := rfl

/-! ## Low-to-high comparison of unsigned limbs

Equal high limbs retain the lower comparison. A different high limb fixes
the result for every possible lower part. The fallback can be arbitrary.
-/

noncomputable def verdict {α : Type} [LT α] [DecidableLT α] (s : UInt64) (x y : α) : UInt64 :=
  if x < y then 0 else if y < x then 2 else s

/-- Order law for adjoining a digit. Neither the digit alphabet nor the
ordered objects being extended are required to be natural numbers. -/
theorem appendOrder {α β : Type} [LT α] [DecidableLT α] [LT β] [DecidableLT β]
    (s : UInt64) (x y : α) (a b : β) (join : α → β → α)
    (strict : ∀ i j : α, i < j → ¬ j < i)
    (tri : a < b ∨ a = b ∨ b < a) (ir : ¬ a < a)
    (inside : ∀ u v c, join u c < join v c ↔ u < v)
    (up : a < b → join x a < join y b)
    (down : b < a → join y b < join x a)
    (reverse : b < a → ¬ a < b) :
    verdict (verdict s x y) a b = verdict s (join x a) (join y b) := by
  unfold verdict
  cases tri with
  | inl ha => rw [ite_eq_left ha, ite_eq_left (up ha)]
  | inr ht =>
    cases ht with
    | inl he =>
      subst b
      rw [ite_eq_right ir, ite_eq_right ir]
      cases (inferInstance : Decidable (x < y)) with
      | isTrue hx => rw [ite_eq_left hx, ite_eq_left ((inside x y a).mpr hx)]
      | isFalse hx =>
        rw [ite_eq_right hx, ite_eq_right (fun h => hx ((inside x y a).mp h))]
        cases (inferInstance : Decidable (y < x)) with
        | isTrue hy => rw [ite_eq_left hy, ite_eq_left ((inside y x a).mpr hy)]
        | isFalse hy => rw [ite_eq_right hy, ite_eq_right (fun h => hy ((inside y x a).mp h))]
    | inr hb => rw [ite_eq_right (reverse hb), ite_eq_left hb, ite_eq_right (strict _ _ (down hb)), ite_eq_left (down hb)]

/-- Direct scalar representation. The three outputs on a valid trace
are less (0), equal (1), and greater (2). -/
noncomputable def compareStep (s a b : UInt64) : UInt64 :=
  wordStep s a b 18446744073709551613

theorem compareBody (s a b : UInt64) :
    compareStep s a b = (if a < b then 0 else if b < a then 2 else s) := by
  unfold compareStep
  rw [wordBody]
  rfl

theorem castStep (s a b : UInt64) :
    compareStep s a b = verdict s a.toNat b.toNat := by
  rw [compareBody]
  rfl

noncomputable def radix : Nat := 2^64

noncomputable def place (t : Nat) : Nat := radix^(t+1)

/-- The initial word is digit zero. Each following step appends one digit. -/
noncomputable def number (x : Nat → UInt64) (t : Nat) : Nat :=
  Nat.rec (x 0).toNat (fun i z => z + place i * (x (i+1)).toNat) t

noncomputable def compareRun (s : UInt64) (x y : Nat → UInt64) (t : Nat) : UInt64 :=
  Nat.rec (compareStep s (x 0) (y 0))
    (fun i z => compareStep z (x (i+1)) (y (i+1))) t

theorem separated {r x a b : Nat} (hx : x < r) (ha : a < b) (y : Nat) :
    x + r*a < y + r*b := by
  apply Nat.lt_of_lt_of_le (m := r*(a+1))
  · rw [Nat.mul_succ, Nat.add_comm]
    exact Nat.add_lt_add_left hx _
  · exact Nat.le_trans (Nat.mul_le_mul_left r ha) (Nat.le_add_left _ _)

/-- A bound at every prefix, including the last possible digit. -/
theorem numberBound (x : Nat → UInt64) (t : Nat) : number x t < place t := by
  induction t with
  | zero =>
    change (x 0).toNat < radix^1
    rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    exact (x 0).toNat_lt
  | succ t ih =>
    change number x t + place t * (x (t+1)).toNat < radix^(t+1+1)
    rw [Nat.pow_succ]
    have h := separated ih (show (x (t+1)).toNat < radix from (x (t+1)).toNat_lt) 0
    rw [Nat.zero_add] at h
    exact h

theorem comparison (s : UInt64) (x y : Nat → UInt64) (t : Nat) :
    compareRun s x y t = verdict s (number x t) (number y t) := by
  induction t with
  | zero => exact castStep _ _ _
  | succ t ih =>
    change compareStep (compareRun s x y t) (x (t+1)) (y (t+1)) =
      verdict s (number x t + place t * (x (t+1)).toNat)
                (number y t + place t * (y (t+1)).toNat)
    rw [ih, castStep]
    exact appendOrder _ _ _ _ _ (fun z c => z + place t * c)
      (fun _ _ h => Nat.lt_asymm h) (Nat.lt_trichotomy _ _) (Nat.lt_irrefl _)
      (fun _ _ _ => Nat.add_lt_add_iff_right)
      (fun h => separated (numberBound x t) h _)
      (fun h => separated (numberBound y t) h _) (fun h => Nat.lt_asymm h)

theorem wordOrder (x y : Nat → UInt64) (t : Nat) :
    (compareRun 1 x y t = 0 ↔ number x t < number y t) ∧
    (compareRun 1 x y t ≠ 2 ↔ number x t ≤ number y t) := by
  rw [comparison]
  generalize number x t = a
  generalize number y t = b
  unfold verdict
  cases Nat.lt_trichotomy a b with
  | inl h =>
    rw [ite_eq_left h]
    exact ⟨⟨fun _ => h, fun _ => rfl⟩, ⟨fun _ => Nat.le_of_lt h, fun _ => by decide⟩⟩
  | inr h =>
    cases h with
    | inl he =>
      subst b
      rw [ite_eq_right (Nat.lt_irrefl a), ite_eq_right (Nat.lt_irrefl a)]
      exact ⟨⟨fun h => False.elim ((by decide : (1:UInt64) ≠ 0) h),
        fun h => False.elim (Nat.lt_irrefl a h)⟩,
        ⟨fun _ => Nat.le_refl _, fun _ => by decide⟩⟩
    | inr hb =>
      rw [ite_eq_right (Nat.lt_asymm hb), ite_eq_left hb]
      exact ⟨⟨fun h => False.elim ((by decide : (2:UInt64) ≠ 0) h),
        fun h => False.elim (Nat.lt_asymm hb h)⟩,
        ⟨fun h => False.elim (h rfl), fun h => False.elim (Nat.not_le_of_lt hb h)⟩⟩

theorem rateFromSize {n k bad m e : Nat} (used : k+m = n) (target : bad+e = n)
    (size : 2^e < 2^m) : k < bad := by
  cases Nat.lt_or_ge k bad with
  | inl h => exact h
  | inr h =>
    have sm : bad + m ≤ bad + e := by
      rw [target, ← used]
      exact Nat.add_le_add_right h _
    exact False.elim (Nat.not_le_of_lt size (Nat.pow_le_pow_right Nat.zero_lt_two (cancelSum _ sm)))

/-- End-to-end exclusion for row totals supplied as words. The two
representation equalities bind both inputs to the very same transform.
There is no uniform bound on the number of limbs used by the rows. -/
theorem checkedRate {n k bad m e d : Nat} {P N : Nat → Nat → Nat} {g : Nat → Nat}
    (used : k+m = n) (target : bad+e = n)
    (support : ∀ j, d ≤ j → j < n+1 → g j = 0)
    (x y : Nat → Nat → UInt64) (t : Nat → Nat)
    (left : ∀ i, i < n+1 → number (x i) (t i) = adjoint (n+1) g N i + 2^e * g i)
    (right : ∀ i, i < n+1 → number (y i) (t i) = adjoint (n+1) g P i)
    (strict : compareRun 1 (x 0) (y 0) (t 0) = 0)
    (rest : ∀ i, i < n → compareRun 1 (x (i+1)) (y (i+1)) (t (i+1)) ≠ 2)
    {A B : Nat → Nat} (spec : Spectrum (n+1) (2^m) d P N A B) : k < bad := by
  apply rateFromSize used target
  apply excludedSize support _ _ spec
  · rw [← left 0 (Nat.zero_lt_succ n), ← right 0 (Nat.zero_lt_succ n)]
    exact (wordOrder _ _ _).1.mp strict
  · intro i hi
    rw [← left (i+1) (Nat.succ_lt_succ hi), ← right (i+1) (Nat.succ_lt_succ hi)]
    exact (wordOrder _ _ _).2.mp (rest i hi)

end QuantumBounds

namespace QuantumBounds

/-! ## Pauli characters

The alphabet is a pair of bits, with global phase removed. A true sign
means anticommutation. The group operation is bitwise exclusive-or.
-/

abbrev Letter := Bool × Bool
abbrev Word := List Letter
noncomputable def neutral : Letter := (false,false)
noncomputable def flipX : Letter := (true,false)
noncomputable def flipZ : Letter := (false,true)
noncomputable def flipY : Letter := (true,true)

noncomputable def letters (f : Letter → Nat) : Nat :=
  (f neutral + f flipX) + (f flipZ + f flipY)

noncomputable def words (n : Nat) (f : Word → Nat) : Nat :=
  Nat.rec (motive := fun _ => (Word → Nat) → Nat) (fun g => g [])
    (fun _ recu g => recu fun s => letters fun a => g (a :: s)) n f

noncomputable def addLetter (a b : Letter) : Letter := (a.1 ^^ b.1, a.2 ^^ b.2)

noncomputable def anti (a b : Letter) : Bool := (a.1 && b.2) ^^ (a.2 && b.1)

noncomputable def translate : Word → Word → Word
  | [] => fun _ => []
  | a :: s => fun t => addLetter a (t.headD neutral) :: translate s t.tail

noncomputable def sign : Word → Word → Bool
  | [] => fun _ => false
  | a :: s => fun t => anti a (t.headD neutral) ^^ sign s t.tail

noncomputable def weight : Word → Nat
  | [] => 0
  | a :: s => if a.1 || a.2 then (weight s).succ else weight s

theorem weightBound (s : Word) : weight s ≤ s.length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons a s ih =>
    rw [weight, List.length_cons]
    cases (a.1 || a.2) with
    | false => exact Nat.le.step ih
    | true => exact Nat.succ_le_succ ih

theorem antiSum (a b c : Letter) :
    anti (addLetter a b) c = (anti a c ^^ anti b c) := by
  obtain ⟨p,q⟩ := a
  obtain ⟨r,s⟩ := b
  obtain ⟨u,v⟩ := c
  cases p <;> cases q <;> cases r <;> cases s <;> cases u <;> cases v <;> rfl

theorem signSum (r s t : Word) (len : r.length = s.length) :
    sign (translate r s) t = (sign r t ^^ sign s t) := by
  induction r generalizing s t with
  | nil =>
    cases s with
    | nil => rfl
    | cons b s => exact False.elim (Nat.ne_of_lt (Nat.zero_lt_succ _) len)
  | cons a r ih =>
    cases s with
    | nil => exact False.elim (Nat.ne_of_gt (Nat.zero_lt_succ _) len)
    | cons b s =>
      change (anti (addLetter a b) (t.headD neutral) ^^ sign (translate r s) t.tail) =
        ((anti a (t.headD neutral) ^^ sign r t.tail) ^^ (anti b (t.headD neutral) ^^ sign s t.tail))
      rw [antiSum, ih s t.tail (Nat.succ.inj len)]
      rw [Bool.xor_assoc, ← Bool.xor_assoc (anti b _), Bool.xor_comm (anti b _) (sign r _),
        Bool.xor_assoc (sign r _), Bool.xor_assoc]

theorem lettersAdd (f g : Letter → Nat) :
    letters (fun a => f a + g a) = letters f + letters g := by
  unfold letters
  rw [weave (f neutral), weave (f flipZ), weave (f neutral + f flipX)]

theorem lettersMul (z : Nat) (f : Letter → Nat) :
    letters (fun a => z * f a) = z * letters f := by
  unfold letters
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]

theorem lettersLe {f g : Letter → Nat} (h : ∀ a, f a ≤ g a) : letters f ≤ letters g :=
  Nat.add_le_add (Nat.add_le_add (h _) (h _)) (Nat.add_le_add (h _) (h _))

theorem wordsLe {n : Nat} {f g : Word → Nat}
    (h : ∀ s : Word, s.length = n → f s ≤ g s) : words n f ≤ words n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    exact ih (f := fun s => letters fun a => f (a :: s)) (g := fun s => letters fun a => g (a :: s))
      fun s hs => lettersLe fun a => h (a :: s) (congrArg Nat.succ hs)

theorem wordsEq {n : Nat} {f g : Word → Nat}
    (h : ∀ s : Word, s.length = n → f s = g s) : words n f = words n g :=
  Nat.le_antisymm (wordsLe fun s hs => Nat.le_of_eq (h s hs))
    (wordsLe fun s hs => Nat.le_of_eq (h s hs).symm)

theorem wordsZero (n : Nat) : words n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem wordsAdd (n : Nat) (f g : Word → Nat) :
    words n (fun s => f s + g s) = words n f + words n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    change words n (fun s => letters fun a => f (a :: s) + g (a :: s)) =
      words n (fun s => letters fun a => f (a :: s)) + words n (fun s => letters fun a => g (a :: s))
    rw [← ih]
    exact wordsEq fun s _ => lettersAdd _ _

theorem wordsMul (n z : Nat) (f : Word → Nat) :
    words n (fun s => z * f s) = z * words n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change words n (fun s => letters fun a => z * f (a :: s)) =
      z * words n (fun s => letters fun a => f (a :: s))
    rw [← ih]
    exact wordsEq fun s _ => lettersMul _ _

theorem wordsSwap (r c : Nat) (f : Word → Word → Nat) :
    words r (fun s => words c (f s)) = words c (fun t => words r (fun s => f s t)) := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    change words r (fun s => letters fun a => words c (f (a :: s))) =
      words c (fun t => words r (fun s => letters fun a => f (a :: s) t))
    rw [← ih]
    exact wordsEq fun s _ => by unfold letters; rw [wordsAdd, wordsAdd, wordsAdd]

theorem wordsTotal (r c : Nat) (f : Word → Nat → Nat) :
    words r (fun s => total c (f s)) = total c (fun i => words r (fun s => f s i)) := by
  induction c with
  | zero => exact wordsZero _
  | succ c ih =>
    change words r (fun s => total c (f s) + f s c) =
      total c (fun i => words r (fun s => f s i)) + words r (fun s => f s c)
    rw [wordsAdd, ih]

theorem translateLetters (a : Letter) (f : Letter → Nat) :
    letters (fun b => f (addLetter a b)) = letters f := by
  have swap (i j k l : Nat) : i+j+(k+l) = j+i+(l+k) := by
    rw [Nat.add_comm i, Nat.add_comm k]
  obtain ⟨p,q⟩ := a
  cases p <;> cases q
  · rfl
  · exact Nat.add_comm _ _
  · exact swap _ _ _ _
  · exact (Nat.add_comm _ _).trans (swap _ _ _ _)

theorem translateWords (r : Word) (f : Word → Nat) :
    words r.length (fun s => f (translate r s)) = words r.length f := by
  induction r generalizing f with
  | nil => rfl
  | cons a r ih =>
    change words r.length (fun s => letters fun b => f (addLetter a b :: translate r s)) =
      words r.length (fun s => letters fun b => f (b :: s))
    rw [← ih (fun s => letters fun b => f (b :: s))]
    exact wordsEq fun s _ => translateLetters a (fun b => f (b :: translate r s))

noncomputable def flag (b : Bool) : Nat := if b then 1 else 0

noncomputable def sameSign (b c : Bool) : Nat := if b = c then 1 else 0

noncomputable def mass (n : Nat) (C : Word → Bool) : Nat := words n fun s => flag (C s)

noncomputable def character (n : Nat) (C : Word → Bool) (e : Word) (b : Bool) : Nat :=
  words n fun s => flag (C s) * sameSign (sign s e) b

/-- An error is in the normalizer if no included word anticommutes. -/
noncomputable def normal (n : Nat) (C : Word → Bool) (e : Word) : Bool :=
  if character n C e true = 0 then true else false

def Closed (n : Nat) (C : Word → Bool) : Prop :=
  ∀ r s : Word, r.length = n → s.length = n → C r = true → C (translate r s) = C s

def Commuting (n : Nat) (C : Word → Bool) : Prop :=
  ∀ r e : Word, r.length = n → e.length = n → C r = true → C e = true → sign r e = false

def Detects (n d : Nat) (C : Word → Bool) : Prop :=
  ∀ e : Word, e.length = n → weight e < d → normal n C e = true → C e = true

theorem wordsFind {n : Nat} {f : Word → Nat}
    (h : words n f ≠ 0) : ∃ s : Word, s.length = n ∧ f s ≠ 0 := by
  induction n generalizing f with
  | zero => exact ⟨[], rfl, h⟩
  | succ n ih =>
    obtain ⟨s, hs, nz⟩ := ih (f := fun s => letters fun a => f (a :: s)) h
    change f (neutral :: s) + f (flipX :: s) + (f (flipZ :: s) + f (flipY :: s)) ≠ 0 at nz
    cases Nat.eq_zero_or_pos (f (neutral :: s)) with
    | inr h₀ => exact ⟨neutral :: s, congrArg Nat.succ hs, Nat.ne_of_gt h₀⟩
    | inl h₀ =>
      cases Nat.eq_zero_or_pos (f (flipX :: s)) with
      | inr h₁ => exact ⟨flipX :: s, congrArg Nat.succ hs, Nat.ne_of_gt h₁⟩
      | inl h₁ =>
        cases Nat.eq_zero_or_pos (f (flipZ :: s)) with
        | inr h₂ => exact ⟨flipZ :: s, congrArg Nat.succ hs, Nat.ne_of_gt h₂⟩
        | inl h₂ =>
          rw [h₀, h₁, h₂, Nat.zero_add, Nat.zero_add] at nz
          exact ⟨flipY :: s, congrArg Nat.succ hs, nz⟩

theorem characterWitness {n : Nat} {C : Word → Bool} {e : Word}
    (h : character n C e true ≠ 0) :
    ∃ r : Word, r.length = n ∧ C r = true ∧ sign r e = true := by
  obtain ⟨r, hr, nz⟩ := wordsFind h
  refine ⟨r, hr, ?_, ?_⟩
  · cases h₁ : C r with
    | true => rfl
    | false =>
      rw [h₁, show flag false = 0 from rfl, Nat.zero_mul] at nz
      exact False.elim (nz rfl)
  · cases h₂ : sign r e with
    | true => rfl
    | false =>
      rw [h₂, show sameSign false true = 0 from rfl, Nat.mul_zero] at nz
      exact False.elim (nz rfl)

theorem memberNormal {n : Nat} {C : Word → Bool} (hc : Commuting n C)
    (e : Word) (he : e.length = n) (hm : C e = true) : normal n C e = true := by
  unfold normal
  cases Nat.eq_zero_or_pos (character n C e true) with
  | inl hz => rw [ite_eq_left hz]
  | inr hp =>
    obtain ⟨r,hr,h₁,h₂⟩ := characterWitness (Nat.ne_of_gt hp)
    rw [hc r e hr he h₁ hm] at h₂
    exact False.elim (Bool.false_ne_true h₂)

theorem balanced {n : Nat} {C : Word → Bool} (hc : Closed n C)
    (e : Word) (h : character n C e true ≠ 0) :
    character n C e false = character n C e true := by
  obtain ⟨r,hr,h₁,h₂⟩ := characterWitness h
  have tr := translateWords r (fun s => flag (C s) * sameSign (sign s e) false)
  rw [hr] at tr
  unfold character
  rw [← tr]
  apply wordsEq
  intro s hs
  rw [hc r s hr hs h₁, signSum r s e (hr.trans hs.symm), h₂]
  cases sign s e <;> rfl

/-- Character orthogonality obtained by translating the stabilizer group. -/
theorem orthogonal {n : Nat} {C : Word → Bool} (hc : Closed n C) (e : Word) :
    character n C e false = character n C e true + mass n C * flag (normal n C e) := by
  unfold normal
  cases Nat.eq_zero_or_pos (character n C e true) with
  | inr hp =>
    rw [ite_eq_right (Nat.ne_of_gt hp), show flag false = 0 from rfl, Nat.mul_zero, Nat.add_zero]
    exact balanced hc e (Nat.ne_of_gt hp)
  | inl hz =>
    have h : character n C e false + character n C e true = mass n C := by
      unfold character mass
      rw [← wordsAdd]
      apply wordsEq
      intro s _
      rw [← Nat.mul_add]
      cases sign s e <;> exact Nat.mul_one _
    rw [ite_eq_left hz, show flag true = 1 from rfl, Nat.mul_one, hz, Nat.zero_add]
    rw [hz, Nat.add_zero] at h
    exact h

/-! ## Quaternary Krawtchouk coefficients in two channels

A column stores the number of commuting and anticommuting errors at each
weight. Subtracting the second channel from the first gives the coefficient
of (1+3z)^(n-i) (1-z)^i. The split allows exact nonnegative arithmetic.
-/

noncomputable def pin (j i : Nat) : Nat := if i = j then 1 else 0

abbrev Column := Nat → Bool → Nat

noncomputable def lag (h : Column) : Column
  | 0 => fun _ => 0
  | j + 1 => h j

noncomputable def inactive (h : Column) : Column := fun j b =>
  h j b + 3 * lag h j b

noncomputable def active (h : Column) : Column := fun j b =>
  h j b + (lag h j b + 2 * lag h j (!b))

noncomputable def seed : Column := fun j b => pin j 0 * sameSign false b

noncomputable def factors (u v : Nat) : Column :=
  Nat.rec (motive := fun _ => Column)
    (Nat.rec (motive := fun _ => Column) seed (fun _ f => active f) v)
    (fun _ f => inactive f) u

noncomputable def kraw (n : Nat) (b : Bool) (j i : Nat) : Nat := factors (n-i) i j b

theorem commuteFactors (h : Column) (j : Nat) (b : Bool) :
    inactive (active h) j b = active (inactive h) j b := by
  cases j with
  | zero => rfl
  | succ j =>
    change h (j+1) b + (h j b + 2*h j (!b)) + 3*(h j b + (lag h j b + 2*lag h j (!b))) =
      h (j+1) b + 3*h j b + (h j b + 3*lag h j b + 2*(h j (!b) + 3*lag h j (!b)))
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, weave (h (j+1) b), weave (h j b) (2*h j (!b)),
      exchange 3 2]

theorem activeFactor (u v j : Nat) (b : Bool) :
    factors u (v+1) j b = active (factors u v) j b := by
  induction u generalizing j with
  | zero => rfl
  | succ u ih =>
    change inactive (factors u (v+1)) j b = active (inactive (factors u v)) j b
    rw [← commuteFactors]
    unfold inactive
    rw [ih]
    cases j with
    | zero => rfl
    | succ j => exact congrArg (fun x => active (factors u v) (j+1) b + 3*x) (ih j)

theorem dropLast (a b : Nat) : (a+b)-b = a := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ, Nat.succ_sub_succ_eq_sub]
    exact ih

theorem twice (x : Nat) : 2*x = x+x := by
  rw [Nat.succ_mul, Nat.one_mul]

theorem thrice (x : Nat) : 3*x = x+(x+x) := by
  rw [Nat.succ_mul, twice, Nat.add_assoc]

/-- Row contribution for one fixed error. -/
noncomputable def term (s e : Word) (j : Nat) (b : Bool) : Nat := pin j (weight e) * sameSign (sign s e) b

noncomputable def shell (s : Word) : Column := fun j b => words s.length fun e => term s e j b

theorem shiftedShell (s : Word) (j : Nat) (b : Bool) :
    words s.length (fun e => pin j (weight e + 1) * sameSign (sign s e) b) =
    lag (shell s) j b := by
  cases j with
  | zero =>
    change _ = 0
    refine Eq.trans ?_ (wordsZero s.length)
    apply wordsEq
    intro e _
    unfold pin
    rw [ite_eq_right (Nat.ne_of_gt (Nat.zero_lt_succ (weight e))), Nat.zero_mul]
  | succ j =>
    change _ = shell s j b
    apply wordsEq
    intro e _
    unfold term pin
    cases (inferInstance : Decidable (weight e = j)) with
    | isTrue h => rw [ite_eq_left (congrArg Nat.succ h), ite_eq_left h]
    | isFalse h => rw [ite_eq_right (fun k => h (Nat.succ.inj k)), ite_eq_right h]

theorem neutralLetter (s e : Word) (j : Nat) (b : Bool) :
    letters (fun a => term (neutral :: s) (a :: e) j b) =
    term s e j b + 3 * (pin j (weight e + 1) * sameSign (sign s e) b) := by
  rw [thrice, ← Nat.add_assoc]
  have pos : sameSign (false ^^ sign s e) b = sameSign (sign s e) b := by
    cases sign s e <;> rfl
  unfold term
  rw [← pos]
  rfl

theorem changedLetter (a : Letter) (ha : (a.1 || a.2) = true) (s e : Word) (j : Nat) (b : Bool) :
    letters (fun c => term (a :: s) (c :: e) j b) = term s e j b +
      (pin j (weight e + 1) * sameSign (sign s e) b +
       2 * (pin j (weight e + 1) * sameSign (sign s e) (!b))) := by
  have neg : sameSign (true ^^ sign s e) b = sameSign (sign s e) (!b) := by
    cases sign s e <;> cases b <;> rfl
  rw [twice, ← neg]
  have pos : sameSign (false ^^ sign s e) b = sameSign (sign s e) b := by
    cases sign s e <;> rfl
  unfold term
  rw [← pos]
  obtain ⟨p,q⟩ := a
  cases p <;> cases q
  · exact False.elim (Bool.false_ne_true ha)
  · rw [← Nat.add_assoc, weave]
    rfl
  · rw [← Nat.add_assoc]
    rfl
  · rw [← Nat.add_assoc, weave, Nat.add_comm (pin j (weight e+1) * sameSign (false ^^ sign s e) b)]
    rfl

theorem shellNeutral (s : Word) (j : Nat) (b : Bool) :
    shell (neutral :: s) j b = inactive (shell s) j b := by
  change words s.length (fun e => letters fun a => term (neutral :: s) (a :: e) j b) = _
  unfold inactive
  rw [← shiftedShell]
  unfold shell
  rw [← wordsMul, ← wordsAdd]
  exact wordsEq fun e _ => neutralLetter s e j b

theorem shellActive (a : Letter) (ha : (a.1 || a.2) = true) (s : Word) (j : Nat) (b : Bool) :
    shell (a :: s) j b = active (shell s) j b := by
  change words s.length (fun e => letters fun c => term (a :: s) (c :: e) j b) = _
  unfold active
  rw [← shiftedShell, ← shiftedShell]
  unfold shell
  rw [← wordsMul, ← wordsAdd, ← wordsAdd]
  exact wordsEq fun e _ => changedLetter a ha s e j b

theorem lagEq {f g : Column} (h : ∀ j b, f j b = g j b) (j : Nat) (b : Bool) :
    lag f j b = lag g j b := by
  cases j with
  | zero => rfl
  | succ j => exact h j b

theorem shellFormula (s : Word) (j : Nat) (b : Bool) :
    shell s j b = kraw s.length b j (weight s) := by
  unfold kraw
  induction s generalizing j b with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨u, hu⟩ := Nat.le.dest (weightBound s)
    have len : s.length = u + weight s := hu.symm.trans (Nat.add_comm _ _)
    have h : ∀ i c, shell s i c = factors u (weight s) i c := by
      intro i c
      rw [ih, len, dropLast]
    cases ha : (a.1 || a.2) with
    | false =>
      have he : a = neutral := by
        obtain ⟨p,q⟩ := a
        cases p <;> cases q
        · rfl
        all_goals exact False.elim (Bool.false_ne_true ha.symm)
      rw [weight, ha, he, shellNeutral, List.length_cons, len]
      change inactive (shell s) j b = factors ((u + weight s + 1)-weight s) (weight s) j b
      rw [Nat.add_right_comm u, dropLast]
      change inactive (shell s) j b = inactive (factors u (weight s)) j b
      unfold inactive
      rw [h, lagEq h]
    | true =>
      rw [weight, ha, shellActive a ha, List.length_cons, len]
      change active (shell s) j b = factors ((u + weight s + 1)-(weight s+1)) (weight s+1) j b
      rw [Nat.succ_sub_succ_eq_sub, dropLast, activeFactor]
      unfold active
      rw [h, lagEq h, lagEq h]

noncomputable def distribution (n : Nat) (C : Word → Bool) (i : Nat) : Nat :=
  words n fun s => pin i (weight s) * flag (C s)

theorem pickBelow (w n : Nat) (h : n ≤ w) (f : Nat → Nat) (z : Nat) :
    total n (fun i => f i * (pin i w * z)) = 0 := by
  apply Eq.trans (b := total n fun _ => 0)
  · apply totalEq
    intro i hi
    unfold pin
    rw [ite_eq_right (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi h)), Nat.zero_mul, Nat.mul_zero]
  · rw [totalConst, Nat.zero_mul]

theorem pickAt {n w : Nat} (h : w < n) (f : Nat → Nat) (z : Nat) :
    total n (fun i => f i * (pin i w * z)) = f w * z := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    change total n (fun i => f i * (pin i w * z)) + f n * (pin n w * z) = f w * z
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl he =>
      subst w
      rw [pickBelow n n (Nat.le_refl n), Nat.zero_add]
      unfold pin
      rw [ite_eq_left rfl, Nat.one_mul]
    | inr hl =>
      rw [ih hl]
      unfold pin
      rw [ite_eq_right (Nat.ne_of_lt hl), Nat.zero_mul, Nat.mul_zero, Nat.add_zero]

theorem columnGrouping (n j : Nat) (C : Word → Bool) (b : Bool) :
    transform (n+1) (kraw n b) (distribution n C) j =
    words n (fun s => flag (C s) * shell s j b) := by
  apply Eq.trans (b := words n (fun s => total (n+1)
    (fun i => kraw n b j i * (pin i (weight s) * flag (C s)))))
  · rw [wordsTotal]
    apply totalEq
    intro i _
    exact (wordsMul _ _ _).symm
  · apply wordsEq
    intro s len
    have wh := weightBound s
    rw [len] at wh
    rw [pickAt (Nat.succ_le_succ wh), shellFormula, len, Nat.mul_comm]

theorem characterGrouping (n j : Nat) (C : Word → Bool) (b : Bool) :
    transform (n+1) (kraw n b) (distribution n C) j =
    words n (fun e => pin j (weight e) * character n C e b) := by
  rw [columnGrouping]
  apply Eq.trans (b := words n (fun s => words n
    (fun e => flag (C s) * term s e j b)))
  · apply wordsEq
    intro s hs
    unfold shell
    rw [hs, wordsMul]
  · rw [wordsSwap]
    apply wordsEq
    intro e _
    unfold character
    rw [← wordsMul]
    exact wordsEq fun s _ => exchange _ _ _

noncomputable def identityWord (n : Nat) : Word :=
  Nat.rec [] (fun _ s => neutral :: s) n

theorem originMass (n : Nat) (C : Word → Bool) :
    distribution n C 0 = flag (C (identityWord n)) := by
  induction n generalizing C with
  | zero => exact Nat.one_mul _
  | succ n ih =>
    refine Eq.trans ?_ (ih (fun s => C (neutral :: s)))
    change words n (fun s => letters fun a => pin 0 (weight (a::s)) * flag (C (a::s))) = _
    apply wordsEq
    intro s _
    have hz : pin 0 (weight s + 1) = 0 := by
      unfold pin
      rw [ite_eq_right (Nat.ne_of_gt (Nat.zero_lt_succ (weight s)))]
    change pin 0 (weight s) * flag (C (neutral::s)) + pin 0 (weight s+1) * flag (C (flipX::s)) +
      (pin 0 (weight s+1) * flag (C (flipZ::s)) + pin 0 (weight s+1) * flag (C (flipY::s))) = _
    rw [hz, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
    rfl

theorem distributionLe {n : Nat} {C : Word → Bool} (hc : Commuting n C) (i : Nat) :
    distribution n C i ≤ distribution n (normal n C) i := by
  apply wordsLe
  intro e he
  apply Nat.mul_le_mul_left
  cases h : C e with
  | false => exact Nat.zero_le _
  | true => rw [memberNormal hc e he h]; exact Nat.le_refl _

theorem nearbyDistribution {n d : Nat} {C : Word → Bool} (hc : Commuting n C)
    (hd : Detects n d C) (i : Nat) (hi : i < d) :
    distribution n C i = distribution n (normal n C) i := by
  apply Nat.le_antisymm (distributionLe hc i)
  apply wordsLe
  intro e he
  cases (inferInstance : Decidable (weight e = i)) with
  | isFalse h =>
    unfold pin
    rw [ite_eq_right h, Nat.zero_mul, Nat.zero_mul]
    exact Nat.le_refl _
  | isTrue h =>
    rw [← h] at hi
    apply Nat.mul_le_mul_left
    cases hm : normal n C e with
    | false => exact Nat.zero_le _
    | true => rw [hd e he hi hm]; exact Nat.le_refl _

/-- Qubit MacWilliams identity with the sign channels on opposite sides.
The proof counts the same pairs first by stabilizer weight and then by
error weight. Degenerate stabilizer codes are included. -/
theorem macWilliams {n : Nat} {C : Word → Bool} (h : Closed n C) (j : Nat) :
    transform (n+1) (kraw n false) (distribution n C) j =
    transform (n+1) (kraw n true) (distribution n C) j +
      mass n C * distribution n (normal n C) j := by
  rw [characterGrouping, characterGrouping]
  unfold distribution
  rw [← wordsMul, ← wordsAdd]
  apply wordsEq
  intro e _
  rw [orthogonal h e, Nat.mul_add, exchange (pin _ _) (mass _ _)]

theorem qubitSpectrum {n d : Nat} {C : Word → Bool}
    (unit : C (identityWord n) = true) (group : Closed n C)
    (commute : Commuting n C) (detect : Detects n d C) :
    Spectrum (n+1) (mass n C) d (kraw n false) (kraw n true)
      (distribution n C) (distribution n (normal n C)) := by
  constructor
  · rw [originMass, unit]; rfl
  · exact fun j _ => ⟨macWilliams group j, distributionLe commute j,
      nearbyDistribution commute detect j⟩

/-- A stabilizer of size 2^m on n=k+m qubits, with no logical below d.
The price comparison is executed on low-to-high words. Only the exact
values of the two totals at each row must be represented. -/
theorem qubitRate {n k bad m e d : Nat} {C : Word → Bool} {g : Nat → Nat}
    (unit : C (identityWord n) = true) (group : Closed n C)
    (commute : Commuting n C) (detect : Detects n d C) (size : mass n C = 2^m)
    (used : k+m = n) (target : bad+e = n)
    (support : ∀ j, d ≤ j → j < n+1 → g j = 0)
    (x y : Nat → Nat → UInt64) (t : Nat → Nat)
    (left : ∀ i, i < n+1 →
      number (x i) (t i) = adjoint (n+1) g (kraw n true) i + 2^e * g i)
    (right : ∀ i, i < n+1 → number (y i) (t i) = adjoint (n+1) g (kraw n false) i)
    (strict : compareRun 1 (x 0) (y 0) (t 0) = 0)
    (rest : ∀ i, i < n → compareRun 1 (x (i+1)) (y (i+1)) (t (i+1)) ≠ 2) : k < bad := by
  have spec := qubitSpectrum unit group commute detect
  rw [size] at spec
  exact checkedRate used target support x y t left right strict rest spec

/-! ## Parallel coset enumeration

One machine word stores a coordinate in 64 Pauli words. When a generator
is added to the whole block, a coordinate either stays put or all its
bits are complemented. Subtraction from the maximal word implements this
without a shift, division, lookup, or assumption about the old word.
-/

theorem finalRemainder {w z fuel : Nat} (hw : 0 < w) (hz : z < w) (hf : z < fuel) :
    Nat.modCore.go w hw fuel z hf = z := by
  cases fuel with
  | zero => exact False.elim (Nat.not_lt_zero _ hf)
  | succ f =>
    rw [Nat.modCore.go]
    split
    · exact False.elim (Nat.not_le_of_lt hz (by assumption))
    · rfl

theorem reduceOnce {w z : Nat} (hw : 0 < w) (hz : z < w) : (w+z) % w = z := by
  have en : w ≤ w+z := Nat.le_add_right _ _
  have sub : (w+z)-w = z := by rw [Nat.add_comm, dropLast]
  have eq : (w+z) % w = Nat.modCore (w+z) w := by
    generalize hy : w+z = y
    rw [hy] at en
    cases y with
    | zero => exact False.elim (Nat.not_le_of_lt hw en)
    | succ y =>
      change (if w ≤ y+1 then Nat.modCore (y+1) w else y+1) = Nat.modCore (y+1) w
      exact ite_eq_left en
  rw [eq]
  unfold Nat.modCore
  split
  · rw [Nat.modCore.go]
    split
    · exact (finalRemainder _ (show (w+z)-w < w by rw [sub]; exact hz) _).trans sub
    · contradiction
  · contradiction

noncomputable def parallelStep (s command : UInt64) : UInt64 :=
  wordStep s command 0 s

theorem parallelBody (s command : UInt64) :
    parallelStep s command = (if 0 < command then 18446744073709551615 - s else s) := by
  have h : ¬command < (0:UInt64) := Nat.not_lt_zero command.toNat
  unfold parallelStep
  rw [wordBody,ite_eq_right h]

theorem reflectWord (s : UInt64) (z : Nat) (h : s.toNat + z + 1 = 2^64) :
    ((18446744073709551615:UInt64) - s).toNat = z := by
  have aux : 2^64 - s.toNat = z+1 := by
    rw [← h, Nat.add_assoc, Nat.add_comm s.toNat, dropLast]
  have hz : z < 2^64 := by
    rw [← h, Nat.add_assoc]
    exact Nat.le_add_left _ _
  rw [UInt64.toNat_sub, aux, Nat.add_assoc, Nat.add_comm z]
  exact reduceOnce (w := 2^64) (by decide) hz

/-- All four arguments are unconstrained machine words. -/
theorem wordEvaluation (s a b z : UInt64) :
    (wordStep s a b z).toNat = (if a.toNat < b.toNat then 0 else
      if b.toNat < a.toNat then (2^64-1)-z.toNat else s.toNat) := by
  rw [wordBody]
  cases (inferInstance : Decidable (a < b)) with
  | isTrue h =>
    rw [ite_eq_left h, ite_eq_left (show a.toNat < b.toNat from h)]
    rfl
  | isFalse h =>
    rw [ite_eq_right h, ite_eq_right (show ¬a.toNat < b.toNat from h)]
    cases (inferInstance : Decidable (b < a)) with
    | isFalse l => rw [ite_eq_right l, ite_eq_right (show ¬b.toNat < a.toNat from l)]
    | isTrue l =>
      rw [ite_eq_left l, ite_eq_left (show b.toNat < a.toNat from l)]
      obtain ⟨x,hx⟩ := Nat.le.dest (show z.toNat+1 ≤ 2^64 from z.toNat_lt)
      rw [Nat.add_right_comm] at hx
      rw [reflectWord _ _ hx, ← hx, dropLast, Nat.add_comm z.toNat, dropLast]

noncomputable def pack (n : Nat) (f : Nat → Bool) : Nat := total n (fun i => 2^i * flag (f i))

theorem planes (n : Nat) (f : Nat → Bool) :
    pack n f + pack n (fun i => !(f i)) + 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have pair : 2^n * flag (f n) + 2^n * flag (!(f n)) = 2^n := by
      rw [← Nat.mul_add]
      cases f n <;> exact Nat.mul_one _
    change pack n f + 2^n * flag (f n) + (pack n (fun i => !(f i)) + 2^n * flag (!(f n))) + 1 =
      2^(n+1)
    rw [weave, pair, Nat.add_right_comm _ _ 1, ih, Nat.pow_succ, Nat.mul_comm, twice]

theorem packedBound (n : Nat) (f : Nat → Bool) : pack n f < 2^n := by
  rw [← planes n f]
  exact Nat.succ_le_succ (Nat.le_add_right _ _)

theorem lastLane (n : Nat) (f : Nat → Bool) (b : Bool) :
    pack (n+1) (fun i => if i = n then b else f i) = pack n f + 2^n * flag b := by
  change pack n (fun i => if i = n then b else f i) + 2^n * flag (if n = n then b else f n) =
    pack n f + 2^n * flag b
  rw [ite_eq_left rfl]
  apply congrArg (· + 2^n * flag b)
  exact totalEq fun i hi => by dsimp only; rw [ite_eq_right (Nat.ne_of_lt hi)]

theorem unpack {n z : Nat} (h : z < 2^n) : ∃ f, pack n f = z := by
  induction n generalizing z with
  | zero =>
    exact ⟨fun _ => false, (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)).symm⟩
  | succ n ih =>
    cases Nat.lt_or_ge z (2^n) with
    | inl h₀ =>
      obtain ⟨f, hf⟩ := ih h₀
      refine ⟨fun i => if i = n then false else f i, ?_⟩
      rw [lastLane, hf]
      rfl
    | inr h₁ =>
      obtain ⟨u, hu⟩ := Nat.le.dest h₁
      rw [← hu, Nat.pow_succ, Nat.mul_comm, twice] at h
      obtain ⟨f, hf⟩ := ih (Nat.add_lt_add_iff_left.mp h)
      refine ⟨fun i => if i = n then true else f i, ?_⟩
      rw [lastLane, hf, show flag true = 1 from rfl, Nat.mul_one, Nat.add_comm]
      exact hu

noncomputable def invert (command : UInt64) (b : Bool) : Bool :=
  if 0 < command then !b else b

noncomputable def planeRun (s : UInt64) (x : Nat → UInt64) (t : Nat) : UInt64 :=
  Nat.rec s (fun i z => parallelStep z (x i)) t

noncomputable def bitRun (f : Nat → Bool) (x : Nat → UInt64) (t i : Nat) : Bool :=
  Nat.rec (f i) (fun j b => invert (x j) b) t

theorem planeStep (s c : UInt64) (f : Nat → Bool) (h : s.toNat = pack 64 f) :
    (parallelStep s c).toNat = pack 64 (fun i => invert c (f i)) := by
  rw [parallelBody]
  unfold invert
  cases (inferInstance : Decidable (0 < c)) with
  | isFalse hc => rw [ite_eq_right hc]; exact h.trans (totalEq fun i _ => by dsimp only; rw [ite_eq_right hc])
  | isTrue hc =>
    rw [ite_eq_left hc]
    apply Eq.trans (b := pack 64 (fun i => !(f i)))
    · exact reflectWord _ _ (by rw [h]; exact planes _ _)
    · exact totalEq fun i _ => by dsimp only; rw [ite_eq_left hc]

theorem planeTrajectory (s : UInt64) (f : Nat → Bool) (h : s.toNat = pack 64 f)
    (x : Nat → UInt64) (t : Nat) :
    (planeRun s x t).toNat = pack 64 (bitRun f x t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact planeStep (planeRun s x t) (x t) (bitRun f x t) ih

/-- All 64 lanes of every input, including a noncanonical command word.
The initial representation is fixed before the input history is chosen. -/
theorem parallelTruth (s : UInt64) :
    ∃ f, pack 64 f = s.toNat ∧ ∀ x t,
      (planeRun s x t).toNat = pack 64 (bitRun f x t) ∧
      pack 64 (bitRun f x t) < 2^64 := by
  obtain ⟨f, hf⟩ := unpack s.toNat_lt
  exact ⟨f, hf, fun x t => ⟨planeTrajectory s f hf.symm x t, packedBound _ _⟩⟩

end QuantumBounds

namespace QuantumBounds

/-! ## Shortest period of the rotated square lattice

The coefficients, generators, and both coordinates below are signed
integers. Only absolute values are compared. For two nonzero coefficients,
at least one of the coordinates is a sum without cancellation.
-/

noncomputable def negative : Int → Bool
  | .ofNat _ => false
  | .negSucc _ => true

noncomputable def signed (b : Bool) (x : Nat) : Int :=
  if b then -Int.ofNat x else Int.ofNat x

theorem signedProduct (i p : Int) :
    i*p = signed (negative i ^^ negative p) (i.natAbs * p.natAbs) := by
  cases i <;> cases p <;> rfl

theorem magnitude (b : Bool) (x : Nat) : (signed b x).natAbs = x := by
  cases b with
  | false => rfl
  | true => exact Int.natAbs_neg _

theorem productMagnitude (i p : Int) : (i*p).natAbs = i.natAbs * p.natAbs := by
  rw [signedProduct, magnitude]

theorem sameSum (b : Bool) (x y : Nat) :
    (signed b x + signed b y).natAbs = x + y := by
  cases b with
  | false => rfl
  | true =>
    cases x with
    | zero =>
      cases y with
      | zero => rfl
      | succ y => exact (Nat.zero_add _).symm
    | succ x =>
      cases y with
      | zero => rfl
      | succ y => exact congrArg Nat.succ (Nat.succ_add x y).symm

theorem signedDifference (b c : Bool) (h : b ≠ c) (x y : Nat) :
    (signed b x - signed c y).natAbs = x+y := by
  rw [Int.sub_eq_add_neg]
  cases b <;> cases c
  · exact False.elim (h rfl)
  · change (Int.ofNat x + - -Int.ofNat y).natAbs = x+y
    rw [Int.neg_neg]; rfl
  · exact sameSum true _ _
  · exact False.elim (h rfl)

theorem signs (a b c d : Bool) :
    (a ^^ c) ≠ (b ^^ d) ∨ (a ^^ d) = (b ^^ c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | exact Or.inr rfl | exact Or.inl (by decide)

theorem oneCoordinate (p q i j : Int) :
    (i*p - j*q).natAbs = i.natAbs*p.natAbs + j.natAbs*q.natAbs ∨
    (i*q + j*p).natAbs = i.natAbs*q.natAbs + j.natAbs*p.natAbs := by
  rw [signedProduct i p, signedProduct j q, signedProduct i q, signedProduct j p]
  cases signs (negative i) (negative j) (negative p) (negative q) with
  | inl h => exact Or.inl (signedDifference _ _ h _ _)
  | inr h => exact Or.inr (by rw [h]; exact sameSum _ _ _)

theorem zeroProduct (x : Int) : 0*x = 0 := by
  cases x with
  | ofNat a => exact congrArg Int.ofNat (Nat.zero_mul a)
  | negSucc a => exact congrArg Int.negOfNat (Nat.zero_mul (a+1))

theorem oneProduct (x : Int) : 1*x = x := by
  cases x with
  | ofNat a => exact congrArg Int.ofNat (Nat.one_mul a)
  | negSucc a => exact congrArg Int.negOfNat (Nat.one_mul (a+1))

theorem leftZero (x : Int) : 0+x = x := by
  cases x with
  | ofNat a => exact congrArg Int.ofNat (Nat.zero_add a)
  | negSucc a => rfl

theorem rightZero (x : Int) : x+0 = x := by
  cases x <;> rfl

theorem absoluteZero {x : Int} (h : x.natAbs = 0) : x = 0 := by
  cases x with
  | ofNat a => exact congrArg Int.ofNat h
  | negSucc a => exact False.elim (Nat.ne_of_gt (Nat.zero_lt_succ a) h)

theorem absolutePositive {x : Int} (h : x ≠ 0) : 0 < x.natAbs :=
  Nat.pos_of_ne_zero fun eq => h (absoluteZero eq)

noncomputable def periodLength (p q i j : Int) : Nat := (i*p-j*q).natAbs + (i*q+j*p).natAbs

theorem stretch {a : Nat} (ha : 0 < a) (b : Nat) : b ≤ a*b :=
  Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ ha)

theorem shortestPeriod (p q i j : Int) (nz : i ≠ 0 ∨ j ≠ 0) :
    p.natAbs + q.natAbs ≤ periodLength p q i j := by
  unfold periodLength
  cases Nat.eq_zero_or_pos i.natAbs with
  | inl hi =>
    have zi := absoluteZero hi
    have hj : 0 < j.natAbs := absolutePositive (nz.resolve_left (fun f => f zi))
    subst i
    rw [zeroProduct, zeroProduct, Int.sub_eq_add_neg, leftZero, leftZero,
      Int.natAbs_neg, productMagnitude, productMagnitude, Nat.add_comm p.natAbs]
    exact Nat.add_le_add (stretch hj _) (stretch hj _)
  | inr hi =>
    cases Nat.eq_zero_or_pos j.natAbs with
    | inl hj =>
      have zj := absoluteZero hj
      subst j
      rw [zeroProduct, zeroProduct, Int.sub_eq_add_neg, show -(0:Int) = 0 from rfl,
        rightZero, rightZero, productMagnitude, productMagnitude]
      exact Nat.add_le_add (stretch hi _) (stretch hi _)
    | inr hj =>
      cases oneCoordinate p q i j with
      | inl h =>
        rw [h]
        exact Nat.le_trans (Nat.add_le_add (stretch hi _) (stretch hj _)) (Nat.le_add_right _ _)
      | inr h =>
        rw [h, Nat.add_comm p.natAbs]
        exact Nat.le_trans (Nat.add_le_add (stretch hi _) (stretch hj _)) (Nat.le_add_left _ _)

theorem basisPeriod (p q : Int) : periodLength p q 1 0 = p.natAbs + q.natAbs := by
  unfold periodLength
  rw [oneProduct, oneProduct, zeroProduct, zeroProduct, Int.sub_eq_add_neg,
    show -(0:Int) = 0 from rfl, rightZero, rightZero]

theorem crossTerm (a x : Nat) :
    a*a + (a+x)*(a+x) = a*(a+x) + a*(a+x) + x*x := by
  rw [distribute a x (a+x), Nat.mul_add x, Nat.mul_comm x a,
      Nat.add_left_comm (a*(a+x)), ← Nat.add_assoc (a*a) (a*x)]
  rw [← Nat.add_assoc, ← Nat.mul_add]

theorem squareSplit (a b : Nat) :
    (a+b)*(a+b) = a*a + b*b + (a*b + a*b) := by
  rw [distribute, Nat.mul_add, Nat.mul_add, Nat.mul_comm b a, Nat.add_comm (a*b) (b*b), weave]

theorem squareGapRight (a x : Nat) :
    (a+(a+x))*(a+(a+x)) + x*x = 2 * (a*a + (a+x)*(a+x)) := by
  rw [squareSplit, Nat.add_assoc, ← crossTerm, twice]

theorem sumCancel (a : Nat) {b c : Nat} (h : a+b = a+c) : b = c :=
  Nat.le_antisymm (cancelSum _ (Nat.le_of_eq h)) (cancelSum _ (Nat.le_of_eq h.symm))

theorem squareSlope (a b : Nat) :
    (a+b)*(a+b) ≤ 2*(a*a+b*b) ∧ ((a+b)*(a+b) = 2*(a*a+b*b) ↔ a=b) := by
  have one (u v : Nat) (h : u ≤ v) :
      (u+v)*(u+v) ≤ 2*(u*u+v*v) ∧ ((u+v)*(u+v) = 2*(u*u+v*v) → u=v) := by
    obtain ⟨x, hx⟩ := Nat.le.dest h
    subst v
    rw [← squareGapRight]
    refine ⟨Nat.le_add_right _ _, ?_⟩
    intro he
    have hz : x*x = 0 := sumCancel _ he.symm
    have z := (Nat.mul_eq_zero.mp hz).elim id id
    rw [z, Nat.add_zero]
  have equal : a=b → (a+b)*(a+b) = 2*(a*a+b*b) := by
    intro h
    subst b
    exact squareGapRight a 0
  cases Nat.le_total a b with
  | inl h => exact ⟨(one a b h).1, (one a b h).2, equal⟩
  | inr h =>
    obtain ⟨le, eq⟩ := one b a h
    rw [Nat.add_comm b, Nat.add_comm (b*b)] at le eq
    exact ⟨le, fun e => (eq e).symm, equal⟩

noncomputable def torusSize (p q : Int) : Nat := 2 * (p.natAbs*p.natAbs + q.natAbs*q.natAbs)

noncomputable def torusDistance (p q : Int) : Nat := p.natAbs + q.natAbs

/-- Sharp length and score for the rotated square torus. All integer
periods are covered, including negative slopes and either zero coordinate. -/
theorem torusBounds (p q : Int) (nz : p ≠ 0 ∨ q ≠ 0) :
    0 < torusDistance p q ∧
    periodLength p q 1 0 = torusDistance p q ∧
    (∀ i j : Int, i ≠ 0 ∨ j ≠ 0 → torusDistance p q ≤ periodLength p q i j) ∧
    2 * (torusDistance p q * torusDistance p q) ≤ 2 * torusSize p q ∧
    (2 * (torusDistance p q * torusDistance p q) = 2 * torusSize p q ↔
      p.natAbs = q.natAbs) := by
  have hs := squareSlope p.natAbs q.natAbs
  refine ⟨?_, basisPeriod p q, shortestPeriod p q, Nat.mul_le_mul_left 2 hs.1, ?_⟩
  · cases nz with
    | inl h => exact Nat.lt_of_lt_of_le (absolutePositive h) (Nat.le_add_right _ _)
    | inr h => exact Nat.lt_of_lt_of_le (absolutePositive h) (Nat.le_add_left _ _)
  · constructor
    · intro h
      exact hs.2.mp (Nat.le_antisymm
        (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h) Nat.zero_lt_two)
        (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h.symm) Nat.zero_lt_two))
    · exact fun h => congrArg (2*·) (hs.2.mpr h)

/-! ## Incidences and Euler characteristic

The counts are for the complex, including any repeated incidences.
The code presentation can drop dependent rows. An upper column bound
alone does not supply two incidences per edge.
-/

noncomputable def column (v : Nat) (M : Nat → Nat → Nat) (i : Nat) : Nat :=
  total v fun r => M r i

noncomputable def shortage (v e : Nat) (M : Nat → Nat → Nat) : Nat :=
  total e fun i => 2 - column v M i

def Incidence (v e : Nat) (M : Nat → Nat → Nat) : Prop :=
  (∀ r, r < v → total e (M r) ≤ 4) ∧ (∀ i, i < e → column v M i ≤ 2)

theorem deficit {x y : Nat} (h : x ≤ y) : x + (y-x) = y := by
  obtain ⟨z, he⟩ := Nat.le.dest h
  subst y
  rw [Nat.add_comm x z, dropLast, Nat.add_comm]

theorem columnCount {v e : Nat} {M : Nat → Nat → Nat} (h : Incidence v e M) :
    2*e ≤ 4*v + shortage v e M := by
  have rowBound : total v (fun r => total e (M r)) ≤ 4*v := by
    rw [← totalConst]
    exact totalLe h.1
  have count : total v (fun r => total e (M r)) + shortage v e M = 2*e := by
    rw [totalSwap]
    change total e (column v M) + total e (fun i => 2 - column v M i) = 2*e
    rw [← totalAdd, ← totalConst]
    exact totalEq fun i hi => deficit (h.2 i hi)
  rw [← count]
  exact Nat.add_le_add_right rowBound _

theorem combinedCount {v e f : Nat} {X Z : Nat → Nat → Nat}
    (hx : Incidence v e X) (hz : Incidence f e Z) :
    4*e ≤ 4*(v+f) + (shortage v e X + shortage f e Z) := by
  have h := Nat.add_le_add (columnCount hx) (columnCount hz)
  rw [← distribute, weave, ← Nat.mul_add] at h
  exact h

/-- The boundary form for an orientable surface. The Euler relation is
an explicit topological input independent of the two incidence matrices. -/
theorem eulerWithBoundary {v e f g t : Nat} {X Z : Nat → Nat → Nat}
    (hx : Incidence v e X) (hz : Incidence f e Z)
    (euler : v + f + 2*g + t = e + 2) :
    8*g + 4*t ≤ 8 + (shortage v e X + shortage f e Z) := by
  apply cancelSum (4*(v+f))
  have lhs : 4*(v+f) + (8*g + 4*t) = 4*e + 8 := by
    have he := congrArg (4*·) euler
    rw [Nat.mul_add, Nat.mul_add, ← reassoc 4 2, Nat.mul_add 4 e, Nat.add_assoc] at he
    exact he
  rw [lhs, ← Nat.add_assoc, Nat.add_right_comm (4*(v+f)) 8]
  exact Nat.add_le_add_right (combinedCount hx hz) _

theorem fullColumns {v e : Nat} {M : Nat → Nat → Nat} (h : ∀ i, i < e → column v M i = 2) :
    shortage v e M = 0 := by
  unfold shortage
  apply Eq.trans (b := total e fun _ => 0)
  · exact totalEq fun i hi => by rw [h i hi, Nat.sub_self]
  · rw [totalConst, Nat.zero_mul]

/-- Every edge has two ends and two incident face sides. -/
theorem closedEuler {v e f g : Nat} {X Z : Nat → Nat → Nat}
    (xr : ∀ r, r < v → total e (X r) ≤ 4) (zr : ∀ r, r < f → total e (Z r) ≤ 4)
    (xc : ∀ i, i < e → column v X i = 2) (zc : ∀ i, i < e → column f Z i = 2)
    (euler : v + f + 2*g = e + 2) :
    e ≤ v + f ∧ g ≤ 1 := by
  have hx : Incidence v e X := ⟨xr, fun i hi => Nat.le_of_eq (xc i hi)⟩
  have hz : Incidence f e Z := ⟨zr, fun i hi => Nat.le_of_eq (zc i hi)⟩
  have h := combinedCount hx hz
  have k := eulerWithBoundary (t := 0) hx hz euler
  rw [fullColumns xc, fullColumns zc] at h k
  exact ⟨Nat.le_of_mul_le_mul_left h (by decide),
         Nat.le_of_mul_le_mul_left (show 8*g ≤ 8*1 from k) (by decide)⟩

/-- Counts of an interlaced family of square bands attached along a
rectangular strip. There is one boundary component. -/
theorem bandCounts (g : Nat) :
    (16*g+4) + (10*g+1) + 2*g + 1 = (28*g+4) + 2 ∧
    2*(28*g+4) = 4*(10*g+1) + (16*g+4) := by
  constructor
  · rw [weave, ← distribute, Nat.add_right_comm _ (4+1), ← distribute]
  · rw [Nat.mul_add, Nat.mul_add, ← reassoc, ← reassoc, weave, ← distribute]

theorem failedIncidenceConverse :
    36 + 21 + 2*2 + 1 = 60+2 ∧ 2*60 = 4*21 + 36 ∧ 36+21 < 60 ∧ 1 < 2 :=
  ⟨(bandCounts 2).1, (bandCounts 2).2, by decide, by decide⟩

/-! ## Recovering the first nontrivial logical weight -/

theorem letterZero {f : Letter → Nat} (h : letters f = 0) (a : Letter) : f a = 0 := by
  have left := Nat.eq_zero_of_add_eq_zero_right h
  have right := Nat.eq_zero_of_add_eq_zero_left h
  obtain ⟨p,q⟩ := a
  cases p <;> cases q
  · exact Nat.eq_zero_of_add_eq_zero_right left
  · exact Nat.eq_zero_of_add_eq_zero_right right
  · exact Nat.eq_zero_of_add_eq_zero_left left
  · exact Nat.eq_zero_of_add_eq_zero_left right

theorem wordsVanish {n : Nat} {f : Word → Nat}
    (h : words n f = 0) (e : Word) (len : e.length = n) : f e = 0 := by
  subst n
  induction e generalizing f with
  | nil => exact h
  | cons a e ih =>
    exact letterZero (f := fun b => f (b :: e))
      (ih (f := fun s => letters fun b => f (b :: s)) h) a

noncomputable def surplus (n : Nat) (C : Word → Bool) (j : Nat) (e : Word) : Nat :=
  if C e then 0 else pin j (weight e) * flag (normal n C e)

theorem massGap {n : Nat} {C : Word → Bool} (hc : Commuting n C) (j : Nat) :
    distribution n C j + words n (surplus n C j) = distribution n (normal n C) j := by
  unfold distribution
  rw [← wordsAdd]
  apply wordsEq
  intro e he
  unfold surplus
  cases h : C e with
  | true => rw [memberNormal hc e he h]; rfl
  | false =>
    rw [show flag false = 0 from rfl, Nat.mul_zero, Nat.zero_add]
    rfl

theorem detectedIff {n d : Nat} {C : Word → Bool} (hc : Commuting n C) :
    Detects n d C ↔ ∀ j, j < d → distribution n C j = distribution n (normal n C) j := by
  constructor
  · exact fun h => nearbyDistribution hc h
  · intro rows e len lt he
    have hz : words n (surplus n C (weight e)) = 0 :=
      sumCancel _ ((massGap hc (weight e)).trans (rows _ lt).symm)
    have h := wordsVanish hz e len
    unfold surplus at h
    cases hm : C e with
    | true => rfl
    | false =>
      rw [hm, he] at h
      unfold pin at h
      rw [ite_eq_left rfl] at h
      exact False.elim (Nat.zero_ne_one h.symm)

def LogicalAt (n : Nat) (C : Word → Bool) (j : Nat) : Prop :=
  ∃ e : Word, e.length = n ∧ weight e = j ∧ normal n C e = true ∧ C e = false

theorem weightWitness {n j : Nat} {C : Word → Bool} (hc : Commuting n C)
    (lt : distribution n C j < distribution n (normal n C) j) : LogicalAt n C j := by
  have nz : words n (surplus n C j) ≠ 0 := by
    intro hz
    have e := massGap hc j
    rw [hz, Nat.add_zero] at e
    exact Nat.ne_of_lt lt e
  obtain ⟨e, he, pos⟩ := wordsFind nz
  refine ⟨e, he, ?_, ?_, ?_⟩
  · cases (inferInstance : Decidable (weight e = j)) with
    | isTrue h => exact h
    | isFalse h =>
      unfold surplus pin at pos
      rw [ite_eq_right h, Nat.zero_mul] at pos
      cases h' : C e <;> rw [h'] at pos <;> exact False.elim (pos rfl)
  · cases h : normal n C e with
    | true => rfl
    | false =>
      unfold surplus at pos
      rw [h, show flag false = 0 from rfl, Nat.mul_zero] at pos
      cases h' : C e <;> rw [h'] at pos <;> exact False.elim (pos rfl)
  · cases h : C e with
    | false => rfl
    | true => unfold surplus at pos; rw [h] at pos; exact False.elim (pos rfl)

/-! ## Restriction and cleaning in a finite Pauli group -/

theorem identityLength (n : Nat) : (identityWord n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem sumLength (a b : Word) : (translate a b).length = a.length := by
  induction a generalizing b with
  | nil => rfl
  | cons a r ih => exact congrArg Nat.succ (ih b.tail)

theorem xorFlip (a b : Letter) : addLetter a b = addLetter b a := by
  unfold addLetter
  rw [Bool.xor_comm a.1, Bool.xor_comm a.2]

theorem swapWords (a b : Word) (len : a.length = b.length) :
    translate a b = translate b a := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons b s => exact False.elim (Nat.ne_of_lt (Nat.zero_lt_succ _) len)
  | cons a r ih =>
    cases b with
    | nil => exact False.elim (Nat.ne_of_gt (Nat.zero_lt_succ _) len)
    | cons b s =>
      change addLetter a b :: translate r s = addLetter b a :: translate s r
      rw [xorFlip a b, ih s (Nat.succ.inj len)]

theorem antiSwap (a b : Letter) : anti a b = anti b a := by
  unfold anti
  rw [Bool.xor_comm, Bool.and_comm a.1, Bool.and_comm a.2]

theorem signSwap (a b : Word) (len : a.length = b.length) : sign a b = sign b a := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons b s => exact False.elim (Nat.ne_of_lt (Nat.zero_lt_succ _) len)
  | cons a r ih =>
    cases b with
    | nil => exact False.elim (Nat.ne_of_gt (Nat.zero_lt_succ _) len)
    | cons b s =>
      change (anti a b ^^ sign r s) = (anti b a ^^ sign s r)
      rw [antiSwap a b, ih s (Nat.succ.inj len)]

theorem signZero (n : Nat) (s : Word) : sign (identityWord n) s = false := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change (anti neutral (s.headD neutral) ^^ sign (identityWord n) s.tail) = false
    rw [ih]
    rfl

theorem sumZero (r : Word) : translate (identityWord r.length) r = r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    change addLetter neutral a :: translate (identityWord r.length) r = a :: r
    rw [ih]
    obtain ⟨x,y⟩ := a
    cases x <;> cases y <;> rfl

theorem cancelLetter (a b : Letter) : addLetter a (addLetter a b) = b := by
  obtain ⟨p,q⟩ := a
  obtain ⟨x,y⟩ := b
  cases p <;> cases q <;> cases x <;> cases y <;> rfl

theorem cancelWord (a b : Word) (len : a.length = b.length) : translate a (translate a b) = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons b s => exact False.elim (Nat.ne_of_lt (Nat.zero_lt_succ _) len)
  | cons a r ih =>
    cases b with
    | nil => exact False.elim (Nat.ne_of_gt (Nat.zero_lt_succ _) len)
    | cons b s =>
      change addLetter a (addLetter a b) :: translate r (translate r s) = b :: s
      rw [cancelLetter, ih s (Nat.succ.inj len)]

theorem addLetterAssoc (a b c : Letter) : addLetter (addLetter a b) c = addLetter a (addLetter b c) := by
  unfold addLetter
  exact congr (congrArg Prod.mk (Bool.xor_assoc _ _ _)) (Bool.xor_assoc _ _ _)

theorem addWordAssoc (a b c : Word) (len : a.length = b.length) :
    translate (translate a b) c = translate a (translate b c) := by
  induction a generalizing b c with
  | nil => rfl
  | cons a r ih =>
    cases b with
    | nil => exact False.elim (Nat.ne_of_gt (Nat.zero_lt_succ _) len)
    | cons b s =>
      change addLetter (addLetter a b) (c.headD neutral) :: translate (translate r s) c.tail =
        addLetter a (addLetter b (c.headD neutral)) :: translate r (translate s c.tail)
      rw [addLetterAssoc, ih s c.tail (Nat.succ.inj len)]

theorem normalIff {n : Nat} {C : Word → Bool} {e : Word} : normal n C e = true ↔
    ∀ r : Word, r.length = n → C r = true → sign r e = false := by
  unfold normal
  constructor
  · intro hn r hr inc
    have hz : character n C e true = 0 := by
      split at hn
      · assumption
      · exact False.elim (Bool.false_ne_true hn)
    have h := wordsVanish hz r hr
    rw [inc] at h
    cases hs : sign r e with
    | false => rfl
    | true => rw [hs] at h; exact False.elim (Nat.zero_ne_one h.symm)
  · intro h
    cases Nat.eq_zero_or_pos (character n C e true) with
    | inl z => rw [ite_eq_left z]
    | inr p =>
      obtain ⟨r, hr, hm, hs⟩ := characterWitness (Nat.ne_of_gt p)
      rw [h r hr hm] at hs
      exact False.elim (Bool.false_ne_true hs)

theorem normalSum {n : Nat} {C : Word → Bool} {r s : Word}
    (hr : r.length = n) (hs : s.length = n)
    (nr : normal n C r = true) (ns : normal n C s = true) :
    normal n C (translate r s) = true := by
  apply normalIff.mpr
  intro u hu h
  rw [signSwap u _ (by rw [sumLength, hu, hr]), signSum _ _ _ (hr.trans hs.symm),
      signSwap r u (hr.trans hu.symm), signSwap s u (hs.trans hu.symm),
      normalIff.mp nr u hu h, normalIff.mp ns u hu h]
  rfl

/-! A shifted double count yields both cleaning and the two-region bound. -/

def Correct (n : Nat) (C D : Word → Bool) : Prop :=
  ∀ e : Word, e.length = n → D e = true → normal n C e = true → C e = true

noncomputable def overlapCount (n : Nat) (C D : Word → Bool) : Nat :=
  words n fun s => flag (C s) * flag (D s)

noncomputable def matchesOn (n : Nat) (C D : Word → Bool) (x : Word) : Nat :=
  words n fun s => flag (C s) * flag (normal n D (translate x s))

noncomputable def weighted (n : Nat) (C D : Word → Bool) (x : Word) (b : Bool) : Nat :=
  words n fun s => flag (C s) * character n D (translate x s) b

theorem shiftSign (p q b : Bool) : sameSign (p ^^ q) b = sameSign q (p ^^ b) := by
  cases p <;> cases q <;> cases b <;> rfl

theorem shiftedSwap {n : Nat} (C D : Word → Bool) (x : Word) (hx : x.length = n) (b : Bool) :
    weighted n C D x b = words n (fun e => flag (D e) * character n C e (sign x e ^^ b)) := by
  apply Eq.trans (b := words n (fun s => words n
    (fun e => flag (C s) * (flag (D e) * sameSign (sign e (translate x s)) b))))
  · exact wordsEq fun s _ => (wordsMul _ _ _).symm
  rw [wordsSwap]
  apply wordsEq
  intro e he
  unfold character
  rw [← wordsMul]
  apply wordsEq
  intro s hs
  rw [signSwap e _ (by rw [sumLength, he, hx]), signSum _ _ _ (hx.trans hs.symm),
      shiftSign, exchange]

theorem weightedLeft {n : Nat} (C D : Word → Bool) (hd : Closed n D) (x : Word) :
    weighted n C D x false = weighted n C D x true + mass n D * matchesOn n C D x := by
  unfold weighted matchesOn
  rw [← wordsMul, ← wordsAdd]
  apply wordsEq
  intro s _
  rw [orthogonal hd, Nat.mul_add, exchange (flag _) (mass _ _)]

theorem unshiftedRow {n : Nat} {C : Word → Bool} (hc : Closed n C)
    (e x : Word) (h : normal n C e = true → sign x e = false) :
    character n C e (sign x e ^^ false) =
    character n C e (sign x e ^^ true) + mass n C * flag (normal n C e) := by
  cases hs : sign x e with
  | false => exact orthogonal hc e
  | true =>
    have nz : character n C e true ≠ 0 := by
      intro hz
      have ne : normal n C e = true := by unfold normal; rw [ite_eq_left hz]
      rw [h ne] at hs
      exact Bool.false_ne_true hs
    have ne : normal n C e = false := by unfold normal; rw [ite_eq_right nz]
    rw [ne, show flag false = 0 from rfl, Nat.mul_zero, Nat.add_zero]
    exact (balanced hc e nz).symm

theorem shiftedBalance {n : Nat} {C D : Word → Bool} (hc : Closed n C) (hd : Closed n D)
    (x : Word) (hx : x.length = n)
    (h : ∀ e : Word, e.length = n → D e = true → normal n C e = true → sign x e = false) :
    mass n D * matchesOn n C D x = mass n C * overlapCount n D (normal n C) := by
  apply sumCancel (weighted n C D x true)
  rw [← weightedLeft C D hd x, shiftedSwap _ _ _ hx, shiftedSwap _ _ _ hx]
  unfold overlapCount
  rw [← wordsMul, ← wordsAdd]
  apply wordsEq
  intro e he
  rw [exchange (mass _ _) (flag _), ← Nat.mul_add]
  cases inc : D e with
  | false => rw [show flag false = 0 from rfl, Nat.zero_mul, Nat.zero_mul]
  | true => rw [unshiftedRow hc e x (h e he inc)]

theorem overlapExact {n : Nat} {C D : Word → Bool} (hc : Commuting n C) (corr : Correct n C D) :
    overlapCount n D (normal n C) = overlapCount n D C := by
  apply wordsEq
  intro e he
  cases hd : D e with
  | false => rw [show flag false = 0 from rfl, Nat.zero_mul, Nat.zero_mul]
  | true =>
    cases h₁ : normal n C e with
    | true => rw [corr e he hd h₁]
    | false =>
      cases h₂ : C e with
      | false => rfl
      | true =>
        rw [memberNormal hc _ he h₂] at h₁
        exact False.elim (Bool.false_ne_true h₁.symm)

theorem restrictionCount {n : Nat} {C D : Word → Bool}
    (hc : Closed n C) (commute : Commuting n C) (hd : Closed n D) (corr : Correct n C D) :
    mass n D * overlapCount n C (normal n D) = mass n C * overlapCount n D C := by
  have t := shiftedBalance hc hd (identityWord n) (identityLength n) (fun e _ _ _ => signZero n e)
  have he : matchesOn n C D (identityWord n) = overlapCount n C (normal n D) := by
    apply wordsEq
    intro s len
    have eq := sumZero s
    rw [len] at eq
    rw [eq]
  rw [he, overlapExact commute corr] at t
  exact t

theorem massPositive {n : Nat} {C : Word → Bool} (unit : C (identityWord n) = true) :
    0 < mass n C := by
  apply Nat.pos_of_ne_zero
  intro h
  have t := wordsVanish h _ (identityLength n)
  rw [unit] at t
  exact Nat.zero_ne_one t.symm

theorem overlapPositive {n : Nat} {C D : Word → Bool}
    (unit : C (identityWord n) = true) (zero : D (identityWord n) = true) :
    0 < overlapCount n C D := by
  apply Nat.pos_of_ne_zero
  intro h
  have t := wordsVanish h _ (identityLength n)
  rw [unit, zero] at t
  exact Nat.zero_ne_one t.symm

/-- Cleaning in dual form. For all errors supported in D, the cleaned
representative has zero symplectic pairing. -/
theorem cleaning {n : Nat} {C D : Word → Bool}
    (unit : C (identityWord n) = true) (group : Closed n C) (commute : Commuting n C)
    (zero : D (identityWord n) = true) (hd : Closed n D) (corr : Correct n C D)
    {x : Word} (len : x.length = n) (norm : normal n C x = true) :
    ∃ s : Word, s.length = n ∧ C s = true ∧ normal n D (translate x s) = true := by
  have h := shiftedBalance group hd x len (fun e he inc test => by
    rw [signSwap _ _ (len.trans he.symm)]
    exact normalIff.mp norm e he (corr e he inc test))
  rw [overlapExact commute corr] at h
  have nz : matchesOn n C D x ≠ 0 := by
    intro hz
    rw [hz, Nat.mul_zero] at h
    exact Nat.ne_of_lt (Nat.mul_pos (massPositive unit) (overlapPositive zero unit)) h
  obtain ⟨s, hs, pos⟩ := wordsFind nz
  refine ⟨s, hs, ?_, ?_⟩
  · cases h₁ : C s with
    | true => rfl
    | false =>
      rw [h₁, show flag false = 0 from rfl, Nat.zero_mul] at pos
      exact False.elim (pos rfl)
  · cases h₂ : normal n D (translate x s) with
    | true => rfl
    | false =>
      rw [h₂, show flag false = 0 from rfl, Nat.mul_zero] at pos
      exact False.elim (pos rfl)

theorem productSwap (a b c d : Nat) : a*b*(c*d) = a*c*(b*d) := by
  rw [reassoc, exchange b c, ← reassoc]

theorem twoRatios {x y z a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (h : x*b ≤ z*a) (h' : y*a ≤ z*b) : x*y ≤ z*z := by
  have p := Nat.mul_le_mul h h'
  rw [productSwap x, productSwap z, Nat.mul_comm a b] at p
  exact Nat.le_of_mul_le_mul_right p (Nat.mul_pos hb ha)

theorem residualCount {n : Nat} {C D E : Word → Bool}
    (apart : ∀ s : Word, s.length = n → E s = true → normal n D s = true) :
    overlapCount n E C ≤ overlapCount n C (normal n D) := by
  apply wordsLe
  intro s len
  rw [Nat.mul_comm]
  apply Nat.mul_le_mul_left
  cases h : E s with
  | false => exact Nat.zero_le _
  | true => rw [apart s len h]; exact Nat.le_refl _

/-- Two mutually commuting correctable error groups obey a product
bound. No dimension or cleaning identity is assumed. -/
theorem pairBound {n : Nat} {C D E : Word → Bool}
    (unit : C (identityWord n) = true) (group : Closed n C) (commute : Commuting n C)
    (zd : D (identityWord n) = true) (hd : Closed n D) (cd : Correct n C D)
    (ze : E (identityWord n) = true) (he : Closed n E) (ce : Correct n C E)
    (apart : ∀ r s : Word, r.length = n → s.length = n → D r = true → E s = true →
      sign r s = false) : mass n D * mass n E ≤ mass n C * mass n C := by
  apply twoRatios (overlapPositive zd unit) (overlapPositive ze unit)
  · rw [← restrictionCount group commute hd cd]
    apply Nat.mul_le_mul_left
    exact residualCount fun s hs h => normalIff.mpr fun r hr k => apart r s hr hs k h
  · rw [← restrictionCount group commute he ce]
    apply Nat.mul_le_mul_left
    exact residualCount fun r hr k => normalIff.mpr fun s hs h =>
      (signSwap s r (hs.trans hr.symm)).trans (apart r s hr hs k h)

/-! ## Masks on the n physical sites -/

abbrev Mask := Nat → Bool

noncomputable def tailMask (R : Mask) : Mask := fun i => R (i+1)

noncomputable def outside (R : Mask) : Mask := fun i => !(R i)

noncomputable def together (R T : Mask) : Mask := fun i => R i || T i

noncomputable def away (T R : Mask) : Mask := fun i => T i && !(R i)

noncomputable def permits (b : Bool) (a : Letter) : Bool := b || !(a.1 || a.2)

noncomputable def supported : Word → Mask → Bool
  | [] => fun _ => true
  | a :: w => fun R => permits (R 0) a && supported w (tailMask R)

noncomputable def fits (R : Mask) (w : Word) : Bool := supported w R

noncomputable def area (n : Nat) (R : Mask) : Nat := total n fun i => flag (R i)

theorem peel (n : Nat) (f : Nat → Nat) :
    total (n+1) f = f 0 + total n (fun i => f (i+1)) := by
  induction n with
  | zero => exact Nat.zero_add _
  | succ n ih =>
    change total (n+1) f + f (n+1) = f 0 + (total n (fun i => f (i+1)) + f (n+1))
    rw [ih, Nat.add_assoc]

theorem areaStep (n : Nat) (R : Mask) : area (n+1) R = flag (R 0) + area n (tailMask R) :=
  peel n _

theorem boolPair {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> constructor
  all_goals first | exact fun _ => ⟨rfl, rfl⟩ | exact fun _ => rfl |
    exact fun h => False.elim (Bool.false_ne_true h) |
    exact fun h => False.elim (Bool.false_ne_true h.1) |
    exact fun h => False.elim (Bool.false_ne_true h.2)

theorem allowIff (b : Bool) (a : Letter) : permits b a = true ↔ (b = false → a = neutral) := by
  cases b with
  | true => exact ⟨fun _ h => False.elim (Bool.false_ne_true h.symm), fun _ => rfl⟩
  | false =>
    constructor
    · obtain ⟨x,y⟩ := a
      cases x <;> cases y
      · exact fun _ _ => rfl
      all_goals exact fun h => False.elim (Bool.false_ne_true h)
    · intro h
      rw [h rfl]
      rfl

theorem fitIff {R : Mask} {a : Letter} {w : Word} : fits R (a :: w) = true ↔
    (R 0 = false → a = neutral) ∧ fits (tailMask R) w = true := by
  change (permits (R 0) a && fits (tailMask R) w) = true ↔ _
  exact ⟨fun h => ⟨(allowIff _ _).mp (boolPair.mp h).1, (boolPair.mp h).2⟩,
    fun h => boolPair.mpr ⟨(allowIff _ _).mpr h.1, h.2⟩⟩

theorem fitZero (n : Nat) (R : Mask) : fits R (identityWord n) = true := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih => exact fitIff.mpr ⟨fun _ => rfl, ih _⟩

theorem fitSum {R : Mask} {r s : Word} (len : r.length = s.length)
    (hr : fits R r = true) (hs : fits R s = true) : fits R (translate r s) = true := by
  induction r generalizing R s with
  | nil => rfl
  | cons a r ih =>
    cases s with
    | nil => exact False.elim (Nat.ne_of_gt (Nat.zero_lt_succ _) len)
    | cons b s =>
      obtain ⟨h₁,h₂⟩ := fitIff.mp hr
      obtain ⟨h₃,h₄⟩ := fitIff.mp hs
      refine fitIff.mpr ⟨?_, ih (Nat.succ.inj len) h₂ h₄⟩
      intro h
      change addLetter a b = neutral
      rw [h₁ h, h₃ h]
      rfl

theorem fitsClosed (n : Nat) (R : Mask) : Closed n (fits R) := by
  intro r s hr hs h
  cases inc : fits R s with
  | true => exact fitSum (hr.trans hs.symm) h inc
  | false =>
    cases h₁ : fits R (translate r s) with
    | false => rfl
    | true =>
      have t := fitSum (sumLength r s).symm h h₁
      rw [cancelWord _ _ (hr.trans hs.symm)] at t
      exact False.elim (Bool.false_ne_true (inc.symm.trans t))

theorem weightRegion {R : Mask} {e : Word} (h : fits R e = true) :
    weight e ≤ area e.length R := by
  induction e generalizing R with
  | nil => exact Nat.le_refl _
  | cons a e ih =>
    obtain ⟨hd,hs⟩ := fitIff.mp h
    have le := ih hs
    rw [List.length_cons, areaStep, weight]
    cases h₁ : R 0 with
    | false =>
      rw [hd h₁, show flag false = 0 from rfl, Nat.zero_add]
      exact le
    | true =>
      rw [show flag true = 1 from rfl, Nat.add_comm]
      cases (a.1 || a.2) with
      | false => exact Nat.le.step le
      | true => exact Nat.succ_le_succ le

theorem smallRegion {n d : Nat} {C : Word → Bool} (hd : Detects n d C)
    (R : Mask) (h : area n R < d) : Correct n C (fits R) := by
  intro e he inc hn
  have t := weightRegion inc
  rw [he] at t
  exact hd e he (Nat.lt_of_le_of_lt t h) hn

def Apart (n : Nat) (R T : Mask) : Prop :=
  ∀ i, i < n → R i = true → T i = false

theorem shrink {n : Nat} {C : Word → Bool} {R T : Mask}
    (ht : Correct n C (fits T)) (sub : ∀ i, i < n → R i = true → T i = true) :
    Correct n C (fits R) := by
  have move (e : Word) (h : fits R e = true)
      (inside : ∀ i, i < e.length → R i = true → T i = true) : fits T e = true := by
    clear sub ht
    induction e generalizing R T with
    | nil => rfl
    | cons a e ih =>
      obtain ⟨hd,hs⟩ := fitIff.mp h
      refine fitIff.mpr ⟨?_, ih (T := tailMask T) hs (fun i hi => inside _ (Nat.succ_lt_succ hi))⟩
      intro hx
      apply hd
      cases h₁ : R 0 with
      | false => rfl
      | true =>
        have t := inside 0 (Nat.zero_lt_succ _) h₁
        exact False.elim (Bool.false_ne_true (hx.symm.trans t))
  intro e he inc
  exact ht _ he (move e inc (by rw [he]; exact sub))

theorem disjointSign {R T : Mask} {r s : Word} (len : r.length = s.length)
    (apart : Apart r.length R T) (hr : fits R r = true) (hs : fits T s = true) :
    sign r s = false := by
  induction r generalizing R T s with
  | nil => rfl
  | cons a r ih =>
    cases s with
    | nil => exact False.elim (Nat.ne_of_gt (Nat.zero_lt_succ _) len)
    | cons b s =>
      obtain ⟨h₁,h₂⟩ := fitIff.mp hr
      obtain ⟨h₃,h₄⟩ := fitIff.mp hs
      have tail : Apart r.length (tailMask R) (tailMask T) :=
        fun i hi => apart _ (Nat.succ_lt_succ hi)
      change (anti a b ^^ sign r s) = false
      rw [ih (Nat.succ.inj len) tail h₂ h₄]
      cases ha : R 0 with
      | false => rw [h₁ ha]; rfl
      | true => rw [h₃ (apart 0 (Nat.zero_lt_succ _) ha), antiSwap]; rfl

theorem signOutside {R : Mask} {r s : Word} (len : r.length = s.length)
    (hr : fits R r = true) (hs : fits (outside R) s = true) : sign r s = false := by
  apply disjointSign len _ hr hs
  intro i _ h
  unfold outside
  rw [h]
  rfl

theorem bothProbes (a : Letter)
    (x : anti flipX a = false) (z : anti flipZ a = false) : a = neutral := by
  obtain ⟨p,q⟩ := a
  cases p <;> cases q
  · rfl
  · exact False.elim (Bool.false_ne_true x.symm)
  · exact False.elim (Bool.false_ne_true z.symm)
  · exact False.elim (Bool.false_ne_true x.symm)

theorem cleanSupport {R : Mask} {e : Word}
    (h : ∀ s : Word, s.length = e.length → fits R s = true → sign s e = false) :
    fits (outside R) e = true := by
  induction e generalizing R with
  | nil => rfl
  | cons a e ih =>
    apply fitIff.mpr
    constructor
    · intro awayZero
      have inc : R 0 = true := by
        unfold outside at awayZero
        cases hh : R 0 with
        | true => rfl
        | false =>
          rw [hh] at awayZero
          exact False.elim (Bool.false_ne_true awayZero.symm)
      have allSigns (p : Letter) : anti p a = false := by
        have hp : fits R (p :: identityWord e.length) = true :=
          fitIff.mpr ⟨fun ne => False.elim (Bool.false_ne_true (ne.symm.trans inc)), fitZero _ _⟩
        have t := h (p :: identityWord e.length) (congrArg Nat.succ (identityLength _)) hp
        change (anti p a ^^ sign (identityWord e.length) e) = false at t
        rw [signZero, Bool.xor_false] at t
        exact t
      exact bothProbes a (allSigns _) (allSigns _)
    · apply ih (R := tailMask R)
      intro s hs inc
      have t := h (neutral :: s) (congrArg Nat.succ hs) (fitIff.mpr ⟨fun _ => rfl,inc⟩)
      change (false ^^ sign s e) = false at t
      rw [Bool.xor_comm, Bool.xor_false] at t
      exact t

theorem shellSupport {R T : Mask} {e : Word}
    (h₁ : fits T e = true) (h₂ : fits (outside R) e = true) : fits (away T R) e = true := by
  induction e generalizing R T with
  | nil => rfl
  | cons a e ih =>
    obtain ⟨ht,ht'⟩ := fitIff.mp h₁
    obtain ⟨hr,hr'⟩ := fitIff.mp h₂
    refine fitIff.mpr ⟨?_, ih ht' (R := tailMask R) hr'⟩
    intro h
    change (T 0 && outside R 0) = false at h
    cases t : T 0 with
    | false => exact ht t
    | true => rw [t] at h; exact hr h

theorem splitSupport {R T : Mask} {e : Word} (inc : fits (together R T) e = true) :
    ∃ r s : Word, r.length = e.length ∧ s.length = e.length ∧
      fits R r = true ∧ fits T s = true ∧ translate r s = e := by
  induction e generalizing R T with
  | nil => exact ⟨[], [], rfl, rfl, rfl, rfl, rfl⟩
  | cons a e ih =>
    obtain ⟨hd,hs⟩ := fitIff.mp inc
    obtain ⟨r,s,hr,ht,h₁,h₂,sum⟩ := ih (R := tailMask R) (T := tailMask T) hs
    cases t : R 0 with
    | false =>
      refine ⟨neutral::r,a::s,congrArg Nat.succ hr,congrArg Nat.succ ht,
        fitIff.mpr ⟨fun _ => rfl,h₁⟩,fitIff.mpr ⟨?_,h₂⟩,?_⟩
      · intro t'
        apply hd
        unfold together
        rw [t, t']
        rfl
      · change addLetter neutral a :: translate r s = a :: e
        rw [sum]
        obtain ⟨p,q⟩ := a
        cases p <;> cases q <;> rfl
    | true =>
      refine ⟨a::r,neutral::s,congrArg Nat.succ hr,congrArg Nat.succ ht,
        fitIff.mpr ⟨fun h => False.elim (Bool.false_ne_true (h.symm.trans t)),h₁⟩,
        fitIff.mpr ⟨fun _ => rfl,h₂⟩,?_⟩
      change addLetter a neutral :: translate r s = a :: e
      rw [sum]
      obtain ⟨p,q⟩ := a
      cases p <;> cases q <;> rfl

/-! ## Dimensions from the physical support -/

theorem letterCount (R : Mask) (s : Word) :
    letters (fun a => flag (fits R (a :: s))) =
      4 ^ flag (R 0) * flag (fits (tailMask R) s) := by
  change letters (fun a => flag (permits (R 0) a && fits (tailMask R) s)) = _
  cases R 0 <;> cases fits (tailMask R) s <;> rfl

theorem powerCombine (b m n : Nat) : b^m * b^n = b^(m+n) := by
  induction n with
  | zero => exact Nat.mul_one _
  | succ n ih =>
    rw [Nat.pow_succ, ← reassoc, ih]
    exact (Nat.pow_succ _ _).symm

theorem powerSquare (m : Nat) : 2^m * 2^m = 4^m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.pow_succ, Nat.pow_succ, productSwap, ih]

theorem fitMass (n : Nat) (R : Mask) : mass n (fits R) = 4 ^ area n R := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    change words n (fun s => letters fun a => flag (fits R (a :: s))) = _
    rw [wordsEq (fun s _ => letterCount R s), wordsMul]
    change 4 ^ flag (R 0) * mass n (fits (tailMask R)) = _
    rw [ih, powerCombine, areaStep]

theorem powerCancel {x y : Nat} (h : 4^x ≤ 4^y) : x ≤ y := by
  cases Nat.lt_or_ge y x with
  | inl greater =>
    have t := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 4) greater) h
    change 4^(y+1) ≤ _ at t
    rw [Nat.pow_succ] at t
    have hc : 4 ≤ 1 := Nat.le_of_mul_le_mul_left (Nat.le_trans t (Nat.le_of_eq (Nat.mul_one _).symm))
      (Nat.pow_pos (by decide : 0 < 4))
    exact False.elim (Nat.not_le_of_lt (by decide : 1 < 4) hc)
  | inr ok => exact ok

/-- Two disjoint correctable regions together occupy at most n-k sites. -/
theorem twoRegions {n m : Nat} {C : Word → Bool} {R T : Mask}
    (unit : C (identityWord n) = true) (group : Closed n C) (commute : Commuting n C)
    (rank : mass n C = 2^m)
    (left : Correct n C (fits R)) (right : Correct n C (fits T))
    (apart : Apart n R T) : area n R + area n T ≤ m := by
  have t := pairBound unit group commute (fitZero n R) (fitsClosed _ _) left
    (fitZero n T) (fitsClosed _ _) right (fun _ _ hr hs a b =>
      disjointSign (hr.trans hs.symm) (by rw [hr]; exact apart) a b)
  rw [fitMass, fitMass, powerCombine, rank, powerSquare] at t
  exact powerCancel t

end QuantumBounds

namespace QuantumBounds

/-! ## Stabilizer generation, separation and local cleaning -/

/-- The subgroup generated by the listed checks contains C. -/
def Generated (n : Nat) (C G : Word → Bool) : Prop :=
  ∀ P : Word → Prop, P (identityWord n) →
    (∀ a b : Word, a.length = n → b.length = n → G a = true → P b → P (translate a b)) →
    ∀ s : Word, s.length = n → C s = true → P s

def Checks (n : Nat) (C G : Word → Bool) : Prop :=
  ∀ a : Word, a.length = n → G a = true → C a = true

def Separated (n : Nat) (G : Word → Bool) (R T : Mask) : Prop :=
  ∀ a : Word, a.length = n → G a = true →
    fits (outside R) a = true ∨ fits (outside T) a = true

def Encloses (n : Nat) (G : Word → Bool) (R T : Mask) : Prop :=
  ∀ a : Word, a.length = n → G a = true →
    fits T a = true ∨ fits (outside R) a = true

theorem normalFromChecks {n : Nat} {C G : Word → Bool} {e : Word} (gen : Generated n C G)
    (test : ∀ a : Word, a.length = n → G a = true → sign a e = false) :
    normal n C e = true := by
  apply normalIff.mpr
  apply gen (fun s => sign s e = false) (signZero _ _)
  intro a b ha hb inc h
  rw [signSum _ _ _ (ha.trans hb.symm), test a ha inc, h]
  rfl

theorem bothZero {x y : Bool} (h : (x ^^ y) = false) (z : x = false ∨ y = false) :
    x = false ∧ y = false := by
  cases z with
  | inl l => rw [l, Bool.xor_comm, Bool.xor_false] at h; exact ⟨l,h⟩
  | inr r => rw [r, Bool.xor_false] at h; exact ⟨h,r⟩

theorem separatedUnion {n : Nat} {C G : Word → Bool} {R T : Mask}
    (group : Closed n C) (gen : Generated n C G) (inc : Checks n C G)
    (sides : Separated n G R T)
    (left : Correct n C (fits R)) (right : Correct n C (fits T)) :
    Correct n C (fits (together R T)) := by
  intro e he mask norm
  obtain ⟨r,s,hr,hs,ar,bs,sum⟩ := splitSupport mask
  have lr := hr.trans he
  have ls := hs.trans he
  have pair (a : Word) (ha : a.length = n) (ga : G a = true) :
      sign a r = false ∧ sign a s = false := by
    have t := normalIff.mp norm a ha (inc _ ha ga)
    rw [signSwap _ _ (ha.trans he.symm), ← sum, signSum r s a (hr.trans hs.symm),
      signSwap r a (lr.trans ha.symm), signSwap s a (ls.trans ha.symm)] at t
    apply bothZero t
    cases sides _ ha ga with
    | inl x =>
      exact Or.inl ((signSwap a r (ha.trans lr.symm)).trans
        (signOutside (lr.trans ha.symm) ar x))
    | inr y =>
      exact Or.inr ((signSwap a s (ha.trans ls.symm)).trans
        (signOutside (ls.trans ha.symm) bs y))
  have cr := left r lr ar (normalFromChecks gen (fun a l g => (pair a l g).1))
  have cs := right s ls bs (normalFromChecks gen (fun a l g => (pair a l g).2))
  rw [← sum, group r s lr ls cr, cs]

theorem swapAdds (x y z : Word) (len : x.length = y.length) :
    translate x (translate y z) = translate y (translate x z) := by
  rw [← addWordAssoc x y z len, swapWords x y len, addWordAssoc y x z len.symm]

theorem localProduct {n : Nat} {C G : Word → Bool} {R T : Mask}
    (unit : C (identityWord n) = true) (group : Closed n C)
    (gen : Generated n C G) (inc : Checks n C G) (fence : Encloses n G R T) :
    ∀ s : Word, s.length = n → C s = true →
      ∃ u v : Word, u.length = n ∧ v.length = n ∧ C u = true ∧ fits T u = true ∧
        fits (outside R) v = true ∧ translate u v = s := by
  apply gen (fun s => ∃ u v : Word, u.length = n ∧ v.length = n ∧ C u = true ∧
    fits T u = true ∧ fits (outside R) v = true ∧ translate u v = s)
  · refine ⟨identityWord n,identityWord n,identityLength n,identityLength n,
      unit,fitZero _ _,fitZero _ _,?_⟩
    have t := sumZero (identityWord n)
    rw [identityLength] at t
    exact t
  · intro a b ha _ ga h
    obtain ⟨u,v,hu,hv,cu,tu,rv,sum⟩ := h
    cases fence _ ha ga with
    | inl f =>
      refine ⟨translate a u,v,(sumLength _ _).trans ha,hv,
        (group a u ha hu (inc _ ha ga)).trans cu,fitSum (ha.trans hu.symm) f tu,rv,?_⟩
      rw [addWordAssoc _ _ _ (ha.trans hu.symm), sum]
    | inr h =>
      refine ⟨u,translate a v,hu,(sumLength _ _).trans ha,cu,tu,
        fitSum (ha.trans hv.symm) h rv,?_⟩
      rw [swapAdds _ _ _ (hu.trans ha.symm), sum]

theorem discardOutside {x u v s : Word} (l : x.length = v.length)
    (k : u.length = v.length) (h : translate u v = s) :
    translate (translate x s) v = translate x u := by
  rw [← h, addWordAssoc _ _ _ (l.trans ((sumLength u v).trans k).symm),
    swapWords u v k, swapWords (translate v u) v (sumLength _ _), cancelWord _ _ k.symm]

/-- Once a region is correctable, it can grow across a shell of fewer
than d sites if every check meeting its interior stays in the enlarged region. -/
theorem growRegion {n d : Nat} {C G : Word → Bool} {R T : Mask}
    (unit : C (identityWord n) = true) (group : Closed n C) (commute : Commuting n C)
    (gen : Generated n C G) (inc : Checks n C G) (detect : Detects n d C)
    (core : Correct n C (fits R)) (fence : Encloses n G R T)
    (shell : area n (away T R) < d) : Correct n C (fits T) := by
  intro x hx inT norm
  obtain ⟨s,hs,cs,free⟩ := cleaning unit group commute (fitZero n R) (fitsClosed _ _) core hx norm
  obtain ⟨u,v,hu,hv,cu,tu,rv,sum⟩ := localProduct unit group gen inc fence s hs cs
  have far : fits (outside R) (translate x s) = true := by
    apply cleanSupport
    rw [sumLength, hx]
    exact normalIff.mp free
  have h := fitSum ((sumLength x s).trans (hx.trans hv.symm)) far rv
  rw [discardOutside (hx.trans hv.symm) (hu.trans hv.symm) sum] at h
  have edge := shellSupport (fitSum (hx.trans hu.symm) inT tu) h
  have c := smallRegion detect _ shell _ ((sumLength _ _).trans hx) edge
    (normalSum hx hu norm (memberNormal commute _ hu cu))
  rw [swapWords x u (hx.trans hu.symm), group u x hu hx cu] at c
  exact c

/-! ## Quantum Singleton bound -/

noncomputable def prepend (b : Bool) (R : Mask) : Mask := fun i => Nat.casesOn i b R

theorem separateHeads {n : Nat} {R T : Mask} {a b : Bool} (h : Apart n R T)
    (pair : a = true → b = false) : Apart (n+1) (prepend a R) (prepend b T) := by
  intro i hi
  cases i with
  | zero => exact pair
  | succ i => exact h i (Nat.lt_of_succ_lt_succ hi)

theorem blocks {n r s : Nat} (h : r+s ≤ n) :
    ∃ R T : Mask, area n R = r ∧ area n T = s ∧ Apart n R T := by
  induction n generalizing r s with
  | zero =>
    have t := Nat.eq_zero_of_le_zero h
    exact ⟨fun _ => false, fun _ => false,
      (Nat.eq_zero_of_add_eq_zero_right t).symm, (Nat.eq_zero_of_add_eq_zero_left t).symm,
      fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ n ih =>
    cases r with
    | succ r =>
      rw [Nat.succ_add] at h
      obtain ⟨R,T,x,y,p⟩ := ih (Nat.le_of_succ_le_succ h)
      refine ⟨prepend true R,prepend false T,?_,?_,separateHeads p (fun _ => rfl)⟩
      · rw [areaStep, Nat.add_comm]
        exact congrArg Nat.succ x
      · rw [areaStep, show flag (prepend false T 0) = 0 from rfl, Nat.zero_add]
        exact y
    | zero =>
      cases s with
      | zero =>
        refine ⟨fun _ => false,fun _ => false,?_,?_,fun _ _ _ => rfl⟩
        all_goals exact (totalConst (n+1) 0).trans (Nat.zero_mul _)
      | succ s =>
        obtain ⟨R,T,x,y,p⟩ := ih (Nat.le_of_succ_le_succ h)
        refine ⟨prepend false R,prepend true T,?_,?_,
          separateHeads p (fun h => False.elim (Bool.false_ne_true h))⟩
        · rw [areaStep, show flag (prepend false R 0) = 0 from rfl, Nat.zero_add]
          exact x
        · rw [areaStep,Nat.add_comm]
          exact congrArg Nat.succ y

theorem splitBudget {a t : Nat} (h : a ≤ t+t) :
    ∃ r s, r+s = a ∧ r ≤ t ∧ s ≤ t := by
  cases Nat.le_total a t with
  | inl l => exact ⟨a,0,rfl,l,Nat.zero_le _⟩
  | inr l =>
    obtain ⟨s,e⟩ := Nat.le.dest l
    rw [← e] at h
    exact ⟨t,s,e,Nat.le_refl _,cancelSum t h⟩

/-- All distances d = t+1, including degenerate stabilizers. -/
theorem singleton {n k m t : Nat} {C : Word → Bool}
    (unit : C (identityWord n) = true) (group : Closed n C) (commute : Commuting n C)
    (rank : mass n C = 2^m) (detect : Detects n (t+1) C)
    (encoded : 0 < k) (size : k+m = n) : k+2*t ≤ n := by
  rw [← size, twice]
  apply Nat.add_le_add_left
  cases Nat.lt_or_ge m (t+t) with
  | inr le => exact le
  | inl lt =>
    obtain ⟨r,s,e,l,u⟩ := splitBudget lt
    have cap : r+s ≤ n := by
      rw [e, ← size, Nat.add_comm k]
      exact Nat.add_le_add_left encoded m
    obtain ⟨R,T,x,y,p⟩ := blocks cap
    have impossible := twoRegions unit group commute rank
      (smallRegion detect R (by rw [x]; exact Nat.lt_succ_of_le l))
      (smallRegion detect T (by rw [y]; exact Nat.lt_succ_of_le u)) p
    rw [x,y,e] at impossible
    exact False.elim (Nat.not_succ_le_self _ impossible)

/-! ## Planar bin coordinates and local generators -/

noncomputable def touches : Word → Nat → Bool
  | [] => fun _ => false
  | a :: w => fun i => Nat.casesOn i (a.1 || a.2) (touches w)

theorem fitSites {w : Word} {R : Mask} :
    fits R w = true ↔ ∀ i, i < w.length → touches w i = true → R i = true := by
  induction w generalizing R with
  | nil => exact ⟨fun _ i hi => False.elim (Nat.not_lt_zero i hi),fun _ => rfl⟩
  | cons a w ih =>
    constructor
    · intro h i hi inc
      obtain ⟨f,t⟩ := fitIff.mp h
      cases i with
      | zero =>
        cases hr : R 0 with
        | true => rfl
        | false =>
          rw [f hr] at inc
          exact False.elim (Bool.false_ne_true inc)
      | succ i => exact (ih (R := tailMask R)).mp t i (Nat.lt_of_succ_lt_succ hi) inc
    · intro h
      refine fitIff.mpr ⟨?_,ih.mpr (fun i hi => h (i+1) (Nat.succ_lt_succ hi))⟩
      intro r
      obtain ⟨p,q⟩ := a
      cases p <;> cases q
      · rfl
      all_goals exact False.elim (Bool.false_ne_true (r.symm.trans (h 0 (Nat.zero_lt_succ _) rfl)))

theorem meetsOrMisses (w : Word) (R : Mask) :
    (∃ i, i < w.length ∧ touches w i = true ∧ R i = true) ∨ fits (outside R) w = true := by
  have aux (n : Nat) :
      (∃ i, i < n ∧ touches w i = true ∧ R i = true) ∨
      ∀ i, i < n → touches w i = true → outside R i = true := by
    induction n with
    | zero => exact Or.inr fun i hi => False.elim (Nat.not_lt_zero i hi)
    | succ n ih =>
      cases ih with
      | inl ex =>
        obtain ⟨i,hi,ai,ri⟩ := ex
        exact Or.inl ⟨i,Nat.lt_succ_of_lt hi,ai,ri⟩
      | inr prev =>
        cases both : touches w n && R n with
        | true => exact Or.inl ⟨n,Nat.lt_succ_self n,boolPair.mp both⟩
        | false =>
          right
          intro i hi ai
          cases Nat.lt_or_ge i n with
          | inl small => exact prev i small ai
          | inr large =>
            have eq := Nat.le_antisymm (Nat.le_of_lt_succ hi) large
            subst i
            rw [ai] at both
            unfold outside
            rw [show R n = false from both]
            rfl
  exact (aux _).elim Or.inl (fun h => Or.inr (fitSites.mpr h))

noncomputable def interval (a r z : Nat) : Bool := decide (a ≤ z ∧ z < a+r)

noncomputable def box (x y : Nat → Nat) (a b r s : Nat) : Mask :=
  fun i => interval a r (x i) && interval b s (y i)

def Packed (n L : Nat) (x y : Nat → Nat) : Prop :=
  ∀ a b, area n (box x y a b 1 1) ≤ L

def LocalChecks (n g : Nat) (G : Word → Bool) (x y : Nat → Nat) : Prop :=
  ∀ w : Word, w.length = n → G w = true →
    ∀ i j, i < n → j < n → touches w i = true → touches w j = true →
      x i ≤ x j + g ∧ y i ≤ y j + g

theorem inBox {x y : Nat → Nat} {a b r s i : Nat} :
    box x y a b r s i = true ↔
      (a ≤ x i ∧ x i < a+r) ∧ (b ≤ y i ∧ y i < b+s) := by
  constructor
  · intro h
    obtain ⟨l,u⟩ := boolPair.mp h
    exact ⟨of_decide_eq_true l,of_decide_eq_true u⟩
  · exact fun h => boolPair.mpr ⟨decide_eq_true h.1,decide_eq_true h.2⟩

theorem inUnit {x y : Nat → Nat} {a b i : Nat} :
    box x y a b 1 1 i = true ↔ x i = a ∧ y i = b := by
  constructor
  · intro h
    obtain ⟨⟨l,r⟩,⟨d,u⟩⟩ := inBox.mp h
    exact ⟨Nat.le_antisymm (Nat.le_of_lt_succ r) l,Nat.le_antisymm (Nat.le_of_lt_succ u) d⟩
  · intro h
    rw [← h.1, ← h.2]
    exact inBox.mpr ⟨⟨Nat.le_refl _,Nat.lt_succ_self _⟩,⟨Nat.le_refl _,Nat.lt_succ_self _⟩⟩

theorem areaMono {n : Nat} {R T : Mask} (h : ∀ i, i < n → R i = true → T i = true) :
    area n R ≤ area n T := by
  apply totalLe
  intro i hi
  cases t : R i with
  | true => rw [h _ hi t]; exact Nat.le_refl _
  | false => exact Nat.zero_le _

theorem flagBoth (a b : Bool) : flag (a && b) = flag a * flag b := by
  cases a <;> cases b <;> rfl

theorem prefixFlag (z a r : Nat) :
    flag (decide (z < a)) + flag (interval a r z) = flag (decide (z < a+r)) := by
  unfold interval
  cases Nat.lt_or_ge z a with
  | inl l =>
    rw [decide_eq_true l, decide_eq_false (show ¬(a ≤ z ∧ z < a+r) from
      fun t => Nat.not_le_of_lt l t.1), decide_eq_true (Nat.lt_of_lt_of_le l (Nat.le_add_right a r))]
    rfl
  | inr h =>
    rw [decide_eq_false (Nat.not_lt_of_ge h)]
    cases Nat.lt_or_ge z (a+r) with
    | inl s =>
      rw [decide_eq_true s,decide_eq_true (show a ≤ z ∧ z < a+r from ⟨h,s⟩)]
      rfl
    | inr s =>
      rw [decide_eq_false (Nat.not_lt_of_ge s), decide_eq_false (show ¬(a ≤ z ∧ z < a+r) from
        fun t => Nat.not_lt_of_ge s t.2)]
      rfl

theorem splitInterval (a r s z : Nat) :
    flag (interval a (r+s) z) = flag (interval a r z) + flag (interval (a+r) s z) := by
  apply sumCancel (flag (decide (z < a)))
  rw [prefixFlag, ← Nat.add_assoc (flag _), prefixFlag, prefixFlag, Nat.add_assoc]

theorem splitWidth (x y : Nat → Nat) (n a b r s t : Nat) :
    area n (box x y a b (r+s) t) =
      area n (box x y a b r t) + area n (box x y (a+r) b s t) := by
  unfold area
  rw [← totalAdd]
  apply totalEq
  intro i _
  unfold box
  rw [flagBoth, splitInterval, distribute, flagBoth, flagBoth]

theorem splitHeight (x y : Nat → Nat) (n a b t r s : Nat) :
    area n (box x y a b t (r+s)) =
      area n (box x y a b t r) + area n (box x y a (b+r) t s) := by
  unfold area
  rw [← totalAdd]
  apply totalEq
  intro i _
  unfold box
  rw [flagBoth, splitInterval, Nat.mul_add, flagBoth, flagBoth]

theorem emptyArea {n : Nat} {R : Mask} (h : ∀ i, i < n → R i = true → False) :
    area n R = 0 := by
  have t : area n R = total n (fun _ => 0) := by
    apply totalEq
    intro i hi
    cases e : R i with
    | true => exact False.elim (h i hi e)
    | false => rfl
  rw [t,totalConst,Nat.zero_mul]

theorem boxBound {x y : Nat → Nat} {n L : Nat} (packets : Packed n L x y)
    (a b r s : Nat) : area n (box x y a b r s) ≤ L*(r*s) := by
  have strip (p : Nat) : area n (box x y p b 1 s) ≤ L*s := by
    induction s with
    | zero =>
      rw [emptyArea (R := box x y p b 1 0) (fun _ _ h =>
        Nat.not_lt_of_ge (inBox.mp h).2.1 (inBox.mp h).2.2)]
      exact Nat.zero_le _
    | succ s ih =>
      rw [splitHeight, Nat.mul_succ]
      exact Nat.add_le_add ih (packets _ _)
  induction r with
  | zero =>
    rw [emptyArea (R := box x y a b 0 s) (fun _ _ h =>
      Nat.not_lt_of_ge (inBox.mp h).1.1 (inBox.mp h).1.2)]
    exact Nat.zero_le _
  | succ r ih =>
    rw [splitWidth, Nat.succ_mul, Nat.mul_add]
    exact Nat.add_le_add ih (strip _)

theorem areaInside {n : Nat} {R T : Mask} (h : ∀ i, R i = true → T i = true) :
    area n R + area n (away T R) = area n T := by
  unfold area
  rw [← totalAdd]
  apply totalEq
  intro i _
  unfold away
  cases t : R i with
  | true => rw [h _ t]; rfl
  | false => cases T i <;> rfl

theorem inFrame {a v z r g : Nat} (l : a+g ≤ v) (u : v < a+g+r)
    (left : v ≤ z+g) (right : z ≤ v+g) :
    a ≤ z ∧ z < a+(g+(r+g)) := by
  constructor
  · have t := Nat.le_trans l left
    rw [Nat.add_comm a, Nat.add_comm z] at t
    exact cancelSum g t
  · have t := Nat.lt_of_le_of_lt right (Nat.add_lt_add_right u g)
    rw [Nat.add_assoc, Nat.add_assoc] at t
    exact t

theorem localFrame {x y : Nat → Nat} {n g : Nat} {G : Word → Bool}
    (loc : LocalChecks n g G x y) (a b r : Nat) :
    Encloses n G (box x y (a+g) (b+g) r r) (box x y a b (g+(r+g)) (g+(r+g))) := by
  intro w len gw
  cases meetsOrMisses w (box x y (a+g) (b+g) r r) with
  | inr out => exact Or.inr out
  | inl ex =>
    obtain ⟨i,hi,wi,f⟩ := ex
    obtain ⟨⟨l,u⟩,⟨p,q⟩⟩ := inBox.mp f
    left
    apply fitSites.mpr
    intro j hj wj
    rw [len] at hi hj
    have ij := loc _ len gw _ _ hi hj wi wj
    have ji := loc _ len gw _ _ hj hi wj wi
    exact inBox.mpr ⟨inFrame l u ij.1 ji.1,inFrame p q ij.2 ji.2⟩

theorem fourfold (x : Nat) : 4*x = (x+x)+(x+x) := by
  rw [show 4 = 2+2 from rfl,distribute,twice]

theorem frameCount (L g r : Nat) :
    L*(g*(g+(r+g))) + L*(r*g) + (L*(g*(g+(r+g))) + L*(r*g)) =
    L*(4*(g*(r+g))) := by
  rw [← Nat.mul_add, ← Nat.mul_add, Nat.mul_comm r g, ← Nat.mul_add g,
    Nat.add_assoc g (r+g), Nat.add_comm (r+g) r, ← Nat.add_assoc g,
    Nat.add_comm g r, Nat.mul_add, ← Nat.mul_add, fourfold, Nat.mul_add g (r+g) (r+g)]

theorem edgeSum (x a b c d : Nat) :
    a + ((b + ((x+c) + d)) : Nat) = x + (a + b + (d + c)) := by
  rw [Nat.add_assoc x, Nat.add_left_comm b x, Nat.add_left_comm a x,
    ← Nat.add_assoc a, Nat.add_comm c d]

/-- A frame of thickness g has L times at most 4g(r+g) sites. -/
theorem frameBound {x y : Nat → Nat} {n L : Nat} (packets : Packed n L x y)
    (a b g r : Nat) :
    area n (away (box x y a b (g+(r+g)) (g+(r+g))) (box x y (a+g) (b+g) r r)) ≤
      L*(4*(g*(r+g))) := by
  have inside (i : Nat) (h : box x y (a+g) (b+g) r r i = true) :
      box x y a b (g+(r+g)) (g+(r+g)) i = true := by
    obtain ⟨⟨l,u⟩,⟨p,q⟩⟩ := inBox.mp h
    exact inBox.mpr ⟨inFrame l u (Nat.le_add_right _ _) (Nat.le_add_right _ _),
      inFrame p q (Nat.le_add_right _ _) (Nat.le_add_right _ _)⟩
  apply cancelSum (area n (box x y (a+g) (b+g) r r))
  rw [areaInside inside,splitWidth,splitWidth x y n (a+g) b r g,
    splitHeight x y n (a+g) b r g (r+g),splitHeight x y n (a+g) (b+g) r r g,
    Nat.add_assoc (area n (box x y (a+g) b r g)), edgeSum, ← frameCount]
  exact Nat.add_le_add_left (Nat.add_le_add
    (Nat.add_le_add (boxBound packets _ _ _ _) (boxBound packets _ _ _ _))
    (Nat.add_le_add (boxBound packets _ _ _ _) (boxBound packets _ _ _ _))) _

def Stabilizer (n d : Nat) (C G : Word → Bool) : Prop :=
  C (identityWord n) = true ∧ Closed n C ∧ Commuting n C ∧
  Generated n C G ∧ Checks n C G ∧ Detects n d C

/-- Either by volume or by the cost of the outermost frame. -/
def Allowed (L g d m : Nat) : Prop :=
  L*(m*m) < d ∨ ∃ r, m = g+(r+g) ∧ L*(4*(g*(r+g))) < d

theorem smallerSquare {L g d r : Nat} (h : L*(4*(g*(r+g))) < d) : Allowed L g d r := by
  cases Nat.le_total r (g+g) with
  | inl le =>
    left
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ _) h
    apply Nat.le_trans (Nat.mul_le_mul le le)
    have t : (g+g)*(g+g) = 4*(g*g) := by
      rw [distribute, Nat.mul_add, fourfold]
    rw [t]
    exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left g (Nat.le_add_left _ _))
  | inr le =>
    obtain ⟨s,e⟩ := Nat.le.dest le
    right
    refine ⟨s,?_,?_⟩
    · rw [← e,Nat.add_assoc,Nat.add_comm g s]
    · apply Nat.lt_of_le_of_lt _ h
      have sub : s ≤ r := by rw [← e]; exact Nat.le_add_left _ _
      exact Nat.mul_le_mul_left L (Nat.mul_le_mul_left 4
        (Nat.mul_le_mul_left g (Nat.add_le_add_right sub g)))

theorem squareCorrect {n d L g m : Nat} {C G : Word → Bool} {x y : Nat → Nat}
    (st : Stabilizer n d C G) (loc : LocalChecks n g G x y) (packets : Packed n L x y)
    (positive : 0 < g) (side : Allowed L g d m) (a b : Nat) :
    Correct n C (fits (box x y a b m m)) := by
  obtain ⟨unit,group,commute,gen,inc,detect⟩ := st
  induction m using Nat.strongRecOn generalizing a b with
  | ind m ih =>
    cases side with
    | inl size =>
      exact smallRegion detect _ (Nat.lt_of_le_of_lt (boxBound packets _ _ _ _) size)
    | inr ex =>
      obtain ⟨r,e,h⟩ := ex
      subst m
      have lt : r < g+(r+g) := Nat.lt_of_lt_of_le
        (Nat.lt_add_of_pos_right positive) (Nat.le_add_left _ _)
      exact growRegion unit group commute gen inc detect
        (ih r lt (smallerSquare h) (a+g) (b+g)) (localFrame loc _ _ _)
        (Nat.lt_of_le_of_lt (frameBound packets _ _ _ _) h)

/-! ## Separated square families -/

def Adjacent (g u v : Nat) : Prop := u ≤ v+g ∧ v ≤ u+g

def Isolated (n g : Nat) (x y : Nat → Nat) (R U : Mask) : Prop :=
  ∀ i j, i < n → j < n → R i = true → U j = true →
    Adjacent g (x i) (x j) → Adjacent g (y i) (y j) → R j = true

def Islands (n g m : Nat) (x y : Nat → Nat) (U : Mask) : Prop :=
  ∀ i, i < n → U i = true → ∃ a b, box x y a b m m i = true ∧
    Isolated n g x y (box x y a b m m) U

theorem awayParts {U R : Mask} {i : Nat} (h : away U R i = true) :
    U i = true ∧ R i = false := by
  obtain ⟨l,r⟩ := boolPair.mp h
  refine ⟨l,?_⟩
  cases t : R i with
  | false => rfl
  | true =>
    rw [t] at r
    exact False.elim (Bool.false_ne_true r)

theorem isolateBlock {n g : Nat} {G : Word → Bool} {x y : Nat → Nat} {R U : Mask}
    (loc : LocalChecks n g G x y) (iso : Isolated n g x y R U) :
    Separated n G R (away U R) := by
  intro w len gw
  cases meetsOrMisses w R with
  | inr out => exact Or.inl out
  | inl ex =>
    obtain ⟨i,hi,wi,f⟩ := ex
    cases meetsOrMisses w (away U R) with
    | inr out => exact Or.inr out
    | inl ey =>
      obtain ⟨j,hj,wj,jr⟩ := ey
      obtain ⟨u,v⟩ := awayParts jr
      rw [len] at hi hj
      have ij := loc _ len gw _ _ hi hj wi wj
      have ji := loc _ len gw _ _ hj hi wj wi
      have r := iso _ _ hi hj f u ⟨ij.1,ji.1⟩ ⟨ij.2,ji.2⟩
      exact False.elim (Bool.false_ne_true (v.symm.trans r))

theorem islandsAway {n g m : Nat} {x y : Nat → Nat} {U : Mask}
    (h : Islands n g m x y U) (R : Mask) : Islands n g m x y (away U R) := by
  intro i hi inc
  obtain ⟨a,b,t,p⟩ := h _ hi (awayParts inc).1
  exact ⟨a,b,t,fun i j l r f k => p i j l r f (awayParts k).1⟩

theorem islandsCorrect {n d L g m : Nat} {C G : Word → Bool} {x y : Nat → Nat} {U : Mask}
    (st : Stabilizer n d C G) (loc : LocalChecks n g G x y) (packets : Packed n L x y)
    (positive : 0 < g) (nonzero : 0 < d) (side : Allowed L g d m)
    (h : Islands n g m x y U) : Correct n C (fits U) := by
  have work (t : Nat) (V : Mask) (tiled : Islands n g m x y V)
      (cap : ∀ i, i < n → V i = true → i < t) : Correct n C (fits V) := by
    induction t generalizing V with
    | zero =>
      apply smallRegion st.2.2.2.2.2
      rw [emptyArea (fun i l f => Nat.not_lt_zero i (cap i l f))]
      exact nonzero
    | succ t ih =>
      have reduce (W : Mask) (sub : ∀ i, W i = true → V i = true)
          (gone : t < n → W t = true → False) : ∀ i, i < n → W i = true → i < t := by
        intro i l f
        cases Nat.lt_or_ge i t with
        | inl small => exact small
        | inr big =>
          have e := Nat.le_antisymm (Nat.le_of_lt_succ (cap i l (sub i f))) big
          subst i
          exact False.elim (gone l f)
      cases both : decide (t < n) && V t with
      | false =>
        apply ih _ tiled (reduce V (fun _ f => f) _)
        intro lt f
        rw [decide_eq_true lt,f] at both
        exact Bool.false_ne_true both.symm
      | true =>
        obtain ⟨l,f⟩ := boolPair.mp both
        obtain ⟨a,b,inc,iso⟩ := tiled t (of_decide_eq_true l) f
        let R := box x y a b m m
        have rest := ih _ (islandsAway tiled R) (reduce (away V R) (fun _ z => (awayParts z).1)
          (fun _ z => Bool.false_ne_true ((awayParts z).2.symm.trans inc)))
        have core := squareCorrect st loc packets positive side a b
        have union := separatedUnion st.2.1 st.2.2.2.1 st.2.2.2.2.1 (isolateBlock loc iso) core rest
        apply shrink union
        intro i _ z
        unfold together away
        rw [z]
        cases box x y a b m m i <;> rfl
  exact work n U h (fun _ l _ => l)

/-! ## Averaging exact counts over all translations -/

/-- Remainder by a positive period, using only a comparison and a successor. -/
noncomputable def phase (p z : Nat) : Nat :=
  Nat.rec 0 (fun _ r => if r+1 < p then r+1 else 0) z

theorem phaseStep (p i : Nat) :
    phase p (i+1) = if phase p i+1 < p then phase p i+1 else 0 := rfl

theorem phaseSplit {p : Nat} (positive : 0 < p) (z : Nat) :
    phase p z < p ∧ ∃ q, z = q*p + phase p z := by
  induction z with
  | zero => exact ⟨positive,0,by rw [Nat.zero_mul]; rfl⟩
  | succ z ih =>
    obtain ⟨b,q,eq⟩ := ih
    rw [phaseStep]
    cases Nat.lt_or_ge (phase p z+1) p with
    | inl l => rw [ite_eq_left l]; exact ⟨l,q,congrArg Nat.succ eq⟩
    | inr e =>
      rw [ite_eq_right (Nat.not_lt_of_ge e)]
      refine ⟨positive,q+1,?_⟩
      rw [Nat.succ_mul, Nat.add_zero, eq, Nat.add_assoc, show phase p z + 1 = p from Nat.le_antisymm b e, Nat.add_zero]

theorem phaseInitial {i p : Nat} (small : i < p) : phase p i = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [phaseStep, ih (Nat.lt_of_succ_lt small), ite_eq_left small]

theorem wrapOnce (p z : Nat) : phase p (z+p) = phase p z := by
  induction z with
  | zero =>
    rw [Nat.zero_add]
    cases p with
    | zero => rfl
    | succ p =>
      rw [phaseStep, phaseInitial (Nat.lt_succ_self _), ite_eq_right (Nat.lt_irrefl _)]
      rfl
  | succ z ih => rw [Nat.succ_add, phaseStep, ih, phaseStep p z]

theorem slide (p z : Nat) (f : Nat → Nat) (wrap : f (z+p) = f z) :
    total p (fun i => f (z+1+i)) = total p (fun i => f (z+i)) := by
  have t := peel p (fun i => f (z+i))
  change total p (fun i => f (z+i)) + f (z+p) =
    f z + total p (fun i => f (z+(i+1))) at t
  rw [wrap,Nat.add_comm] at t
  apply Eq.trans _ (sumCancel _ t).symm
  apply totalEq
  intro i _
  rw [Nat.add_assoc,Nat.add_comm 1]

theorem allPhases (p z : Nat) (f : Nat → Nat) :
    total p (fun i => f (phase p (z+i))) = total p f := by
  induction z with
  | zero =>
    apply totalEq
    intro i hi
    rw [Nat.zero_add,phaseInitial hi]
  | succ z ih =>
    exact (slide p z (fun t => f (phase p t)) (congrArg f (wrapOnce p z))).trans ih

noncomputable def tiles (x y : Nat → Nat) (g m s : Nat) : Mask :=
  fun i => interval s m (phase (m+g) (x i)) && interval s m (phase (m+g) (y i))

theorem stripe {g m s z : Nat} (positive : 0 < g)
    (h : interval s m (phase (m+g) z) = true) :
    ∃ q, q*(m+g)+s ≤ z ∧ z < q*(m+g)+s+m := by
  obtain ⟨_,q,e⟩ := phaseSplit (Nat.lt_of_lt_of_le positive (Nat.le_add_left g m)) z
  have t : s ≤ phase (m+g) z ∧ phase (m+g) z < s+m := of_decide_eq_true h
  refine ⟨q,?_,?_⟩
  · exact Nat.le_trans (Nat.add_le_add_left t.1 _) (Nat.le_of_eq e.symm)
  · rw [Nat.add_assoc]
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq e) (Nat.add_lt_add_left t.2 _)

theorem orderedStripe {g m s u v q r : Nat} (strict : q < r)
    (a : u < q*(m+g)+s+m) (b : r*(m+g)+s ≤ v) : u+g < v := by
  have gap := Nat.add_le_add_right (Nat.mul_le_mul_right (m+g) strict) s
  rw [Nat.succ_mul] at gap
  have t := Nat.add_lt_add_right a g
  rw [Nat.add_assoc (q*(m+g)+s), Nat.add_right_comm] at t
  exact Nat.lt_of_lt_of_le t (Nat.le_trans gap b)

theorem nearStripe {g m s u v q : Nat} (positive : 0 < g)
    (a : q*(m+g)+s ≤ u ∧ u < q*(m+g)+s+m) (adj : Adjacent g u v)
    (h : interval s m (phase (m+g) v) = true) :
    q*(m+g)+s ≤ v ∧ v < q*(m+g)+s+m := by
  obtain ⟨r,l,t⟩ := stripe positive h
  cases Nat.lt_or_ge q r with
  | inl lt => exact False.elim (Nat.not_le_of_lt (orderedStripe lt a.2 l) adj.2)
  | inr le =>
    cases Nat.lt_or_ge r q with
    | inl lt => exact False.elim (Nat.not_le_of_lt (orderedStripe lt t a.1) adj.1)
    | inr ge => rw [Nat.le_antisymm ge le]; exact ⟨l,t⟩

theorem separateTiles {n g m s : Nat} {x y : Nat → Nat} (positive : 0 < g) :
    Islands n g m x y (tiles x y g m s) := by
  intro i _ inc
  obtain ⟨a,b⟩ := boolPair.mp inc
  obtain ⟨p,hp⟩ := stripe positive a
  obtain ⟨q,hq⟩ := stripe positive b
  refine ⟨p*(m+g)+s,q*(m+g)+s,inBox.mpr ⟨hp,hq⟩,?_⟩
  intro i j _ _ hit member nearX nearY
  obtain ⟨hx,hy⟩ := inBox.mp hit
  obtain ⟨xj,yj⟩ := boolPair.mp member
  exact inBox.mpr ⟨nearStripe positive hx nearX xj,nearStripe positive hy nearY yj⟩

noncomputable def moveBy (x : Nat → Nat) (u : Nat) : Nat → Nat := fun i => x i + u

theorem packedMove {n L : Nat} {x y : Nat → Nat}
    (h : Packed n L x y) (u v : Nat) : Packed n L (moveBy x u) (moveBy y v) := by
  intro a b
  apply Nat.le_trans _ (h (a-u) (b-v))
  apply areaMono
  intro i _ inc
  obtain ⟨l,r⟩ := inUnit.mp inc
  apply inUnit.mpr
  unfold moveBy at l r
  rw [← l, ← r, dropLast, dropLast]
  exact ⟨rfl,rfl⟩

theorem localMove {n g : Nat} {G : Word → Bool} {x y : Nat → Nat}
    (h : LocalChecks n g G x y) (u v : Nat) :
    LocalChecks n g G (moveBy x u) (moveBy y v) := by
  intro w len gw i j hi hj wi wj
  obtain ⟨l,r⟩ := h _ len gw _ _ hi hj wi wj
  unfold moveBy
  rw [Nat.add_right_comm (x j), Nat.add_right_comm (y j)]
  exact ⟨Nat.add_le_add_right l u, Nat.add_le_add_right r v⟩

noncomputable def tileCount (n g m : Nat) (x y : Nat → Nat) : Nat :=
  area n (tiles x y g m 0) + area n (away (tiles x y g m g) (tiles x y g m 0))

/-- The second square family is moved by g in both directions. Its
overlap with the first family is deleted before applying the product bound. -/
theorem tileBound {n d L g m h : Nat} {C G : Word → Bool} {x y : Nat → Nat}
    (st : Stabilizer n d C G) (rank : mass n C = 2^h)
    (loc : LocalChecks n g G x y) (packets : Packed n L x y)
    (positive : 0 < g) (nonzero : 0 < d) (side : Allowed L g d m) (u v : Nat) :
    tileCount n g m (moveBy x u) (moveBy y v) ≤ h := by
  have one (s : Nat) := islandsCorrect st (localMove loc u v) (packedMove packets u v)
    positive nonzero side (separateTiles (s := s) positive)
  apply twoRegions st.1 st.2.1 st.2.2.1 rank (one 0)
    (shrink (one g) (fun _ _ z => (awayParts z).1))
  intro i _ inc
  change (tiles (moveBy x u) (moveBy y v) g m g i && !(tiles (moveBy x u) (moveBy y v) g m 0 i)) = false
  rw [inc]
  cases tiles (moveBy x u) (moveBy y v) g m g i <;> rfl

theorem prefixCount {a p : Nat} (h : a ≤ p) :
    total p (fun i => flag (decide (i < a))) = a := by
  obtain ⟨r,e⟩ := Nat.le.dest h
  subst p
  induction r with
  | zero =>
    have t : total a (fun i => flag (decide (i<a))) = total a (fun _ => 1) :=
      totalEq (fun _ hi => by rw [decide_eq_true hi]; rfl)
    rw [Nat.add_zero, t, totalConst, Nat.one_mul]
  | succ r ih =>
    change total (a+r) (fun i => flag (decide (i<a))) + flag (decide (a+r < a)) = a
    rw [ih (Nat.le_add_right a r), decide_eq_false (Nat.not_lt_of_ge (Nat.le_add_right a r))]
    rfl

theorem windowCount {a r p : Nat} (h : a+r ≤ p) :
    total p (fun i => flag (interval a r i)) = r := by
  apply sumCancel a
  have t := totalEq (n := p) (f := fun i =>
    flag (decide (i<a)) + flag (interval a r i)) (g := fun i => flag (decide (i<a+r)))
    (fun i _ => prefixFlag i a r)
  rw [totalAdd,prefixCount (Nat.le_trans (Nat.le_add_right _ _) h),prefixCount h] at t
  exact t

noncomputable def common (m g i : Nat) : Bool := interval 0 m i && interval g m i

theorem commonIn {m g i : Nat} : common m g i = true ↔ g ≤ i ∧ i < m := by
  constructor
  · intro h
    obtain ⟨a,b⟩ := boolPair.mp h
    have l : 0 ≤ i ∧ i < 0+m := of_decide_eq_true a
    have r : g ≤ i ∧ i < g+m := of_decide_eq_true b
    rw [Nat.zero_add] at l
    exact ⟨r.1,l.2⟩
  · intro h
    apply boolPair.mpr
    constructor
    · exact decide_eq_true ⟨Nat.zero_le _,by rw [Nat.zero_add]; exact h.2⟩
    · exact decide_eq_true ⟨h.1,Nat.lt_of_lt_of_le h.2 (Nat.le_add_left _ _)⟩

theorem zeroRemainder {m g : Nat} (h : m ≤ g) : m-g = 0 := by
  induction m generalizing g with
  | zero => exact Nat.eq_zero_of_le_zero (Nat.sub_le _ _)
  | succ m ih =>
    cases g with
    | zero => exact False.elim (Nat.not_lt_zero m h)
    | succ g => rw [Nat.succ_sub_succ_eq_sub]; exact ih (Nat.le_of_succ_le_succ h)

theorem commonCount (m g : Nat) :
    total (m+g) (fun i => flag (common m g i)) = m-g := by
  cases Nat.le_total g m with
  | inl t =>
    apply Eq.trans _ (windowCount (a := g) (r := m-g)
      (by rw [deficit t]; exact Nat.le_add_right m g))
    apply totalEq
    intro i _
    cases h : common m g i with
    | true =>
      rw [show interval g (m-g) i = true from decide_eq_true (by rw [deficit t]; exact commonIn.mp h)]
    | false =>
      cases b : interval g (m-g) i with
      | false => rfl
      | true =>
        have v : g ≤ i ∧ i < g+(m-g) := of_decide_eq_true b
        rw [deficit t] at v
        exact False.elim (Bool.false_ne_true (h.symm.trans (commonIn.mpr v)))
  | inr t =>
    rw [zeroRemainder t]
    exact emptyArea (R := common m g) (fun _ _ h =>
      Nat.not_lt_of_ge (Nat.le_trans t (commonIn.mp h).1) (commonIn.mp h).2)

noncomputable def views (p : Nat) (f : Nat → Nat → Nat) : Nat := total p fun i => total p (f i)

theorem viewsEq {p : Nat} {f g : Nat → Nat → Nat}
    (h : ∀ i j, f i j = g i j) : views p f = views p g :=
  totalEq fun i _ => totalEq fun j _ => h i j

theorem viewsAdd (p : Nat) (f g : Nat → Nat → Nat) :
    views p (fun i j => f i j + g i j) = views p f + views p g := by
  apply Eq.trans _ (totalAdd p (fun i => total p (f i)) (fun i => total p (g i)))
  exact totalEq fun i _ => totalAdd p (f i) (g i)

theorem viewsBound {p h : Nat} {f : Nat → Nat → Nat} (cap : ∀ i j, f i j ≤ h) :
    views p f ≤ h*(p*p) := by
  rw [← reassoc, ← totalConst, ← totalConst p h]
  exact totalLe fun i _ => totalLe fun j _ => cap i j

theorem viewsSum (p n : Nat) (f : Nat → Nat → Nat → Nat) :
    views p (fun i j => total n (f i j)) =
      total n (fun a => views p (fun i j => f i j a)) := by
  unfold views
  apply Eq.trans _ (totalSwap p n (fun i a => total p (fun j => f i j a)))
  exact totalEq fun i _ => totalSwap p n (f i)

noncomputable def bothAxes (p a b : Nat) (w : Nat → Bool) (i j : Nat) : Bool :=
  w (phase p (a+i)) && w (phase p (b+j))

theorem squareViews (p a b : Nat) (w : Nat → Bool) :
    views p (fun i j => flag (bothAxes p a b w i j)) =
      total p (fun i => flag (w i)) * total p (fun i => flag (w i)) := by
  let size := total p (fun i => flag (w i))
  have t (i : Nat) : total p (fun j => flag (bothAxes p a b w i j)) =
      size * flag (w (phase p (a+i))) := by
    rw [Nat.mul_comm]
    unfold size
    rw [← allPhases p b (fun j => flag (w j)), ← totalMul]
    exact totalEq fun j _ => flagBoth _ _
  apply Eq.trans (totalEq (n := p) (f := fun i =>
    total p (fun j => flag (bothAxes p a b w i j))) (fun i _ => t i))
  rw [totalMul,allPhases p a (fun i => flag (w i))]

noncomputable def joint (a b : Bool) : Nat := flag a + flag (b && !a)

theorem occupancyIdentity (w x y z : Bool) :
    joint (w && x) (y && z) + flag ((w && y) && (x && z)) =
      flag (w && x) + flag (y && z) := by
  cases w <;> cases x <;> cases y <;> cases z <;> rfl

noncomputable def siteViews (m g a b i j : Nat) : Nat :=
  joint (bothAxes (m+g) a b (interval 0 m) i j) (bothAxes (m+g) a b (interval g m) i j)

theorem countSite (m g a b : Nat) :
    views (m+g) (siteViews m g a b) + (m-g)*(m-g) = 2*(m*m) := by
  let p := m+g
  let test (w : Nat → Bool) (i j : Nat) := flag (bothAxes p a b w i j)
  have e : views p (siteViews m g a b) + views p (test (common m g)) =
      views p (test (interval 0 m)) + views p (test (interval g m)) := by
    rw [← viewsAdd,← viewsAdd]
    apply viewsEq
    intro i j
    exact occupancyIdentity (interval 0 m (phase p (a+i))) (interval 0 m (phase p (b+j)))
      (interval g m (phase p (a+i))) (interval g m (phase p (b+j)))
  unfold test p at e
  have l : 0+m ≤ m+g := by rw [Nat.zero_add]; exact Nat.le_add_right _ _
  have u := Nat.le_of_eq (Nat.add_comm g m)
  rw [squareViews, squareViews, squareViews, commonCount, windowCount l, windowCount u] at e
  rw [e,twice]

theorem totalTiles (m g n : Nat) (x y : Nat → Nat) :
    views (m+g) (fun u v => tileCount n g m (moveBy x u) (moveBy y v)) +
      (m-g)*(m-g)*n = 2*(m*m)*n := by
  have eq (u v : Nat) : tileCount n g m (moveBy x u) (moveBy y v) =
      total n (fun i => siteViews m g (x i) (y i) u v) :=
    (totalAdd n (fun i => flag (tiles (moveBy x u) (moveBy y v) g m 0 i))
      (fun i => flag (away (tiles (moveBy x u) (moveBy y v) g m g)
                            (tiles (moveBy x u) (moveBy y v) g m 0) i))).symm
  rw [viewsEq eq, viewsSum (m+g) n (fun u v i => siteViews m g (x i) (y i) u v),
    ← totalConst, ← totalConst n (2*(m*m)), ← totalAdd]
  exact totalEq fun i _ => countSite _ _ _ _

/-! ## The finite planar separator bound -/

/-- No coverage or correctability conclusion is a premise.
The count is averaged over all offsets of the two square families. -/
theorem finiteBpt {n k h d L g m : Nat} {C G : Word → Bool} {x y : Nat → Nat}
    (st : Stabilizer n d C G) (rank : mass n C = 2^h) (size : k+h = n)
    (loc : LocalChecks n g G x y) (packets : Packed n L x y)
    (positive : 0 < g) (nonzero : 0 < d) (side : Allowed L g d m) :
    k*((m+g)*(m+g)) + 2*(m*m)*n ≤ ((m+g)*(m+g)+(m-g)*(m-g))*n := by
  let p := m+g
  have cap := viewsBound (p := p) (f := fun u v =>
    tileCount n g m (moveBy x u) (moveBy y v))
    (tileBound st rank loc packets positive nonzero side)
  rw [← totalTiles m g n x y,← Nat.add_assoc,distribute ((m+g)*(m+g)), Nat.mul_comm ((m+g)*(m+g)) n]
  apply Nat.add_le_add_right
  have hh := Nat.add_le_add_left cap (k*(p*p))
  rw [← distribute, size] at hh
  exact hh

theorem crossing (m g : Nat) :
    (m+g)*(m+g)+(m-g)*(m-g) ≤ 2*(m*m+g*g) := by
  cases Nat.le_total m g with
  | inl l => rw [zeroRemainder l,Nat.zero_mul,Nat.add_zero]; exact (squareSlope _ _).1
  | inr l =>
    obtain ⟨r,e⟩ := Nat.le.dest l
    subst m
    rw [Nat.add_comm g r,dropLast, Nat.add_comm r g, Nat.add_comm (g+r) g,
      Nat.add_comm ((g+r)*(g+r)), squareGapRight]
    exact Nat.le_refl _

theorem separator {n k h d L g m : Nat} {C G : Word → Bool} {x y : Nat → Nat}
    (st : Stabilizer n d C G) (rank : mass n C = 2^h) (size : k+h = n)
    (loc : LocalChecks n g G x y) (packets : Packed n L x y)
    (positive : 0 < g) (nonzero : 0 < d) (side : Allowed L g d m) :
    k*((m+g)*(m+g)) ≤ 2*(g*g)*n := by
  have t := Nat.le_trans (finiteBpt st rank size loc packets positive nonzero side)
    (Nat.mul_le_mul_right n (crossing m g))
  rw [Nat.mul_add 2, distribute (2*(m*m)), Nat.add_comm (k*_)] at t
  exact cancelSum _ t

theorem scaleChoice {d a : Nat} (pos : 0 < d) (size : 0 < a) :
    ∃ q, a*q < d ∧ d ≤ a*(q+1) := by
  cases d with
  | zero => exact False.elim (Nat.not_lt_zero _ pos)
  | succ d =>
    obtain ⟨l,q,e⟩ := phaseSplit size d
    rw [Nat.mul_comm q] at e
    refine ⟨q,Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e.symm)),?_⟩
    rw [Nat.mul_succ]
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq e) (Nat.add_lt_add_left l _)

theorem sideChoice {L g d : Nat} (layers : 0 < L) (positive : 0 < g) (nonzero : 0 < d) :
    ∃ m, Allowed L g d m ∧ d ≤ (L*(4*g))*(m+g) := by
  obtain ⟨q,l,r⟩ := scaleChoice nonzero
    (Nat.mul_pos layers (Nat.mul_pos (by decide : 0 < 4) positive))
  cases Nat.lt_or_ge q g with
  | inl t =>
    refine ⟨0,Or.inl (by rw [Nat.zero_mul,Nat.mul_zero]; exact nonzero),?_⟩
    rw [Nat.zero_add]
    exact Nat.le_trans r (Nat.mul_le_mul_left _ t)
  | inr t =>
    obtain ⟨i,e⟩ := Nat.le.dest t
    rw [Nat.add_comm] at e
    refine ⟨g+q,Or.inr ⟨i,congrArg (g+·) e.symm,?_⟩,?_⟩
    · rw [e,← reassoc 4, ← reassoc]
      exact l
    · apply Nat.le_trans r
      exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_add_left _ _) positive)

theorem scaleCrossing (L g : Nat) :
    L*(4*g)*(L*(4*g))*(2*(g*g)) = 32*((L*L)*((g*g)*(g*g))) := by
  rw [productSwap L, productSwap 4, reassoc (L*L), productSwap (4*4) (g*g),
    exchange (L*L)]

/-- A uniform two-dimensional tradeoff for every positive bin capacity,
coordinate radius and distance. -/
theorem planarTradeoff {n k h d L g : Nat} {C G : Word → Bool} {x y : Nat → Nat}
    (st : Stabilizer n d C G) (rank : mass n C = 2^h) (size : k+h = n)
    (loc : LocalChecks n g G x y) (packets : Packed n L x y)
    (layers : 0 < L) (positive : 0 < g) (nonzero : 0 < d) :
    k*(d*d) ≤ 32*((L*L)*((g*g)*(g*g)))*n := by
  obtain ⟨m,allowed,b⟩ := sideChoice layers positive nonzero
  have t := separator st rank size loc packets positive nonzero allowed
  apply Nat.le_trans (Nat.mul_le_mul_left k (Nat.mul_le_mul b b))
  rw [productSwap (L*(4*g)),exchange k,← scaleCrossing,reassoc _ (2*(g*g))]
  exact Nat.mul_le_mul_left _ t

/-! ## Squared distances in arbitrary integral coordinate units -/

noncomputable def gap (a b : Nat) : Nat := (a-b)+(b-a)

noncomputable def squared (x y : Nat → Nat) (i j : Nat) : Nat :=
  gap (x i) (x j)*gap (x i) (x j) + gap (y i) (y j)*gap (y i) (y j)

def Spaced (n r : Nat) (x y : Nat → Nat) : Prop :=
  ∀ i j, i < n → j < n → squared x y i j < r*r → x i = x j ∧ y i = y j

def CheckDiameter (n r : Nat) (G : Word → Bool) (x y : Nat → Nat) : Prop :=
  ∀ w : Word, w.length = n → G w = true →
    ∀ i j, i < n → j < n → touches w i = true → touches w j = true →
      squared x y i j ≤ r*r

noncomputable def binNumber (w z : Nat) : Nat :=
  Nat.rec 0 (fun i a => if i+1 < a*w+w then a else a+1) z

theorem binRule {w : Nat} (width : 0 < w) (z : Nat) :
    binNumber w z*w ≤ z ∧ z < binNumber w z*w+w := by
  induction z with
  | zero =>
    change 0*w ≤ 0 ∧ 0 < 0*w+w
    rw [Nat.zero_mul,Nat.zero_add]
    exact ⟨Nat.le_refl _,width⟩
  | succ z ih =>
    have step : binNumber w (z+1) =
        if z+1 < binNumber w z*w+w then binNumber w z else binNumber w z+1 := rfl
    rw [step]
    cases Nat.lt_or_ge (z+1) (binNumber w z*w+w) with
    | inl l => rw [ite_eq_left l]; exact ⟨Nat.le.step ih.1,l⟩
    | inr h =>
      rw [ite_eq_right (Nat.not_lt_of_ge h),Nat.succ_mul]
      exact ⟨h,Nat.lt_of_le_of_lt ih.2 (Nat.lt_add_of_pos_right width)⟩

noncomputable def bins (w : Nat) (x : Nat → Nat) : Nat → Nat := fun i => binNumber w (x i)

theorem gapLe {a b w : Nat} (fwd : a ≤ b+w) (bwd : b ≤ a+w) : gap a b ≤ w := by
  unfold gap
  cases Nat.le_total a b with
  | inl l =>
    rw [zeroRemainder l,Nat.zero_add]
    exact cancelSum a (Nat.le_trans (Nat.le_of_eq (deficit l)) bwd)
  | inr l =>
    rw [zeroRemainder l,Nat.add_zero]
    exact cancelSum b (Nat.le_trans (Nat.le_of_eq (deficit l)) fwd)

theorem sameBin {u v w : Nat} (width : 0 < w) (h : binNumber w u = binNumber w v) :
    gap u v ≤ w := by
  obtain ⟨l,r⟩ := binRule width u
  obtain ⟨l',r'⟩ := binRule width v
  rw [h] at l r
  exact gapLe (Nat.le_trans (Nat.le_of_lt r) (Nat.add_le_add_right l' w))
    (Nat.le_trans (Nat.le_of_lt r') (Nat.add_le_add_right l w))

theorem squareOrder {a b : Nat} (h : a*a ≤ b*b) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inr l => exact l
  | inl l =>
    have t := Nat.le_trans h (Nat.mul_le_mul_right b (Nat.le_of_lt l))
    exact Nat.le_of_mul_le_mul_left t (Nat.lt_of_le_of_lt (Nat.zero_le _) l)

theorem plusGap (a b : Nat) : a ≤ b + gap a b := by
  cases Nat.le_total a b with
  | inl l => exact Nat.le_trans l (Nat.le_add_right _ _)
  | inr l =>
    unfold gap
    rw [zeroRemainder l,Nat.add_zero,deficit l]
    exact Nat.le_refl _

theorem binReach {a b w g : Nat} (width : 0 < w) (h : gap a b ≤ g*w) :
    binNumber w a ≤ binNumber w b + g := by
  have far := Nat.le_trans (binRule width a).1
    (Nat.le_trans (plusGap a b) (Nat.add_le_add_left h b))
  have top := Nat.add_lt_add_right (binRule width b).2 (g*w)
  rw [Nat.add_right_comm, ← distribute, ← Nat.succ_mul] at top
  have t := Nat.lt_of_le_of_lt far top
  cases Nat.lt_or_ge (binNumber w a) (binNumber w b+g+1) with
  | inl l => exact Nat.le_of_lt_succ l
  | inr l => exact False.elim (Nat.not_le_of_lt t (Nat.mul_le_mul_right w l))

theorem areaWitness {n : Nat} {R : Mask} (h : 0 < area n R) :
    ∃ i, i < n ∧ R i = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero 0 h)
  | succ n ih =>
    cases t : R n with
    | true => exact ⟨n,Nat.lt_succ_self n,t⟩
    | false =>
      change 0 < area n R + flag (R n) at h
      rw [t,show flag false = 0 from rfl, Nat.add_zero] at h
      obtain ⟨i,l,f⟩ := ih h
      exact ⟨i,Nat.lt_succ_of_lt l,f⟩

theorem packedBins {n L w s : Nat} {x y : Nat → Nat}
    (points : Packed n L x y) (space : Spaced n s x y)
    (width : 0 < w) (small : 2*(w*w) < s*s) : Packed n L (bins w x) (bins w y) := by
  intro a b
  cases Nat.eq_zero_or_pos (area n (box (bins w x) (bins w y) a b 1 1)) with
  | inl z => rw [z]; exact Nat.zero_le _
  | inr pos =>
    obtain ⟨i,hi,inc⟩ := areaWitness pos
    obtain ⟨ax,ay⟩ := inUnit.mp inc
    apply Nat.le_trans _ (points (x i) (y i))
    apply areaMono
    intro j hj f
    obtain ⟨bx,by'⟩ := inUnit.mp f
    apply inUnit.mpr
    apply space j i hj hi
    have ux := sameBin width (bx.trans ax.symm)
    have uy := sameBin width (by'.trans ay.symm)
    rw [twice] at small
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul ux ux) (Nat.mul_le_mul uy uy)) small

theorem binLocality {n w g r : Nat} {x y : Nat → Nat} {G : Word → Bool}
    (radius : CheckDiameter n r G x y) (width : 0 < w) (step : r ≤ g*w) :
    LocalChecks n g G (bins w x) (bins w y) := by
  intro e he inc i j hi hj a b
  have t := radius _ he inc _ _ hi hj a b
  unfold squared at t
  exact ⟨binReach width (Nat.le_trans (squareOrder (Nat.le_trans (Nat.le_add_right _ _) t)) step),
    binReach width (Nat.le_trans (squareOrder (Nat.le_trans (Nat.le_add_left _ _) t)) step)⟩

theorem scaledBins {s : Nat} (scale : 0 < s) :
    0 < 705*s ∧ 2*((705*s)*(705*s)) < (999*s)*(999*s) := by
  refine ⟨Nat.mul_pos (by decide) scale,?_⟩
  rw [productSwap 705,productSwap 999,← reassoc]
  exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos scale scale)

def PlanarBounds (n k d L g : Nat) : Prop :=
  k*(d*d) ≤ 32*((L*L)*((g*g)*(g*g)))*n ∧
  ∀ m, Allowed L g d m →
    k*((m+g)*(m+g)) + 2*(m*m)*n ≤ ((m+g)*(m+g)+(m-g)*(m-g))*n

/-- All scales s use 1000s coordinate units per physical distance unit.
Coincident sites are allowed up to L times. -/
theorem geometricBounds {n k h d L g s r : Nat} {C G : Word → Bool} {x y : Nat → Nat}
    (st : Stabilizer n d C G) (rank : mass n C = 2^h) (size : k+h = n)
    (points : Packed n L x y) (space : Spaced n (999*s) x y)
    (radius : CheckDiameter n (r*s) G x y) (step : r ≤ g*705)
    (layers : 0 < L) (positive : 0 < g) (nonzero : 0 < d) (scale : 0 < s) :
    PlanarBounds n k d L g := by
  obtain ⟨width,small⟩ := scaledBins scale
  have cap := packedBins points space width small
  have dist : r*s ≤ g*(705*s) := by
    rw [← reassoc]
    exact Nat.mul_le_mul_right _ step
  have loc := binLocality radius width dist
  exact ⟨planarTradeoff st rank size loc cap layers positive nonzero,
    fun _ choice => finiteBpt st rank size loc cap positive nonzero choice⟩

/-- A single layer, with margin for a radius of 4 and spacing of 1. -/
theorem singleLayer {n k h d s : Nat} {C G : Word → Bool} {x y : Nat → Nat}
    (st : Stabilizer n d C G) (rank : mass n C = 2^h) (size : k+h = n)
    (points : Packed n 1 x y) (space : Spaced n (999*s) x y)
    (radius : CheckDiameter n (4001*s) G x y) (nonzero : 0 < d) (scale : 0 < s) :
    PlanarBounds n k d 1 6 :=
  geometricBounds st rank size points space radius (by decide) (by decide) (by decide) nonzero scale

/-- Two layers, with margin for a radius of 7 and spacing of 1. -/
theorem twoLayers {n k h d s : Nat} {C G : Word → Bool} {x y : Nat → Nat}
    (st : Stabilizer n d C G) (rank : mass n C = 2^h) (size : k+h = n)
    (points : Packed n 2 x y) (space : Spaced n (999*s) x y)
    (radius : CheckDiameter n (7001*s) G x y) (nonzero : 0 < d) (scale : 0 < s) :
    PlanarBounds n k d 2 10 :=
  geometricBounds st rank size points space radius (by decide) (by decide) (by decide) nonzero scale

end QuantumBounds

namespace QuantumBounds

/-! ## Adjoining one independent stabilizer -/

def Included (n : Nat) (D C : Word → Bool) : Prop :=
  ∀ s : Word, s.length = n → D s = true → C s = true

noncomputable def extend (a : Word) (D : Word → Bool) (x : Word) : Bool :=
  D x || D (translate a x)

theorem eitherBool {x y : Bool} : (x || y) = true ↔ x = true ∨ y = true := by
  cases x with
  | true => exact ⟨fun _ => Or.inl rfl,fun _ => rfl⟩
  | false =>
    exact ⟨Or.inr, fun h => h.elim (fun f => False.elim (Bool.false_ne_true f)) id⟩

theorem extended {n : Nat} {a s : Word} {D : Word → Bool}
    (la : a.length = n) (ls : s.length = n) (h : extend a D s = true) :
    D s = true ∨ ∃ u : Word, u.length = n ∧ D u = true ∧ translate a u = s := by
  cases eitherBool.mp h with
  | inl t => exact Or.inl t
  | inr t => exact Or.inr ⟨translate a s,(sumLength _ _).trans la,t,
      cancelWord _ _ (la.trans ls.symm)⟩

theorem extendIncludes (n : Nat) (a : Word) (D : Word → Bool) : Included n D (extend a D) :=
  fun _ _ h => eitherBool.mpr (Or.inl h)

theorem extendSubset {n : Nat} {C D : Word → Bool} (group : Closed n C)
    (sub : Included n D C) {a : Word} (la : a.length = n) (ca : C a = true) :
    Included n (extend a D) C := by
  intro s ls h
  cases extended la ls h with
  | inl t => exact sub _ ls t
  | inr ex =>
    obtain ⟨u,lu,du,e⟩ := ex
    rw [← e,group _ _ la lu ca]
    exact sub _ lu du

theorem extendClosed {n : Nat} {D : Word → Bool} {a : Word}
    (group : Closed n D) (la : a.length = n) : Closed n (extend a D) := by
  intro r s lr ls h
  cases extended la lr h with
  | inl t =>
    unfold extend
    rw [group _ _ lr ls t,swapAdds a r s (la.trans lr.symm),
      group _ _ lr ((sumLength _ _).trans la) t]
  | inr ex =>
    obtain ⟨u,lu,du,e⟩ := ex
    unfold extend
    rw [← e, addWordAssoc _ _ _ (la.trans lu.symm),cancelWord a _
      (la.trans ((sumLength _ _).trans lu).symm), swapAdds _ _ _ (la.trans lu.symm),
      group _ _ lu ls du, group _ _ lu ((sumLength _ _).trans la) du, Bool.or_comm]

theorem extendSize {n : Nat} {D : Word → Bool} {a : Word}
    (group : Closed n D) (la : a.length = n) (new : D a = false) :
    mass n (extend a D) = mass n D * 2 := by
  subst n
  unfold mass
  rw [Nat.mul_comm,twice]
  have reindex := translateWords a (fun s => flag (D s))
  apply Eq.trans _ (congrArg (words a.length (fun s => flag (D s)) + ·) reindex)
  rw [← wordsAdd]
  apply wordsEq
  intro x lx
  unfold extend
  cases t : D x with
  | false => exact (Nat.zero_add _).symm
  | true =>
    rw [swapWords a x lx.symm, group x a lx rfl t, new]
    rfl

theorem missingCheck (n : Nat) (G D : Word → Bool) :
    Included n G D ∨ ∃ a : Word, a.length = n ∧ G a = true ∧ D a = false := by
  let f (s : Word) := flag (G s && !(D s))
  cases Nat.eq_zero_or_pos (words n f) with
  | inl z =>
    left
    intro a la ga
    have e := wordsVanish z a la
    unfold f at e
    rw [ga] at e
    cases t : D a with
    | true => rfl
    | false =>
      rw [t] at e
      exact False.elim (Nat.zero_ne_one e.symm)
  | inr p =>
    obtain ⟨a,la,inc⟩ := wordsFind (Nat.ne_of_gt p)
    right
    refine ⟨a,la,?_⟩
    unfold f at inc
    cases x : G a <;> cases y : D a <;> rw [x,y] at inc <;> first | exact ⟨rfl,rfl⟩ | exact False.elim (inc rfl)

def SubgroupOf (n : Nat) (C : Word → Bool) (t : Nat) (D : Word → Bool) : Prop :=
  D (identityWord n) = true ∧ Closed n D ∧ Included n D C ∧ mass n D = 2^t

theorem boundedRank {n m t : Nat} {C D : Word → Bool}
    (rank : mass n C = 2^m) (sub : SubgroupOf n C t D) : t ≤ m := by
  have cmp : mass n D ≤ mass n C := by
    apply wordsLe
    intro a la
    cases h : D a with
    | false => exact Nat.zero_le _
    | true => rw [sub.2.2.1 a la h]; exact Nat.le_refl _
  rw [sub.2.2.2,rank] at cmp
  apply powerCancel
  rw [← powerSquare,← powerSquare]
  exact Nat.mul_le_mul cmp cmp

theorem enlarge {n t : Nat} {C D : Word → Bool}
    (group : Closed n C) (sub : SubgroupOf n C t D) {a : Word} (la : a.length = n)
    (ca : C a = true) (new : D a = false) : SubgroupOf n C (t+1) (extend a D) := by
  obtain ⟨unit,closed,inc,card⟩ := sub
  refine ⟨extendIncludes _ _ _ _ (identityLength _) unit,
    extendClosed closed la, extendSubset group inc la ca, ?_⟩
  rw [extendSize closed la new,card,Nat.pow_succ]

/-- Greedy extension, with an invariant on the growing subgroup. Redundant
    rows cost nothing. Neither a basis nor a choice function is supplied. -/
theorem spanExtension {n m t : Nat} {C G D : Word → Bool}
    (rank : mass n C = 2^m) (group : Closed n C) (inc : Included n G C)
    (P : Nat → (Word → Bool) → Prop)
    (step : ∀ j H, SubgroupOf n C j H → P j H → ∀ a : Word, a.length = n →
      G a = true → H a = false → P (j+1) (extend a H))
    (initial : SubgroupOf n C t D) (seed : P t D) :
    ∃ r H, SubgroupOf n C r H ∧ P r H ∧ Included n G H := by
  obtain ⟨fuel,eq⟩ := Nat.le.dest (boundedRank rank initial)
  induction fuel generalizing t D with
  | zero =>
    cases missingCheck n G D with
    | inl done => exact ⟨t,D,initial,seed,done⟩
    | inr ex =>
      obtain ⟨a,la,ga,new⟩ := ex
      have more := boundedRank rank (enlarge group initial la (inc _ la ga) new)
      rw [← eq] at more
      exact False.elim (Nat.not_succ_le_self _ more)
  | succ fuel ih =>
    cases missingCheck n G D with
    | inl done => exact ⟨t,D,initial,seed,done⟩
    | inr ex =>
      obtain ⟨a,la,ga,new⟩ := ex
      exact ih (enlarge group initial la (inc _ la ga) new)
        (step _ _ initial seed _ la ga new) ((Nat.succ_add t fuel).trans eq)

theorem noSites {a : Word} (h : fits (fun _ => false) a = true) :
    a = identityWord a.length := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    obtain ⟨hp,ha⟩ := fitIff.mp h
    exact (congrArg (fun z => z :: a) (hp rfl)).trans (congrArg (List.cons neutral) (ih ha))

theorem trivialSubgroup {n : Nat} {C : Word → Bool} (unit : C (identityWord n) = true) :
    SubgroupOf n C 0 (fits (fun _ => false)) := by
  refine ⟨fitZero _ _,fitsClosed _ _,?_,?_⟩
  · intro a la ha
    have e := noSites ha
    rw [la] at e
    rw [e]
    exact unit
  · rw [fitMass]
    change 4 ^ total n (fun _ => 0) = 2^0
    rw [totalConst,Nat.zero_mul]

/-! ## One-site tests for a low-weight generating set -/

noncomputable def symbol : Word → Nat → Letter
  | [] => fun _ => neutral
  | a :: s => fun i => Nat.casesOn i a (symbol s)

theorem symbolActive (s : Word) (i : Nat) :
    touches s i = false ↔ symbol s i = neutral := by
  induction s generalizing i with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | cons a s ih =>
    cases i with
    | succ i => exact ih i
    | zero =>
      obtain ⟨p,q⟩ := a
      change ((p || q) = false ↔ (p,q) = neutral)
      cases p <;> cases q <;> decide

theorem symbolSum (a b : Word) (len : a.length = b.length) (i : Nat) :
    symbol (translate a b) i = addLetter (symbol a i) (symbol b i) := by
  induction a generalizing b i with
  | nil =>
    cases b with
    | nil => rfl
    | cons b s => exact False.elim (Nat.ne_of_lt (Nat.zero_lt_succ _) len)
  | cons a r ih =>
    cases b with
    | nil => exact False.elim (Nat.ne_of_gt (Nat.zero_lt_succ _) len)
    | cons b s =>
      cases i with
      | zero => rfl
      | succ i => exact ih s (Nat.succ.inj len) i

theorem countSites (s : Word) : total s.length (fun i => flag (touches s i)) = weight s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.length_cons, peel,weight]
    change flag (a.1 || a.2) + total s.length (fun i => flag (touches s i)) = _
    rw [ih,Nat.add_comm]
    cases (a.1 || a.2) <;> rfl

noncomputable def spike (n i : Nat) (p : Letter) : Word :=
  Nat.rec (motive := fun _ => Nat → Word) (fun _ => []) (fun m prev j =>
    Nat.casesOn j (p :: identityWord m) (fun k => neutral :: prev k)) n i

theorem spikeSite {n i : Nat} (hi : i < n) (p : Letter) :
    (spike n i p).length = n ∧ symbol (spike n i p) i = p ∧ weight (spike n i p) ≤ 1 := by
  induction n generalizing i with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    cases i with
    | zero =>
      refine ⟨congrArg Nat.succ (identityLength _),rfl,?_⟩
      have empty : weight (identityWord n) = 0 := by
        clear hi ih
        induction n with
        | zero => rfl
        | succ n recu => exact recu
      change weight (p :: identityWord n) ≤ 1
      rw [weight,empty]
      cases (p.1 || p.2) <;> decide
    | succ i =>
      obtain ⟨a,b,c⟩ := ih (Nat.lt_of_succ_lt_succ hi)
      exact ⟨congrArg Nat.succ a,b,c⟩

theorem spikeSign (s : Word) {i : Nat} (hi : i < s.length) (p : Letter) :
    sign s (spike s.length i p) = anti (symbol s i) p := by
  induction s generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i hi)
  | cons a s ih =>
    cases i with
    | zero =>
      change (anti a p ^^ sign s (identityWord s.length)) = anti a p
      rw [signSwap _ _ (identityLength _).symm,signZero,Bool.xor_false]
    | succ i =>
      change (anti a neutral ^^ sign s (spike s.length i p)) = anti (symbol s i) p
      rw [antiSwap,ih (Nat.lt_of_succ_lt_succ hi)]
      exact Bool.false_xor _

def Blank (n : Nat) (D : Word → Bool) (i : Nat) : Prop :=
  ∀ s : Word, s.length = n → D s = true → symbol s i = neutral

def OneAxis (n : Nat) (D : Word → Bool) (i : Nat) : Prop :=
  ∃ p : Letter, p ≠ neutral ∧ ∀ s : Word, s.length = n → D s = true →
    anti (symbol s i) p = false

theorem untouched {n i : Nat} {D : Word → Bool} {a : Word} (la : a.length = n)
    (miss : touches a i = false) (blank : Blank n D i) : Blank n (extend a D) i := by
  intro s ls h
  cases extended la ls h with
  | inl t => exact blank s ls t
  | inr ex =>
    obtain ⟨u,lu,du,e⟩ := ex
    rw [← e,symbolSum a u (la.trans lu.symm),(symbolActive _ _).mp miss,blank u lu du]
    rfl

theorem commonAxis {n i : Nat} {D : Word → Bool} {a : Word} (la : a.length = n)
    {p : Letter} (pa : anti (symbol a i) p = false)
    (old : ∀ s : Word, s.length = n → D s = true → anti (symbol s i) p = false) :
    ∀ s : Word, s.length = n → extend a D s = true → anti (symbol s i) p = false := by
  intro s ls h
  cases extended la ls h with
  | inl t => exact old s ls t
  | inr ex =>
    obtain ⟨u,lu,du,e⟩ := ex
    rw [← e,symbolSum a u (la.trans lu.symm),antiSum,pa,old u lu du]
    rfl

theorem fromBlank {n i : Nat} {D : Word → Bool} (blank : Blank n D i) (p : Letter) :
    ∀ s : Word, s.length = n → D s = true → anti (symbol s i) p = false := by
  intro s ls ds
  rw [blank s ls ds]
  rfl

theorem firstAxis {n i : Nat} {D : Word → Bool} {a : Word} (la : a.length = n)
    (hit : touches a i = true) (blank : Blank n D i) : OneAxis n (extend a D) i := by
  refine ⟨symbol a i,fun e => Bool.false_ne_true
    (((symbolActive _ _).mpr e).symm.trans hit),commonAxis la ?_ (fromBlank blank _)⟩
  generalize symbol a i = p
  obtain ⟨x,y⟩ := p
  cases x <;> cases y <;> rfl

noncomputable def charge (b : Nat → Nat) (u : Nat) (a : Word) (i : Nat) :=
  b i + u * flag (touches a i)

theorem chargeBound {n t u w : Nat} {b : Nat → Nat} (old : total n b ≤ w*t)
    {a : Word} (la : a.length = n) (cost : u * weight a ≤ w) :
    total n (charge b u a) ≤ w*(t+1) := by
  subst n
  unfold charge
  rw [totalAdd,totalMul,countSites,Nat.mul_succ]
  exact Nat.add_le_add old cost

/-- Select any weight-one stabilizers first. Charge them twice, so that
    removing fixed qubits does not silently assume a nondegenerate code. -/
noncomputable def singles (C : Word → Bool) (a : Word) := C a && decide (weight a ≤ 1)

def InitialCost (n w t : Nat) (D : Word → Bool) : Prop :=
  ∃ b, total n b ≤ w*t ∧ ∀ i, i < n → (b i = 0 → Blank n D i) ∧ b i ≠ 1

theorem chargeSingles {n w t : Nat} {D C : Word → Bool} (hw : 2 ≤ w)
    (old : InitialCost n w t D) {a : Word} (la : a.length = n) (sa : singles C a = true) :
    InitialCost n w (t+1) (extend a D) := by
  obtain ⟨b,lim,rule⟩ := old
  have cost := Nat.mul_le_mul_left 2 (of_decide_eq_true (boolPair.mp sa).2)
  rw [Nat.mul_one] at cost
  refine ⟨charge b 2 a,chargeBound lim la (Nat.le_trans cost hw),?_⟩
  intro i hi
  obtain ⟨empty,skip⟩ := rule i hi
  unfold charge
  cases t : touches a i with
  | false => exact ⟨fun z => untouched la t (empty z),skip⟩
  | true =>
    have two : 2 ≤ b i + 2 * flag true := Nat.le_add_left _ _
    exact ⟨fun e => False.elim (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2) two) e),
      Nat.ne_of_gt two⟩

theorem initialCost (n w : Nat) : InitialCost n w 0 (fits (fun _ => false)) := by
  refine ⟨fun _ => 0,?_,fun i hi => ⟨?_,Nat.zero_ne_one⟩⟩
  · rw [totalConst,Nat.zero_mul]; exact Nat.zero_le _
  · intro _ s ls hs
    apply (symbolActive _ _).mp
    cases t : touches s i with
    | false => rfl
    | true => exact False.elim (Bool.false_ne_true (fitSites.mp hs _ (ls.symm ▸ hi) t))

def SiteRule (n : Nat) (C D : Word → Bool) (i v : Nat) : Prop :=
  (v = 0 → Blank n D i) ∧ (v ≤ 1 → OneAxis n D i ∧ Blank n (singles C) i)

def Budget (n w : Nat) (C : Word → Bool) (t : Nat) (D : Word → Bool) : Prop :=
  ∃ b, total n b ≤ w*t ∧ ∀ i, i < n → SiteRule n C D i (b i)

theorem beginBudget {n w t : Nat} {C D : Word → Bool} (old : InitialCost n w t D)
    (allFixed : Included n (singles C) D) : Budget n w C t D := by
  obtain ⟨b,lim,rule⟩ := old
  refine ⟨b,lim,fun i hi => ⟨(rule i hi).1,?_⟩⟩
  intro small
  have zero := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne small (rule i hi).2)
  have miss := (rule i hi).1 (Nat.eq_zero_of_le_zero zero)
  exact ⟨⟨flipX,by decide,fromBlank miss _⟩,fun s ls ss => miss _ ls (allFixed _ ls ss)⟩

theorem chargeSite {n i v : Nat} {C D : Word → Bool} (rule : SiteRule n C D i v)
    {a : Word} (la : a.length = n) :
    SiteRule n C (extend a D) i (v + 1 * flag (touches a i)) := by
  rw [Nat.one_mul]
  cases t : touches a i with
  | false =>
    refine ⟨fun z => untouched la t (rule.1 z),fun z => ⟨?_,(rule.2 z).2⟩⟩
    obtain ⟨p,hp,test⟩ := (rule.2 z).1
    refine ⟨p,hp,commonAxis la ?_ test⟩
    rw [(symbolActive _ _).mp t]
    rfl
  | true =>
    refine ⟨fun z => False.elim (Nat.ne_of_gt (Nat.zero_lt_succ v) z),?_⟩
    intro small
    have zero := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ small)
    exact ⟨firstAxis la t (rule.1 zero),(rule.2 (Nat.le_trans (Nat.le_succ _) small)).2⟩

theorem chargeCheck {n w t : Nat} {C D : Word → Bool} (old : Budget n w C t D)
    {a : Word} (la : a.length = n) (cost : weight a ≤ w) :
    Budget n w C (t+1) (extend a D) := by
  obtain ⟨b,lim,rule⟩ := old
  exact ⟨charge b 1 a,chargeBound lim la (by rw [Nat.one_mul]; exact cost),
    fun i hi => chargeSite (rule i hi) la⟩

theorem siteLower {n d i v : Nat} {C D G : Word → Bool}
    (gen : Generated n C G) (det : Detects n d C) (dist : 2 ≤ d) (allRows : Included n G D)
    (hi : i < n) (rule : SiteRule n C D i v) : 2 ≤ v := by
  cases Nat.le_total 2 v with
  | inl ok => exact ok
  | inr le =>
    cases Nat.eq_or_lt_of_le le with
    | inl e => exact Nat.le_of_eq e.symm
    | inr small =>
      obtain ⟨⟨p,hp,test⟩,blank⟩ := rule.2 (Nat.le_of_lt_succ small)
      obtain ⟨ls,atSite,one⟩ := spikeSite hi p
      have norm : normal n C (spike n i p) = true := by
        apply normalFromChecks gen
        intro a la ga
        have tt := spikeSign a (la.symm ▸ hi) p
        rw [la] at tt
        exact tt.trans (test _ la (allRows _ la ga))
      have cs := det _ ls (Nat.lt_of_le_of_lt one dist) norm
      have ss : singles C (spike n i p) = true := boolPair.mpr ⟨cs,decide_eq_true one⟩
      exact False.elim (hp (atSite.symm.trans (blank _ ls ss)))

/-- An incidence bound for arbitrary qubit stabilizer codes, including
    fixed qubits, weight-one checks and overcomplete check families. -/
theorem incidenceBound {n d w m : Nat} {C G : Word → Bool}
    (code : Stabilizer n d C G) (rank : mass n C = 2^m) (dist : 2 ≤ d) (cap : 2 ≤ w)
    (sparse : ∀ a : Word, a.length = n → G a = true → weight a ≤ w) :
    2*n ≤ w*m := by
  obtain ⟨unit,group,_,gen,checks,det⟩ := code
  have inc : Included n (singles C) C := fun _ _ h => (boolPair.mp h).1
  obtain ⟨t,D,sub,cost,fixed⟩ := spanExtension rank group inc (InitialCost n w)
    (fun _ _ _ old _ la sa _ => chargeSingles cap old la sa)
    (trivialSubgroup unit) (initialCost _ _)
  obtain ⟨r,H,part,⟨b,lim,rule⟩,rows⟩ := spanExtension rank group (G := G) checks
    (Budget n w C) (fun _ _ _ old _ la ga _ => chargeCheck old la (sparse _ la ga))
    sub (beginBudget cost fixed)
  have pay : 2*n ≤ total n b := by
    rw [← totalConst]
    exact totalLe fun i hi => siteLower gen det dist rows hi (rule i hi)
  exact Nat.le_trans pay (Nat.le_trans lim (Nat.mul_le_mul_left _ (boundedRank rank part)))

/-! ## Distinct syndromes of elementary errors

In the binary metric, X and Z each cost one and Y costs two.
In the full Pauli metric all three nonzero letters cost one.
The latter counts each nonzero check site twice in the incidence sum.
-/

noncomputable def unitCost (full : Bool) : Nat := if full then 2 else 1

noncomputable def siteCost (full : Bool) (a : Letter) : Nat :=
  if full then flag (a.1 || a.2) else flag a.1 + flag a.2

noncomputable def lengthOf (full : Bool) : Word → Nat
  | [] => 0
  | a :: s => siteCost full a + lengthOf full s

noncomputable def probe (full : Bool) (e : Word) : Bool := decide (lengthOf full e = 1)

theorem weightStep (a : Letter) (s : Word) :
    weight (a :: s) = flag (a.1 || a.2) + weight s := by
  rw [weight,Nat.add_comm]
  cases (a.1 || a.2) <;> rfl

theorem pauliLength (s : Word) : lengthOf true s = weight s := by
  induction s with
  | nil => rfl
  | cons a s ih => rw [lengthOf,weightStep,ih]; rfl

theorem binaryLength (s : Word) (pure : ∀ i, i < s.length → symbol s i ≠ flipY) :
    lengthOf false s = weight s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [lengthOf,weightStep,ih (fun i hi => pure (i+1) (Nat.succ_lt_succ hi))]
    have h : a ≠ flipY := pure 0 (Nat.zero_lt_succ _)
    obtain ⟨p,q⟩ := a
    cases p <;> cases q
    · rfl
    · rfl
    · rfl
    · exact False.elim (h rfl)

theorem metricLower (full : Bool) (s : Word) : weight s ≤ lengthOf full s := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons a s ih =>
    rw [lengthOf,weightStep]
    apply Nat.add_le_add _ ih
    obtain ⟨p,q⟩ := a
    cases p <;> cases q <;> cases full <;> decide

theorem siteTriangle (full : Bool) (a b : Letter) :
    siteCost full (addLetter a b) ≤ siteCost full a + siteCost full b := by
  obtain ⟨p,q⟩ := a
  obtain ⟨r,s⟩ := b
  cases full <;> cases p <;> cases q <;> cases r <;> cases s <;> decide

theorem metricTriangle (full : Bool) {r s : Word} (len : r.length = s.length) :
    lengthOf full (translate r s) ≤ lengthOf full r + lengthOf full s := by
  induction r generalizing s with
  | nil => exact Nat.zero_le _
  | cons a r ih =>
    cases s with
    | nil => exact False.elim (Nat.ne_of_gt (Nat.zero_lt_succ _) len)
    | cons b s =>
      change lengthOf full (addLetter a b :: translate r s) ≤ _
      rw [lengthOf,lengthOf,lengthOf,weave]
      exact Nat.add_le_add (siteTriangle full a b) (ih (Nat.succ.inj len))

theorem smallPair {full : Bool} {r s : Word} (len : r.length = s.length)
    (u : probe full r = true) (v : probe full s = true) :
    lengthOf full (translate r s) ≤ 2 := by
  have t := metricTriangle full len
  unfold probe at u v
  rw [of_decide_eq_true u,of_decide_eq_true v] at t
  exact t

theorem metricOrigin (full : Bool) (n : Nat) : lengthOf full (identityWord n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change siteCost full neutral + lengthOf full (identityWord n) = 0
    rw [ih]
    cases full <;> rfl

theorem metricZero {full : Bool} {s : Word} (h : lengthOf full s = 0) :
    s = identityWord s.length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [lengthOf] at h
    have z := Nat.eq_zero_of_add_eq_zero_right h
    have t := ih (Nat.eq_zero_of_add_eq_zero_left h)
    have e : a = neutral := by
      obtain ⟨p,q⟩ := a
      cases full <;> cases p <;> cases q <;>
        first | rfl | exact False.elim (Nat.ne_of_gt (Nat.zero_lt_succ _) z)
    exact (congrArg (fun x => x :: s) e).trans (congrArg (List.cons neutral) t)

theorem originEval (full : Bool) (n : Nat) (f : Word → Nat) :
    words n (fun s => pin 0 (lengthOf full s) * f s) = f (identityWord n) := by
  induction n generalizing f with
  | zero => exact Nat.one_mul _
  | succ n ih =>
    refine Eq.trans ?_ (ih (fun s => f (neutral :: s)))
    change words n (fun s => letters fun a => pin 0 (lengthOf full (a::s)) * f (a::s)) = _
    apply wordsEq
    intro s _
    have z (k i : Nat) : pin 0 (k+1+i) = 0 := by
      unfold pin
      rw [ite_eq_right (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ k)
        (Nat.le_add_right _ _)))]
    unfold letters
    dsimp only
    rw [lengthOf,lengthOf,lengthOf,lengthOf]
    cases full
    all_goals
      change pin 0 (0+_) * _ + pin 0 (0+1+_) * _ +
        (pin 0 (0+1+_) * _ + pin 0 (_+1+_) * _) = _
      rw [Nat.zero_add, z]
      try rw [z]
      rw [Nat.zero_mul, Nat.zero_mul,Nat.zero_mul,Nat.add_zero]

noncomputable def scanProbes (full : Bool) (n : Nat) (f : Word → Nat) :=
  words n (fun s => flag (probe full s) * f s)

noncomputable def headProbes (full : Bool) (f : Word → Nat) (s : Word) :=
  (f (flipX::s) + f (flipZ::s)) + flag full * f (flipY::s)

theorem firstProbe (full : Bool) (s : Word) (f : Word → Nat) :
    letters (fun a => flag (probe full (a::s)) * f (a::s)) =
    flag (probe full s) * f (neutral::s) + pin 0 (lengthOf full s) * headProbes full f s := by
  unfold letters probe headProbes
  dsimp only
  rw [lengthOf,lengthOf,lengthOf,lengthOf]
  let hit (x : Nat) := flag (decide (x = 1))
  have z (k : Nat) : hit (1+k) = pin 0 k := by
    unfold hit
    cases k with
    | zero => rfl
    | succ k =>
      rw [decide_eq_false (Nat.ne_of_gt (Nat.lt_add_of_pos_right (Nat.zero_lt_succ k)))]
      unfold pin
      rw [ite_eq_right (Nat.ne_of_gt (Nat.zero_lt_succ k))]
      rfl
  have t (k : Nat) : hit (2+k) = 0 := by
    unfold hit
    rw [decide_eq_false (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 2)
      (Nat.le_add_right _ k)))]
    rfl
  cases full
  · change hit (0+_) * _ + hit (1+_) * _ +
      (hit (1+_) * _ + hit (2+_) * _) =
      _ + _ * (_ + 0 * _)
    rw [Nat.zero_add,z,t,Nat.zero_mul,Nat.add_zero,Nat.add_zero,
      Nat.add_assoc,Nat.mul_add]
  · change hit (0+_) * _ + hit (1+_) * _ +
      (hit (1+_) * _ + hit (1+_) * _) =
      _ + _ * (_ + 1 * _)
    rw [Nat.zero_add,z,Nat.one_mul,Nat.mul_add,Nat.mul_add,Nat.add_assoc,
      Nat.add_assoc]

theorem scanNext (full : Bool) (n : Nat) (f : Word → Nat) :
    scanProbes full (n+1) f =
    scanProbes full n (fun s => f (neutral::s)) + headProbes full f (identityWord n) := by
  unfold scanProbes
  rw [← originEval full n (headProbes full f),← wordsAdd]
  exact wordsEq (n := n) fun s _ => firstProbe full s f

theorem probeMass (full : Bool) (n : Nat) :
    mass n (probe full) = (unitCost full + 1)*n := by
  have count : scanProbes full n (fun _ => 1) = (unitCost full + 1)*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [scanNext,ih,Nat.mul_succ]
      cases full <;> rfl
  unfold scanProbes at count
  rw [← count]
  exact wordsEq fun s _ => (Nat.mul_one _).symm

theorem signTail (a : Letter) (r s : Word) :
    sign (a::r) (neutral::s) = sign r s := by
  change (anti a neutral ^^ sign r s) = sign r s
  rw [antiSwap]
  exact Bool.false_xor _

theorem signHead (a p : Letter) (r : Word) :
    sign (a::r) (p::identityWord r.length) = anti a p := by
  change (anti a p ^^ sign r (identityWord r.length)) = anti a p
  rw [signSwap _ _ (identityLength _).symm,signZero,Bool.xor_false]

theorem contactHead (full : Bool) (a : Letter) (r : Word) :
    headProbes full (fun e => flag (sign (a::r) e)) (identityWord r.length) =
    unitCost full * siteCost full a := by
  unfold headProbes
  dsimp only
  rw [signHead,signHead,signHead]
  obtain ⟨x,y⟩ := a
  cases full <;> cases x <;> cases y <;> rfl

/-- Count the elementary errors that a single check sees. -/
theorem contacts (full : Bool) (r : Word) :
    scanProbes full r.length (fun e => flag (sign r e)) = unitCost full * lengthOf full r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rw [List.length_cons,scanNext,contactHead,lengthOf,Nat.mul_add,Nat.add_comm,← ih]
    apply congrArg ((unitCost full * siteCost full a) + ·)
    apply wordsEq
    intro e _
    dsimp only
    rw [signTail]

theorem unitPositive (full : Bool) : 0 < unitCost full := by cases full <;> decide

theorem pivot {full : Bool} {a : Word} (nz : 0 < lengthOf full a) :
    ∃ p : Word, p.length = a.length ∧ probe full p = true ∧ sign a p = true := by
  have pos := Nat.mul_pos (unitPositive full) nz
  rw [← contacts] at pos
  obtain ⟨p,hp,w⟩ := wordsFind (Nat.ne_of_gt pos)
  dsimp only at w
  refine ⟨p,hp,?_⟩
  cases x : probe full p <;> cases y : sign a p <;> rw [x,y] at w <;>
    first | exact ⟨rfl,rfl⟩ | exact False.elim (w rfl)

theorem selfSum (a : Word) : translate a a = identityWord a.length := by
  have t := sumZero a
  rw [swapWords _ _ (identityLength _)] at t
  exact (congrArg (translate a) t.symm).trans (cancelWord _ _ (identityLength _).symm)

theorem atMostOne {n : Nat} {C : Word → Bool}
    (unique : ∀ a b : Word, a.length = n → b.length = n → C a = true → C b = true → a = b) :
    mass n C ≤ 1 := by
  cases Nat.eq_zero_or_pos (mass n C) with
  | inl z => rw [z]; exact Nat.zero_le _
  | inr h =>
    obtain ⟨a,la,inc⟩ := wordsFind (Nat.ne_of_gt h)
    subst n
    have ca : C a = true := by
      cases x : C a with
      | true => rfl
      | false => rw [x] at inc; exact False.elim (inc rfl)
    unfold mass
    rw [← translateWords a]
    rw [show 1 =
        words a.length (fun s => pin 0 (lengthOf true s) * 1) from
        (originEval true a.length (fun _ => 1)).symm]
    apply wordsLe
    intro s ls
    cases t : C (translate a s) with
    | false => exact Nat.zero_le _
    | true =>
      have e := unique (translate a s) a (sumLength _ _) rfl t ca
      have z : s = identityWord a.length := by
        exact (cancelWord a s ls.symm).symm.trans ((congrArg (translate a) e).trans (selfSum a))
      rw [z,metricOrigin]
      exact Nat.le_refl _

/-! ## Removing low-weight degeneracy without shortening the code

The errors are restricted to a subspace P. Each independent stabilizer
selected in P of cost at most two is paired with an elementary probe p.
Intersecting P with the commuting space of p removes that stabilizer and
discards at most one binary probe or two Pauli probes.
-/

noncomputable def eligible (full : Bool) (P : Word → Bool) (s : Word) : Bool := probe full s && P s

noncomputable def cut (P : Word → Bool) (p s : Word) : Bool := P s && !(sign s p)

def Transverse (n : Nat) (D P : Word → Bool) : Prop :=
  Closed n P ∧ ∀ s : Word, s.length = n → D s = true → P s = true → s = identityWord n

theorem cutClosed {n : Nat} {P : Word → Bool} (group : Closed n P) (p : Word) :
    Closed n (cut P p) := by
  intro r s lr ls h
  obtain ⟨inc,zero⟩ := boolPair.mp h
  unfold cut
  rw [group _ _ lr ls inc,signSum _ _ _ (lr.trans ls.symm)]
  cases t : sign r p with
  | false => rw [Bool.false_xor]
  | true => rw [t] at zero; exact False.elim (Bool.false_ne_true zero)

theorem cutTransverse {n : Nat} {D P : Word → Bool} (h : Transverse n D P)
    {a p : Word} (la : a.length = n) (pa : P a = true) (hit : sign a p = true) :
    Transverse n (extend a D) (cut P p) := by
  refine ⟨cutClosed h.1 p,?_⟩
  intro s ls member ok
  obtain ⟨ps,z⟩ := boolPair.mp ok
  cases extended la ls member with
  | inl old => exact h.2 _ ls old ps
  | inr ex =>
    obtain ⟨u,lu,du,e⟩ := ex
    rw [← e,h.1 _ _ la lu pa] at ps
    rw [← e,signSum _ _ _ (la.trans lu.symm),h.2 _ lu du ps,signZero,hit] at z
    exact False.elim (Bool.false_ne_true z)

theorem cutLoss {n : Nat} {full : Bool} (P : Word → Bool) {p : Word}
    (lp : p.length = n) (test : probe full p = true) :
    mass n (eligible full P) ≤ mass n (eligible full (cut P p)) + unitCost full := by
  subst n
  have cap := contacts full p
  unfold probe at test
  rw [of_decide_eq_true test,Nat.mul_one] at cap
  rw [← cap]
  unfold mass scanProbes
  rw [← wordsAdd]
  apply wordsLe
  intro e le
  unfold eligible cut
  dsimp only
  rw [signSwap _ _ le]
  cases probe full e <;> cases P e <;> cases sign p e <;> decide

def ShortFree (n : Nat) (full : Bool) (C P : Word → Bool) : Prop :=
  ∀ s : Word, s.length = n → C s = true → P s = true →
    lengthOf full s ≤ 2 → s = identityWord n

theorem shortOrFree (n : Nat) (full : Bool) (C P : Word → Bool) :
    ShortFree n full C P ∨ ∃ a : Word, a.length = n ∧ C a = true ∧ P a = true ∧
      lengthOf full a ≤ 2 ∧ 0 < lengthOf full a := by
  let F (a : Word) := (C a && P a) && decide (lengthOf full a ≤ 2)
  cases missingCheck n F (fits (fun _ => false)) with
  | inl done =>
    left
    intro s ls cs ps lo
    have e := noSites (done _ ls (boolPair.mpr ⟨boolPair.mpr ⟨cs,ps⟩,decide_eq_true lo⟩))
    rw [ls] at e
    exact e
  | inr ex =>
    obtain ⟨a,la,inc,miss⟩ := ex
    obtain ⟨i,l⟩ := boolPair.mp inc
    obtain ⟨c,p⟩ := boolPair.mp i
    refine Or.inr ⟨a,la,c,p,of_decide_eq_true l,?_⟩
    cases Nat.eq_zero_or_pos (lengthOf full a) with
    | inr ok => exact ok
    | inl z =>
      rw [metricZero z,fitZero] at miss
      exact False.elim (Bool.false_ne_true miss.symm)

def Monitors (n t : Nat) (D : Word → Bool) (f : Nat → Word) : Prop :=
  ∀ e : Word, (∀ j, j < t → sign (f j) e = false) →
    ∀ a : Word, a.length = n → D a = true → sign a e = false

noncomputable def exposure (n : Nat) (full : Bool) (a : Word) : Nat :=
  scanProbes full n (fun e => flag (sign a e))

def account (n w : Nat) (full : Bool) (P : Word → Bool) (t : Nat) (D : Word → Bool) : Prop :=
  ∃ f, Monitors n t D f ∧
    total t (fun j => exposure n full (f j)) + 2 * mass n (probe full) ≤
    unitCost full * w * t + 2 * mass n (eligible full P)

noncomputable def put (f : Nat → Word) (t : Nat) (a : Word) (i : Nat) := if i = t then a else f i

theorem putMonitors {n t : Nat} {D : Word → Bool} {f : Nat → Word} (mon : Monitors n t D f)
    {a : Word} (la : a.length = n) : Monitors n (t+1) (extend a D) (put f t a) := by
  intro e test s ls mem
  have h : ∀ j, j < t → sign (f j) e = false := by
    intro j hj
    have r := test _ (Nat.lt_succ_of_lt hj)
    unfold put at r
    rw [ite_eq_right (Nat.ne_of_lt hj)] at r
    exact r
  cases extended la ls mem with
  | inl old => exact mon e h _ ls old
  | inr ex =>
    obtain ⟨u,lu,du,eq⟩ := ex
    have r := test _ (Nat.lt_succ_self t)
    unfold put at r
    rw [ite_eq_left rfl] at r
    rw [← eq,signSum _ _ _ (la.trans lu.symm),r,mon e h u lu du]
    rfl

theorem putExposure (t : Nat) (f : Nat → Word) (a : Word) (g : Word → Nat) :
    total (t+1) (fun j => g (put f t a j)) = total t (fun j => g (f j)) + g a := by
  change total t (fun j => g (put f t a j)) + g (put f t a t) = _
  unfold put
  rw [ite_eq_left rfl]
  apply congrArg (· + g a)
  exact totalEq fun j hj => congrArg g (ite_eq_right (Nat.ne_of_lt hj))

theorem putAccount {n w t : Nat} {full : Bool} {D P P' : Word → Bool}
    (old : account n w full P t D) {a : Word} (la : a.length = n)
    (step : unitCost full * lengthOf full a + 2 * mass n (eligible full P) ≤
      unitCost full * w + 2 * mass n (eligible full P')) :
    account n w full P' (t+1) (extend a D) := by
  obtain ⟨f,mon,lim⟩ := old
  refine ⟨put f t a,putMonitors mon la,?_⟩
  have ea : exposure n full a = unitCost full * lengthOf full a := by
    subst n
    exact contacts _ _
  rw [putExposure t f a (exposure n full),ea,Nat.mul_succ,Nat.add_right_comm]
  apply Nat.le_trans (Nat.add_le_add_right lim _)
  rw [Nat.add_assoc,Nat.add_comm (2 * _),Nat.add_assoc]
  exact Nat.add_le_add_left step _

theorem addShort {n w t : Nat} {full : Bool} {D P : Word → Bool}
    (old : account n w full P t D) (hw : 4 ≤ w) {a p : Word}
    (la : a.length = n) (low : lengthOf full a ≤ 2) (lp : p.length = n)
    (test : probe full p = true) : account n w full (cut P p) (t+1) (extend a D) := by
  apply putAccount old la
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ low)
    (Nat.mul_le_mul_left 2 (cutLoss P lp test)))
  rw [Nat.mul_add,Nat.add_comm (2 * mass _ _), ← Nat.add_assoc,Nat.mul_comm 2 (unitCost full),
    ← Nat.mul_add]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hw) _

theorem initialAccount (n w : Nat) (full : Bool) :
    account n w full (fun _ => true) 0 (fits (fun _ => false)) := by
  refine ⟨fun _ => [],?_,?_⟩
  · intro e _ a _ h
    rw [noSites h,signZero]
  · have eq : mass n (eligible full (fun _ => true)) = mass n (probe full) := by
      exact wordsEq fun s _ => congrArg flag (Bool.and_true (probe full s))
    rw [eq]
    exact Nat.le_refl _

noncomputable def Selection (n w : Nat) (full : Bool) (C : Word → Bool) (t : Nat)
    (D P : Word → Bool) : Prop :=
  SubgroupOf n C t D ∧ Transverse n D P ∧ account n w full P t D

theorem advance {n w t : Nat} {full : Bool} {C D P : Word → Bool}
    (hw : 4 ≤ w) (group : Closed n C) (cur : Selection n w full C t D P) :
    ShortFree n full C P ∨ ∃ D' P', Selection n w full C (t+1) D' P' := by
  cases shortOrFree n full C P with
  | inl done => exact Or.inl done
  | inr ex =>
    obtain ⟨a,la,ca,pa,low,nz⟩ := ex
    obtain ⟨p,lp,test,hit⟩ := pivot nz
    obtain ⟨sub,apart,bal⟩ := cur
    have new : D a = false := by
      cases h : D a with
      | false => rfl
      | true =>
        rw [apart.2 _ la h pa, metricOrigin] at nz
        exact False.elim (Nat.lt_irrefl _ nz)
    exact Or.inr ⟨extend a D,cut P p,enlarge group sub la ca new,
      cutTransverse apart la pa hit,addShort bal hw la low (lp.trans la) test⟩

theorem selectLow {n w m t : Nat} {full : Bool} {C D P : Word → Bool}
    (hw : 4 ≤ w) (group : Closed n C) (rank : mass n C = 2^m) (cur : Selection n w full C t D P) :
    ∃ r H T, Selection n w full C r H T ∧ ShortFree n full C T := by
  obtain ⟨fuel,eq⟩ := Nat.le.dest (boundedRank rank cur.1)
  induction fuel generalizing t D P with
  | zero =>
    cases advance hw group cur with
    | inl done => exact ⟨t,D,P,cur,done⟩
    | inr ex =>
      obtain ⟨D',P',after⟩ := ex
      have more := boundedRank rank after.1
      rw [← eq] at more
      exact False.elim (Nat.not_succ_le_self _ more)
  | succ fuel ih =>
    cases advance hw group cur with
    | inl done => exact ⟨t,D,P,cur,done⟩
    | inr ex =>
      obtain ⟨D',P',after⟩ := ex
      exact ih after ((Nat.succ_add t fuel).trans eq)

theorem selectTests {n w m : Nat} {full : Bool} {C G : Word → Bool}
    (hw : 4 ≤ w) (unit : C (identityWord n) = true) (group : Closed n C)
    (checks : Checks n C G) (rank : mass n C = 2^m)
    (sparse : ∀ a : Word, a.length = n → G a = true → lengthOf full a ≤ w) :
    ∃ t H P, t ≤ m ∧ Included n G H ∧ Closed n P ∧ ShortFree n full C P ∧ account n w full P t H := by
  have start : Selection n w full C 0 (fits (fun _ => false)) (fun _ => true) := by
    refine ⟨trivialSubgroup unit,⟨fun _ _ _ _ _ => rfl,?_⟩,initialAccount n w full⟩
    intro s ls inc _
    have h := noSites inc
    rw [ls] at h
    exact h
  obtain ⟨r,D,P,⟨sub,apart,acc⟩,free⟩ := selectLow hw group rank start
  obtain ⟨t,H,part,bal,rows⟩ := spanExtension rank group (G := G) checks
    (account n w full P) (fun _ _ _ old _ la ga _ =>
      putAccount old la (Nat.add_le_add_right (Nat.mul_le_mul_left _ (sparse _ la ga)) _)) sub acc
  exact ⟨t,H,P,boundedRank rank part,rows,apart.1,free,bal⟩

theorem signalRight (a r s : Word) (len : r.length = s.length) :
    sign a (translate r s) = (sign a r ^^ sign a s) := by
  induction a generalizing r s with
  | nil => rfl
  | cons p a ih =>
    cases r with
    | nil =>
      cases s with
      | nil =>
        change (anti p neutral ^^ sign a (translate [] [])) =
          ((anti p neutral ^^ sign a []) ^^ (anti p neutral ^^ sign a []))
        rw [antiSwap,ih _ _ rfl]
        cases sign a [] <;> rfl
      | cons q s => exact False.elim (Nat.ne_of_lt (Nat.zero_lt_succ _) len)
    | cons q r =>
      cases s with
      | nil => exact False.elim (Nat.ne_of_gt (Nat.zero_lt_succ _) len)
      | cons u s =>
        change (anti p (addLetter q u) ^^ sign a (translate r s)) =
          ((anti p q ^^ sign a r) ^^ (anti p u ^^ sign a s))
        rw [antiSwap,antiSum,antiSwap q p,antiSwap u p,ih _ _ (Nat.succ.inj len)]
        rw [Bool.xor_assoc, ← Bool.xor_assoc (anti p u),
          Bool.xor_comm (anti p u) (sign a _),Bool.xor_assoc (sign a _),Bool.xor_assoc]

/-- Every retained probe has a nonzero syndrome, and the syndromes are
distinct even when the code has stabilizers below its distance. -/
def Distinct (n t : Nat) (Q : Word → Bool) (f : Nat → Word) : Prop :=
  (∀ e : Word, e.length = n → Q e = true → (∀ j, j < t → sign (f j) e = false) → False) ∧
  ∀ e u : Word, e.length = n → u.length = n → Q e = true → Q u = true →
    (∀ j, j < t → sign (f j) e = sign (f j) u) → e = u

theorem distinguish {n d t : Nat} {C G P D : Word → Bool} {full : Bool} {f : Nat → Word}
    (gen : Generated n C G) (det : Detects n d C) (dist : 3 ≤ d) (rows : Included n G D)
    (group : Closed n P) (free : ShortFree n full C P) (mon : Monitors n t D f) :
    Distinct n t (eligible full P) f := by
  have zero (s : Word) (ls : s.length = n) (ps : P s = true) (lo : lengthOf full s ≤ 2)
      (test : ∀ j, j < t → sign (f j) s = false) : s = identityWord n := by
    have norm := normalFromChecks (e := s) gen
      (fun a la ga => mon _ test _ la (rows _ la ga))
    have small := Nat.le_trans (metricLower full s) lo
    exact free s ls (det s ls (Nat.lt_of_le_of_lt small dist) norm) ps lo
  constructor
  · intro s ls qs test
    obtain ⟨inc,ps⟩ := boolPair.mp qs
    have one : lengthOf full s = 1 := of_decide_eq_true inc
    have e := zero _ ls ps (Nat.le.step (Nat.le_of_eq one)) test
    rw [e,metricOrigin] at one
    exact Nat.zero_ne_one one
  · intro s u ls lu qs qu test
    obtain ⟨inc,ps⟩ := boolPair.mp qs
    obtain ⟨use,pu⟩ := boolPair.mp qu
    have len := ls.trans lu.symm
    have q := zero (translate s u) ((sumLength _ _).trans ls)
      ((group _ _ ls lu ps).trans pu) (smallPair len inc use) (by
        intro j hj
        rw [signalRight _ _ _ len,test j hj]
        cases sign (f j) u <;> rfl)
    rw [← ls, ← selfSum] at q
    exact (cancelWord s s rfl).symm.trans
      ((congrArg (translate s) q.symm).trans (cancelWord s u len))

noncomputable def response (f : Nat → Word) (e : Word) (j : Nat) := flag (sign (f j) e)

theorem onePin {i t : Nat} (hi : i < t) : total t (fun j => pin j i) = 1 := by
  refine Eq.trans ?_ (pickAt hi (fun _ => 1) 1)
  exact totalEq fun j _ => by rw [Nat.one_mul,Nat.mul_one]

theorem someResponse {f : Nat → Word} {e : Word} {t i : Nat}
    (hi : i < t) (hit : sign (f i) e = true) : 1 ≤ total t (response f e) := by
  rw [← onePin hi]
  apply totalLe
  intro j _
  unfold pin response
  cases (inferInstance : Decidable (i = j)) with
  | isTrue eq => subst j; rw [ite_eq_left rfl,hit]; exact Nat.le_refl _
  | isFalse ne => rw [ite_eq_right ne]; exact Nat.zero_le _

theorem singleResponse {f : Nat → Word} {e : Word} {t i : Nat}
    (one : total t (response f e) = 1) (hi : i < t) (hit : sign (f i) e = true)
    (j : Nat) (hj : j < t) (ne : i ≠ j) : sign (f j) e = false := by
  cases h : sign (f j) e with
  | false => rfl
  | true =>
    have two : total t (fun r => pin r i + pin r j) ≤ total t (response f e) := by
      apply totalLe
      intro r _
      unfold pin response
      cases (inferInstance : Decidable (i = r)) with
      | isTrue eq =>
        subst r
        rw [ite_eq_left rfl,ite_eq_right (Ne.symm ne),hit]
        exact Nat.le_refl _
      | isFalse neq =>
        rw [ite_eq_right neq,Nat.zero_add]
        cases (inferInstance : Decidable (j = r)) with
        | isTrue eq => subst r; rw [ite_eq_left rfl,h]; exact Nat.le_refl _
        | isFalse bad => rw [ite_eq_right bad]; exact Nat.zero_le _
    rw [totalAdd,onePin hi,onePin hj,one] at two
    exact False.elim (Nat.not_succ_le_self _ two)

noncomputable def lone (t : Nat) (Q : Word → Bool) (f : Nat → Word) (i : Nat) (e : Word) :=
  Q e && (decide (total t (response f e) = 1) && sign (f i) e)

theorem loneBound {n t : Nat} {Q : Word → Bool} {f : Nat → Word} (ok : Distinct n t Q f) :
    total t (fun i => mass n (lone t Q f i)) ≤ t := by
  apply Nat.le_trans (m := total t (fun _ => 1))
  · apply totalLe
    intro i hi
    apply atMostOne
    intro e u le lu he hu
    obtain ⟨ce,se⟩ := boolPair.mp he
    obtain ⟨cu,su⟩ := boolPair.mp hu
    obtain ⟨oe,xe⟩ := boolPair.mp se
    obtain ⟨ou,xu⟩ := boolPair.mp su
    apply ok.2 _ _ le lu ce cu
    intro j hj
    cases (inferInstance : Decidable (i = j)) with
    | isTrue eq => subst j; exact xe.trans xu.symm
    | isFalse ne =>
      exact (singleResponse (of_decide_eq_true oe) hi xe j hj ne).trans
        (singleResponse (of_decide_eq_true ou) hi xu j hj ne).symm
  · rw [totalConst,Nat.one_mul]; exact Nat.le_refl _

theorem signalPair {n t : Nat} {Q : Word → Bool} {f : Nat → Word} {full : Bool}
    (ok : Distinct n t Q f) (inc : Included n Q (probe full)) (e : Word) (le : e.length = n) :
    2 * flag (Q e) ≤ total t (fun j => flag (probe full e) * response f e j) +
      total t (fun j => flag (lone t Q f j e)) := by
  cases h : Q e with
  | false => exact Nat.zero_le _
  | true =>
    rw [inc e le h,totalMul,show flag true = 1 from rfl,Nat.one_mul,Nat.mul_one]
    cases Nat.eq_zero_or_pos (total t (response f e)) with
    | inl z =>
      apply False.elim
      apply ok.1 _ le h
      intro i hi
      cases x : sign (f i) e with
      | false => rfl
      | true =>
        have u := someResponse hi x
        rw [z] at u
        exact False.elim (Nat.not_succ_le_self _ u)
    | inr p =>
      cases Nat.eq_or_lt_of_le p with
      | inr two => exact Nat.le_trans two (Nat.le_add_right _ _)
      | inl one =>
        have eq : total t (fun j => flag (lone t Q f j e)) = total t (response f e) := by
          apply totalEq
          intro j _
          unfold lone
          rw [h,decide_eq_true one.symm]
          rfl
        rw [eq,← one]
        exact Nat.le_refl _

theorem signalCount {n t : Nat} {Q : Word → Bool} {f : Nat → Word} {full : Bool}
    (ok : Distinct n t Q f) (inc : Included n Q (probe full)) :
    2 * mass n Q ≤ total t (fun j => exposure n full (f j)) + t := by
  apply Nat.le_trans _ (Nat.add_le_add_left (loneBound ok) _)
  have both := wordsLe (signalPair ok inc)
  rw [wordsMul,wordsAdd,wordsTotal,wordsTotal] at both
  exact both

theorem settle {n w t : Nat} {full : Bool} {P : Word → Bool} {f : Nat → Word}
    (ok : Distinct n t (eligible full P) f)
    (lim : total t (fun j => exposure n full (f j)) + 2 * mass n (probe full) ≤
      unitCost full * w * t + 2 * mass n (eligible full P)) :
    2 * ((unitCost full + 1)*n) ≤ (unitCost full * w + 1)*t := by
  have inc : Included n (eligible full P) (probe full) := fun _ _ h => (boolPair.mp h).1
  have paid := Nat.le_trans lim (Nat.add_le_add_left (signalCount ok inc) (unitCost full*w*t))
  rw [Nat.add_comm (unitCost full*w*t),Nat.add_assoc,Nat.add_comm t] at paid
  rw [← probeMass,distribute,Nat.one_mul]
  exact cancelSum _ paid

/-- Count syndrome incidences. The metric distinguishes the CSS and
    Pauli cases. Low-weight degeneracy is handled before completing
    the independent checks and needs no purity assumption. -/
theorem metricRate {n d m w : Nat} {C G : Word → Bool} {full : Bool}
    (code : Stabilizer n d C G) (rank : mass n C = 2^m) (dist : 3 ≤ d) (cap : 4 ≤ w)
    (sparse : ∀ a : Word, a.length = n → G a = true → lengthOf full a ≤ w) :
    2 * ((unitCost full + 1)*n) ≤ (unitCost full * w + 1)*m := by
  obtain ⟨unit,group,_,gen,checks,det⟩ := code
  obtain ⟨t,H,P,le,inc,sub,free,⟨f,mon,lim⟩⟩ :=
    selectTests cap unit group checks rank sparse
  have ok := distinguish gen det dist inc sub free mon
  exact Nat.le_trans (settle ok lim) (Nat.mul_le_mul_left _ le)

theorem pauliRate {n d m w : Nat} {C G : Word → Bool}
    (code : Stabilizer n d C G) (rank : mass n C = 2^m) (dist : 3 ≤ d) (cap : 4 ≤ w)
    (sparse : ∀ a : Word, a.length = n → G a = true → weight a ≤ w) :
    6*n ≤ (2*w+1)*m := by
  have b := metricRate (full := true) code rank dist cap
    (fun a la ga => (pauliLength a).symm ▸ sparse a la ga)
  rw [← reassoc] at b
  exact b

/-- Pure-X and pure-Z checks suffice. X and Z may even occur on
    different sites of the same check, provided no site carries Y. -/
theorem cssRate {n d m w : Nat} {C G : Word → Bool}
    (code : Stabilizer n d C G) (rank : mass n C = 2^m) (dist : 3 ≤ d) (cap : 4 ≤ w)
    (sparse : ∀ a : Word, a.length = n → G a = true → weight a ≤ w)
    (binary : ∀ a : Word, a.length = n → G a = true → ∀ i, i < a.length → symbol a i ≠ flipY) :
    4*n ≤ (w+1)*m := by
  have b := metricRate (full := false) code rank dist cap
    (fun a la ga => (binaryLength a (binary a la ga)).symm ▸ sparse a la ga)
  rw [← reassoc,show unitCost false = 1 from rfl,Nat.one_mul] at b
  exact b

/-! ## Four-cycles of the combined check-site incidence graph -/

noncomputable def conflict (a b : Word) (i : Nat) : Bool := anti (symbol a i) (symbol b i)

theorem oneConflict {a b : Word} (len : a.length = b.length) (h : sign a b = true) :
    ∃ i, i < a.length ∧ conflict a b i = true := by
  induction a generalizing b with
  | nil => exact False.elim (Bool.false_ne_true h)
  | cons p a ih =>
    cases b with
    | nil => exact False.elim (Nat.ne_of_gt (Nat.zero_lt_succ _) len)
    | cons q b =>
      cases t : anti p q with
      | true => exact ⟨0,Nat.zero_lt_succ _,t⟩
      | false =>
        change (anti p q ^^ sign a b) = true at h
        rw [t,Bool.false_xor] at h
        obtain ⟨j,hj,both⟩ := ih (Nat.succ.inj len) h
        exact ⟨j+1,Nat.succ_lt_succ hj,both⟩

theorem twoConflicts {a b : Word} (len : a.length = b.length) (h : sign a b = false)
    {i : Nat} (hi : i < a.length) (hit : conflict a b i = true) :
    ∃ j, j < a.length ∧ i ≠ j ∧ conflict a b j = true := by
  induction a generalizing b i with
  | nil => exact False.elim (Nat.not_lt_zero i hi)
  | cons p a ih =>
    cases b with
    | nil => exact False.elim (Nat.ne_of_gt (Nat.zero_lt_succ _) len)
    | cons q b =>
      change (anti p q ^^ sign a b) = false at h
      cases i with
      | zero =>
        change anti p q = true at hit
        have rest : sign a b = true := by
          cases t : sign a b with
          | true => rfl
          | false =>
            rw [t,Bool.xor_false] at h
            exact False.elim (Bool.false_ne_true (h.symm.trans hit))
        obtain ⟨j,hj,both⟩ := oneConflict (Nat.succ.inj len) rest
        exact ⟨j+1,Nat.succ_lt_succ hj,Nat.ne_of_lt (Nat.zero_lt_succ _),both⟩
      | succ i =>
        cases t : anti p q with
        | true => exact ⟨0,Nat.zero_lt_succ _,Nat.ne_of_gt (Nat.zero_lt_succ _),t⟩
        | false =>
          rw [t,Bool.false_xor] at h
          obtain ⟨j,hj,ne,both⟩ := ih (Nat.succ.inj len) h (Nat.lt_of_succ_lt_succ hi) hit
          exact ⟨j+1,Nat.succ_lt_succ hj,fun e => ne (Nat.succ.inj e),both⟩

noncomputable def fixedSite (n : Nat) (C : Word → Bool) (i : Nat) : Bool :=
  C (spike n i flipX) || (C (spike n i flipZ) || C (spike n i flipY))

theorem fixedSiteIff {n i : Nat} {C : Word → Bool} :
    fixedSite n C i = true ↔ ∃ p : Letter, p ≠ neutral ∧ C (spike n i p) = true := by
  unfold fixedSite
  constructor
  · intro h
    cases eitherBool.mp h with
    | inl x => exact ⟨flipX,by decide,x⟩
    | inr h =>
      cases eitherBool.mp h with
      | inl z => exact ⟨flipZ,by decide,z⟩
      | inr y => exact ⟨flipY,by decide,y⟩
  · intro h
    obtain ⟨⟨x,z⟩,nz,inc⟩ := h
    cases x <;> cases z
    · exact False.elim (nz rfl)
    · exact eitherBool.mpr (Or.inr (eitherBool.mpr (Or.inl inc)))
    · exact eitherBool.mpr (Or.inl inc)
    · exact eitherBool.mpr (Or.inr (eitherBool.mpr (Or.inr inc)))

theorem detectSpike {n d i : Nat} {C G : Word → Bool}
    (gen : Generated n C G) (det : Detects n d C) (dist : 2 ≤ d) (hi : i < n)
    (free : fixedSite n C i = false) {p : Letter} (nz : p ≠ neutral) :
    ∃ a : Word, a.length = n ∧ G a = true ∧ anti (symbol a i) p = true := by
  cases missingCheck n G (fun a => !(anti (symbol a i) p)) with
  | inl miss =>
    have norm : normal n C (spike n i p) = true := by
      apply normalFromChecks gen
      intro a la ga
      have test := miss _ la ga
      dsimp only at test
      have eq := spikeSign a (la.symm ▸ hi) p
      rw [la] at eq
      rw [eq]
      cases t : anti (symbol a i) p with
      | false => rfl
      | true => rw [t] at test; exact False.elim (Bool.false_ne_true test)
    obtain ⟨ls,_,one⟩ := spikeSite hi p
    have mem := det _ ls (Nat.lt_of_le_of_lt one dist) norm
    exact False.elim (Bool.false_ne_true (free.symm.trans (fixedSiteIff.mpr ⟨p,nz,mem⟩)))
  | inr ex =>
    obtain ⟨a,la,ga,antiP⟩ := ex
    refine ⟨a,la,ga,?_⟩
    cases t : anti (symbol a i) p with
    | true => rfl
    | false => rw [t] at antiP; exact False.elim (Bool.false_ne_true antiP.symm)

theorem emptySite {n i : Nat} (hi : i < n) :
    Blank n (fits (fun _ => false)) i := by
  intro s ls hs
  apply (symbolActive _ _).mp
  cases t : touches s i with
  | false => rfl
  | true => exact False.elim (Bool.false_ne_true (fitSites.mp hs _ (ls.symm ▸ hi) t))

theorem afterSpike {n i j : Nat} (ij : i < j) (hj : j < n) (p : Letter) :
    touches (spike n i p) j = false := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    cases j with
    | zero => exact False.elim (Nat.not_lt_zero i ij)
    | succ j =>
      have lt := Nat.lt_of_succ_lt_succ hj
      cases i with
      | zero =>
        exact (symbolActive (identityWord n) j).mpr (emptySite lt _ (identityLength _) (fitZero _ _))
      | succ i => exact ih (Nat.lt_of_succ_lt_succ ij) lt

theorem fixedCount {n : Nat} {C : Word → Bool} (unit : C (identityWord n) = true)
    (group : Closed n C) {r : Nat} (hr : r ≤ n) :
    ∃ D, SubgroupOf n C (area r (fixedSite n C)) D ∧ ∀ j, r ≤ j → j < n → Blank n D j := by
  induction r with
  | zero => exact ⟨_,trivialSubgroup unit,fun _ _ lt => emptySite lt⟩
  | succ r ih =>
    obtain ⟨D,sub,rest⟩ := ih (Nat.le_of_succ_le hr)
    change ∃ H, SubgroupOf n C (area r (fixedSite n C) + flag (fixedSite n C r)) H ∧ _
    cases t : fixedSite n C r with
    | false => exact ⟨D,sub,fun j l => rest j (Nat.le_of_succ_le l)⟩
    | true =>
      obtain ⟨p,nz,inc⟩ := fixedSiteIff.mp t
      obtain ⟨la,atSite,_⟩ := spikeSite hr p
      have new : D (spike n r p) = false := by
        cases u : D (spike n r p) with
        | false => rfl
        | true => exact False.elim (nz (atSite.symm.trans (rest r (Nat.le_refl _) hr _ la u)))
      exact ⟨_,enlarge group sub la inc new,fun j l lt =>
        untouched la (afterSpike l lt p) (rest j (Nat.le_of_succ_le l) lt)⟩

theorem freeCount {n k m : Nat} {C : Word → Bool} (unit : C (identityWord n) = true)
    (group : Closed n C) (rank : mass n C = 2^m) (dim : k+m = n) :
    k ≤ area n (outside (fixedSite n C)) := by
  obtain ⟨D,sub,_⟩ := fixedCount unit group (Nat.le_refl n)
  have both : area n (fixedSite n C) + area n (outside (fixedSite n C)) = n := by
    unfold area outside
    rw [← totalAdd]
    refine Eq.trans ?_ ((totalConst n 1).trans (Nat.one_mul n))
    exact totalEq fun i _ => by cases fixedSite n C i <;> rfl
  apply cancelSum m
  rw [Nat.add_comm m k,dim]
  apply Nat.le_trans (Nat.le_of_eq both.symm)
  exact Nat.add_le_add_right (boundedRank rank sub) _

/-- Two checks anticommute locally at both corners. This implies that
    each of the four incidences is present and the two checks differ. -/
def FourCycle (n : Nat) (G : Word → Bool) (i : Nat) : Prop :=
  ∃ a b : Word, a.length = n ∧ b.length = n ∧ G a = true ∧ G b = true ∧
    a ≠ b ∧ conflict a b i = true ∧ ∃ j, j < n ∧ i ≠ j ∧ conflict a b j = true

theorem tannerCycle {n d i : Nat} {C G : Word → Bool} (code : Stabilizer n d C G)
    (dist : 2 ≤ d) (hi : i < n) (free : fixedSite n C i = false) : FourCycle n G i := by
  obtain ⟨_,_,commute,gen,rows,det⟩ := code
  obtain ⟨b,lb,gb,hb⟩ := detectSpike gen det dist hi free (by decide : flipX ≠ neutral)
  have nz : symbol b i ≠ neutral := fun eq => by
    rw [eq] at hb
    exact Bool.false_ne_true hb
  obtain ⟨a,la,ga,both⟩ := detectSpike gen det dist hi free nz
  have ne : a ≠ b := by
    intro eq
    rw [eq] at both
    generalize symbol b i = p at both
    obtain ⟨x,y⟩ := p
    cases x <;> cases y <;> exact Bool.false_ne_true both
  have ok := commute _ _ la lb (rows _ la ga) (rows _ lb gb)
  obtain ⟨j,hj,diff,t⟩ := twoConflicts (la.trans lb.symm) ok (la.symm ▸ hi) both
  exact ⟨a,b,la,lb,ga,gb,ne,both,j,la ▸ hj,diff,t⟩

/-- The combined Tanner graph has at least k sites on four-cycles.
    For CSS checks the two rows have opposite types. The statement
    does not bound the girth of either side alone. -/
theorem tannerSites {n d k m : Nat} {C G : Word → Bool} (code : Stabilizer n d C G)
    (rank : mass n C = 2^m) (dim : k+m = n) (dist : 2 ≤ d) :
    ∃ R, k ≤ area n R ∧ ∀ i, i < n → R i = true → FourCycle n G i := by
  refine ⟨outside (fixedSite n C),freeCount code.1 code.2.1 rank dim,?_⟩
  intro i hi active
  apply tannerCycle code dist hi
  unfold outside at active
  cases t : fixedSite n C i with
  | false => rfl
  | true => rw [t] at active; exact False.elim (Bool.false_ne_true active)

/-! ## Binary check weights at distance four

First exclude elementary, double and triple degeneracies, in that order.
An error removed in the first round may be lost from all three counts.
One removed in the second round is missing from at most two counts, and
one removed in the third round from just one count.
-/

def SafeThrough (n h : Nat) (C P : Word → Bool) : Prop :=
  ∀ s : Word, s.length = n → C s = true → P s = true →
    lengthOf false s ≤ h → s = identityWord n

noncomputable def units (n : Nat) (P : Word → Bool) : Nat := mass n (eligible false P)

noncomputable def volumeUsed (n t : Nat) (f : Nat → Word) : Nat :=
  total t (fun j => exposure n false (f j))

def Allowance (n w t : Nat) (D : Word → Bool) (remaining : Nat) : Prop :=
  ∃ f, Monitors n t D f ∧ (∀ j, j < t → exposure n false (f j) ≤ w) ∧
    volumeUsed n t f + 3*(2*n) ≤ w*t + remaining

theorem alternatives (n h : Nat) (C P : Word → Bool) :
    SafeThrough n h C P ∨ ∃ a : Word, a.length = n ∧ C a = true ∧ P a = true ∧
      lengthOf false a ≤ h ∧ 0 < lengthOf false a := by
  let F (a : Word) := (C a && P a) && decide (lengthOf false a ≤ h)
  cases missingCheck n F (fits (fun _ => false)) with
  | inl done =>
    left
    intro s ls cs ps lo
    have e := noSites (done _ ls (boolPair.mpr ⟨boolPair.mpr ⟨cs,ps⟩,decide_eq_true lo⟩))
    rw [ls] at e
    exact e
  | inr ex =>
    obtain ⟨a,la,inc,miss⟩ := ex
    obtain ⟨i,l⟩ := boolPair.mp inc
    obtain ⟨c,p⟩ := boolPair.mp i
    refine Or.inr ⟨a,la,c,p,of_decide_eq_true l,?_⟩
    cases Nat.eq_zero_or_pos (lengthOf false a) with
    | inr ok => exact ok
    | inl z =>
      rw [metricZero z,fitZero] at miss
      exact False.elim (Bool.false_ne_true miss.symm)

theorem binaryExposure {n : Nat} {a : Word} (la : a.length = n) :
    exposure n false a = lengthOf false a := by
  subst n
  exact (contacts false a).trans (Nat.one_mul _)

theorem moreAllowance {n w t x y : Nat} {D : Word → Bool} (funds : Allowance n w t D x)
    {a : Word} (la : a.length = n) (cost : lengthOf false a ≤ w)
    (step : lengthOf false a + x ≤ w + y) : Allowance n w (t+1) (extend a D) y := by
  obtain ⟨f,mon,cap,lim⟩ := funds
  refine ⟨put f t a,putMonitors mon la,?_,?_⟩
  · intro j hj
    unfold put
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with
    | inl he => rw [ite_eq_left he,binaryExposure la]; exact cost
    | inr hl => rw [ite_eq_right (Nat.ne_of_lt hl)]; exact cap j hl
  · unfold volumeUsed
    rw [putExposure t f a (exposure n false),binaryExposure la,Nat.mul_succ,Nat.add_right_comm]
    apply Nat.le_trans (Nat.add_le_add_right lim _)
    rw [Nat.add_assoc,Nat.add_comm x,Nat.add_assoc]
    exact Nat.add_le_add_left step _

theorem moveAllowance {n w t h v b : Nat} {P D : Word → Bool}
    (funds : Allowance n w t D (b+v*units n P)) (price : h+v ≤ w)
    {a p : Word} (la : a.length = n) (low : lengthOf false a ≤ h)
    (lp : p.length = n) (test : probe false p = true) :
    Allowance n w (t+1) (extend a D) (b+v*units n (cut P p)) := by
  apply moreAllowance funds la (Nat.le_trans low (Nat.le_trans (Nat.le_add_right h v) price))
  have loss : units n P ≤ units n (cut P p)+1 := cutLoss P lp test
  apply Nat.le_trans (Nat.add_le_add low (Nat.add_le_add_left (Nat.mul_le_mul_left v loss) b))
  rw [Nat.mul_succ,← Nat.add_assoc b, Nat.add_comm (b+_),← Nat.add_assoc]
  exact Nat.add_le_add_right price _

theorem initialAllowance (n w : Nat) : Allowance n w 0 (fits (fun _ => false))
    (0 + 3 * units n (fun _ => true)) := by
  refine ⟨fun _ => [],?_,fun i hi => False.elim (Nat.not_lt_zero i hi),?_⟩
  · intro e _ a _ h
    rw [noSites h,signZero]
  · have eq : units n (fun _ => true) = 2*n := by
      exact Eq.trans (wordsEq fun s _ => congrArg flag (Bool.and_true (probe false s)))
        (probeMass false n)
    rw [eq,Nat.zero_add]
    exact Nat.le_refl _

end QuantumBounds

namespace QuantumBounds

def Stage (n w b v : Nat) (C R : Word → Bool) (t : Nat) (D P : Word → Bool) : Prop :=
  SubgroupOf n C t D ∧ Transverse n D P ∧ Included n P R ∧
  Allowance n w t D (b+v*units n P)

theorem stageStep {n w h b v t : Nat} {C R D P : Word → Bool}
    (cap : h+v ≤ w) (group : Closed n C) (cur : Stage n w b v C R t D P) :
    SafeThrough n h C P ∨ ∃ D' P', Stage n w b v C R (t+1) D' P' := by
  cases alternatives n h C P with
  | inl ok => exact Or.inl ok
  | inr ex =>
    obtain ⟨a,la,ca,pa,low,nz⟩ := ex
    obtain ⟨p,lp,test,hit⟩ := pivot nz
    obtain ⟨sub,apart,inc,bal⟩ := cur
    have new : D a = false := by
      cases z : D a with
      | false => rfl
      | true =>
        rw [apart.2 _ la z pa,metricOrigin] at nz
        exact False.elim (Nat.lt_irrefl _ nz)
    exact Or.inr ⟨extend a D,cut P p,enlarge group sub la ca new,
      cutTransverse apart la pa hit,fun s ls pass => inc _ ls (boolPair.mp pass).1,
      moveAllowance bal cap la low (lp.trans la) test⟩

theorem runStage {n w m h b v t : Nat} {C R D P : Word → Bool}
    (cap : h+v ≤ w) (group : Closed n C) (rank : mass n C = 2^m) (cur : Stage n w b v C R t D P) :
    ∃ r H T, Stage n w b v C R r H T ∧ SafeThrough n h C T := by
  obtain ⟨fuel,eq⟩ := Nat.le.dest (boundedRank rank cur.1)
  induction fuel generalizing t D P with
  | zero =>
    cases stageStep cap group cur with
    | inl ok => exact ⟨t,D,P,cur,ok⟩
    | inr ex =>
      obtain ⟨D',P',after⟩ := ex
      have more := boundedRank rank after.1
      rw [← eq] at more
      exact False.elim (Nat.not_succ_le_self _ more)
  | succ fuel ih =>
    cases stageStep cap group cur with
    | inl ok => exact ⟨t,D,P,cur,ok⟩
    | inr ex =>
      obtain ⟨D',P',after⟩ := ex
      exact ih after ((Nat.succ_add t fuel).trans eq)

theorem nextStage {n w b v t : Nat} {C R D P : Word → Bool}
    (cur : Stage n w b (v+1) C R t D P) : Stage n w (b+units n P) v C P t D P := by
  obtain ⟨sub,apart,_,funds⟩ := cur
  refine ⟨sub,apart,fun _ _ h => h,?_⟩
  rw [Nat.add_assoc,Nat.add_comm (units n P),← Nat.succ_mul]
  exact funds

def Screened (n : Nat) (C A B E : Word → Bool) : Prop :=
  Closed n B ∧ Closed n E ∧ Included n E B ∧ Included n B A ∧
  SafeThrough n 1 C A ∧ SafeThrough n 2 C B ∧ SafeThrough n 3 C E

theorem startStage (n w : Nat) {C : Word → Bool} (unit : C (identityWord n) = true) :
    Stage n w 0 3 C (fun _ => true) 0 (fits (fun _ => false)) (fun _ => true) := by
  refine ⟨trivialSubgroup unit,⟨fun _ _ _ _ _ => rfl,?_⟩,
    fun _ _ _ => rfl,initialAllowance n w⟩
  intro s ls inc _
  have h := noSites inc
  rw [ls] at h
  exact h

/-- Exclude one-bit stabilizers first. The next stages use any
    consecutive radii h and h+1 permitted by the row weight. -/
theorem threeStages {n w m h : Nat} {C G : Word → Bool}
    (mid : 2 ≤ h) (cap : h+2 ≤ w)
    (unit : C (identityWord n) = true) (group : Closed n C) (checks : Checks n C G)
    (rank : mass n C = 2^m)
    (sparse : ∀ a : Word, a.length = n → G a = true → lengthOf false a ≤ w) :
    ∃ A B E t H, Screened n C A B E ∧ t ≤ m ∧ Included n G H ∧
      Allowance n w t H (units n A + units n B + units n E) ∧
      SafeThrough n h C B ∧ SafeThrough n (h+1) C E ∧
      ∃ j J, Stage n w (0+units n A) 2 C A j J B := by
  obtain ⟨_,_,A,one,sa⟩ := runStage (h := 1)
    (Nat.le_trans (Nat.add_le_add_right mid 2) cap) group rank (startStage n w unit)
  obtain ⟨_,_,B,two,sb⟩ := runStage (h := h) cap group rank (nextStage one)
  obtain ⟨r,D,E,three,se⟩ := runStage (h := h+1) cap group rank (nextStage two)
  have init := three.2.2.2
  rw [Nat.zero_add,Nat.one_mul] at init
  let z := units n A + units n B + units n E
  obtain ⟨t,H,done⟩ := spanExtension rank group (G := G) checks
    (fun j T => Allowance n w j T z) (fun _ _ _ old _ la ga _ =>
      moreAllowance old la (sparse _ la ga) (Nat.add_le_add_right (sparse _ la ga) _))
    three.1 init
  exact ⟨A,B,E,t,H,⟨two.2.1.1,three.2.1.1,three.2.2.1,two.2.2.1,sa,
    fun _ l q m z => sb _ l q m (Nat.le_trans z mid),
    fun _ l q m z => se _ l q m (Nat.le_trans z (Nat.succ_le_succ mid))⟩,
    boundedRank rank done.1,done.2.2,done.2.1,sb,se,_,_,two⟩

noncomputable def oddBits : Word → Bool
  | [] => false
  | p :: r => (p.1 ^^ p.2) ^^ oddBits r

theorem evenOrigin (n : Nat) : oddBits (identityWord n) = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (false ^^ oddBits (identityWord n)) = false
    rw [ih]
    rfl

theorem oddProbe {e : Word} (h : probe false e = true) : oddBits e = true := by
  have one : lengthOf false e = 1 := of_decide_eq_true h
  clear h
  induction e with
  | nil => exact False.elim (Nat.zero_ne_one one)
  | cons a r ih =>
    rw [lengthOf] at one
    rw [oddBits]
    obtain ⟨p,q⟩ := a
    have tail (u : 1 + lengthOf false r = 1) : oddBits r = false := by
      have z := sumCancel 1 (c := 0) u
      rw [metricZero z,evenOrigin]
    cases p <;> cases q
    · change 0 + lengthOf false r = 1 at one
      rw [Nat.zero_add] at one
      rw [ih one]
      rfl
    · rw [tail one]; rfl
    · rw [tail one]; rfl
    · exact False.elim (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 2)
        (Nat.le_add_right 2 _)) one)

theorem oddBitsSum {a b : Word} (len : a.length = b.length) :
    oddBits (translate a b) = (oddBits a ^^ oddBits b) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons b s => exact False.elim (Nat.ne_of_lt (Nat.zero_lt_succ _) len)
  | cons a r ih =>
    cases b with
    | nil => exact False.elim (Nat.ne_of_gt (Nat.zero_lt_succ _) len)
    | cons b s =>
      change (((a.1 ^^ b.1) ^^ (a.2 ^^ b.2)) ^^ oddBits (translate r s)) =
        (((a.1 ^^ a.2) ^^ oddBits r) ^^ ((b.1 ^^ b.2) ^^ oddBits s))
      rw [ih (Nat.succ.inj len)]
      have shuffle (i j k l : Bool) : ((i ^^ j) ^^ (k ^^ l)) = ((i ^^ k) ^^ (j ^^ l)) := by
        cases i <;> cases j <;> cases k <;> cases l <;> rfl
      rw [shuffle a.1,shuffle (a.1 ^^ a.2)]

def NoTriple (n t : Nat) (Q : Word → Bool) (f : Nat → Word) : Prop :=
  ∀ a b e : Word, a.length = n → b.length = n → e.length = n →
    Q a = true → Q b = true → Q e = true →
    (∀ j, j < t → (sign (f j) a ^^ sign (f j) b) = sign (f j) e) → False

theorem noThree {n d t : Nat} {C G P D : Word → Bool} {f : Nat → Word}
    (gen : Generated n C G) (det : Detects n d C) (dist : 4 ≤ d) (rows : Included n G D)
    (group : Closed n P) (free : SafeThrough n 3 C P) (mon : Monitors n t D f) :
    NoTriple n t (eligible false P) f := by
  intro a b e la lb le qa qb qe relation
  obtain ⟨ha,pa⟩ := boolPair.mp qa
  obtain ⟨hb,pb⟩ := boolPair.mp qb
  obtain ⟨he,pe⟩ := boolPair.mp qe
  have lab := la.trans lb.symm
  have lu := (sumLength a b).trans la
  have lue := lu.trans le.symm
  let s := translate (translate a b) e
  have ls : s.length = n := (sumLength _ _).trans lu
  have ps : P s = true := (group _ _ lu le ((group _ _ la lb pa).trans pb)).trans pe
  have three : lengthOf false s ≤ 3 := Nat.le_trans (metricTriangle false lue)
    (Nat.add_le_add (smallPair lab ha hb) (Nat.le_of_eq (of_decide_eq_true he)))
  have norm : normal n C s = true := by
    apply normalFromChecks gen
    intro x lx gx
    apply mon s _ x lx (rows x lx gx)
    intro j hj
    unfold s
    rw [signalRight _ _ _ lue,signalRight _ _ _ lab,relation _ hj]
    cases sign (f j) e <;> rfl
  have inc := det _ ls (Nat.lt_of_le_of_lt (Nat.le_trans (metricLower _ _) three) dist) norm
  have odd : oddBits s = true := by
    unfold s
    rw [oddBitsSum lue, oddBitsSum lab,oddProbe ha,oddProbe hb,oddProbe he]
    rfl
  rw [free s ls inc ps three,evenOrigin] at odd
  exact Bool.false_ne_true odd

theorem singleIndex {t : Nat} {f : Nat → Word} {e : Word} (h : total t (response f e) = 1) :
    ∃ i, i < t ∧ sign (f i) e = true := by
  induction t with
  | zero => exact False.elim (Nat.zero_ne_one h)
  | succ t ih =>
    change total t (response f e) + flag (sign (f t) e) = 1 at h
    cases hit : sign (f t) e with
    | true => exact ⟨t,Nat.lt_succ_self _,hit⟩
    | false =>
      rw [hit] at h
      obtain ⟨i,hi,u⟩ := ih h
      exact ⟨i,Nat.lt_succ_of_lt hi,u⟩

theorem doubleIndex {t : Nat} {f : Nat → Word} {e : Word} (h : total t (response f e) = 2) :
    ∃ i j, i < t ∧ j < t ∧ i ≠ j ∧ sign (f i) e = true ∧ sign (f j) e = true ∧
      ∀ r, r < t → i ≠ r → j ≠ r → sign (f r) e = false := by
  induction t with
  | zero => exact False.elim (Nat.ne_of_lt (by decide : 0 < 2) h)
  | succ t ih =>
    change total t (response f e) + flag (sign (f t) e) = 2 at h
    cases hit : sign (f t) e with
    | true =>
      rw [hit] at h
      have one : total t (response f e) = 1 := Nat.succ.inj h
      obtain ⟨i,hi,u⟩ := singleIndex one
      refine ⟨i,t,Nat.lt_succ_of_lt hi,Nat.lt_succ_self _,Nat.ne_of_lt hi,u,hit,?_⟩
      intro r hr ir tr
      exact singleResponse one hi u r
        (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hr) (Ne.symm tr)) ir
    | false =>
      rw [hit] at h
      obtain ⟨i,j,hi,hj,ne,u,v,rest⟩ := ih h
      refine ⟨i,j,Nat.lt_succ_of_lt hi,Nat.lt_succ_of_lt hj,ne,u,v,?_⟩
      intro r hr ir jr
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with
      | inl eq => rw [eq]; exact hit
      | inr lt => exact rest r lt ir jr

noncomputable def marked (n t : Nat) (Q : Word → Bool) (f : Nat → Word) (i : Nat) : Nat :=
  mass n (lone t Q f i)

theorem markedProbe {n t i : Nat} {f : Nat → Word} {Q : Word → Bool}
    (used : 0 < marked n t Q f i) :
    ∃ x : Word, x.length = n ∧ Q x = true ∧ total t (response f x) = 1 ∧ sign (f i) x = true := by
  obtain ⟨x,lx,inc⟩ := wordsFind (Nat.ne_of_gt used)
  have tru : lone t Q f i x = true := by
    cases h : lone t Q f i x with
    | true => rfl
    | false => rw [h] at inc; exact False.elim (inc rfl)
  obtain ⟨q,rest⟩ := boolPair.mp tru
  obtain ⟨one,hit⟩ := boolPair.mp rest
  exact ⟨x,lx,q,of_decide_eq_true one,hit⟩

/-- A column with two hits cannot join two rows carrying unit columns.
    Such a triple would have zero sum. -/
theorem unmarkedEnd {n t : Nat} {f : Nat → Word} {Q : Word → Bool}
    (safe : NoTriple n t Q f) {e : Word} (le : e.length = n) (qe : Q e = true)
    (two : total t (response f e) = 2) :
    ∃ i, i < t ∧ sign (f i) e = true ∧ marked n t Q f i = 0 := by
  obtain ⟨i,j,hi,hj,ne,x,y,rest⟩ := doubleIndex two
  cases Nat.eq_zero_or_pos (marked n t Q f i) with
  | inl z => exact ⟨i,hi,x,z⟩
  | inr u =>
    cases Nat.eq_zero_or_pos (marked n t Q f j) with
    | inl z => exact ⟨j,hj,y,z⟩
    | inr v =>
      obtain ⟨a,la,qa,oa,ra⟩ := markedProbe u
      obtain ⟨b,lb,qb,ob,rb⟩ := markedProbe v
      apply False.elim
      apply safe _ _ _ la lb le qa qb qe
      intro r hr
      cases (inferInstance : Decidable (i = r)) with
      | isTrue eq =>
        subst r
        rw [singleResponse ob hj rb _ hi (Ne.symm ne),ra,x]
        rfl
      | isFalse ir =>
        rw [singleResponse oa hi ra _ hr ir]
        cases (inferInstance : Decidable (j = r)) with
        | isTrue eq => subst r; rw [rb,y]; rfl
        | isFalse jr => rw [singleResponse ob hj rb _ hr jr,rest _ hr ir jr]; rfl

/-! A row with a singleton gives its allowance to that singleton.
A row without one gives one unit for each incident elementary error. -/

noncomputable def credit (n t w : Nat) (Q : Word → Bool) (f : Nat → Word) (e : Word) (i : Nat) : Nat :=
  if marked n t Q f i = 0 then flag (probe false e) * response f e i
  else w * flag (lone t Q f i e)

theorem rowCredit {n t w : Nat} {Q : Word → Bool} {f : Nat → Word}
    (cap : ∀ i, i < t → exposure n false (f i) ≤ w)
    (ok : Distinct n t Q f) {i : Nat} (hi : i < t) :
    words n (fun e => credit n t w Q f e i) ≤ w := by
  cases Nat.eq_zero_or_pos (marked n t Q f i) with
  | inl z =>
    have eq : words n (fun e => credit n t w Q f e i) = exposure n false (f i) := by
      apply wordsEq
      intro e _
      unfold credit
      rw [ite_eq_left z]
      rfl
    rw [eq]
    exact cap i hi
  | inr pos =>
    have eq : words n (fun e => credit n t w Q f e i) = w * marked n t Q f i := by
      unfold marked mass
      rw [← wordsMul]
      apply wordsEq
      intro e _
      unfold credit
      rw [ite_eq_right (Nat.ne_of_gt pos)]
    have unique : marked n t Q f i ≤ 1 := by
      apply atMostOne
      intro e u le lu he hu
      obtain ⟨ce,se⟩ := boolPair.mp he
      obtain ⟨cu,su⟩ := boolPair.mp hu
      obtain ⟨oe,xe⟩ := boolPair.mp se
      obtain ⟨ou,xu⟩ := boolPair.mp su
      apply ok.2 _ _ le lu ce cu
      intro j hj
      cases (inferInstance : Decidable (i = j)) with
      | isTrue eij => subst j; exact xe.trans xu.symm
      | isFalse ne =>
        exact (singleResponse (of_decide_eq_true oe) hi xe j hj ne).trans
          (singleResponse (of_decide_eq_true ou) hi xu j hj ne).symm
    rw [eq,Nat.le_antisymm unique pos,Nat.mul_one]
    exact Nat.le_refl _

theorem creditBound {n t w : Nat} {Q : Word → Bool} {f : Nat → Word}
    (cap : ∀ i, i < t → exposure n false (f i) ≤ w) (ok : Distinct n t Q f) :
    words n (fun e => total t (credit n t w Q f e)) ≤ w*t := by
  rw [wordsTotal, ← totalConst]
  exact totalLe fun _ hi => rowCredit cap ok hi

theorem atIndex {t i : Nat} (f : Nat → Nat) (hi : i < t) : f i ≤ total t f := by
  induction t with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ t ih =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl eq => subst i; exact Nat.le_add_left _ _
    | inr lt => exact Nat.le_trans (ih lt) (Nat.le_add_right _ _)

theorem unmarkedCredit {n t : Nat} (w : Nat) {Q : Word → Bool} {f : Nat → Word}
    {e : Word} (p : probe false e = true)
    (hit : ∃ i, i < t ∧ sign (f i) e = true ∧ marked n t Q f i = 0) :
    1 ≤ total t (credit n t w Q f e) := by
  obtain ⟨i,hi,x,z⟩ := hit
  apply Nat.le_trans _ (atIndex _ hi)
  unfold credit response
  rw [ite_eq_left z,p,x]
  exact Nat.le_refl _

theorem singletonCredit {n t : Nat} (w : Nat) {Q : Word → Bool} {f : Nat → Word}
    {e : Word} (le : e.length = n) (q : Q e = true) (one : total t (response f e) = 1) :
    w ≤ total t (credit n t w Q f e) := by
  obtain ⟨i,hi,x⟩ := singleIndex one
  have seen : lone t Q f i e = true :=
    boolPair.mpr ⟨q,boolPair.mpr ⟨decide_eq_true one,x⟩⟩
  have nz : marked n t Q f i ≠ 0 := by
    intro z
    have r := wordsVanish z _ le
    rw [seen] at r
    exact Nat.zero_ne_one r.symm
  apply Nat.le_trans _ (atIndex _ hi)
  unfold credit
  rw [ite_eq_right nz,seen,show flag true = 1 from rfl,Nat.mul_one]
  exact Nat.le_refl _

def LayersOfTests (n t : Nat) (A B E : Word → Bool) (f : Nat → Word) : Prop :=
  Included n E B ∧ Included n B A ∧
  (∀ e : Word, e.length = n → eligible false A e = true → 1 ≤ total t (response f e)) ∧
  Distinct n t (eligible false B) f ∧ NoTriple n t (eligible false E) f

theorem testLayers {n d t : Nat} {C G A B E D : Word → Bool} {f : Nat → Word}
    (gen : Generated n C G) (det : Detects n d C) (dist : 4 ≤ d) (rows : Included n G D)
    (screen : Screened n C A B E) (mon : Monitors n t D f) : LayersOfTests n t A B E f := by
  obtain ⟨cb,ce,eb,ba,one,two,three⟩ := screen
  refine ⟨eb,ba,?_,distinguish gen det (Nat.le_of_succ_le dist) rows cb two mon,
    noThree gen det dist rows ce three mon⟩
  intro e le q
  obtain ⟨p,s⟩ := boolPair.mp q
  cases Nat.eq_zero_or_pos (total t (response f e)) with
  | inr ok => exact ok
  | inl z =>
    have norm : normal n C e = true := by
      apply normalFromChecks gen
      intro a la ga
      apply mon e _ a la (rows _ la ga)
      intro i hi
      cases h : sign (f i) e with
      | false => rfl
      | true =>
        have u := someResponse hi h
        rw [z] at u
        exact False.elim (Nat.not_succ_le_self _ u)
    have cost : lengthOf false e = 1 := of_decide_eq_true p
    have low := Nat.le_trans (metricLower false e) (Nat.le_of_eq cost)
    have inc := det _ le (Nat.lt_of_le_of_lt low (Nat.le_trans (by decide : 2 ≤ 4) dist)) norm
    rw [one e le inc s (Nat.le_of_eq cost),metricOrigin] at cost
    exact False.elim (Nat.zero_ne_one cost)

theorem shrinkDistinct {n t : Nat} {B E : Word → Bool} {f : Nat → Word}
    (eb : Included n E B) (ok : Distinct n t (eligible false B) f) :
    Distinct n t (eligible false E) f := by
  have sub : Included n (eligible false E) (eligible false B) :=
    fun e le q => boolPair.mpr ⟨(boolPair.mp q).1,eb e le (boolPair.mp q).2⟩
  exact ⟨fun e le he => ok.1 _ le (sub _ le he),fun e u le lu he hu =>
    ok.2 _ _ le lu (sub _ le he) (sub _ lu hu)⟩

theorem shortCredit {n t : Nat} (w : Nat) {B E : Word → Bool} {f : Nat → Word}
    (eb : Included n E B) (ok : Distinct n t (eligible false B) f)
    {e : Word} (le : e.length = n) (p : probe false e = true)
    (be : B e = true) (ne : E e = false) (one : total t (response f e) = 1) :
    1 ≤ total t (credit n t w (eligible false E) f e) := by
  obtain ⟨i,hi,x⟩ := singleIndex one
  apply unmarkedCredit _ p
  refine ⟨i,hi,x,?_⟩
  cases Nat.eq_zero_or_pos (marked n t (eligible false E) f i) with
  | inl z => exact z
  | inr pos =>
    obtain ⟨a,la,inc,oa,xa⟩ := markedProbe pos
    obtain ⟨q,ea⟩ := boolPair.mp inc
    have eq := ok.2 e a le la (boolPair.mpr ⟨p,be⟩) (boolPair.mpr ⟨q,eb _ la ea⟩) (by
      intro j hj
      cases (inferInstance : Decidable (i = j)) with
      | isTrue ij => subst j; exact x.trans xa.symm
      | isFalse ij =>
        exact (singleResponse one hi x j hj ij).trans (singleResponse oa hi xa j hj ij).symm)
    rw [eq,ea] at ne
    exact False.elim (Bool.false_ne_true ne.symm)

noncomputable def loss (P : Word → Bool) (e : Word) : Nat := flag (probe false e && !(P e))

noncomputable def losses (A B E : Word → Bool) (e : Word) := loss A e + loss B e + loss E e

theorem lossMass (n : Nat) (P : Word → Bool) : words n (loss P) + units n P = 2*n := by
  apply Eq.trans _ (probeMass false n)
  unfold units mass
  rw [← wordsAdd]
  apply wordsEq
  intro e _
  unfold loss eligible
  cases probe false e <;> cases P e <;> rfl

theorem lossTotal (n : Nat) (A B E : Word → Bool) :
    words n (losses A B E) + (units n A + units n B + units n E) = 3*(2*n) := by
  unfold losses
  rw [wordsAdd,wordsAdd,weave,weave (words n (loss A)),lossMass,lossMass,lossMass]
  rw [Nat.add_assoc,thrice]

theorem tripleBudget {u h : Nat} (hu : 1 ≤ u) (hh : 3 ≤ h) (r : Nat) :
    2*u+1 ≤ u*h+r := by
  apply Nat.le_trans _ (Nat.le_add_right _ _)
  apply Nat.le_trans _ (Nat.mul_le_mul_left u hh)
  rw [Nat.mul_succ,Nat.mul_comm u 2]
  exact Nat.add_le_add_left hu _

theorem pairBudget {u h r : Nat} (hh : 2 ≤ h) (pos : 1 ≤ r) :
    2*u+1 ≤ u*h+r := by
  rw [Nat.mul_comm 2 u]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hh) pos

theorem singleBudget {u h r : Nat} (hh : 1 ≤ h) (pos : u+1 ≤ r) :
    2*u+1 ≤ u*h+r := by
  rw [twice,Nat.add_assoc]
  have pay := Nat.mul_le_mul_left u hh
  rw [Nat.mul_one] at pay
  exact Nat.add_le_add pay pos

theorem paidProbe {n t u : Nat} {f : Nat → Word} {A B E : Word → Bool}
    (hu : 1 ≤ u) (ok : LayersOfTests n t A B E f)
    {e : Word} (le : e.length = n) (p : probe false e = true) :
    2*u+1 ≤ u*(total t (response f e) + losses A B E e) +
      total t (credit n t (u+1) (eligible false E) f e) := by
  obtain ⟨eb,ba,nz,diff,safe⟩ := ok
  cases a : A e with
  | false =>
    have b : B e = false := by
      cases b : B e with
      | false => rfl
      | true => exact False.elim (Bool.false_ne_true (a.symm.trans (ba e le b)))
    have c : E e = false := by
      cases c : E e with
      | false => rfl
      | true => exact False.elim (Bool.false_ne_true (b.symm.trans (eb e le c)))
    unfold losses loss
    rw [p,a,b,c]
    exact tripleBudget hu (Nat.le_add_left _ _) _
  | true =>
    have pos := nz e le (boolPair.mpr ⟨p,a⟩)
    cases b : B e with
    | false =>
      have c : E e = false := by
        cases c : E e with
        | false => rfl
        | true => exact False.elim (Bool.false_ne_true (b.symm.trans (eb e le c)))
      unfold losses loss
      rw [p,a,b,c]
      exact tripleBudget hu (Nat.add_le_add_right pos 2) _
    | true =>
      cases c : E e with
      | false =>
        unfold losses loss
        rw [p,a,b,c]
        cases Nat.eq_or_lt_of_le pos with
        | inl one => exact pairBudget (Nat.succ_le_succ pos) (shortCredit _ eb diff le p b c one.symm)
        | inr high => exact tripleBudget hu (Nat.succ_le_succ high) _
      | true =>
        have qe : eligible false E e = true := boolPair.mpr ⟨p,c⟩
        unfold losses loss
        rw [p,a,b,c]
        cases Nat.eq_or_lt_of_le pos with
        | inl one => exact singleBudget pos (singletonCredit _ le qe one.symm)
        | inr high =>
          cases Nat.eq_or_lt_of_le high with
          | inl two => exact pairBudget high (unmarkedCredit _ p (unmarkedEnd safe le qe two.symm))
          | inr large => exact tripleBudget hu large _

noncomputable def outlay (t : Nat) (f : Nat → Word) (A B E : Word → Bool) (e : Word) : Nat :=
  total t (fun j => flag (probe false e) * response f e j) + losses A B E e

theorem probePayment {n t u : Nat} {f : Nat → Word} {A B E : Word → Bool}
    (hu : 1 ≤ u) (ok : LayersOfTests n t A B E f) (e : Word) (le : e.length = n) :
    (2*u+1) * flag (probe false e) ≤ u * outlay t f A B E e +
      total t (credit n t (u+1) (eligible false E) f e) := by
  cases p : probe false e with
  | false => rw [show flag false = 0 from rfl, Nat.mul_zero]; exact Nat.zero_le _
  | true =>
    unfold outlay
    rw [p,show flag true = 1 from rfl,totalMul,Nat.one_mul,Nat.mul_one]
    exact paidProbe hu ok le p

theorem outlayBound {n t w : Nat} {f : Nat → Word} {A B E : Word → Bool}
    (funds : volumeUsed n t f + 3*(2*n) ≤ w*t + (units n A + units n B + units n E)) :
    words n (outlay t f A B E) ≤ w*t := by
  unfold outlay
  rw [wordsAdd,wordsTotal]
  change volumeUsed n t f + words n (losses A B E) ≤ _
  apply cancelSum (units n A+units n B+units n E)
  rw [Nat.add_comm (units n A+units n B+units n E),Nat.add_assoc,lossTotal,
    Nat.add_comm (units n A+units n B+units n E)]
  exact funds

theorem balanceFour {n t u : Nat} {f : Nat → Word} {A B E : Word → Bool}
    (hu : 1 ≤ u) (ok : LayersOfTests n t A B E f)
    (cap : ∀ i, i < t → exposure n false (f i) ≤ u+1)
    (funds : volumeUsed n t f + 3*(2*n) ≤ (u+1)*t + (units n A + units n B + units n E)) :
    (2*u+1)*(2*n) ≤ (u+1)*((u+1)*t) := by
  have pay := wordsLe (probePayment hu ok)
  rw [wordsMul,wordsAdd,wordsMul] at pay
  have price := Nat.le_trans pay (Nat.add_le_add (Nat.mul_le_mul_left u (outlayBound funds))
    (creditBound cap (shrinkDistinct ok.1 ok.2.2.2.1)))
  rw [Nat.succ_mul u]
  rw [show words n (fun e => flag (probe false e)) = 2*n from probeMass false n] at price
  exact price

/-- At distance at least four, tests of weight two cannot simultaneously
    use two rows that already support singleton tests. Degenerate triples
    are accounted for by the three stages of the construction. -/
theorem binaryFour {n d m w : Nat} {C G : Word → Bool}
    (code : Stabilizer n d C G) (rank : mass n C = 2^m) (dist : 4 ≤ d) (cap : 4 ≤ w)
    (sparse : ∀ a : Word, a.length = n → G a = true → lengthOf false a ≤ w) :
    (2*w-1)*(2*n) ≤ w*(w*m) := by
  obtain ⟨unit,group,_,gen,checks,det⟩ := code
  obtain ⟨A,B,E,t,H,screen,le,inc,⟨f,mon,rows,funds⟩,_⟩ :=
    threeStages (Nat.le_refl 2) cap unit group checks rank sparse
  have ok := testLayers gen det dist inc screen mon
  cases w with
  | zero => exact False.elim (Nat.not_le_of_lt (by decide : 0 < 4) cap)
  | succ u =>
    have hu : 1 ≤ u := Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_of_succ_le_succ cap)
    have val := balanceFour hu ok rows funds
    have eq : 2*(u+1)-1 = 2*u+1 := by rw [Nat.mul_succ]; exact dropLast (2*u+1) 1
    rw [eq]
    exact Nat.le_trans val (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le))

theorem cssFour {n d m w : Nat} {C G : Word → Bool}
    (code : Stabilizer n d C G) (rank : mass n C = 2^m) (dist : 4 ≤ d) (cap : 4 ≤ w)
    (sparse : ∀ a : Word, a.length = n → G a = true → weight a ≤ w)
    (binary : ∀ a : Word, a.length = n → G a = true → ∀ i, i < a.length → symbol a i ≠ flipY) :
    (2*w-1)*(2*n) ≤ w*(w*m) :=
  binaryFour code rank dist cap
    (fun a la ga => (binaryLength a (binary a la ga)).symm ▸ sparse a la ga)

/-- Weight four forces n >= 8 k in the binary setting from distance four
    onward, irrespective of the geometric layout or column weights. -/
theorem weightFourRate {n k d m : Nat} {C G : Word → Bool}
    (code : Stabilizer n d C G) (rank : mass n C = 2^m) (dim : k+m = n) (dist : 4 ≤ d)
    (sparse : ∀ a : Word, a.length = n → G a = true → weight a ≤ 4)
    (binary : ∀ a : Word, a.length = n → G a = true → ∀ i, i < a.length → symbol a i ≠ flipY) :
    8*k ≤ n := by
  have h := cssFour code rank dist (by decide : 4 ≤ 4) sparse binary
  rw [← reassoc,← reassoc] at h
  have step : 7*n ≤ 8*m := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [← reassoc,← reassoc]
    exact h
  apply cancelSum (7*n)
  have both := Nat.add_le_add_right step (8*k)
  rw [← Nat.mul_add,Nat.add_comm m k,dim] at both
  rw [Nat.succ_mul 7 n] at both
  exact both

/-! ## Exact lower certificates by two balls of errors -/

theorem letterUnit (a : Letter) : addLetter a neutral = a := by
  obtain ⟨x,y⟩ := a
  cases x <;> cases y <;> rfl

theorem splitBall (e : Word) (r s : Nat) (w : weight e ≤ r+s) :
    ∃ x y : Word, x.length = e.length ∧ y.length = e.length ∧
      weight x ≤ r ∧ weight y ≤ s ∧ translate x y = e := by
  induction e generalizing r with
  | nil => exact ⟨[],[],rfl,rfl,Nat.zero_le _,Nat.zero_le _,rfl⟩
  | cons a e ih =>
    cases r with
    | zero =>
      rw [Nat.zero_add] at w
      exact ⟨_,_,identityLength _,rfl,
        Nat.le_of_eq ((pauliLength _).symm.trans (metricOrigin true _)),w,sumZero _⟩
    | succ r =>
      rw [weight,Nat.succ_add] at w
      have lift (t : Nat) (u : weight e ≤ t+s)
          (q : ∀ x : Word, weight x ≤ t → weight (a :: x) ≤ r+1) :
          ∃ x y : Word, x.length = (a::e).length ∧ y.length = (a::e).length ∧
            weight x ≤ r+1 ∧ weight y ≤ s ∧ translate x y = a :: e := by
        obtain ⟨x,y,lx,ly,wx,wy,v⟩ := ih _ u
        refine ⟨a :: x,neutral :: y,congrArg Nat.succ lx,congrArg Nat.succ ly,q x wx,wy,?_⟩
        change addLetter a neutral :: translate x y = _
        rw [letterUnit,v]
      cases tag : a.1 || a.2 with
      | false =>
        rw [tag] at w
        rw [← Nat.succ_add] at w
        exact lift (r+1) w (by intro x h; rw [weight,tag]; exact h)
      | true =>
        rw [tag] at w
        exact lift r (Nat.le_of_succ_le_succ w) (by
          intro x h
          rw [weight,tag]
          exact Nat.succ_le_succ h)

def BallTest (n r s : Nat) (C G : Word → Bool) : Prop :=
  ∀ x y : Word, x.length = n → y.length = n → weight x ≤ r → weight y ≤ s →
    (∀ a : Word, a.length = n → G a = true → sign a x = sign a y) →
    C (translate x y) = true

/-- Different representatives of a stabilizer coset are allowed to collide.
    The two radii may differ by any amount and zero is included. -/
theorem ballCriterion {n r s : Nat} {C G : Word → Bool}
    (gen : Generated n C G) (inc : Checks n C G) :
    Detects n (r+s+1) C ↔ BallTest n r s C G := by
  constructor
  · intro detect x y lx ly wx wy equal
    have length := lx.trans ly.symm
    have triangle := metricTriangle true length
    rw [pauliLength,pauliLength,pauliLength] at triangle
    apply detect _ ((sumLength _ _).trans lx)
      (Nat.lt_succ_of_le (Nat.le_trans triangle (Nat.add_le_add wx wy)))
    apply normalFromChecks gen
    intro a la ga
    rw [signalRight _ _ _ length,equal _ la ga]
    cases sign a y <;> rfl
  · intro test e len small norm
    obtain ⟨x,y,lx,ly,wx,wy,sum⟩ := splitBall e r s (Nat.le_of_lt_succ small)
    rw [← sum]
    apply test _ _ (lx.trans len) (ly.trans len) wx wy
    intro a la ga
    have testA := normalIff.mp norm a la (inc _ la ga)
    rw [← sum,signalRight _ _ _ (lx.trans ly.symm)] at testA
    cases ex : sign a x <;> cases ey : sign a y <;>
      first | rfl | rw [ex,ey] at testA; cases testA

/-! ## Completing a given normalizer basis -/

theorem universalZero (e : Word)
    (test : ∀ a : Word, a.length = e.length → sign a e = false) :
    e = identityWord e.length := by
  induction e with
  | nil => rfl
  | cons p e ih =>
    have letter (q : Letter) : anti p q = false := by
      have l : (q :: identityWord e.length).length = (p :: e).length :=
        congrArg Nat.succ (identityLength _)
      have t := test _ l
      rw [signSwap _ _ l,signHead] at t
      exact t
    have ep : p = neutral := by
      have x := letter flipX
      have z := letter flipZ
      obtain ⟨a,b⟩ := p
      cases a <;> cases b <;> first | rfl | exact False.elim (Bool.false_ne_true x.symm) | exact False.elim (Bool.false_ne_true z.symm)
    have tail := ih (fun a l => by
      have eq := test (neutral::a) (congrArg Nat.succ l)
      change (anti neutral p ^^ sign a e) = false at eq
      rw [show anti neutral p = false from rfl,Bool.false_xor] at eq
      exact eq)
    exact (congrArg (fun q => q :: e) ep).trans (congrArg (List.cons neutral) tail)

theorem universalMass (n : Nat) : mass n (fun _ => true) = 4^n := by
  apply Eq.trans (b := mass n (fits (fun _ => true)))
  · apply wordsEq
    intro e length
    clear length
    have all : fits (fun _ => true) e = true := by
      induction e with
      | nil => rfl
      | cons p e ih => exact ih
    rw [all]
  · rw [fitMass]
    change 4 ^ total n (fun _ => 1) = _
    rw [totalConst,Nat.one_mul]

theorem universalOverlap {n : Nat} {C : Word → Bool} (unit : C (identityWord n) = true) :
    overlapCount n C (normal n (fun _ => true)) = 1 := by
  apply Eq.trans _ (trivialSubgroup unit).2.2.2
  apply wordsEq
  intro e l
  cases h : normal n (fun _ => true) e with
  | true =>
    have z := universalZero e (fun a la => normalIff.mp h _ (la.trans l) rfl)
    rw [l] at z
    rw [z,unit,fitZero]
    rfl
  | false =>
    rw [show flag false = 0 from rfl,Nat.mul_zero]
    cases f : fits (fun _ => false) e with
    | false => rfl
    | true =>
      have z := noSites f
      rw [l] at z
      have yes : normal n (fun _ => true) e = true := by
        apply normalIff.mpr
        intro a la _
        rw [signSwap _ _ (la.trans l.symm),z,signZero]
      exact False.elim (Bool.false_ne_true (h.symm.trans yes))

theorem normalMass {n : Nat} {C : Word → Bool} (unit : C (identityWord n) = true)
    (group : Closed n C) : mass n C * mass n (normal n C) = 4^n := by
  have full : Closed n (fun _ => true) := fun _ _ _ _ _ => rfl
  have t := shiftedBalance full group (identityWord n) (identityLength n)
    (fun e _ _ _ => signZero n e)
  have size : matchesOn n (fun _ => true) C (identityWord n) = mass n (normal n C) := by
    apply wordsEq
    intro e l
    have z := sumZero e
    rw [l] at z
    rw [z,show flag true = 1 from rfl,Nat.one_mul]
  rw [size,universalMass,universalOverlap unit,Nat.mul_one] at t
  exact t

/-! ## Finite binary symplectic matrices

A row can have both X and Z on a site. Row membership, addition to the
span and membership in the span are three different operations.
-/

abbrev Matrix := List Word

noncomputable def listed : Matrix → Word → Bool
  | [] => fun _ => false
  | a :: A => fun x => decide (a = x) || listed A x

noncomputable def rowSpan : Matrix → Word → Bool
  | [] => fits (fun _ => false)
  | a :: A => extend a (rowSpan A)

noncomputable def each {α : Type} (f : α → Bool) : List α → Bool
  | [] => true
  | a :: A => f a && each f A

noncomputable def widthIs (n : Nat) (A : Matrix) : Bool := each (fun a : Word => decide (a.length = n)) A

theorem listedStep {A : Matrix} {a s : Word} : listed (a::A) s = true ↔ a = s ∨ listed A s = true := by
  constructor
  · intro h
    cases eitherBool.mp h with
    | inl t => exact Or.inl (of_decide_eq_true t)
    | inr t => exact Or.inr t
  · intro h
    apply eitherBool.mpr
    cases h with
    | inl t => exact Or.inl (decide_eq_true t)
    | inr t => exact Or.inr t

theorem eachListed {f : Word → Bool} {A : Matrix} (all : each f A = true)
    {s : Word} (entry : listed A s = true) : f s = true := by
  induction A with
  | nil => exact False.elim (Bool.false_ne_true entry)
  | cons a A ih =>
    obtain ⟨left,right⟩ := boolPair.mp all
    cases listedStep.mp entry with
    | inl e => exact e ▸ left
    | inr t => exact ih right t

theorem matrixWidth {n : Nat} {A : Matrix} (width : widthIs n A = true)
    {s : Word} (entry : listed A s = true) : s.length = n :=
  of_decide_eq_true (eachListed width entry)

theorem rowGenerated {n : Nat} {A : Matrix} (width : widthIs n A = true) :
    Generated n (rowSpan A) (listed A) := by
  intro P unit step
  induction A with
  | nil =>
    intro s ls h
    have e := noSites h
    rw [ls] at e
    rw [e]
    exact unit
  | cons a A ih =>
    have head : listed (a::A) a = true := listedStep.mpr (Or.inl rfl)
    have la := matrixWidth width head
    have tail := ih (boolPair.mp width).2
      (fun x y lx ly h => step x y lx ly (listedStep.mpr (Or.inr h)))
    intro s ls h
    cases extended la ls h with
    | inl t => exact tail _ ls t
    | inr ex =>
      obtain ⟨u,lu,hu,e⟩ := ex
      rw [← e]
      exact step _ _ la lu head (tail _ lu hu)

theorem spanData {n : Nat} {A : Matrix} (width : widthIs n A = true) :
    rowSpan A (identityWord n) = true ∧ Closed n (rowSpan A) ∧ Checks n (rowSpan A) (listed A) := by
  induction A with
  | nil =>
    exact ⟨fitZero _ _,fitsClosed _ _,fun _ _ h => False.elim (Bool.false_ne_true h)⟩
  | cons a A ih =>
    obtain ⟨unit,group,inc⟩ := ih (boolPair.mp width).2
    have la : a.length = n := of_decide_eq_true (boolPair.mp width).1
    refine ⟨extendIncludes _ a (rowSpan A) _ (identityLength n) unit,extendClosed group la,?_⟩
    intro x lx h
    cases listedStep.mp h with
    | inl e =>
      subst x
      apply eitherBool.mpr
      exact Or.inr (show rowSpan A (translate a a) = true by rw [selfSum,la,unit])
    | inr t => exact extendIncludes _ _ _ _ lx (inc _ lx t)

noncomputable def silent (A : Matrix) (e : Word) : Bool := each (fun a => !(sign a e)) A

theorem testSilent {n : Nat} {A : Matrix} (width : widthIs n A = true) {e : Word} :
    silent A e = true ↔ normal n (rowSpan A) e = true := by
  constructor
  · intro test
    apply normalFromChecks (rowGenerated width)
    intro a _ ha
    have q : (!(sign a e)) = true := eachListed test ha
    cases t : sign a e with
    | false => rfl
    | true => rw [t] at q; exact False.elim (Bool.false_ne_true q)
  · intro h
    have ok : ∀ a, listed A a = true → sign a e = false := by
      intro a t
      have l := matrixWidth width t
      exact normalIff.mp h _ l ((spanData width).2.2 _ l t)
    clear h width
    induction A with
    | nil => rfl
    | cons a A ih =>
      apply boolPair.mpr
      refine ⟨?_,ih fun s t => ok _ (listedStep.mpr (Or.inr t))⟩
      change (!(sign a e)) = true
      rw [ok a (listedStep.mpr (Or.inl rfl))]
      rfl

theorem normalSpan {n : Nat} {A B : Matrix} (ha : widthIs n A = true)
    (hb : widthIs n B = true) (check : each (silent A) B = true) :
    Included n (rowSpan B) (normal n (rowSpan A)) := by
  have zero : normal n (rowSpan A) (identityWord n) = true := by
    apply normalIff.mpr
    intro a la _
    rw [signSwap _ _ (la.trans (identityLength _).symm),signZero]
  apply rowGenerated hb (fun s => normal n (rowSpan A) s = true) zero
  intro a b la lb test norm
  exact normalSum la lb ((testSilent ha).mp (eachListed check test)) norm

/-- A triangular set of anticommuting witnesses. The i-th witness
    commutes with every row after i. -/
noncomputable def pivots : Matrix → Matrix → Bool
  | [] => fun _ => true
  | a::A => fun L => match L with
    | [] => false
    | p::P => sign a p && (silent A p && pivots A P)

theorem rowCount {n : Nat} {A P : Matrix} (width : widthIs n A = true)
    (test : pivots A P = true) : mass n (rowSpan A) = 2^A.length := by
  induction A generalizing P with
  | nil =>
    exact (trivialSubgroup (C := fun _ => true) (n := n) rfl).2.2.2
  | cons a A ih =>
    cases P with
    | nil => exact False.elim (Bool.false_ne_true test)
    | cons p P =>
      have lt : widthIs n A = true := (boolPair.mp width).2
      have la : a.length = n := of_decide_eq_true (boolPair.mp width).1
      have one : sign a p = true := (boolPair.mp test).1
      have ort : silent A p = true := (boolPair.mp (boolPair.mp test).2).1
      have more : pivots A P = true := (boolPair.mp (boolPair.mp test).2).2
      have new : rowSpan A a = false := by
        cases h : rowSpan A a with
        | false => rfl
        | true =>
          have z := normalIff.mp ((testSilent lt).mp ort) _ la h
          exact False.elim (Bool.false_ne_true (z.symm.trans one))
      change mass n (extend a (rowSpan A)) = 2^(A.length+1)
      rw [extendSize (spanData lt).2.1 la new,ih lt more,Nat.pow_succ]

theorem equalBySize {n : Nat} {C D : Word → Bool}
    (inc : Included n C D) (size : mass n C = mass n D) :
    ∀ x : Word, x.length = n → C x = D x := by
  let gap (s : Word) := if C s then 0 else flag (D s)
  have z : mass n C + words n gap = mass n D := by
    unfold mass
    rw [← wordsAdd]
    apply wordsEq
    intro s ls
    unfold gap
    cases t : C s with
    | true => rw [inc s ls t]; rfl
    | false => exact Nat.zero_add _
  have g : words n gap = 0 := sumCancel _ (z.trans size.symm)
  intro x lx
  cases t : C x with
  | true => exact (inc x lx t).symm
  | false =>
    have h := wordsVanish g _ lx
    unfold gap at h
    rw [t] at h
    cases q : D x with
    | false => rfl
    | true => rw [q] at h; exact False.elim (Nat.zero_ne_one h.symm)

/-- Test rows from a complementary basis suffice to decide membership
    for arbitrary words, including errors outside the distance ball. -/
theorem completeBasis {n : Nat} {A H P Q : Matrix}
    (aw : widthIs n A = true) (hw : widthIs n H = true)
    (pa : pivots A P = true) (ph : pivots H Q = true)
    (ort : each (silent H) A = true) (dim : A.length + H.length = n+n) :
    ∀ e : Word, e.length = n → (rowSpan A e = true ↔ silent H e = true) := by
  obtain ⟨unit,group,_⟩ := spanData hw
  have eq : mass n (rowSpan A) = mass n (normal n (rowSpan H)) := by
    apply Nat.le_antisymm
    · apply Nat.le_of_mul_le_mul_left _ (massPositive unit)
      rw [normalMass unit group,Nat.mul_comm,rowCount aw pa,rowCount hw ph,
        powerCombine,dim,← powerCombine,powerSquare]
      exact Nat.le_refl _
    · apply Nat.le_of_mul_le_mul_left _ (massPositive unit)
      rw [normalMass unit group,Nat.mul_comm,rowCount aw pa,rowCount hw ph,
        powerCombine,dim,← powerCombine,powerSquare]
      exact Nat.le_refl _
  intro e l
  rw [equalBySize (normalSpan hw aw ort) eq _ l]
  exact (testSilent hw).symm

theorem spanCommutes {n : Nat} {A : Matrix} (width : widthIs n A = true)
    (test : each (silent A) A = true) : Commuting n (rowSpan A) :=
  fun _ _ la lb ha hb => normalIff.mp (normalSpan width width test _ lb hb) _ la ha

/-! ## Packing and comparing the parities of a listed matrix -/

noncomputable def parities : Matrix → Word → List Bool
  | [] => fun _ => []
  | a::A => fun e => sign a e :: parities A e

noncomputable def encode : List Bool → Nat
  | [] => 0
  | b::u => 2 * encode u + flag b

noncomputable def pairKey : List Bool → List Bool → Nat
  | [] => fun _ => 0
  | b::u => fun v => 2 * pairKey u v.tail + flag (b ^^ v.headD false)

theorem pairEncode (A : Matrix) {r s : Word} (len : r.length = s.length) :
    pairKey (parities A r) (parities A s) = encode (parities A (translate r s)) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    change 2 * pairKey (parities A r) (parities A s) + flag (sign a r ^^ sign a s) =
      2 * encode (parities A (translate r s)) + flag (sign a (translate r s))
    rw [ih,signalRight _ _ _ len]

theorem bitStep {x y : Nat} {b c : Bool}
    (eq : 2*x + flag b = 2*y + flag c) : x = y ∧ b = c := by
  have digit (p : Bool) : flag p < 2 := by cases p <;> decide
  have ord (u v : Nat) (p q : Bool) (same : 2*u + flag p = 2*v + flag q) : v ≤ u := by
    cases Nat.lt_or_ge u v with
    | inl lt =>
      have t := separated (digit p) lt (flag q)
      rw [Nat.add_comm (flag p),Nat.add_comm (flag q),same] at t
      exact False.elim (Nat.lt_irrefl _ t)
    | inr h => exact h
  have xy := Nat.le_antisymm (ord y x c b eq.symm) (ord x y b c eq)
  rw [xy] at eq
  have f := sumCancel _ eq
  refine ⟨xy,?_⟩
  cases b <;> cases c <;> first | rfl | cases f

theorem readKey (A : Matrix) {r s : Word} (len : r.length = s.length) :
    silent A (translate r s) = true ↔ encode (parities A r) = encode (parities A s) := by
  induction A with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | cons a A ih =>
    have step : (!(sign a (translate r s))) = true ↔ sign a r = sign a s := by
      rw [signalRight _ _ _ len]
      cases sign a r <;> cases sign a s <;> decide
    change ((!(sign a (translate r s))) && silent A (translate r s)) = true ↔
      2 * encode (parities A r) + flag (sign a r) = 2 * encode (parities A s) + flag (sign a s)
    constructor
    · intro h
      obtain ⟨x,y⟩ := boolPair.mp h
      rw [step.mp x,ih.mp y]
    · intro h
      obtain ⟨x,y⟩ := bitStep h
      exact boolPair.mpr ⟨step.mpr y,ih.mpr x⟩

theorem stackSilent {A B : Matrix} {e : Word} (ha : silent A e = true)
    (hb : silent B e = true) : silent (A++B) e = true := by
  induction A with
  | nil => exact hb
  | cons a A ih => exact boolPair.mpr ⟨(boolPair.mp ha).1,ih (boolPair.mp ha).2⟩

/-! ## An exhaustive list of Pauli errors of radius one -/

noncomputable def singleErrors : Nat → Matrix
  | 0 => [[]]
  | n+1 => (flipX::identityWord n) :: (flipZ::identityWord n) :: (flipY::identityWord n) ::
      (singleErrors n).map (List.cons neutral)

theorem mapped {α β : Type} (f : α → β) {s : List α} {x : α}
    (h : x ∈ s) : f x ∈ s.map f := by
  induction s with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons a s ih =>
    cases h with
    | head => exact List.Mem.head _
    | tail _ h => exact List.Mem.tail _ (ih h)

theorem listedError (e : Word) (w : weight e ≤ 1) : e ∈ singleErrors e.length := by
  induction e with
  | nil => exact List.Mem.head _
  | cons p e ih =>
    have active (t : (p.1 || p.2) = true) : identityWord e.length = e := by
      rw [weight,t] at w
      exact (metricZero (full := true) (s := e) (by
        rw [pauliLength]
        exact Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ w))).symm
    obtain ⟨x,z⟩ := p
    rw [List.length_cons,singleErrors]
    cases x <;> cases z
    · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (mapped (List.cons neutral) (ih w))))
    · rw [active rfl]
      exact List.Mem.tail _ (List.Mem.head _)
    · rw [active rfl]
      exact List.Mem.head _
    · rw [active rfl]
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

theorem testItem {α : Type} {f : α → Bool} {s : List α} {x : α}
    (test : each f s = true) (h : x ∈ s) : f x = true := by
  induction s with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons a s ih =>
    cases h with
    | head => exact (boolPair.mp test).1
    | tail _ t => exact ih (boolPair.mp test).2 t

noncomputable def selfPairs {α : Type} (f : α → α → Bool) : List α → Bool
  | [] => true
  | a::s => each (f a) (a::s) && selfPairs f s

theorem pairCover {α : Type} {f : α → α → Bool} {s : List α} {x y : α}
    (test : selfPairs f s = true) (u : x ∈ s) (v : y ∈ s) :
    f x y = true ∨ f y x = true := by
  induction s with
  | nil => exact False.elim (List.not_mem_nil u)
  | cons a s ih =>
    obtain ⟨t,z⟩ := boolPair.mp test
    cases u with
    | head => exact Or.inl (testItem t v)
    | tail _ hx =>
      cases v with
      | head => exact Or.inr (testItem t (List.Mem.tail _ hx))
      | tail _ hy => exact ih z hx hy

abbrev ErrorColumn := List Bool × List Bool

noncomputable def observe (A L : Matrix) (x : Word) : ErrorColumn := (parities A x,parities L x)

noncomputable def tableTest (dec : Nat → Nat) (u v : ErrorColumn) : Bool :=
  decide (dec (pairKey u.1 v.1) = pairKey u.2 v.2)

noncomputable def answers (n : Nat) (A L : Matrix) : List ErrorColumn :=
  (singleErrors n).map (observe A L)

theorem tableStep {A L : Matrix} {dec : Nat → Nat} {x y : Word} (len : x.length = y.length)
    (test : tableTest dec (observe A L x) (observe A L y) = true) :
    dec (encode (parities A (translate x y))) = encode (parities L (translate x y)) := by
  rw [← pairEncode A len,← pairEncode L len]
  exact of_decide_eq_true test

theorem singleAnswer {n : Nat} (A L : Matrix) {x : Word}
    (l : x.length = n) (w : weight x ≤ 1) : observe A L x ∈ answers n A L := by
  subst n
  exact mapped _ (listedError _ w)

/-- A decoder below radius three need only recover a logical label.
    It need not recover the specific physical error. -/
theorem decoded {n : Nat} {A L : Matrix} {dec : Nat → Nat}
    (test : selfPairs (tableTest dec) (answers n A L) = true)
    (e : Word) (le : e.length = n) (w : weight e ≤ 2) :
    dec (encode (parities A e)) = encode (parities L e) := by
  obtain ⟨x,y,lx,ly,wx,wy,sum⟩ := splitBall e 1 1 w
  have data := pairCover test (singleAnswer A L (lx.trans le) wx)
    (singleAnswer A L (ly.trans le) wy)
  have length := lx.trans ly.symm
  rw [← sum]
  cases data with
  | inl t => exact tableStep length t
  | inr t => rw [swapWords _ _ length]; exact tableStep length.symm t

/-- An independent span of checks A and a full set L of normalizer
    representatives certify the lower bound against all Pauli errors. -/
theorem radiusTwo {n : Nat} {A L P Q : Matrix} {dec : Nat → Nat}
    (aw : widthIs n A = true) (hw : widthIs n (L++A) = true)
    (pa : pivots A P = true) (ph : pivots (L++A) Q = true)
    (ort : each (silent (L++A)) A = true) (dim : A.length + (L++A).length = n+n)
    (test : selfPairs (tableTest dec) (answers n A L) = true) :
    Detects n 5 (rowSpan A) := by
  apply (ballCriterion (r := 2) (s := 2) (rowGenerated aw) (spanData aw).2.2).mpr
  intro x y lx ly wx wy hx
  have len := lx.trans ly.symm
  have zero := normalFromChecks (e := translate x y) (rowGenerated aw) (by
    intro a la ga
    rw [signalRight _ _ _ len,hx _ la ga]
    cases sign a y <;> rfl)
  have ok := (testSilent aw).mpr zero
  apply (completeBasis aw hw pa ph ort dim _ ((sumLength _ _).trans lx)).mpr
  apply stackSilent _ ok
  apply (readKey L len).mpr
  rw [← decoded test _ lx wx,← decoded test _ ly wy,(readKey A len).mp ok]

/-! ## Testing a single-layer layout in integer units -/

noncomputable def below (n : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec true (fun i z => z && f i) n

theorem readBelow {n : Nat} {f : Nat → Bool} (all : below n f = true)
    (i : Nat) (hi : i < n) : f i = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl t => exact ih (boolPair.mp all).1 t
    | inr e => subst i; exact (boolPair.mp all).2

noncomputable def spacingTest (n u : Nat) (x y : Nat → Nat) : Bool :=
  below n fun i => below n fun j => decide (i = j) || decide (u*u ≤ squared x y i j)

noncomputable def extentTest (n bound : Nat) (x y : Nat → Nat) (w : Word) : Bool :=
  below n fun i => !(touches w i) || below n fun j =>
    !(touches w j) || decide (squared x y i j ≤ bound)

theorem readSpacing {n u : Nat} {x y : Nat → Nat} (test : spacingTest n u x y = true)
    {i j : Nat} (hi : i < n) (hj : j < n) (h : squared x y i j < u*u) : i = j := by
  cases eitherBool.mp (readBelow (readBelow test _ hi) _ hj) with
  | inl eq => exact of_decide_eq_true eq
  | inr t => exact False.elim (Nat.not_le_of_lt h (of_decide_eq_true t))

theorem hitNext {z b : Bool} (t : (!z || b) = true) (h : z = true) : b = true := by
  rw [h] at t
  exact t

theorem readExtent {n limit : Nat} {x y : Nat → Nat} {A : Matrix}
    (test : each (extentTest n limit x y) A = true) {w : Word} (r : listed A w = true)
    (i j : Nat) (hi : i < n) (hj : j < n) (left : touches w i = true)
    (right : touches w j = true) : squared x y i j ≤ limit := by
  have t := hitNext (readBelow (eachListed test r) _ hi) left
  exact of_decide_eq_true (hitNext (readBelow t _ hj) right)

theorem uniqueArea {n : Nat} {R : Mask}
    (one : ∀ i j, i < n → j < n → R i = true → R j = true → i = j) :
    area n R ≤ 1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    change area n R + flag (R n) ≤ 1
    cases t : R n with
    | false => exact ih (fun i j il jl => one i j (Nat.le.step il) (Nat.le.step jl))
    | true =>
      have z : area n R = 0 := by
        apply Eq.trans (b := total n (fun _ => 0))
        · apply totalEq
          intro i hi
          cases h : R i with
          | false => rfl
          | true =>
            have e := one _ _ (Nat.le.step hi) (Nat.le_refl _) h t
            exact False.elim (Nat.ne_of_lt hi e)
        · rw [totalConst,Nat.zero_mul]
      rw [z]
      exact Nat.le_refl _

theorem unitInterval {a b : Nat} (inside : interval a 1 b = true) : a = b :=
  Nat.le_antisymm (of_decide_eq_true inside).1
    (Nat.le_of_lt_succ (of_decide_eq_true inside).2)

theorem oneLayer {n u : Nat} {x y : Nat → Nat} (pos : 0 < u)
    (test : spacingTest n u x y = true) : Packed n 1 x y := by
  intro a b
  apply uniqueArea
  intro i j hi hj p q
  obtain ⟨px,py⟩ := boolPair.mp p
  obtain ⟨qx,qy⟩ := boolPair.mp q
  apply readSpacing test hi hj
  unfold squared gap
  rw [← unitInterval px,← unitInterval qx,← unitInterval py,← unitInterval qy,
    Nat.sub_self,Nat.sub_self]
  exact Nat.mul_pos pos pos

end QuantumBounds

namespace QuantumBounds

/-! ## Restriction and transposition of a test matrix -/

theorem rankSuffix {L Q A P : Matrix} (len : L.length = Q.length)
    (test : pivots (L++A) (Q++P) = true) : pivots A P = true := by
  induction L generalizing Q with
  | nil =>
    cases Q with
    | nil => exact test
    | cons b Q => exact False.elim (Nat.ne_of_lt (Nat.zero_lt_succ _) len)
  | cons a L ih =>
    cases Q with
    | nil => exact False.elim (Nat.ne_of_gt (Nat.zero_lt_succ _) len)
    | cons b Q =>
      exact ih (Nat.succ.inj len) (boolPair.mp (boolPair.mp test).2).2

theorem suffixTest {α : Type} {test : α → Bool} {A : List α} (P : List α)
    (all : each test (P++A) = true) : each test A = true := by
  induction P with
  | nil => exact all
  | cons a P ih => exact ih (boolPair.mp all).2

theorem silentSuffix (L : Matrix) {A B : Matrix}
    (all : each (silent (L++A)) B = true) : each (silent A) B = true := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    obtain ⟨p,q⟩ := boolPair.mp all
    exact boolPair.mpr ⟨suffixTest (test := fun a => !(sign a b)) L p, ih q⟩

noncomputable def dropFirst (A : Matrix) : Matrix := A.map List.tail

noncomputable def firstSigns (A : Matrix) (p : Letter) : List Bool :=
  A.map (fun a => anti (a.headD neutral) p)

noncomputable def firstPair (A L : Matrix) (p : Letter) : ErrorColumn :=
  (firstSigns A p,firstSigns L p)

theorem paddedZero (a : Word) (n : Nat) : sign a (identityWord n) = false := by
  induction a generalizing n with
  | nil => rfl
  | cons b a ih =>
    cases n with
    | zero =>
      change (anti b neutral ^^ sign a (identityWord 0)) = false
      rw [antiSwap,ih]
      rfl
    | succ n => exact (signTail _ _ _).trans (ih _)

theorem pairEquality {A B C : Type} (f : A → B → C) {x y : A} {z w : B}
    (a : x = y) (b : z = w) : f x z = f y w := by
  cases a
  cases b
  rfl

theorem firstRead (A : Matrix) (p : Letter) (n : Nat) :
    parities A (p::identityWord n) = firstSigns A p := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    have h : sign a (p::identityWord n) = anti (a.headD neutral) p := by
      cases a with
      | nil => rfl
      | cons b a =>
        change (anti b p ^^ sign a (identityWord n)) = anti b p
        rw [paddedZero,Bool.xor_false]
    exact pairEquality List.cons h ih

theorem remainingRead (A : Matrix) (e : Word) :
    parities A (neutral::e) = parities (dropFirst A) e := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    have h : sign a (neutral::e) = sign a.tail e := by
      cases a with
      | nil => rfl
      | cons b t => exact signTail b t e
    exact pairEquality List.cons h ih

theorem remainingPairs (A L B : Matrix) :
    (B.map (List.cons neutral)).map (observe A L) =
      B.map (observe (dropFirst A) (dropFirst L)) := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    have e : observe A L (neutral::b) = observe (dropFirst A) (dropFirst L) b :=
      pairEquality Prod.mk (remainingRead A b) (remainingRead L b)
    exact pairEquality List.cons e ih

/- One pass by columns suffices to obtain the table of one-site syndromes. -/
noncomputable def readColumns : Nat → Matrix → Matrix → List ErrorColumn
  | 0 => fun A L => [observe A L []]
  | n+1 => fun A L =>
    firstPair A L flipX :: firstPair A L flipZ :: firstPair A L flipY ::
      readColumns n (dropFirst A) (dropFirst L)

theorem readTransposed (n : Nat) (A L : Matrix) :
    answers n A L = readColumns n A L := by
  induction n generalizing A L with
  | zero => rfl
  | succ n ih =>
    have e (p : Letter) : observe A L (p::identityWord n) = firstPair A L p :=
      pairEquality Prod.mk (firstRead A p n) (firstRead L p n)
    unfold answers
    rw [singleErrors,readColumns]
    change observe A L _ :: observe A L _ :: observe A L _ ::
      ((singleErrors n).map (List.cons neutral)).map (observe A L) = _
    rw [e,e,e,remainingPairs]
    exact congrArg (fun t => firstPair A L flipX :: firstPair A L flipZ ::
      firstPair A L flipY :: t) (ih _ _)

end QuantumBounds

namespace QuantumBounds

/-! ## A twenty-qubit two-logical-qubit code

The rows and the weight-five error use site order 0 through 19.
Independence is certified by triangular pairings. The two integers
in the decoder store offsets and four-bit labels, respectively. Their
contents are tested against the actual rows, including all collisions.
-/

noncomputable def twentyRows : Matrix := [
  [flipZ, neutral, neutral, neutral, neutral, flipZ, neutral, neutral, neutral, neutral, neutral, flipZ, flipZ, neutral, neutral, neutral, neutral, neutral, neutral, neutral],
  [flipX, flipX, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, flipX, neutral, neutral, neutral, neutral, flipX, neutral, neutral],
  [neutral, flipZ, neutral, neutral, neutral, neutral, flipZ, neutral, neutral, neutral, flipX, neutral, flipZ, neutral, neutral, neutral, neutral, neutral, neutral, neutral],
  [flipX, neutral, flipZ, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, flipX, neutral, flipZ, neutral, neutral, neutral, neutral, neutral, neutral],
  [neutral, neutral, flipX, flipX, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, flipX, neutral, neutral, neutral, neutral, neutral, flipX],
  [neutral, neutral, neutral, flipZ, neutral, neutral, neutral, flipZ, neutral, neutral, neutral, neutral, neutral, flipZ, flipZ, neutral, neutral, neutral, neutral, neutral],
  [neutral, neutral, neutral, flipX, flipX, neutral, neutral, neutral, neutral, neutral, flipX, neutral, neutral, neutral, flipX, neutral, neutral, neutral, neutral, neutral],
  [neutral, neutral, neutral, neutral, flipZ, neutral, neutral, neutral, flipZ, neutral, neutral, neutral, neutral, neutral, flipZ, flipZ, neutral, neutral, neutral, neutral],
  [neutral, neutral, neutral, neutral, flipX, flipX, neutral, neutral, neutral, neutral, neutral, flipX, neutral, neutral, neutral, flipX, neutral, neutral, neutral, neutral],
  [neutral, neutral, neutral, neutral, neutral, flipZ, neutral, neutral, neutral, flipZ, neutral, neutral, neutral, neutral, neutral, flipZ, flipZ, neutral, neutral, neutral],
  [neutral, neutral, neutral, neutral, neutral, flipX, flipX, neutral, neutral, neutral, neutral, neutral, flipX, neutral, neutral, neutral, flipX, neutral, neutral, neutral],
  [neutral, neutral, neutral, neutral, neutral, neutral, neutral, flipX, flipX, neutral, neutral, neutral, neutral, neutral, flipX, neutral, neutral, flipX, neutral, neutral],
  [neutral, flipZ, neutral, neutral, neutral, neutral, neutral, neutral, flipZ, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, flipZ, flipZ, neutral],
  [neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, flipX, flipX, neutral, neutral, neutral, neutral, neutral, flipX, neutral, neutral, flipX, neutral],
  [neutral, neutral, flipZ, neutral, neutral, neutral, neutral, neutral, neutral, flipZ, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, flipZ, flipZ],
  [flipZ, neutral, neutral, neutral, neutral, neutral, neutral, flipY, neutral, neutral, neutral, neutral, neutral, flipX, neutral, neutral, neutral, flipZ, neutral, neutral],
  [neutral, neutral, neutral, neutral, neutral, neutral, flipZ, neutral, neutral, flipX, neutral, neutral, neutral, neutral, neutral, neutral, flipY, neutral, neutral, flipX],
  [neutral, neutral, neutral, flipZ, neutral, neutral, flipX, neutral, neutral, neutral, flipY, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, flipZ]]

noncomputable def twentyLabels : Matrix := [
  [flipX, neutral, neutral, neutral, neutral, neutral, flipZ, neutral, neutral, flipZ, flipZ, neutral, flipY, flipZ, flipZ, neutral, neutral, flipZ, flipZ, flipZ],
  [neutral, flipX, neutral, neutral, neutral, neutral, neutral, neutral, neutral, flipZ, flipZ, neutral, flipZ, neutral, flipZ, neutral, flipZ, flipZ, flipY, flipX],
  [neutral, neutral, neutral, flipX, neutral, neutral, flipZ, neutral, neutral, neutral, neutral, neutral, neutral, neutral, flipX, flipX, flipY, neutral, neutral, neutral],
  [neutral, neutral, neutral, neutral, flipX, neutral, neutral, neutral, neutral, flipZ, neutral, neutral, neutral, neutral, neutral, flipX, flipX, neutral, flipZ, neutral]]

noncomputable def twentyPivots : Matrix := [
  [neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, flipX, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral],
  [neutral, flipZ, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral],
  [neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, flipX, neutral, neutral, neutral, neutral, neutral, neutral, neutral],
  [flipZ, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral],
  [neutral, neutral, flipZ, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral],
  [neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, flipX, neutral, neutral, neutral, neutral, neutral, neutral],
  [neutral, neutral, neutral, flipZ, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral],
  [neutral, neutral, neutral, neutral, flipX, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral],
  [neutral, neutral, neutral, neutral, flipZ, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral],
  [neutral, neutral, neutral, neutral, neutral, flipX, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral],
  [neutral, neutral, neutral, neutral, neutral, flipZ, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral],
  [neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, flipZ, neutral, neutral, neutral, neutral, neutral],
  [neutral, flipX, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral],
  [neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, flipZ, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral],
  [neutral, neutral, flipX, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral],
  [flipX, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral],
  [neutral, neutral, neutral, neutral, neutral, neutral, flipX, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral],
  [neutral, neutral, neutral, flipX, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral, neutral]]

noncomputable def labelPivots : Matrix := [
  [neutral, neutral, flipX, neutral, neutral, neutral, flipZ, neutral, neutral, flipZ, neutral, flipZ, neutral, neutral, neutral, flipZ, flipZ, neutral, neutral, flipX],
  [neutral, neutral, neutral, flipZ, neutral, neutral, neutral, neutral, flipZ, flipZ, neutral, neutral, neutral, neutral, flipZ, neutral, neutral, neutral, neutral, flipZ],
  [neutral, neutral, neutral, neutral, flipX, neutral, neutral, neutral, neutral, flipZ, neutral, neutral, neutral, neutral, neutral, flipX, flipX, neutral, flipZ, neutral],
  [neutral, neutral, neutral, neutral, neutral, neutral, flipZ, neutral, neutral, flipZ, flipX, neutral, neutral, neutral, neutral, neutral, flipZ, neutral, flipZ, neutral]]

noncomputable def twentyError : Word := [neutral, neutral, flipX, neutral, neutral, neutral, neutral, neutral, flipX, neutral, neutral, neutral, neutral, flipX, flipX, neutral, neutral, neutral, flipX, neutral]

theorem checkedWidthAll : widthIs 20 (twentyLabels++twentyRows) = true := rfl

theorem checkedWidth : widthIs 20 twentyRows = true :=
  suffixTest twentyLabels checkedWidthAll

theorem checkedFullRank :
    pivots (twentyLabels++twentyRows) (labelPivots++twentyPivots) = true := rfl

theorem checkedRank : pivots twentyRows twentyPivots = true :=
  rankSuffix (L := twentyLabels) (Q := labelPivots) rfl checkedFullRank

theorem checkedOrthogonal : each (silent (twentyLabels++twentyRows)) twentyRows = true := rfl

theorem checkedSelf : each (silent twentyRows) twentyRows = true :=
  silentSuffix twentyLabels checkedOrthogonal

theorem checkedWeight : each (fun s => decide (weight s ≤ 4)) twentyRows = true := rfl

noncomputable def labelAt (i : Nat) : Nat :=
  let z := (47*i) % 262147
  let d := Nat.shiftRight 0x2d37700826227a0021bc1e91c42c80033ed2bc39129f0063dc10534115b04617700803803f0373543a304429d1c802212600433b0cd03228801800d09b01120d0320022690620542fc02442f15b33900434d1e31bd21600104142a31c2630000003a00b500d19c1a91831ba1132a115c00304907e2462e80051dd1630520e909d04c0010002f000329f00405f01a2d420318b3b736c0482ad44c05310902101014d00123206b44700d3840093751d607106e03439b08a0000000070190aa0020631c100043c15c02127b00001f1ef03a36629129812843542a26041a1590890d626e0193a721705f00001631705306b1330040a21330060ac2853523142651df01436a00619f0140030dd26b02430300e0012e008e04c01700d06d0311af0000ca01c0a916400604a1903a70003cd01a0c72262623dc17700326a27e00c26234e13129513f21e00535100022c2dd06913e3760200051e60012a522d2f10073aa2fa01c0462371011ff03b00a00f42606a08c1fa03300502733900d000000000 (12*(z%256)) % 4096
  Nat.shiftRight 0xb0000010000090000000000000000000800000000000000000000000000000000000008000bb000000000000000000000000000200000300000000000000000000000000000000000000000000012000800b00b0c0000c0030b0030000000d000000200000000a00020000200600000000000fc000000000009c000000080042000004070016c00000000200b00700b2026000000000050000002000c0010004000000072000b0089600079000000000100010304000002030d0f0000010e3400080000200000000300170b00721008000190004020402023410400103010d12000900010027873039520000404047030005640000440f004410030520a00104f3040c2d38990300c1e0106eb30003b01d10118b02010930000504203e0051110070008894b9254b054320e00a2c0e3087a00739332c206100020009303192900b0b8105512200a59051d14470008636c313010ca03180d500860f030552b00e0110003e5130cb73016850c03083111bc5b04f000312073107700a3a9b20cc230180a60b1cf5703214075d1f3b390099480a09b3006f0c2c18352b0c18b0b09490b6be15e351093e727cd403bc88730a2f0633865131fcb4871512425c50370cf38432162a0621560631963829403e4bc3087d41c6071101366eabccd0c400a40297000210b440902800348153d46b0f01002c1332d02fdb1a1335002821a701b0a3da00b3115c329c3a664b603b3347cb8021107d04085400212383b35d2503920099a170551102711010b6854062805cca75040b38d506b16030002213061915c8c10a8d16022b25122e3acb30c189b024023cc56383c4083213047332b0437431000b4836a21bf1a0012c0432ddaf6b30b3052f2e303f358aa00ebf3223029400a3007cc3641fe0889a7a01484330337080643c3300514a32cc131c002b947273150520f70600b729c0d1205032180a2200f863f900131b07822b415200f29500702c3726119c32c1814ce1dda5dbc0970c0501072035904645230033000502270e200c30bc08ab03b1045000509f0807076035c40c00e10000b024e5901243b007c507191000414201bd12043c1fa3040e067a46002ca003128002310b79023f13300c00290ca40c81934232b185b01a041c00000660400110c014a133287b0bb0018b1a3698a20ab0506190636ff210120500901b301c0e930030000720000026010000028300923210a3e200040bb190801eabb1a2030a0dcf180008bc09037b0e00003a0f030588b100b50020a00313123062302500b0220223a00330f3307024078b08b0909362717b080d0100960633208020403b0801cf331a20eb0f131a300c70a453102308009241000030402018020130 (4*((z/256+d)%2048)) % 16

/-- A column for each of the sixty one-site errors, followed by zero.
    The two blocks are the check parities and the four logical parities. -/
noncomputable def tableColumns : List ErrorColumn := [
  ([true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false], [false, false, false, false]),
  ([false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, false, false, false]),
  ([true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, true, false, false], [true, false, false, false]),
  ([false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false], [false, false, false, false]),
  ([false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, true, false, false]),
  ([false, true, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false], [false, true, false, false]),
  ([false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false], [false, false, false, false]),
  ([false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false]),
  ([false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, false, false, false], [false, false, false, false]),
  ([false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false]),
  ([false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false], [false, false, true, false]),
  ([false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, true], [false, false, true, false]),
  ([false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [false, false, false, false]),
  ([false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false], [false, false, false, true]),
  ([false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false], [false, false, false, true]),
  ([true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false], [false, false, false, false]),
  ([false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false], [false, false, false, false]),
  ([true, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false], [false, false, false, false]),
  ([false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false], [true, false, true, false]),
  ([false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true], [false, false, false, false]),
  ([false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, true, true], [true, false, true, false]),
  ([false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false], [false, false, false, false]),
  ([false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false], [false, false, false, false]),
  ([false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false], [false, false, false, false]),
  ([false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false], [false, false, false, false]),
  ([false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false], [false, false, false, false]),
  ([false, false, false, false, false, false, false, true, false, false, false, true, true, true, false, false, false, false], [false, false, false, false]),
  ([false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false], [true, true, false, true]),
  ([false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, false], [false, false, false, false]),
  ([false, false, false, false, false, false, false, false, false, true, false, false, false, true, true, false, true, false], [true, true, false, true]),
  ([false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true], [true, true, false, false]),
  ([false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false]),
  ([false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false], [true, true, false, false]),
  ([true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false]),
  ([false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false], [false, false, false, false]),
  ([true, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false], [false, false, false, false]),
  ([true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, true, false, false]),
  ([false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false], [true, false, false, false]),
  ([true, true, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false], [false, true, false, false]),
  ([false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false], [true, false, false, false]),
  ([false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, false, false], [false, false, false, false]),
  ([false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, true, false, false], [true, false, false, false]),
  ([false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false], [true, true, false, false]),
  ([false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false], [false, false, true, false]),
  ([false, false, false, false, false, true, true, true, false, false, false, true, false, false, false, false, false, false], [true, true, true, false]),
  ([false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false], [false, false, false, false]),
  ([false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false], [false, false, true, true]),
  ([false, false, false, false, false, false, false, true, true, true, false, false, false, true, false, false, false, false], [false, false, true, true]),
  ([false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false], [false, true, true, false]),
  ([false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false], [false, false, true, true]),
  ([false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false], [false, true, false, true]),
  ([false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, false, false], [true, true, false, false]),
  ([false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false], [false, false, false, false]),
  ([false, true, false, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false], [true, true, false, false]),
  ([false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false], [true, true, false, true]),
  ([false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false], [false, true, false, false]),
  ([false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false], [true, false, false, true]),
  ([false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true], [true, false, false, false]),
  ([false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, false], [false, true, false, false]),
  ([false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, true, true], [true, true, false, false]),
  ([false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false])]

theorem checkedColumns : answers 20 twentyRows twentyLabels = tableColumns := by
  rw [readTransposed]
  rfl

/-- The diagonal is included. Only the order of addition is immaterial. -/
theorem twentyDecodes : selfPairs (tableTest labelAt) (answers 20 twentyRows twentyLabels) = true := by
  rw [checkedColumns]
  rfl

theorem twentyLower : Detects 20 5 (rowSpan twentyRows) :=
  radiusTwo checkedWidth checkedWidthAll checkedRank checkedFullRank checkedOrthogonal rfl twentyDecodes

theorem twentyUpper : LogicalAt 20 (rowSpan twentyRows) 5 := by
  refine ⟨twentyError,rfl,rfl,(testSilent checkedWidth).mp rfl,?_⟩
  have ok := completeBasis checkedWidth checkedWidthAll checkedRank checkedFullRank
    checkedOrthogonal rfl twentyError rfl
  cases t : rowSpan twentyRows twentyError with
  | false => rfl
  | true =>
    have invalid : silent (twentyLabels++twentyRows) twentyError = false := rfl
    exact False.elim (Bool.false_ne_true (invalid.symm.trans (ok.mp t)))

noncomputable def coordinate : List Nat → Nat → Nat
  | [] => fun _ => 0
  | a::r => fun i => match i with
    | 0 => a
    | j+1 => coordinate r j

/-- Coordinates are in thousandths of the layout unit. -/
noncomputable def east := coordinate [0,2500,500,1500,4000,1500,500,1000,2000,2000,3000,2000,1000,
  0,3000,3500,3500,1500,2500,2500]

noncomputable def north := coordinate [870,0,3480,1740,2610,3480,1740,2610,2610,4350,870,870,870,2610,
  2610,3480,1740,0,1740,3480]

theorem twentySpacing : spacingTest 20 1000 east north = true := rfl

theorem twentyExtent : each (extentTest 20 9062100 east north) twentyRows = true := rfl

theorem twentyLayout : Packed 20 1 east north ∧ Spaced 20 1000 east north ∧
    CheckDiameter 20 4000 (listed twentyRows) east north := by
  refine ⟨oneLayer (by decide) twentySpacing,?_,?_⟩
  · intro i j hi hj h
    rw [readSpacing twentySpacing hi hj h]
    exact ⟨rfl,rfl⟩
  · intro w _ inc i j hi hj left right
    exact Nat.le_trans (readExtent twentyExtent inc _ _ hi hj left right) (by decide)

noncomputable def projectX : Word → Word
  | [] => []
  | a::u => (a.1,false)::projectX u

def CssPresentation (n : Nat) (C : Word → Bool) : Prop :=
  ∃ G, Generated n C G ∧ Checks n C G ∧
    ∀ a : Word, a.length = n → G a = true →
      projectX a = a ∨ projectX a = identityWord n

theorem projectLength (x : Word) : (projectX x).length = x.length := by
  induction x with
  | nil => rfl
  | cons a x ih => exact congrArg Nat.succ ih

theorem projectSum (a b : Word) (len : a.length = b.length) :
    projectX (translate a b) = translate (projectX a) (projectX b) := by
  induction a generalizing b with
  | nil => rfl
  | cons p a ih =>
    cases b with
    | nil => exact False.elim (Nat.ne_of_gt (Nat.zero_lt_succ _) len)
    | cons q b => exact congrArg (List.cons (p.1 ^^ q.1,false)) (ih b (Nat.succ.inj len))

theorem cssProjection {n : Nat} {C : Word → Bool}
    (unit : C (identityWord n) = true) (group : Closed n C)
    (css : CssPresentation n C) :
    ∀ a : Word, a.length = n → C a = true → C (projectX a) = true := by
  obtain ⟨G,gen,inc,pure⟩ := css
  have zero : projectX (identityWord n) = identityWord n := by
    clear unit group gen inc pure
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (List.cons neutral) ih
  apply gen (fun a => C (projectX a) = true) (zero.symm ▸ unit)
  intro a b la lb ha hb
  have yes : C (projectX a) = true := by
    cases pure _ la ha with
    | inl t => rw [t]; exact inc _ la ha
    | inr t => rw [t,unit]
  rw [projectSum _ _ (la.trans lb.symm),group _ _ ((projectLength a).trans la)
    ((projectLength b).trans lb) yes,hb]

/-- Row three has an X projection that anticommutes with the last row.
    Even a change of generating set cannot make this group CSS. -/
theorem twentyMixed : ¬ CssPresentation 20 (rowSpan twentyRows) := by
  intro css
  obtain ⟨unit,group,inc⟩ := spanData checkedWidth
  let a := twentyRows.tail.tail.headD []
  have h : listed twentyRows a = true := rfl
  have proj := cssProjection unit group css _ (matrixWidth checkedWidth h)
    (inc _ (matrixWidth checkedWidth h) h)
  have miss : silent twentyRows (projectX a) = false := rfl
  have good := memberNormal (spanCommutes checkedWidth checkedSelf) _
    ((projectLength _).trans (matrixWidth checkedWidth h)) proj
  exact Bool.false_ne_true (miss.symm.trans ((testSilent checkedWidth).mpr good))

/-- Explicit mixed-Pauli boundary, including the geometry, generator cap,
    group size, both distance directions and the strict score comparison. -/
theorem twentyBoundary :
    Stabilizer 20 5 (rowSpan twentyRows) (listed twentyRows) ∧
    mass 20 (rowSpan twentyRows) = 2^18 ∧ 2+18 = 20 ∧
    (∀ a, listed twentyRows a = true → weight a ≤ 4) ∧
    Packed 20 1 east north ∧ Spaced 20 1000 east north ∧
    CheckDiameter 20 4000 (listed twentyRows) east north ∧
    ¬ CssPresentation 20 (rowSpan twentyRows) ∧
    LogicalAt 20 (rowSpan twentyRows) 5 ∧ 2*(5*5) > 2*20 := by
  obtain ⟨unit,group,inc⟩ := spanData checkedWidth
  obtain ⟨packed,space,diam⟩ := twentyLayout
  exact ⟨⟨unit,group,spanCommutes checkedWidth checkedSelf,rowGenerated checkedWidth,
    inc,twentyLower⟩,rowCount checkedWidth checkedRank,rfl,
    fun _ h => of_decide_eq_true (eachListed checkedWeight h),packed,space,diam,
    twentyMixed,twentyUpper,by decide⟩

/-- A uniform factor for mixed weight-four checks, even on one layer,
    is at least five halves. This does not assert optimality. -/
theorem mixedObstruction (a b : Nat)
    (bound : ∀ (n k m d : Nat) (C G : Word → Bool) (x y : Nat → Nat),
      Stabilizer n d C G → mass n C = 2^m → k+m = n →
      (∀ s, G s = true → weight s ≤ 4) →
      Packed n 1 x y → Spaced n 1000 x y → CheckDiameter n 4000 G x y →
      (¬ CssPresentation n C) → LogicalAt n C d → b * (k*(d*d)) ≤ a*n) :
    5*b ≤ 2*a := by
  obtain ⟨code,rank,size,rows,points,space,diam,mixed,wit,_⟩ := twentyBoundary
  have t := bound _ _ _ _ _ _ _ _ code rank size rows points space diam mixed wit
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 10)
  rw [← reassoc,← reassoc,Nat.mul_comm 50,Nat.mul_comm 20]
  exact t

/-! ## How many binary probes can lie in a subspace?

On restriction to a neutral first site, each available X or Z direction
doubles the number of words. No basis for the subspace is needed.
-/

theorem unitScan (n : Nat) (D : Word → Bool) :
    units n D = scanProbes false n (fun e => flag (D e)) :=
  wordsEq fun _ _ => flagBoth _ _

theorem unitPeel (n : Nat) (D : Word → Bool) :
    units (n+1) D = units n (fun s => D (neutral::s)) +
      (flag (D (flipX::identityWord n)) + flag (D (flipZ::identityWord n))) := by
  rw [unitScan,unitScan,scanNext]
  unfold headProbes
  rw [show flag false = 0 from rfl,Nat.zero_mul,Nat.add_zero]

theorem prependMember {n : Nat} {D : Word → Bool} (hd : Closed (n+1) D)
    {a b : Letter} {s : Word} (ls : s.length = n)
    (ha : D (a::identityWord n) = true) (hb : D (b::s) = true) :
    D (addLetter a b :: s) = true := by
  have t := (hd (a::identityWord n) (b::s) (congrArg Nat.succ (identityLength _)) (congrArg Nat.succ ls) ha).trans hb
  have z := sumZero s
  rw [ls] at z
  change D (addLetter a b :: translate (identityWord n) s) = true at t
  rw [z] at t
  exact t

theorem headRank {n : Nat} {D : Word → Bool} (hd : Closed (n+1) D) (s : Word)
    (ls : s.length = n) :
    2 ^ (flag (D (flipX::identityWord n)) + flag (D (flipZ::identityWord n))) *
      flag (D (neutral::s)) ≤ letters (fun a => flag (D (a::s))) := by
  cases h : D (neutral::s) with
  | false =>
    rw [show flag false = 0 from rfl,Nat.mul_zero]
    exact Nat.zero_le _
  | true =>
    unfold letters
    dsimp only
    rw [h]
    cases x : D (flipX::identityWord n) with
    | false =>
      cases z : D (flipZ::identityWord n) with
      | false =>
        cases D (flipX::s) <;> cases D (flipZ::s) <;> cases D (flipY::s) <;> decide
      | true =>
        have t : D (flipZ::s) = true := prependMember hd ls z h
        rw [t]
        cases D (flipX::s) <;> cases D (flipY::s) <;> decide
    | true =>
      have u : D (flipX::s) = true := prependMember hd ls x h
      rw [u]
      cases z : D (flipZ::identityWord n) with
      | false => cases D (flipZ::s) <;> cases D (flipY::s) <;> decide
      | true =>
        have v : D (flipZ::s) = true := prependMember hd ls z h
        have y : D (flipY::s) = true := prependMember hd ls x v
        rw [v,y]
        exact Nat.le_refl _

theorem unitRank {n : Nat} {D : Word → Bool} (unit : D (identityWord n) = true)
    (group : Closed n D) : 2^units n D ≤ mass n D := by
  induction n generalizing D with
  | zero =>
    change 1 ≤ flag (D [])
    change D [] = true at unit
    rw [unit]
    exact Nat.le_refl _
  | succ n ih =>
    let U (s : Word) := D (neutral::s)
    have closed : Closed n U := fun r s lr ls t =>
      group (neutral::r) (neutral::s) (congrArg Nat.succ lr) (congrArg Nat.succ ls) t
    have small := ih (D := U) unit closed
    rw [unitPeel,← powerCombine,Nat.mul_comm]
    apply Nat.le_trans (Nat.mul_le_mul_left _ small)
    unfold mass
    rw [← wordsMul]
    exact wordsLe (n := n) (headRank group)

end QuantumBounds

namespace QuantumBounds

/-! ## Unit syndromes at distance five

All errors of weight at most two with a given one-bit syndrome belong
to a single coset. Adjoining one of them suffices to cover all of them. -/

noncomputable def pulse (t : Nat) (f : Nat → Word) (i : Nat) :=
  lone t (fun e => decide (weight e ≤ 2)) f i

def Resolves (n t : Nat) (C : Word → Bool) (f : Nat → Word) : Prop :=
  ∀ e : Word, e.length = n → weight e ≤ 4 →
    (∀ j, j < t → sign (f j) e = false) → C e = true

theorem resolveTests {n t d : Nat} {C G H : Word → Bool} {f : Nat → Word}
    (gen : Generated n C G) (det : Detects n d C) (dist : 5 ≤ d)
    (inc : Included n G H) (mon : Monitors n t H f) : Resolves n t C f :=
  fun e l w ok => det e l (Nat.lt_of_le_of_lt w dist)
    (normalFromChecks gen (fun a la ga => mon e ok a la (inc a la ga)))

theorem pulsePair {n t i : Nat} {C : Word → Bool} {f : Nat → Word} {x y : Word}
    (test : Resolves n t C f) (hi : i < t)
    (lx : x.length = n) (ly : y.length = n)
    (u : pulse t f i x = true) (v : pulse t f i y = true) : C (translate x y) = true := by
  obtain ⟨wx,sx⟩ := boolPair.mp u
  obtain ⟨wy,sy⟩ := boolPair.mp v
  obtain ⟨cx,hx⟩ := boolPair.mp sx
  obtain ⟨cy,hy⟩ := boolPair.mp sy
  have length := lx.trans ly.symm
  have tri := metricTriangle true length
  rw [pauliLength,pauliLength,pauliLength] at tri
  have small : weight x + weight y ≤ 2+2 :=
    Nat.add_le_add (of_decide_eq_true wx) (of_decide_eq_true wy)
  apply test _ ((sumLength _ _).trans lx) (Nat.le_trans tri small)
  intro j hj
  rw [signalRight _ _ _ length]
  cases (inferInstance : Decidable (i = j)) with
  | isTrue e => subst j; rw [hx,hy]; rfl
  | isFalse ne =>
    rw [singleResponse (of_decide_eq_true cx) hi hx _ hj ne,
      singleResponse (of_decide_eq_true cy) hi hy _ hj ne]
    rfl

theorem addPulse {n t i q : Nat} {C D : Word → Bool} {f : Nat → Word}
    (test : Resolves n t C f) (hi : i < t)
    (group : Closed n D) (inc : Included n C D) (size : mass n D = 2^q) :
    ∃ B z, Closed n B ∧ Included n D B ∧ z ≤ q+1 ∧ mass n B = 2^z ∧
      Included n (pulse t f i) B := by
  cases missingCheck n (pulse t f i) D with
  | inl done =>
    exact ⟨D,q,group,fun _ _ h => h,Nat.le_succ _,size,done⟩
  | inr ex =>
    obtain ⟨x,lx,px,new⟩ := ex
    refine ⟨extend x D,q+1,extendClosed group lx,extendIncludes _ _ _,Nat.le_refl _,?_,?_⟩
    · rw [extendSize group lx new,size,Nat.pow_succ]
    intro y ly py
    exact eitherBool.mpr (Or.inr (inc _ ((sumLength _ _).trans lx)
      (pulsePair test hi lx ly px py)))

def Covers (n t : Nat) (C D : Word → Bool) (f : Nat → Word) : Prop :=
  Included n C D ∧ Closed n D ∧ ∀ i, i < t → Included n (pulse t f i) D

theorem pulseSpace {n t m : Nat} {C : Word → Bool} {f : Nat → Word}
    (group : Closed n C) (size : mass n C = 2^m)
    (test : Resolves n t C f) : ∃ D q, Covers n t C D f ∧ q ≤ m+t ∧ mass n D = 2^q := by
  have build (r : Nat) (hr : r ≤ t) :
      ∃ D q, Included n C D ∧ Closed n D ∧ q ≤ m+r ∧ mass n D = 2^q ∧
        ∀ i, i < r → Included n (pulse t f i) D := by
    induction r with
    | zero =>
      exact ⟨C,m,fun _ _ h => h,group,Nat.le_refl _,size,
        fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
    | succ r ih =>
      obtain ⟨D,q,inc,closed,lim,card,stored⟩ := ih (Nat.le_of_succ_le hr)
      obtain ⟨B,z,hb,db,cost,sz,top⟩ := addPulse (i := r) test hr closed inc card
      refine ⟨B,z,fun x l h => db _ l (inc x l h),hb,Nat.le_trans cost (Nat.succ_le_succ lim),sz,?_⟩
      · intro i hi
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
        | inl l => exact fun x lx hx => db x lx (stored i l x lx hx)
        | inr e => subst i; exact top
  obtain ⟨D,q,inc,closed,cost,card,stored⟩ := build t (Nat.le_refl _)
  exact ⟨D,q,⟨inc,closed,stored⟩,cost,card⟩

theorem captured {n t : Nat} {C D : Word → Bool} {f : Nat → Word}
    (test : Resolves n t C f) (cover : Covers n t C D f) {e : Word} (le : e.length = n)
    (w : weight e ≤ 2) (low : total t (response f e) ≤ 1) : D e = true := by
  cases Nat.eq_zero_or_pos (total t (response f e)) with
  | inl z =>
    apply cover.1 _ le (test _ le (Nat.le_trans w (by decide)) _)
    intro i hi
    cases h : sign (f i) e with
    | false => rfl
    | true =>
      have t := someResponse hi h
      rw [z] at t
      exact False.elim (Nat.not_succ_le_zero _ t)
  | inr p =>
    have h := Nat.le_antisymm low p
    obtain ⟨i,hi,bit⟩ := singleIndex h
    exact cover.2.2 i hi _ le
      (boolPair.mpr ⟨decide_eq_true w,boolPair.mpr ⟨decide_eq_true h,bit⟩⟩)

theorem shortProbe {e : Word} (p : probe false e = true) : weight e ≤ 2 :=
  Nat.le_trans (metricLower false e) (Nat.le.step (Nat.le_of_eq (of_decide_eq_true p)))

theorem unmarkedRows {n t i : Nat} {C D E : Word → Bool} {f : Nat → Word}
    (test : Resolves n t C f) (cover : Covers n t C D f)
    {e : Word} (le : e.length = n) (p : probe false e = true) (miss : D e = false)
    (two : total t (response f e) = 2) (hi : i < t) (hy : sign (f i) e = true) :
    marked n t (eligible false E) f i = 0 := by
  cases Nat.eq_zero_or_pos (marked n t (eligible false E) f i) with
  | inl z => exact z
  | inr z =>
    obtain ⟨x,lx,q,hx,hix⟩ := markedProbe z
    have px : probe false x = true := (boolPair.mp q).1
    have len := lx.trans le.symm
    have eq : total t (response f (translate x e)) + total t (response f x) =
        total t (response f e) := by
      rw [← totalAdd]
      apply totalEq
      intro j hj
      unfold response
      rw [signalRight _ _ _ len]
      cases (inferInstance : Decidable (i = j)) with
      | isTrue h => subst j; rw [hix,hy]; rfl
      | isFalse ne =>
        rw [singleResponse hx hi hix _ hj ne,Bool.false_xor]
        exact Nat.add_zero _
    rw [hx,two] at eq
    have low : total t (response f (translate x e)) ≤ 1 := Nat.le_of_eq (Nat.succ.inj eq)
    have cx := captured test cover lx (shortProbe px) (Nat.le_of_eq hx)
    have cxe := captured test cover ((sumLength _ _).trans lx)
      (Nat.le_trans (metricLower false _) (smallPair len px p)) low
    rw [cover.2.1 _ _ lx le cx,miss] at cxe
    exact False.elim (Bool.false_ne_true cxe)

theorem twoCredits {n t : Nat} (w : Nat) (E : Word → Bool) {C D : Word → Bool}
    {f : Nat → Word} (test : Resolves n t C f) (cover : Covers n t C D f)
    {e : Word} (le : e.length = n) (p : probe false e = true) (miss : D e = false)
    (two : total t (response f e) = 2) :
    2 ≤ total t (credit n t w (eligible false E) f e) := by
  apply Nat.le_trans (Nat.le_of_eq two.symm)
  apply totalLe
  intro i hi
  cases hit : sign (f i) e with
  | false => unfold response; rw [hit]; exact Nat.zero_le _
  | true =>
    unfold credit
    rw [ite_eq_left (unmarkedRows (E := E) test cover le p miss two hi hit),
      p,show flag true = 1 from rfl,Nat.one_mul]
    exact Nat.le_refl _

/-! ## Restriction of an enlarged test space

Keep the intermediate group used to remove one- and two-letter
degeneracies. Its intersection with the retained space has at most
one element. Each added unit increases this intersection by at most
a factor of two, even though the ambient space may be much larger.
-/

noncomputable def meet (D B : Word → Bool) (x : Word) : Bool := D x && B x

theorem meetClosed {n : Nat} {D B : Word → Bool} (hd : Closed n D) (hb : Closed n B) :
    Closed n (meet D B) := by
  intro x y lx ly h
  obtain ⟨hx,hb'⟩ := boolPair.mp h
  unfold meet
  rw [hd x y lx ly hx, hb x y lx ly hb']

theorem massMono {n : Nat} {D B : Word → Bool} (h : Included n D B) :
    mass n D ≤ mass n B := by
  apply wordsLe
  intro x lx
  cases t : D x with
  | false => exact Nat.zero_le _
  | true => rw [h _ lx t]; exact Nat.le_refl _

theorem meetInitial {n : Nat} {D B : Word → Bool} (h : Transverse n D B) :
    mass n (meet D B) ≤ 1 := by
  have cmp : Included n (meet D B) (fits (fun _ => false)) := by
    intro x lx s
    obtain ⟨a,b⟩ := boolPair.mp s
    rw [h.2 _ lx a b]
    exact fitZero _ _
  have small := massMono cmp
  rw [fitMass] at small
  change _ ≤ 4 ^ total n (fun _ => 0) at small
  rw [totalConst,Nat.zero_mul] at small
  exact small

theorem meetStep {n : Nat} {D B : Word → Bool} {a : Word} (hd : Closed n D)
    (hb : Closed n B) (la : a.length = n) (ba : B a = true) (new : D a = false) :
    mass n (meet (extend a D) B) ≤ mass n (meet D B) * 2 := by
  have fresh : meet D B a = false := by unfold meet; rw [new]; rfl
  rw [← extendSize (meetClosed hd hb) la fresh]
  apply massMono
  intro x lx hx
  obtain ⟨inc,bx⟩ := boolPair.mp hx
  apply eitherBool.mpr
  cases eitherBool.mp inc with
  | inl c => exact Or.inl (boolPair.mpr ⟨c,bx⟩)
  | inr e => exact Or.inr (boolPair.mpr ⟨e,(hb a x la lx ba).trans bx⟩)

theorem sparseUnits {n q : Nat} {H : Word → Bool}
    (closed : Closed n H) (size : mass n H ≤ 2^q) :
    units n H ≤ q := by
  cases Nat.eq_zero_or_pos (units n H) with
  | inl z => rw [z]; exact Nat.zero_le _
  | inr p =>
    obtain ⟨x,lx,hx⟩ := wordsFind (Nat.ne_of_gt p)
    have pass : eligible false H x = true := by
      cases h : eligible false H x with
      | true => rfl
      | false => rw [h] at hx; exact False.elim (hx rfl)
    have h := (boolPair.mp pass).2
    have e := (closed _ _ lx lx h).trans h
    rw [selfSum,lx] at e
    have le := Nat.le_trans (unitRank e closed) size
    apply powerCancel
    rw [← powerSquare,← powerSquare]
    exact Nat.mul_le_mul le le

def Savings (n u l : Nat) (B : Word → Bool) (t : Nat) (H : Word → Bool) : Prop :=
  ∃ f, Monitors n t H f ∧ volumeUsed n t f + 2*(2*n) + u*l ≤ (u+1)*t + 2*units n B

theorem initialSavings {n u j : Nat} {C A H B : Word → Bool}
    (stage : Stage n (u+1) (0+units n A) 2 C A j H B) :
    Savings n u 0 B j H := by
  obtain ⟨f,mon,_,funds⟩ := stage.2.2.2
  have cap : units n A ≤ 2*n := by
    apply Nat.le_trans _ (Nat.le_of_eq (probeMass false n))
    exact massMono (fun _ _ h => (boolPair.mp h).1)
  refine ⟨f,mon,?_⟩
  rw [Nat.mul_zero,Nat.add_zero]
  apply cancelSum (2*n)
  rw [Nat.zero_add] at funds
  have h := Nat.le_trans funds (Nat.add_le_add_left (Nat.add_le_add_right cap (2*units n B)) _)
  rw [Nat.succ_mul 2 (2*n),← Nat.add_assoc,Nat.add_comm (_ + _) (2*n),
      Nat.add_left_comm ((u+1)*j) (2*n)] at h
  exact h

theorem moreSavings {n u j l v : Nat} {H B : Word → Bool}
    (old : Savings n u l B j H)
    {a : Word} (la : a.length = n) (cost : lengthOf false a + u*v ≤ u+1) :
    Savings n u (l+v) B (j+1) (extend a H) := by
  obtain ⟨f,mon,funds⟩ := old
  refine ⟨put f j a,putMonitors mon la,?_⟩
  unfold volumeUsed
  rw [putExposure j f a (exposure n false),binaryExposure la,
      Nat.add_right_comm _ (lengthOf false a),Nat.mul_add u l v,weave,
      Nat.mul_succ (u+1) j,Nat.add_right_comm _ (u+1)]
  exact Nat.add_le_add funds cost

theorem settleSavings {n u j l : Nat} {B : Word → Bool} {f : Nat → Word}
    (ok : Distinct n j (eligible false B) f)
    (funds : volumeUsed n j f + 2*(2*n) + u*l ≤ (u+1)*j + 2*units n B) :
    2*(2*n) + u*l ≤ (u+2)*j := by
  have inc : Included n (eligible false B) (probe false) := fun _ _ h => (boolPair.mp h).1
  have paid := Nat.le_trans funds (Nat.add_le_add_left (signalCount ok inc) ((u+1)*j))
  rw [Nat.add_left_comm ((u+1)*j)] at paid
  rw [Nat.succ_mul (u+1) j]
  rw [Nat.add_assoc (volumeUsed n j f)] at paid
  exact cancelSum _ paid

def Growing (n u : Nat) (B : Word → Bool) (t : Nat) (H : Word → Bool) : Prop :=
  ∃ l, Savings n u l B t H ∧ mass n (meet H B) ≤ 2^l

theorem growUnit {n u j : Nat} {B H D : Word → Bool}
    (hb : Closed n B) (hh : Closed n H) (cur : Growing n u B j H)
    {a : Word} (la : a.length = n) (ha : eligible false (meet D B) a = true) (new : H a = false) :
    Growing n u B (j+1) (extend a H) := by
  obtain ⟨single,pair⟩ := boolPair.mp ha
  have ba : B a = true := (boolPair.mp pair).2
  obtain ⟨l,saved,card⟩ := cur
  refine ⟨l+1,moreSavings saved la ?_,?_⟩
  · rw [of_decide_eq_true single,Nat.mul_one,Nat.add_comm]
    exact Nat.le_refl _
  · rw [Nat.pow_succ]
    exact Nat.le_trans (meetStep hh hb la ba new) (Nat.mul_le_mul_right _ card)

/-- Test rows from the larger group may be used for a second
    syndrome count. They need only contain the original checks in
    their span. Commutativity of the enlarged group is not used. -/
theorem restrictionBound {n d u j q : Nat} {C G A B J D : Word → Bool}
    (gen : Generated n C G) (det : Detects n d C) (dist : 3 ≤ d) (checks : Checks n C G)
    (stage : Stage n (u+1) (0+units n A) 2 C A j J B) (safe : SafeThrough n 2 C B)
    (inc : Included n C D) (group : Closed n D) (rank : mass n D = 2^q)
    (sparse : ∀ a : Word, a.length = n → G a = true → lengthOf false a ≤ u+1) :
    2*(2*n) + u*units n (meet D B) ≤ (u+2)*q := by
  have hb := stage.2.1.1
  have start : SubgroupOf n D j J :=
    ⟨stage.1.1,stage.1.2.1,fun a la ha => inc a la (stage.1.2.2.1 a la ha),stage.1.2.2.2⟩
  have use : Included n (eligible false (meet D B)) D :=
    fun _ _ h => (boolPair.mp (boolPair.mp h).2).1
  have seed : Growing n u B j J := ⟨0,initialSavings stage,meetInitial stage.2.1⟩
  obtain ⟨r,H,part,⟨l,cost,card⟩,done⟩ :=
    spanExtension rank group use (Growing n u B)
      (fun _ _ h old _ la ha new => growUnit hb h.2.1 old la ha new) start seed
  have small : units n (meet D B) ≤ l := by
    apply Nat.le_trans _ (sparseUnits (meetClosed part.2.1 hb) card)
    apply massMono
    intro a la ha
    exact boolPair.mpr ⟨(boolPair.mp ha).1,
      boolPair.mpr ⟨done _ la ha,(boolPair.mp (boolPair.mp ha).2).2⟩⟩
  have cg : Included n G D := fun a la ha => inc _ la (checks _ la ha)
  obtain ⟨t,K,sub,⟨f,mon,funds⟩,all⟩ :=
    spanExtension rank group cg (Savings n u l B)
      (fun _ _ _ old _ la ga _ => moreSavings (v := 0) old la
        (by rw [Nat.mul_zero,Nat.add_zero]; exact sparse _ la ga)) part cost
  have ok := distinguish gen det dist all hb (full := false) safe mon
  apply Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left u small) (2*(2*n)))
  exact Nat.le_trans (settleSavings ok funds) (Nat.mul_le_mul_left _ (boundedRank rank sub))

theorem outsidePayment {n t u : Nat} {C D : Word → Bool} (E : Word → Bool) {f : Nat → Word}
    (hu : 2 ≤ u) (test : Resolves n t C f) (cover : Covers n t C D f)
    {e : Word} (le : e.length = n) (p : probe false e = true) (miss : D e = false) :
    2*(u+1) ≤ u * total t (response f e) + total t (credit n t (u+1) (eligible false E) f e) := by
  have high : 2 ≤ total t (response f e) := by
    cases Nat.lt_or_ge (total t (response f e)) 2 with
    | inr h => exact h
    | inl low =>
      have x := captured test cover le (shortProbe p) (Nat.le_of_lt_succ low)
      exact False.elim (Bool.false_ne_true (miss.symm.trans x))
  rw [Nat.mul_succ,Nat.mul_comm 2 u]
  cases Nat.eq_or_lt_of_le high with
  | inl eq =>
    exact Nat.add_le_add (Nat.mul_le_mul_left _ high)
      (twoCredits _ E test cover le p miss eq.symm)
  | inr more =>
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    apply Nat.le_trans _ (Nat.mul_le_mul_left u more)
    rw [Nat.mul_succ u 2]
    exact Nat.add_le_add_left hu _

theorem removedCost {n t : Nat} {A B E : Word → Bool} {f : Nat → Word}
    (ok : LayersOfTests n t A B E f) {e : Word} (le : e.length = n)
    (p : probe false e = true) (b : B e = false) : 3 ≤ outlay t f A B E e := by
  have c : E e = false := by
    cases t : E e with
    | false => rfl
    | true => exact False.elim (Bool.false_ne_true (b.symm.trans (ok.1 e le t)))
  unfold outlay losses loss
  rw [p,show flag true = 1 from rfl,totalMul,Nat.one_mul,b,c]
  cases a : A e with
  | false => exact Nat.le_add_left _ _
  | true => exact Nat.add_le_add_right (ok.2.2.1 e le (boolPair.mpr ⟨p,a⟩)) 2

theorem fivePayment {n t u : Nat} {C D A B E : Word → Bool} {f : Nat → Word}
    (hu : 2 ≤ u) (test : Resolves n t C f) (cover : Covers n t C D f)
    (ok : LayersOfTests n t A B E f) (e : Word) (le : e.length = n) :
    2*(u+1)*flag (probe false e) ≤ u * outlay t f A B E e +
      total t (credit n t (u+1) (eligible false E) f e) + flag (eligible false (meet D B) e) := by
  cases p : probe false e with
  | false => rw [show flag false = 0 from rfl, Nat.mul_zero]; exact Nat.zero_le _
  | true =>
    rw [show flag true = 1 from rfl,Nat.mul_one]
    cases inside : D e with
    | true =>
      cases b : B e with
      | true =>
        have h := probePayment (Nat.le_trans (by decide : 1 ≤ 2) hu) ok e le
        rw [p,show flag true = 1 from rfl,Nat.mul_one] at h
        unfold eligible meet
        rw [Nat.mul_succ,p,inside,b]
        exact Nat.succ_le_succ h
      | false =>
        apply Nat.le_trans _ (Nat.le_add_right _ _)
        apply Nat.le_trans _ (Nat.le_add_right _ _)
        apply Nat.le_trans _ (Nat.mul_le_mul_left u (removedCost ok le p b))
        rw [Nat.mul_succ,Nat.mul_succ u 2,Nat.mul_comm 2 u]
        exact Nat.add_le_add_left hu _
    | false =>
      apply Nat.le_trans _ (Nat.le_add_right _ _)
      apply Nat.le_trans (outsidePayment E hu test cover le p inside)
      unfold outlay
      rw [p,show flag true = 1 from rfl,totalMul,Nat.one_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left u (Nat.le_add_right _ _)) _

theorem balanceFive {n t u : Nat} {C D A B E : Word → Bool} {f : Nat → Word}
    (hu : 2 ≤ u) (test : Resolves n t C f) (cover : Covers n t C D f)
    (ok : LayersOfTests n t A B E f)
    (cap : ∀ i, i < t → exposure n false (f i) ≤ u+1)
    (funds : volumeUsed n t f + 3*(2*n) ≤ (u+1)*t + (units n A + units n B + units n E)) :
    2*(u+1)*(2*n) ≤ (u+1)*((u+1)*t) + units n (meet D B) := by
  have pay := wordsLe (fivePayment hu test cover ok)
  rw [wordsMul,wordsAdd,wordsAdd,wordsMul] at pay
  have price := Nat.le_trans pay (Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_left u (outlayBound funds))
      (creditBound cap (shrinkDistinct ok.1 ok.2.2.2.1))) _)
  rw [Nat.succ_mul u]
  rw [show words n (fun e => flag (probe false e)) = 2*n from probeMass false n] at price
  exact price

theorem combineFive {u w m K t q U : Nat}
    (first : 2*w*K ≤ w*(w*t)+U) (second : 2*K + u*U ≤ (w+1)*q)
    (test : t ≤ m) (cost : q ≤ m+t) :
    (u*(2*w)+2)*K ≤ (u*(w*w)+(w+1)*2)*m := by
  have bound := Nat.le_trans first
    (Nat.add_le_add_right (Nat.mul_le_mul_left w (Nat.mul_le_mul_left w test)) U)
  have size := Nat.le_trans second
    (Nat.mul_le_mul_left _ (Nat.le_trans cost (Nat.add_le_add_left test m)))
  rw [distribute,distribute,reassoc u (2*w) K,reassoc u (w*w) m,reassoc w w m,
      reassoc (w+1) 2 m,twice m]
  apply Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left u bound) (2*K))
  rw [Nat.mul_add,Nat.add_assoc,Nat.add_comm (u*U)]
  exact Nat.add_le_add_left size _

/-- At distance five, use the same generator family in two counts.
    A unit charged to the enlarged space in the first count costs
    one incidence instead of w in the second. -/
theorem binaryFive {n d m w : Nat} {C G : Word → Bool}
    (code : Stabilizer n d C G) (rank : mass n C = 2^m) (dist : 5 ≤ d) (cap : 4 ≤ w)
    (sparse : ∀ a : Word, a.length = n → G a = true → lengthOf false a ≤ w) :
    ((w-1)*(2*w)+2)*(2*n) ≤ ((w-1)*(w*w)+(w+1)*2)*m := by
  cases w with
  | zero => exact False.elim (Nat.not_le_of_lt (by decide : 0 < 4) cap)
  | succ u =>
    obtain ⟨unit,group,_,gen,checks,det⟩ := code
    obtain ⟨A,B,E,t,H,steps⟩ :=
      threeStages (Nat.le_refl 2) cap unit group checks rank sparse
    have screen := steps.1
    have le := steps.2.1
    have inc := steps.2.2.1
    obtain ⟨f,mon,rows,funds⟩ := steps.2.2.2.1
    obtain ⟨j,J,stage⟩ := steps.2.2.2.2.2.2
    have ok := testLayers gen det (Nat.le_of_succ_le dist) inc screen mon
    have test := resolveTests gen det dist inc mon
    obtain ⟨D,q,cover,lim,card⟩ := pulseSpace group rank test
    have hu : 2 ≤ u := Nat.le_trans (by decide : 2 ≤ 3) (Nat.le_of_succ_le_succ cap)
    have base := balanceFive hu test cover ok rows funds
    have again := restrictionBound gen det (Nat.le_trans (by decide : 3 ≤ 5) dist)
      checks stage screen.2.2.2.2.2.1 cover.1 cover.2.1 card sparse
    exact combineFive base again le lim

theorem cssFive {n d m w : Nat} {C G : Word → Bool}
    (code : Stabilizer n d C G) (rank : mass n C = 2^m) (dist : 5 ≤ d) (cap : 4 ≤ w)
    (sparse : ∀ a : Word, a.length = n → G a = true → weight a ≤ w)
    (binary : ∀ a : Word, a.length = n → G a = true → ∀ i, i < a.length → symbol a i ≠ flipY) :
    ((w-1)*(2*w)+2)*(2*n) ≤ ((w-1)*(w*w)+(w+1)*2)*m :=
  binaryFive code rank dist cap
    (fun a la ga => (binaryLength a (binary a la ga)).symm ▸ sparse a la ga)

/-- Weight four forces at least 29 physical qubits per three logical
    qubits at distance five and above in the binary setting. -/
theorem weightFourFive {n k d m : Nat} {C G : Word → Bool}
    (code : Stabilizer n d C G) (rank : mass n C = 2^m) (dim : k+m = n) (dist : 5 ≤ d)
    (sparse : ∀ a : Word, a.length = n → G a = true → weight a ≤ 4)
    (binary : ∀ a : Word, a.length = n → G a = true → ∀ i, i < a.length → symbol a i ≠ flipY) :
    29*k ≤ 3*n := by
  have h := cssFive code rank dist (by decide : 4 ≤ 4) sparse binary
  rw [← reassoc] at h
  have step : 26*n ≤ 29*m := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [← reassoc,← reassoc]
    exact h
  apply cancelSum (26*n)
  have both := Nat.add_le_add_right step (29*k)
  rw [← Nat.mul_add,Nat.add_comm m k,dim] at both
  rw [← distribute]
  exact both

/-! ## Distinguishing two binary probes in an unordered pair -/

noncomputable def pointMass (a x : Word) : Nat := pin 0 (lengthOf false (translate a x))

theorem pointTotal (a : Word) : words a.length (pointMass a) = 1 := by
  apply Eq.trans (translateWords a (fun x => pin 0 (lengthOf false x))) _
  apply Eq.trans _ (originEval false a.length (fun _ => 1))
  exact wordsEq fun _ _ => (Nat.mul_one _).symm

theorem pointTest {a x : Word} (len : a.length = x.length)
    (miss : lengthOf false (translate a x) = 0) : a = x := by
  have t := metricZero miss
  rw [sumLength] at t
  exact ((cancelWord a a rfl).symm.trans
    ((congrArg (translate a) (selfSum a)).trans
      ((congrArg (translate a) t.symm).trans (cancelWord a x len))))

theorem unitPartner {p e b : Word} (le : e.length = p.length) (lb : b.length = p.length)
    (pp : probe false p = true) (pe : probe false e = true) (pb : probe false b = true)
    (hit : sign e p = true) (other : sign b p = true) : e = b := by
  cases Nat.eq_zero_or_pos (lengthOf false (translate e b)) with
  | inl z => exact pointTest (le.trans lb.symm) z
  | inr high =>
    have two : words p.length (fun x => pointMass e x + pointMass b x) ≤
        scanProbes false p.length (fun x => flag (sign p x)) := by
      apply wordsLe
      intro x lx
      unfold pointMass pin
      dsimp only
      cases Nat.eq_zero_or_pos (lengthOf false (translate e x)) with
      | inl z =>
        have eq := pointTest (le.trans lx.symm) z
        subst x
        rw [swapWords b e (lb.trans le.symm),ite_eq_left z,ite_eq_right (Nat.ne_of_gt high),
          pe,signSwap _ _ le.symm,hit]
        exact Nat.le_refl _
      | inr t =>
        rw [ite_eq_right (Nat.ne_of_gt t),Nat.zero_add]
        cases Nat.eq_zero_or_pos (lengthOf false (translate b x)) with
        | inl z =>
          have eq := pointTest (lb.trans lx.symm) z
          subst x
          rw [ite_eq_left z,pb,signSwap _ _ lb.symm,other]
          exact Nat.le_refl _
        | inr k => rw [ite_eq_right (Nat.ne_of_gt k)]; exact Nat.zero_le _
    have a := pointTotal e
    have d := pointTotal b
    rw [le] at a
    rw [lb] at d
    rw [wordsAdd,a,d,contacts,of_decide_eq_true pp] at two
    exact False.elim (Nat.not_succ_le_self _ two)

theorem pairUnique {n t : Nat} {f : Nat → Word} {x e y b : Word}
    (lx : x.length = n) (le : e.length = n) (ly : y.length = n) (lb : b.length = n)
    (px : probe false x = true) (pe : probe false e = true)
    (py : probe false y = true) (pb : probe false b = true)
    (hx : total t (response f x) = 1) (he : total t (response f e) = 2)
    (hy : total t (response f y) = 1) (eq : translate x e = translate y b) :
    e = b := by
  have pos : 0 < lengthOf false e := by rw [of_decide_eq_true pe]; exact Nat.zero_lt_one
  obtain ⟨p,lp,pp,hp⟩ := pivot pos
  have lx' := lx.trans le.symm
  have ly' := ly.trans le.symm
  have a : sign x p = false := by
    cases t : sign x p with
    | false => rfl
    | true =>
      have same := unitPartner lp.symm (lx'.trans lp.symm) pp pe px hp t
      rw [same,hx] at he
      exact False.elim (Nat.ne_of_lt (by decide : 1 < 2) he)
  have c : sign y p = false := by
    cases t : sign y p with
    | false => rfl
    | true =>
      have same := unitPartner lp.symm (ly'.trans lp.symm) pp pe py hp t
      rw [same,hy] at he
      exact False.elim (Nat.ne_of_lt (by decide : 1 < 2) he)
  have bit := congrArg (fun s => sign s p) eq
  rw [signSum _ _ _ lx',signSum _ _ _ (ly.trans lb.symm),a,c,hp,
    Bool.false_xor,Bool.false_xor] at bit
  exact unitPartner lp.symm ((lb.trans le.symm).trans lp.symm) pp pe pb hp bit.symm

noncomputable def route (t : Nat) (E : Word → Bool) (f : Nat → Word) (i : Nat) (e x : Word) : Bool :=
  eligible false E x && decide (total t (response f x) = 1) && pulse t f i (translate x e)

noncomputable def claim (n t : Nat) (B E : Word → Bool) (f : Nat → Word) (i : Nat) (e : Word) : Bool :=
  lone t (eligible false B) f i e ||
    ((eligible false E e && decide (total t (response f e) = 2)) &&
      decide (0 < mass n (route t E f i e)))

theorem claimCases {n t i : Nat} {B E : Word → Bool} {f : Nat → Word} {e : Word}
    (q : claim n t B E f i e = true) :
    (eligible false B e = true ∧ pulse t f i e = true) ∨
    (eligible false E e = true ∧ total t (response f e) = 2 ∧
      ∃ x : Word, x.length = n ∧ eligible false E x = true ∧
        total t (response f x) = 1 ∧ pulse t f i (translate x e) = true) := by
  cases eitherBool.mp q with
  | inl alone =>
    obtain ⟨p,h⟩ := boolPair.mp alone
    exact Or.inl ⟨p,boolPair.mpr ⟨decide_eq_true (shortProbe (boolPair.mp p).1),h⟩⟩
  | inr crossed =>
    obtain ⟨eh,used⟩ := boolPair.mp crossed
    obtain ⟨p,h⟩ := boolPair.mp eh
    have pos : 0 < mass n (route t E f i e) := of_decide_eq_true used
    obtain ⟨x,lx,ok⟩ := wordsFind (Nat.ne_of_gt pos)
    have yes : route t E f i e x = true := by
      cases v : route t E f i e x with
      | false => rw [v] at ok; exact False.elim (ok rfl)
      | true => rfl
    obtain ⟨a,b⟩ := boolPair.mp yes
    exact Or.inr ⟨p,of_decide_eq_true h,x,lx,(boolPair.mp a).1,
      of_decide_eq_true (boolPair.mp a).2,b⟩

theorem pulseEqual {n t i h : Nat} {C P : Word → Bool} {f : Nat → Word} {x y : Word}
    (test : Resolves n t C f) (closed : Closed n P) (free : SafeThrough n h C P)
    (hi : i < t) (lx : x.length = n) (ly : y.length = n)
    (px : P x = true) (py : P y = true)
    (sx : pulse t f i x = true) (sy : pulse t f i y = true)
    (small : lengthOf false x + lengthOf false y ≤ h) : x = y := by
  have len := lx.trans ly.symm
  have eq := free _ ((sumLength _ _).trans lx) (pulsePair test hi lx ly sx sy)
    ((closed x y lx ly px).trans py) (Nat.le_trans (metricTriangle false len) small)
  rw [← lx,← selfSum] at eq
  exact (cancelWord x x rfl).symm.trans
    ((congrArg (translate x) eq.symm).trans (cancelWord x y len))

def Separation (n : Nat) (C B E : Word → Bool) : Prop :=
  Included n E B ∧ Closed n B ∧ Closed n E ∧
  SafeThrough n 3 C B ∧ SafeThrough n 4 C E

theorem distinctKinds {n t i : Nat} {C B E : Word → Bool} {f : Nat → Word} {a x e : Word}
    (test : Resolves n t C f) (sep : Separation n C B E) (hi : i < t)
    (la : a.length = n) (lx : x.length = n) (le : e.length = n)
    (qa : eligible false B a = true) (qx : eligible false E x = true)
    (qe : eligible false E e = true)
    (sa : pulse t f i a = true) (sxe : pulse t f i (translate x e) = true) : False := by
  obtain ⟨inc,closed,_,free,_⟩ := sep
  obtain ⟨pa,ba⟩ := boolPair.mp qa
  obtain ⟨px,cx⟩ := boolPair.mp qx
  obtain ⟨pe,ce⟩ := boolPair.mp qe
  have len := lx.trans le.symm
  have eq := pulseEqual test closed free hi la ((sumLength _ _).trans lx)
    ba ((closed _ _ lx le (inc _ lx cx)).trans (inc _ le ce)) sa sxe
    (Nat.add_le_add (Nat.le_of_eq (of_decide_eq_true pa)) (smallPair len px pe))
  have no := oddProbe pa
  rw [eq,oddBitsSum len,oddProbe px,oddProbe pe] at no
  exact Bool.false_ne_true no

/-- A direct singleton or a two-hit column paired with a singleton can
    claim a given row. Two different columns cannot both claim it. -/
theorem claimLimit {n t i : Nat} {C B E : Word → Bool} {f : Nat → Word}
    (test : Resolves n t C f) (sep : Separation n C B E) (hi : i < t) :
    mass n (claim n t B E f i) ≤ 1 := by
  apply atMostOne
  intro e b le lb he hb
  cases claimCases he with
  | inl a =>
    cases claimCases hb with
    | inl c =>
      obtain ⟨pe,be⟩ := boolPair.mp a.1
      obtain ⟨pb,bb⟩ := boolPair.mp c.1
      apply pulseEqual test sep.2.1 sep.2.2.2.1 hi le lb be bb a.2 c.2
      rw [of_decide_eq_true pe,of_decide_eq_true pb]
      decide
    | inr c =>
      obtain ⟨qb,_,y,ly,qy,_,s⟩ := c
      exact False.elim (distinctKinds test sep hi le ly lb a.1 qy qb a.2 s)
  | inr a =>
    obtain ⟨qe,two,x,lx,qx,one,s⟩ := a
    cases claimCases hb with
    | inl c => exact False.elim (distinctKinds test sep hi lb lx le c.1 qx qe c.2 s)
    | inr c =>
      obtain ⟨qb,_,y,ly,qy,one',s'⟩ := c
      obtain ⟨_,_,closed,_,free⟩ := sep
      obtain ⟨px,cx⟩ := boolPair.mp qx
      obtain ⟨pe,ce⟩ := boolPair.mp qe
      obtain ⟨py,cy⟩ := boolPair.mp qy
      obtain ⟨pb,cb⟩ := boolPair.mp qb
      apply pairUnique lx le ly lb px pe py pb one two one'
      exact pulseEqual test closed free hi ((sumLength _ _).trans lx) ((sumLength _ _).trans ly)
        ((closed _ _ lx le cx).trans ce) ((closed _ _ ly lb cy).trans cb) s s'
        (Nat.add_le_add (smallPair (lx.trans le.symm) px pe) (smallPair (ly.trans lb.symm) py pb))

noncomputable def extra (n t : Nat) (B E : Word → Bool) (f : Nat → Word) (e : Word) : Nat :=
  total t (fun i => flag (claim n t B E f i e))

theorem extraBound {n t : Nat} {C B E : Word → Bool} {f : Nat → Word}
    (test : Resolves n t C f) (sep : Separation n C B E) :
    words n (extra n t B E f) ≤ t := by
  unfold extra
  rw [wordsTotal]
  apply Nat.le_trans (m := total t (fun _ => 1))
  · exact totalLe fun _ hi => claimLimit test sep hi
  · rw [totalConst,Nat.one_mul]; exact Nat.le_refl _

theorem claimPaid {n t i : Nat} {B E : Word → Bool} {f : Nat → Word} {e : Word}
    (hi : i < t) (h : claim n t B E f i e = true) : 1 ≤ extra n t B E f e := by
  apply Nat.le_trans _ (atIndex (fun j => flag (claim n t B E f j e)) hi)
  rw [h]
  exact Nat.le_refl _

theorem payOne {n t : Nat} {B E : Word → Bool} {f : Nat → Word} {e : Word}
    (q : eligible false B e = true) (one : total t (response f e) = 1) :
    1 ≤ extra n t B E f e := by
  obtain ⟨i,hi,hit⟩ := singleIndex one
  exact claimPaid hi (eitherBool.mpr (Or.inl
    (boolPair.mpr ⟨q,boolPair.mpr ⟨decide_eq_true one,hit⟩⟩)))

theorem payCross {n t i : Nat} {B E : Word → Bool} {f : Nat → Word} {e : Word}
    (le : e.length = n) (qe : eligible false E e = true) (two : total t (response f e) = 2)
    (hi : i < t) (hy : sign (f i) e = true) (active : 0 < marked n t (eligible false E) f i) :
    1 ≤ extra n t B E f e := by
    obtain ⟨x,lx,q,hx,hix⟩ := markedProbe active
    have len := lx.trans le.symm
    have eq : total t (response f (translate x e)) + total t (response f x) =
        total t (response f e) := by
      rw [← totalAdd]
      apply totalEq
      intro j hj
      unfold response
      rw [signalRight _ _ _ len]
      cases (inferInstance : Decidable (i = j)) with
      | isTrue h => subst j; rw [hix,hy]; rfl
      | isFalse ne =>
        rw [singleResponse hx hi hix _ hj ne,Bool.false_xor]
        exact Nat.add_zero _
    rw [hx,two] at eq
    have low : total t (response f (translate x e)) = 1 := Nat.succ.inj eq
    obtain ⟨j,hj,hit⟩ := singleIndex low
    have small := Nat.le_trans (metricLower false _)
      (smallPair len (boolPair.mp q).1 (boolPair.mp qe).1)
    have bit : pulse t f j (translate x e) = true :=
      boolPair.mpr ⟨decide_eq_true small,boolPair.mpr ⟨decide_eq_true low,hit⟩⟩
    have shown : route t E f j e x = true :=
      boolPair.mpr ⟨boolPair.mpr ⟨q,decide_eq_true hx⟩,bit⟩
    have pos : 0 < mass n (route t E f j e) := by
      apply Nat.pos_of_ne_zero
      intro z
      have u := wordsVanish z x lx
      rw [shown] at u
      exact Nat.zero_ne_one u.symm
    exact claimPaid hj (eitherBool.mpr (Or.inr
      (boolPair.mpr ⟨boolPair.mpr ⟨qe,decide_eq_true two⟩,decide_eq_true pos⟩)))

theorem allCredits {n t : Nat} (w : Nat) {B E : Word → Bool} {f : Nat → Word} {e : Word}
    (le : e.length = n) (qe : eligible false E e = true) (two : total t (response f e) = 2)
    (free : extra n t B E f e = 0) :
    2 ≤ total t (credit n t w (eligible false E) f e) := by
  apply Nat.le_trans (Nat.le_of_eq two.symm)
  apply totalLe
  intro i hi
  cases h : sign (f i) e with
  | false => unfold response; rw [h]; exact Nat.zero_le _
  | true =>
    cases Nat.eq_zero_or_pos (marked n t (eligible false E) f i) with
    | inl z =>
      unfold credit
      rw [ite_eq_left z,(boolPair.mp qe).1,show flag true = 1 from rfl,Nat.one_mul]
      exact Nat.le_refl _
    | inr active =>
      have pay := payCross (B := B) le qe two hi h active
      rw [free] at pay
      exact False.elim (Nat.not_succ_le_zero _ pay)

theorem widePayment {n t u : Nat} {A B E : Word → Bool} {f : Nat → Word}
    (hu : 2 ≤ u) (ok : LayersOfTests n t A B E f) (e : Word) (le : e.length = n) :
    2*(u+1)*flag (probe false e) ≤ u * outlay t f A B E e +
      total t (credit n t (u+1) (eligible false E) f e) + extra n t B E f e := by
  cases p : probe false e with
  | false => rw [show flag false = 0 from rfl, Nat.mul_zero]; exact Nat.zero_le _
  | true =>
    rw [show flag true = 1 from rfl,Nat.mul_one]
    cases Nat.eq_zero_or_pos (extra n t B E f e) with
    | inr pos =>
      have h := probePayment (Nat.le_trans (by decide : 1 ≤ 2) hu) ok e le
      rw [p,show flag true = 1 from rfl,Nat.mul_one] at h
      rw [Nat.mul_succ]
      have fine := Nat.add_le_add h (show 1 ≤ _ from pos)
      exact fine
    | inl z =>
      apply Nat.le_trans _ (Nat.le_add_right _ _)
      have heavy {v r : Nat} (high : 3 ≤ v) : 2*(u+1) ≤ u*v + r := by
        apply Nat.le_trans _ (Nat.le_add_right _ _)
        apply Nat.le_trans _ (Nat.mul_le_mul_left u high)
        rw [Nat.mul_succ,Nat.mul_succ u 2,Nat.mul_comm 2 u]
        exact Nat.add_le_add_left hu _
      cases b : B e with
      | false => exact heavy (removedCost ok le p b)
      | true =>
        have a := ok.2.1 e le b
        have h := ok.2.2.1 e le (boolPair.mpr ⟨p,a⟩)
        unfold outlay losses loss
        rw [p,show flag true = 1 from rfl,totalMul,Nat.one_mul,b,a]
        cases Nat.eq_or_lt_of_le h with
        | inl one =>
          have pay := payOne (E := E) (B := B) (n := n) (boolPair.mpr ⟨p,b⟩) one.symm
          rw [z] at pay
          exact False.elim (Nat.not_succ_le_zero _ pay)
        | inr two =>
          cases c : E e with
          | false => exact heavy (Nat.succ_le_succ two)
          | true =>
            cases Nat.eq_or_lt_of_le two with
            | inr high => exact heavy high
            | inl eq =>
              have price := allCredits (u+1) le (boolPair.mpr ⟨p,c⟩) eq.symm z
              rw [Nat.mul_succ,Nat.mul_comm 2 u]
              exact Nat.add_le_add (Nat.mul_le_mul_left _ two) price

theorem wideTotal {n t u : Nat} {C A B E : Word → Bool} {f : Nat → Word}
    (hu : 2 ≤ u) (test : Resolves n t C f) (sep : Separation n C B E)
    (ok : LayersOfTests n t A B E f)
    (cap : ∀ i, i < t → exposure n false (f i) ≤ u+1)
    (funds : volumeUsed n t f + 3*(2*n) ≤ (u+1)*t + (units n A + units n B + units n E)) :
    2*(u+1)*(2*n) ≤ ((u+1)*(u+1)+1)*t := by
  have pay := wordsLe (widePayment hu ok)
  rw [wordsMul,wordsAdd,wordsAdd,wordsMul] at pay
  have price := Nat.le_trans pay (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left u (outlayBound funds))
      (creditBound cap (shrinkDistinct ok.1 ok.2.2.2.1))) (extraBound test sep))
  rw [distribute,Nat.one_mul,reassoc (u+1) (u+1),Nat.succ_mul u]
  rw [show words n (fun e => flag (probe false e)) = 2*n from probeMass false n] at price
  exact price

/-- At binary check weight five or more, the three removal stages
    can stop at radii one, three and four. Only one extra unit per
    row then suffices for all the remaining two-hit columns. -/
theorem wideRate {n d m w : Nat} {C G : Word → Bool}
    (code : Stabilizer n d C G) (rank : mass n C = 2^m) (dist : 5 ≤ d) (cap : 5 ≤ w)
    (sparse : ∀ a : Word, a.length = n → G a = true → lengthOf false a ≤ w) :
    2*w*(2*n) ≤ (w*w+1)*m := by
  obtain ⟨unit,group,_,gen,checks,det⟩ := code
  obtain ⟨A,B,E,t,H,screen,le,inc,⟨f,mon,rows,funds⟩,sb,se,_⟩ :=
    threeStages (by decide : 2 ≤ 3) cap unit group checks rank sparse
  have sep : Separation n C B E := ⟨screen.2.2.1,screen.1,screen.2.1,sb,se⟩
  have ok := testLayers gen det (Nat.le_of_succ_le dist) inc screen mon
  have test := resolveTests gen det dist inc mon
  cases w with
  | zero => exact False.elim (Nat.not_le_of_lt (by decide : 0 < 5) cap)
  | succ u =>
    have hu := Nat.le_trans (by decide : 2 ≤ 4) (Nat.le_of_succ_le_succ cap)
    exact Nat.le_trans (wideTotal hu test sep ok rows funds)
      (Nat.mul_le_mul_left _ le)

theorem cssWide {n d m w : Nat} {C G : Word → Bool}
    (code : Stabilizer n d C G) (rank : mass n C = 2^m) (dist : 5 ≤ d) (cap : 5 ≤ w)
    (sparse : ∀ a : Word, a.length = n → G a = true → weight a ≤ w)
    (binary : ∀ a : Word, a.length = n → G a = true → ∀ i, i < a.length → symbol a i ≠ flipY) :
    2*w*(2*n) ≤ (w*w+1)*m :=
  wideRate code rank dist cap
    (fun a la ga => (binaryLength a (binary a la ga)).symm ▸ sparse a la ga)

/-! ## Weight parity in a Pauli group

Parity of the number of nonidentity sites has a bilinear correction.
Even checks force even stabilizers. A pure axis with an opposite
cover has an additional linear parity constraint.
-/

noncomputable def oddNumber : Nat → Bool
  | 0 => false
  | n+1 => !oddNumber n

noncomputable def oddSites (s : Word) : Bool := oddNumber (weight s)

theorem oddHead (p : Letter) (s : Word) :
    oddSites (p :: s) = ((p.1 || p.2) ^^ oddSites s) := by
  unfold oddSites
  rw [weight]
  cases p.1 || p.2 <;> cases h : oddNumber (weight s)
  · exact h
  · exact h
  · change (!oddNumber (weight s)) = _
    rw [h]; rfl
  · change (!oddNumber (weight s)) = _
    rw [h]; rfl

theorem quadraticLetter (a b : Letter) :
    ((addLetter a b).1 || (addLetter a b).2) =
      (((a.1 || a.2) ^^ (b.1 || b.2)) ^^ anti a b) := by
  obtain ⟨p,q⟩ := a
  obtain ⟨u,v⟩ := b
  cases p <;> cases q <;> cases u <;> cases v <;> rfl

theorem quadraticSign {r s : Word} (len : r.length = s.length) :
    oddSites (translate r s) = ((oddSites r ^^ oddSites s) ^^ sign r s) := by
  induction r generalizing s with
  | nil =>
    cases s with
    | nil => rfl
    | cons b s => exact False.elim (Nat.ne_of_lt (Nat.zero_lt_succ _) len)
  | cons a r ih =>
    cases s with
    | nil => exact False.elim (Nat.ne_of_gt (Nat.zero_lt_succ _) len)
    | cons b s =>
      change oddSites (addLetter a b :: translate r s) =
        ((oddSites (a::r) ^^ oddSites (b::s)) ^^ (anti a b ^^ sign r s))
      rw [oddHead, quadraticLetter, ih (Nat.succ.inj len), oddHead, oddHead]
      have mix (p q u v : Bool) : ((p ^^ q) ^^ (u ^^ v)) = ((p ^^ u) ^^ (q ^^ v)) := by
        cases p <;> cases q <;> cases u <;> cases v <;> rfl
      rw [mix _ (anti a b), mix (a.1 || a.2)]

def EvenRows (n : Nat) (C : Word → Bool) : Prop :=
  ∀ r : Word, r.length = n → C r = true → oddSites r = false

theorem evenSpan {n : Nat} {C G : Word → Bool}
    (unit : C (identityWord n) = true) (group : Closed n C) (commute : Commuting n C)
    (gen : Generated n C G) (inc : Checks n C G) (even : EvenRows n G) : EvenRows n C := by
  have zero : oddSites (identityWord n) = false := by
    unfold oddSites
    rw [← pauliLength,metricOrigin]
    rfl
  have step : ∀ s : Word, s.length = n → C s = true → C s = true ∧ oddSites s = false := by
    apply gen (fun s => C s = true ∧ oddSites s = false) ⟨unit,zero⟩
    intro a b la lb ha hb
    have h := inc a la ha
    refine ⟨(group a b la lb h).trans hb.1, ?_⟩
    rw [quadraticSign (la.trans lb.symm), commute _ _ la lb h hb.1, even a la ha, hb.2]
    rfl
  exact fun s l h => (step s l h).2

noncomputable def cover (a : Letter) (n : Nat) : Word :=
  Nat.rec [] (fun _ s => a :: s) n

theorem coverLength (a : Letter) (n : Nat) : (cover a n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

def testsAxis (a : Letter) (e : Word) : Prop :=
  ∀ p : Letter, p ∈ e → anti a p = (p.1 || p.2)

theorem linearParity {a : Letter} {e : Word} (pure : testsAxis a e) :
    sign (cover a e.length) e = oddSites e := by
  induction e with
  | nil => rfl
  | cons p e ih =>
    change (anti a p ^^ sign (cover a e.length) e) = _
    rw [oddHead, pure p (.head _), ih (fun q h => pure q (.tail _ h))]

/-- On an axis tested by a stabilizer with full support, crossing
    an odd lower bound yields one extra unit of certified distance. -/
theorem coveredSide {n t : Nat} {C : Word → Bool} {a : Letter}
    (full : C (cover a n) = true) (odd : oddNumber t = true)
    (prior : ∀ e : Word, e.length = n → testsAxis a e →
      normal n C e = true → C e = false → t ≤ weight e)
    (e : Word) (len : e.length = n) (pure : testsAxis a e)
    (norm : normal n C e = true) (logical : C e = false) : t+1 ≤ weight e := by
  cases Nat.eq_or_lt_of_le (prior e len pure norm logical) with
  | inr h => exact h
  | inl h =>
    have zero := normalIff.mp norm _ (coverLength a n) full
    have l := linearParity pure
    rw [len, zero] at l
    exact False.elim (Bool.false_ne_true (l.trans ((congrArg oddNumber h.symm).trans odd)))

noncomputable def allByParity (n : Nat) (b : Bool) : Nat :=
  words n (fun e => sameSign (oddSites e) b)

noncomputable def normalByParity (n : Nat) (C : Word → Bool) (b : Bool) : Nat :=
  words n fun e => flag (normal n C e) * sameSign (oddSites e) b

theorem parityRec (n : Nat) (b : Bool) : allByParity (n+1) (!b) =
    allByParity n (!b) + allByParity n b + (allByParity n b + allByParity n b) := by
  unfold allByParity
  rw [← wordsAdd, ← wordsAdd, ← wordsAdd]
  change words n (fun s => letters fun a => sameSign (oddSites (a::s)) (!b)) = _
  apply wordsEq
  intro s _
  change sameSign (oddSites (neutral::s)) (!b) + sameSign (oddSites (flipX::s)) (!b) +
    (sameSign (oddSites (flipZ::s)) (!b) + sameSign (oddSites (flipY::s)) (!b)) = _
  rw [oddHead, oddHead, oddHead, oddHead]
  cases oddSites s <;> cases b <;> rfl

theorem parityExcess (n : Nat) :
    allByParity n (oddNumber n) = allByParity n (!oddNumber n) + 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have inv (b : Bool) : (!!b) = b := by cases b <;> rfl
    rw [oddNumber, parityRec, parityRec, inv, Nat.pow_succ, Nat.mul_comm _ 2, twice]
    rw [Nat.add_comm (allByParity n (!oddNumber n)) (allByParity n (oddNumber n))]
    rw [Nat.add_assoc (allByParity n _ + _)]
    apply congrArg (fun z => allByParity n (oddNumber n) + allByParity n (!oddNumber n) + z)
    rw [ih, weave]

/-- Counting pairs by translating the error by an even stabilizer. -/
theorem paritySwap {n : Nat} {C : Word → Bool} (even : EvenRows n C) (b : Bool) :
    mass n C * allByParity n b =
      words n (fun e => character n C e (oddSites e ^^ b)) := by
  unfold character
  rw [wordsSwap, Nat.mul_comm, mass, ← wordsMul]
  apply wordsEq
  intro r lr
  rw [Nat.mul_comm]
  have tr := translateWords r (fun e => sameSign (oddSites e) b)
  rw [lr] at tr
  unfold allByParity
  rw [← tr, ← wordsMul]
  apply wordsEq
  intro e le
  cases h : C r with
  | false => rw [show flag false = 0 from rfl, Nat.zero_mul, Nat.zero_mul]
  | true =>
    rw [quadraticSign (lr.trans le.symm), even r lr h, Bool.xor_comm false,
        Bool.xor_false, shiftSign]

theorem parityDifference {n : Nat} {C : Word → Bool}
    (unit : C (identityWord n) = true) (group : Closed n C) (even : EvenRows n C) (b : Bool) :
    allByParity n b + normalByParity n C (!b) = allByParity n (!b) + normalByParity n C b := by
  have prod : mass n C * (allByParity n b + normalByParity n C (!b)) =
      mass n C * (allByParity n (!b) + normalByParity n C b) := by
    rw [Nat.mul_add, Nat.mul_add, paritySwap even, paritySwap even]
    unfold normalByParity
    rw [← wordsMul, ← wordsMul, ← wordsAdd, ← wordsAdd]
    apply wordsEq
    intro e _
    rw [← reassoc, ← reassoc]
    have h := orthogonal group e
    cases oddSites e <;> cases b
    · change character n C e false + _ * 0 = character n C e true + _ * 1
      rw [Nat.mul_zero, Nat.add_zero, Nat.mul_one, h]
    · change character n C e true + _ * 1 = character n C e false + _ * 0
      rw [Nat.mul_zero, Nat.add_zero, Nat.mul_one, h]
    · change character n C e true + _ * 1 = character n C e false + _ * 0
      rw [Nat.mul_zero, Nat.add_zero, Nat.mul_one, h]
    · change character n C e false + _ * 0 = character n C e true + _ * 1
      rw [Nat.mul_zero, Nat.add_zero, Nat.mul_one, h]
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq prod) (massPositive unit))
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq prod.symm) (massPositive unit))

/-- The signed weight excess of the normalizer of an even stabilizer.
    The larger class has the parity of the block length. -/
theorem parityBalance {n : Nat} {C G : Word → Bool}
    (unit : C (identityWord n) = true) (group : Closed n C) (commute : Commuting n C)
    (gen : Generated n C G) (inc : Checks n C G) (even : EvenRows n G) :
    normalByParity n C (oddNumber n) = normalByParity n C (!oddNumber n) + 2^n := by
  have s := evenSpan unit group commute gen inc even
  have h := parityDifference unit group s (oddNumber n)
  rw [parityExcess, Nat.add_assoc, Nat.add_comm (2^n)] at h
  exact sumCancel _ h.symm

end QuantumBounds

namespace QuantumBounds

/-! ## Dual certificates with nonzero entries above the distance

In the two nonnegative channels u and v, the multiplier is u minus v.
Keep the stabilizer size on the v side, and omit it on the u side.
This stronger test is monotone in the size even with a nonempty tail.
-/

theorem smallerPrice {r s cap : Nat} {P N : Nat → Nat → Nat} {u v : Nat → Nat}
    (size : s ≤ cap) (i : Nat) :
    price r s P N u v i ≤ price r cap P N u v i :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ size) _

/-- All entries are checked with the same trial dimension. Each comparison
reads digits in increasing order of significance. The number of digits can
vary by row. Compare only after both entire row sums have been formed. -/
theorem signedRate {n k bad m e d : Nat} {C : Word → Bool} {u v : Nat → Nat}
    (unit : C (identityWord n) = true) (group : Closed n C)
    (commute : Commuting n C) (detect : Detects n d C) (size : mass n C = 2^m)
    (used : k+m = n) (target : bad+e = n)
    (tail : ∀ j, d ≤ j → j < n+1 → v j ≤ u j)
    (x y : Nat → Nat → UInt64) (t : Nat → Nat)
    (left : ∀ i, i < n+1 →
      number (x i) (t i) = price (n+1) (2^e) (kraw n false) (kraw n true) u v i)
    (right : ∀ i, i < n+1 →
      number (y i) (t i) = price (n+1) 0 (kraw n false) (kraw n true) v u i)
    (strict : compareRun 1 (x 0) (y 0) (t 0) = 0)
    (rest : ∀ i, i < n → compareRun 1 (x (i+1)) (y (i+1)) (t (i+1)) ≠ 2) : k < bad := by
  apply rateFromSize used target
  cases Nat.lt_or_ge (2^e) (2^m) with
  | inl h => exact h
  | inr h =>
    have spec := qubitSpectrum unit group commute detect
    rw [size] at spec
    apply False.elim
    apply spectralExclusion tail _ _ spec
    · have lt := (wordOrder _ _ _).1.mp strict
      rw [left 0 (Nat.zero_lt_succ n),right 0 (Nat.zero_lt_succ n)] at lt
      exact Nat.lt_of_le_of_lt (smallerPrice h _)
        (Nat.lt_of_lt_of_le lt (smallerPrice (Nat.zero_le _) _))
    · intro i hi
      have le := (wordOrder _ _ _).2.mp (rest i hi)
      rw [left (i+1) (Nat.succ_lt_succ hi),right (i+1) (Nat.succ_lt_succ hi)] at le
      exact Nat.le_trans (smallerPrice h _) (Nat.le_trans le (smallerPrice (Nat.zero_le _) _))

end QuantumBounds

namespace QuantumBounds

/-! ## The shadow of a commuting group

The quadratic form given by weight parity becomes additive on the
stabilizer. For each probe its sum with the commutation sign is again
a character. The signed sum of this character is nonnegative without
any assumption on the parity of the stabilizer generators.
-/

noncomputable def twisted (n : Nat) (C : Word → Bool) (e : Word) (b : Bool) : Nat :=
  words n (fun a => flag (C a) * sameSign (oddSites a ^^ sign a e) b)

theorem twistWitness {n : Nat} {C : Word → Bool} {e : Word}
    (h : twisted n C e true ≠ 0) :
    ∃ r : Word, r.length = n ∧ C r = true ∧ (oddSites r ^^ sign r e) = true := by
  obtain ⟨r,len,nz⟩ := wordsFind h
  refine ⟨r,len,?_,?_⟩
  · cases hr : C r with
    | true => rfl
    | false =>
      rw [hr,show flag false = 0 from rfl,Nat.zero_mul] at nz
      exact False.elim (nz rfl)
  · cases hr : (oddSites r ^^ sign r e) with
    | true => rfl
    | false =>
      rw [hr,show sameSign false true = 0 from rfl,Nat.mul_zero] at nz
      exact False.elim (nz rfl)

theorem twistNonnegative {n : Nat} {C : Word → Bool} (group : Closed n C)
    (commute : Commuting n C) (e : Word) : twisted n C e true ≤ twisted n C e false := by
  cases Nat.eq_zero_or_pos (twisted n C e true) with
  | inl z => rw [z]; exact Nat.zero_le _
  | inr nz =>
    obtain ⟨r,lr,mem,flip⟩ := twistWitness (Nat.ne_of_gt nz)
    have tr := translateWords r
      (fun a => flag (C a) * sameSign (oddSites a ^^ sign a e) false)
    rw [lr] at tr
    apply Nat.le_of_eq
    unfold twisted
    rw [← tr]
    apply wordsEq
    intro a la
    rw [group r a lr la mem]
    cases inc : C a with
    | false => rw [show flag false = 0 from rfl,Nat.zero_mul,Nat.zero_mul]
    | true =>
      have len := lr.trans la.symm
      rw [quadraticSign len,signSum _ _ _ len,commute r a lr la mem inc,Bool.xor_false]
      have mix (p q u v : Bool) : ((p ^^ q) ^^ (u ^^ v)) = ((p ^^ u) ^^ (q ^^ v)) := by
        cases p <;> cases q <;> cases u <;> cases v <;> rfl
      rw [mix,flip]
      cases oddSites a ^^ sign a e <;> rfl

noncomputable def shadowKernel (n : Nat) (b : Bool) (j i : Nat) :=
  kraw n (b ^^ oddNumber i) j i

theorem shadowColumn (n j : Nat) (C : Word → Bool) (b : Bool) :
    transform (n+1) (shadowKernel n b) (distribution n C) j =
    words n (fun s => flag (C s) * shell s j (b ^^ oddSites s)) := by
  apply Eq.trans (b := words n (fun s => total (n+1)
    (fun i => shadowKernel n b j i * (pin i (weight s) * flag (C s)))))
  · rw [wordsTotal]
    apply totalEq
    intro i _
    exact (wordsMul _ _ _).symm
  · apply wordsEq
    intro s len
    have wh := weightBound s
    rw [len] at wh
    rw [pickAt (Nat.succ_le_succ wh),shellFormula,len,Nat.mul_comm]
    rfl

theorem shadowGrouping (n j : Nat) (C : Word → Bool) (b : Bool) :
    transform (n+1) (shadowKernel n b) (distribution n C) j =
    words n (fun e => pin j (weight e) * twisted n C e b) := by
  rw [shadowColumn]
  apply Eq.trans (b := words n (fun s => words n
    (fun e => flag (C s) * term s e j (b ^^ oddSites s))))
  · apply wordsEq
    intro s hs
    unfold shell
    rw [hs,wordsMul]
  · rw [wordsSwap]
    apply wordsEq
    intro e _
    unfold twisted
    rw [← wordsMul]
    apply wordsEq
    intro s _
    unfold term
    rw [exchange]
    cases b <;> cases oddSites s <;> cases sign s e <;> rfl

/-- All shadow coefficients have nonnegative sign, including those
    beyond the tested distance. -/
theorem shadowPositive {n : Nat} {C : Word → Bool}
    (group : Closed n C) (commute : Commuting n C) (j : Nat) :
    transform (n+1) (shadowKernel n true) (distribution n C) j ≤
    transform (n+1) (shadowKernel n false) (distribution n C) j := by
  rw [shadowGrouping,shadowGrouping]
  exact wordsLe fun e _ => Nat.mul_le_mul_left _ (twistNonnegative group commute e)

end QuantumBounds

namespace QuantumBounds

/-! ## A distance upper bound from two nonnegative coefficient vectors

The first vector is supported strictly below the putative distance.
The second acts on the shadow. Its entries can be nonzero everywhere.
-/

noncomputable def shadowPrice (n size : Nat) (b : Bool) (v w : Nat → Nat) (i : Nat) :=
  adjoint (n+1) v (kraw n b) i + adjoint (n+1) w (shadowKernel n (!b)) i + size * v i

theorem shadowAggregate (n size : Nat) (b : Bool) (A v w : Nat → Nat) :
    total (n+1) (fun i => A i * shadowPrice n size b v w i) =
    total (n+1) (fun j => v j * (transform (n+1) (kraw n b) A j + size * A j) +
      w j * transform (n+1) (shadowKernel n (!b)) A j) := by
  apply Eq.trans (b := total (n+1)
    (fun i => A i * adjoint (n+1) v (kraw n b) i + v i * (size * A i) +
      A i * adjoint (n+1) w (shadowKernel n (!b)) i))
  · exact totalEq fun i _ => by
      unfold shadowPrice
      rw [Nat.mul_add,Nat.mul_add,reverseProduct (A i) size,Nat.add_right_comm]
  rw [totalAdd,totalAdd,transpose,transpose,← totalAdd,← totalAdd]
  exact totalEq fun _ _ => by rw [Nat.mul_add]

theorem shadowAverage {n d : Nat} {C : Word → Bool} {v w : Nat → Nat}
    (group : Closed n C)
    (commute : Commuting n C) (detect : Detects n d C)
    (support : ∀ j, d ≤ j → j < n+1 → v j = 0) :
    total (n+1) (fun i => distribution n C i * shadowPrice n 0 false v w i) ≤
    total (n+1) (fun i => distribution n C i * shadowPrice n (mass n C) true v w i) := by
  rw [shadowAggregate,shadowAggregate]
  apply totalLe
  intro j hj
  apply Nat.add_le_add _ (Nat.mul_le_mul_left _ (shadowPositive group commute j))
  rw [Nat.zero_mul,Nat.add_zero,macWilliams group]
  cases Nat.lt_or_ge j d with
  | inl h =>
    rw [← nearbyDistribution commute detect j h]
    exact Nat.le_refl _
  | inr h =>
    rw [support j h hj,Nat.zero_mul,Nat.zero_mul]
    exact Nat.le_refl _

/-- A row comparison at the size of a maximal stabilizer excludes every
    nonzero logical dimension. -/
theorem shadowDistance {n d : Nat} {C : Word → Bool} {v w : Nat → Nat}
    (unit : C (identityWord n) = true) (group : Closed n C)
    (commute : Commuting n C) (detect : Detects n d C) (room : mass n C < 2^n)
    (origin : 0 < v 0) (support : ∀ j, d ≤ j → j < n+1 → v j = 0)
    (rows : ∀ i, i < n+1 → shadowPrice n (2^n) true v w i ≤ shadowPrice n 0 false v w i) :
    False := by
  apply Nat.not_le_of_lt _ (shadowAverage (w := w) group commute detect support)
  apply totalStrict
  · rw [originMass,unit,show flag true = 1 from rfl,Nat.one_mul,Nat.one_mul]
    apply Nat.lt_of_lt_of_le _ (rows 0 (Nat.zero_lt_succ n))
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right room origin) _
  · intro i hi
    apply Nat.mul_le_mul_left
    apply Nat.le_trans _ (rows (i+1) (Nat.succ_lt_succ hi))
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt room)) _

end QuantumBounds

namespace QuantumBounds

theorem positiveDimension {n k m : Nat} (dim : k+m = n) (pos : 0 < k) : 2^m < 2^n := by
  have room : m+1 ≤ n := by
    rw [← dim,Nat.add_comm m]
    exact Nat.add_le_add_right pos _
  have lt := Nat.mul_lt_mul_of_pos_left (by decide : 1 < 2) (Nat.pow_pos (by decide : 0 < 2) (n := m))
  rw [Nat.mul_one,← Nat.pow_succ] at lt
  exact Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right Nat.zero_lt_two room)

/-- Verified upper endpoint from a signed weight transform and its shadow.
The two streams are the rows before subtracting sign channels. -/
theorem shadowUpper {n k m d h : Nat} {C : Word → Bool} {v w : Nat → Nat}
    (unit : C (identityWord n) = true) (group : Closed n C)
    (commute : Commuting n C) (detect : Detects n d C)
    (size : mass n C = 2^m) (dim : k+m = n) (positive : 0 < k)
    (origin : 0 < v 0) (support : ∀ j, h < j → j < n+1 → v j = 0)
    (x y : Nat → Nat → UInt64) (t : Nat → Nat)
    (left : ∀ i, i < n+1 → number (x i) (t i) = shadowPrice n (2^n) true v w i)
    (right : ∀ i, i < n+1 → number (y i) (t i) = shadowPrice n 0 false v w i)
    (checked : ∀ i, i < n+1 → compareRun 1 (x i) (y i) (t i) ≠ 2) : d ≤ h := by
  cases Nat.lt_or_ge h d with
  | inr ok => exact ok
  | inl bad =>
    apply False.elim
    apply shadowDistance (w := w) unit group commute detect _ origin
      (fun j ld lj => support j (Nat.lt_of_lt_of_le bad ld) lj)
    · intro i hi
      rw [← left i hi,← right i hi]
      exact (wordOrder _ _ _).2.mp (checked i hi)
    · rw [size]
      exact positiveDimension dim positive

end QuantumBounds

namespace QuantumBounds

/-! ## Binary coordinates and a weighted counting measure

Exchanging the two Pauli bits converts the symplectic form into
ordinary binary incidence. An elementary error then reads precisely
one coordinate, also when a row contains both bits of a site.
-/

def Axis (n : Nat) (e : Word) : Prop := e.length = n ∧ probe false e = true

noncomputable def axes (n : Nat) (f : Word → Nat) := scanProbes false n f

theorem axesLe {n : Nat} {f g : Word → Nat} (h : ∀ e, Axis n e → f e ≤ g e) :
    axes n f ≤ axes n g := by
  apply wordsLe
  intro e le
  cases b : probe false e with
  | false => rw [show flag false = 0 from rfl, Nat.zero_mul]; exact Nat.zero_le _
  | true => exact Nat.mul_le_mul_left _ (h e ⟨le,b⟩)

theorem axesEq {n : Nat} {f g : Word → Nat} (h : ∀ e, Axis n e → f e = g e) :
    axes n f = axes n g :=
  Nat.le_antisymm (axesLe fun e he => Nat.le_of_eq (h e he))
    (axesLe fun e he => Nat.le_of_eq (h e he).symm)

theorem axesAdd (n : Nat) (f g : Word → Nat) :
    axes n (fun e => f e + g e) = axes n f + axes n g := by
  unfold axes scanProbes
  rw [← wordsAdd]
  exact wordsEq fun _ _ => Nat.mul_add _ _ _

theorem axesMul (n a : Nat) (f : Word → Nat) :
    axes n (fun e => a * f e) = a * axes n f := by
  unfold axes scanProbes
  rw [← wordsMul]
  exact wordsEq fun _ _ => exchange _ _ _

theorem axesConst (n a : Nat) : axes n (fun _ => a) = a * (2*n) := by
  unfold axes scanProbes
  have count : words n (fun s => flag (probe false s)) = 2*n := probeMass false n
  rw [← count,← wordsMul]
  exact wordsEq fun _ _ => Nat.mul_comm _ _

theorem axesTotal (n t : Nat) (f : Word → Nat → Nat) :
    axes n (fun e => total t (f e)) = total t (fun j => axes n (fun e => f e j)) := by
  unfold axes scanProbes
  rw [← wordsTotal n t (fun e j => flag (probe false e) * f e j)]
  exact wordsEq fun _ _ => (totalMul _ _ _).symm

noncomputable def mate : Word → Word
  | [] => []
  | a::s => (a.2,a.1)::mate s

theorem mateLength (s : Word) : (mate s).length = s.length := by
  induction s with
  | nil => rfl
  | cons a s ih => exact congrArg Nat.succ ih

theorem mateSize (s : Word) : lengthOf false (mate s) = lengthOf false s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change flag a.2 + flag a.1 + lengthOf false (mate s) = flag a.1 + flag a.2 + lengthOf false s
    rw [ih,Nat.add_comm (flag a.2)]

theorem mateAxis {n : Nat} {e : Word} (h : Axis n e) : Axis n (mate e) := by
  refine ⟨(mateLength _).trans h.1,?_⟩
  unfold probe
  rw [mateSize]
  exact h.2

theorem mateHit {e : Word} (p : probe false e = true) : sign e (mate e) = true := by
  have h : lengthOf false e = 1 := of_decide_eq_true p
  clear p
  induction e with
  | nil => exact False.elim (Nat.noConfusion (show 0 = 1 from h))
  | cons a e ih =>
    change flag a.1 + flag a.2 + lengthOf false e = 1 at h
    change (anti a (a.2,a.1) ^^ sign e (mate e)) = true
    obtain ⟨x,y⟩ := a
    have low (z : 1 + lengthOf false e = 1) : sign e (mate e) = false := by
      have q := metricZero (full := false) (s := e) (sumCancel _ z)
      exact (congrArg (fun s => sign s (mate e)) q).trans (signZero _ _)
    cases x <;> cases y
    · rw [ih ((Nat.zero_add _).symm.trans h)]; rfl
    · rw [low h]; rfl
    · rw [low h]; rfl
    · have bad : 2 ≤ 1 := Nat.le_trans (Nat.le_add_right 2 _) (Nat.le_of_eq h)
      exact False.elim (Nat.not_succ_le_self _ bad)

theorem readAxis {n : Nat} {x e : Word} (a : Axis n x) (b : Axis n e)
    (hit : sign x (mate e) = true) : x = e :=
  unitPartner (a.1.trans (mateAxis b).1.symm) (mateLength _).symm
    (mateAxis b).2 a.2 b.2 hit (mateHit b.2)

theorem mateLetters (f : Letter → Nat) : letters (fun a => f (a.2,a.1)) = letters f := by
  change f neutral + f flipZ + (f flipX + f flipY) =
    f neutral + f flipX + (f flipZ + f flipY)
  exact weave _ _ _ _

theorem mateWords (n : Nat) (f : Word → Nat) :
    words n (fun e => f (mate e)) = words n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change words n (fun s => letters fun a => f ((a.2,a.1)::mate s)) =
      words n (fun s => letters fun a => f (a::s))
    exact (wordsEq (n := n) (g := fun s => letters fun a => f (a::mate s))
      fun s _ => mateLetters (fun a => f (a::mate s))).trans
        (ih (fun s => letters fun a => f (a::s)))

theorem mateAxes (n : Nat) (f : Word → Nat) :
    axes n (fun e => f (mate e)) = axes n f := by
  unfold axes scanProbes
  rw [← mateWords n (fun s => flag (probe false s)*f s)]
  apply wordsEq
  intro s _
  dsimp only [probe]
  rw [mateSize]

theorem axisSize {n : Nat} {s : Word} (ls : s.length = n) :
    axes n (fun e => flag (sign s (mate e))) = lengthOf false s :=
  (mateAxes n (fun e => flag (sign s e))).trans (binaryExposure ls)

noncomputable def tariff (n : Nat) (F : Word → Nat) (s : Word) :=
  axes n (fun e => flag (sign s (mate e))*F e)

theorem tariffSingle {n : Nat} (F : Word → Nat) {s : Word} (a : Axis n s) :
    tariff n F s = F s := by
  have h : axes n (fun e => flag (sign s (mate e))) = 1 :=
    (axisSize a.1).trans (of_decide_eq_true a.2)
  apply Eq.trans _ ((congrArg (F s * ·) h).trans (Nat.mul_one _))
  rw [← axesMul]
  apply axesEq
  intro e b
  cases ok : sign s (mate e) with
  | false => exact (Nat.zero_mul _).trans (Nat.mul_zero _).symm
  | true => rw [readAxis a b ok,Nat.mul_comm]

theorem tariffSum {n : Nat} (F : Word → Nat) {r s : Word} (len : r.length = s.length) :
    tariff n F (translate r s) ≤ tariff n F r + tariff n F s := by
  unfold tariff
  rw [← axesAdd]
  apply axesLe
  intro e _
  rw [signSum _ _ _ len,← distribute]
  apply Nat.mul_le_mul_right
  cases sign r (mate e) <;> cases sign s (mate e) <;> decide

end QuantumBounds

namespace QuantumBounds

/-! ## Changing the generating rows

A column of degree h is charged the smaller of 4h and 3h+2.
For any chosen set of discounted coordinates we can instead charge
each incidence individually at 3 or 4, with a fee of two per discount.
-/

noncomputable def links (t : Nat) (f : Nat → Word) (e : Word) := total t (response f e)

noncomputable def curve : Nat → Nat
  | 0 => 0
  | 1 => 4
  | j+2 => 3*(j+2)+2

noncomputable def invoice (n t : Nat) (f : Nat → Word) :=
  axes n (fun e => curve (links t f e))

noncomputable def factor (b : Bool) : Nat := if b then 3 else 4

noncomputable def service (b : Bool) : Nat := if b then 2 else 0

noncomputable def discounts (t : Nat) (f : Nat → Word) (e : Word) :=
  decide (links t f e = 1)

theorem lineItem (h : Nat) (b : Bool) : curve h ≤ factor b * h + service b := by
  cases h with
  | zero => exact Nat.zero_le _
  | succ h =>
    cases h with
    | zero => cases b <;> decide
    | succ h =>
      cases b with
      | true => exact Nat.le_refl _
      | false =>
        change 3*(h+2)+2 ≤ (3+1)*(h+2)+0
        rw [distribute,Nat.one_mul,Nat.add_zero]
        exact Nat.add_le_add_left (Nat.le_add_left _ _) _

theorem rowFee {n : Nat} (D : Word → Bool) {s : Word} (l : s.length = n)
    (w : lengthOf false s ≤ 4) : tariff n (fun e => factor (D e)) s ≤ 16 := by
  have cap : tariff n (fun e => factor (D e)) s ≤
      axes n (fun e => 4 * flag (sign s (mate e))) := by
    apply axesLe
    intro e _
    rw [Nat.mul_comm]
    apply Nat.mul_le_mul_right
    change factor (D e) ≤ 4
    cases D e <;> decide
  rw [axesMul,axisSize l] at cap
  exact Nat.le_trans cap (Nat.mul_le_mul_left 4 w)

/-- The old choice of discounted coordinates gives an upper bound
    on the new invoice, with no restriction on the new column degrees. -/
theorem invoiceBound (n t : Nat) (f : Nat → Word) (D : Word → Bool) :
    invoice n t f ≤ total t (fun i => tariff n (fun e => factor (D e)) (f i)) +
      axes n (fun e => service (D e)) := by
  unfold invoice tariff
  rw [← mateAxes n (fun e => curve (links t f e)),
    ← axesTotal n t (fun e i => flag (sign (f i) (mate e)) * factor (D e)),← axesAdd]
  apply axesLe
  intro e _
  have bill := lineItem (links t f (mate e)) (D e)
  unfold links at bill
  rw [← totalMul] at bill
  apply Nat.le_trans bill
  apply Nat.add_le_add_right
  exact Nat.le_of_eq (totalEq fun _ _ => Nat.mul_comm _ _)

def Frame (n t : Nat) (H : Word → Bool) (f : Nat → Word) : Prop :=
  Monitors n t H f ∧ ∀ i, i < t → (f i).length = n ∧ lengthOf false (f i) ≤ 4

theorem extendFrame {n t : Nat} {H : Word → Bool} {f : Nat → Word}
    (old : Frame n t H f) {x : Word} (lx : x.length = n) (w : lengthOf false x ≤ 4) :
    Frame n (t+1) (extend x H) (put f t x) := by
  refine ⟨putMonitors old.1 lx,?_⟩
  intro i hi
  unfold put
  cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
  | inl h => rw [ite_eq_left h]; exact ⟨lx,w⟩
  | inr h => rw [ite_eq_right (Nat.ne_of_lt h)]; exact old.2 i h

theorem frameStart (n : Nat) : Frame n 0 (fits (fun _ => false)) (fun _ => []) := by
  refine ⟨?_,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  intro e _ s _ h
  rw [noSites h,signZero]

def Saved (n : Nat) (F : Word → Nat) (b t : Nat) (H : Word → Bool) : Prop :=
  ∃ f, Frame n t H f ∧ total t (fun i => tariff n F (f i)) + b ≤ 16*t

theorem earn {n t b r : Nat} {F : Word → Nat} {H : Word → Bool}
    (old : Saved n F b t H) {x : Word} (lx : x.length = n) (w : lengthOf false x ≤ 4)
    (gain : tariff n F x + r ≤ 16) : Saved n F (b+r) (t+1) (extend x H) := by
  obtain ⟨f,good,pay⟩ := old
  refine ⟨put f t x,extendFrame good lx w,?_⟩
  rw [putExposure t f x (tariff n F),Nat.mul_succ,weave]
  exact Nat.add_le_add pay gain

theorem completeFrame {n m t b : Nat} {D C G H : Word → Bool}
    (rank : mass n C = 2^m) (group : Closed n C) (inc : Included n G C)
    (sparse : ∀ a : Word, a.length = n → G a = true → lengthOf false a ≤ 4)
    (start : SubgroupOf n C t H) (funds : Saved n (fun e => factor (D e)) b t H) :
    ∃ r f, r ≤ m ∧ Frame n r G f ∧ invoice n r f + b ≤ 16*m + axes n (fun e => service (D e)) := by
  obtain ⟨r,R,sub,⟨f,good,pay⟩,fg⟩ := spanExtension rank group inc
    (Saved n (fun e => factor (D e)) b)
    (fun _ _ _ old a la ga _ => earn (r:=0) old la (sparse a la ga) (rowFee D la (sparse a la ga)))
    start funds
  have size := boundedRank rank sub
  refine ⟨r,f,size,⟨fun e q a l h => good.1 e q a l (fg a l h),good.2⟩,?_⟩
  apply Nat.le_trans (Nat.add_le_add_right (invoiceBound n r f D) b)
  rw [Nat.add_right_comm]
  exact Nat.add_le_add_right (Nat.le_trans pay (Nat.mul_le_mul_left 16 size)) _

end QuantumBounds

namespace QuantumBounds

/-! ## Independent corrections

Each positive account is witnessed by a short stabilizer. It has a
private coordinate among the accounts with positive balance. Hence
these rows can all be inserted before the given generators.
-/

theorem findAxis (n : Nat) (P : Word → Bool) :
    (∀ e, Axis n e → P e = false) ∨ ∃ e, Axis n e ∧ P e = true := by
  cases Nat.eq_zero_or_pos (axes n (fun e => flag (P e))) with
  | inl z =>
    left
    intro e a
    have q := wordsVanish z e a.1
    dsimp only at q
    rw [a.2] at q
    cases t : P e with
    | false => rfl
    | true => rw [t] at q; exact False.elim (Nat.noConfusion (show 1 = 0 from q))
  | inr h =>
    obtain ⟨e,le,q⟩ := wordsFind (Nat.ne_of_gt h)
    right
    dsimp only at q
    cases u : probe false e <;> cases v : P e <;> rw [u,v] at q <;>
      first | exact ⟨e,⟨le,u⟩,v⟩ | exact False.elim (q rfl)

def PrivateEntry (n : Nat) (C : Word → Bool) (F R : Word → Nat) (e x : Word) : Prop :=
  x.length = n ∧ C x = true ∧ lengthOf false x ≤ 4 ∧ tariff n F x + R e ≤ 16 ∧
  sign x (mate e) = true ∧
  ∀ p, Axis n p → 0 < R p → sign x (mate p) = true → e = p

def HasEntries (n : Nat) (C : Word → Bool) (F R : Word → Nat) : Prop :=
  ∀ e, Axis n e → 0 < R e → ∃ x, PrivateEntry n C F R e x

noncomputable def paid (n : Nat) (R : Word → Nat) (K : Word → Bool) :=
  axes n (fun e => flag (K e) * R e)

noncomputable def recordAt (K : Word → Bool) (x e : Word) := K e || sign x (mate e)

theorem paidStep {n : Nat} {C K : Word → Bool} {F R : Word → Nat} {e x : Word}
    (a : Axis n e) (entry : PrivateEntry n C F R e x) :
    paid n R (recordAt K x) ≤ paid n R K + R e := by
  apply Nat.le_trans _ (Nat.le_of_eq (congrArg (paid n R K + ·) (tariffSingle R a)))
  unfold paid tariff
  rw [← axesAdd]
  apply axesLe
  intro p ap
  unfold recordAt
  cases v : sign x (mate p) with
  | false => rw [Bool.or_false]; exact Nat.le_add_right _ _
  | true =>
    cases Nat.eq_zero_or_pos (R p) with
    | inl z => rw [z,Nat.mul_zero]; exact Nat.zero_le _
    | inr pos =>
      rw [← entry.2.2.2.2.2 p ap pos v,mateHit a.2,Bool.or_true]
      exact Nat.le_add_left _ _

def Unused (n : Nat) (R : Word → Nat) (K H : Word → Bool) : Prop :=
  ∀ e, Axis n e → 0 < R e → K e = false →
    ∀ x : Word, x.length = n → H x = true → sign x (mate e) = false

theorem unusedStep {n : Nat} {K H : Word → Bool} {R : Word → Nat}
    (old : Unused n R K H) {x : Word} (l : x.length = n) :
    Unused n R (recordAt K x) (extend x H) := by
  intro p ap pos z y ly mem
  have split : K p = false ∧ sign x (mate p) = false := by
    unfold recordAt at z
    cases a : K p <;> cases b : sign x (mate p) <;> rw [a,b] at z <;>
      first | exact ⟨rfl,rfl⟩ | exact False.elim (Bool.false_ne_true z.symm)
  cases extended l ly mem with
  | inl h => exact old p ap pos split.1 y ly h
  | inr h =>
    obtain ⟨u,lu,hu,eq⟩ := h
    rw [← eq,signSum _ _ _ (l.trans lu.symm),split.2,old p ap pos split.1 u lu hu]
    rfl

theorem allPaid {n : Nat} {R : Word → Nat} {K : Word → Bool}
    (all : ∀ e, Axis n e → (decide (0 < R e) && !(K e)) = false) :
    paid n R K = axes n R := by
  apply axesEq
  intro e a
  cases h : K e with
  | true => exact Nat.one_mul _
  | false =>
    cases Nat.eq_zero_or_pos (R e) with
    | inl z => rw [z,Nat.mul_zero]
    | inr pos =>
      have q := all e a
      rw [h,decide_eq_true pos] at q
      exact False.elim (Bool.false_ne_true q.symm)

theorem nextEntry {n t : Nat} {C H K : Word → Bool} {F R : Word → Nat}
    (group : Closed n C) (entries : HasEntries n C F R)
    (part : SubgroupOf n C t H) (unused : Unused n R K H)
    (funds : Saved n F (paid n R K) t H) :
    Saved n F (axes n R) t H ∨
      ∃ U J, SubgroupOf n C (t+1) J ∧ Unused n R U J ∧ Saved n F (paid n R U) (t+1) J := by
  cases findAxis n (fun e => decide (0 < R e) && !(K e)) with
  | inl ok => rw [allPaid ok] at funds; exact Or.inl funds
  | inr h =>
    obtain ⟨e,a,v⟩ := h
    obtain ⟨p,z⟩ := boolPair.mp v
    have pos := of_decide_eq_true p
    have no : K e = false := by
      cases q : K e with
      | false => rfl
      | true => rw [q] at z; exact False.elim (Bool.false_ne_true z)
    obtain ⟨x,entry⟩ := entries e a pos
    have keep := entry
    obtain ⟨l,c,w,g,hit,_⟩ := entry
    have new : H x = false := by
      cases q : H x with
      | false => rfl
      | true => exact False.elim (Bool.false_ne_true ((unused e a pos no x l q).symm.trans hit))
    obtain ⟨f,fr,fee⟩ := earn funds l w g
    exact Or.inr ⟨recordAt K x,extend x H,enlarge group part l c new,unusedStep unused l,
      ⟨f,fr,Nat.le_trans (Nat.add_le_add_left (paidStep a keep) _) fee⟩⟩

theorem insertEntries {n m : Nat} {C : Word → Bool} {F R : Word → Nat}
    (unit : C (identityWord n) = true) (rank : mass n C = 2^m) (group : Closed n C)
    (entries : HasEntries n C F R) :
    ∃ t H, SubgroupOf n C t H ∧ Saved n F (axes n R) t H := by
  suffices go : ∀ l t H K, t+l=m → SubgroupOf n C t H → Unused n R K H →
      Saved n F (paid n R K) t H → ∃ j U, SubgroupOf n C j U ∧ Saved n F (axes n R) j U by
    have z : paid n R (fun _ => false) = 0 := by
      unfold paid axes scanProbes
      apply Eq.trans _ (wordsZero n)
      exact wordsEq fun _ _ => (congrArg (_ * ·) (Nat.zero_mul _)).trans (Nat.mul_zero _)
    apply go m 0 _ (fun _ => false) (Nat.zero_add _) (trivialSubgroup unit)
    · intro _ _ _ _ x _ v
      rw [noSites v,signZero]
    · rw [z]
      exact ⟨_,frameStart n,Nat.le_refl _⟩
  intro l
  induction l with
  | zero =>
    intro t H K eq part u v
    cases nextEntry group entries part u v with
    | inl full => exact ⟨t,H,part,full⟩
    | inr data =>
      obtain ⟨_,_,p,_⟩ := data
      have more := boundedRank rank p
      rw [← eq] at more
      exact False.elim (Nat.not_succ_le_self _ more)
  | succ l ih =>
    intro t H K eq part u v
    cases nextEntry group entries part u v with
    | inl full => exact ⟨t,H,part,full⟩
    | inr data =>
      obtain ⟨U,J,p,q,h⟩ := data
      exact ih _ J U ((Nat.succ_add t l).trans eq) p q h

end QuantumBounds

namespace QuantumBounds

/-! ## Representatives for unit syndromes

A row with an elementary representative spends ten on one such
coordinate. Otherwise it spends two on an optional edge and two on
each incidence. Neither expense can exceed ten per row.
-/

noncomputable def remote (n t : Nat) (f : Nat → Word) (i : Nat) :=
  decide (marked n t (probe false) f i = 0)

noncomputable def farHit (U : Nat → Bool) (f : Nat → Word) (e : Word) (i : Nat) :=
  if U i then sign (f i) e else false

noncomputable def radius (t : Nat) (f : Nat → Word) (U : Nat → Bool) (e : Word) :=
  total t (fun i => flag (farHit U f e i))

theorem radiusLe (t : Nat) (f : Nat → Word) (U : Nat → Bool) (e : Word) :
    radius t f U e ≤ links t f e := by
  apply totalLe
  intro i _
  unfold farHit
  cases U i
  · exact Nat.zero_le _
  · exact Nat.le_refl _

theorem nearUnit {n t i : Nat} {f : Nat → Word} {e : Word} (a : Axis n e)
    (one : links t f e = 1) (hit : sign (f i) e = true) : remote n t f i = false := by
  cases h : remote n t f i with
  | false => rfl
  | true =>
    have zero : marked n t (probe false) f i = 0 := of_decide_eq_true h
    have q := wordsVanish zero e a.1
    have z : lone t (probe false) f i e = true :=
      boolPair.mpr ⟨a.2,boolPair.mpr ⟨decide_eq_true one,hit⟩⟩
    rw [z] at q
    exact False.elim (Nat.noConfusion (show 1 = 0 from q))

theorem unitRadius {n t : Nat} {f : Nat → Word} {e : Word} (a : Axis n e)
    (one : links t f e = 1) : radius t f (remote n t f) e = 0 := by
  apply Eq.trans _ ((totalConst t 0).trans (Nat.zero_mul _))
  apply totalEq
  intro i _
  unfold farHit
  cases v : sign (f i) e with
  | true => rw [nearUnit a one v]; rfl
  | false => cases remote n t f i <;> rfl

noncomputable def availableAt (t : Nat) (f : Nat → Word) (U : Nat → Bool) (i : Nat) (e : Word) :=
  sign (f i) e && (if U i then decide (links t f e = 2) && decide (radius t f U e = 1)
    else decide (links t f e = 1))

def Picks (n t : Nat) (f : Nat → Word) (U : Nat → Bool) (p : Nat → Word) : Prop :=
  ∀ i, i < t → (p i).length = n ∧
    ∀ e, Axis n e → availableAt t f U i e = true →
      Axis n (p i) ∧ availableAt t f U i (p i) = true

theorem chooseSites (n t : Nat) (f : Nat → Word) (U : Nat → Bool) :
    ∃ p, Picks n t f U p := by
  suffices go : ∀ s, ∃ p : Nat → Word, ∀ i, i < s → (p i : Word).length = n ∧
      ∀ e, Axis n e → availableAt t f U i e = true →
        Axis n (p i) ∧ availableAt t f U i (p i) = true from go t
  intro s
  induction s with
  | zero => exact ⟨fun _ => [],fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ s ih =>
    obtain ⟨p,hp⟩ := ih
    have one : ∃ q : Word, q.length = n ∧ ∀ e, Axis n e → availableAt t f U s e = true →
        Axis n q ∧ availableAt t f U s q = true := by
      cases findAxis n (availableAt t f U s) with
      | inl z =>
        exact ⟨identityWord n,identityLength _,fun e a yes =>
          False.elim (Bool.false_ne_true ((z e a).symm.trans yes))⟩
      | inr witness =>
        obtain ⟨e,a,v⟩ := witness
        exact ⟨e,a.1,fun _ _ _ => ⟨a,v⟩⟩
    obtain ⟨q,hq⟩ := one
    refine ⟨put p s q,?_⟩
    intro i hi
    unfold put
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl eq => subst i; rw [ite_eq_left rfl]; exact hq
    | inr lt => rw [ite_eq_right (Nat.ne_of_lt lt)]; exact hp i lt

noncomputable def deposit (b : Bool) : Nat := if b then 2 else 10

noncomputable def coupons (t : Nat) (U : Nat → Bool) (p : Nat → Word) (e : Word) :=
  total t (fun i => deposit (U i) * pointMass (p i) e)

theorem couponPaid {t i : Nat} (U : Nat → Bool) (p : Nat → Word) (hi : i < t) :
    deposit (U i) ≤ coupons t U p (p i) := by
  apply Nat.le_trans _ (atIndex (fun j => deposit (U j) * pointMass (p j) (p i)) hi)
  unfold pointMass
  rw [selfSum,metricOrigin]
  exact Nat.le_of_eq (Nat.mul_one _).symm

theorem pointCap {n : Nat} {e : Word} (l : e.length = n) :
    axes n (pointMass e) ≤ 1 := by
  subst n
  apply Nat.le_trans _ (Nat.le_of_eq (pointTotal e))
  apply wordsLe
  intro s _
  cases probe false s
  · rw [show flag false = 0 from rfl, Nat.zero_mul]; exact Nat.zero_le _
  · exact Nat.le_of_eq (Nat.one_mul _)

theorem tenPerRow {n t : Nat} {G : Word → Bool} {f p : Nat → Word} {U : Nat → Bool}
    (rows : Frame n t G f) (choices : Picks n t f U p) :
    axes n (fun e => 2 * radius t f U e + coupons t U p e) ≤ 10*t := by
  unfold radius coupons
  rw [axesAdd,axesMul,axesTotal n t (fun e i => flag (farHit U f e i)),
    axesTotal n t (fun e i => deposit (U i) * pointMass (p i) e),
    ← totalMul,← totalAdd,← totalConst]
  apply totalLe
  intro i hi
  rw [axesMul]
  have pay := (Nat.mul_le_mul_left (deposit (U i)) (pointCap (choices i hi).1))
  rw [Nat.mul_one] at pay
  apply Nat.le_trans (Nat.add_le_add_left pay _)
  have size := rows.2 i hi
  unfold farHit
  cases U i with
  | false =>
    change 2 * axes n (fun _ => 0) + 10 ≤ 10
    rw [axesConst,Nat.zero_mul]; exact Nat.le_refl _
  | true =>
    change 2 * exposure n false (f i) + 2 ≤ 10
    rw [binaryExposure size.1]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 size.2) 2

end QuantumBounds

namespace QuantumBounds

/-! ## The four possible small column degrees

An unpaid term has degree at most three. The second index counts
hits at rows with no elementary representative. All tests are over
the natural numbers, without any field division.
-/

noncomputable def desired : Nat → Nat → Nat
  | 0 => fun _ => 12
  | 1 => fun _ => 10
  | 2 => fun b => match b with
    | 0 => 4
    | 1 => 2
    | _+2 => 0
  | 3 => fun b => match b with
    | 0 => 1
    | _+1 => 0
  | _+4 => fun _ => 0

noncomputable def pending (h b q : Nat) := if desired h b ≤ q then 0 else desired h b

theorem pendingPay (h b q : Nat) : desired h b ≤ q + pending h b q := by
  unfold pending
  cases Nat.lt_or_ge q (desired h b) with
  | inr yes => exact Nat.le_trans yes (Nat.le_add_right _ _)
  | inl no => rw [ite_eq_right (Nat.not_le_of_lt no)]; exact Nat.le_add_left _ _

theorem pendingPos {h b q : Nat} (p : 0 < pending h b q) :
    pending h b q = desired h b ∧ q < desired h b := by
  unfold pending at p ⊢
  cases Nat.lt_or_ge q (desired h b) with
  | inr yes => rw [ite_eq_left yes] at p; exact False.elim (Nat.not_lt_zero _ p)
  | inl no => exact ⟨ite_eq_right (Nat.not_le_of_lt no),no⟩

theorem basePay (h b : Nat) :
    12 + service (decide (h = 1)) ≤ curve h + (2*b + desired h b) := by
  match h with
  | 0 => exact Nat.le_add_left _ _
  | 1 => exact Nat.add_le_add_left (Nat.le_add_left 10 (2*b)) 4
  | 2 =>
    match b with
    | 0 => exact Nat.le_refl _
    | 1 => exact Nat.le_refl _
    | j+2 =>
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.le_add_left 2 j)) 8
  | 3 =>
    match b with
    | 0 => exact Nat.le_refl _
    | j+1 =>
      have h := Nat.mul_le_mul_left 2 (Nat.le_add_left 1 j)
      exact Nat.add_le_add_left (Nat.le_trans (by decide : 1 ≤ 2*1) h) 11
  | j+4 =>
    have h : 12 ≤ 3*(j+4) := Nat.mul_le_mul_left 3 (Nat.le_add_left 4 j)
    exact Nat.le_trans h (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _))

theorem localPay (h b q : Nat) :
    12 + service (decide (h = 1)) ≤ curve h + (2*b+q) + pending h b q := by
  apply Nat.le_trans (basePay h b)
  rw [Nat.add_assoc (curve h) (2*b+q),Nat.add_assoc (2*b)]
  exact Nat.add_le_add_left (Nat.add_le_add_left (pendingPay h b q) _) _

theorem shortBill {h b q : Nat} (le : b ≤ h) (one : h = 1 → b = 0)
    (pos : 0 < pending h b q) :
    h+b ≤ 3 ∧ factor (decide (h=1)) + (3*h+4*b) + pending h b q ≤ 16 := by
  have hh := (pendingPos pos).1
  rw [hh] at pos ⊢
  match h with
  | 0 => rw [Nat.eq_zero_of_le_zero le]; decide
  | 1 => rw [one rfl]; decide
  | 2 =>
    match b with
    | 0 => decide
    | 1 => decide
    | _+2 => exact False.elim (Nat.not_lt_zero _ pos)
  | 3 =>
    match b with
    | 0 => decide
    | _+1 => exact False.elim (Nat.not_lt_zero _ pos)
  | _+4 => exact False.elim (Nat.not_lt_zero _ pos)

noncomputable def demandAt (t : Nat) (f : Nat → Word) (U : Nat → Bool)
    (p : Nat → Word) (e : Word) :=
  pending (links t f e) (radius t f U e) (coupons t U p e)

theorem reserved {n t i : Nat} {f p : Nat → Word} {U : Nat → Bool}
    (choices : Picks n t f U p) (hi : i < t)
    {e : Word} (a : Axis n e) (v : availableAt t f U i e = true) :
    demandAt t f U p (p i) = 0 := by
  obtain ⟨_,ok⟩ := (choices i hi).2 e a v
  have item := (boolPair.mp ok).2
  unfold demandAt pending
  apply ite_eq_left
  apply Nat.le_trans _ (couponPaid U p hi)
  cases q : U i with
  | false =>
    rw [q] at item
    have h : links t f (p i) = 1 := of_decide_eq_true item
    rw [h]; exact Nat.le_refl _
  | true =>
    rw [q] at item
    have v : decide (links t f (p i) = 2) = true ∧ decide (radius t f U (p i) = 1) = true :=
      boolPair.mp item
    rw [of_decide_eq_true v.1,of_decide_eq_true v.2]; exact Nat.le_refl _

theorem sumOfBills {n t : Nat} {G : Word → Bool} {f p : Nat → Word} {U : Nat → Bool}
    (rows : Frame n t G f) (choices : Picks n t f U p) :
    24*n + axes n (fun e => service (discounts t f e)) ≤
      invoice n t f + 10*t + axes n (demandAt t f U p) := by
  have h := axesLe (n := n)
    (f := fun e => 12 + service (discounts t f e))
    (g := fun e => curve (links t f e) + (2 * radius t f U e + coupons t U p e) +
      demandAt t f U p e) (fun _ _ => localPay _ _ _)
  rw [axesAdd,axesConst,← reassoc,axesAdd,axesAdd] at h
  exact Nat.le_trans h (Nat.add_le_add_right (Nat.add_le_add_left (tenPerRow rows choices) _) _)

end QuantumBounds

namespace QuantumBounds

/-! ## Repairing one syndrome bit

An elementary representative has cost three. Where it is absent, a
chosen edge together with its other endpoint has cost at most seven.
Each representative avoids every private coordinate.
-/

def Quiet (n : Nat) (R : Word → Nat) (s : Word) : Prop :=
  ∀ p, Axis n p → 0 < R p → sign s (mate p) = false

theorem quietAdd {n : Nat} {R : Word → Nat} {r s : Word}
    (len : r.length = s.length) (u : Quiet n R r) (v : Quiet n R s) :
    Quiet n R (translate r s) := by
  intro p hp pos
  rw [signSum _ _ _ len,u p hp pos,v p hp pos]
  rfl

theorem quietUnit {n : Nat} {R : Word → Nat} {e : Word} (a : Axis n e) (z : R e = 0) :
    Quiet n R e := by
  intro p b pos
  cases h : sign e (mate p) with
  | false => rfl
  | true =>
    have zero := (congrArg R (readAxis a b h)).symm.trans z
    rw [zero] at pos
    exact False.elim (Nat.not_lt_zero _ pos)

theorem directChoice {n t i : Nat} {f p : Nat → Word}
    (pick : Picks n t f (remote n t f) p) (hi : i < t) (near : remote n t f i = false) :
    Axis n (p i) ∧ Quiet n (demandAt t f (remote n t f) p) (p i) ∧
      links t f (p i) = 1 ∧ sign (f i) (p i) = true := by
  have pos : 0 < marked n t (probe false) f i := by
    cases Nat.eq_zero_or_pos (marked n t (probe false) f i) with
    | inr h => exact h
    | inl z => exact False.elim (Bool.false_ne_true (near.symm.trans (decide_eq_true z)))
  obtain ⟨e,le,pr,h,q⟩ := markedProbe pos
  have a : Axis n e := ⟨le,pr⟩
  have avail : availableAt t f (remote n t f) i e = true := by
    unfold availableAt
    rw [near]
    exact boolPair.mpr ⟨q,decide_eq_true h⟩
  obtain ⟨b,good⟩ := (pick i hi).2 e a avail
  have free := quietUnit b (reserved pick hi a avail)
  unfold availableAt at good
  rw [near] at good
  obtain ⟨u,v⟩ := boolPair.mp good
  exact ⟨b,free,of_decide_eq_true v,u⟩

theorem secondHit {t i : Nat} {e : Word} {f : Nat → Word} {U : Nat → Bool}
    (hi : i < t) (far : U i = true) (two : links t f e = 2)
    (hits : sign (f i) e = true) (one : radius t f U e = 1) :
    ∃ j, j < t ∧ i ≠ j ∧ U j = false ∧ sign (f j) e = true ∧
      ∀ a, a < t → i ≠ a → j ≠ a → sign (f a) e = false := by
  have both : ∃ j, j < t ∧ i ≠ j ∧ sign (f j) e = true ∧
      ∀ a, a < t → i ≠ a → j ≠ a → sign (f a) e = false := by
    obtain ⟨a,b,ha,hb,ab,u,v,only⟩ := doubleIndex two
    cases Nat.decEq a i with
    | isTrue eq => subst a; exact ⟨b,hb,ab,v,only⟩
    | isFalse ne =>
      cases Nat.decEq b i with
      | isTrue eq => subst b; exact ⟨a,ha,Ne.symm ab,u,fun j l x y => only j l y x⟩
      | isFalse nb => exact False.elim (Bool.false_ne_true ((only i hi ne nb).symm.trans hits))
  obtain ⟨j,hj,ij,h,only⟩ := both
  refine ⟨j,hj,ij,?_,h,only⟩
  cases hU : U j with
  | false => rfl
  | true =>
    have eq : radius t f U e = links t f e := by
      apply totalEq
      intro a ha
      unfold farHit response
      cases Nat.decEq i a with
      | isTrue w => subst a; rw [far]; rfl
      | isFalse ia =>
        cases Nat.decEq j a with
        | isTrue w => subst a; rw [hU]; rfl
        | isFalse ja => rw [only a ha ia ja]; cases U a <;> rfl
    rw [one,two] at eq
    exact False.elim (Nat.ne_of_lt (by decide : 1 < 2) eq)

theorem distantChoice {n t i : Nat} {f p : Nat → Word}
    (pick : Picks n t f (remote n t f) p) (hi : i < t) (far : remote n t f i = true)
    {e : Word} (a : Axis n e) (hit : sign (f i) e = true)
    (short : links t f e + radius t f (remote n t f) e ≤ 3) :
    Axis n (p i) ∧ Quiet n (demandAt t f (remote n t f) p) (p i) ∧
      links t f (p i) = 2 ∧ sign (f i) (p i) = true ∧ radius t f (remote n t f) (p i) = 1 := by
  have one : 1 ≤ radius t f (remote n t f) e := by
    apply Nat.le_trans _ (atIndex (fun j => flag (farHit (remote n t f) f e j)) hi)
    unfold farHit
    rw [far,hit]
    exact Nat.le_refl _
  have ge : 2 ≤ links t f e := by
    cases Nat.eq_or_lt_of_le (someResponse hi hit) with
    | inr lt => exact lt
    | inl eq => exact False.elim (Bool.false_ne_true ((nearUnit a eq.symm hit).symm.trans far))
  have two := Nat.le_antisymm (Nat.le_of_succ_le_succ
    (Nat.le_trans (Nat.add_le_add_left one _) short)) ge
  have once := Nat.le_antisymm (cancelSum 2 (Nat.le_trans (Nat.add_le_add_right ge _) short)) one
  have avail : availableAt t f (remote n t f) i e = true := by
    unfold availableAt
    rw [far]
    exact boolPair.mpr ⟨hit,boolPair.mpr ⟨decide_eq_true two,decide_eq_true once⟩⟩
  obtain ⟨b,good⟩ := (pick i hi).2 e a avail
  have free := quietUnit b (reserved pick hi a avail)
  unfold availableAt at good
  rw [far] at good
  obtain ⟨u,v⟩ := boolPair.mp good
  obtain ⟨v1,v2⟩ := boolPair.mp v
  exact ⟨b,free,of_decide_eq_true v1,u,of_decide_eq_true v2⟩

end QuantumBounds

namespace QuantumBounds

/-! ## An elementary syndrome correction with a specified cost -/

noncomputable def prices (t : Nat) (f : Nat → Word) (e : Word) :=
  factor (discounts t f e)

theorem onePrice {n t : Nat} {f : Nat → Word} {e : Word}
    (a : Axis n e) (l : links t f e = 1) : tariff n (prices t f) e = 3 := by
  rw [tariffSingle _ a]
  unfold prices discounts
  rw [l]
  rfl

theorem twoPrice {n t : Nat} {f : Nat → Word} {e : Word}
    (a : Axis n e) (l : links t f e = 2) : tariff n (prices t f) e = 4 := by
  rw [tariffSingle _ a]
  unfold prices discounts
  rw [l]
  rfl

def SingleBit (t : Nat) (f : Nat → Word) (i : Nat) (v : Word) : Prop :=
  sign (f i) v = true ∧ ∀ j, j < t → i ≠ j → sign (f j) v = false

theorem removeSecond {n t i : Nat} {f p : Nat → Word}
    (pick : Picks n t f (remote n t f) p) (hi : i < t) (far : remote n t f i = true)
    {e : Word} (a : Axis n e) (hit : sign (f i) e = true)
    (short : links t f e + radius t f (remote n t f) e ≤ 3) :
    ∃ v : Word, v.length = n ∧ Quiet n (demandAt t f (remote n t f) p) v ∧
      lengthOf false v ≤ 2 ∧ tariff n (prices t f) v ≤ 7 ∧ SingleBit t f i v := by
  obtain ⟨b,quiet,two,u,once⟩ := distantChoice pick hi far a hit short
  obtain ⟨j,hj,ij,near,v,only⟩ := secondHit hi far two u once
  obtain ⟨c,free,one,w⟩ := directChoice pick hj near
  have eq := b.1.trans c.1.symm
  have rest := singleResponse one hj w
  refine ⟨translate (p i) (p j),(sumLength _ _).trans b.1,quietAdd eq quiet free,?_,?_,?_,?_⟩
  · have tri := metricTriangle false eq
    rw [show lengthOf false (p i) = 1 from of_decide_eq_true b.2,
      show lengthOf false (p j) = 1 from of_decide_eq_true c.2] at tri
    exact tri
  · have bound := tariffSum (n := n) (prices t f) eq
    rw [twoPrice b two,onePrice c one] at bound
    exact bound
  · rw [signalRight _ _ _ eq,u,rest i hi (Ne.symm ij)]
    rfl
  · intro l hl il
    rw [signalRight _ _ _ eq]
    cases Nat.decEq j l with
    | isTrue jl => subst l; rw [v,w]; rfl
    | isFalse jl => rw [only l hl il jl,rest l hl jl]; rfl

theorem repairOne {n t i : Nat} {f p : Nat → Word}
    (pick : Picks n t f (remote n t f) p) (hi : i < t)
    {e : Word} (a : Axis n e) (hit : sign (f i) e = true)
    (short : links t f e + radius t f (remote n t f) e ≤ 3) :
    ∃ v : Word, v.length = n ∧ Quiet n (demandAt t f (remote n t f) p) v ∧
      lengthOf false v ≤ 1 + flag (remote n t f i) ∧
      tariff n (prices t f) v ≤ 3 + 4 * flag (remote n t f i) ∧ SingleBit t f i v := by
  cases h : remote n t f i with
  | true => exact removeSecond pick hi h a hit short
  | false =>
    obtain ⟨b,q,one,u⟩ := directChoice pick hi h
    exact ⟨p i,b.1,q,Nat.le_of_eq (of_decide_eq_true b.2),Nat.le_of_eq (onePrice b one),
      u,singleResponse one hi u⟩

end QuantumBounds

namespace QuantumBounds

/-! ## Matching the first r tests while leaving all later tests silent -/

def PartialSignal (t r : Nat) (f : Nat → Word) (e v : Word) : Prop :=
  (∀ i, i < r → sign (f i) v = sign (f i) e) ∧
  (∀ i, r ≤ i → i < t → sign (f i) v = false)

theorem signalStay {t r : Nat} {f : Nat → Word} {e v : Word}
    (old : PartialSignal t r f e v) (hr : r < t) (miss : sign (f r) e = false) :
    PartialSignal t (r+1) f e v := by
  refine ⟨?_,fun i h => old.2 i (Nat.le_of_succ_le h)⟩
  intro i hi
  cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
  | inl eq => subst i; exact (old.2 r (Nat.le_refl _) hr).trans miss.symm
  | inr lt => exact old.1 i lt

theorem signalAdd {t r : Nat} {f : Nat → Word} {e v x : Word}
    (old : PartialSignal t r f e v) (hr : r < t) (hit : sign (f r) e = true)
    (len : v.length = x.length) (single : SingleBit t f r x) :
    PartialSignal t (r+1) f e (translate v x) := by
  refine ⟨?_,?_⟩
  · intro i hi
    rw [signalRight _ _ _ len]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl eq =>
      subst i
      rw [old.2 r (Nat.le_refl _) hr,single.1,hit]
      rfl
    | inr lt =>
      rw [old.1 i lt,single.2 i (Nat.lt_trans lt hr) (Nat.ne_of_gt lt)]
      cases sign (f i) e <;> rfl
  · intro i lt hi
    rw [signalRight _ _ _ len,old.2 i (Nat.le_of_succ_le lt) hi,single.2 i hi (Nat.ne_of_lt lt)]
    rfl

theorem tariffZero (n : Nat) (F : Word → Nat) : tariff n F (identityWord n) = 0 := by
  apply Eq.trans _ ((axesConst n 0).trans (Nat.zero_mul _))
  apply axesEq
  intro e _
  rw [signZero]
  exact Nat.zero_mul _

theorem nextCounts (r : Nat) (f : Nat → Word) (U : Nat → Bool) (e : Word) :
    links (r+1) f e = links r f e + flag (sign (f r) e) ∧
    radius (r+1) f U e = radius r f U e + flag (if U r then sign (f r) e else false) :=
  ⟨rfl,rfl⟩

theorem whenQuiet {r : Nat} {f : Nat → Word} {e : Word} (U : Nat → Bool)
    (h : sign (f r) e = false) :
    links (r+1) f e = links r f e ∧ radius (r+1) f U e = radius r f U e := by
  obtain ⟨a,b⟩ := nextCounts r f U e
  rw [a,b,h]
  cases U r <;> exact ⟨rfl,rfl⟩

theorem whenLoud {r : Nat} {f : Nat → Word} {e : Word} (U : Nat → Bool)
    (h : sign (f r) e = true) :
    links (r+1) f e = links r f e + 1 ∧
      radius (r+1) f U e = radius r f U e + flag (U r) := by
  obtain ⟨a,b⟩ := nextCounts r f U e
  rw [a,b,h]
  cases U r <;> exact ⟨rfl,rfl⟩

end QuantumBounds

namespace QuantumBounds

/-! ## Completing short columns to short stabilizers

At most three elementary axes are needed in the correction. Its
syndrome equals the given column on every row. The correction never
uses a coordinate whose account is positive.
-/

theorem partialRepair {n t : Nat} {f p : Nat → Word}
    (pick : Picks n t f (remote n t f) p)
    {e : Word} (a : Axis n e) (short : links t f e + radius t f (remote n t f) e ≤ 3)
    {r : Nat} (hr : r ≤ t) :
    ∃ v : Word, v.length = n ∧ Quiet n (demandAt t f (remote n t f) p) v ∧
      lengthOf false v ≤ links r f e + radius r f (remote n t f) e ∧
      tariff n (prices t f) v ≤ 3 * links r f e + 4 * radius r f (remote n t f) e ∧
      PartialSignal t r f e v := by
  induction r with
  | zero =>
    refine ⟨identityWord n,identityLength _,fun _ _ _ => signZero _ _,?_,?_,
      fun i hi => False.elim (Nat.not_lt_zero i hi),fun _ _ _ => paddedZero _ _⟩
    · rw [metricOrigin]; exact Nat.zero_le _
    · rw [tariffZero]; exact Nat.zero_le _
  | succ r ih =>
    obtain ⟨v,l,q,w,b,m⟩ := ih (Nat.le_of_succ_le hr)
    cases hit : sign (f r) e with
    | false =>
      obtain ⟨x,y⟩ := whenQuiet (remote n t f) hit
      rw [x,y]
      exact ⟨v,l,q,w,b,signalStay m hr hit⟩
    | true =>
      obtain ⟨x,lx,qx,wx,bx,u⟩ := repairOne pick hr a hit short
      obtain ⟨h1,h2⟩ := whenLoud (remote n t f) hit
      have eq := l.trans lx.symm
      refine ⟨translate v x,(sumLength _ _).trans l,quietAdd eq q qx,?_,?_,signalAdd m hr hit eq u⟩
      · rw [h1,h2,weave]
        exact Nat.le_trans (metricTriangle false eq) (Nat.add_le_add w wx)
      · rw [h1,h2,Nat.mul_succ,Nat.mul_add,weave]
        exact Nat.le_trans (tariffSum _ eq) (Nat.add_le_add b bx)

theorem privateSignal {n : Nat} {e v : Word} {R : Word → Nat}
    (a : Axis n e) (pos : 0 < R e) (l : v.length = n) (q : Quiet n R v) :
    sign (translate e v) (mate e) = true ∧
      ∀ p, Axis n p → 0 < R p → sign (translate e v) (mate p) = true → e = p := by
  have eq := a.1.trans l.symm
  refine ⟨?_,?_⟩
  · rw [signSum _ _ _ eq,mateHit a.2,q e a pos]
    rfl
  · intro p b h y
    rw [signSum _ _ _ eq,q p b h] at y
    apply readAxis a b
    cases z : sign e (mate p) with
    | true => rfl
    | false => rw [z] at y; exact False.elim (Bool.false_ne_true y)

theorem balancedEntries {n t : Nat} {f p : Nat → Word} {C : Word → Bool}
    (test : Resolves n t C f) (pick : Picks n t f (remote n t f) p) :
    HasEntries n C (prices t f) (demandAt t f (remote n t f) p) := by
  intro e a pos
  obtain ⟨short,budget⟩ := shortBill (radiusLe _ _ _ _) (unitRadius a) pos
  obtain ⟨v,l,q,w,b,m⟩ := partialRepair pick a short (Nat.le_refl t)
  have eq := a.1.trans l.symm
  have len := (sumLength e v).trans a.1
  have small := metricTriangle false eq
  rw [show lengthOf false e = 1 from of_decide_eq_true a.2] at small
  have four : lengthOf false (translate e v) ≤ 4 :=
    Nat.le_trans small (Nat.add_le_add_left (Nat.le_trans w short) 1)
  refine ⟨translate e v,len,test _ len (Nat.le_trans (metricLower _ _) four) ?_,four,?_,
    privateSignal a pos l q⟩
  · intro i hi
    rw [signalRight _ _ _ eq,m.1 i hi]
    cases sign (f i) e <;> rfl
  · have cost := tariffSum (n := n) (prices t f) eq
    rw [tariffSingle _ a] at cost
    exact Nat.le_trans (Nat.add_le_add_right
      (Nat.le_trans cost (Nat.add_le_add_left b _)) _) budget

end QuantumBounds

namespace QuantumBounds

/-! ## Descent under changes of generators

A hypothetical excess in dimension would decrease a natural number
at every change of generators. The proof uses the current value as
a bound on the number of steps. No minimizing basis is assumed.
-/

theorem trade {a u v s b r m : Nat} (old : a+s ≤ u+b+r) (next : v+r ≤ 16*m+s)
    (room : b ≤ 10*m) : a+v ≤ 26*m+u := by
  apply cancelSum s
  rw [← Nat.add_assoc, Nat.add_comm s a]
  apply Nat.le_trans (Nat.add_le_add_right old _)
  rw [Nat.add_assoc (u+b), Nat.add_comm r v]
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left room u) next)
  apply Nat.le_of_eq
  rw [← Nat.add_assoc (u + 10*m), Nat.add_assoc u (10*m),← distribute,
    Nat.add_comm (u + (10+16)*m) s, Nat.add_comm u]

theorem exchangeFrame {n d m t : Nat} {C G : Word → Bool} {f : Nat → Word}
    (code : Stabilizer n d C G) (rank : mass n C = 2^m) (dist : 5 ≤ d)
    (sparse : ∀ a : Word, a.length = n → G a = true → lengthOf false a ≤ 4)
    (count : t ≤ m) (rows : Frame n t G f) :
    ∃ r g, r ≤ m ∧ Frame n r G g ∧ 24*n + invoice n r g ≤ 26*m + invoice n t f := by
  obtain ⟨unit,group,_,gen,checks,det⟩ := code
  obtain ⟨p,pick⟩ := chooseSites n t f (remote n t f)
  have old := sumOfBills rows pick
  have test := resolveTests gen det dist (fun _ _ h => h) rows.1
  obtain ⟨j,H,part,funds⟩ := insertEntries unit rank group (balancedEntries test pick)
  obtain ⟨r,g,le,fr,next⟩ := completeFrame (D := discounts t f) rank group checks sparse part funds
  exact ⟨r,g,le,fr,trade old next (Nat.mul_le_mul_left 10 count)⟩

theorem gainLimit {a b : Nat} {P : Nat → Prop} (start : ∃ x, P x)
    (step : ∀ x, P x → ∃ y, P y ∧ a+y ≤ b+x) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inr h => exact h
  | inl h =>
    suffices bound : ∀ fuel x, x < fuel → P x → False by
      obtain ⟨x,hx⟩ := start
      exact False.elim (bound (x+1) x (Nat.lt_succ_self x) hx)
    intro fuel
    induction fuel with
    | zero => exact fun x hx => False.elim (Nat.not_lt_zero x hx)
    | succ r ih =>
      intro x hx px
      obtain ⟨y,py,hy⟩ := step x px
      have z := Nat.le_trans (Nat.add_le_add_right h y) hy
      rw [Nat.succ_add] at z
      have lt : y < x := cancelSum b z
      exact ih y (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ hx)) py

theorem rankTwelve {n d m : Nat} {C G : Word → Bool}
    (code : Stabilizer n d C G) (rank : mass n C = 2^m) (dist : 5 ≤ d)
    (sparse : ∀ a : Word, a.length = n → G a = true → lengthOf false a ≤ 4) :
    12*n ≤ 13*m := by
  have first : Saved n (fun e => factor false) 0 0 (fits (fun _ => false)) :=
    ⟨_,frameStart n,Nat.le_refl _⟩
  obtain ⟨t,f,le,fr,_⟩ := completeFrame (D := fun _ => false) rank code.2.1
    code.2.2.2.2.1 sparse (trivialSubgroup code.1) first
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [← reassoc,← reassoc]
  apply gainLimit (P := fun x => ∃ j g, j ≤ m ∧ Frame n j G g ∧ invoice n j g = x)
    ⟨_,t,f,le,fr,rfl⟩
  intro x px
  obtain ⟨j,h,hj,hf,eq⟩ := px
  obtain ⟨r,g,b,u,s⟩ := exchangeFrame code rank dist sparse hj hf
  rw [eq] at s
  exact ⟨_,⟨r,g,b,u,rfl⟩,s⟩

/-- Each logical qubit requires at least thirteen physical qubits
    if every check has binary weight at most four and d is at least five.
    The two components of a Y count separately. -/
theorem binaryThirteen {n k d m : Nat} {C G : Word → Bool}
    (code : Stabilizer n d C G) (rank : mass n C = 2^m) (dim : k+m = n) (dist : 5 ≤ d)
    (sparse : ∀ a : Word, a.length = n → G a = true → lengthOf false a ≤ 4) :
    13*k ≤ n := by
  have h := rankTwelve code rank dist sparse
  have both := Nat.add_le_add_right h (13*k)
  rw [← Nat.mul_add,Nat.add_comm m k,dim] at both
  apply cancelSum (12*n)
  rw [show 12*n+n = 13*n from (Nat.succ_mul 12 n).symm]
  exact both

/-- In particular, ordinary weight suffices on CSS rows. Only the
    absence of Y on the given rows is required. Degeneracy is allowed. -/
theorem cssThirteen {n k d m : Nat} {C G : Word → Bool}
    (code : Stabilizer n d C G) (rank : mass n C = 2^m) (dim : k+m = n) (dist : 5 ≤ d)
    (sparse : ∀ a : Word, a.length = n → G a = true → weight a ≤ 4)
    (binary : ∀ a : Word, a.length = n → G a = true → ∀ i, i < a.length → symbol a i ≠ flipY) :
    13*k ≤ n :=
  binaryThirteen code rank dim dist
    (fun a la ga => (binaryLength a (binary a la ga)).symm ▸ sparse a la ga)

end QuantumBounds
