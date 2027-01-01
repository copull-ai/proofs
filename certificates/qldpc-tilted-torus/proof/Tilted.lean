set_option genInjectivity false

/- SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
   Natsuki Yamaguchi · "Copull"
   https://copull.ai · https://github.com/copull-ai/proofs
-/
namespace QldpcCongruentProof.Tilted

/-- Process n terms of a finite sum in their given order. -/
def scan {S A : Type} (step : S → A → S) (start : S) (xs : Nat → A) : Nat → S
  | 0 => start
  | n+1 => step (scan step start xs n) (xs n)

/-- A representation that intertwines one step intertwines every prefix. -/
theorem scan_map {S T A B : Type} (f : S → A → S) (g : T → B → T)
    (encode : S → T) (pack : A → B)
    (h : ∀ s a, g (encode s) (pack a) = encode (f s a))
    (s : S) (xs : Nat → A) (n : Nat) :
    scan g (encode s) (fun j => pack (xs j)) n = encode (scan f s xs n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (congrArg (fun x => g x (pack (xs n))) ih).trans (h _ _)

def toggle (a b : Bool) : Bool :=
  match a with
  | false => b
  | true => !b

/-- The alternating binary form evaluated on one coordinate. -/
def cross (x z u v : Bool) : Bool :=
  toggle (x && v) (z && u)

theorem cross_self (x z : Bool) : cross x z x z = false := by
  cases x <;> cases z <;> rfl

theorem cross_swap (x z u v : Bool) : cross x z u v = cross u v x z := by
  cases x <;> cases z <;> cases u <;> cases v <;> rfl

def bit (a : Bool) : UInt64 :=
  match a with
  | false => 0
  | true => 1

def flag (x : UInt64) : Bool := if x < 1 then false else true

/-- Boolean addition as a word polynomial at the embedded bits. -/
def mix (a b : UInt64) : UInt64 := a+b-2*a*b

theorem mix_bit (a b : Bool) : mix (bit a) (bit b) = bit (toggle a b) := by
  cases a <;> cases b <;> rfl

theorem product_bit (a b : Bool) : bit a * bit b = bit (a && b) := by
  cases a <;> cases b <;> rfl

theorem flag_bit (a : Bool) : flag (bit a) = a := by
  cases a <;> rfl

/-- One step reads all word inputs using zero versus nonzero. -/
def stepWord (s x z u v : UInt64) : UInt64 :=
  mix (bit (flag s)) (mix (bit (flag x) * bit (flag v)) (bit (flag z) * bit (flag u)))

theorem step_truth (s x z u v : UInt64) :
    stepWord s x z u v =
      bit (toggle (flag s) (cross (flag x) (flag z) (flag u) (flag v))) := by
  unfold stepWord cross
  rw [product_bit, product_bit, mix_bit, mix_bit]

end QldpcCongruentProof.Tilted

namespace QldpcCongruentProof.Tilted

def sequenceForm (x z u v : Nat → Bool) (n : Nat) : Bool :=
  scan toggle false (fun i => cross (x i) (z i) (u i) (v i)) n

theorem form_zero (x z : Nat → Bool) (n : Nat) :
    sequenceForm x z x z n = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change toggle (sequenceForm x z x z n) (cross _ _ _ _) = false
    rw [ih, cross_self]
    rfl

theorem form_swap (x z u v : Nat → Bool) (n : Nat) :
    sequenceForm x z u v n = sequenceForm u v x z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change toggle (sequenceForm x z u v n) (cross _ _ _ _) =
      toggle (sequenceForm u v x z n) (cross _ _ _ _)
    rw [ih, cross_swap (x n) (z n)]

def wordForm (x z u v : Nat → UInt64) : Nat → UInt64
  | 0 => 0
  | n+1 => stepWord (wordForm x z u v n) (x n) (z n) (u n) (v n)

theorem wordForm_truth (x z u v : Nat → UInt64) (n : Nat) :
    wordForm x z u v n =
      bit (sequenceForm (flag ∘ x) (flag ∘ z) (flag ∘ u) (flag ∘ v) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change stepWord (wordForm x z u v n) (x n) (z n) (u n) (v n) = _
    rw [step_truth, ih, flag_bit]
    rfl

def channel (x z : Nat → Bool) (i : Nat) : Bool := x i || z i

def pulse (b : Bool) : Nat :=
  match b with
  | false => 0
  | true => 1

def addOne (s : Nat) (a : Bool) : Nat := s + pulse a

def supportSize (x z : Nat → Bool) (n : Nat) : Nat :=
  scan addOne 0 (channel x z) n

def hitBit (x z : UInt64) : UInt64 := bit (flag x || flag z)

def stepCount (s a : UInt64) : UInt64 := s + a

theorem as_sum (x z : Nat → Bool) (n : Nat) :
    scan Nat.add 0 (fun j => pulse (channel x z j)) n = supportSize x z n :=
  scan_map addOne Nat.add (fun t => t) pulse (fun _ _ => rfl) 0 (channel x z) n

theorem support_bound (x z : Nat → Bool) (n : Nat) :
    supportSize x z n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    change supportSize x z n + pulse (channel x z n) ≤ n.succ
    cases channel x z n with
    | false => exact Nat.le.step ih
    | true => exact Nat.succ_le_succ ih

theorem small_word (x : Nat) (h : x < UInt64.size) : x % UInt64.size = x := by
  cases x with
  | zero => rfl
  | succ a =>
    change (if UInt64.size ≤ a+1 then Nat.modCore (a+1) UInt64.size else a+1) = a+1
    split
    · exact False.elim (Nat.not_le_of_gt h (by assumption))
    · rfl

theorem bit_value (b : Bool) : (bit b).toNat = pulse b := by
  cases b <;> rfl

theorem word_weight (x z : Nat → UInt64) (n : Nat) (hn : n < UInt64.size) :
    (scan stepCount 0 (fun i => hitBit (x i) (z i)) n).toNat =
      supportSize (flag ∘ x) (flag ∘ z) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (scan stepCount 0 (fun i => hitBit (x i) (z i)) n + hitBit (x n) (z n)).toNat =
      supportSize (flag ∘ x) (flag ∘ z) n.succ
    rw [UInt64.toNat_add, ih (Nat.lt_trans (Nat.lt_succ_self n) hn)]
    unfold hitBit
    rw [bit_value]
    exact small_word _ (Nat.lt_of_le_of_lt (support_bound (flag ∘ x) (flag ∘ z) n.succ) hn)

end QldpcCongruentProof.Tilted

namespace QldpcCongruentProof.Tilted

abbrev Operator := (Nat → Bool) × (Nat → Bool)

def pairing (n : Nat) (u v : Operator) : Bool :=
  sequenceForm u.1 u.2 v.1 v.2 n

def mass (n : Nat) (u : Operator) : Nat := supportSize u.1 u.2 n

def quiet (n : Nat) (checks : Operator → Prop) (u : Operator) : Prop :=
  ∀ c, checks c → pairing n u c = false

/-- A nonzero class of the normalizer pairs with some other normalizer word. -/
def logical (n : Nat) (checks : Operator → Prop) (u : Operator) : Prop :=
  quiet n checks u ∧ ∃ v, quiet n checks v ∧ pairing n u v = true

theorem partner_distinct {n : Nat} {u v : Operator} (h : pairing n u v = true) :
    u ≠ v ∧ pairing n v u = true := by
  constructor
  · intro e
    subst v
    exact Bool.noConfusion ((form_zero u.1 u.2 n).symm.trans h)
  · exact (form_swap v.1 v.2 u.1 u.2 n).trans h

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

theorem bound_total {f g : Nat → Nat} (n : Nat) (h : ∀ i, i < n → f i ≤ g i) :
    total f n ≤ total g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.le.step hi))) (h n (Nat.le_refl _))

theorem total_add (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total (fun i => f i + g i) n + (f n + g n) =
      (total f n + f n) + (total g n + g n)
    rw [ih, Nat.add_assoc, ← Nat.add_assoc (total g n), Nat.add_comm (total g n) (f n),
      Nat.add_assoc, Nat.add_assoc]

theorem total_zero (n : Nat) : total (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem exchange (f : Nat → Nat → Nat) (a b : Nat) :
    total (fun j => total (f j) b) a = total (fun i => total (fun j => f j i) a) b := by
  induction a with
  | zero => exact (total_zero b).symm
  | succ a ih =>
    change total (fun j => total (f j) b) a + total (f a) b =
      total (fun i => total (fun j => f j i) a + f a i) b
    rw [ih, total_add]

theorem step_price (a b : Bool) : pulse (toggle a b) ≤ pulse a + pulse b := by
  cases a <;> cases b <;> decide

def clash (u v : Operator) (i : Nat) : Nat :=
  pulse (cross (u.1 i) (u.2 i) (v.1 i) (v.2 i))

theorem pairing_bound (n : Nat) (u v : Operator) :
    pulse (pairing n u v) ≤ total (clash u v) n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    exact Nat.le_trans (step_price (pairing n u v) (cross (u.1 n) (u.2 n) (v.1 n) (v.2 n)))
      (Nat.add_le_add_right ih _)

def load (c : Nat) (u : Operator) (i : Nat) : Nat :=
  c * pulse (channel u.1 u.2 i)

theorem load_total (c n : Nat) (u : Operator) :
    total (load c u) n = c * mass n u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total (load c u) n + c * pulse (channel u.1 u.2 n) =
      c * (mass n u + pulse (channel u.1 u.2 n))
    rw [ih]
    cases channel u.1 u.2 n with
    | false => rfl
    | true => rw [show pulse true = 1 from rfl, Nat.mul_one, Nat.mul_succ]

def capacity (c n m : Nat) (D : Nat → Operator) : Prop :=
  ∀ i, i < n → ∀ u, total (fun j => clash u (D j) i) m ≤ load c u i

def detected (n m : Nat) (D : Nat → Operator) (u : Operator) : Nat :=
  total (fun j => pulse (pairing n u (D j))) m

/-- A family of probes can count a physical site at most c times.
    Repetition of a probe represents an integer multiplier. -/
theorem detector_bound {c n m : Nat} {D : Nat → Operator} (h : capacity c n m D)
    (u : Operator) : detected n m D u ≤ c * mass n u := by
  rw [← load_total]
  have first := bound_total (f := fun j => pulse (pairing n u (D j)))
    (g := fun j => total (clash u (D j)) n) m (fun j _ => pairing_bound n u (D j))
  rw [exchange (fun j => clash u (D j)) m n] at first
  exact Nat.le_trans first (bound_total n (fun i hi => h i hi u))

end QldpcCongruentProof.Tilted

namespace QldpcCongruentProof.Tilted

/-- A single-coordinate test chosen opposite to the local Pauli if present. -/
def needle (u : Operator) (j : Nat) : Operator :=
  (fun i => if i = j then !u.1 i else false, fun i => if i = j then u.1 i else false)

theorem cross_absent (a b : Bool) : cross a b false false = false := by
  cases a <;> cases b <;> rfl

theorem cross_opposite (a b : Bool) : cross a b (!a) a = (a || b) := by
  cases a <;> cases b <;> rfl

theorem needle_miss (x u : Operator) {i j : Nat} (h : i ≠ j) :
    cross (x.1 i) (x.2 i) ((needle u j).1 i) ((needle u j).2 i) = false := by
  unfold needle
  change cross (x.1 i) (x.2 i) (if i = j then !u.1 i else false)
    (if i = j then u.1 i else false) = false
  split
  · contradiction
  · exact cross_absent _ _

theorem needle_once (u : Operator) (i : Nat) :
    cross (u.1 i) (u.2 i) ((needle u i).1 i) ((needle u i).2 i) = channel u.1 u.2 i := by
  unfold needle
  change cross (u.1 i) (u.2 i) (if i = i then !u.1 i else false)
    (if i = i then u.1 i else false) = _
  split
  · exact cross_opposite _ _
  · contradiction

theorem toggle_absent (a : Bool) : toggle a false = a := by
  cases a <;> rfl

theorem outside (n j : Nat) (u : Operator) (h : n ≤ j) :
    pairing n u (needle u j) = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change toggle (pairing n u (needle u j)) (cross (u.1 n) (u.2 n)
      ((needle u j).1 n) ((needle u j).2 n)) = false
    rw [needle_miss _ _ (Nat.ne_of_lt h), toggle_absent]
    exact ih (Nat.le_of_succ_le h)

theorem inside (n j : Nat) (u : Operator) (h : j < n) :
    pairing n u (needle u j) = channel u.1 u.2 j := by
  induction n with
  | zero => exact False.elim (Nat.not_succ_le_zero _ h)
  | succ n ih =>
    change toggle (pairing n u (needle u j)) (cross (u.1 n) (u.2 n)
      ((needle u j).1 n) ((needle u j).2 n)) = _
    cases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ h) with
    | inl e =>
      subst j
      rw [needle_once, outside n n u (Nat.le_refl n)]
      rfl
    | inr hlt =>
      rw [needle_miss _ _ (Nat.ne_of_gt hlt), toggle_absent]
      exact ih hlt

end QldpcCongruentProof.Tilted

namespace QldpcCongruentProof.Tilted

abbrev Raw := (Nat → UInt64) × (Nat → UInt64)

def read (w : Raw) : Operator := (flag ∘ w.1, flag ∘ w.2)

def family (r : Nat) (h : Nat → Raw) (u : Operator) : Prop :=
  ∃ i, i < r ∧ read (h i) = u

def phaseWord (n : Nat) (u v : Raw) : UInt64 :=
  wordForm u.1 u.2 v.1 v.2 n

def sizeWord (n : Nat) (u : Raw) : UInt64 :=
  scan stepCount 0 (fun i => hitBit (u.1 i) (u.2 i)) n

def clean (n r : Nat) (h : Nat → Raw) (u : Raw) : Prop :=
  ∀ i, i < r → phaseWord n u (h i) = 0

theorem phase_reads (n : Nat) (u v : Raw) :
    flag (phaseWord n u v) = pairing n (read u) (read v) :=
  (congrArg flag (wordForm_truth u.1 u.2 v.1 v.2 n)).trans (flag_bit _)

theorem clean_reads {n r : Nat} {h : Nat → Raw} {u : Raw} (hc : clean n r h u) :
    quiet n (family r h) (read u) := by
  intro c hx
  obtain ⟨i,hi,e⟩ := hx
  subst c
  rw [← phase_reads, hc i hi]
  rfl

theorem word_sum (n : Nat) (u : Raw) (h : n < UInt64.size) :
    (sizeWord n u).toNat = mass n (read u) ∧
      (sizeWord n u).toNat =
        scan Nat.add 0 (fun i => pulse (channel (read u).1 (read u).2 i)) n :=
  ⟨word_weight u.1 u.2 n h, (word_weight u.1 u.2 n h).trans (as_sum _ _ _).symm⟩

def exactAt (n d : Nat) (C : Operator → Prop) : Prop :=
  (∃ u, logical n C u ∧ mass n u = d) ∧ (∀ u, logical n C u → d ≤ mass n u)

end QldpcCongruentProof.Tilted

namespace QldpcCongruentProof.Tilted

theorem restore (x y : Nat) (h : y ≤ x) : x - y + y = x := by
  induction y generalizing x with
  | zero => rfl
  | succ y ih =>
    cases x with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ x =>
      rw [Nat.succ_sub_succ]
      exact congrArg Nat.succ (ih x (Nat.le_of_succ_le_succ h))

theorem unshift (x y : Nat) : x + y - x = y := by
  induction x with
  | zero => rw [Nat.zero_add]; rfl
  | succ x ih =>
    rw [Nat.succ_add, Nat.succ_sub_succ]
    exact ih

theorem one_wrap_core (a b : Nat) (hb : 0 < b) (h : b ≤ a+1)
    (ht : a+1-b < b) : Nat.modCore (a+1) b = a+1-b := by
  unfold Nat.modCore
  split
  · rw [Nat.modCore.go]
    split
    · rw [Nat.modCore.go]
      split
      · exact False.elim (Nat.not_le_of_gt ht (by assumption))
      · rfl
    · contradiction
  · contradiction

theorem one_wrap (x : Nat) (h : UInt64.size ≤ x)
    (ht : x - UInt64.size < UInt64.size) : x % UInt64.size = x - UInt64.size := by
  cases x with
  | zero => exact False.elim (Nat.not_le_of_gt (show 0 < UInt64.size from by decide) h)
  | succ a =>
    change (if UInt64.size ≤ a+1 then Nat.modCore (a+1) UInt64.size else a+1) = _
    split
    · exact one_wrap_core _ _ (by decide) h ht
    · rename_i bad
      exact False.elim (bad h)

theorem reduced_gap {x y : UInt64} (h : y ≤ x) :
    (x-y).toNat = x.toNat - y.toNat := by
  have e : UInt64.size - y.toNat + x.toNat = UInt64.size + (x.toNat-y.toNat) := by
    calc
      _ = UInt64.size - y.toNat + ((x.toNat-y.toNat)+y.toNat) :=
        congrArg (fun t => UInt64.size-y.toNat+t) (restore _ _ h).symm
      _ = _ := by
        rw [Nat.add_comm (x.toNat-y.toNat), ← Nat.add_assoc, restore _ _ (Nat.le_of_lt y.toNat_lt)]
  have l : x.toNat-y.toNat < UInt64.size :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.toNat_lt
  rw [UInt64.toNat_sub, e, one_wrap _ (Nat.le_add_right _ _)
    (by rw [unshift]; exact l), unshift]

end QldpcCongruentProof.Tilted

namespace QldpcCongruentProof.Tilted

def gap (x y : UInt64) : Nat :=
  if x < y then y.toNat - x.toNat else x.toNat - y.toNat

def gapWord (x y : UInt64) : UInt64 :=
  if x < y then y-x else x-y

theorem gap_truth (x y : UInt64) : (gapWord x y).toNat = gap x y := by
  unfold gapWord gap
  split
  · exact reduced_gap (Nat.le_of_lt (by assumption))
  · exact reduced_gap (Nat.le_of_not_gt (by assumption))

def sq (a b : Nat) : Nat := a*a + b*b

def distanceWord (x y u v : UInt64) : UInt64 :=
  let a := gapWord x u
  let b := gapWord y v
  a*a + b*b

theorem squares_truth (a b : UInt64)
    (h : sq a.toNat b.toNat < UInt64.size) :
    (a*a+b*b).toNat = sq a.toNat b.toNat := by
  unfold sq at *
  have ha := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h
  have hb := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h
  rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mul, small_word _ ha, small_word _ hb]
  exact small_word _ h

theorem distance_truth (x y u v : UInt64)
    (h : sq (gap x u) (gap y v) < UInt64.size) :
    (distanceWord x y u v).toNat = sq (gap x u) (gap y v) := by
  rw [← gap_truth, ← gap_truth] at h ⊢
  exact squares_truth _ _ h

abbrev Map2 := Nat → UInt64 × UInt64

def sep (p : Map2) (i j : Nat) : Nat :=
  sq (gap (p i).1 (p j).1) (gap (p i).2 (p j).2)

def testSep (p : Map2) (i j : Nat) : UInt64 :=
  distanceWord (p i).1 (p i).2 (p j).1 (p j).2

def coface (r : Nat) (h : Nat → Raw) (i j : Nat) : Prop :=
  ∃ t, t < r ∧ channel (read (h t)).1 (read (h t)).2 i = true ∧
    channel (read (h t)).1 (read (h t)).2 j = true

def geometry (n r : Nat) (h : Nat → Raw) (p : Map2) (unit radius : Nat) : Prop :=
  ∀ i j, i < j → j < n →
    unit ≤ sep p i j ∧ (coface r h i j → sep p i j ≤ radius)

def fits (n : Nat) (p : Map2) : Prop :=
  ∀ i j, i < j → j < n → sep p i j < UInt64.size

def packed (n r : Nat) (h : Nat → Raw) (p : Map2) (unit radius : UInt64) : Prop :=
  ∀ i j, i < j → j < n →
    unit ≤ testSep p i j ∧ (coface r h i j → testSep p i j ≤ radius)

theorem location_iff {n r : Nat} {h : Nat → Raw} {p : Map2} (hw : fits n p)
    (unit radius : UInt64) :
    packed n r h p unit radius ↔ geometry n r h p unit.toNat radius.toNat := by
  have t : ∀ i j, i < j → j < n → (testSep p i j).toNat = sep p i j :=
    fun i j hij hj => distance_truth _ _ _ _ (hw i j hij hj)
  constructor
  · intro test i j hi hj
    rw [← t i j hi hj]
    exact test i j hi hj
  · intro proof i j hi hj
    have q := proof i j hi hj
    rw [← t i j hi hj] at q
    exact q

end QldpcCongruentProof.Tilted

namespace QldpcCongruentProof.Tilted

def plus (u v : Operator) : Operator :=
  (fun i => toggle (u.1 i) (v.1 i), fun i => toggle (u.2 i) (v.2 i))

def empty : Operator := (fun _ => false, fun _ => false)

theorem cross_plus (x z y t p q : Bool) :
    cross (toggle x y) (toggle z t) p q =
    toggle (cross x z p q) (cross y t p q) := by
  cases x <;> cases z <;> cases y <;> cases t <;> cases p <;> cases q <;> rfl

theorem grid_toggle (a b c d : Bool) :
    toggle (toggle a b) (toggle c d) = toggle (toggle a c) (toggle b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem sum_form (u v z : Operator) (n : Nat) :
    pairing n (plus u v) z = toggle (pairing n u z) (pairing n v z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change toggle (pairing n (plus u v) z)
      (cross (toggle (u.1 n) (v.1 n)) (toggle (u.2 n) (v.2 n)) (z.1 n) (z.2 n)) = _
    rw [ih, cross_plus, grid_toggle]
    rfl

def vanishes (n : Nat) (u : Operator) : Prop :=
  ∀ i, i < n → u.1 i = false ∧ u.2 i = false

theorem form_absent {n : Nat} {u : Operator} (z : Operator) (h : vanishes n u) :
    pairing n u z = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨x,y⟩ := h n (Nat.lt_succ_self _)
    change toggle (pairing n u z) (cross (u.1 n) (u.2 n) (z.1 n) (z.2 n)) = _
    rw [x,y,ih (fun i hi => h i (Nat.le.step hi))]
    rfl

def combine (H : Nat → Operator) (a : Nat → Bool) : Nat → Operator
  | 0 => empty
  | i+1 => if a i then plus (combine H a i) (H i) else combine H a i

def dualFamily (n r : Nat) (H G : Nat → Operator) : Prop :=
  ∀ i j, i < r → j < r → pairing n (H i) (G j) = if i = j then true else false

def independentRows (n r : Nat) (H : Nat → Operator) : Prop :=
  ∀ a, vanishes n (combine H a r) → ∀ i, i < r → a i = false

theorem read_row {H G : Nat → Operator} {n r : Nat} (h : dualFamily n r H G)
    (a : Nat → Bool) (j : Nat) (hj : j < r) :
    ∀ t, t ≤ r → pairing n (combine H a t) (G j) = if j < t then a j else false := by
  intro t
  induction t with
  | zero =>
    intro _
    have z := form_absent (n := n) (u := empty) (G j) (fun _ _ => ⟨rfl,rfl⟩)
    split
    · exact False.elim (Nat.not_lt_zero _ (by assumption))
    · exact z
  | succ t ih =>
    intro ht
    have old := ih (Nat.le_of_succ_le ht)
    rw [combine]
    cases Nat.decEq t j with
    | isTrue eq =>
      subst t
      have atj : pairing n (combine H a j) (G j) = false := by
        rw [old]; split
        · exact False.elim (Nat.lt_irrefl _ (by assumption))
        · rfl
      have one : pairing n (H j) (G j) = true := by
        rw [h _ _ hj hj]; split
        · rfl
        · contradiction
      rw [ite_eq_left (Nat.lt_succ_self j)]
      cases ax : a j with
      | false => exact atj
      | true => exact (sum_form _ _ _ _).trans (by rw [atj,one]; rfl)
    | isFalse ne =>
      have zero : pairing n (H t) (G j) = false := by
        rw [h _ _ ht hj, ite_eq_right ne]
      have prev : pairing n (combine H a t) (G j) = if j < t+1 then a j else false := by
        rw [old]
        cases Nat.lt_or_ge j t with
        | inl lt => rw [ite_eq_left lt, ite_eq_left (show j < t+1 from Nat.le.step lt)]
        | inr le =>
          have gt : t < j := Nat.lt_of_le_of_ne le ne
          rw [ite_eq_right (Nat.not_lt_of_ge le), ite_eq_right (show ¬ j < t+1 from Nat.not_lt_of_ge gt)]
      cases a t with
      | false => exact prev
      | true =>
        change pairing n (plus _ _) _ = _
        rw [sum_form, zero, toggle_absent]
        exact prev

theorem independent_of_dual {n r : Nat} {H G : Nat → Operator} (h : dualFamily n r H G) :
    independentRows n r H := by
  intro a flat i hi
  have t := read_row h a i hi r (Nat.le_refl _)
  rw [ite_eq_left hi, form_absent _ flat] at t
  exact t.symm

def commutes (n : Nat) (C : Operator → Prop) : Prop :=
  ∀ v, C v → quiet n C v

end QldpcCongruentProof.Tilted

namespace QldpcCongruentProof.Tilted

theorem cancel_prefix {a b c : Nat} (h : a+b ≤ a+c) : b ≤ c := by
  induction a with
  | zero => rw [Nat.zero_add,Nat.zero_add] at h; exact h
  | succ a ih =>
    rw [Nat.succ_add,Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

end QldpcCongruentProof.Tilted

namespace QldpcCongruentProof.Tilted

theorem toggle_zero (x y : Bool) : toggle x y = false ↔ x = y := by
  cases x <;> cases y <;> constructor <;> intro h <;> cases h <;> rfl

end QldpcCongruentProof.Tilted

namespace QldpcCongruentProof.Tilted

theorem distribute (x y z : Nat) : x * (y+z) = x*y + x*z := by
  induction z with
  | zero => rfl
  | succ z ih =>
    rw [Nat.add_succ, Nat.mul_succ, Nat.mul_succ x z, ih, Nat.add_assoc]

theorem factors (x y z : Nat) : (x+y)*z = x*z + y*z := by
  induction y with
  | zero => rw [Nat.zero_mul,Nat.add_zero,Nat.add_zero]
  | succ y ih =>
    rw [Nat.add_succ, Nat.succ_mul, Nat.succ_mul y z, ih, Nat.add_assoc]

theorem regroup (x y z : Nat) : x*(y*z) = (x*y)*z := by
  induction z with
  | zero => rfl
  | succ z ih =>
    rw [Nat.mul_succ, Nat.mul_succ, distribute, ih]

theorem mono_scale {x y : Nat} (a : Nat) (h : x ≤ y) : a*x ≤ a*y := by
  induction a with
  | zero => rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le_refl _
  | succ a ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact Nat.add_le_add ih h

theorem divide_scale {x y a : Nat} (h : (a+1)*x ≤ (a+1)*y) : x ≤ y := by
  cases Nat.lt_or_ge y x with
  | inl smaller =>
    have t := mono_scale (a+1) smaller
    rw [Nat.mul_succ] at t
    have bad : (a+1)*y + (a+1) ≤ (a+1)*y + 0 := Nat.le_trans t h
    exact False.elim (Nat.not_succ_le_zero _ (cancel_prefix bad))
  | inr bound => exact bound

/-- Two incidence inequalities after removing sites fixed by a single letter.
    A site incident on just two rows contributes to p. A missing row
    incidence contributes to a. -/
theorem degree_bound {r k p a : Nat}
    (sites : 3*(r+k)+a ≤ 4*r+p) (pairs : 4*p ≤ a+2*r) :
    3*k ≤ r+k := by
  have b := mono_scale 4 sites
  rw [distribute, distribute 4 (4*r), regroup, regroup 4 4 r] at b
  have d := Nat.le_trans b (Nat.add_le_add_left pairs (16*r))
  rw [Nat.add_comm (12*(r+k)), Nat.add_comm a, ← Nat.add_assoc, ← factors,
    Nat.add_comm (18*r)] at d
  have extra : a ≤ 4*a := by
    rw [show 4 = 3+1 from rfl, Nat.succ_mul]
    exact Nat.le_add_left _ _
  have weak := Nat.le_trans (Nat.add_le_add_right extra (12*(r+k))) d
  have c : 12*(r+k) ≤ 18*r := cancel_prefix weak
  have e := Nat.add_le_add_right c (18*k)
  rw [← distribute, show 18 = 12+6 from rfl, factors 12 6 (r+k)] at e
  have f : 18*k ≤ 6*(r+k) := cancel_prefix e
  exact divide_scale (a:=5) (show 6*(3*k) ≤ 6*(r+k) by rw [regroup]; exact f)

def entry (H : Nat → Operator) (i j : Nat) :=
  pulse (channel (H i).1 (H i).2 j)

def degree (r : Nat) (H : Nat → Operator) (j : Nat) : Nat :=
  total (fun i => entry H i j) r

theorem count_row (n i : Nat) (H : Nat → Operator) :
    total (entry H i) n = mass n (H i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun a => a + entry H i n) ih

theorem constant_total (b n : Nat) : total (fun _ => b) n = b*n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun a => a+b) ih

end QldpcCongruentProof.Tilted

namespace QldpcCongruentProof.Tilted

theorem swap (n : Nat) (u v : Operator) :
    pairing n u v = pairing n v u := form_swap _ _ _ _ _

theorem sum_right (u v w : Operator) (n : Nat) :
    pairing n u (plus v w) = toggle (pairing n u v) (pairing n u w) := by
  rw [swap, sum_form, swap n v u, swap n w u]

def adjust (n r : Nat) (H G : Nat → Operator) (w : Operator) : Operator :=
  plus w (combine G (fun i => pairing n w (H i)) r)

theorem empty_form (n : Nat) (u : Operator) : pairing n empty u = false :=
  form_absent u (fun _ _ => ⟨rfl,rfl⟩)

theorem split_adjoint (n r : Nat) (H G : Nat → Operator) (u w : Operator) :
    pairing n u (combine G (fun i => pairing n w (H i)) r) =
    pairing n (combine H (fun i => pairing n u (G i)) r) w := by
  induction r with
  | zero =>
    change pairing n u empty = pairing n empty w
    rw [swap,empty_form,empty_form]
  | succ r ih =>
    rw [combine,combine]
    cases a : pairing n w (H r) <;> cases b : pairing n u (G r)
    · exact ih
    · change _ = pairing n (plus _ _) w
      rw [sum_form,swap n (H r),a,toggle_absent]
      exact ih
    · change pairing n u (plus _ _) = _
      rw [sum_right,b,toggle_absent]
      exact ih
    · change pairing n u (plus _ _) = pairing n (plus _ _) w
      rw [sum_right,sum_form,ih,swap n (H r),a,b]

theorem transfer (n r : Nat) (H G : Nat → Operator) (u w : Operator) :
    pairing n u (adjust n r H G w) = pairing n (adjust n r G H u) w := by
  unfold adjust
  rw [sum_right,sum_form,split_adjoint]

def generated (n r : Nat) (H : Nat → Operator) (w : Operator) : Prop :=
  ∃ x, vanishes n (plus w (combine H x r))

theorem generated_pair {n r : Nat} {H : Nat → Operator} {u : Operator}
    (hu : generated n r H u) (w : Operator)
    (hw : ∀ i, i < r → pairing n w (H i) = false) :
    pairing n u w = false := by
  obtain ⟨x,hx⟩ := hu
  have ep := form_absent w hx
  rw [sum_form] at ep
  have all : ∀ m, m ≤ r → pairing n (combine H x m) w = false := by
    intro m
    induction m with
    | zero => intro _; exact empty_form _ _
    | succ m ih =>
      intro hm
      have prior := ih (Nat.le_of_succ_le hm)
      rw [combine]
      cases x m with
      | false => exact prior
      | true =>
        change pairing n (plus _ _) w = false
        rw [sum_form,prior,swap n (H m),hw m hm]
        rfl
  exact ((toggle_zero _ _).mp ep).trans (all _ (Nat.le_refl _))

theorem quiet_index {n r : Nat} {h : Nat → Raw} {w : Operator}
    (hw : quiet n (family r h) w) (i : Nat) (hi : i < r) :
    pairing n w ((read ∘ h) i) = false :=
  hw _ ⟨i,hi,rfl⟩

theorem both_off (x y : Bool) (h : (x || y) = false) : x = false ∧ y = false := by
  cases x <;> cases y <;> cases h
  exact ⟨rfl,rfl⟩

end QldpcCongruentProof.Tilted

namespace QldpcCongruentProof.Tilted

theorem positive_scale {x y a : Nat} (ha : 0 < a) (lt : x < y) : a*x < a*y := by
  have upl := mono_scale a lt
  rw [Nat.mul_succ] at upl
  exact Nat.le_trans (Nat.add_le_add_left ha (a*x)) upl

theorem strip_scale {x y a : Nat} (lt : a*x < a*y) : x < y := by
  cases Nat.lt_or_ge x y with
  | inl h => exact h
  | inr h => exact False.elim (Nat.not_lt_of_ge (mono_scale _ h) lt)

end QldpcCongruentProof.Tilted

namespace QldpcCongruentProof.Tilted

theorem total_same {f g : Nat → Nat} (n : Nat) (h : ∀ i, i < n → f i = g i) :
    total f n = total g n :=
  Nat.le_antisymm (bound_total n (fun i hi => Nat.le_of_eq (h i hi)))
    (bound_total n (fun i hi => Nat.le_of_eq (h i hi).symm))

theorem total_scale (f : Nat → Nat) (c n : Nat) :
    total (fun i => c * f i) n = c * total f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total (fun i => c * f i) n + c * f n = c * (total f n + f n)
    rw [ih,distribute]

theorem origin_gap {f g : Nat → Nat} (n : Nat) (first : f 0 < g 0)
    (weak : ∀ i, i < n+1 → f i ≤ g i) : total f (n+1) < total g (n+1) := by
  induction n with
  | zero =>
    change 0+f 0 < 0+g 0
    rw [Nat.zero_add,Nat.zero_add]
    exact first
  | succ n ih =>
    have byone := ih (fun i hi => weak i (Nat.le.step hi))
    change (total f (n+1) + f (n+1))+1 ≤ total g (n+1)+g (n+1)
    rw [Nat.add_assoc,Nat.add_comm (f (n+1)),← Nat.add_assoc]
    exact Nat.add_le_add byone (weak _ (Nat.le_refl _))

abbrev KernelTable := Nat → Nat → Nat

def rowSum (n : Nat) (table : KernelTable) (i : Nat) : Nat := total (table i) n

def columnSum (n : Nat) (a : Nat → Nat) (table : KernelTable) (j : Nat) : Nat :=
  total (fun i => a i * table i j) n

def evalSum (n : Nat) (a : Nat → Nat) (table : KernelTable) : Nat :=
  total (fun i => a i * rowSum n table i) n

theorem dual_total (n : Nat) (a : Nat → Nat) (table : KernelTable) :
    evalSum n a table = total (columnSum n a table) n := by
  have t := exchange (fun i j => a i * table i j) n n
  exact (total_same n (fun i _ => (total_scale (table i) (a i) n).symm)).trans t

/-- The nonnegative tables P and Q store positive and negative terms of
    the same polynomial after column weighting. The entries c vanish
    at and above the claimed minimum distance. -/
def weightedIdentities (n s : Nat) (a c : Nat → Nat) (P Q : KernelTable) : Prop :=
  ∀ j, j < n+1 → columnSum (n+1) a P j =
    columnSum (n+1) a Q j + s*(a j*c j)

def positiveTest (n q : Nat) (c : Nat → Nat) (P Q : KernelTable) : Prop :=
  rowSum (n+1) Q 0 + q*c 0 < rowSum (n+1) P 0 ∧
  ∀ i, i < n+1 → rowSum (n+1) Q i + q*c i ≤ rowSum (n+1) P i

theorem dual_lower {n q : Nat} {a c : Nat → Nat} {P Q : KernelTable}
    (unit : a 0 = 1) (test : positiveTest n q c P Q) :
    evalSum (n+1) a Q + q*total (fun i => a i*c i) (n+1) < evalSum (n+1) a P := by
  unfold evalSum
  rw [← total_scale,← total_add]
  apply origin_gap n
  · rw [unit,Nat.one_mul,Nat.one_mul,Nat.one_mul]
    exact test.1
  · intro i hi
    have le := mono_scale (a i) (test.2 i hi)
    rw [distribute,regroup (a i) q,Nat.mul_comm (a i) q,← regroup] at le
    exact le

theorem dual_size {n q s : Nat} {a c : Nat → Nat} {P Q : KernelTable}
    (unit : a 0 = 1) (eq : weightedIdentities n s a c P Q)
    (test : positiveTest n q c P Q) : q < s := by
  have lt := dual_lower unit test
  rw [dual_total,dual_total,total_same (n+1) eq,total_add,total_scale] at lt
  have scale : q*total (fun i => a i*c i) (n+1) < s*total (fun i => a i*c i) (n+1) := by
    apply cancel_prefix (a:=total (columnSum (n+1) a Q) (n+1))
    exact lt
  rw [Nat.mul_comm q,Nat.mul_comm s] at scale
  exact strip_scale scale

theorem doubling {r t : Nat} (le : r ≤ t) : 2^r ≤ 2^t := by
  induction le with
  | refl => exact Nat.le_refl _
  | step h ih =>
    rw [Nat.pow_succ]
    exact Nat.le_trans ih (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
      (mono_scale _ (by decide : 1 ≤ 2)))

theorem dimension_limit {n r t k bound : Nat} {a c : Nat → Nat} {P Q : KernelTable}
    (unit : a 0 = 1) (eq : weightedIdentities n (2^r) a c P Q)
    (test : positiveTest n (2^t) c P Q) (dim : r+k = n) (exclude : t+bound = n) :
    k < bound := by
  cases Nat.lt_or_ge k bound with
  | inl less => exact less
  | inr high =>
    have e := Nat.add_le_add_left high r
    rw [dim,← exclude,Nat.add_comm r,Nat.add_comm t] at e
    have bad := doubling (cancel_prefix e)
    exact False.elim (Nat.not_lt_of_ge bad (dual_size unit eq test))

end QldpcCongruentProof.Tilted

namespace QldpcCongruentProof.Tilted

/-- All input words use zero versus nonzero. We count the two components
    of a letter only once. The indicated threshold is a Pauli weight. -/
def lightRows (n r : Nat) (h : Nat → Raw) : Prop :=
  ∀ i, i < r → (sizeWord n (h i)).toNat ≤ 4

theorem light_reads {n r : Nat} {h : Nat → Raw} (hn : n < UInt64.size) :
    lightRows n r h ↔ (∀ i, i < r → mass n ((read ∘ h) i) ≤ 4) := by
  constructor
  · intro test i hi
    have le := test i hi
    rw [(word_sum _ _ hn).1] at le
    exact le
  · intro proof i hi
    rw [(word_sum _ _ hn).1]
    exact proof i hi

end QldpcCongruentProof.Tilted

namespace QldpcCongruentProof.Tilted

/-- A class label is an explicit representation modulo the row span. -/
def labelled (n r s : Nat) (H L : Nat → Operator) (v : Operator) (a : Nat → Bool) : Prop :=
  generated n r H (plus v (combine L a s))

def parity (a e : Nat → Bool) : Nat → Bool
  | 0 => false
  | i+1 => if a i then toggle (parity a e i) (e i) else parity a e i

def reads (n s : Nat) (L : Nat → Operator) (u : Operator) (e : Nat → Bool) : Prop :=
  ∀ i, i < s → pairing n u (L i) = e i

theorem read_combination {n s : Nat} {L : Nat → Operator} {u : Operator}
    {e : Nat → Bool} (hr : reads n s L u e) (a : Nat → Bool) :
    pairing n u (combine L a s) = parity a e s := by
  induction s with
  | zero => exact (swap _ _ _).trans (empty_form _ _)
  | succ s ih =>
    have prev := ih (fun i hi => hr i (Nat.le.step hi))
    rw [combine,parity]
    cases a s
    · exact prev
    · exact (sum_right _ _ _ _).trans (by rw [prev,hr s (Nat.lt_succ_self _),ite_eq_left (show true = true from rfl)])

theorem read_label {n r s : Nat} {H L : Nat → Operator} {u v : Operator}
    {a e : Nat → Bool} (quietRows : ∀ i, i < r → pairing n u (H i) = false)
    (hr : reads n s L u e) (lab : labelled n r s H L v a) :
    pairing n u v = parity a e s := by
  have eq := generated_pair lab u quietRows
  rw [swap, sum_right, read_combination hr] at eq
  exact (toggle_zero _ _).mp eq

theorem parity_off (a : Nat → Bool) (s : Nat) :
    parity a (fun _ => false) s = false := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [parity,ih]
    cases a s <;> rfl

/-- Both one-site axes are tested at each coordinate. -/
def spansProbes (n r s : Nat) (H G L : Nat → Operator) : Prop :=
  ∀ j, j < n → ∀ bitValue : Bool, ∃ a,
    labelled n r s H L (adjust n r H G (needle ((fun _ => bitValue),fun _ => false) j)) a

theorem same_needle {n i : Nat} {x : Operator} (u : Operator) :
    pairing n u (needle ((fun _ => x.1 i),fun _ => false) i) =
    pairing n u (needle x i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change toggle (pairing n u _) (cross (u.1 n) (u.2 n)
       (if n = i then !x.1 i else false) (if n = i then x.1 i else false)) = _
    rw [ih]
    cases Nat.decEq n i with
    | isTrue eq => subst i; rfl
    | isFalse ne =>
      rw [ite_eq_right ne,ite_eq_right ne]
      change _ = toggle (pairing n u (needle x i)) (cross (u.1 n) (u.2 n)
        ((needle x i).1 n) ((needle x i).2 n))
      rw [needle_miss _ _ ne,cross_absent]

/-- Completeness of the signature test follows from 2n explicit expansions.
    No assumption about an abstract normalizer dimension is needed here. -/
theorem read_nonzero {n r s : Nat} {h : Nat → Raw} {G L : Nat → Operator}
    {u : Operator} (cover : spansProbes n r s (read ∘ h) G L)
    (hu : logical n (family r h) u) : ¬ reads n s L u (fun _ => false) := by
  intro off
  have row := quiet_index hu.1
  let x := adjust n r G (read ∘ h) u
  have flat : vanishes n x := by
    intro i hi
    obtain ⟨a,lab⟩ := cover i hi (x.1 i)
    have val := read_label row off lab
    rw [parity_off,transfer,same_needle (x:=x)] at val
    have e := (inside n i x hi).symm.trans val
    exact both_off _ _ e
  have gen : generated n r (read ∘ h) u := ⟨fun i => pairing n u (G i), flat⟩
  obtain ⟨v,hv,a⟩ := hu.2
  exact Bool.noConfusion (a.symm.trans (generated_pair gen v (quiet_index hv)))

end QldpcCongruentProof.Tilted

namespace QldpcCongruentProof.Tilted

/-- Adding checks preserves every pairing against a commuting test.
    The coefficients may depend on the time and the initial word. -/
theorem conservation {n r : Nat} {H : Nat → Operator} {v : Operator}
    (hv : ∀ i, i < r → pairing n v (H i) = false)
    (u : Operator) (a : Nat → Bool) :
    pairing n (plus u (combine H a r)) v = pairing n u v := by
  rw [sum_form]
  have z : pairing n (combine H a r) v = false := by
    induction r with
    | zero => exact empty_form _ _
    | succ r ih =>
      have old := ih (fun i hi => hv i (Nat.le.step hi))
      rw [combine]
      cases a r with
      | false => exact old
      | true =>
        change pairing n (plus _ _) _ = _
        rw [sum_form,swap n (H r),hv _ (Nat.lt_succ_self _),toggle_absent]
        exact old
  rw [z,toggle_absent]

theorem undo (s a : Bool) : toggle (toggle s a) a = s := by
  cases s <;> cases a <;> rfl

theorem flag_reversed (s x z u v : UInt64) :
    stepWord (stepWord s x z u v) x z u v = bit (flag s) := by
  rw [step_truth,step_truth,flag_bit,undo]

theorem normal_form (w : UInt64) : w < 1 ↔ flag w = false := by
  unfold flag
  split
  · exact ⟨fun _ => rfl,fun _ => by assumption⟩
  · constructor
    · intro bad
      contradiction
    · intro bad
      exact False.elim (Bool.noConfusion bad)

theorem lost_input :
    stepWord 2 0 0 0 0 = stepWord 1 0 0 0 0 ∧ (2 : UInt64) ≠ 1 :=
  ⟨rfl,by decide⟩

def spin (s : Bool) (x z u v : Nat → Bool) (n : Nat) : Bool :=
  scan toggle s (fun j => cross (x j) (z j) (u j) (v j)) n

def evolution (s : UInt64) (x z u v : Nat → UInt64) : Nat → UInt64
  | 0 => bit (flag s)
  | t+1 => stepWord (evolution s x z u v t) (x t) (z t) (u t) (v t)

theorem forward (s : Bool) (x z u v : Nat → Bool) (n : Nat) :
    spin s x z u v n = toggle s (sequenceForm x z u v n) := by
  induction n with
  | zero => exact (toggle_absent s).symm
  | succ n ih =>
    let c := cross (x n) (z n) (u n) (v n)
    change toggle (spin s x z u v n) c = toggle s (toggle (sequenceForm x z u v n) c)
    rw [ih]
    cases s <;> cases sequenceForm x z u v n <;> cases c <;> rfl

theorem evolve_truth (s : UInt64) (x z u v : Nat → UInt64) (n : Nat) :
    evolution s x z u v n =
      bit (spin (flag s) (flag ∘ x) (flag ∘ z) (flag ∘ u) (flag ∘ v) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [evolution,step_truth,ih,flag_bit]
    rfl

theorem trajectory (s : UInt64) (x z u v : Nat → UInt64) (n : Nat) :
    evolution s x z u v n = bit (toggle (flag s) (flag (wordForm x z u v n))) ∧
    flag s = toggle (flag (evolution s x z u v n)) (flag (wordForm x z u v n)) := by
  rw [evolve_truth,forward,wordForm_truth,flag_bit,flag_bit,undo]
  exact ⟨rfl,rfl⟩

end QldpcCongruentProof.Tilted

namespace QldpcCongruentProof.Tilted

/-- Count a site only once per probe, independent of the Pauli axes. -/
def visits (m : Nat) (D : Nat → Operator) (i : Nat) : Nat :=
  total (fun j => pulse (channel (D j).1 (D j).2 i)) m

theorem single_price (a b x z : Bool) :
    pulse (cross a b x z) ≤ pulse (x || z) := by
  cases a <;> cases b <;> cases x <;> cases z <;> decide

theorem charge_visits {n m c : Nat} {D : Nat → Operator}
    (used : ∀ i, i < n → visits m D i ≤ c) :
    capacity c n m D := by
  intro i hi u
  unfold load
  cases x : u.1 i <;> cases z : u.2 i
  · have zero : ∀ j, j < m → clash u (D j) i = 0 := by
      intro j _
      unfold clash
      rw [x,z]
      rfl
    rw [total_same (g:=fun _ => 0) m zero,total_zero]
    exact Nat.zero_le _
  all_goals
    have le : total (fun j => clash u (D j) i) m ≤ visits m D i :=
      bound_total m (fun j _ => single_price (u.1 i) (u.2 i) ((D j).1 i) ((D j).2 i))
    unfold channel
    rw [x,z]
    change _ ≤ c * 1
    rw [Nat.mul_one]
    exact Nat.le_trans le (used i hi)

/-- Replacing a probe by its translate costs a sum of checks. -/
def sameClass (n r : Nat) (H : Nat → Operator) (x y : Operator) : Prop :=
  generated n r H (plus x y)

theorem read_same {n r : Nat} {H : Nat → Operator} {u x y : Operator}
    (commuting : ∀ i, i < r → pairing n u (H i) = false)
    (same : sameClass n r H x y) : pairing n u x = pairing n u y := by
  have e := generated_pair same u commuting
  rw [swap,sum_right] at e
  exact (toggle_zero _ _).mp e

theorem orbit_bound {n r m c : Nat} {H D : Nat → Operator} {u v : Operator}
    (commuting : ∀ i, i < r → pairing n u (H i) = false)
    (hit : pairing n u v = true)
    (same : ∀ j, j < m → sameClass n r H (D j) v)
    (used : ∀ i, i < n → visits m D i ≤ c) :
    m ≤ c * mass n u := by
  have le := detector_bound (charge_visits used) u
  have count : ∀ j, j < m → pulse (pairing n u (D j)) = 1 := by
    intro j hj
    rw [read_same commuting (same j hj),hit]
    rfl
  unfold detected at le
  rw [total_same (g:=fun _ => 1) m count,constant_total,Nat.one_mul] at le
  exact le

/-- Completeness and overlap need only finite rows and single-site tests.
    The excluded error itself need not be enumerated. -/
def complete (n r s m c : Nat) (H L : Nat → Operator) (D : Nat → Nat → Operator) : Prop :=
  ∃ G, dualFamily n r H G ∧ spansProbes n r s H G L ∧
    ∀ a, a < s → (∀ j, j < m → sameClass n r H (D a j) (L a)) ∧
      ∀ i, i < n → visits m (D a) i ≤ c

theorem orbit_lower {n r s m c b : Nat} {h : Nat → Raw}
    {L : Nat → Operator} {D : Nat → Nat → Operator}
    (charge : c*b < m) (ok : complete n r s m c (read ∘ h) L D) :
    ∀ u, logical n (family r h) u → b+1 ≤ mass n u := by
  obtain ⟨_,_,span,each⟩ := ok
  intro u hu
  apply Nat.lt_of_not_ge
  intro short
  apply read_nonzero span hu
  intro i hi
  cases val : pairing n u (L i) with
  | false => rfl
  | true =>
    obtain ⟨same,used⟩ := each i hi
    have le := orbit_bound (quiet_index hu.1) val same used
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans le (mono_scale c short)) charge)

theorem quiet_prefix {n r t : Nat} {h : Nat → Raw} {u : Operator}
    (within : r ≤ t) (all : quiet n (family t h) u) : quiet n (family r h) u := by
  intro z hz
  obtain ⟨i,hi,eq⟩ := hz
  exact all z ⟨i,Nat.lt_of_lt_of_le hi within,eq⟩

theorem logical_prefix {n r t : Nat} {h : Nat → Raw} {u : Operator}
    (within : r ≤ t) (hu : logical n (family t h) u) : logical n (family r h) u := by
  obtain ⟨first,v,second,e⟩ := hu
  exact ⟨quiet_prefix within first,v,quiet_prefix within second,e⟩

end QldpcCongruentProof.Tilted

namespace QldpcCongruentProof.Tilted

def axis (color : Nat) (q : Nat → Bool) : Raw :=
  if color = 0 then (bit ∘ q, fun _ => 0) else (fun _ => 0, bit ∘ q)

/-- Qubits have labels x - d y modulo n. Each check is one square. -/
def squareAt (n d q : Nat) : Raw :=
  axis (q%2) (fun i =>
    if i = q then true else
    if i = (q+1)%n then true else
    if i = (n+q-d)%n then true else
    if i = (n+q+1-d)%n then true else false)

def offset (a : Nat) : Nat :=
  if a = 0 then 0 else if a = 3 then 0 else 1

/-- Probe order is horizontal X, vertical X, horizontal Z, vertical Z.
    The vertical step is -d and its multiplicative inverse modulo n is d. -/
def stripe (n d a t : Nat) : Raw :=
  axis (a/2) (fun i =>
    let j := (n+i-(2*t+offset a))%n
    let k := if a%2 = 0 then j else (d*j)%n
    if k = 0 then false else if k ≤ d then true else false)

def representatives (n d a : Nat) : Operator :=
  read (stripe n d a 0)

def translates (n d a t : Nat) : Operator :=
  read (stripe n d a t)

def fold (d i : Nat) : Nat :=
  if i ≤ d/2 then 2*i else 2*(d-i)-1

/-- Invert the site label before folding the two axes.
    The site with label d is outside the d by d square. -/
def place (n d q : Nat) : UInt64 × UInt64 :=
  if q = d then (0,2) else
  let j := if q < d then 0 else (n-q+d-1)/d
  let i := if q < d then q else q+d*j-n
  let x := fold d i
  let y := fold d j
  let b := (x+y)%2
  (UInt64.ofNat (x+b), UInt64.ofNat (y+1-b))

/-- Finite obligations on the specified layout and operators. The first
    r checks form the proposed basis. The last two remain in the code. -/
def tests (n r d m c : Nat) : Prop :=
  let h := squareAt n d
  let p := place n d
  let x := stripe n d 0 0
  let z := stripe n d 3 0
  (∀ i, i < n → clean n n h (h i)) ∧ lightRows n n h ∧
  (∀ i, r ≤ i → i < n → generated n r (read ∘ h) (read (h i))) ∧
  fits n p ∧ packed n n h p 1 13 ∧ clean n n h x ∧ clean n n h z ∧
  phaseWord n x z = 1 ∧ (sizeWord n x).toNat = d ∧ (sizeWord n z).toNat = d ∧
  complete n r 4 m c (read ∘ h) (representatives n d) (translates n d)

def scoreGap (n d : Nat) : Prop :=
  2*(d*d)+2 = 2*n ∧ 2*(d*d) < 2*n

def earned (n r d : Nat) : Prop :=
  let h := squareAt n d
  let x := read (stripe n d 0 0)
  let z := read (stripe n d 3 0)
  let C := family n h
  r+2 = n ∧ commutes n C ∧ independentRows n r (read ∘ h) ∧
  (∀ i, r ≤ i → i < n → generated n r (read ∘ h) (read (h i))) ∧
  (∀ i, i < n → mass n ((read ∘ h) i) ≤ 4) ∧
  geometry n n h (place n d) 1 13 ∧ geometry n n h (place n d) 1 16 ∧
  geometry n n h (place n d) 1 49 ∧
  x ≠ z ∧ logical n C x ∧ logical n C z ∧ mass n x = d ∧ mass n z = d ∧
  exactAt n d C ∧ (∀ value, exactAt n value C → value = d ∧ scoreGap n value)

theorem enlarge {n r a b c : Nat} {h : Nat → Raw} {p : Map2}
    (small : geometry n r h p a b) (le : b ≤ c) : geometry n r h p a c := by
  intro i j ij jn
  obtain ⟨lo,hi⟩ := small i j ij jn
  exact ⟨lo,fun together => Nat.le_trans (hi together) le⟩

theorem unique_minimum {C : Operator → Prop} {n a b : Nat}
    (first : exactAt n a C) (second : exactAt n b C) : a = b := by
  obtain ⟨⟨u,hu,ua⟩,lo⟩ := first
  obtain ⟨⟨v,hv,vb⟩,hi⟩ := second
  exact Nat.le_antisymm (Nat.le_trans (lo _ hv) (Nat.le_of_eq vb))
    (Nat.le_trans (hi _ hu) (Nat.le_of_eq ua))

theorem sharp_score {n d : Nat} (length : n = d*d+1) : scoreGap n d := by
  subst n
  exact ⟨(Nat.mul_succ 2 (d*d)).symm,
    positive_scale (a:=2) (by decide) (Nat.lt_succ_self _)⟩

theorem tilted_exact {n r d m c b : Nat}
    (shape : n = d*d+1) (length : r+2 = n) (size : n < UInt64.size)
    (step : d = b+1) (charge : c*b < m) (ok : tests n r d m c) :
    earned n r d := by
  let h := squareAt n d
  let x := stripe n d 0 0
  let z := stripe n d 3 0
  let C := family n h
  unfold tests at ok
  obtain ⟨square,light,rest,range,packedXY,hx,hz,sign,wx,wz,cert⟩ := ok
  have rank : independentRows n r (read ∘ h) := by
    obtain ⟨G,inv,_⟩ := cert
    exact independent_of_dual inv
  have symmetric : commutes n C := by
    intro w hw
    obtain ⟨i,hi,eq⟩ := hw
    subst w
    exact clean_reads (square i hi)
  have geo : geometry n n h (place n d) 1 13 := (location_iff range _ _).mp packedXY
  have anti : pairing n (read x) (read z) = true := by
    rw [← phase_reads]
    exact (congrArg flag sign).trans rfl
  obtain ⟨diff,other⟩ := partner_distinct anti
  have lx : logical n C (read x) := ⟨clean_reads hx,read z,clean_reads hz,anti⟩
  have lz : logical n C (read z) := ⟨clean_reads hz,read x,clean_reads hx,other⟩
  have mx := (word_sum n x size).1.symm.trans wx
  have mz := (word_sum n z size).1.symm.trans wz
  have nr : r ≤ n := Nat.le_trans (Nat.le_add_right r 2) (Nat.le_of_eq length)
  have actual : exactAt n d C := by
    refine ⟨⟨read x,lx,mx⟩,?_⟩
    intro u hu
    exact Nat.le_trans (Nat.le_of_eq step) (orbit_lower charge cert u (logical_prefix nr hu))
  refine ⟨length,symmetric,rank,rest,(light_reads size).mp light,geo,
    enlarge geo (by decide),enlarge geo (by decide),diff,lx,lz,mx,mz,actual,?_⟩
  intro value attained
  have eq := unique_minimum attained actual
  subst value
  exact ⟨rfl,sharp_score shape⟩

end QldpcCongruentProof.Tilted

namespace QldpcCongruentProof.Tilted

/-- The arithmetic bound has no slack in the rounded distance. -/
theorem first_weight (h w : Nat) :
    (h+1)*(h+h)+1 ≤ (h+1)*w ↔ h+h+1 ≤ w :=
  ⟨fun lower => strip_scale (a:=h+1) lower,
   fun lower => positive_scale (a:=h+1) (Nat.succ_pos _) lower⟩

/-- The finite certificate pays for every translated probe, even
    if more than one touched site occurs on the same probe. -/
theorem odd_case {n r h : Nat} (shape : n = (h+h+1)*(h+h+1)+1)
    (length : r+2 = n) (size : n < UInt64.size) :
    tests n r (h+h+1) ((h+1)*(h+h)+1) (h+1) → earned n r (h+h+1) :=
  tilted_exact (b:=h+h) shape length size rfl (Nat.lt_succ_self _)

def productWord (a b : UInt64) : UInt64 := a*b

def countWord (a b : UInt64) : UInt64 := productWord a b + 1

def siteWord (d : UInt64) : UInt64 := countWord d d

def enoughWord (a b w : UInt64) : UInt64 :=
  if productWord a b < productWord a w then 1 else 0

def encodedScore (d : UInt64) : UInt64 :=
  productWord 2 (productWord d d)

def areaWord (n : UInt64) : UInt64 := n+n

theorem product_exact (a b : UInt64) (fit : a.toNat*b.toNat < UInt64.size) :
    (productWord a b).toNat = a.toNat*b.toNat := by
  rw [productWord, UInt64.toNat_mul]
  exact small_word _ fit

theorem count_exact (a b : UInt64) (fit : a.toNat*b.toNat+1 < UInt64.size) :
    (countWord a b).toNat = a.toNat*b.toNat+1 := by
  have product := Nat.lt_trans (Nat.lt_succ_self _) fit
  rw [countWord, UInt64.toNat_add, product_exact _ _ product]
  exact small_word _ fit

theorem twice_value (x : Nat) : 2*x=x+x := by
  exact (Nat.succ_mul 1 x).trans (congrArg (fun y => y+x) (Nat.one_mul x))

theorem area_exact (n : UInt64) (fit : 2*n.toNat < UInt64.size) :
    (areaWord n).toNat = 2*n.toNat := by
  rw [twice_value] at fit ⊢
  rw [areaWord, UInt64.toNat_add]
  exact small_word _ fit

theorem score_exact (d : UInt64) (fit : 2*(d.toNat*d.toNat) < UInt64.size) :
    (encodedScore d).toNat = 2*(d.toNat*d.toNat) := by
  have square : d.toNat*d.toNat < UInt64.size := by
    rw [twice_value] at fit
    exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fit
  unfold encodedScore
  have double : (2 : UInt64).toNat*(productWord d d).toNat < UInt64.size := by
    rw [product_exact d d square]
    exact fit
  exact (product_exact _ _ double).trans (congrArg (fun t => 2*t) (product_exact d d square))

theorem enough_truth (a b w : UInt64) (positive : 0 < a.toNat)
    (before : a.toNat*b.toNat < UInt64.size)
    (after : a.toNat*w.toNat < UInt64.size) :
    enoughWord a b w = 1 ↔ b.toNat < w.toNat := by
  have comp : productWord a b < productWord a w ↔ b.toNat < w.toNat := by
    change (productWord a b).toNat < (productWord a w).toNat ↔ _
    rw [product_exact _ _ before,product_exact _ _ after]
    exact ⟨strip_scale,positive_scale positive⟩
  unfold enoughWord
  split
  · exact ⟨fun _ => comp.mp (by assumption),fun _ => rfl⟩
  · rename_i failed
    exact ⟨fun bad => False.elim ((by decide : (0 : UInt64) ≠ 1) bad),
      fun gt => False.elim (failed (comp.mpr gt))⟩

/-- Exact score arithmetic for the checked length and the actual minimum. -/
theorem word_gap (n d : UInt64) (shape : n.toNat = d.toNat*d.toNat+1)
    (fit : 2*n.toNat < UInt64.size) :
    (siteWord d).toNat = n.toNat ∧
      (encodedScore d).toNat+2 = (areaWord n).toNat ∧
      (encodedScore d).toNat < (areaWord n).toNat := by
  obtain ⟨gap,less⟩ := sharp_score shape
  have weight := Nat.lt_trans less fit
  have small : n.toNat < UInt64.size := by
    rw [twice_value] at fit
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fit
  have source : d.toNat*d.toNat+1 < UInt64.size := Nat.lt_of_le_of_lt (Nat.le_of_eq shape.symm) small
  rw [siteWord,count_exact _ _ source,area_exact _ fit,score_exact _ weight]
  exact ⟨shape.symm,gap,less⟩

/-- A comparison after a wrapped product can give the opposite answer. -/
theorem range_failure :
    enoughWord 2 0 9223372036854775808 = 0 ∧
    (0 : UInt64).toNat < (9223372036854775808 : UInt64).toNat :=
  ⟨rfl,by decide⟩

end QldpcCongruentProof.Tilted

namespace QldpcCongruentProof.Tilted

theorem tilt_82_2_9 :
    tests 82 80 9 41 5 → earned 82 80 9 :=
  odd_case (h:=4) rfl rfl (by decide)

theorem tilt_122_2_11 :
    tests 122 120 11 61 6 → earned 122 120 11 :=
  odd_case (h:=5) rfl rfl (by decide)

theorem tilt_170_2_13 :
    tests 170 168 13 85 7 → earned 170 168 13 :=
  odd_case (h:=6) rfl rfl (by decide)

theorem tilt_226_2_15 :
    tests 226 224 15 113 8 → earned 226 224 15 :=
  odd_case (h:=7) rfl rfl (by decide)

theorem tilt_290_2_17 :
    tests 290 288 17 145 9 → earned 290 288 17 :=
  odd_case (h:=8) rfl rfl (by decide)

theorem tilt_362_2_19 :
    tests 362 360 19 181 10 → earned 362 360 19 :=
  odd_case (h:=9) rfl rfl (by decide)

theorem tilt_442_2_21 :
    tests 442 440 21 221 11 → earned 442 440 21 :=
  odd_case (h:=10) rfl rfl (by decide)

theorem tilt_530_2_23 :
    tests 530 528 23 265 12 → earned 530 528 23 :=
  odd_case (h:=11) rfl rfl (by decide)

theorem tilt_626_2_25 :
    tests 626 624 25 313 13 → earned 626 624 25 :=
  odd_case (h:=12) rfl rfl (by decide)

theorem tilt_730_2_27 :
    tests 730 728 27 365 14 → earned 730 728 27 :=
  odd_case (h:=13) rfl rfl (by decide)

theorem tilt_842_2_29 :
    tests 842 840 29 421 15 → earned 842 840 29 :=
  odd_case (h:=14) rfl rfl (by decide)

theorem tilt_962_2_31 :
    tests 962 960 31 481 16 → earned 962 960 31 :=
  odd_case (h:=15) rfl rfl (by decide)

end QldpcCongruentProof.Tilted

namespace QldpcCongruentProof.Tilted

theorem interchange (a b c d : Nat) :
    a+b+(c+d) = a+c+(b+d) := by
  rw [Nat.add_assoc a b,Nat.add_assoc a c,← Nat.add_assoc b,← Nat.add_assoc c,
    Nat.add_comm b c]

theorem offset_accounts {x y a b u v : Nat} (first : x+a ≤ y+b)
    (second : u+b ≤ v+a) : x+u ≤ y+v := by
  have pair := Nat.add_le_add first second
  rw [interchange x,interchange y,Nat.add_comm b a,Nat.add_comm (x+u),
    Nat.add_comm (y+v)] at pair
  exact cancel_prefix pair

/-- Two incidence counts with the same basis on each side.
    The symbols e, t and u count triples and the two column excesses. -/
def sideCounts (n k r s e t u : Nat) : Prop :=
  r+s+k = n ∧ 34*n+10*e+4*t ≤ 72*r+4*u ∧
  12*n+(u+u) ≤ 26*s+2*e+t

theorem rank_trade {n k r s e t u : Nat} (both : sideCounts n k r s e t u) :
    52*k+16*r+(e+2*u) ≤ 11*n := by
  obtain ⟨len,first,second⟩ := both
  have left : 34*n+2*e+(8*e+4*t) ≤ 72*r+4*u := by
    rw [← Nat.add_assoc, Nat.add_assoc (34*n), ← factors]
    exact first
  have right : 48*n+4*u+4*u ≤ 104*s+(8*e+4*t) := by
    have sc := mono_scale 4 second
    rw [distribute 4 (12*n), distribute 4 u,distribute 4 (26*s+2*e),
      distribute 4 (26*s),regroup 4 12,regroup 4 26,regroup 4 2,
      Nat.add_assoc (104*s)] at sc
    rw [Nat.add_assoc]
    exact sc
  have joint := offset_accounts left right
  rw [interchange,← factors] at joint
  have added := Nat.add_le_add_right (Nat.add_le_add_right joint (32*r)) (104*k)
  have rhs : 72*r+104*s+32*r+104*k=104*n := by
    rw [← len,distribute 104 (r+s),distribute 104 r,Nat.add_assoc (72*r),
      Nat.add_comm (104*s),← Nat.add_assoc,← factors]
  rw [rhs,Nat.add_assoc (82*n+(2*e+4*u)),Nat.add_assoc (82*n),
    show (104:Nat)=82+22 from rfl, factors 82 22 n] at added
  have budget : 2*e+4*u+(32*r+104*k) ≤ 22*n := cancel_prefix added
  apply divide_scale (a:=1)
  rw [distribute 2 (52*k+16*r),distribute 2 (52*k),distribute 2 e,
    regroup 2 52,regroup 2 16,regroup 2 2,regroup 2 11]
  rw [Nat.add_comm (104*k),Nat.add_comm (32*r+104*k)]
  exact budget

theorem type_discount {n k r s e t u rows count price sheets extra : Nat}
    (both : sideCounts n k r s e t u)
    (fee : count*sheets ≤ 16*r+(e+2*u)+extra*k)
    (sum : price+extra=52) (room : 11*n=count*sheets+rows*sheets) :
    price*k ≤ rows*sheets := by
  have cost := rank_trade both
  have move : count*sheets+price*k ≤ 11*n := by
    apply Nat.le_trans (Nat.add_le_add_right fee (price*k))
    rw [Nat.add_assoc (16*r), Nat.add_assoc (16*r),
      Nat.add_assoc (e+2*u), ← factors extra price, Nat.add_comm extra price, sum,
      ← Nat.add_assoc, Nat.add_comm (16*r+(e+2*u)),← Nat.add_assoc]
    exact cost
  rw [room] at move
  exact cancel_prefix move

/-- Bounded class representatives with per-site occupancies.
    The degree budget is checked on the actual physical words. -/
def disjointBudget (n k sheets : Nat) (C : Operator → Prop) : Prop :=
  ∃ H : Nat → Operator, ∃ cap : Nat → Nat,
    (∀ i, i < k → logical n C (H i)) ∧
    (∀ j, j < n → degree k H j ≤ cap j) ∧ total cap n ≤ 2*sheets

theorem site_budget {n k d sheets : Nat} {C : Operator → Prop}
    (exactD : exactAt n d C) (pack : disjointBudget n k sheets C) :
    k*d ≤ 2*sheets := by
  obtain ⟨H,cap,live,used,room⟩ := pack
  have each : ∀ i, i < k → d ≤ total (entry H i) n := by
    intro i hi
    rw [count_row]
    exact exactD.2 _ (live i hi)
  have all := bound_total (f:=fun _ => d) k each
  rw [constant_total,Nat.mul_comm,exchange (entry H)] at all
  exact Nat.le_trans all (Nat.le_trans (bound_total n used) room)

/-- Sizes of lifted dependency components paid by a single fiber. -/
def componentBudget (k sheets : Nat) : Prop :=
  ∃ h : Nat, ∃ sizes : Nat → Nat, k ≤ h ∧
    (∀ i, i < h → 2 ≤ sizes i) ∧ total sizes h ≤ sheets

theorem half_budget {k sheets : Nat} (components : componentBudget k sheets) :
    2*k ≤ sheets := by
  obtain ⟨h,sizes,rank,lower,paid⟩ := components
  have sum := bound_total (f:=fun _ => 2) h lower
  rw [constant_total] at sum
  exact Nat.le_trans (mono_scale 2 rank) (Nat.le_trans sum paid)

theorem right_scale {a b : Nat} (t : Nat) (le : a ≤ b) : a*t ≤ b*t := by
  rw [Nat.mul_comm a,Nat.mul_comm b]
  exact mono_scale t le

theorem extend_price {k d b x y m sheets p : Nat}
    (dim : (p+1)*k ≤ x*sheets) (distance : d ≤ b)
    (price : x*(b*b) ≤ (p+1)*(2*m)) (len : y=m*sheets) :
    k*(d*d) ≤ 2*y := by
  apply divide_scale (a:=p)
  rw [regroup (p+1) k,len,regroup 2,regroup (p+1) (2*m)]
  have first := right_scale (d*d) dim
  have sq := Nat.le_trans (right_scale d distance) (mono_scale b distance)
  have second := mono_scale (x*sheets) sq
  have last := right_scale sheets price
  rw [← regroup x sheets (b*b), Nat.mul_comm sheets (b*b),regroup x (b*b)] at second
  exact Nat.le_trans first (Nat.le_trans second last)

end QldpcCongruentProof.Tilted

namespace QldpcCongruentProof.Tilted

theorem first_rank {k r s e t u sheets : Nat}
    (both : sideCounts (8*sheets) k r s e t u)
    (rk : 4*sheets ≤ r) (triples : sheets ≤ e) : 52*k ≤ 23*sheets := by
  have fee : 65*sheets ≤ 16*r+(e+2*u)+0*k := by
    have pay := Nat.add_le_add (mono_scale 16 rk)
      (Nat.le_trans triples (Nat.le_add_right e (2*u)))
    rw [regroup] at pay
    rw [Nat.zero_mul,Nat.add_zero,show (65:Nat)=64+1 from rfl,Nat.succ_mul]
    exact pay
  exact type_discount both fee rfl (by rw [regroup,← factors])

theorem last_rank {k r s e t u sheets amount residue : Nat}
    (both : sideCounts (9*sheets) k r s e t u)
    (rk : 5*sheets ≤ r+k) (fees : amount*sheets ≤ e+2*u)
    (left : 80+amount+residue=99) : 36*k ≤ residue*sheets := by
  have fee := Nat.add_le_add (mono_scale 16 rk) fees
  rw [regroup, ← factors,distribute, Nat.add_assoc (16*r), Nat.add_comm (16*k),
      ← Nat.add_assoc] at fee
  apply type_discount both fee rfl
  rw [← factors,left,regroup]

/-- The two exceptional small bases use different rank estimates. -/
def skewEvidence (m k d sheets : Nat) : Prop :=
  ∃ r s e t u, sideCounts (m*sheets) k r s e t u ∧
  ((m = 8 ∧ d ≤ 6 ∧ 4*sheets ≤ r ∧ sheets ≤ e) ∨
   (m = 9 ∧ 5*sheets ≤ r+k ∧
    ((d ≤ 6 ∧ 1*sheets ≤ e+2*u) ∨ (d ≤ 7 ∧ 6*sheets ≤ e+2*u))))

theorem skew_score {m k d sheets : Nat} (data : skewEvidence m k d sheets) :
    d ≤ 7 ∧ k*(d*d) ≤ 2*(m*sheets) := by
  obtain ⟨r,s,e,t,u,both,decision⟩ := data
  cases decision with
  | inl eight =>
    obtain ⟨size,dist,rk,triples⟩ := eight
    subst m
    exact ⟨Nat.le.step dist,extend_price (p:=51) (first_rank both rk triples) dist
      (by decide) rfl⟩
  | inr nine =>
    obtain ⟨size,rk,pair⟩ := nine
    subst m
    cases pair with
    | inl plain =>
      obtain ⟨dist,pay⟩ := plain
      have le := last_rank (residue:=18) both rk pay rfl
      exact ⟨Nat.le.step dist, extend_price (p:=35) le dist (by decide) rfl⟩
    | inr full =>
      obtain ⟨dist,pay⟩ := full
      have le := last_rank (residue:=13) both rk pay rfl
      exact ⟨dist, extend_price (p:=35) le dist (by decide) rfl⟩

/-- Distances 1 to 5 use the respective incidence bounds.
    Distance 6 here is restricted to the even-space count. -/
def rateEvidence (n k d : Nat) : Prop :=
  (d ≤ 1 ∧ 1*k ≤ n) ∨ (d ≤ 2 ∧ 2*k ≤ n) ∨ (d ≤ 3 ∧ 5*k ≤ n) ∨
  (d ≤ 4 ∧ 8*k ≤ n) ∨ (d ≤ 5 ∧ 13*k ≤ n) ∨ (d ≤ 6 ∧ 18*k ≤ n)

theorem rate_score {n k d : Nat} (count : rateEvidence n k d) :
    d ≤ 6 ∧ k*(d*d) ≤ 2*n := by
  have charge : ∀ {p b : Nat}, b ≤ 6 → b*b ≤ (p+1)*2 →
      d ≤ b → (p+1)*k ≤ n → d ≤ 6 ∧ k*(d*d) ≤ 2*n := by
    intro p b hi sq dist dim
    have scaled : (p+1)*k ≤ 1*n := by rw [Nat.one_mul]; exact dim
    refine ⟨Nat.le_trans dist hi,extend_price (p:=p) (m:=1) scaled dist ?_ (Nat.one_mul n).symm⟩
    rw [Nat.one_mul,Nat.mul_one]
    exact sq
  rcases count with h|h|h|h|h|h
  · exact charge (p:=0) (by decide) (by decide) h.1 h.2
  · exact charge (p:=1) (by decide) (by decide) h.1 h.2
  · exact charge (p:=4) (by decide) (by decide) h.1 h.2
  · exact charge (p:=7) (by decide) (by decide) h.1 h.2
  · exact charge (p:=12) (by decide) (by decide) h.1 h.2
  · exact charge (p:=17) (by decide) (by decide) h.1 h.2

/-- Probes for two representatives whose supports were cleared independently. -/
def separated (n : Nat) (C : Operator → Prop) : Prop :=
  ∀ x y, quiet n C x → quiet n C y →
    ∃ a b : Operator, pairing n x y = pairing n a b ∧
      ∀ i, i < n → (channel a.1 a.2 i = false ∨ channel b.1 b.2 i = false)

theorem empty_contact {a b x z : Bool} (gap : (a || b) = false ∨ (x || z) = false) :
    cross a b x z = false := by
  cases a <;> cases b <;> cases x <;> cases z <;> revert gap <;> decide

theorem contradict_gap {n d : Nat} {C : Operator → Prop}
    (minimal : exactAt n d C) (clear : separated n C) : False := by
  obtain ⟨x,⟨cx,y,cy,hit⟩,_⟩ := minimal.1
  obtain ⟨a,b,same,apart⟩ := clear x y cx cy
  have off : ∀ i, i < n → clash a b i = 0 := by
    intro i hi
    have zero := empty_contact (a:=a.1 i) (b:=a.2 i) (x:=b.1 i) (z:=b.2 i) (apart i hi)
    unfold clash
    rw [zero]
    rfl
  have zero := pairing_bound n a b
  rw [← same,hit,total_same (g:=fun _ => 0) n off,total_zero] at zero
  exact Nat.not_succ_le_zero _ zero

/-- Terminal obligations for the type enumeration. The enumeration and
    its translation to these obligations are checked separately. -/
def coverEvidence (m sheets k d : Nat) (C : Operator → Prop) : Prop :=
  let n := m*sheets
  rateEvidence n k d ∨ separated n C ∨
  (d < m ∧ disjointBudget n k sheets C) ∨ skewEvidence m k d sheets ∨
  (m = 10 ∧ d ≤ 6 ∧ componentBudget k sheets)

theorem ten_types {n m sheets k d : Nat} {C : Operator → Prop}
    (sites : n=m*sheets) (size : m ≤ 10)
    (minimum : exactAt n d C) (tested : coverEvidence m sheets k d C) :
    d ≤ 9 ∧ k*(d*d) ≤ 2*n := by
  subst n
  unfold coverEvidence at tested
  rcases tested with rate|separate|pack|skew|components
  · obtain ⟨d6,bound⟩ := rate_score rate
    exact ⟨Nat.le_trans d6 (by decide),bound⟩
  · exact False.elim (contradict_gap minimum separate)
  · obtain ⟨short,live⟩ := pack
    have d9 := Nat.le_of_succ_le_succ (Nat.lt_of_lt_of_le short size)
    have cap := site_budget minimum live
    have cost := right_scale d cap
    rw [← regroup k,← regroup 2,Nat.mul_comm sheets] at cost
    exact ⟨d9,Nat.le_trans cost (mono_scale 2 (right_scale sheets (Nat.le_of_lt short)))⟩
  · obtain ⟨d7,bound⟩ := skew_score skew
    exact ⟨Nat.le_trans d7 (by decide),bound⟩
  · obtain ⟨last,d6,residual⟩ := components
    subst m
    have half : 2*k ≤ 1*sheets := by rw [Nat.one_mul]; exact half_budget residual
    exact ⟨Nat.le_trans d6 (by decide),extend_price (p:=1) half d6 (by decide) rfl⟩

end QldpcCongruentProof.Tilted

namespace QldpcCongruentProof.Tilted

/-- Vertex count in one of the two incidence graphs. -/
def circumference (h : Nat) : Nat := (h+1)*(h+h)+1

/-- Nonnegative step counts after net cancellation. The two axes
    either run in the same direction or differ by signed full turns. -/
def closes (h x y : Nat) : Prop :=
  ∃ q, h*x+(h+1)*y=circumference h*q ∨
    h*x=(h+1)*y+circumference h*q ∨
    (h+1)*y=h*x+circumference h*q

theorem equal_steps {h x y : Nat} (move : 0 < x+y)
    (same : h*x=(h+1)*y) : h+h+1 ≤ x+y := by
  rw [Nat.succ_mul] at same
  have gt : y < x := by
    cases Nat.lt_or_ge y x with
    | inl yes => exact yes
    | inr no =>
      have short := mono_scale h no
      rw [same] at short
      have empty : y ≤ 0 := cancel_prefix (a:=h*y) short
      have zero := Nat.le_trans no empty
      exact False.elim (Nat.not_lt_of_ge (Nat.add_le_add zero empty) move)
  have lower := mono_scale h gt
  rw [Nat.mul_succ,same] at lower
  have bound : h ≤ y := cancel_prefix lower
  have next : h+1 ≤ x := Nat.le_trans (Nat.succ_le_succ bound) gt
  rw [Nat.add_assoc h h 1,Nat.add_comm h (h+1)]
  exact Nat.add_le_add next bound

theorem short_turn {h x y : Nat} (short : x+y ≤ h+h) :
    h*x+(h+1)*y < circumference h := by
  have increasing : h*x ≤ (h+1)*x := right_scale x (Nat.le.step (Nat.le_refl h))
  have cap := Nat.le_trans (Nat.add_le_add_right increasing ((h+1)*y))
      (show (h+1)*x+(h+1)*y ≤ (h+1)*(h+h) by
        rw [← distribute]
        exact mono_scale _ short)
  exact Nat.lt_succ_of_le cap

theorem winding_lower {h x y : Nat} (positive : 0 < h) (move : 0 < x+y)
    (closure : closes h x y) : h+h+1 ≤ x+y := by
  obtain ⟨q,trip⟩ := closure
  cases q with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,Nat.add_zero] at trip
    rcases trip with sum|forwardStep|reverseStep
    · have cmp := positive_scale positive move
      rw [Nat.mul_zero,distribute] at cmp
      have weak : h*y ≤ (h+1)*y := right_scale y (Nat.le.step (Nat.le_refl h))
      exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (Nat.add_le_add_left weak (h*x))
        (Nat.le_of_eq sum)) cmp)
    · exact equal_steps move forwardStep
    · exact equal_steps move reverseStep.symm
  | succ q =>
    have pay : circumference h ≤ circumference h*(q+1) := by
      rw [Nat.mul_succ]
      exact Nat.le_add_left _ _
    have enough : circumference h ≤ h*x+(h+1)*y := by
      rcases trip with along|right|left
      · exact Nat.le_trans pay (Nat.le_of_eq along.symm)
      · have cost : circumference h ≤ h*x := by
          rw [right]
          exact Nat.le_trans pay (Nat.le_add_left _ _)
        exact Nat.le_trans cost (Nat.le_add_right _ _)
      · have cost : circumference h ≤ (h+1)*y := by
          rw [left]
          exact Nat.le_trans pay (Nat.le_add_left _ _)
        exact Nat.le_trans cost (Nat.le_add_left _ _)
    cases Nat.lt_or_ge (h+h) (x+y) with
    | inl yes => exact yes
    | inr no => exact False.elim (Nat.not_lt_of_ge enough (short_turn no))

theorem primitive_turn (h : Nat) : closes h h (h+1) := by
  refine ⟨1, Or.inl ?_⟩
  have move : h*h+(h+1)*h+h=(h+1)*h+(h+1)*h := by
    rw [Nat.add_comm (h*h), Nat.add_assoc, Nat.succ_mul h h]
  rw [Nat.mul_one,circumference,distribute (h+1) h h,Nat.mul_succ (h+1) h,
    ← Nat.add_assoc (h*h),← Nat.add_assoc (h*h+(h+1)*h),move]

/-- Every length budget, including the first admissible one.
    This checks the weaker obstruction in which parity is omitted. -/
theorem winding_threshold {h : Nat} (positive : 0 < h) (budget : Nat) :
    (∃ x y, 0 < x+y ∧ closes h x y ∧ x+y ≤ budget) ↔ h+h+1 ≤ budget := by
  constructor
  · intro test
    obtain ⟨x,y,move,closure,bound⟩ := test
    exact Nat.le_trans (winding_lower positive move closure) bound
  · intro bound
    refine ⟨h,h+1,?_,primitive_turn h,?_⟩
    · rw [Nat.add_succ]
      exact Nat.succ_pos _
    · rw [Nat.add_succ]
      exact bound

end QldpcCongruentProof.Tilted

namespace QldpcCongruentProof.Tilted

/-- A support calculation may certify that all sufficiently light
    commuting words being trivial forces a separation of representatives. -/
def clearsAt (n b : Nat) (C : Operator → Prop) : Prop :=
  (∀ a, logical n C a → b+1 ≤ mass n a) → separated n C

theorem next_rejected {n b d : Nat} {C : Operator → Prop}
    (exactD : exactAt n d C) (test : clearsAt n b C) : d ≤ b := by
  cases Nat.lt_or_ge b d with
  | inl long =>
    have gap := test (fun a ha => Nat.le_trans long (exactD.2 a ha))
    exact False.elim (contradict_gap exactD gap)
  | inr bound => exact bound

/-- Count a list of representatives over residual components.
    The integer q sums charges including possible corrections at leaves. -/
def cycleEvidence (n k sheets q : Nat) (C : Operator → Prop) : Prop :=
  ∃ h : Nat, ∃ rows : Nat → Operator, k ≤ h ∧
  (∀ i, i < h → logical n C (rows i)) ∧ total (degree h rows) n ≤ q*sheets

theorem cycle_count {n k d sheets q : Nat} {C : Operator → Prop}
    (exactD : exactAt n d C) (data : cycleEvidence n k sheets q C) :
    k*d ≤ q*sheets := by
  obtain ⟨h,rows,dim,live,cap⟩ := data
  have lower : ∀ i, i < h → d ≤ total (entry rows i) n := by
    intro i hi
    rw [count_row]
    exact exactD.2 _ (live i hi)
  have pay := bound_total (f:=fun _ => d) h lower
  rw [constant_total,Nat.mul_comm,exchange (entry rows)] at pay
  exact Nat.le_trans (right_scale d dim) (Nat.le_trans pay cap)

theorem cycle_score {n m sheets k d q b : Nat} {C : Operator → Prop}
    (sites : n=m*sheets) (exactD : exactAt n d C)
    (test : clearsAt n b C) (data : cycleEvidence n k sheets q C)
    (room : q*b ≤ 2*m) : k*(d*d) ≤ 2*n := by
  have pay := right_scale d (cycle_count exactD data)
  rw [← regroup k,← regroup q,Nat.mul_comm sheets,regroup q] at pay
  have cost := Nat.le_trans (mono_scale q (next_rejected exactD test)) room
  rw [sites,regroup 2]
  exact Nat.le_trans pay (right_scale sheets cost)

/-- Terminal certificates used by the eleven and twelve type counts. -/
def residualEvidence (n m sheets k limit : Nat) (C : Operator → Prop) (d : Nat) : Prop :=
  rateEvidence n k d ∨ separated n C ∨
    (clearsAt n 6 C ∧ componentBudget k sheets) ∨
    ∃ b q, b ≤ limit ∧ clearsAt n b C ∧ cycleEvidence n k sheets q C ∧ q*b ≤ 2*m

theorem residual_count {n m sheets k d limit : Nat} {C : Operator → Prop}
    (sites : n=m*sheets) (width : 18 ≤ 2*m) (height : 6 ≤ limit)
    (exactD : exactAt n d C) (data : residualEvidence n m sheets k limit C d) :
    d ≤ limit ∧ k*(d*d) ≤ 2*n := by
  rcases data with low|gap|split|cycles
  · obtain ⟨small,scoreBound⟩ := rate_score low
    exact ⟨Nat.le_trans small height,scoreBound⟩
  · exact False.elim (contradict_gap exactD gap)
  · obtain ⟨test,groups⟩ := split
    have d6 := next_rejected exactD test
    have half : 2*k ≤ 1*sheets := by rw [Nat.one_mul]; exact half_budget groups
    exact ⟨Nat.le_trans d6 height,extend_price (p:=1) half d6 (mono_scale 2 width) sites⟩
  · obtain ⟨b,q,short,test,live,price⟩ := cycles
    exact ⟨Nat.le_trans (next_rejected exactD test) short,cycle_score sites exactD test live price⟩

theorem eleven_types {n sheets k d : Nat} {C : Operator → Prop}
    (sites : n=11*sheets) (minimum : exactAt n d C)
    (support : residualEvidence n 11 sheets k 13 C d) :
    d ≤ 13 ∧ k*(d*d) ≤ 2*n :=
  residual_count sites (by decide) (by decide) minimum support

theorem twelve_types {n sheets k d : Nat} {C : Operator → Prop}
    (sites : n=12*sheets) (minimum : exactAt n d C)
    (support : residualEvidence n 12 sheets k 11 C d) :
    d ≤ 11 ∧ k*(d*d) ≤ 2*n :=
  residual_count sites (by decide) (by decide) minimum support

/-- Only primal word products, additions, and one comparison. -/
def indexWord (k d : UInt64) : UInt64 :=
  productWord k (productWord d d)

def overWord (k d n : UInt64) : UInt64 :=
  if areaWord n < indexWord k d then 1 else 0

theorem index_exact {k d : UInt64} (nonzero : 1 ≤ k.toNat)
    (fit : k.toNat*(d.toNat*d.toNat) < UInt64.size) :
    (indexWord k d).toNat = k.toNat*(d.toNat*d.toNat) := by
  have need := right_scale (d.toNat*d.toNat) nonzero
  rw [Nat.one_mul] at need
  have small := product_exact d d (Nat.lt_of_le_of_lt need fit)
  have safe : k.toNat*(productWord d d).toNat < UInt64.size := by
    rw [small]
    exact fit
  rw [indexWord,product_exact _ _ safe,small]

/-- A mathematical upper bound controls the intermediate ranges too. -/
theorem inside_truth {k n d : UInt64} (nonzero : 1 ≤ k.toNat)
    (room : 2*n.toNat < UInt64.size)
    (bound : k.toNat*(d.toNat*d.toNat) ≤ 2*n.toNat) :
    (indexWord k d).toNat = k.toNat*(d.toNat*d.toNat) ∧ overWord k d n = 0 := by
  have good := index_exact nonzero (Nat.lt_of_le_of_lt bound room)
  refine ⟨good,?_⟩
  have closed : ¬ areaWord n < indexWord k d := by
    change ¬ (areaWord n).toNat < (indexWord k d).toNat
    rw [area_exact _ room,good]
    exact Nat.not_lt_of_ge bound
  unfold overWord
  split
  · exact False.elim (closed (by assumption))
  · rfl

def obligations (n m sheets k d : Nat) (C : Operator → Prop) : Prop :=
  (m ≤ 10 ∧ coverEvidence m sheets k d C) ∨
  (m = 11 ∧ residualEvidence n 11 sheets k 13 C d) ∨
  (m = 12 ∧ residualEvidence n 12 sheets k 11 C d)

/-- From the component data and exact minimum to the machine comparison.
    Checking the applicable alternative for each type array is external. -/
theorem bounded_lifts {k n d : UInt64} {m sheets : Nat} {C : Operator → Prop}
    (shape : n.toNat=m*sheets) (nonzero : 1 ≤ k.toNat)
    (room : 2*n.toNat < UInt64.size) (minimum : exactAt n.toNat d.toNat C)
    (data : obligations n.toNat m sheets k.toNat d.toNat C) :
    d.toNat ≤ 13 ∧ k.toNat*(d.toNat*d.toNat) ≤ 2*n.toNat ∧
    (indexWord k d).toNat = k.toNat*(d.toNat*d.toNat) ∧ overWord k d n = 0 := by
  have summary : d.toNat ≤ 13 ∧ k.toNat*(d.toNat*d.toNat) ≤ 2*n.toNat := by
    rcases data with first|second|third
    · obtain ⟨short,bound⟩ := ten_types shape first.1 minimum first.2
      exact ⟨Nat.le_trans short (by decide),bound⟩
    · obtain ⟨size,tests⟩ := second
      subst m
      exact eleven_types shape minimum tests
    · obtain ⟨size,tests⟩ := third
      subst m
      obtain ⟨short,bound⟩ := twelve_types shape minimum tests
      exact ⟨Nat.le_trans short (by decide),bound⟩
  exact ⟨summary.1,summary.2,inside_truth nonzero room summary.2⟩

end QldpcCongruentProof.Tilted

namespace QldpcCongruentProof.Tilted

/-- A budget is accepted at and above the first occupied weight. -/
def reachedWord (d b : UInt64) : UInt64 :=
  if b < d then 0 else 1

theorem reached_truth (d b : UInt64) :
    reachedWord d b = 1 ↔ d.toNat ≤ b.toNat := by
  unfold reachedWord
  split
  · rename_i small
    exact ⟨fun h => False.elim ((by decide : (0 : UInt64) ≠ 1) h),
      fun h => False.elim (Nat.not_lt_of_ge h small)⟩
  · rename_i large
    exact ⟨fun _ => Nat.le_of_not_gt large,fun _ => rfl⟩

theorem rejected_truth (d b : UInt64) :
    reachedWord d b = 0 ↔ b.toNat < d.toNat := by
  unfold reachedWord
  split
  · rename_i small
    exact ⟨fun _ => small,fun _ => rfl⟩
  · rename_i large
    exact ⟨fun h => False.elim ((by decide : (1 : UInt64) ≠ 0) h),
      fun h => False.elim (large h)⟩

theorem threshold_found {n d : Nat} {C : Operator → Prop}
    (exactD : exactAt n d C) (b : Nat) :
    (∃ u, logical n C u ∧ mass n u ≤ b) ↔ d ≤ b := by
  constructor
  · rintro ⟨u,hu,price⟩
    exact Nat.le_trans (exactD.2 u hu) price
  · intro plenty
    obtain ⟨u,hu,value⟩ := exactD.1
    exact ⟨u,hu,Nat.le_trans (Nat.le_of_eq value) plenty⟩

theorem threshold_absent {n d : Nat} {C : Operator → Prop}
    (exactD : exactAt n d C) (b : Nat) :
    (∀ u, logical n C u → b < mass n u) ↔ b < d := by
  constructor
  · intro none
    obtain ⟨u,hu,value⟩ := exactD.1
    exact Nat.lt_of_lt_of_le (none u hu) (Nat.le_of_eq value)
  · intro less u hu
    exact Nat.lt_of_lt_of_le less (exactD.2 u hu)

/-- Both directions apply to the same code. A basic winding reaches the
    first logical weight even though it relaxes the parity test. -/
theorem threshold_agreement {n h : Nat} {C : Operator → Prop}
    (positive : 0 < h) (exactD : exactAt n (h+h+1) C) (b : Nat) :
    (∃ u, logical n C u ∧ mass n u ≤ b) ↔
      (∃ x y, 0 < x+y ∧ closes h x y ∧ x+y ≤ b) :=
  (threshold_found exactD b).trans (winding_threshold positive b).symm

theorem replay_bound {n : Nat} {d : UInt64} {C : Operator → Prop}
    (small : n < UInt64.size) (exactD : exactAt n d.toNat C) :
    ∀ x : Raw, logical n C (read x) →
      (sizeWord n x).toNat = mass n (read x) ∧
      (sizeWord n x).toNat =
        scan Nat.add 0 (fun i => pulse (channel (read x).1 (read x).2 i)) n ∧
      d.toNat ≤ (sizeWord n x).toNat ∧ reachedWord d (sizeWord n x) = 1 := by
  intro x live
  have prices := word_sum n x small
  have near := Nat.le_trans (exactD.2 (read x) live) (Nat.le_of_eq prices.1.symm)
  exact ⟨prices.1,prices.2,near,(reached_truth _ _).mpr near⟩

theorem index_test (k d n : UInt64) :
    overWord k d n = 1 ↔ (areaWord n).toNat < (indexWord k d).toNat := by
  unfold overWord
  split
  · rename_i yes
    exact ⟨fun _ => yes,fun _ => rfl⟩
  · rename_i no
    exact ⟨fun h => False.elim ((by decide : (0 : UInt64) ≠ 1) h),
      fun h => False.elim (no h)⟩

/-- Both computed sides are in range. The flag compares those same words. -/
theorem prices_from_components {k n d : UInt64} {m sheets : Nat} {C : Operator → Prop}
    (shape : n.toNat=m*sheets) (nonzero : 1 ≤ k.toNat)
    (room : 2*n.toNat < UInt64.size) (minimum : exactAt n.toNat d.toNat C)
    (data : obligations n.toNat m sheets k.toNat d.toNat C) :
    d.toNat ≤ 13 ∧ k.toNat*(d.toNat*d.toNat) ≤ 2*n.toNat ∧
    (indexWord k d).toNat = k.toNat*(d.toNat*d.toNat) ∧
    (indexWord k d).toNat ≤ (areaWord n).toNat ∧
    (areaWord n).toNat = 2*n.toNat ∧
    (overWord k d n = 1 ↔ (areaWord n).toNat < (indexWord k d).toNat) ∧
    overWord k d n = 0 := by
  obtain ⟨hi,limit,weight,zero⟩ := bounded_lifts shape nonzero room minimum data
  have area := area_exact n room
  have le : (indexWord k d).toNat ≤ (areaWord n).toNat := by
    rw [weight,area]
    exact limit
  exact ⟨hi,limit,weight,le,area,index_test k d n,zero⟩

theorem prices_from_length (n d : UInt64) (shape : n.toNat = d.toNat*d.toNat+1)
    (room : 2*n.toNat < UInt64.size) :
    (siteWord d).toNat = n.toNat ∧
    (areaWord (siteWord d)).toNat = (encodedScore d).toNat+2 ∧
    (encodedScore d).toNat+2 = (areaWord n).toNat ∧
    (encodedScore d).toNat < (areaWord n).toNat ∧
    (indexWord 2 d).toNat = (encodedScore d).toNat ∧
    (overWord 2 d n = 1 ↔ (areaWord n).toNat < (indexWord 2 d).toNat) ∧
    overWord 2 d n = 0 := by
  obtain ⟨sites,gap,strict⟩ := word_gap n d shape room
  have fit : 2*(siteWord d).toNat < UInt64.size := by
    rw [sites]
    exact room
  have back : (areaWord (siteWord d)).toNat = (encodedScore d).toNat+2 := by
    rw [area_exact _ fit,sites,gap,area_exact _ room]
  have zero := inside_truth (k:=2) (d:=d) (by decide) room (Nat.le_of_lt (sharp_score shape).2)
  exact ⟨sites,back,gap,strict,rfl,index_test 2 d n,zero.2⟩

/-- The scan, the two logical decisions and the winding decision. -/
theorem replay_search {n r h d : Nat} {word : UInt64}
    (small : n < UInt64.size) (positive : 0 < h)
    (length : d=h+h+1) (value : word.toNat=d)
    (actual : earned n r d) :
    (∀ x : Raw, logical n (family n (squareAt n d)) (read x) →
      (sizeWord n x).toNat = mass n (read x) ∧
      (sizeWord n x).toNat =
        scan Nat.add 0 (fun i => pulse (channel (read x).1 (read x).2 i)) n ∧
      d ≤ (sizeWord n x).toNat ∧ reachedWord word (sizeWord n x) = 1) ∧
    (∀ b : UInt64,
      (reachedWord word b = 1 ↔
        ∃ x, logical n (family n (squareAt n d)) x ∧ mass n x ≤ b.toNat) ∧
      (reachedWord word b = 0 ↔
        ∀ x, logical n (family n (squareAt n d)) x → b.toNat < mass n x)) ∧
    (∀ b : Nat, (∃ x, logical n (family n (squareAt n d)) x ∧ mass n x ≤ b) ↔
      (∃ a c, 0 < a+c ∧ closes h a c ∧ a+c ≤ b)) ∧
    (∀ i j, i < j → j < n →
      1 ≤ sep (place n d) i j ∧
      (coface n (squareAt n d) i j → sep (place n d) i j ≤ 13)) ∧
    (∀ i, i < n → mass n ((read ∘ squareAt n d) i) ≤ 4) ∧
    independentRows n r (read ∘ squareAt n d) ∧
    (∀ i, r ≤ i → i < n → generated n r (read ∘ squareAt n d) (read (squareAt n d i))) ∧
    (∃ x z, x ≠ z ∧ logical n (family n (squareAt n d)) x ∧
      logical n (family n (squareAt n d)) z ∧ mass n x = d ∧ mass n z = d) ∧
    exactAt n d (family n (squareAt n d)) := by
  obtain ⟨_,_,rank,tail,light,geometry,_,_,distinct,lx,lz,mx,mz,minimum,_⟩ := actual
  have machine : exactAt n word.toNat (family n (squareAt n d)) := by
    rw [value]
    exact minimum
  have closed : exactAt n (h+h+1) (family n (squareAt n d)) := by
    rw [← length]
    exact minimum
  refine ⟨?_,?_,threshold_agreement positive closed,geometry,light,rank,tail,
    ⟨_,_,distinct,lx,lz,mx,mz⟩,minimum⟩
  · intro x live
    obtain ⟨price,total,low,mark⟩ := replay_bound small machine x live
    rw [value] at low
    exact ⟨price,total,low,mark⟩
  · intro b
    exact ⟨(reached_truth _ _).trans (threshold_found machine _).symm,
      (rejected_truth _ _).trans (threshold_absent machine _).symm⟩

end QldpcCongruentProof.Tilted

namespace QldpcCongruentProof.Tilted

theorem replay_82_2_9
    (square : ∀ i, i < 82 → clean 82 82 (squareAt 82 9) (squareAt 82 9 i))
    (short : lightRows 82 82 (squareAt 82 9))
    (tail : ∀ i, 80 ≤ i → i < 82 →
      generated 82 80 (read ∘ squareAt 82 9) (read (squareAt 82 9 i)))
    (range : fits 82 (place 82 9))
    (layout : packed 82 82 (squareAt 82 9) (place 82 9) 1 13)
    (quietX : clean 82 82 (squareAt 82 9) (stripe 82 9 0 0))
    (quietZ : clean 82 82 (squareAt 82 9) (stripe 82 9 3 0))
    (anti : phaseWord 82 (stripe 82 9 0 0) (stripe 82 9 3 0) = 1)
    (countX : (sizeWord 82 (stripe 82 9 0 0)).toNat = 9)
    (countZ : (sizeWord 82 (stripe 82 9 3 0)).toNat = 9)
    (probes : complete 82 80 4 41 5 (read ∘ squareAt 82 9)
      (representatives 82 9) (translates 82 9)) :
    (∀ x : Raw, logical 82 (family 82 (squareAt 82 9)) (read x) →
      (sizeWord 82 x).toNat = mass 82 (read x) ∧
      (sizeWord 82 x).toNat =
        scan Nat.add 0 (fun i => pulse (channel (read x).1 (read x).2 i)) 82 ∧
      9 ≤ (sizeWord 82 x).toNat ∧ reachedWord 9 (sizeWord 82 x) = 1) ∧
    (∀ b : UInt64,
      (reachedWord 9 b = 1 ↔
        ∃ x, logical 82 (family 82 (squareAt 82 9)) x ∧ mass 82 x ≤ b.toNat) ∧
      (reachedWord 9 b = 0 ↔
        ∀ x, logical 82 (family 82 (squareAt 82 9)) x → b.toNat < mass 82 x)) ∧
    (∀ b : Nat, (∃ x, logical 82 (family 82 (squareAt 82 9)) x ∧ mass 82 x ≤ b) ↔
      (∃ a c, 0 < a+c ∧ closes 4 a c ∧ a+c ≤ b)) ∧
    (∀ i j, i < j → j < 82 →
      1 ≤ sep (place 82 9) i j ∧
      (coface 82 (squareAt 82 9) i j → sep (place 82 9) i j ≤ 13)) ∧
    (∀ i, i < 82 → mass 82 ((read ∘ squareAt 82 9) i) ≤ 4) ∧
    independentRows 82 80 (read ∘ squareAt 82 9) ∧
    (∀ i, 80 ≤ i → i < 82 → generated 82 80 (read ∘ squareAt 82 9) (read (squareAt 82 9 i))) ∧
    (∃ x z, x ≠ z ∧ logical 82 (family 82 (squareAt 82 9)) x ∧
      logical 82 (family 82 (squareAt 82 9)) z ∧ mass 82 x = 9 ∧ mass 82 z = 9) ∧
    exactAt 82 9 (family 82 (squareAt 82 9)) :=
  replay_search (n:=82) (r:=80) (d:=9) (h:=4) (word:=9)
    (by decide) (by decide) rfl rfl
    (tilt_82_2_9 ⟨square,short,tail,range,layout,quietX,quietZ,anti,countX,countZ,probes⟩)

theorem replay_122_2_11
    (square : ∀ i, i < 122 → clean 122 122 (squareAt 122 11) (squareAt 122 11 i))
    (short : lightRows 122 122 (squareAt 122 11))
    (tail : ∀ i, 120 ≤ i → i < 122 →
      generated 122 120 (read ∘ squareAt 122 11) (read (squareAt 122 11 i)))
    (range : fits 122 (place 122 11))
    (layout : packed 122 122 (squareAt 122 11) (place 122 11) 1 13)
    (quietX : clean 122 122 (squareAt 122 11) (stripe 122 11 0 0))
    (quietZ : clean 122 122 (squareAt 122 11) (stripe 122 11 3 0))
    (anti : phaseWord 122 (stripe 122 11 0 0) (stripe 122 11 3 0) = 1)
    (countX : (sizeWord 122 (stripe 122 11 0 0)).toNat = 11)
    (countZ : (sizeWord 122 (stripe 122 11 3 0)).toNat = 11)
    (probes : complete 122 120 4 61 6 (read ∘ squareAt 122 11)
      (representatives 122 11) (translates 122 11)) :
    (∀ x : Raw, logical 122 (family 122 (squareAt 122 11)) (read x) →
      (sizeWord 122 x).toNat = mass 122 (read x) ∧
      (sizeWord 122 x).toNat =
        scan Nat.add 0 (fun i => pulse (channel (read x).1 (read x).2 i)) 122 ∧
      11 ≤ (sizeWord 122 x).toNat ∧ reachedWord 11 (sizeWord 122 x) = 1) ∧
    (∀ b : UInt64,
      (reachedWord 11 b = 1 ↔
        ∃ x, logical 122 (family 122 (squareAt 122 11)) x ∧ mass 122 x ≤ b.toNat) ∧
      (reachedWord 11 b = 0 ↔
        ∀ x, logical 122 (family 122 (squareAt 122 11)) x → b.toNat < mass 122 x)) ∧
    (∀ b : Nat, (∃ x, logical 122 (family 122 (squareAt 122 11)) x ∧ mass 122 x ≤ b) ↔
      (∃ a c, 0 < a+c ∧ closes 5 a c ∧ a+c ≤ b)) ∧
    (∀ i j, i < j → j < 122 →
      1 ≤ sep (place 122 11) i j ∧
      (coface 122 (squareAt 122 11) i j → sep (place 122 11) i j ≤ 13)) ∧
    (∀ i, i < 122 → mass 122 ((read ∘ squareAt 122 11) i) ≤ 4) ∧
    independentRows 122 120 (read ∘ squareAt 122 11) ∧
    (∀ i, 120 ≤ i → i < 122 → generated 122 120 (read ∘ squareAt 122 11) (read (squareAt 122 11 i))) ∧
    (∃ x z, x ≠ z ∧ logical 122 (family 122 (squareAt 122 11)) x ∧
      logical 122 (family 122 (squareAt 122 11)) z ∧ mass 122 x = 11 ∧ mass 122 z = 11) ∧
    exactAt 122 11 (family 122 (squareAt 122 11)) :=
  replay_search (n:=122) (r:=120) (d:=11) (h:=5) (word:=11)
    (by decide) (by decide) rfl rfl
    (tilt_122_2_11 ⟨square,short,tail,range,layout,quietX,quietZ,anti,countX,countZ,probes⟩)

theorem replay_170_2_13
    (square : ∀ i, i < 170 → clean 170 170 (squareAt 170 13) (squareAt 170 13 i))
    (short : lightRows 170 170 (squareAt 170 13))
    (tail : ∀ i, 168 ≤ i → i < 170 →
      generated 170 168 (read ∘ squareAt 170 13) (read (squareAt 170 13 i)))
    (range : fits 170 (place 170 13))
    (layout : packed 170 170 (squareAt 170 13) (place 170 13) 1 13)
    (quietX : clean 170 170 (squareAt 170 13) (stripe 170 13 0 0))
    (quietZ : clean 170 170 (squareAt 170 13) (stripe 170 13 3 0))
    (anti : phaseWord 170 (stripe 170 13 0 0) (stripe 170 13 3 0) = 1)
    (countX : (sizeWord 170 (stripe 170 13 0 0)).toNat = 13)
    (countZ : (sizeWord 170 (stripe 170 13 3 0)).toNat = 13)
    (probes : complete 170 168 4 85 7 (read ∘ squareAt 170 13)
      (representatives 170 13) (translates 170 13)) :
    (∀ x : Raw, logical 170 (family 170 (squareAt 170 13)) (read x) →
      (sizeWord 170 x).toNat = mass 170 (read x) ∧
      (sizeWord 170 x).toNat =
        scan Nat.add 0 (fun i => pulse (channel (read x).1 (read x).2 i)) 170 ∧
      13 ≤ (sizeWord 170 x).toNat ∧ reachedWord 13 (sizeWord 170 x) = 1) ∧
    (∀ b : UInt64,
      (reachedWord 13 b = 1 ↔
        ∃ x, logical 170 (family 170 (squareAt 170 13)) x ∧ mass 170 x ≤ b.toNat) ∧
      (reachedWord 13 b = 0 ↔
        ∀ x, logical 170 (family 170 (squareAt 170 13)) x → b.toNat < mass 170 x)) ∧
    (∀ b : Nat, (∃ x, logical 170 (family 170 (squareAt 170 13)) x ∧ mass 170 x ≤ b) ↔
      (∃ a c, 0 < a+c ∧ closes 6 a c ∧ a+c ≤ b)) ∧
    (∀ i j, i < j → j < 170 →
      1 ≤ sep (place 170 13) i j ∧
      (coface 170 (squareAt 170 13) i j → sep (place 170 13) i j ≤ 13)) ∧
    (∀ i, i < 170 → mass 170 ((read ∘ squareAt 170 13) i) ≤ 4) ∧
    independentRows 170 168 (read ∘ squareAt 170 13) ∧
    (∀ i, 168 ≤ i → i < 170 → generated 170 168 (read ∘ squareAt 170 13) (read (squareAt 170 13 i))) ∧
    (∃ x z, x ≠ z ∧ logical 170 (family 170 (squareAt 170 13)) x ∧
      logical 170 (family 170 (squareAt 170 13)) z ∧ mass 170 x = 13 ∧ mass 170 z = 13) ∧
    exactAt 170 13 (family 170 (squareAt 170 13)) :=
  replay_search (n:=170) (r:=168) (d:=13) (h:=6) (word:=13)
    (by decide) (by decide) rfl rfl
    (tilt_170_2_13 ⟨square,short,tail,range,layout,quietX,quietZ,anti,countX,countZ,probes⟩)

theorem replay_226_2_15
    (square : ∀ i, i < 226 → clean 226 226 (squareAt 226 15) (squareAt 226 15 i))
    (short : lightRows 226 226 (squareAt 226 15))
    (tail : ∀ i, 224 ≤ i → i < 226 →
      generated 226 224 (read ∘ squareAt 226 15) (read (squareAt 226 15 i)))
    (range : fits 226 (place 226 15))
    (layout : packed 226 226 (squareAt 226 15) (place 226 15) 1 13)
    (quietX : clean 226 226 (squareAt 226 15) (stripe 226 15 0 0))
    (quietZ : clean 226 226 (squareAt 226 15) (stripe 226 15 3 0))
    (anti : phaseWord 226 (stripe 226 15 0 0) (stripe 226 15 3 0) = 1)
    (countX : (sizeWord 226 (stripe 226 15 0 0)).toNat = 15)
    (countZ : (sizeWord 226 (stripe 226 15 3 0)).toNat = 15)
    (probes : complete 226 224 4 113 8 (read ∘ squareAt 226 15)
      (representatives 226 15) (translates 226 15)) :
    (∀ x : Raw, logical 226 (family 226 (squareAt 226 15)) (read x) →
      (sizeWord 226 x).toNat = mass 226 (read x) ∧
      (sizeWord 226 x).toNat =
        scan Nat.add 0 (fun i => pulse (channel (read x).1 (read x).2 i)) 226 ∧
      15 ≤ (sizeWord 226 x).toNat ∧ reachedWord 15 (sizeWord 226 x) = 1) ∧
    (∀ b : UInt64,
      (reachedWord 15 b = 1 ↔
        ∃ x, logical 226 (family 226 (squareAt 226 15)) x ∧ mass 226 x ≤ b.toNat) ∧
      (reachedWord 15 b = 0 ↔
        ∀ x, logical 226 (family 226 (squareAt 226 15)) x → b.toNat < mass 226 x)) ∧
    (∀ b : Nat, (∃ x, logical 226 (family 226 (squareAt 226 15)) x ∧ mass 226 x ≤ b) ↔
      (∃ a c, 0 < a+c ∧ closes 7 a c ∧ a+c ≤ b)) ∧
    (∀ i j, i < j → j < 226 →
      1 ≤ sep (place 226 15) i j ∧
      (coface 226 (squareAt 226 15) i j → sep (place 226 15) i j ≤ 13)) ∧
    (∀ i, i < 226 → mass 226 ((read ∘ squareAt 226 15) i) ≤ 4) ∧
    independentRows 226 224 (read ∘ squareAt 226 15) ∧
    (∀ i, 224 ≤ i → i < 226 → generated 226 224 (read ∘ squareAt 226 15) (read (squareAt 226 15 i))) ∧
    (∃ x z, x ≠ z ∧ logical 226 (family 226 (squareAt 226 15)) x ∧
      logical 226 (family 226 (squareAt 226 15)) z ∧ mass 226 x = 15 ∧ mass 226 z = 15) ∧
    exactAt 226 15 (family 226 (squareAt 226 15)) :=
  replay_search (n:=226) (r:=224) (d:=15) (h:=7) (word:=15)
    (by decide) (by decide) rfl rfl
    (tilt_226_2_15 ⟨square,short,tail,range,layout,quietX,quietZ,anti,countX,countZ,probes⟩)

theorem replay_290_2_17
    (square : ∀ i, i < 290 → clean 290 290 (squareAt 290 17) (squareAt 290 17 i))
    (short : lightRows 290 290 (squareAt 290 17))
    (tail : ∀ i, 288 ≤ i → i < 290 →
      generated 290 288 (read ∘ squareAt 290 17) (read (squareAt 290 17 i)))
    (range : fits 290 (place 290 17))
    (layout : packed 290 290 (squareAt 290 17) (place 290 17) 1 13)
    (quietX : clean 290 290 (squareAt 290 17) (stripe 290 17 0 0))
    (quietZ : clean 290 290 (squareAt 290 17) (stripe 290 17 3 0))
    (anti : phaseWord 290 (stripe 290 17 0 0) (stripe 290 17 3 0) = 1)
    (countX : (sizeWord 290 (stripe 290 17 0 0)).toNat = 17)
    (countZ : (sizeWord 290 (stripe 290 17 3 0)).toNat = 17)
    (probes : complete 290 288 4 145 9 (read ∘ squareAt 290 17)
      (representatives 290 17) (translates 290 17)) :
    (∀ x : Raw, logical 290 (family 290 (squareAt 290 17)) (read x) →
      (sizeWord 290 x).toNat = mass 290 (read x) ∧
      (sizeWord 290 x).toNat =
        scan Nat.add 0 (fun i => pulse (channel (read x).1 (read x).2 i)) 290 ∧
      17 ≤ (sizeWord 290 x).toNat ∧ reachedWord 17 (sizeWord 290 x) = 1) ∧
    (∀ b : UInt64,
      (reachedWord 17 b = 1 ↔
        ∃ x, logical 290 (family 290 (squareAt 290 17)) x ∧ mass 290 x ≤ b.toNat) ∧
      (reachedWord 17 b = 0 ↔
        ∀ x, logical 290 (family 290 (squareAt 290 17)) x → b.toNat < mass 290 x)) ∧
    (∀ b : Nat, (∃ x, logical 290 (family 290 (squareAt 290 17)) x ∧ mass 290 x ≤ b) ↔
      (∃ a c, 0 < a+c ∧ closes 8 a c ∧ a+c ≤ b)) ∧
    (∀ i j, i < j → j < 290 →
      1 ≤ sep (place 290 17) i j ∧
      (coface 290 (squareAt 290 17) i j → sep (place 290 17) i j ≤ 13)) ∧
    (∀ i, i < 290 → mass 290 ((read ∘ squareAt 290 17) i) ≤ 4) ∧
    independentRows 290 288 (read ∘ squareAt 290 17) ∧
    (∀ i, 288 ≤ i → i < 290 → generated 290 288 (read ∘ squareAt 290 17) (read (squareAt 290 17 i))) ∧
    (∃ x z, x ≠ z ∧ logical 290 (family 290 (squareAt 290 17)) x ∧
      logical 290 (family 290 (squareAt 290 17)) z ∧ mass 290 x = 17 ∧ mass 290 z = 17) ∧
    exactAt 290 17 (family 290 (squareAt 290 17)) :=
  replay_search (n:=290) (r:=288) (d:=17) (h:=8) (word:=17)
    (by decide) (by decide) rfl rfl
    (tilt_290_2_17 ⟨square,short,tail,range,layout,quietX,quietZ,anti,countX,countZ,probes⟩)

theorem replay_362_2_19
    (square : ∀ i, i < 362 → clean 362 362 (squareAt 362 19) (squareAt 362 19 i))
    (short : lightRows 362 362 (squareAt 362 19))
    (tail : ∀ i, 360 ≤ i → i < 362 →
      generated 362 360 (read ∘ squareAt 362 19) (read (squareAt 362 19 i)))
    (range : fits 362 (place 362 19))
    (layout : packed 362 362 (squareAt 362 19) (place 362 19) 1 13)
    (quietX : clean 362 362 (squareAt 362 19) (stripe 362 19 0 0))
    (quietZ : clean 362 362 (squareAt 362 19) (stripe 362 19 3 0))
    (anti : phaseWord 362 (stripe 362 19 0 0) (stripe 362 19 3 0) = 1)
    (countX : (sizeWord 362 (stripe 362 19 0 0)).toNat = 19)
    (countZ : (sizeWord 362 (stripe 362 19 3 0)).toNat = 19)
    (probes : complete 362 360 4 181 10 (read ∘ squareAt 362 19)
      (representatives 362 19) (translates 362 19)) :
    (∀ x : Raw, logical 362 (family 362 (squareAt 362 19)) (read x) →
      (sizeWord 362 x).toNat = mass 362 (read x) ∧
      (sizeWord 362 x).toNat =
        scan Nat.add 0 (fun i => pulse (channel (read x).1 (read x).2 i)) 362 ∧
      19 ≤ (sizeWord 362 x).toNat ∧ reachedWord 19 (sizeWord 362 x) = 1) ∧
    (∀ b : UInt64,
      (reachedWord 19 b = 1 ↔
        ∃ x, logical 362 (family 362 (squareAt 362 19)) x ∧ mass 362 x ≤ b.toNat) ∧
      (reachedWord 19 b = 0 ↔
        ∀ x, logical 362 (family 362 (squareAt 362 19)) x → b.toNat < mass 362 x)) ∧
    (∀ b : Nat, (∃ x, logical 362 (family 362 (squareAt 362 19)) x ∧ mass 362 x ≤ b) ↔
      (∃ a c, 0 < a+c ∧ closes 9 a c ∧ a+c ≤ b)) ∧
    (∀ i j, i < j → j < 362 →
      1 ≤ sep (place 362 19) i j ∧
      (coface 362 (squareAt 362 19) i j → sep (place 362 19) i j ≤ 13)) ∧
    (∀ i, i < 362 → mass 362 ((read ∘ squareAt 362 19) i) ≤ 4) ∧
    independentRows 362 360 (read ∘ squareAt 362 19) ∧
    (∀ i, 360 ≤ i → i < 362 → generated 362 360 (read ∘ squareAt 362 19) (read (squareAt 362 19 i))) ∧
    (∃ x z, x ≠ z ∧ logical 362 (family 362 (squareAt 362 19)) x ∧
      logical 362 (family 362 (squareAt 362 19)) z ∧ mass 362 x = 19 ∧ mass 362 z = 19) ∧
    exactAt 362 19 (family 362 (squareAt 362 19)) :=
  replay_search (n:=362) (r:=360) (d:=19) (h:=9) (word:=19)
    (by decide) (by decide) rfl rfl
    (tilt_362_2_19 ⟨square,short,tail,range,layout,quietX,quietZ,anti,countX,countZ,probes⟩)

theorem replay_442_2_21
    (square : ∀ i, i < 442 → clean 442 442 (squareAt 442 21) (squareAt 442 21 i))
    (short : lightRows 442 442 (squareAt 442 21))
    (tail : ∀ i, 440 ≤ i → i < 442 →
      generated 442 440 (read ∘ squareAt 442 21) (read (squareAt 442 21 i)))
    (range : fits 442 (place 442 21))
    (layout : packed 442 442 (squareAt 442 21) (place 442 21) 1 13)
    (quietX : clean 442 442 (squareAt 442 21) (stripe 442 21 0 0))
    (quietZ : clean 442 442 (squareAt 442 21) (stripe 442 21 3 0))
    (anti : phaseWord 442 (stripe 442 21 0 0) (stripe 442 21 3 0) = 1)
    (countX : (sizeWord 442 (stripe 442 21 0 0)).toNat = 21)
    (countZ : (sizeWord 442 (stripe 442 21 3 0)).toNat = 21)
    (probes : complete 442 440 4 221 11 (read ∘ squareAt 442 21)
      (representatives 442 21) (translates 442 21)) :
    (∀ x : Raw, logical 442 (family 442 (squareAt 442 21)) (read x) →
      (sizeWord 442 x).toNat = mass 442 (read x) ∧
      (sizeWord 442 x).toNat =
        scan Nat.add 0 (fun i => pulse (channel (read x).1 (read x).2 i)) 442 ∧
      21 ≤ (sizeWord 442 x).toNat ∧ reachedWord 21 (sizeWord 442 x) = 1) ∧
    (∀ b : UInt64,
      (reachedWord 21 b = 1 ↔
        ∃ x, logical 442 (family 442 (squareAt 442 21)) x ∧ mass 442 x ≤ b.toNat) ∧
      (reachedWord 21 b = 0 ↔
        ∀ x, logical 442 (family 442 (squareAt 442 21)) x → b.toNat < mass 442 x)) ∧
    (∀ b : Nat, (∃ x, logical 442 (family 442 (squareAt 442 21)) x ∧ mass 442 x ≤ b) ↔
      (∃ a c, 0 < a+c ∧ closes 10 a c ∧ a+c ≤ b)) ∧
    (∀ i j, i < j → j < 442 →
      1 ≤ sep (place 442 21) i j ∧
      (coface 442 (squareAt 442 21) i j → sep (place 442 21) i j ≤ 13)) ∧
    (∀ i, i < 442 → mass 442 ((read ∘ squareAt 442 21) i) ≤ 4) ∧
    independentRows 442 440 (read ∘ squareAt 442 21) ∧
    (∀ i, 440 ≤ i → i < 442 → generated 442 440 (read ∘ squareAt 442 21) (read (squareAt 442 21 i))) ∧
    (∃ x z, x ≠ z ∧ logical 442 (family 442 (squareAt 442 21)) x ∧
      logical 442 (family 442 (squareAt 442 21)) z ∧ mass 442 x = 21 ∧ mass 442 z = 21) ∧
    exactAt 442 21 (family 442 (squareAt 442 21)) :=
  replay_search (n:=442) (r:=440) (d:=21) (h:=10) (word:=21)
    (by decide) (by decide) rfl rfl
    (tilt_442_2_21 ⟨square,short,tail,range,layout,quietX,quietZ,anti,countX,countZ,probes⟩)

theorem replay_530_2_23
    (square : ∀ i, i < 530 → clean 530 530 (squareAt 530 23) (squareAt 530 23 i))
    (short : lightRows 530 530 (squareAt 530 23))
    (tail : ∀ i, 528 ≤ i → i < 530 →
      generated 530 528 (read ∘ squareAt 530 23) (read (squareAt 530 23 i)))
    (range : fits 530 (place 530 23))
    (layout : packed 530 530 (squareAt 530 23) (place 530 23) 1 13)
    (quietX : clean 530 530 (squareAt 530 23) (stripe 530 23 0 0))
    (quietZ : clean 530 530 (squareAt 530 23) (stripe 530 23 3 0))
    (anti : phaseWord 530 (stripe 530 23 0 0) (stripe 530 23 3 0) = 1)
    (countX : (sizeWord 530 (stripe 530 23 0 0)).toNat = 23)
    (countZ : (sizeWord 530 (stripe 530 23 3 0)).toNat = 23)
    (probes : complete 530 528 4 265 12 (read ∘ squareAt 530 23)
      (representatives 530 23) (translates 530 23)) :
    (∀ x : Raw, logical 530 (family 530 (squareAt 530 23)) (read x) →
      (sizeWord 530 x).toNat = mass 530 (read x) ∧
      (sizeWord 530 x).toNat =
        scan Nat.add 0 (fun i => pulse (channel (read x).1 (read x).2 i)) 530 ∧
      23 ≤ (sizeWord 530 x).toNat ∧ reachedWord 23 (sizeWord 530 x) = 1) ∧
    (∀ b : UInt64,
      (reachedWord 23 b = 1 ↔
        ∃ x, logical 530 (family 530 (squareAt 530 23)) x ∧ mass 530 x ≤ b.toNat) ∧
      (reachedWord 23 b = 0 ↔
        ∀ x, logical 530 (family 530 (squareAt 530 23)) x → b.toNat < mass 530 x)) ∧
    (∀ b : Nat, (∃ x, logical 530 (family 530 (squareAt 530 23)) x ∧ mass 530 x ≤ b) ↔
      (∃ a c, 0 < a+c ∧ closes 11 a c ∧ a+c ≤ b)) ∧
    (∀ i j, i < j → j < 530 →
      1 ≤ sep (place 530 23) i j ∧
      (coface 530 (squareAt 530 23) i j → sep (place 530 23) i j ≤ 13)) ∧
    (∀ i, i < 530 → mass 530 ((read ∘ squareAt 530 23) i) ≤ 4) ∧
    independentRows 530 528 (read ∘ squareAt 530 23) ∧
    (∀ i, 528 ≤ i → i < 530 → generated 530 528 (read ∘ squareAt 530 23) (read (squareAt 530 23 i))) ∧
    (∃ x z, x ≠ z ∧ logical 530 (family 530 (squareAt 530 23)) x ∧
      logical 530 (family 530 (squareAt 530 23)) z ∧ mass 530 x = 23 ∧ mass 530 z = 23) ∧
    exactAt 530 23 (family 530 (squareAt 530 23)) :=
  replay_search (n:=530) (r:=528) (d:=23) (h:=11) (word:=23)
    (by decide) (by decide) rfl rfl
    (tilt_530_2_23 ⟨square,short,tail,range,layout,quietX,quietZ,anti,countX,countZ,probes⟩)

theorem replay_626_2_25
    (square : ∀ i, i < 626 → clean 626 626 (squareAt 626 25) (squareAt 626 25 i))
    (short : lightRows 626 626 (squareAt 626 25))
    (tail : ∀ i, 624 ≤ i → i < 626 →
      generated 626 624 (read ∘ squareAt 626 25) (read (squareAt 626 25 i)))
    (range : fits 626 (place 626 25))
    (layout : packed 626 626 (squareAt 626 25) (place 626 25) 1 13)
    (quietX : clean 626 626 (squareAt 626 25) (stripe 626 25 0 0))
    (quietZ : clean 626 626 (squareAt 626 25) (stripe 626 25 3 0))
    (anti : phaseWord 626 (stripe 626 25 0 0) (stripe 626 25 3 0) = 1)
    (countX : (sizeWord 626 (stripe 626 25 0 0)).toNat = 25)
    (countZ : (sizeWord 626 (stripe 626 25 3 0)).toNat = 25)
    (probes : complete 626 624 4 313 13 (read ∘ squareAt 626 25)
      (representatives 626 25) (translates 626 25)) :
    (∀ x : Raw, logical 626 (family 626 (squareAt 626 25)) (read x) →
      (sizeWord 626 x).toNat = mass 626 (read x) ∧
      (sizeWord 626 x).toNat =
        scan Nat.add 0 (fun i => pulse (channel (read x).1 (read x).2 i)) 626 ∧
      25 ≤ (sizeWord 626 x).toNat ∧ reachedWord 25 (sizeWord 626 x) = 1) ∧
    (∀ b : UInt64,
      (reachedWord 25 b = 1 ↔
        ∃ x, logical 626 (family 626 (squareAt 626 25)) x ∧ mass 626 x ≤ b.toNat) ∧
      (reachedWord 25 b = 0 ↔
        ∀ x, logical 626 (family 626 (squareAt 626 25)) x → b.toNat < mass 626 x)) ∧
    (∀ b : Nat, (∃ x, logical 626 (family 626 (squareAt 626 25)) x ∧ mass 626 x ≤ b) ↔
      (∃ a c, 0 < a+c ∧ closes 12 a c ∧ a+c ≤ b)) ∧
    (∀ i j, i < j → j < 626 →
      1 ≤ sep (place 626 25) i j ∧
      (coface 626 (squareAt 626 25) i j → sep (place 626 25) i j ≤ 13)) ∧
    (∀ i, i < 626 → mass 626 ((read ∘ squareAt 626 25) i) ≤ 4) ∧
    independentRows 626 624 (read ∘ squareAt 626 25) ∧
    (∀ i, 624 ≤ i → i < 626 → generated 626 624 (read ∘ squareAt 626 25) (read (squareAt 626 25 i))) ∧
    (∃ x z, x ≠ z ∧ logical 626 (family 626 (squareAt 626 25)) x ∧
      logical 626 (family 626 (squareAt 626 25)) z ∧ mass 626 x = 25 ∧ mass 626 z = 25) ∧
    exactAt 626 25 (family 626 (squareAt 626 25)) :=
  replay_search (n:=626) (r:=624) (d:=25) (h:=12) (word:=25)
    (by decide) (by decide) rfl rfl
    (tilt_626_2_25 ⟨square,short,tail,range,layout,quietX,quietZ,anti,countX,countZ,probes⟩)

theorem replay_730_2_27
    (square : ∀ i, i < 730 → clean 730 730 (squareAt 730 27) (squareAt 730 27 i))
    (short : lightRows 730 730 (squareAt 730 27))
    (tail : ∀ i, 728 ≤ i → i < 730 →
      generated 730 728 (read ∘ squareAt 730 27) (read (squareAt 730 27 i)))
    (range : fits 730 (place 730 27))
    (layout : packed 730 730 (squareAt 730 27) (place 730 27) 1 13)
    (quietX : clean 730 730 (squareAt 730 27) (stripe 730 27 0 0))
    (quietZ : clean 730 730 (squareAt 730 27) (stripe 730 27 3 0))
    (anti : phaseWord 730 (stripe 730 27 0 0) (stripe 730 27 3 0) = 1)
    (countX : (sizeWord 730 (stripe 730 27 0 0)).toNat = 27)
    (countZ : (sizeWord 730 (stripe 730 27 3 0)).toNat = 27)
    (probes : complete 730 728 4 365 14 (read ∘ squareAt 730 27)
      (representatives 730 27) (translates 730 27)) :
    (∀ x : Raw, logical 730 (family 730 (squareAt 730 27)) (read x) →
      (sizeWord 730 x).toNat = mass 730 (read x) ∧
      (sizeWord 730 x).toNat =
        scan Nat.add 0 (fun i => pulse (channel (read x).1 (read x).2 i)) 730 ∧
      27 ≤ (sizeWord 730 x).toNat ∧ reachedWord 27 (sizeWord 730 x) = 1) ∧
    (∀ b : UInt64,
      (reachedWord 27 b = 1 ↔
        ∃ x, logical 730 (family 730 (squareAt 730 27)) x ∧ mass 730 x ≤ b.toNat) ∧
      (reachedWord 27 b = 0 ↔
        ∀ x, logical 730 (family 730 (squareAt 730 27)) x → b.toNat < mass 730 x)) ∧
    (∀ b : Nat, (∃ x, logical 730 (family 730 (squareAt 730 27)) x ∧ mass 730 x ≤ b) ↔
      (∃ a c, 0 < a+c ∧ closes 13 a c ∧ a+c ≤ b)) ∧
    (∀ i j, i < j → j < 730 →
      1 ≤ sep (place 730 27) i j ∧
      (coface 730 (squareAt 730 27) i j → sep (place 730 27) i j ≤ 13)) ∧
    (∀ i, i < 730 → mass 730 ((read ∘ squareAt 730 27) i) ≤ 4) ∧
    independentRows 730 728 (read ∘ squareAt 730 27) ∧
    (∀ i, 728 ≤ i → i < 730 → generated 730 728 (read ∘ squareAt 730 27) (read (squareAt 730 27 i))) ∧
    (∃ x z, x ≠ z ∧ logical 730 (family 730 (squareAt 730 27)) x ∧
      logical 730 (family 730 (squareAt 730 27)) z ∧ mass 730 x = 27 ∧ mass 730 z = 27) ∧
    exactAt 730 27 (family 730 (squareAt 730 27)) :=
  replay_search (n:=730) (r:=728) (d:=27) (h:=13) (word:=27)
    (by decide) (by decide) rfl rfl
    (tilt_730_2_27 ⟨square,short,tail,range,layout,quietX,quietZ,anti,countX,countZ,probes⟩)

theorem replay_842_2_29
    (square : ∀ i, i < 842 → clean 842 842 (squareAt 842 29) (squareAt 842 29 i))
    (short : lightRows 842 842 (squareAt 842 29))
    (tail : ∀ i, 840 ≤ i → i < 842 →
      generated 842 840 (read ∘ squareAt 842 29) (read (squareAt 842 29 i)))
    (range : fits 842 (place 842 29))
    (layout : packed 842 842 (squareAt 842 29) (place 842 29) 1 13)
    (quietX : clean 842 842 (squareAt 842 29) (stripe 842 29 0 0))
    (quietZ : clean 842 842 (squareAt 842 29) (stripe 842 29 3 0))
    (anti : phaseWord 842 (stripe 842 29 0 0) (stripe 842 29 3 0) = 1)
    (countX : (sizeWord 842 (stripe 842 29 0 0)).toNat = 29)
    (countZ : (sizeWord 842 (stripe 842 29 3 0)).toNat = 29)
    (probes : complete 842 840 4 421 15 (read ∘ squareAt 842 29)
      (representatives 842 29) (translates 842 29)) :
    (∀ x : Raw, logical 842 (family 842 (squareAt 842 29)) (read x) →
      (sizeWord 842 x).toNat = mass 842 (read x) ∧
      (sizeWord 842 x).toNat =
        scan Nat.add 0 (fun i => pulse (channel (read x).1 (read x).2 i)) 842 ∧
      29 ≤ (sizeWord 842 x).toNat ∧ reachedWord 29 (sizeWord 842 x) = 1) ∧
    (∀ b : UInt64,
      (reachedWord 29 b = 1 ↔
        ∃ x, logical 842 (family 842 (squareAt 842 29)) x ∧ mass 842 x ≤ b.toNat) ∧
      (reachedWord 29 b = 0 ↔
        ∀ x, logical 842 (family 842 (squareAt 842 29)) x → b.toNat < mass 842 x)) ∧
    (∀ b : Nat, (∃ x, logical 842 (family 842 (squareAt 842 29)) x ∧ mass 842 x ≤ b) ↔
      (∃ a c, 0 < a+c ∧ closes 14 a c ∧ a+c ≤ b)) ∧
    (∀ i j, i < j → j < 842 →
      1 ≤ sep (place 842 29) i j ∧
      (coface 842 (squareAt 842 29) i j → sep (place 842 29) i j ≤ 13)) ∧
    (∀ i, i < 842 → mass 842 ((read ∘ squareAt 842 29) i) ≤ 4) ∧
    independentRows 842 840 (read ∘ squareAt 842 29) ∧
    (∀ i, 840 ≤ i → i < 842 → generated 842 840 (read ∘ squareAt 842 29) (read (squareAt 842 29 i))) ∧
    (∃ x z, x ≠ z ∧ logical 842 (family 842 (squareAt 842 29)) x ∧
      logical 842 (family 842 (squareAt 842 29)) z ∧ mass 842 x = 29 ∧ mass 842 z = 29) ∧
    exactAt 842 29 (family 842 (squareAt 842 29)) :=
  replay_search (n:=842) (r:=840) (d:=29) (h:=14) (word:=29)
    (by decide) (by decide) rfl rfl
    (tilt_842_2_29 ⟨square,short,tail,range,layout,quietX,quietZ,anti,countX,countZ,probes⟩)

theorem replay_962_2_31
    (square : ∀ i, i < 962 → clean 962 962 (squareAt 962 31) (squareAt 962 31 i))
    (short : lightRows 962 962 (squareAt 962 31))
    (tail : ∀ i, 960 ≤ i → i < 962 →
      generated 962 960 (read ∘ squareAt 962 31) (read (squareAt 962 31 i)))
    (range : fits 962 (place 962 31))
    (layout : packed 962 962 (squareAt 962 31) (place 962 31) 1 13)
    (quietX : clean 962 962 (squareAt 962 31) (stripe 962 31 0 0))
    (quietZ : clean 962 962 (squareAt 962 31) (stripe 962 31 3 0))
    (anti : phaseWord 962 (stripe 962 31 0 0) (stripe 962 31 3 0) = 1)
    (countX : (sizeWord 962 (stripe 962 31 0 0)).toNat = 31)
    (countZ : (sizeWord 962 (stripe 962 31 3 0)).toNat = 31)
    (probes : complete 962 960 4 481 16 (read ∘ squareAt 962 31)
      (representatives 962 31) (translates 962 31)) :
    (∀ x : Raw, logical 962 (family 962 (squareAt 962 31)) (read x) →
      (sizeWord 962 x).toNat = mass 962 (read x) ∧
      (sizeWord 962 x).toNat =
        scan Nat.add 0 (fun i => pulse (channel (read x).1 (read x).2 i)) 962 ∧
      31 ≤ (sizeWord 962 x).toNat ∧ reachedWord 31 (sizeWord 962 x) = 1) ∧
    (∀ b : UInt64,
      (reachedWord 31 b = 1 ↔
        ∃ x, logical 962 (family 962 (squareAt 962 31)) x ∧ mass 962 x ≤ b.toNat) ∧
      (reachedWord 31 b = 0 ↔
        ∀ x, logical 962 (family 962 (squareAt 962 31)) x → b.toNat < mass 962 x)) ∧
    (∀ b : Nat, (∃ x, logical 962 (family 962 (squareAt 962 31)) x ∧ mass 962 x ≤ b) ↔
      (∃ a c, 0 < a+c ∧ closes 15 a c ∧ a+c ≤ b)) ∧
    (∀ i j, i < j → j < 962 →
      1 ≤ sep (place 962 31) i j ∧
      (coface 962 (squareAt 962 31) i j → sep (place 962 31) i j ≤ 13)) ∧
    (∀ i, i < 962 → mass 962 ((read ∘ squareAt 962 31) i) ≤ 4) ∧
    independentRows 962 960 (read ∘ squareAt 962 31) ∧
    (∀ i, 960 ≤ i → i < 962 → generated 962 960 (read ∘ squareAt 962 31) (read (squareAt 962 31 i))) ∧
    (∃ x z, x ≠ z ∧ logical 962 (family 962 (squareAt 962 31)) x ∧
      logical 962 (family 962 (squareAt 962 31)) z ∧ mass 962 x = 31 ∧ mass 962 z = 31) ∧
    exactAt 962 31 (family 962 (squareAt 962 31)) :=
  replay_search (n:=962) (r:=960) (d:=31) (h:=15) (word:=31)
    (by decide) (by decide) rfl rfl
    (tilt_962_2_31 ⟨square,short,tail,range,layout,quietX,quietZ,anti,countX,countZ,probes⟩)

end QldpcCongruentProof.Tilted
