set_option genInjectivity false

/- SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
   Natsuki Yamaguchi · "Copull"
   https://copull.ai · https://github.com/copull-ai/proofs
-/
namespace QldpcCongruentProof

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

end QldpcCongruentProof

namespace QldpcCongruentProof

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

end QldpcCongruentProof

namespace QldpcCongruentProof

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

end QldpcCongruentProof

namespace QldpcCongruentProof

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

theorem absent_total (u x : Operator) (i m : Nat) (h : m ≤ i) :
    total (fun j => clash x (needle u j) i) m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [total, ih (Nat.le_of_succ_le h)]
    unfold clash
    rw [needle_miss _ _ (Nat.ne_of_gt h)]
    rfl

theorem charge_one (x y : Operator) (i : Nat) :
    clash x y i ≤ load 1 x i := by
  unfold clash load channel
  cases x.1 i <;> cases x.2 i <;> cases y.1 i <;> cases y.2 i <;> decide

theorem needle_capacity (n m : Nat) (u : Operator) : capacity 1 n m (needle u) := by
  intro i _ x
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [total]
    cases Nat.decEq i m with
    | isTrue e =>
      subst m
      rw [absent_total _ _ _ _ (Nat.le_refl i), Nat.zero_add]
      exact charge_one _ _ _
    | isFalse h =>
      have a : clash x (needle u m) i = 0 := by
        unfold clash
        rw [needle_miss _ _ h]
        rfl
      rw [a]
      exact ih

theorem hits_exact (n : Nat) (u : Operator) : detected n n (needle u) u = mass n u := by
  have g : ∀ t, t ≤ n →
      total (fun j => pulse (pairing n u (needle u j))) t = mass t u := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [total, ih (Nat.le_of_succ_le ht), inside n t u ht]
      rfl
  exact g n (Nat.le_refl n)

/-- An integer certificate with a strict margin at radius b. -/
def separates (n b : Nat) (u : Operator) : Prop :=
  ∃ c m, ∃ D : Nat → Operator, capacity c n m D ∧ c*b < detected n m D u

theorem sharp_detection (n b : Nat) (u : Operator) :
    separates n b u ↔ b < mass n u := by
  constructor
  · intro h
    obtain ⟨c,m,D,hcap,gap⟩ := h
    exact Nat.lt_of_not_ge (fun bad =>
      Nat.not_le_of_gt gap (Nat.le_trans (detector_bound hcap u) (Nat.mul_le_mul_left c bad)))
  · intro h
    refine ⟨1,n,needle u,needle_capacity _ _ _,?_⟩
    rw [hits_exact, Nat.one_mul]
    exact h

end QldpcCongruentProof

namespace QldpcCongruentProof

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

def margin (n b : Nat) (C : Operator → Prop) : Prop :=
  ∀ u, logical n C u → separates n b u

theorem exclusion_iff (n b : Nat) (C : Operator → Prop) :
    margin n b C ↔ (∀ u, logical n C u → b+1 ≤ mass n u) := by
  constructor
  · intro h u hu
    exact (sharp_detection n b u).mp (h u hu)
  · intro h u hu
    exact (sharp_detection n b u).mpr (h u hu)

/-- Two commuting-with-checks words that anticommute with one another
    supply the upper witness. The exclusion test supplies the lower bound. -/
theorem sealed_pair {n r b : Nat} {h : Nat → Raw} {u v : Raw} (hn : n < UInt64.size)
    (hu : clean n r h u) (hv : clean n r h v) (hp : phaseWord n u v = 1)
    (hw : (sizeWord n u).toNat = b+1) :
    read u ≠ read v ∧ logical n (family r h) (read v) ∧
    (exactAt n (b+1) (family r h) ↔ margin n b (family r h)) := by
  have p : pairing n (read u) (read v) = true := by
    rw [← phase_reads, hp]
    rfl
  have cu := clean_reads hu
  have cv := clean_reads hv
  obtain ⟨distinct,back⟩ := partner_distinct p
  refine ⟨distinct, ⟨cv, read u, cu, back⟩, ?_⟩
  constructor
  · intro hmin
    exact (exclusion_iff _ _ _).mpr hmin.2
  · intro hgap
    have massEq : mass n (read u) = b+1 := (word_sum n u hn).1.symm.trans hw
    exact ⟨⟨read u, ⟨cu, read v, cv, p⟩, massEq⟩, (exclusion_iff _ _ _).mp hgap⟩

end QldpcCongruentProof

namespace QldpcCongruentProof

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

end QldpcCongruentProof

namespace QldpcCongruentProof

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

theorem two_radii {n r : Nat} {h : Nat → Raw} {p : Map2}
    (hw : fits n p) (test : packed n r h p 1000000 16000000) :
    geometry n r h p 1000000 16000000 ∧ geometry n r h p 1000000 49000000 := by
  have small : geometry n r h p 1000000 16000000 := (location_iff hw _ _).mp test
  refine ⟨small, ?_⟩
  intro i j hi hj
  obtain ⟨lo,up⟩ := small i j hi hj
  exact ⟨lo, fun e => Nat.le_trans (up e) (by decide)⟩

end QldpcCongruentProof

namespace QldpcCongruentProof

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

theorem matrix_truth {n r : Nat} {h : Nat → Raw} {G : Nat → Operator}
    (square : ∀ i, i < r → clean n r h (h i))
    (inverse : dualFamily n r (read ∘ h) G) :
    commutes n (family r h) ∧ independentRows n r (read ∘ h) := by
  refine ⟨?_,independent_of_dual inverse⟩
  intro v hv
  obtain ⟨i,hi,e⟩ := hv
  subst v
  exact clean_reads (square i hi)

end QldpcCongruentProof

namespace QldpcCongruentProof

def leftPart (u : Operator) (t : Nat) : Operator :=
  (fun i => if mass i u < t then u.1 i else false,
   fun i => if mass i u < t then u.2 i else false)

def rightPart (u : Operator) (t : Nat) : Operator :=
  (fun i => if mass i u < t then false else u.1 i,
   fun i => if mass i u < t then false else u.2 i)

theorem left_mass (u : Operator) (t n : Nat) :
    mass n (leftPart u t) ≤ t ∧
    (mass n u ≤ t → mass n (leftPart u t) = mass n u) ∧
    (t ≤ mass n u → mass n (leftPart u t) = t) := by
  induction n with
  | zero =>
    exact ⟨Nat.zero_le _,fun _ => rfl,fun h => (Nat.eq_zero_of_le_zero h).symm⟩
  | succ n ih =>
    let e := channel u.1 u.2 n
    change mass n (leftPart u t) + pulse
      ((if mass n u < t then u.1 n else false) || (if mass n u < t then u.2 n else false)) ≤ t ∧ _
    cases Nat.lt_or_ge (mass n u) t with
    | inl h =>
      have eq : mass (n+1) (leftPart u t) = mass (n+1) u := by
        change mass n (leftPart u t) + pulse
          ((if mass n u < t then u.1 n else false) || (if mass n u < t then u.2 n else false)) = _
        rw [ite_eq_left h, ite_eq_left h, ih.2.1 (Nat.le_of_lt h)]
        rfl
      have bound : mass (n+1) u ≤ t := by
        change mass n u + pulse e ≤ t
        cases e with
        | false => exact Nat.le_of_lt h
        | true => exact h
      exact ⟨Nat.le_trans (Nat.le_of_eq eq) bound,fun _ => eq,fun h' => eq.trans (Nat.le_antisymm bound h')⟩
    | inr h =>
      have eq : mass (n+1) (leftPart u t) = t := by
        change mass n (leftPart u t) + pulse
          ((if mass n u < t then u.1 n else false) || (if mass n u < t then u.2 n else false)) = _
        rw [ite_eq_right (Nat.not_lt_of_ge h), ite_eq_right (Nat.not_lt_of_ge h)]
        exact ih.2.2 h
      have bound : t ≤ mass (n+1) u := Nat.le_trans h (Nat.le_add_right (mass n u) (pulse e))
      exact ⟨Nat.le_of_eq eq,fun h' => eq.trans (Nat.le_antisymm bound h'),fun _ => eq⟩

theorem split_mass (u : Operator) (t n : Nat) :
    mass n (leftPart u t) + mass n (rightPart u t) = mass n u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change mass n (leftPart u t) + pulse
      ((if mass n u < t then u.1 n else false) || (if mass n u < t then u.2 n else false)) +
      (mass n (rightPart u t) + pulse
      ((if mass n u < t then false else u.1 n) || (if mass n u < t then false else u.2 n))) =
      mass n u + pulse (channel u.1 u.2 n)
    split
    · change mass n (leftPart u t) + pulse (channel u.1 u.2 n) + mass n (rightPart u t) = _
      rw [Nat.add_assoc, Nat.add_comm (pulse _), ← Nat.add_assoc, ih]
    · change mass n (leftPart u t) + (mass n (rightPart u t) + pulse (channel u.1 u.2 n)) = _
      rw [← Nat.add_assoc, ih]

theorem cancel_prefix {a b c : Nat} (h : a+b ≤ a+c) : b ≤ c := by
  induction a with
  | zero => rw [Nat.zero_add,Nat.zero_add] at h; exact h
  | succ a ih =>
    rw [Nat.succ_add,Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

theorem both_parts {n t : Nat} {u : Operator} (small : mass n u ≤ t+t) :
    mass n (leftPart u t) ≤ t ∧ mass n (rightPart u t) ≤ t := by
  obtain ⟨lo,_,full⟩ := left_mass u t n
  refine ⟨lo,?_⟩
  cases Nat.lt_or_ge (mass n u) t with
  | inl h =>
    have le := Nat.le_add_left (mass n (rightPart u t)) (mass n (leftPart u t))
    rw [split_mass] at le
    exact Nat.le_trans le (Nat.le_of_lt h)
  | inr h =>
    rw [← split_mass u t n, full h] at small
    exact cancel_prefix small

theorem split_form (u v : Operator) (t n : Nat) :
    pairing n (plus (leftPart u t) (rightPart u t)) v = pairing n u v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change toggle (pairing n (plus (leftPart u t) (rightPart u t)) v)
      (cross
        (toggle (if mass n u < t then u.1 n else false) (if mass n u < t then false else u.1 n))
        (toggle (if mass n u < t then u.2 n else false) (if mass n u < t then false else u.2 n))
        (v.1 n) (v.2 n)) = _
    rw [ih]
    split
    · rw [toggle_absent,toggle_absent]
      rfl
    · rfl

end QldpcCongruentProof

namespace QldpcCongruentProof

theorem toggle_zero (x y : Bool) : toggle x y = false ↔ x = y := by
  cases x <;> cases y <;> constructor <;> intro h <;> cases h <;> rfl

theorem toggle_one (x y : Bool) : toggle x y = true ↔ x ≠ y := by
  constructor
  · intro h eq
    rw [eq, (toggle_zero y y).mpr rfl] at h
    exact Bool.noConfusion h
  · intro h
    cases e : toggle x y with
    | true => rfl
    | false => exact False.elim (h ((toggle_zero _ _).mp e))

theorem letter_triangle (x z p q : Bool) :
    pulse (toggle x p || toggle z q) ≤ pulse (x || z) + pulse (p || q) := by
  cases x <;> cases z <;> cases p <;> cases q <;> decide

theorem mass_triangle (n : Nat) (u v : Operator) :
    mass n (plus u v) ≤ mass n u + mass n v := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    change _ ≤ (mass n u + pulse (channel u.1 u.2 n)) + (mass n v + pulse (channel v.1 v.2 n))
    rw [Nat.add_assoc, ← Nat.add_assoc (pulse _), Nat.add_comm (pulse _) (mass _ _),
      Nat.add_assoc, ← Nat.add_assoc]
    exact Nat.add_le_add ih (letter_triangle (u.1 n) (u.2 n) (v.1 n) (v.2 n))

def agree (n : Nat) (C : Operator → Prop) (u v : Operator) : Prop :=
  ∀ c, C c → pairing n u c = pairing n v c

theorem agreement (n : Nat) (C : Operator → Prop) (u v : Operator) :
    agree n C u v ↔ quiet n C (plus u v) := by
  constructor
  · intro h c hc
    rw [sum_form]
    exact (toggle_zero _ _).mpr (h c hc)
  · intro h c hc
    have e := h c hc
    rw [sum_form] at e
    exact (toggle_zero _ _).mp e

/-- All short words with a common syndrome must have identical signs on the normalizer. -/
def halfBound (n t : Nat) (C : Operator → Prop) : Prop :=
  ∀ u v, mass n u ≤ t → mass n v ≤ t → agree n C u v → agree n (quiet n C) u v

theorem half_iff (n t : Nat) (C : Operator → Prop) :
    halfBound n t C ↔ margin n (t+t) C := by
  constructor
  · intro h
    apply (exclusion_iff _ _ _).mpr
    intro w hw
    obtain ⟨cw,z,cz,hz⟩ := hw
    cases Nat.lt_or_ge (t+t) (mass n w) with
    | inl large => exact large
    | inr small =>
      obtain ⟨l,r⟩ := both_parts small
      have c : quiet n C (plus (leftPart w t) (rightPart w t)) := by
        intro a ha
        rw [split_form]
        exact cw a ha
      have matchz := h _ _ l r ((agreement _ _ _ _).mpr c) z cz
      rw [← split_form w z t n, sum_form] at hz
      exact False.elim ((toggle_one _ _).mp hz matchz)
  · intro marginProof u v hu hv hc z cz
    have h := (exclusion_iff _ _ _).mp marginProof
    have p := (agreement _ _ _ _).mp hc
    cases eqn : pairing n (plus u v) z with
    | false =>
      rw [sum_form] at eqn
      exact (toggle_zero _ _).mp eqn
    | true =>
      have lb := h (plus u v) ⟨p,z,cz,eqn⟩
      have ub := Nat.le_trans (mass_triangle n u v) (Nat.add_le_add hu hv)
      exact False.elim (Nat.not_lt_of_ge ub lb)

end QldpcCongruentProof

namespace QldpcCongruentProof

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

theorem triple_degree {r k : Nat} {H : Nat → Operator}
    (rows : ∀ i, i < r → mass (r+k) (H i) ≤ 4)
    (columns : ∀ j, j < r+k → 3 ≤ degree r H j) :
    4*k ≤ r+k := by
  have up := bound_total (f:=fun i => total (entry H i) (r+k)) (g:=fun _ => 4)
    r (fun i hi => Nat.le_trans (Nat.le_of_eq (count_row _ _ _)) (rows i hi))
  have dn := bound_total (f:=fun _ => 3) (g:=degree r H) (r+k) columns
  rw [constant_total] at dn
  rw [constant_total,exchange (entry H)] at up
  have sum : 3*(r+k) ≤ 4*r := Nat.le_trans dn up
  have cut := Nat.add_le_add_right sum (4*k)
  rw [← distribute, show 4 = 3+1 from rfl, factors 3 1 (r+k), Nat.one_mul] at cut
  exact cancel_prefix cut

end QldpcCongruentProof

namespace QldpcCongruentProof

theorem swap (n : Nat) (u v : Operator) :
    pairing n u v = pairing n v u := form_swap _ _ _ _ _

theorem sum_right (u v w : Operator) (n : Nat) :
    pairing n u (plus v w) = toggle (pairing n u v) (pairing n u w) := by
  rw [swap, sum_form, swap n v u, swap n w u]

theorem dual_flip {n r : Nat} {H G : Nat → Operator} (h : dualFamily n r H G) :
    dualFamily n r G H := by
  intro i j hi hj
  rw [swap, h j i hj hi]
  cases Nat.decEq i j with
  | isTrue e => subst j; rfl
  | isFalse e => rw [ite_eq_right e,ite_eq_right (Ne.symm e)]

def adjust (n r : Nat) (H G : Nat → Operator) (w : Operator) : Operator :=
  plus w (combine G (fun i => pairing n w (H i)) r)

/-- Correct an arbitrary probe's syndrome by a right inverse. -/
theorem adjust_quiet {n r : Nat} {H G : Nat → Operator} (h : dualFamily n r H G)
    (w : Operator) (i : Nat) (hi : i < r) :
    pairing n (adjust n r H G w) (H i) = false := by
  unfold adjust
  rw [sum_form,read_row (dual_flip h) _ _ hi _ (Nat.le_refl _),ite_eq_left hi]
  exact (toggle_zero _ _).mpr rfl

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

theorem quiet_adjust {n r : Nat} {h : Nat → Raw} {G : Nat → Operator}
    (inv : dualFamily n r (read ∘ h) G) (v : Operator) :
    quiet n (family r h) (adjust n r (read ∘ h) G v) := by
  intro z hz
  obtain ⟨i,hi,e⟩ := hz
  subst z
  exact adjust_quiet inv _ i hi

theorem both_off (x y : Bool) (h : (x || y) = false) : x = false ∧ y = false := by
  cases x <;> cases y <;> cases h
  exact ⟨rfl,rfl⟩

/-- The orthogonal complement of the normalizer is exactly the row span.
    The reverse implication constructs the coefficients, using no choice. -/
theorem span_iff {n r : Nat} {h : Nat → Raw} {G : Nat → Operator}
    (inv : dualFamily n r (read ∘ h) G) (u : Operator) :
    generated n r (read ∘ h) u ↔ quiet n (quiet n (family r h)) u := by
  constructor
  · intro hu w hw
    exact generated_pair hu w (quiet_index hw)
  · intro hu
    refine ⟨fun i => pairing n u (G i), ?_⟩
    let x := adjust n r G (read ∘ h) u
    intro i hi
    have e := hu _ (quiet_adjust inv (needle x i))
    rw [transfer] at e
    have hit := inside n i x hi
    exact both_off (x.1 i) (x.2 i) (hit.symm.trans e)

theorem nonzero_at {n : Nat} {u : Operator} (absent : ¬ vanishes n u) :
    ∃ i, i < n ∧ channel u.1 u.2 i = true := by
  induction n with
  | zero =>
    exact False.elim (absent (fun i hi => False.elim (Nat.not_lt_zero i hi)))
  | succ n ih =>
    cases a : channel u.1 u.2 n with
    | true => exact ⟨n,Nat.lt_succ_self n,a⟩
    | false =>
      have old : ¬ vanishes n u := by
        intro v
        apply absent
        intro i hi
        cases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hi) with
        | inl e => subst i; exact both_off _ _ a
        | inr h => exact v i h
      obtain ⟨i,hi,on⟩ := ih old
      exact ⟨i,Nat.le.step hi,on⟩

theorem logical_iff {n r : Nat} {h : Nat → Raw} {G : Nat → Operator}
    (inv : dualFamily n r (read ∘ h) G) (u : Operator) :
    logical n (family r h) u ↔
      quiet n (family r h) u ∧ ¬ generated n r (read ∘ h) u := by
  constructor
  · rintro ⟨hu,v,hv,t⟩
    exact ⟨hu,fun e => Bool.noConfusion (t.symm.trans ((span_iff inv u).mp e v hv))⟩
  · rintro ⟨hu,ne⟩
    let x := adjust n r G (read ∘ h) u
    have nx : ¬ vanishes n x := fun z => ne ⟨fun i => pairing n u (G i),z⟩
    obtain ⟨i,hi,v⟩ := nonzero_at nx
    refine ⟨hu,_,quiet_adjust inv (needle x i),?_⟩
    rw [transfer]
    exact (inside n i x hi).trans v

end QldpcCongruentProof

namespace QldpcCongruentProof

def fragment (n : Nat) (a w : Operator) : Prop :=
  ∀ i, i < n →
    (a.1 i = false ∧ a.2 i = false) ∨ (a.1 i = w.1 i ∧ a.2 i = w.2 i)

theorem used_once (a b x z : Bool)
    (h : (a = false ∧ b = false) ∨ (a = x ∧ b = z)) :
    pulse (a || b) + pulse (toggle x a || toggle z b) = pulse (x || z) := by
  cases h with
  | inl v =>
    rw [v.1,v.2,toggle_absent,toggle_absent]
    exact Nat.zero_add _
  | inr v =>
    rw [v.1,v.2,(toggle_zero x x).mpr rfl,(toggle_zero z z).mpr rfl]
    rfl

theorem separate_mass {n : Nat} {a w : Operator} (h : fragment n a w) :
    mass n a + mass n (plus w a) = mass n w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let f := pulse (channel a.1 a.2 n)
    let g := pulse (channel (plus w a).1 (plus w a).2 n)
    have one : f+g = pulse (channel w.1 w.2 n) := used_once _ _ _ _ (h n (Nat.lt_succ_self _))
    change mass n a + f + (mass n (plus w a) + g) = mass n w + pulse (channel w.1 w.2 n)
    rw [Nat.add_assoc,← Nat.add_assoc f,Nat.add_comm f, Nat.add_assoc, ← Nat.add_assoc,
      ih (fun i hi => h i (Nat.le.step hi)),one]

def minimalQuiet (n : Nat) (C : Operator → Prop) (w : Operator) : Prop :=
  quiet n C w ∧ ∀ a, fragment n a w → 0 < mass n a → mass n a < mass n w → ¬ quiet n C a

def cleared (n b r : Nat) (h : Nat → Raw) : Prop :=
  ∀ w, mass n w ≤ b → minimalQuiet n (family r h) w → generated n r (read ∘ h) w

theorem proper_remainder {x y z : Nat} (h : x+y=z) (pos : 0 < x) : y < z := by
  rw [← h, Nat.add_comm x]
  exact (show y+1 ≤ y+x from Nat.add_le_add_left pos y)

/-- Every nonzero sign on a commuting word already occurs on a
    commuting word with no nonempty proper commuting fragment. -/
theorem clear_all {n b r : Nat} {h : Nat → Raw} (hc : cleared n b r h) :
    ∀ t, t ≤ b → ∀ w, mass n w ≤ t → quiet n (family r h) w →
      quiet n (quiet n (family r h)) w := by
  intro t
  induction t with
  | zero =>
    intro _ w mw cw z cz
    have minimal : minimalQuiet n (family r h) w :=
      ⟨cw,fun a _ _ lt => False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le lt mw))⟩
    exact generated_pair (hc w (Nat.le_trans mw (Nat.zero_le _)) minimal) z (quiet_index cz)
  | succ t ih =>
    intro ht w mw cw z cz
    cases ph : pairing n w z with
    | false => rfl
    | true =>
      have minimal : minimalQuiet n (family r h) w := by
        refine ⟨cw,?_⟩
        intro a frag pos lt ca
        have small := Nat.le_of_succ_le_succ (Nat.lt_of_lt_of_le lt mw)
        have cd : quiet n (family r h) (plus w a) :=
          (agreement _ _ _ _).mp (fun x hx => (cw x hx).trans (ca x hx).symm)
        have small' := Nat.le_of_succ_le_succ
          (Nat.lt_of_lt_of_le (proper_remainder (separate_mass frag) pos) mw)
        have prev := ih (Nat.le_of_succ_le ht)
        have d := prev _ small' cd z cz
        rw [sum_form, prev _ small ca z cz, toggle_absent,ph] at d
        exact Bool.noConfusion d
      have fail := generated_pair (hc w (Nat.le_trans mw ht) minimal) z (quiet_index cz)
      exact ph.symm.trans fail

theorem cleared_iff {n b r : Nat} {h : Nat → Raw} {G : Nat → Operator}
    (inv : dualFamily n r (read ∘ h) G) :
    cleared n b r h ↔ margin n b (family r h) := by
  constructor
  · intro hc
    apply (exclusion_iff _ _ _).mpr
    intro w hw
    obtain ⟨cw,z,cz,p⟩ := hw
    cases Nat.lt_or_ge b (mass n w) with
    | inl lt => exact lt
    | inr le =>
      have e := clear_all hc b (Nat.le_refl _) w le cw z cz
      exact Bool.noConfusion (p.symm.trans e)
  · intro hm w mw m
    apply (span_iff inv w).mpr
    intro z cz
    cases e : pairing n w z with
    | false => rfl
    | true =>
      have lb := (exclusion_iff _ _ _).mp hm w ⟨m.1,z,cz,e⟩
      exact False.elim (Nat.not_lt_of_ge mw lb)

end QldpcCongruentProof

namespace QldpcCongruentProof

theorem positive_scale {x y a : Nat} (ha : 0 < a) (lt : x < y) : a*x < a*y := by
  have upl := mono_scale a lt
  rw [Nat.mul_succ] at upl
  exact Nat.le_trans (Nat.add_le_add_left ha (a*x)) upl

theorem strip_scale {x y a : Nat} (lt : a*x < a*y) : x < y := by
  cases Nat.lt_or_ge x y with
  | inl h => exact h
  | inr h => exact False.elim (Nat.not_lt_of_ge (mono_scale _ h) lt)

theorem score_identity {n k m d : Nat} (sites : 4*n=m*(3*(d*d)+5))
    (rows : k=2*m) :
    8*n=3*(k*(d*d))+5*k := by
  rw [show 8 = 2*4 from rfl,← regroup,sites,regroup 2 m,← rows,distribute,
    regroup 3 k,Nat.mul_comm k 5]
  rw [regroup k 3,Nat.mul_comm k 3]

theorem score_window {n k d : Nat} (hk : 0 < k) (hd : 25 < d*d)
    (formula : 8*n=3*(k*(d*d))+5*k) :
    5*n < 2*(k*(d*d)) ∧ 3*(k*(d*d)) < 8*n := by
  let a := k*(d*d)
  have pay : 25*k < a := by
    rw [Nat.mul_comm]
    exact positive_scale hk hd
  have t : 8*(5*n) = 15*a+25*k := by
    rw [regroup,Nat.mul_comm 8 5,← regroup,formula,distribute,regroup,regroup 5 5]
  constructor
  · apply strip_scale (a:=8)
    rw [t,regroup 8 2]
    have big : 15*a+25*k < 15*a+a := Nat.add_le_add_left pay _
    rw [show 8*2=15+1 from rfl,Nat.succ_mul 15 a]
    exact big
  · rw [formula]
    have pos : 0 < 5*k := positive_scale (a:=5) (by decide) hk
    exact Nat.add_le_add_left pos _

theorem score_surface {n a : Nat} (h : 5*n < 2*a) :
    32*n < 23*a := by
  have le : 32*n ≤ 35*n := by
    rw [show 35=32+3 from rfl,factors]
    exact Nat.le_add_right _ _
  have lt := positive_scale (a:=7) (by decide) h
  rw [regroup,regroup] at lt
  have extra : 14*a ≤ 23*a := by
    rw [show 23=14+9 from rfl,factors]
    exact Nat.le_add_right _ _
  exact Nat.lt_of_le_of_lt le (Nat.lt_of_lt_of_le lt extra)

theorem score {n k m d : Nat} (sites : 4*n=m*(3*(d*d)+5))
    (rows : k=2*m) (hk : 0 < k) (hd : 25 < d*d) :
    8*n=3*(k*(d*d))+5*k ∧ 5*n < 2*(k*(d*d)) ∧
    32*n < 23*(k*(d*d)) ∧ 3*(k*(d*d)) < 8*n := by
  have eq := score_identity sites rows
  obtain ⟨lb,ub⟩ := score_window hk hd eq
  exact ⟨eq,lb,score_surface lb,ub⟩

end QldpcCongruentProof

namespace QldpcCongruentProof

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

end QldpcCongruentProof

namespace QldpcCongruentProof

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

theorem dimension_from_incidence {n r k : Nat} {H : Nat → Operator}
    (length : r+k=n) (rows : ∀ i, i < r → mass n (H i) ≤ 4)
    (columns : ∀ i, i < n → 3 ≤ degree r H i) :
    4*k ≤ n := by
  subst n
  exact triple_degree rows columns

/-- Equivalent finite tests of an odd distance, given a right inverse and
    a pair of commuting-with-checks, mutually anticommuting words. -/
theorem tests_iff {n r t : Nat} {h : Nat → Raw} {G : Nat → Operator} {u v : Raw}
    (hn : n < UInt64.size) (inv : dualFamily n r (read ∘ h) G)
    (hu : clean n r h u) (hv : clean n r h v) (hp : phaseWord n u v = 1)
    (hw : (sizeWord n u).toNat = t+t+1) :
    (exactAt n (t+t+1) (family r h) ↔ cleared n (t+t) r h) ∧
    (cleared n (t+t) r h ↔ halfBound n t (family r h)) ∧
    (halfBound n t (family r h) ↔ margin n (t+t) (family r h)) := by
  have left := (sealed_pair hn hu hv hp hw).2.2
  have mid := cleared_iff (b:=t+t) inv
  have right := half_iff n t (family r h)
  exact ⟨left.trans mid.symm,mid.trans right.symm,right⟩

/-- Soundness of the finite certificate. The matrix entries, positions,
    right inverse, witnesses and absence of short nontrivial leaves
    belong to the same instance. -/
theorem square_certificate {n r k t : Nat} {h : Nat → Raw} {G : Nat → Operator}
    {u v : Raw} {p : Map2}
    (hn : n < UInt64.size) (length : r+k = n)
    (square : ∀ i, i < r → clean n r h (h i))
    (inverse : dualFamily n r (read ∘ h) G)
    (rows : lightRows n r h) (columns : ∀ i, i < n → 3 ≤ degree r (read ∘ h) i)
    (range : fits n p) (coords : packed n r h p 1000000 16000000)
    (hu : clean n r h u) (hv : clean n r h v) (hp : phaseWord n u v = 1)
    (hw : (sizeWord n u).toNat = t+t+1) (lower : cleared n (t+t) r h) :
    commutes n (family r h) ∧ independentRows n r (read ∘ h) ∧
    (∀ i, i < r → mass n ((read ∘ h) i) ≤ 4) ∧ 4*k ≤ n ∧
    geometry n r h p 1000000 16000000 ∧ geometry n r h p 1000000 49000000 ∧
    read u ≠ read v ∧ logical n (family r h) (read v) ∧
    ¬ generated n r (read ∘ h) (read u) ∧ mass n (read u) = t+t+1 ∧
    halfBound n t (family r h) ∧ exactAt n (t+t+1) (family r h) := by
  obtain ⟨sym,rk⟩ := matrix_truth square inverse
  have light := (light_reads hn).mp rows
  obtain ⟨plane,layers⟩ := two_radii range coords
  obtain ⟨ne,lv,ex⟩ := sealed_pair hn hu hv hp hw
  have anti : pairing n (read u) (read v) = true := by
    rw [← phase_reads,hp]
    rfl
  have logicalU : logical n (family r h) (read u) :=
    ⟨clean_reads hu,read v,clean_reads hv,anti⟩
  have nontrivial := ((logical_iff inverse _).mp logicalU).2
  have m := (cleared_iff inverse).mp lower
  exact ⟨sym,rk,light,dimension_from_incidence length light columns,plane,layers,ne,lv,
    nontrivial,(word_sum _ _ hn).1.symm.trans hw,(half_iff _ _ _).mpr m,ex.mpr m⟩

end QldpcCongruentProof

namespace QldpcCongruentProof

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

end QldpcCongruentProof

namespace QldpcCongruentProof

/-- A fixed fragment is removed before counting the remaining support.
    Only sites outside that fragment consume capacity. -/
def limited (n m c : Nat) (D : Nat → Operator) (f : Operator) (w : Nat → Nat) : Prop :=
  ∀ i, i < n → channel f.1 f.2 i = false →
    ∀ x, total (fun j => w j * clash x (D j) i) m ≤ load c x i

theorem done_site {n : Nat} {f u : Operator} (hf : fragment n f u)
    {i : Nat} (hi : i < n) (onSite : channel f.1 f.2 i = true) :
    (plus u f).1 i = false ∧ (plus u f).2 i = false := by
  cases hf i hi with
  | inl off =>
    unfold channel at onSite
    rw [off.1,off.2] at onSite
    exact False.elim (Bool.noConfusion onSite)
  | inr on =>
    exact ⟨(toggle_zero _ _).mpr on.1.symm,(toggle_zero _ _).mpr on.2.symm⟩

theorem no_cost {i : Nat} {u : Operator} (off : u.1 i = false ∧ u.2 i = false)
    (v : Operator) : clash u v i = 0 := by
  unfold clash
  rw [off.1,off.2]
  rfl

theorem remaining_limit {n m c : Nat} {f u : Operator} {D : Nat → Operator}
    {w : Nat → Nat} (cap : limited n m c D f w) (hf : fragment n f u) :
    ∀ i, i < n → total (fun j => w j * clash (plus u f) (D j) i) m ≤
      load c (plus u f) i := by
  intro i hi
  cases used : channel f.1 f.2 i with
  | false => exact cap i hi used _
  | true =>
    have off := done_site hf hi used
    have z := total_same (f:=fun j => w j * clash (plus u f) (D j) i)
      (g:=fun _ => 0) m (fun j _ => by rw [no_cost off,Nat.mul_zero])
    rw [z,constant_total,Nat.zero_mul]
    exact Nat.zero_le _

theorem weighted_total {n m c : Nat} {D : Nat → Operator} {w : Nat → Nat}
    {x : Operator} (hit : ∀ j, j < m → pairing n x (D j) = true)
    (sites : ∀ i, i < n → total (fun j => w j * clash x (D j) i) m ≤ load c x i) :
    total w m ≤ c * mass n x := by
  have one : ∀ j, j < m → w j ≤ total (fun i => w j * clash x (D j) i) n := by
    intro j hj
    have h := mono_scale (w j) (pairing_bound n x (D j))
    rw [hit j hj, show pulse true = 1 from rfl, Nat.mul_one] at h
    rw [total_scale]
    exact h
  have t := bound_total (f:=w) (g:=fun j => total (fun i => w j * clash x (D j) i) n)
    m one
  rw [exchange (fun j i => w j * clash x (D j) i) m n] at t
  rw [← load_total]
  exact Nat.le_trans t (bound_total n sites)

def oddProbe (n r s : Nat) (H L : Nat → Operator) (e : Nat → Bool)
    (f v : Operator) : Prop :=
  ∃ a, labelled n r s H L v a ∧ toggle (parity a e s) (pairing n f v) = true

def paid (n b r s : Nat) (H L : Nat → Operator) (e : Nat → Bool)
    (f : Operator) : Prop :=
  ∃ m c, ∃ D : Nat → Operator, ∃ w : Nat → Nat,
    limited n m c D f w ∧
    (∀ i, i < m → oddProbe n r s H L e f (D i)) ∧ c*b < c*mass n f + total w m

theorem residual_odd {n r s : Nat} {H L : Nat → Operator} {u f v : Operator}
    {e : Nat → Bool} (cleanRows : ∀ i, i < r → pairing n u (H i) = false)
    (hr : reads n s L u e) (oc : oddProbe n r s H L e f v) :
    pairing n (plus u f) v = true := by
  obtain ⟨a,lab,hit⟩ := oc
  rw [sum_form,read_label cleanRows hr lab]
  exact hit

theorem enough {n b r s : Nat} {H L : Nat → Operator} {u f : Operator}
    {e : Nat → Bool} (cleanRows : ∀ i, i < r → pairing n u (H i) = false)
    (hr : reads n s L u e) (hf : fragment n f u) (ok : paid n b r s H L e f) :
    b < mass n u := by
  obtain ⟨m,c,D,w,cap,odd,gap⟩ := ok
  have all := weighted_total (fun j hj => residual_odd cleanRows hr (odd j hj))
    (remaining_limit cap hf)
  apply strip_scale (a:=c)
  have support := separate_mass hf
  have cost := Nat.lt_of_lt_of_le gap (Nat.add_le_add_left all (c*mass n f))
  rw [← distribute,support] at cost
  exact cost

end QldpcCongruentProof

namespace QldpcCongruentProof

def setSite (f : Operator) (i : Nat) (x z : Bool) : Operator :=
  (fun j => if j = i then x else f.1 j,fun j => if j = i then z else f.2 j)

theorem edited_fragment {n i : Nat} {f u : Operator} (hf : fragment n f u) :
    fragment n (setSite f i (u.1 i) (u.2 i)) u := by
  intro j hj
  cases Nat.decEq j i with
  | isTrue eq =>
    subst i
    apply Or.inr
    change (if j = j then u.1 j else f.1 j) = u.1 j ∧ (if j = j then u.2 j else f.2 j) = u.2 j
    exact ⟨ite_eq_left rfl,ite_eq_left rfl⟩
  | isFalse ne =>
    unfold setSite
    change ((if j = i then u.1 i else f.1 j) = false ∧
            (if j = i then u.2 i else f.2 j) = false) ∨
           ((if j = i then u.1 i else f.1 j) = u.1 j ∧
            (if j = i then u.2 i else f.2 j) = u.2 j)
    rw [ite_eq_right ne,ite_eq_right ne]
    exact hf _ hj

theorem has_site {n : Nat} {u v : Operator} (h : pairing n u v = true) :
    ∃ i, i < n ∧ cross (u.1 i) (u.2 i) (v.1 i) (v.2 i) = true := by
  induction n with
  | zero => exact False.elim (Bool.noConfusion (show false = true from h))
  | succ n ih =>
    cases e : cross (u.1 n) (u.2 n) (v.1 n) (v.2 n) with
    | true => exact ⟨n,Nat.lt_succ_self n,e⟩
    | false =>
      change toggle (pairing n u v) (cross _ _ _ _) = true at h
      rw [e,toggle_absent] at h
      obtain ⟨i,hi,t⟩ := ih h
      exact ⟨i,Nat.le.step hi,t⟩

theorem free_site {n : Nat} {u f v : Operator} (hf : fragment n f u)
    (h : pairing n (plus u f) v = true) :
    ∃ i, i < n ∧ channel f.1 f.2 i = false ∧ cross (u.1 i) (u.2 i) (v.1 i) (v.2 i) = true := by
  obtain ⟨i,hi,t⟩ := has_site h
  cases a : channel f.1 f.2 i with
  | true =>
    have off := done_site hf hi a
    rw [off.1,off.2] at t
    exact False.elim (Bool.noConfusion (show false = true from t))
  | false =>
    obtain ⟨x,z⟩ := both_off _ _ a
    change cross (toggle (u.1 i) (f.1 i)) (toggle (u.2 i) (f.2 i)) _ _ = true at t
    rw [x,z,toggle_absent,toggle_absent] at t
    exact ⟨i,hi,a,t⟩

/-- At each internal node every possible hit of one odd probe is covered.
    A leaf only needs a finite list with integer charges. -/
def branches (n b r s : Nat) (H L : Nat → Operator) (e : Nat → Bool) :
    Nat → Operator → Prop
  | 0,f => paid n b r s H L e f
  | t+1,f => paid n b r s H L e f ∨
      ∃ v, oddProbe n r s H L e f v ∧
        ∀ i, i < n → channel f.1 f.2 i = false →
          ∀ x z, cross x z (v.1 i) (v.2 i) = true →
            branches n b r s H L e t (setSite f i x z)

theorem branch_bound {n b r s : Nat} {H L : Nat → Operator} {u : Operator}
    {e : Nat → Bool} (cleanRows : ∀ i, i < r → pairing n u (H i) = false)
    (hr : reads n s L u e) (t : Nat) :
    ∀ f, fragment n f u → branches n b r s H L e t f → b < mass n u := by
  induction t with
  | zero => exact fun _ hf p => enough cleanRows hr hf p
  | succ t ih =>
    intro f hf p
    cases p with
    | inl charge => exact enough cleanRows hr hf charge
    | inr ext =>
      obtain ⟨v,good,step⟩ := ext
      obtain ⟨i,hi,free,hit⟩ := free_site hf (residual_odd cleanRows hr good)
      exact ih _ (edited_fragment hf) (step i hi free _ _ hit)

def allSigns (n b r s : Nat) (H L : Nat → Operator) : Prop :=
  ∀ e : Nat → Bool, (¬ ∀ i, i < s → e i = false) →
    ∃ t, branches n b r s H L e t empty

theorem packing_distance {n b r s : Nat} {h : Nat → Raw} {G L : Nat → Operator}
    (span : spansProbes n r s (read ∘ h) G L) (all : allSigns n b r s (read ∘ h) L) :
    ∀ u, logical n (family r h) u → b < mass n u := by
  intro u hu
  let e := fun i => pairing n u (L i)
  have nonzero : ¬ ∀ i, i < s → e i = false := read_nonzero span hu
  obtain ⟨t,pack⟩ := all e nonzero
  have hr : reads n s L u e := fun _ _ => rfl
  exact branch_bound (quiet_index hu.1) hr t empty (fun _ _ => Or.inl ⟨rfl,rfl⟩) pack

end QldpcCongruentProof

namespace QldpcCongruentProof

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

end QldpcCongruentProof

namespace QldpcCongruentProof

abbrev Letter := Bool × Bool

def localValue (u : Operator) (i : Nat) : Letter := (u.1 i,u.2 i)

def absent : Letter := (false,false)

def supported (n : Nat) (u w : Operator) : Prop :=
  ∀ j, j < n → localValue w j = absent → localValue u j = absent

def forced (n : Nat) (C : Operator → Prop) (i : Nat) (w : Operator) : Prop :=
  C w ∧ localValue w i ≠ absent ∧
  ∀ u, quiet n C u → supported n u w → localValue u i ≠ absent →
    localValue u i = localValue w i

/-- A necessary condition for a CSS description in local coordinates.
    At each nonzero position one of the two projections must be nonzero.
    Either projection commutes with the checks and has no new sites. -/
def twoAxes (n : Nat) (C : Operator → Prop) : Prop :=
  ∀ i, i < n → ∃ a b : Letter, ∀ w, C w → localValue w i ≠ absent →
    ∃ u, quiet n C u ∧ supported n u w ∧ localValue u i ≠ absent ∧
      (localValue u i = a ∨ localValue u i = b)

def threeAt (n : Nat) (C : Operator → Prop) : Prop :=
  ∃ i, i < n ∧ ∃ x y z,
    forced n C i x ∧ forced n C i y ∧ forced n C i z ∧
    localValue x i ≠ localValue y i ∧ localValue x i ≠ localValue z i ∧
    localValue y i ≠ localValue z i

theorem three_distinct {A : Type} {a b x y z : A}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : x = a ∨ x = b) (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
    False := by
  have third : ∀ c, x = c → y = c → False := fun _ p q => xy (p.trans q.symm)
  cases hx with
  | inl p =>
    cases hy with
    | inl q => exact third _ p q
    | inr q =>
      cases hz with
      | inl r => exact xz (p.trans r.symm)
      | inr r => exact yz (q.trans r.symm)
  | inr p =>
    cases hy with
    | inr q => exact third _ p q
    | inl q =>
      cases hz with
      | inr r => exact xz (p.trans r.symm)
      | inl r => exact yz (q.trans r.symm)

theorem no_frame {n : Nat} {C : Operator → Prop} (localTest : threeAt n C) :
    ¬ twoAxes n C := by
  intro frame
  obtain ⟨i,hi,x,y,z,hx,hy,hz,xy,xz,yz⟩ := localTest
  obtain ⟨a,b,test⟩ := frame i hi
  have only : ∀ w, forced n C i w → localValue w i = a ∨ localValue w i = b := by
    intro w f
    obtain ⟨u,hu,inc,on,axis⟩ := test w f.1 f.2.1
    rw [f.2.2 u hu inc on] at axis
    exact axis
  exact three_distinct xy xz yz (only _ hx) (only _ hy) (only _ hz)

end QldpcCongruentProof

namespace QldpcCongruentProof

/-- Select the least occupied site without an infinite search. -/
theorem first_hit (f : Nat → Bool) (n : Nat) :
    (∀ i, i < n → f i = false) ∨
    ∃ i, i < n ∧ f i = true ∧ ∀ j, j < i → f j = false := by
  induction n with
  | zero =>
    exact Or.inl (fun i hi => False.elim (Nat.not_lt_zero i hi))
  | succ n ih =>
    cases ih with
    | inr witness =>
      obtain ⟨i,hi,t,prev⟩ := witness
      exact Or.inr ⟨i,Nat.le.step hi,t,prev⟩
    | inl off =>
      cases t : f n with
      | true => exact Or.inr ⟨n,Nat.lt_succ_self n,t,off⟩
      | false =>
        left
        intro i hi
        cases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hi) with
        | inl e => subst i; exact t
        | inr lt => exact off i lt

theorem positive_mass {n : Nat} {u v : Operator} (h : pairing n u v = true) :
    0 < mass n u := by
  induction n with
  | zero => exact False.elim (Bool.noConfusion (show false = true from h))
  | succ n ih =>
    change mass n u + pulse (channel u.1 u.2 n) > 0
    cases t : channel u.1 u.2 n with
    | true => exact Nat.succ_pos _
    | false =>
      obtain ⟨x,z⟩ := both_off _ _ t
      change toggle (pairing n u v) (cross _ _ _ _) = true at h
      rw [x,z] at h
      exact ih ((toggle_absent _).symm.trans h)

abbrev Mask := Nat → Bool → Bool → Prop
abbrev Touch := Nat → Bool → Bool → Bool

def allow (n : Nat) (f u : Operator) (a : Mask) : Prop :=
  ∀ i, i < n → channel f.1 f.2 i = false → a i (u.1 i) (u.2 i)

def narrow (a : Mask) (p : Touch) (i : Nat) : Mask :=
  fun j x z => a j x z ∧ (j < i → p j x z = false)

def available (f u : Operator) (p : Touch) (i : Nat) : Bool :=
  if channel f.1 f.2 i then false else p i (u.1 i) (u.2 i)

theorem least_allowed {n : Nat} {f u : Operator} {a : Mask} {p : Touch}
    (keep : allow n f u a)
    (existsHit : ∃ i, i < n ∧ channel f.1 f.2 i = false ∧ p i (u.1 i) (u.2 i) = true) :
    ∃ i, i < n ∧ channel f.1 f.2 i = false ∧ a i (u.1 i) (u.2 i) ∧
      p i (u.1 i) (u.2 i) = true ∧
      allow n (setSite f i (u.1 i) (u.2 i)) u (narrow a p i) := by
  cases first_hit (available f u p) n with
  | inl none =>
    obtain ⟨i,hi,free,t⟩ := existsHit
    have e := none i hi
    unfold available at e
    rw [free] at e
    exact False.elim (Bool.noConfusion (t.symm.trans e))
  | inr some =>
    obtain ⟨i,hi,t,prev⟩ := some
    unfold available at t
    cases free : channel f.1 f.2 i with
    | true =>
      rw [free] at t
      exact False.elim (Bool.noConfusion (show false = true from t))
    | false =>
      rw [free] at t
      refine ⟨i,hi,free,keep i hi free,t,?_⟩
      intro j hj vacant
      cases Nat.decEq j i with
      | isTrue eq =>
        subst j
        exact ⟨keep i hi free,fun lt => False.elim (Nat.lt_irrefl i lt)⟩
      | isFalse ne =>
        change ((if j = i then u.1 i else f.1 j) || (if j = i then u.2 i else f.2 j)) = false at vacant
        rw [ite_eq_right ne,ite_eq_right ne] at vacant
        refine ⟨keep j hj vacant,?_⟩
        intro lt
        have h := prev j lt
        unfold available channel at h
        rw [vacant] at h
        exact h

end QldpcCongruentProof

namespace QldpcCongruentProof

theorem pending {n r b c : Nat} {h : Nat → Raw} {f u : Operator}
    (cap : capacity c n r (read ∘ h)) (hu : quiet n (family r h) u)
    (hf : fragment n f u) (small : mass n u ≤ b) :
    c * mass n f + detected n r (read ∘ h) f ≤ c * b := by
  have eq : detected n r (read ∘ h) (plus u f) = detected n r (read ∘ h) f := by
    apply total_same
    intro i hi
    rw [sum_form,quiet_index hu i hi]
    rfl
  have done := detector_bound cap (plus u f)
  rw [eq] at done
  have t := Nat.add_le_add_left done (c*mass n f)
  rw [← distribute,separate_mass hf] at t
  exact Nat.le_trans t (mono_scale _ small)

/-- A node may stop when its remaining weight budget cannot pay for
    every pending syndrome, or when a positive commuting fragment has
    already reduced to the check span. -/
def closedNode (n r b c : Nat) (h : Nat → Raw) (f : Operator) : Prop :=
  b < mass n f ∨
  c*b < c*mass n f + detected n r (read ∘ h) f ∨
  (0 < mass n f ∧ quiet n (family r h) f ∧ generated n r (read ∘ h) f)

theorem stopped {n r b c : Nat} {h : Nat → Raw} {f u v : Operator}
    (cap : capacity c n r (read ∘ h)) (hu : minimalQuiet n (family r h) u)
    (hv : quiet n (family r h) v) (pair : pairing n u v = true)
    (hf : fragment n f u) (small : mass n u ≤ b) (stop : closedNode n r b c h f) :
    False := by
  cases stop with
  | inl large =>
    have le := Nat.le_add_right (mass n f) (mass n (plus u f))
    rw [separate_mass hf] at le
    exact Nat.not_lt_of_ge (Nat.le_trans le small) large
  | inr rest =>
    cases rest with
    | inl many => exact Nat.not_lt_of_ge (pending cap hu.1 hf small) many
    | inr z =>
      obtain ⟨pos,cleanRows,gen⟩ := z
      have flip : pairing n (plus u f) v = true := by
        rw [sum_form,generated_pair gen v (quiet_index hv),toggle_absent,pair]
      have split := separate_mass hf
      rw [Nat.add_comm] at split
      exact hu.2 f hf pos (proper_remainder split (positive_mass flip)) cleanRows

def rootTouch : Touch := fun _ x z => x || z

def rowTouch (v : Operator) : Touch := fun i x z => cross x z (v.1 i) (v.2 i)

def nextTest (n : Nat) (C : Operator → Prop) (f : Operator) (p : Touch) : Prop :=
  (vanishes n f ∧ p = rootTouch) ∨ ∃ w, C w ∧ pairing n f w = true ∧ p = rowTouch w

theorem test_hits {n : Nat} {C : Operator → Prop} {u f v : Operator} {p : Touch}
    (hu : quiet n C u) (pair : pairing n u v = true)
    (hf : fragment n f u) (choose : nextTest n C f p) :
    ∃ i, i < n ∧ channel f.1 f.2 i = false ∧ p i (u.1 i) (u.2 i) = true := by
  cases choose with
  | inl first =>
    obtain ⟨zero,eq⟩ := first
    subst p
    have ne : ¬ vanishes n u :=
      fun off => Bool.noConfusion (pair.symm.trans (form_absent v off))
    obtain ⟨i,hi,on⟩ := nonzero_at ne
    obtain ⟨x,z⟩ := zero i hi
    refine ⟨i,hi,?_,on⟩
    unfold channel
    rw [x,z]
    rfl
  | inr later =>
    obtain ⟨w,hw,odd,eq⟩ := later
    subst p
    have flip : pairing n (plus u f) w = true := by
      rw [sum_form,hu w hw,odd]
      rfl
    exact free_site hf flip

end QldpcCongruentProof

namespace QldpcCongruentProof

/-- A finite certificate tree. The first step visits any occupied site.
    Later steps can choose any unsatisfied row. The next mask excludes
    every earlier possible hit of that same row. -/
def searchTree (n r b c : Nat) (h : Nat → Raw) : Nat → Operator → Mask → Prop
  | 0,f,_ => closedNode n r b c h f
  | t+1,f,a => closedNode n r b c h f ∨
    ∃ p, nextTest n (family r h) f p ∧
      ∀ i, i < n → channel f.1 f.2 i = false →
        ∀ x z, a i x z → p i x z = true →
          searchTree n r b c h t (setSite f i x z) (narrow a p i)

theorem search_excludes {n r b c : Nat} {h : Nat → Raw} {u v : Operator}
    (cap : capacity c n r (read ∘ h)) (hu : minimalQuiet n (family r h) u)
    (hv : quiet n (family r h) v) (pair : pairing n u v = true) (small : mass n u ≤ b)
    (t : Nat) : ∀ f a, fragment n f u → allow n f u a → ¬ searchTree n r b c h t f a := by
  induction t with
  | zero =>
    intro f _ hf _ leaf
    exact stopped cap hu hv pair hf small leaf
  | succ t ih =>
    intro f a hf keep node
    cases node with
    | inl leaf => exact stopped cap hu hv pair hf small leaf
    | inr step =>
      obtain ⟨p,choice,children⟩ := step
      obtain ⟨i,hi,free,accept,hit,next⟩ :=
        least_allowed keep (test_hits hu.1 pair hf choice)
      exact ih _ _ (edited_fragment hf) next (children i hi free _ _ accept hit)

def completeSearch (n b r : Nat) (h : Nat → Raw) : Prop :=
  ∃ c t, capacity c n r (read ∘ h) ∧
    searchTree n r b c h t empty (fun _ _ _ => True)

theorem search_cleared {n b r : Nat} {h : Nat → Raw} {G : Nat → Operator}
    (inv : dualFamily n r (read ∘ h) G) (tree : completeSearch n b r h) :
    cleared n b r h := by
  obtain ⟨c,t,cap,start⟩ := tree
  intro u small hu
  apply (span_iff inv u).mpr
  intro v hv
  cases pair : pairing n u v with
  | false => rfl
  | true =>
    have frag : fragment n empty u := fun _ _ => Or.inl ⟨rfl,rfl⟩
    exact False.elim (search_excludes cap hu hv pair small t _ _ frag
      (fun _ _ _ => True.intro) start)

def exclusionProof (n b r : Nat) (h : Nat → Raw) (G : Nat → Operator) : Prop :=
  completeSearch n b r h ∨
    ∃ s L, spansProbes n r s (read ∘ h) G L ∧ allSigns n b r s (read ∘ h) L

theorem certificate_lower {n b r : Nat} {h : Nat → Raw} {G : Nat → Operator}
    (inv : dualFamily n r (read ∘ h) G) (ok : exclusionProof n b r h G) :
    cleared n b r h := by
  cases ok with
  | inl tree => exact search_cleared inv tree
  | inr pack =>
    obtain ⟨s,L,span,signs⟩ := pack
    exact (cleared_iff inv).mpr ((exclusion_iff _ _ _).mpr (packing_distance span signs))

end QldpcCongruentProof

namespace QldpcCongruentProof

/-- Each vector of natural numbers starts with the X and Z bit planes
    of two physical words. Each subsequent pair of entries packs sixteen
    rows and sixteen points, in increasing order starting at the low bit. -/
def segment (data : List Nat) (i : Nat) : Nat :=
  match data with
  | [] => 0
  | x :: tail =>
    match i with
    | 0 => x
    | j+1 => segment tail j

def field (a offset width : Nat) : Nat := a / 2^offset % 2^width

def plane (x : Nat) (i : Nat) : UInt64 :=
  UInt64.ofNat (field x i 1)

def physical (data : List Nat) (i : Nat) : Raw :=
  (plane (segment data (2*i)),plane (segment data (2*i+1)))

def pointMap (data : List Nat) (i : Nat) : UInt64 × UInt64 :=
  let v := segment data (5+2*(i/16))
  let p := 32*(i%16)
  (UInt64.ofNat (field v p 16),UInt64.ofNat (field v (p+16) 16))

def termRead (a e i : Nat) : UInt64 :=
  if a/4 = i then plane a e else 0

def rowPart (v e i : Nat) : UInt64 :=
  termRead (field v 0 11) e i + termRead (field v 11 11) e i +
  termRead (field v 22 11) e i + termRead (field v 33 11) e i

def checkMap (data : List Nat) (i : Nat) : Raw :=
  let v := field (segment data (4+2*(i/16))) (44*(i%16)) 44
  (rowPart v 0,rowPart v 1)

/-- The finite obligations discharged separately by the arithmetic
    verifiers. Every obligation uses the specified data vector. -/
def premises (n r t : Nat) (data : List Nat) : Prop :=
  let h := checkMap data
  let p := pointMap data
  let u := physical data 0
  let v := physical data 1
  (∀ i, i < r → clean n r h (h i)) ∧
  lightRows n r h ∧ (∀ i, i < n → 3 ≤ degree r (read ∘ h) i) ∧
  fits n p ∧ packed n r h p 1000000 16000000 ∧
  clean n r h u ∧ clean n r h v ∧ phaseWord n u v = 1 ∧
  (sizeWord n u).toNat = t+t+1 ∧ threeAt n (family r h) ∧
  ∃ G, dualFamily n r (read ∘ h) G ∧ exclusionProof n (t+t) r h G

def conclusion (n r k d : Nat) (data : List Nat) : Prop :=
  let h := checkMap data
  let p := pointMap data
  let u := physical data 0
  let v := physical data 1
  r+k=n ∧ commutes n (family r h) ∧ independentRows n r (read ∘ h) ∧
  (∀ i, i < r → mass n ((read ∘ h) i) ≤ 4) ∧ 4*k ≤ n ∧
  geometry n r h p 1000000 16000000 ∧ geometry n r h p 1000000 49000000 ∧
  ¬ twoAxes n (family r h) ∧ read u ≠ read v ∧ logical n (family r h) (read v) ∧
  logical n (family r h) (read u) ∧ ¬ generated n r (read ∘ h) (read u) ∧
  mass n (read u) = d ∧ exactAt n d (family r h)

def metrics (n k d : Nat) : Prop :=
  8*n=3*(k*(d*d))+5*k ∧ 5*n < 2*(k*(d*d)) ∧
    32*n < 23*(k*(d*d)) ∧ 3*(k*(d*d)) < 8*n

theorem read_instance {n r k m d t : Nat} (data : List Nat)
    (hn : n < UInt64.size) (len : r+k = n)
    (sites : 4*n=m*(3*(d*d)+5)) (rows : k=2*m)
    (hk : 0 < k) (hd : 25 < d*d) (odd : d=t+t+1) :
    metrics n k d ∧ (premises n r t data → conclusion n r k d data) := by
  refine ⟨score sites rows hk hd,?_⟩
  subst d
  intro valid
  unfold premises at valid
  obtain ⟨sq,light,cols,size,place,hu,hv,sign,wt,localTest,G,inv,lower⟩ := valid
  obtain ⟨sym,rk,weights,rate,singleLayer,doubleLayer,ne,lv,gen,actual,_,exactDistance⟩ :=
    square_certificate hn len sq inv light cols size place hu hv sign wt
      (certificate_lower inv lower)
  have lu := (logical_iff inv _).mpr ⟨clean_reads hu,gen⟩
  exact ⟨len,sym,rk,weights,rate,singleLayer,doubleLayer,no_frame localTest,ne,lv,lu,gen,actual,exactDistance⟩

end QldpcCongruentProof

namespace QldpcCongruentProof

/-- This score is computed at the actual minimum. It does not merely
    lower-bound the weight of the input witness. -/
def attained (n r k d : Nat) (data : List Nat) : Prop :=
  conclusion n r k d data ∧
  ∀ distance, exactAt n distance (family r (checkMap data)) →
    distance = d ∧ metrics n k distance

theorem unique_minimum {C : Operator → Prop} {n a b : Nat}
    (first : exactAt n a C) (second : exactAt n b C) : a = b := by
  obtain ⟨⟨u,hu,ua⟩,lo⟩ := first
  obtain ⟨⟨v,hv,vb⟩,hi⟩ := second
  exact Nat.le_antisymm (Nat.le_trans (lo _ hv) (Nat.le_of_eq vb))
    (Nat.le_trans (hi _ hu) (Nat.le_of_eq ua))

theorem attained_by {n r k m d t : Nat} (data : List Nat)
    (hn : n < UInt64.size) (len : r+k = n)
    (sites : 4*n=m*(3*(d*d)+5)) (rows : k=2*m)
    (hk : 0 < k) (hd : 25 < d*d) (odd : d=t+t+1) :
    premises n r t data → attained n r k d data := by
  intro valid
  obtain ⟨number,checked⟩ := read_instance data hn len sites rows hk hd odd
  have details := checked valid
  refine ⟨details,?_⟩
  intro dist hd
  unfold conclusion at details
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,exactDistance⟩ := details
  have identifies := unique_minimum hd exactDistance
  subst dist
  exact ⟨rfl,number⟩

/-- For every positive dimension in the square family, the comparison
    to five halves is equivalent to a condition on the true distance. -/
theorem threshold {n k d : Nat} (hk : 0 < k)
    (formula : 8*n=3*(k*(d*d))+5*k) :
    5*n < 2*(k*(d*d)) ↔ 25 < d*d := by
  constructor
  · intro exceeds
    let a := k*(d*d)
    have t : 8*(5*n) = 15*a+25*k := by
      rw [regroup,Nat.mul_comm 8 5,← regroup,formula,distribute,regroup,regroup 5 5]
    have big := positive_scale (a:=8) (by decide) exceeds
    rw [t,regroup 8 2,show 8*2=15+1 from rfl,Nat.succ_mul 15 a] at big
    have pay : 25*k < a := cancel_prefix (a:=15*a) (b:=25*k+1) (c:=a) big
    rw [Nat.mul_comm] at pay
    exact strip_scale pay
  · intro hd
    exact (score_window hk hd formula).1

end QldpcCongruentProof

namespace QldpcCongruentProof

theorem code_38_2_7 :
    let data : List Nat :=
      [0x800202009,
       0x44,
       0x78,
       0x86,
       0xe41b83085e1142143c87610c2043a8721041f43886d12a2244300112c244428821242344087e12c0480700212a2480680a122238048070fc1b80d01611c1f40f01911a0840e8051141682b0021121e82a8520f21a42884d,
       0x14a2055c11ec0cb21092105e131313600f38140915c80c081222025a0e4703020cec06ae0b910a5a0a370e060f6c09b1091107580a6b03ac0bc5000003dc0bae,
       0x9a1241902e0941141682a08c104148260840f41282107c0e41101e0740d40e81a06c0c80c8150d41942704a0cc184248460c4174228420bc1682083e0b21541e83a0ac1441c8360a41381a8310f41d4358660ec1c432862,
       0x53608020782155d03a616070501125b07b60b040c831b620a02185f08dd11b20e120d5c10c606050cb711080b5d14b30dde17b611b9170c146d0fb413470907,
       0x620b40b01205c0a40880d0540940700904c08805006,
       0x15b08ab02b504ff06910455065c0eb002800f5900000c57]
    premises 38 36 3 data → attained 38 36 2 7 data := by
  intro data
  exact attained_by (m:=1) data (by decide) rfl rfl rfl (by decide) (by decide) rfl

theorem code_62_2_9 :
    let data : List Nat :=
      [0x1004000017,
       0x2020a,
       0x6f4,
       0x108,
       0x1ea394710011ec3c4708de1e43b46e8da1dc3a46c8d61ec058090021ea3c80880e1e23b80680a1da3a8048071842b80f01a1ac3041101d1d4354130211d20a4128051cc258490021ca3484888e1a22f84688a17a2a444885,
       0xa01095906c80b930434159d0487198504d91d6e08651f1b0b9e1ce00ed61aa40e8416bc0dde0eec0aa6112711bc1480120f18680f291e8d0bf020c914a10e5c,
       0x12a2443886e1242343686a11c224348661142183286117c2e4558a61742d4528a216c2c45089e1642b84e89a1a43345e8ba19c3245c8b61943145a8b218c304588ad1cc384688ce1c4374668ca1bc364648c61b4354628c2,
       0x3b9092003900dce03e211b607c0174a076e13620a530d4006f306e803d80484005e0b2600000f7100a813f000fb17d808121b320b4b18f70af9150f071b0f7a,
       0x8c1041081e0840f80e81910a2043105e1041f42e85a0fc1e42c8560f41d42a8520ec1c42884e0e41b42684a0dc1a4248460d4194228420cc1882083d1542944308214c2844087e1442743e87a13c2643c8761342583a872,
       0x1391029f172c04441783083117d90c1f14f512440ebd00c7101a047410c308c611160cb00e3112d4116910980d8c0b040d37071c0bdb037009f8000007790306,
       0x7a0e40d0160740d40a81106c0c40900d0640b40700905c0a8050060c21741f03a0bc1641c8360b41541a8320ac1441882e0a41341682909c1241502609411412822,
       0x182d1008188113f115ee1dfd12621c51144e0a721b640dca1c0e159b18d617d9159a1a1513f706851b0e09de1ef00f751bb911b31548162d]
    premises 62 60 4 data → attained 62 60 2 9 data := by
  intro data
  exact attained_by (m:=1) data (by decide) rfl rfl rfl (by decide) (by decide) rfl

theorem code_92_2_11 :
    let data : List Nat :=
      [0x8000000080080080000029,
       0x100414,
       0x5e8,
       0xa16,
       0x2c4574a49462dc0680b0022da5a80a8122d25980880e2ca5880680a2c25780480722c3f81101e25c4541302128c4b4150252bc514170292ba0c4168052b43886f0022b25086e8da2824a86c8d62524486a8d22223e4688cd,
       0x27631d2221b122c21c9c2904142127f60cac28db058521c908421ed70b371ac30e38181a180e127e1f34152c1ff91dbc1eec25ab189a28b415b52ba9110a0fb1,
       0x23c46482902234454808fd2844f49492627c4e4929222744d49091e26c4c48e91a2644b48c9162b4554a093e2ac5449e93a2a45349c93629c5249a9322945149892e2da564ab0012dc5a4aa9522d4594a894e2cc584a694a,
       0x1d9142f08470f71117e08e01aee0aee22fd133f27d41923244c1fb31aea255f103b26f908e923f104571df2034a1a11083c13750f1e0c2d1bfa12db20da18d3,
       0x1dc3a4608be1d43945e8ba1cc3885c8b61c23745a8b21bc364588ae1b4354568aa1ac344548a61a4338528a12244347d8f621c4247a8f2214414788ee20c404768ea2043f8748e62544948890e24c4848690a24447484906,
       0x246d16ff180b1de50df21db40523168004c5116b03bd0d88097d083a0fd305381d5e07bd25b50bae26f713d8239e1bbd19cb21830fa7215507341af7000017c3,
       0xfc1e42884e0f41d82684919a3245109e1943144e89a18c3044c8961842f44a89217c2e44888e1742d44688a16c2c4448861642b44288215c2a44087e1542943e87a14c2883c8751f43d4670ca1ec3c4648c61e43b4628c2,
       0x107613a215bc000019b800931fd1048e21bb0c471f8b113019b3161c0c0d14ba090c1764073e0b8f057a07f20bd204d7134d03341ba7041a215a0846243c0f6c,
       0xcc1841c8360c41741a8310bc1641902e0b41541682a0ac144148260a41341282209c1281081d1422743b07213c2643886e1342543686a12c244348661242343286211c2243085e1142142e85a10c2042c8561041f42a852,
       0x13520c721422122c153a19c414081d9a0ba620ff0d7e087f1521072b16f00ac216670ee01222173a10f31b0b0fd10133174803c51936074c1ded0d8f1a560f37,
       0x921140f01a08c1040c8150840f40b01107c0e40900d0740d40700906c0c8050060ea1c4250460e41b4228420dc1a42083e0d41941e83a,
       0x19381a131bfe1cfc1dce21b716e8250f11532ad70d3810e415c915cb1cdd186715c8213412c723dd0cd424d70b200c9a]
    premises 92 90 5 data → attained 92 90 2 11 data := by
  intro data
  exact attained_by (m:=1) data (by decide) rfl rfl rfl (by decide) (by decide) rfl

theorem code_114_6_7 :
    let data : List Nat :=
      [0x200000000008000008000000201,
       0x100040,
       0x124958,
       0x205b08,
       0x2ec5182704235c5f42d04934c5e42b0513545d42f04d35a1942c8113521a42e81534a1842a80d3444488300a33c438810063344287f0023425c8828fa33a5b8808f63325a87e8f22e25047c8ed2da4f47a8e92d24e4788e5,
       0x15d811c2076f12001bfd247619710dfb000014611f73264a20900ab602b0173b1e0429f0214e02eb183e1efd06e515e51e1d00a509041c9f1b9f1ca31dbe048c,
       0x3846d4c898637c6c4c69823746b4c497e36c6a4c2976364694c097a38c0e81700a3840d81500637c0c81300238a6e8168223826d81481e37a6c81281a36a6a80e8173726b8108133626980c80f2fc5382503e2f452829046,
       0x153d2c5220390e9d181f250903cf137b246a089c191e2bbf0a8b14771d5f087216af28ad0ea113a516fd03e7103f03401bd5208d112717890f460b1f1a8f281a,
       0x2b45389491e2ac5289291a2a451890916344654b896633c644b6962334634b495e32c624b295a324614b095231c604ae9563145f4ac94d3045e4aa94930c5d4a894538a684cb009382674c900537a664c700138c6e4ca98a,
       0x12ce293f0d3e174f20ef06d11060262c149c1960175d00001440259b160215b60cad04db088d0a3d15b221f6199d12d304ee0bbc11d322881ce910b504550f9a,
       0x22c428608b62224145e8b221a4045c8ae2123f45a8aa20c3e4588a62043d4568a21fc3c45489e1f43b8528951ec3a8508911e43984e8992e4594a19362dc5849f92e2d45749d9322cc5649a92a2bc554989262c454496922,
       0x136d05870b0d2a6119ca16bd0d2500dc0c8026bd1d1814a1057007da01d2095a0d7c2d74206712870eee29d008090e2023b3106a115c2ce30b171095240b0c83,
       0x15c2842c84a1542742a85213c2682884514c258268411442482483d2844d4770de2744c4730e227c4b4750da26c4a46e8d6264494708d225c4846c8ce2544746a8ca24c464688c6244454668c223c448648be234438628ba,
       0x2718169305f403f708a0274e090f065b239e14c40b8520060ba80ca026ed12aa0df323190eb50f1627410ec20f661f75128b13e01d010c580a1223aa18641a66,
       0x1ca3844d08e1da3744b08a1d2364490861bc3544487e1c4344468821b43344287a1ac3243e8761a43144087219c3043c86e1942f43a86918c2e4388651842d43686117c2c43505e1742b43305a16c2a4310561642942e84e,
       0xcaa1b2f130b096c229d204a04c027df204f16de0c2b08bd0632243b23ca18ae0fca073c07a4209612860d4e27421a7e108c1bb609930279207b1ac8072d2af3,
       0x1322342303a12a224210361222141f03211c2041c82d1141f41a82910c1e4188250fc1d41501d1041c4170210f41b4130190ec1a80f0160e4198110120dc1880d00e,
       0x1a8d024705c519a522c4243419ce0a13099618be1f4d22601a2d062d025124cd1d0118fa163b0bb303c3212923f31c9a169d07ce05341d8526791f9913ce01a0,
       0x0,
       0x21e1b1b1f261e76]
    premises 114 108 3 data → attained 114 108 6 7 data := by
  intro data
  exact attained_by (m:=3) data (by decide) rfl rfl rfl (by decide) (by decide) rfl

theorem code_128_2_13 :
    let data : List Nat :=
      [0x40010004000000000057,
       0x200200202a,
       0x6bd4,
       0x1428,
       0x3f27d80a8123ea7c80880e3e27b80680a3da7a8048072f45781302232c5e4150253646541702939c6c41902d3d47341b0313d20e41a8053cc4f89d0023ca7289c9363926b89a93235a6489892e3225d89692a2ea56494925,
       0x1da0047c15af039d0d9a03ad087309a4064a0ee40bfb12e40de01b6a1122190d19af1be82320147424550fe227c9088f21ab043f1b69011717820000146611bf,
       0x3746d4ce99a36c6c4cc9963cc784e49c63c4774e29c23bc764e09be3b4754de9ba3ac744dc9b63a4734da9b23fa794f10013fc7e4f09de3f47d4ee9da3ec7c4ec9d63e47b4ea9d23dc7a4e89ce3fc0780d0023fa7e80c816,
       0x2b4a18482c9d10ae25f50c2b1fcb07e613d007360bb7074204b10b2b03e812a305fb161d0b15188514d824311d5d1d67277217062abd14452a580bb223d607ab,
       0x324634ba97231c624b896e314614b696a30c604b49663045f4b29622fc5e4b095d35c6a4c898e354694c698a34c684c4986344674c298233c664c097e334654be97a394714d69aa38c704d49a63846f4d29a237c6e4d099e,
       0x12a02a341df929b528c827002dcf1fd42e7d15cc28830f4e1df70b8615710ba30a0b0d5f01730f6c000013b303661b000af620ee11702656208c245b24d1206f,
       0x29c5248c9162945148a91228c5048890e2844f88690a27a4e4849062744d48290226c4c4808fe2644b47e8fa25c4a47c8f62544987a8f12ec5c4ad9562e45b4aa9522dc5a4a894e2d4594a694a2cc584a49462c4578a2942,
       0x32a2558050d28ee0bef2c4813d62e111f7d2d7625ae299b2be5238f2bdd1c4826e6130320620efb11b50ed207f412940213172d01921e9e052e21d50be6265c,
       0x24a484790ee244474768ea23c464748e6234454728e222c444708de2244346e8da21c4246c8d62144146a8d220c404688ce2043f4668ca1fc3e4648c61f43d4628c21ec3c8608bd2b4554931222ac5449091e2a45348e91a,
       0xeaf1f5a0a231cf6088124250916294707fc2d2d0d2e3032152431e61cc3307423842d0829f52adf290b1f3027f91b091cc8196c12be1564074e19ef06341dea,
       0x12c2443085e1242342e85a11c2282c8551e23b45f0ba1dc3a45c8b61d43945a8b21cc384588ae1c4374568aa1bc364548a61b4354528a21ac3445089e1a43344e89a19c3244c8961943144a89218c3044888e1842f846889,
       0x19d912690e5d162a112a311d18952fc01b3f2cb321cf286c1dd821591a2d1fd416bf14e816aa35a61a1a338121a930e124bf25a227e02310242d1c7019201803,
       0xdc1a41d0360d41941a8320cc1841882e0c41741682a0bc164148260b41581282117a2e4450861742d44288216c2c44087e1642b43e87a15c2a43c8761542943a87214c2843886e1442743686a13c2643486613425432862,
       0x1ff516f5177c0f20117d0ac70d740b220ead294d160d280d1ccc25d611e81cf41c46157a1002127c0dad0f2d0fe22d3017452bea1a0728ca210d1ef716492072,
       0xaa1441101e0a41340e81909c1240d0150941140b01108c1040900d0840f40700907c0e8050061122142b05210c2042884e1041f42684a0fc1e4248460f41d4228420ec1c42083e0e41b41e839,
       0x207a1af21f6312e622030b481bc10820199504b311a50385125f20ec1523189823ab18781c5a0f3d19e90be217b6084a0fc4071c0ea82366195b23bf15d01c82]
    premises 128 126 6 data → attained 128 126 2 13 data := by
  intro data
  exact attained_by (m:=1) data (by decide) rfl rfl rfl (by decide) (by decide) rfl

theorem code_152_8_7 :
    let data : List Nat :=
      [0x100000000000001000000010000000001001,
       0x8000100,
       0x8888950,
       0x10099810,
       0x47a2243c8194722343e81d46a2143a8154622043881145c5b8af00e4545a8ad00a44c598ab006444588a900245a7b8ae94e4527a8ac94a44a798aa946442788a89423da6b4a693d3d26a4a49393ca694a29353c2684a0931,
       0x2a920ef41ff031d517a31dd20144114e2c9908bf236b2fc010e1222f03860b632723320a28e8071109d922a7000009612bc818e81841257914d328010c7c0e93,
       0x4ba9381e82e4b29281c82a4aa9181a8264a2908188224928e81481f49a8f81681b48a8d8128174828c8108133fc6f83505a3f46e83705e3ec6d8310523e46c83305646c7f43b0694647e43906d47c7d43d0614747c43f065,
       0x2a8c2be7219f08a5068024f1074809e0117f07900aa72ec626ee25e01ac30f2b1c16041d12413a8322f022e413770bdd23e6112e1c582fde1bc61ef1066012f6,
       0x4ba8b50f00d4b28a50d0094aa8950b0054a2885090014bc9350ea0e4b49250ca0a4ac9150aa064a490508a0249c8f5069f64948e5049f248c8d5029fe4848c5009fa4bc1381f00e4b41281d00a4ac1181b0064a410819002,
       0x25530a491917362822e21ed504c30f3f269a0e21200235e61f121c9a04b318a6237c33ce2799033b13f41be602e2150627112dfc24e6064109951e9b00070d72,
       0x39c6f8c697e3946e8c497a38c6d8c29763846c8c097245c874f69de454864f49da44c854f29d6444844f09d243c834ee9c6434824ec9c242c814ea9ce424804e89ca40c7f4e69bd4047e4e49b941c7d4e29b54147c4e09b1,
       0x270029ee1f580fb6112d263b0c20159d2a7b27d81ca612bd0a2926b10d7307542a6823cb17db11fc07433100157808571af30b221584343d26cc1dc50e5e123b,
       0x2bc534768de2b4524748da2ac514728d62a4504708d229c4f86e8c52944e86c8c128c4d86a8c92844c8688cd3dc774d79963d4764d59923cc754d399e3c4744d199a3ac734ce98e3a4724cc98a3bc714ca9863b4704c8982,
       0x2a561fbe102b15dd0ea138b11d6e07ee1ec5011115b3386123eb1aea05e71c861c7833ec2360027f1ed7188e09621a731fdf2dc81ef30baf177819e708311695,
       0x33c6349491e3346249691a32c614929163246049091231c5f48e90e3145e48c90a30c5d48a9063045c4889022fc5b8868fe2f45a8848fa2ec598828f62e4588808f22da5747e8ee2d25647c8ea2ca5547a8e62c2544788e2,
       0x1c522bd0196907691b631ae913b217dc26db21d31b4e168d0d3a20680a4f11fd2e5e24ab174b15ff0a6a2abb0f470af32e4d209c13de13cf0e46309711530000,
       0x1fc3b44707e1f43a44507a1ec394430761e4384410721dc3743e8661d43643c8621cc3543a86a1c43443886e1a43383685d1ac328348591bc318328551b43083085134c6749b12a3446649912e35c6549f1263546449d122,
       0x1547302e15550099209d138f1f5c20d62fc319b70cf41c5b0e8134a418110397122036761a87005e27d319ce10521a1918e63201201a04e322a1171314371fee,
       0x2624b4670be26a4a4650ba27a494630b6272484610b22544745c8aa25c4645e8ae24c4545a8a6244444588a223c4345489e2344245689a22c414528962244045089221c3f44e88d2143e44c88920c3d44a8852043c448881,
       0xe0a2c8a14720fcc22a10d55234827a331091d9210961e2411e532690ff503d12a801510148523f50ae332d2141b047718ab2df4175a0cf9267a15ca1c4f2381,
       0x19a2f42f04e1922e42d04a18a2d42b0461822c42904217c2b42683d1742a42483916c29422835164284208311542741d02915c2641f02d14c2541b0251442441902113c2381501e1342281701a12c2181301612420811012,
       0x294c0b1a23592bb206c128fd08850dbc2d111cbf18c22196116c2a4e10870ecc2e7915df1c0e278d150c2c1f0be9039427df11fb1fbc25ab11a92e5a0b3c0ab8,
       0x0,
       0x2d3c120318bf29e50d8a24730418075f2ddf0c991fcd29ba0dcc287e08b90617]
    premises 152 144 3 data → attained 152 144 8 7 data := by
  intro data
  exact attained_by (m:=4) data (by decide) rfl rfl rfl (by decide) (by decide) rfl

theorem code_170_2_15 :
    let data : List Nat :=
      [0x800000000000002000200020002000000000000a9,
       0x40010004054,
       0x57a8,
       0xa856,
       0x52aa480680a522a38048073dc7381502641c7b41702945c8341902d49c8b41b0314dc9341d03551c9b41f03951a1041e8055146a8d30025129a8d29a24d2928d099e4928a8ce99a452828cc9964127a8ca9923d2724c898d,
       0x2181354223c631b021df28c71e0122231fdf19c323e6194d218b160c29df1aeb26561ca021f1211816cc2ad512d533f515ac36dd17cd3bbc1c7c3cfa30e01839,
       0x4fc9e52ea5a4f49d52ca564ec9c52aa524e49b528a4e54aa254300154ca8542a82544a7540a7e53ca653ea7a534a553ca7652ca453aa72524a3538a6e54c0880f00254aa880e81a542a780c81653aa680a812532a580880e,
       0x28eb379d280330d526ba283f28f92359299f1ef5278a17a425a40bb129a40c22253614571e01141d1b991c03162e258d1bb1320f1d8236091f1f39c821e23cc0,
       0x48c90512a224848f510a1e47c8e50ea1a4748d50ca1646c8c50aa124648b508a0e4d499524a464cc98522a424c497520a3e4bc9651ea3a4b49551ca364ac9451aa324a493518a2e514a1534a6650ca0532a625049f530a5e,
       0x2aab33f42b892ed129442b742cf422942dda1acb293c14162590104c2c0a08f0220a09d61ea30c0d1a0e13431ac91fe91aa42b8f1fca31b8233738ec26b23b03,
       0x3a4738d89ae414814f49e640c804f29e24047f4f09de3fc7e4ee9da3f47d4ec9d63ec7c4ea9d23e47b4e89cd45489504a0644c88502a02444875009fe43c864fe9fa434854fc9f642c844fa9f2424834f89ee49491514a26,
       0x25562def2e2f31e330662ca6307224a32e581ec62d2f138832ef0c6c2a3204fd24cd05fa1d4f08221a9a0b2b1604135e17e61d4713a428861d872e7d25913553,
       0x36c6c4bc9763646b4ba97235c6a8b896e352694b696a34c684b4966344674b296233c664b095e334654ae95a32c644ac956324638aa9513d4794e59c63cc784e29c23c4774e09be3bc764de9ba3b4754dc9b63ac744da9b2,
       0x18e12f2f21702d682d222a3d31b12880352a1e4534bb160b2d7f0f812807086a29ff00f1214a01f41a2a058e14b40b901211128011031a460f10291816a1328b,
       0x2fc5e4a093e2f45d49e93a2ec5c49c9362e45b49a9322dc5a49892e2d45949692a2cc584949262c4574929222bc5649091e2b45548e91a2ac5488c915394714c718a38c704c49863846f4c298237c6e4c097e3746d4be97a,
       0xd1c253c12272c241e722aa92a9d270f338021f834f61a183171102e2eef0bbb262102291d6a03241ad6000013ae039e10b60a930e5410f00d2219c40b0d2890,
       0x28c504849062844f48290227c4e4808fe2744d47e8fa26c4c47c8f62644b47a8f225c4a4788ee254494768ea24c484748e6244474728e223c464708de2344586e8d931a624a914e314614a694a30c604a49463045f4a2942,
       0x8f516b40c491dbd144f1ed51d2526f924c1248531981c59311e1433298c101f224b0df420c505fd17900271100901d90fdf05e70d0008ee0a5e101709571add,
       0x21c424688ce214414668ca20c404648c62043f4628c21fc3e4608be1f43d45e8ba1ec3c45c8b61e43b45a8b21dc3a4588ae1d4394568aa1cc384548a61c4374528a21bc3685089d2a25348b11229c5248890e2945148690a,
       0x14b18320374203b07cd210214e91ac1209225160c1f045c09bb0b5303b310cf0449157505c8193c105b1e21175a21c71c5a17cd094d0746060309b406cc0e2c,
       0x1ac3444c8961a43344a89219c3244888e1943144688a18c304448861842f44288217c2e44087e1742d43e87a16c2c43c8761642b43a87215c2a43886e1542943686a14c284348661442783286122a4446d0d62244346a8d2,
       0x63d1d4a0413243f06a72b730e5d2d1c138a22aa1778089911db0e760c5b147c025c1c1c0000225b093924c9110025a31a802419138607ab0d6f0cfb075c12ce,
       0x13a2643105e1342542e85a12c2442c8561242342a85211c2242884e1142142684a10c204248461041f4228410fc1e42103e0f41d41e83a0ec1c41c8360e41b41a8320dc1a41882e0d41941682a0cc188148251b23544f09a,
       0xfa121f90a7c2c750ab134070ec734281978356f21ee12031e471017142d16dd0baa219a0418284d07d62f770c0d304a14fc2ed61a540f3716410f511041161d,
       0xc2174130220bc1641081d0b41540f0190ac1440d0150a41340b01109c1240900d0941140700908c10805006,
       0x25f420a71ec41e4d195627dc10a7308510ee379913e13a811afa39352bb1174d226d1cee188b193c]
    premises 170 168 7 data → attained 170 168 2 15 data := by
  intro data
  exact attained_by (m:=1) data (by decide) rfl rfl rfl (by decide) (by decide) rfl

theorem code_186_6_9 :
    let data : List Nat :=
      [0x1000000040000000000000001049,
       0x8000008000208,
       0x48924b18,
       0x402d940,
       0x57c9f43b0655821f43881157a2043a8155721e43680d56c718dd00a564708db00655c6f8d900256a9e8dc9ae5629d8da9aa55a9c8d89a64f28f8d69a24ea8e8d499e4e28d8d299a47a804d09954727f4ce99146a7e4cc98d,
       0x20ac161c063b1c2f280e312a2711138b00161f902ed4352a2a3f099f024d1c502b6737192c780660280435190a2a1c0d2ad102ad082e2689212f28fb2329130f,
       0x5c2b581a82a5bab48188265b2b38168225aab281481e5a2b181281a592af80e81759ab081081358aae80c80f4948382b04a48c8282f0524848182d04e50c924310555049143505d4fc90433059584a1439061574a0437069,
       0xbe11f97289005e724a033190fce1f76249e059f1d2d070f27f9390713a1206015800e1324b42b3c174b21cc0da60e4d28182d3c1b1f22b6081618b621472d2a,
       0x5caad5550095c2ac5530055baab5510015ccb6554a9e5c4b5552a9a5bcb4550a965b4b354ea925acb254ca8e5a4b154aa8a59cb0548a86594af546a7e58cae544a825cc1181d00a5c41081b0065bc0f8190025cab681c82e,
       0xbcb11c4212938f5200919fd03ef1207248c3af52463176802131580213d31182d5310de003818f924aa2f2b296b106424963707042818d72e270a17211f3ce4,
       0x4bc9350ea124ac9250ca0d4a49150aa0949c90508a0556caa53ca6e564a953aa6a55ca8538a66554a7536a6254ca6534a5e544a5532a5a53ca4530a56534a352ea4e52ca252ca52524a152aa4a514a0528a4651c9f526a42,
       0x2af914051dbc3ae40c0418942fb10db61dc636f50e1c1bea27e20cc41dd92f1812811c9a23fb0c471dd0330716551d851b84114b13a8118c213335061cb51c16,
       0x454884f89e645c874f69e244c864f49de444854f29da43c844f09d6434838ee9d242c828ec9ce424818ea9ca4f49b51ea324ec9a51ca2e4e49951aa2a4dc98518a264d497516a1e4cc96514a224c495512a1a4b494510a16,
       0x1dd41fdb1b4d0a8216ed3ad521281dc11161075f0980079d1a6c3108246d1b8205c80e8e1a503cd427ca1960000012281a6334f62f6218611a5938e50602155e,
       0x38a6e4ac94e3826d4aa94a37a6c4a89463746b4a694236c6a4a493e364694a293a35c684a09363546749e93234c6649c92e3446589a92533c648989213346389692947c8c5019f64748b4ff9ee46c8a4fd9f2464894fa9ea,
       0x139b30f907dc11e532c61663139234e709f1153d2ee1147b16f636e60ff71872313c115517082f08153519be2bc90d3f1a742d1919091aaa20360b2416ff32f7,
       0x264488608b54047d4cb1863f47c4c718a3fc7b4c91823ec7a4c297e3e4794c497a3dc784c09763d4774be9723cc764bc96e3c4754ba96a3bc744b89663b4734b69623ac724b495e3a4718b295a39c708b09563946f8ae952,
       0x25830fe813a22d0b1e9b2489211c0ef50fc13030215121af196e0df7102636d924b61f7013710ab8101e3ac828041d4e0b930af407a30b15138a38d62d161b91,
       0x2dc584808f62d45747e8f22cc5647c8ee2c45547a8ea2bc544788e62b4534768e22ac524748de2a4514728da29c504708d62944f46e8d228c4e46c8ce2844d46a8c627c4c4688c22744b4668ca25c4a8648bd26c498628b9,
       0x2b7d1f260bba03f30de033a50f820ad633ce1fa610232b4109b70e6c30811d8416f22aeb0ddf151c32ce1a531372291e123215332b7817fd0ce62d7a1a001ef1,
       0x19c3243485e1ac3143285a1a4304308561942f82e85118c2e82c84d1842d82a84931a6249511e32a6149311a3226049111630c5f48c90e3145e48e9123045d48a90a2fc5c4869062f45b4889022ec5a4848fe2e4594828fa,
       0xa1a34c3284a216f1550074307183114304d21710fa903d508f82d960d72077d339b23950ff027530fb911a52ca622e7154a25a411930e2e2bee26c30c6137f8,
       0x22c4245489e21c414508962244045289a2143f44e89220c3e44a88e2043d44c88a1fc3c4488861f43b4468811ec3a44487d1e4394428791dc384410761d43743f0721cc3643d06e1c43543a8661bc344388621b43343686a,
       0x2ede313b0b0730f024de235f178703a806e32a402fa425751b74038705092db9330427781940072b0c1d2668175e0a9d32512b5711c823da139803ba2b852b4c,
       0x15c284208351542741e83114c2641d02d1442541b02913c2441902512c2341501d134224170211242141301911c2080f0161141f81101210c1e80d00e2524745f0b224a4645d0ae2424545b0aa23c444588a6234434568a2,
       0x2b71332a26d6025e0ad62a2024be274d2118075302f42a622841255e1d5c0dd6043f26ab2eee29551f6003cb06182332324d2f471da500420df522ee19b80000,
       0x17a2c4290461722b42704216a2a42503e16429422839,
       0x22a23552821294d1f48126f04031fdc2ee72d4c265809260a0723102b7b2f3b22ea021307f21fb9]
    premises 186 180 4 data → attained 186 180 6 9 data := by
  intro data
  exact attained_by (m:=3) data (by decide) rfl rfl rfl (by decide) (by decide) rfl

theorem code_190_10_7 :
    let data : List Nat :=
      [0x80000000000000000200000000020000000000008001,
       0x200000400,
       0x2108424a0,
       0x80094a020,
       0x57a28446815574728db01256c718d900e564708d700a55c6f8d50065546e8d30025729a8da9a256a998d899e562988d699a55a978d4996552968d29924d2864d098d4ca854ce9894c2844cc9854ba834ca9814b2824c897d,
       0x18ab3ac6200b13b607e4289933162c460000101e1444443039fb2f521ed417700fa229d601d4087f11eb3a222a5e166810c1232427022bcd097f07a5151a3c68,
       0x5aab081681b5a2af8148174fc8b83f06a4f48a8450764ec898430724e48883d0664dc8784106e59c9f44d07d5849e44908957c9d4470855949c44b07958c9b44f08159a2b44c8215922a44a81d58a2c44e82558229448819,
       0x1d751b1c13802a7b161d071e0b9e357d2dbb28111ad6183114e12e261d6b10cc05172c1a2ac22a9f11cf1284182235a325160f2e09462c43326530200a8211f5,
       0x5b4b1544a6e5acb0542a7a5a4af540a765ec188270125e41782500e5dc1682300a5d4158210065cc1481f0025eab882683a5e2b78248365dab68228325d2b582082e5cab481e82a5b2b18188275c2b381c8235bab281a81f,
       0xe88308a00c51624185a429737e9261c21400ffd0d262cdf02d712d114b0404c3ae928a11c36148615fd277500eb0c4f111241ea0c1f02c907993af52f342bb8,
       0x50c9e51ea295049d51ca2551c9c51aa215149b518a1d5eaae5530115e2ad55100d5daac54f0095d2ab54d0055caaa54b0015ecb8552a925e4b7550a8e5dcb654ea8a5d4b554ca865ccb454aa825c4b3548a7e5bcb2546a72,
       0xdb3a32387a2bb313b416ab186231ba1abc0d7702da2f51319c28a00e9614bf1b6337d31ea20d1206c22fa4302824fc089a16831bb84095357c292e22770c43,
       0x4848b8f89de47c8a8f69da474898f49d646c888f29d2464878f09ce574a9534a5656ca8532a52564a7530a4e55ca652ea4a554a552ca4654ca452aa42544a3528a3653ca2526a32534a1524a3e52ca0522a3a5249f520a2d,
       0x38e51f651858152a135131be06bf1310184c3ead329621e819771bdd18c92dd50f2c0d080d1d47643a57230916f918d6190a29ec0e4410d70a52412d18670a4d,
       0x34c6448c9063446388a8f933c628888f5334618868f132c608849013245f8828fd4d49550da064cc9450b9fa4c4935099f64bc92507a024b4915059fe4ac905029f24948f5009ee48c8e4fe9ea4a48d4fc9e649c8c4fa9e2,
       0x14a364e16d70de3008532773408258b0c4417e71ba533e7367622781c5709e40aaa2fed06271a061ef239ff35031ed51985113111032d8304af16641c173caf,
       0x3cc744ac9463c4734aa9423bc728a893e3b4718a693a3ac708a49363a46f8a293239c6e8a092e3926d49e92a38a6c49c9263826b49a92237a6a49891e3726949691a36c684949163646749291235c6649090e3546548e90a,
       0x7ab0f42177e466a2d421db2171920201f922e460597076210b345d12eb5215715991c811ee6361413db0a510e553bb62c48246b102918581c0f300214740392,
       0x22c3e84086d2243d83e86921c3c83c865434814c717241c804c117a4147f4bf17642c7e4c516e4247d4c316a40c7c4b89664047b4bc9623fc7a4ba95e3f4794b695a3ec784b49563e4774b29523dc764b094e3d4754ae94a,
       0x807370f079a1e312332312f2ad520c51a0406bc0877332b03d11d2c230638f9321f178d159f119d1017342209ef1b0c21cb3cb12fb01a9f11b81bf01c4e2c19,
       0x29c4e4608ad2944d45e8a928c4c45c8a52844b45a8a127c4a45909e2744945709a26c484550962644745309225c4645108e2544544e88224c4444c87e2444344a87a23c4244888a234414468862144084487520c3f842871,
       0x1018093a04033c85090721d72931363924fd1c1212ee0e20072a3ed90a6625842a0a326537711bc10dd31b7f1f6832311611000004e034bc33901b31185a0330,
       0x3025e4810ee2fa5d47f0ea31a5c47d0e63125b47b0e230a5a4790de2e4594728d22f4584768da2ec574748d62dc564708ce2d45546e8ca2cc544688c62c45346c8c22bc5246a8be2b4514668ba2ac504648b62a44f4628b1,
       0x21761a5c0b6c0e25117f3e060e43262a2e852f9431221e440f611f1822ae35110fe001aa0393406b2e3f16fb0b791ec8264d33931101056a047238a12bcf1a0d,
       0x1e2374330521dc3643084d1d43542e8491cc3442c8451c43342a8411bc3242883d1a4314230311b4304270391ac2f42503519c2e42102d1942d41f02918c2c8190261842b81d02217c2a81b01e1742981701a16c28815016,
       0xb2f396329611d20132d200f235f2d450d4006880d7b437e27ef197a0528214127012fb80c560a560ac03d48267f15d50ce4227d2abe2e8a085d03e60ec437d1,
       0x2023b43b0621fa3a43905e1f23943705a1ea38435056,
       0x22aa16a20bc429302dd1336f03c30f011579388127b6121b068724ed31b333fb08940b730de93f9a23e012e8121f26d036162ecf04ac0b32]
    premises 190 180 3 data → attained 190 180 10 7 data := by
  intro data
  exact attained_by (m:=5) data (by decide) rfl rfl rfl (by decide) (by decide) rfl

theorem code_228_12_7 :
    let data : List Nat :=
      [0x40000000000000000000040000000000040000000000000040001,
       0x10000001000,
       0x10410411240,
       0x40011450040,
       0x67c8790300e6748690100a66c858ff006664848fd00268ab99069f6682b89049f267ab79029ee672b69009ea66ab58fe9e6662b48fc9e25caa14fa9dd5c2a04f89d95ba9f4f69d55b29e4f49d15aa9d4f29cd5a29c4f09c9,
       0x191026d60d5f43a3484c343518df05391246268332be374431d418b4055e436f4bff32e4209203b42707375e387320c41ca020e7084d3283451731f11df50b33,
       0x5dca384907a5d4a284d0826a4bf45909d69cbe4570a5694bd4550a16bcbc45d0956b4bb45b0916acba45f0996ba3445c8296b23345a8256aa3545e82d6a23245882169a3145681d6923045481968c8990701668488905012,
       0x3042343a27881e6f2f293e32358616420ead24ef120736083adc2f7d1d4a14f72cf7417435a7125715c324b613ee3979456d2e071fd711fb2caf3b2731c81c9f,
       0x71add82e846712dc82c84270adb82a83e702da82883a6fad98268366f2d88248326dad581e82f6ead782282b6e2d68208276d2d481c8236cad381a81f6c2d281881b5fca784f0865f4a685308e5eca585108a5e4a484b07e,
       0x1c2b2ce22ede37e52af81c8707d539494b2a36e41e0200bd41953c252adb05350a0536081c5c28f6298633f82b07189a36cf3d41321c07e9086a2b8915b62d15,
       0x70cdb592b0e704da590b0a6fcd958eb066f4d858cb026ecd758aaf26e4d6588aee6dcd5586aea6d4d4584afe6ccd3582afa6c4d2580af671c1d82f0167141c82d01270c1b82b00e7041a82900a6fc198270066f418825002,
       0xf1c28d6145340423ea32d6f1a72124312692af731593af02e7616b1100339b13df935401c8a0ef018df2ac22cf832172e671a9d0966436c4188339825a909a7,
       0x63cc155eab2634c055caae614bf55aa9d60cbe558a99604bd556a9562cbc554a91624bb552a8d61cba550a8971ad1597015712d059501170acf59300d702ce5910096facd58f0056f2cc58d00171cdd596b16714dc594b12,
       0x4403437d270005ed39d0440033540d2804662bbc19032f36346d2eaa238b14a0335a42612e8612c50c562b9d168d365f37ed2ce2208b172833133e7631e414c7,
       0x56ca792aa3e564a6928a3a55ca5926a36554a4924a3254ca3922a2e544a2920a2a68ccb572ace684ca570aca67cc956eac6674c856cac266cc756aabe664c6568aba65cc5566aaa654c4564aa664cc3562aa2644c2560ab6,
       0x15cf317c33cc328a27a916950fee403441de2faf178408e81c9b30c9308e305127991a8203ea39053dc83d1621dd00001fc42e742d432e2d243b187d0231357f,
       0x3dc758a29213d4748a092d3cc7389e9353c47289c9315ccb3543a625c4b2541a5e5bcb153fa5a5b4b053da6e5acaf53ba6a5a4ae539a66584ad536a5657cac534a52574ab532a4e59caa530a4a594a952ea4658ca852ca42,
       0xa71282d18b939a33b6d2b1d19d716e10e9b2ed136273963320510dc16693cde3f00297c1702142a1021327737a331bd2b1814ad122a3cfb42312bc518000f31,
       0x45c858c296e454848c096a44a834be966442824bc96243a814ba95e432804b895a42a7f4b69564227e4b495241c7d4b294e4147c4b094a40c7b4ae9464047a4ac9423fc794aa93e3f4784a893a3ec778a69293e4768a4925,
       0x457c3bd121d00a691fdb32fd31302c7120781b1502322efc3d0e41ca298a08e91b3e369a34b02aaa1d1c190e063d28443ce946682ff20b2b3717412c2ea60edb,
       0x4dc954de9ae4d4944e29aa4cc934e09a64c4924dc9a24bc914da99e4b4904d899a4ac8f4d69964a48e4d499249c8d4d298e4948c4d098a48c8b4ce9864848a4cc98247c898ca97e474888c897a46c878c6976464868c4972,
       0x127f2f56366a35782734112c184040603f4c259213b012111972331d2de52a4e242a1c690dc83ceb3e5031591a170bde230330a83165288623e920540bc0398f,
       0x2bc5145a8922b45045889e2ac4f4568a62a44e4548a227c4d85288d2744c8508892844b84e88529c4a84c8812944984a87d28c488488794f49b4e91be4ec9a4e71c64e4994e51c250c984ef1ba504974ed1b64fc964eb1b2,
       0x137a15fd061b35c344683f962c2a018206942eff402744312c170be31a7c3d253bec2347199a1ad20a842f3d39f837232acc0f981c3a40aa382f28e2164818bb,
       0x33c6147a8de334604788da32c5f4768d53245e4748d131c5d4728cd3145c4708c930c5b46e8c53045a46c8c12fc5946b0be2f4584690ba2ec574670b62e4564650b22dc554630ae2d4544610aa2cc5345e89a2c45245c896,
       0x41a1383a232606a70df0364d3a613b0b2eb7047f1ebb3da4350722af16071ca60461323e3a563ef72d66083024d33a9e35281ea112a81eab1cfc3a1f3bba2733,
       0x39a7149b11e3927049911a3a26f4971163ba6e4951123b26d49310e3aa6c49110a37c6b48a8fe38c6a48e9063846948c902374684888fa36c674868f6364664848f235c6547e8ee354644828ea34c634808e63446247c8e2,
       0x2323e3dd3392b24680d5f2a7d3e682aee2074127622971f2936da34e426be1ce11cfa0c3732c7479741e1247302f320e73a5f385024d4195a1ebd000038c0,
       0x22c3f4368552243e43485121c3d43284d2143c4308491fc3b42b03d20c3a42f0452043942d0411f4384290391ec374270351e4364250311dc3581f02e1d43482302a1cc338210261c43281d0221bc3181b01e1b43081901a,
       0x202d1f1b05a43c8a40803fea1cb8047322a73de32e1b26611fed2307075f400f479a3886283e0c9c254933db2e4e227615f920c401b93c4748ab3e1a284e0239,
       0x26a474470762624644507225a4544306e2524444106a24a4343f0662424243d06223c4143a85d23440438859,
       0x44bd35d91b72082f28c43ae235351ab5194122ea098e3ccd4acc3acd208f0e212af437a02e5b1e89159228a303743fce48aa304e1f4b07692314371a319a249a,
       0x0,
       0x26923e2231bb208b1c8d250a0b924028]
    premises 228 216 3 data → attained 228 216 12 7 data := by
  intro data
  exact attained_by (m:=6) data (by decide) rfl rfl rfl (by decide) (by decide) rfl

theorem code_248_8_9 :
    let data : List Nat :=
      [0x1000000000100000000000000000000010111,
       0x100000001000001010,
       0x11088889850,
       0x800998900,
       0x73c9792700e7349692500a72c959230067249492100273ad3926a3e732d2924a3a72ad1922a36722d0920a3269abf91ea2e692be91ca2a68abd91aa26682bc918a225faab516a1d5f2aa514a195eaa9512a155e2a8510a11,
       0x2b251e022cb54048071a43231f5212242dc71afd2ab33c8e03e6494e1e8d0e412f6c321b268118e307754b281dd10a5d31d22ae230cc35e00e1142c71aa10ef2,
       0x61caf83d06a614ae83f06e60cad839062604ac83b0666bcc34450796b4c244707d6acc14410716a4c044307574cd744b089744d644908d75cd544d081754d444f08575a2a44c8197522b44e81d74a2944a81574228448811,
       0x254d0cd919565055168e34bf1a6c23682a90120623ae4dce0f6f36730fe71de631b31bd02a82439c0e0c3ac3192e16422c6421d028b540080a8240ed1eff161f,
       0x7bc1782700e7b41682500a7ac158230067a4148210027baf382683e7b2f282483a7aaf18228367a2f082083279aef81e82e792ee81c82a78aed81a826782ec818822772ea81481f77aeb81681b76ae9812817762e8810813,
       0x30f240b1345d18d2038a414a175911412f203d1e307217ff0748472516960d512cd135902a7f18b10b0c4cf41b5c0751211b07b2122a50a71f1b348822c51775,
       0x7bae75c700d7b2e65c50097aae55c30057a2e45c10017bcf35c6b7e7b4f25c4b7a7acf15c2b767a4f05c0b7279cef5beb6e794ee5bcb6a78ced5bab66784ec5b8b6277ceb5b6b56774ea5b4b5276ce95b2b5e764e85b0b5a,
       0x269a11a01fb2480612a538d919c81a382d2915b5237149cd0a9a38b4160e18c533001f9b22d541d206c73b1f1253174b35a81c9d25063e7a00003f65157414c9,
       0x73ce35a6b3e734e25a4b3a72ce15a2b36724e05a0b3271cdf59eb2e714de59cb2a70cdd59ab26704dc598b226fcdb596b166f4da594b126ecd9592b1e6e4d8590b1a6ccd758eb0e6c4d658cb0a6dcd558ab066d4d4588b02,
       0x33333d5f305a229e03b9454c13a20a9a2d5539892f101ed30ade48f312bc06b122613b7927551ccb0e9b4ece16ec08541b7412f5155d4a7e16bc38c01cd11cd3,
       0x69ccf57eaee694ce57caea68ccd57aae6684cc578ae267ccb576ad6674ca574ad266cc9572ade664c8570ada64cc756eace644c656caca65cc556aac6654c4568ac263cc3566abd634c2564ab962cc1562ab5624c0560ab1,
       0x2e9411f71bf042290b9834d213a21f5f332814ff234745cd038534fc0f4c19ef285646fb371315de035738ff0e8716002e8243df36ee206b034b3d1b11cd12d5,
       0x5fcbb557a965f4ba555a925ecb9553a9e5e4b8551a9a5ccb754ea8e5c4b654ca8a5dcb554aa865d4b4548a825bcb3546a7e5b4b2544a7a5acb1542a765a4b0540a7259caf93ea6e594ae93ca6a58cad93aa66584ac938a62,
       0x315a39d1340124470aaf44f012c20e8425b8373728fb24a1117240a0181d04811a693a57252e236111ce48a319df0b07230f1365152f467b0ede327a1d8a20e3,
       0x4ba934e69be4b2924e49ba4aa914e29b64a2904e09b249c8f4de9ae4948e4dc9aa48c8d4da9a64848c4d89a247c8b4d699e4748a4d499a46c894d2996464884d099245c878ce985454868cc98144c858ca989444848c898d,
       0x2681436a364a11f107e72f3b13071b652c094886385e19a80455310d0be61e1a327a446e39a31d7606eb371e0be112fd34f340fb3804244706ec3f210eea0fb2,
       0x53ca35049fe534a25069fa52ca15029f6524a05009f251c9f4fe9ee5149e4fc9ea50c9d4fa9e65049c4f89e24fc9b4f69de4f49a4f49da4ec994f29d64e4984f09d24dc978ee9ce4d4968ec9ca4cc958ea9c64c4948e89c2,
       0x2812340129b32e3e11a044a117ca007a1b2d355326082759150142791e7004d612b233a82156222b1861405124df08e42f870e131bbb3e200dd42e9016af21f7,
       0x37c6b49691e3746a49491a36c694929163646849091235c6748e9063546648c90234c6548a90a3446448890e324638868fd32c628848f933c618828f5334608808f154ca750b20a544a650920e55ca550f206554a450d202,
       0x27514adb3a2912fc06a32b6c0ece21c12ff5479c3c521a5607e9333c0b491a243558398935d127dc0a763cb60fcc0bcb336032cd30fe26ed0de53ec514620309,
       0x3fc7b4b495e3f47a4b695a3ec794b29563e4784b09523dc774ae94e3d4764ac94a3cc754aa9463c4744a89423bc734a693e3b4724a493a3ac714a29363a4704a093239c6f49e92e3946e49c92a38c6d49a9263846c498922,
       0x27994edb327110d40c9d251c0d0e29191b31279917ec29e5189044532a4800001f7c44052e7e051211cd2f0419cc1f7320184c0235880e020a902c3c134e241b,
       0x2244344687e22c4244487a23c414428762344044087221c3f83e86d2143e83c86920c3d83a8652043c838861422834c717e42a824c517a43a814c3176432804c11724147f4bc96a41c7e4be96e40c7d4ba9664047c4b8962,
       0x1b8f2b981f672cb41f4a3ff725ba011e18462de4223b261218f04c572e2701131cbe4e36358108c01406283b14a42c3124c051ac38d70bbd10df2ab7104d26c0,
       0x2bc534648be2b4524668ba2ac514628b62a4504608b229c4f45e8ad2944e45c8a928c4d45a8a52844c4588a127c4b45709e2744a45509a26c494530962644845109225c4744e8862544644c88224c4544a88a2444444888e,
       0x1f4028b8230629ff1c534a3129f904001e2624dd1c872f7b20545003324a065a1d185263327f0b64175025ee194631cd199754562f47090116c11cdb156d30b7,
       0x17c2b81501e1742a81701a16c298130161642881101231a5f47f0ee3125e47d0ea30a5d47b0e63025c4790e22fc5b4768de2f45a4748da2ec594728d62e4584708d22d45746c8ca2dc5646e8ce2cc5546a8c62c4544688c2,
       0x245b1f7726842be8158f4e802c4f0bb2208d1e3d1ddb384f15f5527e2b7b07b8129354a528ea0e5f1fc21a19204f30c1265630692cce25cd18bc485520c7002b,
       0x1fa3b43705e1f23a43505a1ea394330561e2384310521dc3742e84d1d43642c8491cc3542a8451c4344288411bc3342703d1b4324250391ac314230351a4304210311942f41d02919c2e41f02d18c2d41b0251842c419021,
       0x23821b8b21c337850b3a50f6225203df284a155023ef33a011fc4ca5218f0ba02d9a2d932e05299b14d23e771b670237232a2dff2b6c31d31c1d4631261e051c,
       0x0,
       0x29df288929a437fc0e3f46c922570f83282d20b627013afe0e6d4acb28860a6b]
    premises 248 240 4 data → attained 248 240 8 9 data := by
  intro data
  exact attained_by (m:=4) data (by decide) rfl rfl rfl (by decide) (by decide) rfl

theorem code_276_6_11 :
    let data : List Nat :=
      [0x200000000000000000000000200000000200000000200000000000000000008201,
       0x4000000100001040,
       0x104925958,
       0x22016cb08,
       0x82a2444280d824aa94f00a81ca994d006814a894b002822f294ea9281af194ca8e812f094aa8a792e0948a8678adf946a82782de944a7e702ce942a7a6facd940a766f2cc93ea72672bc53ca6d66abb53aa69662ba538a65,
       0x376714e807ed277034c23adc34dd0ff2000024f2392046c937f909b5038326ea3622497c37bb05af360c3f7e0d5a2507342003e20ce62d0227052f932aab16a2,
       0x853078108138430580c80f68cbf831056684be83505e67cbd83305a71cd1437061714d043b06970ccf4390657ace343d06d7a4e244107579ce143f07183cf544507982cf4443081834f344707d83a2544481183226446815,
       0x3541458e14d0280e1f7e093c3a123f4b17f92a8e196513ad335c37101c1a2b98151e18d82dbc320d2481249210bf1e692b3c35372c071bc4061d23d8303d3999,
       0x855075f0bd684d065eebce845055ecbd289c1482300a8941382100688c1281f00289b1082283a8930f82083688b0e81e8328830d81c82e87b0c81a82a8730b81882686b0a8168228630981481e85b0881281a84b0680e817,
       0x33e1de42dd747b1361c18b7029a21df3160499938b8111a2ca74b7406c11fe03c0009d3313b45970a0022cc345f07e832f54200110426b430c3061c26f210d2,
       0x7ccf65ceb967c4f55ccb8e7b4f45cab8a7bcf35c8b8689b046030098930360100588b025ff00189d10602bfa8950f600bf688d0e5febf28850d5fcbee87d0c5fabea8750b5f8be686d0a5f6be2865095f4bde85d085f2bda,
       0x267208c81ffc11402f38408e1de127fa11370dfb2c3f391d225827f70da113bb2b38403b269a21200db11bc9283c38c92fe91cd606b71bd9319f3d6034cc1c87,
       0x73ce55acb4e744e45aab4a734e35a8b4672ce25a6b42724e15a4b3e825015e4bbe81d005e2bba814ff5e0bb680cfe5debb2804fd5dcbae7fcfc5dabaa7f4fb5d8ba67ecfa5d6ba27e4f95d4b9e7dcf85d2b9a7d4f75d0b92,
       0x28fe43943e05173129d047840a391dd53b5c142529a33c900d4720763cab105427554aac10a222b139e20d412da03ce4162f244131420e262cf943d519f5270d,
       0x6bcd458ab0a6b4d3588b066acd2586b026a4d1584afd69cd0582af9694cf580af5794ef5c0b7678cee5beb72784ed5bcb6e77cec5bab6a774eb5b8b6676cea5b6b62764e95b4b5e75ce85b2b56754e75b0b5a74ce65aeb52,
       0x218c3a04265f28241b74077b12ad0a03233b3f832aa0214d112d15a2273b3fc02e9920a506a613ca25d946f3328e1fe0032d15d525043c0538c01bc4033519dd,
       0x634c3568ac662cc2566ac2624c1564abe61cc0562aba614bf960ab660cbe95eab2604bd95caae704dd59cb2e6fcdc59ab2a6f4db598b266ecda596b226e4d9594b1a6dcd8592b1e6d4d7590b166c4d658eb126ccd558cb0e,
       0x40ad1a4b1cb043ed0a3019cd3cb51b001fe9419b141a20a33f5013601fb23d98182120b13228197e21b345231e4920972e281466250b430d201a249f2a0d0a92,
       0x51ca05049fe5149f5029fa50c9e5009f65049d4fe9f24fc9c4fc9ee4f49b8fa9e54ec9a8f89e14e4998f69e9674cb579ae666cca577ade664c9575ae265cc8572ada64cc7570ad6654c656ead2644c556cace63cc456aaca,
       0x2b1527db1c250b711c4e3ffb2d2f246a158107250a6709b31d3f4b31313e23b006950bbb1e8a4772353222eb032411ce21464a4d3f5b1e191aa2474d06af17d1,
       0x59cb0524a3e594af522a3a58cae520a36584ad51ea3257cac51ca2e574ab51aa2a56caa918a26564a9916a2255ca8914a1e552a7512a1a54aa6510a16542a550ea1253ca450ca0e534a350aa0a52ca2508a06524a1506a02,
       0x185a3a5a113619d33b641ece1566409615921ce23a1017f5150e3c9f1b40233d337415af1baa380f201f2b532de7106118ac3e51288724bd26b30ccd190b4246,
       0x40c7e4c09764047d4be96e3fc7c4bc96a3f47b4ba9723dc7a8b89653ec798b69613e4788b495d5e4b953725e5d4b85332625dcb753525a5ccb652ea565c4b5530a525bcb452ca4e5b4b352aa4a5acb2528a465a4b1526a42,
       0x1ac303851624499633a026ef165403340f9844f63793262b0de107a90a1e11be1bf73c133de721f3136f4404069d0fc241de2140170345a80a2815c643571d80,
       0x48c8e4e09b64848d4de9b247c8c4dc9ae4748b4da9aa46c8a4d89a6464894d69a245c884d499e454874d299a44c864d0996444854ce99243c844cc98e434834ca98a42c824c8986424814c698241c804c497e4147f4c297a,
       0xdc117c23b7925281b64340a18cd1a7a37701f9310c532d1224421392e47186c1461349b252f2bfd2da70c5c110736d72d8e2b08262f04c311be3ee92fa72799,
       0x2ec5c47c8ee2fc5b47a8ea2f45a4788e62e4598768e12dc588748dd2d4578728d94ca984f51de4da974f31da4d2964f11d64bc954ec9ce4c4944ee9d24b4934ea9ca4ac924e69c64a4914e89c249c904e49be4948f4e29ba,
       0x1cb6301c127211d035652e49127c47e83f7725aa0e6a03ab0e6241210de70bb0424b2889114f3ae80d960fb543c824cb14a038a00a170db745e5215e17fb366a,
       0x37c6c49c92e3746b49a92a36c6a4989263646949692235c6849491e3546749291a34c664909163446548e91233c6448c90e3346348a90a32c624889063246148690231c604848fe3145f4828f630c5e4808f23045d47e8fa,
       0x35e933f30ba844183a66290a126e02300df33d223e65298e15230d2b0a583b58119b062245202b660db4391c152014d1413b2c6b17bb325d166310ff3d552d71,
       0x1ec3a4388661e4394368621dc3883485d1d4378328591cc368308553d2774b315a3ca764b11563c2754af1523bc744ac94e3b4734aa94a3ac724a894639c714a493e3a4704a69423946f4a293a38c6e49e9363846d4a0932,
       0x323c2ab618cf000006533b9939572ced1e2201510624369140543057190b0dfa0d6b350d1c0710a03c79317f141f309418530a0541b63420190c2e6f1d741460,
       0x26c4a4568a6264494588a225c4845489e2544745289924c464508952444544e89123c4444d08e2344344b08a22c424490862244144687e21c4044487a2143f4428821fc3e44087620c3d43e8722043c43c86e1f43b43a86a,
       0x3173931363f2a5922d606fe028434d1387e30dc23580f070d2731083dda35492229030610822ecc1ed305493f47390d14122c8a1fbd0d3e40ac3cd50a913fd9,
       0x1542741301914c2680f0161442581101213c2480d00e2ca564710d62c25546f0d22ba5446d0ce2b45346a8ca2ac524688c62a4514668c229c504648be2944f4628ba28c4e4608b627c4d45c8ae2844c45e8b22744b45a8aa,
       0x2a4d0e96023b30c539e134a42d26045205952e883b4d386829cc068c098b2f3f3cb33c2f25ed00be10422ac5298a028838bb3b830a183753301e2e2423180b03,
       0x1c23542f0521ba3442d04e1b23342b04a1ac324288451a43142684119c3042483d1942f42303918c2e4210351842d41f03117c2c41d02d1742b41b02916c2a41902515c2941501d16428417021,
       0x375337c1349d0bed002929263e0a3ffb2d68085605522a833c344391308102160ca228fd383d42de31020a2109ce33462aa42dcf2a8d129b05d8328c324b3189,
       0x0,
       0x9492b3a2f9a359e3182122a01f82cbf]
    premises 276 270 5 data → attained 276 270 6 11 data := by
  intro data
  exact attained_by (m:=3) data (by decide) rfl rfl rfl (by decide) (by decide) rfl

theorem code_310_10_9 :
    let data : List Nat :=
      [0x1000000000000400000000000000000000000000100421,
       0x2000000000200000008020,
       0x420421084a0a0,
       0x80012942400,
       0x8ecb996900290b08970ace9030796eaca8fb0696cac68f30596aac28eb04968abe842ef966aba83aee964ab6832ed962ab282aec960aae822eb95eaaa77ad655caa5772d555aaa176ad4558a9d762d3556a9975ad2554a95,
       0x1fbb0f4d38454f36367e30e9098428551db55c051a10107c06fc2e153f6e41643a53329010e75fa11f6f037a25484d7239b92eb21a9223b816915c8f1d851292,
       0x854f145108d84cf04550959350d4610a591d0c45d0b19150b45b0ad92d0a45f0a1925094630a99323546082192a3445e81d9223646282591a3345c8199123245a81590cbd971012904bc96f00e8fcbb96d00a8f4ba96b006,
       0x33c2543a1b662c321d9e4b9439191f2216f0257b25a05a6f1b4b1cfb25195269418c26f31187286e21b5630d1cb4179b2f3f49d43a302a270eca25761fdc5f71,
       0x9732982283296b2882082e9632781e82a94b2481882795b2681c8239532581a81f9432381681b93b228148177a4db84907e79cda84f08a794d984d08678cd884707a784d784b08286cf4453091864f345909d85cf2457099,
       0x32e2326d0f1458be236f04cd0f00518c238700bf0dfb362e44bc51eb2f2a33a30d7d420b294407a411752ffb3e53548a24a22fdd0f5449f93092121a15dd344d,
       0x95525622c2a94d24620c269452361ec3293d2261cc2e9ac1d8310129a41c82f00e99c1b82d00a9941a82b00698c198290029ab3083084e9a32f82e84a99b2e82c8469932d82a84298b2c82883e9832b82683a97b2a824836,
       0x3b5822560e952d2c187461dd24331a4f0d78294d32d34538341c246212ae5c25236210eb0a62304d3d4b48be33532e8915455513239a0ceb09f3359f46c542f5,
       0x9ab216390119a32063700d99b1f6350099931e63300598b1d6310019ad30638c5e9a52f636c5a99d2e634c569952d632c5298d2c630c4e9852b62ec4a97d2a62cc469752962ac4296d28628c3e96527626c3a95d26624c36,
       0x10e043ff344f10af11da33ee33135954263421ea166f4da53bde18c419d333e02a6c5e80224a1eef1fbf484c3cdc1dbf1583293e23e35f22287616ad28b14f5b,
       0x8ed18608bfe8e517606bfa8dd16604bf68d515602bf28cd14600bee8c5135febea8bd125fcbe68b5115fabda8ad105f8bd68a50f5f6be289d0e5f4bde8950d5f2bd287d0c5f0bce8750b5eebca88d0a5ecbc6885095eabc2,
       0x26c3130b0f4b3e17455146bd295c2f8b0c3e4e43273c0b280e693a3842d94e552b3c340407974b152eb5095c05eb459330e705d812b33bdb3a91561a257228d1,
       0x804fb5ceb927fcfa5ccb8e7f4f95cab827dcf85c8b7e7d4f75c6b7a7ecf65c4b767e4f55c2b727ccf45c0b6d7c4f35beb697bcf25bcb657b4f15bab617acf05b8b5d90d1c610c0e9051b60ec0a8fd1a60cc068f51960ac02,
       0x21bb5b8e315b1c8319b12fe023a6488f35661cd214ca604f2d5a1c49159f304d2ef945ee2d7820320b615a032bfc188711d237f337e4406f2bd025d4116254a5,
       0x71cde594b16714dd592b1270cdc590b0e704db98eb0a6fcda98cb066f4d998ab026ecd8988afe6e4d7986afa845035debaa83d025dcba6835015daba282d005d8b9e824ff5d6b9a81cfe5d4b96814fd5d2b8a80cfc5d0b86,
       0x32e92aa304404d1e343e082809c146e1361f0c7a1b733f952f02591d2f3e23bb126c4796364e15061cc3370629cd5a7e316c20741a0f4f1e37f119d518cb37a7,
       0x56ca89009e5564a78fe9e155ca68fc9f1554a58fa9ed77cea5adb46774e95abb3a76ce85a9b36764e75a7b4275ce65a5b3e754e55a2b3273ce45a0b2e734e359eb2a74ce259cb26744e159ab2272ce0598b1e724df596b1a,
       0x36e24437225b22f80b724a6f2abe134513f7409242d6436327ba259308664f012cd905c116903b2d3f614c132d39303c040551682f10023b17893ef8379b537d,
       0x5eab8520a2e5e2b751ea2a5dab651ca265d2b551aa225cab4518a1e5c4b3516a1a5bcb2514a165b4b1512a125acb0510a0e5a4af50ea0a59cae50ca06594ad50aa0258cac5089fe584ab5069fa57caa5049f6574a99029e9,
       0x273e32d516e851862ff818d12110578b358920be2431354721924bf228a31aad12f4583a3404192920123930286f4263261c1ddb0d825529325415991e423cd3,
       0x66cc8540a6e664c753ea6a65cc653ca66654c553aa6264cc4538a5e644c3536a5a63cc2534a56634c1532a5262cc0530a4e624bf52ea4a61cbe52ca46614bd92aa4260cbc928a3e604bb926a3a5fcba924a365f4b9922a32,
       0x27860000222b3ca730a350b036952c010000511e2aff022425f83d942f1e550a3ece2428041d4923322a0ba70d97461d2e2d154a283236a325ff56663b602669,
       0x41c7e4ac9524147d4aa94e3f47c8a893d3ec7b8a693940c7a8a4935404798a29313fc788a092d6b4d155328a69cd054d292694cf54b28e6acce5512866a4cd54f28268ccc544a7e684cb548a7a67cca546a76674c9542a72,
       0x164f49032a031e5a1f9f40f435313d991e7121e70b1e52022ae30f402107449a3f8f3c8321fd26f8074e59722b260b3d238540a036e448202de8292700085c0e,
       0x49c8e4cc9864948d4ca98248c8c4c897e4848b4c697a47c8a4c4976474894c297246c884c096e464874be96a45c864bc966454854ba96244c844b895e444834b695a43c824b4956434814b294a42c804b09464247f4ae942,
       0x26f30f1628e653563805246732d23a6813394b6a2478164a1fde5303314027162f043b61222b4fcf20bd183719864b3e2a1a22472d933f5d2846464b1f481c31,
       0x5249e4ee9ca51c9d4ec9c650c9c4e89be5049b4e69ba4fc9a4e09b64f4994e49b24ec984e29ae4e4974de9aa4dc964dc9a64d4954da9a24cc944d899e4c4934d699a4bc924d49964b4914d29924ac904d098e4a48f4ce98a,
       0x18b445c319ff14871c4d43fb22fc2c1a3a5146191bd74818212514341a823bb41d2d26d4303c423a2b5d56953e2f293500574d212e7b0d6831623e7d076f5353,
       0x2b45445889e2ac5345689a2cc524548962c4514528922bc5045088e2a44f84e88929c4e84c8852944d84a88128c4c84887d2844b846879532a44f91de52aa34f71da54aa24f51d6542a14f31d253aa04f11ce5149f4ea9c2,
       0x2c4a43142e3b4d9b35cb27f0023b551b2769040d3320493727414a122fa92d2b09cf566f205807693c1f3e801336503f1c500d2124ec4446296f29343b82425e,
       0x34c644788de344634768d933c624748d5334614728d132c604708cd3245f46e8c931c5e46d0c63145d46b0c230c5c4690be3045b4670ba2fc5a4650b62f4594628aa2ec584608a62e45745e8a22dc5645c8b22d45545a8ae,
       0x1bc005343c034e14286e3a8a21033157192c555618630c1544cd4ac71e474f6f162a0f76240c39311d1e31c23f8950ac14f7449d23ff08f52042353317662cb4,
       0x3ca7449911e3c27349711a3bc724949163b4714929123ac7049090e3a46f48e90a39c6e48c9063846d4868fa3946c48a90238c6b4888fe37c6a4848f6374694828f236c6847c8ee364674808ea35c6647e8e63546547a8e2,
       0x1bec528e14be07e846e74e3e10214dcd1b87012f2bfc38e80e04321f2bbb481e3413417e2bbc2c6804655c381ff60b5c36194bf529b83eb127092c650c845dc5,
       0x21c3e42d0452143d42b04120c3c42903d1f43b4230312043a4270391fc394250351ec3842102d1e43741f0291dc368190261d43581d0221cc3481b01e1c43381701a1bc328150163e27749f12a3da7649d1263d27549b122,
       0x1f7a2a1d0b3a61751cb7091d32184cfd367238c51eea2e051243634c14490be73b445218335c364f197c28a216d758a8103b0be03f29454b2fa3378412e42c3f,
       0x27a4a4450762724944307226a4844106e2624743f06a25a4643d0662544543a86124c4443885d2444343685923c424348552344143285122c4043104d2243f42f049,
       0x3d75353b12fc24a51c8661ba12180f7d39f04ac13a14374a0aa82c391ab5593c16e8047a41ab486836f734cb071232a51d39563e18cd08102ab74be439023bbc,
       0x0,
       0x2c29512a3de22d2e171f216c1a7c5e56160b138c348a5064]
    premises 310 300 4 data → attained 310 300 10 9 data := by
  intro data
  exact attained_by (m:=5) data (by decide) rfl rfl rfl (by decide) (by decide) rfl

theorem code_368_8_11 :
    let data : List Nat :=
      [0x1000000000000000000000000000000010000000000010000000000010000000000000000000000000101001,
       0x800000000080000010100,
       0x80888898950,
       0x108009989810,
       0xadb439beb6ead3429bcb6aacb419bab66ac3409b8b62a1b2b9b6b5ea132a9b4b5aa0b299b2b56a03289b0b5295b139aeb4e953129acb4a94b119aab46943109a8b4289afb5a6b3d892fa5a4b3988af95a2b35882f85a0b31,
       0x253727384716427f1dcf52395464166e272f2aff41bc481c260051b85488126035a4482e28413488267255b054be0e5328663076458a346919d2518c46e51c4e,
       0xa3d2f455099a352e45709da2d2d451091a252c453095aed4745b0a9ae5464590adafd4545d0a1af54445f0a5afa3245c819af23345e81daea3145a815ae230458811adce39bf00ead4e29bd00aacce19bb006ac4e09b9002,
       0x2eb816294ccd51b720f03c56306424e824b721a64b524286194849963c061e841d9c25714fcb3bc7141f525c4641204f20f7232d505f421016914f2250d11859,
       0xb3b6381e82eb336281c82ab2b6181a826b2360818822b135e81481fb1b5f81681bb0b5d812817b035c8108138bcff84507a8b4fe84707e8acfd8410728a4fc84307697d1744d0899751644f08d96d154490819651444b085,
       0x3323452d2c282ef52de350b04d7f11f548970bfb3bb94b992b5445a62b4437393e7510783cf7561b271e3f212f85315437e413154a80560223363f9d2c2424c8,
       0xb1d5f696d16b155e694d12b0d5d692d1eb055c690d1ab7c1b82f00eb741a82d00ab6c1982b006b6418829002b7b6b82e84eb736a82c84ab6b6982a846b6368828842b5b6782683eb536682483ab4b65822836b4364820832,
       0x21831f2b4e1a458215854b384e1d1fb428452396494b46041a494d8453e91e853fba4b9e293a27862781467454461a7b3bbd44a02b352b0b29db50a050f31447,
       0xb7b5b6af00db735a6ad009b6b596ab005b63586a9001b7d6b6aed4eb756a6acd4ab6d696aad46b65686a8d42b5d676a6d3eb55666a4d3ab4d656a2d36b45646a0d32b3d6369ed2eb356269cd2ab2d6169ad26b2560698d22,
       0x34ab10a445874f1318dd4486396026153138195b4cf34d381601473a3b32227a239a176f4b2b499c14a443733f2c23631e411cc15214464f123248ec4778242d,
       0xabd5367eceeab55267cceaaad5167ace6aa550678ce2a9d4f676cdea954e674cdaa8d4d672cd6a854c670cd2a7d4b66ecc6a754a66ccc2a6d4966accea6548668ccaa4d47666cbea4546664cbaa5d45662cb6a5544660cb2,
       0x33b04c192f0421172d8f41ca4d241a0e2f3b456b2e2228442fa84c484d4816012399463f329733f333945328467c11973be613ba3ba1526e1d2f4ab02f152c2f,
       0x9dd37646c769d536644c729cd35642c7e9c534640c7a9ad3363ec6e9a53263cc6a9bd3163ac669b530638c6299d2f636c5e9952e634c5a98d2d632c569852c630c52add57686cfead556684cfaacd55682cf6ac554680cf2,
       0x22021b2752474c1312ad3c334c6e24e81f66180d4f37496a14fa3f7552ae265d45d6481d275f1e981c2946c8541d22913db648212afe209421b74b6a50751c64,
       0x8fd1b60ec0e8f51a60cc0a8ed1960ac068e518608c028dd17606bfd8d516604bf98cd15602bf58c514600bf1a1d3f656c9ea153e654c9aa0d3d652c96a053c650c929fd3b64ec8e9f53a64cc8a9ed3964ac869e538648c82,
       0x18d1409138cc2dae35f94fea393616e934f815e43db54f1e1152411f3d6527212e0611ce428e564a0d114639424e2a4f27a41709503d4f960f6739dd497e27b2,
       0x81cff9d6b9e814fe9d4b9a80cfd9d2b96804fc9d0b9295d27626c3e95526624c3a94d25622c3694524620c3293d2361ec269352261cc2292d2161ac2e92520618c2a90d1f616c1e9051e614c1a91d1d612c169151c610c12,
       0x39c64efd2ee71cb01f313fe94a6a2165317d48ba36ea22df29a142204ace1d5c256e49e2320229642bc24d21455e188f1ffb47d435452bc92faa54533feb1440,
       0x89d0f5f7bd68950e5f5bd288d0d5f3bde8850c5f1bda86d0b5eebce8650a5ecbca87d095eabc6875085e8bc285d075e6bbe855065e4bba84d055e2bb6845045e0bb283d035debae835025dcbaa82d015daba6825005d8ba2,
       0x262b0f1047d852f5074d3eea4fc7314722e1136e505653b20b673937523e2a6647c04bb2260b1ac3158d39594e6e2870419e4f312ada1c851bbb3dd6501d233a,
       0x6fcdb566abe6f4da564aba6ecd9562ab66e4d8560ab26dcd755eaae6d4d655caaa6ccd555aaa66c4d4558aa26bcd3556a9e6b4d2554a9a6acd1552a966a4d0550a9269ccf94ea85694ce94ca8168ccd94aa89684cc948a8d,
       0x1c7342c5325a2e832d6c57d63d52178610f6451e3698346c354656b73a720ff209e443b444532dd237bc53822fe10ade29510c83468856c304023c8948622df4,
       0x77ceb586afe774ea584afa76ce9582af6764e8580af275ce757eaee754e657caea74ce557aae6744e4578ae273ce3976ade734e2974ada72ce1972ad6724e0970ad271adf56eace712de56caca70add56aac6702dc568ac2,
       0x43bb4b902b6b188213ca35ba446f26dd39ad482032cf1dc61d813a43433622fe2d6048fb37ff1ef82b013e58412f1f7b25a142d5330221d2297a49d942df1bcb,
       0x524a38f69dd52ca28f49d953ca18f29d5534a08f09d17ccf759b32a7c4f659932e7dcf559f3267d4f459d3227bcf3594b1e7b4f2596b1a7acf1592b167a4f0590b1279cef58eb0e794ee58cb0a78ced58ab06784ec588b02,
       0x3bea4c132fa1393a573f2c08098124e00b37441d59fe060f372a4f5a2d3e4e2e57b8221e0ef4086331b44ba72b8d498d4f5226ea130c0eb435e546772a62,
       0x5bcb3516a1e5b4b2514a1a5acb1512a165a4b0510a1259caf50ea0e594ae50ca0a58cad50aa06584ac508a0257cab5069fe574aa5049fa56ca95029f6564a85009f255ca74fe9e6554a64fc9e254ca54fa9ea544a44f89ee,
       0x24e43bea3e562b2227824d544158180b17de3ca735dd3075296b586a40ec0d400d4b41853a6135c12ff85bb83791097407b43ae03dd532a6395b5d7131d103d9,
       0x63cc3534a5e634c2536a5a62cc1532a56624c0530a5261cbf52ea4e614be52ca4a60cbd52aa46604bc528a425fcbb526a3e5f4ba524a3a5ecb9522a365e4b8520a325dcb751ea2e5d4b651ca2a5ccb551aa265c4b4518a22,
       0x492559d52a1310800eeb2f4248c831fd43d252972afa147a15c731fb3ca22ed037a44b9836171b631ddb364c35b727d12f773e563a7429fa206a43d33ed21b98,
       0x3e47b4a693e3ec7a4a493a3fc794a29363f4784a09323dc7789e92d3d47689c9293cc7589a9253c474898921662cb54727e66aca54527a67ac9543276672c8541272654c753ca6a65cc653ea6e64cc553aa66644c4538a62,
       0x3fac58f031bc1372232b2ab62ee6359e023d388949393603406b64c02a0501ab412d5cc52ac005a8047033724c803857451e5de6280808ab0aed2e8b4ff1364f,
       0x47c8b4c697e4748a4c497a46c894c2976464884c097245c874be96e454864bc96a44c854ba966444844b896243c834b695e434824b495a42c814b2956424804b095241c7f4ae9464147e4ac94240c7d4aa94a4047c4a894e,
       0x9c4358344013ff03c6164b02dd80308407f60bb2f2106e10c7b32804605388c446261dd2d250dd810cc2ba84187344d3bde5a4c31180ebd16fb2e1d39ad31c7,
       0x4fc9b4e69be4f49a4e49ba4ec994e29b64e4984e09b24d4974dc9aa4dc964de9ae4cc954da9a64c4944d89a24bc934d499e4b4924d699a4ac914d29964a4904d099249c8f4ce98e4948e4cc98a48c8d4ca9864848c4c8982,
       0x38626554344f070c14bf2aba37c73d6f3d505e3e3b9008e51ddf3247342a3b9b48fe5f13373a0d7f24ed2e542d4f3ab9039a4092475b3dc134a663c1308b0000,
       0x2a45345689e2ac5245489a2bc514528962b45045089229c4f44e88e2944e44c88a28c4d44a8862844c44888227c4b84687d2744a84487926c498428752644884087151a9f4ef1ce5129e4ed1ca50a9d4eb1c65029c4e91c2,
       0x3fd2533d44f20dc824e2325830ff39160afe3d3e3a8d39c82e505f6d33e80b2d0efb3dd741f7385032575f0035d50344112032ab3bd33d99363e6009391505b0,
       0x33c634748de334624768da32c614728d6324604708d231c5f46e8cd3145e46c8c930c5d46a8c53045c4688c12fc5b4670be2f45a4650ba2ec594630b62e4584610b22dc5745e8a62d45645c8a22cc5545a8aa2c4544588ae,
       0x17d335763e893aa029f95fa93f95096c12f82f14406a3e292c5a62f93e0705ad19d431f335ac40e630ba62b9410202ec3a0d6163428f06ac1fb52cc036b93879,
       0x3ba7349711e3b27249511a3aa714931163a27049111239c6f48e90e3946e48c90a38c6d48a9063846c48890237c6b4868fe3746a4848fa36c694828f6364684808f23546747c8ea35c6647e8ee34c6547a8e6344644788e2,
       0x1c272ea63fbd449e2bec5b9748d307e4215d34533dbb4124317457f64c350a2236d05a594a190fbe2be132f731c9418119a6390b3e4836a527e75c2e3ce70cb9,
       0x21c3f42f04d2143e42d04920c3d42b0452043c4290411fc3b42703d1f43a4250391ec394230351e4384210311d43741d0291dc3641f02d1cc3541b0251c4344190211bc3381501e1b43281701a1ac318130161a430811012,
       0x27c8392839b2410431c84fa351211028214838594125304e21c1531543f114c419eb2b544af63c07200d5a2b427910fe18f0276643c53be824135ad4453609bc,
       0x25a4743f06e2524643d06a24a4543b0662424443906223c4343685d2344243485922c4143285522440430851,
       0x1d7b29784cae33e61eec4e58495a17d1213027384d8d3f2622e24f3d49e213cc216a305443bf44a322a0570a51580c1b24c8367437c6448e2b4c54674db60de7]
    premises 368 360 5 data → attained 368 360 8 11 data := by
  intro data
  exact attained_by (m:=4) data (by decide) rfl rfl rfl (by decide) (by decide) rfl

theorem code_372_12_9 :
    let data : List Nat :=
      [0x1000000000000001000000000000000000000000000000001001041,
       0x40000000000040000000040040,
       0x1040410410450240,
       0x10000451411000,
       0xacb3b9b6b56ac33a9b4b52abb399b2b4eab3389b0b4a9eb1f9aeb469e31e9acb429db1d9aab3e9d31c9a8b3a9cb1b9a6b369c31a9a4b328fb015a2b2d8f3005a0b298eaff59eb258e2fe59cb218dafd59ab1d8d2fc598b19,
       0x1be027c3153d0c9b655717d426034e0e141a2f743e590f4744953bf10d290cad6514103629a74c6e32b30fba46e232c2226d2d94139a059e53e2192d2d094a5c,
       0xb053f4730c1afd3e4770c9b0a40474829b023f472825afa4147682daf23e470821aea3d46e81dae23c46c819adce39bb016ad4e29b9012acce19b700eac4e09b500aabcdf9b3006ab4de9b1002adb3d9bab5ead33c9b8b5a,
       0x504116aa329d43193ada080a4c943d4617772d3817f3106c57161ba429d647e03f6d098b48973c891b3f2bc419db085964b61e2d35014ae33b9b12414c474151,
       0x92d0785b09e9250685f0a691d0585d0a29150485709690d038550929050285909aa1d254670b5a152446b0bda0d234690b9a05224630ad9fd214610a99f5204650b1af5434710cdaed4246f0d5ae54146d0d1b0d404750c5,
       0x4ff112713d76592608a51dbd23a725833e201dfa3b9a321749b10df943d74b4e0eda26a520542201410916ed3a2335df3e130595484a4094144e2aad196c140c,
       0xb8b6b836856b836a834852b7b6983284eb736883084ab6b6782e846b636682c842b5b6582a83eb536482883ab4b63826836b4362824832b2b5f81e82fb3b6182282bb3360820827b235e81c823b1b5d81a81fb135c81881b,
       0x40903c6f15f408c362921abb226a54c218ba253540dc1afa3dfd394e09f206cb5ad615a8307c55a05b6a11c93099519406b216071fba26833a2a1d1b3e243541,
       0xb4d63696d16b4562694d12b3d61692d02b3560690cfeb2d5f68ecfab255e68cd0eb1d5d68ad0ab155c688d06b9c2383b016b9422839012b8c2183700eb842083500ab7c1f833006b741e831002b9b6d83a85eb936c83885a,
       0x58382392308346914206066f49a5446610692e2a1c98058963ec22572cc0451014f126aa41a80cf043e73ff1182c04cd5ccc1d34275b51d119ca21223fc01315,
       0xb9b5b6ab015b935a6a9011b8b596a700db83586a5009b7b576a3005b73566a1001b9d6d6aad3eb956c6a8d3ab8d6b6a6d36b856a6a4d32b7d696a2d2eb75686a0d2ab6d6769ed26b656669cd22b5d6569ad1eb5564698d1a,
       0x4d30037249734fc30aa325441a7e19584c1817eb33d93f0643e002c747c948000ca72cd41d9f16ab4fca1ab12fed400f3fe601f8459d43a0106a2a3b20860c71,
       0xa9d4d66acbea954c668cbaa8d4b666cb6a854a664cb2a7d49662ca2a7548660c9ea6d4765ec9aa654665ccaea5d4565acaaa5544658ca6a3543656c96a2d42654c92a2541652c8ea4d40650c8aa453f64ec86a3d3e64cc82,
       0x3625352c11120cba544715232cd6577a2476218a41a91ff739fb39ec03270f7b57ea078436155b27546f104b3d764df701631ee21cd023e2488319d235fd3939,
       0x9852761ec2697d2661cc2295d2561ac1d95524618c1994d23616c1594522614c1193d21612c0d93520610c09add5567acdead554678cdaacd53676cd6ac552674cd2abd51672cceab550670ccaaad4f66ecc6aa54e66ccc2,
       0x5bdf2556263e460115ef2208434111093f99405f1f9a03075fd8262b22fd50be1e9e1e7c448f18eb3c843d1614f401bb60a71e33266c4a0d1adf1d5e44651cf8,
       0x9ed3763ec669e53663cc629dd3563ac5e9d534638c5a9cd33636c569c532634c529bd31632c429b530630c3e9ad2f62ec3a9a52e62cc4e99d2d62ac4a9952c628c469752b626c3696d2a624c3296529622c2e98d28620c2a,
       0x460f063247d34c0d077e28c11d7612a5503d1eb92c00411445a70da04155440a0bb2290820e3105654bc2180282e4271123723a9444009d343cc4740235f0991,
       0x8a5115f2bce8cd105f0bca8c50f5eebc68bd0e5ecbc289d0d5eabbe8950c5e8bba88d0b5e6bb68850a5e4bb287d095e2bae875085e0baa86d079deba6865069dcba285d059dab9e855049d8b9a84d039d6b96845029d4b92,
       0x329f33290eaa182761f70db532c84e3a21bb18834bc72006320f383b04d81cc158a901a23e0e52374a1606074623521904d720de1e4e1a894bf21bf930fd3c24,
       0x69ccd53aa5e694cc538a5a68ccb936a49684ca934a4567cc9932a41674c8930a4d66cc792ea55664c692ca518fd19603be28f518601bde8ed175ffbda8e5165fdbee8dd155fbbea8d5145f9be68b5135f6bd68ad125f4bd2,
       0x58441f84216747c322111c8e485a1ddc37603d071d4d0a345bea214522594c62264d1dee3f2523253620311e113c08d15e7a14392e834e1e258619f4459e20d7,
       0x71add55aa9e712dc558a9a70adb556a96702da554a926fad9552a8e6f2d8550a8a6ecd754ea866e4d654ca826dcd554aa7e6d4d4548a7a6ccd3546a766c4d2544a726bcd1542a6e6b4d0540a6a6accf53ea666a4ce53ca62,
       0xdbd22e047ee02993e6846db212a144c53de257723b742d813231b7c475c114f3cad432f26a6072d574027b31fd5440616f91d09449b14dd39e7403120180752,
       0x79ced57aade794ec578ada78ceb576ad6784ea574ad277ce9572ace774e8570aca76ce756eac6764e656cac275ce556aabe754e4568aba74ce3966ab6744e2964ab273ce1962aae734e0960aaa72cdf95eaa6724de95caa2,
       0x2e223942064b11d053f807ee3a5c508b2828138e490a23042d113d2b0c2a1b3f517f01e2447f55d14b0b0000421c528a067924ce24310df550e022ba29253e32,
       0x4d4918c296d4cc908c09697f4fb59130e7ecfa58f3167e4f958d31280cf859730a804f75953067fcf65933027dcf5586afe7d4f458aafa7ccf3588af67c4f2584af27bcf1582aee7b4f0580aea7acef57eae67a4ee57cae2,
       0x5fe0221d1f4e4f0e29921b88407a27192d7431b119260caf618116f4297955362d671cda474226aa2a263a000da01446588b0b6c385a57d327de0f994cfe23e1,
       0x53ca14e29ae534a04e09aa52c9f4de9a65249e4dc9a251c9d4da99e5149c4d899a50c9b4d698a5049a4d49864fc994d29824f4984d098e4ec974ce9964e4964cc9924bc958ca97d4b4948c89794c4938c69754dc928c4971,
       0x933219d4c121140365147022a5b08d34b7a27a11c5a3c0216481929488f15c636a7429f27140b3755612ca01cd1400924d915f7431b24022f3535591d1c0ea7,
       0x5bcb15029ee5b4b05009ea5acaf4fe9e65a4ae4fc9e259cad4fa9de594ac4f89da58cab4f69d6584aa4f49d257ca94f29ce574a84f09ca56ca74ee9c6564a64ec9c255ca54ea9be554a44e89ba54ca34e69b6544a24e49b2,
       0x25303f11038c18ea4d6a0c5d41744e8f00421b23508c05d23bc24a4a28cb178d4fef26ac26423b270c451f324d6508573a57467f2ac90cdc515d2d3420de3ff6,
       0x652c152322e64ac052122a61cbf51aa1e62cbe51ea26624bd51ca22614bc518a1a60cbb516a16604ba514a125fcb950ea0e5f4b8512a0a5ecb7510a065e4b650ca025dcb550a9fe5d4b45089fa5ccb35069f65c4b25049f2,
       0x4cf72e3823553843127d174650ec0a7831074a972ed90e734fdf310a206c356f0f971d21491e09f63fcf4aa9331113ee46262c88216b3182247611ec52ea2969,
       0x33c6546a8be334644688ba344634668b635c624648b2354614628ae34c604608aa32c5f85e8a53245e85c8a131c5d85a89d3145c85889930c5b8568953045a85489163ac552b23e632c452923a642c352723665ac2525232,
       0x2bff14de4e682a6e2b243612000016cf5af004f53fe155ea2e100a7953e0306422563c300ae40fdd5596043d3652502b0338143b57b8134038934cce2ba610dd,
       0x3dc7548a8fd3d4744888f93cc734868f53c4724848f13bc714830ee3b4704810ea3ac6f47f0e63a46e47d0e239c6d47b0de3946c4790da38c6b4768ca3846a4748c637c694728c2374684708ce36c6746e8d63646646c8d2,
       0x1f6c395d0ad317635f0b104f306c59ad0eeb105f54900c3e3baf558335491753499b35bd1c843688130c1f6450d50e81380853d2390218f441582ce1230d2991,
       0x45c854aa93e454844a893a43c834a292e44c824a6936444814a4932434804a092a42c7f49e9264247e49c92241c7d49691e4147c49a91a40c7b4989164047a4949123fc7949290e3f47849090a3ec7748e9053e47648c901,
       0x407031eb1a9e2fc42ca218df4a0a2b69273d372d09b20acb625008b1334e5e0f2f47127b4bfa322a2454345707cd19e15eea067833f657b531ea0bc0518d34bb,
       0x23c4181f02e2344082302a22c3f8210262243e81d02221c3d81b01e2143c81901a4aa8f4bf1664a28e4bd16249a8d4bb15e4928c4b915a48a8b4b71564828a4b515247c894b294e474884b094a46c874ae946464864ac942,
       0x35c10d1043fa2ff42553306804430bbb5f0a0b152f4a5e66388d14ec4da735db1d85329a11721372578217b43a1c5b7809c5139c5bb108ef37cd5ed23ce51a1c,
       0x2bc5144286d2b4504408692ac4f43e8652a44e43c86129c4d43b05d2944c43905928c4b4370552844a43505127c4943304d2744843104925c4742b03d26c4642f0452644542d0412544442903924c4342703524442425031,
       0x181729370667087558450f5b2c815b792fea167c44022918293d2f51156f13c062341309292e59333654118749112f58283b333e076f0e075bf40da325d156f6,
       0x2fa5945308e2f25845108a2ea5744f0862e25644d0822da5544b07e2d25444907a2cc534468752c452444871,
       0x5ac619db2b04502539620ede46883862199d33b20d5208c55eae19ac2d1a53813c1f0be44b3a39741f252aa90e2e04e9664913f8340653ab3cff160f423638a6,
       0x0,
       0x36f60932435b34c11e852eab13400ff9]
    premises 372 360 4 data → attained 372 360 12 9 data := by
  intro data
  exact attained_by (m:=6) data (by decide) rfl rfl rfl (by decide) (by decide) rfl

theorem code_384_6_13 :
    let data : List Nat :=
      [0x40000000001000000000040000000000000000000000000000000041049,
       0x8000000008000000008000008208,
       0x4882492cb18,
       0x4100b65940,
       0xb5ced9d5002b6b589d8ba6b63579d6ba2b5b569d4b9eac3439d2b9aabb429d0b96ab3419ceb92a1b2e9ccb8ea132d9cab8aa0b2c9c8b86973199c6b8296b189c4b7e963179c2b7a8cb045c0b758c3035beb718bb025bcb6d,
       0x200c29a13de5226a1c2f55bb18572ac644541f9c1a5f506d11a72a914c5e20891a454c610da829fc1a20485a506321000a3927dd322f2d3c2c163db818c126c1,
       0x9851b44107597d1a43f071a3531443079a2d30447081a252f44507dadd46449085ad54544d08dacd4444b089b855b451091b755a44f099b7d59453095b822b450811b7a2c452815b722a44e80db6cef9d900ab64ee9d7006,
       0x2186542a457e2a831e9a14641df6524043152dbe26282014214e5023362b2cc52bf221402c254cfb27d5286b2f57237828404be3225f2653396a220524ca4e15,
       0xbe37982283abdb78820836bd37781e832bcb7681c82ebc37581a82abbb74818826bb373816822bab7281481eba37181281ab936f80e817b9b70810813b8b6e80c80f8e5078370628dd0683b06a8d50583906698d1c43d06d,
       0x213b4c2b46bf1c5d0a252bfb1b9c42c54ac41cd206a129b61daa4a4c52cc1dc006b2219e0c782090210e483251ff24b710341a671dc94e4549862afa17401b1a,
       0xbd5776cad8abcd766c8d86bc5756c6d82bbd746c4d7ebb5736c2d7abad726c0d76ba5716bed72b9d706bcd6eb956f6bad66b8d6e6b8d6abfc1782900abf416827006bec15825002bfb7c828846bf37b826842beb7a82483e,
       0x348c307929bd1a6628ff53eb2bc2276d2ea21d4b25e75685241a29fb333a2497253952751c5a2b4a38471e2328614fed14ec2cee40501f2024a74a0a0e7c3205,
       0xb1d6069cd2eb155f69ad2ab0d5e698d26b055d696d1eafd5c694d22af55b692d1aae55a690d16aed5968ed12bfb6d6d5009bf36c6d3005beb6b6d1001bfd7c6d4d9ebf57b6d2d9abed7a6d0d96be5796ced92bdd786ccd8e,
       0x4ec81d4902c02281247345fe49f423c909161e590cdd18212bde49004b92277f1082165e2c45510344b031751ade15e72ce454ff3b0d2cef22711a3a2a0157d6,
       0xa654966ecd2a554866cccea5d4766accaa4d46668cc6a4545666cc2a3d44664cbeb6d6a6b0d56b65696aed52b5d686acd4eb55676aad4ab4d666a8d46b45656a6d42b3d646a4d3eb35636a2d3ab2d626a0d36b256169ed32,
       0x333a1c663016525819472eb536b31a54280847d911892f262f8c4aad3ab41ae70aa230c827dc43d1452718a5071932c0244a41f0492d191903be2c8b27b23fc4,
       0x9ad32640c769a53163ec7299d3063cc6e9952f63ac6aac555686d02abd54684cfeab553682cfaaad52680cf6aa55167ecf2a9d5067cceea954f67aceaa8d4e678ce6a854d676ce2a7d4c674cdea754b672cd6a6d4a670cda,
       0x945164512fc0f72340d51913cd5295516d2116c322c55cf36f333b61e59105d339759992bfd2b77259713f930765c2f276b2c85306319852f1058651fa22da7,
       0x8f51b612c198ed1a610c15a1d4065ccaea153f65acaaa0d3e658ca6a053d656ca29fd3c654c9e9f53b652c9a9ed3a650c969e53964ec8e9dd3864cc929d53764ac8a9c536648c869cd35646c829bd34644c7e9b533642c7a,
       0x3d2017aa0aea34d12b4441a7412318280395309630fc43fa42bb1be300002e152d27453345f023530288268b325f47c7478c270b05791c8731164e6a41752a09,
       0x9752b632c5a96d2a630c569652962ec5295d2862cc4e9552762ac4694d26628c4a94525626c4293524624c3e93d23622c3a92d22620c369252161ec3291d2061cc2e9151f61ac2a90d1e618c269051d616c228fd1c614c1d,
       0x1dc10c5e379b58cf2a712f3528b70db73a2c555223a72dff30021166362455081cdc30963390135735e94df915db30dc35cd49ed391f17171261331b34f544a8,
       0x8bd14605c028b513602bfa8a512600bf68ad115febf289d105fcbee8950f5fabea88d0e5f8be68850d5f6be287d0c5f4bde8750b5f2bda86d0a5f0bd6865095eebd285d085ecbce855079eabca84d069e8bc6845059e6bc2,
       0x8b2a12335540b03f642633067c25ab387e42b33f102d4808e01a4e39d14a8c3c4131400b7012da387b51463ab934fc0f190e51166d0d503ba45917333f3525,
       0x75ce8588b06754e7586b0274ce6584afe744e5582afa73ce4580af6734e357eaf272ce257caee724e157aaea71ce0578ae6714df576ae270cde574ade704dd972ad56fcdc970ad16f4db96ead98cd16609c068c515607bfe,
       0x3ca85221197132c03b414e5433380b42160334e43c6547643a1210220ec3360e386846c03b9f13e807c6375e31083cdc3eb71b67038434a12f1c40683c4a1eb3,
       0x7dcf85a8b467d4f75a6b427ccf65a4b3e7c4f55a2b3a7bcf45a0b367b4f359eb327acf259cb2e7a4f159ab2a79cf0598b26794ef996b2278cee994b1e784ed992b1a77aec590b16772eb58eb1276aea58cb0e764e958ab0a,
       0x3dfe4b1a365d37b60f73125a3f414ef12ce9326912d60b6740a752bd31be38e2167c08fd1d1804513e2b55ef28473461249c0810422656a420b131ff2f810952,
       0x5ecba52ca4e5e4b952aa465dcb8528a425d4b7526a4a5bcb6924a3d5ccb5922a395c4b4920a35825015bb366815005b736a81cff5b936280cfe5b2b5e804fd5b4b5a7fcfc5b0b567f4fb5aeb527ecfa5acb4e7e4f95aab4a,
       0xfb23e173ead3ff4379b13570b6a392236f83eee3573213503f038a734d63b7e3735258b07292eb43af73e5938b129a70a1623d33c7c4359387f30040c8d1c2b,
       0x66cca54ca8e664c954aa8a65cc8548a86654c7546a8264cc6544a7e644c5542a7a63cc4540a76634c353ea7262cc253ca6e624c153aa6a61cc0538a66614bf536a6260cbe534a5e604bd532a5a5fcbc530a565f4bb52ea52,
       0x26af30ab19b6068b489f5422244433e62076021327ea05ab44a253711dbc389a433f4f9c2f18054a16b538dd42084b40366c08ca12a83726406f4789370d0d70,
       0x6dada56d2ce6ead956b2ca6e2d85692c66ccd7564abe6d4d6566ac26c4d5562aba6bcd455eab66b4d3560ab26acd255caae6a4d155aaaa69cd0558aa6694cf556aa268cce554a9e684cd552a9a67ccc550a96674cb54ea92,
       0x3c3638b52e6f2eaf0da22e1238d53ae930d931ed1013227a422d3dee2f4735a8138a1cae441a45862de53a1b1356137a45de4c872b6d36e819e00b32473a5056,
       0x4fc9c4f09d64f49b4ee9d24ec9a4ec9ce4e4994ea9ca4dc984e89c64d4974e69c24cc964e49be4c4954e29b64bc944e09b24b4934de9ba49c924dc9ae4ac914da9aa4a4904d89a64948f8d69a148c8e8d499d4848d8d2999,
       0x1a2536bc4aba494d2b89035b16e83ce546bf489532ce06fa0f5c3a0f441e417b33750f4c0ce64107409b437f33d6176108f6401b3eab3bea319020160bc53d2a,
       0x584ac512a1a574ab50ea1256caa50aa0e564a950ca0a55ca8508a06554a7506a0254ca65049fe544a55029fa53ca45009f6534a34fe9f252ca24fc9ee524a14fa9ea51ca04f89e65149f4f69e250c9e4f49de5049d4f29da,
       0x2c0d0b6d0d12450e46433dc12fc30d5c0920442947c83a003023157c0df34a3e403a38302cc417b712d14ab449d94d402124367123ef00004c0150ac27a301a2,
       0x37c6e49491e38c6d49291a3846c4909163746b48e91236c6a48c90e3646948a90a35c688889053546788690134c668848fd5b2b351f2325aab251d22e5a2b151b22a59cb0518a26594af516a2258cae514a1e57cad510a16,
       0x4a7736e9293615c90863505642b234fa2237163315fe57254de34d0b1d8f349020ba061c4ec549171b603eb02436040a511c45ca2ba4076713423b254c354139,
       0x40c7e4b495e4047d4b295a3fc7c4b09563f47b4ae9523ec7a4ac94e3e4794aa94a3dc784a89463d4774a69423cc764a493e3c4754a293a3bc744a09363b47349e9323ac7249c92e3a47149a92639c704989223946f49692a,
       0x125c556d49124546223c3a541d55085a4d1d452a1a573ac721220a22503d418e13943f2c285009b24ea33dd72c570f84107b42e54c9f3a552c95138e06794883,
       0x21c408388652143f83686147a8c4d11964728b4cf19246a8a4cd18e464894ca98a45c884c8986454874c698244c864c497e444854c297a43c844c097642c834bc96e434824be972424814ba96a41c804b69664147f4b8962,
       0x1efa408821b90e224e8136c117d640d325580ff050aa3a2d0a80482728f711c0528c369725d5180307084c8650ba32fa21f8122b09e654764b212eb41b1b19ee,
       0x29c504590a62944f4570a228c4e45509e2844d45289627c4c4508922744b44e89a25c4a44c88e26c4944a88a264484488862544744688224c4644487e2444544287a23c444408762344343e87222c4243c86e2244183a869,
       0x4cb6327c12e54eae228b1e444f242f400c5151361eee1c73532f2f701a401ddf0deb54e951942bb91429187f152951fe4829415425c838231a640f864a4f3da7,
       0x31c604788e63145f4768e230c5e4748de3045d4728da2fc5c4708d62f45b46e8d22ec5a46c8ce2dc594688c62e45846a8ca2d4574668c22cc564628be2c4554648ba2bc544608b62b45345e8b12ac5245c8ad2a45145a8a9,
       0x17ce21154f9927f90eec4e2413c520b853cb28560fe71e70148c471c43bd3a3225d43c2e16da157a46b3357122653e5e1ed6186a48b431f014814317260c1c0c,
       0x1bc344210351b43341f0311ac3241d02d1a43141b02919c3041902518c2f41501d1942e4170211842d41301917c2c80f0161742b81101216c2a80d00e342654830fa33a644810f63326347f0f232c6247c8ee3246147a8ea,
       0x16c44a710da825ba3eb13477297e3a77157a246140ae30f91ecf3c7f1d87203d43882694182344da22c7224d471c2e38108647251f1823f64d8a2b740b094d18,
       0x20a3e43505e2023d43305a1fa3c4310561f43b42e8511ec3a42c84d1e43942a8491dc384290451d4374270411cc3642503d1c435423039,
       0x34b4290120e244191cc427443b5c25911d874655260f24aa41ea22df189154091b15237448592014107e51dc151028674dfa243f16e14e6e11ae263054682177]
    premises 384 378 6 data → attained 384 378 6 13 data := by
  intro data
  exact attained_by (m:=3) data (by decide) rfl rfl rfl (by decide) (by decide) rfl

end QldpcCongruentProof
