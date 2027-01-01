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
namespace Strips

/-- An edge uses just one of the two axes. A site may carry both. -/
def axisPiece (n : Nat) (a w : Operator) : Prop :=
  ∀ i, i < n →
    (a.1 i = false ∨ a.1 i = w.1 i) ∧ (a.2 i = false ∨ a.2 i = w.2 i)

def axisSize (n : Nat) (a : Operator) : Nat :=
  scan Nat.add 0 (fun i => pulse (a.1 i) + pulse (a.2 i)) n

theorem localSplit (u x : Bool) (a : u = false ∨ u = x) :
    pulse u + pulse (toggle x u) = pulse x := by
  cases a with
  | inl off =>
    rw [off,toggle_absent]
    exact Nat.zero_add _
  | inr eq =>
    rw [eq,(toggle_zero x x).mpr rfl]
    rfl

theorem addFour (a b c d : Nat) : a+b+(c+d) = a+c+(b+d) := by
  rw [Nat.add_assoc,← Nat.add_assoc b,Nat.add_comm b, Nat.add_assoc, ← Nat.add_assoc]

theorem edge_split {n : Nat} {a w : Operator} (h : axisPiece n a w) :
    axisSize n a + axisSize n (plus w a) = axisSize n w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨x,z⟩ := h n (Nat.lt_succ_self _)
    change axisSize n a + (pulse (a.1 n) + pulse (a.2 n)) +
      (axisSize n (plus w a) + (pulse (toggle (w.1 n) (a.1 n)) +
        pulse (toggle (w.2 n) (a.2 n)))) =
        axisSize n w + (pulse (w.1 n) + pulse (w.2 n))
    rw [addFour,ih (fun i hi => h i (Nat.le.step hi)),addFour (pulse (a.1 n)),
      localSplit _ _ x,localSplit _ _ z]

theorem subCost (a b x z : Bool) (u : a = false ∨ a = x) (v : b = false ∨ b = z) :
    pulse (a || b) ≤ pulse (x || z) ∧
    pulse (toggle x a || toggle z b) ≤ pulse (x || z) := by
  cases x <;> cases z
  · have ha : a = false := Or.elim u (fun h => h) (fun h => h)
    have hb : b = false := Or.elim v (fun h => h) (fun h => h)
    rw [ha,hb]
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  all_goals cases a <;> cases b <;> exact ⟨by decide,by decide⟩

/-- Unlike the number of axes, the number of occupied sites need
    not split additively. Both subwords remain inside the budget. -/
theorem piece_cost {n : Nat} {a w : Operator} (h : axisPiece n a w) :
    mass n a ≤ mass n w ∧ mass n (plus w a) ≤ mass n w := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨l,r⟩ := ih (fun i hi => h i (Nat.le.step hi))
    obtain ⟨x,z⟩ := h n (Nat.lt_succ_self _)
    obtain ⟨p,q⟩ := subCost _ _ _ _ x z
    exact ⟨Nat.add_le_add l p,Nat.add_le_add r q⟩

def circuit (n : Nat) (C : Operator → Prop) (w : Operator) : Prop :=
  quiet n C w ∧ ∀ a, axisPiece n a w → 0 < axisSize n a →
    axisSize n a < axisSize n w → ¬ quiet n C a

def passed (n b r : Nat) (h : Nat → Raw) : Prop :=
  ∀ w, mass n w ≤ b → circuit n (family r h) w → generated n r (read ∘ h) w

theorem no_short_sign {n b r : Nat} {h : Nat → Raw} (hc : passed n b r h) :
    ∀ t, ∀ w, axisSize n w ≤ t → mass n w ≤ b → quiet n (family r h) w →
      quiet n (quiet n (family r h)) w := by
  intro t
  induction t with
  | zero =>
    intro w mw le cw z cz
    have minimal : circuit n (family r h) w :=
      ⟨cw,fun a _ _ lt => False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le lt mw))⟩
    exact generated_pair (hc w le minimal) z (quiet_index cz)
  | succ t ih =>
    intro w mw le cw z cz
    cases ph : pairing n w z with
    | false => rfl
    | true =>
      have minimal : circuit n (family r h) w := by
        refine ⟨cw,?_⟩
        intro a frag pos lt ca
        have small := Nat.le_of_succ_le_succ (Nat.lt_of_lt_of_le lt mw)
        have cd : quiet n (family r h) (plus w a) :=
          (agreement _ _ _ _).mp (fun x hx => (cw x hx).trans (ca x hx).symm)
        have small' := Nat.le_of_succ_le_succ
          (Nat.lt_of_lt_of_le (proper_remainder (edge_split frag) pos) mw)
        obtain ⟨l,rhs⟩ := piece_cost frag
        have d := ih _ small' (Nat.le_trans rhs le) cd z cz
        rw [sum_form, ih _ small (Nat.le_trans l le) ca z cz, toggle_absent,ph] at d
        exact Bool.noConfusion d
      have fail := generated_pair (hc w le minimal) z (quiet_index cz)
      exact ph.symm.trans fail

theorem circuit_test {n b r : Nat} {h : Nat → Raw} {G : Nat → Operator}
    (inv : dualFamily n r (read ∘ h) G) :
    passed n b r h ↔ margin n b (family r h) := by
  constructor
  · intro test
    apply (exclusion_iff _ _ _).mpr
    intro w hw
    obtain ⟨cw,z,cz,p⟩ := hw
    cases Nat.lt_or_ge b (mass n w) with
    | inl lt => exact lt
    | inr le =>
      have e := no_short_sign test _ w (Nat.le_refl _) le cw z cz
      exact Bool.noConfusion (p.symm.trans e)
  · intro hm w mw m
    apply (span_iff inv w).mpr
    intro z cz
    cases e : pairing n w z with
    | false => rfl
    | true =>
      have lb := (exclusion_iff _ _ _).mp hm w ⟨m.1,z,cz,e⟩
      exact False.elim (Nat.not_lt_of_ge mw lb)

end Strips
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Strips

def shared (n : Nat) (w : Operator) : Nat :=
  scan Nat.add 0 (fun i => pulse (w.1 i && w.2 i)) n

theorem cost_at (x z : Bool) :
    pulse x + pulse z = pulse (x || z) + pulse (x && z) ∧
      pulse (x && z) ≤ pulse (x || z) := by
  cases x <;> cases z <;> exact ⟨rfl,by decide⟩

theorem site_price (n : Nat) (w : Operator) :
    axisSize n w = mass n w + shared n w ∧ shared n w ≤ mass n w := by
  induction n with
  | zero => exact ⟨rfl,Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨split,le⟩ := cost_at (w.1 n) (w.2 n)
    refine ⟨?_,Nat.add_le_add ih.2 le⟩
    change axisSize n w + (pulse (w.1 n) + pulse (w.2 n)) =
      mass n w + pulse (w.1 n || w.2 n) + (shared n w + pulse (w.1 n && w.2 n))
    rw [ih.1,split,addFour]

theorem edge_limit {n b : Nat} {w : Operator} (budget : mass n w ≤ b) :
    axisSize n w ≤ b + b := by
  obtain ⟨price,le⟩ := site_price n w
  rw [price]
  exact Nat.add_le_add budget (Nat.le_trans le budget)

/-- The displayed additional probes complete the checks in the
    following finite sense. Each corrected one-site axis lies in the
    combined span. The needle at i depends only on the first bit at i. -/
def coversAxes (n r : Nat) (h : Nat → Raw) (G A : Nat → Operator) : Prop :=
  (∀ j, j < n+(n-r) → quiet n (family r h) (A j)) ∧
  ∀ x i, i < n →
    generated n (n+(n-r)) A (adjust n r (read ∘ h) G (needle x i))

def allZero (n r : Nat) (A : Nat → Operator) (w : Operator) : Prop :=
  ∀ j, j < n+(n-r) → pairing n w (A j) = false

theorem signal_iff {n r : Nat} {h : Nat → Raw} {G A : Nat → Operator}
    (c : coversAxes n r h G A) (w : Operator) :
    allZero n r A w ↔ generated n r (read ∘ h) w := by
  constructor
  · intro test
    refine ⟨fun i => pairing n w (G i), ?_⟩
    let x := adjust n r G (read ∘ h) w
    intro i hi
    have e := generated_pair (c.2 x i hi) w test
    rw [swap,transfer] at e
    have hit := inside n i x hi
    exact both_off (x.1 i) (x.2 i) (hit.symm.trans e)
  · intro g j hj
    exact generated_pair g (A j) (quiet_index (c.1 j hj))

/-- The extra edge bound is a safe stopping point even when both axes
    have been used at a physical site. -/
def exhausted (n r b : Nat) (h : Nat → Raw) (A : Nat → Operator) : Prop :=
  ∀ w, circuit n (family r h) w → axisSize n w ≤ b+b →
    mass n w ≤ b → allZero n r A w

theorem labelled_iff {n r b : Nat} {h : Nat → Raw} {G A : Nat → Operator}
    (inv : dualFamily n r (read ∘ h) G) (c : coversAxes n r h G A) :
    exhausted n r b h A ↔ margin n b (family r h) := by
  constructor
  · intro test
    apply (circuit_test inv).mp
    intro w le atom
    exact (signal_iff c w).mp (test w atom (edge_limit le) le)
  · intro bound w atom _ le
    exact (signal_iff c w).mpr ((circuit_test inv).mpr bound w le atom)

end Strips
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Strips

theorem micro_radii {n r : Nat} {h : Nat → Raw} {p : Map2}
    (hw : fits n p) (test : packed n r h p 1000000000000 16000000000000) :
    geometry n r h p 1000000000000 16000000000000 ∧ geometry n r h p 1000000000000 49000000000000 := by
  have small : geometry n r h p 1000000000000 16000000000000 := (location_iff hw _ _).mp test
  refine ⟨small, ?_⟩
  intro i j hi hj
  obtain ⟨lo,up⟩ := small i j hi hj
  exact ⟨lo, fun e => Nat.le_trans (up e) (by decide)⟩

/-- Soundness of the finite certificate. The matrix entries, positions,
    right inverse, witnesses and absence of short nontrivial leaves
    belong to the same instance. -/
theorem micro_certificate {n r k t : Nat} {h : Nat → Raw} {G : Nat → Operator}
    {u v : Raw} {p : Map2}
    (hn : n < UInt64.size) (length : r+k = n)
    (square : ∀ i, i < r → clean n r h (h i))
    (inverse : dualFamily n r (read ∘ h) G)
    (rows : lightRows n r h) (columns : ∀ i, i < n → 3 ≤ degree r (read ∘ h) i)
    (range : fits n p) (coords : packed n r h p 1000000000000 16000000000000)
    (hu : clean n r h u) (hv : clean n r h v) (hp : phaseWord n u v = 1)
    (hw : (sizeWord n u).toNat = t+t+1) (lower : cleared n (t+t) r h) :
    commutes n (family r h) ∧ independentRows n r (read ∘ h) ∧
    (∀ i, i < r → mass n ((read ∘ h) i) ≤ 4) ∧ 4*k ≤ n ∧
    geometry n r h p 1000000000000 16000000000000 ∧ geometry n r h p 1000000000000 49000000000000 ∧
    read u ≠ read v ∧ logical n (family r h) (read v) ∧
    ¬ generated n r (read ∘ h) (read u) ∧ mass n (read u) = t+t+1 ∧
    halfBound n t (family r h) ∧ exactAt n (t+t+1) (family r h) := by
  obtain ⟨sym,rk⟩ := matrix_truth square inverse
  have light := (light_reads hn).mp rows
  obtain ⟨plane,layers⟩ := micro_radii range coords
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

/-- Each vector of natural numbers starts with the X and Z bit planes
    of two physical words. Each subsequent pair of entries packs sixteen
    rows and sixteen points, in increasing order starting at the low bit.
    Each coordinate uses 25 bits and units of one millionth. -/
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
  let p := 50*(i%16)
  (UInt64.ofNat (field v p 25),UInt64.ofNat (field v (p+25) 25))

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
  fits n p ∧ packed n r h p 1000000000000 16000000000000 ∧
  clean n r h u ∧ clean n r h v ∧ phaseWord n u v = 1 ∧
  (sizeWord n u).toNat = t+t+1 ∧ threeAt n (family r h) ∧
  ∃ G A, dualFamily n r (read ∘ h) G ∧ coversAxes n r h G A ∧ exhausted n r (t+t) h A

def conclusion (n r k d : Nat) (data : List Nat) : Prop :=
  let h := checkMap data
  let p := pointMap data
  let u := physical data 0
  let v := physical data 1
  r+k=n ∧ commutes n (family r h) ∧ independentRows n r (read ∘ h) ∧
  (∀ i, i < r → mass n ((read ∘ h) i) ≤ 4) ∧ 4*k ≤ n ∧
  geometry n r h p 1000000000000 16000000000000 ∧ geometry n r h p 1000000000000 49000000000000 ∧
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
  obtain ⟨sq,light,cols,size,place,hu,hv,sign,wt,localTest,G,A,inv,coverage,lower⟩ := valid
  obtain ⟨sym,rk,weights,rate,singleLayer,doubleLayer,ne,lv,gen,actual,_,exactDistance⟩ :=
    micro_certificate hn len sq inv light cols size place hu hv sign wt
      ((cleared_iff inv).mpr ((labelled_iff inv coverage).mp lower))
  have lu := (logical_iff inv _).mpr ⟨clean_reads hu,gen⟩
  exact ⟨len,sym,rk,weights,rate,singleLayer,doubleLayer,no_frame localTest,ne,lv,lu,gen,actual,exactDistance⟩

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

end Strips
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Strips

theorem code_38_2_7 :
    let data : List Nat :=
      [0x800202009,
       0x44,
       0x78,
       0x86,
       0xe41b83085e1142143c87610c2043a8721041f43886d12a2244300112c244428821242344087e12c0480700212a2480680a122238048070fc1b80d01611c1f40f01911a0840e8051141682b0021121e82a8520f21a42884d,
       0x284c68053bd808c03c0319750205d280ffbcc09504704baf001db9601390ca0aa2a802eff40236a68024be406f8ab00bbfd0193cf00685ec05a5cd0286f9013f36c0db1dc0787bc025db6811b534072bf005163f00e57e016fcc400000001e26c02d9fb0,
       0x9a1241902e0941141682a08c104148260840f41282107c0e41101e0740d40e81a06c0c80c8150d41942704a0cc184248460c4174228420bc1682083e0b21541e83a0ac1441c8360a41381a8310f41d4358660ec1c432862,
       0xa2d7807d1f403aa7a05373480720381582d602717d047b3780f0f780ac1e8061bf706af6d0138be817ccc60453e90451f501b7b280d0bd80830ae017838818d56c10a1d0058c69050db381b15981727bc08a75505a06e027e4e40f55c80969ab0234358,
       0x620b40b01205c0a40880d0540940700904c08805006,
       0x2a5bc0876fe01526101384180cd334043b02031aec0395f8004e2000efcea00000003033d8]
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
       0x1389f40920ea034fa802d3638083590151b520235eb063af880977d41cbd6c041951079817816b0981c32c0073e7e06810a01c59d016339806c56603a49e014cc3810c01608a8cc050140023454c17d59007670507756c81750c020044a0a129d0381760,
       0x12a2443886e1242343686a11c224348661142183286117c2e4558a61742d4528a216c2c45089e1642b84e89a1a43345e8ba19c3245c8b61943145a8b218c304588ad1cc384688ce1c4374668ca1bc364648c61b4354628c2,
       0x7455408e94001bd50035ecb0079568114bbc03c8c005af9100e82d812edb4050a87033c2000d929c06be9001e078011a3a000b7980ae31c00000003c5168014820137860007a8f05d23c00fc3281a8ed405839f06184d8156e541490a603782f03c7490,
       0x8c1041081e0840f80e81910a2043105e1041f42e85a0fc1e42c8560f41d42a8520ec1c42884e0e41b42684a0dc1a4248460d4194228420cc1882083d1542944308214c2844087e1442743e87a13c2643c8761342583a872,
       0x263734028f460b507c010a9a02debdc07ffda0ba4f502f591828ee8411d66807324900309581f72c8045948082f370224570215ef80c63e006eded0498c20220114103470069d5c02b07a019cf6c06f15805c9ef00d6d8013786000000003a61500bcf70,
       0x7a0e40d0160740d40a81106c0c40900d0640b40700905c0a8050060c21741f03a0bc1641c8360b41541a8320ac1441882e0a41341682909c1241502609411412822,
       0x2f37e40fa7d00bf6fd04de5682ad4d81d491208f9da06e9c6827a8580a33540d5fd4035dd1036cb5815195e0c207e05d27a82a30c819788209bf9b019778834d75809a2cc0f1b3003c61083625541148ce0a64280569fc8]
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
       0x4ced5c1c733410736d087c5d037e0b0280de809d41d09c18f018bff027e5de02b1f1083f9281020e81e1df60579db06889b81bc5601789640bbed60483c303cf19014acf80f9c9507426603c64f024c8fe0c033209eff202a65842aa30a0851e203d4b68,
       0x23c46482902234454808fd2844f49492627c4e4929222744d49091e26c4c48e91a2644b48c9162b4554a093e2ac5449e93a2a45349c93629c5249a9322945149892e2da564ab0012dc5a4aa9522d4594a894e2cc584a694a,
       0x39bd413b5e6040aab03c5168222a1808aac00d263602ab1b044562412cb8613728406230b846e4701ef4ce0d2442091fb181fb33c260f2a0459c508c65680879ec1d3e54019b22065d2681015301300420761a602f8fc836a4481269de100a72060f838,
       0x1dc3a4608be1d43945e8ba1cc3885c8b61c23745a8b21bc364588ae1b4354568aa1ac344548a61a4338528a12244347d8f621c4247a8f2214414788ee20c404768ea2043f8748e62544948890e24c4848690a24447484906,
       0x4724e41675060bbd5f074c6881b3ca81d01c8028217057e4000950c411027e01d349034db401288240808a407ba0701462c0395b98078e9212696102d9fb04c1a6c1360f011642606c5a4832607c20b9ee07a48b08234080e11901a553600000005cd1b8,
       0xfc1e42884e0f41d82684919a3245109e1943144e89a18c3044c8961842f44a89217c2e44888e1742d44688a16c2c4448861642b44288215c2a44087e1542943e87a14c2883c8751f43d4670ca1ec3c4648c61e43b4628c2,
       0x202678132c340a9ccc0000000323b60008f8e0f890d011cab041e13c0bfd560f66df043238032319c15975805e259050f69011ab7016d7a803894602d26980ab24807c25405c58a012e7d825b2640320c80d808b01005904123c808145c11b14c03c3de0,
       0xcc1841c8360c41741a8310bc1641902e0b41541682a0ac144148260a41341282209c1281081d1422743b07213c2643886e1342543686a12c244348661242343286211c2243085e1142142e85a10c2042c8561041f42a852,
       0x25bc280c275409d49a046fbe029754819296809c7e8073a19016c038203906069686021301829447406fffe0b333002a05d02bc12c0e86c008da9a05aba90211a9c1a68be07b90d004af382d78a003ae620c4f5e01c80e03a72e40d3da60cdbfe03b6ed8,
       0x921140f01a08c1040c8150840f40b01107c0e40900d0740d40700906c0c8050060ea1c4250460e41b4228420dc1a42083e0d41941e83a,
       0x31416019768e0dab0607138603a365820ecb60b2f48090c29821d61c29d5f6067458041faa02a8c9415483e0e17e905f52582a8aa0206cc8092b2b08c1748190e1023f9f6056ea00313990]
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
       0x2aa9e011577403a133046500036aa24239b3c0c6c2d0369c7800000013e6ba0f5b2709591103f99400a75bc014ff005abe783a9fd028f46010431600b65f82f59181e4312035dd105586883ad0a400a1220466f406fcd1835f28c1bf72e0e85c6011c2e0,
       0x3846d4c898637c6c4c69823746b4c497e36c6a4c2976364694c097a38c0e81700a3840d81500637c0c81300238a6e8168223826d81481e37a6c81281a36a6a80e8173726b8108133626980c80f2fc5382503e2f452829046,
       0x297b242b48140fbbd503915482f1c8c242aca01dc1304c1878471f080868580c43a60aae21814977c13fc360e5763020fd502c4dcc27b8f207249d04cbc882ce62403cf9607eec300cb200365c041fc9b208600b05bef281dd4b80adc460cf7d309ca590,
       0x2b45389491e2ac5289291a2a451890916344654b896633c644b6962334634b495e32c624b295a324614b095231c604ae9563145f4ac94d3045e4aa94930c5d4a894538a684cb009382674c900537a664c700138c6e4ca98a,
       0x24ba5828478606774605b0c984052cc06a81a07fee00951be02840b018c7c00b68690000000278d0024b95e0abefa054cef018c1e404bdde042cd9027fe482a5fa8212a3c0c81a9049883809a0d80b759808b407086e3403877141050c2021d8103cf190,
       0x22c428608b62224145e8b221a4045c8ae2123f45a8aa20c3e4588a62043d4568a21fc3c45489e1f43b8528951ec3a8508911e43984e8992e4594a19362dc5849f92e2d45749d9322cc5649a92a2bc554989262c454496922,
       0x25f0e40565d60565590a58ae8325e88163492066b110035b60186a0025d4920e34b805094e80a9ec007aae400e38a02487901a56302c63480fd24b0485f581d28d828d52003ec650372d0045b99c1007840879ec0af56b815a8ec10318211995f030dfb8,
       0x15c2842c84a1542742a85213c2682884514c258268411442482483d2844d4770de2744c4730e227c4b4750da26c4a46e8d6264494708d225c4846c8ce2544746a8ca24c464688c6244454668c223c448648be234438628ba,
       0x4c5ae0160b8e02e82400f7cd810d88026622c046c53018d378459098144768059ff107d177016c4200c54401301b9048e8101b3e9c22466a072e6103aedf04caaf40e69740784ce07ae10824377c1368c00e297d03037c013ab2822d4040be8d40671e70,
       0x1ca3844d08e1da3744b08a1d2364490861bc3544487e1c4344468821b43344287a1ac3243e8761a43144087219c3043c86e1942f43a86918c2e4388651842d43686117c2c43505e1742b43305a16c2a4310561642942e84e,
       0x18bc081a8be6094c5f024cde0439aa41f88440251c009bbf183f1a4c1654cc05f0ff02222480c19a823619e1179a206067b01ed68807109803bb1407f49f0242db80cfe2c132b3a0677c302051701b0fbc04acc7009a8a83f703c1a27500380f90a7c538,
       0x1322342303a12a224210361222141f03211c2041c82d1141f41a82910c1e4188250fc1d41501d1041c4170210f41b4130190ec1a80f0160e4198110120dc1880d00e,
       0x33db6402395602d1310642c8843e6d0235ac80c99960275a3812b8f818298c0f48990864700331fe40607f201218d08fc0c838a5f41864240adacf02db3380758dc20620a118da706fb9902c2aa4079f2c028a640734f884b24541edb6a09ab960065900,
       0x0,
       0x422981a785e0f358e076fcf0]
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
       0x39dc800461180a967300e1d481a90c80396f2042027025a8a00c48880e8aa805d98f049caa01b19801ac584085d9a061dac83229cc1b40901126a004fe52046f6040f82b4136d250216e9841c1fc0425860d624500441d82de9e800000009f5ce0455218,
       0x3746d4ce99a36c6c4cc9963cc784e49c63c4774e29c23bc764e09be3b4754de9ba3ac744dc9b63a4734da9b23fa794f10013fc7e4f09de3f47d4ee9da3ec7c4ec9d63e47b4ea9d23dc7a4e89ce3fc0780d0023fa7e80c816,
       0x548c8817b65015c8a904127b04a22840be1fe0f861f01eda7026b240070abc05b85b01c59d00929b40ae7fe01e848048ccb80bae3c15985205694105fc78828b5e02357da0e5669072da584d0aa8167bdc14de4904f2d8852b3e00b6bd4117f7e01df3f8,
       0x324634ba97231c624b896e314614b696a30c604b49663045f4b29622fc5e4b095d35c6a4c898e354694c698a34c684c4986344674c298233c664c097e334654be97a394714d69aa38c704d49a63846f4d29a237c6e4d099e,
       0x2460802936c80ea2950a2eb084fa6a0261600165e1307c54205acc2415493813c7f703bc8b03a866c0b40dc0a782d02d74b8139d7c0d0ec600b52703c3de0000000133cce01a8ce069780015687820286c0883b0095bff03f91702380de11fa0d07eb198,
       0x29c5248c9162945148a91228c5048890e2844f88690a27a4e4849062744d48290226c4c4808fe2644b47e8fa25c4a47c8f62544987a8f12ec5c4ad9562e45b4aa9522dc5a4a894e2d4594a694a2cc584a49462c4578a2942,
       0x62e082477f002775909fe1b0174ecc2b3e5009af7e0b3f2683d80242c653c1265f60a2857855bb4422b9a6156ae906e79404bf9381290ee0fcfda03a84782295840e791403e2240489220040d1c16a1f200c44a07799300a1dd8210a0205cf4e095d760,
       0x24a484790ee244474768ea23c464748e6234454728e222c444708de2244346e8da21c4246c8d62144146a8d220c404688ce2043f4668ca1fc3e4648c61f43d4628c21ec3c8608bd2b4554931222ac5449091e2a45348e91a,
       0x1cadcc1e9de404f31707120f0109bf4234c22046fbe0a13d580f98302c1df2066f760bc4350294a5030ba9c0e0b370bd4520455dd02bf9d0147ca10a7771850297c1e74e01384950699b283836a018d3780926c60538ea00e4458195366030764074da10,
       0x12c2443085e1242342e85a11c2282c8551e23b45f0ba1dc3a45c8b61d43945a8b21cc384588ae1c4374568aa1bc364548a61b4354528a21ac3445089e1a43344e89a19c3244c8961943144a89218c3044888e1842f846889,
       0x327bd411fa8a07036905694102186082ff6520c00c10ba860035370c2ba6ce10821309de5e03a49e02090ea0cc7f907c54202c6d0c146a900b11020d1907032fac8324bfa106f850beeee847c50c24c034137860088f68046a7e41bc5600c44a005dcbb8,
       0xdc1a41d0360d41941a8320cc1841882e0c41741682a0bc164148260b41581282117a2e4450861742d44288216c2c44087e1642b43e87a15c2a43c8761542943a87214c2843886e1442743686a13c2643486613425432862,
       0x3e6a84166b420b778c03b15002228240a86560691a402b7cd01ca9e42855320ac45909c72c8383e7024f2fc08be4807119203738b814f92407d0fa04834601ab5e40ed1f207c15a0b083802d72c42ae2840cb56b09f5510408d641e3d360ae1a507ebd50,
       0xaa1441101e0a41340e81909c1240d0150941140b01108c1040900d0840f40700907c0e8050061122142b05210c2042884e1041f42684a0fc1e4248460f41d4228420ec1c42083e0e41b41e839,
       0x3f6e481a50540f5357049d270426ddc0b04500d8d3d01fbd0031f7040496ce089d9100dbf8823e18c2026780a521706011c045a9fc17e5300dd7f203b8648329b140b9ab40b93de02061101ecad006f15807280808a46703185bc22e8860aa69006f5bd0]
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
       0x5325280e9a480f98300c2a8082e2a5c1d1f14009e3404398b0571ad4088a86114b3f0ba860020f7742161e601b86e02c7ab84c705c30ddc413f94801b9a68133bd421d716000000024a2e85582a01852900bd7bd09260a828ac1c2710fa06188c038ee38,
       0x4ba9381e82e4b29281c82a4aa9181a8264a2908188224928e81481f49a8f81681b48a8d8128174828c8108133fc6f83505a3f46e83705e3ec6d8310523e46c83305646c7f43b0694647e43906d47c7d43d0614747c43f065,
       0x5319702adf96106aa3021c4880cb20024135a038e280269300222c0c0762a005338b0b6b5704c08d824fcc00d113703b3ff836daf804045208e9bd0e48fb8443cc02212a809811b02e5748461d3810c6ec0dd6f80bafb30363eb81e375a031ce004a10f0,
       0x4ba8b50f00d4b28a50d0094aa8950b0054a2885090014bc9350ea0e4b49250ca0a4ac9150aa064a490508a0249c8f5069f64948e5049f248c8d5029fe4848c5009fa4bc1381f00e4b41281d00a4ac1181b0064a410819002,
       0x48e61c0a0b4a0c403b0d38c404421681e1c0202533703b8e184b64c80dcc3a0fa0fa0d28a703caf281bee64024b670604870454e3032972c1355b500c9e7826f8901b3e9c01685a0521f704c4d342ce81812044e0186de812b7041de35e00036b0348550,
       0x39c6f8c697e3946e8c497a38c6d8c29763846c8c097245c874f69de454864f49da44c854f29d6444844f09d243c834ee9c6434824ec9c242c814ea9ce424804e89ca40c7f4e69bd4047e4e49b941c7d4e29b54147c4e09b1,
       0x4c2c0028f26c0f4df803d5ef0218be425559e05eba00546d4852f83c26e8f00dfd0e049324813d81425c8da06912701ca02052d32022f43e0ba5ef04640600e2edc2fda000a7b9802093d834a29c0adf340a81740cc0e484bc6701d12620703e60473678,
       0x2bc534768de2b4524748da2ac514728d62a4504708d229c4f86e8c52944e86c8c128c4d86a8c92844c8688cd3dc774d79963d4764d59923cc754d399e3c4744d199a3ac734ce98e3a4724cc98a3bc714ca9863b4704c8982,
       0x52aff81eff8c07e4ff05567481c9274375cda0e5eb601ef9b03c18c4010a9a0a98670dc3ae84626fc1a488402e1cb06f6b70379a6032b4781145e0009c0183c3bec17faac0494da06751383e3f8c2cb5500f1ca702da3982dd660194b9603ffed0583608,
       0x33c6349491e3346249691a32c614929163246049091231c5f48e90e3145e48c90a30c5d48a9063045c4889022fc5b8868fe2f45a8848fa2ec598828f62e4588808f22da5747e8ee2d25647c8ea2ca5547a8e62c2544788e2,
       0x3750282ac9200c684501cf228357d5c1a478a099dea05d33604be3bc21080e0d551605816c819d5481fa59005089304644485a8f9823cefe0b5f9f055ec1814570829ba9e0775ab02ac5385a6e641fd85809b36604d60981be0b82f73760875870000000,
       0x1fc3b44707e1f43a44507a1ec394430761e4384410721dc3743e8661d43643c8621cc3543a86a1c43443886e1a43383685d1ac328348591bc318328551b43083085134c6749b12a3446649912e35c6549f1263546449d122,
       0x298eac2f0cec0a6a8100255a83fb2a41319a60f4fec08043f05d48dc191cb606532406ec3781c53f43368280bc04d00e05d8236680352f3c0cf3eb0016f304dc81c19332c07f80a065f1a830a13830d4fa0facb201316b843a27416888e09dedb07cb9b0,
       0x2624b4670be26a4a4650ba27a494630b6272484610b22544745c8aa25c4645e8ae24c4545a8a6244444588a223c4345489e2344245689a22c414528962244045089221c3f44e88d2143e44c88920c3d44a8852043c448881,
       0x1b6b882b7ec409fbaa03db4e043a2740d0502113a2809ad4b85fc5941ce09408193e075bca022f344313a8a07caa100ee8685302001491a00a04f108c750815435c31a11409d12f01170d8302dfc2ce0480b66f2032aca84b26481547440dd29308aafe8,
       0x19a2f42f04e1922e42d04a18a2d42b0461822c42904217c2b42683d1742a42483916c29422835164284208311542741d02915c2641f02d14c2541b0251442441902113c2381501e1342281701a12c2181301612420811012,
       0x50a8700ad7641142750aaaf500d30f42807120428f1035a6605805341c12860c16ba08331f02206f029502c0811eb039cce05ac454155bc60db2d609a7ec8291b702b164605d0c500dfa204ddf8c118f1e0f7ecc09323f8227e142d43e4057c4c029dec0,
       0x0,
       0x5859301196ee0c15430a3a6881a718823984e01ffb801ccb1859978c0c4d6a0f87190a2fe901af270278b0c044255017c9d8]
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
       0x416ff43402741177ae0c2178042278c27d2560ea67d08558b83e3f8c19286e11874e062d4c841837c1587b81471e306925f84adff81bf4401092ad08145c02c867029d4020932010caf5082a53f03593d20b9f190e9566037a2303b8c2417dd6005e9ea8,
       0x4fc9e52ea5a4f49d52ca564ec9c52aa524e49b528a4e54aa254300154ca8542a82544a7540a7e53ca653ea7a534a553ca7652ca453aa72524a3538a6e54c0880f00254aa880e81a542a780c81653aa680a812532a580880e,
       0x4feafc364f521389770bec0084ba348274d8614019508a13a8514a8c1e3b42134e6205c58a04984500b6ada14551402f64d048ad7813dcf60ea67d04e914835e6d41b5aee0ad476092aec83615b430e2a60e687a0d313283cc88c386d50108b5a0ed4e00,
       0x48c90512a224848f510a1e47c8e50ea1a4748d50ca1646c8c50aa124648b508a0e4d499524a464cc98522a424c497520a3e4bc9651ea3a4b49551ca364ac9451aa324a493518a2e514a1534a6650ca0532a625049f530a5e,
       0x5355fc32bc481541e50b6e0685098d02a6f4815f3240871220598dc81a2a3e14224c04e75f0495d400fea381580e2022e980427b88099afc0ef59702f12c832e35812cf6e0d142507ca6283408502a89a60f85a20c236c044c76c37967812e4ea0e683b8,
       0x3a4738d89ae414814f49e640c804f29e24047f4f09de3fc7e4ee9da3f47d4ec9d63ec7c4ea9d23e47b4e89cd45489504a0644c88502a02444875009fe43c864fe9fa434854fc9f642c844fa9f2424834f89ee49491514a26,
       0x48ebf82cdb66168cf30c2deb85e87382b9a1c17a7aa08f1cb85a83e01e0d5c160ff304c4b40637acc0c2178149a6a0137c4847e06405d6240e4f9301fc4d033f4c80ae7fe0abff404ba7302ead381c975609971409e4b7039abac2d66121257cd0d04c38,
       0x36c6c4bc9763646b4ba97235c6a8b896e352694b696a34c684b4966344674b296233c664b095e334654ae95a32c644ac956324638aa9513d4794e59c63cc784e29c23c4774e09be3bc764de9ba3b4754dc9b63ac744da9b2,
       0x3097742e13e61053b00b15e40582668293f9218436d09e340067d6081d8f6219bf4f0561af858dc0c0f23fa138b6b020de1052060c00eb5a104122007a120331a08056cac0a1be402d2a80234934121100084e77066a1701d6b402821700b0c9d0c56ef8,
       0x2fc5e4a093e2f45d49e93a2ec5c49c9362e45b49a9322dc5a49892e2d45949692a2cc584949262c4574929222bc5649091e2b45548e91a2ac5488c915394714c718a38c704c49863846f4c298237c6e4c097e3746d4be97a,
       0x199ab0245c9808dd0b0ac6ca03b76a829a90a14cea90989298649600212c3019dc1e065edc06090b40fccec16eab302dd2784a7874021c0a0e5cc200c44a03469f8000000099bf600e213020a3780a538e06ff04042298019a66819296805655909e7280,
       0x28c504849062844f48290227c4e4808fe2744d47e8fa26c4c47c8f62644b47a8f225c4a4788ee254494768ea24c484748e6244474728e223c464708de2344586e8d931a624a914e314614a694a30c604a49463045f4a2942,
       0x117e84162bc805ffa50742a4827aa4c1e1c020e3b110983ca847c8f423a9e218373806ebba85fee9813b9ce14495c03ef91842fa7c0da04810003101764482e054002625a07d46500737a81eff8c05c396065900022e1b0143f980fb676048f7b068ef48,
       0x21c424688ce214414668ca20c404648c62043f4628c21fc3e4608be1f43d45e8ba1ec3c45c8b61e43b45a8b21dc3a4588ae1d4394568aa1cc384548a61c4374528a21bc3685089d2a25348b11229c5248890e2945148690a,
       0x2867c17a0d401afa407de6780f3c64203bf40a35c506881e83f9d2824377c05eb23011076013013c0b0f0e01ce67041a898085e9414f44202d2a806292601ff1bc1d6c3a0b66f2083f158375fc8173e32048a9901c69700bbddc0979c803519c0375be0,
       0x1ac3444c8961a43344a89219c3244888e1943144688a18c304448861842f44288217c2e44087e1742d43e87a16c2c43c8761642b43a87215c2a43886e1542943686a14c284348661442783286122a4446d0d62244346a8d2,
       0xc2f241c9a4401fd4708d96180cfe2c2a6e4e0703690b0356026298821da040b759802195a822dfbc0e1f3c06086f0500460049bb01b7358000000086337812035423ec4a084d0009304b833c20023406a09886e01df3f81a3ccc0cad1e0397ec04974b0,
       0x13a2643105e1342542e85a12c2442c8561242342a85211c2242884e1142142684a10c204248461041f4228410fc1e42103e0f41d41e83a0ec1c41c8360e41b41a8320dc1a41882e0d41941682a0cc188148251b23544f09a,
       0x1e8674212d2a051e8c0ada90814e1b432ced607372b0cbbc4031be60342e661091360465bb83b22ac0fb67609d9f90594f4816c80820d06401ffb809d6cc80f4df82e5a3605e2590bca11028fc302dbcfc0cdb0403b6ed82b76f40ef51a07efbd0566148,
       0xc2174130220bc1641081d0b41540f0190ac1440d0150a41340b01109c1240900d0941140700908c10805006,
       0x4a20901fe3160f05b40765cc8317bf826ecd808218b0bd87882110d8364b6a09b4dd0e487e834b04837ddc215556d05b04c8433ce41c406c0bfbdf0629260]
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
       0x3fcff0159758030acf06e17984e3b5830030413134d04c56f8002af81ed2a016dd840cfac1052830c096546011f9906e988054c52c35ce6a15b698018e7004e27d033da6a04f68206d92c853a034029cf203fe76096872840cfcc28051e112b0504a7298,
       0x5c2b581a82a5bab48188265b2b38168225aab281481e5a2b181281a592af80e81759ab081081358aae80c80f4948382b04a48c8282f0524848182d04e50c924310555049143505d4fc90433059584a1439061574a0437069,
       0x1733741ed97613ce500170e5847888031e66a07b79607ae4f0478498057d460e3ef901b92984e125437b0d609959d07e770029fe000dbe8e11ebe40a8e2602d7e7c21013806aa0e037dcc84e4ee02c2c980d3e2308796f00fcaf81821bc103fab0b06c10,
       0x5caad5550095c2ac5530055baab5510015ccb6554a9e5c4b5552a9a5bcb4550a965b4b354ea925acb254ca8e5a4b154aa8a59cb0548a86594af546a7e58cae544a825cc1181d00a5c41081b0065bc0f8190025cab681c82e,
       0x17087c1159681031050de7d083e919419611201ebb30466b5847617039934211c45705b6e40040d1c14ff00103ac90bfc5c058861c1078cc001b580618ca8479c082e0ffe14393f04006a04774f835bcd602078806107d85a242c09da76102c230eddaa0,
       0x4bc9350ea124ac9250ca0d4a49150aa0949c90508a0556caa53ca6e564a953aa6a55ca8538a66554a7536a6254ca6534a5e544a5532a5a53ca4530a56534a352ea4e52ca252ca52524a152aa4a514a0528a4651c9f526a42,
       0x53ee54138ce20e84cc0e60aa01777d018008817496d0358ef03a26b835ab4206e3ac06d0a104de5680c77680e92f50b7f5c02423f41bee6411918f02ff5583a3a4031d4d60ae7810734f8835bdd010e33e0999080448ae040d79c33c7dc0e046106db5f0,
       0x454884f89e645c874f69e244c864f49de444854f29da43c844f09d6434838ee9d242c828ec9ce424818ea9ca4f49b51ea324ec9a51ca2e4e49951aa2a4dc98518a264d497516a1e4cc96514a224c495512a1a4b494510a16,
       0x3a42101f1bde0d54990290bd02cc6e439740210308807439e821f1740732c604a38001dbd48339af02fe1d011c93906b73d00b4aa00e36ac0cd9100ed9c204db68818c7c0000000046ec4033895c33b83c1722da05f3ae83375d4378fa202eefa0537730,
       0x38a6e4ac94e3826d4aa94a37a6c4a89463746b4a694236c6a4a493e364694a293a35c684a09363546749e93234c6649c92e3446589a92533c648989213346389692947c8c5019f64748b4ff9ee46c8a4fd9f2464894fa9ea,
       0x264abc2fd32a03d66c045e688632ab815dcae098e4a0cea658136ab414bd9216e3dd05000782cd878359c9c07cb9b05f7d5060293010ed020b3ee80b7b740296b8419238c156125033be1833aa902c0a6a0c396506828103ee9780ae1280b3a830c714d8,
       0x264488608b54047d4cb1863f47c4c718a3fc7b4c91823ec7a4c297e3e4794c497a3dc784c09763d4774be9723cc764bc96e3c4754ba96a3bc744b89663b4734b69623ac724b495e3a4718b295a39c708b09563946f8ae952,
       0x4943dc0f889009961a0aff2f83bc6bc23adca102aac03a6d081ec4f42f0ee010448d083939831aad80da33607e28e0d63fa847b3781eb360097e2d029dec01f7a983967501389f407278b0169b1c0ab24803ba9702b4a082629883780fc1603be06bae68,
       0x2dc584808f62d45747e8f22cc5647c8ee2c45547a8ea2bc544788e62b4534768e22ac524748de2a4514728da29c504708d62944f46e8d228c4e46c8ce2844d46a8c627c4c4688c22744b4668ca25c4a8648bd26c498628b9,
       0x54f0241e6b1c05b9d200f6d381b1980326f2207927a02a53f0652e581ee81c07e1170a8f5e812f96c0e157817aefd0734ba02cd0a829e97e06c5e30527560633a5819b50e097eaa0a09d302389a814b3ce15399805db4481931382c69240cb200078dd68,
       0x19c3243485e1ac3143285a1a4304308561942f82e85118c2e82c84d1842d82a84931a6249511e32a6149311a3226049111630c5f48c90e3145e48e9123045d48a90a2fc5c4869062f45b4889022ec5a4848fe2e4594828fa,
       0x13bac833866e13ac22082999829a04007176e0376b80bfb6205e566420a85a07a58500ef8081184602c847c0690aa01d404864cabc22bf8207c8300999c381eb554113b2215cd0e088565829948824c2280894c703763b055ccd825da6e060b5d0daa0c0,
       0x22c4245489e21c414508962244045289a2143f44e89220c3e44a88e2043d44c88a1fc3c4488861f43b4468811ec3a44487d1e4394428791dc384410761d43743f0721cc3643d06e1c43543a8661bc344388621b43343686a,
       0x5b899830139e05626b0bf2980480198228ac60b7ceb00e48400d735c2942801743140925108359e900371d60275650b29aa863a3d0268b300c544001bfff817a8a42581900b68e602975486246342a52f608aea808c0b902644e003a3a4153ff10a920e0,
       0x15c284208351542741e83114c2641d02d1442541b02913c2441902512c2341501d134224170211242141301911c2080f0161141f81101210c1e80d00e2524745f0b224a4645d0ae2424545b0aa23c444588a6234434568a2,
       0x54d8b431f70412f67e0093f301529f829234011f0c609984c840a2e007270e0171240a58ed04e9ef4247dcc0e55ec0360bf0084b0c25c2fe16ea360a174083d478003b43e02f9b80897b50623e642e2b560e799100101d01b4284221c6c0c8ed80000000,
       0x17a2c4290461722b42704216a2a42503e16429422839,
       0x43a0822810213981d0a154c83d18a012006601f57707c73605b9b2c2c3c3812b8f8023bc701395ac223da0153b0f0b87e7844310802068e03e12a07beaa8]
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
       0x302dfc39655c0fa55f04cfef00f695027a56a18f1be0acf1700000000fbd4c09e53410a5b80713e3c2e36140f0d8405b8d801e886828dafc00e484021301822fefc38c53414afe6057864020b8f4225128130bfa0ab18c8128c0c0777220a4db20ebf640,
       0x5aab081681b5a2af8148174fc8b83f06a4f48a8450764ec898430724e48883d0664dc8784106e59c9f44d07d5849e44908957c9d4470855949c44b07958c9b44f08159a2b44c8215922a44a81d58a2c44e82558229448819,
       0x3988841a79580985800a5f0782b30a406f34c05ac260d0f04859513c27209a0d1a7e05e7f6828c7742d111c0e5d3f0419ce009f0ec2b116414e0ba0a67d1822c84c1214e80bc89a0d184b8486ef80ed2ec04872e0ace5b8626d442eff4005217a0462508,
       0x5b4b1544a6e5acb0542a7a5a4af540a765ec188270125e41782500e5dc1682300a5d4158210065cc1481f0025eab882683a5e2b78248365dab68228325d2b582082e5cab481e82a5b2b18188275c2b381c8235bab281a81f,
       0x1c61a02f66c40060310567ca02f8fc84107761b4cc5094dd6040f1000f9d12066b8e0af4718058bec12601a0a19f00fb28e0730f1427ad3a0dc65e0502b702af2242688420072bf0301498215728405e8405eb2300ae1280ed6d4399342170c640aac6c0,
       0x50c9e51ea295049d51ca2551c9c51aa215149b518a1d5eaae5530115e2ad55100d5daac54f0095d2ab54d0055caaa54b0015ecb8552a925e4b7550a8e5dcb654ea8a5d4b554ca865ccb454aa825c4b3548a7e5bcb2546a72,
       0x1abbc38d4d41b93920aab338267b901622fe0be7da0c23e903437300d26360164720b8d46860e4b027ac40071f3e0510a18357d5c36840e0ef51a0330e500d32e82e8628178388090786010ccc815fbee0d88d80fc46086876302836ec10d41b02fe5b8,
       0x4848b8f89de47c8a8f69da474898f49d646c888f29d2464878f09ce574a9534a5656ca8532a52564a7530a4e55ca652ea4a554a552ca4654ca452aa42544a3528a3653ca2526a32534a1524a3e52ca0522a3a5249f520a2d,
       0x6f1f441ea8a20be2f8052ac1025ba3430938c034b4304a76802f74703d34f218b33e084724031bc6c1b35d20c1a250b308081da1f00cb9d0066729116dea071f1ec2236ca0b379506103f030e78828f07806f734041c7d81428283fa5f20bea4b0283cc8,
       0x34c6448c9063446388a8f933c628888f5334618868f132c608849013245f8828fd4d49550da064cc9450b9fa4c4935099f64bc92507a024b4915059fe4ac905029f24948f5009ee48c8e4fe9ea4a48d4fc9e649c8c4fa9e2,
       0x2848835082c0b26fb0363eb80103c43148361967e8092a6f817f4d01757960d7f910cabe586a5e7821a9300dd67b026a2a014d4082ecd7203010b065a7703c70a838a30619e277078700831d7c410c9da084e770b1c7b80925cc15dda80db73b0ed0b98,
       0x3cc744ac9463c4734aa9423bc728a893e3b4718a693a3ac708a49363a46f8a293239c6e8a092e3926d49e92a38a6c49c9263826b49a92237a6a49891e3726949691a36c684949163646749291235c6649090e3546548e90a,
       0xef9fc0ee6740b78861130e105864e81cffd40b473507d7d003da9282d305c02babb01cd6d0209d9c442e1a16ce610823bd82a2ed41bd5fa0f164e0d33e2026c7bc0a131a06ff810e93ef0567ca023907e07e40505f17c036cd4c2ee1f409fca400df250,
       0x22c3e84086d2243d83e86921c3c83c865434814c717241c804c117a4147f4bf17642c7e4c516e4247d4c316a40c7c4b89664047b4bc9623fc7a4ba95e3f4794b695a3ec784b49563e4774b29523dc764b094e3d4754ae94a,
       0xfadac35c4a603b632075ef6844bda83007e614ea01080018832cfd006939804221b0c7dff80774341c7cf81119ee0de8ca861e48c16ffb20a8ea3044cd481f6cec32e93404d9b3069a6e042007c3b44da1748f0067fd18229b601b48600dd2160ac41a8,
       0x29c4e4608ad2944d45e8a928c4c45c8a52844b45a8a127c4a45909e2744945709a26c484550962644745309225c4645108e2544544e88224c4444c87e2444344a87a23c4244888a234414468862144084487520c3f842871,
       0x1f6ee00902a401f5770ec678811a1ac210bf6141ced0d3cea8483e241b6994093e360372d000dfe083d5fea0513ce0928ba0521b883136a21b122d06c69e81b001c1ada060f55c80c40f682b19340000000261600cdfe6064b5401a8dda0be3f200c7380,
       0x3025e4810ee2fa5d47f0ea31a5c47d0e63125b47b0e230a5a4790de2e4594728d22f4584768da2ec574748d62dc564708ce2d45546e8ca2cc544688c62c45346c8c22bc5246a8be2b4514668ba2ac504648b62a44f4628b1,
       0x415a7819bdd80593bc0374088222c0c3c91dc06f6b709514105adbc42e768817fd9a07639a01e09741e5d7010eef60cf4a681f018001a00401bec70fba1f85a530c16711e059a150783d404ace64325d8e084d7d015261008aea8374d3a156413065c2c8,
       0x1e2374330521dc3643084d1d43542e8491cc3442c8451c43342a8411bc3242883d1a4314230311b4304270391ac2f42503519c2e42102d1942d41f02918c2c8190261842b81d02217c2a81b01e1742981701a16c28815016,
       0x15d7cc380aae14345d071c5002573e41f4ea61145630b0d58819e1000660d006950f107a4304dfecc18e124028488081e5e84c2df42e99b00605fe0285ff014ff003bd85012cc030554808192d5021ae1214dec60b5cb101055a403ce9c0735b40da0868,
       0x2023b43b0621fa3a43905e1f23943705a1ea38435056,
       0x43b408161a3405beb40a0e380597c34323a6601d63703a9be829f054372dfa1363de046b9780cbfac240f721844670cb0c7810c1100b2e4e06cac50f8719046118012769008d9230979c8069a2f82db6260247fc02bbb50]
    premises 190 180 3 data → attained 190 180 10 7 data := by
  intro data
  exact attained_by (m:=5) data (by decide) rfl rfl rfl (by decide) (by decide) rfl

theorem code_218_2_17 :
    let data : List Nat :=
      [0x450510080,
       0x20000000000000000000000000000000000000000000008a0a88401,
       0x800020000800020000800020000ffe,
       0x200000000000000000000000000000003fc,
       0x4e49381702a52c9c41902d574a541b0315bcae41d035604b741f03964cc042103d694c94230416921242280568c8991100268ac8910a1e642bf90ea1a5fab690ca165b2ad90aa1256aa4908a0e5229b906a0a4da92504a05,
       0xfe2a2287506c472fd292b6e12a3eeb2113340c79c9683013138f822959fb65126c0a55b2353c2d401b9bd80d86e309105c6394b3ba9b7b74ec2034d3404a3392be3bf3cacad1b8cfd4d9d1cab09bdc5328386d6ef3241a071d33b7c5b90a6c6d65a01aa,
       0x6cad15a10016ccd85a0b3e6c4d759eb3a6bcd659cb366b4d559ab326acd4598b2e6a4d3596b2a69cd2594b266cc098110026cad881081e6c2d780e81a6bad680c8166b2d580a8126aad480880e6a2d380680a69ad2804807,
       0xf60e59f045948d3ab879eeaf31463515dc818d8c11664d2433ef24d98006252b7a289088b24fc630271581d2b5016bce2ca49d137b65521905c554dcd3f438d97138fe030af075ced77211fec73320c8c42d6ec2c08bae05895cad701741c8982a63951,
       0x644c757eafa63cc657caf6634c557aaf262cc4578aee624c3576aea61cc2574ae6614c1572ae260cc0570ade68cd0590b1e684cf58eb1a67cce58cb16674cd58ab1266ccc588b0e664cb586b0a65cca584b06654c9582b02,
       0x1b7f2518e9e98d2e0c449b54041e1be0eff8010ef9ba6bdf005b5be49d8f2056c2d9a9c9c47590746aedd7815397fec871f64d50dd32e8579142034cd4d473743fab1752588eb14cb59ea80d36d72c1ced4231b6896bef6025766a34f5cc26809e86fa49,
       0x5b4b555aab25acb4558aae5a4b3556aaa59cb2554aa6594b1552aa258cb0550a9e584af54ea9a57cae54ca965fcbe56cad65f4bd56aad25ecbc568ace5e4bb566aca5dcba564ac65d4b9562ac25ccb8560abe5c4b755eaba,
       0x31f81d8ed7f18fa97fc4c22fb50ef9297c589162b1ca8484e76a3ef627e0c559e8124ae024760757d2d09e257b54fac591e552448faac7931040514a7973326dda225cef805c23307fcc9b08140e9d775b00107127368d405211319ba4684e489e601f45,
       0x524a3536a6a51ca2534a66514a1532a6250ca0530a5e5049f52ea5a4fc9e52ca564f49d52aa524ec9c528a4d56cac548a8e564ab546a8a55caa544a86554a9542a8254ca8540a7e544a753ea7a53ca653ca76534a553aa72,
       0x4458810b569614e48784f879463957620c2711b8088692186a703bbc2a56331b604e6b7ed1462506ea89ee594b4c268e563a4115ae9e8fbbccab38c72e3f3220e9b96e9f90407a3c521b4201f23d14f38a825756e59e1c408347a9283eb47fa69c49ec3b,
       0x44a884f09de444874ee9da43c864ec9d6434854ea9d242c844e89ce424834e69ca41c824e49c6414818e29c14dc9a525a464d499522a424cc98520a3e4c49751ea3a4bc9651ca364b49551aa324ac94518a2e4a493916a2a,
       0x5857f196dbc99a85d7c78b20076b4152344ab1f02fac984d8f7456fb2701075c080de8335065dc82199f11a130a6fe532e933a66a48fd6678a991d238dc5313f59689b1b58166e242a77630000000d552e43410ea2f76741b2e900b41200d24ae42ceba9,
       0x3bc764cc9963b4754ca9923ac744c898e3a4734c698a39c724c4986394714c298238c708c097d4949150320248c905009fe4848f4fe9fa47c8e4fc9f64748d4fa9f246c8c4f89ee4648b4f69ea45c8a4f49e6454898f29e2,
       0x7289ac9ce2455e4c66c7d55097e46e0223a30a0529347a3d9d7b49b49b990b9a8c0d4485a7957ecf50c956f10cdaa81e431f2d015185368547dd0520ede3108dfad8377d181157c21add21182ee30579efc7a93b81e4ac3341c8d07654312c03182558df,
       0x32c644a894e324634a694a31c624a4946314614a294230c604a093e3045f89e93940a804e11be4047f4de9ba3fc7e4dc9b63f47d4da9b23ec7c4d89ae3e47b4d69aa3dc7a4d49a63d4794d29a23cc784d099e3c4774ce99a,
       0x7dc2bf97e577e15b3cc5b8a5083b9d61aa8cc9fb92f248630b6f67218e73c5966c5b01c6bcf42fe7a03bf708c9146209a3ec1cb3b5800000037ca6c01b08a156a3e81c13b441796c13417922d2108accce4e3812811858d5242a908151ed95a99c3c72df,
       0x29c524849062945148290228c504808fe2844f47e8fa27c4e87c8f53826f4bf17a37c6e4bc9763746d4ba97236c6c4b896e3646b4b696a35c6a4b4966354694b296234c684b095e344674ae95a33c664ac956334654aa952,
       0x74a39e9937785e3f30652f325783cbf8feffd9ab65a22d154c5e2ce18a3b179283a58159d962d442f89e922c9b55141e10410be1c88802f901e0d5a3a50a713f1a10d8b4b48b067a3a936e3ba1a188332c5262bea3886275b1c3e934c671c95c8c4a56c6,
       0x20c404608be2043f45e8ba1fc3e45c8b61f43d85a8b12fa5e49d1362f45d49a9322ec5c49892e2e45b49692a2dc5a4949262d4594929222cc5849091e2c45748e91a2bc5648c9162b45548a9122ac5448890e2a45348690a,
       0x65ca68a4bd8b14f470e7892744e5bcf1b5cb49259c4e61a2324e873c1104e2158b348412fdc563e009a8696d8b877273b321654e19994ec25ba877a5b757467680995a3f4d76e2c43edb3650460b8c46f758a88e24aa83a5fe21196464c1b21fba6a20aa,
       0x17c2e43c8761742d43a87216c2c83886d2724d47b0f226c4c4788ee2644b4768ea25c4a4748e6254494728e224c484708de2444746e8da23c4646c8d62344546a8d222c444688ce224434668ca21c424648c6214414628c2,
       0x331701ac3ac5cb8545291e7102bc4411271774ba1afa65f25e38cd6f9f0f631023cc696c6964aac68ab5d3ed67c21cabffc44833bea7b948d11c99c880f143cc7c2a258ffcf074cc30261a47107f91cf4e52293d077913c4df45aa0a1a1979cf0c8e7bb3,
       0xec1c41882e0e41b8168291ea3c4590ae1e43b4568aa1dc3a4548a61d4394528a21cc3845089e1c43744e89a1bc3644c8961b43544a8921ac3444888e1a43344688a19c324448861943144288218c3044087e1842f43e87a,
       0xec0c2106995034b1be69b8fb1955a823b6fac8f2c12a5afbd2d45ad3377490b1e666dd69fc33c1ee361c58cbfa346bf48562b4363acc08306c50f83c81eb24cb119a9e2348c516489da7132b9d8a7b72f0f06ecab52ca943bc8aadbe0c8fc8cf8c369aa,
       0x9c128050061622b43706a15c2a4348661542943286214c2843085e1442742e85a13c2642c8561342542a85212c2442884e1242342684911c224250461142142284210c2042083e1041f41e83a0fc1e41c8360f41d41a832,
       0x17d485a8170ec6be938bbcbfb1e3c77b5ed2ac53bb96eb23951c999c39ce5ec42be56d0f40c1348582ff0898574b0047bccc14768a9bf98b47be1a09979ff1ce4f2ab24888971778d2e7d31690bcb6e918c9081b6e26118183f51b30896c5559bcb06eac,
       0xda1a4150260d4194128210cc1841101d0c41740f0190bc1640d0150b41540b0110ac1440900d0a413407009,
       0x2ab2941d3b550adaaa0a3a200277b2fb0dc69c90d1daf23858228c6ac06e4b853f66cfafef90f06b8b81e27c23119acf8d7e1a1c31952017870332673e438]
    premises 218 216 8 data → attained 218 216 2 17 data := by
  intro data
  exact attained_by (m:=1) data (by decide) rfl rfl rfl (by decide) (by decide) rfl

theorem code_228_12_7 :
    let data : List Nat :=
      [0x40000000000000000000040000000000040000000000000040001,
       0x10000001000,
       0x10410411240,
       0x40011450040,
       0x67c8790300e6748690100a66c858ff006664848fd00268ab99069f6682b89049f267ab79029ee672b69009ea66ab58fe9e6662b48fc9e25caa14fa9dd5c2a04f89d95ba9f4f69d55b29e4f49d15aa9d4f29cd5a29c4f09c9,
       0x30f34025ecfc06876310834b88d347032fbc20c24e301466a823b0b8259bee18c6c60d7e1a0615210181fc8029ee61076998946e0c31b2a80fe74a00e77204c39ac3611cc1b902707ffda037e880202196040d990c54fb886f0ec30c55a0ea0a102bbf38,
       0x5dca384907a5d4a284d0826a4bf45909d69cbe4570a5694bd4550a16bcbc45d0956b4bb45b0916acba45f0996ba3445c8296b23345a8256aa3545e82d6a23245882169a3145681d6923045481968c8990701668488905012,
       0x5e40e83300a4134d68076e1985c1c143cbcd41a226e056f1d01ca9e424116608cd6b0d30f4072f5b02e60120e4d22051e4d857d26c3feb481a328b047a3d82a80dc23d9bc09bb360e080a88798e42cf2d60f8bfb0463c785745cc39c416184ea806fcd18,
       0x71add82e846712dc82c84270adb82a83e702da82883a6fad98268366f2d88248326dad581e82f6ead782282b6e2d68208276d2d481c8236cad381a81f6c2d281881b5fca784f0865f4a685308e5eca585108a5e4a484b07e,
       0x3703fc2bd4b416e2660da568853ec601bdbd603d3010dfc52892ce08359aa80ea6fa002e2488017043abc2214ecef01457081391c434c3d00dd8ec0a000f05119b832c03015026b06019906b0c4c3bd17a1877ac01ee628106f082a83ca0a99de0b01a08,
       0x70cdb592b0e704da590b0a6fcd958eb066f4d858cb026ecd758aaf26e4d6588aee6dcd5586aea6d4d4584afe6ccd3582afa6c4d2580af671c1d82f0167141c82d01270c1b82b00e7041a82900a6fc198270066f418825002,
       0x1d82b027e0fc09ec870fb01d07a565c2c5e660ce9aa04755b823f51429f5361818750e639805abe781628da07d1770e15b68790a543400800def6203a598030938c29c17415f5180c3a9d85aa12c19fd520496ce1075de07ffda0326270126385025b458,
       0x63cc155eab2634c055caae614bf55aa9d60cbe558a99604bd556a9562cbc554a91624bb552a8d61cba550a8971ad1597015712d059501170acf59300d702ce5910096facd58f0056f2cc58d00171cdd596b16714dc594b12,
       0x84d5dc41e812130b0001725c870ea4042680019100403364400897382ab5980c36770b86af06664e42d9204115adf0509100644bc840d2ba16b76e04951881817f82a97520b02d90d463186d3ae42bd4b40fe3df05a744063c11c3cff3c185c540512958,
       0x56ca792aa3e564a6928a3a55ca5926a36554a4924a3254ca3922a2e544a2920a2a68ccb572ace684ca570aca67cc956eac6674c856cac266cc756aabe664c6568aba65cc5566aaa654c4564aa664cc3562aa2644c2560ab6,
       0x2a984c305318194a9c0c56b104d7614160d8207c7360facb2080a5982e90e60b7b74022ca4037debc2fa44a17b5560bcbc684d56d419e2f401e9420debb8878aaa03ba77c1088e900000003e0ad02d5d481619b70b45fc846c33c17ea120111ed0d0f818,
       0x3dc758a29213d4748a092d3cc7389e9353c47289c9315ccb3543a625c4b2541a5e5bcb153fa5a5b4b053da6e5acaf53ba6a5a4ae539a66584ad536a5657cac534a52574ab532a4e59caa530a4a594a952ea4658ca852ca42,
       0x1464b4273bf20c12550e124b87410e42a1a520c9dfb0595ee81c86bc2db81a1a710b0e02ab861b1c41076d80af1450edc3307b0c002883180b3bfa04ec4101f80743148361b2a970c24a48542ae01430f208de820ee34788147b42abe620bb80003b5768,
       0x45c858c296e454848c096a44a834be966442824bc96243a814ba95e432804b895a42a7f4b69564227e4b495241c7d4b294e4147c4b094a40c7b4ae9464047a4ac9423fc794aa93e3f4784a893a3ec778a69293e4768a4925,
       0x87b6303a6a1a108290028aa283e37bc31cb121804700ad99683f6a601a728201126a0b78860773f58403f44144862022ce2835351835526419b9f00a6a81038dab01877ac030bc909d49a076f71444c19017692a02b9ff86b98ec3fa4f816c70e03a0778,
       0x4dc954de9ae4d4944e29aa4cc934e09a64c4924dc9a24bc914da99e4b4904d899a4ac8f4d69964a48e4d499249c8d4d298e4948c4d098a48c8b4ce9864848a4cc98247c898ca97e474888c897a46c878c6976464868c4972,
       0x24200c2e39fc1a91c20d0dcc04c919010c4f80bd7400fb77007ba07024b094099cf0046926831b2a831ea521668d10a540b046a2081bbe8a06baa80edf5f879b4403030ea0cbd3b02e5b304461dc2f8410181e5109e4b704623141f920805bcc00e0d698,
       0x2bc5145a8922b45045889e2ac4f4568a62a44e4548a227c4d85288d2744c8508892844b84e88529c4a84c8812944984a87d28c488488794f49b4e91be4ec9a4e71c64e4994e51c250c984ef1ba504974ed1b64fc964eb1b2,
       0x260a4815791202fb2f0d201b8859b203e187c159082005e3d00cd9102de5061f530b10a5f68561cec0b9bae0cee8c0eed8887508f02273560c8032068c4501489d02e21921c4e180d760b85396700f3a700dc8520fc98106dbbcc27ecb40ae1280609a78,
       0x33c6147a8de334604788da32c5f4768d53245e4748d131c5d4728cd3145c4708c930c5b46e8c53045a46c8c12fc5946b0be2f4584690ba2ec574670b62e4564650b22dc554630ae2d4544610aa2cc5345e89a2c45245c896,
       0x802e7436e8a411298e019fc581b38c03507321c815d0e6a2f85b3d6c0464060f014f0f0c8a06791ac21dee60ac16b06fe870088d7431108c1c7bfe0f5f4d858ab3807fee011fb070e4f93067d2201de93a091c08077cbf8389c3038c2461d29d20991f38,
       0x39a7149b11e3927049911a3a26f4971163ba6e4951123b26d49310e3aa6c49110a37c6b48a8fe38c6a48e9063846948c902374684888fa36c674868f6364664848f235c6547e8ee354644828ea34c634808e63446247c8e2,
       0x3e831108c1e30070df4ff8471b200d0ec614bf090f3c64053d8d81fb14809039e0871dd83cdc143590e419d35409756303867741c4c2405f6db0c659588bd2ec4055ba11cc2700b853840432c3900c61b7f1008fdc203183c81e04920000000ddae00,
       0x22c3f4368552243e43485121c3d43284d2143c4308491fc3b42b03d20c3a42f0452043942d0411f4384290391ec374270351e4364250311dc3581f02e1d43482302a1cc338210261c43281d0221bc3181b01e1b43081901a,
       0x3ed7e41e605e02c1140ec7b107dfa003e6a840e05d8011613843ae2c3c6fae16832f095eae83e5ae42234d60399630fa3a988bd8c83732dc13a646031416048d29432a3de169c160869cf02aea541fff6800d7550eb75588dedfc3ca56413ae16008aea8,
       0x26a474470762624644507225a4544306e2524444106a24a4343f0662424243d06223c4143a85d23440438859,
       0x8641243495ea0d66aa01ff7984f9ed03980b419fae106853083152f422188404aa560ed80c8921670396c320fe5d303730e853e49036524016a26f07747282a212827af2e01afa40f93cb08dec082f2c2c0f479f01cf22844831035cf6418383208ef990,
       0x0,
       0x4b55283cad3418484f07f1ef837c364242bc405a64a0fa9c40]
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
       0x5444441d4df415d4610fb19400ddec841902e0f4b0a046dca05968ac1a5b1214d9670ec8ab0079d3847962c0eead9037ade85c9ef030ee5e12ccfd06136b80e90844965100e8f0d0287b48614e2829e0b417d39c0d273001b79344136560d009d03a6150,
       0x61caf83d06a614ae83f06e60cad839062604ac83b0666bcc34450796b4c244707d6acc14410716a4c044307574cd744b089744d644908d75cd544d081754d444f08575a2a44c8197522b44e81d74a2944a81574228448811,
       0x48da640c8bea0c5efe139cc082c0d583382860ce6bc08a4e405321401199dc116bf612fecb01e24cc352c4e07c3cb074ca7061119c1b292014c17a10819601b6f7039626e0c4b76056f1d056b35021052013e0610fa1f401485e83f67720f22830566918,
       0x7bc1782700e7b41682500a7ac158230067a4148210027baf382683e7b2f282483a7aaf18228367a2f082083279aef81e82e792ee81c82a78aed81a826782ec818822772ea81481f77aeb81681b76ae9812817762e8810813,
       0x5f98a83f2cda199169060f45006e9883fc2440b667504365e85c0a803baf4c17a7aa05dbc180e38a0457a220b073e0340468578834344ea014c00306073681593704b26480d5bec01c946840a8bc0783d408de8213b0c583cc0bc334cd010fa3105ba108,
       0x7bae75c700d7b2e65c50097aae55c30057a2e45c10017bcf35c6b7e7b4f25c4b7a7acf15c2b767a4f05c0b7279cef5beb6e794ee5bcb6a78ced5bab66784ec5b8b6277ceb5b6b56774ea5b4b5276ce95b2b5e764e85b0b5a,
       0x4b64c81136400f79ea1195770246a443783ea0c96a80666ac05834141532c2114e2d12048c814b4c8375fc80ac4d6060c188639c001edd5e1102011011c500d3cac39bc4608f28705afcf868cc201bf1521213ee0f40c900000003de8a20a79a40513128,
       0x73ce35a6b3e734e25a4b3a72ce15a2b36724e05a0b3271cdf59eb2e714de59cb2a70cdd59ab26704dc598b226fcdb596b166f4da594b126ecd9592b1e6e4d8590b1a6ccd758eb0e6c4d658cb0a6dcd558ab066d4d4588b02,
       0x63ff9c3beec6179bf2087393007455443ac3809961a0296990588a04382fca16fad00786838153998473d4e0925cc01a23684325743a142a13348107078f81c86bc4cf52c0b313c0208820359e901283420a6e69122fc302c6730376b800e120d0709838,
       0x69ccf57eaee694ce57caea68ccd57aae6684cc578ae267ccb576ad6674ca574ad266cc9572ade664c8570ada64cc756eace644c656caca65cc556aac6654c4568ac263cc3566abd634c2564ab962cc1562ab5624c0560ab1,
       0x5af910118b360da430102702816a4e033951409961a07a8b1863ea201481061139ab110a8c806dfc433be1807781c0654d984ec7f845511e1ae4470556b300685ec37a9060717eb055f0005ad5e84247c61ad23607ea1f8066e7c3bac5e08b1190499008,
       0x5fcbb557a965f4ba555a925ecb9553a9e5e4b8551a9a5ccb754ea8e5c4b654ca8a5dcb554aa865d4b4548a825bcb3546a7e5b4b2544a7a5acb1542a765a4b0540a7259caf93ea6e594ae93ca6a58cad93aa66584ac938a62,
       0x6063c838761a19647d08db55814ddcc4352600928ba038b3a049ab6035ebb614028f08f14e82212a83f1c400bc62901197e833951438f8f612277608a32e822c65846ef2e0ca1e302b135844794c12f0a20a57f311350781d0998314b240e6c6208076b8,
       0x4ba934e69be4b2924e49ba4aa914e29b64a2904e09b249c8f4de9ae4948e4dc9aa48c8d4da9a64848c4d89a247c8b4d699e4748a4d499a46c894d2996464884d099245c878ce985454868cc98144c858ca989444848c898d,
       0x4b33f441d5841a822204615680f6f2c2e1f9e094a6b06b028856019446d2dc1b85e606438400876042fe6b205cf4e075959062964842d36c1c249707314f00d82fc35d34c05ccdd04a2c48676a9c3f751e1b59f408db5580d84f03da63a07484203d4f50,
       0x53ca35049fe534a25069fa52ca15029f6524a05009f251c9f4fe9ee5149e4fc9ea50c9d4fa9e65049c4f89e24fc9b4f69de4f49a4f49da4ec994f29d64e4984f09d24dc978ee9ce4d4968ec9ca4cc958ea9c64c4948e89c2,
       0x4e432832c8fa145c670b4a230226c8043053a0b9da2001dc903513e434130e1291e8099b3a82905f440ea2a0edcb0012e3f02483a83272101046fe08577f82f9d743ecf1a1200e3022baa05cd3ac0dbe8e0d8a4f0f2ad001b02102d78a00b1373084acd8,
       0x37c6b49691e3746a49491a36c694929163646849091235c6748e9063546648c90234c6548a90a3446448890e324638868fd32c628848f933c618828f5334608808f154ca750b20a544a650920e55ca550f206554a450d202,
       0x4cca344919de1c660504a28600cf65c2a6778073a96083d9e85daa8445ee581d740a066dff00f73143208980582a50661ca0682fe0382fca1a470d09bb360146e783b49bc07b69c02e10f8645780319c3217ec060980dc81b23443d4c6209f3da00bdb28,
       0x3fc7b4b495e3f47a4b695a3ec794b29563e4784b09523dc774ae94e3d4764ac94a3cc754aa9463c4744a89423bc734a693e3b4724a493a3ac714a29363a4704a093239c6f49e92e3946e49c92a38c6d49a9263846c498922,
       0x4d56d44d01de18a12d041bc2018a2a4243d58065fd60a089a8351bb426ab6a0bae3c0a3a6882ff94042b90e14a52800000003d7e30426ce216b386013ce5022c4642de9e80c989c07ad9383eaee04a39f41a2368036b7d014a1402b3298096d1608d0978,
       0x2244344687e22c4244487a23c414428762344044087221c3f83e86d2143e83c86920c3d83a8652043c838861422834c717e42a824c517a43a814c3176432804c11724147f4bc96a41c7e4be96e40c7d4ba9664047c4b8962,
       0x35d34c2a92700f554b0ae9f203d1c883e7736126bd20045d302f68b82cd0a810b6cf094b65030b4c04a8cf616890b00432383823184c60bc1a1ffd0222e00271bb827499e0a14140ac9f6847c7004fc1f81bc0fb02dda4820f38c29b6b607f5990975e00,
       0x2bc534648be2b4524668ba2ac514628b62a4504608b229c4f45e8ad2944e45c8a928c4d45a8a52844c4588a127c4b45709e2744a45509a26c494530962644845109225c4744e8862544644c88224c4544a88a2444444888e,
       0x3d090027c3b01119ee0a40c1837521c4873da147e9500fa0003ae23823ffd20dedeb0b978783f24104e22ee188e22018cf9038d2e05074ae18a80302c7ea02d8840250a6c0c572e0c288c831faec525bfc1715ab0232be82c70f41c2dde0a76390be4ad8,
       0x17c2b81501e1742a81701a16c298130161642881101231a5f47f0ee3125e47d0ea30a5d47b0e63025c4790e22fc5b4768de2f45a4748da2ec594728d62e4584708d22d45746c8ca2dc5646e8ce2cc5546a8c62c4544688c2,
       0x4701bc1eba3612ce740ab82402a1b4c4ca90015a29302daf503f93641d87920e93ef0dbf4982ae284508f0c153b0f01e26c024471c52a92213fa4203823183e06e8197c6a0fc6930be71e84adff82f468a15e096093a8c8304f3046a30210012b000a7f8,
       0x1fa3b43705e1f23a43505a1ea394330561e2384310521dc3742e84d1d43642c8491cc3542a8451c4344288411bc3342703d1b4324250391ac314230351a4304210311942f41d02919c2e41f02d18c2d41b0251842c419021,
       0x4559e81ae5be107c370d8df8815ed484f103c10c20a00f1f184eb08814d020118bb30c9a9002320304ad9221062d302d69005910c82c818e1678710a2857828aa283d00360d614b008a6d844ae082ceb061533bc0c2a03836e8a4448bda129ca6013f560,
       0x0,
       0x51c78c2795ca1455140dab0601bd30c45204a10c47b03c97b84e77e41ff1bc130b7d0e670301c2ce4490a3e13c96e028b1f8]
    premises 248 240 4 data → attained 248 240 8 9 data := by
  intro data
  exact attained_by (m:=4) data (by decide) rfl rfl rfl (by decide) (by decide) rfl

theorem code_272_2_19 :
    let data : List Nat :=
      [0x2004008000000000000000000000100001000010000000000000008000080000008,
       0x10000000000000000000200008000210008400210800,
       0x1aa154,
       0x55ea8,
       0x6accb41d0356fcd541f03974cdf42103d79ce94230417ecf342504583cfd42704983a14426805834ac957002832fc956aaa7e2f2954aa6792e8952aa2742de950a9e6f2d494ea9a6a2ca94ca96652c094aa92602b6548a8d,
       0x77da969496565c62b445bf9ea671f1b1b0c3e183892c87b6385c7622a967e310ef534b03efc2c47ce2417e389e3a467905f62288871b423b86f32ac55206b1cd85e8dfd3b89d787a23195229d18c82de39ce6ab6e0479ea427ec780000012b147e915643,
       0x8650b604c0685d0a602c0285509600bfe84d085febfa845075fcbf687c0a81300287b0e8128228730d81081e86b0c80e81a8630b80c81685b0a80a8128530980880e84b0880680a8430780480760cb781902e65cc141b031,
       0x6a87a629e08b16c09bec3930740811baf844389dbbdab60bd41a116325b4e3065c1d4749a1313472115a485455f4fc3c888f18f3e68a9883c8f06ac15814a31da47032a9a925b3b606c3b458c0168258bf98e630222e4456967348bca185c6fbba306924,
       0x7b4f55d8bae7acf45d6baa7a4f35d4ba6835055f8bee82d045f6bea825035f4be681d025f2be2815015f0bde80d005eebda804ff5ecbd67fcfe5eabd27f4fd5e8bce87b0660b00187d0e60ac128750d608c0e86d0c606c0a,
       0x2378beb41024c577d2ea9b98d0c7be91ffdc10313d0265b9de0b960c9593e8c46514e2ed5d01fa16488b0114b543c0194b4046cece8568d7d76884817a3da6b269b87fc599e3834e365c7f7ee85992f2819eab9f460b2ba75d85c20eeeadb4f33097b434,
       0x704df5acb56794f15d0b9e78cf05ceb9a784ef5ccb9677cee5cab92774ed5c8b8e76cec5c6b8a764eb5c4b8675cea5c2b82754e95c0b7e7e4fb5e4bc67dcfa5e2bc27d4f95e0bbe7ccf85debba7c4f75dcbb67bcf65dabb2,
       0xd90d1f6983815356c5f5113107af9920e7e88e6b4630857f346a7e882b7b92c6bfa2267f6617ea70c6dd99d6719c23185f7532f810f810603289c6a37cb7e76812067bf5f09c62905c7c74c0c1aabb00d948daecbc43b541c6eb2e3700fd349adc0c5e,
       0x6ecdc5a6b4a6e4db5a4b466dcda5a2b426d4d95a0b3e6ccd859eb3a6c4d759cb366bcd659ab326b4d5598b2e744e75bcb7673ce65bab72734e55b8b6e72ce45b6b6a724e35b4b6671ce25b2b62714e15b0b5e70ce05aeb5a,
       0x244b448ff6864cb19503b4d204e5a6b0c2ea5d7b13f840336b6e10250f7b34a091b5259cbab846ee91df7ece1c622a8667437ef602abce3c9c8101ec259c25e809934e796d25cf82e108913b199abb50618869e06df538a13460a2e116281df5d297eba3,
       0x63cc657aaf2634c5578aee62cc4576aea624c3574ae661cc2572ae2614c1570add6a4d3594b2669cd2592b22694d1590b1e68cd058eb1a684cf58cb1667cce58ab12674cd588b0e66ccc586b0a664cb584b066f4dd5a8b4e,
       0x633365933d765d0a84a6a89087985219d6f68a2dac00933b6f8aec942a96dedffa808beb48a7430e7b4a3319865ddeee01d04899df3f3a888b498a6f2483a1cf1adbae083838c5dcc3e387012517284ac5000000091f4ab072b939d353945be7f0640e88,
       0x53ca6528a4e534a5526a4a52ca4524a46524a3922a41604bf56dad65fcbe56aad25f4bd568ace5ecbc566aca5e4bb564ac65dcba562ac25d4b9560abe5ccb855eaba5c4b795cab6654c9580afe64cc857eafa644c757caf6,
       0x84039128e48a61d0a0ec6cff68082a9b394055d1f86aeac67c644246bf1da351e0d9b0c314a313f90c0b0dc46887f8f9d9b21082e434a4378060fbacca5b5024fe1ac1844818aa5488c29612147d1bfbfbc8ca6504f1049414f01933b1e51c778442d85e,
       0x48c908fc9f55b4b554728a5acb4544a865a4b3542a8259cb2540a7e594b153ea7a58cb053ca76584af53aa7257cae538a6e574ad536a6a56cac934a66562ab532a6255caa530a5e554a952ea5a54ca852ca56544a752aa52,
       0x72d6b940b51657171d30eec634db0e545b1d88d515ff10549e1cdbcd420f424365870e4b09705b89c37e1f9c1a8bd6c0e3e7087a99a9cb3c450bbc87fea1b2495c6178c598d0a3ee5a90cd4eb96f9145a9d877fc65c1fb170aef31e14c360e7a6a942b19,
       0x50ca051ca365049f51aa324fc9e518a2e4f49d516a2a4ec9c514a264e49b512a224dc9a510a1e4d49950ea1a4cc9850ca164c49750aa124bc96508a0e4b495506a0a4ac94504a064a493502a0249c925009fe494914fe9fa,
       0x2fd93046d250077692717807e0d3f77428223022efbaf0a14208d51d345d46c2ec860b52950133199a3d0c2c7f25e67d55e83924059b7d10548ff0852c52e69dc49976b4c9b83c7a86cf997b3cc9a837fca1a7beeb71f8b830be1b73661df5ae7ae801eb,
       0x45c8a4f09de454894ee9da44c884ec9d6444874ea9d243c864e89ce434854e69ca42c844e49c6424834e29c241c824e09be414814de9ba40c804dc9b64047f4da9b23fc7e4d89ae3f47d8d69a951aa252123e514a151ea3a,
       0xf7e023dff08451dcdeec40601ae7a62e92f7883ed189d8667289c0d2779aa8f326dc7b5ba5573b811e02f859fa1947b8bcd74dd49256dad1e2b9c0b827de7994deb1e0b85ec781ed952367893713df43adafa00b12bd625dddb24783e69168d031d1514,
       0x3ac744c49863a4734c298239c724c097e394714be97a38c704bc9763846f4ba97237c6e4b896e3746d4b696a36c6c4b49663646b4b296235c6a8b095d4828f4fb1f247c8e4f89ee4748d4f69ea46c8c4f49e64648b4f29e2,
       0x214fefab3be90c9c126b4c3ae471e19a7be725655ba68ad393635056ab426f5bac626b47a276ca2cb33e3b55b46748e684f06e954c3d6be6dac810b036f1c656697c6bd5215f36ef27873248fac8cabe9e0deecc92e9a05277acb46e22a45a2b2712b9ff,
       0x2fc5e49892e2f45d49692a2ec5c4949262e45b4929222dc5a49091e2d45948e91a2cc5848c9162c45788a9113ea7c4d51a63e47b4d29a23dc7a4d099e3d4794ce99a3cc784cc9963c4774ca9923bc764c898e3b4754c698a,
       0x3eb743c8f2aa4dd8d571f1ece2bbd9e4391338874feafc5bb325a1babbbe050a52f9edd94d52ca12a2ab7c40d6fd80813d70429919a14ff451882db394fde3f13d84cc9f50c12f172aa826240d71c36cf685148e703f8361611c7b74cb5467f16ec9913c,
       0x24c4846c8d62444746a8d223c464688ce234454668ca22c448648c5352694af15a34c684ac956344674aa95233c664a894e334654a694a32c644a4946324634a294231c624a093e3146149e93a30c6049c9363045f49a932,
       0x2a8634b28759d211470bc864b3b8ebc22c866953b1f4a7fd9b65e6cf24d9431583b1d185d41502dd0c955b48f7532f1360913aadda4154e50a55ea6ffa5e330c805b8cf2e4c6c312c4e04938818d2f810b52c86b2ac77b24cee831cec5453cf2ad34a6e3,
       0x19c3244087e1943183e8792ba5648910e2b45548690a2ac544849062a45348290229c524808fe2945147e8fa28c5047c8f62844f47a8f227c4e4788ee2744d4768ea26c4c4748e62644b4728e225c4a4708de2544946e8da,
       0x6ae77f12fee9d72df8eff812d5177d4bec3029319928ef48dc3998613353599241a56cbb5a539b7e4267c3f0cfa29e900c9651a78ba09d5c54ce57a6b0fca5fcd6b1c44ed98fb8630bd8b7527d1f42af0f9019692fafaaa44b5503b8f208c264ced3fab1,
       0x21c424608be2144145e8ba20c4045c8b62043f45a8b21fc3e4588ae1f43d4568aa1ec3c4548a61e43b4528a21dc3a45089e1d43944e89a1cc3844c8961c43744a8921bc3644888e1b43544688a1ac344448861a433442882,
       0x360b65a9d439d28203081ceb043bc0097092112baa9e56fda446c9850cded6959a42a43500f665bf28f6aadd6832d2f1134a536ed0ba43314deafa6dc30034fe3812f6c82d067fa094627652690ba4693252639706601d13b8cad97978e56720cc5c5eb1,
       0x16c2c4348661642b43286215c2a43085e1542942e85a14c2842c8561442742a85113c2642904e1342542684a12c244248461242342284211c2242083e1142141e83a10c2041c8361041f41a8320fc1e81882d222434630c2,
       0x3c16c58870eb93a179013919b55f04d85ed0d99005a8bc78e156b885adb95ecf07238b09198303c46a75b174c4cef070cd2739b91b93e34dcfb96ec334d8f438fd7096153151aa3a2744615c1b4f09af245719e40e26d925194cd3686a6105814ecd5b42,
       0xf21d41702a0ec1c4148250e41b4130210dc1a41101d0d41940f0190cc1840d0150c41740b0110bc1640900d0b4154070090ac1480500618a3043d0761842f43a87217c2e43886e1742d43686a,
       0x45283a1d844a502063a69f8482e01a1204be14b1a1465a89c62b232a0e30f30b8b4fe2a9faa38ae1d84f0facffa33a0e7fc051521e814cd5d79a14c964aed4ebf6127c1efcff2422a331d425ecb7a1fb878a9501c6959242e3f48922c138de07302f074c]
    premises 272 270 9 data → attained 272 270 2 19 data := by
  intro data
  exact attained_by (m:=1) data (by decide) rfl rfl rfl (by decide) (by decide) rfl

theorem code_276_6_11 :
    let data : List Nat :=
      [0x200000000000000000000000200000000200000000200000000000000000008201,
       0x4000000100001040,
       0x104925958,
       0x22016cb08,
       0x82a2444280d824aa94f00a81ca994d006814a894b002822f294ea9281af194ca8e812f094aa8a792e0948a8678adf946a82782de944a7e702ce942a7a6facd940a766f2cc93ea72672bc53ca6d66abb53aa69662ba538a65,
       0x6c352c146a9003deb909a0d80670ae8397ad819cfe903e49500000002414541be4a011481286d5254097ac201b6f7098021069ba6847c3181b364f0163398698f703e010c0684f2090a35865ce8003cab4064c4e0afcfd04c35c42e758e14d57f05868d0,
       0x853078108138430580c80f68cbf831056684be83505e67cbd83305a71cd1437061714d043b06970ccf4390657ace343d06d7a4e244107579ce143f07183cf544507982cf4443081834f344707d83a2544481183226446815,
       0x6802f443ecac0a299009c76b03d82180904981c5aca0f73cf82ed254298eac0c665104cdbc8644fb035c5a00db8b20aa49c0293e981842f01654cc0c382c8474bf423b694082d43076ca2854713033f7b6157f6b06c75a00bf0a42300f0178dc90e0fda8,
       0x855075f0bd684d065eebce845055ecbd289c1482300a8941382100688c1281f00289b1082283a8930f82083688b0e81e8328830d81c82e87b0c81a82a8730b81882686b0a8168228630981481e85b0881281a84b0680e817,
       0x655181d30a81661fb1180b6869aeb01822b60145320844f18606f8047df6a1bb1d8042cd9057362c49af48034c3d07c830075300009980e1809cf10fd5d813880021fb3819926301ee240638684407400084ef40972f205f3cdc05f75813042a041b450,
       0x7ccf65ceb967c4f55ccb8e7b4f45cab8a7bcf35c8b8689b046030098930360100588b025ff00189d10602bfa8950f600bf688d0e5febf28850d5fcbee87d0c5fabea8750b5f8be686d0a5f6be2865095f4bde85d085f2bda,
       0x4b16a80893500f9e0c04362005c39603f0aac0e96dd09c2890219f6c0da71e159ac30df19484313e027073606a79d04d12785469603eb99e12d93208165001abdb41b224a13a54c0ddd1285d93141c28fc03475b06cc7a860ea8c3befc019c79c06f6f58,
       0x73ce55acb4e744e45aab4a734e35a8b4672ce25a6b42724e15a4b3e825015e4bbe81d005e2bba814ff5e0bb680cfe5debb2804fd5dcbae7fcfc5dabaa7f4fb5d8ba67ecfa5d6ba27e4f95d4b9e7dcf85d2b9a7d4f75d0b92,
       0x50101841fe881e487105a976851aa4045d6e804fdd5074880873efb013ac221454970ec928019eeac1fb33c1d9f7f03fc8204cd20448ebf8081f1a0878368710d680cf17a1647200eddaa02b53cc23677a180d3a037447057d654423e020caca10988ac8,
       0x6bcd458ab0a6b4d3588b066acd2586b026a4d1584afd69cd0582af9694cf580af5794ef5c0b7678cee5beb72784ed5bcb6e77cec5bab6a774eb5b8b6676cea5b6b62764e95b4b5e75ce85b2b56754e75b0b5a74ce65aeb52,
       0x41857038a7e812bc6309ccca0359e90074e1e091e790271bb844cf3c3e05ee14d02008214c8218be41520341327cf0f906005b02d41fe122033f0e04d4d1049ebd445494e18af5607c83000633e41552021212f40ea73886ed7001b1d680190e10650748,
       0x634c3568ac662cc2566ac2624c1564abe61cc0562aba614bf960ab660cbe95eab2604bd95caae704dd59cb2e6fcdc59ab2a6f4db598b266ecda596b226e4d9594b1a6dcd8592b1e6d4d7590b166c4d658eb126ccd558cb0e,
       0x7e51e419ad3e0e01f010955c813e5c01932321da46106978003e531440115e09d0b207f7cb87ba84012ebc00f79ea0f099c02f20741fecda187d88063943041d19c43842e0ec9a507f4dd85a262013eb9c12165f105eac83eb2c823c3461488590294a50,
       0x51ca05049fe5149f5029fa50c9e5009f65049d4fe9f24fc9c4fc9ee4f49b8fa9e54ec9a8f89e14e4998f69e9674cb579ae666cca577ade664c9575ae265cc8572ada64cc7570ad6654c656ead2644c556cace63cc456aaca,
       0x54250426ebde0dbe1102cb1683748583e7b1e160ff308e3e1029fff406fa2205144b025e338391f0c496dda180b4608b67800cdb040b749e0ee962117155067e5a822197e0188940458cb040fcb8488f321eef6f07591a834046845a13203437305d0868,
       0x59cb0524a3e594af522a3a58cae520a36584ad51ea3257cac51ca2e574ab51aa2a56caa918a26564a9916a2255ca8914a1e552a7512a1a54aa6510a16542a550ea1253ca450ca0e534a350aa0a52ca2508a06524a1506a02,
       0x2f8fc838fbe408675e064e03873ff501e152c0a72ce0fc49f02a21281c34b41c59d005d9508291f583b33460d4e40089a648647e90152ce60d82020dafa983ebc8c2a4f0e1669cb03ffae8302ff03cdb1a13c9eb08f82484b959c0c80320c3a5f102e170,
       0x40c7e4c09764047d4be96e3fc7c4bc96a3f47b4ba9723dc7a8b89653ec798b69613e4788b495d5e4b953725e5d4b85332625dcb753525a5ccb652ea565c4b5530a525bcb452ca4e5b4b352aa4a5acb2528a465a4b1526a42,
       0x3444dc036fe20acf9411f71f064d4802605660ae70400c83201e74e043583c1b22c709517f81b1b74077b0a04f0a60454e30369e6c3aaa8e1e39cb0849d3825f4cc426be8033aa903d8dd080a5982078800b3c77110184013d62015435c20e17b0733c00,
       0x48c8e4e09b64848d4de9b247c8c4dc9ae4748b4da9aa46c8a4d89a6464894d69a245c884d499e454874d299a44c864d0996444854ce99243c844cc98e434834ca98a42c824c8986424814c698241c804c497e4147f4c297a,
       0x1adcf41733741d0a150912440357f5032d1c40c1c190676c906c46c01ed58e0830310c6806842ecd02071aa1698ab05f65e027cd74335f5e1227f30abd448592a2c0c11d808506b0d637d858f9582a05d012a4f301299b822a7183d6f8a17448b09aada8,
       0x2ec5c47c8ee2fc5b47a8ea2f45a4788e62e4598768e12dc588748dd2d4578728d94ca984f51de4da974f31da4d2964f11d64bc954ec9ce4c4944ee9d24b4934ea9ca4ac924e69c64a4914e89c249c904e49be4948f4e29ba,
       0x3813782efb580901aa04594806849442d334a09068c118e2407bf46c24c8040709c200e53f81c17683f9a3a06c9cb02da780817a7c2795ca0873930e61a401a88f80f56c22118a808fb8f8284880374c4004ed3b03592d88883442095cc0bb58f0d48e10,
       0x37c6c49c92e3746b49a92a36c6a4989263646949692235c6849491e3546749291a34c664909163446548e91233c6448c90e3346348a90a32c624889063246148690231c604848fe3145f4828f630c5e4808f23045d47e8fa,
       0x694b1432bb4e05b108109fdc0720f382813c408ffb60088b801b3e9c3bb3341e77510a252b029485c0cdbfe050cf80e7cfc02262bc05fd3421c0a00a986701ac39037c5580a50a005150687f673c2b607e0b964f0c4bb482bb95c1099061df2810b18168,
       0x1ec3a4388661e4394368621dc3883485d1d4378328591cc368308553d2774b315a3ca764b11563c2754af1523bc744ac94e3b4734aa94a3ac724a894639c714a493e3a4704a69423946f4a293a38c6e49e9363846d4a0932,
       0x621d3029b5bc0c1d1300000000c5a1c3a336a1bff7b0af7dc83ada6801491a02ff940d526687da4102f34f60c3a5f03698901a34fc33ceb20daf6b040f100761c5430560609d3230bdc2202f821c09c8e22015de0cb9d0030eb702d58660e61a404f9700,
       0x26c4a4568a6264494588a225c4845489e2544745289924c464508952444544e89123c4444d08e2344344b08a22c424490862244144687e21c4044487a2143f4428821fc3e44087620c3d43e8722043c43c86e1f43b43a86a,
       0x608ec37d9da1a7cc30a56ba84409f806d40c013a740ce50686e56182fb6d81141f803ab35819b02c2fe1d01e33720d0252842b81402f3dc080f7a0b6cce03c341c05294a1ee5ab0dedac82733282b7ec40f7f49033ba307e4ff03b68020528cd0f967a8,
       0x1542741301914c2680f0161442581101213c2480d00e2ca564710d62c25546f0d22ba5446d0ce2b45346a8ca2ac524688c62a4514668c229c504648be2944f4628ba28c4e4608b627c4d45c8ae2844c45e8b22744b45a8aa,
       0x529e640e3e7c0116cf0be8188710b74336828160b8e010e0500ae7042d70d01cf4990dc564051a2700664b804a8df0b88e18768d9c3ac5e61284b9002e6301fc0e829c462144862009e3406ecd3c3a1dee04edb80d81c385dfa982d0f281122b802b03b8,
       0x1c23542f0521ba3442d04e1b23342b04a1ac324288451a43142684119c3042483d1942f42303918c2e4210351842d41f03117c2c41d02d1742b41b02916c2a41902515c2941501d16428417021,
       0x6c0e1c36727a19b0a902e95c8005014282f1c1e4ae20f9ec7858af200823fc02990a0a60fb875959041fb9a17aefd00825f018ac682807121b75c910533305fb7e809e43a04c9960c849705348502cbc2614c6d9048ad780b69e0315cb8188e9f0c17f28,
       0x0,
       0x1222942a36a4173e320d1713060b1e811bd0400f6180aeca18]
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
       0x3df93c0ef1321b79b11356af06a6e182fc38a04a57409d8c083a058459dce20cb9d004064600da4302d00821ef8b60ff6ea071ea1c3160a00840cb1758ce83d64cc03652412342812e855070bd542d99d40cf94a08b86c02c13345a63a60e69f10488a50,
       0x854f145108d84cf04550959350d4610a591d0c45d0b19150b45b0ad92d0a45f0a1925094630a99323546082192a3445e81d9223646282591a3345c8199123245a81590cbd971012904bc96f00e8fcbb96d00a8f4ba96b006,
       0x6516e85240a40d60ce0aca35039d89849ce881be1350799cd02cccc0249a1e125f201614198354e7c1c4d1e121d35141ea2880057026094e088eeb09dedb041d58460bab20e03e405c35785c470c4819081c69700a4a8581ce28824953c0f8e6c174d168,
       0x9732982283296b2882082e9632781e82a94b2481882795b2681c8239532581a81f9432381681b93b228148177a4db84907e79cda84f08a794d984d08678cd884707a784d784b08286cf4453091864f345909d85cf2457099,
       0x636168313e72075cc415aa6304534cc04b03207530013e8ae04563ac00ba8606d38f0d3a3b0863f304fff7e1707820c9b4b81a5824407ebe14263401dd8a02218842edb1e1e6e8714a3b10478c682ebdd2077c04120f4a85edd2811ad640aace90cc4cc8,
       0x95525622c2a94d24620c269452361ec3293d2261cc2e9ac1d8310129a41c82f00e99c1b82d00a9941a82b00698c198290029ab3083084e9a32f82e84a99b2e82c8469932d82a84298b2c82883e9832b82683a97b2a824836,
       0x73e7e02187fc071ec10b073e02fc2905f91d211ace7066c4981a4e6028553218d10710e62c065c6b02387b4091ef6167f088451b6810857e0511da0bcacc877b67c47098c190f870b5c728298ac453148e11623203275f8136e9c345d46228e311058d08,
       0x9ab216390119a32063700d99b1f6350099931e63300598b1d6310019ad30638c5e9a52f636c5a99d2e634c569952d632c5298d2c630c4e9852b62ec4a97d2a62cc469752962ac4296d28628c3e96527626c3a95d26624c36,
       0x20f580426706198a930412b9822ddc832b66c18f04715cf0204a9d90211e840af43312f4c8874ed98182f680c9c070caa30052daf05c490010be22078d5983e010c469a381db76c07432182a03dc28468c1185d71739cd04f06781624f213de6d135fb78,
       0x8ed18608bfe8e517606bfa8dd16604bf68d515602bf28cd14600bee8c5135febea8bd125fcbe68b5115fabda8ad105f8bd68a50f5f6be289d0e5f4bde8950d5f2bd287d0c5f0bce8750b5eebca88d0a5ecbc6885095eabc2,
       0x4bb4dc1298be07779f0f289d88762344514921431ec0b9b6f817e9184c6d6e13284c02b94401c251438dab020a3f5131fc0854713032cbe803b4bb1254a085b39840923d802e3bf10fc6385f832c05b4f00921670e9cf787263345415641248aa09f7068,
       0x804fb5ceb927fcfa5ccb8e7f4f95cab827dcf85c8b7e7d4f75c6b7a7ecf65c4b767e4f55c2b727ccf45c0b6d7c4f35beb697bcf25bcb657b4f15bab617acf05b8b5d90d1c610c0e9051b60ec0a8fd1a60cc068f51960ac02,
       0x41e13c5968ac18196f06f5fb8322db42ec0c011680e11b6e98684b381c25140a26a217834985893c81b9f4a0a8ea30bcacc85bbe54444a6c16339807dc35016397457e6ee157a0c05fcf5822ce2836a34e1b4a540fbb19855924024f108087cda14aa488,
       0x71cde594b16714dd592b1270cdc590b0e704db98eb0a6fcda98cb066f4d998ab026ecd8988afe6e4d7986afa845035debaa83d025dcba6835015daba282d005d8b9e824ff5d6b9a81cfe5d4b96814fd5d2b8a80cfc5d0b86,
       0x636f1429a32e02134012d3d3066091807f71004c33d114dee869b48c0c2f240d67270f85e085bcfe857065217114608b927823faf045e87c1a84160521f70382cdc35bbdc1469191617c306086f01fb1480cb9531350d306d42b4193a020c1b1f0d96458,
       0x56ca89009e5564a78fe9e155ca68fc9f1554a58fa9ed77cea5adb46774e95abb3a76ce85a9b36764e75a7b4275ce65a5b3e754e55a2b3273ce45a0b2e734e359eb2a74ce259cb26744e159ab2272ce0598b1e724df596b1a,
       0x6b3168429db610c66f08898c0165aa848b06614dec604b458826fe6c3f0e9420a27e1073ab84d974824b18e0419ce1349be85797d4059e7a0b04500e727c87bc9744a4a8e1614d50bc6a6007d9c44f7f9016fad0008b6782df7943d7e301b26af1462048,
       0x5eab8520a2e5e2b751ea2a5dab651ca265d2b551aa225cab4518a1e5c4b3516a1a5bcb2514a165b4b1512a125acb0510a0e5a4af50ea0a59cae50ca06594ad50aa0258cac5089fe584ab5069fa57caa5049f6574a99029e9,
       0x4ca51831a4020b2f4813e73705db060183c1a1024d0155f6f8688f941ff98c11abed0d01d584191284a2a5413d79706833c82504905628a41965f406248283ea32837d8e013be3310352b84a6eb01d27de06987a14ca828624c1015176a0ec63a0ed9838,
       0x66cc8540a6e664c753ea6a65cc653ca66654c553aa6264cc4538a5e644c3536a5a63cc2534a56634c1532a5262cc0530a4e624bf52ea4a61cbe52ca46614bd92aa4260cbc928a3e604bb926a3a5fcba924a365f4b9922a32,
       0x4d31b800000010aeff0ecec585efe5c4ecbe01aa6c10abe3e80000004f374c14fe830085ca04a28603c22881701a614c2f107aaa58234f1002022911db0b861fa080b611606a2bb111e1485a2fe414ca4413a06a0d56cb84a360c545f9c1cfde00960a28,
       0x41c7e4ac9524147d4aa94e3f47c8a893d3ec7b8a693940c7a8a4935404798a29313fc788a092d6b4d155328a69cd054d292694cf54b28e6acce5512866a4cd54f28268ccc544a7e684cb548a7a67cca546a76674c9542a72,
       0x2b924c474cee1483770768f903dc28c3f6e4819f8ed0f09da83b74b4211b96056da614057d053c35c0ee48010206b10bf9907c234c3b17ee10988909838c00e445857595415118e02be648455fc43f1c401acd54119bd0059a9202830160003e816796b0,
       0x49c8e4cc9864948d4ca98248c8c4c897e4848b4c697a47c8a4c4976474894c297246c884c096e464874be96a45c864bc966454854ba96244c844b895e444834b695a43c824b4956434814b294a42c804b09464247f4ae942,
       0x4c129c0ebb7c13f84e14587f06d69c4238c9618d08a0e42640258b5449a58411ce9805711103e3d985110ee180c40098adf05bd3d039fcba10aeff137c0983ff12417a5b60c766e125ea30523ac82179561640c70f783484ea8b844a53e0f462806e1f68,
       0x5249e4ee9ca51c9d4ec9c650c9c4e89be5049b4e69ba4fc9a4e09b64f4994e49b24ec984e29ae4e4974de9aa4dc964dc9a64d4954da9a24cc944d899e4c4934d699a4bc924d49964b4914d29924ac904d098e4a48f4ce98a,
       0x303f9044206e0cb1830502f5837466442631e11150c0ac459071e63444746a0d97fb1199dc040bc4413bac80cf17a0e9372038fbe425eb08178d4c102b29054b1a4548d821e5cf30a0f70800a9ec4b523a16b20f0345e406073683d061203a1331457c38,
       0x2b45445889e2ac5345689a2cc524548962c4514528922bc5045088e2a44f84e88929c4e84c8852944d84a88128c4c84887d2844b846879532a44f91de52aa34f71da54aa24f51d6542a14f31d253aa04f11ce5149f4ea9c2,
       0x5680884181881692cf12f257869107c2700600116cf14c71784cf91403f4b218f6a011dfed84caaf44855941745850b06ff813284c5468660fcaf801cf228756c8c3d090009615e1397618374c400cd23a12073c10ab17050eccc283cc81d0e7a1033f30,
       0x34c644788de344634768d933c624748d5334614728d132c604708cd3245f46e8c931c5e46d0c63145d46b0c230c5c4690be3045b4670ba2fc5a4650b62f4594628aa2ec584608a62e45745e8a22dc5645c8b22d45545a8ae,
       0x3633000514c81d4d77130fe204ef6d8392ac4101e770c0bbd83129f05355fc0be85702f32088660644906560ec8ab13649982b4a080f193c1199dc0df676838de983097741f05e513b1fe028f26c430152119383022fd083f00e833f3ce0b6cce0ae9f20,
       0x3ca7449911e3c27349711a3bc724949163b4714929123ac7049090e3a46f48e90a39c6e48c9063846d4868fa3946c48a90238c6b4888fe37c6a4848f6374694828f236c6847c8ee364674808ea35c6647e8e63546547a8e2,
       0x3688f0509eac0a20c601ee2408a7b2c4c688c07e01d12fe8c835c3ac0127e6157a0c0de4a401b5fd030f246155a4f119b53065b51c3ff50c155acc0ad76400895445a0eb00f9b1e02c5f6069a8d44a2d42145ed80f4e3684c3d942b5aa2061c7416e4988,
       0x21c3e42d0452143d42b04120c3c42903d1f43b4230312043a4270391fc394250351ec3842102d1e43741f0291dc368190261d43581d0221cc3481b01e1c43381701a1bc328150163e27749f12a3da7649d1263d27549b122,
       0x3d7a48292052057b5217cb10838156c08e6521875b812cbc486a56a83770620f18420b3c38823aadc60f83809e7a502e7e5873c0d0502b701913ec0d4249831c63027ae340b26fb15a50401fb33c0b98c01ed70510eacf85d0a5c3636e80939540acd618,
       0x27a4a4450762724944307226a4844106e2624743f06a25a4643d0662544543a86124c4443885d2444343685923c424348552344143285122c4043104d2243f42f049,
       0x78088433fb9e09450c08f248837b5b85f6fa408d5b803c80487128c049007a1c5bc40d7f91014d0202b2faa0d0a6115c92602cbd20045f2420107f11ad6406b5a6c338e3e0373ca0c5d48839135454388c0c1c1901f7e80536d6c4a1ca81bd5fa0e95660,
       0x0,
       0x5640144f43041e375a0b07bb02d288c20a3780cee8c1707ff02b0d7c1316b819a76213a06a0]
    premises 310 300 4 data → attained 310 300 10 9 data := by
  intro data
  exact attained_by (m:=5) data (by decide) rfl rfl rfl (by decide) (by decide) rfl

theorem code_332_2_21 :
    let data : List Nat :=
      [0x80000000800000008008008000020000080000200000800000000000000000000000020000000,
       0x10040000100400001004000000000000000000000000000000000004000040000400004000000000080,
       0x1542a8,
       0x2abd56,
       0x8b50b42304190d16425045965214270499bd2c42904da153742b051a121642a805a0cd39a5002a0b369a4b469b32b9a2b4295b209a0b3e9031599eb3a8ab0a99cb36852ff99ab327faf4998b2e7a2e9996b2a74ade594b25,
       0x5bd8fd8d6c8294de03a2e29334beaac0c2f92917c2c83a502629baec0b942388d67ba25ad661cca200b750a48cba70377a7f294d429507f40de5a0856d65244c15299f9169225ed476930258376aa4c948d9857069ee1ea79715729499f4fc66c62fea77,
       0xa2543672ce2a1d42670cdea5c0b815002a5b4a814826a5349812822a4b4881081ea434780e81aa3b4680c816a334580a812a2b4480880ea234380680aa1b42804807754df81b0327acea41d035804f541f03985d0042103d,
       0x1be2af90256ac494e664d921c219f1c14fb46475ab02614eda26b1e11c944d8fe83da90248e4e14952277abd5ad586a23cf0622d06af15635bc9618c3ea447419ec2c099b1b87b1c8cfc835b5b559e414497fd4a86cd0c05b249b950d41554430e3d2df4,
       0x9fd3e668cce9f53d666cca9ed3c664cc69e53b662cc29dd3a660cbe9d53965ecba9cd3865ccb69c53765acb2a5b41681001a5d4a680cfea554967ecfaa4d4867ccf6a454767acf2a3d46678ceea3545676ceaa2d44674ce6,
       0x3af967a72f61518504ead88d04e400931b8d356c60b0d6895160538e32d9fb59f1a94c80fea59277cac49ac178c040a57bec4ffb349ea192137d15e6bb1804c5d6813b7d5d14b3ce4994e24374779636bd4d6c29438961a2e20df0ebb658a0e7fc44eab2,
       0x92d24634c6692523632c6291d22630c5e9152162ec5a9b535656caa9ad34654ca69a533652ca299d32650c9e9953164ec9a98d3064cc969852f64ac9297d2e648c8e9752d646c8a96d2c644c86a0d4066ccd6a053f66acd2,
       0x53c264b6af1a12f5e6cb7c01e4ba17ca8c46f1439f1a980b54440eb8a0e9020e5433e73852435c1e21969a08b0c57867bcde2543141856f6c684b0c5196a415986297842d440beca696d0b17a3c69b32c60479fda872f7e2c0d181f4bf409f1e0695001f,
       0x9051f62ac528fd1e628c4e8f51d626c4a8ed1c624c468e51b622c428dd1a620c3e8d51961ec3a8cd1861cc368c51761ac328bd16618c2e95d2a640c7e9552963ec7a94d2863cc769452763ac7293d26638c6e93525636c6a,
       0x25cf1f218d55c7c653c70397e1e8f731fe67003d41b878d5051721c09f03f68293a1085a9d80a6385259924c33f84aa59199201cad285a0c48c109eb075593203d32d7432cdb00a4c69967451e27b491a19002384dda8d949aab3bbf055d56380acbe460,
       0x835055f6bea82d045f4be6825035f2be281d025f0bde815015eebda80d005ecbd68ad14614c268a513612c2289d12610c1e8951160ec1a88d1060cc168850f60ac1287d0e608c0e8750d606c0a86d0c604c068650b602c02,
       0x11f0f82d0a30c627938bb8aad1a5739b29a08475d1b8d8d5af31e3e2b497430cdc054e3e25a47765a38496accae38f023f5944540e42ba94d13acd2fbb3064b541840fe7d0eacbd8e891524127662e4c1a4e623aab8647e37d0c6236fb88c99636987cb7,
       0x764eb5c2b8275cea5c0b7d7fcfe5e8bce7f4fd5e6bca7ecfc5e4bc67e4fb5e2bc27dcfa5e0bbe7d4f95debba7ccf85dcbb67c4f75dabb27bcf65d8bae7b4f55d6baa855095febfa84d085fcbf6845075fabf283d065f8bee,
       0x386be8c319295404f40f807634692a7c660524faaf5115276d4e127f448dcd141ca32e89bf238c88cb63a6acb234eedd507a2f3b0ab1016c89eae7cc0691e1957a7a2b11705286daa5e168196f4fa6819744812a096720505414f286b9301dab7ab050b1,
       0x73ce65b8b6e734e55b6b6a72ce45b4b66724e35b2b6271ce25b0b5e714e15aeb5a70ce05acb56704df9aab527a4f35d2ba279cf25d0b9e794f15ceb9a78cf05ccb96784ef5cab9277cee5c8b8e774ed5c6b8a76cec5c4b86,
       0x4c8b8f35711291b4a22c366f929ecda33bf3b45c57a4e13c3612610fb114c306d3cb0ad43670000002b2f8d40081c8bc1a480525d1b1e5e0c30df40cd536f0dc5ecb71170c3d1176eb408e16790a3c1de30abf968ec40742be47bbedc25cdeee82f6b7a2,
       0x6bcd6584b066b4d5582b026acd4580afe6a4d397eafa69ad257caf6694d157aaf268cd0578aee684cf576aea67cce574ae6674cd572ae266ccc570ade664cb56eada65cca56cad6654c996aad174ce85bdb76744e75bab72,
       0x141a1534cc2701a1c54d77da307fc51399fd382686ecf5d0ad10894cbfee8cc656cdd02166420b7004285040a064d30e442f2fb1fcc415c1cd5d75b1a76cf40eb3f48f02cd347725215af254f2dfc74badd649fa11071b65b722d4078c3d5e218cf4c954,
       0x5ecbc550a9e5e4bb54ea9a5dcba54ca965d4b954aa925ccb8548a8e5c4b7546a8a5bcb6544a865b4b5542a825acb4940a7d6f4dd5933226ecdc590b1e6e4db58eb1a6dcda58cb166d4d958ab126ccd8588b0e6c4d7586b0a,
       0x29303cc8993d4bfb68329eb1135fad04d3c5c4ffe3c932e6fc4774d24ae7afd49b94f2c4da05ecf7cc6b2a4d953d68fd946a6961c1bc299bdaba62ee1a12960605ab8772fd6b767ec0bf823e842d2ab7998aa5b64b25000225a29b3489882ecefebcf107,
       0x51ca251ca36514a151aa3250ca0518a2e5049f916a2964ac85692ce644c7566aca63cc6564ac6634c5562ac262cc4560abe624c355eaba61cc255cab6614c155aab260cc0558aae604bf556aaa5fcbe554aa65f4bd552aa2,
       0x65818e4aaf5d1aac86b0896237101d3bac0d21cd019cdc50ad7664d4afb2cedb35852ab652f515c4d2b497450ada0c9e1ae52f76ab29a4b2c81818e914bbe279b2da9112b08063c6be8e8d24f8eab6ddc888dae1aea683b2445b7bf14e2488c17f19288e,
       0x59cb253ca76594b153aa7258cb0538a6e584af536a6a57cae534a66574ad532a6256cac530a5e564ab52ea5a55caa52ca56554a952aa5254ca8528a4e544a7526a4a53ca6524a46534a5522a4252ca4520a3e524a351ea3a,
       0x65dbf2232752157098e8492323c6dad205f3f4cd96fa814e34319e119c9ded8b7ced48c06be36e3b5aa84ef4f6b886cd0f8541e29dbb6c6b8f7a06301c5db39825cc9d98e8ddb27d440b1a432d56d0327c92768d548b2a0540761cece621787c433544f0,
       0x4cc98508a0e4c497506a0a4bc96504a064b495502a024ac945009fe4a4934fe9fa49c924fc9f6494914fa9f248c904f89ee4848f4f69ea47c8e4f49e64748d4f29e246c8c4f09de4648b4ee9da45c8a8ec9d55a2b353f27a,
       0x40f92c1d4d49d231c2094d722539c302f01d956406d2e5d06c52ef2b418d72932f11736a2ee4884af55f77454e2e7759e5dc5fd0c754e53559e725f4248f96ec9a3c89227dce6df10ae5ce7791973e9a075e767ced46da97c85972cce4be044a84a6c54f,
       0x3fc7e4d49a63f47d4d29a23ec7c4d099e3e47b4ce99a3dc7a4cc9963d4794ca9923cc784c898e3c4774c698a3bc764c49863b4758c29814fa9e5152264f49d512a224ec9c510a1e4e49b50ea1a4dc9a50ca164d49950aa12,
       0x6252fa93a41914e9c754a860a5fefde510d351ad5ae934c89875da56ca97671f36c71176ee481420e3ca5a8618cef2dccd5e84da58310ce51f7d84c98b9927899611dd6609ab2b3e7f3eff527ff0978fbf0f4906461ce572f91d492d16ccc0db925ac54b,
       0x32c644a093e3246349e93a31c6249c9363146149a93230c6089892d452894eb1d244c884e89ce444874e69ca43c864e49c6434854e29c242c844e09be424834de9ba41c824dc9b6414814da9b240c804d89ae4047f4d69aa,
       0x93b129b0a1332587e74aaebfc8cd39524874e60f47b07898237e470e13396618ed9f830260c5a96c4c9e7b759a46c11b795375419d467b135f9efa5062d0587f91c3e8787e339d90e45d898c2bbcafc82fa3bf58cb0a7e084c6b9a1f634dd4132a619830,
       0x3aa744c117e3a4734be97a39c724bc976394714ba97238c704b896e3846f4b696a37c6e4b49663746d4b296236c6c4b095e3646b4ae95a35c6a4ac956354694aa95234c684a894e344674a694a33c664a4946334654a2942,
       0x65921835abce9b48bead2f62f7d3639b177826115dd6b4d78c88bd67a9ed1324feb1a98a1a291e7452193e6e4de04e733ba487b6cf97da46e01032e3e0d1069d7b30e572cd865c070af0ac6f0185bec9739e2d048eb37057eb8453827e722ca9d0cf7080,
       0x2dc5a48c9162d45948a9122cc5848890e2c45748690a2bc564849062b4554829022ac544808fe2a45347e8fa29c5247c8f62945147a8f228c504788ee2844f4768ea27c4e4748e62744d4728e226c4c4708de2644b86e8d9,
       0x998c5911459f666572835398c8efb670bea51215b5682ff4f872f34d11640f592554eadda4f6d9d62270dd05d41c88989a4d7d1e42225df4e2daa927b85e18c57b49aff51e49f2d062506d96810115301624b0cee3d906787ed3d8fa02a9c581da368add,
       0x20c404588ae2043f4568aa1fc3e4548a61f43d4528a21ec3c45089e1e43b44e89a1dc3a44c8961d43944a8921cc3844888e1c43744688a1bc368448853025f49712a2fc5e4949262f45d4929222ec5c49091e2e45b48e91a,
       0x54064e93a17f58b17903f4ebf6f252489f80e1db3d3c28bcde8846aa051905a3fa91819acad956e7389a3966284f4223afd37db0900be4371a7e10448bbf25d53fa21f17899d96ec7125ae6d681e98e2995f1f55e5e118685d57093eb6be3d4f484b5761,
       0x13c264248461342542284212c2442083e1242341e83a11c2241c8361142181a83125a4a46d0d62544946a8d224c484688ce244474668ca23c464648c6234454628c222c444608be2244345e8ba21c4245c8b62144145a8b2,
       0x620f35884f9c9be359c5352257737e894b7bf5bc1d20727aff3decf89395d09326942217aba5a51e104e304587e7e8109e556f747b026eb55c6faf6186c1b7ae82782abec9e57d761a3f818040618844adde2c6903b44d66849cf1609c692ae9fe5dcbcb,
       0xbc168050061b2354430821ac3444087e1a43343e87a19c3243c8761943143a87218c3043886e1842f43686a17c2e4348661742d43286216c2c43085e1642b42e85915c2a42d0561542942a85214c2842884e1442742684a,
       0x3b73fc03348e908e22e049eab4eb28683068894d5ac01a1aae5a34a889b2c116ea50244fb99612524976c3c1c9a8728057bc63301b1f7f340dbe9d447a085416b1686990951d1738103b50564e3580000017a6fc601d72d67ec9781aa0c5a81ba21881b2,
       0x10a2041902e1041f4168290fc1e4150250f41d4130210ec1c41101d0e41b40f0190dc1a40d0150d41940b0110cc1840900d0c417407009,
       0x29dcb98735eb0b046380ca4ad317f2086bad04e5b0ee221ebc3ea8598fc9bf135fd563fbc2359df0918d2f4d5559926fa1015fad44a5a117da6a98ab946d845a13609fbf70c4d7402a6074]
    premises 332 330 10 data → attained 332 330 2 21 data := by
  intro data
  exact attained_by (m:=1) data (by decide) rfl rfl rfl (by decide) (by decide) rfl

theorem code_368_8_11 :
    let data : List Nat :=
      [0x1000000000000000000000000000000010000000000010000000000010000000000000000000000000101001,
       0x800000000080000010100,
       0x80888898950,
       0x108009989810,
       0xadb439beb6ead3429bcb6aacb419bab66ac3409b8b62a1b2b9b6b5ea132a9b4b5aa0b299b2b56a03289b0b5295b139aeb4e953129acb4a94b119aab46943109a8b4289afb5a6b3d892fa5a4b3988af95a2b35882f85a0b31,
       0x48af6c264cb022b5be103c0183a384c504baa2934d40579db04c87cc29fd062018cc119ad604a38004fcdb0294668047c70068c450467cec13a7bd0cd33404b16a853ade02960c6037f4384ee7382f533c21f4620ccba28326e284fa2b8229dd106e90b0,
       0xa3d2f455099a352e45709da2d2d451091a252c453095aed4745b0a9ae5464590adafd4545d0a1af54445f0a5afa3245c819af23345e81daea3145a815ae230458811adce39bf00ead4e29bd00aacce19bb006ac4e09b9002,
       0x5b3f6015a40a25801913f32d84054c03aebfc17a0d40902a4047b56c20dc1c24c70a103db703160a047dc7c1d4eee07733a039d4b024905a26f61f0e98158274c8c506dd8224dbd07e349840626c2259f2273e631020e802c13344d473427760d05f1ba8,
       0xb3b6381e82eb336281c82ab2b6181a826b2360818822b135e81481fb1b5f81681bb0b5d812817b035c8108138bcff84507a8b4fe84707e8acfd8410728a4fc84307697d1744d0899751644f08d96d154490819651444b085,
       0x63e05c438df2158f880b76d08599f5c4ecbe025d70304625088dc6ec0bb31e1d29551274da854a01044041c1520340d7b6a879fc841015301dc49b15059784c66983da63a1733f10c0b0206d295012a28224608014ff7d044c5783e1f52158d9408fad40,
       0xb1d5f696d16b155e694d12b0d5d692d1eb055c690d1ab7c1b82f00eb741a82d00ab6c1982b006b6418829002b7b6b82e84eb736a82c84ab6b6982a846b6368828842b5b6782683eb536682483ab4b65822836b4364820832,
       0x4173dc1e6ffe2622b210f83d02a07c44974b026242907bd7204ea6c422c07c23c99f1117fa03356944bb2e828f8c507737887c774849d84c14215209a63704d27f444cd4829262e067707874ad244304401518e10a822f851bfbc4ebc402786a704f3558,
       0xb7b5b6af00db735a6ad009b6b596ab005b63586a9001b7d6b6aed4eb756a6acd4ab6d696aad46b65686a8d42b5d676a6d3eb55666a4d3ab4d656a2d36b45646a0d32b3d6369ed2eb356269cd2ab2d6169ad26b2560698d22,
       0x66ddfc10402821f2eb134e238308fa442eadc1c03e0094c20860216018c2de2592a712da2c02af9f4458ea41ce76a086ac904588c816e26624b3ff11f896028505041de4e1ed87c08a3ab83b16f41c147a2813c4112a4982389a847367822e59808d4fc8,
       0xabd5367eceeab55267cceaaad5167ace6aa550678ce2a9d4f676cdea954e674cdaa8d4d672cd6a854c670cd2a7d4b66ecc6a754a66ccc2a6d4966accea6548668ccaa4d47666cbea4546664cbaa5d45662cb6a5544660cb2,
       0x64f3c04a506a16f4f408141d858fb4c403f4425aa94065c6b05c3f3c43ca7e16869a09d49a05d14204a7e5025bc28055f3e84586d444998618b3bb0caed3864bd10513510226a8c044b5d874fd381343a41d1d9d141fdb038ffcc48efe016fd410ac9798,
       0x9dd37646c769d536644c729cd35642c7e9c534640c7a9ad3363ec6e9a53263cc6a9bd3163ac669b530638c6299d2f636c5e9952e634c5a98d2d632c569852c630c52add57686cfead556684cfaacd55682cf6ac554680cf2,
       0x426be81a8416282cab1292a382479e43ac9ce2551b60902a403d5338177cb226addb11ec61028f8483df842285ef6095db488865f8466c5213396307781c0370014451f50291229087066878877846703a14fe0607f422041d96c49a58427492106ee6a0,
       0x8fd1b60ec0e8f51a60cc0a8ed1960ac068e518608c028dd17606bfd8d516604bf98cd15602bf58c514600bf1a1d3f656c9ea153e654c9aa0d3d652c96a053c650c929fd3b64ec8e9f53a64cc8a9ed3964ac869e538648c82,
       0x3078343f0d9a1bbb9c0b26fb0696a544e0a841bef5e0597e286774601560a81e21611350d3021d4283f98461dfa51098d8e859e3b811632c207f5615111101985344493aa2060160a544984d6c50167eca272dc9136e1f01e152c3881d223e28609b0f50,
       0x81cff9d6b9e814fe9d4b9a80cfd9d2b96804fc9d0b9295d27626c3e95526624c3a94d25622c3694524620c3293d2361ec269352261cc2292d2161ac2e92520618c2a90d1f616c1e9051e614c1a91d1d612c169151c610c12,
       0x70d6b84d231216e6cb0700f803cebb43e698a2455c2082728860a8244705a41ad0420883718514e74409340248696072af60491ad84826b4186afa0a1aea05576e84b523a21dee605fee983e763c4625081a02b10ab09285d180852590e1f35bf04f1a00,
       0x89d0f5f7bd68950e5f5bd288d0d5f3bde8850c5f1bda86d0b5eebce8650a5ecbca87d095eabc6875085e8bc285d075e6bbe855065e4bba84d055e2bb6845045e0bb283d035debae835025dcbaa82d015daba6825005d8ba2,
       0x4a8bfc0eb5a02314781440d080e42643d708426f42b0c07d58441f7412f96c2739fe146ef5016452c37dfb62828460a59e708c230049ebd412935f06889b82a17643800ea264bb609df5808028984d55da14ec7206f678836293c3c62fc271e290899a90,
       0x6fcdb566abe6f4da564aba6ecd9562ab66e4d8560ab26dcd755eaae6d4d655caaa6ccd555aaa66c4d4558aa26bcd3556a9e6b4d2554a9a6acd1552a966a4d0550a9269ccf94ea85694ce94ca8168ccd94aa89684cc948a8d,
       0x37909c4134621895f20b5afb858b6f055c6fc1df10a05be370212078437f4c1aa8380ccc5e0680cb854aeb61c89aa03e4950135150421dc8215c870b2fc506cdb30518cf41760dd02a733050b2340c37ee227068152e9b807d3e83b1dca2357da0b38120,
       0x77ceb586afe774ea584afa76ce9582af6764e8580af275ce757eaee754e657caea74ce557aae6744e4578ae273ce3976ade734e2974ada72ce1972ad6724e0970ad271adf56eace712de56caca70add56aac6702dc568ac2,
       0x84493c49caa015333f05fbbd026a6883477a4216a33097cf4870a5e4466f4018cf130744d70399ff438e56e20d15e088b030589f8047451e1b5783078f8c053fdf43ce1f01fd3f307af878497e7441440218e7fa0841c50510248481dea20a6e306c90f8,
       0x524a38f69dd52ca28f49d953ca18f29d5534a08f09d17ccf759b32a7c4f659932e7dcf559f3267d4f459d3227bcf3594b1e7b4f2596b1a7acf1592b167a4f0590b1279cef58eb0e794ee58cb0a78ced58ab06784ec588b02,
       0x3a82842525470ba0ce86fc548553386157fe80251fe84805800af3b621422915f88300bd54c35df0426bef20b0ba3098b1d855a9b010a8a603a692010615c3089c824f08b0aa1ec88fa7644d761413004204a66e01cb79034a1a222681b0a58ed0,
       0x5bcb3516a1e5b4b2514a1a5acb1512a165a4b0510a1259caf50ea0e594ae50ca0a58cad50aa06584ac508a0257cab5069fe574aa5049fa56ca95029f6564a85009f255ca74fe9e6554a64fc9e254ca54fa9ea544a44f89ee,
       0x480d503a82841e6ffe0a87cd04d29e84b84081fe7f805deaf82e9d983b3b161a4ce90bd490850e4fc5657841fb33c033c20019f67c3ffbe21c815d0d1f9e85db0605991b01b21cd024ed200f0b90397ec01e31010c5d8707005bc5b405a18530d00f07a8,
       0x63cc3534a5e634c2536a5a62cc1532a56624c0530a5261cbf52ea4e614be52ca4a60cbd52aa46604bc528a425fcbb526a3e5f4ba524a3a5ecb9522a365e4b8520a325dcb751ea2e5d4b651ca2a5ccb551aa265c4b4518a22,
       0x8edc4457ba02148b4704074001d22fc2e26742389a80c3444884762850a77614fc1204ffc902a88ac30cf1e1d9b1a0b6dc806cac5049d2701a693b06afab83a4fbc3506381a3a5b09b88685cb46c3cdffc1c8aa40a3f8903f4f08423c0e1eac8a06bc9c0,
       0x3e47b4a693e3ec7a4a493a3fc794a29363f4784a09323dc7789e92d3d47689c9293cc7589a9253c474898921662cb54727e66aca54527a67ac9543276672c8541272654c753ca6a65cc653ea6e64cc553aa66644c4538a62,
       0x7c5bf056da601848cc04bf55044affc29b5bc16e64e0d17130045f243735ca23c0d50d2fbb87dd0fc62638014847100683f87f4be45a986214dfc0016184008aac0323d54255a800dc13d886fe985bb29c138be8021dbf81556e42d73be2708ad0d42498,
       0x47c8b4c697e4748a4c497a46c894c2976464884c097245c874be96e454864bc96a44c854ba966444844b896243c834b695e434824b495a42c814b2956424804b095241c7f4ae9464147e4ac94240c7d4aa94a4047c4a894e,
       0x1312d03441ee21347d0f9c18075ed746253e016627800bd7407df80c5e769e17031d01adee818603c3151002230710dce2e0858f685f91d2160b1103613c020ce702aa2101ffeeb0cc4cc874ed98582e3817f8b803992482ce23c2d08521c29790c27158,
       0x4fc9b4e69be4f49a4e49ba4ec994e29b64e4984e09b24d4974dc9aa4dc964de9ae4cc954da9a64c4944d89a24bc934d499e4b4924d699a4ac914d29964a4904d099249c8f4ce98e4948e4cc98a48c8d4ca9864848c4c8982,
       0x6e1f6862f408198a9301b86e028850c29b9a41b3c2b0eff99877c0405c088c1d1550022be883a578c3119561978820e8d5788e90185cd88e1af752034b818481ee42d3e08161f930e562a80708c83f0e9422d76f0f139e866d438616a7a17b3df0000000,
       0x2a45345689e2ac5245489a2bc514528962b45045089229c4f44e88e2944e44c88a28c4d44a8862844c44888227c4b84687d2744a84487926c498428752644884087151a9f4ef1ce5129e4ed1ca50a9d4eb1c65029c4e91c2,
       0x7ca62851499221aa2a035d5404809683129f017ec830defdf01578183bce8c1c96d90e1b5405a74405d307219584802ba7c81d423c3c63f620359b0dbf8806251ec5cc6001a490100cc1a0217280317afe1d36070f09da869f1185dc8ca1bdf410163780,
       0x33c634748de334624768da32c614728d6324604708d231c5f46e8cd3145e46c8c930c5d46a8c53045c4688c12fc5b4670be2f45a4650ba2ec594630b62e4584610b22dc5745e8a62d45645c8a22cc5545a8aa2c4544588ae,
       0x2e881c34353c1e88e50e5010051fa545d6b0a1f0bc1024cde0250c602df9881f73c20f2d028569fc860a72a1e496b0162bc832721030c74e1a34fc0fd82705f2b486068aa1fbdfa00b69e07161645f1aae207fd301a0fe03ded842bb3801ab8550dc98a8,
       0x3ba7349711e3b27249511a3aa714931163a27049111239c6f48e90e3946e48c90a38c6d48a9063846c48890237c6b4868fe3746a4848fa36c694828f6364684808f23546747c8ea35c6647e8ee34c6547a8e6344644788e2,
       0x36fc2c2d8e1c1f1f4910c093055c8f0597176238f0701ed2a04129a433190e1e244f0fe74a060969055e63c2535e102794d06b0e40583aea242e3503d7e3055b37431c536184f250ffdfe832183837b4be1e69280d574884def2c5a04ec1dbccb031b2a8,
       0x21c3f42f04d2143e42d04920c3d42b0452043c4290411fc3b42703d1f43a4250391ec394230351e4384210311d43741d0291dc3641f02d1cc3541b0251c4344190211bc3381501e1b43281701a1ac318130161a430811012,
       0x4db2a037d1101c2bea0fdf7a0613aa04dc52e279d1d03f1c404100a03706ea1fcf110bcb0b041ecf4512282212cad0511da0329efc2a5008249a1e0ea7b583e9964580dfe207515042603030b4c026799c2117310ea024046751c58b30821cb5e0260660,
       0x25a4743f06e2524643d06a24a4543b0662424443906223c4343685d2344243485922c4143285522440430851,
       0x39943c287f302570f60caba703c64f04c81f023d0f205d086840d1c0264cb025ddd90f6ac704421684d619224135a04d54e04143082f320821144310c1cb843a08054ffc427b7f802f497847d6a0352d481b3bae10bcab0549070526c9625f1de0364e58]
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
       0x36718026d46e0a5ec90313d78c5edec174508128f77130e6b02742c82e57481e717503bad5885f3043a895a066d0503183c8c56b100fd4bc14568b12a8db063059c0f5ba4229c5a0c645d0433ce42c8288099232015f130a3d5681895f215fd651227760,
       0xb053f4730c1afd3e4770c9b0a40474829b023f472825afa4147682daf23e470821aea3d46e81dae23c46c819adce39bb016ad4e29b9012acce19b700eac4e09b500aabcdf9b3006ab4de9b1002adb3d9bab5ead33c9b8b5a,
       0x9cbef416220418b6a910619a872f1c807d9c42564440ef59702dd46c2c28b00bb1a704025e0aa16f81afe28146d7e118c3007be0e40951be2371bb0ec772835370c2abd680c9fef0209ba8c4b3781d77f219e17d12486b8746abc11d37a253eab0ff2468,
       0x92d0785b09e9250685f0a691d0585d0a29150485709690d038550929050285909aa1d254670b5a152446b0bda0d234690b9a05224630ad9fd214610a99f5204650b1af5434710cdaed4246f0d5ae54146d0d1b0d404750c5,
       0x9c22b412025a1e029e15c3c7010e2441d0a9211688b09287b87956801d46241d1a320c3a9d88fedb40da52a211ffb12628b01d01c825bd220fc904084d3e87f05941663721c63170d26f18793d1c057382234c220fc422027a85829acf20c69bc04e4ee0,
       0xb8b6b836856b836a834852b7b6983284eb736883084ab6b6782e846b636682c842b5b6582a83eb536482883ab4b63826836b4362824832b2b5f81e82fb3b6182282bb3360820827b235e81c823b1b5d81a81fb135c81881b,
       0x7e19403b04660ab82402239b8c085281a1a9e10cdc214b15d0304b482455c21fab6c069609079122437f62c04db2a01a88f8b169f815261017ac8c14e7900b28b08115e4a17bab513eaa200d13a81582d60f7dd20966fb8719a081c6c5e1e57940d005e8,
       0xb4d63696d16b4562694d12b3d61692d02b3560690cfeb2d5f68ecfab255e68cd0eb1d5d68ad0ab155c688d06b9c2383b016b9422839012b8c2183700eb842083500ab7c1f833006b741e831002b9b6d83a85eb936c83885a,
       0xac4d6022bc9417aff7113a66880f3b806486623f59110b2e70200d142d15040df6380159f28c328f02188f615d9c010dc68028e6b425c204200f080328980849f2c3e715a0bcd7c012c0c8b53e701c84c813376f13f9868325e88205b341f20c004a8a08,
       0xb9b5b6ab015b935a6a9011b8b596a700db83586a5009b7b576a3005b73566a1001b9d6d6aad3eb956c6a8d3ab8d6b6a6d36b856a6a4d32b7d696a2d2eb75686a0d2ab6d6769ed26b656669cd22b5d6569ad1eb5564698d1a,
       0x96c1c0035d5423dd2713791b814c65c2464680cef86062ffc0949ee0175b7e1950f50f62f7084918002b656230d25119400018b62c2bc7080e76a30588bf89bd6881a10da1766b90fa3a987ccd3801ec3021fda91082900200f08293d9e0fe16e0309968,
       0xa9d4d66acbea954c668cbaa8d4b666cb6a854a664cb2a7d49662ca2a7548660c9ea6d4765ec9aa654665ccaea5d4565acaaa5544658ca6a3543656c96a2d42654c92a2541652c8ea4d40650c8aa453f64ec86a3d3e64cc82,
       0x69c04433ecf80855ca031b690a49aac14a42e15e47e155b49047367820c0c4200f8507cdcd8713e3c389078018a0b03c7878abb5080756e81a68411641058a4e8cc0fe93e1e029e1308cd802b55c1e28b40e119008c2ad08d9fdc1937141a5c890df86a8,
       0x9852761ec2697d2661cc2295d2561ac1d95524618c1994d23616c1594522614c1193d21612c0d93520610c09add5567acdead554678cdaacd53676cd6ac552674cd2abd51672cceab550670ccaaad4f66ecc6aa54e66ccc2,
       0xb36f8c2475fc12ac4611173e82ad6cc213bd020d6bd0428b287c36d43edcc60f6e3200bd358bb31e02545fe11158913b66303bcc981dc5182179d306155f87631d03ba77c0a3b24006c278bcc62c1d7dce12c2bc12142c8347b8c1cadcc21655107128c0,
       0x9ed3763ec669e53663cc629dd3563ac5e9d534638c5a9cd33636c569c532634c529bd31632c429b530630c3e9ad2f62ec3a9a52e62cc4e99d2d62ac4a9952c628c469752b626c3696d2a624c3296529622c2e98d28620c2a,
       0x88d54c060cd423120712912c80ea21827cc7a0e629e048d4889cb7241e00aa157c000fe3620880a2c0d4e401fe681109c71016d7a82811d0100ed703fcff0a57f3020b700139e76103896823936c22d30a2153400266038846a704594801145630255e68,
       0x8a5115f2bce8cd105f0bca8c50f5eebc68bd0e5ecbc289d0d5eabbe8950c5e8bba88d0b5e6bb68850a5e4bb287d095e2bae875085e0baa86d079deba6865069dcba285d059dab9e855049d8b9a84d039d6b96845029d4b92,
       0x62de8c31f60a07290205e5858bf566c0d62c218cba8131929041e13c17efee25002b07d177061c54c36e99e025d7807051e8ad2a140198341e4cd614126d890b2f805e2d6223f17140b1a80973ec2018cc0ecc16067a7289454a81b512a17eb890eaeca0,
       0x69ccd53aa5e694cc538a5a68ccb936a49684ca934a4567cc9932a41674c8930a4d66cc792ea55664c692ca518fd19603be28f518601bde8ed175ffbda8e5165fdbee8dd155fbbea8d5145f9be68b5135f6bd68ad125f4bd2,
       0xac64d01ec6e8104f4b11851b84289341be2ac2353f2074a3606c27803b98d60e4e99027db20b38508207d6210c57512a5ed04ace641d3a6c1ed511089488869b6802ff74c086a4c0227068b8864813bfaa16b5f713125304949b819584821fe2608047d8,
       0x71add55aa9e712dc558a9a70adb556a96702da554a926fad9552a8e6f2d8550a8a6ecd754ea866e4d654ca826dcd554aa7e6d4d4548a7a6ccd3546a766c4d2544a726bcd1542a6e6b4d0540a6a6accf53ea666a4ce53ca62,
       0x1ad524220ec0231f3600a25a879e3204531de10318204f48e0a3cd9824963611705b1051bc025605c1ad71822d7ec0439c987681e4419be612df0e01c07c8aa690026c4ce0f8b01109b7702cde541c5aca217faf0517f4871172c3eafda0fabb801c9850,
       0x79ced57aade794ec578ada78ceb576ad6784ea574ad277ce9572ace774e8570aca76ce756eac6764e656cac275ce556aabe754e4568aba74ce3966ab6744e2964ab273ce1962aae734e0960aaa72cdf95eaa6724de95caa2,
       0x5a1a6837ea7403129f0459480a4006007be6c1c7eec13a9ef84e6e201318ac23a9e2088c7a05805343bbbfe05f08206a6e189f2c0c01d6b421720314f386892917c0000002047ac1426b100ca45423f12c11abed03685089df58021e9a41417110f2f350,
       0x4d4918c296d4cc908c09697f4fb59130e7ecfa58f3167e4f958d31280cf859730a804f75953067fcf65933027dcf5586afe7d4f458aafa7ccf3588af67c4f2584af27bcf1582aee7b4f0580aea7acef57eae67a4ee57cae2,
       0xbb41802150520f4916134ceb05131281ae2d01f7b92098b9a858c6903086da0c478e0318b98be6ff4166a4814401514cdaf058ad2c1c2ce422cb3a097081052523838a40006a72004f3170acef7c0b27781b83f215710384ddd980f3b6a25980608c26e8,
       0x53ca14e29ae534a04e09aa52c9f4de9a65249e4dc9a251c9d4da99e5149c4d899a50c9b4d698a5049a4d49864fc994d29824f4984d098e4ec974ce9964e4964cc9924bc958ca97d4b4948c89794c4938c69754dc928c4971,
       0x11f79c20d3522524ca04362006a16344557f414ae6f0227838936a4826b33a0dd7f20ea67d02b84a018920a236dd30550d706abe2c410f461314c402bced8a6c1742b94400e120d0fa232847f7d415733620c42f08ca7d05c33843418ea0e36ac0393c58,
       0x5bcb15029ee5b4b05009ea5acaf4fe9e65a4ae4fc9e259cad4fa9de594ac4f89da58cab4f69d6584aa4f49d257ca94f29ce574a84f09ca56ca74ee9c6564a64ec9c255ca54ea9be554a44e89ba54ca34e69b6544a24e49b2,
       0x48a1c03d969a01bb5c06152109733080c12d21ff5a4132de980080e81a802e27545c016bc5074b6e8488c4413eb1f05bfec89c1ecc25c3f812ae3a0e7105817f6c41e76d425ca5102093d871f1ec44d80614e4250323b609ee9a42c24c8100c660f9d8f0,
       0x652c152322e64ac052122a61cbf51aa1e62cbe51ea26624bd51ca22614bc518a1a60cbb516a16604ba514a125fcb950ea0e5f4b8512a0a5ecb7510a065e4b650ca025dcb550a9fe5d4b45089fa5ccb35069f65c4b25049f2,
       0x96526c2d22b01140810dbc5b8241c2416ba5c27833c028e4c05fc1ac48d77616dff503871389bff8c2fe3c40fd4bc0d0b9981e72ec1c723a23b3a6026e8f07ca04c48e90a18ef4d04dd9b08902382b7cd010513f0c163d0473678118078287c420a1c228,
       0x33c6546a8be334644688ba344634668b635c624648b2354614628ae34c604608aa32c5f85e8a53245e85c8a131c5d85a89d3145c85889930c5b8568953045a85489163ac552b23e632c452923a642c352723665ac2525232,
       0x55ee0c1460cc2648c80a5bdb054425034cd940000000591898b19cc004d7421f30dd14f9a1059f7400a3a2a28f4600bd06a0430ff83ac6e005515403df748a728f80423921a860a13927f806496013c19e2ad4d804b32006e7f1c4b012c15500e041df48,
       0x3dc7548a8fd3d4744888f93cc734868f53c4724848f13bc714830ee3b4704810ea3ac6f47f0e63a46e47d0e239c6d47b0de3946c4790da38c6b4768ca3846a4748c637c694728c2374684708ce36c6746e8d63646646c8d2,
       0x3d5ef03804d205490705b5ab8b9a17c0fed2617a4bc15e4bc81d22fc0ffcc6294a5002fd2307491cc5381ee1a04a505b1c388fc2bc347a920dec740d503402533701ea7a8277801038a7e86d6fa051db141bd5fa06179207f9fe02bd3ba111d590a25e68,
       0x45c854aa93e454844a893a43c834a292e44c824a6936444814a4932434804a092a42c7f49e9264247e49c92241c7d49691e4147c49a91a40c7b4989164047a4949123fc7949290e3f47849090a3ec7748e9053e47648c901,
       0x7ddac030bf7e0cff260ba95a0572c681849c62426e20a992284ca32435e1f204bbea02a28f8c00440087cda190d1616f6a985c56ac120c1e2519120c3f41046f410331cf603cf1906516e8b96108065130195f1e1569b08617d080b798027d1d90cdfa78,
       0x23c4181f02e2344082302a22c3f8210262243e81d02221c3d81b01e2143c81901a4aa8f4bf1664a28e4bd16249a8d4bb15e4928c4b915a48a8b4b71564828a4b515247c894b294e474884b094a46c874ae946464864ac942,
       0x68fcf40cc1a02131120bb512048e61c2f45900214b702dd278b99f880ad282171722170be706e7364146e7825ea8b0d25f7839a7c4316a640884aa04bf550aae9e81725c81c5fac1654cc01314c41326582cc56d022e5986cfc645c99141dbbd1065fd60,
       0x2bc5144286d2b4504408692ac4f43e8652a44e43c86129c4d43b05d2944c43905928c4b4370552844a43505127c4943304d2744843104925c4742b03d26c4642f0452644542d0412544442903924c4342703524442425031,
       0x2f0cec283fb603204b0210908ac66c40efede15bafd16550a85d950815f5182134fa0a085c0508b242e351a0a773304d2600bfcd901296ca141b7615c6f386a1c10111dd623ad4d0b8efc04e933c320a8c03a133036cb58b398900d512e12770d153b0f0,
       0x2fa5945308e2f25845108a2ea5744f0862e25644d0822da5544b07e2d25444907a2cc534468752c452444871,
       0xb14ab8193fde1500f413910887013680e84cc2270680dc3ed03206a4327bd406810a0224188b8ebd81911f81605b21462fe8756c8c0b9ca824bb520e06d203cd44429a90a06ec760132e28c7c6941380301966ee146d3f877220c158aa620545e0dd4870,
       0x0,
       0x6b587808fad420e36f0ce11e83b9bc42d92fe09664003e64a8]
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
       0x3e977028a73a1e38d10866e10370bcc53b89e0be27b0a715708574101ede580ce06313a29c8227a2c29919a2549e607f1728334ec44a96ba06ab080a4006033068046a7e4274057080e80013f75426edd21880f30b0b260561af83c45b00c163d09761e8,
       0x9851b44107597d1a43f071a3531443079a2d30447081a252f44507dadd46449085ad54544d08dacd4444b089b855b451091b755a44f099b7d59453095b822b450811b7a2c452815b722a44e80db6cef9d900ab64ee9d7006,
       0x4179b852310421ee860a60fb83bc4c813e9a80ea11e1414a008305042cab8c12a18807d4e20410c584e422e1a72ff0aee18855d4a8207880158e1112cb4784dcc0427787e171d7b08a8cc04e9d004a1bae10c863095b4387023082138e211f6a21310208,
       0xbe37982283abdb78820836bd37781e832bcb7681c82ebc37581a82abbb74818826bb373816822bab7281481eba37181281ab936f80e817b9b70810813b8b6e80c80f8e5078370628dd0683b06a8d50583906698d1c43d06d,
       0x40e73c4a61fe228b4306ecb4813d0442af31e0d7b2c104d1889206d01c2514033c9d0a2eef039f008488e38286d9c07436000d13a820d44c06169807f3280408f584680d428098308f6ad81fa59019c8960e8b25131bd888f99b829f8240b5a40069dd90,
       0xbd5776cad8abcd766c8d86bc5756c6d82bbd746c4d7ebb5736c2d7abad726c0d76ba5716bed72b9d706bcd6eb956f6bad66b8d6e6b8d6abfc1782900abf416827006bec15825002bfb7c828846bf37b826842beb7a82483e,
       0x66a1702f562a1461490671e7050120c51f37e155dba09a01c85b14681c9b3e1281cb151f7884682c828ff1e19035208eedd848b3545086420dd7f20a919106deaac1d6e2e13b75d13835c828dcf02be06c1f6710079950047962c484dc407128c0c36388,
       0xb1d6069cd2eb155f69ad2ab0d5e698d26b055d696d1eafd5c694d22af55b692d1aae55a690d16aed5968ed12bfb6d6d5009bf36c6d3005beb6b6d1001bfd7c6d4d9ebf57b6d2d9abed7a6d0d96be5796ced92bdd786ccd8e,
       0x99dea01c994a0157c0086c7e847309c445a0c241c2408bc92811bef81da2ea0647e905e40e855ad98474a0024e64a09a4818203de815d7cc159db113c73b88627c0304c420d1e660558e5857ad505301061cd5590af85984344b4199ca414827d1571bf0,
       0xa654966ecd2a554866cccea5d4766accaa4d46668cc6a4545666cc2a3d44664cbeb6d6a6b0d56b65696aed52b5d686acd4eb55676aad4ab4d666a8d46b45656a6d42b3d646a4d3eb35636a2d3ab2d626a0d36b256169ed32,
       0x640d481bbb9c177abe141a7c0315eac2d9cc21ab567066d8204e2fa04629ea088fe50b82c705cdd7048ecf21ca9e4069165814c4682fa35013766c108e86887102c1811220377350c63e0046e08840646023baf906209a8074f182b7fbe1361ea0f915a0,
       0x9ad32640c769a53163ec7299d3063cc6e9952f63ac6aac555686d02abd54684cfeab553682cfaaad52680cf6aa55167ecf2a9d5067cceea954f67aceaa8d4e678ce6a854d676ce2a7d4c674cdea754b672cd6a6d4a670cda,
       0x121ac415bf6209450c03c555065a9644fa79a1db4010a174082c9228110378187f7c14f30986b529c327fbc0ed17503feb4864c2ec577f6a157a890a9c8d8496aec13812a17a99e16817984cfcfc2b79e217a057063af885beb405652a20f721a0b25458,
       0x8f51b612c198ed1a610c15a1d4065ccaea153f65acaaa0d3e658ca6a053d656ca29fd3c654c9e9f53b652c9a9ed3a650c969e53964ec8e9dd3864cc929d53764ac8a9c536648c869cd35646c829bd34644c7e9b533642c7a,
       0x776280171c040554420ce50685480d0401d161fce1705e5c4006ff042f727c17eb0c109889082553c1b3bae0000000b4020858302c4393ce222630089fc3804f1a025a3be18986311861588bbd702620be02ac1506f6f585fdef84c93841ff6210a43328,
       0x9752b632c5a96d2a630c569652962ec5295d2862cc4e9552762ac4694d26628c4a94525626c4293524624c3e93d23622c3a92d22620c369252161ec3291d2061cc2e9151f61ac2a90d1e618c269051d616c228fd1c614c1d,
       0x3a1cf40c13cc1b26af15ae89852e4b42e19c213e15b03592d8719df053521411688b0b3ac185dc3e810fd9c1a6f9414c2740385db02f727c192d5004b8bd8694b144c252a0aabef0bedb606914644831721be42305a31d823e57431e85e19dba110c3040,
       0x8bd14605c028b513602bfa8a512600bf68ad115febf289d105fcbee8950f5fabea88d0e5f8be68850d5f6be287d0c5f4bde8750b5f2bda86d0a5f0bd6865095eebd285d085ecbce855079eabca84d069e8bc6845059e6bc2,
       0x10f7c2915941910810fcaf807bcf50254dce032a8c09323f86e56184122ce1ecad00b0e14011558019b02c1c3b0d12332e075aef43018800595b0049a3906e503c4f5e5c1cac550cef8601d7cd40dfb1a0af3390340080747c505700761905c30cf9888,
       0x75ce8588b06754e7586b0274ce6584afe744e5582afa73ce4580af6734e357eaf272ce257caee724e157aaea71ce0578ae6714df576ae270cde574ade704dd972ad56fcdc970ad16f4db96ead98cd16609c068c515607bfe,
       0x76782050343a0c6c2d0c63e0073baf44c7e0819025802bf9d02afddc33a6a81d7d51116dea0716b280fc1340735370d326b06e2b204517801d1ca304dc2400f2eb83611cc17f0e80edbb607a7d6c1ac29601b7740cd94e85c02b03ee5901d7022077eb38,
       0x7dcf85a8b467d4f75a6b427ccf65a4b3e7c4f55a2b3a7bcf45a0b367b4f359eb327acf259cb2e7a4f159ab2a79cf0598b26794ef996b2278cee994b1e784ed992b1a77aec590b16772eb58eb1276aea58cb0e764e958ab0a,
       0x7914184957641a8b690d99ef01e2c9c11ebe41ee2bd1345d6857b714313a8a09327e02c8a587e462c50cc921849c60de32d02bea3008c7120e34b8010dc68796bfc53eb6613aaab0cc9ae84780b007dfa0204c8e15270a03fd9b430d3061731fd0246850,
       0x5ecba52ca4e5e4b952aa465dcb8528a425d4b7526a4a5bcb6924a3d5ccb5922a395c4b4920a35825015bb366815005b736a81cff5b936280cfe5b2b5e804fd5b4b5a7fcfc5b0b567f4fb5aeb527ecfa5acb4e7e4f95aab4a,
       0x1ea7a83ca2761e9a790f9d1206c9abc12e2f60592c20df2cd06b5c603d746c1a1927081b70807b0c037531619cc7e0e864306bd38424a9be037f050b66f20732a6c3ce2ea1bae6d0a2b45813b2f822fc0e1d888c10713a86e580c2ee3e80620d906e07f8,
       0x66cca54ca8e664c954aa8a65cc8548a86654c7546a8264cc6544a7e644c5542a7a63cc4540a76634c353ea7262cc253ca6e624c153aa6a61cc0538a66614bf536a6260cbe534a5e604bd532a5a5fcbc530a565f4bb52ea52,
       0x4b8dcc2f86fe0c8dde0198ef88dd68c52293411b5340caba703f667802068e137d4201623f8860c68517c5a0e84cc0dd199083570c4dbe5816feb8014a9102c59843787d2203de8125f2006a4af0089544091c080d76c707dd8cc45dbca1ae1590347d80,
       0x6dada56d2ce6ead956b2ca6e2d85692c66ccd7564abe6d4d6566ac26c4d5562aba6bcd455eab66b4d3560ab26acd255caae6a4d155aaaa69cd0558aa6694cf556aa268cce554a9e684cd552a9a67ccc550a96674cb54ea92,
       0x7599783760c216ac330b65b981aa0682cfd941bc0010e61e285f67d430c17207d947086ac90813fe43c7a6c1715ab0d198402629881c01ec2140b210f937059a34438be5e0970fe04c14908875984abbd61534390d67a403289800aeed422c752139cff0,
       0x4fc9c4f09d64f49b4ee9d24ec9a4ec9ce4e4994ea9ca4dc984e89c64d4974e69c24cc964e49be4c4954e29b64bc944e09b24b4934de9ba49c924dc9ae4ac914da9aa4a4904d89a64948f8d69a148c8e8d499d4848d8d2999,
       0x331044357398247cd211e54c85507940346de0b2f480edde888a2d0c46e18218ce9601b40901dffb038b2a62142a60ffc8786480840ef038064c4e0fe03587e2ebc41ea06194f7e05b52e81180783e9a5e1e997f0ea0a1060cd401f557c05bf310eeec10,
       0x584ac512a1a574ab50ea1256caa50aa0e564a950ca0a55ca8508a06554a7506a0254ca65049fe544a55029fa53ca45009f6534a34fe9f252ca24fc9ee524a14fa9ea51ca04f89e65149f4f69e250c9e4f49de5049d4f29da,
       0x5609640b28720661ca10dbeb0893adc3c4e7a1752370342f6011d28042900a230ca80e290005e045c14fb1806cfa712202307d714836dee015dbb405ca2d824c03448f3c8240ef512dc20040ba50352a5a118bb300000009471f44ec7f8135a9700660d0,
       0x37c6e49491e38c6d49291a3846c4909163746b48e91236c6a48c90e3646948a90a35c688889053546788690134c668848fd5b2b351f2325aab251d22e5a2b151b22a59cb0518a26594af516a2258cae514a1e57cad510a16,
       0x91706c359f8a141f5e055192810615c4e73fc2090ea0cef09042d36c15adce0abd061546888981f5c4b3cbe0e6ed30cd52803feb4805f75826763111d81d83577803d37e011ae5e00fc7109e6ab0442744154f1401cea58259ce839c2222535e10fec6a8,
       0x40c7e4b495e4047d4b295a3fc7c4b09563f47b4ae9523ec7a4ac94e3e4794aa94a3dc784a89463d4774a69423cc764a493e3c4754a293a3bc744a09363b47349e9323ac7249c92e3a47149a92639c704989223946f49692a,
       0x23dbb0536c7223adca10e997042dd3038f6080e52810209f90969ca4438b040cdc7b0e5995840b66809e534272dc910012b0263d103db0f813af10025df5099965c3c63f615a67b03c9ba020303c4153a22569a30e3dc085713041318ac03291511b3fb8,
       0x21c408388652143f83686147a8c4d11964728b4cf19246a8a4cd18e464894ca98a45c884c8986454874c698244c864c497e444854c297a43c844c097642c834bc96e434824be972424814ba96a41c804b69664147f4b8962,
       0x3c80483f04d010775503734d09953f435787a0ba37e0fd383848efe00f90602763020e33fc814820046761614009b0455600a13970354f7612790105dcbb80dbba04abadc276ad20c7209042586011bdfe04d54e149ecf092bc742d9bc80d3c2f06549b0,
       0x29c504590a62944f4570a228c4e45509e2844d45289627c4c4508922744b44e89a25c4a44c88e26c4944a88a264484488862544744688224c4644487e2444544287a23c444408762344343e87222c4243c86e2244183a869,
       0x95d378314d180939d113357b043777c1d8e6826a4940b89200180e344f4ebc0f1a3606f2138a277cc2e53600cd140074af181b2efc52eb8a27d5440aacaa827601417ec060a550514048308cf0143fcc081272a80db48b8338b500f28dc2448930f0d458,
       0x31c604788e63145f4768e230c5e4748de3045d4728da2fc5c4708d62f45b46e8d22ec5a46c8ce2dc594688c62e45846a8ca2d4574668c22cc564628be2c4554648ba2bc544608b62b45345e8b12ac5245c8ad2a45145a8a9,
       0x2e7e58204e8226ddb509c24a81d24f04c4f2809a73107fcec0a3a87c2763fc07c3cb076e5802821704571582113490e3535049e2103ac4ec0b2872053e4908a159c34305a10cb510f39f303c39f817d784237fe40c31180280bf44184761293dc06d8ee0,
       0x1bc344210351b43341f0311ac3241d02d1a43141b02919c3041902518c2f41501d1942e4170211842d41301917c2c80f0161742b81101216c2a80d00e342654830fa33a644810f63326347f0f232c6247c8ee3246147a8ea,
       0x2c76d048b25a06ab080935e907a71b4333c361442860e460d829f2482386ba1f94f60bf4ca83c2c4c3b14060e6aeb07dee4883e5a025ac880bc91710cf39043ecac217f3222b8ac0b48ac02045b8457a220f2eb808c78f09771882a6f4805636512d25c0,
       0x20a3e43505e2023d43305a1fa3c4310561f43b42e8511ec3a42c84d1e43942a8491dc384290451d4374270411cc3642503d1c435423039,
       0x66ef90280afa100e5a10a01a8382ed02658681cfbec092be6839abac44af0212955308f381080bd08220dc60bfecd148432834e504229f4823537507d4e202036184ff0d80a48d009dd258984c482365860b2bdd1325db02287d8254ae02936c8082b8d8]
    premises 384 378 6 data → attained 384 378 6 13 data := by
  intro data
  exact attained_by (m:=3) data (by decide) rfl rfl rfl (by decide) (by decide) rfl

end Strips
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Strips

/-- Two partial paths can spend one site on two different axes.
    Mark each physical site separately before joining their costs. -/

def bothSite (u v : UInt64) : UInt64 := bit (flag u) * bit (flag v)

def absentSite (u : UInt64) : UInt64 := 1 - bit (flag u)

def addedSite (u v : UInt64) : UInt64 := absentSite u * bit (flag v)

def forkSite (u v : UInt64) : UInt64 := mix (bit (flag u)) (bit (flag v))

def unionCost (x z u v : UInt64) : UInt64 := hitBit (hitBit x z) (hitBit u v)

def duplicateCost (x z u v : UInt64) : UInt64 := bothSite (hitBit x z) (hitBit u v)

def freshCost (x z u v : UInt64) : UInt64 := addedSite (hitBit x z) (hitBit u v)

def axisClash (x z u v : UInt64) : UInt64 := hitBit (bothSite x u) (bothSite z v)

def reducedCost (x z u v : UInt64) : UInt64 := hitBit (forkSite x u) (forkSite z v)

theorem absent_truth (x : UInt64) : absentSite x = bit (!flag x) := by
  unfold absentSite
  cases flag x <;> rfl

theorem union_split (x z u v : UInt64) :
    (hitBit x z).toNat + (freshCost x z u v).toNat = (unionCost x z u v).toNat ∧
    (freshCost x z u v).toNat + (duplicateCost x z u v).toNat = (hitBit u v).toNat := by
  unfold freshCost addedSite unionCost duplicateCost bothSite hitBit
  rw [absent_truth,flag_bit,flag_bit]
  cases (flag x || flag z) <;> cases (flag u || flag v) <;> exact ⟨rfl,rfl⟩

theorem separate_axes (x z u v : UInt64) (clear : axisClash x z u v = 0) :
    reducedCost x z u v = unionCost x z u v := by
  unfold axisClash bothSite hitBit at clear
  unfold reducedCost forkSite unionCost hitBit
  rw [product_bit,product_bit,flag_bit,flag_bit] at clear
  rw [mix_bit,mix_bit,flag_bit,flag_bit,flag_bit,flag_bit]
  revert clear
  cases flag x <;> cases flag z <;> cases flag u <;> cases flag v <;>
    intro clear <;> first | rfl | exact False.elim ((by decide : (1 : UInt64) ≠ 0) clear)

theorem joined_support (x z u v : UInt64) :
    reducedCost x z u v =
      bit (toggle (flag x) (flag u) || toggle (flag z) (flag v)) := by
  unfold reducedCost hitBit forkSite
  rw [mix_bit,mix_bit,flag_bit,flag_bit]

def due (a b : Raw) (n : Nat) : Nat :=
  scan Nat.add 0 (fun i => (freshCost (a.1 i) (a.2 i) (b.1 i) (b.2 i)).toNat) n

def paidTwice (a b : Raw) (n : Nat) : Nat :=
  scan Nat.add 0 (fun i => (duplicateCost (a.1 i) (a.2 i) (b.1 i) (b.2 i)).toNat) n

def disjoint (a b : Raw) (n : Nat) : Prop :=
  ∀ i, i < n → axisClash (a.1 i) (a.2 i) (b.1 i) (b.2 i) = 0

theorem price_square {a b c d t u : Nat} (l : a+c=t) (r : b+d=u) :
    a+b+(c+d)=t+u := by
  rw [addFour,l,r]

theorem joined_price (a b : Raw) (n : Nat) (clear : disjoint a b n) :
    mass n (read a) + due a b n = mass n (plus (read a) (read b)) ∧
    due a b n + paidTwice a b n = mass n (read b) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨l,r⟩ := ih (fun i hi => clear i (Nat.le.step hi))
    have step := union_split (a.1 n) (a.2 n) (b.1 n) (b.2 n)
    rw [← separate_axes _ _ _ _ (clear n (Nat.lt_succ_self _)),joined_support] at step
    unfold hitBit at step
    rw [bit_value,bit_value,bit_value] at step
    constructor
    · exact price_square l step.1
    · exact price_square r step.2

theorem charged_union (a b : Raw) (n : Nat) (clear : disjoint a b n) :
    mass n (plus (read a) (read b)) + paidTwice a b n =
      mass n (read a) + mass n (read b) := by
  obtain ⟨l,r⟩ := joined_price a b n clear
  rw [← l,Nat.add_assoc,r]

end Strips
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Strips

theorem code_398_2_23 :
    let data : List Nat :=
      [0x8000000000000000000000000000000002000002000002000002000002000002000000000000000000000000000000aa9,
       0x4000010000040000100000400554,
       0x557aa8,
       0xaa8556,
       0xafd5342904db5d5f42b051bbd6b42d055c1d7742f059c1a1842e805c14fe9fb002c13769fabf2bb36a9f8beeb535e9f6beaaf3529f4be6a93469f2be2a333a9f0bde9d32e9eebda973229ecbd6913169eabd28b30a5e8bcd,
       0x6a0df99a11711a682c84c6d4471ad268ded825d401e653841c790962981e12dc514f68e9884663d08a7a33917a81649f9d6c498b35adcd7fccf44beb9bb8027b0ae331e8509483b0ec64321e8cbeb92153c6a8f6304193b177282447e0f5cfa2947f9348,
       0xc6b8c81682ac638b814826c5b8a812822c538981081ec4b8880e81ac438780c816c3b8680a812c338580880ec2b8480680ac23838048078bd0b81d03691d1741f03997d2342103d9dd2f423041a3d3b425045a9d47427049,
       0x580bfca5f8559069456afa0d1352a6eb230b2c8b1ac6be420719a44eb5efe4464360cf4411b1358aabfc01d0678bbb206f6c1f67484409978b46a0b1ebce23cb3a4c5f65791f58bcf7ec3151dd003b334054a5cd0ce6d9d5e4358abb9321b1bf1282b2cc,
       0xbdd7a6dedbabd5796dcdb6bcd786dadb2bc5776d8daec6b82703001c6d8c702e02c658b700dfec5d8a6fedfac55896fcdf6c4d886fadf2c45876f8deec3d866f6deac35856f4de6c2d846f2de2c25836f0ddec6c0c817002,
       0x96dbd3b87348408c770d6eca28230fca9a240d1753d18ff03462037c1b2e455124890a93d858e109b9b35d5b40fb8b93336760795a702aa5ef40947d36d7851fde999e55dfdc2264039e6818ee28c6445e00b9de5ad9b276e6f59c6259193390e837089,
       0xba5736d0d9eb9d726ced9ab95716ccd96b8d706cad92b856f6c8d8eb7d6e6c6d8ab756d6c4d86b6d6c6c2d82b656b6c0d7ec15816ecdd6c0d806eadd2c057f6e8dcebfd7e6e6dcabf57d6e4dc6bed7c6e2dc2be57b6e0dbe,
       0x6e0312b5af9560c0e6cb856848d2b09235b76e0f0b787615dc8cdbac19a46ee2d05604aa26183be4d13535ddbb444674337a654ce09d0d7592499c089a0bf419df5244fab4b2126aa8709824e7d2b6abb904bb212d05513110a643c1479810a050fcbf95,
       0xab555694d26aad54692d22aa553690d1eb55696bcd76b4d686bad72b45676b8d6eb3d666b6d6ab35656b4d66b2d646b2d62b25636b0d5eb1d626aed5ab15616acd56b0d606aad52b055f6a8d4ebb5756d4da6bad746d2da2,
       0x7c1b17937ce1585e9a067008651765e9b634ecf004d87a53983412e4297b9e8a5f280b6999d1297b0afe7b342d3d5ad19429000000373900020b65b0a668c0ac4e9486c4189068df37675e38e9bac952a611085cd26e5b15c363942ee36dc0163af5a6ef,
       0xa7d4e686d0aa754d684d06a6d4c682d02a654b680cfea5d4a67ecfaa554967ccf6a4d4867acf2a4547678ceeaf55d6a4d46aed5c6a2d42ae55b6a0d3eadd5a69ed3aad55969cd36acd5869ad32ac557698d2eabd56696d2a,
       0x99a49309f55c1ebcc8df0af801df3b3afce3c4889db1cf70520a3f849e29ace442ab3f50b44b9846c8bce216638971a8dd66559f6c3492f5f0838af3143188f138308991a269ab4a1c22798b7fe9fa06f24afad0714b3592e6bb926d5da23035c590cfa,
       0x98d3064ac929852f648c8ea3545674ce6a2d44672ce2a2543670cdea1d4266ecdaa154166ccd6a0d4066acd2a053f668cce9fd3e666cca9f53d664cc69ed3c662cc29e53b660cbea955168cd16a8d5068ad12a854f688d0e,
       0x61f0f64c38d65c8d74b1cacdb8228a5bf1d3a23eabe8c95b3292af9baa7b3de4461bc803b4a95e4a098d0e12615c6c5486fd8e9b7a0f3803ddf4a46413b006de5801644b6d664aa46bfc4043a8689c6ab6cea28a68b5ff5252cf5283fef468ee8cb78ead,
       0x9552963cc7694d2863ac7294527638c6e93d26636c6a93525634c6692d24632c6292523630c5e9d53965ccb69cd3865acb29c537658cae9bd36656caa9b535654ca69ad34652ca29a533650c9e99d3264ec9a9953164cc96,
       0x9e679492b86be519d6632da327cebce093f66dc2ec6446db8a5740cd942ce6d2b54ae65dd8e357e131c83254add6ac8788621dc0da266ba604299c2a6c7b00d46c32d267343d45bce0e1190bca793f332f0951a991a342b34d2294c9ff092f35b7329402,
       0x8650ba00bfe9152162cc5690d2062ac529051f628c4e8fd1e626c4a8f51d624c468ed1c622c428e51b620c3e8dd1a61ec3a8d51961cc368cd1861ac328c517618c2d9752d644c8696d2c642c829652b640c7e95d2a63ec7a,
       0x2f0e921a4e6c08d503281ff5d1caa1422936a06175e8a83aca19429631c2b5c5a53b2e5c9ec268e33c29fe68f64c7f3170c95271ad4a94d0da2b80528c9cf7a521844b79f6304ee9045f0995658fb4e0ce26e080aa9c7589d2fbda316de66be0046f087e,
       0x7ccf85c4b867c4f75c2b827bcf65c0b7e7b4f55beb7a7acf45bcb767a4f39bab718b515615c268ad14612c228a513610c1e89d1260ec1a8951160cc1688d1060ac128850f608c0e87d0e606c0a8750d604c0686d0c602c02,
       0x446afb458a14d6bc06129d4e27036154b3398218cd7726956397d69e4290786748030d378eba4a84bae193b292f0c0889c57a3598c1a84d5682ba083c0c0292a6b708c9b861a0d5825f67c6d82fe8ab96596e76c4442ad74f836194b4b490bb008622f20,
       0x84d085e4bc6845075e2bc283d065e0bbe835055debba82d045dcbb6825035dabb281d025d8bae815015d6baa80d005d4ba6804ff5d2ba27fcfe9d0b9e7f2fd5ceb9a7ecfc5ccb967e4fb5cab927dcfa5c8b8e7d4f95c6b8a,
       0xa736bb25d6322a25782758036a5f29991dcdae6e67902d24d089748085f4459d2ef8425a43e664a928c228394480182eabff4832b015ca414d6936c5381c32815af18af92898cd5c73978a24895d245c15480e6b8adae8a1fee9633c6d00be093300814e,
       0x75cea5a8b4e754e95a6b4a74ce85a4b46744e75a2b4273ce65a0b3e734e559eb3a72ce459cb36724e359ab3271ce2598b2e714e1596b2a70ce0594b26704df592b226fcde590b1e6f4dd58eb1a6ecdc98cb15855095e73ca,
       0x5ae5c20a6a319282188290b593df7bb0f3f99cbdb70044acc02e78c416781b4b669047899922e3877265a0d4b7d6fec3bd603cf24b36e5f4d3387130ef2f86219c446e4f89e219432622228d4d5c480ca927ce88f0ef25ca4da3bb52a372987928a92a41,
       0x66ccc56cad6664cb56aad265cca568ace654c9566aca64cc8564ac6644c7562ac263cc6560abe634c595eab979af25b936e794f15b6b6a78cf05b4b66784ef5b2b6277cee5b0b5e774ed5aeb5a76cec5acb56764eb5aab52,
       0x434d31a8194192c3796d58bcb577de6bde62b1aa4d03184d1c7fdbe5476b3be5761291f2daea8436a41ecb7eb50326e30461abfe962cd6752bb147694bfe5aaf1da99a2746b6c78c47d615a359de8b2675a37a3ce05b3b57ccab1037a8d5a790100f2ec0,
       0x57cae930a5d6e2db58b3126dcda588b0e6d4d9586b0a6ccd8584b066c4d7582b026bcd6580afe6b4d557eafa6acd457caf66a4d357aaf269cd2578aee694d1576aea68cd0574ae6684cf572ae267cce570ade674cd56eada,
       0xb4178d364cf2acffc6ab0ff47b62830a400322cfa66e647dc2ae1df895d6002a1a99620d32598863383aef7a197d7009822b73a4b5021e6158ab4a80796b6500c658372050fe5b3012a7803901498c3bf8cdcbfc4448815363fa998b01e0cc6bde87c422,
       0x5fcbe550a9e5f4bd54ea9a5ecbc54ca965e4bb54aa925dcba548a8e5d4b9546a8a5ccb8544a865c4b7542a825bcb6540a7e5b4b553ea7a5acb453ca765a4b353aa7259cb2538a6e594b1536a6a58cb0534a66584af532a62,
       0x90df2f050277200e1e40000006c5e3d801c34d6f704a001f6149e94e8109878f1056c22272541884a0bcd0b8f5d470575ffd3cba5e1ac8b3529347c98b66158ec0f315c38598563ef1776875528b402866620ed2114355f9d9fd84787616bb6d56ff9308,
       0x50ca0514a265049f512a224fc9e510a1e4f49d50ea1a4ec9c50ca164e49b50aa124dc9a508a0e4d499506a0a4cc98504a064c497902a0162ac455d2b6624c355aab261cc2558aae614c1556aaa60cc0554aa6604bf552aa2,
       0x42d81a930e895588e1a799c6d5746c4a22cc2595484ab4b0d2755c9e36b5cf204569d0b91879151a044a513e9802591685afb0e5763c2b4a2ead62cd10cc3bb9f8facf8eb2f60dd094ff1db7e89f1cc8246d75196557cc0afb5cd8d060f285d18c19f389,
       0x41c824d89ae414814d69aa40c808d49a5572ad52f25a56cac52ca56564ab52aa5255caa528a4e554a9526a4a54ca8524a46544a7522a4253ca6520a3e534a551ea3a52ca451ca36524a351aa3251ca2518a2e514a1516a2a,
       0x6e836986f14595a98ea1cadbf582b4103626f13c06401d30f057683e8ddb932fd4c5c77b978bba80119615fed5ad4a460015a8480c0e29a1a67d6401dfd4e81da068655785d9f0d816c8995f40fd05622c5505a8c00854c48d2fb84e11310fa0421f8ef9,
       0x49c924f89ee494914f69ea48c904f49e64848f4f29e247c8e4f09de4748d4ee9da46c8c4ec9d64648b4ea9d245c8a4e89ce454894e69ca44c884e49c6444874e29c243c864e09be434854de9ba42c844dc9b6424834da9b2,
       0xa0fb809e37162762d705fcf3c9063e3161724e1bf4403dfbb96a91c40f51ab17c6e243672b76213c208eec0d2c991c387073635ac290c936eeffd0485c41cb4573b203a63ac09e6e72137aa3acf89592c9a632bde3f9c1d8d173f8b7ae79e4581e322eae,
       0x3ac744bc9763a4734ba97239c724b896e394714b696a38c704b49663846f4b296237c6e4b095e3746d4ae95a36c6c4ac9563646b4aa95235c6a4a894e354698a69494ba965011fe4b4954fe9fa4ac944fc9f64a4934fa9f2,
       0x4fbb55207a3bae1d344c2345ab0d17fafdfe5eb5c35ca3fbcc9fc3ad26c970e55bdc48d437a8b68d81d82071f813606c088371d029998ac6d994c5c5af521527e3c113195928e186479c58601260143b3aef0a90ea466f9b4d30d27d3882b1846085fe84,
       0x2bc564808fe2b45547e8fa2ac5447c8f62a45347a8f229c528788ed4027f4d31a23fc7e4d099e3f47d4ce99a3ec7c4cc9963e47b4ca9923dc7a4c898e3d4794c698a3cc784c49863c4774c29823bc764c097e3b4754be97a,
       0x729cfeaa6bff1880b6c91a5894b09859d726ad0ba24080da3b5112e7a46baa2dce806e765dfacd83e34e54caa533eac4d7d79cecab2e3da6a6098909c12e6908826a6c86c2185796938bd478bfcea2d800d7751f07d3ed15400f417ca3f96e55da5d441b,
       0x33c664a093e3346549e93a32c6449c9363246349a93231c6249892e3146149692a30c604949263045f4929222fc5e49091e2f45d48e91a2ec5c48c9162e45b48a9122dc5a48890e2d45948690a2cc584849062c457482902,
       0x9dd0a038b44864039dcefcce983d50d3737129daf2d0cbb4915ff8ef2fe60c55ec918a71fd150b5a4a83f9c527b24aa7f893505cf6ac0f2babc4cf50f0baca92b4abcb4e5e961d30e41b9ca11c67318b3c25fc990c4defb90954bae6c875eda25ca6dceb,
       0x24c484648c6244474628c223c464608be2344545e8ba22c4445c8b62244345a8b221c424588ae214414568aa20c404548a62043f4528a21fc3e45089e1f43d44e89a1ec3c44c8961e43b84a89134a684a5146344674a2942,
       0x3a26803a72cda450884e090279764d73ad6a564c9078fdfc998917a4bd844620c70c4ec95b475f5b5ba8659d9ccfeae25f5b5ef48933b21f55e7abcb665ca3b4baa2f3cd190b7ab8bed1e54426cfb3934966a3e44f978eaa18603400c94284579cf0cd03,
       0x15c2a42884e1542942684a14c284248461442742284213c2642083e1342541e83a12c2481c835292514770ea28c504748e62844f4728e227c4e4708de2744d46e8da26c4c46c8d62644b46a8d225c4a4688ce254494668ca,
       0x4f4c58becb05d1212cadd8b003584053601568b81a94d501373d214c4227291f41facd462af83d86eb3604fa2b5472d61da18a055eb9822c1f3871ae3a4566a2a463ff27f1990360d33b6b58b55bb5e2e712a9a4ec64efc3ba736a8ff768f25a02cc4cc1,
       0x1da3a44908e1d43944688a1cc384448861c4374428821bc3644087e1b43543e87a1ac3443c8761a43343a87219c3243886e1943143686a18c304348661842f43286117c2e43105e1742d42e85a16c2c42c8561642b42a852,
       0x7485792f1c41dbd6c54c7b9235f6d2237bd9e9464faadd8d664988adba42c7ccaeb50e63bd9404cc0beaedb09f36d2fb6a4c35864ac27a491abf922aa7ca47b7730ad87c4e27cf28b1ef5b7d8e5f3136e5dba1546e6b0c76229463fa397979d11cf13831,
       0x1222341b03211c2241882d1142141702910c204150251041f4130210fc1e41101d0f41d40f0190ec1c40d0150e41b40b0110dc1a40900d0d4194070090cc18805006,
       0x8757b0a0e3c0e014ae08989876e6928a7360bd9d323ec3e11d5170642fd5fe506dee2ebbccb35de51bd9c764acfd68e337482dadccbc6b79cb8b4590f95342032edbe66f01a6a14490e8b07ee6f7264e8c60bd404a91456]
    premises 398 396 11 data → attained 398 396 2 23 data := by
  intro data
  exact attained_by (m:=1) data (by decide) rfl rfl rfl (by decide) (by decide) rfl

end Strips
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Strips

/-- Only the first n bits of a path label are observed. -/
def Label := Nat → Bool

def agrees (x y : Label) : Nat → Bool
  | 0 => true
  | n+1 => agrees x y n && !(toggle (x n) (y n))

theorem agrees_self (x : Label) (n : Nat) : agrees x x n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [agrees, ih, (toggle_zero (x n) (x n)).mpr rfl]
    rfl

theorem agrees_switch (x y : Label) (n : Nat) : agrees x y n = agrees y x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (agrees x y n && !(toggle (x n) (y n))) =
      (agrees y x n && !(toggle (y n) (x n)))
    rw [ih]
    cases x n <;> cases y n <;> rfl

theorem agrees_row (x y b : Label) (n : Nat) (h : agrees x y n = true) :
    agrees x b n = agrees y b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [agrees] at h
    have left : agrees x y n = true := by
      cases p : agrees x y n with
      | false => rw [p] at h; contradiction
      | true => rfl
    have right : toggle (x n) (y n) = false := by
      cases e : toggle (x n) (y n) with
      | false => rfl
      | true => rw [left,e] at h; contradiction
    change (agrees x b n && !(toggle (x n) (b n))) =
      (agrees y b n && !(toggle (y n) (b n)))
    rw [ih left,(toggle_zero (x n) (y n)).mp right]

/-- Does any arrival disagree with the forbidden label? -/
def escapes (n : Nat) (b : Label) : List Label → Bool
  | [] => false
  | x :: xs => !(agrees x b n) || escapes n b xs

def secondArrival (n : Nat) (x : Label) : List Label → List Label
  | [] => []
  | y :: ys =>
    match agrees x y n with
    | true => secondArrival n x ys
    | false => [y]

def representatives (n : Nat) : List Label → List Label
  | [] => []
  | x :: xs => x :: secondArrival n x xs

theorem distinct_escape (n : Nat) (x y b : Label) (h : agrees x y n = false)
    (xs : List Label) : escapes n b (x :: y :: xs) = true := by
  cases e : agrees x b n with
  | false => rw [escapes,e]; rfl
  | true =>
    have p : agrees y b n = false := by
      rw [agrees_switch y b, ← agrees_row x b y n e, h]
    rw [escapes,e,escapes,p]
    rfl

theorem second_escape (n : Nat) (x b : Label) (xs : List Label) :
    escapes n b (x :: secondArrival n x xs) = escapes n b (x :: xs) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [secondArrival]
    cases e : agrees x y n with
    | false =>
      exact (distinct_escape n x y b e []).trans (distinct_escape n x y b e ys).symm
    | true =>
      apply ih.trans
      change (!(agrees x b n) || escapes n b ys) =
        (!(agrees x b n) || (!(agrees y b n) || escapes n b ys))
      rw [agrees_row x y b n e]
      cases agrees y b n <;> rfl

theorem keep_escape (n : Nat) (b : Label) (xs : List Label) :
    escapes n b (representatives n xs) = escapes n b xs := by
  cases xs with
  | nil => rfl
  | cons x ys => exact second_escape n x b ys

theorem second_bound (n : Nat) (x : Label) (xs : List Label) :
    (secondArrival n x xs).length ≤ 1 := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons y ys ih =>
    rw [secondArrival]
    cases agrees x y n with
    | false => exact Nat.le_refl _
    | true => exact ih

theorem pair_bound (n : Nat) (xs : List Label) :
    (representatives n xs).length ≤ 2 := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons x ys => exact Nat.succ_le_succ (second_bound n x ys)

/-- Two different tags require two representatives in the worst case
    when the forbidden tag can be chosen after compression. -/
theorem one_fails (n : Nat) (x y : Label) (h : agrees x y n = false)
    (ys : List Label) (short : ys.length ≤ 1) :
    ∃ b, escapes n b [x,y] = true ∧ escapes n b ys = false := by
  cases ys with
  | nil => exact ⟨x,distinct_escape n x y x h [],rfl⟩
  | cons b bs =>
    cases bs with
    | nil =>
      refine ⟨b,distinct_escape n x y b h [],?_⟩
      rw [escapes,agrees_self]
      rfl
    | cons c cs =>
      exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ short))

end Strips
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Strips

def crossEdge (e x : Label) : Label := fun i => toggle (x i) (e i)

theorem shift_guard (e x b : Label) (n : Nat) :
    agrees (crossEdge e x) b n = agrees x (crossEdge e b) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (agrees (crossEdge e x) b n && !(toggle (toggle (x n) (e n)) (b n))) =
      (agrees x (crossEdge e b) n && !(toggle (x n) (toggle (b n) (e n))))
    rw [ih]
    cases e n <;> cases x n <;> cases b n <;> rfl

theorem shift_list (e : Label) (xs : List Label) (n : Nat) (b : Label) :
    escapes n b (xs.map (crossEdge e)) = escapes n (crossEdge e b) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (!(agrees (crossEdge e x) b n) || escapes n b (xs.map (crossEdge e))) =
      (!(agrees x (crossEdge e b) n) || escapes n (crossEdge e b) xs)
    rw [shift_guard, ih]

theorem pool_escape (xs ys : List Label) (n : Nat) (b : Label) :
    escapes n b (xs ++ ys) = (escapes n b xs || escapes n b ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (!(agrees x b n) || escapes n b (xs ++ ys)) =
      ((!(agrees x b n) || escapes n b xs) || escapes n b ys)
    rw [ih]
    cases agrees x b n <;> rfl

def gather {V : Type} (previous : V → List Label) : List (V × Label) → List Label
  | [] => []
  | arc :: arcs => (previous arc.1).map (crossEdge arc.2) ++ gather previous arcs

def sameTests {V : Type} (n : Nat) (f g : V → List Label) : Prop :=
  ∀ v b, escapes n b (f v) = escapes n b (g v)

theorem same_gather {V : Type} {n : Nat} {f g : V → List Label}
    (h : sameTests n f g) (arcs : List (V × Label)) (b : Label) :
    escapes n b (gather f arcs) = escapes n b (gather g arcs) := by
  induction arcs with
  | nil => rfl
  | cons a rest ih =>
    change escapes n b ((f a.1).map (crossEdge a.2) ++ gather f rest) =
      escapes n b ((g a.1).map (crossEdge a.2) ++ gather g rest)
    rw [pool_escape,pool_escape,shift_list,shift_list,ih,h a.1]

/-- At time t+1 include the previous arrivals and all extensions by one edge.
    The input graph can change at every step. -/
def advance {V : Type} (arcs : V → List (V × Label)) (f : V → List Label)
    (v : V) : List Label :=
  f v ++ gather f (arcs v)

def allWalks {V : Type} (arcs : Nat → V → List (V × Label)) (start : V → List Label) :
    Nat → V → List Label
  | 0 => start
  | t+1 => advance (arcs t) (allWalks arcs start t)

def shortWalks {V : Type} (n : Nat) (arcs : Nat → V → List (V × Label))
    (start : V → List Label) : Nat → V → List Label
  | 0 => fun v => representatives n (start v)
  | t+1 => fun v => representatives n (advance (arcs t) (shortWalks n arcs start t) v)

/-- Exactness for a forbidden label learned at the end of the walk.
    These are walk tests, so a negative test also excludes simple paths. -/
theorem two_arrivals {V : Type} (n : Nat) (arcs : Nat → V → List (V × Label))
    (start : V → List Label) (t : Nat) :
    sameTests n (shortWalks n arcs start t) (allWalks arcs start t) ∧
    ∀ v, (shortWalks n arcs start t v).length ≤ 2 := by
  induction t with
  | zero =>
    exact ⟨fun v b => keep_escape n b (start v),fun _ => pair_bound n _⟩
  | succ t ih =>
    refine ⟨?_,fun _ => pair_bound n _⟩
    intro v b
    change escapes n b (representatives n (advance (arcs t) (shortWalks n arcs start t) v)) =
      escapes n b (advance (arcs t) (allWalks arcs start t) v)
    rw [keep_escape]
    unfold advance
    rw [pool_escape,pool_escape,ih.1 v b,same_gather ih.1 (arcs t v) b]

end Strips
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Strips

/-- Two axes in the return at one site require a new site whenever
    the two paths have no common edge. -/
theorem fresh_pair (x z u v : UInt64) (clear : axisClash x z u v = 0) :
    pulse (flag u && flag v) ≤ (freshCost x z u v).toNat := by
  unfold axisClash bothSite hitBit at clear
  unfold freshCost addedSite hitBit
  rw [product_bit,product_bit,flag_bit,flag_bit] at clear
  rw [absent_truth,flag_bit,flag_bit]
  revert clear
  cases flag x <;> cases flag z <;> cases flag u <;> cases flag v <;>
    intro clear <;> first | decide | exact False.elim ((by decide : (1 : UInt64) ≠ 0) clear)

theorem shared_due (a b : Raw) (n : Nat) (clear : disjoint a b n) :
    shared n (read b) ≤ due a b n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih (fun i hi => clear i (Nat.le.step hi)))
      (fresh_pair _ _ _ _ (clear n (Nat.lt_succ_self _)))

theorem return_bounds {n budget reuse : Nat} {a b : Raw}
    (clear : disjoint a b n)
    (room : mass n (plus (read a) (read b)) ≤ mass n (read a) + budget)
    (cap : paidTwice a b n ≤ reuse) :
    mass n (read b) ≤ budget + reuse ∧ axisSize n (read b) ≤ budget + budget + reuse := by
  obtain ⟨step,join⟩ := joined_price a b n clear
  rw [← step] at room
  have fresh := cancel_prefix room
  have sites : mass n (read b) ≤ budget + reuse := by
    rw [← join]
    exact Nat.add_le_add fresh cap
  refine ⟨sites,?_⟩
  rw [(site_price n (read b)).1,Nat.add_comm (mass n (read b)),Nat.add_assoc]
  exact Nat.add_le_add (Nat.le_trans (shared_due a b n clear) fresh) sites

theorem stay_accepted {V : Type} (arcs : Nat → V → List (V × Label))
    (start : V → List Label) (v : V) (m : Nat) (ban : Label)
    {t r : Nat} (le : t ≤ r)
    (win : escapes m ban (allWalks arcs start t v) = true) :
    escapes m ban (allWalks arcs start r v) = true := by
  induction le with
  | refl => exact win
  | step _ ih =>
    rw [allWalks,advance,pool_escape,ih]
    rfl

/-- The budget is the number of unspent sites. The bound on shared
    sites may be any valid upper bound. Even if the forbidden tag is
    chosen after the search, a negative compressed test rules out every
    such return with a different tag. -/
theorem return_test {V : Type} (arcs : Nat → V → List (V × Label))
    (start : V → List Label) (v : V) (m : Nat) (ban : Label)
    {n budget reuse : Nat} {a b : Raw} (clear : disjoint a b n)
    (room : mass n (plus (read a) (read b)) ≤ mass n (read a) + budget)
    (cap : paidTwice a b n ≤ reuse)
    (win : escapes m ban (allWalks arcs start (axisSize n (read b)) v) = true) :
    mass n (read b) ≤ budget + reuse ∧
    escapes m ban (shortWalks m arcs start (budget + budget + reuse) v) = true := by
  have bounds := return_bounds clear room cap
  refine ⟨bounds.1,?_⟩
  rw [(two_arrivals m arcs start _).1 v ban]
  exact stay_accepted _ _ _ _ _ bounds.2 win

end Strips
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Strips

theorem agree_at {x y : Label} {n : Nat} (e : agrees x y n = true) :
    ∀ i, i < n → x i = y i := by
  induction n with
  | zero => intro i hi; exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    rw [agrees] at e
    have old : agrees x y n = true := by
      cases h : agrees x y n with
      | false => rw [h] at e; contradiction
      | true => rfl
    intro i hi
    cases Nat.lt_or_ge i n with
    | inl lt => exact ih old i lt
    | inr ge =>
      have same := Nat.le_antisymm (Nat.le_of_succ_le_succ hi) ge
      rw [same]
      apply (toggle_zero (x n) (y n)).mp
      cases h : toggle (x n) (y n) with
      | false => rfl
      | true => rw [old,h] at e; contradiction

theorem member_locked {n : Nat} {b x : Label} {pool : List Label}
    (member : x ∈ pool) (lock : escapes n b pool = false) :
    agrees x b n = true := by
  induction member with
  | head =>
    rw [escapes] at lock
    cases h : agrees x b n with
    | false => rw [h] at lock; contradiction
    | true => rfl
  | tail y _ ih =>
    rw [escapes] at lock
    cases h : agrees y b n with
    | false => rw [h] at lock; contradiction
    | true =>
      rw [h] at lock
      exact ih lock

def probeTag (n : Nat) (A : Nat → Operator) (w : Raw) : Label :=
  fun i => pairing n (read w) (A i)

/-- A tag on a prefix is precisely the forbidden tag on its return.
    An exhausted return test forces the joined operator into the row
    span. The completeness hypothesis here is local to this return:
    the full walk list must contain its tag at the actual axis count. -/
theorem screened_join {V : Type} (arcs : Nat → V → List (V × Label))
    (start : V → List Label) (v : V)
    {n r budget reuse : Nat} {a b : Raw} {h : Nat → Raw} {G A : Nat → Operator}
    (complete : coversAxes n r h G A)
    (clear : disjoint a b n)
    (room : mass n (plus (read a) (read b)) ≤ mass n (read a) + budget)
    (cap : paidTwice a b n ≤ reuse)
    (member : probeTag n A b ∈ allWalks arcs start (axisSize n (read b)) v)
    (reject : escapes (n+(n-r)) (probeTag n A a)
       (shortWalks (n+(n-r)) arcs start (budget + budget + reuse) v) = false ∨
       budget + reuse < mass n (read b)) :
    generated n r (read ∘ h) (plus (read a) (read b)) := by
  apply (signal_iff complete _).mp
  intro i hi
  cases e : escapes (n+(n-r)) (probeTag n A a)
      (allWalks arcs start (axisSize n (read b)) v) with
  | false =>
    rw [sum_form]
    exact (toggle_zero _ _).mpr (agree_at (member_locked member e) i hi).symm
  | true =>
    have pass := return_test arcs start v (n+(n-r)) (probeTag n A a) clear room cap e
    cases reject with
    | inl no => exact False.elim (Bool.noConfusion (no.symm.trans pass.2))
    | inr over => exact False.elim (Nat.not_lt_of_ge pass.1 over)

end Strips
end QldpcCongruentProof
