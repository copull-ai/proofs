set_option genInjectivity false

/- SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
   Copull · Natsuki Yamaguchi · https://copull.ai · https://github.com/copull-ai/proofs
   Binary symplectic observations from finite words.
   Only the four scalar operations are compiled. All larger specifications
   and finite certificates are reduced by the proof kernel. -/

namespace QldpcCongruentProof

noncomputable def walk {S I : Type} (step : S → I → S) (s : S) (xs : List I) : S :=
  xs.foldl step s

noncomputable def observe {S I T : Type} (f : S → T) (step : S → I → S)
    (s : S) (xs : List I) : T :=
  f (walk step s xs)

/-- A one-step intertwining law is necessary and sufficient for all finite histories. -/
theorem observationLaw {S I T : Type} (f : S → T) (g : S → I → S) (h : T → I → T) :
    (∀ s i, f (g s i) = h (f s) i) ↔
    (∀ s xs, observe f g s xs = walk h (f s) xs) := by
  constructor
  · intro step s xs
    induction xs generalizing s with
    | nil => rfl
    | cons i xs ih =>
      change observe f g (g s i) xs = walk h (h (f s) i) xs
      exact Eq.trans (ih (g s i)) (congrArg (fun t => walk h t xs) (step s i))
  · intro global s i
    exact global s [i]

def active (x : UInt64) : Bool :=
  if x = 0 then false else true

@[inline] def encode (b : Bool) : UInt64 :=
  if b then 1 else 0

def pulse (s a b : UInt64) : UInt64 :=
  encode (active s ^^ (active a && active b))

def crossed (s ax az bx bz : UInt64) : UInt64 :=
  pulse (pulse s ax bz) az bx

theorem pulseBody (s a b : UInt64) :
    pulse s a b = encode (active s ^^ (active a && active b)) := rfl

theorem decodes (b : Bool) : active (encode b) = b := by
  cases b <;> rfl

theorem pulseLaw (s a b : UInt64) : active (pulse s a b) =
    (active s ^^ (active a && active b)) :=
  Eq.trans (congrArg active (pulseBody s a b)) (decodes _)

abbrev Event := UInt64 × UInt64 × UInt64 × UInt64

noncomputable def machine (s : UInt64) (e : Event) : UInt64 :=
  crossed s e.1 e.2.1 e.2.2.1 e.2.2.2

noncomputable def contribution (e : Event) : Bool :=
  (active e.1 && active e.2.2.2) ^^ (active e.2.1 && active e.2.2.1)

noncomputable def physical (s : Bool) (e : Event) : Bool :=
  s ^^ contribution e

theorem machineLaw (s : UInt64) (e : Event) :
    active (machine s e) = physical (active s) e := by
  unfold machine crossed physical contribution
  rw [pulseLaw, pulseLaw]
  exact Bool.xor_assoc _ _ _

noncomputable def current : List Event → Bool
  | [] => false
  | e :: es => contribution e ^^ current es

theorem physicalBalance (z : Bool) (es : List Event) :
    walk physical z es = (z ^^ current es) := by
  induction es generalizing z with
  | nil => cases z <;> rfl
  | cons e es ih =>
    change walk physical (z ^^ contribution e) es = (z ^^ (contribution e ^^ current es))
    exact Eq.trans (ih _) (Bool.xor_assoc _ _ _)

theorem measuredBalance (s : UInt64) (es : List Event) :
    active (walk machine s es) = (active s ^^ current es) :=
  Eq.trans ((observationLaw active machine physical).mp machineLaw s es)
    (physicalBalance (active s) es)

theorem fullTurn (s : UInt64) (es : List Event) :
    active (walk machine s es) = active s ↔ current es = false := by
  rw [measuredBalance]
  cases active s <;> cases current es <;> constructor <;> intro h
  all_goals first | rfl | cases h

abbrev Support := List Nat
abbrev Rows := List Support
abbrev Probe := Nat → Bool

noncomputable def parity (f : Probe) : Support → Bool
  | [] => false
  | q :: qs => f q ^^ parity f qs

noncomputable def vector (qs : Support) (q : Nat) : Bool :=
  parity (Nat.beq q) qs

noncomputable def maskBit (a : Nat) (q : Nat) : Bool :=
  Nat.beq (Nat.shiftRight a q % 2) 1

noncomputable def incidence (f : Probe) (qs : Support) : List Event :=
  qs.map (fun q => (encode (f q), 0, 0, 1))

theorem incidenceLaw (f : Probe) (qs : Support) :
    current (incidence f qs) = parity f qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    change (contribution (encode (f q), 0, 0, 1) ^^ current (incidence f qs)) = _
    rw [ih]
    change (contribution (encode (f q), 0, 0, 1) ^^ parity f qs) = (f q ^^ parity f qs)
    cases f q <;> rfl

theorem readParity (f : Probe) (qs : Support) :
    active (walk machine 0 (incidence f qs)) = parity f qs := by
  rw [measuredBalance, incidenceLaw]
  exact Bool.false_xor _

/-- A binary vector is represented by its action on all binary probes.
    Unit probes read its coordinates. Row addition is pointwise XOR. -/
inductive Generated (gs : Rows) : (Probe → Bool) → Prop where
  | zero : Generated gs (fun _ => false)
  | step {f : Probe → Bool} (r : Support) (hr : r ∈ gs) (hf : Generated gs f) :
      Generated gs (fun p => f p ^^ parity p r)

noncomputable def Represented (gs : Rows) (w : Support) : Prop :=
  ∃ f, Generated gs f ∧ ∀ p, f p = parity p w

noncomputable def Silent (gs : Rows) (p : Probe) : Prop :=
  ∀ r, r ∈ gs → parity p r = false

noncomputable def clearRows (p : Probe) : Rows → Bool
  | [] => true
  | r :: rs => (!parity p r) && clearRows p rs

theorem clearSound (p : Probe) (gs : Rows) (h : clearRows p gs = true) :
    Silent gs p := by
  intro r hr
  induction hr with
  | head rs =>
    change ((!parity p r) && clearRows p rs) = true at h
    cases t : parity p r with
    | false => rfl
    | true => rw [t] at h; cases h
  | tail a _ ih =>
    apply ih
    change ((!parity p a) && _) = true at h
    cases t : parity p a <;> rw [t] at h <;> first | exact h | cases h

theorem rowInvariant (gs : Rows) (p : Probe) (hp : Silent gs p)
    (f : Probe → Bool) (hf : Generated gs f) : f p = false := by
  induction hf with
  | zero => rfl
  | step r hr _ ih =>
    change (_ ^^ parity p r) = false
    rw [hp r hr, ih]
    rfl

theorem oddSeparates (gs : Rows) (p : Probe) (w : Support)
    (silent : Silent gs p) (odd : parity p w = true) : ¬ Represented gs w := by
  intro h
  obtain ⟨f, hf, he⟩ := h
  have bad : false = true :=
    Eq.trans (rowInvariant gs p silent f hf).symm (Eq.trans (he p) odd)
  cases bad

noncomputable def ordered (n lo : Nat) : Support → Bool
  | [] => true
  | q :: qs => Nat.ble lo q && Nat.blt q n && ordered n (q+1) qs

noncomputable def Detector (n d : Nat) (same opposite : Rows) (w : Support) : Prop :=
  ordered n 0 w = true ∧ w.length = d ∧ Silent opposite (vector w) ∧
  ¬ Represented same w ∧
  ∀ r, r ∈ opposite → active (walk machine 0 (incidence (vector w) r)) = false

theorem detectorSound (n d : Nat) (same opposite : Rows) (w : Support) (dual : Nat)
    (o : ordered n 0 w = true) (len : w.length = d)
    (hw : clearRows (vector w) opposite = true)
    (hd : clearRows (maskBit dual) same = true)
    (odd : parity (maskBit dual) w = true) :
    Detector n d same opposite w := by
  have kernel := clearSound (vector w) opposite hw
  refine ⟨o, len, kernel, oddSeparates same _ w (clearSound _ same hd) odd, ?_⟩
  intro r hr
  exact Eq.trans (readParity (vector w) r) (kernel r hr)

noncomputable def shifted (p r : Nat) (ls : Support) : Support :=
  ls.map (fun q => q - q % p + (q + r) % p)

noncomputable def cyclic (p : Nat) (base : Rows) : Rows :=
  base.flatMap (fun ls => (List.range p).map (fun r => shifted p r ls))

noncomputable def OrbitOrthogonal (roots opposite : Rows) : Prop :=
  ∀ r, r ∈ roots → Silent opposite (vector r)

/-- Ordinary binomial coefficients, including zeros above the diagonal. -/
noncomputable def binomial (n : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => binomial n j * (n-j) / (j+1)

noncomputable def ballCount (n : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => ballCount n j + binomial n (j+1) * 3^(j+1)

/-- For i positive, the partial Krawtchouk sum through t equals
    K_t(i-1, n-1). The two entries collect signs separately. -/
noncomputable def signedSum (n i t : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | j+1 =>
    let s := signedSum n i t j
    let a := binomial (i-1) j * binomial (n-i) (t-j) * 3^(t-j)
    if Nat.beq (j%2) 0 then (s.1+a, s.2) else (s.1, s.2+a)

noncomputable def ballImage (n t i : Nat) : Nat :=
  let v := if Nat.beq i 0 then (ballCount n t, 0) else signedSum n i t (t+1)
  let a := (v.1-v.2) + (v.2-v.1)
  a*a

noncomputable def image (n d i : Nat) : Nat :=
  let t := (d-1)/2
  if Nat.beq (d%2) 1 then ballImage n t i else 4*(n-i)*ballImage (n-1) t i

noncomputable def dualTest (n d s i : Nat) : List Nat → Bool
  | [] => true
  | m :: ms => Nat.ble (s*m) (image n d i) && dualTest n d s (i+1) ms

noncomputable def mass (a : Nat → Nat) (s i : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => a i * (s*m) + mass a s (i+1) ms

noncomputable def spectrum (a : Nat → Nat) (n d i : Nat) : List Nat → Nat
  | [] => 0
  | _ :: ms => a i * image n d i + spectrum a n d (i+1) ms

theorem dualComparison (n d b s i : Nat) (a : Nat → Nat) (ms : List Nat)
    (hs : s ≤ b) (test : dualTest n d b i ms = true) :
    mass a s i ms ≤ spectrum a n d i ms := by
  induction ms generalizing i with
  | nil => exact Nat.le_refl _
  | cons m ms ih =>
    change (Nat.ble (b*m) (image n d i) && dualTest n d b (i+1) ms) = true at test
    cases t : Nat.ble (b*m) (image n d i) with
    | false => rw [t] at test; cases test
    | true =>
      rw [t] at test
      have u := Nat.le_trans (Nat.mul_le_mul_right m hs) (Nat.le_of_ble_eq_true t)
      exact Nat.add_le_add (Nat.mul_le_mul_left (a i) u) (ih (i+1) test)

/-- The origin has multiplicity one. The omitted higher shells
    contribute a nonnegative integer. This rules out every profile
    satisfying the indicated weighted MacWilliams identity. -/
noncomputable def Excluded (n d k m : Nat) (ms : List Nat) : Prop :=
  ms.length+1 = d ∧
  ∀ s, s ≤ 2^(n-k) → ∀ (a : Nat → Nat) (tail : Nat),
    s*m + mass a s 1 ms ≠ (image n d 0 + spectrum a n d 1 ms) + tail

theorem exclude (n d k m : Nat) (ms : List Nat)
    (lengthTest : ms.length+1 = d)
    (origin : Nat.ble (2^(n-k)*m+1) (image n d 0) = true)
    (test : dualTest n d (2^(n-k)) 1 ms = true) :
    Excluded n d k m ms := by
  refine ⟨lengthTest, ?_⟩
  intro s hs a tail h
  have x : 2^(n-k)*m < image n d 0 := Nat.le_of_ble_eq_true origin
  have y := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right m hs) x
  have z := Nat.add_lt_add_of_lt_of_le y (dualComparison n d _ s 1 a ms hs test)
  have impossible := Nat.lt_of_lt_of_le z (Nat.le_add_right _ tail)
  rw [← h] at impossible
  exact Nat.lt_irrefl _ impossible

noncomputable def every {α : Type} (f : α → Bool) : List α → Bool
  | [] => true
  | i :: is => f i && every f is

theorem both {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

theorem holdsAt {α : Type} {f : α → Bool} {xs : List α} {i : α}
    (h : every f xs = true) (m : i ∈ xs) : f i = true := by
  induction m with
  | head rs => exact (both h).1
  | tail a _ ih => exact ih (both h).2

noncomputable def avoids (q : Nat) : Support → Bool
  | [] => true
  | r :: rs => (!Nat.beq r q) && avoids q rs

theorem sameBit (q : Nat) : Nat.beq q q = true := by
  induction q with
  | zero => rfl
  | succ q ih => exact ih

theorem absent {q : Nat} {xs : Support} (h : avoids q xs = true) (m : q ∈ xs) : False := by
  induction m with
  | head ys =>
    have t : (!Nat.beq q q) = true := (both h).1
    rw [sameBit] at t
    cases t
  | tail a _ ih => exact ih (both h).2

noncomputable def Distinct : Support → Prop
  | [] => True
  | a :: xs => (a ∉ xs) ∧ Distinct xs

inductive TakeOut (q : Nat) : Support → Support → Prop where
  | first (xs : Support) : TakeOut q (q :: xs) xs
  | later (a : Nat) {xs ys : Support} (h : TakeOut q xs ys) :
      TakeOut q (a :: xs) (a :: ys)

theorem takeMem {x : Nat} {xs : Support} (h : x ∈ xs) : ∃ ys, TakeOut x xs ys := by
  induction h with
  | head rs => exact ⟨_, .first rs⟩
  | tail a _ ih =>
    obtain ⟨ys, t⟩ := ih
    exact ⟨_, .later a t⟩

theorem takeLength {x : Nat} {xs ys : Support} (t : TakeOut x xs ys) :
    xs.length = ys.length+1 := by
  induction t with
  | first => rfl
  | later _ _ ih => exact congrArg Nat.succ ih

theorem takeSubset {x y : Nat} {xs ys : Support} (t : TakeOut x xs ys)
    (hy : y ∈ ys) : y ∈ xs := by
  induction t with
  | first => exact .tail _ hy
  | later a _ ih =>
    cases hy with
    | head => exact .head _
    | tail _ h => exact .tail a (ih h)

theorem takeHit {x : Nat} {xs ys : Support} (t : TakeOut x xs ys) : x ∈ xs := by
  induction t with
  | first => exact .head _
  | later a _ ih => exact .tail a ih

theorem takeFresh {x : Nat} {xs ys : Support} (t : TakeOut x xs ys)
    (h : Distinct xs) : x ∉ ys := by
  induction t with
  | first => exact h.1
  | later a t ih =>
    intro hy
    cases hy with
    | head => exact h.1 (takeHit t)
    | tail _ z => exact ih h.2 z

theorem takeOther {x y : Nat} {xs ys : Support} (t : TakeOut x xs ys)
    (h : y ∈ xs) (ne : y ≠ x) : y ∈ ys := by
  induction t with
  | first =>
    cases h with
    | head => exact False.elim (ne rfl)
    | tail _ hz => exact hz
  | later a _ ih =>
    cases h with
    | head => exact .head _
    | tail _ hz => exact .tail a (ih hz)

theorem takeParity {x : Nat} {xs ys : Support} (t : TakeOut x xs ys)
    (f : Probe) : parity f xs = (f x ^^ parity f ys) := by
  induction t with
  | first => rfl
  | @later a as bs _ ih =>
    change (f a ^^ parity f as) = (f x ^^ (f a ^^ parity f bs))
    rw [ih]
    exact Bool.xor_left_comm _ _ _

theorem oddHit (f : Probe) (w : Support) (h : parity f w = true) :
    ∃ x, x ∈ w ∧ f x = true := by
  induction w with
  | nil => cases h
  | cons a xs ih =>
    change (f a ^^ parity f xs) = true at h
    cases z : f a with
    | true => exact ⟨a, .head _, z⟩
    | false =>
      rw [z, Bool.false_xor] at h
      obtain ⟨x, hx, fx⟩ := ih h
      exact ⟨x, .tail a hx, fx⟩

theorem oddMember {x : Nat} {r : Support} (h : vector r x = true) : x ∈ r := by
  obtain ⟨y, hy, e⟩ := oddHit (Nat.beq x) r h
  exact (Nat.eq_of_beq_eq_true e).symm ▸ hy

noncomputable def separated (q r : Nat) : Rows → Bool
  | [] => true
  | u :: us =>
    every (fun x => Nat.beq x q || Nat.beq x r || every (avoids x) us) u &&
    separated q r us

noncomputable def Hits (xs : Support) (us : Rows) : Prop :=
  ∀ u, u ∈ us → ∃ x, x ∈ xs ∧ x ∈ u

theorem packBound (q r : Nat) (xs : Support) (us : Rows)
    (fresh : q ∉ xs) (other : r ∉ xs)
    (apart : separated q r us = true) (allHit : Hits xs us) :
    us.length ≤ xs.length := by
  induction us generalizing xs with
  | nil => exact Nat.zero_le _
  | cons u us ih =>
    obtain ⟨x, hx, hu⟩ := allHit u (.head _)
    obtain ⟨ys, t⟩ := takeMem hx
    have e := holdsAt (both apart).1 hu
    have ax : every (avoids x) us = true := by
      cases a : Nat.beq x q with
      | true => exact False.elim (fresh (Nat.eq_of_beq_eq_true a ▸ hx))
      | false =>
        cases b : Nat.beq x r with
        | true => exact False.elim (other (Nat.eq_of_beq_eq_true b ▸ hx))
        | false => rw [a, b] at e; exact e
    have next : Hits ys us := by
      intro v hv
      obtain ⟨y, hy, h⟩ := allHit v (.tail u hv)
      have ne : y ≠ x := by
        intro ey
        exact absent (holdsAt ax hv) (ey ▸ h)
      exact ⟨y, takeOther t hy ne, h⟩
    rw [takeLength t]
    exact Nat.succ_le_succ (ih ys (fun m => fresh (takeSubset t m))
      (fun m => other (takeSubset t m)) (both apart).2 next)

abbrev Index := Nat × Nat
abbrev Branches := List (Nat × List Index)
abbrev Advice := List (Nat × Index × Branches)

noncomputable def look {α : Type} (q : Nat) (fallback : α) : List (Nat × α) → α
  | [] => fallback
  | e :: es => if Nat.beq q e.1 then e.2 else look q fallback es

noncomputable def pickRow : Rows → Nat → Support
  | [], _ => []
  | v :: vs, i =>
    match i with
    | 0 => v
    | j+1 => pickRow vs j

noncomputable def Normal (row : Index → Support) (w : Support) : Prop :=
  ∀ i, parity (vector (row i)) w = false

theorem normalOn {row : Index → Support} {w : Support} (h : Normal row w)
    (indices : List Index) (v : Support) (hv : v ∈ indices.map row) :
    parity (vector v) w = false := by
  induction indices with
  | nil => cases hv
  | cons i is ih =>
    cases hv with
    | head => exact h i
    | tail _ hm => exact ih hm

noncomputable def gapTest (k q r : Nat) (us : Rows) : Bool :=
  (Nat.ble k us.length && every (fun u => vector u q ^^ vector u r) us) &&
  separated q r us

noncomputable def branching (row : Index → Support) (k q : Nat) (b : Index × Branches) : Bool :=
  let v := row b.1
  vector v q && every (fun r =>
    if Nat.beq r q then true else gapTest k q r ((look r [] b.2).map row)) v

theorem gapSound (k q r : Nat) (us : Rows) (xs ys : Support)
    (fresh : q ∉ xs) (unique : Distinct xs) (t : TakeOut r xs ys)
    (test : gapTest k q r us = true)
    (kernel : ∀ v, v ∈ us → parity (vector v) (q :: xs) = false) :
    k ≤ ys.length := by
  have lb := Nat.le_of_ble_eq_true (both (both test).1).1
  apply Nat.le_trans lb
  apply packBound q r ys us (fun m => fresh (takeSubset t m)) (takeFresh t unique)
    (both test).2
  intro u hu
  have e := holdsAt (both (both test).1).2 hu
  have m := kernel u hu
  change (vector u q ^^ parity (vector u) xs) = false at m
  rw [takeParity t, ← Bool.xor_assoc, e] at m
  have odd : parity (vector u) ys = true := by
    cases z : parity (vector u) ys with
    | true => rfl
    | false => rw [z] at m; cases m
  obtain ⟨x, hx, a⟩ := oddHit _ _ odd
  exact ⟨x, hx, oddMember a⟩

theorem branchSound (row : Index → Support) (k q : Nat) (b : Index × Branches)
    (xs : Support) (unique : Distinct (q :: xs)) (kernel : Normal row (q :: xs))
    (ok : branching row k q b = true) : k+1 ≤ xs.length := by
  have parts := both ok
  have h := kernel b.1
  change (vector (row b.1) q ^^ parity (vector (row b.1)) xs) = false at h
  rw [parts.1] at h
  have odd : parity (vector (row b.1)) xs = true := by
    cases z : parity (vector (row b.1)) xs with
    | true => rfl
    | false => rw [z] at h; cases h
  obtain ⟨r, hr, hit⟩ := oddHit _ _ odd
  obtain ⟨ys, t⟩ := takeMem hr
  have test := holdsAt parts.2 (oddMember hit)
  have different : Nat.beq r q = false := by
    cases e : Nat.beq r q with
    | false => rfl
    | true => exact False.elim (unique.1 (Nat.eq_of_beq_eq_true e ▸ hr))
  rw [different] at test
  rw [takeLength t]
  exact Nat.succ_le_succ (gapSound k q r ((look r [] b.2).map row) xs ys
    unique.1 unique.2 t test (normalOn kernel _))

noncomputable def phase (p j q : Nat) : Nat := q - q % p + (q + j) % p

noncomputable def checkAt (row : Index → Support) (k : Nat) (book : Advice) (q : Nat) : Bool :=
  branching row k q (look q ((0,0),[]) book)

abbrev Motion := Nat → Nat

noncomputable def Inside (n : Nat) (xs : Support) : Prop :=
  ∀ x, x ∈ xs → x < n

noncomputable def Exchange (n : Nat) (f g : Motion) : Prop :=
  ∀ x, x < n → (f x < n ∧ g (f x) = x) ∧ (g x < n ∧ f (g x) = x)

noncomputable def testMotion (n : Nat) (f g : Motion) : Nat → Bool
  | 0 => true
  | i+1 =>
    ((Nat.blt (f i) n && Nat.beq (g (f i)) i) &&
     (Nat.blt (g i) n && Nat.beq (f (g i)) i)) && testMotion n f g i

theorem motionSound (n : Nat) (f g : Motion)
    (test : testMotion n f g n = true) : Exchange n f g := by
  intro x hx
  have part (b : Nat) (hb : x < b) (t : testMotion n f g b = true) :
      (f x < n ∧ g (f x) = x) ∧ (g x < n ∧ f (g x) = x) := by
    induction b with
    | zero => cases hb
    | succ b ih =>
      have e := both t
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hb) with
      | inr h => exact ih h e.2
      | inl h =>
        cases h
        have u := both (both e.1).1
        have v := both (both e.1).2
        exact ⟨⟨Nat.le_of_ble_eq_true u.1, Nat.eq_of_beq_eq_true u.2⟩,
          ⟨Nat.le_of_ble_eq_true v.1, Nat.eq_of_beq_eq_true v.2⟩⟩
  exact part n hx test

theorem moveBack {n : Nat} {f g : Motion} (h : Exchange n f g) :
    Exchange n g f := fun x hx => ⟨(h x hx).2, (h x hx).1⟩

theorem mapInside {n : Nat} {f g : Motion} (h : Exchange n f g)
    {xs : Support} (d : Inside n xs) : Inside n (xs.map f) := by
  intro x hx
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    cases hx with
    | head => exact (h a (d _ (.head _))).1.1
    | tail _ m => exact ih (fun z hz => d z (.tail a hz)) m

theorem backMap {n : Nat} {f g : Motion} (h : Exchange n f g)
    {xs : Support} (d : Inside n xs) : (xs.map f).map g = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change g (f a) :: (xs.map f).map g = _
    rw [(h a (d _ (.head _))).1.2, ih (fun z hz => d z (.tail a hz))]

theorem moveMember {f : Motion} {xs : Support} {x : Nat} (hx : x ∈ xs) :
    f x ∈ xs.map f := by
  induction hx with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem moveDistinct {n : Nat} {f g : Motion} (h : Exchange n f g)
    {xs : Support} (d : Inside n xs) (a : Distinct xs) : Distinct (xs.map f) := by
  induction xs with
  | nil => exact True.intro
  | cons u xs ih =>
    have t : Inside n xs := fun z hz => d z (.tail u hz)
    constructor
    · intro m
      have l := moveMember (f := g) m
      rw [backMap h t, (h u (d _ (.head _))).1.2] at l
      exact a.1 l
    · exact ih t a.2

theorem sameSite {n : Nat} {f g : Motion} (h : Exchange n f g)
    {x y : Nat} (i : x < n) (j : y < n) :
    Nat.beq (f x) y = Nat.beq x (g y) := by
  cases t : Nat.beq (f x) y with
  | true =>
    have e := Nat.eq_of_beq_eq_true t
    rw [← e, (h x i).1.2, sameBit]
  | false =>
    cases u : Nat.beq x (g y) with
    | false => rfl
    | true =>
      rw [Nat.eq_of_beq_eq_true u, (h y j).2.2, sameBit] at t
      cases t

theorem movePoint {n : Nat} {f g : Motion} (h : Exchange n f g)
    {x : Nat} (i : x < n) {ys : Support} (d : Inside n ys) :
    vector ys (f x) = vector (ys.map g) x := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    change (Nat.beq (f x) y ^^ vector ys (f x)) =
      (Nat.beq x (g y) ^^ vector (ys.map g) x)
    rw [sameSite h i (d _ (.head _)), ih (fun z hz => d z (.tail y hz))]

theorem movePair {n : Nat} {f g : Motion} (h : Exchange n f g)
    {xs ys : Support} (dx : Inside n xs) (dy : Inside n ys) :
    parity (vector ys) (xs.map f) = parity (vector (ys.map g)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (vector ys (f x) ^^ parity (vector ys) (xs.map f)) =
      (vector (ys.map g) x ^^ parity (vector (ys.map g)) xs)
    rw [movePoint h (dx _ (.head _)) dy, ih (fun z hz => dx z (.tail x hz))]

theorem xorFlip (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem pairAdd (x : Nat) (xs ys : Support) :
    parity (vector (x :: xs)) ys = (vector ys x ^^ parity (vector xs) ys) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    change ((Nat.beq y x ^^ vector xs y) ^^ parity (vector (x :: xs)) ys) =
      ((Nat.beq x y ^^ vector ys x) ^^ (vector xs y ^^ parity (vector xs) ys))
    have swap (i j : Nat) : Nat.beq i j = Nat.beq j i := by
      cases a : Nat.beq i j with
      | true => rw [Nat.eq_of_beq_eq_true a, sameBit]
      | false =>
        cases b : Nat.beq j i with
        | false => rfl
        | true => rw [Nat.eq_of_beq_eq_true b, sameBit] at a; cases a
    rw [ih, swap y x, xorFlip]

theorem pairSwap (xs ys : Support) :
    parity (vector xs) ys = parity (vector ys) xs := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      change (false ^^ parity (vector []) ys) = false
      rw [ih]
      rfl
  | cons x xs ih =>
    rw [pairAdd, ih]
    rfl

noncomputable def sameList {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], ys =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xs, ys =>
    match ys with
    | [] => false
    | y :: zs => eq x y && sameList eq xs zs

theorem sameListSound {α : Type} (eq : α → α → Bool)
    (t : ∀ x y, eq x y = true → x = y) (xs ys : List α)
    (h : sameList eq xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      have u := both h
      rw [t _ _ u.1, ih ys u.2]

noncomputable abbrev equalRow := sameList Nat.beq

theorem rowMatch (r s : Support) (h : equalRow r s = true) : r = s :=
  sameListSound Nat.beq (fun _ _ => Nat.eq_of_beq_eq_true) r s h

theorem pickMember (gs : Rows) (i : Nat) (ne : pickRow gs i ≠ []) : pickRow gs i ∈ gs := by
  induction gs generalizing i with
  | nil => exact False.elim (ne rfl)
  | cons r rs ih =>
    cases i with
    | zero => exact .head _
    | succ i => exact .tail _ (ih _ ne)

noncomputable def previous (p i : Nat) : Nat := phase p (p-1) i

noncomputable def Respects (n : Nat) (g : Motion) (gs : Rows) : Prop :=
  ∀ r, r ∈ gs → Inside n r ∧ r.map g ∈ gs

noncomputable def NullWord (gs : Rows) (w : Support) : Prop :=
  ∀ r, r ∈ gs → parity (vector r) w = false

theorem shiftNull {n : Nat} {f g : Motion} {gs : Rows}
    (h : Exchange n f g) (step : Respects n g gs) {w : Support}
    (d : Inside n w) (kernel : NullWord gs w) : NullWord gs (w.map f) := by
  intro r hr
  have x := step r hr
  rw [movePair h d x.1]
  exact kernel _ x.2

inductive FromRoot (f : Motion) (rs : Rows) : Support → Prop where
  | start {r : Support} (first : r ∈ rs) : FromRoot f rs r
  | next {r : Support} (earlier : FromRoot f rs r) : FromRoot f rs (r.map f)

noncomputable def track (f : Motion) : Nat → Support → Rows
  | 0, _ => []
  | k+1, r => r :: track f k (r.map f)

noncomputable def expandRows (f : Motion) (p : Nat) : Rows → Rows
  | [] => []
  | r :: rs => track f p r ++ expandRows f p rs

theorem splitRows {r : Support} {rs ss : Rows} (h : r ∈ rs ++ ss) : r ∈ rs ∨ r ∈ ss := by
  induction rs with
  | nil => exact .inr h
  | cons a rs ih =>
    cases h with
    | head => exact .inl (.head _)
    | tail _ hm =>
      cases ih hm with
      | inl l => exact .inl (.tail _ l)
      | inr r => exact .inr r

theorem expanded (f : Motion) (p : Nat) (seeds gs : Rows)
    (ok : sameList equalRow gs (expandRows f p seeds) = true) :
    ∀ r, r ∈ gs → FromRoot f seeds r := by
  intro r hr
  have step (i : Nat) (x : Support) (h : FromRoot f seeds x) (t : r ∈ track f i x) :
      FromRoot f seeds r := by
    induction i generalizing x with
    | zero => cases t
    | succ i ih =>
      cases t with
      | head => exact h
      | tail _ m => exact ih _ (.next h) m
  have cover (rs : Rows) (sub : ∀ x, x ∈ rs → x ∈ seeds) (t : r ∈ expandRows f p rs) :
      FromRoot f seeds r := by
    induction rs with
    | nil => cases t
    | cons x rs ih =>
      cases splitRows t with
      | inl a => exact step _ _ (.start (sub x (.head _))) a
      | inr b => exact ih (fun y hy => sub y (.tail _ hy)) b
  rw [sameListSound _ rowMatch _ _ ok] at hr
  exact cover seeds (fun _ h => h) hr

theorem fullPairs {n : Nat} {f g : Motion} {roots xs zs : Rows}
    (h : Exchange n f g) (step : Respects n g zs)
    (small : ∀ x, x ∈ roots → Inside n x)
    (gen : ∀ x, x ∈ xs → FromRoot f roots x)
    (base : OrbitOrthogonal roots zs) : OrbitOrthogonal xs zs := by
  intro x hx z hz
  have good : Inside n x ∧ NullWord zs x := by
    have src := gen x hx
    clear hx
    induction src with
    | start hr =>
      refine ⟨small _ hr, ?_⟩
      intro r m
      rw [pairSwap]
      exact base _ hr r m
    | next _ ih => exact ⟨mapInside h ih.1, shiftNull h step ih.1 ih.2⟩
  rw [pairSwap]
  exact good.2 z hz

theorem smallRows {n : Nat} {gs : Rows}
    (test : every (fun r => every (fun q => Nat.blt q n) r) gs = true) :
    ∀ r, r ∈ gs → Inside n r := by
  intro r hr x hx
  exact Nat.le_of_ble_eq_true (holdsAt (f := fun q => Nat.blt q n) (holdsAt test hr) hx)

noncomputable def move (f : Motion) : Nat → Nat → Nat
  | 0, q => q
  | j+1, q => move f j (f q)

/-- All distinct supports with zero syndrome in the indicated matrix. -/
noncomputable def KernelBound (n d : Nat) (gs : Rows) : Prop :=
  ∀ w : Support, w ≠ [] → Inside n w → Distinct w → NullWord gs w → d ≤ w.length

/-- A unit response separates a row from the rest of the matrix. -/
noncomputable def UnitResponse (gs : Rows) (r : Support) (p : Probe) : Prop :=
  parity p r = true ∧ ∀ x, x ∈ gs → parity p x = true → x = r

noncomputable def readUnit (gs : Rows) (r : Support) (p : Probe) : Bool :=
  parity p r && every (fun x => if parity p x then equalRow x r else true) gs

theorem unitSound {gs : Rows} {r : Support} {p : Probe}
    (t : readUnit gs r p = true) : UnitResponse gs r p := by
  refine ⟨(both t).1, ?_⟩
  intro x hx a
  have b := holdsAt (both t).2 hx
  rw [a] at b
  exact rowMatch _ _ b

noncomputable def baseTest (gs : Rows) : Rows → List Nat → Bool
  | [], _ => true
  | x :: xs, masks =>
    match masks with
    | [] => false
    | m :: ms => readUnit gs x (maskBit m) && baseTest gs xs ms

theorem baseResponse {gs roots : Rows} {masks : List Nat}
    (ok : baseTest gs roots masks = true) :
    ∀ x, x ∈ roots → ∃ p, UnitResponse gs x p := by
  intro x hx
  induction hx generalizing masks with
  | head rs =>
    cases masks with
    | nil => cases ok
    | cons m ms => exact ⟨_, unitSound (both ok).1⟩
  | tail a _ ih =>
    cases masks with
    | nil => cases ok
    | cons m ms => exact ih (both ok).2

theorem mapRead (g : Motion) (p : Probe) (xs : Support) :
    parity (fun x => p (g x)) xs = parity p (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (fun u => p (g x) ^^ u) ih

theorem nextUnit {n : Nat} {f g : Motion} {gs : Rows} {x : Support} {p : Probe}
    (h : Exchange n f g) (step : Respects n g gs) (dx : Inside n x)
    (u : UnitResponse gs x p) : UnitResponse gs (x.map f) (fun q => p (g q)) := by
  constructor
  · rw [mapRead, backMap h dx]
    exact u.1
  · intro y hy odd
    rw [mapRead] at odd
    have e := u.2 _ (step y hy).2 odd
    exact Eq.trans (backMap (moveBack h) (step y hy).1).symm (congrArg (List.map f) e)

theorem allUnits {n : Nat} {f g : Motion} {gs roots : Rows}
    (h : Exchange n f g) (step : Respects n g gs)
    (small : ∀ x, x ∈ roots → Inside n x)
    (gen : ∀ x, x ∈ gs → FromRoot f roots x)
    (base : ∀ x, x ∈ roots → ∃ p, UnitResponse gs x p) :
    ∀ x, x ∈ gs → ∃ p, UnitResponse gs x p := by
  intro x hx
  have start := gen x hx
  clear hx
  have bothParts : Inside n x ∧ ∃ p, UnitResponse gs x p := by
    induction start with
    | start hr => exact ⟨small _ hr, base _ hr⟩
    | next _ ih =>
      obtain ⟨dx, p, u⟩ := ih
      exact ⟨mapInside h dx, _, nextUnit h step dx u⟩
  exact bothParts.2

inductive DeleteRow (r : Support) : Rows → Rows → Prop where
  | first (rs : Rows) : DeleteRow r (r :: rs) rs
  | later (v : Support) {xs ys : Rows} (h : DeleteRow r xs ys) :
      DeleteRow r (v :: xs) (v :: ys)

noncomputable def separateRows : Rows → Bool
  | [] => true
  | v :: rs => every (fun x => !equalRow x v) rs && separateRows rs

theorem rowAbsent {v : Support} {rs : Rows}
    (test : every (fun x => !equalRow x v) rs = true) (h : v ∈ rs) : False := by
  have bit := holdsAt test h
  have self (xs : Support) : equalRow xs xs = true := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change (Nat.beq x x && equalRow xs xs) = true
      rw [sameBit, ih]
      rfl
  rw [self] at bit
  cases bit

theorem deletion {r : Support} {gs rs : Rows} (t : DeleteRow r gs rs)
    (ok : separateRows gs = true) : r ∈ gs ∧ r ∉ rs ∧ ∀ x, x ∈ rs → x ∈ gs := by
  induction t with
  | first tail => exact ⟨.head _, rowAbsent (both ok).1, fun _ h => .tail _ h⟩
  | later v _ ih =>
    obtain ⟨here, fresh, sub⟩ := ih (both ok).2
    refine ⟨.tail v here, ?_, ?_⟩
    · intro m
      cases m with
      | head => exact rowAbsent (both ok).1 here
      | tail _ hm => exact fresh hm
    · intro x hx
      cases hx with
      | head => exact .head _
      | tail _ hm => exact .tail _ (sub x hm)

noncomputable def Independent (gs : Rows) : Prop :=
  ∀ r rs, DeleteRow r gs rs → ¬ Represented rs r

theorem independentRows (gs : Rows) (distinct : separateRows gs = true)
    (pivots : ∀ x, x ∈ gs → ∃ p, UnitResponse gs x p) : Independent gs := by
  intro r rs t
  obtain ⟨m, fresh, sub⟩ := deletion t distinct
  obtain ⟨p, hr, only⟩ := pivots r m
  apply oddSeparates rs p r _ hr
  intro x hx
  cases a : parity p x with
  | false => rfl
  | true => exact False.elim (fresh (only x (sub x hx) a ▸ hx))

/-- A row label is a block incidence pattern and a displacement.
    The table only supplies hints. Every proposed label is tested. -/
noncomputable def incidenceKey (p : Nat) : Support → Nat
  | [] => 0
  | q :: qs => q / p + 16 * incidenceKey p qs

noncomputable def rowNumber (p : Nat) (keys : List (Nat × Index)) (r : Support) : Nat :=
  let loc := look (incidenceKey p r) (0,0) keys
  match r with
  | [] => 0
  | q :: _ => loc.1*p + (q + p - loc.2) % p

noncomputable def numbered (key : Support → Nat) (i : Nat) : Rows → Bool
  | [] => true
  | x :: xs => Nat.beq (key x) i && numbered key (i+1) xs

theorem rowFloor {key : Support → Nat} {xs : Rows} {i : Nat} {v : Support}
    (h : numbered key i xs = true) (m : v ∈ xs) : i ≤ key v := by
  induction m generalizing i with
  | head rs =>
    have e := Nat.eq_of_beq_eq_true (both h).1
    exact e ▸ Nat.le_refl _
  | tail x _ ih => exact Nat.le_of_succ_le (ih (both h).2)

theorem numberedDistinct {key : Support → Nat} {xs : Rows} {i : Nat}
    (h : numbered key i xs = true) : separateRows xs = true := by
  induction xs generalizing i with
  | nil => rfl
  | cons r rs ih =>
    have u := both h
    have e := Nat.eq_of_beq_eq_true u.1
    have a (ys : Rows) (f : ∀ x, x ∈ ys → i < key x) :
        every (fun x => !equalRow x r) ys = true := by
      induction ys with
      | nil => rfl
      | cons x ys ind =>
        change (!equalRow x r && every _ ys) = true
        cases t : equalRow x r with
        | true =>
          have q := f _ (.head _)
          rw [rowMatch _ _ t, e] at q
          exact False.elim (Nat.lt_irrefl _ q)
        | false => exact ind (fun y hy => f y (.tail _ hy))
    change (every (fun x => !equalRow x r) rs && separateRows rs) = true
    rw [a rs (fun _ m => rowFloor u.2 m), ih u.2]
    rfl

/-- Read a list of cycles once. Consecutive rows either extend the
    current chain or close it and start the next chain. -/
noncomputable def closes (n : Nat) (g : Motion) (first prev : Support) : Rows → Bool
  | [] => equalRow (first.map g) prev
  | r :: rs =>
    every (fun q => Nat.blt q n) r &&
    (if equalRow (r.map g) prev then closes n g first r rs
     else equalRow (first.map g) prev && closes n g r r rs)

theorem closesSound {n : Nat} {g : Motion} {gs rs : Rows} {first prev : Support}
    (hp : prev ∈ gs) (sub : ∀ x, x ∈ rs → x ∈ gs)
    (test : closes n g first prev rs = true) :
    first.map g ∈ gs ∧ ∀ x, x ∈ rs → Inside n x ∧ x.map g ∈ gs := by
  induction rs generalizing first prev with
  | nil => exact ⟨(rowMatch _ _ test).symm ▸ hp, fun _ h => by cases h⟩
  | cons r rs ih =>
    have u := both test
    have ins : Inside n r :=
      fun x hx => Nat.le_of_ble_eq_true (holdsAt (f := fun q => Nat.blt q n) u.1 hx)
    have h := u.2
    have m : r ∈ gs := sub _ (.head _)
    have t : ∀ x, x ∈ rs → x ∈ gs := fun x hx => sub x (.tail _ hx)
    have aux (hr : r.map g ∈ gs) (tail : ∀ x, x ∈ rs → Inside n x ∧ x.map g ∈ gs) :
        ∀ x, x ∈ r :: rs → Inside n x ∧ x.map g ∈ gs := by
      intro x hx
      cases hx with
      | head => exact ⟨ins, hr⟩
      | tail _ hy => exact tail _ hy
    cases z : equalRow (r.map g) prev with
    | true =>
      rw [z] at h
      have q := ih (first := first) m t h
      exact ⟨q.1, aux ((rowMatch _ _ z).symm ▸ hp) q.2⟩
    | false =>
      rw [z] at h
      have q := ih (first := r) m t (both h).2
      exact ⟨(rowMatch _ _ (both h).1).symm ▸ hp, aux q.1 q.2⟩

noncomputable def cyclicTest (n : Nat) (g : Motion) : Rows → Bool
  | [] => true
  | r :: rs => every (fun q => Nat.blt q n) r && closes n g r r rs

theorem cyclicSound (n : Nat) (g : Motion) (gs : Rows)
    (h : cyclicTest n g gs = true) : Respects n g gs := by
  cases gs with
  | nil => exact fun _ t => by cases t
  | cons r rs =>
    have u := both h
    have t := closesSound (gs := r :: rs) (.head _) (fun _ m => .tail _ m) u.2
    intro x hx
    cases hx with
    | head =>
      exact ⟨fun _ m => Nat.le_of_ble_eq_true (holdsAt (f := fun q => Nat.blt q n) u.1 m), t.1⟩
    | tail _ m => exact t.2 _ m

/-- At each coordinate the next position is either an anchor, or
    the immediate successor in the remaining interval. -/
noncomputable def chainTest (f : Motion) (anchors : Support) (i : Nat) : Nat → Bool
  | 0 => true
  | len+1 =>
    (if Nat.beq (f i) (i+1) && Nat.blt 0 len then true else vector anchors (f i)) &&
    chainTest f anchors (i+1) len

theorem chainSound {f : Motion} {anchors : Support} {i len : Nat}
    (h : chainTest f anchors i len = true) :
    ∀ q, i ≤ q → q < i+len → ∃ t, move f t q ∈ anchors := by
  induction len generalizing i with
  | zero =>
    intro q l r
    exact False.elim (Nat.lt_irrefl q (Nat.lt_of_lt_of_le r l))
  | succ len ih =>
    intro q l r
    have e : i+(len+1) = i+1+len := by
      rw [Nat.add_comm len 1, ← Nat.add_assoc]
    rw [e] at r
    have t := both h
    cases Nat.eq_or_lt_of_le l with
    | inr high => exact ih t.2 q high r
    | inl same =>
      subst q
      have b := t.1
      cases z : (Nat.beq (f i) (i+1) && Nat.blt 0 len) with
      | false =>
        rw [z] at b
        exact ⟨1, oddMember b⟩
      | true =>
        have u := both z
        have pos : 0 < len := Nat.le_of_ble_eq_true u.2
        have d : i+1 < i+1+len := Nat.add_le_add_left pos _
        obtain ⟨t, ready⟩ := ih t.2 (i+1) (Nat.le_refl _) d
        refine ⟨t+1, ?_⟩
        change move f t (f i) ∈ _
        rw [Nat.eq_of_beq_eq_true u.1]
        exact ready

/-- The two projections may overlap on Y sites. A support covering
    both projections is charged only once for every such site. -/
noncomputable def Covers (w x : Support) : Prop := ∀ q, q ∈ x → q ∈ w

theorem coverLength {w x : Support} (a : Distinct x) (h : Covers w x) :
    x.length ≤ w.length := by
  induction x generalizing w with
  | nil => exact Nat.zero_le _
  | cons q xs ih =>
    obtain ⟨ys, t⟩ := takeMem (h q (.head _))
    rw [takeLength t]
    apply Nat.succ_le_succ
    apply ih a.2
    intro u hu
    apply takeOther t (h _ (.tail _ hu))
    intro e
    exact a.1 (e ▸ hu)

noncomputable def Logical (n : Nat) (xs zs : Rows) (x z : Support) : Prop :=
  (Inside n x ∧ Distinct x ∧ NullWord zs x) ∧
  (Inside n z ∧ Distinct z ∧ NullWord xs z) ∧
  ¬ (Represented xs x ∧ Represented zs z)

noncomputable def DistanceRange (n lo hi : Nat) (xs zs : Rows) : Prop :=
  (∀ x z w, Logical n xs zs x z → Covers w x → Covers w z → lo ≤ w.length) ∧
  (∃ x, Logical n xs zs x [] ∧ x.length = hi) ∧
  (∃ z, Logical n xs zs [] z ∧ z.length = hi)

theorem orderedFacts {n a : Nat} {xs : Support} (test : ordered n a xs = true) :
    (∀ x, x ∈ xs → a ≤ x) ∧ Inside n xs ∧ Distinct xs := by
  induction xs generalizing a with
  | nil => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), True.intro⟩
  | cons q xs ih =>
    have u := both (both test).1
    have l := Nat.le_of_ble_eq_true u.1
    have r : q < n := Nat.le_of_ble_eq_true u.2
    obtain ⟨fin, dom, diff⟩ := ih (both test).2
    refine ⟨?_, ?_, ?_, diff⟩
    · intro x hx
      cases hx with
      | head => exact l
      | tail _ h => exact Nat.le_trans l (Nat.le_of_lt (fin _ h))
    · intro x hx
      cases hx with
      | head => exact r
      | tail _ h => exact dom _ h
    · intro h
      exact Nat.lt_irrefl q (fin _ h)

noncomputable def Placed (n : Nat) (gs : Rows) (x : Support) : Prop :=
  Inside n x ∧ Distinct x ∧ NullWord gs x

theorem detectorPlaced {n d : Nat} {xs zs : Rows} {x : Support}
    (h : Detector n d xs zs x) : Placed n zs x := by
  have a := (orderedFacts h.1).2
  refine ⟨a.1, a.2, ?_⟩
  intro r hr
  rw [pairSwap]
  exact h.2.2.1 r hr

theorem emptyPlaced (n : Nat) (gs : Rows) : Placed n gs [] :=
  ⟨(fun _ h => by cases h), True.intro, fun _ _ => rfl⟩

theorem emptyGenerated (gs : Rows) : Represented gs [] :=
  ⟨_, .zero, fun _ => rfl⟩

theorem physicalDistance {n lo hi : Nat} {xs zs : Rows} {x z : Support}
    (hx : KernelBound n lo xs) (hz : KernelBound n lo zs)
    (ux : Detector n hi xs zs x) (uz : Detector n hi zs xs z) :
    DistanceRange n lo hi xs zs := by
  refine ⟨?_, ⟨x, ?_, ux.2.1⟩, ⟨z, ?_, uz.2.1⟩⟩
  · intro a b w h wx wz
    obtain ⟨⟨da, ua, za⟩, ⟨db, ub, zb⟩, nontrivial⟩ := h
    cases a with
    | nil =>
      have nz : b ≠ [] := by
        intro e
        cases e
        exact nontrivial ⟨emptyGenerated _, emptyGenerated _⟩
      exact Nat.le_trans (hx _ nz db ub zb) (coverLength ub wz)
    | cons i is =>
      exact Nat.le_trans (hz _ (by intro bad; cases bad) da ua za) (coverLength ua wx)
  · exact ⟨detectorPlaced ux, emptyPlaced _ _, fun v => ux.2.2.2.1 v.1⟩
  · exact ⟨emptyPlaced _ _, detectorPlaced uz, fun v => uz.2.2.2.1 v.2⟩

noncomputable def rowTest (w : Nat) (r : Support) : Bool :=
  Nat.beq r.length w && orderedSites r
where
  orderedSites : Support → Bool
    | [] => true
    | q :: qs => avoids q qs && orderedSites qs

noncomputable def Weight (w : Nat) (gs : Rows) : Prop := ∀ r, r ∈ gs → r.length = w ∧ Distinct r

theorem weightSound (w : Nat) (gs : Rows) (ok : every (rowTest w) gs = true) :
    Weight w gs := by
  intro r hr
  have t := both (holdsAt (f := rowTest w) ok hr)
  refine ⟨Nat.eq_of_beq_eq_true t.1, ?_⟩
  have aux (x : Support) (h : rowTest.orderedSites x = true) : Distinct x := by
    induction x with
    | nil => exact True.intro
    | cons q qs ih => exact ⟨absent (both h).1, ih (both h).2⟩
  exact aux r t.2

theorem swapSums (a b c d : Nat) :
    a + b + (c + d) = a + c + (b + d) := by
  rw [Nat.add_assoc, ← Nat.add_assoc b, Nat.add_comm b c,
    Nat.add_assoc c, ← Nat.add_assoc]

theorem distribute (a b c : Nat) : (a+b)*c = a*c+b*c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.mul_succ, ih, Nat.mul_succ, Nat.mul_succ, swapSums]

theorem combine (a b c : Nat) : a*(b*c) = a*b*c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.mul_succ b, Nat.mul_add, ih, Nat.mul_succ]

theorem cancelOffset {a b d : Nat} (h : a+d ≤ b+d) : a ≤ b := by
  induction d with
  | zero => exact h
  | succ d prev => exact prev (Nat.le_of_succ_le_succ h)

/-- A collection of m nonzero syndrome columns uses t entries.
    There are a singletons, and at most b pairs of nonzero entries.
    A pair must meet a row unused by singletons. -/
theorem countColumns (m t a b r : Nat)
    (one : 2*m ≤ t+a) (two : 3*m ≤ t+2*a+b)
    (meet : b+8*a ≤ 8*r) : 15*m ≤ 7*t+8*r := by
  have p := Nat.add_le_add (Nat.mul_le_mul_left 6 one) two
  rw [combine, ← distribute, Nat.mul_add, ← Nat.add_assoc,
    swapSums (6*t) (6*a) t (2*a), ← distribute 6 2 a] at p
  have z : 6*t+t = 7*t := (Nat.succ_mul 6 t).symm
  rw [z, Nat.add_assoc, Nat.add_comm (8*a) b] at p
  exact Nat.le_trans p (Nat.add_le_add_left meet _)

/-- Low-weight rows use at most two surviving coordinates after their
    pivot coordinates are removed. A retained triple cannot sum to zero. -/
theorem countRows (n m t h r : Nat)
    (remain : 2*n ≤ m+h) (total : t+6*h ≤ 8*r)
    (cols : 15*m ≤ 7*t+8*r) : 30*n+27*h ≤ 64*r := by
  have p := Nat.add_le_add (Nat.mul_le_mul_left 15 remain) (Nat.le_refl (27*h))
  rw [combine, Nat.mul_add, Nat.add_assoc, ← distribute 15 27] at p
  have z := Nat.add_le_add (Nat.mul_le_mul_left 7 total) (Nat.le_refl (8*r))
  rw [Nat.mul_add, combine, combine, ← distribute] at z
  have q := Nat.add_le_add cols (Nat.le_refl (42*h))
  rw [Nat.add_assoc, Nat.add_comm (8*r), ← Nat.add_assoc] at q
  exact Nat.le_trans p (Nat.le_trans q z)

/-- The rate obstruction follows directly from the incidence counts.
    The weight convention is binary, so Y contributes twice. -/
theorem binaryRate (n k r m a b h t : Nat)
    (rows : r+k = n) (remain : 2*n ≤ m+h) (total : t+6*h ≤ 8*r)
    (one : 2*m ≤ t+a) (two : 3*m ≤ t+2*a+b)
    (meet : b+8*a ≤ 8*r) : 64*k+27*h ≤ 34*n := by
  have u := countRows n m t h r remain total (countColumns m t a b r one two meet)
  have p := Nat.add_le_add u (Nat.le_refl (64*k))
  have z : 64*n = 34*n + 30*n := (distribute 34 30 n)
  rw [← Nat.mul_add, rows, z, Nat.add_assoc, Nat.add_comm (30*n),
    Nat.add_comm (27*h)] at p
  exact cancelOffset p

noncomputable def cycle27PatternX : Rows :=
  [[108, 135, 162, 189, 216, 243, 270, 297],
    [54, 81, 162, 210, 225, 254, 292, 300],
    [0, 27, 162, 202, 235, 265, 281, 298],
    [0, 28, 73, 83, 129, 147, 278, 323],
    [0, 47, 61, 107, 111, 155, 231, 268]]

noncomputable def order27X : Rows := cyclic 27 cycle27PatternX

noncomputable def cycle27PatternZ : Rows :=
  [[108, 135, 175, 202, 238, 265, 284, 311],
    [54, 81, 186, 207, 232, 261, 286, 321],
    [0, 27, 184, 197, 238, 268, 278, 322],
    [0, 28, 70, 107, 119, 137, 281, 299],
    [0, 47, 65, 84, 130, 147, 228, 265]]

noncomputable def order27Z : Rows := cyclic 27 cycle27PatternZ

noncomputable def order27WordX : Support :=
  [45, 52, 79, 95, 128, 134, 141, 161, 181, 186, 194, 195, 232, 243, 249, 259, 303, 316]

noncomputable def order27WordZ : Support :=
  [2, 9, 14, 27, 31, 37, 63, 75, 79, 97, 137, 146, 164, 171, 248, 252, 281, 302]

noncomputable def cycle27Anchors : Support := [0, 27, 54, 81, 108, 135, 162, 189, 216, 243, 270, 297]

noncomputable def cycle27BookX : Advice :=
  [(0, (4,0),
       [(47, [(2,0), (2,20), (3,0)]),
        (61, [(1,7), (2,0), (3,0)]),
        (107, [(1,26), (2,0), (3,0)]),
        (111, [(0,3), (2,0), (3,0)]),
        (155, [(0,20), (2,0), (3,0)]),
        (231, [(0,15), (1,6), (2,0)]),
        (268, [(0,25), (1,14), (2,0)])]),
    (27, (2,0),
       [(0, [(3,0), (3,26), (4,0)]),
        (162, [(0,0), (1,0), (3,26)]),
        (202, [(0,13), (1,19), (3,26)]),
        (235, [(0,19), (1,10), (3,26)]),
        (265, [(0,22), (1,11), (3,26)]),
        (281, [(0,11), (1,16), (3,3)]),
        (298, [(0,1), (1,25), (3,2)])]),
    (54, (4,20),
       [(20, [(1,0), (2,20), (3,8)]),
        (40, [(1,0), (2,13), (3,8)]),
        (100, [(1,0), (1,19), (3,8)]),
        (131, [(0,23), (1,0), (3,2)]),
        (148, [(0,13), (1,0), (3,1)]),
        (224, [(0,8), (1,0), (1,26)]),
        (261, [(0,18), (1,0), (1,7)])]),
    (81, (3,25),
       [(25, [(1,0), (2,25), (4,1)]),
        (53, [(1,0), (2,26), (4,1)]),
        (71, [(1,0), (1,17), (4,1)]),
        (127, [(0,19), (1,0), (4,1)]),
        (145, [(0,10), (1,0), (4,1)]),
        (276, [(0,6), (1,0), (1,11)]),
        (321, [(0,24), (1,0), (1,21)])]),
    (108, (3,6),
       [(6, [(0,0), (2,6), (4,6)]),
        (34, [(0,0), (2,7), (4,14)]),
        (79, [(0,0), (1,25), (4,18)]),
        (89, [(0,0), (1,8), (4,9)]),
        (153, [(0,0), (0,18), (4,24)]),
        (284, [(0,0), (0,14), (1,19)]),
        (302, [(0,0), (0,5), (1,2)])]),
    (135, (0,0),
       [(108, [(3,6), (3,15), (4,7)]),
        (162, [(1,0), (2,0), (3,15)]),
        (189, [(1,6), (2,14), (3,15)]),
        (216, [(1,18), (2,8), (3,15)]),
        (243, [(1,16), (2,5), (3,15)]),
        (270, [(1,5), (2,16), (3,19)]),
        (297, [(1,24), (2,26), (3,1)])]),
    (162, (0,0),
       [(108, [(1,0), (2,0), (3,6)]),
        (135, [(1,0), (2,0), (3,15)]),
        (189, [(1,0), (1,6), (2,0)]),
        (216, [(1,0), (1,18), (2,0)]),
        (243, [(1,0), (1,16), (2,5)]),
        (270, [(1,0), (1,5), (2,0)]),
        (297, [(1,0), (1,24), (2,0)])]),
    (189, (0,0),
       [(108, [(1,6), (2,14), (3,6)]),
        (135, [(1,6), (2,14), (3,15)]),
        (162, [(1,0), (1,6), (2,0)]),
        (216, [(1,6), (1,18), (2,14)]),
        (243, [(1,6), (1,16), (2,5)]),
        (270, [(1,5), (1,6), (2,14)]),
        (297, [(1,6), (1,24), (2,26)])]),
    (216, (0,0),
       [(108, [(1,18), (2,8), (3,6)]),
        (135, [(1,18), (2,8), (3,15)]),
        (162, [(1,0), (1,18), (2,0)]),
        (189, [(1,6), (1,18), (2,14)]),
        (243, [(1,16), (1,18), (2,5)]),
        (270, [(1,5), (1,18), (2,8)]),
        (297, [(1,18), (1,24), (3,1)])]),
    (243, (0,0),
       [(108, [(1,16), (2,5), (3,6)]),
        (135, [(1,16), (2,5), (3,15)]),
        (162, [(1,0), (1,16), (2,5)]),
        (189, [(1,6), (1,16), (2,5)]),
        (216, [(1,16), (1,18), (2,5)]),
        (270, [(1,5), (1,16), (3,19)]),
        (297, [(1,16), (1,24), (2,26)])]),
    (270, (3,19),
       [(19, [(0,0), (1,5), (2,16)]),
        (47, [(0,0), (1,5), (2,16)]),
        (65, [(0,0), (1,5), (1,11)]),
        (102, [(0,0), (1,5), (1,21)]),
        (121, [(0,0), (0,13), (1,5)]),
        (139, [(0,0), (0,4), (1,5)]),
        (315, [(0,0), (0,18), (1,5)])]),
    (297, (3,1),
       [(1, [(0,0), (1,24), (2,1)]),
        (29, [(0,0), (1,24), (2,2)]),
        (74, [(0,0), (1,20), (1,24)]),
        (84, [(0,0), (1,3), (1,24)]),
        (130, [(0,0), (0,22), (1,24)]),
        (148, [(0,0), (0,13), (1,24)]),
        (279, [(0,0), (0,9), (1,14)])])]

noncomputable def cycle27BookZ : Advice :=
  [(0, (2,0),
       [(27, [(3,0), (3,26), (4,0)]),
        (184, [(0,9), (1,25), (3,0)]),
        (197, [(0,22), (1,17), (3,0)]),
        (238, [(0,0), (1,6), (3,0)]),
        (268, [(0,3), (1,7), (3,0)]),
        (278, [(0,21), (1,19), (3,0)]),
        (322, [(0,11), (1,1), (3,23)])]),
    (27, (4,7),
       [(7, [(2,0), (2,7), (3,7)]),
        (72, [(1,18), (2,0), (3,2)]),
        (91, [(1,10), (2,0), (3,11)]),
        (110, [(0,2), (2,0), (3,18)]),
        (154, [(0,19), (2,0), (3,17)]),
        (235, [(0,24), (1,3), (2,0)]),
        (245, [(0,7), (1,11), (2,0)])]),
    (54, (3,11),
       [(11, [(1,0), (2,11), (4,11)]),
        (39, [(1,0), (2,12), (4,16)]),
        (91, [(1,0), (1,10), (4,7)]),
        (130, [(0,22), (1,0), (4,0)]),
        (148, [(0,13), (1,0), (4,1)]),
        (292, [(0,8), (1,0), (1,6)]),
        (310, [(0,26), (1,0), (1,16)])]),
    (81, (4,24),
       [(24, [(1,0), (2,24), (3,1)]),
        (44, [(1,0), (2,17), (3,1)]),
        (62, [(1,0), (1,8), (3,1)]),
        (127, [(0,19), (1,0), (3,1)]),
        (144, [(0,9), (1,0), (3,1)]),
        (225, [(0,14), (1,0), (1,20)]),
        (262, [(0,24), (1,0), (1,1)])]),
    (108, (0,0),
       [(135, [(3,16), (3,25), (4,5)]),
        (175, [(1,16), (2,18), (3,16)]),
        (202, [(1,22), (2,5), (3,16)]),
        (238, [(1,6), (2,0), (3,16)]),
        (265, [(1,4), (2,24), (3,16)]),
        (284, [(1,25), (2,6), (3,3)]),
        (311, [(1,17), (2,16), (3,12)])]),
    (135, (3,25),
       [(25, [(0,0), (2,25), (4,15)]),
        (53, [(0,0), (2,26), (4,6)]),
        (68, [(0,0), (1,14), (4,3)]),
        (105, [(0,0), (1,24), (4,15)]),
        (117, [(0,0), (0,9), (4,14)]),
        (279, [(0,0), (0,22), (1,20)]),
        (297, [(0,0), (0,13), (1,3)])]),
    (162, (0,14),
       [(122, [(1,3), (2,5), (3,3)]),
        (149, [(1,3), (2,5), (3,12)]),
        (189, [(1,3), (1,9), (2,5)]),
        (225, [(1,3), (1,20), (2,5)]),
        (252, [(1,3), (1,18), (2,5)]),
        (271, [(1,3), (1,12), (2,20)]),
        (298, [(1,3), (1,4), (2,3)])]),
    (189, (0,14),
       [(122, [(1,9), (2,19), (3,3)]),
        (149, [(1,9), (2,19), (3,12)]),
        (162, [(1,3), (1,9), (2,5)]),
        (225, [(1,9), (1,20), (2,14)]),
        (252, [(1,9), (1,18), (2,19)]),
        (271, [(1,9), (1,12), (2,19)]),
        (298, [(1,4), (1,9), (2,19)])]),
    (216, (0,5),
       [(113, [(1,11), (2,5), (3,21)]),
        (140, [(1,11), (2,5), (3,3)]),
        (180, [(1,11), (1,21), (2,5)]),
        (207, [(1,0), (1,11), (2,5)]),
        (243, [(1,9), (1,11), (2,2)]),
        (289, [(1,3), (1,11), (2,11)]),
        (316, [(1,11), (1,22), (3,17)])]),
    (243, (0,5),
       [(113, [(1,9), (2,2), (3,21)]),
        (140, [(1,9), (2,2), (3,3)]),
        (180, [(1,9), (1,21), (2,23)]),
        (207, [(1,0), (1,9), (2,10)]),
        (216, [(1,9), (1,11), (2,2)]),
        (289, [(1,3), (1,9), (3,8)]),
        (316, [(1,9), (1,22), (2,2)])]),
    (270, (3,16),
       [(16, [(0,13), (1,11), (2,16)]),
        (44, [(0,13), (1,11), (2,17)]),
        (59, [(0,13), (1,5), (1,11)]),
        (96, [(0,13), (1,11), (1,15)]),
        (108, [(0,0), (0,13), (1,11)]),
        (153, [(0,13), (0,18), (1,11)]),
        (315, [(0,4), (0,13), (1,11)])]),
    (297, (3,25),
       [(25, [(0,13), (1,3), (2,2)]),
        (53, [(0,13), (1,3), (2,2)]),
        (68, [(0,13), (1,3), (1,14)]),
        (105, [(0,13), (1,3), (1,24)]),
        (117, [(0,9), (0,13), (1,3)]),
        (135, [(0,0), (0,13), (1,3)]),
        (279, [(0,13), (0,22), (1,3)])])]

noncomputable def tail324At18 : List Nat :=
  [207648421951072530168, 98537696164086139008, 7035446446678787328,
   2261240815086805248, 203167769935575834, 50154235389382464,
   4885084315838304, 977516809998264, 94620544513884,
   15601304992392, 1401602519592, 187750594152,
   14565694572, 1493815752, 90141480,
   5817240, 218790]

theorem exclude324At18 :
    Excluded 324 18 259 5772295437087378479328 tail324At18 :=
  exclude _ _ _ _ _ rfl (by decide +kernel) (by decide +kernel)

theorem Ring324Motion : Exchange 324 (phase 27 1) (previous 27) := motionSound _ _ _ (by decide +kernel)

theorem Ring324Origins : chainTest (phase 27 1) cycle27Anchors 0 324 = true := by decide +kernel

theorem Ring324StableX : Respects 324 (previous 27) order27X :=
  cyclicSound _ _ _ (by decide +kernel)

theorem Ring324GeneratedX :
    ∀ x, x ∈ order27X → FromRoot (phase 27 1) cycle27PatternX x :=
  expanded _ 27 _ _ (by decide +kernel)

theorem Ring324StableZ : Respects 324 (previous 27) order27Z :=
  cyclicSound _ _ _ (by decide +kernel)

theorem Ring324GeneratedZ :
    ∀ x, x ∈ order27Z → FromRoot (phase 27 1) cycle27PatternZ x :=
  expanded _ 27 _ _ (by decide +kernel)

noncomputable def Ring324MasksX : List Nat :=
  [0x4b6fbb3aeeca590c8cb82c08646072a0f000000020000000000000000000000000000000000000000,
    0x9d62eeb8bbac6a4404ae2b9a2029e8ae6200000000000000000000800000000000000000000000000,
    0x7f332bedcafb7a49f048101a4f8232c7d200000020000000000000800000000000000000000000000,
    0x5a28ec0a3b06d29f98661994fcc9f3f3a800000000000000000000000000000000000000000000000,
    0xac0cf3233ccd6022f555d56917a1785e2000000000000000000000000000000000000000000000000]

noncomputable def Ring324TableX : List (Nat × Index) :=
  [(3130553940,0,0), (3130553906,1,0), (3130553872,2,0), (3126080016,3,0), (2555654672,4,0)]

theorem Ring324RankX : Independent order27X :=
  independentRows _ (numberedDistinct (key := rowNumber 27 Ring324TableX) (i := 0) (by decide +kernel))
    (allUnits Ring324Motion Ring324StableX
      (smallRows (gs := cycle27PatternX) (by decide +kernel))
      Ring324GeneratedX
      (baseResponse (masks := Ring324MasksX) (by decide +kernel)))

noncomputable def Ring324MasksZ : List Nat :=
  [0xf2452231488b91ee711304cf738333fbe000000020000000000000000000000000000000000000000,
    0xff7d053f416ff80af0511440478efae23200000000000000000000800000000000000000000000000,
    0xcc1902c64092632fcdcc33196e6c05a28200000020000000000000800000000000000000000000000,
    0x5e2fe56bf97af0d3a98461069d4ee896ac00000000000000000000000000000000000000000000000,
    0x1069d4da753083b5bdecfb3cadee26da3600000000000000000000000000000000000000000000000]

theorem Ring324RankZ : Independent order27Z :=
  independentRows _ (numberedDistinct (key := rowNumber 27 Ring324TableX) (i := 0) (by decide +kernel))
    (allUnits Ring324Motion Ring324StableZ
      (smallRows (gs := cycle27PatternZ) (by decide +kernel))
      Ring324GeneratedZ
      (baseResponse (masks := Ring324MasksZ) (by decide +kernel)))

/-- Suppose no sum of one to four distinct syndrome columns vanishes.
    A singleton marks its row. No weight-two column joins marked rows,
    and each unmarked row has at most one edge to a marked row. Hence
    the two ends of each pair give 2*b ≤ 9*(r-a) at row weight eight. -/
theorem incidenceFive (m t a b r : Nat)
    (one : 2*m ≤ t+a) (two : 3*m ≤ t+2*a+b)
    (edges : 9*a+2*b ≤ 9*r) : 16*m ≤ 7*t+9*r := by
  have p := Nat.add_le_add (Nat.mul_le_mul_left 5 one) (Nat.mul_le_mul_left 2 two)
  rw [combine 5 2, combine 2 3, ← distribute, Nat.mul_add,
    Nat.mul_add, Nat.mul_add 2 t, combine 2 2, ← Nat.add_assoc _ _ (2*b),
    swapSums (5*t) (5*a) (2*t) (4*a), ← distribute 5 2,
    ← distribute 5 4, Nat.add_assoc] at p
  exact Nat.le_trans p (Nat.add_le_add_left edges _)

/-- The first h rows can be chosen with binary weight at most four.
    At most h probe coordinates are removed to kill their span. -/
theorem sparseRowsFive (n m t h r : Nat)
    (remain : 2*n ≤ m+h) (total : t+4*h ≤ 8*r)
    (cols : 16*m ≤ 7*t+9*r) : 32*n+12*h ≤ 65*r := by
  have p := Nat.add_le_add (Nat.mul_le_mul_left 16 remain) (Nat.le_refl (12*h))
  rw [combine, Nat.mul_add, Nat.add_assoc, ← distribute 16 12] at p
  have z := Nat.add_le_add (Nat.mul_le_mul_left 7 total) (Nat.le_refl (9*r))
  rw [Nat.mul_add, combine, combine, ← distribute] at z
  have q := Nat.add_le_add cols (Nat.le_refl (28*h))
  rw [Nat.add_assoc, Nat.add_comm (9*r), ← Nat.add_assoc] at q
  exact Nat.le_trans p (Nat.le_trans q z)

/-- The five-distance incidence inequalities imply this integer bound.
    A mixed letter uses both binary coordinates in the row budget. -/
theorem fiveRate (n k r m a b h t : Nat)
    (rows : r+k = n) (remain : 2*n ≤ m+h) (total : t+4*h ≤ 8*r)
    (one : 2*m ≤ t+a) (two : 3*m ≤ t+2*a+b)
    (edges : 9*a+2*b ≤ 9*r) : 65*k+12*h ≤ 33*n := by
  have u := sparseRowsFive n m t h r remain total (incidenceFive m t a b r one two edges)
  have p := Nat.add_le_add u (Nat.le_refl (65*k))
  have z : 65*n = 33*n + 32*n := distribute 33 32 n
  rw [← Nat.mul_add, rows, z, Nat.add_assoc, Nat.add_comm (32*n),
    Nat.add_comm (12*h)] at p
  exact cancelOffset p

/-- Write x for the number of degree-two columns touching a marked
    row. Outside the marked rows each endpoint of these x edges is
    distinct. No two such endpoints are adjacent, and they have no
    common neighbor outside the marked rows. -/
theorem endsSeven (a b x r : Nat)
    (first : 2*b+8*a ≤ 8*r+x)
    (second : 2*b+9*a+7*x ≤ 9*r) : 16*b+65*a ≤ 65*r := by
  have p := Nat.add_le_add (Nat.mul_le_mul_left 7 first) second
  rw [Nat.mul_add, combine 7 2, combine 7 8, ← Nat.add_assoc _ _ (7*x),
    swapSums (14*b) (56*a) (2*b) (9*a), ← distribute 14 2, ← distribute 56 9,
    Nat.mul_add, combine 7 8, Nat.add_assoc (56*r), Nat.add_comm (7*x),
    ← Nat.add_assoc, ← distribute 56 9] at p
  exact cancelOffset p

theorem incidenceSeven (m t a b r : Nat)
    (one : 2*m ≤ t+a) (two : 3*m ≤ t+2*a+b)
    (edges : 16*b+65*a ≤ 65*r) : 114*m ≤ 49*t+65*r := by
  have p := Nat.add_le_add (Nat.mul_le_mul_left 33 one) (Nat.mul_le_mul_left 16 two)
  rw [combine 33 2, combine 16 3, ← distribute, Nat.mul_add, Nat.mul_add,
    Nat.mul_add 16 t, combine 16 2, ← Nat.add_assoc _ _ (16*b),
    swapSums (33*t) (33*a) (16*t) (32*a), ← distribute 33 16,
    ← distribute 33 32, Nat.add_assoc, Nat.add_comm (65*a)] at p
  exact Nat.le_trans p (Nat.add_le_add_left edges _)

/-- Arithmetic part of the distance-seven bound for binary generator
    weight at most eight. Each mixed letter is counted twice. -/
theorem sevenRate (n k r m a b h t x : Nat)
    (rows : r+k = n) (remain : 2*n ≤ m+h) (total : t+3*h ≤ 8*r)
    (one : 2*m ≤ t+a) (two : 3*m ≤ t+2*a+b)
    (first : 2*b+8*a ≤ 8*r+x) (second : 2*b+9*a+7*x ≤ 9*r) :
    457*k+33*h ≤ 229*n := by
  have cols := incidenceSeven m t a b r one two (endsSeven a b x r first second)
  have p := Nat.add_le_add (Nat.mul_le_mul_left 114 remain) (Nat.le_refl (33*h))
  rw [combine, Nat.mul_add, Nat.add_assoc, ← distribute 114 33] at p
  have z := Nat.add_le_add (Nat.mul_le_mul_left 49 total) (Nat.le_refl (65*r))
  rw [Nat.mul_add, combine, combine, ← distribute] at z
  have q := Nat.add_le_add cols (Nat.le_refl (147*h))
  rw [Nat.add_assoc, Nat.add_comm (65*r), ← Nat.add_assoc] at q
  have u := Nat.add_le_add (Nat.le_trans p (Nat.le_trans q z)) (Nat.le_refl (457*k))
  have g : 457*n = 229*n + 228*n := distribute 229 228 n
  rw [← Nat.mul_add, rows, g, Nat.add_assoc, Nat.add_comm (228*n),
    Nat.add_comm (33*h)] at u
  exact cancelOffset u

/-- Check the binary expansion against a support list, consuming the
    next listed coordinate exactly when its bit is set. -/
noncomputable def consumeBit (a : Nat) (i : Nat) (xs : Support) : Nat → Bool
  | 0 =>
    match xs with
    | [] => true
    | _ :: _ => false
  | k+1 =>
    if maskBit a i then
      match xs with
      | [] => false
      | x :: ys => Nat.beq i x && consumeBit a (i+1) ys k
    else consumeBit a (i+1) xs k

theorem differentSites {x y : Nat} (h : x ≠ y) : Nat.beq x y = false := by
  cases t : Nat.beq x y with
  | false => rfl
  | true => exact False.elim (h (Nat.eq_of_beq_eq_true t))

theorem consumeSound {a i : Nat} {xs : Support} {k : Nat}
    (h : consumeBit a i xs k = true) :
    (∀ q, q < i → vector xs q = false) ∧
    ∀ q, i ≤ q → q < i+k → vector xs q = maskBit a q := by
  induction k generalizing i xs with
  | zero =>
    cases xs with
    | nil => exact ⟨fun _ _ => rfl, fun _ l r => False.elim (Nat.not_lt_of_ge l r)⟩
    | cons => cases h
  | succ k ih =>
    rw [consumeBit.eq_def] at h
    cases t : maskBit a i with
    | false =>
      rw [t] at h
      have u := ih h
      constructor
      · exact fun q l => u.1 q (Nat.lt_succ_of_lt l)
      · intro q l r
        cases Nat.eq_or_lt_of_le l with
        | inl e =>
          subst q
          exact (u.1 _ (Nat.lt_succ_self _)).trans t.symm
        | inr e =>
          rw [Nat.add_succ, ← Nat.succ_add] at r
          exact u.2 q e r
    | true =>
      rw [t] at h
      cases xs with
      | nil => cases h
      | cons x ys =>
        have hx := Nat.eq_of_beq_eq_true (both h).1
        subst x
        have u := ih (both h).2
        constructor
        · intro q l
          change (Nat.beq q i ^^ vector ys q) = false
          rw [differentSites (Nat.ne_of_lt l), u.1 q (Nat.lt_succ_of_lt l)]
          rfl
        · intro q l r
          change (Nat.beq q i ^^ vector ys q) = _
          cases Nat.eq_or_lt_of_le l with
          | inl e =>
            subst q
            rw [sameBit, u.1 _ (Nat.lt_succ_self _), t]
            rfl
          | inr e =>
            rw [Nat.add_succ, ← Nat.succ_add] at r
            rw [differentSites (Nat.ne_of_lt e).symm, Bool.false_xor]
            exact u.2 q e r

theorem sameReading {n a : Nat} {xs r : Support}
    (h : consumeBit a 0 xs n = true) (dom : Inside n r) :
    parity (vector xs) r = parity (maskBit a) r := by
  induction r with
  | nil => rfl
  | cons q r ih =>
    have lt := dom q (.head _)
    have small : q < 0+n := by rw [Nat.zero_add]; exact lt
    change (vector xs q ^^ parity (vector xs) r) = (maskBit a q ^^ parity (maskBit a) r)
    rw [(consumeSound h).2 q (Nat.zero_le _) small, ih (fun x hx => dom _ (.tail _ hx))]

theorem clearByBits {n : Nat} {gs : Rows} {xs : Support} (a : Nat)
    (dom : ∀ r, r ∈ gs → Inside n r) (same : consumeBit a 0 xs n = true)
    (ok : clearRows (maskBit a) gs = true) : clearRows (vector xs) gs = true := by
  induction gs with
  | nil => rfl
  | cons r rs ih =>
    have e := sameReading same (dom r (.head _))
    have step := ih (fun x hx => dom _ (.tail _ hx)) (both ok).2
    change ((!parity (vector xs) r) && _) = true
    rw [e, (both ok).1, step]
    rfl

noncomputable def checkSeeds (n : Nat) (gs : Rows) : Rows → List Nat → Bool
  | [], _ => true
  | r :: rs, ms =>
    match ms with
    | [] => false
    | a :: as =>
      (consumeBit a 0 r n && clearRows (maskBit a) gs) && checkSeeds n gs rs as

theorem seedSound {n : Nat} {rs gs : Rows} (ms : List Nat)
    (dom : ∀ r, r ∈ gs → Inside n r)
    (h : checkSeeds n gs rs ms = true) : OrbitOrthogonal rs gs := by
  intro r hr
  induction hr generalizing ms with
  | head rs =>
    cases ms with
    | nil => cases h
    | cons a as =>
      have u := both (both h).1
      exact clearSound _ _ (clearByBits a dom u.1 u.2)
  | tail x _ ih =>
    cases ms with
    | nil => cases h
    | cons a as => exact ih as (both h).2

theorem rangePresent {i p : Nat} (h : i < p) : i ∈ List.range p := by
  have aux (n : Nat) (xs : Support) (b : i < n ∨ i ∈ xs) :
      i ∈ List.range.loop n xs := by
    induction n generalizing xs with
    | zero =>
      cases b with
      | inl a => cases a
      | inr a => exact a
    | succ n ih =>
      apply ih (n :: xs)
      cases b with
      | inr a => exact .inr (.tail _ a)
      | inl a =>
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with
        | inr t => exact .inl t
        | inl t => subst i; exact .inr (.head _)
  exact aux p [] (.inl h)

theorem rowInMap (f : Nat → Support) {xs : Support} {i : Nat} (h : i ∈ xs) :
    f i ∈ xs.map f := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem rowOnLeft {u : Support} {xs : Rows} (ys : Rows) (h : u ∈ xs) : u ∈ xs ++ ys := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem rowOnRight {u : Support} (xs : Rows) {ys : Rows} (h : u ∈ ys) : u ∈ xs ++ ys := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => exact .tail _ ih

theorem shiftPresent {u : Support} {seeds : Rows} {r p : Nat}
    (hu : u ∈ seeds) (hr : r < p) : shifted p r u ∈ cyclic p seeds := by
  induction hu with
  | head =>
    exact rowOnLeft _ (rowInMap (fun t => shifted p t u) (rangePresent hr))
  | tail z _ ih =>
    exact rowOnRight ((List.range p).map (fun t => shifted p t z)) ih

/-- An empty output for an out-of-range location avoids additional
    side conditions on the input. All nonempty answers are actual rows. -/
noncomputable def pointed (p : Nat) (seeds : Rows) (i : Index) : Support :=
  if Nat.blt i.2 p then shifted p i.2 (pickRow seeds i.1) else []

theorem readShift {p : Nat} {seeds : Rows} {w : Support}
    (h : NullWord (cyclic p seeds) w) : Normal (pointed p seeds) w := by
  intro i
  cases hi : Nat.blt i.2 p with
  | false =>
    have r : pointed p seeds i = [] := by unfold pointed; rw [hi]; rfl
    rw [r, pairSwap]
    rfl
  | true =>
    have r : pointed p seeds i = shifted p i.2 (pickRow seeds i.1) := by
      unfold pointed; rw [hi]; rfl
    rw [r]
    cases he : pickRow seeds i.1 with
    | nil =>
      rw [pairSwap]
      rfl
    | cons x xs =>
      apply h
      apply shiftPresent _ (Nat.le_of_ble_eq_true hi)
      rw [← he]
      apply pickMember
      rw [he]
      intro bad
      cases bad

theorem cyclicBound (n p k : Nat) (f g : Motion) (roots : Rows)
    (anchors : Support) (choices : Advice)
    (perm : Exchange n f g) (stable : Respects n g (cyclic p roots))
    (cover : chainTest f anchors 0 n = true)
    (checked : every (checkAt (pointed p roots) k choices) anchors = true) :
    KernelBound n (k+2) (cyclic p roots) := by
  intro w ne dom distinct null
  cases w with
  | nil => exact False.elim (ne rfl)
  | cons q xs =>
    have turn (j : Nat) (u : Nat) (ys : Support) (d : Inside n (u :: ys))
        (a : Distinct (u :: ys)) (h : NullWord (cyclic p roots) (u :: ys)) (hit : move f j u ∈ anchors) :
        k+1 ≤ ys.length := by
      induction j generalizing u ys with
      | zero =>
        exact branchSound (pointed p roots) k u (look u ((0,0),[]) choices) ys a
          (readShift h) (holdsAt (f := checkAt (pointed p roots) k choices) checked hit)
      | succ j ih =>
        have step := ih (f u) (ys.map f) (mapInside perm d) (moveDistinct perm d a)
          (shiftNull perm stable d h) hit
        have len (zs : Support) : (zs.map f).length = zs.length := by
          induction zs with
          | nil => rfl
          | cons z zs prev => exact congrArg Nat.succ prev
        rw [len] at step
        exact step
    have d : q < 0+n := by rw [Nat.zero_add]; exact dom _ (.head _)
    obtain ⟨j, endpt⟩ := chainSound cover q (Nat.zero_le _) d
    exact Nat.succ_le_succ (turn j q xs dom distinct null endpt)

/-- Injectivity of a permutation preserves the size and distinctness
    of all supports in an orbit. Only the initial rows need a test. -/
theorem orbitWeight {n w : Nat} {f g : Motion} {gs seeds : Rows}
    (h : Exchange n f g) (base : Weight w seeds) (dom : ∀ r, r ∈ seeds → Inside n r)
    (gen : ∀ r, r ∈ gs → FromRoot f seeds r) : Weight w gs := by
  intro r hr
  have aux {x : Support} (u : FromRoot f seeds x) :
      Inside n x ∧ x.length = w ∧ Distinct x := by
    induction u with
    | start hx => exact ⟨dom _ hx, base _ hx⟩
    | @next x _ ih =>
      have len (xs : Support) : (xs.map f).length = xs.length := by
        induction xs with
        | nil => rfl
        | cons a xs t => exact congrArg Nat.succ t
      exact ⟨mapInside h ih.1, Eq.trans (len x) ih.2.1, moveDistinct h ih.1 ih.2.2⟩
  exact (aux (gen r hr)).2

/-- A presentation includes the stabilizer checks, both logical
    witnesses and bounds on every physical representative. -/
structure Presentation (n k w lo hi : Nat) (xs zs : Rows) (u v : Support) : Prop where
  commute : OrbitOrthogonal xs zs
  xWeight : Weight w xs
  zWeight : Weight w zs
  xBasis : Independent xs
  zBasis : Independent zs
  size : xs.length + zs.length + k = n
  xWord : Detector n hi xs zs u
  zWord : Detector n hi zs xs v
  bounds : DistanceRange n lo hi xs zs

theorem present {n k w lo hi : Nat} {xs zs : Rows} {u v : Support}
    (ortho : OrbitOrthogonal xs zs)
    (px : Weight w xs) (pz : Weight w zs)
    (rx : Independent xs) (rz : Independent zs) (dim : xs.length + zs.length + k = n)
    (lx : KernelBound n lo xs) (lz : KernelBound n lo zs)
    (ux : Detector n hi xs zs u) (uz : Detector n hi zs xs v) :
    Presentation n k w lo hi xs zs u v :=
  ⟨ortho, px, pz, rx, rz, dim, ux, uz, physicalDistance lx lz ux uz⟩

/-- A set smaller than the certified lower bound supports no
    logical operator. -/
theorem confined {n k w lo hi : Nat} {xs zs : Rows} {u v : Support}
    (a : Presentation n k w lo hi xs zs u v) (sites x z : Support)
    (short : sites.length < lo) (left : Covers sites x) (right : Covers sites z) :
    ¬ Logical n xs zs x z := by
  intro h
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le short (a.bounds.1 x z sites h left right))

/-- The X witness preserves the measured bit of any initial machine
    state when a Z check is read. -/
theorem wordReadings {n k w lo hi : Nat} {xs zs : Rows} {u v : Support}
    (a : Presentation n k w lo hi xs zs u v) (s : UInt64)
    (r : Support) (z : r ∈ zs) :
    active (walk machine s (incidence (vector u) r)) = active s := by
  apply (fullTurn _ _).2
  rw [incidenceLaw]
  exact a.xWord.2.2.1 _ z

theorem Matrix324UpperX :
    Detector 324 18 order27X order27Z order27WordX :=
  detectorSound _ _ _ _ _
    0xea4f9f93e7e753bfa1e87a1dfd02ea325080000000000000000000000000000000000000000000000 rfl rfl
    (clearByBits 0x1000800000000008020801000000000c042000020000204100000000800080000010200000000000
      (fun r hr => (Ring324StableZ r hr).1) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) rfl

theorem Matrix324UpperZ :
    Detector 324 18 order27Z order27X order27WordZ :=
  detectorSound _ _ _ _ _
    0x95222ec88bb4a907649725c83b2a6bae1700000000000000000000000000000000000000000000000 rfl rfl
    (clearByBits 0x4000020000001100000000000000000008100004020000000002000088008000002088004204
      (fun r hr => (Ring324StableX r hr).1) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) rfl

theorem Matrix324Orthogonal : OrbitOrthogonal order27X order27Z :=
  fullPairs Ring324Motion Ring324StableZ
    (smallRows (gs := cycle27PatternX) (by decide +kernel))
    Ring324GeneratedX (seedSound
      [0x200000040000008000001000000200000040000008000001000000000000000000000000000,
       0x1010000000004000000200040000000000040000000000000000000200000040000000000000,
       0x400020002000000080000000400000000040000000000000000000000000000000008000001,
       0x800000000004000000000000000000000000000000008000200000000000802000000000010000001,
       0x10000000008000000000000000000800000000008800000000002000800000000001]
      (fun r hr => (Ring324StableZ r hr).1) (by decide +kernel))

theorem Regular324LowerX : KernelBound 324 5 order27X :=
  cyclicBound 324 27 3 _ _ cycle27PatternX cycle27Anchors cycle27BookX
    Ring324Motion Ring324StableX Ring324Origins (by decide +kernel)

theorem Regular324WeightX : Weight 8 order27X :=
  orbitWeight Ring324Motion
    (weightSound _ cycle27PatternX (by decide +kernel))
    (smallRows (by decide +kernel)) Ring324GeneratedX

theorem Regular324LowerZ : KernelBound 324 5 order27Z :=
  cyclicBound 324 27 3 _ _ cycle27PatternZ cycle27Anchors cycle27BookZ
    Ring324Motion Ring324StableZ Ring324Origins (by decide +kernel)

theorem Regular324WeightZ : Weight 8 order27Z :=
  orbitWeight Ring324Motion
    (weightSound _ cycle27PatternZ (by decide +kernel))
    (smallRows (by decide +kernel)) Ring324GeneratedZ

/-- A cyclic presentation and two pure logical observables. -/
theorem Code324Certified :
    Presentation 324 54 8 5 18 order27X order27Z order27WordX order27WordZ :=
  present Matrix324Orthogonal Regular324WeightX Regular324WeightZ
    Ring324RankX Ring324RankZ (by decide +kernel)
    Regular324LowerX Regular324LowerZ Matrix324UpperX Matrix324UpperZ

end QldpcCongruentProof
