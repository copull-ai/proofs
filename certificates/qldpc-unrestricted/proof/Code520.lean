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

noncomputable def cycle52PatternX : Rows :=
  [[0, 52, 104, 156, 208, 260, 416, 468],
    [0, 57, 126, 162, 312, 364, 425, 489],
    [0, 56, 251, 309, 336, 380, 461, 476],
    [104, 207, 210, 307, 318, 403, 450, 501]]

noncomputable def order52X : Rows := cyclic 52 cycle52PatternX

noncomputable def cycle52PatternZ : Rows :=
  [[0, 65, 117, 205, 208, 309, 320, 364],
    [0, 59, 113, 164, 215, 260, 425, 476],
    [0, 52, 126, 178, 347, 380, 420, 472],
    [104, 195, 210, 260, 339, 391, 455, 470]]

noncomputable def order52Z : Rows := cyclic 52 cycle52PatternZ

noncomputable def order52WordX : Support :=
  [4, 31, 44, 69, 168, 195, 225, 272, 304, 310, 312, 321, 337, 339, 351, 383, 406, 411, 423, 437]

noncomputable def order52WordZ : Support :=
  [29, 43, 49, 83, 133, 147, 239, 270, 297, 309, 333, 338, 361, 371, 380, 393, 405, 407, 478, 505]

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

noncomputable def tail520At20 : List Nat :=
  [1806259950470506647967360, 855556534363860486672640, 43289798815490434910080,
   13738153402078657792000, 898335773932866472960, 217067601713210460160,
   15873127613270748160, 3102488113921884160, 233629492763157460,
   37962281020396360, 2770090925361980, 375907128967040,
   25126963553120, 2793680420960, 160145036480,
   13727885600, 610326860, 33158840,
   923780]

theorem exclude520At20 :
    Excluded 520 20 442 72294127516091843463961600 tail520At20 :=
  exclude _ _ _ _ _ rfl (by decide +kernel) (by decide +kernel)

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

noncomputable def cycle52Anchors : Support := [0, 52, 104, 156, 208, 260, 312, 364, 416, 468]

noncomputable def cycle52BookX : Advice :=
  [(0, (0,0),
       [(52, [(1,0), (1,47), (2,0)]),
        (104, [(1,0), (1,30), (2,0)]),
        (156, [(1,0), (1,46), (2,0)]),
        (208, [(1,0), (2,0), (2,9)]),
        (260, [(1,0), (2,0), (2,3)]),
        (416, [(1,0), (1,43), (2,0)]),
        (468, [(1,0), (1,31), (2,0)])]),
    (52, (1,47),
       [(47, [(0,0), (0,47), (2,47)]),
        (121, [(0,0), (0,17), (2,48)]),
        (157, [(0,0), (0,1), (2,48)]),
        (359, [(0,0), (2,23), (2,48)]),
        (411, [(0,0), (2,31), (2,48)]),
        (420, [(0,0), (0,4), (2,11)]),
        (484, [(0,0), (0,16), (2,8)])]),
    (104, (0,0),
       [(0, [(1,0), (1,30), (2,0)]),
        (52, [(1,30), (1,47), (2,48)]),
        (156, [(1,30), (1,46), (3,0)]),
        (208, [(1,30), (2,9), (3,0)]),
        (260, [(1,30), (2,3), (3,0)]),
        (416, [(1,30), (1,43), (2,7)]),
        (468, [(1,30), (1,31), (2,44)])]),
    (156, (0,0),
       [(0, [(1,0), (1,46), (2,0)]),
        (52, [(1,46), (1,47), (2,48)]),
        (104, [(1,30), (1,46), (3,0)]),
        (208, [(1,46), (2,9), (3,1)]),
        (260, [(1,46), (2,3), (3,1)]),
        (416, [(1,43), (1,46), (3,1)]),
        (468, [(1,31), (1,46), (2,44)])]),
    (208, (2,9),
       [(9, [(0,0), (0,9), (1,9)]),
        (65, [(0,0), (0,13), (1,8)]),
        (266, [(0,0), (0,6), (3,11)]),
        (345, [(0,0), (1,33), (3,27)]),
        (389, [(0,0), (1,25), (3,38)]),
        (418, [(0,0), (0,2), (1,45)]),
        (485, [(0,0), (0,17), (1,48)])]),
    (260, (0,0),
       [(0, [(1,0), (2,0), (2,3)]),
        (52, [(1,47), (2,3), (2,48)]),
        (104, [(1,30), (2,3), (3,0)]),
        (156, [(1,46), (2,3), (3,1)]),
        (208, [(2,3), (2,9), (3,5)]),
        (416, [(1,43), (2,3), (2,7)]),
        (468, [(1,31), (2,3), (2,44)])]),
    (312, (1,0),
       [(0, [(0,0), (2,0), (2,28)]),
        (57, [(0,5), (2,1), (2,28)]),
        (126, [(0,22), (2,28), (3,22)]),
        (162, [(0,6), (2,28), (3,7)]),
        (364, [(2,28), (2,36), (3,13)]),
        (425, [(0,9), (2,16), (2,28)]),
        (489, [(0,21), (2,13), (3,40)])]),
    (364, (1,0),
       [(0, [(0,0), (2,0), (2,36)]),
        (57, [(0,5), (2,1), (2,36)]),
        (126, [(0,22), (2,36), (3,13)]),
        (162, [(0,6), (2,36), (3,7)]),
        (312, [(2,28), (2,36), (3,13)]),
        (425, [(0,9), (2,16), (2,36)]),
        (489, [(0,21), (2,13), (2,36)])]),
    (416, (0,0),
       [(0, [(1,0), (1,43), (2,0)]),
        (52, [(1,43), (1,47), (2,7)]),
        (104, [(1,30), (1,43), (2,7)]),
        (156, [(1,43), (1,46), (3,1)]),
        (208, [(1,43), (2,7), (2,9)]),
        (260, [(1,43), (2,3), (2,7)]),
        (468, [(1,31), (1,43), (3,18)])]),
    (468, (0,0),
       [(0, [(1,0), (1,31), (2,0)]),
        (52, [(1,31), (1,47), (2,44)]),
        (104, [(1,30), (1,31), (2,44)]),
        (156, [(1,31), (1,46), (2,44)]),
        (208, [(1,31), (2,9), (2,44)]),
        (260, [(1,31), (2,3), (2,44)]),
        (416, [(1,31), (1,43), (3,18)])])]

noncomputable def cycle52BookZ : Advice :=
  [(0, (0,0),
       [(65, [(1,0), (1,6), (2,0)]),
        (117, [(1,0), (1,4), (2,0)]),
        (205, [(1,0), (1,41), (2,0)]),
        (208, [(1,0), (1,45), (3,50)]),
        (309, [(1,0), (1,49), (2,0)]),
        (320, [(1,0), (2,0), (2,25)]),
        (364, [(1,0), (2,0), (2,36)])]),
    (52, (0,39),
       [(39, [(1,39), (1,45), (2,0)]),
        (104, [(1,43), (1,45), (2,0)]),
        (192, [(1,28), (1,45), (2,0)]),
        (247, [(1,32), (1,45), (2,0)]),
        (296, [(1,36), (1,45), (2,0)]),
        (359, [(1,45), (2,0), (2,12)]),
        (403, [(1,45), (2,0), (2,23)])]),
    (104, (0,39),
       [(39, [(1,39), (1,43), (2,30)]),
        (52, [(1,43), (1,45), (2,0)]),
        (192, [(1,28), (1,43), (2,14)]),
        (247, [(1,32), (1,43), (2,30)]),
        (296, [(1,36), (1,43), (2,30)]),
        (359, [(1,43), (2,12), (2,30)]),
        (403, [(1,43), (2,23), (2,30)])]),
    (156, (0,3),
       [(3, [(1,3), (1,44), (2,3)]),
        (68, [(1,9), (1,44), (2,16)]),
        (120, [(1,7), (1,44), (2,30)]),
        (211, [(1,44), (1,48), (2,30)]),
        (260, [(1,0), (1,44), (2,30)]),
        (323, [(1,44), (2,28), (2,30)]),
        (367, [(1,44), (2,30), (2,39)])]),
    (208, (3,50),
       [(154, [(0,0), (0,37), (1,45)]),
        (193, [(0,0), (0,40), (1,29)]),
        (310, [(0,0), (0,1), (1,45)]),
        (337, [(0,0), (0,17), (1,45)]),
        (389, [(0,0), (0,25), (1,45)]),
        (453, [(0,0), (1,28), (1,45)]),
        (468, [(0,0), (1,44), (1,45)])]),
    (260, (1,0),
       [(0, [(0,0), (0,3), (2,0)]),
        (59, [(0,3), (0,46), (2,7)]),
        (113, [(0,3), (0,48), (3,0)]),
        (164, [(0,3), (0,11), (2,38)]),
        (215, [(0,3), (0,7), (3,0)]),
        (425, [(0,3), (2,5), (3,0)]),
        (476, [(0,3), (2,4), (3,0)])]),
    (312, (0,44),
       [(44, [(1,44), (2,17), (2,44)]),
        (57, [(1,50), (2,5), (2,17)]),
        (109, [(1,48), (2,17), (2,35)]),
        (197, [(1,33), (2,17), (2,19)]),
        (252, [(1,37), (2,17), (3,25)]),
        (301, [(1,41), (2,17), (3,25)]),
        (408, [(2,17), (2,28), (3,17)])]),
    (364, (2,36),
       [(36, [(0,0), (0,36), (1,36)]),
        (88, [(0,0), (0,23), (1,29)]),
        (110, [(0,0), (0,45), (3,6)]),
        (162, [(0,0), (0,9), (1,50)]),
        (331, [(0,0), (0,11), (3,25)]),
        (456, [(0,0), (1,31), (3,1)]),
        (508, [(0,0), (1,32), (3,25)])]),
    (416, (1,43),
       [(43, [(0,43), (2,43), (2,48)]),
        (102, [(0,37), (2,48), (2,50)]),
        (104, [(0,39), (2,30), (2,48)]),
        (207, [(0,2), (2,29), (2,48)]),
        (258, [(0,50), (2,48), (3,13)]),
        (303, [(0,46), (2,48), (3,13)]),
        (519, [(2,47), (2,48), (3,13)])]),
    (468, (1,44),
       [(44, [(0,44), (2,44), (2,48)]),
        (103, [(0,38), (2,48), (2,51)]),
        (105, [(0,40), (2,31), (2,48)]),
        (156, [(0,3), (2,30), (2,48)]),
        (259, [(0,51), (2,48), (3,49)]),
        (304, [(0,47), (2,48), (3,44)]),
        (417, [(2,48), (2,49), (3,14)])])]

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

theorem Ring520Motion : Exchange 520 (phase 52 1) (previous 52) := motionSound _ _ _ (by decide +kernel)

theorem Ring520Origins : chainTest (phase 52 1) cycle52Anchors 0 520 = true := by decide +kernel

theorem Ring520StableX : Respects 520 (previous 52) order52X :=
  cyclicSound _ _ _ (by decide +kernel)

theorem Ring520GeneratedX :
    ∀ x, x ∈ order52X → FromRoot (phase 52 1) cycle52PatternX x :=
  expanded _ 52 _ _ (by decide +kernel)

theorem Ring520StableZ : Respects 520 (previous 52) order52Z :=
  cyclicSound _ _ _ (by decide +kernel)

theorem Ring520GeneratedZ :
    ∀ x, x ∈ order52Z → FromRoot (phase 52 1) cycle52PatternZ x :=
  expanded _ 52 _ _ (by decide +kernel)

noncomputable def Ring520MasksX : List Nat :=
  [0x7848f8e1674977848f8e167496cc7fa2e9dcdbe34e73d57ebaf4000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xc391b73655a3e4391b73655a3e822a3da49cebfb7da03638a788800000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xe51074dae21fe651074dae21fec54ca4caff7c54971dbd811ab8000000000000000000000000008000000000000000000000000000000000000000000000000000,
    0xfcb16580e01b2fcb16580e01b205bb45fd14fb4aec88aaa5fa74800000000000000000000000008000000000000000000000000000000000000000000000000000]

noncomputable def Ring520TableX : List (Nat × Index) :=
  [(2555654672,0,0), (2557882896,1,0), (2557891600,2,0), (2557891634,3,0)]

theorem Ring520RankX : Independent order52X :=
  independentRows _ (numberedDistinct (key := rowNumber 52 Ring520TableX) (i := 0) (by decide +kernel))
    (allUnits Ring520Motion Ring520StableX
      (smallRows (gs := cycle52PatternX) (by decide +kernel))
      Ring520GeneratedX
      (baseResponse (masks := Ring520MasksX) (by decide +kernel)))

noncomputable def Ring520MasksZ : List Nat :=
  [0xe5dcca206d6a1cbb99440dad8270e81679ec13ee81679ec13870600000000000000000000000008000000000000000000000000000000000000000000000000000,
    0x88af10e69ec9b115e21cd3dad690f0a422c9c0cf0a422c9c0f10f00000000000000000000000008000000000000000000000000000000000000000000000000000,
    0xc719cbaac77178e3397558efee208be5e455c398be5e455c3a20e00000000000000000000000008000000000000000000000000000000000000000000000000000,
    0x5699e7245c8d2ad33ce48b9124603ac900d6e173ac900d6e1560400000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def Ring520TableZ : List (Nat × Index) :=
  [(1985229328,0,0), (2555654672,1,0), (2557882896,2,0), (2557891634,3,0)]

theorem Ring520RankZ : Independent order52Z :=
  independentRows _ (numberedDistinct (key := rowNumber 52 Ring520TableZ) (i := 0) (by decide +kernel))
    (allUnits Ring520Motion Ring520StableZ
      (smallRows (gs := cycle52PatternZ) (by decide +kernel))
      Ring520GeneratedZ
      (baseResponse (masks := Ring520MasksZ) (by decide +kernel)))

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

theorem Matrix520UpperX :
    Detector 520 20 order52X order52Z order52WordX :=
  detectorSound _ _ _ _ _
    0x6b4dbca8707e4ab4dbca8707e485cb36e62634b4fa1b3621fe9cc00000000000000000000000000000000000000000000000000000000000000000000000000000 rfl rfl
    (clearByBits 0x2000800840000080000000800a000201410000000100000000000200000008000001000000000000000000000000200000100080000010
      (fun r hr => (Ring520StableZ r hr).1) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) rfl

theorem Matrix520UpperZ :
    Detector 520 20 order52Z order52X order52WordZ :=
  detectorSound _ _ _ _ _
    0x2222222222222444444444444422222222222222222222222222000000000000000000000000000000000000000000000000000000000000000000000000000000 rfl rfl
    (clearByBits 0x2000000400000000000000000a00200100802000004200000200200000040000000800000000000000000000008002000000000000800000002080020000000
      (fun r hr => (Ring520StableX r hr).1) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) rfl

theorem Matrix520Orthogonal : OrbitOrthogonal order52X order52Z :=
  fullPairs Ring520Motion Ring520StableZ
    (smallRows (gs := cycle52PatternX) (by decide +kernel))
    Ring520GeneratedX (seedSound
      [0x1000000000000100000000000000000000000000000000000000100000000000010000000000001000000000000100000000000010000000000001,
       0x200000000000000020000000000000010000000000001000000000000000000000000000000000000040000000040000000000000000200000000000001,
       0x100020000000000000000000100000000001000000200000000000000800000000000000000000000000000000000000000000000100000000000001,
       0x200000000000040000000000080000000000000000000040080000000000000000000000048000000000000000000000000100000000000000000000000000]
      (fun r hr => (Ring520StableZ r hr).1) (by decide +kernel))

theorem Regular520LowerX : KernelBound 520 5 order52X :=
  cyclicBound 520 52 3 _ _ cycle52PatternX cycle52Anchors cycle52BookX
    Ring520Motion Ring520StableX Ring520Origins (by decide +kernel)

theorem Regular520WeightX : Weight 8 order52X :=
  orbitWeight Ring520Motion
    (weightSound _ cycle52PatternX (by decide +kernel))
    (smallRows (by decide +kernel)) Ring520GeneratedX

theorem Regular520LowerZ : KernelBound 520 5 order52Z :=
  cyclicBound 520 52 3 _ _ cycle52PatternZ cycle52Anchors cycle52BookZ
    Ring520Motion Ring520StableZ Ring520Origins (by decide +kernel)

theorem Regular520WeightZ : Weight 8 order52Z :=
  orbitWeight Ring520Motion
    (weightSound _ cycle52PatternZ (by decide +kernel))
    (smallRows (by decide +kernel)) Ring520GeneratedZ

/-- A cyclic presentation and two pure logical observables. -/
theorem Code520Certified :
    Presentation 520 104 8 5 20 order52X order52Z order52WordX order52WordZ :=
  present Matrix520Orthogonal Regular520WeightX Regular520WeightZ
    Ring520RankX Ring520RankZ (by decide +kernel)
    Regular520LowerX Regular520LowerZ Matrix520UpperX Matrix520UpperZ

end QldpcCongruentProof
