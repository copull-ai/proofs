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

noncomputable def tail576At24 : List Nat :=
  [144307623607657198570457137116, 69463451479295628987697854216, 3868315256227521662320206276,
   1263253277304581152205151792, 92348878194953532399613212, 23299347835632030258449592,
   1943279748778839438023172, 404096641799312528701632, 35627481605083040180064,
   6317806303434331041984, 559328073449042385504, 85936733261710088064,
   7336131697401490464, 979016272652528448, 77600739220194528,
   8899921361081088, 627990741128088, 60126355428048,
   3567962287656, 266548085856, 12100275096,
   577043376, 16224936]

theorem exclude576At24 :
    Excluded 576 24 482 5308555500464605499780847657216 tail576At24 :=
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

noncomputable def cycle48Anchors : Support := [0, 48, 96, 144, 192, 240, 288, 336, 384, 432, 480, 528]

noncomputable def cycle48PatternX : Rows :=
  [[192, 240, 288, 336, 384, 432, 480, 528],
    [96, 144, 288, 366, 413, 458, 520, 535],
    [0, 48, 288, 347, 417, 472, 494, 538],
    [0, 85, 128, 146, 211, 244, 500, 533],
    [0, 67, 127, 184, 236, 248, 412, 448]]

noncomputable def cycle48BookX : Advice :=
  [(0, (2,0),
       [(48, [(3,0), (3,11), (4,0), (4,29)]),
        (288, [(0,0), (1,0), (3,0), (4,0)]),
        (347, [(0,11), (1,29), (3,0), (4,0)]),
        (417, [(0,33), (1,4), (3,0), (4,0)]),
        (472, [(0,40), (1,14), (3,0), (4,0)]),
        (494, [(0,14), (1,22), (3,0), (3,42)]),
        (538, [(0,10), (1,3), (3,0), (3,5)])]),
    (48, (2,0),
       [(0, [(3,0), (3,11), (4,0), (4,29)]),
        (288, [(0,0), (1,0), (3,11), (4,29)]),
        (347, [(0,11), (1,29), (3,11), (4,29)]),
        (417, [(0,33), (1,4), (3,11), (4,5)]),
        (472, [(0,40), (1,14), (3,11), (4,24)]),
        (494, [(0,14), (1,22), (3,11), (3,42)]),
        (538, [(0,10), (1,3), (3,5), (3,11)])]),
    (96, (1,0),
       [(144, [(3,16), (3,46), (4,8), (4,17)]),
        (288, [(0,0), (2,0), (3,16), (4,17)]),
        (366, [(0,30), (2,19), (3,16), (4,17)]),
        (413, [(0,29), (2,44), (3,16), (4,1)]),
        (458, [(0,26), (2,34), (3,16), (4,10)]),
        (520, [(0,40), (2,26), (3,16), (3,20)]),
        (535, [(0,7), (2,45), (3,2), (3,16)])]),
    (144, (1,0),
       [(96, [(3,16), (3,46), (4,8), (4,17)]),
        (288, [(0,0), (2,0), (3,46), (4,8)]),
        (366, [(0,30), (2,19), (3,46), (4,8)]),
        (413, [(0,29), (2,44), (3,46), (4,1)]),
        (458, [(0,26), (2,34), (3,46), (4,8)]),
        (520, [(0,40), (2,26), (3,20), (3,46)]),
        (535, [(0,7), (2,45), (3,2), (3,46)])]),
    (192, (0,0),
       [(240, [(3,29), (3,44), (4,4), (4,40)]),
        (288, [(1,0), (2,0), (3,29), (4,4)]),
        (336, [(1,18), (2,37), (3,29), (4,4)]),
        (384, [(1,19), (2,15), (3,29), (4,4)]),
        (432, [(1,22), (2,8), (3,29), (4,4)]),
        (480, [(1,8), (2,34), (3,28), (3,29)]),
        (528, [(1,41), (2,38), (3,29), (3,43)])]),
    (240, (0,0),
       [(192, [(3,29), (3,44), (4,4), (4,40)]),
        (288, [(1,0), (2,0), (3,44), (4,40)]),
        (336, [(1,18), (2,37), (3,44), (4,40)]),
        (384, [(1,19), (2,15), (3,44), (4,20)]),
        (432, [(1,22), (2,8), (3,44), (4,32)]),
        (480, [(1,8), (2,34), (3,28), (3,44)]),
        (528, [(1,41), (2,38), (3,43), (3,44)])]),
    (288, (0,0),
       [(192, [(1,0), (2,0), (3,29), (4,4)]),
        (240, [(1,0), (2,0), (3,44), (4,40)]),
        (336, [(1,0), (1,18), (2,0), (2,37)]),
        (384, [(1,0), (1,19), (2,0), (2,15)]),
        (432, [(1,0), (1,22), (2,8), (4,32)]),
        (480, [(1,0), (1,8), (2,0), (3,28)]),
        (528, [(1,0), (1,41), (2,0), (2,38)])]),
    (336, (0,0),
       [(192, [(1,18), (2,37), (3,29), (4,4)]),
        (240, [(1,18), (2,37), (3,44), (4,40)]),
        (288, [(1,0), (1,18), (2,0), (2,37)]),
        (384, [(1,18), (1,19), (2,37), (4,20)]),
        (432, [(1,18), (1,22), (2,8), (2,37)]),
        (480, [(1,8), (1,18), (2,34), (2,37)]),
        (528, [(1,18), (1,41), (2,38), (3,43)])]),
    (384, (0,0),
       [(192, [(1,19), (2,15), (3,29), (4,4)]),
        (240, [(1,19), (2,15), (3,44), (4,20)]),
        (288, [(1,0), (1,19), (2,0), (2,15)]),
        (336, [(1,18), (1,19), (2,37), (4,20)]),
        (432, [(1,19), (1,22), (2,8), (2,15)]),
        (480, [(1,8), (1,19), (2,15), (2,34)]),
        (528, [(1,19), (1,41), (2,15), (3,43)])]),
    (432, (4,32),
       [(32, [(0,0), (1,22), (2,8), (2,32)]),
        (51, [(0,0), (1,22), (2,3), (2,8)]),
        (111, [(0,0), (1,15), (1,22), (2,8)]),
        (168, [(0,0), (1,22), (1,24), (2,8)]),
        (220, [(0,0), (0,28), (1,22), (2,8)]),
        (280, [(0,0), (0,40), (1,22), (2,8)]),
        (396, [(0,0), (0,12), (1,22), (1,31)])]),
    (480, (3,28),
       [(28, [(0,0), (1,8), (2,28), (2,34)]),
        (65, [(0,0), (1,8), (2,17), (2,34)]),
        (108, [(0,0), (1,8), (1,12), (2,34)]),
        (174, [(0,0), (1,8), (1,30), (2,34)]),
        (239, [(0,0), (0,47), (1,8), (2,34)]),
        (272, [(0,0), (0,32), (1,8), (2,34)]),
        (561, [(0,0), (0,33), (1,8), (1,26)])]),
    (528, (0,0),
       [(192, [(1,41), (2,38), (3,29), (3,43)]),
        (240, [(1,41), (2,38), (3,43), (3,44)]),
        (288, [(1,0), (1,41), (2,0), (2,38)]),
        (336, [(1,18), (1,41), (2,38), (3,43)]),
        (384, [(1,19), (1,41), (2,15), (3,43)]),
        (432, [(1,22), (1,41), (2,8), (2,38)]),
        (480, [(1,8), (1,41), (2,34), (2,38)])])]

noncomputable def cycle48PatternZ : Rows :=
  [[192, 240, 327, 375, 404, 452, 481, 529],
    [96, 144, 291, 369, 420, 465, 516, 531],
    [0, 48, 297, 356, 393, 448, 500, 544],
    [0, 85, 118, 184, 206, 287, 494, 575],
    [0, 67, 110, 167, 232, 244, 388, 472]]

noncomputable def cycle48BookZ : Advice :=
  [(0, (2,0),
       [(48, [(3,0), (3,11), (4,0), (4,29)]),
        (297, [(0,18), (1,6), (3,0), (4,0)]),
        (356, [(0,29), (1,35), (3,0), (4,0)]),
        (393, [(0,37), (1,21), (3,0), (4,0)]),
        (448, [(0,44), (1,31), (3,0), (4,0)]),
        (500, [(0,19), (1,32), (3,0), (3,6)]),
        (544, [(0,15), (1,13), (3,0), (3,17)])]),
    (48, (2,0),
       [(0, [(3,0), (3,11), (4,0), (4,29)]),
        (297, [(0,18), (1,6), (3,11), (4,29)]),
        (356, [(0,29), (1,35), (3,11), (4,29)]),
        (393, [(0,37), (1,21), (3,11), (4,5)]),
        (448, [(0,44), (1,31), (3,11), (4,24)]),
        (500, [(0,19), (1,32), (3,6), (3,11)]),
        (544, [(0,15), (1,13), (3,11), (3,17)])]),
    (96, (1,0),
       [(144, [(3,8), (3,26), (4,25), (4,34)]),
        (291, [(0,12), (2,42), (3,26), (4,34)]),
        (369, [(0,42), (2,13), (3,26), (4,34)]),
        (420, [(0,16), (2,27), (3,26), (4,32)]),
        (465, [(0,13), (2,17), (3,26), (4,34)]),
        (516, [(0,35), (2,16), (3,22), (3,26)]),
        (531, [(0,2), (2,35), (3,4), (3,26)])]),
    (144, (1,0),
       [(96, [(3,8), (3,26), (4,25), (4,34)]),
        (291, [(0,12), (2,42), (3,8), (4,25)]),
        (369, [(0,42), (2,13), (3,8), (4,25)]),
        (420, [(0,16), (2,27), (3,8), (4,25)]),
        (465, [(0,13), (2,17), (3,8), (4,25)]),
        (516, [(0,35), (2,16), (3,8), (3,22)]),
        (531, [(0,2), (2,35), (3,4), (3,8)])]),
    (192, (0,0),
       [(240, [(3,1), (3,34), (4,8), (4,44)]),
        (327, [(1,36), (2,30), (3,34), (4,8)]),
        (375, [(1,6), (2,19), (3,34), (4,8)]),
        (404, [(1,32), (2,11), (3,34), (4,8)]),
        (452, [(1,35), (2,4), (3,34), (4,8)]),
        (481, [(1,13), (2,29), (3,34), (3,35)]),
        (529, [(1,46), (2,33), (3,2), (3,34)])]),
    (240, (0,0),
       [(192, [(3,1), (3,34), (4,8), (4,44)]),
        (327, [(1,36), (2,30), (3,1), (4,44)]),
        (375, [(1,6), (2,19), (3,1), (4,44)]),
        (404, [(1,32), (2,11), (3,1), (4,16)]),
        (452, [(1,35), (2,4), (3,1), (4,28)]),
        (481, [(1,13), (2,29), (3,1), (3,35)]),
        (529, [(1,46), (2,33), (3,1), (3,2)])]),
    (288, (0,9),
       [(201, [(1,45), (2,39), (3,43), (4,17)]),
        (249, [(1,45), (2,39), (3,10), (4,5)]),
        (336, [(1,15), (1,45), (2,28), (2,39)]),
        (413, [(1,41), (1,45), (2,20), (2,39)]),
        (461, [(1,44), (1,45), (2,39), (4,37)]),
        (490, [(1,22), (1,45), (2,38), (3,44)]),
        (538, [(1,7), (1,45), (2,39), (2,42)])]),
    (336, (0,9),
       [(201, [(1,15), (2,28), (3,43), (4,17)]),
        (249, [(1,15), (2,28), (3,10), (4,5)]),
        (288, [(1,15), (1,45), (2,28), (2,39)]),
        (413, [(1,15), (1,41), (2,20), (4,25)]),
        (461, [(1,15), (1,44), (2,13), (2,28)]),
        (490, [(1,15), (1,22), (2,28), (2,38)]),
        (538, [(1,7), (1,15), (2,28), (3,11)])]),
    (384, (4,44),
       [(44, [(0,28), (1,12), (2,39), (2,44)]),
        (63, [(0,28), (1,12), (2,15), (2,39)]),
        (106, [(0,28), (1,10), (1,12), (2,39)]),
        (163, [(0,28), (1,12), (1,19), (2,39)]),
        (228, [(0,28), (0,36), (1,12), (2,39)]),
        (240, [(0,0), (0,28), (1,12), (2,39)]),
        (468, [(0,16), (0,28), (1,3), (1,12)])]),
    (432, (0,28),
       [(220, [(1,15), (2,32), (3,14), (4,8)]),
        (268, [(1,15), (2,32), (3,29), (4,8)]),
        (307, [(1,15), (1,16), (2,10), (4,8)]),
        (355, [(1,15), (1,34), (2,32), (2,47)]),
        (384, [(1,12), (1,15), (2,32), (2,39)]),
        (509, [(1,15), (1,41), (2,32), (3,15)]),
        (557, [(1,15), (1,26), (2,13), (2,32)])]),
    (480, (0,47),
       [(239, [(1,12), (2,28), (3,33), (3,34)]),
        (287, [(1,12), (2,28), (3,0), (3,34)]),
        (326, [(1,12), (1,35), (2,28), (3,34)]),
        (374, [(1,5), (1,12), (2,18), (2,28)]),
        (403, [(1,12), (1,31), (2,10), (2,28)]),
        (451, [(1,12), (1,34), (2,3), (3,34)]),
        (528, [(1,12), (1,45), (2,28), (2,32)])]),
    (528, (3,1),
       [(1, [(0,47), (1,45), (2,1), (2,32)]),
        (86, [(0,47), (1,45), (2,32), (2,38)]),
        (119, [(0,47), (1,23), (1,45), (2,32)]),
        (185, [(0,47), (1,41), (1,45), (2,32)]),
        (207, [(0,15), (0,47), (1,45), (2,32)]),
        (240, [(0,0), (0,47), (1,45), (2,32)]),
        (495, [(0,14), (0,47), (1,27), (1,45)])])]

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

theorem mapRead (g : Motion) (p : Probe) (xs : Support) :
    parity (fun x => p (g x)) xs = parity p (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (fun u => p (g x) ^^ u) ih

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

/-- Merge sorted supports with cancellation. The parity law is valid
    even for unsorted inputs and if the recursion budget runs out. -/
noncomputable def joint : Nat → Support → Support → Support
  | 0, xs, ys => xs ++ ys
  | k+1, xs, ys =>
    match xs with
    | [] => ys
    | x :: xt =>
      match ys with
      | [] => xs
      | y :: yt =>
        if Nat.beq x y then joint k xt yt
        else if Nat.blt x y then x :: joint k xt ys
        else y :: joint k xs yt

theorem joinedReading (p : Probe) (xs ys : Support) :
    parity p (xs ++ ys) = (parity p xs ^^ parity p ys) := by
  induction xs with
  | nil => exact (Bool.false_xor _).symm
  | cons a xs ih =>
    change (p a ^^ parity p (xs ++ ys)) = ((p a ^^ parity p xs) ^^ parity p ys)
    rw [ih, Bool.xor_assoc]

theorem jointReading (p : Probe) (k : Nat) (xs ys : Support) :
    parity p (joint k xs ys) = (parity p xs ^^ parity p ys) := by
  induction k generalizing xs ys with
  | zero => exact joinedReading p xs ys
  | succ k ih =>
    cases xs with
    | nil => exact (Bool.false_xor _).symm
    | cons x xt =>
      cases ys with
      | nil => exact (Bool.xor_false _).symm
      | cons y yt =>
        change parity p (if Nat.beq x y then joint k xt yt else if Nat.blt x y then
          x :: joint k xt (y :: yt) else y :: joint k (x :: xt) yt) =
          ((p x ^^ parity p xt) ^^ (p y ^^ parity p yt))
        cases e : Nat.beq x y with
        | true =>
          change parity p (joint k xt yt) = _
          rw [ih, Nat.eq_of_beq_eq_true e]
          cases p y <;> cases parity p xt <;> cases parity p yt <;> rfl
        | false =>
          cases Nat.blt x y with
          | true =>
            change (p x ^^ parity p (joint k xt (y :: yt))) = _
            rw [ih, Bool.xor_assoc]
            rfl
          | false =>
            change (p y ^^ parity p (joint k (x :: xt) yt)) = _
            rw [ih, Bool.xor_left_comm]
            rfl

theorem addGenerated {gs : Rows} {f g : Probe → Bool}
    (a : Generated gs f) (b : Generated gs g) :
    ∃ h, Generated gs h ∧ ∀ p, h p = (f p ^^ g p) := by
  induction b with
  | zero => exact ⟨f, a, fun p => (Bool.xor_false (f p)).symm⟩
  | @step u r hr _ ih =>
    obtain ⟨h, hg, eq⟩ := ih
    refine ⟨_, .step r hr hg, ?_⟩
    intro p
    change (h p ^^ parity p r) = (f p ^^ (u p ^^ parity p r))
    rw [eq, Bool.xor_assoc]

theorem addRows {gs : Rows} {u v : Support}
    (hu : Represented gs u) (hv : Represented gs v) (k : Nat) :
    Represented gs (joint k u v) := by
  obtain ⟨f, gf, ef⟩ := hu
  obtain ⟨g, gg, eg⟩ := hv
  obtain ⟨h, gh, eh⟩ := addGenerated gf gg
  refine ⟨h, gh, ?_⟩
  intro p
  rw [eh, ef, eg, jointReading]

theorem hasGenerator {gs : Rows} {r : Support} (h : r ∈ gs) : Represented gs r :=
  ⟨_, .step r h .zero, fun p => Bool.false_xor (parity p r)⟩

noncomputable def rowChoice (a : Nat) (i : Nat) : Rows → Rows
  | [] => []
  | r :: rs =>
    if maskBit a i then r :: rowChoice a (i+1) rs
    else rowChoice a (i+1) rs

noncomputable def Spanned (gs rs : Rows) : Prop := ∀ x, x ∈ rs → Represented gs x

theorem chooseSpan (gs : Rows) (a : Nat) : Spanned gs (rowChoice a 0 gs) := by
  have aux (rs : Rows) (i : Nat) (sub : ∀ x, x ∈ rs → x ∈ gs) :
      Spanned gs (rowChoice a i rs) := by
    induction rs generalizing i with
    | nil => exact fun _ h => by cases h
    | cons r rs ih =>
      have t := ih (i+1) (fun x hx => sub x (.tail _ hx))
      rw [rowChoice]
      cases maskBit a i with
      | false => exact t
      | true =>
        intro x hx
        cases hx with
        | head => exact hasGenerator (sub _ (.head _))
        | tail _ hm => exact t x hm
  exact aux gs 0 (fun _ z => z)

/-- Sum adjacent pairs in parallel. Each output belongs to the same span. -/
noncomputable def pairRows : Rows → Rows
  | [] => []
  | x :: xs =>
    match xs with
    | [] => [x]
    | y :: ys => joint (x.length+y.length) x y :: pairRows ys

theorem pairedSpan {gs : Rows} (rs : Rows) (span : Spanned gs rs) :
    Spanned gs (pairRows rs) := by
  cases rs with
  | nil => exact fun _ t => by cases t
  | cons x xs =>
    cases xs with
    | nil => exact span
    | cons y ys =>
      intro u hu
      cases hu with
      | head => exact addRows (span _ (.head _)) (span _ (.tail _ (.head _))) _
      | tail _ h =>
        exact pairedSpan ys (fun z hz => span z (.tail x (.tail y hz))) u h

noncomputable def groupRows : Nat → Rows → Rows
  | 0, rs => rs
  | k+1, rs => groupRows k (pairRows rs)

theorem groupedSpan {gs : Rows} (k : Nat) (rs : Rows) (span : Spanned gs rs) :
    Spanned gs (groupRows k rs) := by
  induction k generalizing rs with
  | zero => exact span
  | succ k ih => exact ih _ (pairedSpan _ span)

theorem rowDependency {gs : Rows} {r : Support} (a k : Nat)
    (test : equalRow r (pickRow (groupRows k (rowChoice a 0 gs)) 0) = true)
    (ne : r ≠ []) : Represented gs r := by
  have h := rowMatch _ _ test
  apply groupedSpan k _ (chooseSpan gs a) r
  rw [h]
  apply pickMember
  rw [← h]
  exact ne

noncomputable def BasisRows (gs rs : Rows) : Prop :=
  Independent rs ∧ (∀ x, x ∈ rs → x ∈ gs) ∧ Spanned rs gs

theorem twoExtra {gs rs : Rows} {x y : Support}
    (eq : gs = x :: y :: rs) (ind : Independent rs)
    (a : Represented rs x) (b : Represented rs y) : BasisRows gs rs := by
  subst gs
  refine ⟨ind, fun z hz => .tail _ (.tail _ hz), ?_⟩
  intro z hz
  cases hz with
  | head => exact a
  | tail _ h =>
    cases h with
    | head => exact b
    | tail _ t => exact hasGenerator t

/-- A separating probe may also fire at smaller labels. -/
noncomputable def Leading (gs : Rows) (key : Support → Nat) (r : Support) : Prop :=
  ∃ p, parity p r = true ∧
    ∀ x, x ∈ gs → parity p x = true → x = r ∨ key x < key r

theorem readSum (p q : Probe) (x : Support) :
    parity (fun i => p i ^^ q i) x = (parity p x ^^ parity q x) := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    change ((p a ^^ q a) ^^ parity (fun i => p i ^^ q i) xs) =
      ((p a ^^ parity p xs) ^^ (q a ^^ parity q xs))
    rw [ih]
    cases p a <;> cases q a <;> cases parity p xs <;> cases parity q xs <;> rfl

theorem extendResponse {rs : Rows} {r x : Support} {p q : Probe}
    (lead : parity p r = true) (rest : Silent rs p)
    (u : UnitResponse rs x q) (hx : x ∈ rs) :
    ∃ t, UnitResponse (r :: rs) x t := by
  cases a : parity q r with
  | false =>
    refine ⟨q, u.1, ?_⟩
    intro y hy k
    cases hy with
    | head => rw [a] at k; cases k
    | tail _ h => exact u.2 _ h k
  | true =>
    refine ⟨fun i => p i ^^ q i, ?_, ?_⟩
    · rw [readSum, rest _ hx, Bool.false_xor]
      exact u.1
    · intro y hy k
      rw [readSum] at k
      cases hy with
      | head => rw [a, lead] at k; cases k
      | tail _ h =>
        rw [rest _ h, Bool.false_xor] at k
        exact u.2 _ h k

theorem triangularUnits {gs rs : Rows} {i : Nat} {key : Support → Nat}
    (nd : numbered key i rs = true) (sub : ∀ x, x ∈ rs → x ∈ gs)
    (good : ∀ x, x ∈ rs → Leading gs key x) :
    ∀ x, x ∈ rs → ∃ p, UnitResponse rs x p := by
  induction rs generalizing i with
  | nil => exact fun _ h => by cases h
  | cons r rs ih =>
    have u := both nd
    have e := Nat.eq_of_beq_eq_true u.1
    obtain ⟨p, head, lesser⟩ := good _ (.head _)
    have rest : Silent rs p := by
      intro y hy
      cases t : parity p y with
      | false => rfl
      | true =>
        have lb := rowFloor u.2 hy
        cases lesser _ (sub y (.tail r hy)) t with
        | inl same =>
          rw [same, e] at lb
          exact False.elim (Nat.lt_irrefl _ lb)
        | inr lt =>
          rw [e] at lt
          exact False.elim (Nat.lt_asymm lt lb)
    intro x hx
    cases hx with
    | head =>
      refine ⟨p, head, ?_⟩
      intro y hy t
      cases hy with
      | head => rfl
      | tail _ h => rw [rest _ h] at t; cases t
    | tail _ h =>
      have aux := ih u.2 (fun z hz => sub z (.tail _ hz)) (fun z hz => good z (.tail _ hz))
      obtain ⟨q, unit⟩ := aux x h
      exact extendResponse head rest unit h

noncomputable def appears (r : Support) : Rows → Bool
  | [] => false
  | x :: xs => equalRow r x || appears r xs

theorem appearsSound {r : Support} {xs : Rows} (h : appears r xs = true) : r ∈ xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    change (equalRow r x || appears r xs) = true at h
    cases e : equalRow r x with
    | true => rw [rowMatch _ _ e]; exact .head _
    | false => rw [e] at h; exact .tail _ (ih h)

noncomputable def Response (gs : Rows) (r : Support) (allowed : Rows) (p : Probe) : Prop :=
  parity p r = true ∧ ∀ y, y ∈ gs → parity p y = true → y ∈ r :: allowed

noncomputable def responseTest (gs : Rows) (r : Support) (allowed : Rows) (p : Probe) : Bool :=
  parity p r && every (fun y => if parity p y then appears y (r :: allowed) else true) gs

theorem responseSound {gs allowed : Rows} {r : Support} {p : Probe}
    (h : responseTest gs r allowed p = true) : Response gs r allowed p := by
  refine ⟨(both h).1, ?_⟩
  intro y hy a
  have v := holdsAt (both h).2 hy
  rw [a] at v
  exact appearsSound v

theorem responseStep {n : Nat} {f g : Motion} {gs allowed : Rows} {r : Support} {p : Probe}
    (pair : Exchange n f g) (step : Respects n g gs) (dom : Inside n r)
    (h : Response gs r allowed p) :
    Response gs (r.map f) (allowed.map (List.map f)) (fun q => p (g q)) := by
  constructor
  · rw [mapRead, backMap pair dom]; exact h.1
  · intro y hy t
    rw [mapRead] at t
    have u := h.2 _ (step _ hy).2 t
    have v (ys : Rows) (m : y.map g ∈ ys) : (y.map g).map f ∈ ys.map (List.map f) := by
      induction m with
      | head => exact .head _
      | tail _ _ ih => exact .tail _ ih
    have w := v _ u
    rw [backMap (moveBack pair) (step _ hy).1] at w
    exact w

noncomputable def increasing (f : Motion) (key : Support → Nat) : Nat → Support → Rows → Bool
  | 0, _, _ => true
  | k+1, r, xs =>
    every (fun y => Nat.blt (key y) (key r)) xs &&
      increasing f key k (r.map f) (xs.map (List.map f))

theorem trackLeading {n k : Nat} {f g : Motion} {key : Support → Nat} {gs xs : Rows}
    {r : Support} {p : Probe} (pair : Exchange n f g) (step : Respects n g gs)
    (dom : Inside n r) (lead : Response gs r xs p)
    (inc : increasing f key k r xs = true) :
    ∀ y, y ∈ track f k r → Leading gs key y := by
  induction k generalizing r xs p with
  | zero => intro y hy; cases hy
  | succ k ih =>
    intro y hy
    cases hy with
    | head =>
      refine ⟨p, lead.1, ?_⟩
      intro x hx t
      cases lead.2 _ hx t with
      | head => exact .inl rfl
      | tail _ v =>
        exact .inr (Nat.le_of_ble_eq_true
          (holdsAt (f := fun z => Nat.blt (key z) (key r)) (both inc).1 v))
    | tail _ v =>
      exact ih (mapInside pair dom) (responseStep pair step dom lead) (both inc).2 _ v

abbrev Segment := Nat × Support × Rows × Nat

noncomputable def segmentRows (f : Motion) : List Segment → Rows
  | [] => []
  | t :: ts => track f t.1 t.2.1 ++ segmentRows f ts

noncomputable def segmentTest (n : Nat) (f : Motion) (gs : Rows) (key : Support → Nat)
    (t : Segment) : Bool :=
  (every (fun q => Nat.blt q n) t.2.1 &&
    responseTest gs t.2.1 t.2.2.1 (maskBit t.2.2.2)) &&
      increasing f key t.1 t.2.1 t.2.2.1

theorem triangularRank {n : Nat} {f g : Motion} {gs rs : Rows}
    (key : Support → Nat) (i : Nat) (ts : List Segment)
    (pair : Exchange n f g) (step : Respects n g gs)
    (sub : ∀ x, x ∈ rs → x ∈ gs) (nd : numbered key i rs = true)
    (eq : sameList equalRow rs (segmentRows f ts) = true)
    (test : every (segmentTest n f gs key) ts = true) : Independent rs := by
  apply independentRows rs (numberedDistinct nd)
  apply triangularUnits nd sub
  intro x hx
  rw [sameListSound _ rowMatch _ _ eq] at hx
  clear eq
  induction ts with
  | nil => cases hx
  | cons t ts ih =>
    have u := both test
    have v := both (both u.1).1
    cases splitRows hx with
    | inr m => exact ih u.2 m
    | inl m =>
      have dom : Inside n t.2.1 :=
        fun q h => Nat.le_of_ble_eq_true (holdsAt (f := fun z => Nat.blt z n) v.1 h)
      exact trackLeading pair step dom (responseSound v.2) (both u.1).2 x m

noncomputable def order48X : Rows := cyclic 48 cycle48PatternX

noncomputable def basis48X : Rows := order48X.drop 2

noncomputable def Ring576TableX : List (Nat × Index) :=
  [(3130553940,0,0), (3130553906,1,0), (3130553872,2,0), (3126080016,3,0), (2555654672,4,0)]

noncomputable def section48X : List Segment :=
  [(46, [194, 242, 290, 338, 386, 434, 482, 530], [[192, 240, 288, 336, 384, 432, 480, 528], [193, 241, 289, 337, 385, 433, 481, 529]],
       0x7170b85915bc5c2c8adeb8b83b0dc0fe8713dc0fe87933b00a5e1a0019a0400000000000800000000000000000000000000000000000000000000000000000000000000000000000),
    (48, [96, 144, 288, 366, 413, 458, 520, 535], [[192, 240, 288, 336, 384, 432, 480, 528]],
       0xbb09d093fe50e849ff2add84e3098044f785980c4f705e302845e08d8a60800000000000800000000000000000000000800000000000000000000000000000000000000000000000),
    (48, [0, 48, 288, 347, 417, 472, 494, 538], [],
       0x14b10600bc3c83005e1c8a58000bf2123184bf2923104000e893891e47e0400000000000800000000000000000000000800000000000000000000000000000000000000000000000),
    (48, [0, 85, 128, 146, 211, 244, 500, 533], [[192, 240, 288, 336, 384, 432, 480, 528]],
       0xb6043e06e7ec1f0373e6db024e0fc0066f53fc0066fd34e0db08eb1b675c400000000000800000000000000000000000000000000000000000000000000000000000000000000000),
    (48, [0, 67, 127, 184, 236, 248, 412, 448], [[192, 240, 288, 336, 384, 432, 480, 528]],
       0xef49a3565d48d1ab2ea4f7a4d00a43211ddda43201d5dd000adacf066a30c00000000000800000000000000000000000000000000000000000000000000000000000000000000000)]

noncomputable def order48Z : Rows := cyclic 48 cycle48PatternZ

noncomputable def basis48Z : Rows := order48Z.drop 2

noncomputable def section48Z : List Segment :=
  [(46, [194, 242, 329, 377, 406, 454, 483, 531], [[192, 240, 327, 375, 404, 452, 481, 529], [193, 241, 328, 376, 405, 453, 482, 530]],
       0x8d081194111908ca088c86842080b4c9ecb08b4c9ecb0208b4b605431844000000000000800000000000000000000000000000000000000000000000000000000000000000000000),
    (48, [96, 144, 291, 369, 420, 465, 516, 531], [[192, 240, 327, 375, 404, 452, 481, 529]],
       0x33c092f98f53497cc789d9e0238fc217f4a57c216f4a523846f39bffa160800000000000800000000000000000000000800000000000000000000000000000000000000000000000),
    (48, [0, 48, 297, 356, 393, 448, 500, 544], [],
       0x74d11925af2c8c92d7b67a68bf0029c8146a829c9146abf0d50bec224810400000000000800000000000000000000000800000000000000000000000000000000000000000000000),
    (48, [0, 85, 118, 184, 206, 287, 494, 575], [[192, 240, 327, 375, 404, 452, 481, 529]],
       0x25607c268fdb3e1347ed92b078013a4c8c4793a4c8c47780ce4102f1afe8000000000000800000000000000000000000000000000000000000000000000000000000000000000000),
    (48, [0, 67, 110, 167, 232, 244, 388, 472], [[192, 240, 327, 375, 404, 452, 481, 529]],
       0xe015a5de1a9dd2ef0d4eb00a28828575dfa1a8575dfa1298e172d7662284800000000000800000000000000000000000000000000000000000000000000000000000000000000000)]

theorem Ring576Motion : Exchange 576 (phase 48 1) (previous 48) := motionSound _ _ _ (by decide +kernel)

theorem Ring576Origins : chainTest (phase 48 1) cycle48Anchors 0 576 = true := by decide +kernel

theorem Ring576StableX : Respects 576 (previous 48) order48X :=
  cyclicSound _ _ _ (by decide +kernel)

theorem Ring576GeneratedX :
    ∀ x, x ∈ order48X → FromRoot (phase 48 1) cycle48PatternX x :=
  expanded _ 48 _ _ (by decide +kernel)

theorem Ring576StableZ : Respects 576 (previous 48) order48Z :=
  cyclicSound _ _ _ (by decide +kernel)

theorem Ring576GeneratedZ :
    ∀ x, x ∈ order48Z → FromRoot (phase 48 1) cycle48PatternZ x :=
  expanded _ 48 _ _ (by decide +kernel)

theorem Ring576RankX : BasisRows order48X basis48X := by
  have eq : order48X = [192, 240, 288, 336, 384, 432, 480, 528] ::
      [193, 241, 289, 337, 385, 433, 481, 529] :: basis48X := rfl
  have ind : Independent basis48X :=
    triangularRank (rowNumber 48 Ring576TableX) 2 section48X Ring576Motion Ring576StableX
      (fun x hx => by rw [eq]; exact .tail _ (.tail _ hx))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact twoExtra eq ind
    (rowDependency 0x2db6db6db6db6db6db6db6db4000000000002db6db6db6db6db6db6db6db 7 (by decide +kernel) (by intro h; cases h))
    (rowDependency 0x36db6db6db6db6db6db6db6d80000000000036db6db6db6db6db6db6db6d 7 (by decide +kernel) (by intro h; cases h))

theorem Ring576RankZ : BasisRows order48Z basis48Z := by
  have eq : order48Z = [192, 240, 327, 375, 404, 452, 481, 529] ::
      [193, 241, 328, 376, 405, 453, 482, 530] :: basis48Z := rfl
  have ind : Independent basis48Z :=
    triangularRank (rowNumber 48 Ring576TableX) 2 section48Z Ring576Motion Ring576StableZ
      (fun x hx => by rw [eq]; exact .tail _ (.tail _ hx))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact twoExtra eq ind
    (rowDependency 0x2db6db6db6db6db6db6db6db4000000000002db6db6db6db6db6db6db6db 7 (by decide +kernel) (by intro h; cases h))
    (rowDependency 0x36db6db6db6db6db6db6db6d80000000000036db6db6db6db6db6db6db6d 7 (by decide +kernel) (by intro h; cases h))

noncomputable def order48WordX : Support :=
  [82, 88, 96, 97, 144, 177, 199, 209, 265, 270, 308, 325, 333, 344, 348, 370, 434, 450, 458, 459, 502, 554, 558, 572]

noncomputable def order48WordZ : Support :=
  [5, 11, 128, 143, 175, 176, 193, 236, 249, 259, 293, 297, 319, 356, 364, 381, 403, 404, 412, 428, 481, 511, 525, 533]

theorem Matrix576UpperX :
    Detector 576 24 order48X order48Z order48WordX :=
  detectorSound _ _ _ _ _
    0xdb6db6db6db6db6db6db6db6924924924924924924924924000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 rfl rfl
    (clearByBits 0x10004400000000000040000000000c040004000000000000000400001100202000100000000042000000000000020080000200000001000000000003010400000000000000000000
      (fun r hr => (Ring576StableZ r hr).1) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) rfl

theorem Matrix576UpperZ :
    Detector 576 24 order48Z order48X order48WordZ :=
  detectorSound _ _ _ _ _
    0xdb6db6db6db6db6db6db6db6924924924924924924924924000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 rfl rfl
    (clearByBits 0x20200080000002000000000000100010180000200010100000000080000220000000080200100000000002000180000000800100000000000000000000000000000820
      (fun r hr => (Ring576StableX r hr).1) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) rfl

theorem Matrix576Orthogonal : OrbitOrthogonal order48X order48Z :=
  fullPairs Ring576Motion Ring576StableZ
    (smallRows (gs := cycle48PatternX) (by decide +kernel))
    Ring576GeneratedX (seedSound
      [0x1000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000000000000000000000000000000000000000000,
       0x80010000000000000004000000000020000000000040000000000000000001000000000000000000000000000000000001000000000001000000000000000000000000,
       0x400000000004000010000000000000200000000000000000800000000000001000000000000000000000000000000000000000000000000000000000001000000000001,
       0x20000000100000000000000000000000000000000000000000000000000000000000000010000000080000000000000004000100000000002000000000000000000001,
       0x10000000010000000000000000000000000000000000000000100100000000000010000000000000080000000000000080000000000000001]
      (fun r hr => (Ring576StableZ r hr).1) (by decide +kernel))

structure RedundantPresentation (n k w lo hi : Nat) (xs zs bx bz : Rows) (u v : Support) : Prop where
  commute : OrbitOrthogonal xs zs
  xWeight : Weight w xs
  zWeight : Weight w zs
  xBasis : BasisRows xs bx
  zBasis : BasisRows zs bz
  size : bx.length + bz.length + k = n
  xWord : Detector n hi xs zs u
  zWord : Detector n hi zs xs v
  bounds : DistanceRange n lo hi xs zs

theorem Regular576LowerX : KernelBound 576 6 order48X :=
  cyclicBound 576 48 4 _ _ cycle48PatternX cycle48Anchors cycle48BookX
    Ring576Motion Ring576StableX Ring576Origins (by decide +kernel)

theorem Regular576WeightX : Weight 8 order48X :=
  orbitWeight Ring576Motion
    (weightSound _ cycle48PatternX (by decide +kernel))
    (smallRows (by decide +kernel)) Ring576GeneratedX

theorem Regular576LowerZ : KernelBound 576 6 order48Z :=
  cyclicBound 576 48 4 _ _ cycle48PatternZ cycle48Anchors cycle48BookZ
    Ring576Motion Ring576StableZ Ring576Origins (by decide +kernel)

theorem Regular576WeightZ : Weight 8 order48Z :=
  orbitWeight Ring576Motion
    (weightSound _ cycle48PatternZ (by decide +kernel))
    (smallRows (by decide +kernel)) Ring576GeneratedZ

/-- Two rows in each sector can be eliminated without changing the stabilizer. -/
theorem Code576Certified :
    RedundantPresentation 576 100 8 6 24 order48X order48Z basis48X basis48Z
      order48WordX order48WordZ :=
  ⟨Matrix576Orthogonal, Regular576WeightX, Regular576WeightZ, Ring576RankX, Ring576RankZ,
    by decide +kernel, Matrix576UpperX, Matrix576UpperZ,
    physicalDistance Regular576LowerX Regular576LowerZ Matrix576UpperX Matrix576UpperZ⟩

end QldpcCongruentProof
