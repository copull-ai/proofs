set_option genInjectivity false

/- SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
   Copull · Natsuki Yamaguchi · https://copull.ai · https://github.com/copull-ai/proofs
   Cyclic binary quantum checks with explicit dimension and distance bounds.
   Only the four scalar operations are compiled. The kernel checks the
   finite verification steps, including all numerical equalities. -/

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

noncomputable def shifted (p r : Nat) (ls : Support) : Support :=
  ls.map (fun q => q - q % p + (q + r) % p)

noncomputable def cyclic (p : Nat) (base : Rows) : Rows :=
  base.flatMap (fun ls => (List.range p).map (fun r => shifted p r ls))

noncomputable def OrbitOrthogonal (roots opposite : Rows) : Prop :=
  ∀ r, r ∈ roots → Silent opposite (vector r)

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

theorem combine (a b c : Nat) : a*(b*c) = a*b*c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.mul_succ b, Nat.mul_add, ih, Nat.mul_succ]

theorem cancelOffset {a b d : Nat} (h : a+d ≤ b+d) : a ≤ b := by
  induction d with
  | zero => exact h
  | succ d prev => exact prev (Nat.le_of_succ_le_succ h)

theorem differentSites {x y : Nat} (h : x ≠ y) : Nat.beq x y = false := by
  cases t : Nat.beq x y with
  | false => rfl
  | true => exact False.elim (h (Nat.eq_of_beq_eq_true t))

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

noncomputable def siteTest (n : Nat) (f g : Motion) (q : Nat) : Bool :=
    (Nat.blt (f q) n && Nat.beq (g (f q)) q) && (Nat.blt (g q) n && Nat.beq (f (g q)) q)
noncomputable def rowsPer : Nat → Nat
 | 0 => 1
 | k+1 => rowsPer k + rowsPer k

noncomputable def blockTest (f : Nat → Bool) : Nat → Nat → Bool
 | 0, i => f i
 | k+1, i => blockTest f k i && blockTest f k (i+rowsPer k)

theorem blockSound {f : Nat → Bool} {k i : Nat} (h : blockTest f k i = true)
    (q : Nat) (l : i ≤ q) (u : q < i+rowsPer k) : f q = true := by
  induction k generalizing i with
  | zero =>
    have e : q = i := Nat.le_antisymm (Nat.le_of_lt_succ u) l
    cases e
    exact h
  | succ k ih =>
    have t := both h
    cases Nat.lt_or_ge q (i+rowsPer k) with
    | inl a => exact ih t.1 l a
    | inr b =>
      apply ih t.2 b
      rw [Nat.add_assoc]
      exact u

noncomputable def batch (n : Nat) (f : Nat → Bool) (k : Nat) : Bool :=
  Nat.ble n (rowsPer k) && blockTest (fun i => (!Nat.blt i n) || f i) k 0

theorem batchSound {n k : Nat} {f : Nat → Bool} (h : batch n f k = true) :
    ∀ q, q < n → f q = true := by
  intro q hq
  have t := both h
  have a : q < 0+rowsPer k := by
    rw [Nat.zero_add]
    exact Nat.lt_of_lt_of_le hq (Nat.le_of_ble_eq_true t.1)
  have z := blockSound t.2 q (Nat.zero_le _) a
  change (!Nat.blt q n || f q) = true at z
  have b : Nat.blt q n = true := Nat.ble_eq_true_of_le hq
  rw [b] at z
  exact z

theorem batchMove {n k : Nat} {f g : Motion}
    (h : batch n (siteTest n f g) k = true) : Exchange n f g := by
  intro q hq
  have z := both (batchSound h q hq)
  have u := both z.1
  have v := both z.2
  exact ⟨⟨Nat.le_of_ble_eq_true u.1, Nat.eq_of_beq_eq_true u.2⟩,
    ⟨Nat.le_of_ble_eq_true v.1, Nat.eq_of_beq_eq_true v.2⟩⟩

theorem restoreAmount {a b : Nat} (l : b ≤ a) : a - b + b = a := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    cases a with
    | zero => cases l
    | succ a =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ l))

theorem removeAmount (a b : Nat) : a+b-b = a := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, Nat.succ_sub_succ_eq_sub, ih]

theorem balanceDivision {p : Nat} (hp : 0 < p) (fuel q : Nat) (lt : q < fuel) :
    p * Nat.div.go p hp fuel q lt + Nat.modCore.go p hp fuel q lt = q := by
  induction fuel generalizing q with
  | zero => cases lt
  | succ k ih =>
    change p * (if a : p ≤ q then Nat.div.go p hp k (q-p)
        (Nat.div_rec_fuel_lemma hp a lt) + 1 else 0) +
      (if a : p ≤ q then Nat.modCore.go p hp k (q-p)
        (Nat.div_rec_fuel_lemma hp a lt) else q) = q
    cases Nat.decLe p q with
    | isTrue hl =>
      rw [dite_eq_left hl, dite_eq_left hl, Nat.mul_succ, Nat.add_assoc, Nat.add_comm p,
        ← Nat.add_assoc, ih _ _, restoreAmount hl]
    | isFalse hn => rw [dite_eq_right hn, dite_eq_right hn, Nat.mul_zero, Nat.zero_add]

theorem naturalDivision (x : Nat) {p : Nat} (hp : 0 < p) :
    p * (x / p) + x % p = x := by
  change p * Nat.div x p + Nat.mod x p = x
  unfold Nat.div
  rw [dite_eq_left hp]
  cases x with
  | zero =>
    change p * (if h : p ≤ 0 then Nat.div.go p hp 0 (0-p)
      (Nat.div_rec_fuel_lemma hp h (Nat.lt_succ_self _)) + 1 else 0) + 0 = 0
    rw [dite_eq_right (Nat.not_le_of_lt hp)]
    rfl
  | succ x =>
    change p * Nat.div.go p hp _ _ _ +
      (if p ≤ x+1 then Nat.modCore (x+1) p else x+1) = x+1
    cases Nat.decLe p (x+1) with
    | isTrue l =>
      rw [ite_eq_left l]
      unfold Nat.modCore
      rw [dite_eq_left hp]
      exact balanceDivision hp _ _ _
    | isFalse a =>
      rw [ite_eq_right a]
      change p * (if h : p ≤ x+1 then Nat.div.go p hp (x+1) (x+1-p)
        (Nat.div_rec_fuel_lemma hp h (Nat.lt_succ_self _)) + 1 else 0) + (x+1) = x+1
      rw [dite_eq_right a, Nat.mul_zero, Nat.zero_add]

theorem quotientMonotone {p a b c d : Nat} (u : c < p)
    (e : p*a+c = p*b+d) : b ≤ a := by
  cases Nat.lt_or_ge a b with
  | inr h => exact h
  | inl h =>
    have t : p*a+c < p*b := by
      have z := Nat.mul_le_mul_left p h
      rw [Nat.mul_succ] at z
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left u _) z
    rw [e] at t
    exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right _ _) t)

theorem divideUnique {p a r x : Nat} (u : r < p) (e : p*a+r = x) :
    x / p = a ∧ x % p = r := by
  have hp := Nat.lt_of_le_of_lt (Nat.zero_le _) u
  have w := e.trans (naturalDivision x hp).symm
  have hx := Nat.le_antisymm (quotientMonotone u w)
    (quotientMonotone (Nat.mod_lt x hp) w.symm)
  refine ⟨hx, ?_⟩
  rw [hx, Nat.add_comm (p*a) r, Nat.add_comm (p*a) (x%p)] at w
  exact Nat.le_antisymm (cancelOffset (Nat.le_of_eq w.symm)) (cancelOffset (Nat.le_of_eq w))

theorem fitPair {a b h l : Nat} (lo : l < a) (hi : h < b) : a*h+l < a*b := by
  have t := Nat.mul_le_mul_left a hi
  rw [Nat.mul_succ] at t
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left lo _) t

theorem separatePlace (x : Nat) {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    x / (a*b) = x/a/b ∧ x % (a*b) = a*(x/a%b) + x%a := by
  apply divideUnique (fitPair (Nat.mod_lt x ha) (Nat.mod_lt _ hb))
  rw [← combine, ← Nat.add_assoc, ← Nat.mul_add, naturalDivision _ hb, naturalDivision _ ha]

theorem innerPlace (x : Nat) {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    x % (a*b) / a = x/a%b ∧ x % (a*b) % a = x % a :=
  divideUnique (Nat.mod_lt x ha) (separatePlace x ha hb).2.symm

theorem chooseBlock {p q r x : Nat} (h : r < p) (e : p*q+r = x) :
    x-x%p = p*q ∧ x%p = r := by
  have t := (divideUnique h e).2
  exact ⟨by rw [t, ← e, removeAmount],t⟩

theorem basePosition (x : Nat) {p : Nat} (hp : 0 < p) :
    x - x%p = p*(x/p) :=
  (chooseBlock (Nat.mod_lt x hp) (naturalDivision x hp)).1

theorem modAfterBlocks (x a : Nat) {p : Nat} (hp : 0 < p) :
    (p*a+x)%p = x%p := by
  apply (divideUnique (a := a+x/p) (Nat.mod_lt x hp) _).2
  rw [Nat.mul_add, Nat.add_assoc, naturalDivision x hp]

theorem nestedMod (x i : Nat) {p : Nat} (hp : 0 < p) :
    (x+i)%p = (x%p+i)%p := by
  have e := modAfterBlocks (x%p+i) (x/p) hp
  rw [← Nat.add_assoc, naturalDivision x hp] at e
  exact e

noncomputable def scale (i : Nat) := Nat.shiftLeft 1 (4*i)

theorem shiftFactor (i a : Nat) : Nat.shiftLeft a i = a * Nat.shiftLeft 1 i := by
  induction i generalizing a with
  | zero => exact (Nat.mul_one _).symm
  | succ i ih =>
    change Nat.shiftLeft (2*a) i = a * Nat.shiftLeft 2 i
    rw [ih (2*a), ih 2, combine, Nat.mul_comm 2 a]

theorem scaleStep (i : Nat) : scale (i+1) = scale i * 16 := by
  change Nat.shiftLeft 16 (4*i) = Nat.shiftLeft 1 (4*i) * 16
  rw [shiftFactor _ 16, Nat.mul_comm 16]

noncomputable def place (x i : Nat) := x / scale i % 16

theorem positiveScale (i : Nat) : 0 < scale i := by
  induction i with
  | zero => exact Nat.zero_lt_succ _
  | succ i ih => rw [scaleStep]; exact Nat.mul_pos ih (Nat.zero_lt_succ 15)

theorem scaleJoin (a b : Nat) : scale (a+b) = scale a * scale b := by
  induction b with
  | zero => exact (Nat.mul_one _).symm
  | succ b ih =>
    rw [Nat.add_succ, scaleStep, scaleStep, ih, combine]

theorem placeAfter (x a i : Nat) : place (x / scale a) i = place x (a+i) := by
  unfold place
  rw [scaleJoin, (separatePlace _ (positiveScale _) (positiveScale _)).1]

theorem scaleSplits {i p : Nat} (h : i < p) :
    scale p = 16 * (scale i * scale (p-(i+1))) := by
  have e := restoreAmount (show i+1 ≤ p from h)
  have a : scale p = scale (i+1) * scale (p-(i+1)) := by
    rw [← scaleJoin, Nat.add_comm, e]
  rw [a, combine, Nat.mul_comm 16, scaleStep]

theorem placeBelow (x : Nat) {i p : Nat} (h : i < p) :
    place (x % scale p) i = place x i := by
  have a := positiveScale i
  have b := positiveScale (p-(i+1))
  have fact : scale p = scale i * (16 * scale (p-(i+1))) := by
    rw [scaleSplits h, combine, combine, Nat.mul_comm 16 (scale i)]
  unfold place
  rw [fact, (innerPlace _ a (Nat.mul_pos (Nat.zero_lt_succ 15) b)).1,
    (innerPlace _ (Nat.zero_lt_succ 15) b).2]

theorem placeAcross (x : Nat) {i p : Nat} (h : p ≤ i) :
    place x i = place (x / scale p) (i-p) := by
  rw [placeAfter, Nat.add_comm p, restoreAmount h]

/-- Rotate one column block in a base-16 register. -/
noncomputable def columnWord (p a q : Nat) : Nat := a / scale (q-q%p) % scale p
noncomputable def rotatedWord (p a q : Nat) : Nat :=
  let v := columnWord p a q
  (scale p * v + v) / scale (q%p) % scale p

theorem readRotation (a q : Nat) {p i : Nat} (hi : i < p) :
    place (rotatedWord p a q) i = place a (phase p i q) := by
  have hp := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  let v := columnWord p a q
  have hv : v < scale p := Nat.mod_lt _ (positiveScale p)
  have cut := divideUnique (x := scale p * v + v) (a := v) hv rfl
  change place ((scale p*v+v) / scale (q%p) % scale p) i = place a (q-q%p+(q+i)%p)
  rw [placeBelow _ hi, placeAfter, nestedMod _ _ hp]
  have low (j : Nat) (hj : j < p) : place v j = place a (q-q%p+j) := by
    unfold v columnWord
    rw [placeBelow _ hj, placeAfter]
  cases Nat.lt_or_ge (q%p+i) p with
  | inl l =>
    have e : (q%p+i)%p = q%p+i :=
      (divideUnique (a := 0) l (Nat.zero_add _)).2
    rw [← placeBelow _ l, cut.2, low _ l, e]
  | inr h =>
    have l : q%p+i-p < p := by
      have m := Nat.add_lt_add (Nat.mod_lt q hp) hi
      have t : q%p+i-p+p < p+p := by rw [restoreAmount h]; exact m
      exact cancelOffset (a := q%p+i-p+1) (d := p) (by rw [Nat.succ_add]; exact t)
    have e : (q%p+i)%p = q%p+i-p := by
      apply (divideUnique (a := 1) l _).2
      rw [Nat.mul_one, Nat.add_comm, restoreAmount h]
    rw [placeAcross _ h, cut.1, low _ l, e]

theorem divideByOne (x : Nat) : x / 1 = x :=
  (divideUnique (r := 0) (p := 1) (a := x) (Nat.zero_lt_succ _)
    (show 1 * x + 0 = x from Nat.one_mul _)).1

theorem smallParts {x p : Nat} (h : x < p) : x / p = 0 ∧ x % p = x :=
  divideUnique (a := 0) h (Nat.zero_add _)

theorem placeSum (a b i : Nat)
    (fit : ∀ j, j ≤ i → place a j + place b j < 16) :
    place (a+b) i = place a i + place b i := by
  have carry (x y : Nat) (h : x%16+y%16 < 16) :
      (x+y)/16 = x/16 + y/16 ∧ (x+y)%16 = x%16+y%16 := by
    apply divideUnique h
    rw [Nat.mul_add, swapSums, naturalDivision x (Nat.zero_lt_succ _),
      naturalDivision y (Nat.zero_lt_succ _)]
  have sum (j : Nat) (hj : j ≤ i) :
      (a+b)/scale j = a/scale j + b/scale j := by
    induction j with
    | zero =>
      change (a+b)/1 = a/1+b/1
      rw [divideByOne, divideByOne, divideByOne]
    | succ j ih =>
      have t := Nat.le_of_succ_le hj
      have m (x : Nat) : x/scale (j+1) = x/scale j/16 := by
        rw [scaleStep]
        exact (separatePlace x (positiveScale j) (Nat.zero_lt_succ 15)).1
      rw [m, m, m, ih t]
      exact (carry _ _ (fit j t)).1
  unfold place
  rw [sum i (Nat.le_refl _)]
  exact (carry _ _ (fit i (Nat.le_refl _))).2

theorem powerGrows {a b : Nat} (h : a < b) : scale a < scale b := by
  have inc (i : Nat) : scale i < scale (i+1) := by
    have e : scale i < scale i + scale i :=
      Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.add_zero _).symm)
        (Nat.add_lt_add_left (positiveScale i) _)
    have t := Nat.mul_le_mul_left (scale i) (show 2 ≤ 16 by decide)
    rw [Nat.mul_succ, Nat.mul_one] at t
    rw [scaleStep]
    exact Nat.lt_of_lt_of_le e t
  induction h with
  | refl => exact inc _
  | step h ih => exact Nat.lt_trans ih (inc _)

theorem placeZero (i : Nat) : place 0 i = 0 := by
  unfold place
  rw [(smallParts (positiveScale i)).1]

theorem placeUnit (i q : Nat) :
    place (scale q) i = if Nat.beq i q then 1 else 0 := by
  cases Nat.lt_or_ge i q with
  | inl l =>
    have e := (divideUnique (x := scale q) (a := 1) (positiveScale q)
      (Nat.mul_one _)).2
    rw [← placeBelow _ l, e, placeZero, differentSites (Nat.ne_of_lt l)]
    rfl
  | inr h =>
    cases Nat.eq_or_lt_of_le h with
    | inl e =>
      subst q
      unfold place
      rw [(divideUnique (x := scale i) (a := 1) (positiveScale i)
        (Nat.mul_one _)).1, sameBit]
      rfl
    | inr l =>
      unfold place
      rw [(smallParts (powerGrows l)).1, differentSites (Nat.ne_of_lt l).symm]
      rfl

noncomputable def scatter : Support → Nat
 | [] => 0
 | q :: qs => scale q + scatter qs

noncomputable def oddCount (v : Nat) : Bool := Nat.beq (v % 2) 1
noncomputable def readPlace (a : Nat) (q : Nat) : Bool := oddCount (place a q)
noncomputable def SingleDigits (n a : Nat) : Prop := ∀ i, i < n → place a i ≤ 1

theorem scatterDigits {xs : Support} (sub : Distinct xs) (i : Nat) :
    place (scatter xs) i ≤ 1 ∧
    readPlace (scatter xs) i = vector xs i ∧
    (i ∉ xs → place (scatter xs) i = 0) := by
  induction xs generalizing i with
  | nil =>
    change place 0 i ≤ 1 ∧ oddCount (place 0 i) = false ∧ (_ → place 0 i = 0)
    rw [placeZero]
    exact ⟨Nat.zero_le _,rfl,fun _ => rfl⟩
  | cons q qs ih =>
    have curr := ih sub.2 i
    have fit (j : Nat) (_h : j ≤ i) :
        place (scale q) j + place (scatter qs) j < 16 := by
      have sm : place (scale q) j ≤ 1 := by
        rw [placeUnit]
        cases Nat.beq j q <;> decide
      exact Nat.lt_of_le_of_lt (Nat.add_le_add sm (ih sub.2 j).1) (by decide)
    change place (scale q + scatter qs) i ≤ 1 ∧
      oddCount (place (scale q + scatter qs) i) = (Nat.beq i q ^^ vector qs i) ∧
      (_ → place (scale q + scatter qs) i = 0)
    rw [placeSum _ _ _ fit, placeUnit, ← curr.2.1]
    cases t : Nat.beq i q with
    | false =>
      change 0+place _ _ ≤ 1 ∧ oddCount (0+place _ _) = (false ^^ readPlace _ _) ∧
        (i ∉ q :: qs → 0+place (scatter qs) i = 0)
      rw [Nat.zero_add, Bool.false_xor]
      exact ⟨curr.1,rfl,fun m => curr.2.2 (fun u => m (.tail _ u))⟩
    | true =>
      have e := Nat.eq_of_beq_eq_true t
      subst i
      unfold readPlace
      rw [curr.2.2 sub.1]
      exact ⟨Nat.le_refl _,rfl,fun m => False.elim (m (.head _))⟩

theorem oddAdd {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 8) :
    oddCount (a+b) = (oddCount a ^^ oddCount b) := by
  have t : batch 2 (fun u => batch 9 (fun v =>
      !(oddCount (u+v) ^^ (oddCount u ^^ oddCount v))) 4) 1 = true := rfl
  have e : (!(oddCount (a+b) ^^ (oddCount a ^^ oddCount b))) = true :=
    batchSound (batchSound t a (Nat.succ_le_succ ha)) b (Nat.succ_le_succ hb)
  cases x : oddCount (a+b) <;> cases y : (oddCount a ^^ oddCount b) <;>
    rw [x,y] at e <;> first | rfl | cases e

noncomputable def tally (p a : Nat) : Support → Nat
 | [] => 0
 | q :: qs => rotatedWord p a q + tally p a qs

theorem tallyCorrect {n p a : Nat} {xs : Support} (digits : SingleDigits n a)
    (dom : ∀ j, j < p → Inside n (shifted p j xs)) (w : xs.length ≤ 8)
    (i : Nat) (hi : i < p) : place (tally p a xs) i ≤ xs.length ∧
      oddCount (place (tally p a xs) i) = parity (readPlace a) (shifted p i xs) := by
  induction xs generalizing i with
  | nil =>
    change place 0 i ≤ 0 ∧ oddCount (place 0 i) = false
    rw [placeZero]
    exact ⟨Nat.le_refl _, rfl⟩
  | cons q qs ih =>
    have room := Nat.le_of_succ_le (show qs.length+1 ≤ 8 from w)
    have tail := ih (fun j hj _ m => dom j hj _ (.tail _ m)) room
    have head (j : Nat) (hj : j < p) : place (rotatedWord p a q) j ≤ 1 := by
      rw [readRotation _ _ hj]
      exact digits _ (dom j hj _ (.head _))
    have cap (j : Nat) (hj : j < p) :
        place (rotatedWord p a q) j + place (tally p a qs) j ≤ (q :: qs).length := by
      have t := Nat.add_le_add (head j hj) (tail j hj).1
      rw [Nat.add_comm 1] at t
      exact t
    have bound (j : Nat) (hj : j ≤ i) :
        place (rotatedWord p a q) j + place (tally p a qs) j < 16 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (cap j (Nat.lt_of_le_of_lt hj hi)) w) (by decide)
    rw [tally, placeSum _ _ _ bound]
    refine ⟨cap i hi, ?_⟩
    rw [oddAdd (head i hi) (Nat.le_trans (tail i hi).1 room), (tail i hi).2,
      readRotation _ _ hi]
    rfl

theorem blockIndex {q p b : Nat} (h : q < p*b) (hp : 0 < p) : q/p < b := by
  cases Nat.lt_or_ge (q/p) b with
  | inl l => exact l
  | inr r =>
    have u := Nat.le_trans (Nat.mul_le_mul_left p r) (Nat.le_add_right _ (q%p))
    rw [naturalDivision _ hp] at u
    exact False.elim (Nat.not_lt_of_ge u h)

theorem phaseForm {p : Nat} (hp : 0 < p) (j q : Nat) :
    phase p j q = p*(q/p)+(q+j)%p := by
  unfold phase
  rw [basePosition _ hp]

theorem phaseInside {p b q : Nat} (hp : 0 < p) (lt : q < p*b) (j : Nat) :
    phase p j q < p*b := by
  rw [phaseForm hp]
  exact fitPair (Nat.mod_lt _ hp) (blockIndex lt hp)

theorem phaseParts {p : Nat} (hp : 0 < p) (j q : Nat) :
    phase p j q / p = q/p ∧ phase p j q % p = (q+j)%p :=
  divideUnique (Nat.mod_lt _ hp) (phaseForm hp j q).symm

theorem addPhases {p : Nat} (hp : 0 < p) (q i j : Nat) :
    phase p j (phase p i q) = phase p (i+j) q := by
  rw [phaseForm hp j, (phaseParts hp i q).1, nestedMod _ j hp,
    (phaseParts hp i q).2, ← nestedMod _ _ hp, Nat.add_assoc q i j, phaseForm hp]

theorem identityPhase {p : Nat} (hp : 0 < p) (q : Nat) : phase p 0 q = q := by
  rw [phaseForm hp]
  exact naturalDivision q hp

theorem limitPhase {p : Nat} (hp : 0 < p) (i q : Nat) :
    phase p (i%p) q = phase p i q := by
  rw [phaseForm hp, phaseForm hp, Nat.add_comm q (i%p), ← nestedMod _ _ hp, Nat.add_comm i q]

theorem completePhase {p : Nat} (hp : 0 < p) (q : Nat) : phase p p q = q := by
  have t := (divideUnique (x := p) (a := 1) hp (Nat.mul_one p)).2
  rw [← limitPhase hp p, t, identityPhase hp]

theorem periodExchange {p : Nat} (hp : 0 < p) (b : Nat) :
    Exchange (p*b) (phase p 1) (previous p) := by
  intro x lt
  have back : p - 1 + 1 = p := restoreAmount hp
  refine ⟨⟨phaseInside hp lt _, ?_⟩, ⟨phaseInside hp lt _, ?_⟩⟩
  · unfold previous
    rw [addPhases hp, Nat.add_comm 1, back, completePhase hp]
  · unfold previous
    rw [addPhases hp, back, completePhase hp]

theorem shiftZero {p : Nat} (hp : 0 < p) (r : Support) : shifted p 0 r = r := by
  induction r with
  | nil => rfl
  | cons q qs ih =>
    change phase p 0 q :: shifted p 0 qs = q :: qs
    rw [identityPhase hp, ih]

theorem shiftAgain {p : Nat} (hp : 0 < p) (r : Support) (i j : Nat) :
    (shifted p i r).map (phase p j) = shifted p (i+j) r := by
  induction r with
  | nil => rfl
  | cons q qs ih =>
    change phase p j (phase p i q) :: (shifted p i qs).map (phase p j) =
      phase p (i+j) q :: shifted p (i+j) qs
    rw [addPhases hp, ih]

theorem limitShift {p : Nat} (hp : 0 < p) (r : Support) (i : Nat) :
    shifted p (i%p) r = shifted p i r := by
  induction r with
  | nil => rfl
  | cons q qs ih =>
    change phase p (i%p) q :: shifted p (i%p) qs = phase p i q :: shifted p i qs
    rw [limitPhase hp, ih]

theorem rangeBelow {i p : Nat} (h : i ∈ List.range p) : i < p := by
  have main (a : Nat) (rs : Support) (l : a ≤ p) (m : i ∈ List.range.loop a rs)
      (u : ∀ q, q ∈ rs → q < p) : i < p := by
    induction a generalizing rs with
    | zero => exact u i m
    | succ a ih =>
      apply ih (a :: rs) (Nat.le_of_succ_le l) m
      intro q hq
      cases hq with
      | head => exact l
      | tail _ hm => exact u _ hm
  exact main p [] (Nat.le_refl _) h (fun _ m => by cases m)

theorem mappedSource {r : Support} {f : Nat → Support} {rs : Support}
    (m : r ∈ rs.map f) : ∃ i, i ∈ rs ∧ f i = r := by
  induction rs with
  | nil => cases m
  | cons i rs ih =>
    cases m with
    | head => exact ⟨i,.head _,rfl⟩
    | tail _ h =>
      obtain ⟨j,u,e⟩ := ih h
      exact ⟨j,.tail i u,e⟩

theorem cyclicSource {p : Nat} {roots : Rows} {r : Support} (m : r ∈ cyclic p roots) :
    ∃ x, x ∈ roots ∧ ∃ i, i < p ∧ shifted p i x = r := by
  induction roots with
  | nil => cases m
  | cons x xs ih =>
    change r ∈ (List.range p).map (fun i => shifted p i x) ++ cyclic p xs at m
    cases splitRows m with
    | inl t =>
      obtain ⟨i,hi,e⟩ := mappedSource t
      exact ⟨x,.head _,i,rangeBelow hi,e⟩
    | inr t =>
      obtain ⟨y,hy,h⟩ := ih t
      exact ⟨y,.tail _ hy,h⟩

theorem shiftInside {p b : Nat} (hp : 0 < p) {r : Support}
    (dom : Inside (p*b) r) (i : Nat) : Inside (p*b) (shifted p i r) := by
  induction r with
  | nil => exact fun _ h => by cases h
  | cons q qs ih =>
    intro x hx
    cases hx with
    | head => exact phaseInside hp (dom _ (.head _)) _
    | tail _ hy => exact ih (fun _ h => dom _ (.tail _ h)) _ hy

theorem periodStable {p b : Nat} (hp : 0 < p) {roots : Rows}
    (dom : ∀ x, x ∈ roots → Inside (p*b) x) :
    Respects (p*b) (previous p) (cyclic p roots) := by
  intro r hr
  obtain ⟨x,hx,i,_,e⟩ := cyclicSource hr
  rw [← e]
  refine ⟨shiftInside hp (dom _ hx) i,?_⟩
  unfold previous
  rw [shiftAgain hp, ← limitShift hp]
  exact shiftPresent hx (Nat.mod_lt _ hp)

theorem periodGenerated {p : Nat} (hp : 0 < p) (roots : Rows) :
    ∀ x, x ∈ cyclic p roots → FromRoot (phase p 1) roots x := by
  intro x hx
  obtain ⟨r,hr,i,_,e⟩ := cyclicSource hx
  suffices g : ∀ j, FromRoot (phase p 1) roots (shifted p j r) by
    rw [← e]
    exact g _
  intro j
  induction j with
  | zero =>
    rw [shiftZero hp]
    exact .start hr
  | succ j ih =>
    rw [← shiftAgain hp]
    exact .next ih

theorem repeatedPhase {p : Nat} (hp : 0 < p) (i q : Nat) :
    move (phase p 1) i q = phase p i q := by
  induction i generalizing q with
  | zero => exact (identityPhase hp q).symm
  | succ i ih =>
    rw [move, ih, addPhases hp, Nat.add_comm 1]

theorem startsAt {p b : Nat} (hp : 0 < p) {q : Nat} (l : q < p*b) :
    move (phase p 1) (p-q%p) q ∈ (List.range b).map (fun j => p*j) := by
  have h := restoreAmount (Nat.le_of_lt (Nat.mod_lt q hp))
  have t := (divideUnique (x := p) (a := 1) hp (Nat.mul_one p)).2
  rw [repeatedPhase hp, phaseForm hp, nestedMod _ _ hp,
    Nat.add_comm (q%p), h, t, Nat.add_zero]
  have z : ∀ (ls : Support), q/p ∈ ls → p*(q/p) ∈ ls.map (fun j => p*j) := by
    intro ls m
    induction m with
    | head => exact .head _
    | tail _ _ ih => exact .tail _ ih
  exact z _ (rangePresent (blockIndex l hp))

/-- Split the register into two contiguous halves, ignoring the region
    above the declared length. A zero half needs no further inspection. -/
noncomputable def blockDigits : Nat → Nat → Bool
  | 0, a => Nat.ble (a % 16) 1
  | k+1, a => if Nat.beq a 0 then true else
      blockDigits k (a % scale (rowsPer k)) && blockDigits k (a / scale (rowsPer k))

theorem blockDigitsSound {k a : Nat} (good : blockDigits k a = true) :
    SingleDigits (rowsPer k) a := by
  intro i hi
  induction k generalizing i a with
  | zero =>
    have e : i = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.zero_le _)
    subst i
    change a / 1 % 16 ≤ 1
    rw [divideByOne]
    exact Nat.le_of_ble_eq_true good
  | succ k ih =>
    rw [blockDigits] at good
    cases t : Nat.beq a 0 with
    | true =>
      rw [Nat.eq_of_beq_eq_true t, placeZero]
      exact Nat.zero_le _
    | false =>
      rw [t] at good
      have z := both good
      cases Nat.lt_or_ge i (rowsPer k) with
      | inl l =>
        rw [← placeBelow _ l]
        exact ih z.1 _ l
      | inr l =>
        rw [placeAcross _ l]
        apply ih z.2
        apply cancelOffset (d := rowsPer k)
        rw [Nat.succ_add, restoreAmount l]
        exact hi

abbrev Pattern := Support → Nat → Bool

noncomputable def sampleBlock (p k a : Nat) (test : Pattern) (r : Support) (b : Nat) : Bool :=
  Nat.beq (tally p a r) b &&
  batch p (fun i => !(oddCount (place b i) ^^ test r i)) k

noncomputable def testBlocks (p k a : Nat) (test : Pattern) : Rows → List Nat → Bool
  | [], _ => true
  | r :: rs, ys =>
    match ys with
    | [] => false
    | b :: bs => sampleBlock p k a test r b && testBlocks p k a test rs bs

theorem sameRead {a b : Bool} (h : (!(a ^^ b)) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem matchBlock {n p k a : Nat} {test : Pattern} {roots : Rows} {bs : List Nat}
    (digits : SingleDigits n a) (dom : ∀ r, r ∈ cyclic p roots → Inside n r)
    (wt : Weight 8 roots) (ok : testBlocks p k a test roots bs = true)
    {r : Support} (hr : r ∈ roots) {i : Nat} (hi : i < p) :
    parity (readPlace a) (shifted p i r) = test r i := by
  have get {us : Rows} (h : r ∈ us) (v : List Nat) (t : testBlocks p k a test us v = true) :
      ∃ b, sampleBlock p k a test r b = true := by
    induction h generalizing v with
    | head =>
      cases v with
      | nil => cases t
      | cons b vs => exact ⟨b,(both t).1⟩
    | tail _ _ ih =>
      cases v with
      | nil => cases t
      | cons b vs => exact ih _ (both t).2
  obtain ⟨b,h⟩ := get hr bs ok
  have t := both h
  have c := tallyCorrect (xs := r) digits
    (fun j hj => dom _ (shiftPresent hr hj)) (Nat.le_of_eq (wt r hr).1) i hi
  rw [← c.2, Nat.eq_of_beq_eq_true t.1]
  exact sameRead (batchSound t.2 i hi)

noncomputable def quietPattern : Pattern := fun _ _ => false
noncomputable def onePattern (x : Support) : Pattern := fun r i => equalRow r x && Nat.beq i 0

theorem quietRegister {n p k a : Nat} {roots : Rows} {bs : List Nat}
    (digits : SingleDigits n a) (dom : ∀ r, r ∈ cyclic p roots → Inside n r)
    (wt : Weight 8 roots) (ok : testBlocks p k a quietPattern roots bs = true) :
    Silent (cyclic p roots) (readPlace a) := by
  intro x hx
  obtain ⟨r, hr, i, hi, e⟩ := cyclicSource hx
  rw [← e]
  exact matchBlock digits dom wt ok hr hi

theorem unitRegister {n p k a : Nat} {roots : Rows} {bs : List Nat} {x : Support}
    (digits : SingleDigits n a) (dom : ∀ r, r ∈ cyclic p roots → Inside n r)
    (wt : Weight 8 roots) (head : parity (readPlace a) x = true)
    (ok : testBlocks p k a (onePattern x) roots bs = true) :
    UnitResponse (cyclic p roots) x (readPlace a) := by
  refine ⟨head,?_⟩
  intro y hy odd
  obtain ⟨r,hr,i,hi,e⟩ := cyclicSource hy
  rw [← e,matchBlock digits dom wt ok hr hi] at odd
  have c := both odd
  rw [← e, Nat.eq_of_beq_eq_true c.2, shiftZero (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)]
  exact rowMatch _ _ c.1

theorem scatterReading (r : Support) {xs : Support} (h : Distinct xs) :
    parity (readPlace (scatter xs)) r = parity (vector xs) r := by
  induction r with
  | nil => rfl
  | cons q qs ih =>
    change (readPlace (scatter xs) q ^^ _) = (vector xs q ^^ _)
    rw [(scatterDigits h q).2.1, ih]

theorem silentSupport {n p k : Nat} {xs : Support} {roots : Rows} (bs : List Nat)
    (dist : Distinct xs) (dom : ∀ r, r ∈ cyclic p roots → Inside n r)
    (wt : Weight 8 roots) (ok : testBlocks p k (scatter xs) quietPattern roots bs = true) :
    Silent (cyclic p roots) (vector xs) := by
  intro r hr
  rw [← scatterReading r dist]
  exact quietRegister (fun q _ => (scatterDigits dist q).1) dom wt ok r hr

abbrev Reading := Nat × List Nat

noncomputable def testUnit (n p k width : Nat) (roots : Rows) (r : Support) (v : Reading) : Bool :=
  (Nat.ble n (rowsPer width) && blockDigits width v.1) &&
   (parity (readPlace v.1) r && testBlocks p k v.1 (onePattern r) roots v.2)

noncomputable def testReadings (n p k width : Nat) (roots : Rows) : Rows → List Reading → Bool
 | [], _ => true
 | r :: rs, vs =>
   match vs with
   | [] => false
   | v :: tail => testUnit n p k width roots r v && testReadings n p k width roots rs tail

theorem unitResponses {n p k w : Nat} {roots : Rows} {vs : List Reading}
    (dom : ∀ r, r ∈ cyclic p roots → Inside n r) (wt : Weight 8 roots)
    (ok : testReadings n p k w roots roots vs = true) :
    ∀ x, x ∈ roots → ∃ t, UnitResponse (cyclic p roots) x t := by
  intro x hx
  have get {us : Rows} (h : x ∈ us) (v : List Reading)
      (t : testReadings n p k w roots us v = true) : ∃ b, testUnit n p k w roots x b = true := by
    induction h generalizing v with
    | head =>
      cases v with
      | nil => cases t
      | cons b xs => exact ⟨b, (both t).1⟩
    | tail _ _ ih =>
      cases v with
      | nil => cases t
      | cons b xs => exact ih _ (both t).2
  obtain ⟨v,hv⟩ := get hx vs ok
  have a := both (both hv).1
  have b := both (both hv).2
  exact ⟨readPlace v.1, unitRegister
    (fun q hq => blockDigitsSound a.2 q (Nat.lt_of_lt_of_le hq (Nat.le_of_ble_eq_true a.1)))
    dom wt b.1 b.2⟩

abbrev Offsets := List (Nat × Nat)

noncomputable def tag (p : Nat) (keys : Offsets) (r : Support) : Nat :=
  look (incidenceKey p r) 0 keys

noncomputable def serial (p : Nat) (keys : Offsets) (r : Support) : Nat :=
  match r with
  | [] => 0
  | q :: _ => tag p keys r + q%p

noncomputable def zeroOrigin (p : Nat) (r : Support) : Bool :=
  match r with
  | [] => false
  | q :: _ => Nat.beq (q%p) 0

noncomputable def tagTest (p : Nat) (keys : Offsets) : Nat → Rows → Bool
  | _, [] => true
  | j, x :: xs =>
    (zeroOrigin p x && Nat.beq (tag p keys x) j) && tagTest p keys (j+p) xs

theorem sameTag {p : Nat} (hp : 0 < p) (keys : Offsets) (i : Nat) (x : Support) :
    tag p keys (shifted p i x) = tag p keys x := by
  have a : incidenceKey p (shifted p i x) = incidenceKey p x := by
    induction x with
    | nil => rfl
    | cons q qs ih =>
      change phase p i q / p + 16 * incidenceKey p (shifted p i qs) =
        q / p + 16 * incidenceKey p qs
      rw [(phaseParts hp i q).1, ih]
  unfold tag
  rw [a]

theorem serialShift {p i : Nat} {x : Support} (keys : Offsets) (hi : i < p)
    (hx : zeroOrigin p x = true) :
    serial p keys (shifted p i x) = tag p keys x + i := by
  have hp := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  cases x with
  | nil => cases hx
  | cons q qs =>
    change tag p keys (shifted p i (q :: qs)) + phase p i q % p = _
    rw [sameTag hp, (phaseParts hp i q).2, nestedMod _ i hp,
      Nat.eq_of_beq_eq_true (show Nat.beq (q%p) 0 = true from hx), Nat.zero_add, (smallParts hi).2]

theorem labelBlocks {p offset : Nat} {keys : Offsets} {roots : Rows}
    (test : tagTest p keys offset roots = true) :
    numbered (serial p keys) offset (cyclic p roots) = true := by
  induction roots generalizing offset with
  | nil => rfl
  | cons x xs ih =>
    have u := both (both test).1
    have e := Nat.eq_of_beq_eq_true u.2
    let row := fun i => shifted p i x
    let follow := cyclic p xs
    have walk (k : Nat) (ls : Support) (h : k ≤ p)
        (next : numbered (serial p keys) (offset+k) (ls.map row ++ follow) = true) :
        numbered (serial p keys) offset ((List.range.loop k ls).map row ++ follow) = true := by
      induction k generalizing ls with
      | zero => exact next
      | succ k prev =>
        apply prev (k :: ls) (Nat.le_of_succ_le h)
        have y : serial p keys (row k) = offset+k := (serialShift keys h u.1).trans
          (congrArg (fun z => z+k) e)
        change (Nat.beq (serial p keys (row k)) (offset+k) &&
          numbered _ (offset+k+1) (ls.map row ++ follow)) = true
        rw [Nat.add_succ] at next
        rw [y, sameBit, next]
        rfl
    exact walk p [] (Nat.le_refl _) (ih (both test).2)

theorem cyclicSize (p : Nat) (roots : Rows) : (cyclic p roots).length = p * roots.length := by
  induction roots with
  | nil => rfl
  | cons x xs ih =>
    let row := fun i => shifted p i x
    let follow := cyclic p xs
    have lengths (ls : Support) : (ls.map row ++ follow).length = ls.length + follow.length := by
      induction ls with
      | nil => exact (Nat.zero_add _).symm
      | cons q qs prev =>
        change (qs.map row ++ follow).length + 1 = qs.length+1+follow.length
        rw [prev, Nat.succ_add]
    have count (k : Nat) (ls : Support) :
        (List.range.loop k ls).length = ls.length + k := by
      induction k generalizing ls with
      | zero => rfl
      | succ k prev =>
        have t := prev (k :: ls)
        change (List.range.loop k (k :: ls)).length = ls.length+(k+1)
        rw [t]
        exact Nat.succ_add _ _
    have h : (List.range p).length = p := by
      have z : (List.range p).length = 0+p := count p []
      rw [Nat.zero_add] at z
      exact z
    change ((List.range p).map row ++ follow).length = p * (xs.length+1)
    change follow.length = _ at ih
    rw [lengths, h, ih, Nat.mul_succ, Nat.add_comm]

structure Seeds (n : Nat) (rs : Rows) : Prop where
  inside : ∀ x, x ∈ rs → Inside n x
  weight : Weight 8 rs

theorem memberBounds {p b : Nat} {roots : Rows} (hp : 0 < p) (law : Seeds (p*b) roots) :
    ∀ x, x ∈ cyclic p roots → Inside (p*b) x :=
  fun _ m => (periodStable hp law.inside _ m).1

theorem rowsWeight {p b : Nat} {roots : Rows} (hp : 0 < p) (law : Seeds (p*b) roots) :
    Weight 8 (cyclic p roots) :=
  orbitWeight (periodExchange hp b) law.weight law.inside (periodGenerated hp _)

theorem rowsRank {p b k w : Nat} (keys : Offsets) (vs : List Reading) {roots : Rows}
    (hp : 0 < p) (law : Seeds (p*b) roots)
    (tags : tagTest p keys 0 roots = true)
    (ok : testReadings (p*b) p k w roots roots vs = true) :
    Independent (cyclic p roots) :=
  independentRows _ (numberedDistinct (labelBlocks tags))
    (allUnits (periodExchange hp b) (periodStable hp law.inside) law.inside (periodGenerated hp _)
      (unitResponses (memberBounds hp law) law.weight ok))

noncomputable def testPairs (p k : Nat) (other : Rows) : Rows → List (List Nat) → Bool
 | [], _ => true
 | x :: xs, vs =>
   match vs with
   | [] => false
   | v :: tail =>
     testBlocks p k (scatter x) quietPattern other v && testPairs p k other xs tail

theorem rowsCommute {p b k : Nat} (table : List (List Nat)) {xs zs : Rows}
    (hp : 0 < p) (left : Seeds (p*b) xs) (right : Seeds (p*b) zs)
    (ok : testPairs p k zs xs table = true) :
    OrbitOrthogonal (cyclic p xs) (cyclic p zs) := by
  apply fullPairs (periodExchange hp b) (periodStable hp right.inside) left.inside
    (periodGenerated hp xs)
  intro x hx
  have get {us : Rows} (m : x ∈ us) (v : List (List Nat)) (t : testPairs p k zs us v = true) :
      ∃ s, testBlocks p k (scatter x) quietPattern zs s = true := by
    induction m generalizing v with
    | head =>
      cases v with
      | nil => cases t
      | cons a as => exact ⟨a,(both t).1⟩
    | tail _ _ ih =>
      cases v with
      | nil => cases t
      | cons a as => exact ih _ (both t).2
  obtain ⟨s,u⟩ := get hx table ok
  exact silentSupport s (left.weight x hx).2 (memberBounds hp right) right.weight u

noncomputable def testDetector (n p k w : Nat) (same other : Rows) (u : Support)
    (vs : List Nat) (a : Reading) : Bool :=
  testBlocks p k (scatter u) quietPattern other vs &&
   ((Nat.ble n (rowsPer w) && blockDigits w a.1) &&
   (testBlocks p k a.1 quietPattern same a.2 && parity (readPlace a.1) u))

theorem rowsDetector {p b k w d : Nat} (vs : List Nat) (a : Reading)
    {xs zs : Rows} {u : Support} (hp : 0 < p) (left : Seeds (p*b) xs) (right : Seeds (p*b) zs)
    (ord : ordered (p*b) 0 u = true) (len : u.length = d)
    (check : testDetector (p*b) p k w xs zs u vs a = true) :
    Detector (p*b) d (cyclic p xs) (cyclic p zs) u := by
  have h := both check
  have hit := silentSupport vs (orderedFacts ord).2.2 (memberBounds hp right) right.weight h.1
  have digits := both (both h.2).1
  have response := both (both h.2).2
  have small : SingleDigits (p*b) a.1 := fun q hq =>
    blockDigitsSound digits.2 q (Nat.lt_of_lt_of_le hq (Nat.le_of_ble_eq_true digits.1))
  have quiet := quietRegister small (memberBounds hp left) left.weight response.1
  refine ⟨ord,len,hit,oddSeparates _ _ _ quiet response.2,?_⟩
  intro r hr
  exact (readParity (vector u) r).trans (hit r hr)

theorem rowsLower {p b t : Nat} (book : Advice) {roots : Rows} (hp : 0 < p)
    (law : Seeds (p*b) roots)
    (checked : every (checkAt (pointed p roots) t book) ((List.range b).map (fun i => p*i)) = true) :
    KernelBound (p*b) (t+2) (cyclic p roots) := by
  let f := phase p 1
  have perm := periodExchange hp b
  have stable := periodStable hp law.inside
  let anchors := (List.range b).map (fun i => p*i)
  intro w ne dom distinct null
  cases w with
  | nil => exact False.elim (ne rfl)
  | cons q xs =>
    have turn (j : Nat) (u : Nat) (ys : Support) (d : Inside (p*b) (u :: ys))
        (a : Distinct (u :: ys)) (h : NullWord (cyclic p roots) (u :: ys))
        (hit : move f j u ∈ anchors) : t+1 ≤ ys.length := by
      induction j generalizing u ys with
      | zero =>
        exact branchSound (pointed p roots) t u (look u ((0,0),[]) book) ys a
          (readShift h) (holdsAt (f := checkAt (pointed p roots) t book) checked hit)
      | succ j ih =>
        have step := ih (f u) (ys.map f) (mapInside perm d) (moveDistinct perm d a)
          (shiftNull perm stable d h) hit
        have len (zs : Support) : (zs.map f).length = zs.length := by
          induction zs with
          | nil => rfl
          | cons z zs prev => exact congrArg Nat.succ prev
        rw [len] at step
        exact step
    exact Nat.succ_le_succ (turn _ q xs dom distinct null (startsAt hp (dom _ (.head _))))

theorem periodicDisplay (p : Nat) (xs zs : Rows) {k n hi lo : Nat} {u v : Support}
    (size : p*xs.length + p*zs.length + k = n)
    (ortho : OrbitOrthogonal (cyclic p xs) (cyclic p zs))
    (px : Weight 8 (cyclic p xs)) (pz : Weight 8 (cyclic p zs))
    (rx : Independent (cyclic p xs)) (rz : Independent (cyclic p zs))
    (lx : KernelBound n lo (cyclic p xs)) (lz : KernelBound n lo (cyclic p zs))
    (ux : Detector n hi (cyclic p xs) (cyclic p zs) u)
    (uz : Detector n hi (cyclic p zs) (cyclic p xs) v) :
    Presentation n k 8 lo hi (cyclic p xs) (cyclic p zs) u v :=
  present ortho px pz rx rz (by rw [cyclicSize, cyclicSize]; exact size) lx lz ux uz
/-- Each row has a different label. A site outside the two named
    positions must carry the label of every row in which it occurs. -/
noncomputable def labeled (q r : Nat) (paint : Nat → Nat) : Rows → Bool
  | [] => true
  | v :: vs =>
    every (fun x => Nat.beq x q || Nat.beq x r || Nat.beq (paint x) vs.length) v &&
      labeled q r paint vs

theorem verifyAll {α : Type} {f : α → Bool} {xs : List α}
    (h : ∀ a, a ∈ xs → f a = true) : every f xs = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (f a && every f xs) = true
    rw [h a (.head _), ih (fun x m => h x (.tail _ m))]
    rfl

theorem avoidsOfMiss {q : Nat} {xs : Support} (miss : q ∉ xs) : avoids q xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have off : Nat.beq x q = false := by
      cases h : Nat.beq x q with
      | false => rfl
      | true =>
        have e := Nat.eq_of_beq_eq_true h
        exact False.elim (miss (e ▸ (show x ∈ x :: xs from .head _)))
    change (!Nat.beq x q && avoids q xs) = true
    rw [off, ih (fun m => miss (.tail _ m))]
    rfl

theorem labelRange {q r x : Nat} {paint : Nat → Nat} {rows : Rows}
    (ok : labeled q r paint rows = true) (a : Nat.beq x q = false) (b : Nat.beq x r = false)
    (v : Support) (h : v ∈ rows) (m : x ∈ v) : paint x < rows.length := by
  induction h with
  | head =>
    have t := holdsAt (both ok).1 m
    rw [a, b] at t
    have e := Nat.eq_of_beq_eq_true t
    rw [e]
    exact Nat.lt_succ_self _
  | tail u _ ih => exact Nat.lt_succ_of_lt (ih (both ok).2)

theorem labelsSeparate {q r : Nat} {paint : Nat → Nat} {rows : Rows}
    (ok : labeled q r paint rows = true) : separated q r rows = true := by
  induction rows with
  | nil => rfl
  | cons v vs ih =>
    have rest := (both ok).2
    have step : every (fun x => Nat.beq x q || Nat.beq x r || every (avoids x) vs) v = true := by
      apply verifyAll
      intro x m
      have t := holdsAt (both ok).1 m
      cases a : Nat.beq x q with
      | true => rfl
      | false =>
        cases b : Nat.beq x r with
        | true => rfl
        | false =>
          rw [a, b] at t
          have e := Nat.eq_of_beq_eq_true t
          change every (avoids x) vs = true
          apply verifyAll
          intro w hw
          apply avoidsOfMiss
          intro hx
          exact Nat.ne_of_lt (labelRange rest a b w hw hx) e
    unfold separated
    rw [step, ih rest]
    rfl

/-- Only the evaluated labels matter. A residue and a short packed
    list of two-bit values specify a function for the finite check. -/
abbrev PaintBook := List (Nat × List (Nat × Nat × Nat))

noncomputable def readColor (h : Nat × Nat) (x : Nat) : Nat :=
  Nat.shiftRight h.2 (2 * (x % h.1)) % 4

noncomputable def coloredGap (k q r : Nat) (a : Nat × Nat) (us : Rows) : Bool :=
  (Nat.ble k us.length && every (fun u => vector u q ^^ vector u r) us) &&
  labeled q r (readColor a) us

noncomputable def coloredPivot (row : Index → Support) (k q : Nat) (b : Index × Branches)
    (ps : List (Nat × Nat × Nat)) : Bool :=
  let v := row b.1
  vector v q && every (fun r =>
    if Nat.beq r q then true else
      coloredGap k q r (look r (0,0) ps) ((look r [] b.2).map row)) v

theorem uncolor {row : Index → Support} {k q : Nat} {b : Index × Branches}
    {ps : List (Nat × Nat × Nat)} (h : coloredPivot row k q b ps = true) :
    branching row k q b = true := by
  have t := both h
  unfold branching
  dsimp only
  rw [t.1]
  change every _ _ = true
  apply verifyAll
  intro r hr
  have hx := holdsAt t.2 hr
  cases e : Nat.beq r q with
  | true => rfl
  | false =>
    rw [e] at hx
    have split := both hx
    unfold gapTest
    rw [split.1, labelsSeparate split.2]
    rfl

noncomputable def coloredTest (row : Index → Support) (k : Nat) (book : Advice) (colors : PaintBook)
    (q : Nat) : Bool := coloredPivot row k q (look q ((0,0),[]) book) (look q [] colors)

theorem coloredLower {p b t : Nat} (book : Advice) (colors : PaintBook)
    {roots : Rows} (hp : 0 < p) (law : Seeds (p*b) roots)
    (tested : every (coloredTest (pointed p roots) t book colors)
      ((List.range b).map (fun i => p*i)) = true) :
    KernelBound (p*b) (t+2) (cyclic p roots) :=
  rowsLower book hp law (verifyAll (fun q m => by
    have seen := holdsAt tested m
    exact uncolor (ps := look q [] colors) seen))

noncomputable def array378PatternX : Rows :=
  [[0, 27, 54, 81, 108, 135, 270, 297],
    [0, 53, 122, 148, 162, 189, 273, 304],
    [0, 31, 163, 193, 216, 243, 324, 351],
    [54, 83, 187, 212, 282, 315, 344, 372],
    [54, 86, 123, 153, 228, 249, 343, 376],
    [0, 29, 79, 85, 134, 138, 229, 254]]

noncomputable def array378BookX : Advice :=
  [(0, (0,0),
       [(27, [(1,0), (1,1), (5,0)]),
        (54, [(1,0), (2,0), (3,0)]),
        (81, [(1,0), (2,0), (3,25)]),
        (108, [(1,0), (1,13), (2,0)]),
        (135, [(1,0), (1,14), (2,0)]),
        (270, [(1,0), (1,24), (2,0)]),
        (297, [(1,0), (1,20), (2,0)])]),
    (27, (0,0),
       [(0, [(1,0), (1,1), (5,0)]),
        (54, [(1,1), (2,23), (3,0)]),
        (81, [(1,1), (2,23), (3,25)]),
        (108, [(1,1), (1,13), (2,23)]),
        (135, [(1,1), (1,14), (2,23)]),
        (270, [(1,1), (1,24), (3,15)]),
        (297, [(1,1), (1,20), (2,23)])]),
    (54, (0,0),
       [(0, [(1,0), (2,0), (3,0)]),
        (27, [(1,1), (2,23), (3,0)]),
        (81, [(3,0), (3,25), (4,0)]),
        (108, [(1,13), (3,0), (4,0)]),
        (135, [(1,14), (3,0), (4,0)]),
        (270, [(1,24), (3,0), (3,15)]),
        (297, [(1,20), (3,0), (3,9)])]),
    (81, (0,0),
       [(0, [(1,0), (2,0), (3,25)]),
        (27, [(1,1), (2,23), (3,25)]),
        (54, [(3,0), (3,25), (4,0)]),
        (108, [(1,13), (3,25), (4,12)]),
        (135, [(1,14), (3,25), (4,9)]),
        (270, [(1,24), (3,15), (3,25)]),
        (297, [(1,20), (3,9), (3,25)])]),
    (108, (0,0),
       [(0, [(1,0), (1,13), (2,0)]),
        (27, [(1,1), (1,13), (2,23)]),
        (54, [(1,13), (3,0), (4,0)]),
        (81, [(1,13), (3,25), (4,12)]),
        (135, [(1,13), (1,14), (4,9)]),
        (270, [(1,13), (1,24), (4,12)]),
        (297, [(1,13), (1,20), (3,9)])]),
    (135, (0,0),
       [(0, [(1,0), (1,14), (2,0)]),
        (27, [(1,1), (1,14), (2,23)]),
        (54, [(1,14), (3,0), (4,0)]),
        (81, [(1,14), (3,25), (4,9)]),
        (108, [(1,13), (1,14), (4,9)]),
        (270, [(1,14), (1,24), (3,15)]),
        (297, [(1,14), (1,20), (3,9)])]),
    (162, (1,0),
       [(0, [(0,0), (2,0), (2,26)]),
        (53, [(0,26), (2,22), (5,24)]),
        (122, [(0,14), (2,26), (4,26)]),
        (148, [(0,13), (2,26), (3,2)]),
        (189, [(2,23), (2,26), (3,4)]),
        (273, [(0,3), (3,2), (3,18)]),
        (304, [(0,7), (2,26), (3,2)])]),
    (189, (3,4),
       [(58, [(0,4), (1,0), (2,23)]),
        (87, [(0,6), (1,0), (2,23)]),
        (164, [(1,0), (1,2), (2,1)]),
        (286, [(0,16), (1,0), (1,13)]),
        (319, [(0,22), (1,0), (1,15)]),
        (348, [(1,0), (2,23), (2,24)]),
        (376, [(1,0), (2,23), (2,25)])]),
    (216, (4,15),
       [(69, [(0,15), (2,0), (3,15)]),
        (101, [(0,20), (2,0), (3,18)]),
        (111, [(0,3), (1,16), (2,0)]),
        (141, [(0,6), (1,20), (2,0)]),
        (264, [(2,0), (2,21), (5,10)]),
        (331, [(2,0), (2,7), (3,14)]),
        (364, [(2,0), (2,13), (3,19)])]),
    (243, (4,21),
       [(75, [(0,21), (2,0), (3,21)]),
        (107, [(0,26), (2,0), (3,24)]),
        (117, [(0,9), (1,22), (2,0)]),
        (147, [(0,12), (1,26), (2,0)]),
        (222, [(2,0), (2,6), (5,16)]),
        (337, [(2,0), (2,13), (3,20)]),
        (370, [(2,0), (2,19), (3,25)])]),
    (270, (0,0),
       [(0, [(1,0), (1,24), (2,0)]),
        (27, [(1,1), (1,24), (3,15)]),
        (54, [(1,24), (3,0), (3,15)]),
        (81, [(1,24), (3,15), (3,25)]),
        (108, [(1,13), (1,24), (4,12)]),
        (135, [(1,14), (1,24), (3,15)]),
        (297, [(1,20), (1,24), (3,9)])]),
    (297, (0,0),
       [(0, [(1,0), (1,20), (2,0)]),
        (27, [(1,1), (1,20), (2,23)]),
        (54, [(1,20), (3,0), (3,9)]),
        (81, [(1,20), (3,9), (3,25)]),
        (108, [(1,13), (1,20), (3,9)]),
        (135, [(1,14), (1,20), (3,9)]),
        (270, [(1,20), (1,24), (3,9)])]),
    (324, (4,8),
       [(62, [(0,8), (2,0), (3,7)]),
        (94, [(0,13), (2,0), (3,7)]),
        (131, [(0,23), (1,9), (2,0)]),
        (161, [(0,26), (1,13), (2,0)]),
        (236, [(2,0), (2,20), (3,7)]),
        (257, [(2,0), (2,14), (3,7)]),
        (357, [(2,0), (2,6), (3,7)])]),
    (351, (4,2),
       [(56, [(0,2), (2,0), (3,2)]),
        (88, [(0,7), (2,0), (3,5)]),
        (125, [(0,17), (1,3), (2,0)]),
        (155, [(0,20), (1,7), (2,0)]),
        (230, [(2,0), (2,14), (3,6)]),
        (251, [(2,0), (2,8), (3,6)]),
        (345, [(2,0), (2,21), (3,1)])])]

noncomputable def layout378X : Rows := cyclic 27 array378PatternX

noncomputable def layout378WordX : Support := [17, 69, 110, 116, 157, 170, 177, 179, 217, 225, 232, 238, 265, 305, 309, 319, 326, 335, 346, 355, 364]

noncomputable def array378PatternZ : Rows :=
  [[0, 31, 54, 85, 122, 153, 284, 315],
    [0, 30, 108, 138, 162, 193, 290, 317],
    [0, 27, 163, 189, 227, 254, 348, 375],
    [54, 87, 188, 213, 270, 303, 344, 376],
    [54, 82, 109, 135, 237, 262, 343, 372],
    [0, 52, 79, 81, 121, 148, 216, 264]]

noncomputable def array378BookZ : Advice :=
  [(0, (0,0),
       [(31, [(1,0), (1,1), (5,0)]),
        (54, [(1,0), (2,0), (3,0)]),
        (85, [(1,0), (2,0), (3,25)]),
        (122, [(1,0), (1,14), (2,0)]),
        (153, [(1,0), (1,15), (2,0)]),
        (284, [(1,0), (1,21), (2,0)]),
        (315, [(1,0), (1,25), (2,0)])]),
    (27, (0,23),
       [(23, [(1,23), (1,24), (5,2)]),
        (77, [(1,24), (2,0), (3,23)]),
        (81, [(1,24), (2,0), (3,21)]),
        (118, [(1,10), (1,24), (2,0)]),
        (149, [(1,11), (1,24), (2,0)]),
        (280, [(1,17), (1,24), (2,0)]),
        (311, [(1,21), (1,24), (2,0)])]),
    (54, (0,0),
       [(0, [(1,0), (2,0), (3,0)]),
        (31, [(1,1), (2,4), (3,0)]),
        (85, [(3,0), (3,25), (4,0)]),
        (122, [(1,14), (3,0), (4,0)]),
        (153, [(1,15), (3,0), (4,0)]),
        (284, [(1,21), (3,0), (3,14)]),
        (315, [(1,25), (3,0), (3,12)])]),
    (81, (0,23),
       [(23, [(1,23), (2,23), (3,21)]),
        (27, [(1,24), (2,0), (3,21)]),
        (77, [(3,21), (3,23), (4,23)]),
        (118, [(1,10), (3,21), (4,9)]),
        (149, [(1,11), (3,21), (4,14)]),
        (280, [(1,17), (3,10), (3,21)]),
        (311, [(1,21), (3,8), (3,21)])]),
    (108, (0,13),
       [(13, [(1,0), (1,13), (2,13)]),
        (44, [(1,0), (1,14), (2,17)]),
        (67, [(1,0), (3,13), (4,13)]),
        (98, [(1,0), (3,11), (4,16)]),
        (139, [(1,0), (1,1), (4,4)]),
        (270, [(1,0), (1,7), (3,0)]),
        (301, [(1,0), (1,11), (3,25)])]),
    (135, (0,9),
       [(9, [(1,9), (1,24), (2,9)]),
        (40, [(1,10), (1,24), (2,13)]),
        (63, [(1,24), (3,9), (4,0)]),
        (94, [(1,24), (3,7), (4,0)]),
        (131, [(1,23), (1,24), (4,0)]),
        (293, [(1,3), (1,24), (3,23)]),
        (297, [(1,7), (1,24), (3,21)])]),
    (162, (1,0),
       [(0, [(0,0), (2,0), (2,26)]),
        (30, [(0,26), (2,3), (3,1)]),
        (108, [(0,13), (2,26), (3,1)]),
        (138, [(0,12), (2,26), (3,1)]),
        (193, [(2,4), (2,26), (3,1)]),
        (290, [(0,6), (2,26), (3,1)]),
        (317, [(0,2), (2,26), (3,1)])]),
    (189, (1,23),
       [(23, [(0,23), (2,23), (3,3)]),
        (53, [(0,22), (2,0), (2,26)]),
        (131, [(0,9), (2,0), (3,3)]),
        (161, [(0,8), (2,0), (3,3)]),
        (185, [(2,0), (2,22), (3,3)]),
        (286, [(0,2), (2,0), (3,3)]),
        (313, [(0,25), (2,0), (3,3)])]),
    (216, (2,16),
       [(16, [(0,16), (1,16), (4,6)]),
        (43, [(0,12), (1,13), (4,6)]),
        (179, [(1,17), (3,18), (4,6)]),
        (205, [(1,12), (3,19), (4,6)]),
        (243, [(4,6), (4,8), (5,0)]),
        (337, [(3,20), (4,6), (4,21)]),
        (364, [(3,15), (4,6), (4,19)])]),
    (243, (5,6),
       [(6, [(0,6), (1,6), (2,6)]),
        (31, [(0,0), (1,1), (2,4)]),
        (58, [(0,4), (2,16), (3,4)]),
        (87, [(0,2), (2,16), (3,0)]),
        (127, [(0,5), (1,19), (2,16)]),
        (154, [(0,1), (1,16), (4,8)]),
        (222, [(2,16), (2,22), (4,8)])]),
    (270, (0,13),
       [(13, [(1,7), (1,13), (2,13)]),
        (44, [(1,7), (1,14), (2,17)]),
        (67, [(1,7), (3,0), (3,13)]),
        (98, [(1,7), (3,0), (3,11)]),
        (108, [(1,0), (1,7), (3,0)]),
        (139, [(1,1), (1,7), (3,0)]),
        (301, [(1,7), (1,11), (3,0)])]),
    (297, (0,9),
       [(9, [(1,7), (1,9), (2,9)]),
        (40, [(1,7), (1,10), (2,13)]),
        (63, [(1,7), (3,9), (3,21)]),
        (94, [(1,7), (3,7), (3,21)]),
        (131, [(1,7), (1,23), (3,21)]),
        (135, [(1,7), (1,24), (3,21)]),
        (293, [(1,3), (1,7), (3,21)])]),
    (324, (2,3),
       [(3, [(0,3), (1,3), (3,7)]),
        (30, [(0,26), (1,0), (4,8)]),
        (166, [(1,4), (3,5), (3,7)]),
        (192, [(1,26), (3,6), (3,7)]),
        (230, [(3,7), (4,8), (4,20)]),
        (257, [(3,7), (4,8), (4,22)]),
        (351, [(3,2), (3,7), (4,6)])]),
    (351, (2,3),
       [(3, [(0,3), (1,3), (3,2)]),
        (30, [(0,26), (1,0), (3,2)]),
        (166, [(1,4), (3,2), (3,5)]),
        (192, [(1,26), (3,2), (3,6)]),
        (230, [(3,2), (4,6), (4,20)]),
        (257, [(3,2), (4,6), (4,22)]),
        (324, [(3,2), (3,7), (4,6)])])]

noncomputable def layout378Z : Rows := cyclic 27 array378PatternZ

noncomputable def layout378WordZ : Support := [26, 68, 81, 95, 121, 148, 161, 162, 175, 186, 216, 228, 243, 270, 330, 331, 343, 357, 358, 370, 374]

theorem Code378SeedsX : Seeds 378 array378PatternX :=
  ⟨smallRows (Eq.refl true), weightSound _ _ (Eq.refl true)⟩

noncomputable def Code378LabelsX : PaintBook :=
  [(0, [(27, 54, 0x800000600600180000060000186),
         (54, 58, 0x8006018001240000040a0402040),
         (81, 53, 0x2080146000000200021182),
         (108, 42, 0x62500000680004a04000),
         (135, 23, 0x24450608808),
         (270, 42, 0x22400001285000a14040),
         (297, 36, 0x40400092a20184610)]),
   (27, [(0, 54, 0x800000600600180000060000186),
         (54, 36, 0x608890241808),
         (81, 43, 0x8201001422610010248),
         (108, 27, 0x100101a5020208),
         (135, 61, 0x100100490000208001001400800a),
         (270, 57, 0x18201000804001028140080408),
         (297, 51, 0x20900058000400098004200408)]),
   (54, [(0, 58, 0x8006018001240000040a0402040),
         (27, 36, 0x608890241808),
         (81, 25, 0x218486128500),
         (108, 60, 0x8000211880010000600849004000),
         (135, 71, 0x140009000000040220204000000421000080),
         (270, 52, 0x20000800016002100080010940),
         (297, 55, 0x621100008100122810004800)]),
   (81, [(0, 53, 0x2080146000000200021182),
         (27, 43, 0x8201001422610010248),
         (54, 25, 0x218486128500),
         (108, 54, 0x801904280000004401208100000),
         (135, 47, 0x506028140001000a4000800),
         (270, 51, 0x21608000080012101800080040),
         (297, 42, 0x8400180100610a0010204)]),
   (108, [(0, 42, 0x62500000680004a04000),
         (27, 27, 0x100101a5020208),
         (54, 60, 0x8000211880010000600849004000),
         (81, 54, 0x801904280000004401208100000),
         (135, 65, 0x180000190180008060000018018000),
         (270, 39, 0x1101009008408812),
         (297, 81, 0x20020000001000010508280100000010008000000)]),
   (135, [(0, 23, 0x24450608808),
         (27, 61, 0x100100490000208001001400800a),
         (54, 71, 0x140009000000040220204000000421000080),
         (81, 47, 0x506028140001000a4000800),
         (108, 65, 0x180000190180008060000018018000),
         (270, 34, 0x804010005a204a000),
         (297, 19, 0x28410825)]),
   (162, [(0, 32, 0x4081204822088144),
         (53, 59, 0x42008010000620184200010018),
         (122, 72, 0x20010000401000800001010800420000800),
         (148, 27, 0x10000008000040),
         (189, 36, 0x1090800421002000),
         (273, 48, 0x12016002400100082190080),
         (304, 27, 0x10000000008040)]),
   (189, [(58, 40, 0x268101088004000a11),
         (87, 54, 0x400000100180000000010002041),
         (164, 39, 0x448100000020006812),
         (286, 47, 0x801000a100940200205081),
         (319, 40, 0xa040101a00006280011),
         (348, 55, 0xa00110020000840444402000002),
         (376, 44, 0x240202040504200180012)]),
   (216, [(69, 63, 0x2001000002005084002000080040101),
         (101, 27, 0x20000000105),
         (111, 27, 0x404140000090),
         (141, 36, 0x80402010080146410),
         (264, 27, 0x414000000020a),
         (331, 47, 0x2010408400200041024802),
         (364, 53, 0x410000288000004404002202)]),
   (243, [(75, 27, 0x80000000105),
         (107, 27, 0x20000000000105),
         (117, 27, 0x4140000090010),
         (147, 27, 0x14000006001010),
         (222, 27, 0x10520a),
         (337, 39, 0x8108000190006408402),
         (370, 55, 0x898401000008200084444000002)]),
   (270, [(0, 42, 0x22400001285000a14040),
         (27, 57, 0x18201000804001028140080408),
         (54, 52, 0x20000800016002100080010940),
         (81, 51, 0x21608000080012101800080040),
         (108, 39, 0x1101009008408812),
         (135, 34, 0x804010005a204a000),
         (297, 57, 0x10201020004081020140820408)]),
   (297, [(0, 36, 0x40400092a20184610),
         (27, 51, 0x20900058000400098004200408),
         (54, 55, 0x621100008100122810004800),
         (81, 42, 0x8400180100610a0010204),
         (108, 81, 0x20020000001000010508280100000010008000000),
         (135, 19, 0x28410825),
         (270, 57, 0x10201020004081020140820408)]),
   (324, [(62, 36, 0x804060004804020001),
         (94, 35, 0x66000401208021885),
         (131, 27, 0x900101050000),
         (161, 58, 0x1818000040080160202004002004),
         (236, 36, 0x48080018048400042),
         (257, 50, 0x4801000904000025800400a),
         (357, 71, 0x800004008010000500a040080000041082)]),
   (351, [(56, 38, 0x28481081004040a061),
         (88, 54, 0x204040000000008005),
         (125, 27, 0x900101050),
         (155, 18, 0x140904460),
         (230, 34, 0x18084806012404842),
         (251, 46, 0x144068008000408190022),
         (345, 58, 0x100802100218001048000900402)])]

theorem Code378LowerX : KernelBound 378 5 layout378X :=
  coloredLower (p := 27) (b := 14) (t := 3) array378BookX Code378LabelsX
    (Nat.zero_lt_succ _) Code378SeedsX (Eq.refl true)

theorem Code378WeightX : Weight 8 layout378X :=
  rowsWeight (p := 27) (b := 14) (Nat.zero_lt_succ _) Code378SeedsX

noncomputable def rowOffsets1 : Offsets := [(3126080016, 0), (3128316944, 27), (3700979216, 54), (3703207474, 81), (3700970546, 108), (2555654672, 135)]

noncomputable def Code378ReadingsX : List Reading := [
    (0x11001110100100111001001000000100010100111001001100100111111111101110111011101111111111111101110111011101110000110110101010011001011100011011010101001101001110000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x422222222202220222022202221, 0x220222222222222220222022202, 0x22222240402222224004222200, 0x424222422242224224222224222, 0x222224220220242222220222004, 0x220220222000002202202020200]),
    (0x110010111101100001110111011001010001011100011110000010011001100100010001000101110111001100100010001000101110001101110001111111000001101110111000111111101000110100100000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x222002200200020002000202220, 0x220222002200220020002000201, 0x222242222224422224220222222, 0x222222202222422222222222220, 0x204222222422220224222424222, 0x220200022020022022200022222]),
    (0x10011110011000111010011010010011110011011000010110011001100100010001000100110011001100100010001000100110000101111111111111010010100010111111111111100101010000100000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x222002200200020002000200220, 0x220022002200220020002000200, 0x20242244442244222222040221, 0x224220222220222222222202220, 0x222204222202222244424224222, 0x220220202000002022222222222]),
    (0x101100000000010100110110101011000001110100010111010000100010001000100010001000000000010001000100010001000000001110000011011011011100001111000001101101101010000100100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x200020002000200020002000000, 0x200000020002000200020002000, 0x224220002222222222242220202, 0x22202020202220220202222201, 0x422022002222222022024222222, 0x220222000020022200000220220]),
    (0x10000100110111001101101011110101101100100011001000000111011101100110011001100110011011101100110011001100110100001000010000111001011101000100001000011101101110110000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x222022202200220022002200220, 0x220022022202220220022002200, 0x220202202220222224204222222, 0x222222222222222222224222222, 0x222222222222200220222222223, 0x220220222022000020000200002]),
    (0x11111010010000111010110000100001000111101011001010010100010001000100010001000000000010001000100010001000000001100000100011001011001010110000010001110101000101000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x200020002000200020002000000, 0x200000020002000200020002000, 0x222222020222222224022222020, 0x22222020222020220202022222, 0x224222204200222202042002222, 0x20220020200022000002000221])]

theorem Code378RankX : Independent layout378X :=
  rowsRank (p := 27) (b := 14) (k := 5) (w := 9) rowOffsets1 Code378ReadingsX
    (Nat.zero_lt_succ _) Code378SeedsX (Eq.refl true) (Eq.refl true)

theorem Code378SeedsZ : Seeds 378 array378PatternZ :=
  ⟨smallRows (Eq.refl true), weightSound _ _ (Eq.refl true)⟩

noncomputable def Code378LabelsZ : PaintBook :=
  [(0, [(31, 33, 0x6660060000186004),
         (54, 68, 0x80410080200402060402000010020),
         (85, 50, 0x1008260002044000806020100),
         (122, 52, 0x41010008202000010410002a00),
         (153, 38, 0x22006001049244084),
         (284, 50, 0x8220042400040812460004),
         (315, 38, 0x422106104008200084)]),
   (27, [(23, 56, 0x808000000180001599800006000),
         (77, 42, 0x44800002262401082011),
         (81, 59, 0x490040000000002049829080001),
         (118, 35, 0x121241020040624800),
         (149, 53, 0x4080802004451100028880000),
         (280, 56, 0x80a000100081511808804000),
         (311, 58, 0x4280008200000001084109080000)]),
   (54, [(0, 68, 0x80410080200402060402000010020),
         (31, 44, 0x10408080082400608109),
         (85, 54, 0x294000000084025021000000002),
         (122, 54, 0x1400a0000240010010020008001),
         (153, 58, 0x1000280050200500000094008080),
         (284, 53, 0x80200010100412880000000426),
         (315, 33, 0x22a640054001208)]),
   (81, [(23, 39, 0x91900010528400808),
         (27, 59, 0x490040000000002049829080001),
         (77, 54, 0x16800000004805a0120000000),
         (118, 46, 0x18200200402448140200010),
         (149, 66, 0x810000908040040000000a52000),
         (280, 44, 0x8048200000814800044480),
         (311, 68, 0x18100480800000040040880402201000)]),
   (108, [(13, 52, 0x10404008202000004500002802),
         (44, 66, 0x8010800010100002020010014042002),
         (67, 54, 0x90001400a000020005001002),
         (98, 50, 0x408220006100100852100002),
         (139, 62, 0x406060006000000020018006),
         (270, 32, 0x280000440025442a),
         (301, 80, 0x800040000200020010440182000000004400022)]),
   (135, [(9, 38, 0x180041049002102089),
         (40, 51, 0x2028000405104100a200210000),
         (63, 53, 0x84041010080a2200010410000),
         (94, 49, 0x10a080211082060105000000),
         (131, 74, 0x600100800001818000041801808000000),
         (293, 54, 0x20010000280141000400000080),
         (297, 26, 0x1002088a18114)]),
   (162, [(0, 51, 0x10001001208840421000180082),
         (30, 58, 0x10090000002100026201000000840),
         (108, 50, 0x2420080000011020848000048),
         (138, 63, 0x400402028004210010000002020084),
         (193, 53, 0x200400208410008010028241),
         (290, 42, 0x1808009000210040a424),
         (317, 42, 0x2102808100001204004a4)]),
   (189, [(23, 52, 0x90081000011888020060004100),
         (53, 66, 0x10080240800004440201280200001),
         (131, 56, 0x40000260001040800809088041),
         (161, 54, 0x840000090000041200000420005),
         (185, 50, 0x6004000000088110008400202),
         (286, 47, 0x100240882040104020080021),
         (313, 54, 0x40008010000849000002400005)]),
   (216, [(16, 52, 0x18920020000000116008008004),
         (43, 77, 0x11082808080100050000000000060006000000),
         (179, 27, 0x10a1940600000),
         (205, 41, 0x120410881000182210018),
         (243, 42, 0x49000012688011200),
         (337, 27, 0x2402a800005001),
         (364, 27, 0x40800a2025001)]),
   (243, [(6, 43, 0x2059022140120840000800),
         (31, 47, 0x40021080200100042049026),
         (58, 42, 0x6808108000100401a06),
         (87, 53, 0x2081040000800000961000001a0),
         (127, 34, 0x8244860510860),
         (154, 51, 0x100000822005180100200609),
         (222, 43, 0x104218001012020400900a)]),
   (270, [(13, 66, 0x4008004048080000004009018020),
         (44, 57, 0x8004000019008800004012018408),
         (67, 51, 0x180a019400000004208048040),
         (98, 46, 0x408008440980200018100),
         (108, 32, 0x280000440025442a),
         (139, 31, 0x14121202500a),
         (301, 54, 0x1428000080000000408100)]),
   (297, [(9, 44, 0x4840049200004801a000),
         (40, 43, 0x1208014a00004242108001),
         (63, 53, 0x404989000000000010698800),
         (94, 57, 0x9004002048008804100010008108),
         (131, 30, 0x8428104448402),
         (135, 26, 0x1002088a18114),
         (293, 54, 0x20000014280000000000004081)]),
   (324, [(3, 48, 0x840200252800040042080500),
         (30, 52, 0x2000004121220800800001521),
         (166, 54, 0x80000010a01406000000000600),
         (192, 52, 0x40044100a2820000100410200),
         (230, 27, 0x805aa11),
         (257, 27, 0x805aa11),
         (351, 45, 0x20500848200000104804120)]),
   (351, [(3, 63, 0x20080001000440a42008000040004480),
         (30, 37, 0x104062042010212201),
         (166, 48, 0x200400290000404600112a00),
         (192, 58, 0x90000400500004820082060000000),
         (230, 27, 0x24200000025029),
         (257, 55, 0xa61000000246000004200000408),
         (324, 45, 0x20500848200000104804120)])]

theorem Code378LowerZ : KernelBound 378 5 layout378Z :=
  coloredLower (p := 27) (b := 14) (t := 3) array378BookZ Code378LabelsZ
    (Nat.zero_lt_succ _) Code378SeedsZ (Eq.refl true)

theorem Code378WeightZ : Weight 8 layout378Z :=
  rowsWeight (p := 27) (b := 14) (Nat.zero_lt_succ _) Code378SeedsZ

noncomputable def Code378ReadingsZ : List Reading := [
    (0x101100010101100011011100011010101011000111111100001010101000000001000100010001010101010000001000100010011000001101111110011111100101101111110001111100011000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x20002000200020202020201, 0x20200000020002000200020202, 0x222222422022222222244222222, 0x202040422022222222002202220, 0x442422222224422242022202202, 0x202202222220022222200022000]),
    (0x1001110011010001000111101101101000111110111110000100100000100001000100010001000100000000010000100010001000011110000101011001111001100000101011001101001100011110100000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x2000200020002000200000200, 0x220002000200020002000001, 0x224220244220224220222222222, 0x202222202222200202022222220, 0x242224222224200242222222202, 0x202022002222002200022220]),
    (0x11000101110001111001101001010000110000001001001100010101000100001000101010101010101000100010000101010101010000000111000111101001111000011000111101011111000000000100000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x2020202020202020202000200, 0x220002020202020202020002, 0x220222220002222004422022243, 0x402020422020222202220402222, 0x422222222422222202002022022, 0x222000222202022222000000000]),
    (0x100110011000000100001000111110010010011011111110101100110011001101110110011001100110011001100110110011001100101010100101010000111000111000101010000111000111101010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x202220220022002200220022002, 0x22022202200220022002200220, 0x222242022222222222202222420, 0x222222422222222222222222421, 0x42202222222222222242202222, 0x200202020000222000222202020]),
    (0x1100110000101110011100011111001100111011011110011000011011101100110011001100110011011101110110011001100110100110110000001101100111001110000001101110111001100110000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x200220022002200220222022202, 0x22202200220022002200220222, 0x222222222224222222222022224, 0x222242222242422222222222222, 0x222202422442024400242222221, 0x220000002202220222002200220]),
    (0x1111000001100010011000100110101100001101100111001000110011001101110110011001100110011001100110110011001100110101101111101001110110100001111101001110110100110100100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x202220220022002200220022002, 0x22022202200220022002200220, 0x424202204202222244022222222, 0x222222222222222222222222222, 0x222222420242222220222022442, 0x202222202002220220200220201])]

theorem Code378RankZ : Independent layout378Z :=
  rowsRank (p := 27) (b := 14) (k := 5) (w := 9) rowOffsets1 Code378ReadingsZ
    (Nat.zero_lt_succ _) Code378SeedsZ (Eq.refl true) (Eq.refl true)

noncomputable def Code378TotalsX : List Nat :=
  [0x2000202000000000020000, 0x20202000000200000200, 0x20000000220200200020200000, 0x2022000002002000200, 0x20020002000020020002020, 0x20000220000002000000020]

noncomputable def Code378Dual : Reading :=
  (0x111111111111111111111111111111111111111111111111111111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x0, 0x0, 0x222222222222222222222222222, 0x222222222222222222222222222, 0x222222222222222222222222222, 0x0])

theorem Code378UpperX : Detector 378 21 layout378X layout378Z layout378WordX :=
  rowsDetector (p := 27) (b := 14) (k := 5) (w := 9) Code378TotalsX Code378Dual
    (Nat.zero_lt_succ _) Code378SeedsX Code378SeedsZ rfl rfl (Eq.refl true)

noncomputable def Code378TotalsZ : List Nat :=
  [0x200000000000220000000000002, 0x202000000000020000000000002, 0x200200020000002000022000002, 0x220000000002222000000000200, 0x20022000002200002200000002, 0x200200000020200020000000000]

theorem Code378UpperZ : Detector 378 21 layout378Z layout378X layout378WordZ :=
  rowsDetector (p := 27) (b := 14) (k := 5) (w := 9) Code378TotalsZ Code378Dual
    (Nat.zero_lt_succ _) Code378SeedsZ Code378SeedsX rfl rfl (Eq.refl true)

noncomputable def Code378Pairs : List (List Nat) :=
  [[0x200000000020002000000002, 0x2000000000000000020000002, 0x2, 0x2000000000000000000002, 0x200000000000000000000000002, 0x200000000000202],
   [0x20000020000000000000002, 0x200000000200020000000002, 0x200000000000000000000000002, 0x2020, 0x20000000000000, 0x22],
   [0x2, 0x22, 0x20000000000022002, 0x20000200, 0x202000000, 0x2000002],
   [0x20000000000000000000000002, 0x20000020000000000000000000, 0x2200000000000000000000000, 0x200200000000002000000000002, 0x22, 0x200],
   [0x22, 0x2000000000000000, 0x20000000000000000000020, 0x200000000000000000000000002, 0x2000200000000020002, 0x2000000200200],
   [0x20000000000002000000000002, 0x200000000000000000000000002, 0x202, 0x20000000000000000000000000, 0x20000020000000000000002000, 0x200020000000020002]]

theorem Code378Orthogonal : OrbitOrthogonal layout378X layout378Z :=
  rowsCommute (p := 27) (b := 14) (k := 5) Code378Pairs (Nat.zero_lt_succ _)
    Code378SeedsX Code378SeedsZ (Eq.refl true)

/-- The two cyclic bases determine the dimension. The explicit words
    and the support argument give the indicated closed interval. -/
theorem Code378Certified :
    Presentation 378 54 8 5 21 layout378X layout378Z layout378WordX layout378WordZ :=
  periodicDisplay 27 array378PatternX array378PatternZ (k:=54) (n:=378) rfl
    Code378Orthogonal Code378WeightX Code378WeightZ Code378RankX Code378RankZ
    Code378LowerX Code378LowerZ Code378UpperX Code378UpperZ

noncomputable def array624PatternX : Rows :=
  [[208, 260, 312, 364, 416, 468, 520, 572],
    [104, 156, 312, 397, 421, 492, 555, 593],
    [0, 52, 312, 394, 430, 503, 531, 574],
    [0, 55, 126, 186, 220, 266, 568, 614],
    [0, 96, 150, 192, 208, 283, 426, 507]]

noncomputable def array624BookX : Advice :=
  [(0, (3,0),
       [(55, [(2,0), (2,3), (4,0), (4,11)]),
        (126, [(1,22), (2,0), (4,0), (4,28)]),
        (186, [(1,30), (2,0), (4,0), (4,46)]),
        (220, [(0,12), (2,0), (4,0), (4,12)]),
        (266, [(0,6), (2,0), (4,0), (4,35)]),
        (568, [(0,48), (1,13), (2,0), (2,37)]),
        (614, [(0,42), (1,21), (2,0), (2,40)])]),
    (52, (2,0),
       [(0, [(3,0), (3,49), (4,0), (4,8)]),
        (312, [(0,0), (1,0), (3,49), (4,8)]),
        (394, [(0,30), (1,49), (3,49), (4,8)]),
        (430, [(0,14), (1,9), (3,49), (4,4)]),
        (503, [(0,35), (1,11), (3,49), (4,8)]),
        (531, [(0,11), (1,28), (3,15), (3,49)]),
        (574, [(0,2), (1,33), (3,12), (3,49)])]),
    (104, (1,0),
       [(156, [(3,22), (3,30), (4,6), (4,16)]),
        (312, [(0,0), (2,0), (3,30), (4,6)]),
        (397, [(0,33), (2,3), (3,30), (4,6)]),
        (421, [(0,5), (2,43), (3,30), (4,6)]),
        (492, [(0,24), (2,41), (3,30), (4,6)]),
        (555, [(0,35), (2,24), (3,30), (3,39)]),
        (593, [(0,21), (2,19), (3,30), (3,31)])]),
    (156, (1,0),
       [(104, [(3,22), (3,30), (4,6), (4,16)]),
        (312, [(0,0), (2,0), (3,22), (4,16)]),
        (397, [(0,33), (2,3), (3,22), (4,16)]),
        (421, [(0,5), (2,43), (3,22), (4,16)]),
        (492, [(0,24), (2,41), (3,22), (4,16)]),
        (555, [(0,35), (2,24), (3,22), (3,39)]),
        (593, [(0,21), (2,19), (3,22), (3,31)])]),
    (208, (3,40),
       [(40, [(0,0), (2,40), (4,0), (4,40)]),
        (95, [(0,0), (2,43), (4,0), (4,51)]),
        (114, [(0,0), (1,10), (4,0), (4,16)]),
        (174, [(0,0), (1,18), (4,0), (4,34)]),
        (306, [(0,0), (0,46), (4,0), (4,23)]),
        (556, [(0,0), (0,36), (1,1), (2,25)]),
        (602, [(0,0), (0,30), (1,9), (2,28)])]),
    (260, (0,0),
       [(208, [(3,40), (3,46), (4,0), (4,29)]),
        (312, [(1,0), (2,0), (3,46), (4,29)]),
        (364, [(1,19), (2,22), (3,46), (4,29)]),
        (416, [(1,47), (2,38), (3,46), (4,29)]),
        (468, [(1,28), (2,17), (3,46), (4,13)]),
        (520, [(1,17), (2,41), (3,4), (3,46)]),
        (572, [(1,31), (2,50), (3,10), (3,46)])]),
    (312, (1,0),
       [(104, [(0,0), (2,0), (3,30), (4,6)]),
        (156, [(0,0), (2,0), (3,22), (4,16)]),
        (397, [(0,0), (0,33), (2,0), (2,3)]),
        (421, [(0,0), (0,5), (2,0), (2,43)]),
        (492, [(0,0), (0,24), (2,0), (4,37)]),
        (555, [(0,0), (0,35), (2,24), (3,39)]),
        (593, [(0,0), (0,21), (2,0), (2,19)])]),
    (364, (0,0),
       [(208, [(1,19), (2,22), (3,40), (4,0)]),
        (260, [(1,19), (2,22), (3,46), (4,29)]),
        (312, [(1,0), (1,19), (2,0), (2,22)]),
        (416, [(1,19), (1,47), (2,22), (4,42)]),
        (468, [(1,19), (1,28), (2,17), (2,22)]),
        (520, [(1,17), (1,19), (2,22), (2,41)]),
        (572, [(1,19), (1,31), (2,50), (3,10)])]),
    (416, (4,42),
       [(42, [(0,0), (1,47), (2,38), (2,42)]),
        (86, [(0,0), (1,47), (2,34), (2,38)]),
        (140, [(0,0), (1,36), (1,47), (2,38)]),
        (182, [(0,0), (1,26), (1,47), (2,38)]),
        (250, [(0,0), (0,42), (1,47), (2,38)]),
        (273, [(0,0), (0,13), (1,47), (2,38)]),
        (497, [(0,0), (0,29), (1,5), (1,47)])]),
    (468, (4,13),
       [(13, [(0,0), (1,28), (2,13), (2,17)]),
        (57, [(0,0), (1,28), (2,5), (2,17)]),
        (111, [(0,0), (1,7), (1,28), (2,17)]),
        (205, [(0,0), (1,28), (1,49), (2,17)]),
        (221, [(0,0), (0,13), (1,28), (2,17)]),
        (296, [(0,0), (0,36), (1,28), (2,17)]),
        (439, [(0,0), (0,23), (1,18), (1,28)])]),
    (520, (3,4),
       [(4, [(0,0), (1,17), (2,4), (2,41)]),
        (59, [(0,0), (1,17), (2,7), (2,41)]),
        (130, [(0,0), (1,17), (1,26), (2,41)]),
        (190, [(0,0), (1,17), (1,34), (2,41)]),
        (224, [(0,0), (0,16), (1,17), (2,41)]),
        (270, [(0,0), (0,10), (1,17), (2,41)]),
        (618, [(0,0), (0,46), (1,17), (1,25)])]),
    (572, (3,10),
       [(10, [(0,0), (1,31), (2,10), (2,50)]),
        (65, [(0,0), (1,31), (2,13), (2,50)]),
        (136, [(0,0), (1,31), (1,32), (2,50)]),
        (196, [(0,0), (1,31), (1,40), (2,50)]),
        (230, [(0,0), (0,22), (1,31), (2,50)]),
        (276, [(0,0), (0,16), (1,31), (2,50)]),
        (526, [(0,0), (0,6), (1,23), (1,31)])])]

noncomputable def layout624X : Rows := cyclic 52 array624PatternX

noncomputable def layout624WordX : Support := [19, 43, 71, 77, 86, 92, 98, 111, 114, 117, 156, 184, 210, 238, 299, 308, 309, 315, 324, 337, 367, 385, 394, 400, 498, 553]

noncomputable def array624PatternZ : Rows :=
  [[208, 260, 346, 398, 455, 507, 556, 608],
    [104, 156, 324, 409, 442, 513, 546, 584],
    [0, 52, 330, 412, 434, 507, 568, 611],
    [0, 55, 132, 192, 219, 265, 531, 577],
    [0, 96, 115, 157, 243, 266, 422, 503]]

noncomputable def array624BookZ : Advice :=
  [(0, (2,0),
       [(52, [(3,0), (3,49), (4,0), (4,8)]),
        (330, [(0,36), (1,6), (3,0), (4,0)]),
        (412, [(0,14), (1,3), (3,0), (4,0)]),
        (434, [(0,31), (1,44), (3,0), (4,0)]),
        (507, [(0,0), (1,46), (3,0), (4,0)]),
        (568, [(0,12), (1,22), (3,0), (3,37)]),
        (611, [(0,3), (1,27), (3,0), (3,34)])]),
    (52, (3,49),
       [(49, [(2,0), (2,49), (4,8), (4,49)]),
        (129, [(1,25), (2,0), (4,8), (4,14)]),
        (189, [(1,33), (2,0), (4,8), (4,32)]),
        (216, [(0,8), (2,0), (4,8), (4,25)]),
        (262, [(0,2), (2,0), (4,8), (4,48)]),
        (528, [(0,24), (1,34), (2,0), (2,12)]),
        (574, [(0,18), (1,42), (2,0), (2,15)])]),
    (104, (1,0),
       [(156, [(3,16), (3,24), (4,41), (4,51)]),
        (324, [(0,30), (2,46), (3,24), (4,41)]),
        (409, [(0,11), (2,49), (3,24), (4,41)]),
        (442, [(0,39), (2,8), (3,24), (4,20)]),
        (513, [(0,6), (2,6), (3,24), (4,10)]),
        (546, [(0,42), (2,30), (3,15), (3,24)]),
        (584, [(0,28), (2,25), (3,7), (3,24)])]),
    (156, (1,0),
       [(104, [(3,16), (3,24), (4,41), (4,51)]),
        (324, [(0,30), (2,46), (3,16), (4,51)]),
        (409, [(0,11), (2,49), (3,16), (4,51)]),
        (442, [(0,39), (2,8), (3,16), (4,20)]),
        (513, [(0,6), (2,6), (3,16), (4,10)]),
        (546, [(0,42), (2,30), (3,15), (3,16)]),
        (584, [(0,28), (2,25), (3,7), (3,16)])]),
    (208, (0,0),
       [(260, [(3,41), (3,47), (4,17), (4,46)]),
        (346, [(1,22), (2,16), (3,41), (4,17)]),
        (398, [(1,41), (2,38), (3,41), (4,17)]),
        (455, [(1,13), (2,21), (3,41), (4,17)]),
        (507, [(1,46), (2,0), (3,41), (4,4)]),
        (556, [(1,10), (2,40), (3,25), (3,41)]),
        (608, [(1,24), (2,49), (3,31), (3,41)])]),
    (260, (3,47),
       [(47, [(0,0), (2,47), (4,46), (4,47)]),
        (102, [(0,0), (2,50), (4,6), (4,46)]),
        (127, [(0,0), (1,23), (4,12), (4,46)]),
        (187, [(0,0), (1,31), (4,30), (4,46)]),
        (214, [(0,0), (0,6), (4,23), (4,46)]),
        (526, [(0,0), (0,22), (1,32), (2,10)]),
        (572, [(0,0), (0,16), (1,40), (2,13)])]),
    (312, (0,18),
       [(226, [(1,40), (2,34), (3,7), (4,35)]),
        (278, [(1,40), (2,34), (3,13), (4,12)]),
        (364, [(1,7), (1,40), (2,4), (2,34)]),
        (421, [(1,31), (1,40), (2,34), (2,39)]),
        (473, [(1,12), (1,40), (2,34), (4,22)]),
        (522, [(1,28), (1,40), (2,6), (3,43)]),
        (574, [(1,40), (1,42), (2,15), (2,34)])]),
    (364, (1,7),
       [(111, [(0,18), (2,4), (3,31), (4,48)]),
        (163, [(0,18), (2,4), (3,23), (4,6)]),
        (331, [(0,18), (0,37), (2,1), (2,4)]),
        (449, [(0,18), (0,46), (2,4), (4,27)]),
        (468, [(0,13), (0,18), (2,4), (2,13)]),
        (553, [(0,18), (0,49), (2,4), (2,37)]),
        (591, [(0,18), (0,35), (2,32), (3,14)])]),
    (416, (4,46),
       [(46, [(0,13), (1,26), (2,34), (2,46)]),
        (90, [(0,13), (1,26), (2,34), (2,38)]),
        (109, [(0,13), (1,5), (1,26), (2,34)]),
        (203, [(0,13), (1,26), (1,47), (2,34)]),
        (237, [(0,13), (0,29), (1,26), (2,34)]),
        (260, [(0,0), (0,13), (1,26), (2,34)]),
        (497, [(0,13), (0,42), (1,26), (1,36)])]),
    (468, (4,17),
       [(17, [(0,13), (1,7), (2,13), (2,17)]),
        (61, [(0,13), (1,7), (2,9), (2,13)]),
        (132, [(0,13), (1,7), (1,28), (2,13)]),
        (174, [(0,13), (1,7), (1,18), (2,13)]),
        (208, [(0,0), (0,13), (1,7), (2,13)]),
        (283, [(0,13), (0,23), (1,7), (2,13)]),
        (439, [(0,13), (0,36), (1,7), (1,49)])]),
    (520, (3,41),
       [(41, [(0,16), (1,26), (2,4), (2,41)]),
        (96, [(0,16), (1,26), (2,4), (2,44)]),
        (121, [(0,16), (1,17), (1,26), (2,4)]),
        (181, [(0,16), (1,25), (1,26), (2,4)]),
        (208, [(0,0), (0,16), (1,26), (2,4)]),
        (306, [(0,16), (0,46), (1,26), (2,4)]),
        (618, [(0,10), (0,16), (1,26), (1,34)])]),
    (572, (3,47),
       [(47, [(0,16), (1,40), (2,13), (2,47)]),
        (102, [(0,16), (1,40), (2,13), (2,50)]),
        (127, [(0,16), (1,23), (1,40), (2,13)]),
        (187, [(0,16), (1,31), (1,40), (2,13)]),
        (214, [(0,6), (0,16), (1,40), (2,13)]),
        (260, [(0,0), (0,16), (1,40), (2,13)]),
        (526, [(0,16), (0,22), (1,32), (1,40)])])]

noncomputable def layout624Z : Rows := cyclic 52 array624PatternZ

noncomputable def layout624WordZ : Support := [27, 31, 36, 68, 82, 110, 134, 165, 228, 233, 295, 326, 337, 348, 375, 384, 446, 457, 479, 482, 493, 545, 556, 561, 602, 607]

theorem Code624SeedsX : Seeds 624 array624PatternX :=
  ⟨smallRows (Eq.refl true), weightSound _ _ (Eq.refl true)⟩

noncomputable def Code624LabelsX : PaintBook :=
  [(0, [(55, 90, 0x20c0008301001060f00083008300100000005001080),
         (126, 73, 0x4099400020010300003c800420030000df0),
         (186, 100, 0x12100004000e03000000002d00030003ca010c00002014080),
         (220, 121, 0xc0000000301002040300000608c4000020380040000b40040800c000000),
         (266, 95, 0x34000c0000000000000242e01030000d0283001020030214),
         (568, 79, 0x1040ccc0000409000330a040840004cc80880000),
         (614, 57, 0x310e408000004042301c0380e132)]),
   (52, [(0, 109, 0x2000041000000400c204c240000c00b080400000000c20c20000030),
         (312, 75, 0x324300300005e02d10c42800203000402000),
         (394, 81, 0x4302002300004004c19c08c0000085300b000080),
         (430, 59, 0xe2048c013018c8630400023014c0),
         (503, 81, 0x240c00c0000004304311308200080c50000000883),
         (531, 104, 0x8040000000200041000c8040200000004080240000040c00000),
         (574, 52, 0x1020180001001261010830)]),
   (104, [(156, 55, 0x208440e03034200038101c001000),
         (312, 55, 0x124008d30230d30e3400000a0002),
         (397, 75, 0x304340002282c00c0000001304040390180c80),
         (421, 78, 0x88000100c200010800000d020000900014c01),
         (492, 104, 0x880104000301800001000000001800001013000000000082),
         (555, 74, 0xc200000c000c0000200009d020c01c060e021),
         (593, 74, 0x80c000c000000c800c821120c081c040c801)]),
   (156, [(104, 55, 0x208440e03034200038101c001000),
         (312, 75, 0x4300340708a08c00c00c0000010b404002012),
         (397, 65, 0x100c880807080000c0100131021000080),
         (421, 82, 0x1400c010c008000c109c000c208010c0081000e0),
         (492, 97, 0x1a3000000400000020c007410c0830888000100030000013),
         (555, 52, 0x10020d00126101001008020),
         (593, 74, 0x80d000c000000c800c820020d180c000c841)]),
   (208, [(40, 63, 0x300002d8002380448c1000300030e41),
         (95, 84, 0x3002003100300000b008000004b0100a301031049),
         (114, 71, 0x12000c000210c03020800306c000001d0b01),
         (174, 89, 0xb00ac01008978000000c0030080000c00110034001),
         (306, 84, 0x30020031023000003002000006301200301231061),
         (556, 84, 0x30204030217000003020000020300060302031012),
         (602, 78, 0x20300000100442030001100040203)]),
   (260, [(208, 48, 0xe05302223372203000001801),
         (312, 99, 0x3b0000000480000040030c020010000220000c040110020c1e),
         (364, 88, 0xc3310020e2c000000000100010d90008200006000103),
         (416, 94, 0x12010030c000200000c0002110020000013008fc0004a00),
         (468, 81, 0x1000800200031cc1f2440000002311b00002800),
         (520, 91, 0x10032003108030043b030001848003000008000010120),
         (572, 84, 0x800000004100201e000030003312910e00012c000)]),
   (312, [(104, 55, 0x124008d30230d30e3400000a0002),
         (156, 75, 0x4300340708a08c00c00c0000010b404002012),
         (397, 77, 0x422203331000404884ccc00000020243001),
         (421, 56, 0x4100080b1b08034b0b0b13000011),
         (492, 95, 0x20030000c0003800020101900c2003000120003010020131),
         (555, 52, 0x10800011000000004013),
         (593, 68, 0x80b0351000b0000001b4b1000080b0301)]),
   (364, [(208, 99, 0x400000000b600000042200000301083000c3203340050020),
         (260, 88, 0xc3310020e2c000000000100010d90008200006000103),
         (312, 77, 0x804000200b1082404034030c0880303040031),
         (416, 123, 0x320080001000200010c420010c0000420030000000000320090c000000003),
         (468, 82, 0x40000010020880cb400300002c402c000c4),
         (520, 102, 0xf00000010000018c00400000000014000023108d8c00200300a),
         (572, 91, 0x60300831020f100330010120000030100000202400800)]),
   (416, [(42, 77, 0x250000003330880010100c1c4800000480b300),
         (86, 73, 0x300803c081008400c801030910300004c0a00),
         (140, 78, 0x4888000000300401002008030004000020113),
         (182, 79, 0x1cd0020000082b3364000400000e0c004000000),
         (250, 67, 0x3000c601c0030803200c2100941080c210),
         (273, 73, 0x300423c040004008c400830402300020c0528),
         (497, 52, 0x110000810000000100403)]),
   (468, [(13, 53, 0xffcf061000028204011004128),
         (57, 114, 0x2008000003404030100b0200300040180000000038000302000040430),
         (111, 79, 0xc0010000041433b00000080019ccc000080880),
         (205, 75, 0x28300704380000c04e40e00040084003002040),
         (221, 75, 0x14300302342002c00d00d08008040003021020),
         (296, 75, 0x14300300342002c00d00d08008048003021020),
         (439, 52, 0x40001040000000801000000007)]),
   (520, [(4, 84, 0x32810030113010003000308004300202010030840),
         (59, 65, 0x44263024080c000003a00100c404203),
         (130, 95, 0x35000e0003040002014040242032000e0003000000030),
         (190, 56, 0x28204303070313230043184800),
         (224, 62, 0x2403124031200302200306037020130),
         (270, 65, 0x200113090040c200003580000c200103),
         (618, 26, 0x1120441000003)]),
   (572, [(10, 82, 0x1000030183008060320030013008400b0103000),
         (65, 78, 0x100002220080701000400008030000404000083),
         (136, 78, 0x6660080300000000018070000000000183),
         (196, 82, 0x1030183408420320030003018000b0007000),
         (230, 69, 0x5000a43c4400281f00400200c00000a03c),
         (276, 75, 0x20300381380000004c04e00200043003840814),
         (526, 26, 0x441000002113)])]

theorem Code624LowerX : KernelBound 624 6 layout624X :=
  coloredLower (p := 52) (b := 12) (t := 4) array624BookX Code624LabelsX
    (Nat.zero_lt_succ _) Code624SeedsX (Eq.refl true)

theorem Code624WeightX : Weight 8 layout624X :=
  rowsWeight (p := 52) (b := 12) (Nat.zero_lt_succ _) Code624SeedsX

noncomputable def rowOffsets2 : Offsets := [(3130553940, 0), (3130553906, 52), (3130553872, 104), (3126080016, 156), (2555654672, 208)]

noncomputable def Code624ReadingsX : List Reading := [
    (0x10100001000100101110000111001000000001111100001000100100010011111000011100100000000111110000100010101000011000100010000000011001100100111000011001111010110011001001110010110011110101100011000100010000000011010100111000000001101101110011100101100000001100101000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x2242022222222202222442224222220242222022222222040421, 0x2224222222420224422222204222222222022222220024222220, 0x2222222220222222220224422224224222222220222222420220, 0x20022222000022200200000000222220000200020202000020, 0x220022002002220020220022220202200022000200020]),
    (0x10110010110110000000010000100010010111001111111010101011011000000001000010001001011101111111101010101100100011011011111111101000001110110101011011000011001000011101101010110110000111010100011011011111111101001001010011001101100001010101101000011000011010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x402424224222422422202202222422420424442244424242222, 0x4204222222442442224242244220224224222224224402222223, 0x4242424224224044022222222202022222204024422442444424, 0x2022000000002000020002002022202222222202020202200202, 0x2222222020000022202202020220220000222020200022022022]),
    (0x111100101111001001001100111111100110101011011001000110111100101100110011111110011010100101100100011111000101011010111000100101001001001011010111011000101111010010010110111110110001010110101011010111000100101011010001100101100101011010101100100111100011100010000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x4424222242442242222424224224424042242442242222224222, 0x2244242404422422224244244202244242242222422224422242, 0x2242422420422424402224422242244444222242242422422403, 0x2200202200220022222220022020202202200200022222002022, 0x2002020020020020220222220220002022220202022020222]),
    (0x10110011000000010001001100101001111111101011010110001110000001000100110010100111111110101101011000101101010000101001001111011001011111000001110101110011101010111110000011101011100111011010000101001001111011011010111111011000101110011111000001011010001110100010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x2424222422202222242244024244442222224442222442242422, 0x4442224244424224224242224440222224204222242224202242, 0x2224224224224222022224220422242422442444424422222244, 0x2000200220020200222222220202202022000202200221, 0x22220220020222220000022202022200222022020000202002]),
    (0x101100001001101000001111100010100011000100101111010100100110100000111110001010001100010010111101011011001000011000100010010100000111110110101100011010110101001111101101011000110101101011000011000101010010100000101110111011011000100011010111111001111100000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x2042244042222242222222224222442222422224242222422402, 0x2402222242242442404424244020242222220222242422202424, 0x2242240242422222442420222424222042242222422222222422, 0x220200000222220002020002200020020222202022022000020, 0x200202000002222202202022000220202202022000022000201])]

theorem Code624RankX : Independent layout624X :=
  rowsRank (p := 52) (b := 12) (k := 6) (w := 10) rowOffsets2 Code624ReadingsX
    (Nat.zero_lt_succ _) Code624SeedsX (Eq.refl true) (Eq.refl true)

theorem Code624SeedsZ : Seeds 624 array624PatternZ :=
  ⟨smallRows (Eq.refl true), weightSound _ _ (Eq.refl true)⟩

noncomputable def Code624LabelsZ : PaintBook :=
  [(0, [(52, 79, 0x100000000c2cec2800000130874b080400001000),
         (330, 106, 0x880001300000000c3320244004000000300122000c0304204),
         (412, 83, 0x6203000000037484000c0004231e002100002030),
         (434, 114, 0x4000c00022020d0400000c0804008000004e03000001c00c06000),
         (507, 89, 0x5032c030000008004080827400003002300010302000),
         (568, 72, 0x3000012360b5030000e220400080c0000344),
         (611, 46, 0xb01804c0ac400028005c380)]),
   (52, [(49, 94, 0x10000000400040309003ca040f28040000000001830b),
         (129, 91, 0x30000003102418c009020200000001c00c203003010006),
         (189, 102, 0x8800000330000001000402000c0400000c00022140cc0010e06),
         (216, 116, 0xc0000203200000201000000002003000c4409003008000004000017002),
         (262, 78, 0xcb00003000064d83000000202403350002),
         (528, 108, 0xf200000100202040438080000000f00300202100000300001011),
         (574, 42, 0x8011223305a3312c0004d)]),
   (104, [(156, 85, 0xc08008c04cd000010008041c200132000300002001),
         (324, 103, 0x2800281340400cc0c004000000a001040300010cc200000000),
         (409, 72, 0x8c00c800c04800c0803208450100300040c6),
         (442, 101, 0xd0030403040000008420000100c0430803001008008220000),
         (513, 74, 0x207000230000030204300009340d00042600),
         (546, 74, 0x4900200500c00000b0000230002304102300d),
         (584, 103, 0x1000000300a00c21c10000000a0000100302841cc0c004000)]),
   (156, [(104, 85, 0xc08008c04cd000010008041c200132000300002001),
         (324, 87, 0xc820000402304200030200200000f04010103800000),
         (409, 103, 0x8000a0000001040400c0000332b04000001040000a10c0000cc),
         (442, 101, 0xc0031003040004008020000004c1030843000008108220000),
         (513, 74, 0x603000630000030200300408300d04002205),
         (546, 87, 0x2003c0108031000020002f00042800004042300000),
         (584, 66, 0x90308000030030c0010b0c2008914304)]),
   (208, [(260, 70, 0x143800c1800c02123030004402000240),
         (346, 76, 0xf22201000000300484030004f0010280130012),
         (398, 112, 0x200001c22cce1000010400001030000804280c000000000c040000),
         (455, 94, 0xf400000c808800000d0100004000c0041c80200002b10),
         (507, 80, 0x30003010031002800035032000000431022200c2),
         (556, 87, 0x1d82f1000020802000002030004c400dc00000800),
         (608, 82, 0x830c8100000030c183000000044000b8302004100)]),
   (260, [(47, 94, 0x8103000c00000030000080413a10c028040330040000800),
         (102, 78, 0xcb00003200064d8300000020240335000),
         (127, 71, 0x34b0e1000000d388000c48001001310008),
         (187, 101, 0xd002080004100000000002c101c000201000024800083030),
         (214, 78, 0x824c310043000802c0320001400220331000),
         (526, 122, 0x3000182003000002c3000000203100081000000002003000040c010001420),
         (572, 69, 0x1b0d40000c09000003001900001b0e)]),
   (312, [(226, 71, 0x1009844380000348c200008000180004330),
         (278, 65, 0x30030030420202108007412c64c),
         (364, 76, 0xe0100d140200a0200c010c00c0803c04120),
         (421, 103, 0x300080a1703d40000000008000030080053000000a000300100),
         (473, 74, 0xc200002082002143300110081030201300304),
         (522, 87, 0x2010403020001830280c000c0000002010023117c0),
         (574, 65, 0x40231230230000000001027048c09c)]),
   (364, [(111, 131, 0xc8000600000000000c08011030002000000020030080110104300000300000200),
         (163, 76, 0x30013201228030003c00002000500c10038250),
         (331, 39, 0x22c3424000d0821c07),
         (449, 105, 0x3102005000080800030000010c0c02000000000800530000010c),
         (468, 66, 0x2110006201c00000ec8c700e08c0100),
         (553, 91, 0x20000009024c4048d00080300c2008300003000000d00),
         (591, 95, 0xc0311000404000200200800c20c030100c0000081200308)]),
   (416, [(46, 86, 0x40000c000481c1c0200b010000000c0c0222201),
         (90, 75, 0xe10000c0802303004b1200040c7001620000),
         (109, 57, 0x300f28e0520004000008d83414800),
         (203, 68, 0x252300000062800041040c00cc40ac00cc),
         (237, 95, 0x302340c000300004002002c004012040c000000081080240),
         (260, 56, 0xb1b40034000000082911038f8c0),
         (497, 84, 0x2000c0004c00000e235020000c0008dc0110200002)]),
   (468, [(17, 67, 0x4810080008600110c08030338340d0c00),
         (61, 82, 0x80c000000080c0000d0048204c8c100080044308c),
         (132, 94, 0x100ca00c081800000c0109001300cc0080004800040c00),
         (174, 94, 0x4000da00c080800010c0008000310cc0180000800040c01),
         (208, 93, 0xc184c2043010c080000130023080840030001000800000),
         (283, 69, 0x3200004000021840400086004c32000037),
         (439, 69, 0x3000086000001248400004024c30020037)]),
   (520, [(41, 106, 0xc23000044020200000b80010000d33000020002000113000100),
         (96, 57, 0x14c07040a40008000130ac0820130),
         (121, 93, 0x3480c20000400020000100c1b034000000100038403820),
         (181, 66, 0x180000610038000030036c1b1830c0800),
         (208, 112, 0x3000000000000812000100030c0021340004300002080101230c002),
         (306, 122, 0x43020001c3002000003800000000021000c13000000030020000408210001),
         (618, 91, 0xb00c00400000130008120032043010020034200300081)]),
   (572, [(47, 84, 0xc8300000040a0300c1000004002277000304204000),
         (102, 42, 0xc8700227740a3342c5000),
         (127, 89, 0x200d80000c03140003404808000320210000c3009),
         (187, 69, 0x20801c014000a00d000000001d00289c03),
         (214, 69, 0x30d80140c0000900300000190030d802),
         (260, 69, 0x1b0d40000c09000003001900001b0e),
         (526, 61, 0x8d0c63830c20030800400010801420)])]

theorem Code624LowerZ : KernelBound 624 6 layout624Z :=
  coloredLower (p := 52) (b := 12) (t := 4) array624BookZ Code624LabelsZ
    (Nat.zero_lt_succ _) Code624SeedsZ (Eq.refl true)

theorem Code624WeightZ : Weight 8 layout624Z :=
  rowsWeight (p := 52) (b := 12) (Nat.zero_lt_succ _) Code624SeedsZ

noncomputable def Code624ReadingsZ : List Reading := [
    (0x11011011010111010110010110100001110100100010101101101101011101011001011010000111010010001011000000010000000011101110111010101011100101111100100101010001010111001011111001001010100010000000011101110111001111011010110100011001010100110110110111101011101110000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x6244404242224042244022242224242224042420240422422241, 0x2220242222222222222440442222424444404224424422222224, 0x4224224442424044224042222442242242242222042202220442, 0x20220000002202202202022202022002022020000222020020, 0x2022202020202220020222220020020202000200000000222022]),
    (0x111010001110101011110111101010011111010111111010011100111010101111011110101000111101011111101001111110100110101111001100010000011110000010000111100111001010111100000100001111001110010100110101111001100011000010100000010010011011101100011000101111000001011010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x4442422222424222244422224424424222422222422222424222, 0x4442242224444222422244202222444222224242242422442203, 0x2222422242244422204422224224224444222224442422224224, 0x22222202000222020202222022220202002222202022222202, 0x2200002222000002000022220022200202002202022220022000]),
    (0x1010110000111000010111100101101001100001110011100011000011100001011110010111100110000111001110001010100000000110111100001111001010000100100011001010101111110100001001000110010101011110000000110111100000111010110100101010111011000111010010111010000101001000010000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x4222044442222442202222022442222222224422204220222442, 0x4424222222242242422220224244020222422204044242042222, 0x2222224242242242222424220240242224222422022222422223, 0x2200020202022000022200002022220020222200220000222002, 0x222202202000020020002200202020222200000002202222000]),
    (0x11010011111010000100101000011101011111010000001111101111101000010010100001110101111101000001111110110100001001010101001111000011001111001101101111001000100110011110011011011110010001000001001010101001111000011100011110100111010000100110101101100000101101001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x2222242222222442422222224242420442422222422424222422, 0x4222222244240222422444422224224224222222224222224222, 0x2224240220442222222422444424422220224422422222222442, 0x2222202202002222202000020020200002220202222202000001, 0x2200002200222200220220222200200020000020020202020022]),
    (0x101110111110110101010110000111100110000110010010000111111011010101011000011110011000011001001000011011101110010010001010101111001010011110111011001110011011010100111101110110011100110111110010010001010001111011111101100101001000110101100010010001011011111001110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x2224044440044222244204224222224222444444424224242224, 0x2422222222042242222422444224242244242424244224442242, 0x4224222424022222442424222242044204222244244224444424, 0x220222022222022020202022000022220022000022002002, 0x222200202002222022202200222002202222200200200020201])]

theorem Code624RankZ : Independent layout624Z :=
  rowsRank (p := 52) (b := 12) (k := 6) (w := 10) rowOffsets2 Code624ReadingsZ
    (Nat.zero_lt_succ _) Code624SeedsZ (Eq.refl true) (Eq.refl true)

noncomputable def Code624TotalsX : List Nat :=
  [0x22000020002000000002000000002000000000000000000200, 0x20000020000000020000000000000020020020000002, 0x20020020020020000000020000020000000000020000000, 0x240000020020020000000020020020000000000000000, 0x2002200022000000002000002000000020000000000000000200]

noncomputable def Code624Dual : Reading :=
  (0x111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x2222222222222222222222222222222222222222222222222222, 0x2222222222222222222222222222222222222222222222222222, 0x2222222222222222222222222222222222222222222222222222, 0x2222222222222222222222222222222222222222222222222222, 0x0])

theorem Code624UpperX : Detector 624 26 layout624X layout624Z layout624WordX :=
  rowsDetector (p := 52) (b := 12) (k := 6) (w := 10) Code624TotalsX Code624Dual
    (Nat.zero_lt_succ _) Code624SeedsX Code624SeedsZ rfl rfl (Eq.refl true)

noncomputable def Code624TotalsZ : List Nat :=
  [0x200002200002000040000200000200200000000000, 0x2002002000002000020000000000200002002000020, 0x2000002002022022020000000020200000000000000, 0x2000020002000020202000000000000020000200000000, 0x202000020002022000200000002000000000000]

theorem Code624UpperZ : Detector 624 26 layout624Z layout624X layout624WordZ :=
  rowsDetector (p := 52) (b := 12) (k := 6) (w := 10) Code624TotalsZ Code624Dual
    (Nat.zero_lt_succ _) Code624SeedsZ Code624SeedsX rfl rfl (Eq.refl true)

noncomputable def Code624Pairs : List (List Nat) :=
  [[0x2020020000000000002, 0x20000000000000200000000000000000020000000, 0x20000000000000000000020000000020000, 0x200000200000000000000000000000000000000000000000, 0x20000000000000000000000000000200000000000000000],
   [0x2000000000000020000000000000000002000000000000000000, 0x20000000020000000000000000000002000000002, 0x2020020000000000000000000000000000000000, 0x2000000020000000000000000, 0x2000000000200000000000000000000000000000000000000000],
   [0x2000000000000000000002000000002000000000000000000, 0x2020020000000000000000000000000000000000000, 0x2000000000000020000000000000000002000000000000002, 0x20000000000000000000000000000000000000000000000002, 0x200000002],
   [0x2000002000000, 0x2000000020000000000000000000000, 0x2002, 0x20000000020000000000000000000000000000000000022, 0x200000000000000000200000000002],
   [0x200000000000000000000002, 0x20000000002000000000000000000000000000000000000, 0x200000000000000000000000000000000000000000002, 0x200000000000000000000002000000000000000002, 0x200000000000000000200000000000020002]]

theorem Code624Orthogonal : OrbitOrthogonal layout624X layout624Z :=
  rowsCommute (p := 52) (b := 12) (k := 6) Code624Pairs (Nat.zero_lt_succ _)
    Code624SeedsX Code624SeedsZ (Eq.refl true)

/-- The two cyclic bases determine the dimension. The explicit words
    and the support argument give the indicated closed interval. -/
theorem Code624Certified :
    Presentation 624 104 8 6 26 layout624X layout624Z layout624WordX layout624WordZ :=
  periodicDisplay 52 array624PatternX array624PatternZ (k:=104) (n:=624) rfl
    Code624Orthogonal Code624WeightX Code624WeightZ Code624RankX Code624RankZ
    Code624LowerX Code624LowerZ Code624UpperX Code624UpperZ

/-- Two binary coordinates are associated to each physical site. The
    second block runs in reverse order. -/
noncomputable def mate (p q : Nat) : Nat :=
  (if Nat.beq (q/p%2) 0 then q/p+1 else q/p-1)*p + (p-q%p)%p

noncomputable def Paired (m : Nat) (f : Motion) : Prop :=
  Exchange m f f ∧ ∀ i, i < m → f i ≠ i

noncomputable def OppositeRows (f : Motion) (gs hs : Rows) : Prop :=
  ∀ r, r ∈ gs → r.map f ∈ hs

noncomputable def Symplectic (f : Motion) (gs : Rows) : Prop :=
  ∀ x, x ∈ gs → ∀ y, y ∈ gs → parity (vector x) (y.map f) = false

theorem commutation {f : Motion} {gs hs : Rows}
    (orth : OrbitOrthogonal gs hs) (bar : OppositeRows f gs hs) :
    Symplectic f gs :=
  fun x hx _ hy => orth x hx _ (bar _ hy)

/-- A list of site representatives covers an error if it accounts
    for every letter. A letter and its mate can use the same site. -/
noncomputable def expandedSites (f : Motion) (rs : Support) : Support :=
  rs ++ rs.map f

theorem sumOfLengths (a b : Support) : (a ++ b).length = a.length+b.length := by
  induction a with
  | nil => exact (Nat.zero_add _).symm
  | cons x a ih =>
    change (a ++ b).length+1 = a.length+1+b.length
    rw [ih, Nat.add_assoc, Nat.add_comm b.length 1, ← Nat.add_assoc]

theorem lengthOnSites (f : Motion) (xs : Support) : (xs.map f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg Nat.succ ih

theorem expandedLength (f : Motion) (rs : Support) :
    (expandedSites f rs).length = 2*rs.length := by
  unfold expandedSites
  rw [sumOfLengths, lengthOnSites, Nat.two_mul]

noncomputable def testCover (f : Motion) (letters reps : Support) : Bool :=
  every (vector (expandedSites f reps)) letters

theorem coverFromTest {f : Motion} {letters reps : Support}
    (h : testCover f letters reps = true) : Covers (expandedSites f reps) letters :=
  fun _ m => oddMember (holdsAt h m)

noncomputable def PauliLogical (m : Nat) (f : Motion) (gs : Rows) (e : Support) : Prop :=
  Inside m e ∧ Distinct e ∧ (∀ r, r ∈ gs → parity (vector (r.map f)) e = false) ∧
  ¬ Represented gs e

noncomputable def PauliRange (m lo hi : Nat) (f : Motion) (gs : Rows) : Prop :=
  (∀ e w, PauliLogical m f gs e → Covers (expandedSites f w) e → lo ≤ w.length) ∧
  (∃ e w, PauliLogical m f gs e ∧ Covers (expandedSites f w) e ∧ w.length = hi)

theorem swapBackRows {m : Nat} {f : Motion} {gs hs : Rows}
    (paired : Paired m f) (opp : OppositeRows f hs gs)
    (dom : ∀ r, r ∈ hs → Inside m r) {x : Support}
    (h : PauliLogical m f gs x) : NullWord hs x := by
  intro r hr
  have t := h.2.2.1 _ (opp _ hr)
  rw [backMap paired.1 (dom _ hr)] at t
  exact t

theorem physicalPauli {m b lo hi wt : Nat} {f : Motion} {gs hs : Rows}
    {x w : Support} (paired : Paired m f) (forward : OppositeRows f gs hs)
    (back : OppositeRows f hs gs) (dom : ∀ r, r ∈ hs → Inside m r)
    (radius : KernelBound m b hs) (round : 2*lo ≤ b+1)
    (upper : Detector m wt gs hs x) (sites : Covers (expandedSites f w) x)
    (size : w.length = hi) : PauliRange m lo hi f gs := by
  constructor
  · intro e reps log cover
    have nz : e ≠ [] := by
      intro eq
      subst e
      exact log.2.2.2 (emptyGenerated gs)
    have z := swapBackRows paired back dom log
    have y := Nat.le_trans (radius _ nz log.1 log.2.1 z) (coverLength log.2.1 cover)
    rw [expandedLength] at y
    cases Nat.lt_or_ge reps.length lo with
    | inr q => exact q
    | inl q =>
      have t := Nat.mul_le_mul_left 2 q
      rw [Nat.mul_succ] at t
      have u := Nat.le_trans (Nat.le_trans t round) (Nat.succ_le_succ y)
      exact False.elim (Nat.lt_irrefl _ u)
  · have v := detectorPlaced upper
    exact ⟨x, w, ⟨v.1, v.2.1, (fun r hr => v.2.2 _ (forward r hr)), upper.2.2.2.1⟩,
      sites, size⟩

/-- Necessary symplectic test for a sitewise projection splitting a code.
    Its diagonal entries on a pair sum to one. Off-diagonal entries are free. -/
noncomputable def projectedProduct (f : Motion) (a c : Probe) (y : Support) (q : Nat) : Bool :=
  (if vector y (f q) then a q else false) ^^
  (if vector y q then c q else false)

noncomputable def CompatibleProjection (m : Nat) (f : Motion) (gs : Rows) (a c : Probe) : Prop :=
  (∀ q, q < m → a (f q) = !(a q)) ∧
  ∀ x, x ∈ gs → ∀ y, y ∈ gs → parity (projectedProduct f a c y) x = false

noncomputable def NoProjection (m : Nat) (f : Motion) (gs : Rows) : Prop :=
  ∀ a c, ¬ CompatibleProjection m f gs a c

/-- Physical row weight is the least number of sites that cover it.
    A Y component consumes one site. -/
noncomputable def SiteLimit (m k : Nat) (f : Motion) (gs : Rows) : Prop :=
  (∀ r, r ∈ gs → ∃ w, Inside m w ∧ Covers (expandedSites f w) r ∧ w.length ≤ k) ∧
  ∃ r, r ∈ gs ∧ ∀ w, Inside m w → Covers (expandedSites f w) r → k ≤ w.length

theorem inJoined {x : Nat} {xs ys : Support} :
    x ∈ (xs ++ ys) ↔ x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil =>
    constructor
    · exact fun h => .inr h
    · intro h
      cases h with
      | inl a => cases a
      | inr b => exact b
  | cons a xs ih =>
    constructor
    · intro h
      cases h with
      | head => exact .inl (.head _)
      | tail _ q =>
        cases ih.mp q with
        | inl e => exact .inl (.tail _ e)
        | inr e => exact .inr e
    · intro h
      cases h with
      | inl v =>
        cases v with
        | head => exact .head _
        | tail _ q => exact .tail _ (ih.mpr (.inl q))
      | inr q => exact .tail _ (ih.mpr (.inr q))

theorem imageIn (f : Motion) {q : Nat} {xs : Support} (h : q ∈ xs) :
    f q ∈ xs.map f := by
  induction h with
  | head => exact .head _
  | tail _ _ t => exact .tail _ t

theorem coverSites {m : Nat} {f : Motion} {r w : Support}
    (pair : Paired m f) (dom : Inside m w) (cov : Covers (expandedSites f w) r) :
    Covers (expandedSites f w) (expandedSites f r) := by
  intro q h
  have closed (i : Nat) (hi : i ∈ expandedSites f w) : f i ∈ expandedSites f w := by
    cases inJoined.mp hi with
    | inl a => exact inJoined.mpr (.inr (imageIn f a))
    | inr a =>
      have t := imageIn f a
      rw [backMap pair.1 dom] at t
      exact inJoined.mpr (.inl t)
  cases inJoined.mp h with
  | inl a => exact cov q a
  | inr a =>
    clear h
    induction r with
    | nil => cases a
    | cons x xs ih =>
      cases a with
      | head => exact closed _ (cov _ (.head _))
      | tail _ u => exact ih (fun i j => cov i (.tail _ j)) u

theorem siteLimitSound {m k : Nat} {f : Motion} {gs : Rows} {r : Support}
    (pair : Paired m f) (dom : ∀ x, x ∈ gs → Inside m x)
    (bound : Weight k gs) (row : r ∈ gs) (wide : Distinct (expandedSites f r)) :
    SiteLimit m k f gs := by
  constructor
  · intro x hx
    exact ⟨x, dom x hx, (fun _ z => inJoined.mpr (.inl z)), Nat.le_of_eq (bound x hx).1⟩
  · refine ⟨r, row, ?_⟩
    intro w dw h
    have d := coverLength wide (coverSites pair dw h)
    rw [expandedLength, expandedLength, (bound r row).1] at d
    cases Nat.lt_or_ge w.length k with
    | inr u => exact u
    | inl u =>
      have v := Nat.le_trans (Nat.mul_le_mul_left 2 u) d
      rw [Nat.mul_succ] at v
      exact False.elim (Nat.lt_irrefl _ (Nat.le_of_succ_le v))

theorem wideSound (xs : Support) (h : rowTest xs.length xs = true) : Distinct xs :=
  (weightSound _ [xs] (by change (rowTest xs.length xs && true) = true; rw [h]; rfl)
    xs (.head _)).2

noncomputable def reflectCheck (p : Nat) (f : Motion) (q : Nat) : Bool :=
  (!Nat.beq (f q) q) && Nat.beq (f (phase p 1 q)) (previous p (f q))

structure Reflection (p n : Nat) (f : Motion) : Prop where
  paired : Paired n f
  opposite : ∀ q, q < n → f (phase p 1 q) = previous p (f q)

theorem reflectionTest {n p t : Nat} {f : Motion}
    (whole : batch n (siteTest n f f) t = true)
    (test : batch n (reflectCheck p f) t = true) : Reflection p n f := by
  refine ⟨⟨batchMove whole, ?_⟩, ?_⟩
  · intro q hq e
    have ne := (both (batchSound test q hq)).1
    rw [e, sameBit] at ne
    cases ne
  · intro q hq
    exact Nat.eq_of_beq_eq_true (both (batchSound test q hq)).2

theorem reflectionRow {p n : Nat} {f : Motion} (h : Reflection p n f)
    {r : Support} (dom : Inside n r) :
    (r.map (phase p 1)).map f = (r.map f).map (previous p) := by
  induction r with
  | nil => rfl
  | cons q qs ih =>
    change f (phase p 1 q) :: (qs.map (phase p 1)).map f =
      previous p (f q) :: (qs.map f).map (previous p)
    rw [h.opposite q (dom _ (.head _)), ih (fun _ m => dom _ (.tail _ m))]

theorem rootImage {f : Motion} {rs ss : Rows}
    (same : rs.map (fun x => x.map f) = ss) :
    OppositeRows f rs ss := by
  subst ss
  intro r hr
  induction hr with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem reflectedRows {p b : Nat} {f : Motion} {rs ss : Rows} (hp : 0 < p)
    (h : Reflection p (p*b) f) (a : Seeds (p*b) rs) (c : Seeds (p*b) ss)
    (matchSeeds : rs.map (fun x => x.map f) = ss) :
    OppositeRows f (cyclic p rs) (cyclic p ss) := by
  have act : ∀ x, FromRoot (phase p 1) rs x →
      Inside (p*b) x ∧ x.map f ∈ cyclic p ss := by
    intro x hx
    induction hx with
    | @start y hy =>
      have t := shiftPresent (rootImage matchSeeds _ hy) hp
      rw [shiftZero hp] at t
      exact ⟨a.inside _ hy, t⟩
    | next _ ih =>
      refine ⟨mapInside (periodExchange hp b) ih.1, ?_⟩
      rw [reflectionRow h ih.1]
      exact (periodStable hp c.inside _ ih.2).2
  exact fun r hr => (act r (periodGenerated hp _ r hr)).2

theorem checkDimension (p : Nat) (rows : Rows) {k n : Nat}
    (e : p*rows.length + k = n) : (cyclic p rows).length + k = n := by
  rw [cyclicSize]
  exact e

noncomputable def orbit144PatternX : Rows :=
  [[96, 129, 144, 186, 192, 231, 240, 280],
    [48, 81, 144, 173, 195, 238, 253, 286],
    [0, 37, 144, 172, 199, 220, 246, 282],
    [0, 47, 59, 75, 118, 141, 245, 271],
    [0, 42, 48, 84, 117, 125, 206, 222]]

noncomputable def bits144X : Rows := cyclic 24 orbit144PatternX

theorem Code144SeedsX : Seeds 288 orbit144PatternX :=
  ⟨smallRows (Eq.refl true), weightSound _ _ (Eq.refl true)⟩

noncomputable def orbit144PatternZ : Rows :=
  [[120, 111, 168, 150, 216, 201, 264, 248],
    [72, 63, 168, 163, 237, 194, 275, 242],
    [24, 11, 168, 164, 233, 212, 282, 246],
    [24, 1, 85, 69, 122, 99, 283, 257],
    [24, 6, 72, 60, 123, 115, 226, 210]]

noncomputable def bits144Z : Rows := cyclic 24 orbit144PatternZ

theorem Code144SeedsZ : Seeds 288 orbit144PatternZ :=
  ⟨smallRows (Eq.refl true), weightSound _ _ (Eq.refl true)⟩

noncomputable def orbit144BookZ : Advice :=
  [(0, (4,18),
       [(42, [(2,13), (2,18), (3,18)]),
        (54, [(1,15), (2,13), (3,9)]),
        (90, [(1,18), (2,13), (3,5)]),
        (109, [(0,22), (2,13), (3,10)]),
        (141, [(0,21), (2,13), (3,19)]),
        (204, [(0,3), (1,10), (2,16)]),
        (220, [(0,4), (2,11), (2,13)])]),
    (24, (2,0),
       [(11, [(3,0), (3,10), (4,0)]),
        (164, [(0,14), (1,1), (3,0)]),
        (168, [(0,0), (1,0), (3,0)]),
        (212, [(0,11), (1,18), (3,0)]),
        (233, [(0,17), (1,20), (3,0)]),
        (246, [(0,22), (1,4), (3,0)]),
        (282, [(0,18), (1,7), (3,0)])]),
    (48, (1,9),
       [(81, [(3,3), (3,20), (4,9)]),
        (148, [(2,8), (3,3), (4,12)]),
        (177, [(0,9), (2,9), (3,3)]),
        (203, [(0,2), (2,15), (3,3)]),
        (222, [(0,6), (2,13), (3,3)]),
        (251, [(0,3), (2,5), (3,3)]),
        (284, [(0,20), (2,2), (3,1)])]),
    (72, (1,0),
       [(63, [(3,11), (3,18), (4,0)]),
        (163, [(0,13), (2,23), (4,0)]),
        (168, [(0,0), (2,0), (3,11)]),
        (194, [(0,17), (2,6), (3,11)]),
        (237, [(0,21), (2,4), (3,11)]),
        (242, [(0,18), (2,20), (3,9)]),
        (275, [(0,11), (2,17), (3,11)])]),
    (96, (0,9),
       [(129, [(3,7), (3,21), (4,5)]),
        (159, [(1,20), (2,19), (3,21)]),
        (177, [(1,9), (2,9), (3,21)]),
        (210, [(1,16), (3,21), (4,0)]),
        (225, [(1,12), (2,16), (4,5)]),
        (257, [(1,15), (2,11), (3,0)]),
        (273, [(1,22), (2,15), (3,14)])]),
    (120, (0,0),
       [(111, [(3,12), (3,22), (4,20)]),
        (150, [(1,11), (2,10), (4,21)]),
        (168, [(1,0), (2,0), (3,22)]),
        (201, [(1,7), (2,13), (3,22)]),
        (216, [(1,3), (2,7), (3,22)]),
        (248, [(1,6), (2,2), (3,15)]),
        (264, [(2,6), (3,5), (3,22)])]),
    (144, (0,18),
       [(105, [(1,5), (2,4), (3,6)]),
        (138, [(1,5), (2,4), (4,15)]),
        (186, [(1,5), (1,18), (2,4)]),
        (195, [(1,1), (1,5), (2,4)]),
        (234, [(1,21), (2,1), (2,4)]),
        (242, [(1,0), (1,5), (2,20)]),
        (282, [(1,5), (1,7), (2,0)])]),
    (168, (0,0),
       [(111, [(1,0), (2,0), (3,12)]),
        (120, [(1,0), (2,0), (3,22)]),
        (150, [(1,0), (1,11), (2,0)]),
        (201, [(1,0), (1,7), (2,13)]),
        (216, [(1,0), (1,3), (2,0)]),
        (248, [(1,0), (1,6), (2,0)]),
        (264, [(1,0), (1,13), (2,0)])]),
    (192, (0,15),
       [(102, [(1,22), (3,3), (4,6)]),
        (135, [(1,22), (2,4), (3,13)]),
        (165, [(1,2), (1,22), (2,1)]),
        (183, [(1,15), (1,22), (2,4)]),
        (231, [(1,18), (1,22), (2,4)]),
        (263, [(1,21), (1,22), (2,4)]),
        (279, [(1,4), (1,22), (3,20)])]),
    (216, (0,0),
       [(111, [(1,3), (2,7), (4,14)]),
        (120, [(1,3), (2,7), (3,22)]),
        (150, [(1,3), (2,7), (2,10)]),
        (168, [(1,0), (1,3), (2,0)]),
        (201, [(1,3), (1,7), (2,13)]),
        (248, [(1,3), (1,6), (2,7)]),
        (264, [(1,3), (1,13), (2,6)])]),
    (240, (0,16),
       [(103, [(1,22), (2,18), (3,7)]),
        (136, [(1,22), (2,18), (3,7)]),
        (166, [(1,3), (1,22), (2,18)]),
        (184, [(1,16), (1,22), (2,16)]),
        (193, [(1,22), (1,23), (2,5)]),
        (232, [(1,19), (1,22), (2,23)]),
        (280, [(1,5), (1,22), (2,18)])]),
    (264, (0,0),
       [(111, [(1,13), (2,6), (3,5)]),
        (120, [(2,6), (3,5), (3,22)]),
        (150, [(1,11), (1,13), (2,6)]),
        (168, [(1,0), (1,13), (2,0)]),
        (201, [(1,7), (1,13), (3,5)]),
        (216, [(1,3), (1,13), (2,6)]),
        (248, [(1,6), (1,13), (2,2)])])]

noncomputable def Code144LabelsZ : PaintBook :=
  [(0, [(42, 47, 0x4064a20000200140a000400),
         (54, 49, 0x2612001008001a009400),
         (90, 56, 0x10004a0406440000002004008008),
         (109, 50, 0xa202226004000140000040044),
         (141, 37, 0x2240020800189000601),
         (204, 29, 0xa101820002a100),
         (220, 37, 0x406002120018182240)]),
   (24, [(11, 41, 0x218100240400814840088),
         (164, 43, 0x100001100461080200a02),
         (168, 45, 0x82002140881491000400),
         (212, 60, 0x840040800824801400018000801000),
         (233, 44, 0x1010800040082a41084900),
         (246, 39, 0x4208108100108401240),
         (282, 46, 0x504000100440a812222)]),
   (48, [(81, 45, 0x18000800580050202044200),
         (148, 49, 0x440020840088040080102),
         (177, 43, 0x2120042004010080240042),
         (203, 38, 0x8144200202000024056),
         (222, 37, 0x60020200181822401),
         (251, 44, 0x8480800620481504000080),
         (284, 52, 0x2902020250000014101080)]),
   (72, [(63, 62, 0x224002001000800400204502080040),
         (163, 49, 0x410001aa0000002240100021),
         (168, 35, 0x21408080602094),
         (194, 38, 0x1091201900488400800),
         (237, 57, 0x80000000081180142840000006),
         (242, 48, 0x12014000000000100084082),
         (275, 49, 0x4100a9000001220140102)]),
   (96, [(129, 48, 0x460100108020101010220202),
         (159, 56, 0x400a04062000000024400081180),
         (177, 43, 0x122048024018000048840),
         (210, 47, 0x48800420000904020020010),
         (225, 54, 0x81129120002000102800000140),
         (257, 39, 0x85a00845000a0080100),
         (273, 58, 0x10080042000400002200060090)]),
   (120, [(111, 48, 0x100422408008404048080804),
         (150, 41, 0x20010000014809018800a),
         (168, 31, 0x499020100660048),
         (201, 52, 0x4400280400008420a012400001),
         (216, 59, 0x40802002000004400021600088000),
         (248, 64, 0x205010000198100824020800),
         (264, 46, 0x100024124002008012a1100)]),
   (144, [(105, 56, 0x20000000008111880046001902),
         (138, 41, 0x102a10180000048090108),
         (186, 33, 0x405020210820429),
         (195, 56, 0x210000000004000448821020409),
         (234, 54, 0xa40800080004084000005006060),
         (242, 27, 0x482010582918),
         (282, 51, 0x1258000000128124920000000)]),
   (168, [(111, 43, 0x100604881221800400000),
         (120, 31, 0x499020100660048),
         (150, 47, 0x21100000820160000a160),
         (201, 58, 0x10908000001000060421200804),
         (216, 53, 0x10842008108005204200),
         (248, 57, 0x4098000000044008400a1082040),
         (264, 50, 0x22008404018200008004410)]),
   (192, [(102, 43, 0x40020148022080020510),
         (135, 67, 0x8020004000091200180001040100800),
         (165, 47, 0x20100008800120100a0611),
         (183, 70, 0x80044022010800000001005042820000000),
         (231, 56, 0x40a0012200000102100400408),
         (263, 57, 0x660006000000006001006180),
         (279, 44, 0xa00820420a10450041000)]),
   (216, [(111, 63, 0x20004080200004020041006021084),
         (120, 59, 0x40802002000004400021600088000),
         (150, 39, 0x2005080005080a00821),
         (168, 53, 0x10842008108005204200),
         (201, 65, 0x1020040802000004102110200428),
         (248, 58, 0x8024240000000410810808420001),
         (264, 24, 0x202064110980)]),
   (240, [(103, 44, 0x1000001810000aa1186400),
         (136, 44, 0x1000001810000aa1186400),
         (166, 27, 0x100840060a4066),
         (184, 46, 0x86008000220400840091410),
         (193, 57, 0x1980018000000098004018600),
         (232, 54, 0x4a0080108001108004000004242),
         (280, 40, 0x88451202042018008004)]),
   (264, [(111, 43, 0x2204801001900400880010),
         (120, 46, 0x100024124002008012a1100),
         (150, 57, 0x4920000011200168000000120008),
         (168, 50, 0x22008404018200008004410),
         (201, 43, 0x1102600082400800440880),
         (216, 24, 0x202064110980),
         (248, 32, 0x4089050860020810)])]

theorem Code144Lower : KernelBound 288 5 bits144Z :=
  coloredLower (p := 24) (b := 12) (t := 3) orbit144BookZ Code144LabelsZ
    (Nat.zero_lt_succ _) Code144SeedsZ (Eq.refl true)

noncomputable def rowOffsets3 : Offsets := [(3130553940, 0), (3130553906, 24), (3130553872, 48), (3126080016, 72), (2555654672, 96)]

noncomputable def Code144Readings : List Reading := [
    (0x11001000111110110001011110110010001111100100010101110101101010110110011110101011011001100111010001000000000100110000000110110000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x442442242242224402422221, 0x442440242224044024204422, 0x222442442240222224244222, 0x202202200200022222022, 0x220022202220202202020220]),
    (0x10001011100110100001010000100010111010101010111111100001111010000101000111101000010001111100100010111100000110000000001010000000000000000000110000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x224442222240222222424220, 0x224222222624224020022423, 0x224262222242420222224020, 0x20200200002000202220222, 0x202222222200002222020]),
    (0x101001100101100101101010101010011001011011011000110110000010111001000100001011100100010111011010010100100010100111000000000010000000000000000000100000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x222262222422222242242220, 0x222222224422220422224242, 0x222224222222224042224223, 0x220202020200220020220220, 0x202220220200020222002]),
    (0x100000111101001011010100001000001111010110110100000100100101101010011010010110101001110000010100000110100111011000000111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x442422422224224220220220, 0x242222042242422204422220, 0x222442202024042042422422, 0x202202000020000022220201, 0x20022200000200200202202]),
    (0x10000010010110110110010100100000100101110101100001011100001001100011000000100110101100110101110011111101010001111000000001000000000000000000000110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x204222222444202222224422, 0x222222222442242222222222, 0x222222422440222220442222, 0x22002002000002002022222, 0x22002202022200002002201])]

theorem Code144Independent : Independent bits144X :=
  rowsRank (p := 24) (b := 12) (k := 5) (w := 9) rowOffsets3 Code144Readings
    (Nat.zero_lt_succ _) Code144SeedsX (Eq.refl true) (Eq.refl true)

noncomputable def bits144Word : Support := [17, 31, 65, 77, 79, 83, 106, 120, 145, 173, 174, 181, 201, 207, 253, 277]

noncomputable def bits144Sites : Support := [17, 61, 65, 67, 96, 106, 145, 155, 162, 163, 201, 207, 251, 253]

noncomputable def Code144Totals : List Nat :=
  [0x20000020000002200002, 0x20200022200200, 0x20000020000022200000, 0x20202020000000020000000, 0x2000002000200020200000]

noncomputable def Code144Dual : Reading :=
  (0x11000011000011000011110000110000110000110000111101000010111101000010001011110100001011110100100000100000100000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x222222422200222222422200, 0x222202024222222202024222, 0x222042220222222042220222, 0x200002200002200002200002, 0x20222202000020222202])

theorem Code144Upper : Detector 288 16 bits144X bits144Z bits144Word :=
  rowsDetector (p := 24) (b := 12) (k := 5) (w := 9) Code144Totals Code144Dual
    (Nat.zero_lt_succ _) Code144SeedsX Code144SeedsZ rfl rfl (Eq.refl true)

noncomputable def Code144Pairs : List (List Nat) :=
  [[0x2022000002000000000, 0x20002000000000000200000, 0x20002000000000000020000, 0x2000000000000020000000, 0x2200000],
   [0x20002000000000000200000, 0x202000200020, 0x20220000, 0x200000000000000002000, 0x2002000000000],
   [0x20002000000000000020000, 0x20220000, 0x20200000020002, 0x200000000020000000000000, 0x2000020000000000000],
   [0x2000000000000020000000, 0x200000000000000002000, 0x200000000020000000000000, 0x200020000202000000000000, 0x200002000000000000002000],
   [0x2200000, 0x2002000000000, 0x2000020000000000000, 0x200002000000000000002000, 0x202000002000000000200]]

theorem Code144Orthogonal : OrbitOrthogonal bits144X bits144Z :=
  rowsCommute (p := 24) (b := 12) (k := 5) Code144Pairs (Nat.zero_lt_succ _)
    Code144SeedsX Code144SeedsZ (Eq.refl true)

theorem Code144Reflection : Reflection 24 288 (mate 24) :=
  reflectionTest (t := 9) (Eq.refl true) (Eq.refl true)

theorem Code144PartnerX : OppositeRows (mate 24) bits144X bits144Z :=
  reflectedRows (p := 24) (b := 12) (Nat.zero_lt_succ _) Code144Reflection
    Code144SeedsX Code144SeedsZ (Eq.refl orbit144PatternZ)

theorem Code144PartnerZ : OppositeRows (mate 24) bits144Z bits144X :=
  reflectedRows (p := 24) (b := 12) (Nat.zero_lt_succ _) Code144Reflection
    Code144SeedsZ Code144SeedsX (Eq.refl orbit144PatternX)

theorem Code144NotSplit : NoProjection 288 (mate 24) bits144X := by
  intro a c h
  have m51 : [3, 40, 147, 175, 202, 223, 249, 285] ∈ bits144X :=
    shiftPresent (seeds := orbit144PatternX) (p := 24) (r := 3) (u := [0, 37, 144, 172, 199, 220, 246, 282]) (.tail _ (.tail _ (.head _))) (by decide)
  have m56 : [8, 45, 152, 180, 207, 228, 254, 266] ∈ bits144X :=
    shiftPresent (seeds := orbit144PatternX) (p := 24) (r := 8) (u := [0, 37, 144, 172, 199, 220, 246, 282]) (.tail _ (.tail _ (.head _))) (by decide)
  have m75 : [3, 26, 62, 78, 97, 120, 248, 274] ∈ bits144X :=
    shiftPresent (seeds := orbit144PatternX) (p := 24) (r := 3) (u := [0, 47, 59, 75, 118, 141, 245, 271]) (.tail _ (.tail _ (.tail _ (.head _)))) (by decide)
  have m94 : [22, 45, 57, 73, 116, 139, 243, 269] ∈ bits144X :=
    shiftPresent (seeds := orbit144PatternX) (p := 24) (r := 22) (u := [0, 47, 59, 75, 118, 141, 245, 271]) (.tail _ (.tail _ (.tail _ (.head _)))) (by decide)
  have m104 : [8, 26, 56, 92, 101, 133, 214, 230] ∈ bits144X :=
    shiftPresent (seeds := orbit144PatternX) (p := 24) (r := 8) (u := [0, 42, 48, 84, 117, 125, 206, 222]) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by decide)
  have m118 : [22, 40, 70, 82, 115, 123, 204, 220] ∈ bits144X :=
    shiftPresent (seeds := orbit144PatternX) (p := 24) (r := 22) (u := [0, 42, 48, 84, 117, 125, 206, 222]) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by decide)
  have e0 := h.2 _ m51 _ m56
  change ((a 3 ^^ false) ^^ ((a 40 ^^ false) ^^ (false ^^ (false ^^ (false ^^ (false ^^ (false ^^ (false ^^ false)))))))) = false at e0
  have v0_8 : a 40 = !(a 8) := h.1 8 (by decide)
  rw [v0_8] at e0
  have e1 := h.2 _ m75 _ m94
  change ((a 3 ^^ false) ^^ ((a 26 ^^ false) ^^ (false ^^ (false ^^ (false ^^ (false ^^ (false ^^ (false ^^ false)))))))) = false at e1
  have v1_22 : a 26 = !(a 22) := h.1 22 (by decide)
  rw [v1_22] at e1
  have e2 := h.2 _ m104 _ m118
  change ((a 8 ^^ false) ^^ ((a 26 ^^ false) ^^ (false ^^ (false ^^ (false ^^ (false ^^ (false ^^ (false ^^ false)))))))) = false at e2
  have v2_22 : a 26 = !(a 22) := h.1 22 (by decide)
  rw [v2_22] at e2
  revert e2 e1 e0
  generalize a 3 = b3
  generalize a 8 = b8
  generalize a 22 = b22
  cases b3 <;> cases b8 <;> cases b22 <;> intro t u v <;> contradiction

theorem Code144Weight : Weight 8 bits144X :=
  rowsWeight (p := 24) (b := 12) (Nat.zero_lt_succ _) Code144SeedsX

theorem Code144Physical : SiteLimit 288 8 (mate 24) bits144X :=
  siteLimitSound Code144Reflection.paired (memberBounds (p := 24) (b := 12) (Nat.zero_lt_succ _) Code144SeedsX)
    Code144Weight (shiftPresent (seeds := orbit144PatternX) (p := 24) (r := 0) (u := [96, 129, 144, 186, 192, 231, 240, 280]) (.head _) (by decide)) (wideSound _ (Eq.refl true))

/-- A direct membership check for a supplied list of physical letters. -/
noncomputable def recorded (q : Nat) : Support → Bool
  | [] => false
  | a :: xs => if Nat.beq q a then true else recorded q xs

theorem recordedEntry {q : Nat} {xs : Support} (t : recorded q xs = true) :
    q ∈ xs := by
  induction xs with
  | nil => cases t
  | cons a xs ih =>
    unfold recorded at t
    cases h : Nat.beq q a with
    | false =>
      rw [h] at t
      exact .tail _ (ih t)
    | true =>
      cases Nat.eq_of_beq_eq_true h
      exact .head _

theorem listedCover {f : Motion} {letters reps : Support} (xs : Support)
    (matchList : expandedSites f reps = xs)
    (ok : every (fun q => recorded q xs) letters = true) :
    Covers (expandedSites f reps) letters := by
  rw [matchList]
  exact fun _ h => recordedEntry (holdsAt (f := fun q => recorded q xs) ok h)

noncomputable def orbit306PatternX : Rows :=
  [[204, 281, 306, 390, 408, 471, 510, 604],
    [102, 175, 306, 386, 429, 490, 547, 592],
    [0, 94, 306, 406, 457, 508, 528, 594],
    [0, 54, 142, 154, 254, 268, 531, 586],
    [0, 83, 146, 167, 223, 301, 442, 504]]

noncomputable def bits306X : Rows := cyclic 51 orbit306PatternX

theorem Code306SeedsX : Seeds 612 orbit306PatternX :=
  ⟨smallRows (Eq.refl true), weightSound _ _ (Eq.refl true)⟩

noncomputable def orbit306PatternZ : Rows :=
  [[255, 229, 357, 324, 459, 447, 561, 518],
    [153, 131, 357, 328, 489, 428, 575, 530],
    [51, 8, 357, 308, 461, 410, 594, 528],
    [51, 48, 164, 152, 256, 242, 591, 536],
    [51, 19, 160, 139, 287, 209, 476, 414]]

noncomputable def bits306Z : Rows := cyclic 51 orbit306PatternZ

theorem Code306SeedsZ : Seeds 612 orbit306PatternZ :=
  ⟨smallRows (Eq.refl true), weightSound _ _ (Eq.refl true)⟩

noncomputable def orbit306BookZ : Advice :=
  [(0, (2,43),
       [(94, [(3,3), (3,43), (4,32), (4,43)]),
        (351, [(0,27), (1,23), (3,3), (4,32)]),
        (400, [(0,43), (1,43), (3,3), (4,32)]),
        (453, [(0,6), (1,25), (3,3), (4,32)]),
        (504, [(0,45), (1,15), (3,3), (4,28)]),
        (520, [(0,2), (1,41), (3,3), (3,35)]),
        (586, [(0,25), (1,11), (3,3), (3,46)])]),
    (51, (2,0),
       [(8, [(3,0), (3,11), (4,0), (4,40)]),
        (308, [(0,35), (1,31), (3,0), (4,0)]),
        (357, [(0,0), (1,0), (3,0), (4,0)]),
        (410, [(0,14), (1,33), (3,0), (4,0)]),
        (461, [(0,2), (1,23), (3,0), (4,0)]),
        (528, [(0,10), (1,49), (3,0), (3,43)]),
        (594, [(0,33), (1,19), (3,0), (3,3)])]),
    (102, (1,22),
       [(175, [(3,1), (3,11), (4,14), (4,15)]),
        (350, [(0,26), (2,42), (3,1), (4,14)]),
        (379, [(0,22), (2,22), (3,1), (4,14)]),
        (450, [(0,3), (2,40), (3,1), (4,14)]),
        (460, [(0,1), (2,50), (3,1), (4,14)]),
        (552, [(0,34), (2,24), (3,1), (3,16)]),
        (597, [(0,36), (2,3), (3,1), (3,6)])]),
    (153, (1,0),
       [(131, [(3,30), (3,40), (4,43), (4,44)]),
        (328, [(0,4), (2,20), (3,40), (4,44)]),
        (357, [(0,0), (2,0), (3,40), (4,44)]),
        (428, [(0,32), (2,18), (3,40), (4,14)]),
        (489, [(0,30), (2,28), (3,40), (4,13)]),
        (530, [(0,12), (2,2), (3,40), (3,45)]),
        (575, [(0,14), (2,32), (3,35), (3,40)])]),
    (204, (0,26),
       [(281, [(3,13), (3,25), (4,45), (4,46)]),
        (350, [(1,22), (2,42), (3,13), (4,46)]),
        (383, [(1,26), (2,26), (3,13), (4,46)]),
        (422, [(1,45), (2,12), (3,13), (4,8)]),
        (485, [(1,47), (2,24), (3,13), (4,9)]),
        (544, [(1,14), (2,16), (3,8), (3,13)]),
        (587, [(1,12), (2,44), (3,13), (3,47)])]),
    (255, (0,0),
       [(229, [(3,38), (3,50), (4,19), (4,20)]),
        (324, [(1,47), (2,16), (3,50), (4,19)]),
        (357, [(1,0), (2,0), (3,50), (4,19)]),
        (447, [(1,19), (2,37), (3,50), (4,19)]),
        (459, [(1,21), (2,49), (3,50), (4,19)]),
        (518, [(1,39), (2,41), (3,33), (3,50)]),
        (561, [(1,37), (2,18), (3,21), (3,50)])]),
    (306, (0,33),
       [(211, [(1,29), (2,49), (3,20), (4,2)]),
        (288, [(1,29), (2,49), (3,32), (4,1)]),
        (390, [(1,29), (1,33), (2,33), (2,49)]),
        (429, [(1,1), (1,29), (2,19), (2,49)]),
        (492, [(1,3), (1,29), (2,49), (4,16)]),
        (551, [(1,21), (1,29), (2,23), (3,15)]),
        (594, [(1,19), (1,29), (2,0), (2,49)])]),
    (357, (0,0),
       [(229, [(1,0), (2,0), (3,38), (4,20)]),
        (255, [(1,0), (2,0), (3,50), (4,19)]),
        (324, [(1,0), (1,47), (2,0), (2,16)]),
        (447, [(1,0), (1,19), (2,37), (4,33)]),
        (459, [(1,0), (1,21), (2,0), (2,49)]),
        (518, [(1,0), (1,39), (2,0), (2,41)]),
        (561, [(1,0), (1,37), (2,0), (3,21)])]),
    (408, (0,12),
       [(241, [(1,31), (2,49), (3,50), (4,32)]),
        (267, [(1,31), (2,49), (3,11), (4,31)]),
        (336, [(1,8), (1,31), (2,28), (2,49)]),
        (369, [(1,12), (1,31), (2,49), (4,45)]),
        (471, [(1,31), (1,33), (2,10), (2,49)]),
        (530, [(1,0), (1,31), (2,2), (2,49)]),
        (573, [(1,31), (1,49), (2,30), (3,33)])]),
    (459, (0,0),
       [(229, [(1,21), (2,49), (3,38), (4,20)]),
        (255, [(1,21), (2,49), (3,50), (4,19)]),
        (324, [(1,21), (1,47), (2,16), (4,34)]),
        (357, [(1,0), (1,21), (2,0), (2,49)]),
        (447, [(1,19), (1,21), (2,37), (2,49)]),
        (518, [(1,21), (1,39), (2,49), (3,33)]),
        (561, [(1,21), (1,37), (2,18), (2,49)])]),
    (510, (0,43),
       [(221, [(1,31), (2,33), (3,25), (3,30)]),
        (298, [(1,31), (2,33), (3,25), (3,42)]),
        (316, [(1,31), (1,39), (2,33), (3,25)]),
        (400, [(1,31), (1,43), (2,33), (2,43)]),
        (439, [(1,11), (1,31), (2,29), (2,33)]),
        (502, [(1,13), (1,31), (2,41), (3,25)]),
        (604, [(1,29), (1,31), (2,10), (2,33)])]),
    (561, (0,0),
       [(229, [(1,37), (2,18), (3,21), (3,38)]),
        (255, [(1,37), (2,18), (3,21), (3,50)]),
        (324, [(1,37), (1,47), (2,16), (2,18)]),
        (357, [(1,0), (1,37), (2,0), (3,21)]),
        (447, [(1,19), (1,37), (2,18), (3,21)]),
        (459, [(1,21), (1,37), (2,18), (2,49)]),
        (518, [(1,37), (1,39), (2,18), (2,41)])])]

noncomputable def Code306LabelsZ : PaintBook :=
  [(0, [(94, 70, 0x10311c000220f040d2809204000200),
         (351, 111, 0x8018c007030000000000008030110c080b0440c0000400800008000),
         (400, 85, 0x1120c4000080c0a10c000c0200004200040320c0103),
         (453, 99, 0x80080030db0c602100041000c0c0c00000000002401),
         (504, 95, 0x8000000924018c20508000000f0c00013200c0040000),
         (520, 93, 0xc00030c14c00000401000ec0081000220000020428c00),
         (586, 78, 0xc870020002100930000c02c094030300420000)]),
   (51, [(8, 70, 0x4012009000330a00083c003014003004000),
         (308, 87, 0x2d004b0050402c000010302c020cc02000010200000),
         (357, 97, 0x2000000300c0401cc24041080208ec0000000000040200),
         (410, 102, 0x20000002040000000c900001110000d0030010300000800220),
         (461, 102, 0x200040020000010000d11088c100000d0030000300008),
         (528, 69, 0x20a30c42500c04043001038c012000200),
         (594, 66, 0x431000812132000d3003c9280c010000)]),
   (102, [(175, 104, 0x4000020001310042c80030c080000c40080000c41020000),
         (350, 79, 0x30c0400801243b00403208c0010020c05200),
         (379, 67, 0x20010134c01000006800000323cc2304),
         (450, 79, 0x3000c040000106c380400220800d0002c05020),
         (460, 104, 0xc88880000000000900000400010730300043000030040c008000),
         (552, 102, 0xc10088000004008050400004002006030000003000c),
         (597, 67, 0x20312104009c00007038c0300c800004)]),
   (153, [(131, 87, 0xf1000000000282003c000088404cc131000404280),
         (328, 103, 0x50000000008a0400000ff20000d40802c400200010c000),
         (357, 98, 0x5000000000c8c000c0c0800040244c3300002020022010),
         (428, 85, 0xc0000098300401208c000706830020000340001000),
         (489, 104, 0x4100008cc8c00001000080003006000302600000300403),
         (530, 87, 0xe000c2031418c80000074002000c0000a03140),
         (575, 142, 0x12000f000000000380c001000d1800000008000063000c00200010000000200004000)]),
   (204, [(281, 106, 0x1001020800230c003000c000110100080004022c004330200),
         (350, 93, 0x3c17230000001000020201000e00000800400001cc002),
         (383, 61, 0x20c470c0c000c2008c402020018c841),
         (422, 99, 0xc0001832400180001000080000000c3c820042103003),
         (485, 111, 0x2204380000cc00300080c01100000006400000020000000302100040),
         (544, 79, 0xb00048c000d00003009c720000140e0480),
         (587, 93, 0x3001600c0b03010c020030100203000800040000100028)]),
   (255, [(229, 75, 0xc1c0b00100f00840010c10420000238200048),
         (324, 106, 0x340030003002000000800d048800440c000004020c0020000423),
         (357, 76, 0x7200002010c08340c0000c2007000004420a4c),
         (447, 79, 0x20c1c00007000000480e0430c882100030080500),
         (459, 103, 0x6880000000c0840cc000100000d40030f400000010000802000),
         (518, 68, 0x10042300c803820000142201c5000b000c),
         (561, 90, 0x10a30000230000300003108ec001480306400)]),
   (306, [(211, 64, 0x53000cd000240030221c6208c6030),
         (288, 85, 0x60000002201000040d3030002304130002830c6000),
         (390, 120, 0x88cc0040d00000140c000202030000020000400021030000010020300),
         (429, 71, 0x10072c0010100c4a223080400400030300c0),
         (492, 60, 0xd0990017b00c020008030c01223),
         (551, 41, 0xc0046ca07c2a007f2040),
         (594, 77, 0x10e0318300000443000c0020204023000310809)]),
   (357, [(229, 76, 0x3200506000c09310c0004c2003000004020a0c),
         (255, 76, 0x7200002010c08340c0000c2007000004420a4c),
         (324, 61, 0x20004005312010c030e008000d084c),
         (447, 79, 0x10b08000020303000409002c84413000e3040000),
         (459, 97, 0x30800008040020082380400c430c300000100421010300),
         (518, 101, 0x8840c00000830000024034000000000300f40200a011400),
         (561, 97, 0x830800000040000000300400c430c308020920401012300)]),
   (408, [(241, 90, 0x40002440030070002106000320003000cc000682300),
         (267, 94, 0xc3000840400000410020000003310002232001c03012000),
         (336, 81, 0x34000100a04300300000c8104e002200300c00140),
         (369, 101, 0x10c000048b00000000b0000400000300f000000040000201852),
         (471, 77, 0x10008c40440002300000272300800100010c8e3),
         (530, 64, 0xe0021600830c4c00210c0900401302c0),
         (573, 107, 0x80200b00008340c00c0d040800000000c10000000600401000b00)]),
   (459, [(229, 106, 0x224120260010000003302300000130000044c00c0c0000002000),
         (255, 103, 0x6880000000c0840cc000100000d40030f400000010000802000),
         (324, 57, 0x3000013300487904000810c8c8),
         (357, 97, 0x30800008040020082380400c430c300000100421010300),
         (447, 71, 0x8c40023000400400232308c0401e30004),
         (518, 51, 0x3400cc80c040000c2900221021),
         (561, 142, 0x200c01080020000000306000000000040c0000040a001000032310c00000300010)]),
   (510, [(221, 123, 0x30c000030084000200012400103c0000000008c040000018c000000060),
         (298, 68, 0x3c10042300c80382000014220105000b),
         (316, 101, 0x8904dc00008400c0020000000045000000000200a300f03),
         (400, 71, 0x21080004ae0000f7324c000b000404010000),
         (439, 73, 0xc0034000100d4802400b000a432000040f0),
         (502, 51, 0x4087400cc80c040000c290022),
         (604, 73, 0x4004003008023048c50acd230000010)]),
   (561, [(229, 90, 0x10a30000230000300003108ec001480306400),
         (255, 90, 0x10a30000230000300003108ec001480306400),
         (324, 81, 0x20001f040001000042042230033010480000c0200),
         (357, 97, 0x830800000040000000300400c430c308020920401012300),
         (447, 63, 0x2d0020103c10122300d3000202401308),
         (459, 142, 0x200c01080020000000306000000000040c0000040a001000032310c00000300010),
         (518, 80, 0x4af004100000400000008f023110000230001080)])]

theorem Code306Lower : KernelBound 612 6 bits306Z :=
  coloredLower (p := 51) (b := 12) (t := 4) orbit306BookZ Code306LabelsZ
    (Nat.zero_lt_succ _) Code306SeedsZ (Eq.refl true)

noncomputable def rowOffsets4 : Offsets := [(3130553940, 0), (3130553906, 51), (3130553872, 102), (3126080016, 153), (2555654672, 204)]

noncomputable def Code306Readings : List Reading := [
    (0x100010100001111000100000101000110111000001001001110111010001010000111100010000010100011011100010100100000101000111110000011111100111101001111011110110101111101101010101010001111100000111111001111010011110111010011111111110101110110111101010001001000110000110000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x444442422242202242202244222220222444222444242224441, 0x444442224242222242222424422224240222242224444402022, 0x442222424242422222444242024242422422422422024242222, 0x200022022200020200200222020002020000222200020000020, 0x222220000022222200222202002222022220220202020202]),
    (0x11011110011110101010010001011110100100010101001111111101101111001111010101001000111111010010001010100110100110010010001011110010010011011001010101010110101010101101101001100100100010101100100100110110010111000011001010000111101000001011010101100101001000110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x444424222424224222422422222022224442220242224242222, 0x444202222422422242224242222224424222244222422222423, 0x442042222224220422442222204224424242242242224222244, 0x222222020020002020200222202202222002222020202002000, 0x220020020002022220020020022022002020202020220220200]),
    (0x10010011110101001111111110100010110001110100100010000001001001111010100111111101010001011010111010100110010111011000101011001110100111111011110010100111100101001101100101110110001000110011101001111110000001010111110010001101100000111010010111010101000110000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x244422222202424442242442244224202242024242222444242, 0x444422244242224444422444222222022224204224422420222, 0x242224244442422040442222222222224224242422244442223, 0x222020002022020222020020000002002002222020200222222, 0x20222022000202022002220200222222022220020200220220]),
    (0x11111011100001111010101101011000100010110000101010100001111101110000111101011110101100010001011000001000101001111011010100111010000101011010000011001100000110010010001010011110110101001110100001010110011101110100101010001010100011011101001000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x222220222244224222222224422242222224422240202224242, 0x424022442422222242222222002220422222224222242422442, 0x422242222224224202222242224222422422222222224222222, 0x220202200020002022000020200002222202220000222202021, 0x202002222022020200222020000202022020000022002002000]),
    (0x11000001101110110001011000011010100111010100000010001001100000110111011000101100001101010011101010000010111110010110011100000010110101000101001101010111011010101110101101100101100111000000101101010001010111101001011111111001001000001100001000010101011000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x224224222222422424222222422244202222222224224222222, 0x222202224222240022422242222224424222222422444222242, 0x424242224244242420222222222220220242222222404422224, 0x2202020022202020000002002200000220222022000202200, 0x220020220022200000020220202000202002202020222020221])]

theorem Code306Independent : Independent bits306X :=
  rowsRank (p := 51) (b := 12) (k := 6) (w := 10) rowOffsets4 Code306Readings
    (Nat.zero_lt_succ _) Code306SeedsX (Eq.refl true) (Eq.refl true)

noncomputable def bits306Word : Support := [49, 58, 88, 89, 96, 108, 146, 176, 190, 198, 216, 217, 225, 281, 294, 315, 320, 343, 394, 395, 422, 451, 496, 522, 537, 603]

noncomputable def bits306Sites : Support := [6, 13, 14, 44, 49, 108, 116, 130, 146, 216, 217, 225, 229, 315, 319, 320, 343, 422, 451, 519, 522, 537]

noncomputable def Code306Totals : List Nat :=
  [0x200002002220000000000200000020000000000000020000, 0x2020000220000000020000200000002000000020000000, 0x2000200220200000000000000000000002002020000000, 0x2000000220020000000220000000000002000020000020, 0x2000000220000002000000000200020000000240000000]

noncomputable def Code306Dual : Reading :=
  (0x111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    [0x222222222222222222222222222222222222222222222222222, 0x222222222222222222222222222222222222222222222222222, 0x222222222222222222222222222222222222222222222222222, 0x222222222222222222222222222222222222222222222222222, 0x0])

theorem Code306Upper : Detector 612 26 bits306X bits306Z bits306Word :=
  rowsDetector (p := 51) (b := 12) (k := 6) (w := 10) Code306Totals Code306Dual
    (Nat.zero_lt_succ _) Code306SeedsX Code306SeedsZ rfl rfl (Eq.refl true)

noncomputable def Code306Pairs : List (List Nat) :=
  [[0x20000000002000000200000000000002000000000000, 0x2020200000000000000000000000000000, 0x20000000000000002000000000000000000000020000000000, 0x20000000000020000000000000, 0x22000000000000000000000000000000000000000000000],
   [0x2020200000000000000000000000000000, 0x200000020000200000000000000020, 0x20000000000000000000200000000020000000000000000000, 0x200000000020, 0x2200000000000000],
   [0x20000000000000002000000000000000000000020000000000, 0x20000000000000000000200000000020000000000000000000, 0x20200020000000000000000000000000000000000000000002, 0x20000000000000000000000000000000000000002000, 0x20000000000200000000000000000000000000000000],
   [0x20000000000020000000000000, 0x200000000020, 0x20000000000000000000000000000000000000002000, 0x20000200000000000000000000000000002000000002000, 0x2000000000000200000000000000000000000000002000],
   [0x22000000000000000000000000000000000000000000000, 0x2200000000000000, 0x20000000000200000000000000000000000000000000, 0x2000000000000200000000000000000000000000002000, 0x200020000000000000200000020000000]]

theorem Code306Orthogonal : OrbitOrthogonal bits306X bits306Z :=
  rowsCommute (p := 51) (b := 12) (k := 6) Code306Pairs (Nat.zero_lt_succ _)
    Code306SeedsX Code306SeedsZ (Eq.refl true)

theorem Code306Reflection : Reflection 51 612 (mate 51) :=
  reflectionTest (t := 10) (Eq.refl true) (Eq.refl true)

theorem Code306PartnerX : OppositeRows (mate 51) bits306X bits306Z :=
  reflectedRows (p := 51) (b := 12) (Nat.zero_lt_succ _) Code306Reflection
    Code306SeedsX Code306SeedsZ (Eq.refl orbit306PatternZ)

theorem Code306PartnerZ : OppositeRows (mate 51) bits306Z bits306X :=
  reflectedRows (p := 51) (b := 12) (Nat.zero_lt_succ _) Code306Reflection
    Code306SeedsZ Code306SeedsX (Eq.refl orbit306PatternX)

theorem Code306NotSplit : NoProjection 612 (mate 51) bits306X := by
  intro a c h
  have m117 : [15, 58, 321, 370, 421, 472, 543, 609] ∈ bits306X :=
    shiftPresent (seeds := orbit306PatternX) (p := 51) (r := 15) (u := [0, 94, 306, 406, 457, 508, 528, 594]) (.tail _ (.tail _ (.head _))) (by decide)
  have m146 : [44, 87, 350, 399, 450, 501, 521, 587] ∈ bits306X :=
    shiftPresent (seeds := orbit306PatternX) (p := 51) (r := 44) (u := [0, 94, 306, 406, 457, 508, 528, 594]) (.tail _ (.tail _ (.head _))) (by decide)
  have m157 : [4, 58, 146, 158, 207, 272, 535, 590] ∈ bits306X :=
    shiftPresent (seeds := orbit306PatternX) (p := 51) (r := 4) (u := [0, 54, 142, 154, 254, 268, 531, 586]) (.tail _ (.tail _ (.tail _ (.head _)))) (by decide)
  have m197 : [44, 98, 135, 198, 247, 261, 524, 579] ∈ bits306X :=
    shiftPresent (seeds := orbit306PatternX) (p := 51) (r := 44) (u := [0, 54, 142, 154, 254, 268, 531, 586]) (.tail _ (.tail _ (.tail _ (.head _)))) (by decide)
  have m208 : [4, 87, 150, 171, 227, 305, 446, 508] ∈ bits306X :=
    shiftPresent (seeds := orbit306PatternX) (p := 51) (r := 4) (u := [0, 83, 146, 167, 223, 301, 442, 504]) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by decide)
  have m219 : [15, 98, 110, 182, 238, 265, 457, 468] ∈ bits306X :=
    shiftPresent (seeds := orbit306PatternX) (p := 51) (r := 15) (u := [0, 83, 146, 167, 223, 301, 442, 504]) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by decide)
  have e0 := h.2 _ m117 _ m146
  change ((a 15 ^^ false) ^^ ((a 58 ^^ false) ^^ (false ^^ (false ^^ (false ^^ (false ^^ (false ^^ (false ^^ false)))))))) = false at e0
  have v0_44 : a 58 = !(a 44) := h.1 44 (by decide)
  rw [v0_44] at e0
  have e1 := h.2 _ m157 _ m197
  change ((a 4 ^^ false) ^^ ((a 58 ^^ false) ^^ (false ^^ (false ^^ (false ^^ (false ^^ (false ^^ (false ^^ false)))))))) = false at e1
  have v1_44 : a 58 = !(a 44) := h.1 44 (by decide)
  rw [v1_44] at e1
  have e2 := h.2 _ m208 _ m219
  change ((a 4 ^^ false) ^^ ((a 87 ^^ false) ^^ (false ^^ (false ^^ (false ^^ (false ^^ (false ^^ (false ^^ false)))))))) = false at e2
  have v2_15 : a 87 = !(a 15) := h.1 15 (by decide)
  rw [v2_15] at e2
  revert e2 e1 e0
  generalize a 4 = b4
  generalize a 15 = b15
  generalize a 44 = b44
  cases b4 <;> cases b15 <;> cases b44 <;> intro t u v <;> contradiction

theorem Code306Weight : Weight 8 bits306X :=
  rowsWeight (p := 51) (b := 12) (Nat.zero_lt_succ _) Code306SeedsX

theorem Code306Physical : SiteLimit 612 8 (mate 51) bits306X :=
  siteLimitSound Code306Reflection.paired (memberBounds (p := 51) (b := 12) (Nat.zero_lt_succ _) Code306SeedsX)
    Code306Weight (shiftPresent (seeds := orbit306PatternX) (p := 51) (r := 0) (u := [204, 281, 306, 390, 408, 471, 510, 604]) (.head _) (by decide)) (wideSound _ (Eq.refl true))

theorem Code306Sites : Covers (expandedSites (mate 51) bits306Sites) bits306Word :=
  listedCover [6, 13, 14, 44, 49, 108, 116, 130, 146, 216, 217, 225, 229, 315, 319, 320, 343, 422, 451, 519, 522, 537, 96, 89, 88, 58, 53, 198, 190, 176, 160, 294, 293, 285, 281, 399, 395, 394, 371, 496, 467, 603, 600, 585]
    rfl (Eq.refl true)

/-- Each row measurement on the detector word preserves the active bit
    even when the incoming state is arbitrary. -/
theorem detectorSignal {n d : Nat} {xs zs : Rows} {w : Support}
    (h : Detector n d xs zs w) (s : UInt64) (r : Support) (hr : r ∈ zs) :
    active (walk machine s (incidence (vector w) r)) = active s :=
  (fullTurn s _).mpr ((incidenceLaw _ _).trans (h.2.2.1 r hr))

theorem Code144Certified :
    Paired 288 (mate 24) ∧ Symplectic (mate 24) bits144X ∧
    Weight 8 bits144X ∧ SiteLimit 288 8 (mate 24) bits144X ∧
    (Independent bits144X ∧ bits144X.length + 24 = 144) ∧
    NoProjection 288 (mate 24) bits144X ∧
    PauliRange 288 3 14 (mate 24) bits144X ∧
    Detector 288 16 bits144X bits144Z bits144Word ∧
    (∀ s r, r ∈ bits144Z →
      active (walk machine s (incidence (vector bits144Word) r)) = active s) :=
  ⟨Code144Reflection.paired, commutation Code144Orthogonal Code144PartnerX,
    Code144Weight, Code144Physical,
    ⟨Code144Independent, checkDimension 24 orbit144PatternX rfl⟩, Code144NotSplit,
    physicalPauli Code144Reflection.paired Code144PartnerX Code144PartnerZ
      (memberBounds (p := 24) (b := 12) (Nat.zero_lt_succ _) Code144SeedsZ) Code144Lower (by decide)
      Code144Upper (coverFromTest (reps := bits144Sites) (Eq.refl true)) rfl,
    Code144Upper, detectorSignal Code144Upper⟩

theorem Code306Certified :
    Paired 612 (mate 51) ∧ Symplectic (mate 51) bits306X ∧
    Weight 8 bits306X ∧ SiteLimit 612 8 (mate 51) bits306X ∧
    (Independent bits306X ∧ bits306X.length + 51 = 306) ∧
    NoProjection 612 (mate 51) bits306X ∧
    PauliRange 612 3 22 (mate 51) bits306X ∧
    Detector 612 26 bits306X bits306Z bits306Word ∧
    (∀ s r, r ∈ bits306Z →
      active (walk machine s (incidence (vector bits306Word) r)) = active s) :=
  ⟨Code306Reflection.paired, commutation Code306Orthogonal Code306PartnerX,
    Code306Weight, Code306Physical,
    ⟨Code306Independent, checkDimension 51 orbit306PatternX rfl⟩, Code306NotSplit,
    physicalPauli Code306Reflection.paired Code306PartnerX Code306PartnerZ
      (memberBounds (p := 51) (b := 12) (Nat.zero_lt_succ _) Code306SeedsZ) Code306Lower (by decide)
      Code306Upper Code306Sites rfl,
    Code306Upper, detectorSignal Code306Upper⟩
example : OppositeRows (mate 24) bits144X bits144Z :=
  reflectedRows (p := 24) (b := 12) (Nat.zero_lt_succ _) Code144Reflection
    Code144SeedsX Code144SeedsZ (Eq.refl orbit144PatternZ)
example : OppositeRows (mate 24) bits144Z bits144X :=
  reflectedRows (p := 24) (b := 12) (Nat.zero_lt_succ _) Code144Reflection
    Code144SeedsZ Code144SeedsX (Eq.refl orbit144PatternX)
example : OppositeRows (mate 51) bits306X bits306Z :=
  reflectedRows (p := 51) (b := 12) (Nat.zero_lt_succ _) Code306Reflection
    Code306SeedsX Code306SeedsZ (Eq.refl orbit306PatternZ)
example : OppositeRows (mate 51) bits306Z bits306X :=
  reflectedRows (p := 51) (b := 12) (Nat.zero_lt_succ _) Code306Reflection
    Code306SeedsZ Code306SeedsX (Eq.refl orbit306PatternX)
end QldpcCongruentProof
