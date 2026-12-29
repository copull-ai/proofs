set_option genInjectivity false
-- SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
-- SPDX-FileCopyrightText: 2026 Natsuki Yamaguchi <https://copull.ai>
-- SPDX-FileComment: https://github.com/copull-ai/proofs

namespace Hopping

-- In the word ring, x + y - 2xy is XOR on bits.
@[inline] def toggle (x y : UInt64) : UInt64 := x + y + 0xfffffffffffffffe * (x * y)

-- Base 17, low digit first. The five digits are two occupations,
-- two bits of a power of i, and the final work bit.
def hopWord (a b parity low high seed undo : UInt64) : UInt64 :=
  let work := toggle seed (toggle a b)
  let swap := low * work
  let left := toggle a swap
  let right := toggle b swap
  let sign := toggle (high * work) (parity * swap)
  let last := toggle work (undo * toggle left right)
  left + 0x11 * (right + 0x11 * (swap + 0x11 * (sign + 0x11 * last)))

abbrev Two := Bool × Bool

theorem eachBit {P : Bool → Prop} (h₀ : P false) (h₁ : P true) : ∀ i, P i :=
  Bool.rec h₀ h₁

theorem eachPair {P : Two → Prop}
    (h₀ : P (false, false)) (h₁ : P (false, true))
    (h₂ : P (true, false)) (h₃ : P (true, true)) : ∀ x, P x := by
  intro x
  obtain ⟨a, b⟩ := x
  cases a <;> cases b
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

def z (b : Bool) : Int := bif b then -1 else 1

abbrev Gaussian := Int × Int

def plus (u v : Gaussian) : Gaussian := (u.1 + v.1, u.2 + v.2)

def times (u v : Gaussian) : Gaussian :=
  (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)

def conjugate (u : Gaussian) : Gaussian := (u.1, -u.2)

def scale (k : Int) (u : Gaussian) : Gaussian := (k * u.1, k * u.2)

-- Rows are outputs. Y sends |a> to i Z(a) |1-a>.
def pauliX (p a : Bool) : Gaussian := bif p ^^ a then (1, 0) else (0, 0)

def pauliY (p a : Bool) : Gaussian := bif p ^^ a then (0, z a) else (0, 0)

def hopping (a b c d : Bool) : Gaussian :=
  plus (times (pauliX a c) (pauliX b d)) (times (pauliY a c) (pauliY b d))

def cnot (a b : Bool) := (a, a ^^ b)

-- W = sqrt(2) U. Apply the first CNOT to the column and the inverse
-- of the last two permutations to the row. The middle gate is sqrt(2) H.
def changeBasis (p q a b : Bool) : Gaussian :=
  let col := cnot a b
  let row := cnot p (!q)
  bif row.2 ^^ col.2 then (0, 0) else (z (row.1 && col.1), 0)

theorem basisColumn (p q a b : Bool) :
    changeBasis p q a b =
      (bif q ^^ (!(p ^^ (a ^^ b))) then (0, 0) else (z (p && a), 0)) := by
  revert p q a b
  iterate 4 all_goals refine eachBit ?_ ?_
  all_goals rfl

def diagonalEntry (weight : Bool → Bool → Int) (a b c d : Bool) : Gaussian :=
  let term := fun p q =>
    times (conjugate (changeBasis p q a b)) (scale (weight p q) (changeBasis p q c d))
  plus (plus (term false false) (term false true)) (plus (term true false) (term true true))

theorem columnNorm (a b c d : Bool) :
    diagonalEntry (fun _ _ => 1) a b c d =
      (bif (a ^^ c) || (b ^^ d) then (0, 0) else (2, 0)) := by
  revert a b c d
  iterate 4 all_goals refine eachBit ?_ ?_
  all_goals rfl

theorem cliffordHoppingSum (a b c d : Bool) :
    diagonalEntry (fun p q => z p + z q) a b c d = scale 2 (hopping a b c d) := by
  revert a b c d
  iterate 4 all_goals refine eachBit ?_ ?_
  all_goals rfl

abbrev Three := Bool × Bool × Bool

-- Least significant bit first.
def full (a b c : Bool) : Two := (a ^^ b ^^ c, a ^^ ((a ^^ b) && (a ^^ c)))

def merge (x y : Two) : Three :=
  (x.1 ^^ y.1, full x.2 y.2 (x.1 && y.1))

def pairPhase (x : Two) := z x.1 + 2 * z x.2

def phase (x : Three) := z x.1 + 2 * z x.2.1 + 4 * z x.2.2

theorem triplePhase (a b c : Bool) :
    z a + z b + z c = pairPhase (full a b c) := by
  revert a b c
  iterate 3 all_goals refine eachBit ?_ ?_
  all_goals rfl

theorem mergePhase (x y : Two) :
    pairPhase x + pairPhase y = phase (merge x y) - 1 := by
  revert x y
  iterate 2 all_goals refine eachPair ?_ ?_ ?_ ?_
  all_goals rfl

theorem threeBondHoppingAdder (a b c d e f : Bool) :
    (z a + z b + z c) + (z d + z e + z f) =
      phase (merge (full a b c) (full d e f)) - 1 := by
  rw [triplePhase, triplePhase, mergePhase]

def onsite (a b : Bool) := z a * z b - z a - z b + 1

theorem charge (a b : Bool) : onsite a b = 2 - 2 * z (a && b) := by
  cases a <;> cases b <;> rfl

theorem onsiteHubbardThreePair (a b c d e f : Bool) :
    onsite a b + onsite c d + onsite e f =
      6 - 2 * pairPhase (full (a && b) (c && d) (e && f)) := by
  rw [charge, charge, charge, ← triplePhase]
  cases a && b <;> cases c && d <;> cases e && f <;> rfl

abbrev Branch := Two × Two × Bool

def digit (x : Bool) : UInt64 := bif x then 1 else 0

def pack (a b l h w : Bool) : UInt64 :=
  digit a + 17 * (digit b + 17 * (digit l + 17 * (digit h + 17 * digit w)))

def peel (n power : Nat) : Bool × Nat :=
  if n < power then (false, n) else (true, n - power)

def readBranch (v : UInt64) : Branch :=
  let w := peel v.toNat 83521
  let h := peel w.2 4913
  let l := peel h.2 289
  let b := peel l.2 17
  ((decide (0 < b.2), b.1), (l.1, h.1), w.1)

theorem readPack (a b l h w : Bool) :
    readBranch (pack a b l h w) = ((a, b), (l, h), w) := by
  revert a b l h w
  iterate 5 all_goals refine eachBit ?_ ?_
  all_goals rfl

theorem toggleBit (x y : Bool) : toggle (digit x) (digit y) = digit (x ^^ y) := by
  cases x <;> cases y <;> rfl

theorem timesBit (x y : Bool) : digit x * digit y = digit (x && y) := by
  cases x <;> cases y <;> rfl

def machine (x t : Two) (parity seed undo : Bool) : Branch :=
  readBranch (hopWord (digit x.1) (digit x.2) (digit parity)
    (digit t.1) (digit t.2) (digit seed) (digit undo))

def reversible (x t : Two) (parity seed undo : Bool) : Branch :=
  let w := seed ^^ (x.1 ^^ x.2)
  let f := t.1 && w
  let y := (x.1 ^^ f, x.2 ^^ f)
  (y, (f, (t.2 && w) ^^ (parity && f)), w ^^ (undo && (y.1 ^^ y.2)))

theorem packedStep (x t : Two) (parity seed undo : Bool) :
    hopWord (digit x.1) (digit x.2) (digit parity) (digit t.1) (digit t.2)
      (digit seed) (digit undo) =
      let v := reversible x t parity seed undo
      pack v.1.1 v.1.2 v.2.1.1 v.2.1.2 v.2.2 := by
  simp only [hopWord, toggleBit, timesBit]
  rfl

theorem wordSemantics (x t : Two) (parity seed undo : Bool) :
    machine x t parity seed undo = reversible x t parity seed undo :=
  (congrArg readBranch (packedStep x t parity seed undo)).trans (readPack _ _ _ _ _)

theorem parityPreserved (a b flip : Bool) :
    ((a ^^ flip) ^^ (b ^^ flip)) = (a ^^ b) := by
  cases a <;> cases b <;> cases flip <;> rfl

theorem workIff (x t : Two) (parity seed undo : Bool) :
    (machine x t parity seed undo).2.2 = seed ↔ undo = true ∨ x.1 = x.2 := by
  rw [wordSemantics]
  dsimp only [reversible]
  rw [parityPreserved]
  revert x seed undo
  refine eachPair ?_ ?_ ?_ ?_
  iterate 2 all_goals refine eachBit ?_ ?_
  all_goals decide

-- The parity of the intervening occupations reverses the signed angle.
def oriented (t : Two) (parity : Bool) : Two :=
  (t.1, t.2 ^^ (parity && t.1))

def action (x t : Two) : Two × Two :=
  bif x.1 ^^ x.2 then ((bif t.1 then (x.2, x.1) else x), t)
  else (x, (false, false))

theorem cleanStep (x t : Two) (parity : Bool) :
    machine x t parity false true =
      ((action x (oriented t parity)).1, (action x (oriented t parity)).2, false) := by
  rw [wordSemantics]
  revert x t parity
  iterate 2 all_goals refine eachPair ?_ ?_ ?_ ?_
  all_goals refine eachBit ?_ ?_ <;> rfl

-- (l,h) denotes i^(l+2h). All pulse angles are integral quarter turns.
def unit (t : Two) : Gaussian := bif t.1 then (0, z t.2) else (z t.2, 0)

def addTurn (x y : Two) : Two :=
  (x.1 ^^ y.1, x.2 ^^ y.2 ^^ (x.1 && y.1))

theorem composePhase (x y : Two) :
    unit (addTurn x y) = times (unit x) (unit y) := by
  revert x y
  iterate 2 all_goals refine eachPair ?_ ?_ ?_ ?_
  all_goals rfl

-- The eigenvalue of (Z₀+Z₁)/2 is 1, 0, 0 or -1.
def character (t : Two) (p q : Bool) : Gaussian :=
  bif p ^^ q then (1, 0) else unit (oriented t p)

def spectral (f : Bool → Bool → Gaussian) (y x : Two) : Gaussian :=
  let term := fun p q =>
    times (conjugate (changeBasis p q y.1 y.2))
      (times (f p q) (changeBasis p q x.1 x.2))
  plus (plus (term false false) (term false true)) (plus (term true false) (term true true))

def entry (y x s : Two) : Gaussian :=
  bif (y.1 ^^ x.1) || (y.2 ^^ x.2) then (0, 0) else unit s

theorem spectralAction (t y x : Two) :
    spectral (character t) y x = scale 2 (entry y (action x t).1 (action x t).2) := by
  revert t y x
  iterate 3 all_goals refine eachPair ?_ ?_ ?_ ?_
  all_goals rfl

abbrev Pulse := Two × Bool

def angle (p : Pulse) : Two := oriented p.1 p.2

def total : List Pulse → Two
  | [] => (false, false)
  | p :: ps => addTurn (angle p) (total ps)

def eigenProduct : List Pulse → Bool → Bool → Gaussian
  | [], _, _ => (1, 0)
  | r :: rs, p, q => times (character (angle r) p q) (eigenProduct rs p q)

theorem signedAdd (t u : Two) (p : Bool) :
    oriented (addTurn t u) p = addTurn (oriented t p) (oriented u p) := by
  revert t u p
  iterate 2 all_goals refine eachPair ?_ ?_ ?_ ?_
  all_goals refine eachBit ?_ ?_ <;> rfl

theorem characterLaw (t u : Two) (p q : Bool) :
    times (character t p q) (character u p q) = character (addTurn t u) p q := by
  unfold character
  cases (p ^^ q)
  · exact (composePhase _ _).symm.trans (congrArg unit (signedAdd t u p).symm)
  · rfl

theorem productLaw (ps : List Pulse) (p q : Bool) :
    eigenProduct ps p q = character (total ps) p q := by
  induction ps with
  | nil => cases p <;> cases q <;> rfl
  | cons r rs ih => rw [eigenProduct, ih, characterLaw]; rfl

theorem spectralProduct (ps : List Pulse) (y x : Two) :
    spectral (eigenProduct ps) y x = spectral (character (total ps)) y x := by
  dsimp only [spectral]
  rw [productLaw, productLaw, productLaw, productLaw]

def accumulate (v : Branch) (t : Two) : Branch :=
  (v.1, addTurn t v.2.1, v.2.2)

-- The work wire returned by a step is the input to the next step.
def run : List Pulse → Two → Bool → Branch
  | [], x, w => (x, (false, false), w)
  | p :: ps, x, w =>
    let v := machine x p.1 p.2 w true
    accumulate (run ps v.1 v.2.2) v.2.1

def ideal (x t : Two) : Branch := ((action x t).1, (action x t).2, false)

theorem actionAdd (x t u : Two) :
    accumulate (ideal (action x t).1 u) (action x t).2 = ideal x (addTurn t u) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨l, h⟩ := t
  obtain ⟨r, s⟩ := u
  cases a <;> cases b <;> cases l <;> cases r <;> rfl

theorem runExact (ps : List Pulse) (x : Two) : run ps x false = ideal x (total ps) := by
  induction ps generalizing x with
  | nil => obtain ⟨a, b⟩ := x; cases a <;> cases b <;> rfl
  | cons p ps ih =>
    rw [run, cleanStep]
    dsimp only
    rw [ih]
    exact actionAdd x (angle p) (total ps)

def number (x : Two) : Nat := (bif x.1 then 1 else 0) + (bif x.2 then 1 else 0)

theorem occupation (x t : Two) : number (action x t).1 = number x := by
  obtain ⟨a, b⟩ := x
  obtain ⟨l, h⟩ := t
  cases a <;> cases b <;> cases l <;> rfl

theorem hoppingEvolution (ps : List Pulse) (y x : Two) :
    let v := run ps x false
    v.2.2 = false ∧ number v.1 = number x ∧
      spectral (eigenProduct ps) y x = scale 2 (entry y v.1 v.2.1) := by
  rw [runExact, spectralProduct]
  exact ⟨rfl, occupation x (total ps), spectralAction (total ps) y x⟩

-- On one bond all pulses share W. Negating each angle suffices for inversion.
def invert : List Pulse → List Pulse
  | [] => []
  | p :: ps => (angle p, true) :: invert ps

theorem inverseAngle (ps : List Pulse) : total (invert ps) = oriented (total ps) true := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [invert, total, ih, total, signedAdd]
    rfl

theorem inverseAction (x t : Two) :
    let v := ideal x t
    let u := ideal v.1 (oriented t true)
    u.1 = x ∧ times (unit v.2.1) (unit u.2.1) = (1, 0) := by
  revert x t
  iterate 2 all_goals refine eachPair ?_ ?_ ?_ ?_
  all_goals exact ⟨rfl, rfl⟩

theorem roundTrip (ps : List Pulse) (x : Two) :
    let v := run ps x false
    let u := run (invert ps) v.1 v.2.2
    v.2.2 = false ∧ u.2.2 = false ∧ u.1 = x ∧
      times (unit v.2.1) (unit u.2.1) = (1, 0) := by
  rw [runExact]
  dsimp only [ideal]
  rw [runExact, inverseAngle]
  exact ⟨rfl, rfl, inverseAction x (total ps)⟩

end Hopping
