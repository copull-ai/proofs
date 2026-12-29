set_option genInjectivity false
-- SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
-- SPDX-FileCopyrightText: 2026 Natsuki Yamaguchi <https://copull.ai>
-- SPDX-FileComment: https://github.com/copull-ai/proofs

namespace Lattice

def bit (a : Bool) : Nat := bif a then 1 else 0

def z (a : Bool) : Int := bif a then -1 else 1

def parity (a b c : Bool) := a ^^ b ^^ c

def majority (a b c : Bool) := a ^^ ((a ^^ b) && (a ^^ c))

theorem weightedThreeSingletAdder (a b c : Bool) :
    bit a + bit b + bit c = 2 * bit (majority a b c) + bit (parity a b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem fiveBits (a b c d e : Bool) :
    bit a + bit b + bit c + bit d + bit e =
      2 * bit (majority a b c) +
        (2 * bit (majority (parity a b c) d e) + bit (parity (parity a b c) d e)) := by
  rw [weightedThreeSingletAdder, Nat.add_assoc _ (bit (parity a b c)) (bit d),
    Nat.add_assoc, weightedThreeSingletAdder]

-- The two Bell bits are 11 on a singlet.
abbrev Pair := Bool × Bool

def singlet (a b : Bool) : Bool := a && b

def exchange (p : Bool) (x y : Pair) : Pair × Pair := bif p then (y, x) else (x, y)

theorem exchangeBack (p : Bool) (x y : Pair) :
    exchange p (exchange p x y).1 (exchange p x y).2 = (x, y) := by
  cases p <;> rfl

theorem selectedSinglet (x y w : Pair) :
    let u := (exchange (singlet x.1 x.2 ^^ singlet y.1 y.2) x w).1
    singlet u.1 u.2 =
      majority (singlet x.1 x.2) (singlet y.1 y.2) (singlet w.1 w.2) := by
  dsimp only
  have pick (p : Bool) :
      singlet (exchange p x w).1.1 (exchange p x w).1.2 = (bif p then singlet w.1 w.2 else singlet x.1 x.2) := by
    cases p <;> rfl
  rw [pick]
  cases singlet x.1 x.2 <;> cases singlet y.1 y.2 <;> cases singlet w.1 w.2 <;> rfl

theorem singletReadout (x y w : Pair) :
    let p := singlet x.1 x.2 ^^ singlet y.1 y.2
    bit (singlet x.1 x.2) + bit (singlet y.1 y.2) + bit (singlet w.1 w.2) =
      2 * bit (singlet (exchange p x w).1.1 (exchange p x w).1.2) + bit (p ^^ singlet w.1 w.2) := by
  dsimp only
  rw [selectedSinglet]
  exact weightedThreeSingletAdder _ _ _

def toggle (control target : Bool) := target ^^ control

theorem undo (b t : Bool) : toggle b (toggle b t) = t := by
  cases b <;> cases t <;> rfl

-- Read the low bit, clear it, then use the same target for the selected pair.
def roundTrip (x y w : Pair) (s t : Bool) :=
  let p := toggle (singlet x.1 x.2 ^^ singlet y.1 y.2) s
  let low := p ^^ singlet w.1 w.2
  let t' := toggle low (toggle low t)
  let uv := exchange p x w
  let high := singlet uv.1.1 uv.1.2
  let t'' := toggle high (toggle high t')
  let back := exchange p uv.1 uv.2
  (back.1, y, back.2, toggle (singlet back.1.1 back.1.2 ^^ singlet y.1 y.2) p, t'')

theorem counterRestore (x y w : Pair) (s t : Bool) :
    roundTrip x y w s t = (x, y, w, s, t) := by
  unfold roundTrip
  dsimp only
  rw [exchangeBack, undo, undo, undo]

-- Open walks include the last edge to the prescribed endpoint. Vertices
-- may repeat. The convention also permits a single edge and a self-loop.
def walkHas {V : Type} (e : V → V → Bool) (t : V) (xs : List V) (u : V)
    (value : Bool) : Prop :=
  List.foldr (fun v next i => e i v ^^ next v) (fun i => e i t) xs u = value

theorem telescope {V : Type} (e : V → V → Bool) (spin : V → Bool)
    (labels : ∀ i j, e i j = (spin i ^^ spin j)) (t : V) (xs : List V) (u : V) :
    walkHas e t xs u (spin u ^^ spin t) := by
  unfold walkHas
  induction xs generalizing u with
  | nil => exact labels u t
  | cons v xs ih =>
    change (e u v ^^ List.foldr (fun j next i => e i j ^^ next j) (fun i => e i t) xs v) = _
    rw [labels, ih]
    cases spin u <;> cases spin v <;> cases spin t <;> rfl

-- On a complete set of pair labels, a single basepoint suffices.
theorem potentialIff {V : Type} (e : V → V → Bool) (o : V) :
    (∃ spin : V → Bool, ∀ i j, e i j = (spin i ^^ spin j)) ↔
      ∀ xs, walkHas e o xs o false := by
  constructor
  · intro ⟨spin, labels⟩ xs
    have path := telescope e spin labels o xs o
    unfold walkHas at path ⊢
    rw [path]
    cases spin o <;> rfl
  · intro closed
    have triangle : ∀ x y w l : Bool, (y ^^ l) = false →
        (x ^^ (w ^^ l)) = false → w = (x ^^ y) := by decide
    exact ⟨e o, fun i j => triangle _ _ _ (e j o) (closed [j]) (closed [i, j])⟩

-- Three consecutive edge bits determine the fourth.
theorem plaquetteClosed (a b c d : Bool) :
    ((a ^^ b) ^^ (b ^^ c) ^^ (c ^^ d) ^^ (d ^^ a)) = false := by
  have cycle := telescope (fun i j : Bool => i ^^ j) (fun u => u) (fun _ _ => rfl)
    a [b, c, d] a
  unfold walkHas at cycle
  change ((a ^^ b) ^^ ((b ^^ c) ^^ ((c ^^ d) ^^ (d ^^ a)))) = (a ^^ a) at cycle
  rw [Bool.xor_assoc, Bool.xor_assoc, cycle]
  cases a <;> rfl

theorem fourthEdge (a b c d : Bool) :
    (d ^^ a) = parity (a ^^ b) (b ^^ c) (c ^^ d) := by
  have cancel (x y : Bool) (h : (x ^^ y) = false) : y = x := by
    cases x <;> cases y <;> first | rfl | cases h
  exact cancel _ _ (plaquetteClosed a b c d)

def uniform (x y w : Bool) := !(x ^^ y) && !(x ^^ w)

def flag (a b c d : Bool) := uniform (a ^^ b) (b ^^ c) (c ^^ d)

def flank (a b c d : Bool) := z (b ^^ c) + z (c ^^ d) + z (d ^^ a)

theorem flankValue (a b c d : Bool) :
    flank a b c d = z (a ^^ b) - 2 * z ((a ^^ b) ^^ flag a b c d) := by
  unfold flank flag
  rw [fourthEdge a b c d]
  cases a ^^ b <;> cases b ^^ c <;> cases c ^^ d <;> rfl

theorem collapseIff (x y w l : Bool) :
    z x + (z y + z w + z l) = 2 * z x - 2 * z (x ^^ uniform x y w) ↔
      (parity x y w ^^ l) = false := by
  revert x y w l
  decide

theorem plaquetteFourCollapse (a b c d : Bool) :
    z (a ^^ b) + flank a b c d =
      2 * z (a ^^ b) - 2 * z ((a ^^ b) ^^ flag a b c d) :=
  (collapseIff (a ^^ b) (b ^^ c) (c ^^ d) (d ^^ a)).mpr (plaquetteClosed a b c d)

theorem plaquetteMajority (a b c d : Bool) :
    z (a ^^ b) + flank a b c d =
      2 * z (d ^^ a) + 2 * z (majority (a ^^ b) (b ^^ c) (c ^^ d)) := by
  rw [plaquetteFourCollapse, fourthEdge a b c d]
  unfold flag
  cases a ^^ b <;> cases b ^^ c <;> cases c ^^ d <;> rfl

-- Both squares start at the common edge (a,b), which is counted once.
theorem ladderSevenCollapse (a b c d e f : Bool) :
    z (a ^^ b) + flank a b c d + flank a b e f =
      3 * z (a ^^ b) - 2 * z ((a ^^ b) ^^ flag a b c d)
        - 2 * z ((a ^^ b) ^^ flag a b e f) := by
  rw [plaquetteFourCollapse, flankValue]
  cases a ^^ b <;> cases flag a b c d <;> cases flag a b e f <;> rfl

abbrev Matrix := Bool → Bool → Bool → Bool → Int

def zz (a b c d : Bool) : Int :=
  bif (a ^^ c) || (b ^^ d) then 0 else z a * z b

-- Left multiplication by X on a site flips its row bit. Right multiplication
-- flips its column bit. The first pair of arguments indexes the row.
def bracket (m : Matrix) (a b c d : Bool) : Int :=
  m (!a) b c d + m a (!b) c d - (m a b (!c) d + m a b c (!d))

theorem pauliAdjointCubeDegeneracy (a b c d : Bool) :
    bracket (bracket (bracket zz)) a b c d = 16 * bracket zz a b c d := by
  revert a b c d
  decide

-- Input digits a,b,c,d,s in decreasing binary order. The work line s is
-- toggled by the two diagonal equalities, held during the second phase
-- and toggled back. The two sign bits choose the rotation directions.
def plaquetteWord (i : UInt64) : UInt64 :=
  if i < 0x20 then
    let a : UInt64 := if i < 0x10 then 0 else 1
    let u := 0x0f * a + a
    let b : UInt64 := if i < u + 0x08 then 0 else 1
    let v := u + 0x07 * b + b
    let c : UInt64 := if i < v + 0x04 then 0 else 1
    let w := v + 0x03 * c + c
    let d : UInt64 := if i < w + 0x02 then 0 else 1
    let s : UInt64 := if i < w + d + d + 0x01 then 0 else 1
    -- Over the word ring, p + q - 2pq is the exclusive or of two bits.
    let neg : UInt64 := 0xffffffffffffffff
    let pair := neg + neg
    let ac := 1 + neg * (a + c + pair * a * c)
    let bd := 1 + neg * (b + d + pair * b * d)
    let mark := ac * bd
    let x := a + b + pair * a * b
    let work := s + mark + pair * s * mark
    let y := x + work + pair * x * work
    let undoX := y + work + pair * y * work
    let back := a + undoX + pair * a * undoX
    let reset := work + mark + pair * work * mark
    -- Seven binary coefficients at radix 17, least significant spin d.
    d + 0x11 * (c + 0x11 * (back + 0x11 * (a + 0x11 * (y + 0x11 * (x + 0x11 * reset)))))
  else 0x2000000

def address (a b c d s : Bool) : Nat :=
  bit s + 2 * bit d + 4 * bit c + 8 * bit b + 16 * bit a

def packet (a b c d x y s : Bool) : Nat :=
  bit d + 17 * (bit c + 17 * (bit b + 17 * (bit a + 17 * (bit y +
    17 * (bit x + 17 * bit s)))))

theorem machineBranch (a b c d s : Bool) :
    (plaquetteWord (address a b c d s).toUInt64).toNat =
      packet a b c d (a ^^ b) ((a ^^ b) ^^ toggle (flag a b c d) s) s := by
  revert a b c d s
  exact of_decide_eq_true rfl

theorem rejected (i : UInt64) (h : 32 ≤ i.toNat) :
    (plaquetteWord i).toNat = 33554432 := by
  have hn : ¬ i < 0x20 := fun hi => Nat.not_lt_of_ge h hi
  rw [plaquetteWord, ite_eq_right hn]
  rfl

-- Split off a leading binary digit using a bounded remainder.
theorem splitBit (m n : Nat) (h : n < m + m) :
    ∃ (x : Bool) (r : Nat), r < m ∧ n = r + m * bit x := by
  rcases Nat.lt_or_ge n m with low | high
  · exact ⟨false, n, low, rfl⟩
  · have remainder : ∃ r, n = m + r := by
      clear h
      induction high with
      | refl => exact ⟨0, rfl⟩
      | step _ ih =>
        obtain ⟨r, hr⟩ := ih
        exact ⟨r + 1, congrArg Nat.succ hr⟩
    obtain ⟨r, hr⟩ := remainder
    rw [hr, Nat.add_comm m r] at h
    refine ⟨true, r, Nat.lt_of_add_lt_add_right h, ?_⟩
    change n = r + m * 1
    rw [hr, Nat.mul_one, Nat.add_comm m r]

theorem completeInput (i : UInt64) (h : i.toNat < 32) :
    ∃ a b c d s, i = (address a b c d s).toUInt64 := by
  obtain ⟨a, j, hj, ha⟩ := splitBit 16 _ h
  obtain ⟨b, k, hk, hb⟩ := splitBit 8 _ hj
  obtain ⟨c, l, hl, hc⟩ := splitBit 4 _ hk
  obtain ⟨d, m, hm, hd⟩ := splitBit 2 _ hl
  obtain ⟨s, r, hr, hs⟩ := splitBit 1 _ hm
  have last : m = bit s := by
    rw [hs, Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hr)]
    cases s <;> rfl
  refine ⟨a, b, c, d, s, UInt64.toNat_inj.mp ?_⟩
  rw [ha, hb, hc, hd, last]
  have cast : ∀ a b c d s, address a b c d s = (address a b c d s).toUInt64.toNat := by
    decide
  exact cast a b c d s

abbrev Square := Bool × Bool × Bool × Bool

-- The leading digit is the work bit, followed by two sign bits, then four
-- restored spins. Each lower prefix is strictly smaller than the next weight.
def unpack (n : Nat) : Square × (Bool × Bool) × Bool :=
  let peel := fun p r : Nat => if r < p then (false, r) else (true, r - p)
  let (s, r) := peel 24137569 n
  let (x, r) := peel 1419857 r
  let (y, r) := peel 83521 r
  let (a, r) := peel 4913 r
  let (b, r) := peel 289 r
  let (c, r) := peel 17 r
  ((a, b, c, decide (0 < r)), (x, y), s)

def sample (a b c d s : Bool) := unpack (plaquetteWord (address a b c d s).toUInt64).toNat

theorem restored (a b c d s : Bool) :
    sample a b c d s =
      ((a, b, c, d), (a ^^ b, (a ^^ b) ^^ toggle (flag a b c d) s), s) := by
  unfold sample
  rw [machineBranch]
  revert a b c d s
  decide

theorem totalWord (i : UInt64) :
    (32 ≤ i.toNat ∧ (plaquetteWord i).toNat = 33554432) ∨
    (∃ a b c d s, i = (address a b c d s).toUInt64 ∧
      (plaquetteWord i).toNat < 33554432 ∧
      unpack (plaquetteWord i).toNat =
        ((a, b, c, d), (a ^^ b, (a ^^ b) ^^ toggle (flag a b c d) s), s)) := by
  rcases Nat.lt_or_ge i.toNat 32 with small | large
  · obtain ⟨a, b, c, d, s, rfl⟩ := completeInput i small
    refine Or.inr ⟨a, b, c, d, s, rfl, ?_, restored a b c d s⟩
    rw [machineBranch]
    have bound : ∀ a b c d x y s, packet a b c d x y s < 33554432 := by decide
    exact bound _ _ _ _ _ _ _
  · exact Or.inl ⟨large, rejected i large⟩

-- The work line just before the inverse is still correlated with the spins.
theorem missingResetIff (a b c d : Bool) :
    toggle (flag a b c d) false = true ↔ a = c ∧ b = d := by
  revert a b c d
  decide

-- Equality is tested before taking the exponent modulo a rotation period.
theorem exactIffClean (a b c d s : Bool) :
    let out := sample a b c d s
    2 * z out.2.1.1 - 2 * z out.2.1.2 = z (a ^^ b) + flank a b c d ↔
      out.2.2 = false := by
  dsimp only
  rw [restored, plaquetteFourCollapse]
  dsimp only
  have clean : ∀ x g t : Bool,
      2 * z x - 2 * z (x ^^ toggle g t) = 2 * z x - 2 * z (x ^^ g) ↔ t = false := by decide
  exact clean _ _ _

-- Even a freely chosen binary selector with two arbitrary integer prices
-- cannot represent all three square energies.
theorem oneBitImpossible (select : Square → Bool) (price : Bool → Int) :
    ¬ ∀ a b c d, price (select (a, b, c, d)) = z (a ^^ b) + flank a b c d := by
  intro valid
  have witness (x y w : Bool) (hx : price x = 4) (hy : price y = 0)
      (hw : price w = -4) : False := by
    have collide : ∀ x y w : Bool, x = y ∨ x = w ∨ y = w := by decide
    rcases collide x y w with same | same | same
    · exact (by decide : (4 : Int) ≠ 0) (hx.symm.trans ((congrArg price same).trans hy))
    · exact (by decide : (4 : Int) ≠ -4) (hx.symm.trans ((congrArg price same).trans hw))
    · exact (by decide : (0 : Int) ≠ -4) (hy.symm.trans ((congrArg price same).trans hw))
  exact witness _ _ _ (valid false false false false) (valid false false false true)
    (valid false true false true)

-- A tile may have a second face sharing the directed edge (a,b).
abbrev Tile := Square × Option Pair

def energy (cell : Tile) : Int :=
  let ((a, b, c, d), other) := cell
  let first := z (a ^^ b) + flank a b c d
  match other with
  | none => first
  | some (e, f) => first + flank a b e f

-- turn k acts by the phase of signed exponent k. The second sample reads
-- the shared spins and work line returned by the first scalar transition.
def pulse {A : Type} (turn : Int → A → A) (cell : Tile) (state : Bool × A) :
    Tile × Bool × A :=
  let ((a, b, c, d), other) := cell
  let ((i, j, k, l), (x, y), t) := sample a b c d state.1
  match other with
  | none =>
    (((i, j, k, l), none), t, turn (-(2 * z y)) (turn (2 * z x) state.2))
  | some (e, f) =>
    let ((p, q, r, s), (_, w), u) := sample i j e f t
    (((p, q, k, l), some (r, s)), u,
      turn (-(2 * z w)) (turn (-(2 * z y)) (turn (3 * z x) state.2)))

theorem tileExact {A : Type} (turn : Int → A → A)
    (join : ∀ i j v, turn j (turn i v) = turn (i + j) v) (cell : Tile) (v : A) :
    pulse turn cell (false, v) = (cell, false, turn (energy cell) v) := by
  obtain ⟨⟨a, b, c, d⟩, other⟩ := cell
  have clear (f : Bool) : toggle f false = f := by cases f <;> rfl
  cases other with
  | none =>
    dsimp only [pulse, energy]
    rw [restored a b c d false, clear]
    dsimp only
    rw [join, plaquetteFourCollapse, Int.sub_eq_add_neg]
  | some pair =>
    obtain ⟨e, f⟩ := pair
    dsimp only [pulse, energy]
    rw [restored a b c d false, clear]
    dsimp only
    rw [restored a b e f false, clear]
    dsimp only
    rw [join (3 * z (a ^^ b)), join, ladderSevenCollapse,
      Int.sub_eq_add_neg, Int.sub_eq_add_neg]

-- One work bit is threaded through the entire list, even across seams.
def prepend {A : Type} (turn : Int → A → A) (cell : Tile)
    (acc : List Tile × Bool × A) : List Tile × Bool × A :=
  let step := pulse turn cell acc.2
  (step.1 :: acc.1, step.2)

def execute {A : Type} (turn : Int → A → A) (cells : List Tile) (v : A) :=
  cells.foldr (prepend turn) ([], false, v)

def totalEnergy (cells : List Tile) : Int :=
  cells.foldr (fun cell acc => acc + energy cell) 0

theorem phaseCongruence {A : Type} (turn : Int → A → A)
    (unit : ∀ v, turn 0 v = v) (join : ∀ i j v, turn j (turn i v) = turn (i + j) v)
    (cells : List Tile) (v : A) :
    execute turn cells v = (cells, false, turn (totalEnergy cells) v) := by
  induction cells with
  | nil =>
    change ([], false, v) = ([], false, turn 0 v)
    rw [unit]
  | cons cell cells ih =>
    have step := tileExact turn join cell (turn (totalEnergy cells) v)
    have lift := congrArg (fun z : Tile × Bool × A => (z.1 :: cells, z.2)) step
    exact (congrArg (prepend turn cell) ih).trans (lift.trans
      (congrArg (fun w => (cell :: cells, false, w)) (join _ _ v)))

end Lattice
