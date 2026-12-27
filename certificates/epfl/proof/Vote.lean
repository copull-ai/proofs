set_option genInjectivity false
/- SPDX-License-Identifier: MIT
   Natsuki Yamaguchi, Copull
   https://copull.ai
   https://github.com/copull-ai/proofs

   A majority network for a strict majority of 1001 independent inputs.
   Each wire consists of its Boolean value and its arrival level.
   The level schedules the network and never depends on the value.
   The deterministic schedule is instantiated by the Verilog file
   ba361aaafadbe3e07136cdbfc7deba3ad4258b61794aa61049b1f973b5584430.
   The accompanying checker reconstructs each gate and port in order.
-/
namespace Vote

def bit (a : Bool) : Nat := bif a then 1 else 0

def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

def parity (a b c : Bool) : Bool := maj a (!(maj a b c)) (maj (!a) b c)

def twice (n : Nat) : Nat := n + n

theorem countThree (a b c : Bool) :
    bit a + (bit b + bit c) = twice (bit (maj a b c)) + bit (parity a b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem ceilThree (a b c : Bool) :
    bit a + (bit b + bit c) + 1 =
      twice (bit a + bit (maj (!a) b c)) + bit (!(parity a b c)) := by
  cases a <;> cases b <;> cases c <;> rfl

abbrev Wire := Bool × Nat

def total : List Wire → Nat
  | [] => 0
  | w :: ws => bit w.1 + total ws

def place (v : Wire) : List Wire → List Wire
  | [] => [v]
  | w :: ws => if v.2 < w.2 then v :: w :: ws else w :: place v ws

def later (a b : Nat) : Nat := if a < b then b else a

def time (a b c : Wire) : Nat := (later a.2 (later b.2 c.2)).succ

def carry (a b c : Wire) : Wire := (maj a.1 b.1 c.1, time a b c)

def rest (a b c : Wire) : Wire := (parity a.1 b.1 c.1, (time a b c).succ)

def finish (up : Bool) (a b c : Wire) : List Wire :=
  bif up then [c, (maj (!c.1) b.1 a.1, time c b a)] else [carry c b a]


theorem placeLaw (v : Wire) (xs : List Wire) :
    (place v xs).length = xs.length.succ ∧
    total (place v xs) = bit v.1 + total xs := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons w ws ih =>
    rw [place]
    split
    · exact ⟨rfl, rfl⟩
    · constructor
      · exact congrArg Nat.succ ih.1
      · change bit w.1 + total (place v ws) = bit v.1 + (bit w.1 + total ws)
        rw [ih.2, ← Nat.add_assoc, Nat.add_comm (bit w.1), Nat.add_assoc]

theorem twiceSum (x y : Nat) : twice (x + y) = twice x + twice y := by
  unfold twice
  rw [Nat.add_assoc, ← Nat.add_assoc y, Nat.add_comm y x, Nat.add_assoc x y y,
    Nat.add_assoc]

theorem twiceSucc (x : Nat) : twice x.succ = (twice x).succ.succ :=
  twiceSum x 1

/- The last wire discarded by a column has weight at most one. -/
def Rounded (up : Bool) (x y : Nat) : Prop :=
  ∃ r : Bool, x + bit up = twice y + bit r

theorem advance {up : Bool} {x y : Nat} (ok : Rounded up x y) (a : Nat) :
    Rounded up (twice a + x) (a + y) := by
  obtain ⟨r, hr⟩ := ok
  exact ⟨r, by rw [Nat.add_assoc, hr, twiceSum, Nat.add_assoc]⟩

theorem done (up : Bool) (a b c : Wire) :
    (finish up a b c).length = 1 + bit up ∧
    Rounded up (total [a,b,c]) (total (finish up a b c)) := by
  have e : total [a,b,c] = bit c.1 + (bit b.1 + bit a.1) := by
    change bit a.1 + (bit b.1 + bit c.1) = _
    rw [← Nat.add_assoc, Nat.add_comm, Nat.add_comm (bit a.1)]
  rw [e]
  cases up
  · exact ⟨rfl, parity c.1 b.1 a.1, countThree c.1 b.1 a.1⟩
  · exact ⟨rfl, !(parity c.1 b.1 a.1), ceilThree c.1 b.1 a.1⟩

theorem reduceThree (a b c : Wire) (xs : List Wire) :
    total (a::b::c::xs) = twice (bit (carry a b c).1) + total (place (rest a b c) xs) := by
  rw [(placeLaw _ _).2]
  change bit a.1 + (bit b.1 + (bit c.1 + total xs)) =
    twice (bit (maj a.1 b.1 c.1)) + (bit (parity a.1 b.1 c.1) + total xs)
  rw [← Nat.add_assoc (bit b.1), ← Nat.add_assoc, countThree, Nat.add_assoc]

theorem twiceBound (k n : Nat) (r : Bool) : twice k ≤ twice n + bit r ↔ k ≤ n := by
  induction k generalizing n with
  | zero => exact ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
  | succ k ih =>
    rw [twiceSucc]
    cases n with
    | zero =>
      constructor
      · intro h
        cases r
        · cases h
        · cases Nat.le_of_succ_le_succ h
      · intro h
        cases h
    | succ n =>
      rw [twiceSucc, Nat.succ_add, Nat.succ_add]
      exact ⟨fun h => Nat.succ_le_succ ((ih n).mp (Nat.le_of_succ_le_succ
          (Nat.le_of_succ_le_succ h))),
        fun h => Nat.succ_le_succ (Nat.succ_le_succ ((ih n).mpr (Nat.le_of_succ_le_succ h)))⟩

theorem shift {up : Bool} {x y : Nat} (hr : Rounded up x y) (t k : Nat)
    (ht : t + bit up = twice k) : t ≤ x ↔ k ≤ y := by
  obtain ⟨r, he⟩ := hr
  have add : t ≤ x ↔ t + bit up ≤ x + bit up := by
    cases up
    · exact Iff.rfl
    · exact ⟨Nat.succ_le_succ, Nat.le_of_succ_le_succ⟩
  refine Iff.trans add ?_
  rw [ht, he]
  exact twiceBound k y r

def triple (f : Wire → Wire → Wire → List Wire → List Wire) (xs : List Wire) : List Wire :=
  match xs with
  | [] => []
  | a :: bs =>
    match bs with
    | [] => []
    | b :: cs =>
      match cs with
      | [] => []
      | c :: tail => f a b c tail

def column (up : Bool) : Nat → List Wire → List Wire
  | 0 => triple fun a b c _ => finish up a b c
  | k + 1 => triple fun a b c tail =>
      carry a b c :: column up k (place (rest a b c) tail)

theorem splitList {n : Nat} {xs : List Wire} (h : xs.length = n + 3) :
    ∃ a b c tail, xs = a :: b :: c :: tail ∧ tail.length = n := by
  cases xs with
  | nil => cases h
  | cons a xs =>
    cases xs with
    | nil => exact Nat.noConfusion (show 0 = n.succ.succ from Nat.succ.inj h)
    | cons b xs =>
      cases xs with
      | nil => exact Nat.noConfusion (show 0 = n.succ from Nat.succ.inj (Nat.succ.inj h))
      | cons c tail => exact ⟨a,b,c,tail,rfl,Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))⟩

theorem pack (up : Bool) (k : Nat) (xs : List Wire)
    (len : xs.length = twice k + 3) :
    (column up k xs).length = k.succ + bit up ∧
    Rounded up (total xs) (total (column up k xs)) := by
  induction k generalizing xs with
  | zero =>
    obtain ⟨a,b,c,t,rfl,l⟩ := splitList len
    cases t with
    | nil => exact done up a b c
    | cons => cases l
  | succ k ih =>
    obtain ⟨a,b,c,t,rfl,l⟩ := splitList len
    have hl : (place (rest a b c) t).length = twice k + 3 := by
      rw [(placeLaw _ _).1, l, twiceSucc]
    obtain ⟨hn,hw⟩ := ih _ hl
    constructor
    · rw [Nat.succ_add]
      exact congrArg Nat.succ hn
    · rw [reduceThree]
      exact advance hw (bit (carry a b c).1)

def Tracks (xs : List Wire) (n t : Nat) (p : Prop) : Prop :=
  xs.length = n ∧ (p ↔ t ≤ total xs)

theorem pass (up : Bool) (j k : Nat) {xs : List Wire} {t : Nat} {p : Prop}
    (h : Tracks xs (twice j + 3) t p) (e : t + bit up = twice k) :
    Tracks (column up j xs) (j.succ + bit up) k p :=
  let step := pack up j xs h.1
  ⟨step.1, Iff.trans h.2 (shift step.2 t k e)⟩

def output (xs : List Wire) : Bool :=
  match xs with
  | [] => false
  | x :: _ => x.1

theorem readVote {xs : List Wire} {p : Prop} (h : Tracks xs 1 1 p) :
    output xs = true ↔ p := by
  refine Iff.trans ?_ h.2.symm
  have n := h.1
  cases xs with
  | nil => cases n
  | cons a tail =>
    cases tail with
    | cons b t => exact Nat.noConfusion (show t.length.succ = 0 from Nat.succ.inj n)
    | nil =>
      change a.1 = true ↔ 1 ≤ bit a.1
      cases a.1
      · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
      · exact ⟨fun _ => Nat.le_refl _, fun _ => rfl⟩

def prefixEight (xs : List Wire) : List Wire :=
  column false 2 (column false 6 (column false 14 (column false 30
    (column true 61 (column false 124 (column true 249 (column true 499 xs)))))))

def network (xs : List Wire) : Bool :=
  output (column false 0 (prefixEight xs))

theorem majority1001 (xs : List Wire) (h : xs.length = 1001) :
    network xs = true ↔ 501 ≤ total xs := by
  have h0 : Tracks xs 1001 501 (501 ≤ total xs) := ⟨h, Iff.rfl⟩
  have h1 := pass true 499 251 h0 rfl
  have h2 := pass true 249 126 h1 rfl
  have h3 := pass false 124 63 h2 rfl
  have h4 := pass true 61 32 h3 rfl
  have h5 := pass false 30 16 h4 rfl
  have h6 := pass false 14 8 h5 rfl
  have h7 := pass false 6 4 h6 rfl
  have h8 := pass false 2 2 h7 rfl
  exact readVote (pass false 0 1 h8 rfl)

/- A scalar port treats each nonzero word as true.
   Complemented edges invert a normalized bit. -/
def sense (x : UInt64) : Bool := if x < 1 then false else true

def drive (b : Bool) : UInt64 := bif b then 1 else 0

def gate (x y z : UInt64) : UInt64 :=
  drive (maj (sense x) (sense y) (sense z))

theorem senseDrive (a : Bool) : sense (drive a) = a := by cases a <;> rfl

theorem gateBits (a b c : Bool) :
    gate (drive a) (drive b) (drive c) = drive (maj a b c) := by
  unfold gate
  rw [senseDrive, senseDrive, senseDrive]

def lastWord (xs : List Wire) : UInt64 :=
  match xs with
  | [] => 0
  | a :: bs =>
    match bs with
    | [] => 0
    | b :: cs =>
      match cs with
      | [] => 0
      | c :: _ => gate (drive c.1) (drive b.1) (drive a.1)

theorem finalGate (xs : List Wire) :
    lastWord xs = drive (output (column false 0 xs)) := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      cases xs with
      | nil => rfl
      | cons c _ => exact gateBits c.1 b.1 a.1

def load : List UInt64 → List Wire
  | [] => []
  | x :: xs => (sense x, 0) :: load xs

def ones : List UInt64 → Nat
  | [] => 0
  | x :: xs => bit (sense x) + ones xs

theorem loaded (xs : List UInt64) :
    (load xs).length = xs.length ∧ total (load xs) = ones xs := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x _ ih => exact ⟨congrArg Nat.succ ih.1, congrArg (bit (sense x) + ·) ih.2⟩

def vote (xs : List UInt64) : UInt64 := lastWord (prefixEight (load xs))

theorem voteDriven (xs : List UInt64) : vote xs = drive (network (load xs)) :=
  finalGate (prefixEight (load xs))

theorem voteCorrect (xs : List UInt64) (size : xs.length = 1001) :
    vote xs = 1 ↔ 501 ≤ ones xs := by
  have law := majority1001 (load xs) ((loaded xs).1.trans size)
  rw [(loaded xs).2] at law
  rw [voteDriven]
  refine Iff.trans ?_ law
  constructor
  · intro h
    exact (senseDrive _).symm.trans (congrArg sense h)
  · intro h
    exact congrArg drive h

end Vote
