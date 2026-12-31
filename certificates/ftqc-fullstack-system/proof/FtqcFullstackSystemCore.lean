set_option genInjectivity false
/-
Copyright 2026 Natsuki Yamaguchi
Copull  https://copull.ai  https://github.com/copull-ai/proofs
SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
No patent license is granted.

A measurement round in the binary Pauli model. True denotes a minus sign.
The physical resource and fault conclusions below have explicit premises.
-/

namespace FaultTolerant

def toggle (a b : Bool) : Bool := match a with
  | false => b
  | true => !b

theorem neutral (a : Bool) : toggle a false = a := by
  cases a <;> rfl

theorem cancelPair (a : Bool) : toggle a a = false := by
  cases a <;> rfl

theorem commuteSign (a b : Bool) : toggle a b = toggle b a := by
  cases a <;> cases b <;> rfl

theorem groupSign (a b c : Bool) : toggle (toggle a b) c = toggle a (toggle b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem undo (a b : Bool) : toggle (toggle a b) b = a := by
  cases a <;> cases b <;> rfl

section Slots

/- A slot has two inverse indices, one for each port. Port types need
not have decidable equality. A gate is a distinct edge occurrence. -/
variable {Edge Time Control Data : Type}

theorem separate (time : Edge → Time) (control : Edge → Control) (data : Edge → Data)
    (left : Time → Control → Edge) (right : Time → Data → Edge)
    (lc : ∀ e, left (time e) (control e) = e)
    (rc : ∀ e, right (time e) (data e) = e)
    (e f : Edge) (simultaneous : time e = time f) (distinct : e ≠ f) :
    control e ≠ control f ∧ data e ≠ data f := by
  constructor
  · intro h
    apply distinct
    exact (lc e).symm.trans (by rw [simultaneous, h, lc f])
  · intro h
    apply distinct
    exact (rc e).symm.trans (by rw [simultaneous, h, rc f])

end Slots

section Controls

/- The polymorphic operator model and fault traces are proof specifications.
The word operations in TickAudit are the executable part of this file. -/

/- The list is in operator order, with the rightmost gate acting first.
One mask selects the measured control. The other masks select controls
whose computational bits are set. Scalar quarter turns for split Y
terms belong to the same mask as their two controlled interactions. -/
variable {G S : Type}

noncomputable def polarity (negate : S → S) (b : Bool) (x : S) : S := match b with
  | false => x
  | true => negate x

noncomputable def drive (op : G → S → S) (on : G → Bool) : List G → S → S
  | [] => fun x => x
  | g :: gs => fun x => match on g with
    | false => drive op on gs x
    | true => op g (drive op on gs x)

theorem driveStep (op : G → S → S) (on : G → Bool) (g : G) (gs : List G) (x : S) :
    drive op on (g :: gs) x =
      (match on g with
       | false => drive op on gs x
       | true => op g (drive op on gs x)) := rfl

noncomputable def block (p b : G → Bool) (g : G) : Bool := match p g with
  | false => b g
  | true => false

noncomputable def enable (p b : G → Bool) (g : G) : Bool := match p g with
  | false => b g
  | true => true

noncomputable def crossings (anti : G → G → Bool) (g : G) (b : G → Bool) : List G → Bool
  | [] => false
  | h :: hs => match b h with
    | false => crossings anti g b hs
    | true => toggle (anti g h) (crossings anti g b hs)

noncomputable def phase (anti : G → G → Bool) (p b : G → Bool) : List G → Bool
  | [] => false
  | g :: gs => match p g with
    | false => phase anti p b gs
    | true => toggle (crossings anti g (block p b) gs) (phase anti p b gs)

noncomputable def combine (a b : G → Bool) (g : G) : Bool := toggle (a g) (b g)

noncomputable def active : List (G → Bool) → G → Bool
  | [] => fun _ => false
  | a :: as => combine a (active as)

noncomputable def evenRows (anti : G → G → Bool) (p : G → Bool) (gs : List G) :
    List (G → Bool) → Prop
  | [] => True
  | a :: as => phase anti p a gs = false ∧ evenRows anti p gs as

theorem shuffle (a b c d : Bool) :
    toggle (toggle a b) (toggle c d) = toggle (toggle a c) (toggle b d) := by
  rw [groupSign a b, groupSign a c, ← groupSign b c, commuteSign b c, groupSign]

theorem distributeCross (anti : G → G → Bool) (g : G) (p a b : G → Bool)
    (gs : List G) :
    crossings anti g (block p (combine a b)) gs =
      toggle (crossings anti g (block p a) gs) (crossings anti g (block p b) gs) := by
  induction gs with
  | nil => rfl
  | cons h hs ih =>
    rw [crossings, crossings, crossings, ih]
    unfold block combine
    cases p h <;> cases a h <;> cases b h <;> cases anti g h <;>
      try rfl
    all_goals
      generalize crossings anti g _ hs = u
      generalize crossings anti g _ hs = v
      cases u <;> cases v <;> rfl

theorem distributePhase (anti : G → G → Bool) (p a b : G → Bool) (gs : List G) :
    phase anti p (combine a b) gs =
      toggle (phase anti p a gs) (phase anti p b gs) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [phase, phase, phase, ih, distributeCross]
    cases p g
    · rfl
    · exact shuffle _ _ _ _

theorem jointParity (anti : G → G → Bool) (p : G → Bool) (gs : List G)
    (controls : List (G → Bool)) (ok : evenRows anti p gs controls) :
    phase anti p (active controls) gs = false := by
  induction controls with
  | nil =>
    have zero : ∀ (g : G) (hs : List G), crossings anti g (block p (active [])) hs = false := by
      intro g hs
      induction hs with
      | nil => rfl
      | cons h hs ih =>
        rw [crossings, ih]
        unfold block
        cases p h <;> rfl
    induction gs with
    | nil => rfl
    | cons h hs ih =>
      rw [phase, zero, ih True.intro]
      cases p h <;> rfl
  | cons a rest ih =>
    rw [active, distributePhase, ok.1, ih ok.2]
    rfl

theorem actSign (op : G → S → S) (negate : S → S)
    (linear : ∀ g x, op g (negate x) = negate (op g x)) (g : G) (b : Bool) (x : S) :
    op g (polarity negate b x) = polarity negate b (op g x) := by
  cases b
  · rfl
  · exact linear g x

theorem signs (negate : S → S) (inv : ∀ x, negate (negate x) = x)
    (a b : Bool) (x : S) :
    polarity negate a (polarity negate b x) = polarity negate (toggle a b) x := by
  cases a <;> cases b <;> first | rfl | exact inv x

theorem driveSign (op : G → S → S) (negate : S → S)
    (linear : ∀ g x, op g (negate x) = negate (op g x))
    (p : G → Bool) (gs : List G) (b : Bool) (x : S) :
    drive op p gs (polarity negate b x) = polarity negate b (drive op p gs x) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [driveStep, driveStep, ih]
    cases p g
    · rfl
    · exact actSign op negate linear g b _

theorem slide (op : G → S → S) (negate : S → S) (anti : G → G → Bool)
    (inv : ∀ x, negate (negate x) = x)
    (linear : ∀ g x, op g (negate x) = negate (op g x))
    (law : ∀ g h x, op g (op h x) = polarity negate (anti g h) (op h (op g x)))
    (g : G) (b : G → Bool) (gs : List G) (x : S) :
    op g (drive op b gs x) =
      polarity negate (crossings anti g b gs) (drive op b gs (op g x)) := by
  induction gs with
  | nil => rfl
  | cons h hs ih =>
    rw [driveStep, driveStep, crossings]
    cases b h
    · exact ih
    · change op g (op h _) = polarity negate (toggle _ _) (op h _)
      rw [law, ih, actSign op negate linear, signs negate inv]

theorem factorControl (op : G → S → S) (negate : S → S) (anti : G → G → Bool)
    (inv : ∀ x, negate (negate x) = x)
    (linear : ∀ g x, op g (negate x) = negate (op g x))
    (law : ∀ g h x, op g (op h x) = polarity negate (anti g h) (op h (op g x)))
    (p b : G → Bool) (gs : List G) (x : S) :
    drive op (enable p b) gs x =
      polarity negate (phase anti p b gs) (drive op (block p b) gs (drive op p gs x)) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [driveStep, driveStep, driveStep, phase, ih]
    unfold enable block
    cases p g
    · cases b g
      · rfl
      · exact actSign op negate linear g _ _
    · change op g (polarity negate _ (drive op (block p b) gs _)) =
        polarity negate (toggle _ _) (drive op (block p b) gs (op g _))
      rw [actSign op negate linear, slide op negate anti inv linear law, signs negate inv,
          commuteSign]
      rfl

/- On a check eigenstate the two branches of its control have a fixed
relative sign for every setting of the remaining controls. This is the
deterministic X outcome criterion. No sign is assigned to a random
first measurement on a state outside that eigenspace. -/
theorem deterministicReadout (op : G → S → S) (negate : S → S)
    (anti : G → G → Bool) (inv : ∀ x, negate (negate x) = x)
    (linear : ∀ g x, op g (negate x) = negate (op g x))
    (law : ∀ g h x, op g (op h x) = polarity negate (anti g h) (op h (op g x)))
    (p : G → Bool) (gs : List G) (controls : List (G → Bool))
    (ok : evenRows anti p gs controls) (sign : Bool) (x : S)
    (eigen : drive op p gs x = polarity negate sign x) :
    drive op (enable p (active controls)) gs x =
      polarity negate sign (drive op (block p (active controls)) gs x) := by
  rw [factorControl op negate anti inv linear law, jointParity anti p gs controls ok, eigen]
  exact driveSign op negate linear _ _ _ _

end Controls
end FaultTolerant

namespace FaultTolerant
section Channels

/- A channel is a single check in a single extraction round. A step
adds the data suffix and the open flag bits of one fault. States can
include arbitrary other coordinates. The inequalities in this section
are local, one step at a time, and are sufficient for unbounded runs. -/
variable {F A B : Type}

noncomputable def evolve (step : F → A → A) (initial : A) : List F → A
  | [] => initial
  | f :: fs => step f (evolve step initial fs)

theorem pathBound (step : F → A → A) (initial : A) (potential : A → Nat)
    (start : potential initial = 0)
    (localBound : ∀ f a, potential (step f a) ≤ (potential a).succ)
    (fs : List F) : potential (evolve step initial fs) ≤ fs.length := by
  induction fs with
  | nil =>
    change potential initial ≤ 0
    rw [start]
    exact Nat.le_refl _
  | cons f fs ih =>
    exact Nat.le_trans (localBound f _) (Nat.succ_le_succ ih)

noncomputable def cost : List (List F) → Nat
  | [] => 0
  | row :: rest => row.length + cost rest

noncomputable def silent (initial : A) (step : F → A → A) (quiet : A → Prop) :
    List (List F) → Prop
  | [] => True
  | row :: rest => quiet (evolve step initial row) ∧ silent initial step quiet rest

noncomputable def residual (step : F → A → A) (initial : A) (emit : A → B → B) (clean : B) :
    List (List F) → B
  | [] => clean
  | row :: rest => emit (evolve step initial row) (residual step initial emit clean rest)

theorem accounting (step : F → A → A) (initial : A) (potential : A → Nat)
    (start : potential initial = 0)
    (localBound : ∀ f a, potential (step f a) ≤ (potential a).succ)
    (quiet : A → Prop) (emit : A → B → B) (clean : B) (weight : B → Nat)
    (empty : weight clean = 0)
    (merge : ∀ a b, quiet a → weight (emit a b) ≤ potential a + weight b)
    (rows : List (List F)) (closed : silent initial step quiet rows) :
    weight (residual step initial emit clean rows) ≤ cost rows := by
  induction rows with
  | nil =>
    change weight clean ≤ 0
    rw [empty]
    exact Nat.le_refl _
  | cons row rest ih =>
    exact Nat.le_trans (merge _ _ closed.1)
      (Nat.add_le_add (pathBound step initial potential start localBound row) (ih closed.2))

/- The distance premise concerns data errors modulo the stabilizer
only. A silent logical failure then needs at least that many faults.
No independence or small-probability hypothesis is used here. -/
theorem faultDistance (step : F → A → A) (initial : A) (potential : A → Nat)
    (start : potential initial = 0)
    (localBound : ∀ f a, potential (step f a) ≤ (potential a).succ)
    (quiet : A → Prop) (emit : A → B → B) (clean : B) (weight : B → Nat)
    (empty : weight clean = 0)
    (merge : ∀ a b, quiet a → weight (emit a b) ≤ potential a + weight b)
    (logical : B → Prop) (d : Nat) (distance : ∀ b, logical b → d ≤ weight b)
    (rows : List (List F)) (closed : silent initial step quiet rows)
    (failure : logical (residual step initial emit clean rows)) :
    d ≤ cost rows :=
  Nat.le_trans (distance _ failure)
    (accounting step initial potential start localBound quiet emit clean weight empty merge rows closed)

end Channels
end FaultTolerant

namespace FaultTolerant
section Plaquette

/- Four column parities of a periodic four by four checkerboard.
A square has two sites in each of two neighbouring columns. A hook
fault flips a suffix of the target order. A joint gate fault may
also flip the current target, giving the preceding suffix instead.
Each channel below carries two column bits and one flag bit. -/
abbrev PairBits := Bool × Bool
abbrev Signal := PairBits × Bool
abbrev LoopBits := PairBits × PairBits

noncomputable def zeroSignal : Signal := ((false, false), false)
noncomputable def west : Signal := ((true, false), false)
noncomputable def east : Signal := ((false, true), false)
noncomputable def tap : Signal := ((false, false), true)

noncomputable def mix (p q : PairBits) : PairBits := (toggle p.1 q.1, toggle p.2 q.2)
noncomputable def accumulate (p q : Signal) : Signal := (mix p.1 q.1, toggle p.2 q.2)

/- The span flag turns on after the first target and off before the
last. A single cut with two odd columns must raise the flag. -/
noncomputable def protect (p : Signal) : Signal := (p.1, (p.1.1 && p.1.2) || p.2)

noncomputable def legal (p : Signal) : Bool := (!(p.1.1 && p.1.2)) || p.2

noncomputable def safeCuts : List Signal → Bool
  | [] => true
  | q :: qs => legal q && legal (evolve accumulate zeroSignal (q :: qs)) && safeCuts qs

theorem spanCovers : safeCuts [west, tap, east, west, tap, east] = true := rfl
theorem wrongOrder : safeCuts [west, east, tap, tap, west, east] = false := rfl

theorem projection (a : Signal) (h : legal a = true) : protect a = a := by
  obtain ⟨⟨x, y⟩, f⟩ := a
  cases x <;> cases y <;> cases f <;> first | rfl | cases h

noncomputable def alarmStep (f a : Signal) : Signal := accumulate (protect f) a

noncomputable def ones (p : PairBits) : Nat := p.1.toNat + p.2.toNat
noncomputable def charge (p : Signal) : Nat := match p.2 with
  | false => ones p.1
  | true => 1

theorem chargeStep (f a : Signal) : charge (alarmStep f a) ≤ (charge a).succ := by
  obtain ⟨⟨u, v⟩, w⟩ := f
  obtain ⟨⟨x, y⟩, z⟩ := a
  cases u <;> cases v <;> cases w <;> cases x <;> cases y <;> cases z <;> decide

theorem oneFault (e : Signal) (h : legal e = true) (quiet : e.2 = false) :
    ones e.1 ≤ 1 := by
  have bound := chargeStep e zeroSignal
  have restored : alarmStep e zeroSignal = e := by
    unfold alarmStep
    rw [projection e h]
    obtain ⟨⟨a, b⟩, c⟩ := e
    unfold accumulate mix zeroSignal
    change ((toggle a false, toggle b false), toggle c false) = ((a, b), c)
    rw [neutral, neutral, neutral]
  rw [restored] at bound
  unfold charge at bound
  rw [quiet] at bound
  exact bound

noncomputable def blank : LoopBits := ((false, false), (false, false))
noncomputable def winding : LoopBits := ((true, true), (true, true))
noncomputable def load (q : LoopBits) : Nat := ones q.1 + ones q.2

/- The rotation advances the column index. Empty rows allow any
sequence of adjacent pairs without charging a fictitious fault. -/
noncomputable def rotate (q : LoopBits) : LoopBits := ((q.2.2, q.1.1), (q.1.2, q.2.1))
noncomputable def join (f : Signal) (q : LoopBits) : LoopBits := rotate (mix f.1 q.1, q.2)
def quietFlag (f : Signal) : Prop := f.2 = false

theorem rotation (q : LoopBits) : load (rotate q) = load q := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := q
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem pairBound (u v : PairBits) : ones (mix u v) ≤ ones u + ones v := by
  obtain ⟨a, b⟩ := u
  obtain ⟨c, d⟩ := v
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem addRow (f : Signal) (q : LoopBits) :
    load (join f q) ≤ ones f.1 + load q := by
  unfold join
  rw [rotation]
  change ones (mix f.1 q.1) + ones q.2 ≤ ones f.1 + (ones q.1 + ones q.2)
  rw [← Nat.add_assoc]
  exact Nat.add_le_add (pairBound _ _) (Nat.le_refl _)

theorem quietRow (f : Signal) (q : LoopBits) (h : quietFlag f) :
    load (join f q) ≤ charge f + load q := by
  unfold quietFlag at h
  unfold charge
  rw [h]
  exact addRow f q

theorem spanLower (r : List (List Signal)) (ok : silent zeroSignal alarmStep quietFlag r)
    (flipped : residual alarmStep zeroSignal join blank r = winding) :
    4 ≤ cost r :=
  faultDistance alarmStep zeroSignal charge rfl chargeStep quietFlag join blank load rfl
    quietRow (fun q => q = winding) 4 (by
      intro q h
      rw [h]
      exact Nat.le_refl _) r ok flipped

theorem bareRow (row : List Signal) :
    ones (evolve alarmStep zeroSignal row).1 ≤ row.length + row.length := by
  cases row with
  | nil => exact Nat.le_refl _
  | cons h t =>
    have two : ∀ p : PairBits, ones p ≤ 2 := by
      intro p
      obtain ⟨a, b⟩ := p
      cases a <;> cases b <;> decide
    have one : 1 ≤ (h :: t).length := Nat.succ_le_succ (Nat.zero_le _)
    exact Nat.le_trans (two _) (Nat.add_le_add one one)

theorem countTwice (a b : Nat) : a + a + (b + b) = a + b + (a + b) := by
  rw [Nat.add_assoc, Nat.add_assoc a b, ← Nat.add_assoc a b, Nat.add_comm a b, Nat.add_assoc, Nat.add_comm b a]

theorem bareBound (r : List (List Signal)) :
    load (residual alarmStep zeroSignal join blank r) ≤ cost r + cost r := by
  induction r with
  | nil => exact Nat.le_refl _
  | cons row rest ih =>
    rw [residual, cost, ← countTwice]
    exact Nat.le_trans (addRow _ _) (Nat.add_le_add (bareRow row) ih)

theorem bareLower (r : List (List Signal))
    (flipped : residual alarmStep zeroSignal join blank r = winding) : 2 ≤ cost r := by
  have h := bareBound r
  rw [flipped] at h
  have split : ∀ m : Nat, 4 ≤ m + m → 2 ≤ m := by
    intro m n
    cases m with
    | zero => exact False.elim ((by decide : ¬ 4 ≤ 0) n)
    | succ k =>
      cases k with
      | zero => exact False.elim ((by decide : ¬ 4 ≤ 2) n)
      | succ j => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
  exact split _ h

/- With no alarm observation the two bottom edges of two disjoint
squares complete one horizontal loop. Four isolated single-site
faults give the same projection with every flag quiet. -/
noncomputable def middle : Signal := evolve accumulate zeroSignal [west, tap, east]
noncomputable def hooks : List (List Signal) := [[middle], [], [middle]]
noncomputable def singles : List (List Signal) := [[west, east], [], [west, east]]

theorem hookWitness :
    residual alarmStep zeroSignal join blank hooks = winding ∧
    cost hooks = 2 ∧ ¬ silent zeroSignal alarmStep quietFlag hooks := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  have bad : true = false := h.1
  cases bad

theorem spanWitness :
    residual alarmStep zeroSignal join blank singles = winding ∧
    cost singles = 4 ∧ silent zeroSignal alarmStep quietFlag singles :=
  ⟨rfl, rfl, rfl, rfl, rfl, True.intro⟩

end Plaquette
end FaultTolerant

namespace FaultTolerant
section Systems

/- Units are complete encoded blocks. A reusable private bus serves
each factory and one shared bus joins the data blocks. All times are
integer recovery epochs, including the reserved factory windows. -/
abbrev covers (places size need : Nat) : Prop :=
  need ≤ size * places ∧ size * places < need + size

theorem scaleRight (i j k : Nat) (h : i ≤ j) : i * k ≤ j * k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.add_le_add ih h

theorem scaleLeft (i j k : Nat) (h : i ≤ j) : k * i ≤ k * j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem noSmaller (b k need : Nat) (fit : covers b k need)
    (other : Nat) (less : other < b) : ¬ need ≤ k * other := by
  intro enough
  have move : need + k ≤ k * other.succ := Nat.add_le_add enough (Nat.le_refl _)
  exact Nat.not_lt_of_ge (Nat.le_trans move (scaleLeft _ _ k less)) fit.2

def physical (n r b g f : Nat) : Nat :=
  (n + r) * b + ((n + r) * g) * f + n * (f + 1)

theorem areaFloor (n r b g f : Nat) :
    n * b + ((n + r) * g) * f ≤ physical n r b g f := by
  have a : n * b ≤ (n + r) * b := scaleRight _ _ _ (Nat.le_add_right _ _)
  exact Nat.le_trans (Nat.add_le_add a (Nat.le_refl _)) (Nat.le_add_right _ _)

def duration (d work demand batches : Nat) : Nat :=
  3 * d * (4 * work + demand + 64 * batches)

def endpoints (d work demand batches f : Nat) : Nat :=
  2 * d * (4 * work + demand + 64 * f * batches)

/- With independent site faults of probability at most one in a
million, the union over t-subsets costs (n)_t /(t! 10^(6t)).
Recovery is assumed ideal below t faults. Denominators are kept
symbolic. The injection term has denominator 10^18. -/
def falling (n : Nat) : Nat → Nat
  | 0 => 1
  | t + 1 => (n - t) * falling n t

def denominator : Nat → Nat
  | 0 => 1
  | t + 1 => (t + 1) * 1000000 * denominator t

def chargeTotal (n t mem route demand : Nat) : Nat :=
  (falling n t * mem + falling n t * route) * 1000000000000000000 +
    demand * 456 * denominator t

abbrev fitsBudget (n t mem route demand : Nat) : Prop :=
  chargeTotal n t mem route demand ≤ 10000000000000000 * denominator t

theorem subBudget (n t m r u m' r' u' : Nat) (budget : fitsBudget n t m r u)
    (hm : m' ≤ m) (hr : r' ≤ r) (hu : u' ≤ u) : fitsBudget n t m' r' u' :=
  Nat.le_trans (Nat.add_le_add
    (scaleRight _ _ _ (Nat.add_le_add (scaleLeft _ _ _ hm) (scaleLeft _ _ _ hr)))
    (scaleRight _ _ _ (scaleRight _ _ _ hu))) budget

/- Fifteen independent inputs, at most 455 harmful triples, acceptance
at least 1 - 15/10^6 and four independent opportunities per output.
The left side includes the probability that all attempts reject. -/
theorem injectionBudget :
    455 * 1000000 * 1000000 + 15 * 15 * 15 * 15 * 999985 ≤
      456 * 1000000 * 999985 := by decide

abbrev comparable (n k d t units patch pt held f : Nat) : Prop :=
  let v := falling (patch * patch) pt * denominator t
  let u := falling n t * denominator pt
  k * v ≤ u ∧ patch * v ≤ d * u ∧ (held + 21 * f) * patch * v ≤ units * d * u

abbrev operatingPoint (n k d t r held work demand b g f batches q ticks : Nat) : Prop :=
  d ≤ t + t ∧ t + t ≤ d + 1 ∧ t ≤ n ∧
  covers b k held ∧ covers g k 21 ∧ covers batches f demand ∧
  q = physical n r b g f ∧ ticks = duration d work demand batches ∧
  fitsBudget n t ((b + g * f) * ticks) (endpoints d work demand batches f) demand

/- Both fractions compare the same workload and supply, at a common
target of one percent. The concrete volume multiplications are in Nat. -/
def comparison (n k d t r held work demand b g f batches patch pt
    q ticks ref refTicks areaNum areaDen volumeNum volumeDen : Nat) : Prop :=
  operatingPoint n k d t r held work demand b g f batches q ticks ∧
  operatingPoint (patch * patch) 1 patch pt (patch * patch - 1) held work demand
    held 21 f batches ref refTicks ∧
  comparable n k d t (b + g * f) patch pt held f ∧
  q < ref ∧ q * ticks < ref * refTicks ∧
  ref * areaDen = q * areaNum ∧ ref * refTicks * volumeDen = q * ticks * volumeNum

theorem lattice :
    comparison 300 50 16 8 250 140 3893765 4729672 3 1 2 2364836 17 9
      3650 8239403328 105881 8754366036 105881 3650 1799977 58400 := by
  unfold comparison
  decide

theorem chemistry :
    comparison 520 104 20 10 416 19997 7141455477299 (54889 * 567688 + 4274)
      193 1 2 15579915453 21 11 184080 1775645779745640 17655682 1864428068732922
      8827841 92040 61794887 613600 := by
  unfold comparison
  decide

theorem bilayer :
    comparison 216 24 13 7 192 96 213020346 103532198 4 1 2 51766099 15 8
      3096 166477112802 62637 192088976310 20879 1032 104395 4472 := by
  unfold comparison
  decide

end Systems
end FaultTolerant

namespace FaultTolerant
section TickAudit

/- For each wire sort its incident times, retaining repetitions. Count
a consecutive pair only when it increases strictly. At a crossing of
two distinct checks the two anticommuting sites must have identical
order. Interchanging both checks or both sites preserves this test. -/
@[inline] def increasing (a b count : UInt64) : UInt64 :=
  if a < b then count else 0

def oriented (a b c d count : UInt64) : UInt64 :=
  if a < b then increasing c d count
  else if b < a then increasing d c count else 0

def correction (x z : UInt64) : UInt64 :=
  if x < z then 3 else if z < x then 1 else 4

theorem increasingExact (a b count : UInt64) :
    (increasing a b count).toNat =
      if a.toNat < b.toNat then count.toNat else 0 := by
  unfold increasing
  by_cases h : a.toNat < b.toNat
  · rw [ite_eq_left h, ite_eq_left (show a < b from h)]
  · rw [ite_eq_right h, ite_eq_right (show ¬ a < b from h)]
    rfl

theorem orientedExact (a b c d count : UInt64) :
    (oriented a b c d count).toNat =
      if a.toNat < b.toNat then (if c.toNat < d.toNat then count.toNat else 0)
      else if b.toNat < a.toNat then (if d.toNat < c.toNat then count.toNat else 0)
      else 0 := by
  unfold oriented
  by_cases h : a.toNat < b.toNat
  · rw [ite_eq_left h, ite_eq_left (show a < b from h)]
    exact increasingExact _ _ _
  · rw [ite_eq_right h, ite_eq_right (show ¬ a < b from h)]
    by_cases h' : b.toNat < a.toNat
    · rw [ite_eq_left h', ite_eq_left (show b < a from h')]
      exact increasingExact _ _ _
    · rw [ite_eq_right h', ite_eq_right (show ¬ b < a from h')]
      rfl

theorem correctionExact (x z : UInt64) :
    (correction x z).toNat =
      if x.toNat < z.toNat then 3 else if z.toNat < x.toNat then 1 else 4 := by
  unfold correction
  by_cases h : x.toNat < z.toNat
  · rw [ite_eq_left h, ite_eq_left (show x < z from h)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (show ¬ x < z from h)]
    by_cases h' : z.toNat < x.toNat
    · rw [ite_eq_left h', ite_eq_left (show z < x from h')]
      rfl
    · rw [ite_eq_right h', ite_eq_right (show ¬ z < x from h')]
      rfl

end TickAudit
/- Multiplicities of consecutive times on both sets of wires and of
two-site anticommuting overlaps. Times begin at zero. Exchange the
two checks together, or the two sites together, to put each overlap
in lexicographic order. All frequencies are added in Nat. -/

theorem squarePorts :
    ((((increasing 0 1 450).toNat +
      (increasing 0 2 50).toNat + (increasing 1 2 450).toNat) +
     ((increasing 1 3 50).toNat +
      (increasing 2 3 450).toNat + (increasing 2 4 50).toNat)) +
    (((increasing 3 4 450).toNat +
      (increasing 3 5 50).toNat + (increasing 4 5 450).toNat) +
     ((increasing 4 6 50).toNat + (increasing 5 6 450).toNat +
      (increasing 5 7 50).toNat + (increasing 6 7 450).toNat))) = 3450 := rfl

theorem squareOrders :
    (((((oriented 0 1 3 7 50).toNat + (oriented 0 1 5 6 25).toNat +
       ((oriented 0 2 4 6 25).toNat +
        (oriented 0 2 4 7 75).toNat + (oriented 0 2 5 7 75).toNat)) +
      (((oriented 0 3 2 6 25).toNat +
        (oriented 0 3 2 7 25).toNat + (oriented 0 3 3 7 25).toNat) +
       ((oriented 0 3 4 6 25).toNat +
        (oriented 0 3 5 7 50).toNat + (oriented 0 3 6 7 25).toNat))) +
     ((((oriented 0 4 1 7 25).toNat +
        (oriented 0 4 2 7 25).toNat + (oriented 0 4 3 6 50).toNat) +
       ((oriented 0 4 5 7 50).toNat +
        (oriented 0 4 6 7 25).toNat + (oriented 0 5 1 7 50).toNat)) +
      (((oriented 0 5 2 4 25).toNat +
        (oriented 0 5 2 6 25).toNat + (oriented 0 5 2 7 50).toNat) +
       ((oriented 0 5 3 7 50).toNat +
        (oriented 0 6 4 7 25).toNat + (oriented 0 7 2 6 25).toNat)))) +
    ((((oriented 1 2 2 3 25).toNat + (oriented 1 2 3 6 25).toNat +
       ((oriented 1 2 4 7 25).toNat +
        (oriented 1 2 5 6 50).toNat + (oriented 1 2 6 7 25).toNat)) +
      (((oriented 1 3 2 6 125).toNat +
        (oriented 1 3 2 7 25).toNat + (oriented 1 3 3 6 50).toNat) +
       ((oriented 1 4 2 5 25).toNat +
        (oriented 1 4 3 5 25).toNat + (oriented 1 4 3 6 75).toNat))) +
     ((((oriented 1 4 4 6 75).toNat +
        (oriented 1 5 4 6 50).toNat + (oriented 1 5 4 7 25).toNat) +
       ((oriented 1 5 5 6 25).toNat +
        (oriented 1 5 5 7 25).toNat + (oriented 1 6 3 5 25).toNat)) +
      (((oriented 2 3 4 5 25).toNat +
        (oriented 2 4 3 7 25).toNat + (oriented 2 5 4 6 25).toNat) +
       ((oriented 2 5 4 7 25).toNat +
        (oriented 2 7 4 5 25).toNat + (oriented 3 5 5 6 25).toNat))))) = 1700 := rfl

theorem foldPorts :
    ((((increasing 0 1 170).toNat + (increasing 0 2 62).toNat +
      ((increasing 0 3 24).toNat +
       (increasing 1 2 191).toNat + (increasing 1 3 80).toNat)) +
     ((increasing 1 4 15).toNat + (increasing 2 3 203).toNat +
      ((increasing 2 4 68).toNat +
       (increasing 2 5 13).toNat + (increasing 2 6 2).toNat))) +
    (((increasing 3 4 217).toNat + (increasing 3 5 80).toNat +
      ((increasing 3 6 12).toNat +
       (increasing 3 7 1).toNat + (increasing 4 5 213).toNat)) +
     ((increasing 4 6 68).toNat + (increasing 4 7 15).toNat +
      ((increasing 5 6 210).toNat +
       (increasing 5 7 71).toNat + (increasing 6 7 181).toNat)))) = 1896 := rfl

theorem foldOrders :
    ((((((((oriented 0 1 1 4 2).toNat +
          (oriented 0 1 1 5 6).toNat + (oriented 0 1 1 6 1).toNat) +
         ((oriented 0 1 1 7 4).toNat + (oriented 0 1 2 5 3).toNat +
          (oriented 0 1 2 6 5).toNat + (oriented 0 1 3 4 4).toNat)) +
        (((oriented 0 1 3 5 2).toNat + (oriented 0 1 3 6 1).toNat +
          (oriented 0 1 3 7 5).toNat + (oriented 0 1 4 5 2).toNat) +
         ((oriented 0 1 4 6 5).toNat + (oriented 0 1 4 7 3).toNat +
          (oriented 0 1 5 6 4).toNat + (oriented 0 1 5 7 7).toNat))) +
       ((((oriented 0 1 6 7 8).toNat +
          (oriented 0 2 1 3 1).toNat + (oriented 0 2 1 4 1).toNat) +
         ((oriented 0 2 1 6 1).toNat + (oriented 0 2 1 7 3).toNat +
          (oriented 0 2 2 3 2).toNat + (oriented 0 2 2 4 2).toNat)) +
        (((oriented 0 2 2 5 3).toNat + (oriented 0 2 2 6 2).toNat +
          (oriented 0 2 2 7 4).toNat + (oriented 0 2 3 4 3).toNat) +
         ((oriented 0 2 3 5 1).toNat + (oriented 0 2 3 6 4).toNat +
          (oriented 0 2 3 7 3).toNat + (oriented 0 2 4 6 3).toNat)))) +
      (((((oriented 0 2 4 7 3).toNat +
          (oriented 0 2 5 6 7).toNat + (oriented 0 2 5 7 2).toNat) +
         ((oriented 0 2 6 7 5).toNat + (oriented 0 3 1 5 2).toNat +
          (oriented 0 3 1 6 1).toNat + (oriented 0 3 1 7 1).toNat)) +
        (((oriented 0 3 2 5 5).toNat + (oriented 0 3 2 6 5).toNat +
          (oriented 0 3 2 7 5).toNat + (oriented 0 3 3 4 4).toNat) +
         ((oriented 0 3 3 5 1).toNat + (oriented 0 3 3 6 2).toNat +
          (oriented 0 3 3 7 2).toNat + (oriented 0 3 4 5 7).toNat))) +
       ((((oriented 0 3 4 6 2).toNat +
          (oriented 0 3 4 7 2).toNat + (oriented 0 3 5 6 6).toNat) +
         ((oriented 0 3 5 7 2).toNat + (oriented 0 3 6 7 6).toNat +
          (oriented 0 4 1 2 1).toNat + (oriented 0 4 1 5 5).toNat)) +
        (((oriented 0 4 1 6 5).toNat + (oriented 0 4 1 7 1).toNat +
          (oriented 0 4 2 3 2).toNat + (oriented 0 4 2 5 3).toNat) +
         ((oriented 0 4 2 6 3).toNat + (oriented 0 4 2 7 1).toNat +
          (oriented 0 4 3 6 3).toNat + (oriented 0 4 3 7 3).toNat))))) +
     ((((((oriented 0 4 4 5 3).toNat +
          (oriented 0 4 4 6 1).toNat + (oriented 0 4 4 7 1).toNat) +
         ((oriented 0 4 5 6 2).toNat + (oriented 0 4 5 7 6).toNat +
          (oriented 0 4 6 7 6).toNat + (oriented 0 5 1 2 3).toNat)) +
        (((oriented 0 5 1 3 2).toNat + (oriented 0 5 1 4 1).toNat +
          (oriented 0 5 1 6 2).toNat + (oriented 0 5 1 7 3).toNat) +
         ((oriented 0 5 2 3 2).toNat + (oriented 0 5 2 4 4).toNat +
          (oriented 0 5 2 7 1).toNat + (oriented 0 5 3 4 3).toNat))) +
       ((((oriented 0 5 3 6 3).toNat +
          (oriented 0 5 3 7 2).toNat + (oriented 0 5 4 6 3).toNat) +
         ((oriented 0 5 4 7 2).toNat + (oriented 0 5 5 6 5).toNat +
          (oriented 0 5 5 7 4).toNat + (oriented 0 5 6 7 5).toNat)) +
        (((oriented 0 6 1 2 3).toNat + (oriented 0 6 1 3 4).toNat +
          (oriented 0 6 1 4 3).toNat + (oriented 0 6 1 5 2).toNat) +
         ((oriented 0 6 1 7 2).toNat + (oriented 0 6 2 3 2).toNat +
          (oriented 0 6 2 4 4).toNat + (oriented 0 6 2 5 3).toNat)))) +
      (((((oriented 0 6 2 7 1).toNat +
          (oriented 0 6 3 4 5).toNat + (oriented 0 6 3 5 5).toNat) +
         ((oriented 0 6 3 7 2).toNat + (oriented 0 6 4 5 2).toNat +
          (oriented 0 6 4 7 2).toNat + (oriented 0 6 5 7 2).toNat)) +
        (((oriented 0 6 6 7 2).toNat + (oriented 0 7 1 2 5).toNat +
          (oriented 0 7 1 4 3).toNat + (oriented 0 7 1 5 2).toNat) +
         ((oriented 0 7 1 6 2).toNat + (oriented 0 7 2 3 2).toNat +
          (oriented 0 7 2 4 3).toNat + (oriented 0 7 2 6 2).toNat))) +
       ((((oriented 0 7 3 4 3).toNat +
          (oriented 0 7 3 6 2).toNat + (oriented 0 7 4 5 4).toNat) +
         ((oriented 0 7 4 6 2).toNat + (oriented 0 7 5 6 1).toNat +
          (oriented 1 2 2 3 1).toNat + (oriented 1 2 2 4 1).toNat)) +
        (((oriented 1 2 2 5 6).toNat + (oriented 1 2 2 6 2).toNat +
          (oriented 1 2 2 7 1).toNat + (oriented 1 2 3 4 4).toNat) +
         ((oriented 1 2 3 5 7).toNat + (oriented 1 2 3 6 2).toNat +
          (oriented 1 2 3 7 5).toNat + (oriented 1 2 4 5 2).toNat)))))) +
    (((((((oriented 1 2 4 6 6).toNat +
          (oriented 1 2 4 7 4).toNat + (oriented 1 2 5 6 8).toNat) +
         ((oriented 1 2 5 7 5).toNat + (oriented 1 2 6 7 2).toNat +
          (oriented 1 3 2 4 2).toNat + (oriented 1 3 2 5 3).toNat)) +
        (((oriented 1 3 2 6 5).toNat + (oriented 1 3 2 7 2).toNat +
          (oriented 1 3 3 4 3).toNat + (oriented 1 3 3 5 2).toNat) +
         ((oriented 1 3 3 6 6).toNat + (oriented 1 3 3 7 3).toNat +
          (oriented 1 3 4 5 8).toNat + (oriented 1 3 4 6 9).toNat))) +
       ((((oriented 1 3 4 7 3).toNat +
          (oriented 1 3 5 6 5).toNat + (oriented 1 3 5 7 3).toNat) +
         ((oriented 1 3 6 7 1).toNat + (oriented 1 4 2 3 1).toNat +
          (oriented 1 4 2 5 1).toNat + (oriented 1 4 2 6 3).toNat)) +
        (((oriented 1 4 3 5 4).toNat + (oriented 1 4 3 6 4).toNat +
          (oriented 1 4 3 7 4).toNat + (oriented 1 4 4 5 1).toNat) +
         ((oriented 1 4 4 6 2).toNat + (oriented 1 4 4 7 4).toNat +
          (oriented 1 4 5 6 2).toNat + (oriented 1 4 5 7 4).toNat)))) +
      (((((oriented 1 4 6 7 1).toNat +
          (oriented 1 5 2 3 2).toNat + (oriented 1 5 2 4 3).toNat) +
         ((oriented 1 5 2 6 3).toNat + (oriented 1 5 2 7 5).toNat +
          (oriented 1 5 3 4 1).toNat + (oriented 1 5 3 6 3).toNat)) +
        (((oriented 1 5 3 7 2).toNat + (oriented 1 5 4 6 2).toNat +
          (oriented 1 5 4 7 5).toNat + (oriented 1 5 5 6 3).toNat) +
         ((oriented 1 5 5 7 4).toNat + (oriented 1 5 6 7 3).toNat +
          (oriented 1 6 2 3 3).toNat + (oriented 1 6 2 4 4).toNat))) +
       ((((oriented 1 6 2 5 2).toNat +
          (oriented 1 6 2 7 4).toNat + (oriented 1 6 3 4 6).toNat) +
         ((oriented 1 6 3 5 2).toNat + (oriented 1 6 3 7 5).toNat +
          (oriented 1 6 4 5 4).toNat + (oriented 1 6 4 7 3).toNat)) +
        (((oriented 1 6 6 7 1).toNat + (oriented 1 7 2 3 4).toNat +
          (oriented 1 7 2 4 7).toNat + (oriented 1 7 2 5 1).toNat) +
         ((oriented 1 7 2 6 3).toNat + (oriented 1 7 3 4 2).toNat +
          (oriented 1 7 3 5 2).toNat + (oriented 1 7 3 6 1).toNat))))) +
     ((((((oriented 1 7 4 5 4).toNat +
          (oriented 1 7 4 6 3).toNat + (oriented 2 3 3 4 2).toNat) +
         ((oriented 2 3 3 5 4).toNat + (oriented 2 3 3 6 1).toNat +
          (oriented 2 3 3 7 5).toNat + (oriented 2 3 4 5 2).toNat)) +
        (((oriented 2 3 4 6 2).toNat + (oriented 2 3 4 7 3).toNat +
          (oriented 2 3 5 6 4).toNat + (oriented 2 3 5 7 3).toNat) +
         ((oriented 2 3 6 7 2).toNat + (oriented 2 4 3 5 3).toNat +
          (oriented 2 4 3 6 3).toNat + (oriented 2 4 3 7 5).toNat))) +
       ((((oriented 2 4 4 5 4).toNat +
          (oriented 2 4 4 6 8).toNat + (oriented 2 4 4 7 3).toNat) +
         ((oriented 2 4 5 6 1).toNat + (oriented 2 4 6 7 4).toNat +
          (oriented 2 5 3 4 6).toNat + (oriented 2 5 3 6 2).toNat)) +
        (((oriented 2 5 3 7 6).toNat + (oriented 2 5 4 6 3).toNat +
          (oriented 2 5 4 7 3).toNat + (oriented 2 5 5 6 3).toNat) +
         ((oriented 2 5 5 7 3).toNat + (oriented 2 5 6 7 2).toNat +
          (oriented 2 6 3 4 4).toNat + (oriented 2 6 3 5 5).toNat)))) +
      (((((oriented 2 6 3 7 2).toNat +
          (oriented 2 6 4 5 5).toNat + (oriented 2 6 4 7 4).toNat) +
         ((oriented 2 6 5 7 5).toNat + (oriented 2 6 6 7 2).toNat +
          (oriented 2 7 3 4 3).toNat + (oriented 2 7 3 5 3).toNat)) +
        (((oriented 2 7 3 6 3).toNat + (oriented 2 7 4 5 3).toNat +
          (oriented 2 7 5 6 1).toNat + (oriented 3 4 4 5 2).toNat) +
         ((oriented 3 4 5 6 5).toNat + (oriented 3 4 5 7 4).toNat +
          (oriented 3 4 6 7 1).toNat + (oriented 3 5 4 6 7).toNat))) +
       ((((oriented 3 5 4 7 5).toNat + (oriented 3 5 5 6 3).toNat +
          (oriented 3 5 5 7 4).toNat + (oriented 3 5 6 7 1).toNat) +
         ((oriented 3 6 4 5 4).toNat + (oriented 3 6 4 7 4).toNat +
          (oriented 3 6 5 7 1).toNat + (oriented 3 6 6 7 4).toNat)) +
        (((oriented 3 7 4 5 3).toNat + (oriented 3 7 4 6 1).toNat +
          (oriented 3 7 5 6 1).toNat + (oriented 4 5 5 7 1).toNat) +
         ((oriented 4 6 5 7 2).toNat + (oriented 4 6 6 7 1).toNat +
          (oriented 4 7 5 6 2).toNat + (oriented 5 6 6 7 1).toNat))))))) = 754 := rfl

/- Split Y factors, in check order. Each listed value is a number of quarter turns. -/
theorem control102site175 : correction 2 7 = 3 := rfl
theorem control114site187 : correction 3 1 = 1 := rfl
theorem control146site26 : correction 7 2 = 1 := rfl
theorem control158site38 : correction 5 3 = 1 := rfl

/- The two branches factor on every input, including a superposition
of different syndrome sectors. The only required relations between
elementary maps are the Pauli interchange law and sign linearity. -/
theorem completeBranch {G S : Type} (op : G → S → S) (negate : S → S)
    (anti : G → G → Bool) (inv : ∀ x, negate (negate x) = x)
    (linear : ∀ g x, op g (negate x) = negate (op g x))
    (law : ∀ g h x, op g (op h x) = polarity negate (anti g h) (op h (op g x)))
    (p : G → Bool) (gs : List G) (controls : List (G → Bool))
    (ok : evenRows anti p gs controls) (x : S) :
    drive op (enable p (active controls)) gs x =
      drive op (block p (active controls)) gs (drive op p gs x) := by
  rw [factorControl op negate anti inv linear law, jointParity anti p gs controls ok]
  rfl

/- A full positive multiplicity returned by the word kernel suffices
to cancel that pair on every incoming phase bit. -/
theorem pairAction (a b c d count : UInt64) (nonzero : count.toNat ≠ 0)
    (received : oriented a b c d count = count) (phaseBit : Bool) :
    toggle (toggle phaseBit (if a.toNat < b.toNat then true else false))
      (if c.toNat < d.toNat then true else false) = phaseBit := by
  have h := orientedExact a b c d count
  rw [received] at h
  by_cases first : a.toNat < b.toNat
  · rw [ite_eq_left first] at h
    by_cases second : c.toNat < d.toNat
    · rw [ite_eq_left first, ite_eq_left second, undo]
    · rw [ite_eq_right second] at h
      exact False.elim (nonzero h)
  · rw [ite_eq_right first] at h
    by_cases reverse : b.toNat < a.toNat
    · rw [ite_eq_left reverse] at h
      by_cases last : d.toNat < c.toNat
      · have tail : ¬ c.toNat < d.toNat := Nat.not_lt_of_ge (Nat.le_of_lt last)
        rw [ite_eq_right first, ite_eq_right tail, undo]
      · rw [ite_eq_right last] at h
        exact False.elim (nonzero h)
    · rw [ite_eq_right reverse] at h
      exact False.elim (nonzero h)

theorem signsEqual (a b : Bool) : toggle a b = false ↔ a = b := by
  constructor
  · intro h
    have e := undo a b
    rw [h] at e
    exact e.symm
  · intro h
    rw [h, cancelPair]

/- Products of the disjoint Z plaquettes on each column boundary
give the three adjacent parity comparisons. The fourth follows.
Odd parity in one column therefore forces all four columns odd. -/
def closedLoop (q : LoopBits) : Prop :=
  toggle q.1.1 q.1.2 = false ∧ toggle q.1.2 q.2.1 = false ∧ toggle q.2.1 q.2.2 = false

theorem allColumns (q : LoopBits) (det : closedLoop q) (odd : q.1.1 = true) : q = winding := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := q
  have ab : a = b := (signsEqual a b).mp det.1
  have bc : b = c := (signsEqual b c).mp det.2.1
  have cd : c = d := (signsEqual c d).mp det.2.2
  have first : a = true := odd
  rw [← cd, ← bc, ← ab, first]
  rfl

theorem observedDistance (r : List (List Signal))
    (ok : silent zeroSignal alarmStep quietFlag r)
    (det : closedLoop (residual alarmStep zeroSignal join blank r))
    (odd : (residual alarmStep zeroSignal join blank r).1.1 = true) :
    4 ≤ cost r :=
  spanLower r ok (allColumns _ det odd)

/- Resource guarantees persist when the executed trace uses fewer
rounds, endpoints or supplied states than its reserved envelope. -/
def provisioned (n k r t held b g f q m links supply : Nat) : Prop :=
  held ≤ k * b ∧ n * b + ((n + r) * g) * f ≤ q ∧ fitsBudget n t m links supply

theorem traceLimits (n k d t r held work demand b g f batches patch pt
    q ticks ref refTicks areaNum areaDen volumeNum volumeDen : Nat)
    (report : comparison n k d t r held work demand b g f batches patch pt
      q ticks ref refTicks areaNum areaDen volumeNum volumeDen)
    (m links supply : Nat) (hm : m ≤ (b + g * f) * ticks)
    (hr : links ≤ endpoints d work demand batches f) (ht : supply ≤ demand) :
    provisioned n k r t held b g f q m links supply := by
  have ok := report.1
  have area := ok.2.2.2.2.2.2.1
  have budget := ok.2.2.2.2.2.2.2.2
  exact ⟨ok.2.2.2.1.1, area.symm ▸ areaFloor n r b g f,
    subBudget _ _ _ _ _ _ _ _ budget hm hr ht⟩

end FaultTolerant
