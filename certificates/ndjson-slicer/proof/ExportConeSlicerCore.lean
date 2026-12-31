set_option genInjectivity false

/-
SPDX-License-Identifier: MIT
Copyright (c) 2026 Natsuki Yamaguchi ("Copull")
https://copull.ai | https://github.com/copull-ai/proofs

Module & Theorem Architecture Overview
A reference points from a record to a prerequisite. Finite paths generate the least closed cone.
A missing endpoint is an undefined address, even when its prefix count names some other row.
Counting the survivors induces an order isomorphism onto a dense interval at either origin.
Overlapping local checks compose by induction, with exact interfaces at earlier theorem cuts.
A scalar transition checks the selection, the cursor or dependency, and the expression budget.
Two base-65536 digit pairs carry the cursor and biased expression count without wrap.
On arbitrary input lists a rejected state stays zero under every continuation.
The final equivalence ties a complete traversal to closure and the strict capacity bound.
-/

namespace ConeReplay

/-- All direct references of a retained record remain available. -/
def Closed {V : Type} (edge : V → V → Prop) (keep : V → Prop) : Prop :=
  ∀ ⦃u v⦄, edge u v → keep u → keep v

/-- A path is read in the direction in which a dependency is requested. -/
def Path {V : Type} (edge : V → V → Prop) (u : V) : Nat → V → Prop
  | 0 => fun v => u = v
  | k + 1 => fun v => ∃ w, Path edge u k w ∧ edge w v

/-- The selected support of a collection of roots. -/
def Cone {V : Type} (edge : V → V → Prop) (root : V → Prop) (v : V) : Prop :=
  ∃ u, root u ∧ ∃ k, Path edge u k v

/-- The count before a slot. The slot itself contributes to the next count. -/
def rank1 (s : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => if s i then (rank1 s i).succ else rank1 s i

/-- A count is an address only for a survivor. The implicit zero entries
    in the name and level tables are outside this enumeration. -/
def address (s : Nat → Bool) (origin i : Nat) : Option Nat :=
  if s i then some (origin + rank1 s i) else none

/-- Direct closure is equivalent to stability along paths of arbitrary length. -/
theorem closure_iff_all_paths {V : Type} (edge : V → V → Prop) (s : V → Prop) :
    Closed edge s ↔ ∀ u, s u → ∀ k v, Path edge u k v → s v := by
  constructor
  · intro step u here k
    induction k with
    | zero =>
      intro v path
      exact (show u = v from path) ▸ here
    | succ k ih =>
      intro v path
      obtain ⟨w, head, last⟩ := path
      exact step last (ih w head)
  · intro walk u v dep here
    exact walk u here 1 v ⟨u, rfl, dep⟩

/-- Dependencies reachable from a root form the smallest self-contained set. -/
theorem least_dependency_cone {V : Type} (edge : V → V → Prop) (root : V → Prop) :
    Closed edge (Cone edge root) ∧ (∀ u, root u → Cone edge root u) ∧
    ∀ s, Closed edge s → (∀ u, root u → s u) → ∀ v, Cone edge root v → s v := by
  refine ⟨?_, fun u h => ⟨u, h, 0, rfl⟩, ?_⟩
  · intro w v dep hit
    obtain ⟨u, seed, k, path⟩ := hit
    exact ⟨u, seed, k + 1, w, path, dep⟩
  · intro s closed contains v hit
    obtain ⟨u, seed, k, path⟩ := hit
    exact (closure_iff_all_paths edge s).mp closed u (contains u seed) k v path

/-- A union of cones is exactly the cone of the union of their roots. -/
theorem combine_lanes {V L : Type} (edge : V → V → Prop) (root : L → V → Prop) (v : V) :
    Cone edge (fun x => ∃ j, root j x) v ↔ ∃ j, Cone edge (root j) v := by
  constructor
  · rintro ⟨u, ⟨j, h⟩, path⟩
    exact ⟨j, u, h, path⟩
  · rintro ⟨j, u, h, path⟩
    exact ⟨u, ⟨j, h⟩, path⟩

/-- Failure to resolve a slot is equivalent to omission, at either origin. -/
theorem unresolved_iff_omitted (s : Nat → Bool) (b v : Nat) :
    address s b v = none ↔ s v = false := by
  unfold address
  cases s v with
  | false => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | true => exact ⟨fun h => (by cases h), fun h => Bool.noConfusion h⟩

/-- The selected subexport has no dangling references exactly when it is closed. -/
theorem closed_iff_no_dangling (edge : Nat → Nat → Prop) (s : Nat → Bool) (b : Nat) :
    Closed edge (fun i => s i = true) ↔
      ∀ u v, edge u v → s u = true → address s b v ≠ none := by
  constructor
  · intro h u v e keep miss
    have absent := (unresolved_iff_omitted s b v).mp miss
    exact Bool.noConfusion (absent.symm.trans (h e keep))
  · intro h u v e keep
    cases hv : s v with
    | true => rfl
    | false => exact False.elim (h u v e keep ((unresolved_iff_omitted s b v).mpr hv))

/-- The two-vertex graph has one backward edge. Its omitted endpoint and
    its survivor have equal prefix counts but different lookup results. -/
theorem one_missing_reference (b : Nat) :
    let s := fun i : Nat => decide (i = 1)
    let e := fun u v : Nat => u = 1 ∧ v = 0
    (∀ u v, e u v → v < u) ∧ ¬ Closed e (fun i => s i = true) ∧
      rank1 s 0 = rank1 s 1 ∧ address s b 0 = none ∧ address s b 1 = some b := by
  intro s e
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · rintro u v ⟨rfl, rfl⟩
    exact Nat.zero_lt_succ _
  · exact fun h => (closed_iff_no_dangling e s b).mp h 1 0 ⟨rfl, rfl⟩ rfl rfl

/- Dense addresses in a retained subsequence -/

theorem prefix_growth (s : Nat → Bool) {i j : Nat} (h : i ≤ j) :
    rank1 s i ≤ rank1 s j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step n _ ih =>
    rw [rank1]
    split
    · exact Nat.le.step ih
    · exact ih

theorem prefix_bound (s : Nat → Bool) (n : Nat) : rank1 s n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [rank1]
    split
    · exact Nat.succ_le_succ ih
    · exact Nat.le.step ih

/-- Only the earlier endpoint must survive for strict growth. -/
theorem rank_strict {s : Nat → Bool} {v u : Nat} (hv : s v = true) (order : v < u) :
    rank1 s v < rank1 s u := by
  have h := prefix_growth s (Nat.succ_le_of_lt order)
  rw [rank1, ite_eq_left hv] at h
  exact h

theorem rank_injective {s : Nat → Bool} {i j : Nat} (hi : s i = true) (hj : s j = true)
    (same : rank1 s i = rank1 s j) : i = j := by
  rcases Nat.lt_trichotomy i j with before | equal | after
  · exact False.elim (Nat.ne_of_lt (rank_strict hi before) same)
  · exact equal
  · exact False.elim (Nat.ne_of_lt (rank_strict hj after) same.symm)

theorem no_skipped_ordinal (s : Nat → Bool) (k n : Nat) (lt : k < rank1 s n) :
    ∃ i, i < n ∧ s i = true ∧ k = rank1 s i := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    have extend : k < rank1 s n → ∃ i, i < n.succ ∧ s i = true ∧ k = rank1 s i := by
      intro earlier
      obtain ⟨i, inside, spec⟩ := ih earlier
      exact ⟨i, Nat.le.step inside, spec⟩
    rw [rank1] at lt
    split at lt
    · rename_i h
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with last | earlier
      · exact ⟨n, Nat.lt_succ_self n, h, last⟩
      · exact extend earlier
    · exact extend lt

/-- A common origin covers expressions at zero and both other tables at one.
    This is a bijection even for the empty selection and an empty table. -/
theorem dense_ordinal_bijection (s : Nat → Bool) (b n k : Nat) :
    (b ≤ k ∧ k < b + rank1 s n) ↔
      ∃ i, i < n ∧ s i = true ∧ b + rank1 s i = k ∧
        ∀ j, s j = true → b + rank1 s j = k → j = i := by
  constructor
  · rintro ⟨lo, hi⟩
    obtain ⟨d, eq⟩ := Nat.le.dest lo
    subst k
    have dlt : d < rank1 s n := Nat.lt_of_not_ge fun contra =>
      Nat.not_le_of_lt hi (Nat.add_le_add_left contra _)
    obtain ⟨i, inside, marked, hit⟩ := no_skipped_ordinal s d n dlt
    subst d
    refine ⟨i, inside, marked, rfl, ?_⟩
    intro j chosen same
    apply rank_injective chosen marked
    rcases Nat.lt_trichotomy (rank1 s j) (rank1 s i) with left | tie | right
    · exact False.elim (Nat.ne_of_lt (Nat.add_lt_add_left left b) same)
    · exact tie
    · exact False.elim (Nat.ne_of_lt (Nat.add_lt_add_left right b) same.symm)
  · rintro ⟨i, inside, chosen, rfl, _⟩
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (rank_strict chosen inside) b⟩

/-- Dependencies remain earlier, and both endpoints stay inside the table. -/
theorem ordered_reference {s : Nat → Bool} {edge : Nat → Nat → Prop} {n u v : Nat}
    (order : ∀ i j, edge i j → j < i) (closed : Closed edge (fun i => s i = true))
    (inside : u < n) (here : s u = true) (dep : edge u v) (b : Nat) :
    s v = true ∧ b ≤ b + rank1 s v ∧ b + rank1 s v < b + rank1 s u ∧
      b + rank1 s u < b + rank1 s n := by
  have hv := closed dep here
  exact ⟨hv, Nat.le_add_right _ _, Nat.add_lt_add_left (rank_strict hv (order u v dep)) b,
    Nat.add_lt_add_left (rank_strict here inside) b⟩

/- Conditional composition of independent kernel checks -/

/-- Capacity is a necessary input guard. A separate result records a successful replay. -/
def Replayed {L : Type} (size : L → Nat) (accepted : L → Prop) (j : L) : Prop :=
  size j < 1073741824 ∧ accepted j

/-- A local rule can consume an earlier theorem at its exact signature.
    The signature stands for name, universes and type over the same definitions.
    The argument by prefix length forbids circular justifications between lanes. -/
theorem discharge_theorem_cuts {L T : Type} (n : Nat) (edge : Nat → Nat → Prop)
    (part : L → Nat → Prop) (size : L → Nat) (accepted : L → Prop)
    (isTheorem : Nat → Prop) (sig : Nat → T) (port : L → Nat → T)
    (valid : Nat → T → Prop)
    (order : ∀ u v, edge u v → v < u)
    (cover : ∀ u, u < n → ∃ j, part j u)
    (within : ∀ j, size j < 1073741824) (passes : ∀ j, accepted j)
    (interface : ∀ j u v, part j u → edge u v →
      part j v ∨ (isTheorem v ∧ port j v = sig v))
    (localRule : ∀ j, Replayed size accepted j → ∀ u, u < n → part j u →
      (∀ v, edge u v → (part j v ∧ valid v (sig v)) ∨
        (isTheorem v ∧ valid v (port j v))) → valid u (sig u)) :
    ∀ u, u < n → valid u (sig u) := by
  have prefixLaw : ∀ t, ∀ u, u < t → u < n → valid u (sig u) := by
    intro t
    induction t with
    | zero => exact fun u h => False.elim (Nat.not_lt_zero u h)
    | succ t ih =>
      intro u pos inside
      obtain ⟨j, here⟩ := cover u inside
      apply localRule j ⟨within j, passes j⟩ u inside here
      intro v e
      have prior := order u v e
      have proof := ih v (Nat.lt_of_lt_of_le prior (Nat.le_of_lt_succ pos))
        (Nat.lt_trans prior inside)
      rcases interface j u v here e with present | ⟨kind, eq⟩
      · exact Or.inl ⟨present, proof⟩
      · exact Or.inr ⟨kind, eq.symm ▸ proof⟩
  exact fun u h => prefixLaw n u h h

/-- Overlap is permitted. Every dependency used by this rule has its original proof. -/
theorem checked_cone_cover {L : Type} (n : Nat) (edge : Nat → Nat → Prop)
    (part : L → Nat → Prop) (size : L → Nat) (accepted : L → Prop)
    (valid : Nat → Prop) (order : ∀ u v, edge u v → v < u)
    (cover : ∀ u, u < n → ∃ j, part j u) (closed : ∀ j, Closed edge (part j))
    (within : ∀ j, size j < 1073741824) (passes : ∀ j, accepted j)
    (localRule : ∀ j, Replayed size accepted j → ∀ u, u < n → part j u →
      (∀ v, edge u v → part j v ∧ valid v) → valid u) :
    ∀ u, u < n → valid u := by
  refine discharge_theorem_cuts n edge part size accepted (fun _ => False)
    (fun _ => ()) (fun _ _ => ()) (fun v _ => valid v) order cover within passes ?_ ?_
  · exact fun j _ _ here e => Or.inl (closed j e here)
  · intro j ok u inside here prior
    apply localRule j ok u inside here
    intro v dep
    rcases prior v dep with both | cut
    · exact both
    · exact False.elim cut.1

/-- Add one last lane whose roots are all rows still unmarked. -/
def completeRoots {L : Type} (roots : L → Nat → Prop) (marked : Nat → Bool) :
    Option L → Nat → Prop
  | none => fun v => marked v = false
  | some j => roots j

/-- The mask may miss a hit, which only adds redundant work. A claimed hit
    needs a real witness. With thirty initial lanes the last lane is the thirty-first. -/
theorem residual_lane_completes_replay {L : Type} (n : Nat) (edge : Nat → Nat → Prop)
    (roots : L → Nat → Prop) (marked : Nat → Bool)
    (size : Option L → Nat) (accepted : Option L → Prop) (valid : Nat → Prop)
    (order : ∀ u v, edge u v → v < u)
    (hit : ∀ u, u < n → marked u = true → Cone edge (fun v => ∃ j, roots j v) u)
    (within : ∀ j, size j < 1073741824) (passes : ∀ j, accepted j)
    (localRule : ∀ j, Replayed size accepted j → ∀ u, u < n →
      Cone edge (completeRoots roots marked j) u →
      (∀ v, edge u v → Cone edge (completeRoots roots marked j) v ∧ valid v) → valid u) :
    ∀ u, u < n → valid u := by
  refine checked_cone_cover n edge (fun j => Cone edge (completeRoots roots marked j))
    size accepted valid order ?_ (fun _ => (least_dependency_cone _ _).1) within passes localRule
  intro u inside
  cases h : marked u with
  | false =>
    exact ⟨none, (least_dependency_cone edge (completeRoots roots marked none)).2.1 u h⟩
  | true =>
    obtain ⟨j, path⟩ := (combine_lanes edge roots u).mp (hit u inside h)
    exact ⟨some j, path⟩

/- Exact representation of the counters -/

/-- Two base-65536 digits for the biased expression count and two for the cursor. -/
def pack (high low : Nat) : Nat := 65536 * (65536 * high) + low

theorem pack_separation {a b d : Nat} (step : a < b) (digit : d < 4294967296) :
    pack a d < 65536 * (65536 * b) := by
  refine Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 65536
    (Nat.mul_le_mul_left 65536 (Nat.succ_le_of_lt step)))
  rw [Nat.mul_succ, Nat.mul_add]
  exact Nat.add_lt_add_left digit _

theorem pack_order {a b d f : Nat} (step : a < b) (digit : d < 4294967296) :
    pack a d < pack b f :=
  Nat.lt_of_lt_of_le (pack_separation step digit) (Nat.le_add_right _ _)

/-- Increasing the upper pair cannot be masked by changing the lower one. -/
theorem pack_injective {a b d f : Nat} (da : d < 4294967296) (db : f < 4294967296)
    (same : pack a d = pack b f) : a = b ∧ d = f := by
  rcases Nat.lt_trichotomy a b with less | eq | more
  · exact False.elim (Nat.ne_of_lt (pack_order less da) same)
  · subst b
    refine ⟨rfl, ?_⟩
    rcases Nat.lt_trichotomy d f with lt | tie | gt
    · exact False.elim (Nat.ne_of_lt (Nat.add_lt_add_left lt _) same)
    · exact tie
    · exact False.elim (Nat.ne_of_lt (Nat.add_lt_add_left gt _) same.symm)
  · exact False.elim (Nat.ne_of_lt (pack_order more db) same.symm)

/-- There is no wrap even at the intermediate additions and products. -/
theorem reduce_small {x : Nat} (lt : x < 18446744073709551616) :
    x % (2 ^ 64) = x := by
  cases x with
  | zero => rfl
  | succ x =>
    change (if 18446744073709551616 ≤ x.succ then
      Nat.modCore x.succ 18446744073709551616 else x.succ) = x.succ
    exact ite_eq_right (Nat.not_le_of_lt lt)

theorem word_pair_exact {u d : UInt64}
    (hi : u.toNat.succ < 4294967296) (lo : d.toNat < 4294967296) :
    (65536 * (65536 * (u + 1)) + d).toNat = pack u.toNat.succ d.toNat := by
  have full : pack u.toNat.succ d.toNat < 18446744073709551616 :=
    pack_separation hi lo
  have upper : 65536 * (65536 * u.toNat.succ) < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ d.toNat) full
  have middle : 65536 * u.toNat.succ < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt hi)) (by decide)
  have carry : u.toNat.succ < 18446744073709551616 := Nat.lt_trans hi (by decide)
  rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mul, UInt64.toNat_add]
  change ((65536 * ((65536 * (u.toNat.succ % (2 ^ 64))) % (2 ^ 64))) %
    (2 ^ 64) + d.toNat) % (2 ^ 64) = _
  rw [reduce_small carry, reduce_small middle, reduce_small upper]
  exact reduce_small full

/-- The state stores biased expression count above the output cursor.
    The initial state is 2^32 and zero is reserved for permanent failure. -/
def stateCode (cursor used : Nat) : Nat := pack used.succ cursor

def Ready (s t e : Nat) : Prop :=
  t < 4294967296 ∧ s ≤ t ∧ e < 1073741824 ∧ e ≤ s

theorem state_bounds {s t e : Nat} (ok : Ready s t e) :
    e.succ < 4294967296 ∧ s < 4294967296 :=
  ⟨Nat.lt_of_le_of_lt (Nat.succ_le_of_lt ok.2.2.1) (by decide),
   Nat.lt_of_le_of_lt ok.2.1 ok.1⟩

theorem state_exact {s t e : Nat} (ok : Ready s t e) :
    0 < stateCode s e ∧ stateCode s e < 18446744073709551616 :=
  ⟨pack_order (Nat.zero_lt_succ _) (show 0 < 4294967296 from by decide),
   pack_separation (state_bounds ok).1 (state_bounds ok).2⟩

theorem recover_counters {s t e s' t' e' : Nat} (left : Ready s t e) (right : Ready s' t' e')
    (same : stateCode s e = stateCode s' e') : s = s' ∧ e = e' := by
  obtain ⟨high, low⟩ := pack_injective (state_bounds left).2 (state_bounds right).2 same
  exact ⟨low, Nat.succ.inj high⟩

/-- Kinds zero and one are ordinary and expression rows. Their mark is a bit.
    Kind two checks a dependency before its source is emitted. Kind three
    checks both final counts, including the independently supplied count d. -/
def Event (m k d s t e : Nat) : Prop :=
  m < 2 ∧ ((k < 2 ∧ d = s) ∨ (m = 1 ∧ k = 2 ∧ d < s ∧ s < t) ∨
    (m = 1 ∧ k = 3 ∧ d = e ∧ s = t))

def delta (m k : Nat) : Nat := if k < 2 then m else 0

def Legal (w m k d s t e : Nat) : Prop :=
  Ready s t e ∧ w = stateCode s e ∧ Event m k d s t e ∧
    s + delta m k ≤ t ∧ e + delta m k * k < 1073741824

theorem increment_bounds {m k : Nat} (bit : m < 2) :
    delta m k * k ≤ delta m k ∧ delta m k ≤ 1 := by
  unfold delta
  split
  · rename_i row
    exact ⟨Nat.le_trans (Nat.mul_le_mul_left m (Nat.le_of_lt_succ row))
      (Nat.le_of_eq (Nat.mul_one _)), Nat.le_of_lt_succ bit⟩
  · exact ⟨Nat.le_of_eq (Nat.zero_mul _), Nat.zero_le _⟩

/-- Monotone counters, never more expressions than rows, with a strict budget. -/
theorem one_step_invariant {w m k d s t e : Nat} (h : Legal w m k d s t e) :
    s ≤ s + delta m k ∧ e ≤ e + delta m k * k ∧
      Ready (s + delta m k) t (e + delta m k * k) := by
  obtain ⟨before, _, evt, space, cap⟩ := h
  exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, before.1, space, cap,
    Nat.add_le_add before.2.2.2 (increment_bounds evt.1).1⟩

/- Comparison and arithmetic on arbitrary input words -/

theorem same_by_comparison (x y : Nat) : (¬ x < y) ∧ (¬ y < x) ↔ x = y := by
  constructor
  · exact fun h => Nat.le_antisymm (Nat.le_of_not_gt h.2) (Nat.le_of_not_gt h.1)
  · rintro rfl
    exact ⟨Nat.lt_irrefl _, Nat.lt_irrefl _⟩

theorem isolated_tag (x j : Nat) : (j < x ∧ x < j.succ.succ) ↔ x = j.succ :=
  ⟨fun h => Nat.le_antisymm (Nat.le_of_lt_succ h.2) h.1,
   fun h => h.symm ▸ And.intro (Nat.lt_succ_self j) (Nat.lt_succ_self j.succ)⟩

theorem check_ready (s t e : Nat) :
    (t < 4294967296 ∧ ¬ t < s ∧ e < 1073741824 ∧ ¬ s < e) ↔ Ready s t e :=
  ⟨fun h => ⟨h.1, Nat.le_of_not_gt h.2.1, h.2.2.1, Nat.le_of_not_gt h.2.2.2⟩,
   fun h => ⟨h.1, Nat.not_lt_of_ge h.2.1, h.2.2.1, Nat.not_lt_of_ge h.2.2.2⟩⟩

theorem check_event (m k d s t e : Nat) :
    (m < 2 ∧ ((k < 2 ∧ (¬ d < s ∧ ¬ s < d)) ∨
      (0 < m ∧ (1 < k ∧ k < 3) ∧ d < s ∧ s < t) ∨
      (0 < m ∧ (2 < k ∧ k < 4) ∧ (¬ d < e ∧ ¬ e < d) ∧ (¬ s < t ∧ ¬ t < s)))) ↔
      Event m k d s t e := by
  constructor
  · rintro ⟨bit, action⟩
    refine ⟨bit, ?_⟩
    rcases action with ⟨row, eq⟩ | ⟨lo, tag, pair⟩ | ⟨lo, tag, count, last⟩
    · exact Or.inl ⟨row, (same_by_comparison _ _).mp eq⟩
    · exact Or.inr (Or.inl ⟨(isolated_tag m 0).mp ⟨lo, bit⟩, (isolated_tag k 1).mp tag, pair⟩)
    · exact Or.inr (Or.inr ⟨(isolated_tag m 0).mp ⟨lo, bit⟩, (isolated_tag k 2).mp tag,
        (same_by_comparison _ _).mp count, (same_by_comparison _ _).mp last⟩)
  · rintro ⟨bit, action⟩
    refine ⟨bit, ?_⟩
    rcases action with ⟨row, eq⟩ | ⟨lo, tag, pair⟩ | ⟨lo, tag, count, last⟩
    · exact Or.inl ⟨row, (same_by_comparison _ _).mpr eq⟩
    · exact Or.inr (Or.inl ⟨((isolated_tag m 0).mpr lo).1, (isolated_tag k 1).mpr tag, pair⟩)
    · exact Or.inr (Or.inr ⟨((isolated_tag m 0).mpr lo).1, (isolated_tag k 2).mpr tag,
        (same_by_comparison _ _).mpr count, (same_by_comparison _ _).mpr last⟩)

theorem exact_increment (m k : UInt64) :
    (if k < 2 then m else 0).toNat = delta m.toNat k.toNat := by
  unfold delta
  split
  · rename_i h
    exact (ite_eq_left (show k.toNat < 2 from h)).symm
  · rename_i h
    exact (ite_eq_right (show ¬ k.toNat < 2 from h)).symm

/-- All arithmetic before the final budget test is exact, even if the
    candidate row will be rejected for exceeding that budget. -/
theorem proposed_counts {s t e m k : UInt64}
    (antes : Ready s.toNat t.toNat e.toNat) (bit : m.toNat < 2) :
    let a := if k < 2 then m else 0
    (s + a).toNat = s.toNat + delta m.toNat k.toNat ∧
    (e + a * k).toNat = e.toNat + delta m.toNat k.toNat * k.toNat := by
  let a := if k < 2 then m else 0
  have ha : a.toNat = delta m.toNat k.toNat := exact_increment m k
  obtain ⟨p, q⟩ := increment_bounds (k := k.toNat) bit
  have u := Nat.le_trans p q
  have small : delta m.toNat k.toNat * k.toNat < 18446744073709551616 :=
    Nat.lt_of_le_of_lt u (by decide)
  have room : s.toNat + delta m.toNat k.toNat < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_lt (state_bounds antes).2) q) (by decide)
  have cap : e.toNat + delta m.toNat k.toNat * k.toNat < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_lt antes.2.2.1) u) (by decide)
  constructor
  · change (s.toNat + a.toNat) % (2 ^ 64) = _
    rw [ha]
    exact reduce_small room
  · change (e.toNat + (a.toNat * k.toNat) % (2 ^ 64)) % (2 ^ 64) = _
    rw [ha, reduce_small small]
    exact reduce_small cap

/- The exported scalar transition -/

/-- Single executable transition. A proposed pair of counters is checked
    against the incoming state before either counter can change. -/
def exportConeStepKernel (w m k d s t e : UInt64) : UInt64 :=
  if t < 4294967296 ∧ ¬ t < s ∧ e < 1073741824 ∧ ¬ s < e then
    let prior := 65536 * (65536 * (e + 1)) + s
    if (¬ w < prior ∧ ¬ prior < w) ∧ m < 2 ∧ ((k < 2 ∧ (¬ d < s ∧ ¬ s < d)) ∨
        (0 < m ∧ (1 < k ∧ k < 3) ∧ d < s ∧ s < t) ∨
        (0 < m ∧ (2 < k ∧ k < 4) ∧ (¬ d < e ∧ ¬ e < d) ∧ (¬ s < t ∧ ¬ t < s))) then
      let move := if k < 2 then m else 0
      let cursor := s + move
      let count := e + move * k
      if ¬ t < cursor ∧ count < 1073741824 then
        65536 * (65536 * (count + 1)) + cursor
      else 0
    else 0
  else 0

/-- Expansion of the immediate constants and the two pairs of radix digits. -/
theorem transition_equation (w m k d s t e : UInt64) :
    exportConeStepKernel w m k d s t e =
    let radix : UInt64 := 65536
    let tableLimit : UInt64 := 4294967296
    let arenaLimit : UInt64 := 1073741824
    if t < tableLimit ∧ ¬ t < s ∧ e < arenaLimit ∧ ¬ s < e then
      let prior := radix * (radix * (e + 1)) + s
      if (¬ w < prior ∧ ¬ prior < w) ∧ m < 2 ∧ ((k < 2 ∧ (¬ d < s ∧ ¬ s < d)) ∨
          (0 < m ∧ (1 < k ∧ k < 3) ∧ d < s ∧ s < t) ∨
          (0 < m ∧ (2 < k ∧ k < 4) ∧ (¬ d < e ∧ ¬ e < d) ∧ (¬ s < t ∧ ¬ t < s))) then
        let move := if k < 2 then m else 0
        let cursor := s + move
        let count := e + move * k
        if ¬ t < cursor ∧ count < arenaLimit then
          radix * (radix * (count + 1)) + cursor
        else 0
      else 0
    else 0 := rfl

/-- For unrestricted input words the exact integer answer is returned on
    precisely the specified domain. Every failing branch returns zero. -/
theorem exact_transition (w m k d s t e : UInt64) :
    let out := exportConeStepKernel w m k d s t e
    let ok := Legal w.toNat m.toNat k.toNat d.toNat s.toNat t.toNat e.toNat
    let a := delta m.toNat k.toNat
    (ok ∧ out.toNat = stateCode (s.toNat + a) (e.toNat + a * k.toNat)) ∨
      (¬ ok ∧ out = 0) := by
  dsimp only
  rw [transition_equation]
  dsimp only
  split
  · rename_i ready
    have old := (check_ready s.toNat t.toNat e.toNat).mp ready
    let p : UInt64 := 65536 * (65536 * (e + 1)) + s
    have prior : p.toNat = stateCode s.toNat e.toNat :=
      word_pair_exact (state_bounds old).1 (state_bounds old).2
    split
    · rename_i good
      have matchCode := ((same_by_comparison w.toNat p.toNat).mp good.1).trans prior
      have evt := (check_event m.toNat k.toNat d.toNat s.toNat t.toNat e.toNat).mp good.2
      let a := if k < 2 then m else 0
      obtain ⟨step, cost⟩ := proposed_counts (m := m) (k := k) old evt.1
      have budget : (¬ t < s + a ∧ e + a * k < 1073741824) ↔
          (s.toNat + delta m.toNat k.toNat ≤ t.toNat ∧
           e.toNat + delta m.toNat k.toNat * k.toNat < 1073741824) := by
        change (¬ t.toNat < (s + a).toNat ∧ (e + a * k).toNat < 1073741824) ↔ _
        unfold a
        rw [step, cost]
        exact ⟨fun h => ⟨Nat.le_of_not_gt h.1, h.2⟩, fun h => ⟨Nat.not_lt_of_ge h.1, h.2⟩⟩
      by_cases fits : ¬ t < s + a ∧ e + a * k < 1073741824
      · rw [ite_eq_left fits]
        have ok : Legal w.toNat m.toNat k.toNat d.toNat s.toNat t.toNat e.toNat :=
          ⟨old, matchCode, evt, budget.mp fits⟩
        have after := (one_step_invariant ok).2.2
        have ready' : Ready (s + a).toNat t.toNat (e + a * k).toNat := by
          unfold a
          rw [step, cost]
          exact after
        refine Or.inl ⟨ok, ?_⟩
        have eq := word_pair_exact (state_bounds ready').1 (state_bounds ready').2
        unfold a at eq
        rw [cost, step] at eq
        exact eq
      · rw [ite_eq_right fits]
        exact Or.inr ⟨fun h => fits (budget.mpr h.2.2.2), rfl⟩
    · rename_i bad
      refine Or.inr ⟨fun ok => bad ?_, rfl⟩
      exact ⟨(same_by_comparison w.toNat p.toNat).mpr (ok.2.1.trans prior.symm),
        (check_event m.toNat k.toNat d.toNat s.toNat t.toNat e.toNat).mpr ok.2.2.1⟩
  · rename_i bad
    exact Or.inr ⟨fun ok => bad ((check_ready s.toNat t.toNat e.toNat).mpr ok.1), rfl⟩

/-- Every legal step advances exactly the two counters, and every other
    step rejects. A positive code can never be confused with the error code. -/
theorem transition_iff (w m k d s t e : UInt64) :
    0 < (exportConeStepKernel w m k d s t e).toNat ↔
      Legal w.toNat m.toNat k.toNat d.toNat s.toNat t.toNat e.toNat := by
  rcases exact_transition w m k d s t e with ⟨ok, eq⟩ | ⟨bad, zero⟩
  · rw [eq]
    exact ⟨fun _ => ok, fun _ => (state_exact (one_step_invariant ok).2.2).1⟩
  · rw [zero]
    exact ⟨fun h => False.elim (Nat.lt_irrefl 0 h), fun h => False.elim (bad h)⟩

theorem error_is_absorbing (m k d s t e : UInt64) :
    exportConeStepKernel 0 m k d s t e = 0 := by
  rcases exact_transition 0 m k d s t e with ⟨ok, _⟩ | off
  · exact False.elim (Nat.ne_of_lt (state_exact ok.1).1 ok.2.1)
  · exact off.2

/- Full streams, continuations and terminal observations -/

/-- All five fields are supplied by the caller and checked on every event. -/
structure StepWord where
  mark : UInt64
  kind : UInt64
  target : UInt64
  cursor : UInt64
  used : UInt64

/-- The transition increments both natural counters, the second only for expressions. -/
def rows (x : StepWord) : Nat := delta x.mark.toNat x.kind.toNat

def expressions (x : StepWord) : Nat := rows x * x.kind.toNat

/-- This predicate has no packed state. It describes a legal action at the
    mathematical prefix counts s and e. -/
def Allowed (t s e : Nat) (x : StepWord) : Prop :=
  x.cursor.toNat = s ∧ x.used.toNat = e ∧
  Event x.mark.toNat x.kind.toNat x.target.toNat s t e ∧
  s + rows x ≤ t ∧ e + expressions x < 1073741824

/-- A trace relates starting counts to final counts over every event list. -/
def Trace (t : Nat) : List StepWord → Nat → Nat → Nat → Nat → Prop
  | [] => fun s e a b => s = a ∧ e = b
  | x :: tail => fun s e a b => Allowed t s e x ∧
      Trace t tail (s + rows x) (e + expressions x) a b

theorem action_iff {t s e w : Nat} (ok : Ready s t e) (input : w = stateCode s e)
    (x : StepWord) :
    Allowed t s e x ↔ Legal w x.mark.toNat x.kind.toNat x.target.toNat
      x.cursor.toNat t x.used.toNat := by
  constructor
  · rintro ⟨eqS, eqE, action, inside, budget⟩
    rw [eqS, eqE]
    exact ⟨ok, input, action, inside, budget⟩
  · rintro ⟨ready, matchesCode, action, inside, budget⟩
    obtain ⟨eqS, eqE⟩ := recover_counters ready ok (matchesCode.symm.trans input)
    subst s
    subst e
    exact ⟨rfl, rfl, action, inside, budget⟩

theorem preservation {t s e : Nat} {x : StepWord} (ok : Ready s t e) (step : Allowed t s e x) :
    Ready (s + rows x) t (e + expressions x) :=
  (one_step_invariant (show Legal (stateCode s e) x.mark.toNat x.kind.toNat x.target.toNat
    s t e from ⟨ok, rfl, step.2.2.1, step.2.2.2⟩)).2.2

/-- All prefixes preserve the order of the counters, the table bound and
    the strict arena bound. No termination or fixed length is assumed. -/
theorem trace_invariant {t s e a b : Nat} {xs : List StepWord}
    (ok : Ready s t e) (trace : Trace t xs s e a b) :
    s ≤ a ∧ e ≤ b ∧ Ready a t b := by
  induction xs generalizing s e with
  | nil => exact ⟨Nat.le_of_eq trace.1, Nat.le_of_eq trace.2, trace.1 ▸ trace.2 ▸ ok⟩
  | cons x tail ih =>
    obtain ⟨move, rest⟩ := trace
    obtain ⟨hs, he, finish⟩ := ih (preservation ok move) rest
    exact ⟨Nat.le_trans (Nat.le_add_right _ _) hs, Nat.le_trans (Nat.le_add_right _ _) he, finish⟩

/-- A specification fold. Each host supplies the traversal and calls only
    the scalar transition, so the list representation has no foreign ABI. -/
noncomputable def runSlicer (t w : UInt64) (xs : List StepWord) : UInt64 :=
  xs.foldl (fun u x => exportConeStepKernel u x.mark x.kind x.target x.cursor t x.used) w

theorem latched_forever (t : UInt64) (xs : List StepWord) : runSlicer t 0 xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change runSlicer t (exportConeStepKernel 0 x.mark x.kind x.target x.cursor t x.used) xs = 0
    rw [error_is_absorbing]
    exact ih

/-- The result at any time is also the starting word for any continuation. -/
theorem replay_append (t w : UInt64) (xs ys : List StepWord) :
    runSlicer t w (xs ++ ys) = runSlicer t (runSlicer t w xs) ys := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih => exact ih (exportConeStepKernel w x.mark x.kind x.target x.cursor t x.used)

/-- An integer reference transition for arbitrary (including malformed)
    input states. It compares counters over the naturals and never reduces modulo a word. -/
def naturalStep (t w : Nat) (x : StepWord) : Nat :=
  letI : Decidable (Legal w x.mark.toNat x.kind.toNat x.target.toNat
      x.cursor.toNat t x.used.toNat) := by
    unfold Legal Ready Event
    infer_instance
  if Legal w x.mark.toNat x.kind.toNat x.target.toNat x.cursor.toNat t x.used.toNat then
    stateCode (x.cursor.toNat + rows x) (x.used.toNat + expressions x)
  else 0

/-- All input words, all initial words and all prefix lengths, including zero.
    The input word on an empty prefix is returned unchanged. -/
theorem all_word_trajectories (t w : UInt64) (xs : List StepWord) :
    (runSlicer t w xs).toNat = xs.foldl (naturalStep t.toNat) w.toNat := by
  induction xs generalizing w with
  | nil => rfl
  | cons x tail ih =>
    let z := exportConeStepKernel w x.mark x.kind x.target x.cursor t x.used
    have exactStep : z.toNat = naturalStep t.toNat w.toNat x := by
      unfold naturalStep
      rcases exact_transition w x.mark x.kind x.target x.cursor t x.used with
        ⟨ok, eq⟩ | ⟨bad, zero⟩
      · rw [ite_eq_left ok]
        exact eq
      · rw [ite_eq_right bad]
        exact congrArg UInt64.toNat zero
    change (runSlicer t z tail).toNat = tail.foldl (naturalStep t.toNat) (naturalStep t.toNat w.toNat x)
    rw [ih, exactStep]

/-- On valid prefixes the claimed counters are unique. Neither a stale
    cursor nor a fresh budget can be substituted by the next record. -/
theorem prefix_transition {t w : UInt64} {s e : Nat} (ok : Ready s t.toNat e)
    (entry : w.toNat = stateCode s e) (x : StepWord) :
    let out := exportConeStepKernel w x.mark x.kind x.target x.cursor t x.used
    (Allowed t.toNat s e x ∧ out.toNat = stateCode (s + rows x) (e + expressions x)) ∨
      (¬ Allowed t.toNat s e x ∧ out = 0) := by
  rcases exact_transition w x.mark x.kind x.target x.cursor t x.used with
    ⟨legal, eq⟩ | ⟨bad, zero⟩
  · have step := (action_iff ok entry x).mpr legal
    rw [step.1, step.2.1] at eq
    exact Or.inl ⟨step, eq⟩
  · exact Or.inr ⟨fun h => bad ((action_iff ok entry x).mp h), zero⟩

theorem encode_trace {t w : UInt64} {s e a b : Nat} {xs : List StepWord}
    (ok : Ready s t.toNat e) (entry : w.toNat = stateCode s e)
    (trace : Trace t.toNat xs s e a b) :
    (runSlicer t w xs).toNat = stateCode a b := by
  induction xs generalizing s e w with
  | nil => exact trace.1 ▸ trace.2 ▸ entry
  | cons x tail ih =>
    obtain ⟨step, rest⟩ := trace
    rcases prefix_transition ok entry x with ⟨_, eq⟩ | ⟨bad, _⟩
    · exact ih (preservation ok step) eq rest
    · exact False.elim (bad step)

theorem decode_run {t w : UInt64} {s e : Nat} {xs : List StepWord}
    (ok : Ready s t.toNat e) (entry : w.toNat = stateCode s e)
    (live : 0 < (runSlicer t w xs).toNat) : ∃ a b, Trace t.toNat xs s e a b := by
  induction xs generalizing s e w with
  | nil => exact ⟨s, e, rfl, rfl⟩
  | cons x tail ih =>
    change 0 < (runSlicer t (exportConeStepKernel w x.mark x.kind x.target x.cursor t x.used)
      tail).toNat at live
    rcases prefix_transition ok entry x with ⟨step, eq⟩ | ⟨_, failed⟩
    · obtain ⟨a, b, suffix⟩ := ih (preservation ok step) eq live
      exact ⟨a, b, step, suffix⟩
    · rw [failed, latched_forever] at live
      exact False.elim (Nat.lt_irrefl 0 live)

/-- A live state at any prefix is necessary and sufficient for an intact
    trace. The forward and reverse directions use the same event data. -/
theorem live_iff_valid_trace {t w : UInt64} {s e : Nat}
    (ok : Ready s t.toNat e) (entry : w.toNat = stateCode s e) (xs : List StepWord) :
    0 < (runSlicer t w xs).toNat ↔ ∃ a b, Trace t.toNat xs s e a b := by
  refine ⟨decode_run ok entry, ?_⟩
  rintro ⟨a, b, trace⟩
  rw [encode_trace ok entry trace]
  exact (state_exact (trace_invariant ok trace).2.2).1

/-- Read both counters back at a specified time. A live result admits
    exactly one pair satisfying the natural invariants. -/
theorem counters_iff_trace {t w : UInt64} {s e a b : Nat}
    (ok : Ready s t.toNat e) (entry : w.toNat = stateCode s e)
    (bounds : Ready a t.toNat b) (xs : List StepWord) :
    (runSlicer t w xs).toNat = stateCode a b ↔ Trace t.toNat xs s e a b := by
  refine ⟨?_, encode_trace ok entry⟩
  intro eq
  have live := (state_exact bounds).1
  obtain ⟨i, j, trace⟩ := (live_iff_valid_trace ok entry xs).mp (eq.symm ▸ live)
  have same := (encode_trace ok entry trace).symm.trans eq
  obtain ⟨rfl, rfl⟩ := recover_counters (trace_invariant ok trace).2.2 bounds same
  exact trace

/-- An end event requires exactly the announced totals. It rules out a
    truncated but otherwise valid prefix. The empty stream is included. -/
theorem final_state_iff_complete (t f : UInt64) (xs : List StepWord) :
    0 < (runSlicer t 4294967296 (xs ++ [⟨1, 3, f, t, f⟩])).toNat ↔
      t.toNat < 4294967296 ∧ f.toNat < 1073741824 ∧
        Trace t.toNat xs 0 0 t.toNat f.toNat := by
  rw [replay_append]
  let w := runSlicer t 4294967296 xs
  change 0 < (exportConeStepKernel w 1 3 f t t f).toNat ↔ _
  refine Iff.trans (transition_iff w 1 3 f t t f) ?_
  have start : t.toNat < 4294967296 → Ready 0 t.toNat 0 :=
    fun size => ⟨size, Nat.zero_le _, by decide, Nat.le_refl _⟩
  constructor
  · intro pass
    have bounds := pass.1
    exact ⟨bounds.1, bounds.2.2.1,
      (counters_iff_trace (w := 4294967296) (start bounds.1) rfl bounds xs).mp pass.2.1⟩
  · rintro ⟨size, cap, trace⟩
    have ready := (trace_invariant (start size) trace).2.2
    have eq := encode_trace (w := 4294967296) (start size) rfl trace
    exact ⟨ready, eq, ⟨by decide, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩,
      Nat.le_refl _, cap⟩

/- From a graph to its sequence of row and reference events -/

theorem trace_split (t s e a b : Nat) (xs ys : List StepWord) :
    Trace t (xs ++ ys) s e a b ↔ ∃ i j, Trace t xs s e i j ∧ Trace t ys i j a b := by
  induction xs generalizing s e with
  | nil =>
    constructor
    · exact fun h => ⟨s, e, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨i, j, ⟨rfl, rfl⟩, h⟩
      exact h
  | cons x xs ih =>
    constructor
    · rintro ⟨first, suffix⟩
      obtain ⟨i, j, left, right⟩ := (ih _ _).mp suffix
      exact ⟨i, j, ⟨first, left⟩, right⟩
    · rintro ⟨i, j, ⟨first, left⟩, right⟩
      exact ⟨first, (ih _ _).mpr ⟨i, j, left, right⟩⟩

/-- The submask of expressions contributes one unit per retained expression. -/
def cost (s expr : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => if s i && expr i then (cost s expr i).succ else cost s expr i

theorem cost_is_rank (s expr : Nat → Bool) (n : Nat) :
    cost s expr n = rank1 (fun i => s i && expr i) n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [cost, rank1, ih]

theorem cost_growth (s expr : Nat → Bool) (i : Nat) : cost s expr i ≤ cost s expr (i + 1) := by
  rw [cost_is_rank, cost_is_rank]
  exact prefix_growth _ (Nat.le_succ i)

theorem read_small {x : Nat} (h : x < 4294967296) : (UInt64.ofNat x).toNat = x :=
  reduce_small (Nat.lt_trans h (by decide))

theorem read_rank (s : Nat → Bool) {u : Nat} (h : u < 4294967296) :
    (UInt64.ofNat (rank1 s u)).toNat = rank1 s u :=
  read_small (Nat.lt_of_le_of_lt (prefix_bound s u) h)

theorem read_cost (s expr : Nat → Bool) {u : Nat} (h : u < 4294967296) :
    (UInt64.ofNat (cost s expr u)).toNat = cost s expr u := by
  rw [cost_is_rank]
  exact read_rank _ h

/-- The host first checks all outgoing references of a kept record.
    Its row event then consumes the slot. A skipped record consumes neither counter. -/
def rowEvent (s expr : Nat → Bool) (u : Nat) : StepWord :=
  ⟨if s u then 1 else 0, if expr u then 1 else 0, UInt64.ofNat (rank1 s u),
    UInt64.ofNat (rank1 s u), UInt64.ofNat (cost s expr u)⟩

def linkEvent (s expr : Nat → Bool) (u v : Nat) : StepWord :=
  ⟨if s v then 1 else 0, 2, UInt64.ofNat (rank1 s v), UInt64.ofNat (rank1 s u),
    UInt64.ofNat (cost s expr u)⟩

def block (s expr : Nat → Bool) (u : Nat) (deps : List Nat) : List StepWord :=
  if s u then deps.map (linkEvent s expr u) ++ [rowEvent s expr u]
  else [rowEvent s expr u]

def events (s expr : Nat → Bool) (deps : Nat → List Nat) : Nat → List StepWord
  | 0 => []
  | u + 1 => events s expr deps u ++ block s expr u (deps u)

theorem row_growth (s expr : Nat → Bool) (u : Nat) :
    rank1 s u + rows (rowEvent s expr u) = rank1 s (u + 1) ∧
    cost s expr u + expressions (rowEvent s expr u) = cost s expr (u + 1) := by
  unfold expressions rows rowEvent
  rw [rank1, cost]
  cases s u <;> cases expr u <;> exact ⟨rfl, rfl⟩

theorem row_permitted {s expr : Nat → Bool} {u t : Nat}
    (width : u < 4294967296) (room : rank1 s (u + 1) ≤ t)
    (budget : cost s expr (u + 1) < 1073741824) :
    Allowed t (rank1 s u) (cost s expr u) (rowEvent s expr u) := by
  obtain ⟨hs, he⟩ := row_growth s expr u
  refine ⟨read_rank s width, read_cost s expr width, ?_,
    hs.symm ▸ room, he.symm ▸ budget⟩
  have bit : (if s u then (1 : UInt64) else 0).toNat < 2 := by
    cases s u <;> decide
  have tag : (if expr u then (1 : UInt64) else 0).toNat < 2 := by
    cases expr u <;> decide
  exact ⟨bit, Or.inl ⟨tag, read_rank s width⟩⟩

theorem link_permitted {s expr : Nat → Bool} {u v t : Nat}
    (width : u < 4294967296) (prior : v < u) (here : s u = true)
    (room : rank1 s (u + 1) ≤ t) (budget : cost s expr u < 1073741824) :
    Allowed t (rank1 s u) (cost s expr u) (linkEvent s expr u v) ↔ s v = true := by
  constructor
  · intro step
    rcases step.2.2.1.2 with ⟨bad, _⟩ | ⟨flag, _⟩ | ⟨_, bad, _⟩
    · exact False.elim (Nat.lt_irrefl 2 bad)
    · cases h : s v with
      | true => rfl
      | false =>
        change (if s v then (1 : UInt64) else 0).toNat = 1 at flag
        rw [ite_eq_right (fun k => Bool.noConfusion (h.symm.trans k))] at flag
        exact False.elim (Nat.zero_ne_one flag)
    · exact False.elim ((show (2 : Nat) ≠ 3 from by decide) bad)
  · intro selected
    have eq : (linkEvent s expr u v).mark.toNat = 1 := by
      change (if s v then (1 : UInt64) else 0).toNat = 1
      rw [ite_eq_left selected]
      rfl
    have gap := Nat.lt_of_lt_of_le (rank_strict here (Nat.lt_succ_self u)) room
    have lower : (linkEvent s expr u v).target.toNat < rank1 s u := by
      change (UInt64.ofNat (rank1 s v)).toNat < rank1 s u
      rw [read_rank s (Nat.lt_trans prior width)]
      exact rank_strict selected prior
    exact ⟨read_rank s width, read_cost s expr width,
      ⟨eq.symm ▸ Nat.lt_succ_self 1, Or.inr (Or.inl ⟨eq, rfl, lower, gap⟩)⟩,
      Nat.le_of_lt gap, budget⟩

/-- An arbitrary list of references leaves both counters fixed. It is
    accepted exactly when all its destinations are present. -/
theorem reference_list {s expr : Nat → Bool} {u t a b : Nat} {deps : List Nat}
    (width : u < 4294967296) (order : ∀ v, v ∈ deps → v < u) (here : s u = true)
    (room : rank1 s (u + 1) ≤ t) (budget : cost s expr u < 1073741824)
    (rest : List StepWord) :
    Trace t (deps.map (linkEvent s expr u) ++ rest) (rank1 s u) (cost s expr u) a b ↔
      (∀ v, v ∈ deps → s v = true) ∧ Trace t rest (rank1 s u) (cost s expr u) a b := by
  induction deps with
  | nil => exact ⟨fun h => ⟨fun _ h => (nomatch h), h⟩, fun h => h.2⟩
  | cons v tail ih =>
    have key := link_permitted width (order v (.head _)) here room budget
    have suffix := ih (fun i mem => order i (.tail _ mem))
    constructor
    · rintro ⟨step, valid⟩
      obtain ⟨all, exit⟩ := suffix.mp valid
      refine ⟨?_, exit⟩
      intro i member
      cases member with
      | head => exact key.mp step
      | tail _ mem => exact all i mem
    · rintro ⟨all, exit⟩
      exact ⟨key.mpr (all v (.head _)),
        suffix.mpr ⟨fun i mem => all i (.tail _ mem), exit⟩⟩

theorem checked_block {s expr : Nat → Bool} {u t a b : Nat} {deps : List Nat}
    (width : u < 4294967296) (order : ∀ v, v ∈ deps → v < u)
    (room : rank1 s (u + 1) ≤ t) (budget : cost s expr (u + 1) < 1073741824) :
    Trace t (block s expr u deps) (rank1 s u) (cost s expr u) a b ↔
      (s u = true → ∀ v, v ∈ deps → s v = true) ∧
        rank1 s (u + 1) = a ∧ cost s expr (u + 1) = b := by
  have row : Trace t [rowEvent s expr u] (rank1 s u) (cost s expr u) a b ↔
      rank1 s (u + 1) = a ∧ cost s expr (u + 1) = b := by
    obtain ⟨inc, sum⟩ := row_growth s expr u
    constructor
    · rintro ⟨_, h1, h2⟩
      exact ⟨inc.symm.trans h1, sum.symm.trans h2⟩
    · exact fun h => ⟨row_permitted width room budget, inc.trans h.1, sum.trans h.2⟩
  unfold block
  split
  · rename_i selected
    have cap : cost s expr u < 1073741824 :=
      Nat.lt_of_le_of_lt (cost_growth s expr u) budget
    refine Iff.trans (reference_list width order selected room cap _) ?_
    exact ⟨fun h => ⟨fun _ => h.1, row.mp h.2⟩,
           fun h => ⟨h.1 selected, row.mpr h.2⟩⟩
  · rename_i dropped
    exact ⟨fun h => ⟨fun bad => False.elim (dropped bad), row.mp h⟩, fun h => row.mpr h.2⟩

/-- All prerequisites of every kept source below n are kept. -/
def SelfContained (s : Nat → Bool) (deps : Nat → List Nat) (n : Nat) : Prop :=
  Closed (fun u v => u < n ∧ v ∈ deps u) (fun u => s u = true)

theorem extend_closed (s : Nat → Bool) (deps : Nat → List Nat) (u : Nat) :
    SelfContained s deps (u + 1) ↔
      SelfContained s deps u ∧ (s u = true → ∀ v, v ∈ deps u → s v = true) := by
  constructor
  · intro h
    exact ⟨fun _ _ dep => h ⟨Nat.le.step dep.1, dep.2⟩,
      fun here _ mem => h ⟨Nat.lt_succ_self u, mem⟩ here⟩
  · rintro ⟨before, last⟩ i v ⟨lt, mem⟩ here
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | prior
    · exact last here v mem
    · exact before ⟨prior, mem⟩ here

/-- This bridge relates a graph, its explicit streaming events and both
    prefix counts at every cut. It also recovers closure from the trace. -/
theorem graph_trace {s expr : Nat → Bool} {deps : Nat → List Nat} {n t : Nat}
    (order : ∀ u v, u < n → v ∈ deps u → v < u) (width : n < 4294967296)
    (room : rank1 s n ≤ t) (budget : cost s expr n < 1073741824) (a b : Nat) :
    Trace t (events s expr deps n) 0 0 a b ↔
      SelfContained s deps n ∧ rank1 s n = a ∧ cost s expr n = b := by
  induction n generalizing a b with
  | zero =>
    exact ⟨fun h => ⟨fun i _ dep => False.elim (Nat.not_lt_zero i dep.1), h⟩, fun h => h.2⟩
  | succ u ih =>
    have prev := ih (fun i j h => order i j (Nat.le.step h))
      (Nat.lt_trans (Nat.lt_succ_self u) width)
      (Nat.le_trans (prefix_growth s (Nat.le_succ u)) room)
      (Nat.lt_of_le_of_lt (cost_growth s expr u) budget)
    have current := checked_block (a := a) (b := b) (Nat.lt_trans (Nat.lt_succ_self u) width)
      (fun v => order u v (Nat.lt_succ_self u)) room budget
    rw [events]
    refine Iff.trans (trace_split _ _ _ _ _ _ _) ?_
    constructor
    · rintro ⟨i, j, left, right⟩
      obtain ⟨closed, rfl, rfl⟩ := (prev i j).mp left
      obtain ⟨links, out⟩ := current.mp right
      exact ⟨(extend_closed s deps u).mpr ⟨closed, links⟩, out⟩
    · rintro ⟨closed, out⟩
      obtain ⟨first, last⟩ := (extend_closed s deps u).mp closed
      exact ⟨rank1 s u, cost s expr u, (prev _ _).mpr ⟨first, rfl, rfl⟩,
        current.mpr ⟨last, out⟩⟩

/-- Complete graph-to-word equivalence. No closure, count or capacity test
    is assumed to have succeeded. Each declaration group is an atomic vertex.
    The graph must list every prerequisite in the same order used for replay. -/
theorem export_accepted_iff (s expr : Nat → Bool) (deps : Nat → List Nat) (n : Nat)
    (order : ∀ u v, u < n → v ∈ deps u → v < u) (width : n < 4294967296) :
    let t := UInt64.ofNat (rank1 s n)
    let f := UInt64.ofNat (cost s expr n)
    0 < (runSlicer t 4294967296 (events s expr deps n ++ [⟨1, 3, f, t, f⟩])).toNat ↔
      SelfContained s deps n ∧ cost s expr n < 1073741824 := by
  dsimp only
  refine Iff.trans (final_state_iff_complete _ _ _) ?_
  have count : (UInt64.ofNat (cost s expr n)).toNat = cost s expr n :=
    read_cost s expr width
  rw [read_rank s width, count]
  constructor
  · rintro ⟨_, cap, trace⟩
    exact ⟨((graph_trace order width (Nat.le_refl _) cap _ _).mp trace).1, cap⟩
  · rintro ⟨closed, cap⟩
    exact ⟨Nat.lt_of_le_of_lt (prefix_bound s n) width, cap,
      (graph_trace order width (Nat.le_refl _) cap _ _).mpr ⟨closed, rfl, rfl⟩⟩

/-- Acceptance of the event stream is distinct from the logic check performed
    on declarations by the consuming kernel. -/
def StreamOK (s expr : Nat → Bool) (deps : Nat → List Nat) (n : Nat) : Prop :=
  let t := UInt64.ofNat (rank1 s n)
  let f := UInt64.ofNat (cost s expr n)
  0 < (runSlicer t 4294967296 (events s expr deps n ++ [⟨1, 3, f, t, f⟩])).toNat

/-- A successful stream has resolvable, strictly ordered addresses. -/
theorem accepted_reference {s expr : Nat → Bool} {deps : Nat → List Nat} {n u v : Nat}
    (order : ∀ i j, i < n → j ∈ deps i → j < i) (width : n < 4294967296)
    (ok : StreamOK s expr deps n) (inside : u < n) (here : s u = true)
    (dep : v ∈ deps u) (origin : Nat) :
    address s origin v = some (origin + rank1 s v) ∧ origin ≤ origin + rank1 s v ∧
      origin + rank1 s v < origin + rank1 s u ∧ origin + rank1 s u < origin + rank1 s n := by
  have closed := ((export_accepted_iff s expr deps n order width).mp ok).1
  obtain ⟨there, bounds⟩ := ordered_reference (edge := fun i j => i < n ∧ j ∈ deps i)
    (fun i j h => order i j h.1 h.2) closed inside here ⟨inside, dep⟩ origin
  exact ⟨ite_eq_left there, bounds⟩

/-- An arbitrary family of streams gives global coverage after a successful
    logic check of each part. The rule relating each such check to validity
    is explicit, so the stream test alone cannot establish a theorem. -/
theorem verified_stream_cover {L : Type} (n : Nat) (deps : Nat → List Nat)
    (s : L → Nat → Bool) (expr : Nat → Bool) (accepted : L → Prop) (valid : Nat → Prop)
    (order : ∀ u v, u < n → v ∈ deps u → v < u) (width : n < 4294967296)
    (cover : ∀ u, u < n → ∃ j, s j u = true)
    (streams : ∀ j, StreamOK (s j) expr deps n)
    (passes : ∀ j, accepted j)
    (localRule : ∀ j, Replayed (fun i => cost (s i) expr n) accepted j →
      ∀ u, u < n → s j u = true →
        (∀ v, v ∈ deps u → s j v = true ∧ valid v) → valid u) :
    ∀ u, u < n → valid u := by
  have sound := fun j => (export_accepted_iff (s j) expr deps n order width).mp (streams j)
  refine checked_cone_cover n (fun u v => u < n ∧ v ∈ deps u) (fun j u => s j u = true)
    (fun j => cost (s j) expr n) accepted valid (fun u v h => order u v h.1 h.2)
    cover (fun j => (sound j).1) (fun j => (sound j).2) passes ?_
  exact fun j pass u inside here prior =>
    localRule j pass u inside here (fun v mem => prior v ⟨inside, mem⟩)

/-- Different record sorts share the global topological order but have
    separate address spaces. The target lies before the current table cursor
    even when the source belongs to a different sort. -/
theorem typed_lookup {s expr : Nat → Bool} {deps : Nat → List Nat} {n u v : Nat}
    (order : ∀ i j, i < n → j ∈ deps i → j < i) (width : n < 4294967296)
    (ok : StreamOK s expr deps n) (inside : u < n) (here : s u = true) (dep : v ∈ deps u)
    (sort : Nat → Bool) (target : sort v = true) (origin : Nat) (base : origin ≤ 1) :
    let slots := fun i => s i && sort i
    address slots origin v = some (origin + rank1 slots v) ∧
      origin ≤ origin + rank1 slots v ∧ origin + rank1 slots v < origin + rank1 slots u ∧
      origin + rank1 slots u ≤ origin + rank1 slots n ∧ origin + rank1 slots v < 4294967296 := by
  let slots := fun i => s i && sort i
  have closed := ((export_accepted_iff s expr deps n order width).mp ok).1
  have keep : s v = true := closed ⟨inside, dep⟩ here
  have marked : slots v = true := by
    unfold slots
    rw [keep, target]
    rfl
  have lt := rank_strict marked (order u v inside dep)
  have size := Nat.le_trans (prefix_growth slots (Nat.le_of_lt inside)) (prefix_bound slots n)
  have small : origin + rank1 slots v ≤ n := by
    have le := Nat.add_le_add base (Nat.le_refl (rank1 slots v))
    rw [Nat.one_add] at le
    exact Nat.le_trans le (Nat.lt_of_lt_of_le lt size)
  exact ⟨ite_eq_left marked, Nat.le_add_right _ _, Nat.add_lt_add_left lt origin,
    Nat.add_le_add_left (prefix_growth slots (Nat.le_of_lt inside)) origin,
    Nat.lt_of_le_of_lt small width⟩

end ConeReplay
