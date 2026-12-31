set_option genInjectivity false
-- SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
-- SPDX-FileCopyrightText: 2026 Natsuki Yamaguchi
-- "Copull" | Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs
-- No patent license. The wire order is fixed by the two Hamiltonians.
universe u v

namespace SpinNetwork

structure Edge where
  a : Nat
  b : Nat

noncomputable def every {A : Type u} (p : A → Prop) : List A → Prop
  | [] => True
  | h :: t => p h ∧ every p t

noncomputable def audit {A : Type u} (p : A → Bool) : List A → Bool
  | [] => true
  | h :: t => p h && audit p t

theorem separate {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by
  cases x <;> cases y <;> first | exact ⟨rfl,rfl⟩ | exact False.elim (Bool.noConfusion h)

theorem audited {A : Type u} (p : A → Bool) (xs : List A) (h : audit p xs = true) :
    every (fun x => p x = true) xs := by
  induction xs with
  | nil => exact True.intro
  | cons a xs ih =>
    have e := separate (x := p a) (y := audit p xs) h
    exact ⟨e.1, ih e.2⟩

end SpinNetwork

namespace SpinNetwork
namespace Capacity

-- Count parity slots, with all questions up to and including one 372-term sweep.
noncomputable def cap {A : Type u} [LT A] [DecidableLT A] (b x : A) :=
  if x < b then x else b

theorem test {A : Type u} [LT A] [DecidableLT A] [LE A]
    (step : ∀ {i j : A}, i < j → i ≤ j) (other : ∀ {i j : A}, ¬ i < j → j ≤ i)
    (chain : ∀ {i j k : A}, i ≤ j → j ≤ k → i ≤ k)
    (a b x : A) : a ≤ cap b x ↔ a ≤ b ∧ a ≤ x := by
  unfold cap
  split
  next h => exact ⟨fun e => ⟨chain e (step h),e⟩,fun e => e.2⟩
  next h => exact ⟨fun e => ⟨e,chain e (other h)⟩,fun e => e.1⟩

noncomputable def slots (x : Nat) := cap 372 x

theorem cut (a x : Nat) : a ≤ slots x ↔ a ≤ 372 ∧ a ≤ x :=
  test Nat.le_of_lt Nat.le_of_not_gt Nat.le_trans a 372 x

theorem clipped {x : Nat} (h : 372 ≤ x) : slots x = 372 :=
  ite_eq_right (Nat.not_lt_of_ge h)

theorem M2 (x y : Nat) : slots (slots x + y) = slots (x + y) := by
  by_cases h : x < 372
  · unfold slots cap
    rw [ite_eq_left h]
  · have hi := Nat.le_of_not_gt h
    rw [clipped hi, clipped (Nat.le_add_right 372 y),
      clipped (Nat.le_trans hi (Nat.le_add_right x y))]

noncomputable def run {A : Type u} (f : A → A → A) (z : A) (u : Nat → A) : Nat → A :=
  Nat.rec z (fun i a => f a (u i))

noncomputable def advance (a r : Nat) := slots (a + r)

noncomputable def covered (z : Nat) (u : Nat → Nat) := run advance (slots z) u

theorem M3 (z : Nat) (u : Nat → Nat) (t : Nat) :
    covered z u t = slots (run Nat.add z u t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change slots (covered z u t + u t) = slots (run Nat.add z u t + u t)
    rw [ih,M2]

theorem M4 (z : Nat) (u : Nat → Nat) (t : Nat) : covered z u t ≤ 372 := by
  rw [M3]
  exact ((cut _ _).mp (Nat.le_refl _)).1

-- The only executable kernel. Its accumulator is seeded with a clipped input.
def kernel (a r : UInt64) : UInt64 :=
  if a < 373 then
    if r < 372 then
      let s := a + r
      if s < 372 then s else 372
    else 372
  else 372

theorem M5 (a r : UInt64) :
    kernel a r = (if a < 373 then (if r < 372 then cap 372 (a+r) else 372) else 372) := rfl

theorem liftSmall {i : Nat} (h : i < 2^64) : i % 2^64 = i := by
  cases i with
  | zero => rfl
  | succ i =>
    change (if 2^64 ≤ i+1 then Nat.modCore (i+1) (2^64) else i+1) = _
    split
    next e => exact False.elim (Nat.not_le_of_gt h e)
    next => rfl

theorem readCap (a : UInt64) : (cap 372 a).toNat = slots a.toNat := by
  unfold slots cap
  split
  next h => rw [ite_eq_left (show a.toNat < 372 from h)]
  next h => rw [ite_eq_right (show ¬ a.toNat < 372 from h)]; rfl

theorem exactStep (a r : UInt64) (bound : a.toNat ≤ 372) :
    (kernel a r).toNat = advance a.toNat r.toNat := by
  rw [M5,ite_eq_left (show a < 373 from Nat.lt_succ_of_le bound)]
  split
  next h =>
    have e : a.toNat + r.toNat < 2^64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add bound (Nat.le_of_lt (show r.toNat < 372 from h))) (by decide)
    rw [readCap, UInt64.toNat_add, liftSmall e]
    rfl
  next h =>
    exact (clipped (Nat.le_trans (Nat.le_of_not_gt (show ¬ r.toNat < 372 from h))
      (Nat.le_add_left r.toNat a.toNat))).symm

-- An arbitrary previous word is safe as well, even when both inputs are maximal.
theorem single (a r : UInt64) : (kernel a r).toNat = slots (a.toNat + r.toNat) := by
  by_cases e : a < 373
  · exact exactStep a r (Nat.le_of_lt_succ (show a.toNat < 373 from e))
  · have hi : 373 ≤ a.toNat := Nat.le_of_not_gt (show ¬ a.toNat < 373 from e)
    rw [M5,ite_eq_right e,clipped (Nat.le_trans (Nat.le_of_lt hi) (Nat.le_add_right _ _))]
    rfl

theorem M6 (z : UInt64) (u : Nat → UInt64) (t : Nat) :
    (run kernel (kernel 0 z) u t).toNat = covered z.toNat (fun i => (u i).toNat) t := by
  induction t with
  | zero =>
    change (kernel 0 z).toNat = slots z.toNat
    rw [single,show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add]
  | succ t ih =>
    change (kernel (run kernel (kernel 0 z) u t) (u t)).toNat =
      advance (covered z.toNat (fun i => (u i).toNat) t) (u t).toNat
    have e : (run kernel (kernel 0 z) u t).toNat ≤ 372 := by
      rw [ih]
      exact M4 _ _ _
    rw [exactStep _ _ e, ih]

-- The demand is read after the stream. Capacity is necessary for any independent layout.
theorem M7 (z : UInt64) (u : Nat → UInt64) (t d : Nat) (limit : d ≤ 372) :
    d ≤ (run kernel (kernel 0 z) u t).toNat ↔
      d ≤ run Nat.add z.toNat (fun i => (u i).toNat) t := by
  rw [M6,M3]
  exact ⟨fun h => ((cut _ _).mp h).2,fun h => (cut _ _).mpr ⟨limit,h⟩⟩

end Capacity
end SpinNetwork

namespace SpinNetwork

theorem transport {A : Type u} {p q : A → Prop} (xs : List A) (law : ∀ a, p a → q a)
    (h : every p xs) : every q xs := by
  induction xs with
  | nil => exact True.intro
  | cons a xs ih => exact ⟨law a h.1, ih h.2⟩

theorem atEdge {A : Type u} {p : A → Prop} {xs : List A} {a : A}
    (h : every p xs) (i : a ∈ xs) : p a := by
  induction i with
  | head => exact h.1
  | tail _ _ ih => exact ih h.2

-- Only the scalar identities actually used by the two-channel calculation.
class Scalars (R : Type u) [Zero R] [Add R] [Sub R] [Mul R] : Prop where
  commute (p q : R) : p*q = q*p
  disappear (x : R) : x*0 = 0
  neutral (x : R) : x+0 = x
  initial (x : R) : 0+x = x
  cancel (x : R) : x-x = 0
  distribute (p q x : R) : (p-q)*x = p*x-q*x

namespace Exchange

structure Matrix (R : Type u) where
  a : R
  b : R
  c : R
  d : R

variable {R : Type u} [Zero R] [Add R] [Sub R] [Mul R]

noncomputable def times (x y : Matrix R) : Matrix R :=
  ⟨x.a*y.a+x.b*y.c, x.a*y.b+x.b*y.d, x.c*y.a+x.d*y.c, x.c*y.b+x.d*y.d⟩

noncomputable def bracket (x y : Matrix R) : Matrix R :=
  let v := times x y
  let w := times y x
  ⟨v.a-w.a, v.b-w.b, v.c-w.c, v.d-w.d⟩

noncomputable def diagonal (p q : R) : Matrix R := ⟨p,0,0,q⟩
noncomputable def odd (p q : R) : Matrix R := ⟨0,p,q,0⟩

variable [Scalars R]
open Scalars

theorem erase (p : R) : 0*p = 0 := (commute 0 p).trans (disappear p)

-- The two off-diagonal entries alone respond to a gap in the diagonal field.
theorem M1 (p q : R) (m : Matrix R) :
    bracket (diagonal p q) m = odd ((p-q)*m.b) ((q-p)*m.c) := by
  change Matrix.mk (p*m.a+0*m.c-(m.a*p+m.b*0)) (p*m.b+0*m.d-(m.a*0+m.b*q))
    (0*m.a+q*m.c-(m.c*p+m.d*0)) (0*m.b+q*m.d-(m.c*0+m.d*q)) = _
  rw [erase, erase, erase, erase, disappear, disappear, disappear, disappear,
    neutral,neutral,neutral,initial,initial,neutral,initial,initial,
    commute m.a p, commute m.b q, commute m.c p, commute m.d q, cancel, cancel,
    ← distribute, ← distribute]
  rfl

theorem common (p : R) (m : Matrix R) :
    bracket (diagonal p p) m = odd 0 0 := by
  rw [M1, cancel, erase, erase]

-- The equal-shift criterion on the one-particle sector. A nonzero
-- hopping is cancellable here, including when its sign is reversed.
theorem gap (p q : R) (m : Matrix R)
    (faithful : ∀ a b : R, (a-b)*m.b = 0 → a = b) :
    bracket (diagonal p q) m = odd 0 0 ↔ p = q := by
  constructor
  · intro h
    rw [M1] at h
    exact faithful p q (congrArg Matrix.b h)
  · intro h
    rw [h,common]

end Exchange

noncomputable def flat {V : Type u} (w : Nat → V) (e : Edge) : Prop := w e.a = w e.b

namespace Exchange
variable {R : Type u} [Zero R] [Add R] [Sub R] [Mul R] [Scalars R]

noncomputable def stationary (m : Edge → Matrix R) (w : Nat → R) (e : Edge) : Prop :=
  bracket (diagonal (w e.a) (w e.b)) (m e) = odd 0 0

theorem network (xs : List Edge) (w : Nat → R) (m : Edge → Matrix R)
    (faithful : ∀ e, ∀ a b : R, (a-b)*(m e).b = 0 → a = b) :
    every (stationary m w) xs ↔ every (flat w) xs :=
  ⟨transport xs (fun e => (gap _ _ _ (faithful e)).mp),
   transport xs (fun e => (gap _ _ _ (faithful e)).mpr)⟩
end Exchange
end SpinNetwork

namespace SpinNetwork.JordanWigner

-- An endpoint carries X or Y. Two strict interiors both carry Z.
-- At four distinct endpoints the only sign changes are these four tests.
noncomputable def hit (a b x : Nat) := if a < x then if x < b then 1 else 0 else 0

noncomputable def clashes (a b c d : Nat) :=
  (hit a b c + hit a b d) + (hit c d a + hit c d b)

theorem left {a b x : Nat} (h : x < a) : hit a b x = 0 :=
  ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt h))

theorem right {a b x : Nat} (h : b < x) : hit a b x = 0 := by
  unfold hit
  rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt h))]
  split <;> rfl

theorem interior {a b x : Nat} (lo : a < x) (hi : x < b) : hit a b x = 1 := by
  unfold hit
  rw [ite_eq_left lo, ite_eq_left hi]

theorem ordered {a b c d : Nat} (cd : c < d) (ac : a < c)
    (bc : b ≠ c) (bd : b ≠ d) :
    clashes a b c d = 0 ∨ clashes a b c d = 2 := by
  unfold clashes
  rw [left ac]
  cases Nat.lt_or_gt_of_ne bc with
  | inl h =>
    rw [right h,right (Nat.lt_trans h cd),left h]
    exact Or.inl rfl
  | inr h =>
    rw [interior ac h]
    cases Nat.lt_or_gt_of_ne bd with
    | inl k =>
      rw [right k,interior h k]
      exact Or.inr rfl
    | inr k =>
      rw [interior (Nat.lt_trans ac cd) k, right k]
      exact Or.inr rfl

theorem even {a b c d : Nat} (ab : a < b) (cd : c < d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    clashes a b c d = 0 ∨ clashes a b c d = 2 := by
  cases Nat.lt_or_gt_of_ne ac with
  | inl h => exact ordered cd h bc bd
  | inr h =>
    have e : clashes a b c d = clashes c d a b := Nat.add_comm _ _
    rw [e]
    exact ordered ab h (Ne.symm ad) (Ne.symm bd)

-- Tensor sign convention, independent of the endpoint axes or the length of the tails.
noncomputable def signs {A : Type u} [Neg A] (v : A) : Nat → A :=
  Nat.rec v (fun _ s => -s)

theorem commute {A : Type u} [Neg A] (undo : ∀ x : A, - -x = x)
    {a b c d : Nat} (ab : a < b) (cd : c < d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (v : A) :
    signs v (clashes a b c d) = v := by
  cases even ab cd ac ad bc bd with
  | inl h => rw [h]; rfl
  | inr h => rw [h]; exact undo v

end SpinNetwork.JordanWigner

namespace SpinNetwork

theorem choose {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> first | exact Or.inl rfl | exact Or.inr rfl | exact False.elim (Bool.noConfusion h)

noncomputable def through (p : Nat → Bool) : Nat → Bool :=
  Nat.rec true (fun j v => v && p j)

theorem atIndex {p : Nat → Bool} {n i : Nat} (h : through p n = true) (b : i < n) :
    p i = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero i b)
  | succ n ih =>
    have e := separate (x := through p n) (y := p n) h
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with
    | inl he => rw [he]; exact e.2
    | inr ht => exact ih e.1 ht

namespace Kagome

noncomputable def sites := 3 * 4 * 4
-- s = row + col is the first site of a cell. Only forward bonds are generated.
noncomputable def cell (row col : Nat) : List Edge :=
  let s := row + col
  [⟨s,s+1⟩,⟨s,s+2⟩,⟨s+1,s+2⟩] ++
    (if row < 36 then
      (if 0 < col then [⟨s+1,s+11⟩] else []) ++ [⟨s+1,s+12⟩]
    else []) ++ (if col < 9 then [⟨s+2,s+3⟩] else [])

noncomputable def edges : List Edge :=
  [0,12,24,36].flatMap (fun r => [0,3,6,9].flatMap (cell r))

noncomputable def serial (e : Edge) := 48 * e.a + e.b

noncomputable def increasing (n : Nat) : List Edge → Bool
  | [] => true
  | e :: es => Nat.ble n (serial e) && increasing (serial e + 1) es

noncomputable def count {A : Type u} (p : A → Bool) : List A → Nat :=
  List.rec 0 (fun a _ n => bif p a then n+1 else n)

noncomputable def degree (v : Nat) :=
  count (fun e => Nat.beq e.a v || Nat.beq e.b v) edges

noncomputable def span (e : Edge) := 2 * (e.b - e.a) + 1

noncomputable def histogram (n : Nat) :=
  (bif Nat.beq n 2 then sites else 0) + 4 * count (fun e => Nat.beq (span e) n) edges

noncomputable def valid (e : Edge) :=
  Nat.ble (e.a+1) e.b && Nat.ble (e.b+1) sites

structure Lattice : Prop where
  vertices : sites = 48
  bonds : edges.length = 81
  bounded : every (fun e => e.a < e.b ∧ e.b < sites) edges
  unique : increasing 0 edges = true
  maximum : ∀ i, i < sites → degree i ≤ 4
  attained : degree 4 = 4
  terms : sites + 4 * edges.length = 372
  onsite : histogram 2 = 48
  adjacent : histogram 3 = 176
  inside : histogram 5 = 64
  diagonal : histogram 21 = 36
  vertical : histogram 23 = 48
  localPart : sites + 4 * count (fun e => Nat.ble (span e) 5) edges = 288

theorem maxDegree (i : Nat) (h : i < sites) : degree i ≤ 4 := by
  apply Nat.le_of_ble_eq_true
  apply atIndex (p := fun v => Nat.ble (degree v) 4) (n := sites) (i := i) _ h
  exact Eq.refl true

theorem lattice : Lattice := by
  have limits : audit valid edges = true := Eq.refl true
  refine ⟨rfl,rfl,?_,rfl,maxDegree,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · apply transport edges _ (audited valid edges limits)
    intro e h
    unfold valid at h
    exact ⟨Nat.le_of_ble_eq_true (separate h).1,Nat.le_of_ble_eq_true (separate h).2⟩

end Kagome
end SpinNetwork

namespace SpinNetwork

-- Slot c of a vertex has at most one neighbour. A common reciprocal
-- slot on an edge is its colour. This convention forbids all collisions.
abbrev Slots := Nat → Nat → Nat

noncomputable def assigned (n : Nat) (f : Slots) (e : Edge) : Prop :=
  ∃ c, c < n ∧ f e.a c = e.b ∧ f e.b c = e.a

noncomputable def colourable (n : Nat) (es : List Edge) : Prop :=
  ∃ f, every (assigned n f) es

noncomputable def sees (f : Slots) (e : Edge) (c : Nat) :=
  Nat.beq (f e.a c) e.b && Nat.beq (f e.b c) e.a

noncomputable def painted (f : Slots) (e : Edge) :=
  (sees f e 0 || sees f e 1) || (sees f e 2 || sees f e 3)

theorem paint (f : Slots) (es : List Edge) (ok : audit (painted f) es = true) :
    colourable 4 es := by
  refine ⟨f,transport es ?_ (audited (painted f) es ok)⟩
  intro e h
  have build (c : Nat) (i : c < 4) (q : sees f e c = true) : assigned 4 f e := by
    unfold sees at q
    exact ⟨c,i,Nat.eq_of_beq_eq_true (separate q).1,Nat.eq_of_beq_eq_true (separate q).2⟩
  unfold painted at h
  cases choose h with
  | inl l => exact (choose l).elim (build 0 (by decide)) (build 1 (by decide))
  | inr r => exact (choose r).elim (build 2 (by decide)) (build 3 (by decide))

noncomputable def collision (a b c d : Nat) :=
  ((Nat.beq a b || Nat.beq a c) || Nat.beq a d) ||
  ((Nat.beq b c || Nat.beq b d) || Nat.beq c d)

theorem pigeon {a b c d : Nat} (ha : a < 3) (hb : b < 3) (hc : c < 3) (hd : d < 3) :
    collision a b c d = true := by
  have t : through (fun i => through (fun j => through
    (fun k => through (collision i j k) 3) 3) 3) 3 = true := Eq.refl true
  have u := atIndex t ha
  have v := atIndex u hb
  have w := atIndex v hc
  exact atIndex w hd

noncomputable def reaches (n : Nat) (g : Nat → Nat) (v : Nat) :=
  ∃ i, i < n ∧ g i = v

theorem fourSlots {n : Nat} (g : Nat → Nat) (a b c d : Nat)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (ea : reaches n g a) (eb : reaches n g b) (ec : reaches n g c) (ed : reaches n g d) :
    4 ≤ n := by
  obtain ⟨i,hi,fi⟩ := ea
  obtain ⟨j,hj,fj⟩ := eb
  obtain ⟨k,hk,fk⟩ := ec
  obtain ⟨l,hl,fl⟩ := ed
  have merge {u v x y : Nat} (f : g u = x) (q : g v = y) (ne : x ≠ y)
      (e : Nat.beq u v = true) : False :=
    ne (f.symm.trans ((congrArg g (Nat.eq_of_beq_eq_true e)).trans q))
  apply Nat.le_of_not_gt
  intro h
  have m : n ≤ 3 := Nat.le_of_lt_succ h
  have p := pigeon (Nat.lt_of_lt_of_le hi m) (Nat.lt_of_lt_of_le hj m)
    (Nat.lt_of_lt_of_le hk m) (Nat.lt_of_lt_of_le hl m)
  unfold collision at p
  cases choose p with
  | inl x =>
    cases choose x with
    | inl u => exact (choose u).elim (merge fi fj ab) (merge fi fk ac)
    | inr u => exact merge fi fl ad u
  | inr x =>
    cases choose x with
    | inl u => exact (choose u).elim (merge fj fk bc) (merge fj fl bd)
    | inr u => exact merge fk fl cd u

theorem endpoints {n : Nat} {f : Slots} {a b : Nat} (h : assigned n f ⟨a,b⟩) :
    reaches n (f a) b ∧ reaches n (f b) a := by
  obtain ⟨c,i,s,t⟩ := h
  exact ⟨⟨c,i,s⟩,⟨c,i,t⟩⟩

namespace Kagome
-- Four base-100 rows, least significant digit at site 0. Vacancies read 99.
noncomputable def book (c : Nat) :=
  if c = 0 then 459947434431404128373899343532334219273929252699222320213017181516131499101199070899990304009902
  else if c = 1 then 999934429944313940283637994522304132193826272425213323182920161714151213990910990607040599990001
  else if c = 2 then 994546344243399941369938334435223031282916249926993210192007152717049901992108091805061402031299
  else 464744459941429938399925993334313229302728163613992122101819072604122414092011061708031505010299

noncomputable def lookup (v c : Nat) := (book c / 100^v) % 100

theorem sharpColour (n : Nat) : colourable n edges ↔ 4 ≤ n := by
  constructor
  · rintro ⟨f,h⟩
    have e₁ : assigned n f ⟨3,4⟩ := atEdge h (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    have e₂ : assigned n f ⟨4,5⟩ := atEdge h (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    have e₃ : assigned n f ⟨4,14⟩ := atEdge h (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    have e₄ : assigned n f ⟨4,15⟩ := atEdge h (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    exact fourSlots (f 4) 3 5 14 15 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (endpoints e₁).2 (endpoints e₂).1 (endpoints e₃).1 (endpoints e₄).1
  · intro hn
    obtain ⟨f,h⟩ := paint lookup edges (Eq.refl true)
    refine ⟨f,transport edges ?_ h⟩
    intro e t
    obtain ⟨k,hk,p⟩ := t
    exact ⟨k,Nat.lt_of_lt_of_le hk hn,p⟩

end Kagome
end SpinNetwork

namespace SpinNetwork

noncomputable def someEdge (p : Edge → Bool) : List Edge → Bool :=
  List.rec false (fun e _ b => p e || b)

theorem found {p : Edge → Bool} {es : List Edge} (ok : someEdge p es = true) :
    ∃ e, e ∈ es ∧ p e = true := by
  induction es with
  | nil => exact False.elim (Bool.noConfusion ok)
  | cons a t ih =>
    cases choose (a := p a) (b := someEdge p t) ok with
    | inl h => exact ⟨a,.head _,h⟩
    | inr h =>
      obtain ⟨e,he,hp⟩ := ih h
      exact ⟨e,.tail _ he,hp⟩

namespace Kagome
-- Each site is a honeycomb edge joining one cell and one downward centre.
noncomputable def up (s : Nat) := s / 3

noncomputable def down (s : Nat) :=
  5 * (s / 12) + (s % 12) / 3 +
    (bif Nat.beq (s % 3) 1 then 5 else bif Nat.beq (s % 3) 2 then 1 else 0)

noncomputable def vertices := List.range sites

noncomputable def linked (a b : Nat) :=
  Nat.ble (a+1) b && (Nat.beq (up a) (up b) || Nat.beq (down a) (down b))

noncomputable def lineGraph : List Edge :=
  vertices.flatMap (fun a => (vertices.filter (linked a)).map (fun b => ⟨a,b⟩))

noncomputable def multiplicity (tag : Nat → Nat) (x : Nat) :=
  count (fun v => Nat.beq (tag v) x) vertices

noncomputable def centres (n : Nat) :=
  count (fun i => Nat.beq (multiplicity down i) n) (List.range 25)

structure Cover : Prop where
  incidence : edges = lineGraph
  distinct : every (fun e => (Nat.beq (up e.a) (up e.b) && Nat.beq (down e.a) (down e.b)) = false) edges
  full : ∀ i, i < 16 → multiplicity up i = 3
  triangles : centres 3 = 9
  boundary : centres 2 = 6
  leaves : centres 1 = 9

theorem incidence : edges = lineGraph := Eq.refl edges

theorem partition : Cover := by
  refine ⟨incidence,?_,?_,rfl,rfl,rfl⟩
  · let p (e : Edge) := Nat.beq (up e.a) (up e.b) && Nat.beq (down e.a) (down e.b)
    have h : audit (fun e => !(p e)) edges = true := Eq.refl true
    apply transport edges _ (audited _ _ h)
    intro e t
    change p e = false
    change (!(p e)) = true at t
    cases v : p e with
    | false => rfl
    | true => rw [v] at t; exact False.elim (Bool.noConfusion t)
  · intro i b
    have h : through (fun j => Nat.beq (multiplicity up j) 3) 16 = true := Eq.refl true
    have a := atIndex h b
    exact Nat.eq_of_beq_eq_true a

noncomputable def incoming (i : Nat) (e : Edge) :=
  Nat.ble e.a i && Nat.beq e.b (i+1)

theorem parent (i : Nat) (hi : i < 47) : ∃ v, v ≤ i ∧ Edge.mk v (i+1) ∈ edges := by
  have t : through (fun j => someEdge (incoming j) edges) 47 = true := Eq.refl true
  have a := atIndex t hi
  obtain ⟨⟨u,v⟩,he,h⟩ := found (p := incoming i) (es := edges) a
  unfold incoming at h
  have k : v = i+1 := Nat.eq_of_beq_eq_true (separate h).2
  exact ⟨u,Nat.le_of_ble_eq_true (separate h).1,k ▸ he⟩

theorem connected {V : Type u} (w : Nat → V) :
    every (flat w) edges ↔ ∀ i, i < sites → w i = w 0 := by
  constructor
  · intro law i
    have grow (n : Nat) : ∀ j, j ≤ n → j < sites → w j = w 0 := by
      induction n with
      | zero =>
        intro j b _
        rw [Nat.eq_zero_of_le_zero b]
      | succ n ih =>
        intro j b hj
        cases Nat.eq_or_lt_of_le b with
        | inr m => exact ih j (Nat.le_of_lt_succ m) hj
        | inl m =>
          subst j
          obtain ⟨v,hv,h⟩ := parent n (Nat.le_of_succ_le_succ hj)
          have a : w v = w (n+1) := atEdge (p := flat w) (a := ⟨v,n+1⟩) law h
          exact a.symm.trans (ih v hv (Nat.lt_trans (Nat.lt_succ_of_le hv) hj))
    exact grow i i (Nat.le_refl i)
  · intro h
    apply transport edges _ lattice.bounded
    intro e a
    exact (h e.a (Nat.lt_trans a.1 a.2)).trans (h e.b a.2).symm

end Kagome
end SpinNetwork

namespace SpinNetwork

theorem takeSome {A : Type u} {p : A → Bool} {xs : List A}
    (h : xs.any p = true) : ∃ a, a ∈ xs ∧ p a = true := by
  induction xs with
  | nil => exact False.elim (Bool.noConfusion h)
  | cons a t ih =>
    cases choose (a := p a) (b := t.any p) h with
    | inl he => exact ⟨a,.head _,he⟩
    | inr ht =>
      obtain ⟨b,hb,hp⟩ := ih ht
      exact ⟨b,.tail _ hb,hp⟩

namespace Nmr
open Kagome (count)

-- Neutral vertex 10 represents the absent second endpoint of a shift.
noncomputable def mirror (v : Nat) := (646775509105 / 12^v) % 12

noncomputable def opposite (e : Edge) : Edge :=
  let a := mirror e.a
  let b := mirror e.b
  if a < b then ⟨a,b⟩ else ⟨b,a⟩

noncomputable def same (e f : Edge) := Nat.beq e.a f.a && Nat.beq e.b f.b

theorem agree (e f : Edge) (h : same e f = true) : e = f := by
  cases e
  cases f
  unfold same at h
  have a := Nat.eq_of_beq_eq_true (separate h).1
  have b := Nat.eq_of_beq_eq_true (separate h).2
  dsimp only at a b
  rw [a,b]

structure Band where
  bond : Edge
  exchange : Bool
  negative : Bool
  weight : Nat

-- Integer nanounits in ascending absolute value. An exchange represents
-- three labelled terms XX, YY and ZZ with identical signed coefficient.
noncomputable def bands : List Band :=
  [⟨⟨2,7⟩,true,false,307375⟩,   ⟨⟨0,6⟩,true,false,545050⟩,
   ⟨⟨3,4⟩,true,false,1132700⟩,  ⟨⟨3,5⟩,true,false,1893475⟩,
   ⟨⟨0,3⟩,true,false,2514100⟩,  ⟨⟨0,2⟩,false,false,3511950⟩,
   ⟨⟨4,5⟩,true,true,3610100⟩,   ⟨⟨0,1⟩,true,true,3779300⟩,
   ⟨⟨2,5⟩,false,false,4607925⟩, ⟨⟨2,4⟩,false,false,6948625⟩,
   ⟨⟨0,7⟩,false,false,9503675⟩, ⟨⟨2,3⟩,false,false,12407675⟩,
   ⟨⟨0,10⟩,false,true,13963284⟩,⟨⟨5,10⟩,false,true,16151766⟩,
   ⟨⟨4,10⟩,false,true,17369482⟩,⟨⟨3,10⟩,false,false,47484533⟩]

noncomputable def orbit (b : Band) :=
  let e := b.bond
  let f := opposite e
  bif same e f then [e] else [e,f]

noncomputable def xy := (bands.filter Band.exchange).flatMap orbit
noncomputable def diagonal := bands.flatMap orbit

structure Term where
  edge : Edge
  axis : Nat
  negative : Bool
  weight : Nat

noncomputable def expand (b : Band) (e : Edge) : List Term :=
  (bif b.exchange then [0,1,2] else [2]).map (fun i => ⟨e,i,b.negative,b.weight⟩)

noncomputable def representatives := bands.flatMap (fun b => expand b b.bond)
noncomputable def terms := bands.flatMap (fun b => (orbit b).flatMap (expand b))

noncomputable def paired (a b : Term) :=
  ((same (opposite a.edge) b.edge && Nat.beq a.axis b.axis) &&
    Nat.beq a.negative.toNat b.negative.toNat) && Nat.beq a.weight b.weight

noncomputable def increasing : Nat → List Band → Bool
  | _, [] => true
  | x, b :: t => Nat.ble (x+1) b.weight && increasing b.weight t

noncomputable def distinct : List Term → Bool
  | [] => true
  | a :: t =>
    (!(t.any (fun b => same a.edge b.edge && Nat.beq a.axis b.axis))) && distinct t

theorem bitEq {x y : Bool} (he : Nat.beq x.toNat y.toNat = true) : x = y := by
  cases x <;> cases y <;> first | rfl | exact False.elim (Bool.noConfusion he)

theorem signedPairs : every (fun a => ∃ b, b ∈ terms ∧ opposite a.edge = b.edge ∧
    a.axis = b.axis ∧ a.negative = b.negative ∧ a.weight = b.weight) terms := by
  have all : audit (fun a => terms.any (paired a)) terms = true := Eq.refl true
  apply transport terms _ (audited _ _ all)
  intro a h
  obtain ⟨b,hb,hp⟩ := takeSome (p := paired a) (xs := terms) h
  unfold paired at hp
  obtain ⟨t,wt⟩ := separate hp
  obtain ⟨u,neg⟩ := separate t
  exact ⟨b,hb,agree _ _ (separate u).1, Nat.eq_of_beq_eq_true (separate u).2,
         bitEq neg, Nat.eq_of_beq_eq_true wt⟩

structure Spectrum : Prop where
  action : ∀ i, i ≤ 10 → mirror (mirror i) = i
  invariant : every (fun a => ∃ b, b ∈ terms ∧ opposite a.edge = b.edge ∧
    a.axis = b.axis ∧ a.negative = b.negative ∧ a.weight = b.weight) terms
  classes : bands.length = 16
  disjoint : increasing 0 bands = true
  unique : distinct terms = true
  fixed : count (fun t => same t.edge (opposite t.edge)) terms = 6
  orbits : representatives.length = 30
  spinTerms : terms.length = 54
  shifts : count (fun e => Nat.beq e.b 10) diagonal = 8
  zAxis : diagonal.length = 30
  eachTransverse : xy.length = 12

theorem spectrum : Spectrum := by
  refine ⟨?_,signedPairs,rfl,rfl,Eq.refl true,rfl,rfl,rfl,rfl,rfl,rfl⟩
  intro i hi
  have t : through (fun j => Nat.beq (mirror (mirror j)) j) 11 = true := Eq.refl true
  have a := atIndex t (Nat.lt_succ_of_le hi)
  exact Nat.eq_of_beq_eq_true a

end Nmr
end SpinNetwork

namespace SpinNetwork
open Exchange

namespace Kagome
-- Each spin has the same connected spatial graph. There is no transport
-- between the spin sheets, so the two coefficients are independent.
theorem charges {R : Type u} [Zero R] [Add R] [Sub R] [Mul R] [Scalars R]
    (w : Bool → Nat → R) (m : Bool → Edge → Matrix R)
    (faithful : ∀ s e, ∀ a b : R, (a-b)*(m s e).b = 0 → a = b) :
    (∀ s, every (stationary (m s) (w s)) edges) ↔
      ∀ s i, i < sites → w s i = w s 0 := by
  have act (s : Bool) :=
    (network edges (w s) (m s) (faithful s)).trans (connected (w s))
  exact ⟨fun h s => (act s).mp (h s),fun h s => (act s).mpr (h s)⟩
end Kagome

namespace Nmr

-- Leaf order of a spanning forest. This is also a basis of the binary
-- parity forms of the transverse group.
noncomputable def forest : List Edge :=
  [⟨2,7⟩,⟨3,4⟩,⟨6,8⟩,⟨3,5⟩,⟨6,9⟩,⟨0,6⟩,⟨1,3⟩,⟨0,1⟩]

structure Uniform {V : Type u} (w : Nat → V) : Prop where
  protons : w 0 = w 1
  left : w 0 = w 3
  west : w 0 = w 4
  south : w 0 = w 5
  right : w 0 = w 6
  east : w 0 = w 8
  north : w 0 = w 9
  fluorines : w 2 = w 7

theorem span {V : Type u} (w : Nat → V) : every (flat w) forest ↔ Uniform w := by
  constructor
  · intro h
    obtain ⟨f,a,b,c,d,e,g,k,_⟩ := h
    have left := Eq.trans (show w 0 = w 1 from k) (show w 1 = w 3 from g)
    have right : w 0 = w 6 := e
    exact ⟨k,left,left.trans a,left.trans c,right,right.trans b,right.trans d,f⟩
  · intro h
    exact ⟨h.fluorines,h.left.symm.trans h.west,h.right.symm.trans h.east,
      h.left.symm.trans h.south,h.right.symm.trans h.north,h.right,
      h.protons.symm.trans h.left,h.protons,True.intro⟩

theorem components {V : Type u} (w : Nat → V) :
    every (flat w) xy ↔ Uniform w := by
  constructor
  · intro h
    obtain ⟨f,e,g,a,b,c,d,_,_,_,_,k,_⟩ := h
    exact (span w).mp ⟨f,a,b,c,d,e,g,k,True.intro⟩
  · intro h
    exact ⟨h.fluorines,h.right,h.protons.symm.trans h.left,h.left.symm.trans h.west,
      h.right.symm.trans h.east,h.left.symm.trans h.south,h.right.symm.trans h.north,
      h.left,h.protons.symm.trans h.right,h.west.symm.trans h.south,
      h.east.symm.trans h.north,h.protons,True.intro⟩

noncomputable def field {V : Type u} (h f : V) (i : Nat) :=
  bif (Nat.beq i 2 || Nat.beq i 7) then f else h

noncomputable def hydrogens := [0,1,3,4,5,6,8,9]
noncomputable def fluorines := [2,7]

theorem species {V : Type u} (h f : V) :
    every (flat (field h f)) xy ∧ hydrogens.length = 8 ∧ fluorines.length = 2 ∧
      every (fun i => field h f i = h) hydrogens ∧ every (fun i => field h f i = f) fluorines :=
  ⟨(components _).mpr ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, rfl,rfl,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩,⟨rfl,rfl,True.intro⟩⟩

theorem magnetization {R : Type u} [Zero R] [Add R] [Sub R] [Mul R] [Scalars R]
    (w : Nat → R) (m : Edge → Matrix R)
    (faithful : ∀ e, ∀ a b : R, (a-b)*(m e).b = 0 → a = b) :
    every (stationary m w) xy ↔ Uniform w :=
  (network xy w m faithful).trans (components w)

end Nmr
end SpinNetwork

namespace SpinNetwork.Nmr

-- Even keys represent nonnegative coefficients, odd keys negatives.
-- A shift outside the finite spectrum can be assigned any unused key.
noncomputable def shifts := (terms.filter (fun t => Nat.beq t.edge.b 10)).map
  (fun t => 2 * t.weight + t.negative.toNat)

noncomputable def weight (h : Nat) : List Nat → Nat :=
  List.rec 0 (fun k _ n => (if h = k then 0 else 1) + n)

noncomputable def residual (h f : Nat) := weight h shifts + weight f [0,0]

theorem minimum (h f : Nat) :
    6 ≤ residual h f ∧ residual (2*16151766+1) 0 = 6 := by
  refine ⟨Nat.le_trans ?_ (Nat.le_add_right (weight h shifts) _),rfl⟩
  have data : shifts = [27926569,27926569,32303533,32303533,
    34738965,34738965,94969066,94969066] := rfl
  by_cases a : h = 27926569
  · rw [a]; decide
  by_cases b : h = 32303533
  · rw [b]; decide
  by_cases c : h = 34738965
  · rw [c]; decide
  by_cases d : h = 94969066
  · rw [d]; decide
  rw [data]
  dsimp only [weight]
  rw [ite_eq_right a,ite_eq_right b,ite_eq_right c,ite_eq_right d]
  decide

end SpinNetwork.Nmr

namespace SpinNetwork.Nmr

noncomputable def bag (i : Nat) : List Nat :=
  if i = 0 then [3,4,5] else if i = 1 then [0,1,3] else if i = 2 then [0,1,6]
  else if i = 3 then [6,8,9] else if i = 4 then [2,7] else []

noncomputable def present (i v : Nat) := (bag i).any (Nat.beq v)

noncomputable def holds (e : Edge) (i : Nat) :=
  Nat.ble (i+1) 5 && present i e.a && present i e.b

noncomputable def joins (e : Edge) :=
  ∃ i, i < 5 ∧ present i e.a = true ∧ present i e.b = true

noncomputable def beginAt (v : Nat) := (3342000411 / 10^v) % 10
noncomputable def endAt (v : Nat) := (3343001422 / 10^v) % 10

noncomputable def within (v i : Nat) :=
  Nat.ble (beginAt v) i && Nat.ble i (endAt v)

structure Path : Prop where
  size : ∀ i, i < 5 → (bag i).length ≤ 3
  intervals : ∀ v, v < 10 → beginAt v ≤ endAt v ∧ endAt v < 5 ∧
    ∀ i, i < 5 → present i v = within v i
  covered : every joins xy

theorem path : Path := by
  constructor
  · intro i b
    have h : through (fun j => Nat.ble (bag j).length 3) 5 = true := Eq.refl true
    have a := atIndex h b
    exact Nat.le_of_ble_eq_true a
  · intro v b
    have h : through (fun w => (Nat.ble (beginAt w) (endAt w) && Nat.ble (endAt w+1) 5)
      && through (fun i => Nat.beq (present i w).toNat (within w i).toNat) 5) 10 = true :=
      Eq.refl true
    have a := atIndex h b
    obtain ⟨le,t⟩ := separate a
    refine ⟨Nat.le_of_ble_eq_true (separate le).1,Nat.le_of_ble_eq_true (separate le).2,?_⟩
    intro i hi
    have r := atIndex t hi
    exact bitEq r
  · have h : audit (fun e => [0,1,2,3,4].any (holds e)) xy = true := Eq.refl true
    apply transport xy _ (audited _ _ h)
    intro e a
    obtain ⟨i,_,t⟩ := takeSome (p := holds e) (xs := [0,1,2,3,4]) a
    unfold holds at t
    obtain ⟨k,s⟩ := separate t
    exact ⟨i,Nat.le_of_ble_eq_true (separate k).1,(separate k).2,s⟩

-- In a tree the median of three nodes lies on all three connecting paths.
-- For connected vertex occurrences, membership at two ends implies membership there.
noncomputable def median {I : Type u} (t : I → List Nat) :=
  ∀ i j k, ∃ m, ∀ v : Nat, ((v ∈ t i ∧ v ∈ t j) ∨ (v ∈ t j ∧ v ∈ t k) ∨
    (v ∈ t k ∧ v ∈ t i)) → v ∈ t m

theorem pop {v h : Nat} {xs : List Nat} (p : v ∈ h :: xs) : v = h ∨ v ∈ xs := by
  cases p with
  | head => exact Or.inl rfl
  | tail _ q => exact Or.inr q

theorem twoPlaces {a b : Nat} (d : a ≠ b) (xs : List Nat) (p : a ∈ xs) (q : b ∈ xs) :
    2 ≤ xs.length := by
  cases xs with
  | nil => cases p
  | cons h t =>
    cases t with
    | nil =>
      cases pop p with
      | inr e => cases e
      | inl e =>
        cases pop q with
        | inr f => cases f
        | inl f => exact False.elim (d (e.trans f.symm))
    | cons => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

theorem triangle (xs : List Nat) (p : 3 ∈ xs) (q : 4 ∈ xs) (r : 5 ∈ xs) :
    3 ≤ xs.length := by
  cases xs with
  | nil => cases p
  | cons h t =>
    cases pop p with
    | inl a =>
      subst h
      cases pop q with
      | inl e => exact False.elim ((by decide : (4 : Nat) ≠ 3) e)
      | inr b =>
        cases pop r with
        | inl e => exact False.elim ((by decide : (5 : Nat) ≠ 3) e)
        | inr c => exact Nat.succ_le_succ (twoPlaces (by decide : (4 : Nat) ≠ 5) t b c)
    | inr a =>
      cases pop q with
      | inr b => exact Nat.succ_le_succ (twoPlaces (by decide : (3 : Nat) ≠ 4) t a b)
      | inl b =>
        subst h
        cases pop r with
        | inl e => exact False.elim ((by decide : (5 : Nat) ≠ 4) e)
        | inr c => exact Nat.succ_le_succ (twoPlaces (by decide : (3 : Nat) ≠ 5) t a c)

theorem widthTwo {I : Type u} (t : I → List Nat)
    (connected : median t)
    (cover : every (fun e => ∃ i, e.a ∈ t i ∧ e.b ∈ t i) xy) :
    ∃ i, 3 ≤ (t i).length := by
  obtain ⟨_,_,_,a,_,b,_,_,_,c,_⟩ := cover
  obtain ⟨i,i₃,i₄⟩ := a
  obtain ⟨j,j₃,j₅⟩ := b
  obtain ⟨k,k₄,k₅⟩ := c
  obtain ⟨m,h⟩ := connected i j k
  exact ⟨m,triangle _ (h 3 (.inl ⟨i₃,j₃⟩)) (h 4 (.inr (.inr ⟨k₄,i₄⟩)))
    (h 5 (.inr (.inl ⟨j₅,k₅⟩)))⟩

end SpinNetwork.Nmr

namespace SpinNetwork.Nmr

noncomputable def lookup (v c : Nat) :=
  let word :=
    if c = 0 then 99060208990304070001 else if c = 1 then 8099901040500990603
    else if c = 2 then 99999900999901990306 else 6999909039905999999
  (word / 100^v) % 100

theorem sharpColour (n : Nat) : colourable n xy ↔ 4 ≤ n := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨_,_,a,b,_,c,_,d,_⟩ := h
    exact fourSlots (f 3) 0 1 4 5 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (endpoints (show assigned n f ⟨0,3⟩ from d)).2
      (endpoints (show assigned n f ⟨1,3⟩ from a)).2
      (endpoints (show assigned n f ⟨3,4⟩ from b)).1
      (endpoints (show assigned n f ⟨3,5⟩ from c)).1
  · intro hn
    obtain ⟨f,h⟩ := paint lookup xy (Eq.refl true)
    refine ⟨f,transport xy ?_ h⟩
    intro e t
    obtain ⟨k,hk,p⟩ := t
    exact ⟨k,Nat.lt_of_lt_of_le hk hn,p⟩
end SpinNetwork.Nmr

namespace SpinNetwork.Binary

abbrev Bits := Nat → Bool

noncomputable def plus (x y : Bits) : Bits := fun i => Bool.xor (x i) (y i)

structure Form where
  read : Bits → Bool
  linear : ∀ x y, read (plus x y) = Bool.xor (read x) (read y)

noncomputable def silent (b : List Form) (x : Bits) :=
  every (fun g => g.read x = false) b

noncomputable def detects (b l : List Form) := ∀ x, silent b x → silent l x

-- Each row admits a separating input on which every later row vanishes.
noncomputable def independent : List Form → Prop
  | [] => True
  | a :: l => (∃ x, a.read x = true ∧ silent l x) ∧ independent l

theorem swap (a b c d : Bool) :
    Bool.xor (Bool.xor a b) (Bool.xor c d) = Bool.xor (Bool.xor a c) (Bool.xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem distribute (a b c : Bool) :
    ((Bool.xor a b) && c) = Bool.xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

noncomputable def remove (pivot : Form) (w : Bits) (a : Form) : Form where
  read x := Bool.xor (a.read x) (pivot.read x && a.read w)
  linear x y := by
    rw [a.linear,pivot.linear,distribute,swap]

theorem reduce {pivot : Form} {w x : Bits} {b : List Form}
    (h : silent (b.map (remove pivot w)) x) :
    (pivot.read x = false → silent b x) ∧ (pivot.read x = true → silent b (plus x w)) := by
  induction b with
  | nil => exact ⟨fun _ => True.intro,fun _ => True.intro⟩
  | cons a b ih =>
    have e : Bool.xor (a.read x) (pivot.read x && a.read w) = false := h.1
    have d := ih h.2
    constructor
    · intro p
      refine ⟨?_,d.1 p⟩
      change a.read x = false
      rw [p] at e
      cases k : a.read x with
      | false => rfl
      | true => rw [k] at e; exact False.elim (Bool.noConfusion e)
    · intro p
      refine ⟨?_,d.2 p⟩
      change a.read (plus x w) = false
      rw [a.linear]
      rw [p] at e
      exact e

theorem length {A B : Type u} (f : A → B) (xs : List A) : (xs.map f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a t ih => exact congrArg Nat.succ ih

-- Eliminate a pivot without choosing coordinates for the ambient space.
theorem eliminate (b : List Form) (w : Bits) (h : ¬ silent b w) :
    ∃ c : List Form, c.length+1 = b.length ∧ ∀ x, silent c x →
      silent b x ∨ silent b (plus x w) := by
  induction b with
  | nil => exact False.elim (h True.intro)
  | cons p t ih =>
    cases a : p.read w with
    | true =>
      refine ⟨t.map (remove p w),congrArg Nat.succ (length _ t),?_⟩
      intro x hx
      cases e : p.read x with
      | false => exact Or.inl ⟨e,(reduce hx).1 e⟩
      | true =>
        have f : p.read (plus x w) = false := by rw [p.linear,e,a]; rfl
        exact Or.inr ⟨f,(reduce hx).2 e⟩
    | false =>
      obtain ⟨c,k,d⟩ := ih (fun q => h ⟨a,q⟩)
      refine ⟨p :: c,congrArg Nat.succ k,?_⟩
      intro x hx
      cases d x hx.2 with
      | inl z => exact Or.inl ⟨hx.1,z⟩
      | inr z =>
        have e : p.read x = false := hx.1
        have f : p.read (plus x w) = false := by rw [p.linear,e,a]; rfl
        exact Or.inr ⟨f,z⟩

theorem cancel {l : List Form} {x w : Bits} (a : silent l (plus x w)) (h : silent l w) :
    silent l x := by
  induction l with
  | nil => exact True.intro
  | cons f t ih =>
    have e : f.read (plus x w) = false := a.1
    have k : f.read w = false := h.1
    refine ⟨?_,ih a.2 h.2⟩
    change f.read x = false
    rw [f.linear,k] at e
    cases t : f.read x with
    | false => rfl
    | true => rw [t] at e; exact False.elim (Bool.noConfusion e)

theorem bound {b l : List Form} (cover : detects b l) (free : independent l) :
    l.length ≤ b.length := by
  induction l generalizing b with
  | nil => exact Nat.zero_le _
  | cons e t ih =>
    obtain ⟨⟨w,ew,tw⟩,ft⟩ := free
    have hit : ¬ silent b w := by
      intro a
      have z : e.read w = false := (cover w a).1
      exact Bool.noConfusion (z.symm.trans ew)
    obtain ⟨c,k,d⟩ := eliminate b w hit
    have ct : detects c t := by
      intro x h
      cases d x h with
      | inl s => exact (cover x s).2
      | inr s => exact cancel (cover _ s).2 tw
    rw [← k]
    exact Nat.succ_le_succ (ih ct ft)

end SpinNetwork.Binary

namespace SpinNetwork.Binary

noncomputable def ground (x : Bits) (i : Nat) := bif Nat.beq i 10 then false else x i

theorem point (x y : Bits) (i : Nat) :
    ground (plus x y) i = Bool.xor (ground x i) (ground y i) := by
  unfold ground plus
  cases Nat.beq i 10 <;> rfl

noncomputable def wire (e : Edge) : Form where
  read x := Bool.xor (ground x e.a) (ground x e.b)
  linear x y := by rw [point,point,swap]

noncomputable def forms (a : List Edge) := a.map wire

theorem equal {x y : Bool} : Bool.xor x y = false ↔ x = y := by
  cases x <;> cases y <;> constructor <;> intro h <;> first | rfl | exact False.elim (Bool.noConfusion h)

theorem flatIff (a : List Edge) (x : Bits) :
    silent (forms a) x ↔ every (flat (ground x)) a := by
  induction a with
  | nil => exact ⟨fun _ => True.intro,fun _ => True.intro⟩
  | cons e t ih =>
    exact ⟨fun h => ⟨equal.mp h.1,ih.mp h.2⟩,fun h => ⟨equal.mpr h.1,ih.mpr h.2⟩⟩

noncomputable def subset (a b : List Edge) := every (fun e => e ∈ b) a

theorem included {a b : List Edge} (sub : subset a b) : detects (forms b) (forms a) := by
  intro x h
  have t := (flatIff b x).mp h
  exact (flatIff a x).mpr (transport a (fun _ e => atEdge t e) sub)

-- A pivot may be either endpoint. Leaf removal is a finite witness to independence.
noncomputable def isolate (e : Edge) (t : List Edge) (i : Nat) :=
  let x := Nat.beq i
  (wire e).read x && audit (fun f => !((wire f).read x)) t

noncomputable def peel : List Edge → Bool
  | [] => true
  | e :: t => (isolate e t e.a || isolate e t e.b) && peel t

theorem witness (e : Edge) (t : List Edge) (i : Nat) (ok : isolate e t i = true) :
    ∃ x, (wire e).read x = true ∧ silent (forms t) x := by
  unfold isolate at ok
  obtain ⟨act,h⟩ := separate ok
  refine ⟨Nat.beq i,act,(flatIff t _).mpr ?_⟩
  apply transport t _ (audited _ _ h)
  intro f a
  apply equal.mp
  change (wire f).read (Nat.beq i) = false
  change (!((wire f).read (Nat.beq i))) = true at a
  cases w : (wire f).read (Nat.beq i) with
  | false => rfl
  | true => rw [w] at a; exact False.elim (Bool.noConfusion a)

theorem free (a : List Edge) (ok : peel a = true) : independent (forms a) := by
  induction a with
  | nil => exact True.intro
  | cons e t ih =>
    change ((isolate e t e.a || isolate e t e.b) && peel t) = true at ok
    obtain ⟨z,k⟩ := separate ok
    exact ⟨(choose z).elim (witness e t e.a) (witness e t e.b),ih k⟩

structure Basis (a b : List Edge) : Prop where
  subsetRows : subset b a
  pivot : independent (forms b)
  spans : detects (forms b) (forms a)

theorem rank {a b l : List Edge} (base : Basis a b) (sub : subset l a)
    (layer : independent (forms l)) : l.length ≤ b.length := by
  have k := bound (b := forms b) (fun x hx => included sub x (base.spans x hx)) layer
  unfold forms at k
  rw [length,length] at k
  exact k

theorem listed (a b : List Edge)
    (ok : audit (fun e => b.any (Nmr.same e)) a = true) : subset a b := by
  apply transport a _ (audited _ _ ok)
  intro e h
  obtain ⟨f,hf,eq⟩ := takeSome (p := Nmr.same e) (xs := b) h
  rw [Nmr.agree e f eq]
  exact hf

end SpinNetwork.Binary

namespace SpinNetwork.Nmr
open Binary

noncomputable def tree : List Edge :=
  [⟨2,7⟩,⟨0,2⟩,⟨0,10⟩,⟨1,10⟩,⟨3,10⟩,⟨4,10⟩,⟨5,10⟩,⟨6,10⟩,⟨8,10⟩,⟨9,10⟩]

noncomputable def labels := [0,1,2,3,4,5,6,7,8,9,10]

theorem diagonalSpan {V : Type u} (w : Nat → V) (p : every (flat w) tree) :
    every (flat w) diagonal := by
  obtain ⟨f,g,a,b,c,d,e,k,m,n,_⟩ := p
  have two : w 2 = w 10 := (show w 0 = w 2 from g).symm.trans a
  have vertices : every (fun i => w i = w 10) labels :=
    ⟨a,b,two,c,d,e,k,(show w 2 = w 7 from f).symm.trans two,m,n,rfl,True.intro⟩
  have get (i : Nat) (h : labels.any (Nat.beq i) = true) : w i = w 10 := by
    obtain ⟨j,hj,eq⟩ := takeSome h
    rw [Nat.eq_of_beq_eq_true eq]
    exact atEdge (p := fun v => w v = w 10) vertices hj
  have checked : audit (fun t => labels.any (Nat.beq t.a) && labels.any (Nat.beq t.b)) diagonal =
      true := Eq.refl true
  apply transport diagonal _ (audited _ _ checked)
  intro t h
  exact (get t.a (separate h).1).trans (get t.b (separate h).2).symm

theorem transverse : Basis xy forest := by
  refine ⟨listed _ _ (Eq.refl true), free _ (Eq.refl true), ?_⟩
  intro x h
  exact (flatIff _ _).mpr ((components _).mpr ((span _).mp ((flatIff _ _).mp h)))

theorem longitudinal : Basis diagonal tree := by
  refine ⟨listed _ _ (Eq.refl true), free _ (Eq.refl true), ?_⟩
  intro x h
  exact (flatIff _ _).mpr (diagonalSpan _ ((flatIff _ _).mp h))

structure Rank (a : List Edge) (r : Nat) : Prop where
  attained : ∃ b, subset b a ∧ independent (forms b) ∧ b.length = r
  maximal : ∀ l, subset l a → independent (forms l) → l.length ≤ r

theorem rankOf {a b : List Edge} {r : Nat} (h : Basis a b) (e : b.length = r) : Rank a r := by
  subst r
  exact ⟨⟨b,h.subsetRows,h.pivot,rfl⟩,fun _ => Binary.rank h⟩

theorem ranks : Rank diagonal 10 ∧ Rank xy 8 :=
  ⟨rankOf longitudinal rfl, rankOf transverse rfl⟩

end SpinNetwork.Nmr

namespace SpinNetwork.Nmr
open Binary Capacity

noncomputable def countRows (l : Nat → List Edge) :=
  run Nat.add 0 (fun i => (l i).length)

noncomputable def traceRows (l : Nat → List Edge) :=
  run List.append [] l

structure Plan (a : List Edge) (l : Nat → List Edge) (t : Nat) : Prop where
  drawn : ∀ i, i < t → subset (l i) a
  legal : ∀ i, i < t → independent (forms (l i))
  present : subset a (traceRows l t)
  exactSize : countRows l t = a.length

-- A variable sequence of per-layer budgets is checked on the actual word machine.
theorem resource {a : List Edge} {l : Nat → List Edge} {t : Nat}
    (plan : Plan a l t) (u : Nat → UInt64) (short : a.length ≤ 372)
    (limit : ∀ i, i < t → (l i).length ≤ (u i).toNat) :
    a.length ≤ (run kernel (kernel 0 0) u t).toNat := by
  apply (M7 0 u t _ short).mpr
  rw [← plan.exactSize]
  have h (n : Nat) (k : n ≤ t) : countRows l n ≤ run Nat.add 0 (fun i => (u i).toNat) n := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      exact Nat.add_le_add (ih (Nat.le_of_lt k)) (limit n k)
  exact h t (Nat.le_refl t)

noncomputable def supply (r : UInt64) (t : Nat) :=
  (run kernel (kernel 0 0) (fun _ => r) t).toNat

theorem capacity {a : List Edge} {l : Nat → List Edge} {t : Nat}
    (r : UInt64) (h : Rank a r.toNat) (plan : Plan a l t) (short : a.length ≤ 372) :
    a.length ≤ supply r t :=
  resource plan (fun _ => r) short (fun i e => h.maximal _ (plan.drawn i e) (plan.legal i e))

theorem enough (r : UInt64) (t d : Nat) (small : d ≤ 372) :
    d ≤ supply r t ↔ d ≤ r.toNat * t := by
  have eq (s : Nat) : run Nat.add 0 (fun _ => r.toNat) s = r.toNat * s := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [Nat.mul_succ]
      exact congrArg (fun x => x + r.toNat) ih
  rw [← eq]
  exact M7 0 (fun _ => r) t d small

theorem threshold {a : List Edge} {l : Nat → List Edge} {t k : Nat}
    (r : UInt64) (h : Rank a r.toNat) (plan : Plan a l t) (short : a.length ≤ 372)
    (obstruction : r.toNat * k < a.length) : k+1 ≤ t := by
  have n := (enough r t a.length short).mp (capacity r h plan short)
  exact Nat.le_of_not_gt (fun b => Nat.not_le_of_gt obstruction
    (Nat.le_trans n (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ b))))

theorem lowerZ {l : Nat → List Edge} {t : Nat} (p : Plan diagonal l t) : 3 ≤ t :=
  threshold (k := 2) 10 ranks.1 p (by decide) (by decide)

theorem lowerX {l : Nat → List Edge} {t : Nat} (p : Plan xy l t) : 2 ≤ t :=
  threshold (k := 1) 8 ranks.2 p (by decide) (by decide)

end SpinNetwork.Nmr

namespace SpinNetwork.Nmr
open Binary

noncomputable def ready (a es : List Edge) :=
  audit (fun e => a.any (same e)) es && peel es

theorem construct (a : List Edge) (l : Nat → List Edge) (t : Nat)
    (layers : through (fun i => ready a (l i)) t = true)
    (together : audit (fun e => (traceRows l t).any (same e)) a = true)
    (size : countRows l t = a.length) : Plan a l t := by
  have act (i : Nat) (b : i < t) : ready a (l i) = true := atIndex layers b
  exact ⟨fun i b => listed _ _ (separate (act i b)).1,fun i b => free _ (separate (act i b)).2,
    listed _ _ together,size⟩

noncomputable def diagonalPlan (i : Nat) : List Edge :=
  if i = 0 then [⟨1,7⟩,⟨4,10⟩,⟨7,8⟩,⟨8,9⟩,⟨2,3⟩,⟨0,2⟩,⟨5,10⟩,⟨6,9⟩,⟨0,6⟩,⟨0,10⟩] else
  if i = 1 then [⟨0,1⟩,⟨7,9⟩,⟨3,4⟩,⟨6,7⟩,⟨1,6⟩,⟨1,2⟩,⟨2,5⟩,⟨3,5⟩,⟨3,10⟩,⟨8,10⟩] else
  if i = 2 then [⟨9,10⟩,⟨6,8⟩,⟨6,10⟩,⟨4,5⟩,⟨2,4⟩,⟨2,7⟩,⟨0,7⟩,⟨0,3⟩,⟨1,3⟩,⟨1,10⟩] else
  []

theorem longitudinalDepth : Plan diagonal diagonalPlan 3 ∧
    ∀ l t, Plan diagonal l t → 3 ≤ t :=
  ⟨construct _ _ _ (Eq.refl true) (Eq.refl true) rfl,fun _ _ => lowerZ⟩

noncomputable def xyPlan (i : Nat) : List Edge :=
  if i = 0 then [⟨2,7⟩,⟨8,9⟩,⟨6,9⟩,⟨3,4⟩,⟨0,3⟩,⟨0,6⟩] else
  if i = 1 then [⟨0,1⟩,⟨4,5⟩,⟨3,5⟩,⟨1,3⟩,⟨1,6⟩,⟨6,8⟩] else
  []

theorem transverseDepth : Plan xy xyPlan 2 ∧
    ∀ l t, Plan xy l t → 2 ≤ t :=
  ⟨construct _ _ _ (Eq.refl true) (Eq.refl true) rfl,fun _ _ => lowerX⟩

end SpinNetwork.Nmr

namespace SpinNetwork.Kagome
open Binary

-- Incidence rank. Deleting the column of site 10 fixes a Boolean gauge.
-- Every incidence row has even weight, so this deletion preserves dependence.
noncomputable def spine : List Edge :=
  [⟨9,11⟩,⟨4,14⟩,⟨7,17⟩,⟨10,20⟩,⟨21,23⟩,⟨16,26⟩,⟨19,29⟩,
   ⟨22,32⟩,⟨33,35⟩,⟨36,37⟩,⟨25,36⟩,⟨24,25⟩,⟨13,24⟩,⟨12,13⟩,
   ⟨1,12⟩,⟨0,1⟩,⟨0,2⟩,⟨2,3⟩,⟨28,38⟩,⟨39,40⟩,⟨28,39⟩,
   ⟨27,28⟩,⟨16,27⟩,⟨15,16⟩,⟨4,15⟩,⟨3,4⟩,⟨3,5⟩,⟨5,6⟩,
   ⟨31,41⟩,⟨42,43⟩,⟨31,42⟩,⟨30,31⟩,⟨19,30⟩,⟨18,19⟩,⟨7,18⟩,
   ⟨6,7⟩,⟨6,8⟩,⟨8,9⟩,⟨9,10⟩,⟨34,44⟩,⟨45,46⟩,⟨45,47⟩,
   ⟨34,45⟩,⟨33,34⟩,⟨22,33⟩,⟨21,22⟩,⟨10,21⟩]

theorem hereditary (i : Nat) (hi : i < 47) : ∃ v, v ≤ i ∧ Edge.mk v (i+1) ∈ spine := by
  have t : through (fun j => someEdge (incoming j) spine) 47 = true := Eq.refl true
  have a := atIndex t hi
  obtain ⟨⟨u,v⟩,he,h⟩ := found (p := incoming i) (es := spine) a
  unfold incoming at h
  have k : v = i+1 := Nat.eq_of_beq_eq_true (separate h).2
  exact ⟨u,Nat.le_of_ble_eq_true (separate h).1,k ▸ he⟩

theorem spatial : Basis edges spine := by
  refine ⟨listed _ _ (Eq.refl true), free _ (Eq.refl true), ?_⟩
  intro x h
  have f := (flatIff spine x).mp h
  apply (flatIff _ _).mpr
  apply (connected _).mpr
  let w := ground x
  have rise (i : Nat) : i < sites → w i = w 0 := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro e
      cases i with
      | zero => rfl
      | succ i =>
        obtain ⟨v,k,m⟩ := hereditary i (Nat.le_of_succ_le_succ e)
        have g : w v = w (i+1) := atEdge (p := flat w) (a := ⟨v,i+1⟩) f m
        have u := Nat.lt_succ_of_le k
        exact g.symm.trans (ih v u (Nat.lt_trans u e))
  exact rise

theorem siteRank : Nmr.Rank edges 47 := Nmr.rankOf spatial rfl

end SpinNetwork.Kagome

namespace SpinNetwork.Envelope

-- The common denominator has one extra power of the positive step count.
-- This permits a uniform recursion even for the empty coefficient row.
noncomputable def evaluate (r n : Nat) : List Nat → Nat :=
  List.rec 0 (fun k a y => n^(a.length+1) * k + r*y)

noncomputable def fits (a : List Nat) (r b n : Nat) :=
  0 < n ∧ evaluate r n a ≤ n^a.length * b

theorem group (x y z : Nat) : x*y*z = x*(y*z) := by
  induction z with
  | zero => rfl
  | succ z ih => rw [Nat.mul_succ,Nat.mul_succ y,Nat.mul_add,ih]

theorem switch (x y z : Nat) : x*(y*z) = y*(x*z) := by
  rw [← group,Nat.mul_comm x y,group]

theorem product (x y z u : Nat) : (x*y)*(z*u) = (x*z)*(y*u) := by
  rw [group, switch y z,← group]

theorem powers (x y k : Nat) : (x*y)^k = x^k*y^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ,ih,product,Nat.pow_succ,Nat.pow_succ]

theorem homogeneous (a : List Nat) (r n s : Nat) :
    evaluate (s*r) (s*n) a = s^a.length * evaluate r n a := by
  induction a with
  | nil => exact (Nat.mul_zero _).symm
  | cons k t ih =>
    change (s*n)^(t.length+1) * k + s*r*evaluate (s*r) (s*n) t =
      s^(t.length+1) * (n^(t.length+1)*k+r*evaluate r n t)
    rw [powers,ih,Nat.mul_add,group,product]
    rw [Nat.mul_comm s (s^t.length),← Nat.pow_succ]

theorem positive (a : List Nat) (n : Nat) {r s : Nat} (h : r ≤ s) :
    evaluate r n a ≤ evaluate s n a := by
  induction a with
  | nil => exact Nat.le_refl _
  | cons _ _ ih => exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul h ih)

theorem enlarge {a : List Nat} {r b n m : Nat} (h : fits a r b n) (le : n ≤ m) :
    fits a r b m := by
  have t := positive a (n*m) (Nat.mul_le_mul_right r le)
  rw [homogeneous,Nat.mul_comm n m,homogeneous] at t
  have e := Nat.le_trans t (Nat.mul_le_mul_left (m^a.length) h.2)
  rw [switch (m^a.length) (n^a.length)] at e
  exact ⟨Nat.lt_of_lt_of_le h.1 le, Nat.le_of_mul_le_mul_left e (Nat.pow_pos h.1)⟩

theorem sharp {a : List Nat} {r b k : Nat}
    (pass : evaluate r (k+1) a ≤ (k+1)^a.length * b)
    (miss : k^a.length*b < evaluate r k a) (n : Nat) :
    fits a r b n ↔ k+1 ≤ n := by
  constructor
  · intro test
    apply Nat.le_of_not_gt
    intro low
    exact Nat.not_le_of_gt miss (enlarge test (Nat.le_of_lt_succ low)).2
  · intro e
    exact enlarge ⟨Nat.zero_lt_succ _,pass⟩ e

end SpinNetwork.Envelope

namespace SpinNetwork.Envelope

structure Row where
  ticks : List Nat
  reference : Nat
  terms : Nat
  work : Nat

-- Fixed nonnegative coefficient rows in units of 10^(-18) at the reference
-- step count. The formula budget is 10^(-3). This excludes word errors.
noncomputable def allowed (a : Row) (n : Nat) :=
  a.work ≤ 120000000 ∧ a.terms ≤ 20000 ∧ n ≤ 1000000 ∧
  fits a.ticks a.reference 1000000000000000 n

noncomputable def threshold (a : Row) (k : Nat) :=
  ∀ n, allowed a n ↔ k ≤ n ∧ n ≤ 1000000

theorem certify (a : Row) (k : Nat)
    (work : a.work ≤ 120000000) (terms : a.terms ≤ 20000)
    (pass : evaluate a.reference (k+1) a.ticks ≤ (k+1)^a.ticks.length * 1000000000000000)
    (miss : k^a.ticks.length*1000000000000000 < evaluate a.reference k a.ticks) :
    threshold a (k+1) := by
  intro n
  have t := sharp pass miss n
  exact ⟨fun h => ⟨t.mp h.2.2.2,h.2.2.1⟩,fun h => ⟨work,terms,h.2,t.mpr h.1⟩⟩

noncomputable def six : Row :=
  ⟨[231483871,39307687,306920150,3637006347,850516263709042],893,3928,57648384⟩

noncomputable def five : Row :=
  ⟨[231179810,32045042,216036413,2213531101,848423820878205],893,3696,53448582⟩

noncomputable def four : Row :=
  ⟨[231078902,45992923,447979124,6651614413,816377670223051],893,3560,54439204⟩

-- The triangle row includes three six-site matrix checks before gate fees.
noncomputable def cells : Row :=
  ⟨[230082137,22460467,130861087,1158635604,720446843906861],893,2784,98436037⟩

theorem steps : threshold six 858 ∧ threshold five 858 ∧ threshold four 849 ∧ threshold cells 823 :=
  ⟨certify six 857 (by decide) (by decide) (by decide) (by decide),
   certify five 857 (by decide) (by decide) (by decide) (by decide),
   certify four 848 (by decide) (by decide) (by decide) (by decide),
   certify cells 822 (by decide) (by decide) (by decide) (by decide)⟩

theorem gateBudget (fast slow : Nat)
    (work : cells.work + (32*(fast+slow) + 8192*slow) ≤ 120000000) :
    slow ≤ 2622 := by
  apply Nat.le_of_not_gt
  intro h
  have e : 2623 ≤ fast+slow := Nat.le_trans h (Nat.le_add_left _ _)
  have k := Nat.le_trans (Nat.add_le_add (Nat.le_refl cells.work)
    (Nat.add_le_add (Nat.mul_le_mul_left 32 e) (Nat.mul_le_mul_left 8192 h))) work
  exact Nat.not_le_of_gt (by decide : 120000000 < cells.work+(32*2623+8192*2623)) k

end SpinNetwork.Envelope

namespace SpinNetwork.Price
open Envelope

-- D is a common refinement of the 10^(-18) grid. Errors are numerators
-- over scale * D, so individual errors need no premature rounding.
noncomputable def scale : Nat := 1000000000000000000
noncomputable def sq (x : Nat) := x*x

theorem distribute (x y z : Nat) : (x+y)*z = x*z+y*z := by
  rw [Nat.mul_comm,Nat.mul_add,Nat.mul_comm z x,Nat.mul_comm z y]

theorem pad (x y : Nat) : y ≤ x + (y-x) := by
  induction x generalizing y with
  | zero => rw [Nat.sub_zero,Nat.zero_add]; exact Nat.le_refl _
  | succ x ih =>
    cases y with
    | zero => exact Nat.zero_le _
    | succ y =>
      rw [Nat.succ_sub_succ_eq_sub,Nat.succ_add]
      exact Nat.succ_le_succ (ih y)

theorem split (x y : Nat) : sq (x*y) = sq x * sq y := product _ _ _ _

theorem root {x y : Nat} (h : sq x ≤ sq y) : x ≤ y := by
  apply Nat.le_of_not_gt
  intro u
  have p := Nat.mul_lt_mul_of_pos_right u (Nat.lt_of_le_of_lt (Nat.zero_le _) u)
  exact Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left y (Nat.le_of_lt u)) p) h

structure Line where
  rate : Nat
  origin : Nat
  gap : Nat

noncomputable def passes (l : Line) (t : Nat) :=
  Nat.ble (2^(t+2) * sq (l.origin - t*scale)) (sq (l.rate*scale))

structure Valid (l : Line) : Prop where
  short : through (passes l) 120 = true
  tall : l.origin ≤ 120*scale
  fixed : 22*l.origin ≤ l.rate * (7*l.gap)

-- Either a stabilizer ray moves, or the two relative phases lie on the
-- eighth-root grid. Only the resulting arithmetic alternatives are assumed.
noncomputable def test (g d t e : Nat) :=
  sq (scale*d) ≤ 2^(t+2) * sq e ∨ 7*g*d ≤ 22*e

theorem moved {p s d t e : Nat} (support : 2^(t+2)*sq s ≤ sq (p*scale))
    (leak : sq (scale*d) ≤ 2^(t+2) * sq e) : s*d ≤ p*e := by
  have u := Nat.mul_le_mul_right (sq s) leak
  rw [group,Nat.mul_comm (sq e),← group] at u
  have v := Nat.le_trans u (Nat.mul_le_mul_right (sq e) support)
  rw [← split,← split,group,group p scale e,Nat.mul_comm d s,switch p scale] at v
  exact Nat.le_of_mul_le_mul_left (root v) (by decide)

theorem sample {l : Line} (cert : Valid l) {d t e : Nat} (a : test l.gap d t e) :
    l.origin*d ≤ t*scale*d + l.rate*e := by
  cases a with
  | inl h =>
    by_cases small : t < 120
    · have line := Nat.le_of_ble_eq_true (atIndex (p := passes l) cert.short small)
      have fit := moved line h
      have c := Nat.mul_le_mul_right d (pad (t*scale) l.origin)
      rw [distribute] at c
      exact Nat.le_trans c (Nat.add_le_add (Nat.le_refl _) fit)
    · have k := Nat.le_trans cert.tall (Nat.mul_le_mul_right scale (Nat.le_of_not_gt small))
      exact Nat.le_trans (Nat.mul_le_mul_right d k) (Nat.le_add_right _ _)
  | inr h =>
    have u := Nat.mul_le_mul_right d cert.fixed
    rw [group,group l.rate (7*l.gap) d] at u
    have q := Nat.le_trans u (Nat.mul_le_mul_left l.rate h)
    rw [switch l.rate 22 e] at q
    exact Nat.le_trans (Nat.le_of_mul_le_mul_left q (by decide)) (Nat.le_add_left _ _)

end SpinNetwork.Price

namespace SpinNetwork.Price
open Envelope Capacity

noncomputable def total (f : Nat → Nat) := run Nat.add 0 f

theorem shuffle (a b c d : Nat) : (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [Nat.add_assoc,Nat.add_left_comm b c,← Nat.add_assoc]

theorem sumLine {l : Line} (cert : Valid l) (d : Nat) (t e : Nat → Nat) (n : Nat)
    (all : ∀ i, i < n → test l.gap d (t i) (e i)) :
    n*l.origin*d ≤ total t n*scale*d + l.rate*total e n := by
  induction n with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_mul]
    exact Nat.zero_le _
  | succ n ih =>
    have prev := ih (fun i a => all i (Nat.lt_succ_of_lt a))
    have step := sample cert (all n (Nat.lt_succ_self _))
    change (n+1)*l.origin*d ≤ (total t n+t n)*scale*d + l.rate*(total e n+e n)
    rw [Nat.succ_mul,distribute,distribute,distribute,Nat.mul_add,shuffle]
    exact Nat.add_le_add prev step

noncomputable def lower (gap n budget claim : Nat) :=
  ∀ d, 0 < d → ∀ t e : Nat → Nat, (∀ i, i < n → test gap d (t i) (e i)) →
    total e n ≤ budget*d → claim ≤ total t n

theorem dual {l : Line} (cert : Valid l) (n budget k : Nat)
    (margin : k*scale + l.rate*budget < n*l.origin) :
    lower l.gap n budget (k+1) := by
  intro d hd t e all bill
  have bound := sumLine cert d t e n all
  apply Nat.le_of_not_gt
  intro short
  have a := Nat.mul_le_mul_right d (Nat.mul_le_mul_right scale (Nat.le_of_lt_succ short))
  have b := Nat.mul_le_mul_left l.rate bill
  have miss := Nat.mul_lt_mul_of_pos_right margin hd
  rw [distribute, group l.rate budget d] at miss
  exact Nat.not_le_of_gt miss (Nat.le_trans bound (Nat.add_le_add a b))

-- One uniform per-object allowance: at 2^(-q) an escaping ray needs t+2 at least 2q.
theorem precision {d e t q g : Nat} (hd : 0 < d)
    (fine : 2^q*e ≤ scale*d) (away : 22*scale < 2^q*(7*g))
    (h : test g d t e) : q+q ≤ t+2 := by
  cases h with
  | inl v =>
    have le := Nat.le_trans (Nat.mul_self_le_mul_self fine) v
    change sq (2^q*e) ≤ 2^(t+2) * sq e at le
    rw [split] at le
    have pos : 0 < sq e := by
      cases e with
      | zero =>
        have z : 0 < scale*d := Nat.mul_pos (by decide) hd
        have m := Nat.mul_pos z z
        change sq (scale*d) ≤ 0 at v
        exact False.elim (Nat.not_le_of_gt m v)
      | succ e => exact Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have cmp := Nat.le_of_mul_le_mul_right le pos
    apply Nat.le_of_not_gt
    intro low
    have power : 2^(t+2+1) ≤ 2^(q+q) := Nat.pow_le_pow_right (by decide) low
    have inc : 2^(t+2) < 2^(t+2+1) := by
      rw [Nat.pow_succ 2 (t+2),Nat.mul_succ,Nat.mul_one]
      exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
    have add (i j : Nat) : 2^(i+j) = 2^i * 2^j := by
      induction j with
      | zero => rw [Nat.mul_one]; rfl
      | succ j ih =>
        rw [Nat.add_succ,Nat.pow_succ,ih,Nat.pow_succ 2 j,group]
    rw [add q q] at power
    exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le inc power) cmp
  | inr h =>
    have blocked := Nat.mul_lt_mul_of_pos_right away hd
    rw [group,group (2^q) (7*g) d] at blocked
    have m := Nat.mul_le_mul_left (2^q) h
    rw [switch (2^q) 22 e] at m
    exact False.elim (Nat.not_le_of_gt blocked (Nat.le_trans m (Nat.mul_le_mul_left 22 fine)))

end SpinNetwork.Price

namespace SpinNetwork.Price

noncomputable def gap : Nat := 602948520241000

noncomputable def rate (p b : Nat) : Line := ⟨p,b*100000000000,gap⟩

theorem six : lower gap 3507704 149479521572905 234716683 :=
  dual (l := rate 58655757860 694142142) ⟨Eq.refl true,by decide,by decide⟩
    3507704 149479521572905 234716682 (by decide)

theorem five : lower gap 3300528 151573486329433 220212900 :=
  dual (l := rate 58655739579 694142134) ⟨Eq.refl true,by decide,by decide⟩
    3300528 151573486329433 220212899 (by decide)

theorem four : lower gap 3179080 183614953111590 209903267 :=
  dual (l := rate 58655727553 694142127) ⟨Eq.refl true,by decide,by decide⟩
    3179080 183614953111590 209903266 (by decide)

theorem uniform {d g q n k : Nat} {t e : Nat → Nat} (hd : 0 < d)
    (fine : ∀ i, i < n → 2^q*e i ≤ scale*d) (away : 22*scale < 2^q*(7*g))
    (all : ∀ i, i < n → test g d (t i) (e i))
    (count : k+2 ≤ q+q) : k*n ≤ total t n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have prev := ih (fun i a => fine i (Nat.lt_succ_of_lt a)) (fun i a => all i (Nat.lt_succ_of_lt a))
    have step := Nat.le_trans count (precision hd (fine n (Nat.lt_succ_self _))
      away (all n (Nat.lt_succ_self _)))
    rw [Nat.mul_succ]
    exact Nat.add_le_add prev (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ step))

-- The two axes of an isolated pair share one target. The precision here
-- belongs to the individual objects, before any inter-object cancellation.
theorem pairFloor {d : Nat} {t e : Nat → Nat} (hd : 0 < d)
    (fine : ∀ i, i < 130 → 2^14*e i ≤ scale*d)
    (all : ∀ i, i < 130 → test 747945833329000 d (t i) (e i)) :
    3380 ≤ total t 130 :=
  uniform (q := 14) (k := 26) hd fine (by decide) all (by decide)

end SpinNetwork.Price

namespace SpinNetwork.Degree
open Binary (Bits plus)

abbrev Signal := Bits → Bool
noncomputable def add (f g : Signal) : Signal := fun x => Bool.xor (f x) (g x)
noncomputable def times (f g : Signal) : Signal := fun x => f x && g x
noncomputable def diff (a : Bits) (f : Signal) : Signal :=
  fun x => Bool.xor (f (plus x a)) (f x)

-- The n-fold differences vanish exactly when all F2 coefficients
-- of degree at least n vanish on every finite Boolean cube.
noncomputable def below : Nat → Signal → Prop
  | 0, f => ∀ x, f x = false
  | n+1, f => ∀ a, below n (diff a f)

theorem congruent (n : Nat) {f g : Signal} (p : below n f) (h : ∀ x, f x = g x) :
    below n g := by
  induction n generalizing f g with
  | zero =>
    intro x
    rw [← h]
    exact p x
  | succ n ih =>
    intro a
    apply ih (p a)
    intro x
    unfold diff
    rw [h,h]

theorem cancel (n : Nat) {f g : Signal} (p : below n f) (q : below n g) :
    below n (add f g) := by
  induction n generalizing f g with
  | zero =>
    intro x
    unfold add
    rw [p x,q x]
    rfl
  | succ n ih =>
    intro a
    exact congruent _ (ih (p a) (q a)) (fun _ => Binary.swap _ _ _ _)

theorem vanish (n : Nat) : below n (fun _ => false) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => exact fun _ => ih

theorem raise (n : Nat) {f : Signal} (p : below n f) : below (n+1) f := by
  induction n generalizing f with
  | zero =>
    intro a x
    unfold diff
    rw [p _,p _]
    rfl
  | succ n ih => exact fun a => ih (p a)

theorem booleanStep (a b c d : Bool) :
    Bool.xor ((Bool.xor a b) && Bool.xor d (Bool.xor c d)) (b && Bool.xor c d)
      = Bool.xor (a && c) (b && d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem constantFactor (n : Nat) {f g : Signal} (p : below 1 f) (q : below n g) :
    below n (times f g) := by
  induction n generalizing g with
  | zero =>
    intro x
    unfold times
    rw [q x]
    cases f x <;> rfl
  | succ n ih =>
    intro a
    apply congruent _ (ih (q a))
    intro x
    have e : f (plus x a) = f x := Binary.equal.mp (p a x)
    dsimp only [times,diff]
    rw [e]
    cases f x <;> rfl

theorem commute (n : Nat) {f g : Signal} (p : below n (times f g)) : below n (times g f) := by
  apply congruent n p
  intro x
  unfold times
  cases f x <;> cases g x <;> rfl

theorem product (m n : Nat) {f g : Signal} (p : below (m+1) f) (q : below (n+1) g) :
    below (m+n+1) (times f g) := by
  induction m generalizing n f g with
  | zero =>
    rw [Nat.zero_add]
    exact constantFactor _ p q
  | succ m ih =>
    induction n generalizing g with
    | zero => exact commute _ (constantFactor _ q p)
    | succ n inner =>
      intro a
      have u := ih (n+1) (p a) (cancel _ q (raise _ (q a)))
      have v := inner (q a)
      rw [Nat.succ_add m n] at v
      rw [Nat.succ_add m (n+1)]
      exact congruent _ (cancel _ u v) (fun _ => booleanStep _ _ _ _)

theorem linear (i : Nat) : below 2 (fun x => x i) := by
  intro a b x
  change Bool.xor (Bool.xor (Bool.xor (Bool.xor (x i) (b i)) (a i))
    (Bool.xor (x i) (b i))) (Bool.xor (Bool.xor (x i) (a i)) (x i)) = false
  cases x i <;> cases a i <;> cases b i <;> rfl

end SpinNetwork.Degree

namespace SpinNetwork.Degree
open Binary (Bits)

noncomputable def enable (b : Bool) (f : Signal) : Signal := times (fun _ => b) f

theorem fixed (b : Bool) : below 1 (fun _ => b) := by
  intro _ _
  cases b <;> rfl

theorem keep (b : Bool) {n : Nat} {f : Signal} (p : below n f) : below n (enable b f) :=
  constantFactor _ (fixed b) p

-- With one nonlinear wire y, every available wire has the form u + a y.
noncomputable def tap (u : Signal) (a : Bool) (y : Signal) := add u (enable a y)

theorem expand (p q a b y : Bool) :
    Bool.xor (p && q) (y && Bool.xor (Bool.xor (a && q) (b && p)) (a && b)) =
    (Bool.xor p (a && y) && Bool.xor q (b && y)) := by
  cases p <;> cases q <;> cases a <;> cases b <;> cases y <;> rfl

theorem second {y u v : Signal} (a b : Bool) (hy : below 3 y)
    (hu : below 2 u) (hv : below 2 v) :
    below 4 (times (tap u a y) (tap v b y)) := by
  have line := cancel 2 (cancel 2 (keep a hv) (keep b hu)) (raise _ (fixed (a && b)))
  have deg := cancel 4 (raise _ (product 1 1 hu hv)) (product 2 1 hy line)
  exact congruent _ deg (fun _ => expand _ _ _ _ _)

-- Arbitrary free affine maps on inputs and previously computed bits.
-- Even a general quadratic first bit is permitted in this relaxation.
noncomputable def two (f : Signal) :=
  ∃ y u v w : Signal, below 3 y ∧ below 2 u ∧ below 2 v ∧ below 2 w ∧
  ∃ a b c d : Bool, ∀ x, f x = tap (tap w c y) d (times (tap u a y) (tap v b y)) x

theorem order {f : Signal} (h : two f) : below 4 f := by
  obtain ⟨y,u,v,w,hy,hu,hv,hw,a,b,c,d,e⟩ := h
  have l := raise _ (cancel _ (raise _ hw) (keep c hy))
  exact congruent _ (cancel _ l (keep d (second a b hy hu hv))) (fun x => (e x).symm)

inductive Stage : Signal → Prop where
  | start {f} (h : below 2 f) : Stage f
  | pair {f g} (a : below 2 f) (b : below 2 g) : Stage (times f g)
  | mix {f g} (a : Stage f) (b : Stage g) : Stage (add f g)

theorem flat {f : Signal} (h : Stage f) : below 3 f := by
  induction h with
  | start a => exact raise _ a
  | pair a b => exact product 1 1 a b
  | mix _ _ p q => exact cancel _ p q

noncomputable def pulse (i : Nat) : Bits := Nat.beq i
noncomputable def zero : Bits := fun _ => false
noncomputable def top (f : Signal) :=
  diff (pulse 3) (diff (pulse 2) (diff (pulse 1) (diff (pulse 0) f))) zero

-- On the four-cube this is the XOR of all sixteen values. A nonzero
-- coefficient rules out both a two-product chain and one parallel stage.
theorem degreeFour {f : Signal} (h : top f = true) : ¬two f ∧ ¬Stage f := by
  have no (p : below 4 f) : False := by
    have e : top f = false := p (pulse 0) (pulse 1) (pulse 2) (pulse 3) zero
    exact Bool.noConfusion (e.symm.trans h)
  exact ⟨fun p => no (order p),fun p => no (raise _ (flat p))⟩

end SpinNetwork.Degree

namespace SpinNetwork.Degree
open Binary (Bits)

noncomputable def axis (i : Nat) : Signal := fun x => x i
noncomputable def parity (a b c : Signal) := add (add a b) c
noncomputable def carry (a b c : Signal) := add a (times (add a b) (add a c))

noncomputable def one (f : Signal) :=
  ∃ a b c : Signal, below 2 a ∧ below 2 b ∧ below 2 c ∧ ∀ x, f x = add c (times a b) x

theorem oneCarry {a b c : Signal} (p : below 2 a) (q : below 2 b) (r : below 2 c) :
    one (carry a b c) :=
  ⟨add a b,add a c,a,cancel _ p q,cancel _ p r,p,fun _ => rfl⟩

theorem oneProduct {a b : Signal} (p : below 2 a) (q : below 2 b) :
    one (times a b) := by
  refine ⟨a,b,fun _ => false,p,q,vanish 2,?_⟩
  intro x
  change times a b x = Bool.xor false (times a b x)
  cases times a b x <;> rfl

noncomputable def first := carry (axis 0) (axis 1) (axis 2)
noncomputable def other := carry (axis 3) (axis 4) (axis 5)
noncomputable def low := parity (axis 0) (axis 1) (axis 2)
noncomputable def rest := parity (axis 3) (axis 4) (axis 5)

theorem three (a b c : Bool) :
    a.toNat+b.toNat+c.toNat = (Bool.xor (Bool.xor a b) c).toNat +
      2 * (Bool.xor a ((Bool.xor a b) && Bool.xor a c)).toNat := by
  cases a <;> cases b <;> cases c <;> rfl

theorem noLine {f : Signal} (i j : Nat)
    (test : diff (pulse j) (diff (pulse i) f) zero = true) : ¬ below 2 f := by
  intro p
  have e : diff (pulse j) (diff (pulse i) f) zero = false := p (pulse i) (pulse j) zero
  exact Bool.noConfusion (e.symm.trans test)

structure FullAdder : Prop where
  counts : ∀ x : Bits, (x 0).toNat + (x 1).toNat + (x 2).toNat =
    (low x).toNat + 2*(first x).toNat
  free : below 2 low
  circuit : one first
  necessary : ¬below 2 first

theorem weightThree : FullAdder :=
  ⟨fun x => three (x 0) (x 1) (x 2),cancel _ (cancel _ (linear 0) (linear 1)) (linear 2),
    oneCarry (linear 0) (linear 1) (linear 2), noLine 0 1 (Eq.refl true)⟩

-- A common nonlinear bit y could supply two outputs only if one is
-- affine or their XOR is affine. The two disjoint carries violate all three.
noncomputable def shared (f g : Signal) :=
  ∃ y u v : Signal, below 2 u ∧ below 2 v ∧ ∃ a b : Bool, ∀ x,
    f x = tap u a y x ∧ g x = tap v b y x

theorem depend {f g : Signal} (h : shared f g) : below 2 f ∨ below 2 g ∨ below 2 (add f g) := by
  obtain ⟨y,u,v,p,q,a,b,t⟩ := h
  cases a with
  | false =>
    left
    apply congruent _ p
    intro x
    rw [(t x).1]
    change u x = Bool.xor (u x) false
    cases u x <;> rfl
  | true =>
    right
    cases b with
    | false =>
      left
      apply congruent _ q
      intro x
      rw [(t x).2]
      change v x = Bool.xor (v x) false
      cases v x <;> rfl
    | true =>
      right
      apply congruent _ (cancel _ p q)
      intro x
      unfold add
      rw [(t x).1,(t x).2]
      change Bool.xor (u x) (v x) = Bool.xor (Bool.xor (u x) (y x)) (Bool.xor (v x) (y x))
      cases u x <;> cases v x <;> cases y x <;> rfl

structure Split : Prop where
  counts : ∀ x : Bits,
    ((x 0).toNat + (x 1).toNat + (x 2).toNat) + ((x 3).toNat + (x 4).toNat + (x 5).toNat) =
    ((low x).toNat + 2*(first x).toNat) + ((rest x).toNat + 2*(other x).toNat)
  left : FullAdder
  right : one other
  free : below 2 rest
  independent : ¬shared first other

theorem splitSix : Split := by
  refine ⟨?_,weightThree,oneCarry (linear 3) (linear 4) (linear 5),
    cancel _ (cancel _ (linear 3) (linear 4)) (linear 5),?_⟩
  · intro x
    exact congrArg (fun (t : Nat × Nat) => t.1 + t.2)
      (show Prod.mk _ _ = Prod.mk _ _ from by
         apply Prod.ext
         · exact weightThree.counts x
         · exact three (x 3) (x 4) (x 5))
  · intro h
    cases depend h with
    | inl l => exact weightThree.necessary l
    | inr r =>
      exact r.elim (noLine 3 4 (Eq.refl true)) (noLine 0 1 (Eq.refl true))

end SpinNetwork.Degree

namespace SpinNetwork.Degree
open Binary (Bits)

-- With the two parallel products p and q available, affine combinations
-- cost nothing further. The high bit uses one final product.
inductive Available (p q : Signal) : Signal → Prop where
  | left : Available p q p
  | right : Available p q q
  | free {f} (h : below 2 f) : Available p q f
  | mix {f g} (a : Available p q f) (b : Available p q g) : Available p q (add f g)

structure Optimal (p q h : Signal) : Prop where
  primary : one p
  secondary : one q
  last : ∃ u v w, Available p q u ∧ Available p q v ∧ Available p q w ∧
    ∀ x, h x = add w (times u v) x
  topBit : top h = true
  bound : ¬two h ∧ ¬Stage h

noncomputable def lastCarry := times low (axis 3)
noncomputable def highest := times first lastCarry

theorem quartic : Optimal first lastCarry highest := by
  refine ⟨weightThree.circuit,oneProduct weightThree.free (linear 3),?_,rfl,degreeFour rfl⟩
  refine ⟨first,lastCarry,fun _ => false,.left,.right,.free (vanish 2),?_⟩
  intro x
  change highest x = Bool.xor false (highest x)
  cases highest x <;> rfl

theorem ripple (a b c : Bool) :
    (a.toNat + 2*b.toNat) + c.toNat = (Bool.xor a c).toNat +
      2*(Bool.xor b (a && c)).toNat + 4*(b && (a && c)).toNat := by
  cases a <;> cases b <;> cases c <;> rfl

structure Counter : Prop where
  counts : ∀ x : Bits, (x 0).toNat + (x 1).toNat + (x 2).toNat + (x 3).toNat =
    (add low (axis 3) x).toNat + 2*(add first lastCarry x).toNat + 4*(highest x).toNat
  least : Available first lastCarry (add low (axis 3))
  middle : Available first lastCarry (add first lastCarry)
  final : Optimal first lastCarry highest

theorem weightFour : Counter := by
  refine ⟨?_,.free (cancel _ weightThree.free (linear 3)),.mix .left .right,quartic⟩
  intro x
  rw [weightThree.counts]
  exact ripple (low x) (first x) (x 3)

-- Local coordinates 0,1,2,3 here denote physical spins 0,1,3,6.
-- The two parity flags are affine. Their sum and the augmented two-bit
-- table are different queries on the same pair of exchange orbits.
noncomputable def flagA := add (axis 0) (axis 1)
noncomputable def flagB := add (axis 2) (axis 3)
noncomputable def joint := times flagA flagB
noncomputable def cross := times (axis 0) (axis 2)
noncomputable def parityFour := add flagA flagB
noncomputable def neither := add (add (fun _ => true) parityFour) joint
noncomputable def marked := add joint (times neither cross)

structure Fold : Prop where
  left : below 2 flagA
  right : below 2 flagB
  lowBit : below 2 parityFour
  sum : ∀ x, (flagA x).toNat + (flagB x).toNat =
    (parityFour x).toNat + 2*(joint x).toNat
  carryOne : one joint
  carryLower : ¬below 2 joint
  extra : ∀ x, (flagA x).toNat + (flagB x).toNat + 2*(x 0 && x 1 && x 2 && x 3).toNat =
    (parityFour x).toNat + 2*(marked x).toNat
  exactCost : Optimal joint cross marked

theorem pairFold : Fold := by
  have a : below 2 flagA := cancel _ (linear 0) (linear 1)
  have b : below 2 flagB := cancel _ (linear 2) (linear 3)
  have k := cancel _ a b
  have p := oneProduct a b
  refine ⟨a,b,k,?_,p,noLine 0 2 rfl,?_,?_⟩
  · intro x
    unfold parityFour joint add times
    cases flagA x <;> cases flagB x <;> rfl
  · intro x
    dsimp only [marked,neither,parityFour,cross,joint,flagA,flagB,axis,add,times]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> rfl
  · refine ⟨p,oneProduct (linear 0) (linear 2),?_,rfl,degreeFour rfl⟩
    exact ⟨neither,cross,joint,.mix (.free (cancel _ (raise _ (fixed true)) k)) .left,
      .right,.left,fun _ => rfl⟩

end SpinNetwork.Degree

namespace SpinNetwork.Paths
open Degree Binary

-- A four-state transition disallows a repetition. The local table
-- completion concerns this relation, independent of the rotation angles.
noncomputable def bit (n i : Nat) := (n / 2^i) % 2

noncomputable def allowed (a b : Nat) := bit 0x7bde (4*a+b)

theorem relation {a b : Nat} (i : a < 4) (j : b < 4) :
    allowed a b = 1 ↔ a ≠ b := by
  have t : through (fun x => through (fun y =>
    Nat.beq (allowed x y) (bif Nat.beq x y then 0 else 1)) 4) 4 = true := Eq.refl true
  have p := atIndex t i
  have h := atIndex p j
  have e := Nat.eq_of_beq_eq_true h
  change allowed a b = (bif Nat.beq a b then 0 else 1) at e
  rw [e]
  cases q : Nat.beq a b with
  | false => exact ⟨fun _ => Nat.ne_of_beq_eq_false q,fun _ => rfl⟩
  | true =>
    have v := Nat.eq_of_beq_eq_true q
    exact ⟨fun k => False.elim ((by decide : (0 : Nat) ≠ 1) k), fun ne => False.elim (ne v)⟩

noncomputable def answer (i : Nat) : Signal :=
  bif Nat.ble (i+1) 4 then add (fun _ => true) (axis 1) else fun _ => false

noncomputable def assignment (j : Nat) : Bits := fun v => Nat.beq (bit j v) 1

noncomputable def row (n i j : Nat) := bit n (4*i+j)

structure Switch : Prop where
  walk : ∀ i, i < 4 → allowed (i%2) ((i+1)%2) = 1
  localLaw : ∀ a b, a < 4 → b < 4 → (allowed a b = 1 ↔ a ≠ b)
  linear : ∀ i, below 2 (answer i)
  filled : ∀ i, i < 16 → ∀ j, j < 4 →
    row 0x1111 i j ≤ (answer i (assignment j)).toNat ∧
    (answer i (assignment j)).toNat = row 0x3333 i j ∧ row 0x3333 i j ≤ row 0xffff i j
  flexible : Kagome.count (fun i => Nat.ble (i+1) 4) (List.range 16) = 4
  pinned : Kagome.count (fun i => Nat.ble 4 i) (List.range 16) = 12

theorem fourPoints : Switch := by
  refine ⟨?_,fun _ _ => relation,?_,?_,rfl,rfl⟩
  · intro i hi
    have h : through (fun k => Nat.beq (allowed (k%2) ((k+1)%2)) 1) 4 = true := Eq.refl true
    have r := atIndex h hi
    exact Nat.eq_of_beq_eq_true r
  · intro i
    unfold answer
    cases Nat.ble (i+1) 4 with
    | false => exact vanish 2
    | true => exact cancel _ (raise _ (fixed true)) (Degree.linear 1)
  · intro i hi j hj
    have h : through (fun u => through (fun v =>
      (Nat.ble (row 0x1111 u v) (answer u (assignment v)).toNat &&
      Nat.beq (answer u (assignment v)).toNat (row 0x3333 u v)) &&
      Nat.ble (row 0x3333 u v) (row 0xffff u v)) 4) 16 = true := Eq.refl true
    have p := atIndex h hi
    have e := atIndex p hj
    obtain ⟨m,r⟩ := separate e
    exact ⟨Nat.le_of_ble_eq_true (separate m).1,Nat.eq_of_beq_eq_true (separate m).2,
      Nat.le_of_ble_eq_true r⟩

end SpinNetwork.Paths

namespace SpinNetwork.Work

variable {K : Type u}

-- Keys are retained even if their accumulated coefficient vanishes.
-- A bracket step appends one Hamiltonian term on the left.
noncomputable def power (term : K → Prop) (hit : K → K → K → Prop) : Nat → K → Prop
  | 0 => term
  | d+1 => fun z => ∃ a b, term a ∧ power term hit d b ∧ hit a b z

structure Trace (term : K → Prop) (hit : K → K → K → Prop)
    (slot : Nat → K → Nat) (stop : Nat → Nat) (seen : Nat → Nat → K → Prop) : Prop where
  copy : ∀ d i j z, i ≤ j → seen d i z → seen d j z
  initial : ∀ b, term b → seen 0 (slot 0 b+1) b
  first : ∀ a b z, term a → term b → hit a b z → slot 0 b < slot 1 a
  gap : ∀ s a, s+2 < 12 → term a → stop s ≤ slot (s+2) a
  within : ∀ s a, s < 12 → term a → slot s a < stop s
  step : ∀ d s a b z, d < 5 → s < 12 → term a → hit a b z → seen d (slot s a) b →
    seen (d+1) (slot s a+1) z

variable {term : K → Prop} {hit : K → K → K → Prop}
  {slot : Nat → K → Nat} {stop : Nat → Nat} {seen : Nat → Nat → K → Prop}

noncomputable def complete (term : K → Prop) (hit : K → K → K → Prop)
    (seen : Nat → Nat → K → Prop) (d t : Nat) :=
  ∀ z, power term hit d z → seen d t z

-- Sweep indices start at zero. The first pair anticommutes and cannot
-- share a merged commuting turn. Thereafter use every other full sweep.
theorem ready (tr : Trace term hit slot stop seen) (k : Nat) (small : k < 5) :
    complete term hit seen (k+1) (stop (2*k+1)) := by
  induction k with
  | zero =>
    intro z h
    obtain ⟨a,b,ha,hb,e⟩ := h
    have old := tr.copy _ _ _ _ (tr.first a b z ha hb e) (tr.initial b hb)
    exact tr.copy _ _ _ _ (tr.within 1 a (by decide) ha) (tr.step 0 1 a b z (by decide) (by decide) ha e old)
  | succ k ih =>
    intro z h
    obtain ⟨a,b,ha,hb,e⟩ := h
    have bound : 2*k+1+2 < 12 := by
      have m := Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ (Nat.lt_of_succ_lt small))
      exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add m (Nat.le_refl 1)) (Nat.le_refl 2))
        (by decide)
    have old := tr.copy _ _ _ _ (tr.gap (2*k+1) a bound ha) (ih (Nat.lt_of_succ_lt small) b hb)
    rw [Nat.mul_succ]
    exact tr.copy _ _ _ _ (tr.within (2*k+1+2) a bound ha) (tr.step (k+1) _ a b z small bound ha e old)

-- Touch totals are discrete data. The bill for these non-overlapping
-- first-commutator visits excludes all copies, indices and higher brackets.
noncomputable def visits (d : Nat) :=
  if d = 3 then 2876288 else if d = 4 then 15637524 else if d = 5 then 85649936 else 0

noncomputable def sixBills (pay : Nat → Nat → Nat) :=
  ((pay 3 7 + pay 3 9) + pay 3 11) + (pay 4 9 + pay 4 11) + pay 5 11

theorem floor (tr : Trace term hit slot stop seen) (p sweeps : Nat)
    (high : 6 ≤ p) (long : 12 ≤ sweeps) (pay : Nat → Nat → Nat)
    (priced : ∀ d s j, d < p → s < sweeps → j+2 ≤ s →
      complete term hit seen d (stop j) → visits d ≤ pay d s) :
    125553848 ≤ sixBills pay := by
  have a : 3 < p := Nat.lt_of_lt_of_le (by decide : 3 < 6) high
  have b : 4 < p := Nat.lt_of_lt_of_le (by decide : 4 < 6) high
  have c : 5 < p := high
  have i : 7 < sweeps := Nat.lt_of_lt_of_le (by decide : 7 < 12) long
  have j : 9 < sweeps := Nat.lt_of_lt_of_le (by decide : 9 < 12) long
  have k : 11 < sweeps := long
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (priced 3 7 5 a i (by decide) (ready tr 2 (by decide)))
      (priced 3 9 5 a j (by decide) (ready tr 2 (by decide)))) (priced 3 11 5 a k (by decide) (ready tr 2 (by decide))))
    (Nat.add_le_add (priced 4 9 7 b j (by decide) (ready tr 3 (by decide)))
      (priced 4 11 7 b k (by decide) (ready tr 3 (by decide))))) (priced 5 11 9 c k (by decide) (ready tr 4 (by decide)))

theorem exclude (tr : Trace term hit slot stop seen) (p sweeps : Nat)
    (high : 6 ≤ p) (long : 12 ≤ sweeps) (pay : Nat → Nat → Nat)
    (priced : ∀ d s j, d < p → s < sweeps → j+2 ≤ s →
      complete term hit seen d (stop j) → visits d ≤ pay d s)
    (work : Nat) (billed : sixBills pay ≤ work) : 120000000 < work :=
  Nat.lt_of_lt_of_le (by decide : 120000000 < 125553848)
    (Nat.le_trans (floor tr p sweeps high long pay priced) billed)

end SpinNetwork.Work

namespace SpinNetwork.Capacity

-- Two histories agree on all threshold questions even with an arbitrary
-- continuation exactly when their saturated sums agree.
noncomputable def observational (a b : Nat) :=
  ∀ c d, d ≤ 372 → (d ≤ a+c ↔ d ≤ b+c)

theorem hold (x : Nat) : slots x ≤ 372 ∧ slots x ≤ x :=
  (cut (slots x) x).mp (Nat.le_refl _)

theorem equivalent (a b : Nat) : observational a b ↔ slots a = slots b := by
  constructor
  · intro h
    have u := hold a
    have v := hold b
    exact Nat.le_antisymm ((cut _ _).mpr ⟨u.1,(h 0 _ u.1).mp u.2⟩)
      ((cut _ _).mpr ⟨v.1,(h 0 _ v.1).mpr v.2⟩)
  · intro eq c d lim
    have read (x : Nat) : d ≤ x+c ↔ d ≤ slots (slots x+c) := by
      rw [M2]
      exact ⟨fun h => (cut _ _).mpr ⟨lim,h⟩,fun h => ((cut _ _).mp h).2⟩
    apply Iff.trans (read a)
    rw [eq]
    exact (read b).symm

theorem reverse (x y : Nat) : slots (x + slots y) = slots (x+y) := by
  rw [Nat.add_comm x,M2,Nat.add_comm y]

theorem compose (x y z : Nat) :
    advance (advance x y) z = advance x (advance y z) := by
  unfold advance
  rw [M2,reverse,Nat.add_assoc]

theorem examples (i : Nat) (hi : i ≤ 372) : slots i = i :=
  Nat.le_antisymm (hold i).2 ((cut i i).mpr ⟨hi,Nat.le_refl _⟩)

theorem allStates {A : Type u} (encode : Nat → A)
    (sound : ∀ a b, encode a = encode b → observational a b) :
    ∀ i j, i ≤ 372 → j ≤ 372 → encode i = encode j → i = j := by
  intro i j hi hj h
  have t := (equivalent _ _).mp (sound i j h)
  rw [examples _ hi,examples _ hj] at t
  exact t

end SpinNetwork.Capacity

namespace SpinNetwork.Transfer

-- One column of a Pauli transfer matrix. The numerator is scaled by a
-- factor of the square root of two at each signed eighth turn.
structure Column (A : Type u) where
  x : A
  y : A
  z : A

inductive Op where
  | h | s | back | x | y | z | t | inv

noncomputable def cost : Op → Nat
  | .t => 1
  | .inv => 1
  | .h => 0
  | .s => 0
  | .back => 0
  | .x => 0
  | .y => 0
  | .z => 0

noncomputable def turns : List Op → Nat :=
  List.rec 0 (fun g _ n => n+cost g)

variable {A : Type u}
noncomputable def column {B : Type v} (f : A → B) (v : Column A) : Column B :=
  ⟨f v.x,f v.y,f v.z⟩

noncomputable def step [Add A] [Neg A] (s : A → A) (v : Column A) : Op → Column A
  | .h => ⟨v.z,-v.y,v.x⟩
  | .s => ⟨-v.y,v.x,v.z⟩
  | .back => ⟨v.y,-v.x,v.z⟩
  | .x => ⟨v.x,-v.y,-v.z⟩
  | .y => ⟨-v.x,v.y,-v.z⟩
  | .z => ⟨-v.x,-v.y,v.z⟩
  | .t => ⟨v.x + -v.y,v.x+v.y,s v.z⟩
  | .inv => ⟨v.x+v.y,-v.x+v.y,s v.z⟩

noncomputable def residue (v : Column Bool) : Op → Column Bool
  | .h => ⟨v.z,v.y,v.x⟩
  | .s => ⟨v.y,v.x,v.z⟩
  | .back => ⟨v.y,v.x,v.z⟩
  | .t => ⟨Bool.xor v.x v.y,Bool.xor v.x v.y,false⟩
  | .inv => ⟨Bool.xor v.x v.y,Bool.xor v.x v.y,false⟩
  | .x => v
  | .y => v
  | .z => v

noncomputable def push (s : A → A) (v : Column A) : Nat → Column A :=
  Nat.rec v (fun _ x => column s x)

theorem successive (s : A → A) (v : Column A) (k n : Nat) :
    push s v (k+n) = push s (push s v k) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (column s) ih

theorem injective (s : A → A) (faithful : ∀ a b, s a = s b → a = b)
    (u v : Column A) (k : Nat) (e : push s u k = push s v k) : u = v := by
  induction k with
  | zero => exact e
  | succ k ih =>
    apply ih
    change column s (push s u k) = column s (push s v k) at e
    generalize push s u k = a at e ⊢
    generalize push s v k = b at e ⊢
    cases a
    cases b
    have x := faithful _ _ (congrArg Column.x e)
    have y := faithful _ _ (congrArg Column.y e)
    have z := faithful _ _ (congrArg Column.z e)
    dsimp only at x y z
    rw [x,y,z]

variable [Add A] [Neg A]

structure Reduction (s : A → A) (r : A → Bool) : Prop where
  faithful : ∀ a b, s a = s b → a = b
  erase : ∀ a, r (s a) = false
  sign : ∀ a, r (-a) = r a
  sum : ∀ a b, r (a+b) = Bool.xor (r a) (r b)

theorem passes {s : A → A} {r : A → Bool} (h : Reduction s r)
    (v : Column A) (g : Op) :
    column r (step s v g) = residue (column r v) g := by
  cases g <;> dsimp only [step,residue,column] <;>
    repeat first | rw [h.sign] | rw [h.sum] | rw [h.erase]

theorem trace {s : A → A} {r : A → Bool} (h : Reduction s r)
    (v : Column A) (w : List Op) :
    column r (w.foldl (step s) v) = w.foldl residue (column r v) := by
  induction w generalizing v with
  | nil => rfl
  | cons g t ih =>
    change column r (t.foldl (step s) (step s v g)) = t.foldl residue (residue (column r v) g)
    rw [ih, passes h]

-- Over the quadratic integer ring s multiplies by the square root of two
-- and r reads the parity of the rational coefficient. A single surviving
-- column proves optimality among words with the same projective action.
theorem optimal {s : A → A} {r : A → Bool} (h : Reduction s r)
    (v : Column A) (w u : List Op)
    (live : w.foldl residue (column r v) ≠ ⟨false,false,false⟩)
    (equal : push s (w.foldl (step s) v) (turns u) =
      push s (u.foldl (step s) v) (turns w)) : turns w ≤ turns u := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨k,eq⟩ := Nat.le.dest small
  have e : turns w = (k+1)+turns u := by
    rw [← eq, Nat.add_comm (k+1), ← Nat.add_assoc, Nat.succ_add]
  apply live
  rw [← trace h]
  rw [e,successive] at equal
  rw [injective _ h.faithful _ _ _ equal]
  change column r (column s _) = _
  unfold column
  rw [h.erase,h.erase,h.erase]

end SpinNetwork.Transfer

namespace SpinNetwork.Degree
open Binary (Bits)

-- Replacing the complete counter by a doubled carry and two one-bit
-- contributions preserves any additive weight on the two bit values.
theorem echoFour {A : Type u} [Add A] (assoc : ∀ a b c : A, (a+b)+c = a+(b+c))
    (swap : ∀ a b : A, a+b = b+a) (w : Bool → A) (x : Bits) :
    w (x 0) + w (x 1) + w (x 2) + w (x 3) =
      (w (first x) + w (first x)) + (w (low x) + w (x 3)) := by
  have move (a b : A) : (a+b)+b = (b+b)+a := by rw [assoc,swap a]
  have middle (a b : A) : (a+b)+a = (a+a)+b := by rw [swap a b,move]
  rw [← assoc (w (first x)+w (first x))]
  apply congrArg (fun y => y + w (x 3))
  dsimp only [first,low,parity,carry,axis,add,times]
  cases x 0 <;> cases x 1 <;> cases x 2 <;>
    first | rfl | exact move _ _ | exact middle _ _

end SpinNetwork.Degree

namespace SpinNetwork.Nmr
open Exchange

noncomputable def represents {V : Type u} (w : Nat → V) (a b : V) :=
  every (fun i => w i = field a b i) hydrogens ∧ every (fun i => w i = field a b i) fluorines

theorem matchBoth {V : Type u} (w z : Nat → V) (b : V) (xs : List Nat)
    (a : every (fun i => w i = z i) xs) (c : every (fun i => z i = b) xs) :
    every (fun i => w i = b) xs := by
  induction xs with
  | nil => exact True.intro
  | cons _ _ ih => exact ⟨a.1.trans c.1, ih a.2 c.2⟩

theorem sources {V : Type u} {w : Nat → V} {a b : V} (h : represents w a b) :
    (every (fun i => w i = a) hydrogens) ∧ (every (fun i => w i = b) fluorines) := by
  have v := (species a b).2.2.2
  exact ⟨matchBoth w (field a b) a hydrogens h.1 v.1,matchBoth w (field a b) b fluorines h.2 v.2⟩

theorem pairOfFields {V : Type u} (w : Nat → V) : Uniform w ↔
    ∃ a b, represents w a b ∧ ∀ c d, represents w c d → a = c ∧ b = d := by
  constructor
  · intro h
    refine ⟨w 0,w 2,?_,?_⟩
    · exact ⟨⟨rfl,h.protons.symm,h.left.symm,h.west.symm,h.south.symm,h.right.symm,
        h.east.symm,h.north.symm,True.intro⟩,⟨rfl,h.fluorines.symm,True.intro⟩⟩
    · intro c d m
      have v := sources m
      exact ⟨v.1.1,v.2.1⟩
  · rintro ⟨a,b,t,_⟩
    obtain ⟨⟨e,s,c,d,u,v,j,k,_⟩,⟨f,g,_⟩⟩ := sources t
    exact ⟨e.trans s.symm,e.trans c.symm,e.trans d.symm,e.trans u.symm,e.trans v.symm,
      e.trans j.symm,e.trans k.symm,f.trans g.symm⟩

theorem recover {R : Type u} [Zero R] [Add R] [Sub R] [Mul R] [Scalars R]
    (w : Nat → R) (m : Edge → Matrix R)
    (faithful : ∀ e, ∀ a b : R, (a-b)*(m e).b = 0 → a = b) :
    every (stationary m w) xy ↔
      ∃ a b, represents w a b ∧ ∀ c d, represents w c d → a = c ∧ b = d :=
  (magnetization w m faithful).trans (pairOfFields w)

end SpinNetwork.Nmr

namespace SpinNetwork.Kagome
open Binary

-- The incidence matrix is block diagonal in the two spin labels.
-- A joint independent family consists of independent rows on each sheet.
noncomputable def sheets (l : Bool → List Edge) :=
  ∀ s, subset (l s) edges ∧ independent (forms (l s))

theorem spinRank :
    (∃ l, sheets l ∧ (l false).length + (l true).length = 94) ∧
    ∀ l, sheets l → (l false).length + (l true).length ≤ 94 := by
  obtain ⟨b,hb,p,e⟩ := siteRank.attained
  refine ⟨⟨fun _ => b,fun _ => ⟨hb,p⟩,?_⟩,?_⟩
  · change b.length+b.length = 94
    rw [e]
  · intro l h
    exact Nat.add_le_add (siteRank.maximal _ (h false).1 (h false).2)
      (siteRank.maximal _ (h true).1 (h true).2)

end SpinNetwork.Kagome

