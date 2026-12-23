/- Copyright (c) 2026 Natsuki Yamaguchi. Licensed under CC BY-NC 4.0 (https://creativecommons.org/licenses/by-nc/4.0/). No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. -/
set_option genInjectivity false
set_option genInjectivity false
set_option genInjectivity false
set_option genInjectivity false
/-!
# Triangle-free extensions and local arithmetic exchange
-/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
noncomputable section
namespace SearchFacts

private noncomputable def membership {α : Type} [DecidableEq α] (a : α) :
    (l : List α) → Decidable (a ∈ l)
  | [] => .isFalse (fun h => nomatch h)
  | x::xs =>
    if h : x=a then .isTrue (h ▸ List.Mem.head _) else
    match membership a xs with
    | .isTrue e => .isTrue (.tail _ e)
    | .isFalse no => .isFalse (fun m => by cases m with | head => exact h rfl | tail _ t => exact no t)

private noncomputable def existsBelow {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    (k : Nat) → k≤n → Decidable (∃ i : Fin n, i.val<k ∧ p i)
  | 0,_ => .isFalse (fun ⟨i,h,_⟩ => Nat.not_lt_zero i.val h)
  | k+1,le =>
    if hk : p ⟨k,le⟩ then .isTrue ⟨⟨k,le⟩,Nat.lt_succ_self _,hk⟩ else
    match existsBelow p k (Nat.le_of_succ_le le) with
    | .isTrue yes => .isTrue (by obtain ⟨i,h,v⟩ := yes; exact ⟨i,Nat.lt_succ_of_lt h,v⟩)
    | .isFalse no => .isFalse (fun ⟨i,h,v⟩ => by
        rcases Nat.lt_or_ge i.val k with lt | ge
        · exact no ⟨i,lt,v⟩
        · have ei : i = (⟨k,le⟩ : Fin n) := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h) ge)
          exact hk (ei ▸ v))

private noncomputable def existsFin {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    Decidable (∃ i, p i) :=
  match existsBelow p n (Nat.le_refl _) with
  | .isTrue yes => .isTrue (by obtain ⟨i,_,h⟩ := yes; exact ⟨i,h⟩)
  | .isFalse no => .isFalse (fun ⟨i,h⟩ => no ⟨i,i.isLt,h⟩)

end SearchFacts
namespace BasicFinite
private theorem andRule (a b : Bool) : (a && b)=true ↔ a=true ∧ b=true := by
  cases a <;> cases b <;> decide
private theorem orRule (a b : Bool) : (a || b)=true ↔ a=true ∨ b=true := by
  cases a <;> cases b <;> decide
end BasicFinite

end

set_option autoImplicit false
set_option maxRecDepth 100000

namespace WordRecoveryBasis
theorem modSmall {x m : Nat} (h : x < m) : x % m = x := by
  cases x with
  | zero => rfl
  | succ x =>
    change (if m ≤ x+1 then _ else _) = _
    split
    next k => exact False.elim (Nat.not_le_of_gt h k)
    next => rfl

theorem goSmall {m f x : Nat} (hm : 0 < m) (hf : x < f) (h : x < m) :
    Nat.modCore.go m hm f x hf = x := by
  cases f with
  | zero => exact False.elim (Nat.not_lt_zero _ hf)
  | succ f =>
    change dite _ _ _ = _
    split
    next k => exact False.elim (Nat.not_le_of_gt h k)
    next => rfl

theorem goIndependent {m : Nat} (hm : 0 < m) (a b x : Nat) (ha : x<a) (hb : x<b) :
    Nat.modCore.go m hm a x ha = Nat.modCore.go m hm b x hb := by
  induction a generalizing b x with
  | zero => exact False.elim (Nat.not_lt_zero _ ha)
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero _ hb)
    | succ b =>
      change dite _ _ _ = dite _ _ _
      split
      next h => exact ih b _ _ _
      next => rfl

theorem asGo {m : Nat} (hm : 0 < m) (x : Nat) :
    x % m = Nat.modCore.go m hm (x+1) x (Nat.lt_succ_self x) := by
  cases x with
  | zero => exact (goSmall hm _ hm).symm
  | succ x =>
    change (if m ≤ x+1 then Nat.modCore _ m else _) = _
    split
    next h =>
      unfold Nat.modCore
      split
      next => rfl
      next hn => exact False.elim (hn hm)
    next hn => exact (goSmall hm _ (Nat.lt_of_not_ge hn)).symm

theorem dropChunk {m x : Nat} (hm : 0 < m) (hx : m ≤ x) : x % m = (x-m) % m := by
  rw [asGo hm x, asGo hm (x-m)]
  change dite _ _ _ = _
  split
  next => exact goIndependent hm _ _ _ _ _
  next hn => exact False.elim (hn hx)

theorem subTail (x m : Nat) : (x+m)-m=x := by
  induction m with
  | zero => rfl
  | succ m ih => exact (Nat.succ_sub_succ_eq_sub ..).trans ih

theorem putBack {m x : Nat} (h : m≤x) : (x-m)+m=x := by
  obtain ⟨k,hk⟩ := Nat.le.dest h
  rw [← hk, Nat.add_comm m k, subTail]

theorem period (x m : Nat) (h : 0<m) : (x+m)%m=x%m := by
  rw [dropChunk h (Nat.le_add_left _ _), subTail]

end WordRecoveryBasis

namespace HeatRing
open WordRecoveryBasis

/-! ## Small tools -/

theorem iteTrue {α : Type} {p : Prop} [d : Decidable p] (h : p) (a b : α) : (if p then a else b) = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse n => exact absurd h n

theorem iteFalse {α : Type} {p : Prop} [d : Decidable p] (h : ¬ p) (a b : α) : (if p then a else b) = b := by
  cases d with
  | isTrue t => exact absurd t h
  | isFalse _ => rfl

theorem addRightCancel {a b : Nat} : (c : Nat) → a + c = b + c → a = b
  | 0, h => h
  | c + 1, h => addRightCancel c (Nat.succ.inj h)

theorem leSub {m o c : Nat} (h : m + o ≤ c) : m ≤ c - o := by
  have k := Nat.sub_le_sub_right h o
  rw [subTail] at k
  exact k

/-! ## Remainders of sums -/

theorem addModFuel {m : Nat} (hm : 0 < m) (z : Nat) :
    (n x : Nat) → x ≤ n → (x % m + z) % m = (x + z) % m
  | 0, x, h => by
    have x0 : x = 0 := Nat.le_antisymm h (Nat.zero_le x)
    rw [x0, modSmall hm]
  | n + 1, x, h => by
    cases Nat.lt_or_ge x m with
    | inl lt => rw [modSmall lt]
    | inr ge =>
      have small : x - m ≤ n :=
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le hm ge) hm) h)
      have ih := addModFuel hm z n (x - m) small
      have e : (x - m) + z + m = x + z := by
        rw [Nat.add_assoc, Nat.add_comm z m, ← Nat.add_assoc, putBack ge]
      rw [dropChunk hm ge, ih, ← e, period _ _ hm]

theorem addModL {m : Nat} (hm : 0 < m) (x z : Nat) : (x % m + z) % m = (x + z) % m :=
  addModFuel hm z x x (Nat.le_refl x)

theorem addModR {m : Nat} (hm : 0 < m) (x z : Nat) : (x + z % m) % m = (x + z) % m := by
  rw [Nat.add_comm x (z % m), addModL hm, Nat.add_comm]

theorem wrapAssoc {m : Nat} (hm : 0 < m) (x y z : Nat) :
    ((x + y) % m + z) % m = (x + (y + z) % m) % m := by
  rw [addModL hm, addModR hm, Nat.add_assoc]

theorem wrapCancel {m x y z : Nat} (hm : 0 < m) (hx : x < m) (hy : y < m) (hz : z ≤ m)
    (h : (x + z) % m = (y + z) % m) : x = y := by
  have k : ∀ w, w < m → ((w + z) % m + (m - z)) % m = w := by
    intro w hw
    rw [addModL hm, Nat.add_assoc, Nat.add_comm z (m - z), putBack hz, period _ _ hm, modSmall hw]
  have a := k x hx
  rw [h, k y hy] at a
  exact a.symm

theorem wrapSubExact {M a b : Nat} (hM : 0 < M) (hab : b ≤ a) (ha : a < M) : (M - b + a) % M = a - b := by
  have hb : b ≤ M := Nat.le_trans hab (Nat.le_of_lt ha)
  have x : (a - b) + (M - b + b) = M - b + ((a - b) + b) := by
    rw [Nat.add_comm (a - b) (M - b + b), Nat.add_assoc, Nat.add_comm b (a - b)]
  rw [putBack hb, putBack hab] at x
  rw [← x, period _ _ hM]
  exact modSmall (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)

/-! ## Carriers: anything that can be added up -/

class Tally (α : Type) where
  zero : α
  add : α → α → α
  assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  comm : ∀ a b : α, add a b = add b a
  zero_add : ∀ a : α, add zero a = a
  cancel : ∀ a b c : α, add a c = add b c → a = b

instance natTally : Tally Nat where
  zero := 0
  add := Nat.add
  assoc := Nat.add_assoc
  comm := Nat.add_comm
  zero_add := Nat.zero_add
  cancel := fun _ _ c h => addRightCancel c h

/-- A machine word type: `size` values, read as the whole numbers `0 … size - 1`; sums and
differences wrap around. -/
class Machine (W : Type) where
  size : Nat
  toNat : W → Nat
  toNat_lt : ∀ a : W, toNat a < size
  toNat_inj : ∀ a b : W, toNat a = toNat b → a = b
  add : W → W → W
  sub : W → W → W
  toNat_add : ∀ a b : W, toNat (add a b) = (toNat a + toNat b) % size
  toNat_sub : ∀ a b : W, toNat (sub a b) = (size - toNat b + toNat a) % size
  zero : W
  one : W
  toNat_zero : toNat zero = 0
  toNat_one : toNat one = 1
  lt : W → W → Prop
  decLt : ∀ a b : W, Decidable (lt a b)
  lt_iff : ∀ a b : W, lt a b ↔ toNat a < toNat b

instance {W : Type} [Machine W] (a b : W) : Decidable (Machine.lt a b) := Machine.decLt a b

theorem Machine.size_pos (W : Type) [Machine W] : 0 < Machine.size W :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (Machine.toNat_lt (Machine.zero : W))

/-- Words with wrapping addition can be added up like whole numbers. -/
instance machineTally {W : Type} [Machine W] : Tally W where
  zero := Machine.zero
  add := Machine.add
  assoc := fun a b c => Machine.toNat_inj _ _ (by
    rw [Machine.toNat_add, Machine.toNat_add, Machine.toNat_add, Machine.toNat_add]
    exact wrapAssoc (Machine.size_pos W) _ _ _)
  comm := fun a b => Machine.toNat_inj _ _ (by
    rw [Machine.toNat_add, Machine.toNat_add, Nat.add_comm])
  zero_add := fun a => Machine.toNat_inj _ _ (by
    rw [Machine.toNat_add, Machine.toNat_zero, Nat.zero_add]
    exact modSmall (Machine.toNat_lt a))
  cancel := fun a b c h => Machine.toNat_inj _ _ (by
    have k := congrArg Machine.toNat h
    rw [Machine.toNat_add, Machine.toNat_add] at k
    exact wrapCancel (Machine.size_pos W) (Machine.toNat_lt a) (Machine.toNat_lt b)
      (Nat.le_of_lt (Machine.toNat_lt c)) k)

theorem subAddW {W : Type} [Machine W] (x y : W) : Machine.add (Machine.sub x y) y = x := by
  apply Machine.toNat_inj
  have hy : Machine.toNat y ≤ Machine.size W := Nat.le_of_lt (Machine.toNat_lt y)
  rw [Machine.toNat_add, Machine.toNat_sub, addModL (Machine.size_pos W), Nat.add_assoc,
    Nat.add_comm (Machine.toNat x) (Machine.toNat y), ← Nat.add_assoc, putBack hy, Nat.add_comm,
    period _ _ (Machine.size_pos W), modSmall (Machine.toNat_lt x)]

instance : Machine UInt64 where
  size := 18446744073709551616
  toNat := UInt64.toNat
  toNat_lt := UInt64.toNat_lt
  toNat_inj := fun _ _ h => UInt64.toNat_inj.mp h
  add := fun a b => a + b
  sub := fun a b => a - b
  toNat_add := fun _ _ => rfl
  toNat_sub := fun _ _ => rfl
  zero := 0
  one := 1
  toNat_zero := rfl
  toNat_one := rfl
  lt := fun a b => a < b
  decLt := fun a b => inferInstanceAs (Decidable (a < b))
  lt_iff := fun _ _ => Iff.rfl

end HeatRing

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius.Transfer
open HeatRing WordRecoveryBasis
section

/-- A nonnegative scale with a unit, decidable strict comparison and subtraction
    that puts the amount back whenever the stock covers it. -/
class Scale (R : Type) [Tally R] where
  unit : R
  minus : R → R → R
  lt : R → R → Prop
  test : ∀ a b : R, Decidable (lt a b)
  floor : ∀ a : R, ¬ lt a Tally.zero
  restore : ∀ a p : R, (¬ lt a p) → Tally.add (minus a p) p = a

instance scaleNat : Scale Nat where
  unit := 1
  minus := Nat.sub
  lt := fun a b => a < b
  test := fun a b => inferInstanceAs (Decidable (a < b))
  floor := fun a => Nat.not_lt_of_ge (Nat.zero_le a)
  restore := fun _ _ h => putBack (Nat.le_of_not_lt h)

instance scaleW {W : Type} [Machine W] : Scale W where
  unit := Machine.one
  minus := Machine.sub
  lt := Machine.lt
  test := Machine.decLt
  floor := fun a h => by
    have d := (Machine.lt_iff a Machine.zero).mp h
    rw [Machine.toNat_zero] at d
    exact Nat.not_lt_of_ge (Nat.zero_le _) d
  restore := fun a p _ => subAddW a p

variable {R : Type} [Tally R] [Scale R]

instance (a b : R) : Decidable (Scale.lt a b) := Scale.test a b

/-- Commands 0 and 1 choose the dispensers. Other integral codes wait. -/
def pick (a b u : R) : R :=
  if Scale.lt u Scale.unit then a else if Scale.lt Scale.unit u then Tally.zero else b

/-- Reject an overfilled destination before subtracting its level from the cap. -/
def pulse (s d c q : R) : R :=
  if Scale.lt s q then Tally.zero else
  if Scale.lt c d then Tally.zero else
  if Scale.lt (Scale.minus c d) q then Tally.zero else q

def move (s d p : R) : R × R := (Scale.minus s p, Tally.add d p)

def step (a b c u : R) (z : R × R) : R × R :=
  move z.1 z.2 (pulse z.1 z.2 c (pick a b u))

def run (a b c : R) (z : R × R) (u : Nat → R) : Nat → R × R
  | 0 => z
  | k+1 => step a b c (u k) (run a b c z u k)

theorem balance_of_backing (s d p : R) (h : ¬ Scale.lt s p) :
    Tally.add (move s d p).1 (move s d p).2 = Tally.add s d := by
  change Tally.add (Scale.minus s p) (Tally.add d p) = _
  rw [Tally.comm d p, ← Tally.assoc, Scale.restore s p h]

end
end Frobenius.Transfer

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius.Transfer
open HeatRing WordRecoveryBasis
section

/-- Overfilled initial vessels may keep what they held, but may receive no more. -/
def high (d c : Nat) : Nat := if c < d then d else c

def Fits (s d c m : Nat) : Prop := m ≤ s ∧ m ≤ c - d

def Law (s d c m : Nat) : Prop :=
  (s - m) + (d + m) = s + d ∧ d + m ≤ high d c

theorem sub_empty {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  have e : b - b = 0 := by
    have k := subTail 0 b
    rw [Nat.zero_add] at k
    exact k
  exact Nat.le_antisymm (Nat.le_trans (Nat.sub_le_sub_right h b) (Nat.le_of_eq e)) (Nat.zero_le _)

theorem high_below {d c T : Nat} (l : d ≤ T) (r : c ≤ T) : high d c ≤ T := by
  unfold high
  by_cases h : c < d
  · rw [iteTrue h]
    exact l
  rw [iteFalse h]
  exact r

theorem room_iff {d c m : Nat} : m ≤ c-d ↔ d+m ≤ high d c := by
  unfold high
  by_cases h : c < d
  · rw [iteTrue h, sub_empty (Nat.le_of_lt h)]
    constructor
    · intro fit
      rw [Nat.le_antisymm fit (Nat.zero_le m)]
      exact Nat.le_refl _
    · intro fit
      have t := leSub (show m+d ≤ d by rw [Nat.add_comm]; exact fit)
      rw [sub_empty (Nat.le_refl d)] at t
      exact t
  rw [iteFalse h]
  constructor
  · intro fit
    rw [Nat.add_comm d]
    exact Nat.le_trans (Nat.add_le_add_right fit d)
      (Nat.le_of_eq (putBack (Nat.le_of_not_lt h)))
  · intro fit
    rw [Nat.add_comm d] at fit
    exact leSub fit

/-- The two guards are precisely conservation and the receiving bound. -/
theorem law_iff (s d c m : Nat) : Law s d c m ↔ Fits s d c m := by
  constructor
  · intro h
    have e := h.1
    rw [Nat.add_comm d m, ← Nat.add_assoc] at e
    have t := addRightCancel d e
    exact ⟨Nat.le_trans (Nat.le_add_left m (s-m)) (Nat.le_of_eq t), room_iff.mpr h.2⟩
  · intro h
    exact ⟨balance_of_backing (R:=Nat) s d m (Nat.not_lt_of_ge h.1), room_iff.mp h.2⟩

end
end Frobenius.Transfer

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius.Transfer
open HeatRing WordRecoveryBasis
section

variable {W : Type} [Machine W]

def readPair (z : W × W) : Nat × Nat :=
  (Machine.toNat z.1, Machine.toNat z.2)

def Exact (s d p : W) : Prop :=
  readPair (move s d p) = move (Machine.toNat s) (Machine.toNat d) (Machine.toNat p)

def limit (W : Type) [Machine W] : Nat := Machine.size W - 1

theorem upper (w : W) : Machine.toNat w ≤ limit W := leSub (Machine.toNat_lt w)

theorem limit_below (W : Type) [Machine W] : limit W < Machine.size W :=
  Nat.le_of_eq (putBack (show 1 ≤ Machine.size W from Machine.size_pos W))

theorem exact_remainder (s p : W) :
    Machine.toNat (Machine.sub s p) = Machine.toNat s - Machine.toNat p ↔
      Machine.toNat p ≤ Machine.toNat s := by
  rw [Machine.toNat_sub]
  constructor
  · intro h
    by_cases small : Machine.toNat s < Machine.toNat p
    · have hp := Machine.toNat_lt p
      have restore := putBack (Nat.le_of_lt hp)
      have lo : Machine.size W - Machine.toNat p + Machine.toNat s < Machine.size W :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left small _) (Nat.le_of_eq restore)
      rw [modSmall lo, sub_empty (Nat.le_of_lt small)] at h
      have vanish : Machine.size W - Machine.toNat p = 0 :=
        Nat.le_antisymm (Nat.le_trans (Nat.le_add_right _ (Machine.toNat s)) (Nat.le_of_eq h))
          (Nat.zero_le _)
      rw [vanish,Nat.zero_add] at restore
      exact False.elim ((Nat.not_le_of_lt hp) (Nat.le_of_eq restore.symm))
    exact Nat.le_of_not_lt small
  · intro h
    exact wrapSubExact (Machine.size_pos W) h (Machine.toNat_lt s)

theorem exact_inflow (d p : W) :
    Machine.toNat (Machine.add d p) = Machine.toNat d + Machine.toNat p ↔
      Machine.toNat d + Machine.toNat p < Machine.size W := by
  constructor
  · intro h
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq h.symm) (Machine.toNat_lt _)
  · intro h
    exact (Machine.toNat_add d p).trans (modSmall h)

theorem exact_iff_bounds (s d p : W) :
    Exact s d p ↔ Machine.toNat p ≤ Machine.toNat s ∧
      Machine.toNat d + Machine.toNat p < Machine.size W := by
  constructor
  · intro h
    exact ⟨(exact_remainder s p).mp (congrArg Prod.fst h),
      (exact_inflow d p).mp (congrArg Prod.snd h)⟩
  · intro h
    change (Machine.toNat (Machine.sub s p), Machine.toNat (Machine.add d p)) =
      (Machine.toNat s - Machine.toNat p, Machine.toNat d + Machine.toNat p)
    rw [(exact_remainder s p).mpr h.1, (exact_inflow d p).mpr h.2]

/-- At every representable capacity the physical law is equivalent to exact
    execution together with respect for that capacity on the machine. -/
theorem law_execution (s d p : W) (c : Nat) (hc : c < Machine.size W) :
    Law (Machine.toNat s) (Machine.toNat d) c (Machine.toNat p) ↔
      (Exact s d p ∧ Machine.toNat (move s d p).2 ≤ high (Machine.toNat d) c) := by
  constructor
  · intro h
    have cap : high (Machine.toNat d) c ≤ limit W :=
      high_below (upper d) (leSub hc)
    have z := (exact_iff_bounds s d p).mpr
      ⟨((law_iff _ _ _ _).mp h).1, Nat.lt_of_le_of_lt (Nat.le_trans h.2 cap) (limit_below W)⟩
    exact ⟨z,Nat.le_trans (Nat.le_of_eq (congrArg Prod.snd z)) h.2⟩
  · intro h
    apply (law_iff _ _ _ _).mpr
    exact ⟨((exact_iff_bounds s d p).mp h.1).1,
      room_iff.mpr (Nat.le_trans (Nat.le_of_eq (congrArg Prod.snd h.1).symm) h.2)⟩

end
end Frobenius.Transfer

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius.Transfer
open HeatRing WordRecoveryBasis
section

variable {W : Type} [Machine W]

theorem selected (x y v w : W) {X Y V K : Nat}
    (hx : Machine.toNat x=X) (hy : Machine.toNat y=Y)
    (hv : X < Y → Machine.toNat v=V) (hw : ¬ X < Y → Machine.toNat w=K) :
    Machine.toNat (if Machine.lt x y then v else w) = if X<Y then V else K := by
  have link := Machine.lt_iff x y
  rw [hx,hy] at link
  by_cases h : X < Y
  · rw [iteTrue h,iteTrue (link.mpr h)]
    exact hv h
  rw [iteFalse h, iteFalse (fun t => h (link.mp t))]
  exact hw h

end
end Frobenius.Transfer

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace TwinLink
open HeatRing WordRecoveryBasis Frobenius.Transfer
section

variable {n : Nat}

def prefixNodes (n : Nat) : (k : Nat) → k≤n → List (Fin n)
  | 0,_ => []
  | k+1,h => ⟨k,h⟩ :: prefixNodes n k (Nat.le_of_succ_le h)

def allNodes (n : Nat) : List (Fin n) := prefixNodes n n (Nat.le_refl _)

theorem prefix_appears (k : Nat) (h : k≤n) (i : Fin n) (lt : i.val<k) :
    i∈prefixNodes n k h := by
  induction k with
  | zero => exact (Nat.not_lt_zero _ lt).elim
  | succ k ih =>
    rw [prefixNodes]
    by_cases same : i.val=k
    · have e : i=(⟨k,h⟩ : Fin n) := Fin.ext same
      exact e.symm ▸ List.Mem.head _
    exact List.Mem.tail _ (ih _ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) same))

theorem node_appears (i : Fin n) : i∈allNodes n :=
  prefix_appears n (Nat.le_refl _) i i.isLt

end
end TwinLink

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace TwinLink
open HeatRing WordRecoveryBasis Frobenius.Transfer
section

def active (x : UInt64) : Bool := if x<1 then false else true

def bit : Bool → UInt64
  | false => 0
  | true => 1

theorem bit_active (b : Bool) : active (bit b)=b := by cases b <;> rfl

end
end TwinLink

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

noncomputable section
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace BitProof

private theorem halfFuel (f n : Nat) (hf : n<f) : Nat.div.go 2 (by decide) f n hf ≤ n := by
  induction f generalizing n with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hf)
  | succ f ih =>
    rw [Nat.div.go]
    split
    · rename_i h
      cases n with
      | zero => exact False.elim (Nat.not_succ_le_zero _ h)
      | succ n => cases n with
        | zero => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h))
        | succ m => exact Nat.succ_le_succ (Nat.le_succ_of_le (ih m _))
    · exact Nat.zero_le _

private theorem halfLt {n : Nat} (h : n ≠ 0) : n/2<n := by
  cases n with
  | zero => exact False.elim (h rfl)
  | succ n =>
    change Nat.div (n+1) 2 < n+1
    unfold Nat.div
    change Nat.div.go 2 (by decide) (n+2) (n+1) (Nat.lt_succ_self _) < n+1
    rw [Nat.div.go]
    split
    · rename_i hk
      cases n with
      | zero => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hk))
      | succ m => exact Nat.succ_le_succ (Nat.succ_le_succ (halfFuel _ m _))
    · exact Nat.zero_lt_succ _

private def bitwiseCore (f : Bool→Bool→Bool) : ((_ : Nat) ×' Nat) → Nat :=
  WellFounded.Nat.fix (motive := fun _ => Nat)
    (fun p : (_ : Nat) ×' Nat => PSigma.casesOn p (fun x _ => x))
    (fun s next =>
      PSigma.casesOn
        (motive := fun p => ((q : (_ : Nat) ×' Nat) →
          (PSigma.casesOn (motive := fun _ => Nat) q fun x _ => x) < (PSigma.casesOn (motive := fun _ => Nat) p fun x _ => x) → Nat) → Nat)
        s (fun n m recur =>
          if hn : n=0 then (if _ : f false true=true then m else 0)
          else if _ : m=0 then (if _ : f true false=true then n else 0)
          else
            let r := recur ⟨n/2,m/2⟩ (halfLt hn)
            if _ : f (decide (n%2=1)) (decide (m%2=1))=true then r+r+1 else r+r) next)
private def bitwise (f : Bool→Bool→Bool) (n m : Nat) : Nat := bitwiseCore f ⟨n,m⟩

private def get (x i : Nat) : Bool := bitwise and 1 (x >>> i) != 0
end BitProof
namespace BasicFinite
private theorem allRule {α : Type} {p : α → Bool} : ∀ {xs : List α}, xs.all p=true ↔ ∀ x, x ∈ xs → p x=true
  | [] => ⟨(fun _ _ h => nomatch h),fun _ => rfl⟩
  | x::xs => by
    constructor
    · intro yes y belongs
      have ⟨h,t⟩ := (andRule _ _).mp yes
      cases belongs with
      | head => exact h
      | tail _ hy => exact allRule.mp t y hy
    · intro good
      exact (andRule _ _).mpr ⟨good x (.head _),allRule.mpr (fun z hz => good z (.tail _ hz))⟩
end BasicFinite

end

namespace ResilientCuts

noncomputable def hit (x i : Nat) : Bool := BitProof.get x i
noncomputable def cap (x y : Nat) : Nat := BitProof.bitwise and x y

theorem cap_half {x : Nat} (h : x ≠ 0) : x/2<x := BitProof.halfLt h

theorem either_true (a b : Bool) : (a || b)=true ↔ a=true ∨ b=true :=
  BasicFinite.orRule a b

noncomputable def finiteCheck {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    Decidable (∃ i, p i) := SearchFacts.existsFin p

end ResilientCuts

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ResilientCuts
open HeatRing WordRecoveryBasis TwinLink
noncomputable section

variable {A : Type} (height : A → Nat)

abbrev Body (height : A → Nat) := (x : A) → ((y : A) → height y < height x → Nat) → Nat

def Pointwise (b : Body height) : Prop :=
  ∀ x f g, (∀ y h, f y h = g y h) → b x f = b x g

theorem same_fuel (b : Body height) (stable : Pointwise height b)
    (i j : Nat) (x : A) (hi : height x<i) (hj : height x<j) :
    WellFounded.Nat.fix.go (motive := fun _ => Nat) height b i x hi =
    WellFounded.Nat.fix.go (motive := fun _ => Nat) height b j x hj := by
  induction i generalizing x j with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ i ih =>
    cases j with
    | zero => exact False.elim (Nat.not_lt_zero _ hj)
    | succ j =>
      apply stable x
      intro y h
      exact ih j y _ _

theorem pointwise_unroll (b : Body height) (stable : Pointwise height b) (x : A) :
    WellFounded.Nat.fix (motive := fun _ => Nat) height b x =
      b x (fun y _ => WellFounded.Nat.fix (motive := fun _ => Nat) height b y) := by
  have bound (z : A) : height z < WellFounded.Nat.eager (height z + 1) := by
    rw [WellFounded.Nat.eager_eq]
    exact Nat.lt_succ_self _
  refine Eq.trans (same_fuel height b stable _ (height x+1) x (bound x)
    (Nat.lt_succ_self _)) ?_
  apply stable x
  intro y h
  exact same_fuel height b stable _ _ y h (bound y)

end
end ResilientCuts

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ResilientCuts
open HeatRing WordRecoveryBasis TwinLink
noncomputable section

abbrev Twin := (_ : Nat) ×' Nat

def heightBit (p : Twin) : Nat := PSigma.casesOn p fun x _ => x

def pari (x : Nat) : Bool := decide (x%2 = 1)

def pairStep : Body heightBit :=
  fun s next =>
    PSigma.casesOn
      (motive := fun p => ((q : Twin) → heightBit q < heightBit p → Nat) → Nat)
      s (fun n m recur =>
        if hn : n=0 then (if _ : and false true=true then m else 0)
        else if _ : m=0 then (if _ : and true false=true then n else 0)
        else
          let r := recur ⟨n/2,m/2⟩ (cap_half hn)
          if _ : and (pari n) (pari m)=true then r+r+1 else r+r) next

def bitN (t : Bool) : Nat := if t=true then 1 else 0

def attach (u : Nat) (t : Bool) : Nat := u+u+bitN t

theorem independent_pair : Pointwise heightBit pairStep := by
  rintro ⟨x,y⟩ f g agree
  change dite _ _ _ = dite _ _ _
  split
  · rfl
  split
  · rfl
  rename_i pos _
  rw [agree ⟨x/2,y/2⟩ (cap_half pos)]

theorem pair_formula (x y : Nat) :
    cap x y=WellFounded.Nat.fix (motive := fun _ => Nat) heightBit pairStep ⟨x,y⟩ := rfl

theorem unroll_pair (x y : Nat) :
    cap x y = if x=0 then 0 else if y=0 then 0 else
        attach (cap (x/2) (y/2)) (pari x && pari y) := by
  rw [pair_formula,pointwise_unroll heightBit pairStep independent_pair]
  change dite _ _ _ = _
  split
  next => rfl
  next =>
    split
    next => rfl
    next =>
      rw [pair_formula]
      unfold attach bitN
      split <;> rfl

theorem cap_zero_left (x : Nat) : cap 0 x=0 := by
  rw [unroll_pair,iteTrue rfl]

theorem cap_zero_right (x : Nat) : cap x 0=0 := by
  rw [unroll_pair,iteTrue rfl]
  split <;> rfl

end
end ResilientCuts

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ResilientCuts
open HeatRing WordRecoveryBasis TwinLink
noncomputable section

theorem half_stable (a b x : Nat) (ha : x<a) (hb : x<b) :
    Nat.div.go 2 (by decide) a x ha = Nat.div.go 2 (by decide) b x hb := by
  induction a generalizing b x with
  | zero => exact False.elim (Nat.not_lt_zero _ ha)
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero _ hb)
    | succ b =>
      rw [Nat.div.go,Nat.div.go]
      split
      · exact congrArg Nat.succ (ih b _ _ _)
      rfl

theorem half_step (x : Nat) : (x+2)/2=x/2+1 := by
  change Nat.div (x+2) 2=Nat.div x 2+1
  unfold Nat.div
  change Nat.div.go 2 (by decide) (x+3) (x+2) (Nat.lt_succ_self _)=
    Nat.div.go 2 (by decide) (x+1) x (Nat.lt_succ_self _)+1
  rw [Nat.div.go]
  split
  · exact congrArg Nat.succ (half_stable _ _ _ _ _)
  next h => exact (h (Nat.le_add_left _ _)).elim

theorem pari_step (x : Nat) : pari (x+2)=pari x := by
  unfold pari
  rw [period x 2 (by decide)]

theorem duplicate_sum (x : Nat) : (x+1)+(x+1)=(x+x)+2 := by
  rw [Nat.add_succ,Nat.succ_add]

theorem attach_step (x : Nat) (b : Bool) : attach (x+1) b=attach x b+2 := by
  unfold attach
  rw [duplicate_sum,Nat.add_right_comm]

theorem half_attach (x : Nat) (b : Bool) : attach x b/2=x := by
  induction x with
  | zero => cases b <;> rfl
  | succ x ih => rw [attach_step,half_step,ih]

theorem pari_attach (x : Nat) (b : Bool) : pari (attach x b)=b := by
  induction x with
  | zero => cases b <;> rfl
  | succ x ih => rw [attach_step,pari_step,ih]

theorem attach_parts (x : Nat) : attach (x/2) (pari x)=x := by
  have pair (x : Nat) : attach (x/2) (pari x)=x ∧
      attach ((x+1)/2) (pari (x+1))=x+1 := by
    induction x with
    | zero => exact ⟨rfl,rfl⟩
    | succ x ih =>
      refine ⟨ih.2,?_⟩
      change attach ((x+2)/2) (pari (x+2))=x+2
      rw [half_step,pari_step,attach_step,ih.1]
  exact (pair x).1

end
end ResilientCuts

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ResilientCuts
open HeatRing WordRecoveryBasis TwinLink
noncomputable section

theorem cap_parts (x y : Nat) :
    cap x y=attach (cap (x/2) (y/2)) (pari x && pari y) := by
  by_cases a : x=0
  · rw [a,cap_zero_left]
    change 0=attach (cap 0 (y/2)) false
    rw [cap_zero_left]
    rfl
  by_cases b : y=0
  · rw [b,cap_zero_right]
    change 0=attach (cap (x/2) 0) (pari x && false)
    rw [cap_zero_right]
    cases pari x <;> rfl
  rw [unroll_pair,iteFalse a,iteFalse b]

theorem half_cap (x y : Nat) : cap x y / 2=cap (x/2) (y/2) := by
  rw [cap_parts,half_attach]

theorem pari_cap (x y : Nat) : pari (cap x y)=(pari x && pari y) := by
  rw [cap_parts,pari_attach]

theorem cap_unit (x : Nat) : cap 1 x=bitN (pari x) := by
  rw [cap_parts]
  change attach (cap 0 (x/2)) (true && pari x) = _
  rw [cap_zero_left]
  cases pari x <;> rfl

theorem hit_shift (x i : Nat) : hit x i=pari (x >>> i) := by
  change (cap 1 (x >>> i) != 0)=_
  rw [cap_unit]
  cases pari (x >>> i) <;> rfl

theorem hit_low (x : Nat) : hit x 0=pari x := by rw [hit_shift,Nat.shiftRight_zero]

theorem shift_halve (x i : Nat) : x >>> (i+1)=(x/2) >>> i := by
  induction i with
  | zero => rw [Nat.shiftRight_succ,Nat.shiftRight_zero,Nat.shiftRight_zero]
  | succ i ih =>
    rw [Nat.shiftRight_succ x (i+1),ih,Nat.shiftRight_succ (x/2) i]

theorem hit_next (x i : Nat) : hit x (i+1)=hit (x/2) i := by
  rw [hit_shift,shift_halve,hit_shift]

theorem hit_cap (x y i : Nat) : hit (cap x y) i=(hit x i && hit y i) := by
  induction i generalizing x y with
  | zero => rw [hit_low,pari_cap,hit_low,hit_low]
  | succ i ih => rw [hit_next,half_cap,ih,hit_next,hit_next]

end
end ResilientCuts

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ResilientCuts
open HeatRing WordRecoveryBasis TwinLink
noncomputable section

def encodeMask : Nat → (Nat → Bool) → Nat
  | 0,_ => 0
  | n+1,p => attach (encodeMask n (fun i => p (i+1))) (p 0)

theorem power_next (n : Nat) : 2^(n+1)=2^n+2^n := by
  rw [Nat.pow_succ,Nat.mul_succ,Nat.mul_one]

theorem attach_limit {m x : Nat} (h : x<m) (b : Bool) : attach x b<m+m := by
  have one : bitN b≤1 := by cases b <;> decide
  have slope := Nat.add_le_add h h
  change x.succ+x.succ≤m+m at slope
  rw [duplicate_sum] at slope
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left one (x+x)) slope

theorem encode_small (n : Nat) (p : Nat → Bool) : encodeMask n p<2^n := by
  induction n generalizing p with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    rw [encodeMask,power_next]
    exact attach_limit (ih _) _

theorem encode_hit (n : Nat) (p : Nat → Bool) (i : Nat) (h : i<n) :
    hit (encodeMask n p) i=p i := by
  induction n generalizing p i with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    rw [encodeMask]
    cases i with
    | zero => rw [hit_low,pari_attach]
    | succ i =>
      rw [hit_next,half_attach]
      exact ih _ _ (Nat.lt_of_succ_lt_succ h)

theorem half_limit {x n : Nat} (h : x<2^(n+1)) : x/2<2^n := by
  rw [power_next] at h
  apply Nat.lt_of_not_ge
  intro wrong
  have le : x/2+x/2≤x := by
    exact Nat.le_trans (Nat.le_add_right _ (bitN (pari x))) (Nat.le_of_eq (attach_parts x))
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.add_le_add wrong wrong) le) h

theorem zero_limit_mask (x : Nat) (h : x<2^0) : x=0 :=
  Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.zero_le _)

theorem cap_limit {x n : Nat} (h : x<2^n) (y : Nat) : cap x y<2^n := by
  induction n generalizing x y with
  | zero => rw [zero_limit_mask x h,cap_zero_left]; exact Nat.zero_lt_succ _
  | succ n ih =>
    rw [cap_parts,power_next]
    exact attach_limit (ih (half_limit h) _) _

theorem bits_inj {x y n : Nat} (small : x<2^n) (tiny : y<2^n)
    (same : ∀ i, i<n → hit x i=hit y i) : x=y := by
  induction n generalizing x y with
  | zero => exact (zero_limit_mask x small).trans (zero_limit_mask y tiny).symm
  | succ n ih =>
    have bottom := same 0 (Nat.zero_lt_succ _)
    rw [hit_low,hit_low] at bottom
    have top := ih (half_limit small) (half_limit tiny) (fun i h => by
      have fromNext := same (i+1) (Nat.succ_lt_succ h)
      rw [hit_next,hit_next] at fromNext
      exact fromNext)
    refine (attach_parts x).symm.trans ?_
    rw [top,bottom,attach_parts]

end
end ResilientCuts

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ResilientCuts
open HeatRing WordRecoveryBasis TwinLink
noncomputable section

variable {n : Nat} {s c : Nat}

abbrev Live (c : Nat) (x : Fin n) : Prop := hit c x.val=false
abbrev Held (c : Nat) (x : Fin n) : Prop := hit c x.val=true

def More (n c s : Nat) : Prop := ∀ i : Fin n, Live c i → Live s i

def Extra (c s : Nat) (x : Fin n) : Prop := Held c x ∧ Live s x

theorem flip_bool {b : Bool} (h : ¬b=true) : b=false := by
  cases b with
  | false => rfl
  | true => exact (h rfl).elim

theorem true_bool {b : Bool} (h : ¬b=false) : b=true := by
  cases b with
  | false => exact (h rfl).elim
  | true => rfl

theorem impossible_pair {x : Fin n} (yes : Held c x) (no : Live c x) : False :=
  Bool.noConfusion (yes.symm.trans no)

theorem no_change {u v : Bool} : (u && v)=u ↔ (v=false → u=false) := by
  cases u <;> cases v <;> decide

theorem pin_subset (tiny : s<2^n) : cap s c=s ↔ More n c s := by
  constructor
  · intro eq i
    have same := congrArg (fun z => hit z i.val) eq
    change hit (cap s c) _ = _ at same
    rw [hit_cap] at same
    exact no_change.mp same
  intro long
  exact bits_inj (cap_limit tiny c) tiny (fun i h => by
    rw [hit_cap]
    exact no_change.mpr (long ⟨i,h⟩))

theorem witness_extra (tiny : s<2^n) (small : c<2^n)
    (change : s≠c) (more : More n c s) : ∃ x : Fin n, Extra c s x := by
  letI : DecidablePred (fun x : Fin n => Extra c s x) :=
    fun x => inferInstanceAs (Decidable (Held c x ∧ Live s x))
  letI : Decidable (∃ x : Fin n, Extra c s x) := finiteCheck _
  apply Decidable.byContradiction
  intro without
  apply change
  apply bits_inj tiny small
  intro i hi
  let t : Fin n := ⟨i,hi⟩
  by_cases a : hit c i=false
  · exact (more t a).trans a.symm
  have b := true_bool a
  exact (true_bool (b := hit s i) (fun h => without ⟨t,b,h⟩)).trans b.symm

end
end ResilientCuts

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ResilientCuts
open HeatRing WordRecoveryBasis TwinLink
noncomputable section

theorem refl_pair : ∀ i : Nat, Nat.beq i i=true
  | 0 => rfl
  | n+1 => refl_pair n

theorem refl_beq (i : Nat) : (i==i)=true := by
  first
  | exact refl_pair i
  | exact decide_eq_true (rfl : i=i)

theorem eq_beq {i j : Nat} : (i==j)=true ↔ i=j := by
  refine ⟨?_,fun e => e ▸ refl_beq _⟩
  first
  | exact Nat.eq_of_beq_eq_true
  | exact of_decide_eq_true

theorem bool_ext {x y : Bool} (same : x=true ↔ y=true) : x=y := by
  by_cases a : x=true
  · exact a.trans (same.mp a).symm
  exact (flip_bool a).trans (flip_bool (fun h => a (same.mpr h))).symm

end
end ResilientCuts

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ResilientCuts
open HeatRing WordRecoveryBasis TwinLink
noncomputable section

theorem one_bit (p : Bool) : bit p=1 ↔ p=true := by
  cases p <;> decide

end
end ResilientCuts

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ResilientCuts
open HeatRing WordRecoveryBasis TwinLink
noncomputable section

variable {n g k : Nat}

theorem choose_cons (p : Nat → Bool) (x : Nat) (xs : List Nat) :
    (x::xs).filter p = if p x then x :: xs.filter p else xs.filter p := by
  rw [List.filter]
  cases p x <;> rfl

end
end ResilientCuts

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

noncomputable section
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
local instance (priority := high) memberTriples {α : Type} [DecidableEq α] (a : α) (xs : List α) :
    Decidable (a∈xs) := SearchFacts.membership a xs
local instance andTriples : AndOp Nat := ⟨BitProof.bitwise and⟩
/-! Erdős 794. Harris's nine-vertex hypergraph consists of the 27 transversal
triples of a three-part partition and one entire part. Subsets use vertex masks. -/
namespace HarrisHypergraph

noncomputable def vertices (n mask : Nat) : List Nat :=
  (List.range n).filter (fun i => (BitProof.get mask) i)

noncomputable def edge (m : Nat) : Bool :=
  m == 7 || ((List.range 3).all (fun i => ((m >>> (3*i)) &&& 7) ∈ [1,2,4]))

noncomputable def edges : List Nat := (List.range 512).filter edge

noncomputable def spanned (es : List Nat) (mask : Nat) : Nat :=
  (es.filter (fun e => e &&& mask == e)).length

noncomputable def subgraph (n : Nat) (es : List Nat) (v e : Nat) : Prop :=
  ∃ s : Fin (2^n), (vertices n s.val).length = v ∧ e ≤ spanned es s.val

end HarrisHypergraph
end

namespace Frobenius.Transfer
open HeatRing WordRecoveryBasis
section
variable {R : Type} [Tally R] [Scale R]

theorem backed (s d c q : R) : ¬ Scale.lt s (pulse s d c q) := by
  unfold pulse
  by_cases h : Scale.lt s q
  · rw [iteTrue h]
    exact Scale.floor s
  rw [iteFalse h]
  by_cases v : Scale.lt c d
  · rw [iteTrue v]
    exact Scale.floor s
  rw [iteFalse v]
  by_cases m : Scale.lt (Scale.minus c d) q
  · rw [iteTrue m]
    exact Scale.floor s
  rw [iteFalse m]
  exact h

theorem high_both (d c : Nat) : d ≤ high d c ∧ c ≤ high d c := by
  unfold high
  by_cases h : c < d
  · rw [iteTrue h]
    exact ⟨Nat.le_refl _,Nat.le_of_lt h⟩
  rw [iteFalse h]
  exact ⟨Nat.le_of_not_lt h,Nat.le_refl _⟩

theorem supply (s d c q : Nat) : Fits s d c (pulse s d c q) := by
  refine ⟨Nat.le_of_not_lt (backed s d c q),?_⟩
  change (if s < q then 0 else if c < d then 0 else if c-d < q then 0 else q) ≤ c-d
  by_cases a : s < q
  · rw [iteTrue a]
    exact Nat.zero_le _
  rw [iteFalse a]
  by_cases b : c < d
  · rw [iteTrue b]
    exact Nat.zero_le _
  rw [iteFalse b]
  by_cases e : c-d < q
  · rw [iteTrue e]
    exact Nat.zero_le _
  rw [iteFalse e]
  exact Nat.le_of_not_lt e

theorem actual_law (s d c q : Nat) : Law s d c (pulse s d c q) :=
  (law_iff s d c _).mpr (supply s d c q)

theorem on_request {s d c q : Nat} (h : Fits s d c q) : pulse s d c q=q := by
  change (if s < q then 0 else if c < d then 0 else if c-d < q then 0 else q) = q
  rw [iteFalse (Nat.not_lt_of_ge h.1)]
  by_cases e : c < d
  · rw [iteTrue e]
    have t := h.2
    rw [sub_empty (Nat.le_of_lt e)] at t
    exact Nat.le_antisymm (Nat.zero_le q) t
  rw [iteFalse e, iteFalse (Nat.not_lt_of_ge h.2)]

theorem overfull_stops {s d c : Nat} (h : c < d) (q : Nat) : pulse s d c q=0 := by
  have t := (supply s d c q).2
  rw [sub_empty (Nat.le_of_lt h)] at t
  exact Nat.le_antisymm t (Nat.zero_le _)

theorem add_dose {s d c m p : Nat} (l : Fits s d c m) (r : Fits (s-m) (d+m) c p) :
    Fits s d c (m+p) := by
  constructor
  · rw [Nat.add_comm m]
    exact Nat.le_trans (Nat.add_le_add_right r.1 m) (Nat.le_of_eq (putBack l.1))
  · apply room_iff.mpr
    rw [← Nat.add_assoc]
    exact Nat.le_trans (room_iff.mp r.2) (high_below (room_iff.mp l.2) (high_both d c).2)

theorem split_dose {s d c m p : Nat} (h : Fits s d c (m+p)) :
    Fits s d c m ∧ Fits (s-m) (d+m) c p := by
  have f : Fits s d c m :=
    ⟨Nat.le_trans (Nat.le_add_right m p) h.1,Nat.le_trans (Nat.le_add_right m p) h.2⟩
  refine ⟨f, leSub (show p+m ≤ s by rw [Nat.add_comm]; exact h.1), room_iff.mpr ?_⟩
  have z := room_iff.mp h.2
  rw [← Nat.add_assoc] at z
  exact Nat.le_trans z (high_below (Nat.le_trans (Nat.le_add_right d m)
    (high_both (d+m) c).1) (high_both (d+m) c).2)

theorem two_draws {s d c m p : Nat} (f : Fits s d c (m+p)) :
    s-m-p=s-(m+p) := by
  have r := split_dose f
  have e : (s-m-p)+(m+p)=s := by
    rw [Nat.add_comm m, ← Nat.add_assoc, putBack r.2.1, putBack r.1.1]
  exact (subTail (s-m-p) (m+p)).symm.trans (congrArg (fun x => x-(m+p)) e)

theorem zero_dose (s d c : Nat) : Fits s d c 0 := ⟨Nat.zero_le _,Nat.zero_le _⟩

variable {W : Type} [Machine W]

/-- The receiver test happens before reading its remaining room.
    This is essential when the initial level already exceeds the cap. -/
theorem pulse_read (s d c q : W) :
    Machine.toNat (pulse s d c q)=
      pulse (Machine.toNat s) (Machine.toNat d) (Machine.toNat c) (Machine.toNat q) := by
  change Machine.toNat (if Machine.lt s q then Machine.zero else
    if Machine.lt c d then Machine.zero else
    if Machine.lt (Machine.sub c d) q then Machine.zero else q) =
    if Machine.toNat s < Machine.toNat q then 0 else
    if Machine.toNat c < Machine.toNat d then 0 else
    if Machine.toNat c - Machine.toNat d < Machine.toNat q then 0 else Machine.toNat q
  apply selected _ _ _ _ rfl rfl (fun _ => Machine.toNat_zero)
  intro _
  apply selected _ _ _ _ rfl rfl (fun _ => Machine.toNat_zero)
  intro h
  exact selected _ _ _ _ ((exact_remainder c d).mpr (Nat.le_of_not_lt h)) rfl
    (fun _ => Machine.toNat_zero) (fun _ => rfl)

end
end Frobenius.Transfer

namespace PulseTriples
open ResilientCuts HarrisHypergraph

theorem row_mem {α : Type} {p : α → Bool} {xs : List α} :
    xs.all p=true ↔ ∀ x, x ∈ xs → p x=true := BasicFinite.allRule

theorem selected_count (es : List Nat) (m : Nat) :
    spanned es m=(es.filter (fun e => cap e m == e)).length := rfl

end PulseTriples

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseTriples
open HeatRing WordRecoveryBasis Frobenius.Transfer HarrisHypergraph ResilientCuts TwinLink
noncomputable section

variable {R : Type} [Tally R] [Scale R]

def offer (e q s d c : R) : R :=
  if Scale.lt e Scale.unit then Tally.zero else pulse s d c q

def process (e q c : R) (z : R × R) : R × R :=
  move z.1 z.2 (offer e q z.1 z.2 c)

def timeline (g u b : Nat → R) (z : R × R) : Nat → R × R
  | 0 => z
  | t+1 => process (g t) (u t) (b t) (timeline g u b z t)

def receipt (g u b : Nat → R) (z : R × R) (t : Nat) : R :=
  let v := timeline g u b z t
  offer (g t) (u t) v.1 v.2 (b t)

def paid (g u b : Nat → R) (z : R × R) : Nat → R
  | 0 => Tally.zero
  | t+1 => Tally.add (paid g u b z t) (receipt g u b z t)

theorem covered (e q s d c : R) : ¬ Scale.lt s (offer e q s d c) := by
  unfold offer
  by_cases h : Scale.lt e Scale.unit
  · rw [iteTrue h]
    exact Scale.floor _
  rw [iteFalse h]
  exact backed _ _ _ _

theorem single_balance (e q c : R) (z : R × R) :
    Tally.add (process e q c z).1 (process e q c z).2 = Tally.add z.1 z.2 :=
  balance_of_backing _ _ _ (covered e q z.1 z.2 c)

theorem all_balance (g u b : Nat → R) (z : R × R) (t : Nat) :
    Tally.add (timeline g u b z t).1 (timeline g u b z t).2 = Tally.add z.1 z.2 := by
  induction t with
  | zero => rfl
  | succ t ih => exact (single_balance _ _ _ _).trans ih

theorem step_receipt (g u b : Nat → R) (z : R × R) (t : Nat) :
    let v := timeline g u b z t
    let w := timeline g u b z (t+1)
    let p := receipt g u b z t
    Tally.add w.1 p=v.1 ∧ w.2=Tally.add v.2 p := by
  exact ⟨Scale.restore _ _ (covered _ _ _ _ _),rfl⟩

theorem totals (g u b : Nat → R) (z : R × R) (t : Nat) :
    let v := timeline g u b z t
    let p := paid g u b z t
    Tally.add v.1 p=z.1 ∧ v.2=Tally.add z.2 p := by
  induction t with
  | zero =>
    exact ⟨(Tally.comm _ _).trans (Tally.zero_add _),
      ((Tally.comm _ _).trans (Tally.zero_add _)).symm⟩
  | succ t ih =>
    have step := step_receipt g u b z t
    dsimp only
    rw [paid]
    constructor
    · rw [Tally.comm (paid g u b z t),← Tally.assoc,step.1]
      exact ih.1
    rw [step.2,ih.2,Tally.assoc]

theorem same_received (g u b : Nat → R) (z : R × R) (t : Nat) (r : R) :
    paid g u b z t=r ↔ (timeline g u b z t).2=Tally.add z.2 r := by
  have out := (totals g u b z t).2
  constructor
  · intro h
    rw [h] at out
    exact out
  intro h
  exact Tally.cancel _ _ z.2 ((Tally.comm _ _).trans
    (out.symm.trans (h.trans (Tally.comm _ _))))

theorem replay_initial (g u b g' u' b' : Nat → R) (z z' : R × R) (t r : Nat)
    (last : timeline g u b z t=timeline g' u' b' z' r)
    (amount : paid g u b z t=paid g' u' b' z' r) : z=z' := by
  have a := (totals g u b z t).1
  have b0 := (totals g u b z t).2
  rw [last,amount] at a b0
  have f := (totals g' u' b' z' r).1
  have s := (totals g' u' b' z' r).2
  exact Prod.ext (a.symm.trans f) (Tally.cancel _ _ _ (b0.symm.trans s))

theorem restart (g u b : Nat → R) (z : R × R) (s t : Nat) :
    timeline g u b z (s+t)=timeline (fun i => g (s+i))
      (fun i => u (s+i)) (fun i => b (s+i)) (timeline g u b z s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change process _ _ _ (timeline g u b z (s+t)) = _
    rw [ih]
    rfl

end
end PulseTriples

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseTriples
open HeatRing WordRecoveryBasis Frobenius.Transfer HarrisHypergraph ResilientCuts TwinLink
noncomputable section

variable {e q s d c : Nat}

theorem offer_law (e q s d c : Nat) : Law s d c (offer e q s d c) := by
  change Law s d c (if e<1 then 0 else pulse s d c q)
  by_cases off : e<1
  · rw [iteTrue off]
    exact (law_iff _ _ _ _).mpr (zero_dose _ _ _)
  rw [iteFalse off]
  exact actual_law _ _ _ _

theorem offer_fits (e q s d c : Nat) : Fits s d c (offer e q s d c) :=
  (law_iff _ _ _ _).mp (offer_law e q s d c)

theorem sent_or_idle (e q s d c : Nat) :
    offer e q s d c=0 ∨ offer e q s d c=q := by
  change (if e<1 then 0 else pulse s d c q)=0 ∨
    (if e<1 then 0 else pulse s d c q)=q
  by_cases off : e<1
  · exact .inl (iteTrue off _ _)
  rw [iteFalse off]
  unfold pulse
  split
  · exact .inl rfl
  split
  · exact .inl rfl
  split
  · exact .inl rfl
  exact .inr rfl

theorem granted (pos : 0<q) :
    offer e q s d c=q ↔ 0<e ∧ Fits s d c q := by
  constructor
  · intro full
    have ready := offer_fits e q s d c
    rw [full] at ready
    refine ⟨?_,ready⟩
    by_cases h : e<1
    · change (if e<1 then 0 else pulse s d c q)=q at full
      rw [iteTrue h] at full
      exact (Nat.not_lt_of_ge (Nat.le_of_eq full.symm) pos).elim
    exact Nat.le_of_not_lt h
  rintro ⟨on,ready⟩
  change (if e<1 then 0 else pulse s d c q)=q
  rw [iteFalse (Nat.not_lt_of_ge on)]
  exact on_request ready

theorem blocked (no : ¬Fits s d c q) (e : Nat) : offer e q s d c=0 := by
  rcases sent_or_idle e q s d c with done|full
  · exact done
  have feasible := offer_fits e q s d c
  rw [full] at feasible
  exact (no feasible).elim

theorem high_start (over : c<d) (e q : Nat) : offer e q s d c=0 := by
  change (if e<1 then 0 else pulse s d c q)=0
  rw [overfull_stops over]
  split <;> rfl

theorem stored (g u b : Nat → Nat) (z : Nat × Nat) (t : Nat) :
    let a := timeline g u b z t
    let m := receipt g u b z t
    Law a.1 a.2 (b t) m ∧ a.2≤(timeline g u b z (t+1)).2 ∧
      (timeline g u b z (t+1)).1≤a.1 :=
  ⟨offer_law _ _ _ _ _,Nat.le_add_right _ _,Nat.sub_le _ _⟩

theorem paid_out (g u b : Nat → Nat) (z : Nat × Nat) (t : Nat) :
    (timeline g u b z t).2-z.2=paid g u b z t ∧
    (timeline g u b z t).1=z.1-paid g u b z t := by
  have ⟨a,b0⟩ := totals g u b z t
  change (timeline g u b z t).1 + paid g u b z t = z.1 at a
  change (timeline g u b z t).2 = z.2 + paid g u b z t at b0
  constructor
  · rw [b0,Nat.add_comm,subTail]
  exact (subTail _ (paid g u b z t)).symm.trans
    (congrArg (fun x => x-paid g u b z t) a)

theorem elapsed_fit (g u : Nat → Nat) (c : Nat) (z : Nat × Nat) (t : Nat) :
    Fits z.1 z.2 c (paid g u (fun _ => c) z t) := by
  induction t with
  | zero => exact zero_dose _ _ _
  | succ t ih =>
    rw [paid]
    apply add_dose ih
    have first := (paid_out g u (fun _ => c) z t).2
    have second := (totals g u (fun _ => c) z t).2
    change _ = z.2 + _ at second
    rw [← first,← second]
    exact offer_fits _ _ _ _ _

theorem elapsed_law (g u : Nat → Nat) (c : Nat) (z : Nat × Nat) (t : Nat) :
    Law z.1 z.2 c (paid g u (fun _ => c) z t) :=
  (law_iff _ _ _ _).mpr (elapsed_fit g u c z t)

end
end PulseTriples

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseTriples
open HeatRing WordRecoveryBasis Frobenius.Transfer HarrisHypergraph ResilientCuts TwinLink
noncomputable section

variable {W : Type} [Machine W]

def unpack (u : Nat → W) : Nat → Nat := fun t => Machine.toNat (u t)

theorem offer_read (e q s d c : W) :
    Machine.toNat (offer e q s d c)=offer (Machine.toNat e) (Machine.toNat q)
      (Machine.toNat s) (Machine.toNat d) (Machine.toNat c) := by
  change Machine.toNat (if Machine.lt e Machine.one then Machine.zero else pulse s d c q)=
    if Machine.toNat e<1 then 0 else
      pulse (Machine.toNat s) (Machine.toNat d) (Machine.toNat c) (Machine.toNat q)
  exact selected _ _ _ _ rfl Machine.toNat_one (fun _ => Machine.toNat_zero)
    (fun _ => pulse_read s d c q)

theorem offer_physical (e q s d c : W) :
    Law (Machine.toNat s) (Machine.toNat d) (Machine.toNat c)
      (Machine.toNat (offer e q s d c)) := by
  rw [offer_read]
  exact offer_law _ _ _ _ _

theorem offer_machine (e q s d c : W) :
    Exact s d (offer e q s d c) ∧
    Machine.toNat (process e q c (s,d)).2 ≤ high (Machine.toNat d) (Machine.toNat c) :=
  (law_execution _ _ _ _ (Machine.toNat_lt c)).mp (offer_physical e q s d c)

theorem arithmetic (e q s d c : W) :
    Machine.toNat (offer e q s d c)≤Machine.toNat s ∧
    Machine.toNat d+Machine.toNat (offer e q s d c)<Machine.size W :=
  (exact_iff_bounds _ _ _).mp (offer_machine e q s d c).1

theorem process_truth (e q c : W) (z : W × W) :
    readPair (process e q c z)=
      process (Machine.toNat e) (Machine.toNat q) (Machine.toNat c) (readPair z) := by
  have eq := (offer_machine e q z.1 z.2 c).1
  unfold Exact at eq
  rw [offer_read] at eq
  exact eq

theorem timeline_truth (g u b : Nat → W) (z : W × W) (t : Nat) :
    readPair (timeline g u b z t)=
      timeline (unpack g) (unpack u) (unpack b) (readPair z) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [timeline,timeline,process_truth,ih];rfl

theorem paid_truth (g u b : Nat → W) (z : W × W) (t : Nat) :
    Machine.toNat (paid g u b z t)=
      paid (unpack g) (unpack u) (unpack b) (readPair z) t := by
  have a : Tally.add z.2 (paid g u b z t)=(timeline g u b z t).2 :=
    (totals g u b z t).2.symm
  have fit : paid (unpack g) (unpack u) (unpack b) (readPair z) t < Machine.size W := by
    have e := (totals (unpack g) (unpack u) (unpack b) (readPair z) t).1
    change (timeline (unpack g) (unpack u) (unpack b) (readPair z) t).1 +
      paid (unpack g) (unpack u) (unpack b) (readPair z) t = Machine.toNat z.1 at e
    apply Nat.lt_of_le_of_lt _ (Machine.toNat_lt z.1)
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq e)
  have st := (totals (unpack g) (unpack u) (unpack b) (readPair z) t).2
  rw [←timeline_truth] at st
  change Machine.toNat (timeline g u b z t).2 =
    Machine.toNat z.2 + paid (unpack g) (unpack u) (unpack b) (readPair z) t at st
  rw [←a] at st
  change Machine.toNat (Machine.add z.2 (paid g u b z t))=_ at st
  rw [Machine.toNat_add] at st
  have below := Machine.toNat_lt (Machine.add z.2 (paid g u b z t))
  rw [Machine.toNat_add,st] at below
  apply wrapCancel (Machine.size_pos W) (Machine.toNat_lt _) fit (Nat.le_of_lt (Machine.toNat_lt z.2))
  rw [Nat.add_comm _ (Machine.toNat z.2),Nat.add_comm _ (Machine.toNat z.2),st,modSmall below]

end
end PulseTriples

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseTriples
open HeatRing WordRecoveryBasis Frobenius.Transfer HarrisHypergraph ResilientCuts TwinLink
noncomputable section

def triple64 (a b c : UInt64) : UInt64 :=
  if a < 1 then 0 else
  if b < 1 then 0 else
  if c < 1 then 0 else 1

def send64 (enabled unit source sink capacity : UInt64) : UInt64 :=
  if enabled < 1 then 0 else
  if source < unit then 0 else
  if capacity < sink then 0 else
  if capacity - sink < unit then 0 else unit

def draw64 (enabled unit source sink capacity : UInt64) : UInt64 :=
  source - send64 enabled unit source sink capacity

def fill64 (enabled unit source sink capacity : UInt64) : UInt64 :=
  sink + send64 enabled unit source sink capacity

def rise64 (initial final : UInt64) : UInt64 :=
  if final < initial then 0 else final - initial

def controller (g u b : Nat → UInt64) (z : UInt64 × UInt64) :
    Nat → UInt64 × UInt64
  | 0 => z
  | t+1 =>
    let v := controller g u b z t
    (draw64 (g t) (u t) v.1 v.2 (b t),fill64 (g t) (u t) v.1 v.2 (b t))

theorem triple_bits (a b c : Bool) :
    triple64 (bit a) (bit b) (bit c)=bit (a && b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem triple_value (a b c : UInt64) :
    triple64 a b c=bit (active a && active b && active c) := by
  unfold triple64 active
  split
  · rfl
  split
  · rfl
  split <;> rfl

theorem sensor_value (initial final : UInt64) :
    (rise64 initial final).toNat=final.toNat-initial.toNat := by
  have link := Machine.lt_iff final initial
  by_cases test : final<initial
  · unfold rise64
    rw [iteTrue test]
    exact (sub_empty (Nat.le_of_lt (link.mp test))).symm
  unfold rise64
  rw [iteFalse test]
  exact (exact_remainder final initial).mpr (Nat.le_of_not_lt (fun lt => test (link.mpr lt)))

theorem send_read (e q s d c : UInt64) :
    (send64 e q s d c).toNat=offer e.toNat q.toNat s.toNat d.toNat c.toNat :=
  offer_read e q s d c

theorem send_maximum (e q s d c : UInt64) :
    (send64 e q s d c).toNat≤s.toNat ∧ d.toNat+(send64 e q s d c).toNat<18446744073709551616 :=
  arithmetic e q s d c

theorem actual_transition (e q s d c : UInt64) :
    (draw64 e q s d c,fill64 e q s d c)=process e q c (s,d) := rfl

theorem chronological (g u b : Nat → UInt64) (z : UInt64 × UInt64) (t : Nat) :
    controller g u b z t=timeline g u b z t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [controller,ih];rfl

theorem decoded_state (g u b : Nat → UInt64) (z : UInt64 × UInt64) (t : Nat) :
    readPair (controller g u b z t)=
      timeline (unpack g) (unpack u) (unpack b) (readPair z) t := by
  rw [chronological]
  exact timeline_truth _ _ _ _ _

theorem net_change (g u b : Nat → UInt64) (z : UInt64 × UInt64) (t : Nat) :
    (rise64 z.2 (controller g u b z t).2).toNat=
      paid (unpack g) (unpack u) (unpack b) (readPair z) t := by
  have truth := (paid_out (unpack g) (unpack u) (unpack b) (readPair z) t).1
  rw [←decoded_state] at truth
  exact (sensor_value _ _).trans truth

theorem paid_word (g u b : Nat → UInt64) (z : UInt64 × UInt64) (t : Nat) :
    rise64 z.2 (controller g u b z t).2=paid g u b z t := by
  apply Machine.toNat_inj
  exact (net_change _ _ _ _ _).trans (paid_truth _ _ _ _ _).symm

end
end PulseTriples

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseTriples
open HeatRing WordRecoveryBasis Frobenius.Transfer HarrisHypergraph ResilientCuts TwinLink
noncomputable section

variable {q s d c k r v : Nat}

def Optimal (q s d c k r : Nat) : Prop :=
  r≤k ∧ Fits s d c (q*r) ∧ ∀ j, j≤k → Fits s d c (q*j) → j≤r

theorem empty_is_best (q s d c : Nat) : Optimal q s d c 0 0 :=
  ⟨Nat.le_refl _,zero_dose _ _ _,fun _ limit _ => limit⟩

theorem feasible_down (small : k≤v) (big : Fits s d c v) : Fits s d c k :=
  ⟨Nat.le_trans small big.1,Nat.le_trans small big.2⟩

theorem best_iff (best : Optimal q s d c k r) (j : Nat) :
    j≤r ↔ j≤k ∧ Fits s d c (q*j) :=
  ⟨fun h => ⟨Nat.le_trans h best.1,
      feasible_down (Nat.mul_le_mul_left q h) best.2.1⟩,
    fun h => best.2.2 _ h.1 h.2⟩

theorem best_equal {a b : Nat} (x : Optimal q s d c k a) (y : Optimal q s d c k b) :
    a=b :=
  Nat.le_antisymm (y.2.2 _ x.1 x.2.1) (x.2.2 _ y.1 y.2.1)

theorem prepend_one : q*(r+1)=q+q*r :=
  (Nat.mul_succ q r).trans (Nat.add_comm _ _)

theorem add_one (ok : Fits s d c q) (best : Optimal q (s-q) (d+q) c k r) :
    Optimal q s d c (k+1) (r+1) := by
  refine ⟨Nat.succ_le_succ best.1,?_,?_⟩
  · rw [prepend_one]
    exact add_dose ok best.2.1
  intro j hj feasible
  cases j with
  | zero => exact Nat.zero_le _
  | succ v =>
    rw [prepend_one] at feasible
    exact Nat.succ_le_succ (best.2.2 _ (Nat.le_of_succ_le_succ hj) (split_dose feasible).2)

theorem add_blocked (no : ¬Fits s d c q) (best : Optimal q s d c k r) :
    Optimal q s d c (k+1) r := by
  refine ⟨Nat.le_succ_of_le best.1,best.2.1,?_⟩
  intro j _ feasible
  cases j with
  | zero => exact Nat.zero_le _
  | succ v =>
    rw [prepend_one] at feasible
    exact (no (split_dose feasible).1).elim

theorem counted (best : Optimal q s d c k r) (positive : 0<q) (j : Nat) :
    q*j≤q*r ↔ j≤k ∧ Fits s d c (q*j) :=
  (Iff.trans ⟨fun h => Nat.le_of_mul_le_mul_left h positive,
    Nat.mul_le_mul_left q⟩ (best_iff best j))

theorem enough (best : Optimal q s d c k r) (ok : Fits s d c (q*k)) : r=k :=
  Nat.le_antisymm best.1 (best.2.2 k (Nat.le_refl _) ok)

theorem unmet (best : Optimal q s d c k r) :
    r<k ↔ ¬Fits s d c (q*k) := by
  constructor
  · intro h ok
    exact (Nat.ne_of_lt h) (enough best ok)
  intro no
  apply Nat.lt_of_not_ge
  intro impossible
  exact no (feasible_down (Nat.mul_le_mul_left _ impossible) best.2.1)

theorem shortfall (best : Optimal q s d c k r) (need : r<k) :
    s<q*(r+1) ∨ c-d<q*(r+1) := by
  rcases Nat.lt_or_ge s (q*(r+1)) with failed|supply
  · exact .inl failed
  rcases Nat.lt_or_ge (c-d) (q*(r+1)) with failed|room
  · exact .inr failed
  exact (Nat.not_lt_of_ge (best.2.2 (r+1) need ⟨supply,room⟩) (Nat.lt_succ_self _)).elim

end
end PulseTriples

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseTriples
open HeatRing WordRecoveryBasis Frobenius.Transfer HarrisHypergraph ResilientCuts TwinLink
noncomputable section

def nextGate {R : Type} (g : Nat → R) : Nat → R := fun i => g (1+i)

def entries (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 =>
      let v := entries (nextGate g) t
      if g 0<1 then v else v+1

def survey (g : Nat → Nat) (q s d c t : Nat) : Nat × Nat :=
  timeline g (fun _ => q) (fun _ => c) (s,d) t

theorem entry_bound (g : Nat → Nat) (t : Nat) : entries g t≤t := by
  induction t generalizing g with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [entries]
    split
    · exact Nat.le_succ_of_le (ih _)
    exact Nat.succ_le_succ (ih _)

theorem entries_equal (g h : Nat → Nat) (t : Nat)
    (same : ∀ i, i<t → (g i<1 ↔ h i<1)) : entries g t=entries h t := by
  induction t generalizing g h with
  | zero => rfl
  | succ t ih =>
    have tail : entries (nextGate g) t=entries (nextGate h) t := by
      apply ih
      intro i hi
      apply same
      rw [Nat.add_comm 1 i]
      exact Nat.succ_lt_succ hi
    have first := same 0 (Nat.zero_lt_succ _)
    rw [entries,entries,tail]
    by_cases empty : g 0<1
    · rw [iteTrue empty,iteTrue (first.mp empty)]
    rw [iteFalse empty,iteFalse (fun e => empty (first.mpr e))]

theorem enable_first (g : Nat → Nat) (q s d c t : Nat) :
    survey g q s d c (t+1)=
      survey (nextGate g) q (s-offer (g 0) q s d c) (d+offer (g 0) q s d c) c t := by
  rw [Nat.add_comm t 1]
  exact restart g (fun _ => q) (fun _ => c) (s,d) 1 t

theorem no_first (g : Nat → Nat) (q s d c t : Nat)
    (idle : offer (g 0) q s d c=0) :
    survey g q s d c (t+1)=survey (nextGate g) q s d c t := by
  rw [enable_first,idle,Nat.sub_zero,Nat.add_zero]

theorem best_survey (g : Nat → Nat) (q s d c t : Nat) :
    ∃ r, Optimal q s d c (entries g t) r ∧
      survey g q s d c t=(s-q*r,d+q*r) := by
  induction t generalizing g s d with
  | zero => exact ⟨0,empty_is_best _ _ _ _,rfl⟩
  | succ t ih =>
    rw [entries]
    by_cases off : g 0<1
    · have stopped : offer (g 0) q s d c=0 := iteTrue off _ _
      rw [iteTrue off,no_first _ _ _ _ _ _ stopped]
      exact ih _ _ _
    rw [iteFalse off]
    letI : Decidable (Fits s d c q) := inferInstanceAs (Decidable (q≤s ∧ q≤c-d))
    by_cases fits : Fits s d c q
    · have start : offer (g 0) q s d c=q :=
        (iteFalse off 0 (pulse s d c q)).trans (on_request fits)
      obtain ⟨r,limit,passed⟩ := ih (nextGate g) (s-q) (d+q)
      refine ⟨r+1,add_one fits limit,?_⟩
      rw [enable_first,start,passed,prepend_one,two_draws (add_dose fits limit.2.1),
        Nat.add_assoc]
    obtain ⟨r,limit,passed⟩ := ih (nextGate g) s d
    exact ⟨r,add_blocked fits limit,(no_first _ _ _ _ _ _ (blocked fits _)).trans passed⟩

theorem sensor_threshold (g : Nat → Nat) (q s d c t k : Nat) (positive : 0<q) :
    q*k≤(survey g q s d c t).2-d ↔ k≤entries g t ∧ Fits s d c (q*k) := by
  obtain ⟨r,best,terminal⟩ := best_survey g q s d c t
  rw [terminal]
  change q*k≤d+q*r-d ↔ _
  rw [Nat.add_comm d,subTail]
  exact counted best positive k

theorem sensor_limit (g : Nat → Nat) (q s d c t : Nat) :
    (survey g q s d c t).2-d≤q*entries g t := by
  obtain ⟨r,best,terminal⟩ := best_survey g q s d c t
  rw [terminal]
  change d+q*r-d≤_
  rw [Nat.add_comm d,subTail]
  exact Nat.mul_le_mul_left q best.1

theorem sensor_exact (g : Nat → Nat) (q s d c t : Nat)
    (ok : Fits s d c (q*entries g t)) :
    survey g q s d c t=(s-q*entries g t,d+q*entries g t) := by
  obtain ⟨r,best,terminal⟩ := best_survey g q s d c t
  rw [enough best ok] at terminal
  exact terminal

end
end PulseTriples

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseTriples
open HeatRing WordRecoveryBasis Frobenius.Transfer HarrisHypergraph ResilientCuts TwinLink
noncomputable section

def bench (g : Nat → UInt64) (q s d c : UInt64) (t : Nat) : UInt64 × UInt64 :=
  controller g (fun _ => q) (fun _ => c) (s,d) t

def measure (g : Nat → UInt64) (q s d c : UInt64) (t : Nat) : UInt64 :=
  rise64 d (bench g q s d c t).2

def Affordable (q s d c : UInt64) (k : Nat) : Prop :=
  Fits s.toNat d.toNat c.toNat (q.toNat*k)

theorem measured_truth (g : Nat → UInt64) (q s d c : UInt64) (t : Nat) :
    readPair (bench g q s d c t)=
      survey (unpack g) q.toNat s.toNat d.toNat c.toNat t :=
  decoded_state g (fun _ => q) (fun _ => c) (s,d) t

theorem measured_increase (g : Nat → UInt64) (q s d c : UInt64) (t : Nat) :
    (measure g q s d c t).toNat=
      (survey (unpack g) q.toNat s.toNat d.toNat c.toNat t).2-d.toNat := by
  rw [←measured_truth]
  exact sensor_value _ _

theorem measured_limit (g : Nat → UInt64) (q s d c : UInt64) (t : Nat) :
    (measure g q s d c t).toNat≤q.toNat*entries (unpack g) t := by
  rw [measured_increase]
  exact sensor_limit _ _ _ _ _ _

theorem threshold (g : Nat → UInt64) (q s d c : UInt64) (t k : Nat) (pos : 0<q.toNat) :
    q.toNat*k≤(measure g q s d c t).toNat ↔
      k≤entries (unpack g) t ∧ Affordable q s d c k := by
  rw [measured_increase]
  exact sensor_threshold _ _ _ _ _ _ _ pos

theorem maximum_reading (g : Nat → UInt64) (q s d c : UInt64) (t : Nat)
    (ok : Affordable q s d c (entries (unpack g) t)) :
    (measure g q s d c t).toNat=q.toNat*entries (unpack g) t := by
  rw [measured_increase,sensor_exact _ _ _ _ _ _ ok]
  change d.toNat+_ -d.toNat=_
  rw [Nat.add_comm d.toNat,subTail]

theorem same_load (g h : Nat → UInt64) (q s d c : UInt64) (t t' : Nat)
    (same : entries (unpack g) t=entries (unpack h) t') :
    bench g q s d c t=bench h q s d c t' := by
  have a := measured_truth g q s d c t
  have b := measured_truth h q s d c t'
  obtain ⟨r,best,terminal⟩ :=
    best_survey (unpack g) q.toNat s.toNat d.toNat c.toNat t
  obtain ⟨v,next,final⟩ :=
    best_survey (unpack h) q.toNat s.toNat d.toNat c.toNat t'
  rw [same] at best
  rw [best_equal best next] at terminal
  have paired := (a.trans terminal).trans (b.trans final).symm
  exact Prod.ext (Machine.toNat_inj _ _ (congrArg Prod.fst paired))
    (Machine.toNat_inj _ _ (congrArg Prod.snd paired))

theorem recover_amounts (g u b g' u' b' : Nat → UInt64)
    (z z' : UInt64 × UInt64) (t r : Nat)
    (final : controller g u b z t=controller g' u' b' z' r)
    (meter : rise64 z.2 (controller g u b z t).2=rise64 z'.2 (controller g' u' b' z' r).2) :
    z=z' := by
  rw [paid_word,paid_word] at meter
  rw [chronological,chronological] at final
  exact replay_initial g u b g' u' b' z z' t r final meter

theorem no_capacity (g : Nat → UInt64) (q s d c : UInt64) (t : Nat)
    (over : c.toNat<d.toNat) : measure g q s d c t=0 := by
  have fit := (elapsed_fit (unpack g) (fun _ => q.toNat) c.toNat
    (s.toNat,d.toNat) t).2
  change _ ≤ c.toNat-d.toNat at fit
  rw [sub_empty (Nat.le_of_lt over)] at fit
  apply Machine.toNat_inj
  exact (net_change g (fun _ => q) (fun _ => c) (s,d) t).trans
    (Nat.le_antisymm fit (Nat.zero_le _))

theorem zero_price (g : Nat → UInt64) (s d c : UInt64) (t : Nat) :
    measure g 0 s d c t = 0 := by
  have bound := measured_limit g 0 s d c t
  change _ ≤ 0 * _ at bound
  rw [Nat.zero_mul] at bound
  exact Machine.toNat_inj _ _ (Nat.le_antisymm bound (Nat.zero_le _))

end
end PulseTriples

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseTriples
open HeatRing WordRecoveryBasis Frobenius.Transfer HarrisHypergraph ResilientCuts TwinLink
noncomputable section

abbrev Cable := Nat × Nat × Nat × Nat
abbrev Panel := Nat → UInt64

def Support (n e x y z : Nat) : Prop :=
  e<2^n ∧ x<n ∧ y<n ∧ z<n ∧
  ∀ i : Fin n, hit e i.val=true ↔ i.val=x ∨ i.val=y ∨ i.val=z

def Correct (n : Nat) (w : Cable) : Prop :=
  Support n w.1 w.2.1 w.2.2.1 w.2.2.2

def TestLine (m e : Nat) : Bool := cap e m == e

def panel (m : Nat) : Panel := fun i => bit (hit m i)

def matchesMask (n m : Nat) (a : Panel) : Prop :=
  ∀ i, i<n → active (a i)=hit m i

def coded (n : Nat) (a : Panel) : Nat := encodeMask n (fun i => active (a i))

def fire (a : Panel) (w : Cable) : UInt64 :=
  triple64 (a w.2.1) (a w.2.2.1) (a w.2.2.2)

variable {n m e x y z : Nat} {w : Cable} {a : Panel}

theorem own_mask (n m : Nat) : matchesMask n m (panel m) :=
  fun i _ => bit_active (hit m i)

theorem read_mask (n : Nat) (a : Panel) :
    coded n a<2^n ∧ matchesMask n (coded n a) a :=
  ⟨encode_small _ _,fun i h => (encode_hit n (fun j => active (a j)) i h).symm⟩

theorem unique_mask (small : m<2^n) (valid : matchesMask n m a) : coded n a=m :=
  bits_inj (read_mask n a).1 small (fun i h => ((read_mask n a).2 i h).symm.trans (valid i h))

theorem test_all (small : e<2^n) :
    TestLine m e=true ↔ ∀ i : Fin n, Held e i → Held m i := by
  refine eq_beq.trans ((pin_subset small).trans ?_)
  constructor
  · intro order i marked
    exact true_bool (fun h => impossible_pair marked (order i h))
  intro supports i off
  exact flip_bool (fun marked => impossible_pair (supports i marked) off)

theorem test_three (wire : Support n e x y z) :
    TestLine m e=true ↔ hit m x=true ∧ hit m y=true ∧ hit m z=true := by
  obtain ⟨small,a,b,c,truth⟩ := wire
  refine (test_all small).trans ?_
  constructor
  · intro all
    exact ⟨all ⟨x,a⟩ ((truth _).mpr (.inl rfl)),
      all ⟨y,b⟩ ((truth _).mpr (.inr (.inl rfl))),
      all ⟨z,c⟩ ((truth _).mpr (.inr (.inr rfl)))⟩
  rintro ⟨lx,ly,lz⟩ i seen
  rcases (truth i).mp seen with t|t|t
  · exact (congrArg (hit m) t).trans lx
  · exact (congrArg (hit m) t).trans ly
  exact (congrArg (hit m) t).trans lz

theorem and_all (p q r : Bool) : (p && q && r)=true ↔ p=true ∧ q=true ∧ r=true := by
  cases p <;> cases q <;> cases r <;> decide

theorem panel_signal (wire : Correct n w) (valid : matchesMask n m a) :
    fire a w=bit (TestLine m w.1) := by
  unfold fire
  rw [triple_value,valid _ wire.2.1,valid _ wire.2.2.1,valid _ wire.2.2.2.1]
  exact congrArg bit (bool_ext ((and_all _ _ _).trans (test_three wire).symm))

theorem raw_signal (wire : Correct n w) (a : Panel) :
    fire a w=bit (TestLine (coded n a) w.1) :=
  panel_signal wire (read_mask n a).2

theorem edge_bit (wire : Correct n w) (m : Nat) :
    fire (panel m) w=1 ↔ cap w.1 m=w.1 := by
  rw [panel_signal wire (own_mask _ _)]
  exact (one_bit _).trans eq_beq

end
end PulseTriples

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseTriples
open HeatRing WordRecoveryBasis Frobenius.Transfer HarrisHypergraph ResilientCuts TwinLink
noncomputable section

def Good (n : Nat) (ws : List Cable) : Prop := ∀ w, w∈ws → Correct n w

def masks (ws : List Cable) := ws.map Prod.fst

def drive (a : Panel) : List Cable → Nat → UInt64
  | [] => fun _ => 0
  | w::ws => fun t =>
    match t with
    | 0 => fire a w
    | i+1 => drive a ws i

def reading (ws : List Cable) (a : Panel) (q s d c : UInt64) : UInt64 :=
  measure (drive a ws) q s d c ws.length

variable {n m : Nat} {ws : List Cable} {a : Panel}

theorem spanned_cons (e m : Nat) (es : List Nat) :
    spanned (e::es) m=if TestLine m e then spanned es m+1 else spanned es m := by
  rw [selected_count,choose_cons]
  change (if TestLine m e then e :: es.filter (fun t => cap t m == t) else
       es.filter (fun t => cap t m == t)).length = _
  rw [selected_count]
  cases TestLine m e <;> rfl

theorem drive_tail (a : Panel) (w : Cable) (ws : List Cable) (i : Nat) :
    nextGate (unpack (drive a (w::ws))) i=unpack (drive a ws) i := by
  unfold nextGate unpack
  rw [Nat.add_comm 1 i]
  rfl

theorem drive_step (a : Panel) (w : Cable) (ws : List Cable) (t : Nat) :
    entries (unpack (drive a (w::ws))) (t+1)=
      if (fire a w).toNat < 1 then entries (unpack (drive a ws)) t
      else entries (unpack (drive a ws)) t+1 := by
  rw [entries]
  have equal := entries_equal (nextGate (unpack (drive a (w::ws)))) (unpack (drive a ws)) t
    (fun i _ => by rw [drive_tail])
  rw [equal]
  rfl

theorem count_read (valid : Good n ws) (matchBits : matchesMask n m a) :
    entries (unpack (drive a ws)) ws.length=spanned (masks ws) m := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have ok : Good n ws := fun i h => valid i (.tail _ h)
    change entries _ (ws.length+1)=spanned (w.1 :: masks ws) m
    rw [drive_step,ih ok,spanned_cons,panel_signal (valid w (.head _)) matchBits]
    cases TestLine m w.1 <;> rfl

theorem capacity_limit (valid : Good n ws) (matchBits : matchesMask n m a) :
    spanned (masks ws) m≤ws.length := by
  rw [←count_read valid matchBits]
  exact entry_bound _ _

theorem identified (valid : Good n ws) (matchBits : matchesMask n m a)
    (q s d c : UInt64) (k : Nat) (pos : 0<q.toNat) :
    q.toNat*k≤(reading ws a q s d c).toNat ↔
      k≤spanned (masks ws) m ∧ Affordable q s d c k := by
  rw [←count_read valid matchBits]
  exact threshold _ _ _ _ _ _ _ pos

theorem upper_bound (valid : Good n ws) (matchBits : matchesMask n m a)
    (q s d c : UInt64) :
    (reading ws a q s d c).toNat≤q.toNat*spanned (masks ws) m := by
  rw [←count_read valid matchBits]
  exact measured_limit _ _ _ _ _ _

theorem full_dose (valid : Good n ws) (matchBits : matchesMask n m a)
    (q s d c : UInt64) (ready : Affordable q s d c (spanned (masks ws) m)) :
    (reading ws a q s d c).toNat=q.toNat*spanned (masks ws) m := by
  rw [←count_read valid matchBits] at ready ⊢
  exact maximum_reading _ _ _ _ _ _ ready

theorem on_domain (valid : Good n ws) (a : Panel) (q s d c : UInt64)
    (ready : Affordable q s d c ws.length) :
    (reading ws a q s d c).toNat=q.toNat*spanned (masks ws) (coded n a) :=
  full_dose valid (read_mask n a).2 q s d c
    (feasible_down (Nat.mul_le_mul_left _ (capacity_limit valid (read_mask n a).2)) ready)

end
end PulseTriples

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseTriples
open HeatRing WordRecoveryBasis Frobenius.Transfer HarrisHypergraph ResilientCuts TwinLink
noncomputable section

def wires : List Cable := [
  (7,0,1,2), (73,0,3,6), (74,1,3,6), (76,2,3,6),
  (81,0,4,6), (82,1,4,6), (84,2,4,6), (97,0,5,6),
  (98,1,5,6), (100,2,5,6), (137,0,3,7), (138,1,3,7),
  (140,2,3,7), (145,0,4,7), (146,1,4,7), (148,2,4,7),
  (161,0,5,7), (162,1,5,7), (164,2,5,7), (265,0,3,8),
  (266,1,3,8), (268,2,3,8), (273,0,4,8), (274,1,4,8),
  (276,2,4,8), (289,0,5,8), (290,1,5,8), (292,2,5,8)]

def wired (w : Cable) : Bool :=
  decide (w.1<2^9 ∧ w.2.1<9 ∧ w.2.2.1<9 ∧ w.2.2.2<9 ∧
    ∀ i : Fin 9, hit w.1 i.val=true ↔
      i.val=w.2.1 ∨ i.val=w.2.2.1 ∨ i.val=w.2.2.2)

theorem nine_valid : Good 9 wires := by
  have every : wires.all wired=true := by decide +kernel
  intro w h
  have a := row_mem.mp every w h
  unfold wired at a
  unfold Correct Support
  exact of_decide_eq_true a

theorem nine_edges : masks wires=edges := by decide +kernel

theorem nine_length : wires.length=28 := rfl

theorem nine_cases : edges.length=28 := by decide +kernel

theorem nine_distinct : edges.Nodup := by decide +kernel

theorem nine_uniform : ∀ e ∈ edges, e<2^(3*3) ∧ (vertices (3*3) e).length=3 := by
  have all : edges.all (fun e => decide (e<512 ∧ (vertices 9 e).length=3))=true :=
    by decide +kernel
  exact fun e h => of_decide_eq_true (row_mem.mp all e h)

theorem slot_count (m : Nat) :
    entries (unpack (drive (panel m) wires)) 28=spanned edges m := by
  rw [←nine_edges,←nine_length]
  exact count_read nine_valid (own_mask _ _)

theorem slot_arbitrary (a : Panel) :
    entries (unpack (drive a wires)) 28=spanned edges (coded 9 a) := by
  rw [←nine_edges,←nine_length]
  exact count_read nine_valid (read_mask 9 a).2

theorem slot_threshold (a : Panel) (q s d c : UInt64) (k : Nat) (pos : 0<q.toNat) :
    q.toNat*k≤(reading wires a q s d c).toNat ↔
      k≤spanned edges (coded 9 a) ∧ Affordable q s d c k := by
  rw [←nine_edges]
  exact identified nine_valid (read_mask 9 a).2 _ _ _ _ _ pos

theorem nine_measurement (a : Panel) (q s d c : UInt64)
    (ready : Affordable q s d c 28) :
    (reading wires a q s d c).toNat=q.toNat*spanned edges (coded 9 a) := by
  rw [←nine_edges]
  exact on_domain nine_valid a q s d c ready

end
end PulseTriples

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseTriples
open HeatRing WordRecoveryBasis Frobenius.Transfer HarrisHypergraph ResilientCuts TwinLink
noncomputable section

def peak : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 2
  | 5 => 4
  | 6 => 8
  | 7 => 13
  | 8 => 19
  | 9 => 28
  | _ => 0

def firstMask : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 7
  | 4 => 75
  | 5 => 79
  | 6 => 219
  | 7 => 223
  | 8 => 255
  | 9 => 511
  | _ => 0

def size (m : Nat) : Nat := (vertices 9 m).length

theorem maximal_size (i : Fin 512) :
    size i.val≤9 ∧ spanned edges i.val ≤ peak (size i.val) := by
  rw [← nine_edges]
  revert i
  decide +kernel

theorem realizes_size (i : Fin 10) :
    firstMask i.val<512 ∧ size (firstMask i.val)=i.val ∧
      spanned edges (firstMask i.val)=peak i.val := by
  rw [← nine_edges]
  revert i
  decide +kernel

theorem family_maximum {j : Nat} (range : j≤9) :
    (∃ i : Fin 512, size i.val=j ∧ spanned edges i.val=peak j) ∧
    ∀ i : Fin 512, size i.val=j → spanned edges i.val≤peak j := by
  have p := realizes_size ⟨j,Nat.succ_le_succ range⟩
  refine ⟨⟨⟨_,p.1⟩,p.2⟩,?_⟩
  intro i hi
  rw [←hi]
  exact (maximal_size i).2

theorem induced_profile {j : Nat} (range : j≤9) (k : Nat) :
    subgraph 9 edges j k ↔ k≤peak j := by
  have both := family_maximum range
  constructor
  · rintro ⟨i,a,b⟩
    exact Nat.le_trans b (both.2 i a)
  intro h
  obtain ⟨i,s,p⟩ := both.1
  exact ⟨i,s,Nat.le_trans h (Nat.le_of_eq p.symm)⟩

theorem four_best :
    subgraph 9 edges 4 2 ∧ ¬subgraph 9 edges 4 3 :=
  ⟨(induced_profile (by decide : 4≤9) 2).mpr (Nat.le_refl _),
    fun bad => (by decide : ¬3≤2) ((induced_profile (by decide : 4≤9) 3).mp bad)⟩

theorem five_best :
    subgraph 9 edges 5 4 ∧ ¬subgraph 9 edges 5 5 :=
  ⟨(induced_profile (by decide : 5≤9) 4).mpr (Nat.le_refl _),
    fun bad => (by decide : ¬5≤4) ((induced_profile (by decide : 5≤9) 5).mp bad)⟩

theorem five_limit : ¬ subgraph 9 edges 5 7 :=
  fun bad => (by decide : ¬7≤4) ((induced_profile (by decide : 5≤9) 7).mp bad)

theorem harris_answer : ¬ ∀ n : Nat, ∀ es : List Nat,
    es.Nodup → (∀ e ∈ es, e < 2^(3*n) ∧ (vertices (3*n) e).length = 3) →
    n^3 + 1 ≤ es.length → subgraph (3*n) es 4 3 ∨ subgraph (3*n) es 5 7 := by
  intro proposed
  have enoughEdges : 3^3+1≤edges.length := Nat.le_of_eq nine_cases.symm
  exact (proposed 3 edges nine_distinct nine_uniform enoughEdges).elim four_best.2 five_limit

end
end PulseTriples

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseTriples
open HeatRing WordRecoveryBasis Frobenius.Transfer HarrisHypergraph ResilientCuts TwinLink
noncomputable section

def Reaches (q s d c : UInt64) (j k : Nat) : Prop :=
  ∃ a : Panel, size (coded 9 a)=j ∧ q.toNat*k≤(reading wires a q s d c).toNat

theorem reached_subgraph (q s d c : UInt64) (j k : Nat) (pos : 0<q.toNat) :
    Reaches q s d c j k ↔ subgraph 9 edges j k ∧ Affordable q s d c k := by
  constructor
  · rintro ⟨a,len,read⟩
    have both := (slot_threshold a q s d c k pos).mp read
    exact ⟨⟨⟨coded 9 a,(read_mask 9 a).1⟩,len,both.1⟩,both.2⟩
  rintro ⟨⟨i,len,edgesOn⟩,ready⟩
  refine ⟨panel i.val,?_,(slot_threshold _ _ _ _ _ _ pos).mpr ?_⟩
  · rw [unique_mask i.isLt (own_mask _ _)]
    exact len
  rw [unique_mask i.isLt (own_mask _ _)]
  exact ⟨edgesOn,ready⟩

theorem reachable_exact (q s d c : UInt64) (j k : Nat) (pos : 0<q.toNat) :
    Reaches q s d c j k ↔ j≤9 ∧ k≤peak j ∧ Affordable q s d c k := by
  apply (reached_subgraph q s d c j k pos).trans
  constructor
  · intro h
    obtain ⟨i,hi,_⟩ := h.1
    have range : j≤9 := hi ▸ (maximal_size i).1
    exact ⟨range,(induced_profile range k).mp h.1,h.2⟩
  exact fun h => ⟨(induced_profile h.1 k).mpr h.2.1,h.2.2⟩

theorem ready_board : Affordable 1 28 0 28 28 := by
  exact ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem raw_amount (m : Nat) (small : m<512) :
    (reading wires (panel m) 1 28 0 28).toNat=spanned edges m := by
  rw [nine_measurement _ _ _ _ _ ready_board,unique_mask small (own_mask _ _)]
  exact Nat.one_mul _

theorem actual_board (j k : Nat) :
    Reaches 1 28 0 28 j k ↔ subgraph 9 edges j k := by
  apply (reached_subgraph _ _ _ _ j k (by decide)).trans
  constructor
  · exact fun h => h.1
  intro h
  refine ⟨h,?_⟩
  obtain ⟨i,_,hk⟩ := h
  have p := Nat.le_trans hk (maximal_size i).2
  have f : ∀ i : Fin 10, peak i.val≤28 := by decide +kernel
  have le : k≤28 := Nat.le_trans p (f ⟨_,Nat.succ_le_succ (maximal_size i).1⟩)
  exact feasible_down (Nat.mul_le_mul_left _ le) ready_board

theorem board_peaks :
    Reaches 1 28 0 28 4 2 ∧ ¬Reaches 1 28 0 28 4 3 ∧
    Reaches 1 28 0 28 5 4 ∧ ¬Reaches 1 28 0 28 5 5 ∧ ¬Reaches 1 28 0 28 5 7 :=
  ⟨(actual_board _ _).mpr four_best.1,fun h => four_best.2 ((actual_board _ _).mp h),
   (actual_board _ _).mpr five_best.1,fun h => five_best.2 ((actual_board _ _).mp h),
   fun h => five_limit ((actual_board _ _).mp h)⟩

theorem payment_required :
    subgraph 9 edges 5 4 ∧ ¬Reaches 1 28 0 3 5 4 := by
  refine ⟨five_best.1,?_⟩
  intro h
  have impossible := ((reached_subgraph _ _ _ _ _ _ (by decide)).mp h).2.2
  exact (by decide : ¬4≤3) impossible

end
end PulseTriples

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseTriples
open HeatRing WordRecoveryBasis Frobenius.Transfer HarrisHypergraph ResilientCuts TwinLink
noncomputable section

theorem paid_iff_respected (e q s d c : UInt64) :
    Law s.toNat d.toNat c.toNat (send64 e q s d c).toNat ↔
      (draw64 e q s d c).toNat=s.toNat-(send64 e q s d c).toNat ∧
      (fill64 e q s d c).toNat=d.toNat+(send64 e q s d c).toNat ∧
      (fill64 e q s d c).toNat≤high d.toNat c.toNat := by
  apply (law_execution s d (send64 e q s d c) _ (Machine.toNat_lt c)).trans
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h.1,congrArg Prod.snd h.1,h.2⟩
  intro h
  exact ⟨Prod.ext h.1 h.2.1,h.2.2⟩

theorem certified_step (e q s d c : UInt64) :
    Law s.toNat d.toNat c.toNat (send64 e q s d c).toNat ∧
    (draw64 e q s d c).toNat=s.toNat-(send64 e q s d c).toNat ∧
    (fill64 e q s d c).toNat=d.toNat+(send64 e q s d c).toNat ∧
    (fill64 e q s d c).toNat≤high d.toNat c.toNat := by
  have law : Law s.toNat d.toNat c.toNat (send64 e q s d c).toNat :=
    offer_physical e q s d c
  exact ⟨law,(paid_iff_respected _ _ _ _ _).mp law⟩

theorem exact_can_overfill : Exact (1:UInt64) 0 1 ∧ ¬Law 1 0 0 1 :=
  ⟨rfl,fun h => (by decide : ¬1≤0) h.2⟩

theorem wide_room :
    Law 1 18446744073709551615 18446744073709551616 1 ∧
    ¬Exact (1:UInt64) 18446744073709551615 1 := by
  refine ⟨⟨rfl,Nat.le_refl _⟩,?_⟩
  exact fun e => (Nat.lt_irrefl 18446744073709551616)
    ((exact_iff_bounds _ _ _).mp e).2

theorem unsafe_subtraction :
    ((0:UInt64)-1).toNat=18446744073709551615 ∧ send64 1 1 1 1 0=0 ∧
    fill64 1 1 1 1 0=1 ∧ ¬Law 1 1 0 1 :=
  ⟨rfl,rfl,rfl,fun h => (by decide : ¬2≤1) h.2⟩

theorem unsafe_addition :
    ((18446744073709551615:UInt64)+1).toNat=0 ∧
    send64 1 1 1 18446744073709551615 18446744073709551615=0 ∧
    fill64 1 1 1 18446744073709551615 18446744073709551615=18446744073709551615 :=
  ⟨rfl,rfl,rfl⟩

theorem weak_recording :
    bench (fun _ => 1) 1 1 0 1 1=bench (fun _ => 1) 1 0 1 1 1 ∧
    measure (fun _ => 1) 1 1 0 1 1 ≠ measure (fun _ => 1) 1 0 1 1 1 ∧
    ((1,0) : UInt64 × UInt64) ≠ (0,1) :=
  ⟨rfl,by decide +kernel,by decide +kernel⟩

theorem nominal_cost_may_wrap :
    ((2:UInt64)*9223372036854775808).toNat=0 ∧
    (measure (fun _ => 1) 9223372036854775808 18446744073709551615 0
      18446744073709551615 2).toNat=9223372036854775808 ∧
    ¬Affordable 9223372036854775808 18446744073709551615 0 18446744073709551615 2 :=
  ⟨rfl,rfl,fun h => (by decide : ¬18446744073709551616≤18446744073709551615) h.1⟩

end
end PulseTriples

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseTriples
open HeatRing WordRecoveryBasis Frobenius.Transfer HarrisHypergraph ResilientCuts TwinLink
noncomputable section

variable {n a b z : Nat} {i : Fin n}

def toggle (a : Nat) (i : Fin n) : Nat :=
  encodeMask n (fun j => if j=i.val then !hit a j else hit a j)

def Window (n a z b : Nat) : Prop :=
  More n z (cap a b) ∧ (More n a z ∨ More n b z)

def Isolated (n a : Nat) (same : Nat → Nat → Prop) : Prop :=
  ∀ b : Nat, b<2^n → same a b → b=a

def EveryFlip (n a : Nat) (same : Nat → Nat → Prop) : Prop :=
  ∀ i : Fin n, ¬same a (toggle a i)

theorem toggled_range (a : Nat) (i : Fin n) : toggle a i<2^n :=
  encode_small _ _

theorem toggled_here (a : Nat) (i : Fin n) : hit (toggle a i) i.val=(!hit a i.val) := by
  unfold toggle
  rw [encode_hit _ _ _ i.isLt,iteTrue rfl]

theorem toggled_there (a : Nat) {i j : Fin n} (other : j.val≠i.val) :
    hit (toggle a i) j.val=hit a j.val := by
  unfold toggle
  rw [encode_hit _ _ _ j.isLt,iteFalse other]

theorem toggle_changes (a : Nat) (i : Fin n) : toggle a i≠a := by
  intro eq
  have wrong := toggled_here a i
  rw [eq] at wrong
  cases h : hit a i.val <;> rw [h] at wrong <;> exact Bool.noConfusion wrong

theorem weakened (on : Held a i) (off : Live (cap a b) i) :
    Window n a (toggle a i) b := by
  constructor
  · intro j silent
    by_cases h : j.val=i.val
    · exact (Fin.ext h : j=i).symm ▸ off
    unfold Live at *
    rw [toggled_there _ h] at silent
    rw [hit_cap,silent]
    rfl
  left
  intro j silent
  have h : j.val≠i.val := fun eq => impossible_pair on ((Fin.ext eq : j=i) ▸ silent)
  exact (toggled_there _ h).trans silent

theorem strengthened (order : More n b a) (on : Held b i) (off : Live a i) :
    Window n a (toggle a i) b := by
  constructor
  · intro j silent
    by_cases h : j.val=i.val
    · have r : Live (cap a b) i := by
        unfold Live at *
        rw [hit_cap,off]
        rfl
      exact (Fin.ext h : j=i).symm ▸ r
    unfold Live at *
    rw [toggled_there _ h] at silent
    rw [hit_cap,silent]
    rfl
  right
  intro j silent
  have h : j.val≠i.val := fun eq => impossible_pair on ((Fin.ext eq : j=i) ▸ silent)
  exact (toggled_there _ h).trans (order j silent)

theorem one_in_window (first : a<2^n) (last : b<2^n) (other : b≠a) :
    ∃ i : Fin n, Window n a (toggle a i) b := by
  by_cases eq : cap a b=a
  · have order := (pin_subset first).mp eq
    obtain ⟨i,on,off⟩ := witness_extra first last (fun h => other h.symm) order
    exact ⟨i,strengthened order on off⟩
  have smaller : More n a (cap a b) := by
    intro i hi
    unfold Live at *
    rw [hit_cap,hi]
    rfl
  obtain ⟨i,on,off⟩ := witness_extra (cap_limit first b) first eq smaller
  exact ⟨i,weakened on off⟩

theorem finite_diagnosis (small : a<2^n) (same : Nat → Nat → Prop)
    (stable : ∀ b z, Window n a z b → same a b → same a z) :
    Isolated n a same ↔ EveryFlip n a same := by
  constructor
  · exact fun unique i ok => toggle_changes a i (unique _ (toggled_range a i) ok)
  intro localTest b bound paired
  by_cases eq : b=a
  · exact eq
  obtain ⟨i,inside⟩ := one_in_window small bound eq
  exact (localTest i (stable b _ inside paired)).elim

end
end PulseTriples

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseTriples
open HeatRing WordRecoveryBasis Frobenius.Transfer HarrisHypergraph ResilientCuts TwinLink
noncomputable section

variable {n a b z e : Nat} {w : Cable} {ws : List Cable}

theorem gate_monotone (small : e<2^n) (up : More n b a) (on : TestLine a e=true) :
    TestLine b e=true := by
  apply (test_all small).mpr
  intro i seen
  exact true_bool (fun off => impossible_pair ((test_all small).mp on i seen) (up i off))

theorem gate_meet (small : e<2^n) (a b : Nat) :
    TestLine (cap a b) e=(TestLine a e && TestLine b e) := by
  apply bool_ext
  constructor
  · intro activeMeet
    have left : More n a (cap a b) := by
      intro i off
      unfold Live at *
      rw [hit_cap,off]
      rfl
    have right : More n b (cap a b) := by
      intro i off
      unfold Live at *
      rw [hit_cap,off]
      cases hit a i.val <;> rfl
    rw [gate_monotone small left activeMeet,gate_monotone small right activeMeet]
    rfl
  intro h
  have pair : TestLine a e=true ∧ TestLine b e=true := by
    have same : ∀ x y : Bool, (x && y)=true → x=true ∧ y=true := by decide
    exact same _ _ h
  apply (test_all small).mpr
  intro i hite
  have pa := (test_all small).mp pair.1 i hite
  have pb := (test_all small).mp pair.2 i hite
  unfold Held at *
  rw [hit_cap,pa,pb]
  rfl

theorem gate_equal (small : e<2^n) (inside : Window n a z b)
    (same : TestLine a e=TestLine b e) : TestLine z e=TestLine a e := by
  apply bool_ext
  constructor
  · intro valid
    exact inside.2.elim (fun h => gate_monotone small h valid)
      (fun h => same.trans (gate_monotone small h valid))
  intro activeFirst
  apply gate_monotone small inside.1
  rw [gate_meet small,←same,activeFirst]
  rfl

theorem boolean_pair {x y z : Bool} (common : x=y → z=x) : z=x ∨ z=y := by
  cases x <;> cases y <;> cases z <;> first | exact .inl rfl | exact .inr rfl | exact .inl (common rfl)

theorem one_of_two (valid : Correct n w) (inside : Window n a z b) :
    fire (panel z) w=fire (panel a) w ∨ fire (panel z) w=fire (panel b) w := by
  rw [panel_signal valid (own_mask _ _),panel_signal valid (own_mask _ _),
    panel_signal valid (own_mask _ _)]
  exact (boolean_pair (gate_equal valid.1 inside)).imp (congrArg bit) (congrArg bit)

theorem drive_interior (valid : Good n ws) (inside : Window n a z b) (t : Nat) :
    drive (panel z) ws t=drive (panel a) ws t ∨
    drive (panel z) ws t=drive (panel b) ws t := by
  induction ws generalizing t with
  | nil => exact .inl rfl
  | cons w ws ih =>
    cases t with
    | zero => exact one_of_two (valid w (.head _)) inside
    | succ i => exact ih (fun x hx => valid x (.tail _ hx)) i

def SignalMatch (ws : List Cable) (a b : Nat) : Prop :=
  ∀ w, w∈ws → fire (panel a) w=fire (panel b) w

theorem signal_identification (small : a<2^n) (valid : Good n ws) :
    Isolated n a (SignalMatch ws) ↔ EveryFlip n a (SignalMatch ws) := by
  apply finite_diagnosis small
  intro b z inside same w hw
  exact (one_of_two (valid _ hw) inside).elim Eq.symm (fun h => (same _ hw).trans h.symm)

end
end PulseTriples

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseTriples
open HeatRing WordRecoveryBasis Frobenius.Transfer HarrisHypergraph ResilientCuts TwinLink
noncomputable section

variable {n a b z : Nat} {ws : List Cable}

def TraceMatch (ws : List Cable) (u c : Nat → UInt64) (init : UInt64 × UInt64)
    (stop a b : Nat) : Prop :=
  ∀ t, t≤stop →
    rise64 init.2 (controller (drive (panel a) ws) u c init t).2=
      rise64 init.2 (controller (drive (panel b) ws) u c init t).2

theorem same_state (g h u c : Nat → UInt64) (init : UInt64 × UInt64) (t : Nat)
    (same : rise64 init.2 (controller g u c init t).2=
      rise64 init.2 (controller h u c init t).2) :
    controller g u c init t=controller h u c init t := by
  rw [paid_word,paid_word] at same
  rw [chronological,chronological]
  have source := (totals g u c init t).1
  have sink := (totals g u c init t).2
  rw [same] at source sink
  exact Prod.ext (Tally.cancel _ _ _ (source.trans (totals h u c init t).1.symm))
    (sink.trans (totals h u c init t).2.symm)

theorem aligned_steps (g h f u c : Nat → UInt64) (init : UInt64 × UInt64)
    (choices : ∀ t, f t=g t ∨ f t=h t)
    (stop : Nat) (both : ∀ i, i≤stop → controller g u c init i=controller h u c init i) :
    controller g u c init stop=controller f u c init stop := by
  induction stop with
  | zero => rfl
  | succ t ih =>
    have prev := ih (fun i hi => both i (Nat.le_succ_of_le hi))
    cases choices t with
    | inl l => rw [controller,controller,←prev,l]
    | inr r =>
      rw [both _ (Nat.le_refl _),controller,controller,←prev,r,both t (Nat.le_succ t)]

theorem trace_inside (valid : Good n ws) (inside : Window n a z b)
    (u c : Nat → UInt64) (init : UInt64 × UInt64) (stop : Nat)
    (same : TraceMatch ws u c init stop a b) : TraceMatch ws u c init stop a z := by
  intro t le
  have p := aligned_steps (drive (panel a) ws) (drive (panel b) ws) (drive (panel z) ws)
    u c init (drive_interior valid inside) t
    (fun j hj => same_state _ _ _ _ _ _ (same j (Nat.le_trans hj le)))
  rw [p]

theorem trace_identification (small : a<2^n) (valid : Good n ws)
    (u c : Nat → UInt64) (init : UInt64 × UInt64) (stop : Nat) :
    Isolated n a (TraceMatch ws u c init stop) ↔
      EveryFlip n a (TraceMatch ws u c init stop) :=
  finite_diagnosis small _ (fun _ _ inside => trace_inside valid inside u c init stop)

theorem survey_identification (a : Panel) (q s d c : UInt64) :
    Isolated 9 (coded 9 a) (TraceMatch wires (fun _ => q) (fun _ => c) (s,d) 28) ↔
      EveryFlip 9 (coded 9 a) (TraceMatch wires (fun _ => q) (fun _ => c) (s,d) 28) :=
  trace_identification (read_mask 9 a).1 nine_valid _ _ _ _

end
end PulseTriples

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseTriples
open HeatRing WordRecoveryBasis Frobenius.Transfer HarrisHypergraph ResilientCuts TwinLink
noncomputable section

variable {n a b : Nat} {ws : List Cable} {q s d c : UInt64}

def fresh (w : Cable) (q s d c : UInt64) (a : Nat) : UInt64 :=
  rise64 d (fill64 (fire (panel a) w) q s d c)

def FreshMatch (ws : List Cable) (q s d c : UInt64) (a b : Nat) : Prop :=
  ∀ w, w∈ws → fresh w q s d c a=fresh w q s d c b

theorem single_offer (e q s d c : UInt64) :
    rise64 d (fill64 e q s d c)=send64 e q s d c := by
  have p := paid_word (fun _ => e) (fun _ => q) (fun _ => c) (s,d) 1
  change _ = Tally.add Tally.zero (send64 e q s d c) at p
  exact p.trans (Tally.zero_add _)

theorem one_given (pos : 0<q.toNat) (ready : Affordable q s d c 1) :
    send64 1 q s d c=q := by
  unfold Affordable at ready
  rw [Nat.mul_one] at ready
  apply Machine.toNat_inj
  exact (send_read _ _ _ _ _).trans ((granted pos).mpr ⟨by decide,ready⟩)

theorem fresh_active (pos : 0<q.toNat) (ready : Affordable q s d c 1)
    (w : Cable) (a : Nat) :
    active (fresh w q s d c a)=active (fire (panel a) w) := by
  unfold fresh
  rw [single_offer]
  have yes : active q=true := by
    unfold active
    apply iteFalse
    exact fun h => (Nat.not_le_of_lt ((Machine.lt_iff q 1).mp h)) pos
  unfold fire
  rw [triple_value]
  generalize (active _ && active _ && active _) = value
  cases value with
  | false => rfl
  | true =>
    change active (send64 1 q s d c)=true
    rw [one_given pos ready,yes]

theorem fire_bit (a : Panel) (w : Cable) :
    bit (active (fire a w))=fire a w := by
  unfold fire
  rw [triple_value,bit_active]

theorem fresh_equivalence (pos : 0<q.toNat) (ready : Affordable q s d c 1) :
    FreshMatch ws q s d c a b ↔ SignalMatch ws a b := by
  constructor
  · intro rows w hw
    have same := congrArg active (rows w hw)
    rw [fresh_active pos ready,fresh_active pos ready] at same
    have eq := congrArg bit same
    rw [fire_bit,fire_bit] at eq
    exact eq
  intro rows w hw
  unfold fresh
  rw [rows _ hw]

theorem fresh_identification (small : a<2^n) (valid : Good n ws) (q s d c : UInt64) :
    Isolated n a (FreshMatch ws q s d c) ↔ EveryFlip n a (FreshMatch ws q s d c) := by
  apply finite_diagnosis small
  intro b z inside same w hw
  have eq := same _ hw
  unfold fresh at *
  cases one_of_two (valid _ hw) inside with
  | inl l => rw [l]
  | inr r => rw [r];exact eq

theorem dead_records :
    FreshMatch wires 1 1 2 1 0 511 ∧ ¬SignalMatch wires 0 511 := by
  constructor
  · intro w _
    have silent : ∀ a : UInt64, send64 a 1 1 2 1=0 := by
      intro a
      unfold send64
      split <;> rfl
    unfold fresh
    rw [single_offer,single_offer,silent,silent]
  intro all
  have first : fire (panel 0) (7,0,1,2)=fire (panel 511) (7,0,1,2) :=
    all _ (.head _)
  exact (by decide : (0:UInt64)≠1) first

end
end PulseTriples

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseTriples
open HeatRing WordRecoveryBasis Frobenius.Transfer HarrisHypergraph ResilientCuts TwinLink
noncomputable section

variable {n a b : Nat} {ws : List Cable}

def Observed (ws : List Cable) (u c : Nat → UInt64) (init : UInt64 × UInt64)
    (input : Panel) (t : Nat) : UInt64 :=
  rise64 init.2 (controller (drive input ws) u c init t).2

def FitsLog (ws : List Cable) (u c : Nat → UInt64) (init : UInt64 × UInt64)
    (t : Nat) (bin : Nat → UInt64) (m : Nat) : Prop :=
  ∀ i, i≤t → Observed ws u c init (panel m) i=bin i

theorem drive_coding (valid : Good n ws) (input : Panel) (t : Nat) :
    drive (panel (coded n input)) ws t=drive input ws t := by
  induction ws generalizing t with
  | nil => rfl
  | cons w ws ih =>
    cases t with
    | zero =>
      have good := valid w (.head _)
      exact (panel_signal good (own_mask _ _)).trans (raw_signal good input).symm
    | succ i => exact ih (fun x hx => valid x (.tail _ hx)) i

theorem retain_active (valid : Good n ws)
    (u c : Nat → UInt64) (init : UInt64 × UInt64) (t : Nat) (input : Panel) :
    FitsLog ws u c init t (Observed ws u c init input) (coded n input) := by
  intro i _
  unfold Observed
  have eq := aligned_steps (drive input ws) (drive input ws) (drive (panel (coded n input)) ws)
    u c init (fun j => .inl (drive_coding valid input j)) i (fun _ _ => rfl)
  rw [eq]

theorem matching_pair {u c : Nat → UInt64} {init : UInt64 × UInt64} {t : Nat}
    {bin : Nat → UInt64} (fit : FitsLog ws u c init t bin a) :
    FitsLog ws u c init t bin b ↔ TraceMatch ws u c init t a b := by
  constructor
  · intro second i h
    exact (fit i h).trans (second i h).symm
  intro trace i h
  exact (trace i h).symm.trans (fit i h)

theorem one_flip_log (small : a<2^n) (valid : Good n ws)
    (u c : Nat → UInt64) (init : UInt64 × UInt64) (t : Nat)
    (bin : Nat → UInt64) (fit : FitsLog ws u c init t bin a) :
    (∀ m : Nat, m<2^n → FitsLog ws u c init t bin m → m=a) ↔
      (∀ i : Fin n, ¬FitsLog ws u c init t bin (toggle a i)) := by
  constructor
  · exact fun unique i ok => toggle_changes a i (unique _ (toggled_range a i) ok)
  intro rejects m bound same
  have every : EveryFlip n a (TraceMatch ws u c init t) :=
    fun i eq => rejects i ((matching_pair fit).mpr eq)
  exact (trace_identification small valid u c init t).mpr every m bound ((matching_pair fit).mp same)

theorem arbitrary_panels (valid : Good n ws) (u c : Nat → UInt64)
    (init : UInt64 × UInt64) (t : Nat) (input : Panel) :
    let log := Observed ws u c init input
    (∀ m : Nat, m<2^n → FitsLog ws u c init t log m → m=coded n input) ↔
      (∀ i : Fin n, ¬FitsLog ws u c init t log (toggle (coded n input) i)) :=
  one_flip_log (read_mask n input).1 valid u c init t _ (retain_active valid u c init t input)

theorem amplitude_loss (valid : Good n ws) (u c : Nat → UInt64)
    (init : UInt64 × UInt64) (t : Nat) :
    (1:UInt64)≠2 ∧
    Observed ws u c init (fun _ => 1) t=Observed ws u c init (fun _ => 2) t := by
  have sameCode : coded n (fun _ => 1)=coded n (fun _ => 2) := rfl
  have one := retain_active valid u c init t (fun _ => 1) t (Nat.le_refl t)
  have two := retain_active valid u c init t (fun _ => 2) t (Nat.le_refl t)
  rw [sameCode] at one
  exact ⟨by decide,one.symm.trans two⟩

end
end PulseTriples

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseTriples
open HeatRing WordRecoveryBasis Frobenius.Transfer HarrisHypergraph ResilientCuts TwinLink
noncomputable section

variable {n a : Nat} {ws : List Cable}

def accepts (ws : List Cable) (u c : Nat → UInt64) (init : UInt64 × UInt64)
    (t : Nat) (bin : Nat → UInt64) (m : Nat) : Bool :=
  (allNodes (t+1)).all (fun i => decide (Observed ws u c init (panel m) i.val=bin i.val))

def distinguishes (n : Nat) (ws : List Cable) (u c : Nat → UInt64)
    (init : UInt64 × UInt64) (t : Nat) (bin : Nat → UInt64) (m : Nat) : Bool :=
  accepts ws u c init t bin m &&
    (allNodes n).all (fun i => !accepts ws u c init t bin (toggle m i))

theorem accepts_log (ws : List Cable) (u c : Nat → UInt64)
    (init : UInt64 × UInt64) (t : Nat) (bin : Nat → UInt64) (m : Nat) :
    accepts ws u c init t bin m=true ↔ FitsLog ws u c init t bin m := by
  constructor
  · intro yes i le
    unfold accepts at yes
    exact of_decide_eq_true ((row_mem.mp yes) ⟨i,Nat.succ_le_succ le⟩ (node_appears _))
  intro events
  unfold accepts
  exact row_mem.mpr (fun i _ => decide_eq_true (events i.val (Nat.le_of_succ_le_succ i.isLt)))

theorem bool_criteria (x y : Bool) : (x && y)=true ↔ x=true ∧ y=true := by
  cases x <;> cases y <;> decide

theorem bool_negative (x : Bool) : (!x)=true ↔ ¬x=true := by
  cases x <;> decide

theorem certified_entry (small : a<2^n) (valid : Good n ws)
    (u c : Nat → UInt64) (init : UInt64 × UInt64) (t : Nat) (bin : Nat → UInt64) :
    distinguishes n ws u c init t bin a=true ↔
    FitsLog ws u c init t bin a ∧
      ∀ m : Nat, m<2^n → FitsLog ws u c init t bin m → m=a := by
  unfold distinguishes
  apply (bool_criteria _ _).trans
  constructor
  · intro h
    have first := (accepts_log _ _ _ _ _ _ _).mp h.1
    refine ⟨first,(one_flip_log small valid u c init t bin first).mpr ?_⟩
    intro i bad
    exact (bool_negative _).mp (row_mem.mp h.2 i (node_appears _))
      ((accepts_log _ _ _ _ _ _ _).mpr bad)
  intro h
  refine ⟨(accepts_log _ _ _ _ _ _ _).mpr h.1,row_mem.mpr ?_⟩
  intro i _
  exact (bool_negative _).mpr (fun ok =>
    toggle_changes a i (h.2 _ (toggled_range a i) ((accepts_log _ _ _ _ _ _ _).mp ok)))

theorem certified_search (valid : Good n ws) (u c : Nat → UInt64)
    (init : UInt64 × UInt64) (t : Nat) (bin : Nat → UInt64) (a : Panel) :
    distinguishes n ws u c init t bin (coded n a)=true ↔
    FitsLog ws u c init t bin (coded n a) ∧
      ∀ m : Nat, m<2^n → FitsLog ws u c init t bin m → m=coded n a :=
  certified_entry (read_mask n a).1 valid u c init t bin

theorem invalid_record :
    ¬FitsLog wires (fun _ => 1) (fun _ => 28) (28,0) 28 (fun _ => 1) 73 ∧
    ∀ i : Fin 9, ¬FitsLog wires (fun _ => 1) (fun _ => 28) (28,0) 28
      (fun _ => 1) (toggle 73 i) := by
  have wrong : ∀ a : Nat, ¬FitsLog wires (fun _ => 1) (fun _ => 28)
      (28,0) 28 (fun _ => 1) a := by
    intro a entriesAll
    have absurdLog : rise64 0 0=(1:UInt64) := entriesAll 0 (Nat.zero_le 28)
    exact (by decide : rise64 0 0≠(1:UInt64)) absurdLog
  exact ⟨wrong _,fun _ => wrong _⟩

end
end PulseTriples

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseTriples
open HeatRing WordRecoveryBasis Frobenius.Transfer HarrisHypergraph ResilientCuts TwinLink
noncomputable section

variable {n a b : Nat} {ws : List Cable}

theorem count_monotone (valid : Good n ws) (up : More n b a) :
    spanned (masks ws) a≤spanned (masks ws) b := by
  induction ws with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    have mono := ih (fun x hx => valid x (.tail _ hx))
    change spanned (w.1 :: masks ws) a ≤ spanned (w.1 :: masks ws) b
    rw [spanned_cons,spanned_cons]
    by_cases activeLine : TestLine a w.1=true
    · have also := gate_monotone (valid w (.head _)).1 up activeLine
      rw [iteTrue activeLine,iteTrue also]
      exact Nat.succ_le_succ mono
    rw [iteFalse activeLine]
    split
    · exact Nat.le_succ_of_le mono
    exact mono

def FinalMatch (ws : List Cable) (q s d c : UInt64) (a b : Nat) : Prop :=
  reading ws (panel a) q s d c=reading ws (panel b) q s d c

theorem final_monotone (valid : Good n ws) (up : More n b a) (q s d c : UInt64)
    (pos : 0<q.toNat) :
    (reading ws (panel a) q s d c).toNat≤(reading ws (panel b) q s d c).toNat := by
  have pick := best_survey (unpack (drive (panel a) ws)) q.toNat s.toNat d.toNat c.toNat ws.length
  obtain ⟨r,opt,p⟩ := pick
  have fit : Affordable q s d c r := opt.2.1
  have room := opt.1
  rw [count_read valid (own_mask _ _)] at room
  have bHit := (identified valid (own_mask n b) q s d c r pos).mpr
    ⟨Nat.le_trans room (count_monotone valid up),fit⟩
  unfold reading
  rw [measured_increase,p]
  change d.toNat+q.toNat*r-d.toNat≤_
  rw [Nat.add_comm d.toNat _,subTail]
  exact bHit

theorem first_near : ∀ i : Fin 9, spanned edges (toggle 73 i)≠spanned edges 73 := by
  rw [←nine_edges]
  decide +kernel

theorem equally_paid : FinalMatch wires 1 28 0 28 73 74 := by
  unfold FinalMatch
  apply Machine.toNat_inj
  change (reading _ _ _ _ _ _).toNat=(reading _ _ _ _ _ _).toNat
  rw [raw_amount _ (by decide),raw_amount _ (by decide),←nine_edges]
  decide +kernel

theorem last_value_trap :
    EveryFlip 9 73 (FinalMatch wires 1 28 0 28) ∧
    ¬Isolated 9 73 (FinalMatch wires 1 28 0 28) := by
  constructor
  · intro i same
    have e := congrArg UInt64.toNat same
    change (reading wires (panel 73) 1 28 0 28).toNat=
      (reading wires (panel (toggle 73 i)) 1 28 0 28).toNat at e
    rw [raw_amount _ (by decide),raw_amount _ (toggled_range 73 i)] at e
    exact first_near i e.symm
  exact fun unique => (by decide : ¬74=73) (unique _ (by decide) equally_paid)

end
end PulseTriples

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseTriples
open HeatRing WordRecoveryBasis Frobenius.Transfer HarrisHypergraph ResilientCuts TwinLink
noncomputable section

local instance (priority := high) thirdPin (p : Fin 3 → Prop) [DecidablePred p] :
    Decidable (∃ i, p i) := finiteCheck p

def containsCable (w : Cable) : List Cable → Bool
  | [] => false
  | x::xs => decide (w=x) || containsCable w xs

theorem cable_found {w : Cable} (ws : List Cable) (check : containsCable w ws=true) :
    w∈ws := by
  induction ws with
  | nil => exact Bool.noConfusion check
  | cons x xs ih =>
    rw [containsCable] at check
    cases (either_true _ _).mp check with
    | inl yes =>
      have same : w=x := of_decide_eq_true yes
      rw [same]
      exact .head _
    | inr rhs => exact .tail _ (ih rhs)

def camera (i j k : Fin 3) : Cable :=
  (2^i.val+2^(3+j.val)+2^(6+k.val),i.val,3+j.val,6+k.val)

def cross (m : Nat) (i j k : Fin 3) : Bool :=
  hit m i.val && hit m (3+j.val) && hit m (6+k.val)

def Anchors (m : Nat) : Prop := ∃ i j k : Fin 3, cross m i j k=true

theorem camera_present : ∀ i j k : Fin 3, camera i j k∈wires := by
  have check : ∀ i j k : Fin 3, containsCable (camera i j k) wires=true := by decide +kernel
  exact fun i j k => cable_found _ (check i j k)

theorem camera_cover (w : Cable) (member : w∈wires) :
    w=(7,0,1,2) ∨ ∃ i j k : Fin 3, w=camera i j k := by
  have check : wires.all (fun r => decide
      (r=(7,0,1,2) ∨ ∃ i j k : Fin 3, r=camera i j k))=true := by decide +kernel
  exact of_decide_eq_true (row_mem.mp check w member)

theorem nine_cover : ∀ v : Fin 9, ∃ i : Fin 3,
    v.val=i.val ∨ v.val=3+i.val ∨ v.val=6+i.val := by decide +kernel

theorem camera_bit (m : Nat) (i j k : Fin 3) :
    fire (panel m) (camera i j k)=bit (cross m i j k) :=
  triple_bits _ _ _

theorem first_bit (m : Nat) :
    fire (panel m) (7,0,1,2)=bit (TestLine m 7) :=
  panel_signal (nine_valid _ (.head _)) (own_mask _ _)

theorem signal_shape (a b : Nat) :
    SignalMatch wires a b ↔
      TestLine a 7=TestLine b 7 ∧ ∀ i j k : Fin 3, cross a i j k=cross b i j k := by
  have injective : ∀ x y, bit x=bit y → x=y := by
    intro x y eq
    exact (bit_active x).symm.trans ((congrArg active eq).trans (bit_active y))
  constructor
  · intro rows
    constructor
    · exact injective _ _ ((first_bit _).symm.trans ((rows _ (.head _)).trans (first_bit _)))
    intro i j k
    exact injective _ _ ((camera_bit _ _ _ _).symm.trans
      ((rows _ (camera_present i j k)).trans (camera_bit _ _ _ _)))
  intro shape w hw
  rcases camera_cover _ hw with first|⟨i,j,k,eq⟩
  · rw [first,first_bit,first_bit,shape.1]
  rw [eq,camera_bit,camera_bit,shape.2 i j k]

theorem active_anchor {a b : Nat} (shape : SignalMatch wires a b)
    {i j k : Fin 3} (lit : cross a i j k=true) :
    (hit a i.val=true ∧ hit a (3+j.val)=true ∧ hit a (6+k.val)=true) ∧
    (hit b i.val=true ∧ hit b (3+j.val)=true ∧ hit b (6+k.val)=true) :=
  ⟨(and_all _ _ _).mp lit,(and_all _ _ _).mp
    ((((signal_shape a b).mp shape).2 i j k).symm.trans lit)⟩

theorem anchor_identifies {a : Nat} (range : a<512) (hot : Anchors a) :
    Isolated 9 a (SignalMatch wires) := by
  intro b bound shape
  obtain ⟨i,j,k,lit⟩ := hot
  obtain ⟨⟨ai,aj,ak⟩,⟨bi,bj,bk⟩⟩ := active_anchor shape lit
  have common := ((signal_shape _ _).mp shape).2
  have left : ∀ x : Bool, (x && true && true)=x := by decide
  have mid : ∀ x : Bool, (true && x && true)=x := by decide
  apply bits_inj bound (show a<2^9 from range)
  intro x hx
  obtain ⟨v,hv⟩ := nine_cover ⟨x,hx⟩
  change x=v.val ∨ x=3+v.val ∨ x=6+v.val at hv
  rcases hv with hi|hj|hk
  · have one := common v j k
    unfold cross at one
    rw [aj,ak,bj,bk,left,left] at one
    rw [hi,one]
  · have two := common i v k
    unfold cross at two
    rw [ai,ak,bi,bk,mid,mid] at two
    rw [hj,two]
  have three := common i j v
  unfold cross at three
  rw [ai,aj,bi,bj] at three
  rw [hk]
  exact three.symm

end
end PulseTriples

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseTriples
open HeatRing WordRecoveryBasis Frobenius.Transfer HarrisHypergraph ResilientCuts TwinLink
noncomputable section

local instance (priority := high) thirdOn (p : Fin 3 → Prop) [DecidablePred p] :
    Decidable (∃ i, p i) := finiteCheck p

def unitSample (p b : Bool) : Nat :=
  (if p then 7 else 0)+(if b then 8 else 0)

def present (a : Nat) : Bool :=
  decide (∃ i : Fin 3, hit a i.val=true) &&
  decide (∃ j : Fin 3, hit a (3+j.val)=true) &&
  decide (∃ k : Fin 3, hit a (6+k.val)=true)

theorem sample_no_cross (p b : Bool) :
    unitSample p b<512 ∧ TestLine (unitSample p b) 7=p ∧ hit (unitSample p b) 3=b ∧
      ∀ i j k : Fin 3, cross (unitSample p b) i j k=false := by
  revert p b
  decide +kernel

theorem absent_collision (m : Nat) (off : ¬Anchors m) :
    ∃ b : Nat, b<512 ∧ b≠m ∧ SignalMatch wires m b := by
  let z := unitSample (TestLine m 7) (!hit m 3)
  obtain ⟨small,first,diff,quiet⟩ := sample_no_cross (TestLine m 7) (!hit m 3)
  refine ⟨z,small,?_,(signal_shape _ _).mpr ⟨first.symm,?_⟩⟩
  · intro eq
    change hit z 3=_ at diff
    rw [eq] at diff
    cases t : hit m 3 <;> rw [t] at diff <;> exact Bool.noConfusion diff
  intro i j k
  exact (flip_bool (fun h => off ⟨i,j,k,h⟩)).trans (quiet i j k).symm

theorem present_iff (a : Nat) : present a=true ↔ Anchors a := by
  unfold present
  apply (and_all _ _ _).trans
  constructor
  · intro p
    obtain ⟨i,hi⟩ := of_decide_eq_true p.1
    obtain ⟨j,hj⟩ := of_decide_eq_true p.2.1
    obtain ⟨k,hk⟩ := of_decide_eq_true p.2.2
    exact ⟨i,j,k,(and_all _ _ _).mpr ⟨hi,hj,hk⟩⟩
  rintro ⟨i,j,k,h⟩
  obtain ⟨hi,hj,hk⟩ := (and_all _ _ _).mp h
  exact ⟨decide_eq_true ⟨i,hi⟩,decide_eq_true ⟨j,hj⟩,decide_eq_true ⟨k,hk⟩⟩

theorem signal_exact {a : Nat} (small : a<512) :
    Isolated 9 a (SignalMatch wires) ↔ present a=true := by
  constructor
  · intro unique
    by_cases h : present a=true
    · exact h
    obtain ⟨m,range,other,same⟩ := absent_collision a (fun p => h ((present_iff a).mpr p))
    exact (other (unique m range same)).elim
  exact fun bright => anchor_identifies small ((present_iff _).mp bright)

theorem fresh_exact {a : Nat} (small : a<512) {q s d c : UInt64}
    (pos : 0<q.toNat) (ready : Affordable q s d c 1) :
    Isolated 9 a (FreshMatch wires q s d c) ↔ present a=true := by
  apply Iff.trans _ (signal_exact small)
  constructor
  · exact fun unique m valid same => unique m valid ((fresh_equivalence pos ready).mpr same)
  exact fun unique m valid same => unique m valid ((fresh_equivalence pos ready).mp same)

theorem exact_recoverable_count :
    ((allNodes 512).filter (fun i => present i.val)).length=343 := by decide +kernel

theorem combined_loss :
    Isolated 9 73 (FreshMatch wires 1 1 0 1) ∧ ¬ Isolated 9 73 (FinalMatch wires 1 28 0 28) :=
  ⟨(fresh_exact (by decide : 73<512) (by decide : 0<(1:UInt64).toNat)
      (show Affordable 1 1 0 1 1 from ⟨Nat.le_refl _,Nat.le_refl _⟩)).mpr (by decide +kernel),
    last_value_trap.2⟩

end
end PulseTriples

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseTriples
open HeatRing WordRecoveryBasis Frobenius.Transfer HarrisHypergraph ResilientCuts TwinLink
noncomputable section

variable {n a b : Nat} {ws : List Cable} {q s d c : UInt64}

theorem first_count (a : Nat) (w : Cable) (ws : List Cable) :
    entries (unpack (drive (panel a) (w::ws))) 1=(fire (panel a) w).toNat := by
  rw [drive_step,←fire_bit (panel a) w]
  cases active (fire (panel a) w) <;> rfl

theorem compared_entries (a b : Nat) (ws : List Cable)
    (same : ∀ t, t≤ws.length → entries (unpack (drive (panel a) ws)) t=
      entries (unpack (drive (panel b) ws)) t) :
    SignalMatch ws a b := by
  induction ws with
  | nil => intro _ h;cases h
  | cons w ws ih =>
    have head := same 1 (Nat.succ_le_succ (Nat.zero_le _))
    rw [first_count,first_count] at head
    have eq : fire (panel a) w=fire (panel b) w := Machine.toNat_inj _ _ head
    have tails : SignalMatch ws a b := by
      apply ih
      intro t le
      have step := same (t+1) (Nat.succ_le_succ le)
      rw [drive_step,drive_step,eq] at step
      split at step
      · exact step
      exact addRightCancel 1 step
    intro x h
    cases h with
    | head => exact eq
    | tail _ mem => exact tails x mem

theorem sufficient_trace (pos : 0<q.toNat) (ready : Affordable q s d c ws.length)
    (trace : TraceMatch ws (fun _ => q) (fun _ => c) (s,d) ws.length a b) :
    SignalMatch ws a b := by
  apply compared_entries
  intro t le
  have fit : ∀ g : Nat → UInt64, Affordable q s d c (entries (unpack g) t) :=
    fun g => feasible_down (Nat.mul_le_mul_left q.toNat (Nat.le_trans (entry_bound _ _) le)) ready
  have amount : measure (drive (panel a) ws) q s d c t=
      measure (drive (panel b) ws) q s d c t := trace t le
  have real := congrArg UInt64.toNat amount
  change (measure _ _ _ _ _ _).toNat=(measure _ _ _ _ _ _).toNat at real
  rw [maximum_reading _ _ _ _ _ _ (fit _),maximum_reading _ _ _ _ _ _ (fit _)] at real
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq real) pos)
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq real.symm) pos)

theorem same_gate_drive (same : SignalMatch ws a b) (t : Nat) :
    drive (panel a) ws t=drive (panel b) ws t := by
  induction ws generalizing t with
  | nil => rfl
  | cons w ws ih =>
    cases t with
    | zero => exact same w (.head _)
    | succ i => exact ih (fun x hx => same x (.tail _ hx)) i

theorem same_gate_trace (same : SignalMatch ws a b)
    (u c : Nat → UInt64) (init : UInt64 × UInt64) (stop : Nat) :
    TraceMatch ws u c init stop a b := by
  intro t _
  have identical := aligned_steps (drive (panel b) ws) (drive (panel b) ws)
    (drive (panel a) ws) u c init (fun i => .inl (same_gate_drive same i)) t
    (fun _ _ => rfl)
  rw [identical]

theorem logged_exact {a : Nat} (small : a<512) (pos : 0<q.toNat)
    (ready : Affordable q s d c 28) :
    Isolated 9 a (TraceMatch wires (fun _ => q) (fun _ => c) (s,d) 28) ↔
      present a=true := by
  apply Iff.trans _ (signal_exact small)
  constructor
  · exact fun unique m valid same => unique m valid (same_gate_trace same _ _ _ _)
  exact fun unique m valid same => unique m valid
    (sufficient_trace (ws:=wires) pos ready same)

end
end PulseTriples

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseTriples
open HeatRing WordRecoveryBasis Frobenius.Transfer HarrisHypergraph ResilientCuts TwinLink
noncomputable section

theorem chamber_balanced (g u c : Nat → UInt64) (init : UInt64 × UInt64) (t : Nat) :
    (controller g u c init t).1.toNat+(controller g u c init t).2.toNat =
      init.1.toNat + init.2.toNat := by
  have bal := all_balance (unpack g) (unpack u) (unpack c) (readPair init) t
  rw [←decoded_state] at bal
  exact bal

theorem chamber_exact (g u c : Nat → UInt64) (init : UInt64 × UInt64) (t : Nat) :
    let x := controller g u c init t
    let y := controller g u c init (t+1)
    let p := send64 (g t) (u t) x.1 x.2 (c t)
    Law x.1.toNat x.2.toNat (c t).toNat p.toNat ∧
    y.1.toNat=x.1.toNat-p.toNat ∧
    y.2.toNat=x.2.toNat+p.toNat ∧
    y.2.toNat≤high x.2.toNat (c t).toNat :=
  certified_step _ _ _ _ _

theorem chamber_certificate {n : Nat} {ws : List Cable} (valid : Good n ws)
    (a : Panel) (q s d c : UInt64) :
    let g := drive a ws
    let log := Observed ws (fun _ => q) (fun _ => c) (s,d) a
    (∀ t, (bench g q s d c t).1.toNat+(bench g q s d c t).2.toNat=s.toNat+d.toNat) ∧
    (∀ t, readPair (bench g q s d c t)=
      survey (unpack g) q.toNat s.toNat d.toNat c.toNat t) ∧
    entries (unpack g) ws.length=spanned (masks ws) (coded n a) ∧
    (∀ k, 0<q.toNat → (q.toNat*k≤(reading ws a q s d c).toNat ↔
      k≤spanned (masks ws) (coded n a) ∧ Affordable q s d c k)) ∧
    (distinguishes n ws (fun _ => q) (fun _ => c) (s,d) ws.length log (coded n a)=true ↔
      ∀ m : Nat, m<2^n → FitsLog ws (fun _ => q) (fun _ => c) (s,d) ws.length log m →
        m=coded n a) := by
  dsimp only
  refine ⟨fun _ => chamber_balanced _ _ _ _ _,fun _ => measured_truth _ _ _ _ _ _,
    count_read valid (read_mask n a).2,fun _ => identified valid (read_mask n a).2 _ _ _ _ _,?_⟩
  apply (certified_search valid _ _ _ _ _ a).trans
  exact ⟨fun h => h.2,fun h => ⟨retain_active valid _ _ _ _ a,h⟩⟩

theorem pulse_packing_certificate (a : Panel) (q s d c : UInt64) :
    (∀ t, readPair (bench (drive a wires) q s d c t)=
      survey (unpack (drive a wires)) q.toNat s.toNat d.toNat c.toNat t) ∧
    (∀ j k, 0<q.toNat → (Reaches q s d c j k ↔
      j≤9 ∧ k≤peak j ∧ Affordable q s d c k)) ∧
    (∀ j k, Reaches 1 28 0 28 j k ↔ subgraph 9 edges j k) ∧
    (Isolated 9 (coded 9 a) (TraceMatch wires (fun _ => q) (fun _ => c) (s,d) 28) ↔
      EveryFlip 9 (coded 9 a) (TraceMatch wires (fun _ => q) (fun _ => c) (s,d) 28)) ∧
    (0<q.toNat → Affordable q s d c 28 →
      (Isolated 9 (coded 9 a) (TraceMatch wires (fun _ => q) (fun _ => c) (s,d) 28) ↔
        present (coded 9 a)=true)) ∧
    ¬ ∀ n : Nat, ∀ es : List Nat,
      es.Nodup → (∀ e ∈ es, e < 2^(3*n) ∧ (vertices (3*n) e).length = 3) →
      n^3 + 1 ≤ es.length → subgraph (3*n) es 4 3 ∨ subgraph (3*n) es 5 7 :=
  ⟨(chamber_certificate nine_valid a q s d c).2.1,reachable_exact q s d c,actual_board,
    survey_identification a q s d c,logged_exact (read_mask 9 a).1,harris_answer⟩

end
end PulseTriples
