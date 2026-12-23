/- Copyright (c) 2026 Natsuki Yamaguchi. Licensed under CC BY-NC 4.0 (https://creativecommons.org/licenses/by-nc/4.0/). No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. -/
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
namespace GridLists
private theorem loopMem (x : Nat) : ∀ n (xs : List Nat), x∈List.range.loop n xs ↔ x<n ∨ x∈xs
  | 0,_ => ⟨fun h=>.inr h,fun h=>h.elim (fun e=>(Nat.not_lt_zero _ e).elim) id⟩
  | n+1,xs => by
    have ih := loopMem x n (n::xs)
    constructor
    · intro h; cases ih.mp h with
      | inl l => exact .inl (Nat.lt_succ_of_lt l)
      | inr r => cases r with
        | head => exact .inl (Nat.lt_succ_self _)
        | tail _ m => exact .inr m
    · rintro (h|m)
      · cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
        | inl e => exact ih.mpr (.inr (e ▸ List.Mem.head _))
        | inr l => exact ih.mpr (.inl l)
      · exact ih.mpr (.inr (.tail _ m))
private theorem rangeMem {x n : Nat} : x∈List.range n ↔ x<n :=
  ⟨fun h=>(loopMem _ _ _).mp h |>.elim id (fun e=>nomatch e),fun h=>(loopMem _ _ _).mpr (.inl h)⟩
end GridLists
namespace BasicFinite
private theorem andRule (a b : Bool) : (a && b)=true ↔ a=true ∧ b=true := by
  cases a <;> cases b <;> decide
private theorem orRule (a b : Bool) : (a || b)=true ↔ a=true ∨ b=true := by
  cases a <;> cases b <;> decide
end BasicFinite

/-! Erdős 619, the triangle-free extension problem. Add each missing
edge unless it would close a triangle. Once a pair is at distance at
most two, later edge additions preserve its path. -/
namespace TriangleFreeExtension

abbrev Graph (n : Nat) := Fin n → Fin n → Bool
noncomputable def Simple {n} (g : Graph n) := (∀ x, g x x=false) ∧ ∀ x y, g x y=g y x
noncomputable def same {n} (x y : Fin n) := Nat.beq x.val y.val

noncomputable def insertEdge {n} (g : Graph n) (a b x y : Fin n) : Bool :=
  g x y || (same x a && same y b) || (same x b && same y a)

end TriangleFreeExtension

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

namespace Rotor
open HeatRing WordRecoveryBasis
section
variable {G R : Type} [Tally R]

/-- Every occurrence of a port on the roster contributes once. -/
def total (stock : G → R) : List G → R
  | [] => Tally.zero
  | i::xs => Tally.add (total stock xs) (stock i)

theorem interchange (s t u v : R) :
    Tally.add (Tally.add s t) (Tally.add u v)=Tally.add (Tally.add s u) (Tally.add t v) := by
  rw [Tally.assoc,←Tally.assoc t,Tally.comm t,Tally.assoc u,Tally.assoc]

theorem total_congr (xs : List G) {a b : G → R} (e : ∀ i, a i=b i) :
    total a xs=total b xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [total,total,ih,e]

theorem total_zero (xs : List G) : total (fun _ => (Tally.zero : R)) xs=Tally.zero := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [total,ih,Tally.zero_add]

theorem total_add (xs : List G) (a b : G → R) :
    total (fun i => Tally.add (a i) (b i)) xs=Tally.add (total a xs) (total b xs) := by
  induction xs with
  | nil => exact (Tally.zero_add _).symm
  | cons i xs ih => rw [total,total,total,ih,interchange]

theorem transpose (xs ys : List G) (v : G → G → R) :
    total (fun j => total (fun i => v i j) xs) ys =
      total (fun i => total (fun j => v i j) ys) xs := by
  induction xs with
  | nil => exact total_zero ys
  | cons i xs ih =>
    change total (fun j => Tally.add (total (fun k => v k j) xs) (v i j)) ys =
      Tally.add (total (fun k => total (fun j => v k j) ys) xs) (total (v i) ys)
    rw [total_add ys (fun j => total (fun k => v k j) xs) (v i),ih]

variable [DecidableEq G]

def gate (port dest : G) (v : R) : R :=
  if port=dest then v else Tally.zero

def incoming (xs : List G) (f : G → G) (stock : G → R) (j : G) : R :=
  total (fun i => gate j (f i) (stock i)) xs

def count (xs : List G) (f : G → G) (j : G) : Nat :=
  incoming xs f (fun _ => 1) j

def Roster (xs : List G) : Prop := ∀ i, count xs id i=1

theorem incoming_cons (i : G) (xs : List G) (f : G → G) (stock : G → R) (j : G) :
    incoming (i::xs) f stock j=Tally.add (incoming xs f stock j) (gate j (f i) (stock i)) := rfl

theorem count_cons (i : G) (xs : List G) (f : G → G) (j : G) :
    count (i::xs) f j=count xs f j + gate j (f i) 1 := rfl

theorem vacant (xs : List G) (f : G → G) (stock : G → R) (j : G) (h : count xs f j=0) :
    incoming xs f stock j=Tally.zero := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [count_cons] at h
    rw [incoming_cons]
    unfold gate at h ⊢
    by_cases hit : j=f i
    · rw [iteTrue hit] at h
      exact Nat.noConfusion h
    rw [iteFalse hit] at h ⊢
    rw [ih h,Tally.zero_add]

theorem single {xs : List G} (stock : G → R) (j : G) (h : count xs id j=1) :
    incoming xs id stock j=stock j := by
  induction xs with
  | nil => exact (Nat.zero_ne_one h).elim
  | cons i xs ih =>
    rw [count_cons] at h
    rw [incoming_cons]
    unfold gate at h ⊢
    by_cases hit : j=id i
    · rw [iteTrue hit] at h ⊢
      rw [vacant _ _ _ _ (Nat.succ.inj h),Tally.zero_add]
      exact congrArg stock hit.symm
    rw [iteFalse hit] at h ⊢
    rw [ih h,Tally.comm,Tally.zero_add]

theorem stream_total {xs : List G} (valid : Roster xs) (f : G → G) (stock : G → R) :
    total (incoming xs f stock) xs=total stock xs := by
  have symmetry (i j : G) (v : R) : gate j i v=gate i j v := by
    unfold gate
    by_cases h : i=j
    · rw [h]
    rw [iteFalse h, iteFalse (fun e => h e.symm)]
  refine (transpose xs xs (fun i j => gate j (f i) (stock i))).trans ?_
  apply total_congr
  intro i
  exact (total_congr xs (fun j => symmetry (f i) j (stock i))).trans
    (single (fun _ => stock i) _ (valid (f i)))

end
section
variable {G : Type}
def NoMerge (f : G → G) : Prop := ∀ i j, f i=f j → i=j
end
section
variable {G : Type} [DecidableEq G] {xs : List G}
theorem dispatch {R : Type} [Tally R] (valid : Roster xs) {f : G → G}
    (unique : NoMerge f) (stock : G → R) (i : G) : incoming xs f stock (f i)=stock i := by
  refine Eq.trans ?_ (single stock i (valid i))
  unfold incoming
  apply total_congr
  intro j
  unfold gate
  by_cases same : i=id j
  · have eqn : f i=f j := congrArg f same
    rw [iteTrue same,iteTrue eqn]
  have no : f i≠f j := fun e => same (unique _ _ e)
  rw [iteFalse no,iteFalse same]
end
end Rotor

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace TwinLink
open HeatRing WordRecoveryBasis Rotor Frobenius.Transfer TriangleFreeExtension
section

variable {n : Nat}

def prefixNodes (n : Nat) : (k : Nat) → k≤n → List (Fin n)
  | 0,_ => []
  | k+1,h => ⟨k,h⟩ :: prefixNodes n k (Nat.le_of_succ_le h)

def allNodes (n : Nat) : List (Fin n) := prefixNodes n n (Nat.le_refl _)

theorem prefix_count (k : Nat) (h : k≤n) (i : Fin n) :
    count (prefixNodes n k h) id i=if i.val<k then 1 else 0 := by
  induction k with
  | zero =>
    rw [iteFalse (Nat.not_lt_zero _)]
    rfl
  | succ k ih =>
    rw [prefixNodes,count_cons,ih]
    unfold gate
    by_cases same : i.val=k
    · have eqn : i=id (⟨k,h⟩ : Fin n) := Fin.ext same
      rw [iteTrue eqn,same,iteFalse (Nat.lt_irrefl _),iteTrue (Nat.lt_succ_self _)]
    have ne : i≠id (⟨k,h⟩ : Fin n) := fun e => same (congrArg Fin.val e)
    rw [iteFalse ne]
    by_cases lt : i.val<k
    · rw [iteTrue lt,iteTrue (Nat.lt_succ_of_lt lt)]
      rfl
    have ge := Nat.lt_of_le_of_ne (Nat.le_of_not_lt lt) (fun e => same e.symm)
    rw [iteFalse lt,iteFalse (Nat.not_lt_of_ge ge)]
    rfl

theorem node_list (n : Nat) : Roster (allNodes n) := by
  intro i
  unfold allNodes
  rw [prefix_count,iteTrue i.isLt]

theorem prefix_length (k : Nat) (h : k≤n) : (prefixNodes n k h).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ (ih (Nat.le_of_succ_le h))

theorem node_length (n : Nat) : (allNodes n).length=n :=
  prefix_length n (Nat.le_refl n)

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

namespace TwinLink
open HeatRing WordRecoveryBasis Rotor Frobenius.Transfer TriangleFreeExtension
section

variable {R : Type} [Tally R] [Scale R]

def dose (enabled source sink : R) : R :=
  if Scale.lt enabled Scale.unit then Tally.zero else
  if Scale.lt source sink then Tally.zero else Scale.minus source sink

def level (enabled source sink : R) : R :=
  Tally.add (Scale.minus source (dose enabled source sink)) (dose enabled sink source)

theorem dose_value (e s d : Nat) :
    dose e s d=if e<1 then 0 else s-d := by
  change (if e<1 then 0 else if s<d then 0 else s-d) = _
  by_cases lt : s<d
  · rw [iteTrue lt,sub_empty (Nat.le_of_lt lt)]
  rw [iteFalse lt]

theorem maximum_dose (s d q : Nat) : Law s d s q ↔ q≤dose 1 s d := by
  rw [dose_value,iteFalse (Nat.lt_irrefl 1)]
  exact (law_iff s d s q).trans ⟨fun h => h.2,fun h => ⟨Nat.le_trans h (Nat.sub_le _ _),h⟩⟩

theorem active_law (e s d : Nat) : Law s d s (dose e s d) := by
  apply (maximum_dose _ _ _).mpr
  rw [dose_value e,dose_value 1,iteFalse (Nat.lt_irrefl 1)]
  by_cases h : e<1
  · rw [iteTrue h]
    exact Nat.zero_le _
  rw [iteFalse h]
  exact Nat.le_refl _

theorem pay_gap {s d : Nat} (h : d≤s) : s-(s-d)=d := by
  apply addRightCancel (s-d)
  rw [putBack (Nat.sub_le s d),Nat.add_comm,putBack h]

theorem after_local (e s d : Nat) : level e s d=if e<1 then s else d := by
  change s-dose e s d + dose e d s=_
  rw [dose_value,dose_value]
  by_cases h : e<1
  · rw [iteTrue h,iteTrue h,iteTrue h,Nat.sub_zero,Nat.add_zero]
  rw [iteFalse h,iteFalse h,iteFalse h]
  cases Nat.le_total s d with
  | inl le => rw [sub_empty le,Nat.sub_zero,Nat.add_comm,putBack le]
  | inr le => rw [sub_empty le,pay_gap le,Nat.add_zero]

end
end TwinLink

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace TwinLink
open HeatRing WordRecoveryBasis Rotor Frobenius.Transfer TriangleFreeExtension
section

variable {W : Type} [Machine W]

theorem dose_read (e s d : W) :
    Machine.toNat (dose e s d)=dose (Machine.toNat e) (Machine.toNat s) (Machine.toNat d) := by
  change Machine.toNat (if Machine.lt e Machine.one then Machine.zero else
    if Machine.lt s d then Machine.zero else Machine.sub s d) =
    if Machine.toNat e < 1 then 0 else
    if Machine.toNat s < Machine.toNat d then 0 else Machine.toNat s - Machine.toNat d
  apply selected _ _ _ _ rfl Machine.toNat_one (fun _ => Machine.toNat_zero)
  intro _
  exact selected _ _ _ _ rfl rfl (fun _ => Machine.toNat_zero)
      (fun h => (exact_remainder s d).mpr (Nat.le_of_not_lt h))

theorem proposal_iff (s d q : W) :
    Law (Machine.toNat s) (Machine.toNat d) (Machine.toNat s) (Machine.toNat q) ↔
      Exact s d q ∧ Machine.toNat (move s d q).2 ≤ high (Machine.toNat d) (Machine.toNat s) :=
  law_execution s d q _ (Machine.toNat_lt s)

theorem dose_law (e s d : W) :
    Law (Machine.toNat s) (Machine.toNat d) (Machine.toNat s) (Machine.toNat (dose e s d)) := by
  rw [dose_read]
  exact active_law _ _ _

theorem dose_exact (e s d : W) :
    Exact s d (dose e s d) ∧ Machine.toNat (move s d (dose e s d)).2 ≤
      high (Machine.toNat d) (Machine.toNat s) :=
  (proposal_iff s d _).mp (dose_law e s d)

theorem intermediate_safe (e s d : W) :
    Machine.toNat (Machine.sub s (dose e s d))=Machine.toNat s-Machine.toNat (dose e s d) ∧
    Machine.toNat (Machine.sub s (dose e s d)) + Machine.toNat (dose e d s)<Machine.size W := by
  have lower := (exact_iff_bounds _ _ _).mp (dose_exact e s d).1
  have upper := (exact_iff_bounds _ _ _).mp (dose_exact e d s).1
  have sub := (exact_remainder _ _).mpr lower.1
  refine ⟨sub,?_⟩
  rw [sub]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.sub_le _ _) _) upper.2

theorem level_read (e s d : W) :
    Machine.toNat (level e s d)=level (Machine.toNat e) (Machine.toNat s) (Machine.toNat d) := by
  have safe := intermediate_safe e s d
  change Machine.toNat (Machine.add (Machine.sub s (dose e s d)) (dose e d s)) =
    Machine.toNat s - dose (Machine.toNat e) (Machine.toNat s) (Machine.toNat d)
      + dose (Machine.toNat e) (Machine.toNat d) (Machine.toNat s)
  rw [(exact_inflow _ _).mpr safe.2,safe.1,dose_read,dose_read]

theorem level_word (e s d : W) : level e s d=if Machine.lt e Machine.one then s else d := by
  apply Machine.toNat_inj
  rw [level_read,after_local]
  exact (selected _ _ _ _ rfl Machine.toNat_one (fun _ => rfl) (fun _ => rfl)).symm

end
end TwinLink

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace TwinLink
open HeatRing WordRecoveryBasis Rotor Frobenius.Transfer TriangleFreeExtension
section

def dose64 (enabled source sink : UInt64) : UInt64 :=
  if enabled < 1 then 0 else
  if source < sink then 0 else source - sink

def level64 (enabled source sink : UInt64) : UInt64 :=
  source - dose64 enabled source sink + dose64 enabled sink source

def trail64 (prior left right : UInt64) : UInt64 :=
  if prior < 1 then
    if left < 1 then 0 else
    if right < 1 then 0 else 1
  else 1

def insert64 (same direct common : UInt64) : UInt64 :=
  if same < 1 then
    if direct < 1 then
      if common < 1 then 1 else 0
    else 0
  else 0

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

namespace TwinLink
open HeatRing WordRecoveryBasis Rotor Frobenius.Transfer TriangleFreeExtension
section

variable {n : Nat} {R : Type}

abbrev Link (n : Nat) := Fin n × Fin n

def partner (p : Link n) (i : Fin n) : Fin n :=
  if i=p.1 then p.2 else if i=p.2 then p.1 else i

def swap (g : Graph n) (p : Link n) (i : Fin n) : Fin n :=
  if g p.1 p.2=true then partner p i else i

def pulseField (g : Graph n) (p : Link n) (a : Fin n → R) (i : Fin n) : R :=
  a (swap g p i)

def localField (g : Graph n) (p : Link n) (a : Fin n → Nat) (i : Fin n) : Nat :=
  level (bit (g p.1 p.2)).toNat (a i) (a (partner p i))

def localBoard (g : Graph n) (p : Link n) (a : Fin n → UInt64) (i : Fin n) : UInt64 :=
  level64 (bit (g p.1 p.2)) (a i) (a (partner p i))

def read (a : Fin n → UInt64) (i : Fin n) := (a i).toNat

theorem partner_first (p : Link n) : partner p p.1=p.2 := by
  unfold partner
  rw [iteTrue (Eq.refl _)]

theorem partner_last (p : Link n) : partner p p.2=p.1 := by
  unfold partner
  by_cases same : p.2=p.1
  · rw [iteTrue same,same]
  rw [iteFalse same,iteTrue (Eq.refl _)]

theorem partner_other (p : Link n) (i : Fin n) (a : i≠p.1) (b : i≠p.2) : partner p i=i := by
  unfold partner
  rw [iteFalse a,iteFalse b]

theorem partner_inverse (p : Link n) (i : Fin n) : partner p (partner p i)=i := by
  by_cases first : i=p.1
  · rw [first,partner_first,partner_last]
  by_cases last : i=p.2
  · rw [last,partner_last,partner_first]
  rw [partner_other p i first last,partner_other p i first last]

theorem swap_closed (g : Graph n) (p : Link n) (off : g p.1 p.2≠true) (i : Fin n) :
    swap g p i=i := by unfold swap;rw [iteFalse off]

theorem swap_open (g : Graph n) (p : Link n) (on : g p.1 p.2=true) (i : Fin n) :
    swap g p i=partner p i := by unfold swap;rw [iteTrue on]

theorem flip_twice (g : Graph n) (p : Link n) (i : Fin n) : swap g p (swap g p i)=i := by
  by_cases on : g p.1 p.2=true
  · rw [swap_open _ _ on,swap_open _ _ on,partner_inverse]
  rw [swap_closed _ _ on,swap_closed _ _ on]

theorem swap_injective (g : Graph n) (p : Link n) : NoMerge (swap g p) :=
  fun i j h => (flip_twice g p i).symm.trans ((congrArg (swap g p) h).trans (flip_twice g p j))

theorem swap_wait (g : Graph n) (i j : Fin n) : swap g (i,i) j=j := by
  by_cases on : g i i=true
  · rw [swap_open g (i,i) on]
    by_cases same : j=i
    · rw [same];exact partner_first (i,i)
    exact partner_other _ _ same same
  exact swap_closed _ _ on _

theorem swap_send {g : Graph n} {i j : Fin n} (edge : g i j=true) : swap g (i,j) i=j :=
  (swap_open g (i,j) edge i).trans (partner_first _)

theorem true_actuation (g : Graph n) (p : Link n) (a : Fin n → Nat) (i : Fin n) :
    localField g p a i=pulseField g p a i := by
  unfold localField pulseField swap
  rw [after_local]
  cases g p.1 p.2 <;> rfl

theorem board_actuation (g : Graph n) (p : Link n) (a : Fin n → UInt64) (i : Fin n) :
    localBoard g p a i=pulseField g p a i := by
  unfold localBoard pulseField swap
  change level (bit (g p.1 p.2)) (a i) (a (partner p i)) = _
  rw [level_word]
  cases g p.1 p.2 <;> rfl

end
end TwinLink

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace TwinLink
open HeatRing WordRecoveryBasis Rotor Frobenius.Transfer TriangleFreeExtension
section

variable {n : Nat} {R : Type}

def original (g : Graph n) (u : Nat → Link n) : Nat → Fin n → Fin n
  | 0,i => i
  | t+1,i => original g u t (swap g (u t) i)

def place (g : Graph n) (u : Nat → Link n) (i : Fin n) : Nat → Fin n
  | 0 => i
  | t+1 => swap g (u t) (place g u i t)

def signal (g : Graph n) (u : Nat → Link n) (a : Fin n → R) : Nat → Fin n → R
  | 0 => a
  | t+1 => pulseField g (u t) (signal g u a t)

def network (g : Graph n) (u : Nat → Link n) (a : Fin n → Nat) : Nat → Fin n → Nat
  | 0 => a
  | t+1 => localField g (u t) (network g u a t)

def board (g : Graph n) (u : Nat → Link n) (a : Fin n → UInt64) : Nat → Fin n → UInt64
  | 0 => a
  | t+1 => localBoard g (u t) (board g u a t)

def unwind (g : Graph n) (u : Nat → Link n) : Nat → (Fin n → Nat) → Fin n → Nat
  | 0,z => z
  | t+1,z => unwind g u t (localField g (u t) z)

def replay (g : Graph n) (u : Nat → Link n) : Nat → (Fin n → UInt64) → Fin n → UInt64
  | 0,z => z
  | t+1,z => replay g u t (localBoard g (u t) z)

variable (g : Graph n) (u : Nat → Link n)

theorem restore_origin (i : Fin n) (t : Nat) : original g u t (place g u i t)=i := by
  induction t with
  | zero => rfl
  | succ t ih => rw [place,original,flip_twice,ih]

theorem restore_place (t : Nat) (i : Fin n) : place g u (original g u t i) t=i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => rw [original,place,ih,flip_twice]

theorem trace_signal (a : Fin n → R) (t : Nat) (i : Fin n) :
    signal g u a t i=a (original g u t i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => exact ih _

theorem trace_network (a : Fin n → Nat) (t : Nat) (i : Fin n) :
    network g u a t i=a (original g u t i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => rw [network,true_actuation];exact ih _

theorem trace_board (a : Fin n → UInt64) (t : Nat) (i : Fin n) :
    board g u a t i=a (original g u t i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => rw [board,board_actuation];exact ih _

theorem machine_physics (a : Fin n → UInt64) (t : Nat) (i : Fin n) :
    read (board g u a t) i=network g u (read a) t i := by
  rw [trace_network]
  exact congrArg UInt64.toNat (trace_board g u a t i)

theorem trace_unwind (t : Nat) (b : Fin n → Nat) (i : Fin n) :
    unwind g u t b i=b (place g u i t) := by
  induction t generalizing b with
  | zero => rfl
  | succ t ih => rw [unwind,ih,true_actuation];rfl

theorem trace_replay (t : Nat) (b : Fin n → UInt64) (i : Fin n) :
    replay g u t b i=b (place g u i t) := by
  induction t generalizing b with
  | zero => rfl
  | succ t ih => rw [replay,ih,board_actuation];rfl

theorem physical_inverse (a : Fin n → Nat) (t : Nat) (i : Fin n) :
    unwind g u t (network g u a t) i=a i := by
  rw [trace_unwind,trace_network,restore_origin]

theorem restore_board (a : Fin n → UInt64) (t : Nat) (i : Fin n) :
    replay g u t (board g u a t) i=a i := by
  rw [trace_replay,trace_board,restore_origin]

end
end TwinLink

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace TwinLink
open HeatRing WordRecoveryBasis Rotor Frobenius.Transfer TriangleFreeExtension
section

variable {n : Nat} {R : Type} [Tally R]

theorem chosen_origin (g : Graph n) (p : Link n) (a : Fin n → R) (i : Fin n) :
    incoming (allNodes n) (swap g p) a i=pulseField g p a i := by
  have h := dispatch (node_list n) (swap_injective g p) a (swap g p i)
  rw [flip_twice] at h
  exact h

theorem one_total (g : Graph n) (p : Link n) (a : Fin n → R) :
    total (pulseField g p a) (allNodes n)=total a (allNodes n) :=
  (total_congr _ (chosen_origin g p a)).symm.trans (stream_total (node_list n) (swap g p) a)

variable (g : Graph n) (u : Nat → Link n)

theorem total_signal (a : Fin n → R) (t : Nat) :
    total (signal g u a t) (allNodes n)=total a (allNodes n) := by
  induction t with
  | zero => rfl
  | succ t ih => exact (one_total _ _ _).trans ih

theorem total_physical (a : Fin n → Nat) (t : Nat) :
    total (network g u a t) (allNodes n)=total a (allNodes n) :=
  (total_congr _ (fun i => (trace_network g u a t i).trans (trace_signal g u a t i).symm)).trans
    (total_signal g u a t)

theorem total_words (a : Fin n → UInt64) (t : Nat) :
    total (read (board g u a t)) (allNodes n)=total (read a) (allNodes n) :=
  (total_congr _ (machine_physics g u a t)).trans (total_physical g u (read a) t)

theorem next_truth (a : Fin n → UInt64) (t : Nat) (i : Fin n) :
    let f := bit (g (u t).1 (u t).2)
    let s := board g u a t i
    let d := board g u a t (partner (u t) i)
    let p := dose64 f s d
    Law s.toNat d.toNat s.toNat p.toNat ∧ Exact s d p ∧
    level64 f s d=board g u a (t+1) i ∧
    read (board g u a (t+1)) i=network g u (read a) (t+1) i :=
  let f := bit (g (u t).1 (u t).2)
  let s := board g u a t i
  let d := board g u a t (partner (u t) i)
  ⟨dose_law f s d,(dose_exact f s d).1,rfl,machine_physics g u a _ i⟩

end
end TwinLink

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace TwinLink
open HeatRing WordRecoveryBasis Rotor Frobenius.Transfer TriangleFreeExtension
section

variable {n : Nat} {g : Graph n}

def Sends (g : Graph n) (x y : Fin n) (t : Nat) : Prop :=
  ∃ u, ∀ a : Fin n → UInt64, board g u a t y=a x

def Arrives (g : Graph n) (x y : Fin n) (t : Nat) : Prop :=
  ∃ u, place g u x t=y

def mark (x i : Fin n) : UInt64 := if i=x then 1 else 0

theorem mark_iff (x i : Fin n) : mark x i=1 ↔ i=x := by
  unfold mark
  by_cases same : i=x
  · rw [iteTrue same]
    exact ⟨fun _ => same,fun _ => rfl⟩
  rw [iteFalse same]
  exact ⟨fun h => ((by decide : (0:UInt64)≠1) h).elim,fun h => (same h).elim⟩

theorem where_iff (u : Nat → Link n) (t : Nat) (x y : Fin n) :
    place g u x t=y ↔ original g u t y=x := by
  constructor
  · intro h
    rw [←h,restore_origin]
  intro h
  rw [←h,restore_place]

theorem mark_reaches (u : Nat → Link n) (t : Nat) (x y : Fin n) :
    board g u (mark x) t y=1 ↔ place g u x t=y := by
  rw [trace_board]
  exact (mark_iff _ _).trans (where_iff u t x y).symm

theorem reading_test (u : Nat → Link n) (t : Nat) (x y : Fin n) :
    (∀ a : Fin n → UInt64, board g u a t y=a x) ↔ board g u (mark x) t y=1 := by
  constructor
  · intro all
    rw [all (mark x)]
    exact (mark_iff x x).mpr rfl
  intro lit a
  rw [trace_board,(where_iff u t x y).mp ((mark_reaches u t x y).mp lit)]

theorem carries_exactly (u : Nat → Link n) (t : Nat) (x y : Fin n) :
    (∀ a : Fin n → UInt64, board g u a t y=a x) ↔ place g u x t=y :=
  (reading_test u t x y).trans (mark_reaches u t x y)

theorem sends_iff (g : Graph n) (x y : Fin n) (t : Nat) :
    Sends g x y t ↔ Arrives g x y t :=
  ⟨fun ⟨u,h⟩ => ⟨u,(carries_exactly u t x y).mp h⟩,
    fun ⟨u,h⟩ => ⟨u,(carries_exactly u t x y).mpr h⟩⟩

end
end TwinLink

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace TwinLink
open HeatRing WordRecoveryBasis Rotor Frobenius.Transfer TriangleFreeExtension
section

variable {n : Nat} {g : Graph n}

def One (g : Graph n) (x y : Fin n) : Prop := x=y ∨ g x y=true

def patch (u : Nat → Link n) (t : Nat) (p : Link n) (k : Nat) : Link n :=
  if k=t then p else u k

theorem patched (u : Nat → Link n) (t : Nat) (p : Link n) (x : Fin n) (s : Nat) (short : s≤t) :
    place g (patch u t p) x s=place g u x s := by
  induction s with
  | zero => rfl
  | succ k ih =>
    rw [place,place,ih (Nat.le_of_succ_le short)]
    have hk : patch u t p k=u k := iteFalse (Nat.ne_of_lt short) _ _
    rw [hk]

theorem add_pulse (u : Nat → Link n) (t : Nat) (p : Link n) (x : Fin n) :
    place g (patch u t p) x (t+1)=swap g p (place g u x t) := by
  rw [place,patched _ _ _ _ _ (Nat.le_refl _)]
  have he : patch u t p t=p := iteTrue (Eq.refl _) _ _
  rw [he]

theorem legal_pulse (s : Simple g) (p : Link n) (x : Fin n) : One g x (swap g p x) := by
  by_cases on : g p.1 p.2=true
  · rw [swap_open _ _ on]
    by_cases first : x=p.1
    · rw [first,partner_first];exact Or.inr on
    by_cases last : x=p.2
    · rw [last,partner_last]
      exact Or.inr ((s.2 p.2 p.1).trans on)
    rw [partner_other _ _ first last];exact Or.inl rfl
  rw [swap_closed _ _ on];exact Or.inl rfl

theorem pulse_for {x y : Fin n} (near : One g x y) : ∃ p, swap g p x=y := by
  rcases near with eq|e
  · exact ⟨(x,x),(swap_wait _ _ _).trans eq⟩
  exact ⟨(x,y),swap_send e⟩

theorem stationary (g : Graph n) (x y : Fin n) : Sends g x y 0 ↔ x=y :=
  (sends_iff _ _ _ 0).trans
    ⟨fun ⟨_,h⟩ => h,fun h => ⟨fun _ => (x,x),h⟩⟩

theorem last_step (s : Simple g) (x y : Fin n) (t : Nat) :
    Sends g x y (t+1) ↔ ∃ z, Sends g x z t ∧ One g z y := by
  refine Iff.trans (sends_iff _ _ _ (t+1)) ?_
  constructor
  · rintro ⟨u,h⟩
    refine ⟨place g u x t,(sends_iff _ _ _ _).mpr ⟨u,rfl⟩,?_⟩
    rw [←h,place]
    exact legal_pulse s _ _
  rintro ⟨z,early,step⟩
  obtain ⟨u,first⟩ := (sends_iff _ _ _ _).mp early
  obtain ⟨p,hp⟩ := pulse_for step
  refine ⟨patch u t p,?_⟩
  rw [add_pulse,first,hp]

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

namespace TwinLink
open HeatRing WordRecoveryBasis Rotor Frobenius.Transfer TriangleFreeExtension
section

variable {n : Nat} {g : Graph n}

def duplicate (x y : Fin n) : Bool := if x=y then true else false

def viaList (g : Graph n) (x y : Fin n) : List (Fin n) → UInt64
  | [] => 0
  | z::zs => trail64 (viaList g x y zs) (bit (g x z)) (bit (g z y))

def proposal (g : Graph n) (x y : Fin n) : UInt64 :=
  insert64 (bit (duplicate x y)) (bit (g x y)) (viaList g x y (allNodes n))

end
end TwinLink

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace TwinLink
open HeatRing WordRecoveryBasis Rotor Frobenius.Transfer TriangleFreeExtension
section

variable {n : Nat} {g : Graph n}

noncomputable def enlarge (g : Graph n) (p : Link n) : Graph n :=
  if proposal g p.1 p.2=1 then insertEdge g p.1 p.2 else g

noncomputable def grow (g : Graph n) : List (Link n) → Graph n
  | [] => g
  | p::ps => grow (enlarge g p) ps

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
open HeatRing WordRecoveryBasis Rotor Frobenius.Transfer TriangleFreeExtension
section

variable {n : Nat} {g : Graph n}

def Motion (g : Graph n) : Prop :=
  ∀ (u : Nat → Link n) (a : Fin n → UInt64) (t : Nat),
    total (read (board g u a t)) (allNodes n)=total (read a) (allNodes n) ∧
    ∀ i,
      let e := bit (g (u t).1 (u t).2)
      let s := board g u a t i
      let d := board g u a t (partner (u t) i)
      let p := dose64 e s d
      Law s.toNat d.toNat s.toNat p.toNat ∧ Exact s d p ∧
      (s-p).toNat=s.toNat-p.toNat ∧ (s-p).toNat+(dose64 e d s).toNat<18446744073709551616 ∧
      level64 e s d=board g u a (t+1) i ∧
      read (board g u a t) i=network g u (read a) t i ∧
      read (board g u a t) i=read a (original g u t i) ∧
      unwind g u t (network g u (read a) t) i=read a i ∧ replay g u t (board g u a t) i=a i

theorem motion_law (g : Graph n) : Motion g := by
  intro u a t
  refine ⟨total_words g u a t,?_⟩
  intro i
  have act := next_truth g u a t i
  let e := bit (g (u t).1 (u t).2)
  let s := board g u a t i
  let d := board g u a t (partner (u t) i)
  exact ⟨act.1,act.2.1,(intermediate_safe e s d).1,(intermediate_safe e s d).2,act.2.2.1,
    machine_physics g u a t i,congrArg UInt64.toNat (trace_board g u a t i),
    physical_inverse g u (read a) t i,restore_board g u a t i⟩

end
end TwinLink

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace SingleMeter
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink
section

variable {n : Nat}

abbrev Stock (n : Nat) := Fin n → UInt64
abbrev Bits (n : Nat) := Fin n → Bool
abbrev Label (n : Nat) := Fin n → Nat
abbrev Tariff (n : Nat) := Fin n → Fin n → Nat

def readings (g : Graph n) (r : Fin n) (a : Stock n) : List (Link n) → List UInt64
  | [] => [a r]
  | p::ps => a r :: readings g r (localBoard g p a) ps

def bill (g : Graph n) (w : Tariff n) (p : Link n) : Nat :=
  if g p.1 p.2=true then w p.1 p.2 else 0

def paid (g : Graph n) (w : Tariff n) : List (Link n) → Nat
  | [] => 0
  | p::ps => bill g w p+paid g w ps

def kept (b : Bool) (v : Nat) : Nat := if b=true then 0 else v

def cost (d : Label n) := total d (allNodes n)

end
end SingleMeter

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace SingleMeter
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink
section

variable {n : Nat} {g : Graph n} {r : Fin n} {w : Tariff n} {d : Label n} {m : Bits n}

theorem total_le {a b : Label n} (ab : ∀ i, a i≤b i) (xs : List (Fin n)) :
    total a xs≤total b xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih => exact Nat.add_le_add ih (ab i)

theorem one_charge (x : Fin n) (q : Nat) :
    cost (fun i => Rotor.gate x i q)=q :=
  Rotor.single (fun _ => q) x (node_list n x)

theorem sum_charge (a : Label n) (x : Fin n) (q : Nat) :
    cost (fun i => a i+Rotor.gate x i q)=cost a+q := by
  have e : cost (fun i => a i+Rotor.gate x i q)=cost a+cost (fun i => Rotor.gate x i q) :=
    total_add (allNodes n) a (fun i => Rotor.gate x i q)
  rw [e,one_charge]

theorem own_charge (x : Fin n) (q : Nat) : Rotor.gate x x q=q := iteTrue rfl _ _

theorem other_charge {x i : Fin n} (ne : x≠i) (q : Nat) : Rotor.gate x i q=0 :=
  iteFalse ne _ _

end
end SingleMeter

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

namespace SingleMeter
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink
section

variable {n : Nat} {g : Graph n} {r : Fin n} {w : Tariff n} {d : Label n} {m : Bits n}

def Hidden (g : Graph n) (r : Fin n) (ps : List (Link n)) (x : Fin n) : Prop :=
  ∀ a b : Stock n, (∀ i, i≠x → a i=b i) → readings g r a ps=readings g r b ps

theorem first_observation {a b : Stock n} {ps : List (Link n)}
    (same : readings g r a ps=readings g r b ps) : a r=b r := by
  cases ps with
  | nil => exact (List.cons.inj same).1
  | cons p ps => exact (List.cons.inj same).1

theorem move_unknown {a b : Stock n} {p : Link n} {x : Fin n}
    (same : ∀ j, j≠swap g p x → a j=b j) :
    ∀ j, j≠x → localBoard g p a j=localBoard g p b j := by
  intro j ne
  rw [board_actuation,board_actuation]
  exact same _ (fun eq => ne (swap_injective g p _ _ eq))

end
end SingleMeter

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace SingleMeter
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink
section

variable {n : Nat} {g : Graph n} {r : Fin n} {w : Tariff n} {d : Label n} {m : Bits n}

def quiet (n : Nat) : Stock n := fun _ => 0
def shift (a : Stock n) (x i : Fin n) : UInt64 :=
  if i=x then (if a x=0 then 1 else 0) else a i

theorem shift_differs (a : Stock n) (x : Fin n) : a x≠shift a x x := by
  unfold shift
  rw [iteTrue (Eq.refl _)]
  by_cases z : a x=0
  · rw [iteTrue z,z]
    exact by decide
  rw [iteFalse z]
  exact z

theorem change_one {ps : List (Link n)} {x : Fin n}
    (hidden : Hidden g r ps x) (a : Stock n) :
    readings g r a ps=readings g r (shift a x) ps ∧ a x≠shift a x x := by
  refine ⟨hidden _ _ ?_,shift_differs _ _⟩
  intro i ne
  unfold shift
  rw [iteFalse ne]

end
end SingleMeter

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace SingleMeter
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink
section

variable {n : Nat} {g : Graph n} {r : Fin n} {w : Tariff n} {d : Label n} {m : Bits n}

abbrev Policy (n : Nat) := List UInt64 → UInt64 → Option (Link n)

def Follows (g : Graph n) (r : Fin n) (P : Policy n)
    (past : List UInt64) (a : Stock n) : List (Link n) → Prop
  | [] => P past (a r)=none
  | p::ps => P past (a r)=some p ∧
      Follows g r P (a r::past) (localBoard g p a) ps

def Solves (g : Graph n) (r : Fin n) (P : Policy n) : Prop :=
  ∀ a b ps qs, Follows g r P [] a ps → Follows g r P [] b qs →
    readings g r a ps=readings g r b qs → ∀ i, a i=b i

variable {P : Policy n} {a b : Stock n} {ps qs : List (Link n)} {past : List UInt64}

theorem repeats (f : Follows g r P past a ps) (same : readings g r a ps=readings g r b ps) :
    Follows g r P past b ps := by
  induction ps generalizing past a b with
  | nil =>
    rw [Follows,←first_observation same]
    exact f
  | cons p ps ih =>
    have head := first_observation same
    have tail := (List.cons.inj same).2
    rw [Follows,←head]
    exact ⟨f.1,ih f.2 tail⟩

end
end SingleMeter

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

namespace SingleMeter
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink
section

variable {n : Nat} {g : Graph n} {r : Fin n} {w : Tariff n} {d : Label n} {m : Bits n}

theorem constant_cost (n value : Nat) : cost (fun _ : Fin n => value)=value*n := by
  have every (xs : List (Fin n)) :
      total (fun _ => value) xs=value*xs.length := by
    induction xs with
    | nil => rfl
    | cons h xs ih =>
      change total _ xs + value = value*(xs.length+1)
      rw [ih]
      rfl
  exact (every _).trans (congrArg (fun k => value*k) (node_length n))

end
end SingleMeter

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

namespace SingleMeter
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink
section

local instance (priority := high) fivePorts : NeZero 5 :=
  ⟨fun h => Nat.noConfusion h⟩

def pentagon : Graph 5 := fun i j =>
  if i.val+1=j.val ∨ j.val+1=i.val ∨ i.val=0 ∧ j.val=4 ∨ i.val=4 ∧ j.val=0
  then true else false

theorem for_five {p : Fin 5 → Prop} (a : p 0) (b : p 1) (c : p 2) (d : p 3) (e : p 4) :
    ∀ x, p x := by
  intro i
  obtain ⟨x,h⟩ := i
  cases x with
  | zero => exact a
  | succ x =>
    cases x with
    | zero => exact b
    | succ x =>
      cases x with
      | zero => exact c
      | succ x =>
        cases x with
        | zero => exact d
        | succ x =>
          cases x with
          | zero => exact e
          | succ x =>
            exact (Nat.not_lt_zero x (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
              (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))))).elim

end
end SingleMeter

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace SingleMeter
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink
section

variable {n : Nat} {g : Graph n} {r : Fin n} {w : Tariff n}

def Budgeted (g : Graph n) (r : Fin n) (w : Tariff n) (b t : Nat) : Prop :=
  ∃ P, Solves g r P ∧ ∀ a, ∃ ps, Follows g r P [] a ps ∧ paid g w ps≤b ∧ ps.length≤t

end
end SingleMeter

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace SingleMeter
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink
section

variable {n : Nat} {g : Graph n} {r : Fin n} {w : Tariff n} {d : Label n} {m : Bits n}

def Closed (g : Graph n) (side : Bits n) : Prop :=
  ∀ i j, g i j=true → side i=side j

theorem same_side {side : Bits n} (closed : Closed g side) (p : Link n) (i : Fin n) :
    side (swap g p i)=side i := by
  by_cases on : g p.1 p.2=true
  · rw [swap_open _ _ on]
    by_cases first : i=p.1
    · rw [first,partner_first]
      exact (closed _ _ on).symm
    by_cases last : i=p.2
    · rw [last,partner_last]
      exact closed _ _ on
    rw [partner_other _ _ first last]
  rw [swap_closed _ _ on]

theorem any_time_cut {side : Bits n} (closed : Closed g side) (u : Nat → Link n)
    (x : Fin n) (t : Nat) : side (place g u x t)=side x := by
  induction t with
  | zero => rfl
  | succ t ih => exact (same_side closed _ _).trans ih

theorem delivery_blocked {side : Bits n} (closed : Closed g side) {x y : Fin n}
    (different : side x≠side y) (t : Nat) : ¬ Sends g x y t := by
  intro hit
  obtain ⟨u,eq⟩ := (sends_iff _ _ _ _).mp hit
  exact different ((any_time_cut closed u x t).symm.trans (congrArg side eq))

theorem hidden_across {side : Bits n} (closed : Closed g side) {x : Fin n}
    (different : side x≠side r) (ps : List (Link n)) : Hidden g r ps x := by
  induction ps generalizing x with
  | nil =>
    intro a b same
    have ne : r≠x := fun e => different (congrArg side e.symm)
    rw [readings,readings,same _ ne]
  | cons p ps ih =>
    intro a b same
    have ne : r≠x := fun e => different (congrArg side e.symm)
    have across : side (swap g p x)≠side r :=
      fun h => different ((same_side closed _ _).symm.trans h)
    have nextSame : ∀ i, i≠swap g p x → localBoard g p a i=localBoard g p b i := by
      apply move_unknown
      rw [flip_twice]
      exact same
    have tail := ih across _ _ nextSame
    rw [readings,readings,same _ ne,tail]

theorem no_adaptive_access {side : Bits n} (closed : Closed g side) {x : Fin n}
    (different : side x≠side r) {P : Policy n} (ok : Solves g r P) (a : Stock n)
    (ps : List (Link n)) : ¬Follows g r P [] a ps := by
  intro f
  obtain ⟨same,no⟩ := change_one (hidden_across closed different ps) a
  exact no (ok _ _ _ _ f (repeats f same) same x)

theorem disconnected {side : Bits n} (closed : Closed g side) {x : Fin n}
    (different : side x≠side r) (w : Tariff n) (b t : Nat) : ¬Budgeted g r w b t := by
  rintro ⟨P,valid,limit⟩
  obtain ⟨ps,f,_⟩ := limit (quiet n)
  exact no_adaptive_access closed different valid _ _ f

end
end SingleMeter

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
local instance : AndOp Nat := ⟨BitProof.bitwise and⟩
local instance : OrOp Nat := ⟨BitProof.bitwise or⟩
/-! Removing two nonadjacent vertices of a pentagon disconnects it.
Each singleton deletion leaves a path. There are five such pairs. -/
namespace PentagonCuts

noncomputable def adjacent (graph n i j : Nat) :=
  i != j && (BitProof.get graph) (min i j*n + max i j)
noncomputable def reach (graph n cut : Nat) : Nat → Nat → Nat → Bool
  | 0, u, v => u == v
  | k+1, u, v => u == v || (List.range n).any fun w =>
      !(BitProof.get cut) w && adjacent graph n u w && reach graph n cut k w v
noncomputable def connected (graph n cut : Nat) :=
  (List.range n).all fun u => (List.range n).all fun v =>
    (BitProof.get cut) u || (BitProof.get cut) v || reach graph n cut n u v
noncomputable def minimalCut (graph n cut : Nat) :=
  !connected graph n cut && (List.range (2^n)).all fun s =>
    s == cut || (s &&& cut) != s || connected graph n s
noncomputable def countCuts (graph n : Nat) := ((List.range (2^n)).filter (minimalCut graph n)).length
noncomputable def IsMaximum (n count : Nat) :=
  (∃ graph, countCuts graph n = count) ∧ ∀ graph, countCuts graph n ≤ count
noncomputable def pentagon := (1 <<< 1) ||| (1 <<< 4) ||| (1 <<< 7) ||| (1 <<< 13) ||| (1 <<< 19)

end PentagonCuts
end

namespace ResilientCuts

noncomputable def hit (x i : Nat) : Bool := BitProof.get x i
noncomputable def cap (x y : Nat) : Nat := BitProof.bitwise and x y

theorem cap_half {x : Nat} (h : x ≠ 0) : x/2<x := BitProof.halfLt h

theorem range_member {x n : Nat} : x∈List.range n ↔ x<n := GridLists.rangeMem

theorem all_true {α : Type} {p : α → Bool} {xs : List α} :
    xs.all p=true ↔ ∀ x, x ∈ xs → p x=true := BasicFinite.allRule

theorem pair_true (a b : Bool) : (a && b)=true ↔ a=true ∧ b=true :=
  BasicFinite.andRule a b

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
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink SingleMeter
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
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink SingleMeter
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
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink SingleMeter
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
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink SingleMeter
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
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink SingleMeter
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
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink SingleMeter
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

def reinstate (c : Nat) (x : Fin n) : Nat :=
  encodeMask n (fun i => if i=x.val then false else hit c i)

theorem reinstate_small (c : Nat) (x : Fin n) : reinstate c x<2^n := encode_small _ _

theorem reinstate_law (c : Nat) (x i : Fin n) :
    Live (reinstate c x) i ↔ i=x ∨ Live c i := by
  unfold Live reinstate
  rw [encode_hit _ _ _ i.isLt]
  by_cases eq : i.val=x.val
  · rw [iteTrue eq]
    exact ⟨fun _ => .inl (Fin.ext eq),fun _ => rfl⟩
  rw [iteFalse eq]
  exact ⟨fun h => .inr h,fun h => h.elim (fun e => (eq (congrArg Fin.val e)).elim) id⟩

theorem one_more (c : Nat) (x : Fin n) : More n c (reinstate c x) :=
  fun i yes => (reinstate_law c x i).mpr (.inr yes)

theorem genuine {x : Fin n} (no : Held c x) : reinstate c x≠c := by
  intro eq
  have restored : Live (reinstate c x) x := (reinstate_law c x x).mpr (.inl rfl)
  rw [eq] at restored
  exact impossible_pair no restored

end
end ResilientCuts

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ResilientCuts
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink SingleMeter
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

theorem neg_true {b : Bool} : (!b)=true ↔ b=false := by
  cases b <;> decide

theorem ne_beq {i j : Nat} : (i != j)=true ↔ i≠j := by
  change (!(i==j))=true ↔ _
  constructor
  · intro neq eq
    exact Bool.noConfusion ((neg_true.mp neq).symm.trans (eq_beq.mpr eq))
  exact fun ne => neg_true.mpr (flip_bool (fun h => ne (eq_beq.mp h)))

theorem bool_ext {x y : Bool} (same : x=true ↔ y=true) : x=y := by
  by_cases a : x=true
  · exact a.trans (same.mp a).symm
  exact (flip_bool a).trans (flip_bool (fun h => a (same.mpr h))).symm

theorem any_true {α : Type} {p : α → Bool} {xs : List α} :
    xs.any p=true ↔ ∃ x, x ∈ xs ∧ p x=true := by
  induction xs with
  | nil =>
    exact ⟨fun h => Bool.noConfusion h, fun ⟨_,h,_⟩ => nomatch h⟩
  | cons x xs ih =>
    constructor
    · intro yes
      rcases (either_true (p x) (xs.any p)).mp yes with head|tail
      · exact ⟨x,.head _,head⟩
      obtain ⟨t,mem,hit⟩ := ih.mp tail
      exact ⟨t,.tail _ mem,hit⟩
    rintro ⟨u,mem,hit⟩
    apply (either_true (p x) (xs.any p)).mpr
    cases mem with
    | head => exact .inl hit
    | tail _ mem => exact .inr (ih.mpr ⟨u,mem,hit⟩)

theorem any_index {n : Nat} {p : Nat → Bool} :
    (List.range n).any p=true ↔ ∃ x : Fin n, p x.val=true := by
  constructor
  · intro yes
    obtain ⟨x,mem,hit⟩ := any_true.mp yes
    exact ⟨⟨x,range_member.mp mem⟩,hit⟩
  rintro ⟨x,hit⟩
  exact any_true.mpr ⟨x.val,range_member.mpr x.isLt,hit⟩

theorem all_index {n : Nat} {p : Nat → Bool} :
    (List.range n).all p=true ↔ ∀ x : Fin n, p x.val=true := by
  constructor
  · intro yes x
    exact all_true.mp yes x.val (range_member.mpr x.isLt)
  intro ok
  exact all_true.mpr (fun x mem => ok ⟨x,range_member.mp mem⟩)

theorem extremes (x y : Nat) :
    min x y=min y x ∧ max x y=max y x := by
  rw [Nat.min_def,Nat.min_def,Nat.max_def,Nat.max_def]
  by_cases a : x≤y
  · by_cases b : y≤x
    · rw [Nat.le_antisymm a b]
      exact ⟨rfl,rfl⟩
    rw [iteTrue a,iteFalse b,iteTrue a,iteFalse b]
    exact ⟨rfl,rfl⟩
  have b := Nat.le_of_not_ge a
  rw [iteFalse a,iteTrue b,iteFalse a,iteTrue b]
  exact ⟨rfl,rfl⟩

end
end ResilientCuts

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ResilientCuts
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink SingleMeter
noncomputable section

variable {n : Nat} {g c k l : Nat} {x y z : Fin n}

def Edge (g : Nat) (x y : Fin n) : Bool := PentagonCuts.adjacent g n x.val y.val

def trace (g c k : Nat) (x y : Fin n) : Bool :=
  PentagonCuts.reach g n c k x.val y.val

abbrev Route (g c k : Nat) (x y : Fin n) : Prop := trace g c k x y=true

def Joined (n g c : Nat) : Prop :=
  ∀ x y : Fin n, Live c x → Live c y → Route g c n x y

def Supports (n g c : Nat) : Prop :=
  ∀ x y : Fin n, Held c x → Live c y → Route g c n x y

def Critical (n g c : Nat) : Prop := ¬Joined n g c ∧ Supports n g c

theorem self_off (g : Nat) (x : Fin n) : Edge g x x=false := by
  unfold Edge PentagonCuts.adjacent
  change (! (x.val==x.val) && _)=false
  rw [refl_beq]
  rfl

theorem edge_symm (g : Nat) (x y : Fin n) : Edge g x y=Edge g y x := by
  unfold Edge PentagonCuts.adjacent
  obtain ⟨lo,hi⟩ := extremes x.val y.val
  have cmp : (x.val != y.val)=(y.val != x.val) :=
    bool_ext ⟨fun h => ne_beq.mpr (fun e => ne_beq.mp h e.symm),
              fun h => ne_beq.mpr (fun e => ne_beq.mp h e.symm)⟩
  rw [lo,hi,cmp]

theorem route_zero : Route g c 0 x y ↔ x=y := by
  change (x.val==y.val)=true ↔ _
  exact ⟨fun e => Fin.ext (eq_beq.mp e),fun e => eq_beq.mpr (congrArg Fin.val e)⟩

theorem route_step :
    Route g c (k+1) x y ↔ x=y ∨
      ∃ z, Live c z ∧ Edge g x z=true ∧ Route g c k z y := by
  unfold Route trace
  rw [PentagonCuts.reach]
  constructor
  · intro step
    rcases (either_true _ _).mp step with same|any
    · exact .inl (Fin.ext (eq_beq.mp same))
    obtain ⟨z,ok⟩ := any_index.mp any
    obtain ⟨both,last⟩ := (pair_true _ _).mp ok
    obtain ⟨free,edge⟩ := (pair_true _ _).mp both
    exact .inr ⟨z,neg_true.mp free,edge,last⟩
  intro step
  apply (either_true _ _).mpr
  rcases step with same|⟨z,free,edge,last⟩
  · exact .inl (eq_beq.mpr (congrArg Fin.val same))
  exact .inr (any_index.mpr ⟨z,(pair_true _ _).mpr
    ⟨(pair_true _ _).mpr ⟨neg_true.mpr free,edge⟩,last⟩⟩)

theorem pause (g c k : Nat) (x : Fin n) : Route g c k x x := by
  cases k with
  | zero => exact route_zero.mpr rfl
  | succ k => exact route_step.mpr (.inl rfl)

theorem prepend_edge (next : Live c y) (a : Edge g x y=true)
    (tail : Route g c k y z) : Route g c (k+1) x z :=
  route_step.mpr (.inr ⟨y,next,a,tail⟩)

theorem wait_one (first : Route g c k x y) : Route g c (k+1) x y := by
  induction k generalizing x with
  | zero => exact route_step.mpr (.inl (route_zero.mp first))
  | succ k ih =>
    rcases route_step.mp first with same|⟨p,h,e,r⟩
    · exact route_step.mpr (.inl same)
    exact prepend_edge h e (ih r)

theorem wait_until (first : Route g c k x y) (time : k≤l) : Route g c l x y := by
  induction time with
  | refl => exact first
  | step _ ih => exact wait_one ih

end
end ResilientCuts

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ResilientCuts
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink SingleMeter
noncomputable section

variable {n : Nat} {g c s k l : Nat} {x y z : Fin n}

theorem chain (first : Route g c k x y) (last : Route g c l y z) :
    Route g c (k+l) x z := by
  induction k generalizing x with
  | zero =>
    rw [Nat.zero_add,route_zero.mp first]
    exact last
  | succ k ih =>
    rw [Nat.succ_add]
    rcases route_step.mp first with same|⟨w,h,e,r⟩
    · rw [same]
      exact wait_until last (Nat.le_succ_of_le (Nat.le_add_left _ _))
    exact prepend_edge h e (ih r)

theorem one_edge (live : Live c y) (e : Edge g x y=true) : Route g c 1 x y :=
  prepend_edge live e (pause _ _ _ _)

theorem reverse_route (live : Live c x) (along : Route g c k x y) : Route g c k y x := by
  induction k generalizing x with
  | zero => exact route_zero.mpr (route_zero.mp along).symm
  | succ k ih =>
    rcases route_step.mp along with same|⟨w,h,e,r⟩
    · rw [same]
      exact pause _ _ _ _
    have back : Edge g w x=true := (edge_symm _ _ _).trans e
    exact chain (ih h r) (one_edge live back)

theorem more_edges (more : More n c s) (base : Route g c k x y) : Route g s k x y := by
  induction k generalizing x with
  | zero => exact route_zero.mpr (route_zero.mp base)
  | succ k ih =>
    rcases route_step.mp base with same|⟨z,h,e,r⟩
    · exact route_step.mpr (.inl same)
    exact prepend_edge (more z h) e (ih r)

theorem cut_loops (point : Fin n) (along : Route g (reinstate c point) k x y) :
    Route g c k x y ∨ Route g c k point y := by
  induction k generalizing x with
  | zero => exact .inl (route_zero.mpr (route_zero.mp along))
  | succ k ih =>
    rcases route_step.mp along with same|⟨w,h,e,tail⟩
    · exact .inl (route_step.mpr (.inl same))
    rcases ih tail with good|repeatPoint
    · rcases (reinstate_law c point w).mp h with eq|existing
      · rw [eq] at good
        exact .inr (wait_one good)
      exact .inl (prepend_edge existing e good)
    exact .inr (wait_one repeatPoint)

theorem restored_source (x y : Fin n) :
    Route g (reinstate c x) k x y ↔ Route g c k x y :=
  ⟨fun h => (cut_loops x h).elim id id, more_edges (one_more _ _)⟩

end
end ResilientCuts

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ResilientCuts
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink SingleMeter
noncomputable section

variable {n : Nat} {g c k l : Nat} {x y : Fin n}

def dark (g c k : Nat) (y : Fin n) : Label n := fun i => kept (trace g c k i y) 1

def deficit (g c k : Nat) (y : Fin n) : Nat := cost (dark g c k y)

def Stable (g c k : Nat) (y : Fin n) : Prop :=
  ∀ x, Route g c (k+1) x y → Route g c k x y

theorem lit_zero (yes : Route g c k x y) : dark g c k y x=0 := iteTrue yes _ _

theorem unlit_one (no : ¬Route g c k x y) : dark g c k y x=1 := iteFalse no _ _

theorem dark_bound (g c k : Nat) (y x : Fin n) : dark g c k y x≤1 := by
  by_cases on : Route g c k x y
  · rw [lit_zero on];exact Nat.zero_le _
  rw [unlit_one on]
  exact Nat.le_refl _

theorem own_discount (g c k : Nat) (y : Fin n) : deficit g c k y+1≤n := by
  have item (i : Fin n) : dark g c k y i+Rotor.gate y i 1 ≤ 1 := by
    by_cases h : y=i
    · rw [h,own_charge,lit_zero (pause _ _ _ _)]
      exact Nat.le_refl _
    rw [other_charge h]
    exact dark_bound _ _ _ _ _
  have bound : cost (fun i => dark g c k y i+Rotor.gate y i 1)≤cost (fun _ : Fin n => 1) :=
    total_le item _
  rw [sum_charge,constant_cost,Nat.one_mul] at bound
  exact bound

theorem dark_falls (g c k : Nat) (y x : Fin n) : dark g c (k+1) y x≤dark g c k y x := by
  by_cases old : Route g c k x y
  · rw [lit_zero (wait_one old)]
    exact Nat.zero_le _
  rw [unlit_one old]
  exact dark_bound _ _ _ _ _

theorem one_more_lit (yes : Route g c (k+1) x y) (no : ¬Route g c k x y) :
    deficit g c (k+1) y<deficit g c k y := by
  have item (i : Fin n) : dark g c (k+1) y i+Rotor.gate x i 1≤dark g c k y i := by
    by_cases h : x=i
    · subst i
      rw [own_charge,lit_zero yes,unlit_one no]
      exact Nat.le_refl _
    rw [other_charge h]
    exact dark_falls _ _ _ _ _
  have bound : cost (fun i => dark g c (k+1) y i+Rotor.gate x i 1)≤cost (dark g c k y) :=
    total_le item _
  rw [sum_charge] at bound
  exact bound

theorem stable_if (still : deficit g c k y≤deficit g c (k+1) y) : Stable g c k y := by
  intro i yes
  by_cases old : Route g c k i y
  · exact old
  exact (Nat.not_lt_of_ge still (one_more_lit yes old)).elim

theorem stable_after (old : Stable g c k y) : Stable g c (k+1) y := by
  intro i reach
  rcases route_step.mp reach with hit|⟨z,live,edge,tail⟩
  · exact route_step.mpr (.inl hit)
  exact prepend_edge live edge (old _ tail)

end
end ResilientCuts

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ResilientCuts
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink SingleMeter
noncomputable section

variable {n : Nat} {g c k l : Nat} {x y : Fin n}

theorem finite_depth (g c k : Nat) (y : Fin n) :
    Stable g c k y ∨ deficit g c k y+(k+1)≤n := by
  induction k with
  | zero => exact .inr (own_discount g c 0 y)
  | succ k ih =>
    rcases ih with stop|allowance
    · exact .inl (stable_after stop)
    rcases Nat.lt_or_ge (deficit g c (k+1) y) (deficit g c k y) with lower|same
    · have h := Nat.le_trans (Nat.add_le_add_right lower (k+1)) allowance
      change deficit g c (k+1) y+1+(k+1)≤n at h
      rw [Nat.add_assoc,Nat.add_comm 1] at h
      exact .inr h
    exact .inl (stable_after (stable_if same))

theorem final_depth (g c : Nat) (y : Fin n) : Stable g c (n-1) y := by
  rcases finite_depth g c (n-1) y with done|limit
  · exact done
  have pos : 1≤n := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le y.val)) y.isLt
  rw [putBack pos,Nat.add_comm] at limit
  have floor : deficit g c (n-1) y=0 := by
    have low : n≤n+deficit g c (n-1) y := Nat.le_add_right _ _
    have eq := Nat.le_antisymm limit low
    rw [Nat.add_comm] at eq
    exact addRightCancel n (eq.trans (Nat.zero_add _).symm)
  apply stable_if
  rw [floor]
  exact Nat.zero_le _

theorem stable_tail (s : Stable g c k y) (later : k≤l) : Stable g c l y := by
  induction later with
  | refl => exact s
  | step _ ih => exact stable_after ih

theorem upper_depth (s : Stable g c k y) (along : Route g c l x y) : Route g c k x y := by
  rcases Nat.lt_or_ge l k with early|late
  · exact wait_until along (Nat.le_of_lt early)
  induction late with
  | refl => exact along
  | step h ih => exact ih ((stable_tail s h) x along)

theorem shorten (along : Route g c k x y) : Route g c (n-1) x y :=
  upper_depth (final_depth _ _ _) along

theorem at_bound (along : Route g c k x y) : Route g c n x y :=
  wait_until (shorten along) (Nat.sub_le _ _)

theorem stable_bit (g c : Nat) (x y : Fin n) :
    trace g c n x y=trace g c (n-1) x y :=
  bool_ext ⟨shorten,at_bound⟩

end
end ResilientCuts

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ResilientCuts
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink SingleMeter
noncomputable section

variable {n g c s : Nat} {x y : Fin n}

def EverySubset (n g c : Nat) : Prop :=
  ∀ s, s<2^n → s≠c → More n c s → Joined n g s

def OneBack (n g c : Nat) : Prop :=
  ∀ x : Fin n, Held c x → Joined n g (reinstate c x)

theorem conditional_row {a b d : Bool} :
    (a || b || d)=true ↔ (a=false → b=false → d=true) := by
  cases a <;> cases b <;> cases d <;> decide

theorem connected_law :
    PentagonCuts.connected g n c=true ↔ Joined n g c := by
  unfold PentagonCuts.connected
  constructor
  · intro ok i j
    exact conditional_row.mp (all_index.mp (all_index.mp ok i) j)
  intro paths
  exact all_index.mpr (fun i => all_index.mpr (fun j => conditional_row.mpr (paths i j)))

theorem disconnected_law :
    (!PentagonCuts.connected g n c)=true ↔ ¬Joined n g c := by
  constructor
  · intro no yes
    exact Bool.noConfusion ((connected_law.mpr yes).symm.trans (neg_true.mp no))
  exact fun no => neg_true.mpr (flip_bool fun h => no (connected_law.mp h))

theorem subset_line (lt : s<2^n) :
    ((s == c) || (cap s c != s) || PentagonCuts.connected g n s)=true ↔
      (s≠c → More n c s → Joined n g s) := by
  constructor
  · intro h ne larger
    rcases (either_true _ _).mp h with small|yes
    · rcases (either_true _ _).mp small with eq|no
      · exact (ne (eq_beq.mp eq)).elim
      exact (ne_beq.mp no ((pin_subset lt).mpr larger)).elim
    exact connected_law.mp yes
  intro valid
  apply (either_true _ _).mpr
  by_cases eq : s=c
  · exact .inl ((either_true _ _).mpr (.inl (eq_beq.mpr eq)))
  by_cases eqCap : cap s c=s
  · exact .inr (connected_law.mpr (valid eq ((pin_subset lt).mp eqCap)))
  exact .inl ((either_true _ _).mpr (.inr (ne_beq.mpr eqCap)))

theorem exact_source :
    PentagonCuts.minimalCut g n c=true ↔ ¬Joined n g c ∧ EverySubset n g c := by
  unfold PentagonCuts.minimalCut
  constructor
  · intro ok
    obtain ⟨no,valid⟩ := (pair_true _ _).mp ok
    refine ⟨disconnected_law.mp no,?_⟩
    intro t h
    exact (subset_line h).mp (all_true.mp valid t (range_member.mpr h))
  rintro ⟨no,valid⟩
  apply (pair_true _ _).mpr
  refine ⟨disconnected_law.mpr no,all_true.mpr ?_⟩
  intro t mem
  exact (subset_line (range_member.mp mem)).mpr (valid _ (range_member.mp mem))

theorem every_one (all : EverySubset n g c) : OneBack n g c :=
  fun i yes => all _ (reinstate_small c i) (genuine yes) (one_more _ _)

end
end ResilientCuts

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ResilientCuts
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink SingleMeter
noncomputable section

variable {n g c s : Nat} {x y : Fin n}

theorem connect_root (r : Fin n) (root : Live c r) :
    Joined n g c ↔ ∀ i, Live c i → Route g c n r i := by
  constructor
  · exact fun joined i live => joined r i root live
  intro routes u v openU openV
  exact at_bound (chain (reverse_route root (routes u openU)) (routes v openV))

theorem restored_iff (g c : Nat) (x : Fin n) :
    Joined n g (reinstate c x) ↔ ∀ y, Live c y → Route g c n x y := by
  have yes := (reinstate_law c x x).mpr (.inl rfl)
  constructor
  · intro restored y live
    have old := (reinstate_law c x y).mpr (.inr live)
    exact (restored_source _ _).mp (restored x y yes old)
  intro reach
  apply (connect_root x yes).mpr
  intro y alive
  rcases (reinstate_law c x y).mp alive with same|old
  · rw [same]
    exact pause _ _ _ _
  exact (restored_source _ _).mpr (reach _ old)

theorem one_supports : OneBack n g c ↔ Supports n g c :=
  ⟨fun one x y block => (restored_iff g c x).mp (one x block) y,
   fun support x block => (restored_iff g c x).mpr (fun y => support x y block)⟩

theorem at_least_one (no : ¬Joined n g c) : ∃ i : Fin n, Live c i := by
  letI : Decidable (∃ i : Fin n, Live c i) := finiteCheck _
  apply Decidable.byContradiction
  intro none
  exact no (fun i _ live _ => (none ⟨i,live⟩).elim)

theorem repair_larger (anchor : Live c y) (watch : Supports n g c)
    (more : More n c s) (fresh : Extra c s x) : Joined n g s := by
  apply (connect_root y (more _ anchor)).mpr
  intro i active
  have link (p : Fin n) (restored : Extra c s p) (j : Fin n) (old : Live c j) :
      Route g s n j p := reverse_route restored.2 (more_edges more (watch p j restored.1 old))
  by_cases old : Live c i
  · exact at_bound (chain (link _ fresh _ anchor)
      (more_edges more (watch x i fresh.1 old)))
  exact link i ⟨true_bool old,active⟩ _ anchor

theorem support_all (small : c<2^n) (alive : ∃ i : Fin n, Live c i)
    (watch : Supports n g c) : EverySubset n g c := by
  intro u lt ne more
  obtain ⟨y,anchor⟩ := alive
  obtain ⟨x,new⟩ := witness_extra lt small ne more
  exact repair_larger anchor watch more new

theorem replace_subsets (small : c<2^n) (alive : ∃ i : Fin n, Live c i) :
    EverySubset n g c ↔ OneBack n g c :=
  ⟨every_one,fun ok => support_all small alive (one_supports.mp ok)⟩

theorem critical_iff (small : c<2^n) :
    PentagonCuts.minimalCut g n c=true ↔ Critical n g c := by
  refine exact_source.trans ?_
  constructor
  · exact fun p => ⟨p.1,one_supports.mp (every_one p.2)⟩
  exact fun p => ⟨p.1,support_all small (at_least_one p.1) p.2⟩

theorem minimal_by_repairs (small : c<2^n) :
    PentagonCuts.minimalCut g n c=true ↔ ¬Joined n g c ∧ OneBack n g c :=
  (critical_iff small).trans
    ⟨fun p => ⟨p.1,one_supports.mpr p.2⟩,fun p => ⟨p.1,one_supports.mp p.2⟩⟩

end
end ResilientCuts

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ResilientCuts
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink SingleMeter
noncomputable section

def permit64 (edge fromClosed toClosed : UInt64) : UInt64 :=
  if edge < 1 then 0 else
  if fromClosed < 1 then
    if toClosed < 1 then 1 else 0
  else 0

def step64 (known blocked edge onward : UInt64) : UInt64 :=
  if known < 1 then permit64 edge blocked (if onward < 1 then 1 else 0)
  else 1

def demand64 (ok skipped hit : UInt64) : UInt64 :=
  if ok < 1 then 0 else
  if skipped < 1 then
    if hit < 1 then 0 else 1
  else 1

def repair64 (ok blocked hit : UInt64) : UInt64 :=
  demand64 ok (if blocked < 1 then 1 else 0) hit

def critical64 (connected restored : UInt64) : UInt64 :=
  if connected < 1 then
    if restored < 1 then 0 else 1
  else 0

theorem permit_value (e x y : UInt64) :
    permit64 e x y=bit (active e && !(active x) && !(active y)) := by
  unfold permit64 active
  split
  · rfl
  split
  · split <;> rfl
  rfl

theorem step_value (u x e v : UInt64) :
    step64 u x e v=bit (active u || (!(active x) && active e && active v)) := by
  unfold step64 permit64 active
  split
  · split <;> split <;> split <;> rfl
  rfl

theorem demand_value (p x h : UInt64) :
    demand64 p x h=bit (active p && (active x || active h)) := by
  unfold demand64 active
  split
  · rfl
  split
  · split <;> rfl
  rfl

theorem repair_value (p x h : UInt64) :
    repair64 p x h=bit (active p && (!(active x) || active h)) := by
  unfold repair64
  rw [demand_value]
  have complement : active (if x<1 then 1 else 0)= !(active x) := by
    unfold active
    by_cases lt : x<1
    · rw [iteTrue lt,iteTrue lt];rfl
    rw [iteFalse lt,iteFalse lt]
    rfl
  rw [complement]

theorem critical_value (p q : UInt64) :
    critical64 p q=bit (!(active p) && active q) := by
  unfold critical64 active
  split
  · split <;> rfl
  rfl

theorem one_bit (p : Bool) : bit p=1 ↔ p=true := by
  cases p <;> decide

theorem step_bits (old block edge tail : Bool) :
    step64 (bit old) (bit block) (bit edge) (bit tail)=
      bit (old || (!block && edge && tail)) := by
  rw [step_value,bit_active,bit_active,bit_active,bit_active]

theorem demand_bits (p x h : Bool) :
    demand64 (bit p) (bit x) (bit h)=bit (p && (x || h)) := by
  rw [demand_value,bit_active,bit_active,bit_active]

theorem repair_bits (p x h : Bool) :
    repair64 (bit p) (bit x) (bit h)=bit (p && (!x || h)) := by
  rw [repair_value,bit_active,bit_active,bit_active]

end
end ResilientCuts

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ResilientCuts
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink SingleMeter
noncomputable section

variable {n g c k : Nat} {x y : Fin n}

def field (n g c : Nat) : Graph n :=
  fun i j => Edge g i j && !(hit c i.val) && !(hit c j.val)

theorem permitted (g c : Nat) (x y : Fin n) :
    permit64 (bit (Edge g x y)) (bit (hit c x.val)) (bit (hit c y.val)) =
    bit (field n g c x y) := by
  rw [permit_value,bit_active,bit_active,bit_active]
  rfl

theorem field_iff :
    field n g c x y=true ↔ Live c x ∧ Live c y ∧ Edge g x y=true := by
  constructor
  · intro p
    have both := (pair_true _ _).mp p
    have first := (pair_true _ _).mp both.1
    exact ⟨neg_true.mp first.2,neg_true.mp both.2,first.1⟩
  rintro ⟨hx,hy,e⟩
  exact (pair_true _ _).mpr ⟨(pair_true _ _).mpr ⟨e,neg_true.mpr hx⟩,neg_true.mpr hy⟩

theorem still_simple (n g c : Nat) : Simple (field n g c) := by
  have swap (i j : Fin n) (p : field n g c i j=true) : field n g c j i=true := by
    obtain ⟨a,b,e⟩ := field_iff.mp p
    exact field_iff.mpr ⟨b,a,(edge_symm _ _ _).trans e⟩
  refine ⟨?_,fun i j => bool_ext ⟨swap i j,swap j i⟩⟩
  intro i
  unfold field
  rw [self_off]
  rfl

theorem arriving (openX : Live c x) : Route g c k x y ↔ Sends (field n g c) y x k := by
  induction k generalizing x with
  | zero =>
    exact route_zero.trans (Iff.trans ⟨Eq.symm,Eq.symm⟩ (stationary _ _ _).symm)
  | succ k ih =>
    refine Iff.trans ?_ (last_step (still_simple _ _ _) _ _ _).symm
    constructor
    · intro path
      rcases route_step.mp path with eq|⟨z,h,e,r⟩
      · rw [eq] at openX
        exact ⟨y,(ih openX).mp (pause _ _ _ _),.inl eq.symm⟩
      have route : Sends (field n g c) y z k := (ih h).mp r
      exact ⟨z,route,.inr (field_iff.mpr ⟨h,openX,(edge_symm _ _ _).trans e⟩)⟩
    rintro ⟨z,path,eq|edge⟩
    · subst z
      exact wait_one ((ih openX).mpr path)
    have ⟨hz,_,e⟩ := field_iff.mp edge
    exact prepend_edge hz ((edge_symm _ _ _).trans e) ((ih hz).mpr path)

theorem delivering (openX : Live c x) (openY : Live c y) :
    Route g c k x y ↔ Sends (field n g c) x y k :=
  Iff.trans ⟨reverse_route openX,reverse_route openY⟩ (arriving openY)

theorem reading_probe (g c k : Nat) (x y : Fin n) :
    Sends (field n g c) x y k ↔
      ∃ u, board (field n g c) u (mark x) k y=1 := by
  constructor
  · rintro ⟨u,h⟩
    exact ⟨u,(reading_test u k x y).mp h⟩
  rintro ⟨u,h⟩
  exact ⟨u,(reading_test u k x y).mpr h⟩

end
end ResilientCuts

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ResilientCuts
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink SingleMeter
noncomputable section

variable {n g c k : Nat} {x y : Fin n}

def Physical (h : Graph n) (x y : Fin n) (t : Nat) : Prop :=
  ∃ u, ∀ a : Fin n → Nat, network h u a t y=a x

def Linked (n g c k : Nat) : Prop :=
  ∀ x y, Live c x → Live c y → Sends (field n g c) x y k

def Eventual (n g c : Nat) : Prop :=
  ∀ x y, Live c x → Live c y → ∃ t, Physical (field n g c) x y t

def MinimalLoss (n g c : Nat) : Prop :=
  ¬Eventual n g c ∧ ∀ x : Fin n, Held c x → Eventual n g (reinstate c x)

theorem physical_word (h : Graph n) (u : Nat → Link n) (t : Nat) (x y : Fin n) :
    (∀ a : Fin n → Nat, network h u a t y=a x) ↔
      (∀ a : Stock n, board h u a t y=a x) := by
  constructor
  · intro real
    apply (reading_test _ _ _ _).mpr
    have same := (machine_physics h u (mark x) t y).trans (real (read (mark x)))
    apply Machine.toNat_inj
    exact same.trans (congrArg UInt64.toNat ((mark_iff x x).mpr rfl))
  intro word a
  have found := (where_iff u t x y).mp ((carries_exactly u t x y).mp word)
  rw [trace_network,found]

theorem physical_iff (h : Graph n) (t : Nat) (x y : Fin n) :
    Physical h x y t ↔ Sends h x y t :=
  ⟨fun ⟨u,real⟩ => ⟨u,(physical_word _ _ _ _ _).mp real⟩,
   fun ⟨u,raw⟩ => ⟨u,(physical_word _ _ _ _ _).mpr raw⟩⟩

theorem reach_amount (a : Live c x) (b : Live c y) :
    Route g c k x y ↔ Physical (field n g c) x y k :=
  (delivering a b).trans (physical_iff _ _ _ _).symm

theorem any_length (a : Live c x) (b : Live c y) :
    (∃ t, Physical (field n g c) x y t) ↔ Sends (field n g c) x y (n-1) := by
  constructor
  · rintro ⟨_,travel⟩
    exact (delivering a b).mp (shorten ((reach_amount a b).mpr travel))
  exact fun word => ⟨_,(physical_iff _ _ _ _).mpr word⟩

theorem eventual_iff : Eventual n g c ↔ Joined n g c := by
  constructor
  · intro all x y a b
    obtain ⟨t,physical⟩ := all x y a b
    exact at_bound ((reach_amount a b).mpr physical)
  exact fun all x y a b => ⟨n,(reach_amount a b).mp (all x y a b)⟩

theorem bounded_iff : Linked n g c (n-1) ↔ Eventual n g c :=
  ⟨fun link x y a b => (any_length a b).mpr (link x y a b),
   fun all x y a b => (any_length a b).mp (all x y a b)⟩

theorem connected_amount :
    PentagonCuts.connected g n c=true ↔ Eventual n g c :=
  connected_law.trans eventual_iff.symm

theorem minimal_amount (small : c<2^n) :
    PentagonCuts.minimalCut g n c=true ↔ MinimalLoss n g c := by
  refine (minimal_by_repairs small).trans ?_
  constructor
  · exact fun both => ⟨fun e => both.1 (eventual_iff.mp e),
      fun x h => eventual_iff.mpr (both.2 x h)⟩
  exact fun both => ⟨fun e => both.1 (eventual_iff.mpr e),
    fun x h => eventual_iff.mp (both.2 x h)⟩

end
end ResilientCuts

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ResilientCuts
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink SingleMeter
noncomputable section

variable {n g c k : Nat} {x y : Fin n}

def heldBits (n c : Nat) : Bits n := fun i => hit c i.val

theorem no_tunnel (n g c : Nat) : Closed (field n g c) (heldBits n c) := by
  intro i j e
  have both := field_iff.mp e
  exact both.1.trans both.2.1.symm

theorem distinct_status (held : Held c x) (live : Live c y) :
    heldBits n c x≠heldBits n c y :=
  fun eq => impossible_pair held (eq.trans live)

theorem closed_source (held : Held c x) (live : Live c y) (g t : Nat) :
    ¬Sends (field n g c) x y t :=
  delivery_blocked (no_tunnel _ _ _) (distinct_status held live) _

theorem cannot_measure (held : Held c x) (live : Live c y) (g : Nat)
    (w : Tariff n) (budget ticks : Nat) :
    ¬Budgeted (field n g c) y w budget ticks :=
  disconnected (no_tunnel _ _ _) (distinct_status held live) w budget ticks

theorem diagnostic_iff (live : Live c y) :
    Route g c k x y ↔ Sends (field n g (reinstate c x)) x y k :=
  (restored_source _ _).symm.trans
    (delivering ((reinstate_law _ _ _).mpr (.inl rfl)) (one_more _ _ y live))

theorem conditional_probe (live : Live c y) :
    Route g c k x y ↔ ∃ u, board (field n g (reinstate c x)) u (mark x) k y=1 :=
  (diagnostic_iff live).trans (reading_probe _ _ _ _ _)

theorem reset_top (live : Live c y) (held : Held c x)
    (lost : PentagonCuts.minimalCut g n c=true) (small : c<2^n) :
    Route g c n x y ∧
    (∀ t, ¬Sends (field n g c) x y t) ∧
    Sends (field n g (reinstate c x)) x y (n-1) := by
  have reinstated := ((critical_iff small).mp lost).2 x y held live
  exact ⟨reinstated,closed_source held live _,(diagnostic_iff live).mp (shorten reinstated)⟩

theorem frozen_data (held : Held c x) (live : Live c y) (g : Nat) (P : Policy n)
    (a : Stock n) (ps : List (Link n))
    (stop : Follows (field n g c) y P [] a ps) :
    ∃ b, Follows (field n g c) y P [] b ps ∧
      readings (field n g c) y a ps=readings (field n g c) y b ps ∧ a x≠b x := by
  have miss := hidden_across (no_tunnel n g c) (distinct_status held live) ps
  have ⟨same,diff⟩ := change_one miss a
  exact ⟨_,repeats stop same,same,diff⟩

end
end ResilientCuts

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ResilientCuts
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink SingleMeter
noncomputable section

variable {n g c k : Nat} {x y : Fin n}

abbrev Matrix (n : Nat) := Fin n → Fin n → UInt64

def passage (g c k : Nat) (x y z : Fin n) : Bool :=
  !(hit c z.val) && Edge g x z && trace g c k z y

def rowFold (g c : Nat) (x y : Fin n) (prior : Matrix n) : List (Fin n) → UInt64
  | [] => bit (x.val==y.val)
  | z::zs => step64 (rowFold g c x y prior zs)
      (bit (hit c z.val)) (bit (Edge g x z)) (prior z y)

def matrix (n g c : Nat) : Nat → Matrix n
  | 0 => fun x y => bit (x.val==y.val)
  | k+1 => fun x y => rowFold g c x y (matrix n g c k) (allNodes n)

theorem disjoin (a b c : Bool) : ((a||c)||b)=(a||(b||c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem row_fold_law (x y : Fin n) (prior : Matrix n)
    (correct : ∀ i j, prior i j=bit (trace g c k i j)) (xs : List (Fin n)) :
    rowFold g c x y prior xs=
      bit ((x.val==y.val) || xs.any (passage g c k x y)) := by
  induction xs with
  | nil =>
    rw [rowFold]
    change _ = bit ((x.val==y.val) || false)
    cases x.val==y.val <;> rfl
  | cons i xs ih =>
    rw [rowFold,ih,correct,step_bits,disjoin]
    rfl

theorem passage_iff (z : Fin n) :
    passage g c k x y z=true ↔ Live c z ∧ Edge g x z=true ∧ Route g c k z y := by
  constructor
  · intro step
    have both := (pair_true _ _).mp step
    have pair := (pair_true _ _).mp both.1
    exact ⟨neg_true.mp pair.1,pair.2,both.2⟩
  rintro ⟨a,b,d⟩
  exact (pair_true _ _).mpr ⟨(pair_true _ _).mpr ⟨neg_true.mpr a,b⟩,d⟩

theorem next_row (g c k : Nat) (x y : Fin n)
    (xs : List (Fin n)) (all : ∀ i, i∈xs) :
    ((x.val==y.val) || xs.any (passage g c k x y))=trace g c (k+1) x y := by
  apply bool_ext
  constructor
  · intro hit
    apply route_step.mpr
    rcases (either_true _ _).mp hit with same|any
    · exact .inl (Fin.ext (eq_beq.mp same))
    obtain ⟨z,_,present⟩ := any_true.mp any
    exact .inr ⟨z,(passage_iff _).mp present⟩
  intro valid
  apply (either_true _ _).mpr
  rcases route_step.mp valid with same|⟨z,ok⟩
  · exact .inl (eq_beq.mpr (congrArg Fin.val same))
  exact .inr (any_true.mpr ⟨z,all z,(passage_iff _).mpr ok⟩)

theorem matrix_truth (n g c k : Nat) (x y : Fin n) :
    matrix n g c k x y=bit (trace g c k x y) := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    change rowFold g c x y (matrix n g c k) (allNodes n) = _
    rw [row_fold_law _ _ _ ih,next_row _ _ _ _ _ _ node_appears]

theorem matrix_reached (g c k : Nat) (x y : Fin n) :
    matrix n g c k x y=1 ↔ Route g c k x y := by
  rw [matrix_truth]
  exact one_bit _

end
end ResilientCuts

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ResilientCuts
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink SingleMeter
noncomputable section

variable {n g c k : Nat}

def stage64 : Bool → UInt64 → UInt64 → UInt64 → UInt64
  | false => demand64
  | true => repair64

def sift (flag : Bool) (c : Nat) (test : Fin n → UInt64) : List (Fin n) → UInt64
  | [] => 1
  | i::xs => stage64 flag (sift flag c test xs) (bit (hit c i.val)) (test i)

def status (n g c k : Nat) (x : Fin n) : UInt64 :=
  sift false c (matrix n g c k x) (allNodes n)

def whole (n g c k : Nat) : UInt64 :=
  sift false c (status n g c k) (allNodes n)

def repairable (n g c k : Nat) : UInt64 :=
  sift true c (status n g c k) (allNodes n)

def judge (n g c k : Nat) : UInt64 :=
  critical64 (whole n g c k) (repairable n g c k)

theorem stage_value (flag : Bool) (p : UInt64) (x : Bool) (h : UInt64) :
    active (stage64 flag p (bit x) h)=true ↔
      active p=true ∧ (x=flag → active h=true) := by
  cases flag with
  | false =>
    rw [stage64,demand_value,bit_active,bit_active]
    cases active p <;> cases x <;> cases active h <;> decide
  | true =>
    rw [stage64,repair_value,bit_active,bit_active]
    cases active p <;> cases x <;> cases active h <;> decide

theorem sift_law (flag : Bool) (c : Nat) (test : Fin n → UInt64) (xs : List (Fin n)) :
    active (sift flag c test xs)=true ↔
      ∀ i, i ∈ xs → hit c i.val=flag → active (test i)=true := by
  induction xs with
  | nil => exact ⟨fun _ i bad => (nomatch bad),fun _ => rfl⟩
  | cons j xs ih =>
    rw [sift]
    refine (stage_value _ _ _ _).trans ?_
    constructor
    · rintro ⟨ok,first⟩ i mem
      cases mem with
      | head => exact first
      | tail _ rest => exact ih.mp ok i rest
    intro all
    exact ⟨ih.mpr (fun i rest => all i (.tail _ rest)),all j (.head _)⟩

theorem all_law (flag : Bool) (c : Nat) (test : Fin n → UInt64) :
    active (sift flag c test (allNodes n))=true ↔
      ∀ i, hit c i.val=flag → active (test i)=true :=
  (sift_law _ _ _ _).trans ⟨fun h i => h i (node_appears _),fun h i _ => h i⟩

theorem live_destinations (x : Fin n) :
    active (status n g c k x)=true ↔ ∀ y, Live c y → Route g c k x y := by
  unfold status
  refine (all_law _ _ _).trans ?_
  constructor
  · intro test y h
    have travel := test y h
    rw [matrix_truth,bit_active] at travel
    exact travel
  intro travel y h
  rw [matrix_truth,bit_active]
  exact travel _ h

theorem all_present (enough : n-1≤k) :
    active (whole n g c k)=true ↔ Joined n g c := by
  refine (all_law _ _ _).trans ?_
  exact ⟨fun tests x y a b => at_bound ((live_destinations x).mp (tests x a) y b),
    fun paths x a => (live_destinations x).mpr
      (fun y b => wait_until (shorten (paths x y a b)) enough)⟩

theorem all_returns (enough : n-1≤k) :
    active (repairable n g c k)=true ↔ Supports n g c := by
  refine (all_law _ _ _).trans ?_
  exact ⟨fun tests x y a b => at_bound ((live_destinations x).mp (tests x a) y b),
    fun paths x a => (live_destinations x).mpr
      (fun y b => wait_until (shorten (paths x y a b)) enough)⟩

theorem judge_normal (n g c k : Nat) :
    judge n g c k=bit (active (judge n g c k)) := by
  unfold judge
  rw [critical_value,bit_active]

theorem judge_rule (enough : n-1≤k) :
    judge n g c k=1 ↔ Critical n g c := by
  unfold judge
  rw [critical_value]
  refine (one_bit _).trans ((pair_true _ _).trans ?_)
  constructor
  · rintro ⟨no,valid⟩
    exact ⟨fun paths => Bool.noConfusion
      (((all_present enough).mpr paths).symm.trans (neg_true.mp no)),
      (all_returns enough).mp valid⟩
  rintro ⟨no,yes⟩
  exact ⟨neg_true.mpr (flip_bool fun h => no ((all_present enough).mp h)),
    (all_returns enough).mpr yes⟩

theorem judge_exact (small : c<2^n) (enough : n-1≤k) :
    judge n g c k=1 ↔ PentagonCuts.minimalCut g n c=true :=
  (judge_rule enough).trans (critical_iff small).symm

theorem judge_word (small : c<2^n) (enough : n-1≤k) :
    judge n g c k=bit (PentagonCuts.minimalCut g n c) := by
  have eq := judge_normal n g c k
  refine eq.trans (congrArg bit (bool_ext ?_))
  exact (one_bit _).symm.trans
    ((Iff.of_eq (congrArg (fun w : UInt64 => w=1) eq.symm)).trans
      (judge_exact small enough))

end
end ResilientCuts

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ResilientCuts
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink SingleMeter
noncomputable section

variable {n g k : Nat}

def selected (n g k : Nat) (c : Nat) : Bool := active (judge n g c k)
def awards (n g k : Nat) : List Nat := (List.range (2^n)).filter (selected n g k)
def number (n g : Nat) : Nat := (awards n g (n-1)).length

def Peak (n count : Nat) : Prop :=
  (∃ graph, number n graph=count) ∧ ∀ graph, number n graph≤count

theorem selects (enough : n-1≤k) {c : Nat} (small : c<2^n) :
    selected n g k c=PentagonCuts.minimalCut g n c := by
  unfold selected
  rw [judge_word small enough,bit_active]

theorem choose_cons (p : Nat → Bool) (x : Nat) (xs : List Nat) :
    (x::xs).filter p = if p x then x :: xs.filter p else xs.filter p := by
  rw [List.filter]
  cases p x <;> rfl

theorem sublist_exact (enough : n-1≤k) (xs : List Nat)
    (small : ∀ c, c∈xs → c<2^n) :
    xs.filter (selected n g k)=xs.filter (PentagonCuts.minimalCut g n) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [choose_cons,choose_cons,selects enough (small x (.head _)),
      ih (fun i inside => small i (.tail _ inside))]

theorem list_exact (enough : n-1≤k) :
    awards n g k=(List.range (2^n)).filter (PentagonCuts.minimalCut g n) :=
  sublist_exact enough _ (fun _ mem => range_member.mp mem)

theorem number_exact (n g : Nat) :
    number n g=PentagonCuts.countCuts g n :=
  congrArg List.length (list_exact (Nat.le_refl _))

theorem peak_iff (n count : Nat) :
    Peak n count ↔ PentagonCuts.IsMaximum n count := by
  constructor
  · rintro ⟨⟨g,best⟩,bound⟩
    exact ⟨⟨g,(number_exact _ _).symm.trans best⟩,
      fun h => (number_exact n h) ▸ bound h⟩
  rintro ⟨⟨g,best⟩,bound⟩
  exact ⟨⟨g,(number_exact _ _).trans best⟩,
    fun h => (number_exact n h).symm ▸ bound h⟩

theorem five_masks (k : Nat) (enough : 4≤k) :
    awards 5 PentagonCuts.pentagon k=[5,9,10,18,20] := by
  rw [list_exact (n:=5) enough]
  decide +kernel

theorem five_count : number 5 PentagonCuts.pentagon=5 :=
  congrArg List.length (five_masks 4 (Nat.le_refl 4))

theorem original_count : PentagonCuts.countCuts PentagonCuts.pentagon 5=5 :=
  (number_exact _ _).symm.trans five_count

theorem original_answer : ¬ ∀ m, PentagonCuts.IsMaximum (3*m+2) (3^m) := by
  intro h
  have wrong : number 5 PentagonCuts.pentagon ≤ 3 :=
    ((peak_iff _ _).mpr (h 1)).2 PentagonCuts.pentagon
  rw [five_count] at wrong
  exact (by decide : ¬ 5≤3) wrong

theorem no_peak : ¬ ∀ m, Peak (3*m+2) (3^m) :=
  fun best => original_answer (fun m => (peak_iff _ _).mp (best m))

theorem same_cycle (x y : Fin 5) :
    field 5 PentagonCuts.pentagon 0 x y=SingleMeter.pentagon x y := by
  revert x y
  apply for_five <;> apply for_five <;> decide +kernel

end
end ResilientCuts

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ResilientCuts
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink SingleMeter
noncomputable section

variable {n g c k l : Nat} {x y : Fin n}

def SettledColumns (n g c k : Nat) : Prop :=
  ∀ y : Fin n, Live c y → ∀ x, matrix n g c (k+1) x y=matrix n g c k x y

theorem frozen_column (s : Stable g c k y) :
    ∀ x, matrix n g c (k+1) x y=matrix n g c k x y := by
  intro i
  rw [matrix_truth,matrix_truth]
  exact congrArg bit (bool_ext ⟨s i,fun a => wait_until a (Nat.le_succ _)⟩)

theorem halt_criterion :
    SettledColumns n g c k ↔ ∀ y : Fin n, Live c y → Stable g c k y := by
  refine ⟨?_,fun stable y live => frozen_column (stable y live)⟩
  intro frozen y live i h
  apply (matrix_reached _ _ _ _ _).mp
  rw [←frozen y live i]
  exact (matrix_reached _ _ _ _ _).mpr h

theorem halt_by_count (nondecreasing : ∀ y : Fin n, Live c y →
    deficit g c k y≤deficit g c (k+1) y) : SettledColumns n g c k :=
  halt_criterion.mpr (fun _ live => stable_if (nondecreasing _ live))

theorem halt_by_bound (n g c : Nat) : SettledColumns n g c (n-1) :=
  halt_criterion.mpr (fun _ _ => final_depth _ _ _)

theorem halt_forever (ok : SettledColumns n g c k) (late : k≤l) (live : Live c y) :
    matrix n g c l x y=matrix n g c k x y := by
  rw [matrix_truth,matrix_truth]
  exact congrArg bit (bool_ext
    ⟨upper_depth (halt_criterion.mp ok _ live),fun arrive => wait_until arrive late⟩)

theorem halt_exact (ok : SettledColumns n g c k) (small : c<2^n) :
    judge n g c k=1 ↔ PentagonCuts.minimalCut g n c=true := by
  have stop (u v : Fin n) (openV : Live c v) :
      Route g c n u v → Route g c k u v :=
    upper_depth (halt_criterion.mp ok _ openV)
  have present : active (whole n g c k)=true ↔ Joined n g c :=
    (all_law _ _ _).trans ⟨fun tests i j a b =>
      at_bound ((live_destinations i).mp (tests i a) j b),
      fun paths i a => (live_destinations i).mpr (fun j b => stop i j b (paths i j a b))⟩
  have repairs : active (repairable n g c k)=true ↔ Supports n g c :=
    (all_law _ _ _).trans ⟨fun tests i j a b =>
      at_bound ((live_destinations i).mp (tests i a) j b),
      fun paths i a => (live_destinations i).mpr (fun j b => stop i j b (paths i j a b))⟩
  unfold judge
  rw [critical_value]
  refine (one_bit _).trans ((pair_true _ _).trans (Iff.trans ?_ (critical_iff small).symm))
  constructor
  · rintro ⟨no,valid⟩
    exact ⟨fun e => Bool.noConfusion ((present.mpr e).symm.trans (neg_true.mp no)),
      repairs.mp valid⟩
  rintro ⟨no,yes⟩
  exact ⟨neg_true.mpr (flip_bool fun h => no (present.mp h)),repairs.mpr yes⟩

theorem halt_reading (ok : SettledColumns n g c k) (a : Live c x) (b : Live c y) :
    (∃ t, Physical (field n g c) x y t) ↔ matrix n g c k x y=1 := by
  constructor
  · rintro ⟨t,reached⟩
    exact (matrix_reached _ _ _ _ _).mpr
      (upper_depth (halt_criterion.mp ok y b) ((reach_amount a b).mpr reached))
  intro delivered
  exact ⟨k,(reach_amount a b).mp ((matrix_reached _ _ _ _ _).mp delivered)⟩

end
end ResilientCuts

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ResilientCuts
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink SingleMeter
noncomputable section

local instance (priority := high) fiveLocal : NeZero 5 := ⟨fun h => Nat.noConfusion h⟩

theorem no_survivor (x : Fin 2) : ¬ Live 3 x := by
  obtain ⟨i,hi⟩ := x
  cases i with
  | zero => change ¬hit 3 0=false; decide +kernel
  | succ i =>
    cases i with
    | zero => change ¬hit 3 1=false; decide +kernel
    | succ i => exact (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ
        (Nat.zero_le i))) hi).elim

theorem survivor_needed :
    OneBack 2 0 3 ∧ ¬ EverySubset 2 0 3 ∧ Joined 2 0 3 := by
  refine ⟨fun x _ => (restored_iff _ _ _).mpr (fun y h => (no_survivor y h).elim),
    ?_,fun x _ h => (no_survivor x h).elim⟩
  intro every
  have cuts : More 2 3 0 := fun x h => (no_survivor x h).elim
  have ok := connected_law.mpr (every 0 (by decide) (by decide) cuts)
  exact (by decide +kernel : ¬ PentagonCuts.connected 0 2 0=true) ok

theorem mask_needed :
    judge 2 0 4 1=1 ∧ PentagonCuts.minimalCut 0 2 4=false := by
  decide +kernel

theorem restoration_needed :
    Joined 5 30 (reinstate 3 (0 : Fin 5)) ∧
    ¬ Joined 5 30 (reinstate 3 (1 : Fin 5)) ∧
    PentagonCuts.minimalCut 30 5 3=false := by
  refine ⟨connected_law.mp (by decide +kernel),fun h => ?_,by decide +kernel⟩
  exact (by decide +kernel :
    ¬ PentagonCuts.connected 30 5 (reinstate 3 (1 : Fin 5))=true) (connected_law.mpr h)

theorem pentagon_reset :
    matrix 5 PentagonCuts.pentagon 5 5 0 1=1 ∧
    (∀ t, ¬Sends (field 5 PentagonCuts.pentagon 5) 0 1 t) ∧
    Sends (field 5 PentagonCuts.pentagon (reinstate 5 (0 : Fin 5))) 0 1 4 := by
  have a := reset_top (g:=PentagonCuts.pentagon) (n:=5) (c:=5) (x:=0) (y:=1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  exact ⟨(matrix_reached _ _ _ _ _).mpr a.1,a.2⟩

theorem path_depth :
    (∀ t, t<4 → ¬Physical (field 5 532610 0) 0 4 t) ∧
    Physical (field 5 532610 0) 0 4 4 := by
  have a : Live 0 (0 : Fin 5) := by decide +kernel
  have b : Live 0 (4 : Fin 5) := by decide +kernel
  refine ⟨?_,(reach_amount a b).mp (by decide +kernel)⟩
  intro t ht early
  have missed : ¬Route 532610 0 3 (0 : Fin 5) 4 := by decide +kernel
  exact missed (wait_until ((reach_amount a b).mpr early) (Nat.le_of_succ_le_succ ht))

theorem label_persists :
    judge 5 532610 0 0=1 ∧ judge 5 532610 0 1=1 ∧ judge 5 532610 0 4=0 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  rw [judge_word (by decide : 0<2^5) (Nat.le_refl _)]
  decide +kernel

end
end ResilientCuts

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ResilientCuts
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink SingleMeter
noncomputable section

open Frobenius.Transfer

variable {n g c k : Nat} {x y : Fin n}

def localPermit (g c : Nat) (p : Link n) : UInt64 :=
  permit64 (bit (Edge g p.1 p.2)) (bit (hit c p.1.val)) (bit (hit c p.2.val))

theorem with_mask (g c : Nat) (u : Nat → Link n) (a : Stock n) (t : Nat) (i : Fin n) :
    let z := board (field n g c) u a t
    level64 (localPermit g c (u t)) (z i) (z (partner (u t) i))=
      board (field n g c) u a (t+1) i := by
  dsimp only [localPermit]
  rw [permitted]
  rfl

theorem physical_guard (s d q : UInt64) :
    Law s.toNat d.toNat s.toNat q.toNat ↔
      Exact s d q ∧ (move s d q).2.toNat≤high d.toNat s.toNat :=
  proposal_iff s d q

theorem exact_can_overfill :
    Exact (1:UInt64) 3 1 ∧ ¬Law 1 3 1 1 := by
  refine ⟨rfl,?_⟩
  exact fun h => (by decide : ¬4≤3) h.2

theorem probe_row (a : Live c x) (b : Live c y) :
    matrix n g c k x y=1 ↔ ∃ u, board (field n g c) u (mark x) k y=1 :=
  (matrix_reached _ _ _ _ _).trans
    ((delivering a b).trans (reading_probe _ _ _ _ _))

theorem probe_repaired (b : Live c y) :
    matrix n g c k x y=1 ↔ ∃ u, board (field n g (reinstate c x)) u (mark x) k y=1 :=
  (matrix_reached _ _ _ _ _).trans (conditional_probe b)

theorem tally (small : c<2^n) (enough : n-1≤k) :
    judge n g c k=1 ↔ MinimalLoss n g c :=
  (judge_exact small enough).trans (minimal_amount small)

theorem merge_columns (small : c<2^n) (enough : n-1≤k) :
    judge n g c k=1 ↔
      ¬Linked n g c (n-1) ∧ ∀ x : Fin n, Held c x → Linked n g (reinstate c x) (n-1) := by
  refine (tally small enough).trans ?_
  exact ⟨fun h => ⟨fun a => h.1 (bounded_iff.mp a),fun i held =>
    bounded_iff.mpr (h.2 i held)⟩,
    fun h => ⟨fun a => h.1 (bounded_iff.mpr a),fun i held =>
      bounded_iff.mp (h.2 i held)⟩⟩

theorem single_pass (small : c<2^n) (enough : n-1≤k) :
    Motion (field n g c) ∧
    (∀ x y : Fin n, Live c x → Live c y →
      ((∃ t, Physical (field n g c) x y t) ↔ matrix n g c k x y=1)) ∧
    (∀ x y : Fin n, Live c y →
      (matrix n g c k x y=1 ↔
        ∃ u, board (field n g (reinstate c x)) u (mark x) k y=1)) ∧
    (judge n g c k=1 ↔ PentagonCuts.minimalCut g n c=true) ∧
    (judge n g c k=1 ↔ MinimalLoss n g c) ∧
    (∀ x y : Fin n, Held c x → Live c y → judge n g c k=1 →
      (∀ t, ¬Sends (field n g c) x y t) ∧
      Sends (field n g (reinstate c x)) x y (n-1)) := by
  refine ⟨motion_law _,?_,fun _ _ => probe_repaired,judge_exact small enough,
    tally small enough,fun _ _ held live yes =>
      (reset_top live held ((judge_exact small enough).mp yes) small).2⟩
  intro i j a b
  refine (any_length a b).trans ((delivering a b).symm.trans ?_)
  exact (Iff.trans ⟨fun r => wait_until r enough,shorten⟩ (matrix_reached _ _ _ _ _).symm)

theorem inspection_certificate (n g : Nat) :
    (∀ c, c<2^n → Motion (field n g c) ∧
      (∀ k, n-1≤k → (judge n g c k=1 ↔ MinimalLoss n g c)) ∧
      (∀ k, SettledColumns n g c k →
        (judge n g c k=1 ↔ PentagonCuts.minimalCut g n c=true))) ∧
    number n g=PentagonCuts.countCuts g n ∧
    (∀ z, Peak n z ↔ PentagonCuts.IsMaximum n z) ∧
    number 5 PentagonCuts.pentagon=5 ∧
    ¬ (∀ m, PentagonCuts.IsMaximum (3*m+2) (3^m)) :=
  ⟨fun _ small => ⟨(single_pass (g:=g) small (Nat.le_refl _)).1,
    fun _ enough => tally small enough,fun _ ok => halt_exact ok small⟩,
    number_exact n g, peak_iff n, five_count, original_answer⟩

end
end ResilientCuts
