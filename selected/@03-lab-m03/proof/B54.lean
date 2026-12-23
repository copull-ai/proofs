/- Copyright (c) 2026 Natsuki Yamaguchi. Licensed under CC BY-NC 4.0 (https://creativecommons.org/licenses/by-nc/4.0/). No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. -/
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
local instance (priority := high) {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    Decidable (∃ i, p i) := SearchFacts.existsFin p
namespace GridLists
private theorem appendMem {α : Type _} {x : α} : ∀ {xs ys : List α}, x∈xs++ys ↔ x∈xs ∨ x∈ys
  | [],_ => ⟨fun h=>.inr h, fun h=>h.elim (fun e=>nomatch e) id⟩
  | a::xs,ys => by
    constructor
    · intro h; cases h with
      | head => exact .inl (.head _)
      | tail _ h =>
        cases appendMem.mp h with
        | inl l => exact .inl (.tail _ l)
        | inr r => exact .inr r
    · rintro (l|r)
      · cases l with | head => exact .head _ | tail _ l => exact .tail _ (appendMem.mpr (.inl l))
      · exact .tail _ (appendMem.mpr (.inr r))
private theorem mapMem {α β : Type _} {f : α→β} {z : β} : ∀ {xs : List α},
    z∈xs.map f ↔ ∃ x,x∈xs ∧ f x=z
  | [] => ⟨(fun h=>nomatch h),(fun ⟨_,e,_⟩=>nomatch e)⟩
  | a::xs => by
    constructor
    · intro h; cases h with
      | head => exact ⟨a,.head _,rfl⟩
      | tail _ m => obtain ⟨x,hx,e⟩ := mapMem.mp m; exact ⟨x,.tail _ hx,e⟩
    · rintro ⟨x,hx,e⟩; cases hx with
      | head => exact e ▸ List.Mem.head _
      | tail _ m => exact .tail _ (mapMem.mpr ⟨_,m,e⟩)
private theorem flatMem {α β : Type _} {f : α→List β} {z : β} : ∀ {xs : List α},
    z∈xs.flatMap f ↔ ∃ x,x∈xs ∧ z∈f x
  | [] => ⟨(fun h=>nomatch h),(fun ⟨_,e,_⟩=>nomatch e)⟩
  | a::xs => by
    constructor
    · intro h; cases appendMem.mp h with
      | inl h => exact ⟨a,.head _,h⟩
      | inr h => obtain ⟨x,m,e⟩ := flatMem.mp h; exact ⟨x,.tail _ m,e⟩
    · rintro ⟨x,hx,e⟩; cases hx with
      | head => exact appendMem.mpr (.inl e)
      | tail _ m => exact appendMem.mpr (.inr (flatMem.mpr ⟨_,m,e⟩))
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
namespace CountSets

private theorem memCons {α : Type} {a b : α} {l : List α} : a∈b::l ↔ a=b ∨ a∈l := by
  constructor
  · intro h; cases h with | head => exact .inl rfl | tail _ t => exact .inr t
  · intro h; rcases h with e|t
    · exact e.symm ▸ List.Mem.head _
    · exact .tail _ t
end CountSets
namespace FiniteLists

private noncomputable def fins (n : Nat) : List (Fin n) :=
  (List.range n).flatMap fun a => if h : a<n then [⟨a,h⟩] else []

private theorem coverFin {n} (x : Fin n) : x∈fins n := by
  obtain ⟨x,h⟩ := x
  apply GridLists.flatMem.mpr
  refine ⟨x,GridLists.rangeMem.mpr h,?_⟩
  change (⟨x,h⟩ : Fin n) ∈ (if hx : x<n then [(⟨x,hx⟩ : Fin n)] else [])
  split
  · exact .head _
  · contradiction

end FiniteLists

/-! Erdős 619, the triangle-free extension problem. Add each missing
edge unless it would close a triangle. Once a pair is at distance at
most two, later edge additions preserve its path. -/
namespace TriangleFreeExtension

abbrev Graph (n : Nat) := Fin n → Fin n → Bool
noncomputable def Simple {n} (g : Graph n) := (∀ x, g x x=false) ∧ ∀ x y, g x y=g y x
noncomputable def Free {n} (g : Graph n) := ∀ x y z, g x y=true → g y z=true → g z x≠true
noncomputable def Extends {n} (g h : Graph n) := ∀ x y, g x y=true → h x y=true
noncomputable def Near {n} (g : Graph n) (x y : Fin n) := x=y ∨ g x y=true ∨ ∃ z, g x z=true ∧ g z y=true
instance {n} (g : Graph n) (x y : Fin n) : Decidable (Near g x y) := by unfold Near; infer_instance
noncomputable def same {n} (x y : Fin n) := Nat.beq x.val y.val
private theorem sameNat : ∀ x : Nat, Nat.beq x x=true
  | 0 => rfl
  | n+1 => sameNat n

private theorem same_iff {n} {x y : Fin n} : same x y=true ↔ x=y :=
  ⟨fun h => Fin.ext (Nat.eq_of_beq_eq_true h),fun eq => eq ▸ sameNat x.val⟩
noncomputable def insertEdge {n} (g : Graph n) (a b x y : Fin n) : Bool :=
  g x y || (same x a && same y b) || (same x b && same y a)

private theorem present {n} (g : Graph n) (a b x y : Fin n) (e : insertEdge g a b x y=true) :
    (g x y=true ∨ x=a ∧ y=b) ∨ x=b ∧ y=a := by
  rcases (BasicFinite.orRule _ _).mp e with z | z
  · rcases (BasicFinite.orRule _ _).mp z with v | v
    · exact .inl (.inl v)
    · obtain ⟨p,q⟩ := (BasicFinite.andRule _ _).mp v
      exact .inl (.inr ⟨same_iff.mp p,same_iff.mp q⟩)
  · obtain ⟨p,q⟩ := (BasicFinite.andRule _ _).mp z
    exact .inr ⟨same_iff.mp p,same_iff.mp q⟩

private theorem insert_ok {n} {g : Graph n} {a b : Fin n} (s : Simple g) (f : Free g)
    (far : ¬ Near g a b) :
    Simple (insertEdge g a b) ∧ Free (insertEdge g a b) ∧ Extends g (insertEdge g a b) ∧
    Near (insertEdge g a b) a b := by
  have diff : a≠b := fun h => far (Or.inl h)
  have no (z : Fin n) (h : g a z=true) (k : g z b=true) := far (Or.inr (Or.inr ⟨z,h,k⟩))
  have refl (x) := s.1 x
  have sym (x y) := s.2 x y
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro x
    have h (u v : Fin n) (ne : u≠v) : (same x u && same x v)=false := by
      cases a : (same x u) <;> cases b : (same x v) <;> try rfl
      exact (ne ((same_iff.mp a).symm.trans (same_iff.mp b))).elim
    unfold insertEdge
    rw [refl,h a b diff,h b a (Ne.symm diff)]
    rfl

  · intro x y
    have perm (r u v w t : Bool) :
        (r || (u && v) || (w && t)) = (r || (t && w) || (v && u)) := by
      cases r <;> cases u <;> cases v <;> cases w <;> cases t <;> rfl
    unfold insertEdge; rw [sym y x]; exact perm _ _ _ _ _
  · intro x y z xy yz zx
    replace xy := present _ _ _ _ _ xy
    replace yz := present _ _ _ _ _ yz
    replace zx := present _ _ _ _ _ zx
    rcases xy with (xy | ⟨rfl,rfl⟩) | ⟨rfl,rfl⟩ <;>
      rcases yz with (yz | ⟨yz₁,yz₂⟩) | ⟨yz₁,yz₂⟩ <;>
      rcases zx with (zx | ⟨zx₁,zx₂⟩) | ⟨zx₁,zx₂⟩ <;> subst_vars
    all_goals first | exact f _ _ _ xy yz zx | exact no _ (by assumption) (by assumption) |
      exact no _ (by rw [sym]; assumption) (by rw [sym]; assumption) |
        exact diff (by first | assumption | rfl) | exact Bool.noConfusion ((refl _).symm.trans (by assumption))
  · intro x y h
    exact (BasicFinite.orRule _ _).mpr (.inl ((BasicFinite.orRule _ _).mpr (.inl h)))
  · exact Or.inr (Or.inl ((BasicFinite.orRule _ _).mpr (.inl ((BasicFinite.orRule _ _).mpr (.inr
      ((BasicFinite.andRule _ _).mpr ⟨same_iff.mpr rfl,same_iff.mpr rfl⟩))))))

private theorem lift_near {n} {g h : Graph n} (ex : Extends g h) {x y} (ne : Near g x y) : Near h x y := by
  rcases ne with eq | adj | ⟨z,a,b⟩
  · exact Or.inl eq
  · exact Or.inr (Or.inl (ex _ _ adj))
  · exact Or.inr (Or.inr ⟨z,ex _ _ a,ex _ _ b⟩)

private theorem saturate {n} (g : Graph n) (s : Simple g) (f : Free g) (ps : List (Fin n × Fin n)) :
    ∃ h, Simple h ∧ Free h ∧ Extends g h ∧ ∀ p∈ps, Near h p.1 p.2 := by
  induction ps generalizing g with
  | nil => exact ⟨g,s,f,fun _ _ a => a,fun _ mem => nomatch mem⟩
  | cons p ps ih =>
    have step : ∃ t, Simple t ∧ Free t ∧ Extends g t ∧ Near t p.1 p.2 := by
      by_cases h : Near g p.1 p.2
      · exact ⟨g,s,f,fun _ _ a => a,h⟩
      · exact ⟨_,insert_ok s f h⟩
    obtain ⟨t,st,ft,gt,ne⟩ := step
    obtain ⟨h,sh,fh,th,rest⟩ := ih t st ft
    exact ⟨h,sh,fh,fun x y a => th x y (gt x y a),fun q hq =>
      (CountSets.memCons.mp hq).elim (fun eq => eq ▸ lift_near th ne) (rest q)⟩

theorem erdos_619_diameter {n} (g : Graph n) (s : Simple g) (f : Free g) :
    ∃ h, Simple h ∧ Free h ∧ Extends g h ∧ ∀ x y, Near h x y := by
  let ps := (FiniteLists.fins n).flatMap fun x => (FiniteLists.fins n).map fun y => (x,y)
  obtain ⟨h,sh,fh,ex,ne⟩ := saturate g s f ps
  exact ⟨h,sh,fh,ex,fun x y => ne (x,y) (GridLists.flatMem.mpr
    ⟨x,FiniteLists.coverFin _,GridLists.mapMem.mpr ⟨y,FiniteLists.coverFin _,rfl⟩⟩)⟩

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

theorem swap_from {g : Graph n} {i j : Fin n} (edge : g i j=true) : swap g (i,j) j=i :=
  (swap_open g (i,j) edge j).trans (partner_last _)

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

theorem one_step (s : Simple g) (x y : Fin n) :
    Sends g x y 1 ↔ One g x y := by
  refine Iff.trans (last_step s x y 0) ?_
  constructor
  · rintro ⟨z,init,e⟩
    have h := (stationary g x z).mp init
    rw [h];exact e
  intro e
  exact ⟨x,(stationary g x x).mpr rfl,e⟩

theorem two_steps (s : Simple g) (x y : Fin n) :
    Sends g x y 2 ↔ Near g x y := by
  refine Iff.trans (last_step s x y 1) ?_
  constructor
  · rintro ⟨z,h,b⟩
    rcases (one_step s x z).mp h with eq|a
    · rw [eq];exact b.elim Or.inl (fun c => Or.inr (Or.inl c))
    rcases b with eq|c
    · rw [←eq];exact Or.inr (Or.inl a)
    exact Or.inr (Or.inr ⟨z,a,c⟩)
  intro near
  rcases near with eq|direct|⟨z,a,b⟩
  · exact ⟨x,(one_step s _ _).mpr (Or.inl rfl),Or.inl eq⟩
  · exact ⟨x,(one_step s _ _).mpr (Or.inl rfl),Or.inr direct⟩
  exact ⟨z,(one_step s _ _).mpr (Or.inr a),Or.inr b⟩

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

def Ready (g : Graph n) (t : Nat) : Prop := ∀ x y, Sends g x y t

theorem ready_iff (s : Simple g) : Ready g 2 ↔ ∀ x y, Near g x y :=
  ⟨fun h x y => (two_steps s x y).mp (h x y),fun h x y => (two_steps s x y).mpr (h x y)⟩

theorem extension_iff (g : Graph n) :
    (∃ h, Simple h ∧ Free h ∧ Extends g h ∧ Ready h 2) ↔
      ∃ h, Simple h ∧ Free h ∧ Extends g h ∧ ∀ x y, Near h x y := by
  constructor
  · rintro ⟨h,s,f,out,r⟩
    exact ⟨h,s,f,out,(ready_iff s).mp r⟩
  rintro ⟨h,s,f,out,r⟩
  exact ⟨h,s,f,out,(ready_iff s).mpr r⟩

theorem distributed_statement {m : Nat} (a : Graph m) (plain : Simple a) (safe : Free a) :
    ∃ b, Simple b ∧ Free b ∧ Extends a b ∧ Ready b 2 :=
  (extension_iff a).mpr (erdos_619_diameter a plain safe)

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

def duplicate (x y : Fin n) : Bool := if x=y then true else false

def viaList (g : Graph n) (x y : Fin n) : List (Fin n) → UInt64
  | [] => 0
  | z::zs => trail64 (viaList g x y zs) (bit (g x z)) (bit (g z y))

def proposal (g : Graph n) (x y : Fin n) : UInt64 :=
  insert64 (bit (duplicate x y)) (bit (g x y)) (viaList g x y (allNodes n))

theorem same_vertex (x y : Fin n) : duplicate x y=true ↔ x=y := by
  unfold duplicate
  by_cases same : x=y
  · rw [iteTrue same]
    exact ⟨fun _ => same,fun _ => rfl⟩
  rw [iteFalse same]
  exact ⟨(fun h => by cases h),fun h => (same h).elim⟩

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

namespace TwinLink
open HeatRing WordRecoveryBasis Rotor Frobenius.Transfer TriangleFreeExtension
section

variable {n : Nat}

def isolated (n : Nat) : Graph n := fun _ _ => false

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

def eye (r : Fin n) : Bits n := fun i => duplicate i r

def advance (g : Graph n) (r : Fin n) (m : Bits n) (p : Link n) (i : Fin n) : Bool :=
  if i=r then true else m (swap g p i)

def walked (g : Graph n) (r : Fin n) (m : Bits n) : List (Link n) → Bits n
  | [] => m
  | p::ps => walked g r (advance g r m p) ps

def Full (m : Bits n) : Prop := ∀ i, m i=true

def Covers (g : Graph n) (r : Fin n) (ps : List (Link n)) : Prop :=
  Full (walked g r (eye r) ps)

def readings (g : Graph n) (r : Fin n) (a : Stock n) : List (Link n) → List UInt64
  | [] => [a r]
  | p::ps => a r :: readings g r (localBoard g p a) ps

def Identifies (g : Graph n) (r : Fin n) (ps : List (Link n)) : Prop :=
  ∀ a b, readings g r a ps=readings g r b ps → ∀ i, a i=b i

def bill (g : Graph n) (w : Tariff n) (p : Link n) : Nat :=
  if g p.1 p.2=true then w p.1 p.2 else 0

def paid (g : Graph n) (w : Tariff n) : List (Link n) → Nat
  | [] => 0
  | p::ps => bill g w p+paid g w ps

def Lower (g : Graph n) (r : Fin n) (w : Tariff n) (d : Label n) : Prop :=
  d r=0 ∧ ∀ x y, g x y=true → d x≤d y+w x y ∧ d y≤d x+w x y

def Descends (g : Graph n) (r : Fin n) (w : Tariff n) (d : Label n) : Prop :=
  ∀ x, x≠r → ∃ y, g x y=true ∧ 0<w x y ∧ d x=d y+w x y

def Distance (g : Graph n) (r : Fin n) (w : Tariff n) (d : Label n) : Prop :=
  Lower g r w d ∧ Descends g r w d

def kept (b : Bool) (v : Nat) : Nat := if b=true then 0 else v

def charge (d : Label n) (m : Bits n) (i : Fin n) : Nat := kept (m i) (d i)

def cost (d : Label n) := total d (allNodes n)

def potential (d : Label n) (m : Bits n) : Nat := cost (charge d m)

theorem at_eye (r : Fin n) : eye r r=true := (same_vertex _ _).mpr rfl

theorem at_other {r i : Fin n} (ne : i≠r) : eye r i=false := by
  unfold eye duplicate
  rw [iteFalse ne]

theorem next_eye (g : Graph n) (r : Fin n) (m : Bits n) (p : Link n) : advance g r m p r=true :=
  iteTrue rfl _ _

theorem walk_eye (g : Graph n) (r : Fin n) (m : Bits n) (ps : List (Link n))
    (ok : m r=true) : walked g r m ps r=true := by
  induction ps generalizing m with
  | nil => exact ok
  | cons p ps ih => exact ih _ (next_eye _ _ _ _)

theorem kept_zero (b : Bool) : kept b 0=0 := by cases b <;> rfl

theorem samples_length (g : Graph n) (r : Fin n) (a : Stock n) (ps : List (Link n)) :
    (readings g r a ps).length=ps.length+1 := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    rw [readings,List.length_cons,ih]
    rfl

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

theorem bill_present {x y : Fin n} (e : g x y=true) (w : Tariff n) :
    bill g w (x,y)=w x y :=
  iteTrue e _ _

theorem initial_cost (root : d r=0) : potential d (eye r)=cost d := by
  apply total_congr
  intro i
  unfold charge
  by_cases eq : i=r
  · rw [eq,root,kept_zero]
  rw [at_other eq]
  rfl

theorem done_cost (d : Label n) (h : Full m) : potential d m=0 := by
  have e : cost (fun _ : Fin n => 0)=0 := total_zero _
  refine Eq.trans ?_ e
  apply total_congr
  intro i
  unfold charge
  rw [h i]
  rfl

def future (g : Graph n) (d : Label n) (m : Bits n) (p : Link n) (i : Fin n) : Nat :=
  kept (m i) (d (swap g p i))

theorem after_charge (root : d r=0) (m : Bits n) (g : Graph n) (p : Link n) (i : Fin n) :
    pulseField g p (charge d (advance g r m p)) i=future g d m p i := by
  unfold pulseField charge advance future
  by_cases atRoot : swap g p i=r
  · rw [iteTrue atRoot,atRoot,root,kept_zero,kept_zero]
  rw [iteFalse atRoot,flip_twice]

theorem cost_after (root : d r=0) (m : Bits n) (g : Graph n) (p : Link n) :
    cost (future g d m p)=potential d (advance g r m p) :=
  (total_congr (allNodes n) (after_charge root m g p)).symm.trans (one_total _ _ _)

theorem stays (g : Graph n) (d : Label n) (m : Bits n) (p : Link n)
    (i : Fin n) (e : swap g p i=i) : charge d m i=future g d m p i := by
  unfold future
  rw [e]
  rfl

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

theorem edge_limit (low : Lower g r w d) (p : Link n) :
    ∃ x : Fin n, ∀ i, d i≤d (swap g p i)+Rotor.gate x i (bill g w p) := by
  obtain ⟨a,b⟩ := p
  by_cases on : g a b=true
  · have limits := low.2 a b on
    have stay (x i : Fin n) (na : i≠a) (nb : i≠b) :
        d i≤d (swap g (a,b) i)+Rotor.gate x i (bill g w (a,b)) := by
      rw [swap_open _ (a,b) on,partner_other _ _ na nb]
      exact Nat.le_add_right _ _
    cases Nat.le_total (d a) (d b) with
    | inl ab =>
      refine ⟨b,?_⟩
      intro i
      by_cases nb : i=b
      · rw [nb,swap_from on,own_charge,bill_present on]
        exact limits.2
      by_cases na : i=a
      · rw [na,swap_send on]
        exact Nat.le_trans ab (Nat.le_add_right _ _)
      exact stay _ _ na nb
    | inr ba =>
      refine ⟨a,?_⟩
      intro i
      by_cases na : i=a
      · rw [na,swap_send on,own_charge,bill_present on]
        exact limits.1
      by_cases nb : i=b
      · rw [nb,swap_from on]
        exact Nat.le_trans ba (Nat.le_add_right _ _)
      exact stay _ _ na nb
  refine ⟨a,?_⟩
  intro i
  rw [swap_closed _ (a,b) on]
  exact Nat.le_add_right _ _

theorem local_lower (low : Lower g r w d) (m : Bits n) (p : Link n) :
    potential d m≤potential d (advance g r m p)+bill g w p := by
  obtain ⟨x,edge⟩ := edge_limit low p
  rw [←cost_after low.1 m g p,←sum_charge _ x _]
  apply total_le
  intro i
  unfold charge future
  cases m i
  · exact edge _
  exact Nat.zero_le _

theorem walk_lower (low : Lower g r w d) (m : Bits n) (ps : List (Link n)) :
    potential d m≤paid g w ps+potential d (walked g r m ps) := by
  induction ps generalizing m with
  | nil => rw [paid,walked,Nat.zero_add];exact Nat.le_refl _
  | cons p ps ih =>
    have e := local_lower low m p
    rw [Nat.add_comm] at e
    rw [paid,walked,Nat.add_assoc]
    exact Nat.le_trans e (Nat.add_le_add_left (ih _) _)

theorem covered_floor (low : Lower g r w d) {ps : List (Link n)} (ok : Covers g r ps) :
    cost d≤paid g w ps := by
  have e := walk_lower low (eye r) ps
  rw [initial_cost low.1,done_cost _ ok,Nat.add_zero] at e
  exact e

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

def Rapid (g : Graph n) (w : Tariff n) (d : Label n) (m : Bits n) (a b : Fin n) : Prop :=
  g a b=true ∧ m a=false ∧ m b=true ∧ 0<w a b ∧ d a=d b+w a b

theorem seen_or_open (m : Bits n) : Full m ∨ ∃ i, m i=false := by
  have check (xs : List (Fin n)) : (∀ i ∈ xs, m i=true) ∨ ∃ i, m i=false := by
    induction xs with
    | nil => exact Or.inl (fun _ h => nomatch h)
    | cons x xs ih =>
      cases h : m x with
      | false => exact Or.inr ⟨x,h⟩
      | true =>
        cases ih with
        | inr e => exact Or.inr e
        | inl all =>
          apply Or.inl
          intro i mem
          cases mem with
          | head => exact h
          | tail _ rest => exact all i rest
  exact (check (allNodes n)).elim (fun h => Or.inl (fun i => h i (node_appears i))) Or.inr

theorem cut_strict {a b k : Nat} (pos : 0<k) (eq : a=b+k) : b<a := by
  have h := Nat.add_lt_add_left pos b
  rw [Nat.add_zero,←eq] at h
  exact h

theorem rapid_exists (reach : Descends g r w d) (seen : m r=true)
    {i : Fin n} (dark : m i=false) : ∃ a b, Rapid g w d m a b := by
  have get (k : Nat) (x : Fin n) (off : m x=false) (lt : d x<k) :
      ∃ a b, Rapid g w d m a b := by
    induction k generalizing x with
    | zero => exact (Nat.not_lt_zero _ lt).elim
    | succ k ih =>
      have ne : x≠r := fun e => Bool.noConfusion (off.symm.trans ((congrArg m e).trans seen))
      obtain ⟨y,edge,pos,eq⟩ := reach x ne
      cases h : m y with
      | false => exact ih y h (Nat.lt_of_lt_of_le (cut_strict pos eq) (Nat.le_of_lt_succ lt))
      | true => exact ⟨x,y,edge,off,h,pos,eq⟩
  exact get _ i dark (Nat.lt_succ_self _)

theorem rapid_payment (root : d r=0) {a b : Fin n} (e : Rapid g w d m a b) :
    potential d m=potential d (advance g r m (a,b))+w a b := by
  obtain ⟨edge,off,on,_,eq⟩ := e
  rw [←cost_after root m g (a,b),←sum_charge _ a _]
  apply total_congr
  intro i
  by_cases ia : i=a
  · rw [ia,own_charge]
    unfold charge future
    rw [off,swap_send edge]
    exact eq
  rw [other_charge (Ne.symm ia),Nat.add_zero]
  by_cases ib : i=b
  · unfold charge future
    rw [ib,on]
    rfl
  apply stays
  rw [swap_open _ (a,b) edge,partner_other _ _ ia ib]

theorem rapid_drop (root : d r=0) {a b : Fin n} (e : Rapid g w d m a b) :
    potential d (advance g r m (a,b))<potential d m :=
  cut_strict e.2.2.2.1 (rapid_payment root e)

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

def Descent (g : Graph n) (r : Fin n) (w : Tariff n) (d : Label n)
    (m : Bits n) : List (Link n) → Prop
  | [] => Full m
  | p::ps => Rapid g w d m p.1 p.2 ∧ Descent g r w d (advance g r m p) ps

theorem descent_complete {ps : List (Link n)} (ok : Descent g r w d m ps) :
    Full (walked g r m ps) := by
  induction ps generalizing m with
  | nil => exact ok
  | cons p ps ih => exact ih ok.2

theorem descent_cost (root : d r=0) {ps : List (Link n)}
    (ok : Descent g r w d m ps) : paid g w ps=potential d m := by
  induction ps generalizing m with
  | nil => exact (done_cost d ok).symm
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    have e : Rapid g w d m a b := ok.1
    rw [paid,bill_present e.1,ih ok.2,Nat.add_comm]
    exact (rapid_payment root e).symm

theorem descent_length {ps : List (Link n)} (ok : Descent g r w d m ps) :
    ps.length≤paid g w ps := by
  induction ps generalizing m with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    have e := ok.1
    obtain ⟨a,b⟩ := p
    have active : g a b=true := e.1
    have pos : 1≤w a b := e.2.2.2.1
    rw [paid,bill_present active,Nat.add_comm]
    exact Nat.add_le_add (ih ok.2) pos

theorem descent_exists (root : d r=0) (reach : Descends g r w d) (seen : m r=true) :
    ∃ ps, Descent g r w d m ps := by
  have build (k : Nat) (bits : Bits n) (on : bits r=true) (small : potential d bits<k) :
      ∃ ps, Descent g r w d bits ps := by
    induction k generalizing bits with
    | zero => exact (Nat.not_lt_zero _ small).elim
    | succ k ih =>
      cases seen_or_open bits with
      | inl all => exact ⟨[],all⟩
      | inr witness =>
        obtain ⟨i,off⟩ := witness
        obtain ⟨a,b,e⟩ := rapid_exists reach on off
        have lt := Nat.lt_of_lt_of_le (rapid_drop root e) (Nat.le_of_lt_succ small)
        obtain ⟨ps,ok⟩ := ih _ (next_eye _ _ _ _) lt
        exact ⟨(a,b)::ps,e,ok⟩
  exact build _ m seen (Nat.lt_succ_self _)

theorem minimum_cover (path : Distance g r w d) :
    (∃ ps, Covers g r ps ∧ paid g w ps=cost d ∧ ps.length≤cost d) ∧
    ∀ ps, Covers g r ps → cost d≤paid g w ps := by
  obtain ⟨ps,route⟩ := descent_exists path.1.1 path.2 (at_eye r)
  have e := (descent_cost path.1.1 route).trans (initial_cost path.1.1)
  exact ⟨⟨ps,descent_complete route,e,Nat.le_trans (descent_length route) (Nat.le_of_eq e)⟩,
    fun _ => covered_floor path.1⟩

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

def Agrees (m : Bits n) (a b : Stock n) : Prop := ∀ i, m i=true → a i=b i

def Hidden (g : Graph n) (r : Fin n) (ps : List (Link n)) (x : Fin n) : Prop :=
  ∀ a b : Stock n, (∀ i, i≠x → a i=b i) → readings g r a ps=readings g r b ps

theorem first_observation {a b : Stock n} {ps : List (Link n)}
    (same : readings g r a ps=readings g r b ps) : a r=b r := by
  cases ps with
  | nil => exact (List.cons.inj same).1
  | cons p ps => exact (List.cons.inj same).1

theorem advance_agrees {a b : Stock n} {p : Link n}
    (known : Agrees m a b)
    (now : localBoard g p a r=localBoard g p b r) :
    Agrees (advance g r m p) (localBoard g p a) (localBoard g p b) := by
  intro i seen
  by_cases eq : i=r
  · rw [eq]
    exact now
  unfold advance at seen
  rw [iteFalse eq] at seen
  rw [board_actuation,board_actuation]
  exact known _ seen

theorem step_recovers {a b : Stock n} {p : Link n}
    (same : ∀ i, localBoard g p a i=localBoard g p b i) : ∀ i, a i=b i := by
  intro i
  have e := same (swap g p i)
  rw [board_actuation,board_actuation] at e
  unfold pulseField at e
  rw [flip_twice] at e
  exact e

theorem enough (ps : List (Link n)) {a b : Stock n}
    (known : Agrees m a b) (same : readings g r a ps=readings g r b ps)
    (all : Full (walked g r m ps)) : ∀ i, a i=b i := by
  induction ps generalizing m a b with
  | nil => exact fun i => known i (all i)
  | cons p ps ih =>
    have tail := (List.cons.inj same).2
    exact step_recovers (ih (advance_agrees known (first_observation tail)) tail all)

theorem cover_recovers {ps : List (Link n)} (ok : Covers g r ps) : Identifies g r ps := by
  intro a b same
  apply enough ps _ same ok
  intro i seen
  rw [(same_vertex _ _).mp seen]
  exact first_observation same

theorem move_unknown {a b : Stock n} {p : Link n} {x : Fin n}
    (same : ∀ j, j≠swap g p x → a j=b j) :
    ∀ j, j≠x → localBoard g p a j=localBoard g p b j := by
  intro j ne
  rw [board_actuation,board_actuation]
  exact same _ (fun eq => ne (swap_injective g p _ _ eq))

theorem hidden_point (ps : List (Link n)) (eyeRead : m r=true)
    (fails : ¬Full (walked g r m ps)) : ∃ x, m x=false ∧ Hidden g r ps x := by
  have away (w : Bits n) (good : w r=true) (x : Fin n) (dark : w x=false) : r≠x :=
    fun e => Bool.noConfusion (good.symm.trans ((congrArg w e).trans dark))
  induction ps generalizing m with
  | nil =>
    cases seen_or_open m with
    | inl ok => exact (fails ok).elim
    | inr off =>
      obtain ⟨x,dark⟩ := off
      refine ⟨x,dark,?_⟩
      intro a b same
      rw [readings,readings,same _ (away m eyeRead _ dark)]
  | cons p ps ih =>
    obtain ⟨x,unread,hidden⟩ := ih (next_eye _ _ _ _) fails
    have ne := (away _ (next_eye _ _ _ _) x unread).symm
    unfold advance at unread
    rw [iteFalse ne] at unread
    refine ⟨swap g p x,unread,?_⟩
    intro a b same
    have tail := hidden _ _ (move_unknown same)
    rw [readings,readings,same _ (away m eyeRead _ unread),tail]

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

theorem zero_marker {ps : List (Link n)} (bad : ¬Covers g r ps) :
    ∃ x, readings g r (quiet n) ps=readings g r (mark x) ps ∧ quiet n x≠mark x x := by
  obtain ⟨x,_,miss⟩ := hidden_point ps (at_eye _) bad
  refine ⟨x,miss _ _ ?_,?_⟩
  · intro j ne
    unfold quiet mark
    rw [iteFalse ne]
  rw [(mark_iff x x).mpr rfl]
  exact (by decide : (0:UInt64)≠1)

theorem marker_iff (g : Graph n) (r : Fin n) (ps : List (Link n)) :
    Covers g r ps ↔ ∀ x, readings g r (quiet n) ps≠readings g r (mark x) ps := by
  constructor
  · intro h x same
    have e := cover_recovers h _ _ same x
    rw [(mark_iff x x).mpr rfl] at e
    exact (by decide : (0:UInt64)≠1) e
  intro valid
  cases seen_or_open (walked g r (eye r) ps) with
  | inl ok => exact ok
  | inr off =>
    obtain ⟨i,dark⟩ := off
    have bad : ¬Covers g r ps := fun full => Bool.noConfusion (dark.symm.trans (full i))
    obtain ⟨x,e,_⟩ := zero_marker bad
    exact (valid x e).elim

theorem identification_iff (g : Graph n) (r : Fin n) (ps : List (Link n)) :
    Identifies g r ps ↔ Covers g r ps := by
  refine ⟨?_,cover_recovers⟩
  intro recovers
  apply (marker_iff _ _ _).mpr
  intro x same
  have e := recovers _ _ same x
  rw [(mark_iff x x).mpr rfl] at e
  exact (by decide : (0:UInt64)≠1) e

theorem fixed_optimum (dist : Distance g r w d) (budget : Nat) :
    (∃ ps, Identifies g r ps ∧ paid g w ps≤budget) ↔ cost d≤budget := by
  constructor
  · rintro ⟨ps,idn,small⟩
    exact Nat.le_trans (covered_floor dist.1 ((identification_iff _ _ _).mp idn)) small
  intro enoughMoney
  obtain ⟨ps,ok,e,_⟩ := (minimum_cover dist).1
  exact ⟨ps,cover_recovers ok,e.symm ▸ enoughMoney⟩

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

def Within (g : Graph n) (r : Fin n) (w : Tariff n) (P : Policy n) (budget : Nat) : Prop :=
  ∀ a, ∃ ps, Follows g r P [] a ps ∧ paid g w ps≤budget

variable {P : Policy n} {a b : Stock n} {ps qs : List (Link n)} {past : List UInt64}

theorem follows_unique (f : Follows g r P past a ps) (h : Follows g r P past a qs) :
    ps=qs := by
  induction ps generalizing past a qs with
  | nil =>
    cases qs with
    | nil => rfl
    | cons q qs =>
      have bad : none=some q := Eq.trans (Eq.symm f) h.1
      cases bad
  | cons p ps ih =>
    cases qs with
    | nil =>
      have bad : some p=none := Eq.trans (Eq.symm f.1) h
      cases bad
    | cons q qs =>
      have e : p=q := Option.some.inj (f.1.symm.trans h.1)
      subst q
      exact congrArg (List.cons p) (ih f.2 h.2)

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

theorem execution_covers (ok : Solves g r P) (f : Follows g r P [] a ps) :
    Covers g r ps := by
  cases seen_or_open (walked g r (eye r) ps) with
  | inl full => exact full
  | inr witness =>
    obtain ⟨i,dark⟩ := witness
    have bad : ¬Covers g r ps := fun full => Bool.noConfusion (dark.symm.trans (full i))
    obtain ⟨x,_,miss⟩ := hidden_point ps (at_eye _) bad
    obtain ⟨copy,no⟩ := change_one miss a
    exact (no (ok _ _ _ _ f (repeats f copy) copy x)).elim

theorem adaptive_floor (low : Lower g r w d) (ok : Solves g r P) (f : Follows g r P [] a ps) :
    cost d≤paid g w ps :=
  covered_floor low (execution_covers ok f)

theorem cheaper_collision (low : Lower g r w d) (f : Follows g r P [] a ps)
    (short : paid g w ps<cost d) :
    ∃ x, a x≠shift a x x ∧ Follows g r P [] (shift a x) ps ∧
      readings g r a ps=readings g r (shift a x) ps := by
  have bad : ¬Covers g r ps := fun full => Nat.not_lt_of_ge (covered_floor low full) short
  obtain ⟨x,_,miss⟩ := hidden_point ps (at_eye _) bad
  obtain ⟨copy,no⟩ := change_one miss a
  exact ⟨x,no,repeats f copy,copy⟩

theorem cheap_zero (low : Lower g r w d) (f : Follows g r P [] (quiet n) ps)
    (short : paid g w ps<cost d) :
    ∃ x, Follows g r P [] (mark x) ps ∧
      readings g r (quiet n) ps=readings g r (mark x) ps ∧ quiet n x≠mark x x := by
  have bad : ¬Covers g r ps := fun full => Nat.not_lt_of_ge (covered_floor low full) short
  obtain ⟨x,copy,no⟩ := zero_marker bad
  exact ⟨x,repeats f copy,copy,no⟩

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

def orderAt : List (Link n) → Nat → Option (Link n)
  | [],_ => none
  | p::ps,k => match k with
    | 0 => some p
    | j+1 => orderAt ps j

def fixed (ps : List (Link n)) : Policy n := fun past _ => orderAt ps past.length

theorem follow_fixed (g : Graph n) (r : Fin n) (a : Stock n) (ps : List (Link n)) :
    Follows g r (fixed ps) [] a ps := by
  have act (qs : List (Link n)) (b : Stock n) (past : List UInt64)
      (align : ∀ i, orderAt ps (past.length+i)=orderAt qs i) :
      Follows g r (fixed ps) past b qs := by
    induction qs generalizing past b with
    | nil => exact align 0
    | cons q qs ih =>
      refine ⟨align 0,ih _ _ ?_⟩
      intro i
      rw [List.length_cons,Nat.succ_add]
      exact align (i+1)
  exact act _ _ _ (fun i => congrArg (orderAt ps) (Nat.zero_add i))

theorem fixed_solves {ps : List (Link n)} (ok : Covers g r ps) : Solves g r (fixed ps) := by
  intro a b xs ys f h same
  have x := follows_unique f (follow_fixed _ _ a ps)
  have y := follows_unique h (follow_fixed _ _ b ps)
  rw [x,y] at same
  exact cover_recovers ok _ _ same

theorem adaptive_optimum (dist : Distance g r w d) (budget : Nat) :
    (∃ P, Solves g r P ∧ Within g r w P budget) ↔ cost d≤budget := by
  constructor
  · rintro ⟨P,ok,h⟩
    obtain ⟨ps,f,lim⟩ := h (quiet n)
    exact Nat.le_trans (adaptive_floor dist.1 ok f) lim
  intro limit
  obtain ⟨ps,ok,eq,_⟩ := (minimum_cover dist).1
  exact ⟨fixed ps,fixed_solves ok,fun a => ⟨ps,follow_fixed _ _ _ _,eq.symm ▸ limit⟩⟩

theorem no_adaptive_discount (dist : Distance g r w d) (budget : Nat) :
    (∃ P, Solves g r P ∧ Within g r w P budget) ↔
      ∃ ps, Identifies g r ps ∧ paid g w ps≤budget :=
  (adaptive_optimum dist budget).trans (fixed_optimum dist budget).symm

theorem all_paths_cover {P : Policy n} (ok : Solves g r P)
    {ps : List (Link n)} {a : Stock n} (follow : Follows g r P [] a ps) :
    Identifies g r ps :=
  cover_recovers (execution_covers ok follow)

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

def destination (g : Graph n) (x : Fin n) : List (Link n) → Fin n
  | [] => x
  | p::ps => destination g (swap g p x) ps

def travel (g : Graph n) (a : Stock n) : List (Link n) → Stock n
  | [] => a
  | p::ps => travel g (localBoard g p a) ps

theorem travel_label (g : Graph n) (x : Fin n) (a : Stock n) (ps : List (Link n)) :
    travel g a ps (destination g x ps)=a x := by
  induction ps generalizing a x with
  | nil => rfl
  | cons p ps ih =>
    rw [travel,destination,ih,board_actuation]
    unfold pulseField
    rw [flip_twice]

theorem travel_test (g : Graph n) (x r : Fin n) (ps : List (Link n)) :
    (∀ a, travel g a ps r=a x) ↔ destination g x ps=r := by
  constructor
  · intro test
    have tag : ∀ i, ∃ y, destination g y ps=i := by
      clear test
      induction ps with
      | nil => exact fun i => ⟨i,rfl⟩
      | cons p ps ih =>
        intro i
        obtain ⟨y,h⟩ := ih i
        exact ⟨swap g p y,by rw [destination,flip_twice,h]⟩
    obtain ⟨y,hit⟩ := tag r
    have z := travel_label g y (mark x) ps
    rw [hit,test,(mark_iff x x).mpr rfl] at z
    rw [←hit,(mark_iff _ _).mp z.symm]
  intro hit a
  rw [←hit,travel_label]

theorem below_toll (low : Lower g r w d) (x : Fin n) (p : Link n) :
    d x≤bill g w p+d (swap g p x) := by
  obtain ⟨y,h⟩ := edge_limit low p
  rw [Nat.add_comm]
  apply Nat.le_trans (h x)
  apply Nat.add_le_add (Nat.le_refl _)
  by_cases eq : y=x
  · rw [eq,own_charge]
    exact Nat.le_refl _
  rw [other_charge eq]
  exact Nat.zero_le _

theorem trip_floor (low : Lower g r w d) (x : Fin n) (ps : List (Link n))
    (arrive : destination g x ps=r) : d x≤paid g w ps := by
  induction ps generalizing x with
  | nil =>
    change x=r at arrive
    rw [arrive,low.1,paid]
    exact Nat.le_refl _
  | cons p ps ih =>
    exact Nat.le_trans (below_toll low x p) (Nat.add_le_add (Nat.le_refl _) (ih _ arrive))

theorem trip_exists (dist : Distance g r w d) (x : Fin n) :
    ∃ ps, destination g x ps=r ∧ paid g w ps=d x := by
  have build (k : Nat) (i : Fin n) (lt : d i<k) :
      ∃ ps, destination g i ps=r ∧ paid g w ps=d i := by
    induction k generalizing i with
    | zero => exact (Nat.not_lt_zero _ lt).elim
    | succ k ih =>
      by_cases eq : i=r
      · exact ⟨[],eq,by rw [eq,dist.1.1,paid]⟩
      obtain ⟨j,edge,pos,descent⟩ := dist.2 i eq
      obtain ⟨ps,arrive,c⟩ := ih j
        (Nat.lt_of_lt_of_le (cut_strict pos descent) (Nat.le_of_lt_succ lt))
      refine ⟨(i,j)::ps,?_,?_⟩
      · rw [destination,swap_send edge,arrive]
      rw [paid,c,bill_present edge,descent,Nat.add_comm]
  exact build _ x (Nat.lt_succ_self _)

theorem one_source_optimum (dist : Distance g r w d) (x : Fin n) (budget : Nat) :
    (∃ ps, (∀ a, travel g a ps r=a x) ∧ paid g w ps≤budget) ↔ d x≤budget := by
  constructor
  · rintro ⟨ps,hit,lim⟩
    exact Nat.le_trans (trip_floor dist.1 x ps ((travel_test _ _ _ _).mp hit)) lim
  intro lim
  obtain ⟨ps,hit,eq⟩ := trip_exists dist x
  exact ⟨ps,(travel_test _ _ _ _).mpr hit,eq.symm ▸ lim⟩

theorem distance_unique {d' : Label n} (dist : Distance g r w d) (other : Distance g r w d') :
    ∀ x, d x=d' x := by
  intro x
  obtain ⟨ps,hit,c⟩ := trip_exists dist x
  obtain ⟨qs,arrive,b⟩ := trip_exists other x
  exact Nat.le_antisymm (Nat.le_trans (trip_floor dist.1 _ _ arrive) (Nat.le_of_eq b))
    (Nat.le_trans (trip_floor other.1 _ _ hit) (Nat.le_of_eq c))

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

def Settled (g : Graph n) (r : Fin n) (w : Tariff n) (d : Label n)
    (m : Bits n) : List (Link n) → Prop
  | [] => Full m
  | p::ps => potential d m=bill g w p+potential d (advance g r m p) ∧
      Settled g r w d (advance g r m p) ps

theorem settled_iff (low : Lower g r w d) (m : Bits n) (ps : List (Link n)) :
    Settled g r w d m ps ↔
      Full (walked g r m ps) ∧ paid g w ps=potential d m := by
  induction ps generalizing m with
  | nil =>
    exact ⟨fun h => ⟨h,(done_cost _ h).symm⟩,fun h => h.1⟩
  | cons p ps ih =>
    rw [Settled,walked,paid]
    constructor
    · rintro ⟨eq,ok⟩
      obtain ⟨full,e⟩ := (ih _).mp ok
      exact ⟨full,by rw [e,eq]⟩
    rintro ⟨full,costly⟩
    have le := walk_lower low (advance g r m p) ps
    rw [done_cost _ full,Nat.add_zero] at le
    have gap := local_lower low m p
    rw [Nat.add_comm] at gap
    have eq : paid g w ps=potential d (advance g r m p) := by
      apply Nat.le_antisymm _ le
      apply Nat.le_of_not_lt
      intro lt
      have strict := Nat.add_lt_add_left lt (bill g w p)
      rw [costly] at strict
      exact Nat.not_lt_of_ge gap strict
    exact ⟨by rw [←costly,eq],(ih _).mpr ⟨full,eq⟩⟩

theorem cheapest_iff (dist : Distance g r w d) (ps : List (Link n)) :
    (Identifies g r ps ∧ ∀ qs, Identifies g r qs → paid g w ps≤paid g w qs) ↔
      Settled g r w d (eye r) ps := by
  refine Iff.trans ?_ (settled_iff dist.1 (eye r) ps).symm
  rw [initial_cost dist.1.1]
  constructor
  · rintro ⟨ok,best⟩
    have full := (identification_iff _ _ _).mp ok
    obtain ⟨qs,u,c,_⟩ := (minimum_cover dist).1
    have small := best qs (cover_recovers u)
    rw [c] at small
    exact ⟨full,Nat.le_antisymm small (covered_floor dist.1 full)⟩
  rintro ⟨ok,eq⟩
  exact ⟨cover_recovers ok,fun qs idn =>
    Nat.le_trans (Nat.le_of_eq eq) (covered_floor dist.1 ((identification_iff _ _ _).mp idn))⟩

theorem settles_by_descent (dist : Distance g r w d) {ps : List (Link n)}
    (path : Descent g r w d m ps) : Settled g r w d m ps :=
  (settled_iff dist.1 m ps).mpr ⟨descent_complete path,descent_cost dist.1.1 path⟩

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

def oneFee (n : Nat) : Tariff n := fun _ _ => 1

def short (g : Graph n) (r i : Fin n) : Nat :=
  if i=r then 0 else if g i r=true then 1 else 2

def attached (g : Graph n) (r i : Fin n) : Nat := if g i r=true then 1 else 0

def degree (g : Graph n) (r : Fin n) : Nat := cost (attached g r)

theorem short_root (g : Graph n) (r : Fin n) : short g r r=0 := iteTrue rfl _ _

theorem short_one {i : Fin n} (ne : i≠r) (edge : g i r=true) : short g r i=1 := by
  unfold short
  rw [iteFalse ne,iteTrue edge]

theorem short_two {i : Fin n} (ne : i≠r) (none : g i r≠true) : short g r i=2 := by
  unfold short
  rw [iteFalse ne,iteFalse none]

theorem short_toll {i j : Fin n} (r : Fin n) (edge : g i j=true) :
    short g r i≤short g r j+1 := by
  by_cases same : i=r
  · rw [same,short_root]
    exact Nat.zero_le _
  by_cases join : g i r=true
  · rw [short_one same join]
    exact Nat.succ_le_succ (Nat.zero_le _)
  rw [short_two same join]
  have ne : j≠r := fun e => join (e ▸ edge)
  by_cases adj : g j r=true
  · rw [short_one ne adj]
    exact Nat.le_refl _
  rw [short_two ne adj]
  exact by decide

theorem unit_distance (s : Simple g) (ready : ∀ i, Near g i r) :
    Distance g r (oneFee n) (short g r) := by
  refine ⟨⟨short_root _ _,fun i j edge =>
    ⟨short_toll _ edge,short_toll _ ((s.2 j i).trans edge)⟩⟩,?_⟩
  intro i ne
  by_cases adj : g i r=true
  · exact ⟨r,adj,Nat.le_refl _,by rw [short_one ne adj,short_root];rfl⟩
  rcases ready i with eq|e|⟨j,a,b⟩
  · exact (ne eq).elim
  · exact (adj e).elim
  have nr : j≠r := fun e => adj (e ▸ a)
  exact ⟨j,a,Nat.le_refl _,by rw [short_two ne adj,short_one nr b];rfl⟩

theorem short_account (s : Simple g) (r i : Fin n) :
    short g r i+attached g r i+Rotor.gate r i 2=2 := by
  by_cases hit : i=r
  · rw [hit,short_root,own_charge]
    unfold attached
    rw [s.1]
    rfl
  rw [other_charge (Ne.symm hit)]
  unfold attached
  by_cases adj : g i r=true
  · rw [short_one hit adj,iteTrue adj]
  rw [short_two hit adj,iteFalse adj]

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

theorem degree_formula (s : Simple g) (r : Fin n) :
    cost (short g r)+degree g r+2=2*n := by
  have sum : cost (fun i => short g r i + attached g r i)=cost (short g r)+degree g r :=
    total_add (allNodes n) _ _
  rw [←sum,←sum_charge _ r _]
  exact (total_congr (allNodes n) (short_account s r)).trans (constant_cost n 2)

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

def MeterLimit (g : Graph n) (r : Fin n) (P : Policy n) (q : Nat) : Prop :=
  ∀ a, ∃ ps, Follows g r P [] a ps ∧ (readings g r a ps).length≤q

def Measures (g : Graph n) (r : Fin n) (q : Nat) : Prop :=
  ∃ P, Solves g r P ∧ MeterLimit g r P q

theorem unit_spent (g : Graph n) (ps : List (Link n)) :
    paid g (oneFee n) ps≤ps.length := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    have step : bill g (oneFee n) p≤1 := by
      unfold bill
      by_cases ok : g p.1 p.2=true
      · rw [iteTrue ok]
        exact Nat.le_refl _
      rw [iteFalse ok]
      exact Nat.zero_le _
    rw [paid,Nat.add_comm]
    exact Nat.add_le_add ih step

theorem read_bound (dist : Distance g r (oneFee n) d) (q : Nat) :
    Measures g r q ↔ cost d+1≤q := by
  constructor
  · rintro ⟨P,valid,cap⟩
    obtain ⟨ps,f,lim⟩ := cap (quiet n)
    rw [samples_length] at lim
    exact Nat.le_trans (Nat.succ_le_succ (Nat.le_trans (adaptive_floor dist.1 valid f)
      (unit_spent g ps))) lim
  intro enough
  obtain ⟨ps,ok,_,length⟩ := (minimum_cover dist).1
  refine ⟨fixed ps,fixed_solves ok,fun a => ⟨ps,follow_fixed _ _ _ _,?_⟩⟩
  rw [samples_length]
  exact Nat.le_trans (Nat.succ_le_succ length) enough

theorem offset_comparison (a b k : Nat) : a+k≤b+k ↔ a≤b := by
  constructor
  · intro le
    exact Nat.le_of_not_lt (fun lt => Nat.not_lt_of_ge le (Nat.add_lt_add_right lt k))
  intro le
  exact Nat.add_le_add le (Nat.le_refl _)

theorem sample_formula (s : Simple g) (r : Fin n) :
    (cost (short g r)+1)+(degree g r+1)=2*n := by
  have move : ∀ a b : Nat, (a+1)+(b+1)=a+b+2 :=
    fun a b => (interchange a 1 b 1)
  exact (move _ _).trans (degree_formula s r)

theorem unit_recovery_iff (s : Simple g) (ready : ∀ i, Near g i r) (q : Nat) :
    Measures g r q ↔ 2*n≤q+(degree g r+1) := by
  refine (read_bound (unit_distance s ready) q).trans ?_
  rw [←sample_formula s r]
  exact (offset_comparison _ _ _).symm

theorem from_two (s : Simple g) (ready : Ready g 2) (r : Fin n) (q : Nat) :
    Measures g r q ↔ 2*n≤q+(degree g r+1) :=
  unit_recovery_iff s (fun i => (ready_iff s).mp ready i r) q

theorem better_meter (s : Simple g) (ready : Ready g 2) (r t : Fin n) :
    (∀ q, Measures g t q → Measures g r q) ↔ degree g t≤degree g r := by
  constructor
  · intro better
    let q := cost (short g t)+1
    have cap : 2*n≤q+(degree g t+1) := Nat.le_of_eq (sample_formula s t).symm
    have result := (from_two s ready r q).mp (better q ((from_two s ready t q).mpr cap))
    have le : q+(degree g t+1)≤q+(degree g r+1) :=
      Nat.le_trans (Nat.le_of_eq (sample_formula s t)) result
    rw [Nat.add_comm q,Nat.add_comm q] at le
    exact Nat.le_of_succ_le_succ ((offset_comparison _ _ _).mp le)
  intro le q possible
  exact (from_two s ready r q).mpr (Nat.le_trans ((from_two s ready t q).mp possible)
    (Nat.add_le_add (Nat.le_refl _) (Nat.succ_le_succ le)))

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

def cost64 (seen distance : UInt64) : UInt64 :=
  if seen < 1 then distance else 0

def flag64 (atMeter old : UInt64) : UInt64 :=
  if atMeter < 1 then
    if old < 1 then 0 else 1
  else 1

def tight64 (high low weight : UInt64) : UInt64 :=
  if weight < 1 then 0 else
  if high < low then 0 else
  if high - low < weight then 0 else
  if weight < high - low then 0 else 1

def choose64 (fromSeen nextSeen high low weight : UInt64) : UInt64 :=
  if fromSeen < 1 then
    if nextSeen < 1 then 0 else tight64 high low weight
  else 0

def TightAt (high low weight : Nat) : Prop := 0<weight ∧ high=low+weight

theorem cost_read (seen distance : UInt64) :
    (cost64 seen distance).toNat=kept (active seen) distance.toNat := by
  unfold cost64 active
  by_cases lt : seen<1
  · rw [iteTrue lt,iteTrue lt]
    rfl
  rw [iteFalse lt,iteFalse lt]
  rfl

theorem flag_read (s t : UInt64) :
    flag64 s t=bit (active s || active t) := by
  unfold flag64 active
  by_cases first : s<1
  · rw [iteTrue first,iteTrue first]
    by_cases second : t<1
    · rw [iteTrue second,iteTrue second]
      rfl
    rw [iteFalse second,iteFalse second]
    rfl
  rw [iteFalse first,iteFalse first]
  rfl

theorem guarded_subtract (h l : UInt64) (ge : ¬h<l) :
    (h-l).toNat=h.toNat-l.toNat :=
  (Frobenius.Transfer.exact_remainder h l).mpr
    (Nat.le_of_not_lt (fun lt => ge ((Machine.lt_iff h l).mpr lt)))

theorem no_wrap_gap (h l w : UInt64) (ge : ¬h<l) :
    (h-l).toNat=w.toNat ↔ h.toNat=l.toNat+w.toNat := by
  rw [guarded_subtract h l ge]
  have low : l.toNat≤h.toNat :=
    Nat.le_of_not_lt (fun lt => ge ((Machine.lt_iff h l).mpr lt))
  constructor
  · intro eq
    rw [←eq,Nat.add_comm,putBack low]
  intro eq
  rw [eq,Nat.add_comm,subTail]

theorem tight_range (h l w : UInt64) : tight64 h l w=0 ∨ tight64 h l w=1 := by
  unfold tight64
  by_cases a : w<1
  · rw [iteTrue a]
    exact .inl rfl
  rw [iteFalse a]
  by_cases b : h<l
  · rw [iteTrue b]
    exact .inl rfl
  rw [iteFalse b]
  by_cases c : h-l<w
  · rw [iteTrue c]
    exact .inl rfl
  rw [iteFalse c]
  by_cases z : w<h-l
  · rw [iteTrue z]
    exact .inl rfl
  rw [iteFalse z]
  exact .inr rfl

theorem tight_exact (h l w : UInt64) :
    tight64 h l w=1 ↔ TightAt h.toNat l.toNat w.toNat := by
  have cmp : w<1 ↔ w.toNat<1 := Machine.lt_iff w 1
  have a : h-l<w ↔ (h-l).toNat<w.toNat := Machine.lt_iff (h-l) w
  have b : w<h-l ↔ w.toNat<(h-l).toNat := Machine.lt_iff w (h-l)
  have no : (0:UInt64)≠1 := by decide
  unfold tight64
  by_cases lt : w<1
  · rw [iteTrue lt]
    exact ⟨fun e => (no e).elim,fun eq => (Nat.not_lt_of_ge eq.1 (cmp.mp lt)).elim⟩
  rw [iteFalse lt]
  have pos : 0<w.toNat := Nat.le_of_not_lt (fun t => lt (cmp.mpr t))
  by_cases short : h<l
  · rw [iteTrue short]
    refine ⟨fun e => (no e).elim,?_⟩
    intro eq
    have le : l.toNat≤h.toNat := by rw [eq.2];exact Nat.le_add_right _ _
    exact (Nat.not_lt_of_ge le ((Machine.lt_iff h l).mp short)).elim
  rw [iteFalse short]
  have ind := no_wrap_gap h l w short
  by_cases under : h-l<w
  · rw [iteTrue under]
    exact ⟨fun e => (no e).elim,fun eq =>
      (Nat.ne_of_lt (a.mp under) (ind.mpr eq.2)).elim⟩
  rw [iteFalse under]
  by_cases over : w<h-l
  · rw [iteTrue over]
    exact ⟨fun e => (no e).elim,fun eq =>
      (Nat.ne_of_lt (b.mp over) (ind.mpr eq.2).symm).elim⟩
  rw [iteFalse over]
  exact ⟨fun _ => ⟨pos,ind.mp (Nat.le_antisymm (Nat.le_of_not_lt (fun t => over (b.mpr t)))
    (Nat.le_of_not_lt (fun t => under (a.mpr t))))⟩,fun _ => rfl⟩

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

theorem choose_range (a b h l w : UInt64) :
    choose64 a b h l w=0 ∨ choose64 a b h l w=1 := by
  unfold choose64
  by_cases off : a<1
  · rw [iteTrue off]
    by_cases dark : b<1
    · rw [iteTrue dark]
      exact .inl rfl
    rw [iteFalse dark]
    exact tight_range _ _ _
  rw [iteFalse off]
  exact .inl rfl

theorem choose_exact (a b h l w : UInt64) :
    choose64 a b h l w=1 ↔ active a=false ∧ active b=true ∧
      TightAt h.toNat l.toNat w.toNat := by
  have no : (0:UInt64)≠1 := by decide
  unfold choose64 active
  by_cases under : a<1
  · rw [iteTrue under,iteTrue under]
    by_cases off : b<1
    · rw [iteTrue off,iteTrue off]
      exact ⟨fun h => (no h).elim,fun h => Bool.noConfusion h.2.1⟩
    rw [iteFalse off,iteFalse off]
    exact ⟨fun e => ⟨rfl,rfl,(tight_exact _ _ _).mp e⟩,
      fun e => (tight_exact _ _ _).mpr e.2.2⟩
  rw [iteFalse under,iteFalse under]
  exact ⟨fun h => (no h).elim,fun h => Bool.noConfusion h.1⟩

abbrev Fees (n : Nat) := Fin n → Fin n → UInt64

def fees (v : Fees n) : Tariff n := fun i j => (v i j).toNat
def encoded (m : Bits n) : Stock n := fun i => bit (m i)
def known (a : Stock n) : Bits n := fun i => active (a i)

def shiftFlags (g : Graph n) (r : Fin n) (a : Stock n) (p : Link n) (i : Fin n) : UInt64 :=
  flag64 (bit (duplicate i r)) (localBoard g p a i)

def chooseEdge (v : Fees n) (u a : Stock n) (x y : Fin n) :=
  choose64 (a x) (a y) (u x) (u y) (v x y)

theorem flag_update (g : Graph n) (r : Fin n) (a : Stock n) (p : Link n) (i : Fin n) :
    shiftFlags g r a p i=bit (advance g r (known a) p i) := by
  unfold shiftFlags
  rw [flag_read,bit_active,board_actuation]
  unfold advance known pulseField duplicate
  by_cases eq : i=r
  · rw [iteTrue eq,iteTrue eq]
    rfl
  rw [iteFalse eq,iteFalse eq]
  rfl

theorem choose_edge_iff (g : Graph n) (v : Fees n) (u a : Stock n)
    (x y : Fin n) (edge : g x y=true) :
    chooseEdge v u a x y=1 ↔ Rapid g (fees v) (read u) (known a) x y := by
  unfold chooseEdge
  refine Iff.trans (choose_exact _ _ _ _ _) ?_
  exact ⟨fun e => ⟨edge,e⟩,fun e => e.2⟩

theorem choose_payment (g : Graph n) (r : Fin n) (v : Fees n) (u a : Stock n)
    (x y : Fin n) (root : read u r=0) (edge : g x y=true) (go : chooseEdge v u a x y=1) :
    potential (read u) (known a) =
      potential (read u) (advance g r (known a) (x,y)) + (v x y).toNat ∧
    potential (read u) (advance g r (known a) (x,y)) < potential (read u) (known a) := by
  have win := (choose_edge_iff _ _ _ _ _ _ edge).mp go
  exact ⟨rapid_payment root win,rapid_drop root win⟩

theorem closes_gap (g : Graph n) (r : Fin n) (v : Fees n) (u a : Stock n)
    (reach : Descends g r (fees v) (read u)) (seen : active (a r)=true)
    (openSlot : ¬Full (known a)) :
    ∃ x y, g x y=true ∧ chooseEdge v u a x y=1 := by
  cases seen_or_open (known a) with
  | inl full => exact (openSlot full).elim
  | inr witness =>
    obtain ⟨i,off⟩ := witness
    obtain ⟨x,y,win⟩ := rapid_exists reach seen off
    exact ⟨x,y,win.1,(choose_edge_iff _ _ _ _ _ _ win.1).mpr win⟩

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

def finalFlags (g : Graph n) (r : Fin n) (a : Stock n) : List (Link n) → Stock n
  | [] => a
  | p::ps => finalFlags g r (shiftFlags g r a p) ps

def localPlan (g : Graph n) (r : Fin n) (v : Fees n) (u a : Stock n) :
    List (Link n) → Prop
  | [] => Full (known a)
  | p::ps => g p.1 p.2=true ∧ chooseEdge v u a p.1 p.2=1 ∧
      localPlan g r v u (shiftFlags g r a p) ps

def readCharge (u a : Stock n) (i : Fin n) : Nat := (cost64 (a i) (u i)).toNat

theorem encoded_bit (m : Bits n) : ∀ i, known (encoded m) i=m i := fun i => bit_active (m i)

theorem fee_total {a : Stock n} (u : Stock n) (present : ∀ i, known a i=m i) :
    cost (readCharge u a)=potential (read u) m := by
  apply total_congr
  intro i
  rw [readCharge,cost_read,charge,←present]
  rfl

theorem consistent {a : Stock n} (present : ∀ i, known a i=m i)
    (g : Graph n) (r : Fin n) (p : Link n) :
    ∀ i, known (shiftFlags g r a p) i=advance g r m p i := by
  intro i
  rw [known,flag_update,bit_active]
  unfold advance
  rw [present]

theorem flags_correct (g : Graph n) (r : Fin n) {a : Stock n}
    (present : ∀ i, known a i=m i) (ps : List (Link n)) :
    ∀ i, known (finalFlags g r a ps) i=walked g r m ps i := by
  induction ps generalizing a m with
  | nil => exact present
  | cons p ps ih => exact ih (consistent present g r p)

theorem same_full {a : Stock n} (present : ∀ i, known a i=m i) :
    Full (known a) ↔ Full m :=
  ⟨fun h i => (present i).symm.trans (h i),fun h i => (present i).trans (h i)⟩

theorem register_criterion (g : Graph n) (r : Fin n) (ps : List (Link n)) :
    Full (known (finalFlags g r (encoded (eye r)) ps)) ↔ Identifies g r ps :=
  (same_full (flags_correct g r (encoded_bit (eye r)) ps)).trans (identification_iff _ _ _).symm

theorem plan_iff (g : Graph n) (r : Fin n) (v : Fees n) (u : Stock n)
    {a : Stock n} (present : ∀ i, known a i=m i) (ps : List (Link n)) :
    localPlan g r v u a ps ↔ Descent g r (fees v) (read u) m ps := by
  induction ps generalizing a m with
  | nil => exact same_full present
  | cons p ps ih =>
    rw [localPlan,Descent]
    have tail := ih (consistent present g r p)
    constructor
    · rintro ⟨e,go,rest⟩
      have use := (choose_edge_iff _ _ _ _ _ _ e).mp go
      unfold Rapid at use
      rw [present,present] at use
      exact ⟨use,tail.mp rest⟩
    rintro ⟨act,rest⟩
    have e := act.1
    unfold Rapid at act
    rw [←present,←present] at act
    exact ⟨e,(choose_edge_iff _ _ _ _ _ _ e).mpr act,tail.mpr rest⟩

theorem trial_complete (g : Graph n) (r : Fin n) (v : Fees n) (u : Stock n)
    (dist : Distance g r (fees v) (read u)) :
    (∃ ps, localPlan g r v u (encoded (eye r)) ps) ∧
    ∀ ps, localPlan g r v u (encoded (eye r)) ps →
      Identifies g r ps ∧ paid g (fees v) ps=cost (read u) ∧
      ∀ P a qs, Solves g r P → Follows g r P [] a qs → paid g (fees v) ps≤paid g (fees v) qs := by
  obtain ⟨route,good⟩ := descent_exists dist.1.1 dist.2 (at_eye r)
  refine ⟨⟨route,(plan_iff _ _ _ _ (encoded_bit _) _).mpr good⟩,?_⟩
  intro ps ok
  have route := (plan_iff _ _ _ _ (encoded_bit _) _).mp ok
  have bill := (descent_cost dist.1.1 route).trans (initial_cost dist.1.1)
  exact ⟨cover_recovers (descent_complete route),bill,
    fun _ _ _ sol follow => Nat.le_trans (Nat.le_of_eq bill) (adaptive_floor dist.1 sol follow)⟩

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

def combined (w v : Tariff n) : Tariff n := fun i j => w i j+v i j

theorem bill_both (g : Graph n) (w v : Tariff n) (p : Link n) :
    bill g (combined w v) p=bill g w p+bill g v p := by
  unfold bill
  by_cases on : g p.1 p.2=true
  · rw [iteTrue on,iteTrue on,iteTrue on]
    rfl
  rw [iteFalse on,iteFalse on,iteFalse on]

theorem paid_both (g : Graph n) (w v : Tariff n) (ps : List (Link n)) :
    paid g (combined w v) ps=paid g w ps+paid g v ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [paid,paid,paid,bill_both,ih]
    exact interchange _ _ _ _

theorem mixed_floor (low : Lower g r (combined w (oneFee n)) d) {ps : List (Link n)}
    (ok : Identifies g r ps) : cost d≤paid g w ps+ps.length := by
  have e := covered_floor low ((identification_iff _ _ _).mp ok)
  rw [paid_both] at e
  exact Nat.le_trans e (Nat.add_le_add (Nat.le_refl _) (unit_spent _ _))

theorem mixed_adaptive (low : Lower g r (combined w (oneFee n)) d) {P : Policy n}
    (ok : Solves g r P) (a : Stock n) (ps : List (Link n)) (f : Follows g r P [] a ps) :
    cost d≤paid g w ps+ps.length :=
  mixed_floor low (all_paths_cover ok f)

theorem sum_feasible {v : Tariff n} {u : Label n}
    (a : Lower g r w d) (b : Lower g r v u) :
    Lower g r (combined w v) (fun i => d i+u i) := by
  refine ⟨by change d r+u r=0;rw [a.1,b.1],?_⟩
  intro i j e
  have p := a.2 i j e
  have q := b.2 i j e
  exact ⟨Nat.le_trans (Nat.add_le_add p.1 q.1) (Nat.le_of_eq (interchange _ _ _ _)),
    Nat.le_trans (Nat.add_le_add p.2 q.2) (Nat.le_of_eq (interchange _ _ _ _))⟩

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

local instance (priority := high) fivePorts : NeZero 5 :=
  ⟨fun h => Nat.noConfusion h⟩

def pentagon : Graph 5 := fun i j =>
  if i.val+1=j.val ∨ j.val+1=i.val ∨ i.val=0 ∧ j.val=4 ∨ i.val=4 ∧ j.val=0
  then true else false

def tolls : Tariff 5 := fun i j =>
  if i.val=3 ∧ j.val=4 ∨ i.val=4 ∧ j.val=3 then 3 else 1

def priceToZero : Label 5 := fun i => if i.val=4 then 1 else i.val

def pairToZero : Label 5 := fun i => priceToZero i+priceToZero i

def billPlan : List (Link 5) := [(1,0),(2,1),(1,0),(3,2),(2,1),(1,0),(4,0)]

def timePlan : List (Link 5) := [(1,0),(2,1),(1,0),(4,0),(3,4),(4,0)]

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

theorem plain_five : Simple pentagon := by
  constructor
  · apply for_five <;> decide
  apply for_five <;> apply for_five <;> decide

theorem avoids_triangle : Free pentagon := by
  unfold Free
  apply for_five <;> apply for_five <;> apply for_five <;> decide

theorem ring_ready : Ready pentagon 2 := by
  apply (ready_iff plain_five).mpr
  apply for_five <;> apply for_five
  all_goals first
    | exact .inl rfl
    | exact .inr (.inl rfl)
    | exact .inr (.inr ⟨0,rfl,rfl⟩)
    | exact .inr (.inr ⟨1,rfl,rfl⟩)
    | exact .inr (.inr ⟨2,rfl,rfl⟩)
    | exact .inr (.inr ⟨3,rfl,rfl⟩)
    | exact .inr (.inr ⟨4,rfl,rfl⟩)

theorem floor_five : Lower pentagon 0 tolls priceToZero := by
  refine ⟨rfl,?_⟩
  apply for_five <;> apply for_five <;> decide

theorem floor_mix : Lower pentagon 0 (combined tolls (oneFee 5)) pairToZero := by
  refine ⟨rfl,?_⟩
  apply for_five <;> apply for_five <;> decide

theorem pentagon_distance : Distance pentagon 0 tolls priceToZero := by
  refine ⟨floor_five,?_⟩
  unfold Descends
  apply for_five
  · intro h
    exact (h rfl).elim
  · exact fun _ => ⟨0,rfl,by decide,rfl⟩
  · exact fun _ => ⟨1,rfl,by decide,rfl⟩
  · exact fun _ => ⟨2,rfl,by decide,rfl⟩
  exact fun _ => ⟨0,rfl,by decide,rfl⟩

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

local instance (priority := high) fiveMeters : NeZero 5 :=
  ⟨fun h => Nat.noConfusion h⟩

variable {n : Nat} {g : Graph n} {r : Fin n} {w : Tariff n}

def Budgeted (g : Graph n) (r : Fin n) (w : Tariff n) (b t : Nat) : Prop :=
  ∃ P, Solves g r P ∧ ∀ a, ∃ ps, Follows g r P [] a ps ∧ paid g w ps≤b ∧ ps.length≤t

theorem fixed_pair {ps : List (Link n)} {b t : Nat} (ok : Identifies g r ps)
    (cash : paid g w ps≤b) (ticks : ps.length≤t) : Budgeted g r w b t :=
  ⟨fixed ps,fixed_solves ((identification_iff _ _ _).mp ok),
    fun _ => ⟨ps,follow_fixed _ _ _ _,cash,ticks⟩⟩

theorem cheap_witness :
    Identifies pentagon 0 billPlan ∧ paid pentagon tolls billPlan=7 ∧ billPlan.length=7 := by
  refine ⟨cover_recovers ?_,rfl,rfl⟩
  unfold Covers Full
  apply for_five <;> rfl

theorem fast_witness :
    Identifies pentagon 0 timePlan ∧ paid pentagon tolls timePlan=8 ∧ timePlan.length=6 := by
  refine ⟨cover_recovers ?_,rfl,rfl⟩
  unfold Covers Full
  apply for_five <;> rfl

theorem label_traces :
    let a : Stock 5 := fun i => UInt64.ofNat i.val
    readings pentagon 0 a billPlan=[0,1,1,2,2,2,3,4] ∧
    readings pentagon 0 a timePlan=[0,1,1,2,4,4,3] := ⟨rfl,rfl⟩

theorem every_five {P : Policy 5} {a : Stock 5} {ps : List (Link 5)}
    (ok : Solves pentagon 0 P) (f : Follows pentagon 0 P [] a ps) :
    7≤paid pentagon tolls ps ∧ 6≤ps.length ∧ 14≤paid pentagon tolls ps+ps.length := by
  have step := unit_distance (r:=(0:Fin 5)) plain_five (fun i => (ready_iff plain_five).mp ring_ready i 0)
  exact ⟨adaptive_floor floor_five ok f,
    Nat.le_trans (adaptive_floor step.1 ok f) (unit_spent pentagon ps),mixed_adaptive floor_mix ok a ps f⟩

theorem tradeoff_five (budget ticks : Nat) :
    Budgeted pentagon 0 tolls budget ticks ↔
      (7≤budget ∧ 7≤ticks) ∨ (8≤budget ∧ 6≤ticks) := by
  constructor
  · rintro ⟨P,valid,within⟩
    obtain ⟨ps,f,c,t⟩ := within (quiet 5)
    obtain ⟨floor,duration,both⟩ := every_five valid f
    cases Nat.lt_or_ge ticks 7 with
    | inr long => exact Or.inl ⟨Nat.le_trans floor c,long⟩
    | inl short =>
      refine Or.inr ⟨Nat.le_of_not_lt ?_,Nat.le_trans duration t⟩
      intro low
      have too := Nat.add_le_add (Nat.le_of_lt_succ low) (Nat.le_of_lt_succ short)
      exact (by decide : ¬14≤7+6) (Nat.le_trans both (Nat.le_trans (Nat.add_le_add c t) too))
  rintro (cheap|fast)
  · exact fixed_pair cheap_witness.1 cheap.1 cheap.2
  exact fixed_pair fast_witness.1 fast.1 fast.2

theorem separate_optima : Budgeted pentagon 0 tolls 7 7 ∧ Budgeted pentagon 0 tolls 8 6 ∧
    ¬Budgeted pentagon 0 tolls 7 6 :=
  ⟨(tradeoff_five _ _).mpr (by decide),(tradeoff_five _ _).mpr (by decide),
    fun h => (by decide : ¬((7≤7 ∧ 7≤6) ∨ (8≤7 ∧ 6≤6))) ((tradeoff_five _ _).mp h)⟩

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

theorem same_region {side : Bits n} (closed : Closed g side) (x : Fin n) (ps : List (Link n)) :
    side (destination g x ps)=side x := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih => exact (ih _).trans (same_side closed _ _)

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

namespace SingleMeter
open HeatRing WordRecoveryBasis Rotor TriangleFreeExtension TwinLink
section

local instance (priority := high) twoMeters : NeZero 2 :=
  ⟨fun h => Nat.noConfusion h⟩

theorem addition_misleads :
    let q : UInt64 := 18446744073709551615
    q+1=0 ∧ q.toNat+(1:Nat)=18446744073709551616 ∧
    ¬TightAt 0 q.toNat 1 ∧ tight64 0 q 1=0 ∧ choose64 0 1 0 q 1=0 :=
  ⟨rfl,rfl,fun h => (by decide : (0:Nat)≠18446744073709551616) h.2,rfl,rfl⟩

local instance (priority := high) fiveSamplePorts : NeZero 5 :=
  ⟨fun h => Nat.noConfusion h⟩

theorem duplicate_values :
    let a : Stock 5 := fun _ => 9
    readings pentagon 0 a [(1,0)]=readings pentagon 0 a [(4,0)] ∧
    destination pentagon 1 [(1,0)]=0 ∧ destination pentagon 1 [(4,0)]=1 := by
  exact ⟨rfl,rfl,rfl⟩

def oneWire : Graph 2 := fun i j => if i=j then false else true

def zeroFee (n : Nat) : Tariff n := fun _ _ => 0

def flat (n : Nat) : Label n := fun _ => 0

theorem zero_limit :
    Lower oneWire 0 (zeroFee 2) (flat 2) ∧
    ¬Descends oneWire 0 (zeroFee 2) (flat 2) ∧
    cost (flat 2)=0 ∧ ¬Identifies oneWire 0 [] ∧
    Identifies oneWire 0 [(1,0)] ∧ paid oneWire (zeroFee 2) [(1,0)]=0 := by
  refine ⟨⟨rfl,fun _ _ _ => ⟨Nat.le_refl _,Nat.le_refl _⟩⟩,?_,rfl,?_,?_,rfl⟩
  · intro step
    obtain ⟨_,_,pos,_⟩ := step 1 (fun e => (by decide : (1:Nat)≠0) (congrArg Fin.val e))
    exact Nat.not_lt_zero _ pos
  · intro idn
    have e := idn (quiet 2) (mark 1) rfl 1
    exact (by decide : (0:UInt64)≠1) e
  apply cover_recovers
  intro i
  obtain ⟨x,h⟩ := i
  cases x with
  | zero => rfl
  | succ x =>
    cases x with
    | zero => rfl
    | succ x => exact (Nat.not_lt_zero x (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))).elim

theorem no_bill_when_cut (budget ticks : Nat) :
    ¬Budgeted (isolated 2) 0 (oneFee 2) budget ticks := by
  have sides : Closed (isolated 2) (eye 0) := fun _ _ e => Bool.noConfusion e
  have ne : eye (0:Fin 2) 1≠eye (0:Fin 2) 0 := by decide
  exact disconnected sides ne _ _ _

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

theorem all_orders (g : Graph n) (r : Fin n) (u : Nat → Link n)
    (a flags : Stock n) (t : Nat) (i : Fin n) :
    total (read (board g u a t)) (allNodes n)=total (read a) (allNodes n) ∧
    read (board g u a t) i=network g u (read a) t i ∧
    replay g u t (board g u a t) i=a i ∧
    shiftFlags g r flags (u t) i=bit (advance g r (known flags) (u t) i) ∧
    (cost64 (flags i) (a i)).toNat=charge (read a) (known flags) i := by
  have stable := motion_law g u a t
  exact ⟨stable.1,machine_physics g u a t i,restore_board g u a t i,flag_update _ _ _ _ _,cost_read _ _⟩

theorem all_minima (dist : Distance g r w d) :
    (∀ x b, (∃ ps, (∀ a, travel g a ps r=a x) ∧ paid g w ps≤b) ↔ d x≤b) ∧
    (∀ b, (∃ ps, Identifies g r ps ∧ paid g w ps≤b) ↔ cost d≤b) ∧
    (∀ b, (∃ P, Solves g r P ∧ Within g r w P b) ↔ cost d≤b) ∧
    (∀ P a ps, Solves g r P → Follows g r P [] a ps → cost d≤paid g w ps) ∧
    (∀ ps, (Identifies g r ps ∧ ∀ qs, Identifies g r qs → paid g w ps≤paid g w qs) ↔
      Settled g r w d (eye r) ps) :=
  ⟨one_source_optimum dist,fixed_optimum dist,adaptive_optimum dist,
    fun _ _ _ => adaptive_floor dist.1,cheapest_iff dist⟩

theorem sweep_certificate (g : Graph n) (r : Fin n) (v : Fees n) (u : Stock n)
    (dist : Distance g r (fees v) (read u)) :
    Motion g ∧
    (∀ ps, Full (known (finalFlags g r (encoded (eye r)) ps)) ↔ Identifies g r ps) ∧
    (∀ x b, (∃ ps, (∀ a, travel g a ps r=a x) ∧ paid g (fees v) ps≤b) ↔ read u x≤b) ∧
    (∀ b, (∃ P, Solves g r P ∧ Within g r (fees v) P b) ↔
      cost (readCharge u (encoded (eye r)))≤b) ∧
    (∃ ps, localPlan g r v u (encoded (eye r)) ps) ∧
    (∀ ps, localPlan g r v u (encoded (eye r)) ps →
      Identifies g r ps ∧ paid g (fees v) ps=cost (read u) ∧
      ∀ P a qs, Solves g r P → Follows g r P [] a qs → paid g (fees v) ps≤paid g (fees v) qs) ∧
    (∀ P ps, Follows g r P [] (quiet n) ps → paid g (fees v) ps<cost (read u) →
      ∃ x, Follows g r P [] (mark x) ps ∧
        readings g r (quiet n) ps=readings g r (mark x) ps ∧ quiet n x≠mark x x) := by
  obtain ⟨plan,best⟩ := trial_complete _ _ _ _ dist
  refine ⟨motion_law g,register_criterion g r,(all_minima dist).1,?_,plan,best,
    fun _ _ => cheap_zero dist.1⟩
  intro b
  rw [fee_total _ (encoded_bit _),initial_cost dist.1.1]
  exact adaptive_optimum dist b

theorem exchanged_network (s : Simple g) (f : Free g) :
    ∃ h, Simple h ∧ Free h ∧ Extends g h ∧ (∀ x y, Near h x y) ∧
      (∀ r q, Measures h r q ↔ 2*n≤q+(degree h r+1)) ∧
      ∀ r t, (∀ q, Measures h t q → Measures h r q) ↔ degree h t≤degree h r := by
  obtain ⟨h,plain,safe,more,ready⟩ := distributed_statement g s f
  exact ⟨h,plain,safe,more,(ready_iff plain).mp ready,from_two plain ready,better_meter plain ready⟩

end
end SingleMeter
