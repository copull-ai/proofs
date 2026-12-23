/- Copyright (c) 2026 Natsuki Yamaguchi. Licensed under CC BY-NC 4.0 (https://creativecommons.org/licenses/by-nc/4.0/). No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. -/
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

namespace TriangleFreeExtension

theorem certified_insert {n} {g : Graph n} {a b : Fin n} (s : Simple g) (f : Free g)
    (far : ¬Near g a b) :
    Simple (insertEdge g a b) ∧ Free (insertEdge g a b) ∧ Extends g (insertEdge g a b) ∧
    Near (insertEdge g a b) a b := insert_ok s f far

theorem certified_lift {n} {g h : Graph n} (ex : Extends g h) {x y}
    (ne : Near g x y) : Near h x y := lift_near ex ne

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

def fits (source sink request : R) : R :=
  if Scale.lt (dose Scale.unit source sink) request then Tally.zero else Scale.unit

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

theorem local_conserved (e s d : Nat) : level e s d + level e d s=s+d := by
  rw [after_local,after_local]
  by_cases h : e<1
  · rw [iteTrue h,iteTrue h]
  rw [iteFalse h,iteFalse h,Nat.add_comm]

theorem local_does_not_grow (e s d cap : Nat) (hs : s≤cap) (hd : d≤cap) :
    level e s d≤cap := by
  rw [after_local]
  by_cases h : e<1
  · rw [iteTrue h];exact hs
  rw [iteFalse h];exact hd

theorem local_inverse (e s d : Nat) :
    level e (level e s d) (level e d s)=s := by
  rw [after_local,after_local,after_local]
  by_cases h : e<1
  · rw [iteTrue h,iteTrue h]
  rw [iteFalse h,iteFalse h]

theorem accepted_iff (s d q : Nat) : fits s d q=1 ↔ Law s d s q := by
  change (if dose 1 s d < q then 0 else 1) = 1 ↔ _
  refine Iff.trans ?_ (maximum_dose s d q).symm
  by_cases lt : dose 1 s d < q
  · rw [iteTrue lt]
    exact ⟨fun h => (Nat.noConfusion h),fun h => (Nat.not_le_of_lt lt h).elim⟩
  rw [iteFalse lt]
  exact ⟨fun _ => Nat.le_of_not_lt lt,fun _ => rfl⟩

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

theorem fits_read (s d q : W) :
    Machine.toNat (fits s d q)=fits (Machine.toNat s) (Machine.toNat d) (Machine.toNat q) := by
  change Machine.toNat (if Machine.lt (dose Machine.one s d) q then Machine.zero else Machine.one)
    = if dose 1 (Machine.toNat s) (Machine.toNat d) < Machine.toNat q then 0 else 1
  apply selected _ _ _ _ _ rfl (fun _ => Machine.toNat_zero) (fun _ => Machine.toNat_one)
  rw [dose_read,Machine.toNat_one]

theorem fits_iff (s d q : W) :
    Machine.toNat (fits s d q)=1 ↔
      Exact s d q ∧ Machine.toNat (move s d q).2 ≤ high (Machine.toNat d) (Machine.toNat s) := by
  rw [fits_read]
  exact (accepted_iff _ _ _).trans (proposal_iff s d q)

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

theorem word_inverse (e s d : W) : level e (level e s d) (level e d s)=s := by
  apply Machine.toNat_inj
  rw [level_read,level_read,level_read,local_inverse]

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

def fits64 (source sink request : UInt64) : UInt64 :=
  if dose64 1 source sink < request then 0 else 1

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

theorem bit_recognized (b : Bool) : bit b=1 ↔ b=true := by
  cases b
  · exact ⟨fun h => ((by decide : (0:UInt64)≠1) h).elim,fun h => by cases h⟩
  exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem active_iff (x : UInt64) : active x=true ↔ 0<x.toNat := by
  have cmp : x<1 ↔ x.toNat<1 := Machine.lt_iff x 1
  unfold active
  by_cases lt : x<1
  · rw [iteTrue lt]
    exact ⟨(fun h => by cases h),fun h => (Nat.not_lt_of_ge h (cmp.mp lt)).elim⟩
  rw [iteFalse lt]
  exact ⟨fun _ => Nat.le_of_not_lt (fun h => lt (cmp.mpr h)),fun _ => rfl⟩

theorem trail_exact (p a b : UInt64) :
    trail64 p a b=bit (active p || (active a && active b)) := by
  unfold trail64 active
  by_cases hp : p<1
  · rw [iteTrue hp,iteTrue hp]
    by_cases ha : a<1
    · rw [iteTrue ha,iteTrue ha]
      rfl
    rw [iteFalse ha,iteFalse ha]
    by_cases hb : b<1
    · rw [iteTrue hb,iteTrue hb]
      rfl
    rw [iteFalse hb,iteFalse hb]
    rfl
  rw [iteFalse hp,iteFalse hp]
  rfl

theorem insert_exact (s a b : UInt64) :
    insert64 s a b=bit (!(active s || active a || active b)) := by
  unfold insert64 active
  by_cases hs : s<1
  · rw [iteTrue hs,iteTrue hs]
    by_cases ha : a<1
    · rw [iteTrue ha,iteTrue ha]
      by_cases hb : b<1
      · rw [iteTrue hb,iteTrue hb]
        rfl
      rw [iteFalse hb,iteFalse hb]
      rfl
    rw [iteFalse ha,iteFalse ha]
    rfl
  rw [iteFalse hs,iteFalse hs]
  rfl

theorem meter_delta (e s d : UInt64) :
    (dose64 e s d).toNat=if e.toNat<1 then 0 else s.toNat-d.toNat :=
  (dose_read e s d).trans (dose_value _ _ _)

theorem meter_next (e s d : UInt64) :
    (level64 e s d).toNat=if e.toNat<1 then s.toNat else d.toNat :=
  (level_read e s d).trans (after_local _ _ _)

theorem meter_fits (s d q : UInt64) :
    (fits64 s d q).toNat=1 ↔ Law s.toNat d.toNat s.toNat q.toNat :=
  (fits_iff s d q).trans (proposal_iff s d q).symm

theorem raw_port (e s d q : UInt64) :
    let p := dose64 e s d
    Law s.toNat d.toNat s.toNat p.toNat ∧ Exact s d p ∧
    (s-p).toNat=s.toNat-p.toNat ∧ (s-p).toNat+(dose64 e d s).toNat<18446744073709551616 ∧
    (level64 e s d).toNat=level e.toNat s.toNat d.toNat ∧
    level64 e (level64 e s d) (level64 e d s)=s ∧
    ((fits64 s d q).toNat=1 ↔ Exact s d q ∧ (d+q).toNat≤high d.toNat s.toNat) :=
  ⟨dose_law e s d,(dose_exact e s d).1,(intermediate_safe e s d).1,(intermediate_safe e s d).2,
    level_read e s d,word_inverse e s d,fits_iff s d q⟩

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

theorem board_reads (g : Graph n) (p : Link n) (a : Fin n → UInt64) (i : Fin n) :
    read (localBoard g p a) i=localField g p (read a) i :=
  level_read (bit (g p.1 p.2)) (a i) (a (partner p i))

theorem board_still (g : Graph n) (p : Link n) (a : Fin n → UInt64)
    {i : Fin n} (l : i≠p.1) (r : i≠p.2) : localBoard g p a i=a i := by
  rw [board_actuation]
  unfold pulseField swap
  rw [partner_other _ _ l r]
  by_cases on : g p.1 p.2=true
  · rw [iteTrue on]
  rw [iteFalse on]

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

theorem identified {a b : Fin n → UInt64} (t : Nat)
    (same : ∀ i, board g u a t i=board g u b t i) (j : Fin n) : a j=b j := by
  have h := same (place g u j t)
  rw [trace_board,trace_board,restore_origin] at h
  exact h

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

theorem bounds_preserved (a : Fin n → Nat) (t : Nat) (lo hi : Nat)
    (bounds : ∀ i, lo≤a i ∧ a i≤hi) (j : Fin n) :
    lo≤network g u a t j ∧ network g u a t j≤hi := by
  rw [trace_network];exact bounds _

theorem bounds_machine (a : Fin n → UInt64) (t : Nat) (lo hi : Nat)
    (bounds : ∀ i, lo≤read a i ∧ read a i≤hi) (j : Fin n) :
    lo≤read (board g u a t) j ∧ read (board g u a t) j≤hi := by
  rw [machine_physics];exact bounds_preserved g u _ _ _ _ bounds _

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

def Transfers (g : Graph n) (x y : Fin n) (t : Nat) : Prop :=
  ∃ u, ∀ a : Fin n → Nat, network g u a t y=a x

def Arrives (g : Graph n) (x y : Fin n) (t : Nat) : Prop :=
  ∃ u, place g u x t=y

def mark (x i : Fin n) : UInt64 := if i=x then 1 else 0

def testStock (x i : Fin n) : Nat := if i=x then 1 else 0

theorem mark_iff (x i : Fin n) : mark x i=1 ↔ i=x := by
  unfold mark
  by_cases same : i=x
  · rw [iteTrue same]
    exact ⟨fun _ => same,fun _ => rfl⟩
  rw [iteFalse same]
  exact ⟨fun h => ((by decide : (0:UInt64)≠1) h).elim,fun h => (same h).elim⟩

theorem stock_iff (x i : Fin n) : testStock x i=1 ↔ i=x := by
  unfold testStock
  by_cases same : i=x
  · rw [iteTrue same]
    exact ⟨fun _ => same,fun _ => rfl⟩
  rw [iteFalse same]
  exact ⟨fun h => (Nat.noConfusion h),fun h => (same h).elim⟩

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

theorem volume_iff (u : Nat → Link n) (t : Nat) (x y : Fin n) :
    (∀ a : Fin n → Nat, network g u a t y=a x) ↔ place g u x t=y := by
  constructor
  · intro all
    have e := all (testStock x)
    rw [trace_network,(stock_iff x x).mpr rfl] at e
    exact (where_iff u t x y).mpr ((stock_iff x _).mp e)
  intro k a
  rw [trace_network,(where_iff u t x y).mp k]

theorem sends_iff (g : Graph n) (x y : Fin n) (t : Nat) :
    Sends g x y t ↔ Arrives g x y t :=
  ⟨fun ⟨u,h⟩ => ⟨u,(carries_exactly u t x y).mp h⟩,
    fun ⟨u,h⟩ => ⟨u,(carries_exactly u t x y).mpr h⟩⟩

theorem sends_transfer (g : Graph n) (x y : Fin n) (t : Nat) :
    Sends g x y t ↔ Transfers g x y t := by
  refine Iff.trans (sends_iff g x y t) ?_
  exact ⟨fun ⟨u,h⟩ => ⟨u,(volume_iff u t x y).mpr h⟩,
    fun ⟨u,h⟩ => ⟨u,(volume_iff u t x y).mp h⟩⟩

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

theorem can_step (g : Graph n) (x y : Fin n) (t : Nat) (h : Sends g x y t) :
    Sends g x y (t+1) := by
  obtain ⟨u,first⟩ := (sends_iff _ _ _ _).mp h
  refine (sends_iff _ _ _ _).mpr ⟨patch u t (y,y),?_⟩
  rw [add_pulse,swap_wait,first]

theorem monotone_time {a b : Nat} (le : a≤b) (x y : Fin n)
    (h : Sends g x y a) : Sends g x y b := by
  induction le with
  | refl => exact h
  | step _ ih => exact can_step _ _ _ _ ih

theorem deadline (g : Graph n) (x y : Fin n) (t : Nat) :
    (∃ i : Nat, i≤t ∧ Sends g x y i) ↔ Sends g x y t :=
  ⟨fun ⟨_,lt,h⟩ => monotone_time lt x y h,fun h => ⟨t,Nat.le_refl _,h⟩⟩

theorem two_deadline (s : Simple g) (x y : Fin n) :
    (∃ i : Nat, i≤2 ∧ Sends g x y i) ↔ Near g x y :=
  (deadline _ _ _ _).trans (two_steps s x y)

theorem one_short (s : Simple g) (f : Free g) (large : 3≤n) :
    ∃ x y, ¬Sends g x y 1 := by
  let i : Fin n := ⟨0,Nat.le_trans (by decide : 1≤3) large⟩
  let j : Fin n := ⟨1,Nat.le_trans (by decide : 2≤3) large⟩
  let k : Fin n := ⟨2,large⟩
  have ij : i≠j := fun e => (by decide : (0:Nat)≠1) (congrArg Fin.val e)
  have jk : j≠k := fun e => (by decide : (1:Nat)≠2) (congrArg Fin.val e)
  have ki : k≠i := fun e => (by decide : (2:Nat)≠0) (congrArg Fin.val e)
  have separate (x y : Fin n) (ne : x≠y) (no : g x y≠true) : ¬ Sends g x y 1 :=
    fun h => ((one_step s x y).mp h).elim ne no
  by_cases a : g i j=true
  · by_cases b : g j k=true
    · exact ⟨k,i,separate k i ki (f i j k a b)⟩
    exact ⟨j,k,separate j k jk b⟩
  exact ⟨i,j,separate i j ij a⟩

def Ready (g : Graph n) (t : Nat) : Prop := ∀ x y, Sends g x y t

theorem best_iff (s : Simple g) (f : Free g) (large : 3≤n)
    (complete : ∀ x y, Near g x y) (t : Nat) :
    Ready g t ↔ 2≤t := by
  constructor
  · intro ready
    apply Nat.le_of_not_lt
    intro small
    obtain ⟨x,y,no⟩ := one_short s f large
    exact no (monotone_time (Nat.le_of_lt_succ small) x y (ready x y))
  intro long x y
  exact monotone_time long x y ((two_steps s x y).mpr (complete x y))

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

theorem trial_bit (p a b : Bool) :
    (p || (a && b))=true ↔ p=true ∨ (a=true ∧ b=true) := by
  cases p <;> cases a <;> cases b <;> decide

theorem guard_bit (p a b : Bool) :
    (!(p || a || b))=true ↔ ¬ (p=true ∨ a=true ∨ b=true) := by
  cases p <;> cases a <;> cases b <;> decide

theorem via_witness (g : Graph n) (x y : Fin n) (xs : List (Fin n)) :
    active (viaList g x y xs)=true ↔ ∃ z, z∈xs ∧ g x z=true ∧ g z y=true := by
  induction xs with
  | nil =>
    constructor
    · intro h
      exact ((by decide : active 0≠true) h).elim
    rintro ⟨_,h,_⟩
    cases h
  | cons a xs ih =>
    rw [viaList,trail_exact,bit_active,bit_active,bit_active]
    refine Iff.trans (trial_bit _ _ _) ?_
    constructor
    · rintro (found|now)
      · obtain ⟨z,h,b⟩ := ih.mp found
        exact ⟨z,.tail _ h,b⟩
      exact ⟨a,.head _,now⟩
    rintro ⟨z,h,b⟩
    cases h with
    | head => exact Or.inr b
    | tail _ mem => exact Or.inl (ih.mpr ⟨z,mem,b⟩)

theorem via_true (g : Graph n) (x y : Fin n) :
    active (viaList g x y (allNodes n))=true ↔ ∃ z, g x z=true ∧ g z y=true := by
  refine Iff.trans (via_witness _ _ _ _) ?_
  exact ⟨fun ⟨z,_,e⟩ => ⟨z,e⟩,fun ⟨z,e⟩ => ⟨z,node_appears z,e⟩⟩

theorem proposal_necessary (g : Graph n) (x y : Fin n) :
    proposal g x y=1 ↔ ¬Near g x y := by
  unfold proposal
  rw [insert_exact,bit_active,bit_active]
  refine Iff.trans ((bit_recognized _).trans (guard_bit _ _ _)) ?_
  constructor
  · intro no h
    rcases h with eq|a|b
    · exact no (Or.inl ((same_vertex _ _).mpr eq))
    · exact no (Or.inr (Or.inl a))
    exact no (Or.inr (Or.inr ((via_true _ _ _).mpr b)))
  intro no h
  rcases h with eq|a|b
  · exact no (Or.inl ((same_vertex _ _).mp eq))
  · exact no (Or.inr (Or.inl a))
  exact no (Or.inr (Or.inr ((via_true _ _ _).mp b)))

theorem proposal_signal (s : Simple g) (x y : Fin n) :
    proposal g x y=1 ↔ ¬Sends g x y 2 :=
  (proposal_necessary g x y).trans
    ⟨fun no h => no ((two_steps s x y).mp h),fun no h => no ((two_steps s x y).mpr h)⟩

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

theorem enlarge_ok (s : Simple g) (f : Free g) (p : Link n) :
    Simple (enlarge g p) ∧ Free (enlarge g p) ∧ Extends g (enlarge g p) ∧
    Near (enlarge g p) p.1 p.2 := by
  unfold enlarge
  by_cases near : Near g p.1 p.2
  · have no : ¬ proposal g p.1 p.2=1 :=
      fun h => (proposal_necessary _ _ _).mp h near
    rw [iteFalse no]
    exact ⟨s,f,fun _ _ h => h,near⟩
  rw [iteTrue ((proposal_necessary _ _ _).mpr near)]
  exact certified_insert s f near

theorem grow_ok (s : Simple g) (f : Free g) (ps : List (Link n)) :
    Simple (grow g ps) ∧ Free (grow g ps) ∧ Extends g (grow g ps) ∧
    ∀ q ∈ ps, Near (grow g ps) q.1 q.2 := by
  induction ps generalizing g with
  | nil => exact ⟨s,f,fun _ _ h => h,fun _ h => nomatch h⟩
  | cons p ps ih =>
    obtain ⟨st,ft,et,nt⟩ := enlarge_ok s f p
    obtain ⟨sh,fh,eh,nh⟩ := ih st ft
    refine ⟨sh,fh,fun x y h => eh x y (et x y h),?_⟩
    intro q h
    cases h with
    | head => exact certified_lift eh nt
    | tail _ mem => exact nh _ mem

theorem near_flip (s : Simple g) {x y : Fin n} (h : Near g x y) : Near g y x := by
  rcases h with eq|e|⟨z,a,b⟩
  · exact Or.inl eq.symm
  · exact Or.inr (Or.inl ((s.2 _ _).trans e))
  exact Or.inr (Or.inr ⟨z,(s.2 _ _).trans b,(s.2 _ _).trans a⟩)

def Schedule (ps : List (Link n)) : Prop :=
  ∀ x y, x≠y → (x,y)∈ps ∨ (y,x)∈ps

theorem explicit_finish (s : Simple g) (f : Free g) {ps : List (Link n)} (cover : Schedule ps) :
    Simple (grow g ps) ∧ Free (grow g ps) ∧ Extends g (grow g ps) ∧ Ready (grow g ps) 2 := by
  obtain ⟨sh,fh,eh,nh⟩ := grow_ok s f ps
  refine ⟨sh,fh,eh,(ready_iff sh).mpr ?_⟩
  intro x y
  by_cases eq : x=y
  · exact Or.inl eq
  exact (cover x y eq).elim (nh (x,y)) (fun e => near_flip sh (nh (y,x) e))

def Maximal (g : Graph n) : Prop :=
  ∀ h : Graph n, Simple h → Free h → Extends g h → Extends h g

theorem maximal_iff (s : Simple g) (f : Free g) : Maximal g ↔ Ready g 2 := by
  constructor
  · intro mx
    apply (ready_iff s).mpr
    intro x y
    by_cases ne : Near g x y
    · exact ne
    obtain ⟨sh,fh,eh,nh⟩ := certified_insert s f ne
    exact certified_lift (mx _ sh fh eh) nh
  intro ready h sh fh eh x y edge
  rcases (ready_iff s).mp ready x y with eq|e|⟨z,a,b⟩
  · subst y
    exact Bool.noConfusion ((sh.1 _).symm.trans edge)
  · exact e
  exact (fh x z y (eh _ _ a) (eh _ _ b) ((sh.2 _ _).trans edge)).elim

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

def allPairs (n : Nat) : List (Link n) :=
  (allNodes n).flatMap (fun x => (allNodes n).map (fun y => (x,y)))

theorem complete_schedule (n : Nat) : Schedule (allPairs n) := by
  intro x y _
  apply Or.inl
  have left (l r : List (Link n)) (e : (x,y)∈l) : (x,y)∈l++r := by
    induction e with
    | head => exact .head _
    | tail _ _ ih => exact .tail _ ih
  have right (l r : List (Link n)) (e : (x,y)∈r) : (x,y)∈l++r := by
    induction l with
    | nil => exact e
    | cons h t ih => exact .tail _ ih
  have row (l : List (Fin n)) (e : y∈l) : (x,y)∈l.map (fun v => (x,v)) := by
    induction e with
    | head => exact .head _
    | tail _ _ ih => exact .tail _ ih
  have grid (l : List (Fin n)) (e : x∈l) :
      (x,y)∈l.flatMap (fun u => (allNodes n).map (fun v => (u,v))) := by
    induction e with
    | head l => exact left _ (l.flatMap (fun u => (allNodes n).map (fun v => (u,v)))) (row _ (node_appears y))
    | tail u _ ih => exact right ((allNodes n).map (fun v => (u,v))) _ ih
  exact grid _ (node_appears x)

noncomputable def finished (g : Graph n) : Graph n := grow g (allPairs n)

theorem final_wiring (s : Simple g) (f : Free g) :
    Simple (finished g) ∧ Free (finished g) ∧ Extends g (finished g) ∧
    Maximal (finished g) ∧ ∀ x y, Near (finished g) x y := by
  obtain ⟨sh,fh,eh,r⟩ := explicit_finish s f (complete_schedule n)
  exact ⟨sh,fh,eh,(maximal_iff sh fh).mpr r,(ready_iff sh).mp r⟩

theorem pulse_optimum (s : Simple g) (f : Free g) (large : 3≤n) (t : Nat) :
    (∃ h : Graph n, Simple h ∧ Free h ∧ Extends g h ∧ Ready h t) ↔ 2≤t := by
  constructor
  · rintro ⟨h,sh,fh,_,r⟩
    obtain ⟨x,y,no⟩ := one_short sh fh large
    exact Nat.le_of_not_lt (fun li => no (monotone_time (Nat.le_of_lt_succ li) x y (r _ _)))
  intro long
  obtain ⟨sh,fh,eh,_,ne⟩ := final_wiring s f
  exact ⟨_,sh,fh,eh,(best_iff sh fh large ne t).mpr long⟩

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

variable {n : Nat}

theorem high_exact_rejected :
    Exact (2:UInt64) 1 2 ∧ ¬Law 2 1 2 2 ∧ fits64 2 1 2=0 :=
  ⟨rfl,(fun h => (by decide : ¬ (1:Nat)+2≤high 1 2) h.2),rfl⟩

theorem raw_overflow :
    let m : UInt64 := 18446744073709551615
    (m+1).toNat=0 ∧ m.toNat+(1:Nat)=18446744073709551616 ∧
    ¬Exact 1 m 1 ∧ fits64 1 m 1=0 ∧ level64 1 1 m=m :=
  ⟨rfl,rfl,fun e => (by decide : (0:Nat)≠18446744073709551616) (congrArg Prod.snd e),rfl,rfl⟩

theorem same_reading (g : Graph n) (u : Nat → Link n) (t : Nat) (i : Fin n) (v : UInt64) :
    board g u (fun _ => v) t i=v := trace_board _ _ _ _ _

theorem origin_unique (g : Graph n) (u : Nat → Link n) (t : Nat) (x y z : Fin n)
    (first : ∀ a : Fin n → UInt64, board g u a t z=a x)
    (second : ∀ a : Fin n → UInt64, board g u a t z=a y) : x=y :=
  ((where_iff u t x z).mp ((carries_exactly u t x z).mp first)).symm.trans
    ((where_iff u t y z).mp ((carries_exactly u t y z).mp second))

theorem equal_reading_insufficient (g : Graph n) (u : Nat → Link n)
    (t : Nat) (x y : Fin n) (off : original g u t y≠x) :
    (∀ v, board g u (fun _ => v) t y=v) ∧ board g u (mark x) t y≠1 ∧
    ¬(∀ a : Fin n → UInt64, board g u a t y=a x) := by
  have no : board g u (mark x) t y≠1 :=
    fun e => off ((where_iff u t x y).mp ((mark_reaches u t x y).mp e))
  exact ⟨same_reading _ _ _ _,no,fun h => no ((reading_test u t x y).mp h)⟩

def isolated (n : Nat) : Graph n := fun _ _ => false

theorem absent_route (x y : Fin n) (ne : x≠y) (t : Nat) : ¬Sends (isolated n) x y t := by
  intro h
  obtain ⟨u,e⟩ := (sends_iff _ _ _ _).mp h
  have fixed (k : Nat) : place (isolated n) u x k=x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [place,swap_closed _ _ (by intro bad; cases bad),ih]
  exact ne ((fixed _).symm.trans e)

theorem missing_link :
    Simple (isolated 2) ∧ Free (isolated 2) ∧
    (∀ t, ¬Sends (isolated 2) ⟨0,by decide⟩ ⟨1,by decide⟩ t) ∧
    proposal (isolated 2) ⟨0,by decide⟩ ⟨1,by decide⟩=1 :=
  ⟨⟨fun _ => rfl,fun _ _ => rfl⟩,(fun _ _ _ h => Bool.noConfusion h),
    absent_route (n:=2) ⟨0,by decide⟩ ⟨1,by decide⟩ (fun h => (by decide : (0:Nat)≠1) (congrArg Fin.val h)),rfl⟩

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

def Installed (g h : Graph n) : Prop :=
  Simple h ∧ Free h ∧ Extends g h ∧ Maximal h ∧ Ready h 2 ∧ Motion h ∧
  (∀ x y, (Near h x y ↔ Sends h x y 2) ∧ (Sends h x y 2 ↔ Transfers h x y 2)) ∧
  (∀ (u : Nat → Link n) (t : Nat) (x y : Fin n),
    (∀ a : Fin n → UInt64, board h u a t y=a x) ↔ board h u (mark x) t y=1) ∧
  (3≤n → ∀ t, Ready h t ↔ 2≤t)

theorem installed_iff (g h : Graph n) :
    Installed g h ↔ Simple h ∧ Free h ∧ Extends g h ∧ ∀ x y, Near h x y := by
  constructor
  · intro inst
    exact ⟨inst.1,inst.2.1,inst.2.2.1,(ready_iff inst.1).mp inst.2.2.2.2.1⟩
  rintro ⟨s,f,eg,ne⟩
  have ready := (ready_iff s).mpr ne
  exact ⟨s,f,eg,(maximal_iff s f).mpr ready,ready,motion_law h,
    fun x y => ⟨(two_steps s x y).symm,sends_transfer h x y 2⟩,reading_test,fun large =>
      best_iff s f large ne⟩

theorem specification (g : Graph n) :
    (∃ h, Installed g h) ↔
      ∃ h, Simple h ∧ Free h ∧ Extends g h ∧ ∀ x y, Near h x y :=
  ⟨fun ⟨h,ok⟩ => ⟨h,(installed_iff _ _).mp ok⟩,
    fun ⟨h,ok⟩ => ⟨h,(installed_iff _ _).mpr ok⟩⟩

theorem network_certificate (g : Graph n) (s : Simple g) (f : Free g) :
    (∃ h, Installed g h) ∧ Installed g (finished g) ∧
    (∀ ps : List (Link n), Schedule ps → Installed g (grow g ps)) ∧
    (∀ x y, proposal g x y=1 ↔ ¬Sends g x y 2) ∧
    (∀ a b q : UInt64, (fits64 a b q).toNat=1 ↔ Law a.toNat b.toNat a.toNat q.toNat) ∧
    (∀ a b q : UInt64, Law a.toNat b.toNat a.toNat q.toNat ↔
      Exact a b q ∧ (b+q).toNat≤high b.toNat a.toNat) ∧
    (3≤n → ∀ t, (∃ h, Simple h ∧ Free h ∧ Extends g h ∧ Ready h t) ↔ 2≤t) := by
  have run (ps : List (Link n)) (cover : Schedule ps) : Installed g (grow g ps) := by
    obtain ⟨sh,fh,eh,r⟩ := explicit_finish s f cover
    exact (installed_iff _ _).mpr ⟨sh,fh,eh,(ready_iff sh).mp r⟩
  exact ⟨(specification g).mpr ((extension_iff g).mp (distributed_statement g s f)),
    run _ (complete_schedule n),run,proposal_signal s,meter_fits,proposal_iff,pulse_optimum s f⟩

end
end TwinLink
