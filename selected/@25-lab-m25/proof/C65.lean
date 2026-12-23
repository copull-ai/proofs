/- Copyright (c) 2026 Natsuki Yamaguchi. Licensed under CC BY-NC 4.0 (https://creativecommons.org/licenses/by-nc/4.0/). No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. -/
set_option genInjectivity false
/-!
# Sharp chain thresholds and a capped rank register

Store a length less its initial vertex. Distinguish reaching the cap from
crossing it. Each placement consumes exactly the available slack that is
lost. The two orientations treat equal entries asymmetrically.
-/
set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option backward.match.sparseCases false
namespace MonotoneSubsequence
universe u v

variable {α : Type u}

private theorem chooseYes {P : Prop} {inst : Decidable P} (h : P) {β : Sort v} (a b : β) :
    (@ite _ P inst a b)=a := by cases inst with | isTrue _ => rfl | isFalse no => exact (no h).elim
private theorem chooseNo {P : Prop} {inst : Decidable P} (h : ¬P) {β : Sort v} (a b : β) :
    (@ite _ P inst a b)=b := by cases inst with | isFalse _ => rfl | isTrue yes => exact (h yes).elim

private theorem members {β : Type v} {a z : β} {l : List β} : z∈a::l ↔ z=a ∨ z∈l :=
  ⟨fun h => by cases h with | head => exact .inl rfl | tail _ h => exact .inr h,
   fun h => h.elim (fun e => e ▸ List.Mem.head _) (List.Mem.tail _)⟩
private theorem distinctCons {β : Type v} {a : β} {l : List β} : (a::l).Nodup ↔ a∉l ∧ l.Nodup := by
  constructor
  · intro h; cases h with | cons v k => exact ⟨fun ka => v _ ka rfl,k⟩
  · intro ⟨v,k⟩; exact .cons (fun b hb e => v (e ▸ hb)) k
private theorem appendMem {β : Type v} {a : β} (l r : List β) : a∈l++r ↔ a∈l ∨ a∈r := by
  induction l with
  | nil => exact ⟨Or.inr,fun h => h.elim (fun v => nomatch v) id⟩
  | cons b l ih =>
    constructor
    · intro h; cases members.mp h with
      | inl e => exact .inl (members.mpr (.inl e))
      | inr k => exact (ih.mp k).elim (fun k => .inl (.tail _ k)) Or.inr
    · intro h; cases h with
      | inr v => exact .tail _ (ih.mpr (.inr v))
      | inl v => cases members.mp v with | inl e => exact members.mpr (.inl e) | inr k => exact .tail _ (ih.mpr (.inl k))
private theorem appendSize {β : Type v} (l r : List β) : (l++r).length=l.length+r.length := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons b l ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

private noncomputable def depth (R : α → α → Prop) [DecidableRel R] (x : α) (xs : List α) : Nat :=
  List.rec (motive:=fun _ : List α => α → Nat) (fun _ => 0)
    (fun y _ rec z => if R z y then (if rec z < rec y+1 then rec y+1 else rec z) else rec z) xs x
private theorem chooseDepth (R : α → α → Prop) [DecidableRel R] (x y : α) (ys : List α) :
    depth R x (y::ys)=(if R x y then (if depth R x ys<depth R y ys+1 then depth R y ys+1 else depth R x ys) else depth R x ys) := rfl
private theorem skip (R : α → α → Prop) [DecidableRel R] (x y ys) :
    depth R x ys ≤ depth R x (y::ys) := by
  rw [chooseDepth]
  cases (inferInstance : Decidable (R x y)) with
  | isFalse h => rw [chooseNo h]; exact Nat.le_refl _
  | isTrue h =>
    rw [chooseYes h]
    cases Nat.decLt (depth R x ys) (depth R y ys+1) with
    | isTrue h => rw [chooseYes h]; exact Nat.le_of_lt h
    | isFalse h => rw [chooseNo h]; exact Nat.le_refl _
private theorem takeStep {R : α → α → Prop} [DecidableRel R] {x y} (h : R x y) (ys : List α) :
    depth R y ys < depth R x (y::ys) := by
  rw [chooseDepth,chooseYes h]
  cases Nat.decLt (depth R x ys) (depth R y ys+1) with
  | isTrue h => rw [chooseYes h]; exact Nat.lt_succ_self _
  | isFalse h => rw [chooseNo h]; exact Nat.le_of_not_gt h
private theorem witness (R : α → α → Prop) [DecidableRel R]
    (tr : ∀ {a b c}, R a b → R b c → R a c) (x : α) (xs : List α) :
    ∃ l : List α, l.Sublist xs ∧ (x::l).Pairwise R ∧ l.length = depth R x xs := by
  induction xs generalizing x with
  | nil => exact ⟨[], .slnil, (.cons (fun _ h => nomatch h) .nil), rfl⟩
  | cons y ys ih =>
    obtain ⟨l, sub, chain, len⟩ := ih x
    rw [chooseDepth]
    cases (inferInstance : Decidable (R x y)) with
    | isFalse no => rw [chooseNo no]; exact ⟨l,sub.cons _,chain,len⟩
    | isTrue h =>
      rw [chooseYes h]
      cases Nat.decLt (depth R x ys) (depth R y ys+1) with
      | isFalse no => rw [chooseNo no]; exact ⟨l,sub.cons _,chain,len⟩
      | isTrue yes =>
        rw [chooseYes yes]
        obtain ⟨m, sm, cm, lm⟩ := ih y
        exact ⟨y::m, sm.cons_cons _, .cons (fun z hz =>
          (members.mp hz).elim (fun e => e ▸ h) (fun hm => tr h ((List.pairwise_cons.mp cm).1 z hm))) cm, congrArg Nat.succ lm⟩

variable [LT α] [LE α] [DecidableLT α] [DecidableLE α]

private noncomputable def ranks (xs : List α) : List (Nat × Nat) :=
  List.rec (motive:=fun _ : List α => List (Nat × Nat)) [] (fun x ys a => (depth (· < ·) x ys,depth (· ≥ ·) x ys)::a) xs

variable [Std.LawfulOrderLT α] [Std.IsLinearOrder α]

omit [DecidableLT α] in
private theorem reverseOrder {x y : α} (h : ¬ x < y) : y ≤ x := by
  if back : y ≤ x then exact back
  else exact False.elim (h (Std.lt_iff_le_and_not_ge.mpr ⟨(Std.IsLinearPreorder.le_total x y).resolve_right back, back⟩))

private theorem separates (x : α) (xs : List α) : ∀ u ∈ ranks xs,
    u.1 < depth (· < ·) x xs ∨ u.2 < depth (· ≥ ·) x xs := by
  induction xs with
  | nil => intro _ h; cases h
  | cons y ys ih =>
    intro u hu
    rcases members.mp hu with rfl | tail
    · if h : x < y then exact .inl (takeStep (R := (· < ·)) h ys)
      else exact .inr (takeStep (R := (· ≥ ·)) (reverseOrder h) ys)
    · exact (ih u tail).elim (fun h => .inl (Nat.lt_of_lt_of_le h (skip _ ..)))
        (fun h => .inr (Nat.lt_of_lt_of_le h (skip _ ..)))

private theorem distinct (xs : List α) : (ranks xs).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    exact distinctCons.mpr ⟨fun h => (separates x xs _ h).elim (Nat.lt_irrefl _) (Nat.lt_irrefl _), ih⟩

private theorem fit {β : Type} {l box : List β} (nd : l.Nodup) (sub : l ⊆ box) :
    l.length ≤ box.length := by
  induction l generalizing box with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨out, tail⟩ := distinctCons.mp nd
    obtain ⟨u,v,rfl⟩ := List.append_of_mem (sub (.head _))
    have bound := ih tail (box := u++v) (by
      intro z hz
      have h := sub (.tail a hz)
      apply (appendMem u v).mpr
      exact ((appendMem u (a::v)).mp h).elim Or.inl (fun h => (members.mp h).elim (fun e => False.elim (out (e ▸ hz))) Or.inr))
    rw [appendSize] at bound
    rw [appendSize]
    change l.length+1≤u.length+(v.length+1)
    exact Nat.succ_le_succ bound

omit [Std.LawfulOrderLT α] [Std.IsLinearOrder α] in
private theorem realize {xs : List α} {u : Nat × Nat} (h : u ∈ ranks xs)
    (R : α → α → Prop) [DecidableRel R] (tr : ∀ {a b c}, R a b → R b c → R a c)
    (coord : Nat × Nat → Nat) (read : ∀ x ys, coord (depth (· < ·) x ys, depth (· ≥ ·) x ys) = depth R x ys) :
    ∃ l : List α, l.Sublist xs ∧ l.Pairwise R ∧ l.length = coord u + 1 := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rcases members.mp h with rfl | tail
    · obtain ⟨l, sub, chain, len⟩ := witness R tr x xs
      exact ⟨x::l, sub.cons_cons _, chain, by rw [List.length_cons, len, read]⟩
    · obtain ⟨l, sub, chain, len⟩ := ih tail
      exact ⟨l, sub.cons _, chain, len⟩

private noncomputable def cells (i : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | j+1 => (i,j)::cells i j
private noncomputable def grid (s : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | r+1 => cells r s ++ grid s r
private theorem cellLen (i n : Nat) : (cells i n).length=n := by
  induction n with | zero => rfl | succ n ih => exact congrArg Nat.succ ih
private theorem gridLen (s r : Nat) : (grid s r).length=r*s := by
  induction r with
  | zero => exact (Nat.zero_mul _).symm
  | succ r ih =>
    change (cells r s++grid s r).length=_; rw [appendSize,cellLen,ih,Nat.succ_mul,Nat.add_comm]
private theorem inCells (i j n : Nat) (h : j<n) : (i,j)∈cells i n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl l => exact .tail _ (ih l)
    | inr e => exact e ▸ .head _
private theorem inGrid (s i j r : Nat) (hi : i<r) (hj : j<s) : (i,j)∈grid s r := by
  induction r with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ r ih =>
    apply (appendMem _ _).mpr
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl l => exact .inr (ih l)
    | inr e => exact .inl (e ▸ inCells r j s hj)
private theorem search (r s : Nat) (xl : List (Nat × Nat)) :
    (∃ u ∈ xl, r≤u.1 ∨ s≤u.2) ∨ ∀ u ∈ xl, u.1<r ∧ u.2<s := by
  induction xl with
  | nil => exact .inr (fun _ h => nomatch h)
  | cons p l ih =>
    cases Nat.decLe r p.1 with
    | isTrue a => exact .inl ⟨p,.head _,.inl a⟩
    | isFalse a =>
      cases Nat.decLe s p.2 with
      | isTrue b => exact .inl ⟨p,.head _,.inr b⟩
      | isFalse b =>
        cases ih with
        | inl k => obtain ⟨u,h,k⟩:=k; exact .inl ⟨u,.tail _ h,k⟩
        | inr k => exact .inr (fun u h => (members.mp h).elim (fun e => e ▸ ⟨Nat.lt_of_not_ge a,Nat.lt_of_not_ge b⟩) (k u))
/-- Strict increase or weak decrease allows repeated entries. -/
theorem erdosSzekeres (xs : List α) (r s : Nat) (long : r*s < xs.length) :
    ∃ l : List α, l.Sublist xs ∧ ((l.Pairwise (· < ·) ∧ r < l.length) ∨ (l.Pairwise (· ≥ ·) ∧ s < l.length)) := by
  have count : (ranks xs).length=xs.length := by
    clear long; induction xs with | nil => rfl | cons a xs ih => exact congrArg Nat.succ ih
  cases search r s (ranks xs) with
  | inl hit =>
    obtain ⟨u,hu,high | high⟩:=hit
    · obtain ⟨l,sl,cl,len⟩:=realize hu (· < ·) (fun h k => Std.lt_iff_le_and_not_ge.mpr ⟨Std.le_trans (Std.lt_iff_le_and_not_ge.mp h).1 (Std.lt_iff_le_and_not_ge.mp k).1,fun v => (Std.lt_iff_le_and_not_ge.mp h).2 (Std.le_trans (Std.lt_iff_le_and_not_ge.mp k).1 v)⟩) Prod.fst (fun _ _ => rfl)
      exact ⟨l,sl,.inl ⟨cl,len ▸ Nat.succ_le_succ high⟩⟩
    · obtain ⟨l,sl,cl,len⟩:=realize hu (· ≥ ·) (fun a b => Std.le_trans b a) Prod.snd (fun _ _ => rfl)
      exact ⟨l,sl,.inr ⟨cl,len ▸ Nat.succ_le_succ high⟩⟩
  | inr low =>
    have bound:=fit (distinct xs) (box:=grid s r) (by intro u hu; exact inGrid _ _ _ _ (low u hu).1 (low u hu).2)
    rw [count,gridLen] at bound
    exact False.elim ((Nat.not_le_of_gt long) bound)
omit [LT α] [LE α] [DecidableLT α] [DecidableLE α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] in
private theorem mergePair {xs : List α} {A B C : α → α → Prop}
    (join : ∀ a b, A a b → B a b → C a b) (h : xs.Pairwise A) (k : xs.Pairwise B) : xs.Pairwise C := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    obtain ⟨ha,ta⟩:=List.pairwise_cons.mp h; obtain ⟨hb,tb⟩:=List.pairwise_cons.mp k
    exact .cons (fun z hz => join _ _ (ha _ hz) (hb _ hz)) (ih ta tb)
/-- Distinct entries make both alternatives strict. -/
theorem strict (xs : List α) (nd : xs.Nodup) (r s : Nat) (long : r*s < xs.length) :
    ∃ l : List α, l.Sublist xs ∧ ((l.Pairwise (· < ·) ∧ r < l.length) ∨ (l.Pairwise (· > ·) ∧ s < l.length)) := by
  obtain ⟨l, sub, up | ⟨down, len⟩⟩ := erdosSzekeres xs r s long
  · exact ⟨l, sub, .inl up⟩
  · have diff : l.Nodup := nd.sublist sub
    exact ⟨l, sub, .inr ⟨mergePair (fun _ _ h n => Std.lt_iff_le_and_not_ge.mpr ⟨h, fun e => n (Std.le_antisymm e h)⟩) down diff, len⟩⟩

end MonotoneSubsequence

namespace CoinArithmetic
theorem nadd_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]
theorem nadd_le_cancel {a b : Nat} (k : Nat) (h : a + k ≤ b + k) : a ≤ b := by
  induction k with | zero => exact h | succ k ih => exact ih (Nat.le_of_succ_le_succ h)
theorem nsub_add {a b : Nat} (h : a ≤ b) : b - a + a = b := by
  induction a generalizing b with
  | zero => rfl
  | succ a ih =>
    cases b with
    | zero => exact absurd h (Nat.not_succ_le_zero a)
    | succ b => rw [Nat.succ_sub_succ, Nat.add_succ, ih (Nat.le_of_succ_le_succ h)]

end CoinArithmetic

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

theorem modBound {m : Nat} (hm : 0<m) (x : Nat) : x%m<m := by
  rw [asGo hm x]
  exact Nat.modCoreGo_lt hm _ _

theorem rebuild {m : Nat} (hm : 0<m) (x : Nat) : ∃ k, x%m+k*m=x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    cases Nat.decLe m x with
    | isFalse hn =>
      refine ⟨0, ?_⟩
      rw [modSmall (Nat.lt_of_not_ge hn), Nat.zero_mul, Nat.add_zero]
    | isTrue hx =>
      have lt : x-m<x := Nat.sub_lt (Nat.lt_of_lt_of_le hm hx) hm
      obtain ⟨k,hk⟩ := ih _ lt
      refine ⟨k+1, ?_⟩
      rw [dropChunk hm hx, Nat.succ_mul, ← Nat.add_assoc, hk, putBack hx]

theorem periods (x k m : Nat) (h : 0<m) : (x+k*m)%m=x%m := by
  induction k with
  | zero => rw [Nat.zero_mul, Nat.add_zero]
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, period _ _ h, ih]

theorem addReduce (x y m : Nat) (h : 0<m) : ((x%m)+y)%m=(x+y)%m := by
  obtain ⟨k,hk⟩ := rebuild h x
  calc
    _ = ((x%m+y)+k*m)%m := (periods _ _ _ h).symm
    _ = ((x%m+k*m)+y)%m := congrArg (fun z => z%m) ((Nat.add_assoc ..).trans ((congrArg (fun z => x%m+z) (Nat.add_comm ..)).trans (Nat.add_assoc ..).symm))
    _ = _ := congrArg (fun z => (z+y)%m) hk

theorem natMulAssoc (a b c : Nat) : (a*b)*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

theorem mulReduce (x y m : Nat) (h : 0<m) : ((x%m)*y)%m=(x*y)%m := by
  obtain ⟨k,hk⟩ := rebuild h x
  calc
    _ = ((x%m)*y+(k*y)*m)%m := (periods _ _ _ h).symm
    _ = ((x%m)*y+(k*m)*y)%m := by rw [natMulAssoc k y m, Nat.mul_comm y m, ← natMulAssoc k m y]
    _ = ((x%m+k*m)*y)%m := by rw [Nat.mul_comm (x%m+k*m) y, Nat.mul_add, Nat.mul_comm y (x%m), Nat.mul_comm y (k*m)]
    _ = _ := congrArg (fun z => (z*y)%m) hk

end WordRecoveryBasis

namespace WilsonWords

open WordRecoveryBasis
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3200000

/- A carrier need not be commutative or associative. Reduction is
   tested just in the argument where the old state is fed back. -/
variable {R : Type} {S : Type}

def trajectory (op : R → S → R) (z : R) (u : Nat → S) : Nat → R
  | 0 => z
  | n+1 => op (trajectory op z u n) (u n)

abbrev width : Nat := 18446744073709551616
abbrev half : UInt64 := 9223372036854775808

theorem word_bound (x : UInt64) : x.toNat < width := UInt64.toNat_lt x
theorem width_pos : 0 < width := by decide

private theorem ifYes {p : Prop} [e : Decidable p] {R : Type} (x y : R) (h : p) :
    (if p then x else y) = x := by cases e with | isTrue _ => rfl | isFalse k => exact absurd h k
private theorem ifNo {p : Prop} [e : Decidable p] {R : Type} (x y : R) (h : ¬ p) :
    (if p then x else y) = y := by cases e with | isTrue k => exact absurd k h | isFalse _ => rfl

theorem positive_left {a b : Nat} (h : 0 < a*b) : 0<a := by
  cases a with
  | zero => rw [Nat.zero_mul] at h; exact h
  | succ a => exact Nat.succ_pos a

theorem cancel_strict {a b c : Nat} (h : a+c<b+c) : a<b := by
  apply CoinArithmetic.nadd_le_cancel c
  rw [Nat.succ_add]
  exact h

theorem word_plus (x y : UInt64) : (x+y).toNat=(x.toNat+y.toNat)%width := UInt64.toNat_add x y

theorem fits_iff (x : UInt64) (n : Nat) (shadow : x.toNat=n%width) :
    x.toNat=n ↔ n<width := by
  constructor
  · intro h
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq h.symm) (word_bound x)
  · intro h
    exact shadow.trans (modSmall h)

theorem difference (a b : UInt64) (h : b.toNat ≤ a.toNat) :
    (a-b).toNat = a.toNat-b.toNat := by
  have t := CoinArithmetic.nsub_add h
  have u := CoinArithmetic.nsub_add (Nat.le_trans h (Nat.le_of_lt (word_bound a)))
  have small : a.toNat-b.toNat < width :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq t)) (word_bound a)
  have e : width-b.toNat+a.toNat = a.toNat-b.toNat+width := by
    calc
      _ = width-b.toNat+(a.toNat-b.toNat+b.toNat) := congrArg (width-b.toNat+·) t.symm
      _ = _ := by rw [Nat.add_left_comm,u]
  rw [UInt64.toNat_sub]
  change (width-b.toNat+a.toNat)%width = _
  rw [e,period _ _ (by decide : 0 < width)]
  exact modSmall small

end WilsonWords

namespace WilsonWords

def wilsonAddWord (p x y : UInt64) : UInt64 :=
  let room := p-x
  if room ≤ y then y-room else x+y

def wilsonPushWord (p a b c : UInt64) : UInt64 :=
  let twice := wilsonAddWord p c c
  if b < 9223372036854775808 then twice else wilsonAddWord p twice a

def wilsonOctetWord (p a b c : UInt64) : UInt64 :=
  let c := wilsonPushWord p a b c
  let b := b+b
  let c := wilsonPushWord p a b c
  let b := b+b
  let c := wilsonPushWord p a b c
  let b := b+b
  let c := wilsonPushWord p a b c
  let b := b+b
  let c := wilsonPushWord p a b c
  let b := b+b
  let c := wilsonPushWord p a b c
  let b := b+b
  let c := wilsonPushWord p a b c
  let b := b+b
  wilsonPushWord p a b c

def wilsonAdvanceWord (b : UInt64) : UInt64 :=
  let b := b+b
  let b := b+b
  let b := b+b
  let b := b+b
  let b := b+b
  let b := b+b
  let b := b+b
  b+b

def wilsonFoldWord (p a b : UInt64) : UInt64 :=
  let c := wilsonOctetWord p a b 0
  let b := wilsonAdvanceWord b
  let c := wilsonOctetWord p a b c
  let b := wilsonAdvanceWord b
  let c := wilsonOctetWord p a b c
  let b := wilsonAdvanceWord b
  let c := wilsonOctetWord p a b c
  let b := wilsonAdvanceWord b
  let c := wilsonOctetWord p a b c
  let b := wilsonAdvanceWord b
  let c := wilsonOctetWord p a b c
  let b := wilsonAdvanceWord b
  let c := wilsonOctetWord p a b c
  let b := wilsonAdvanceWord b
  wilsonOctetWord p a b c

end WilsonWords

namespace WilsonWords
open WordRecoveryBasis
/- Given canonical arguments, subtracting the remaining room prevents
   overflow. The low projection is separate from the capacity argument. -/
def next (p x y : Nat) : Nat := if p-x ≤ y then y-(p-x) else x+y

theorem next_shadow (p x y : UInt64) (hx : x.toNat ≤ p.toNat) :
    (wilsonAddWord p x y).toNat = next p.toNat x.toNat y.toNat % width := by
  have room := difference p x hx
  unfold wilsonAddWord next
  dsimp only
  cases Nat.lt_or_ge y.toNat (p.toNat-x.toNat) with
  | inr larger =>
    have h : (p-x).toNat ≤ y.toNat := Nat.le_trans (Nat.le_of_eq room) larger
    rw [ifYes _ _ (UInt64.le_iff_toNat_le.mpr h), ifYes _ _ larger,difference _ _ h,room]
    exact (modSmall (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (word_bound y))).symm
  | inl lt =>
      have h : ¬ p-x ≤ y := fun v => Nat.not_le_of_lt lt
        (Nat.le_trans (Nat.le_of_eq room.symm) (UInt64.le_iff_toNat_le.mp v))
      rw [ifNo _ _ h, ifNo _ _ (Nat.not_le_of_lt lt),word_plus]

theorem next_correct {p x y : Nat} (hx : x≤p) (hy : y<p) :
    next p x y = (x+y)%p := by
  have room := CoinArithmetic.nsub_add hx
  have hp := Nat.lt_of_le_of_lt (Nat.zero_le y) hy
  unfold next
  split
  next h =>
    have eq : x+y=y-(p-x)+p := by
      calc
        _ = y+x := Nat.add_comm _ _
        _ = (y-(p-x)+(p-x))+x := congrArg (·+x) (CoinArithmetic.nsub_add h).symm
        _ = _ := by rw [Nat.add_assoc,room]
    rw [eq,period _ _ hp]
    exact (modSmall (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hy)).symm
  next h =>
    have back : x+y<p := by
      rw [Nat.add_comm]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.lt_of_not_ge h) x) (Nat.le_of_eq room)
    exact (modSmall back).symm

theorem next_energy {p x y : Nat} (hx : x≤p) (hy : y<p) :
    next p x y < p := by
  rw [next_correct hx hy]
  exact modBound (Nat.lt_of_le_of_lt (Nat.zero_le y) hy) _

theorem next_exact_iff (p x y : UInt64) (hx : x.toNat≤p.toNat) :
    (wilsonAddWord p x y).toNat = next p.toNat x.toNat y.toNat ↔
      next p.toNat x.toNat y.toNat < width := fits_iff _ _ (next_shadow p x y hx)

theorem add_rule {p x y : UInt64} (hx : x.toNat < p.toNat) (hy : y.toNat < p.toNat) :
    (wilsonAddWord p x y).toNat = (x.toNat + y.toNat)%p.toNat := by
  have le := Nat.le_of_lt hx
  exact ((next_exact_iff _ _ _ le).mpr
    (Nat.lt_trans (next_energy le hy) (word_bound p))).trans (next_correct le hy)

theorem add_energy {p x y : UInt64} (hx : x.toNat < p.toNat) (hy : y.toNat < p.toNat) :
    (wilsonAddWord p x y).toNat < p.toNat := by
  rw [add_rule hx hy]
  exact modBound (Nat.lt_of_le_of_lt (Nat.zero_le _) hx) _

theorem push_energy {p a b c : UInt64} (ha : a.toNat<p.toNat) (hc : c.toNat<p.toNat) :
    (wilsonPushWord p a b c).toNat < p.toNat := by
  unfold wilsonPushWord
  dsimp only
  split
  next => exact add_energy hc hc
  next => exact add_energy (add_energy hc hc) ha

end WilsonWords

namespace WilsonWords
open WordRecoveryBasis
/- Input b contains i·d with d·2^n equal to the word capacity. -/
def accumulate (p a : UInt64) : Nat → UInt64 → UInt64 → UInt64
  | 0,_,c => c
  | n+1,b,c => accumulate p a n (b+b) (wilsonPushWord p a b c)

theorem low_case {p a b c : UInt64} (hc : c.toNat<p.toNat)
    (lt : b<half) (t z : Nat) :
    ((wilsonPushWord p a b c).toNat*t+a.toNat*z)%p.toNat =
      (c.toNat*(t+t)+a.toNat*z)%p.toNat := by
  have ht := Nat.lt_of_le_of_lt (Nat.zero_le _) hc
  unfold wilsonPushWord
  dsimp only
  rw [ifYes _ _ lt,add_rule hc hc,←addReduce _ _ _ ht,mulReduce _ _ _ ht,
      addReduce _ _ _ ht,CoinArithmetic.nadd_mul,Nat.mul_add]

theorem upper_case {p a b c : UInt64} (ha : a.toNat<p.toNat) (hc : c.toNat<p.toNat)
    (le : ¬b<half) (t z : Nat) :
    ((wilsonPushWord p a b c).toNat*t+a.toNat*z)%p.toNat =
      (c.toNat*(t+t)+a.toNat*(t+z))%p.toNat := by
  have ht := Nat.lt_of_le_of_lt (Nat.zero_le _) hc
  unfold wilsonPushWord
  dsimp only
  rw [ifNo _ _ le,add_rule (add_energy hc hc) ha,add_rule hc hc,addReduce _ _ _ ht,
      ←addReduce _ _ _ ht,mulReduce _ _ _ ht,addReduce _ _ _ ht,
      CoinArithmetic.nadd_mul,CoinArithmetic.nadd_mul,Nat.mul_add,Nat.mul_add,
      Nat.add_assoc (c.toNat*t+c.toNat*t)]

theorem half_unique {h : Nat} (p : h+h=width) : h=half.toNat := by
  have eq : h*2=half.toNat*2 := by rw [Nat.mul_two,p];rfl
  rw [Nat.mul_comm h,Nat.mul_comm half.toNat] at eq
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq eq) (by decide))
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq eq.symm) (by decide))

theorem accumulate_rule (p a b c : UInt64) (n i d : Nat)
    (ha : a.toNat<p.toNat) (hc : c.toNat<p.toNat)
    (limit : i<2^n) (span : d*2^n=width) (bits : b.toNat=d*i) :
    (accumulate p a n b c).toNat = (c.toNat*2^n+a.toNat*i)%p.toNat := by
  induction n generalizing b c i d with
  | zero =>
    have zero := Nat.eq_zero_of_le_zero (show i≤0 from Nat.le_of_lt_succ limit)
    rw [zero,Nat.mul_zero,Nat.add_zero,Nat.pow_zero,Nat.mul_one]
    exact (modSmall hc).symm
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_two] at span limit ⊢
    rw [Nat.mul_add] at span
    have mid := half_unique span
    have ds : (d+d)*2^n=width := (CoinArithmetic.nadd_mul _ _ _).trans span
    have boost (k : Nat) (lt : k < 2^n) : (d+d)*k<width := by
      have pos := positive_left (show 0<(d+d)*2^n by rw [ds];exact width_pos)
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lt pos) (Nat.le_of_eq ds)
    change (accumulate p a n (b+b) (wilsonPushWord p a b c)).toNat = _
    have live := push_energy (b:=b) ha hc
    cases Nat.lt_or_ge i (2^n) with
    | inl below =>
      have dia : b<half := by
        change b.toNat<half.toNat
        rw [bits,←mid]
        exact Nat.mul_lt_mul_of_pos_left below (positive_left
          (show 0<d*2^n by rw [mid];exact (by decide : 0<half.toNat)))
      have carry : (b+b).toNat=(d+d)*i := by
        rw [word_plus,bits,←CoinArithmetic.nadd_mul]
        exact modSmall (boost _ below)
      exact (ih _ _ _ _ live below ds carry).trans (low_case hc dia _ _)
    | inr above =>
      let k := i-2^n
      have back : k+2^n=i := CoinArithmetic.nsub_add above
      have below : k<2^n := cancel_strict (Nat.lt_of_le_of_lt (Nat.le_of_eq back) limit)
      have dia : ¬b<half := by
        change ¬b.toNat<half.toNat
        rw [bits,←mid]
        exact Nat.not_lt_of_ge (Nat.mul_le_mul_left d above)
      have carry : (b+b).toNat=(d+d)*k := by
        rw [word_plus,bits,←CoinArithmetic.nadd_mul,←back,Nat.mul_add,ds,period _ _ width_pos]
        exact modSmall (boost _ below)
      have ok := (ih _ _ _ _ live below ds carry).trans (upper_case ha hc dia _ _)
      rw [Nat.add_comm (2^n) k,back] at ok
      exact ok

theorem octet_step (p a b c : UInt64) (n : Nat) :
    accumulate p a (n+8) b c =
      accumulate p a n (wilsonAdvanceWord b) (wilsonOctetWord p a b c) := by
  iterate 8 rw [accumulate]
  rfl

theorem fold_unroll (p a b : UInt64) :
    accumulate p a 64 b 0 = wilsonFoldWord p a b := by
  iterate 8 rw [octet_step]
  rfl

theorem fold_rule (p a b : UInt64) (ha : a.toNat < p.toNat) :
    (wilsonFoldWord p a b).toNat = (a.toNat*b.toNat)%p.toNat := by
  have hp := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
  have rule := accumulate_rule p a b 0 64 b.toNat 1 ha hp (word_bound b)
    (by decide) (Nat.one_mul _).symm
  rw [fold_unroll] at rule
  change _ = (0*2^64+a.toNat*b.toNat)%p.toNat at rule
  rw [Nat.zero_mul,Nat.zero_add] at rule
  exact rule

end WilsonWords

namespace WilsonWords
open WordRecoveryBasis

theorem divide_iff {p n : Nat} (hp : 0<p) : p ∣ n ↔ n%p=0 := by
  constructor
  · intro h
    obtain ⟨q,e⟩ := h
    rw [e,Nat.mul_comm,←Nat.zero_add (q*p),periods _ _ _ hp]
    rfl
  · intro eq
    obtain ⟨q,hq⟩ := rebuild hp n
    exact ⟨q,by rw [eq,Nat.zero_add,Nat.mul_comm] at hq; exact hq.symm⟩

end WilsonWords
namespace VietaEngine
open WilsonWords

def vietaTrimWord (x : UInt64) : UInt64 :=
  if x=18446744073709551615 then 0 else x

def vietaCrossWord (x y : UInt64) : UInt64 :=
  wilsonFoldWord 18446744073709551615 (vietaTrimWord x) y

def vietaJointWord (x y : UInt64) : UInt64 :=
  wilsonAddWord 18446744073709551615 (vietaTrimWord x) (vietaTrimWord y)

end VietaEngine
namespace VietaEngine
open WilsonWords WordRecoveryBasis

/- Low word modulo q+1, companion residue modulo q. The missing digit
   is the difference of those residues interpreted modulo q. -/
def top (q x y : Nat) : Nat := (y+(q-x))%q

def decode (q x y : Nat) : Nat := x+top q x y*(q+1)

theorem top_rule {q x z : Nat} (hq : 0<q) (hx : x≤q) :
    top q x ((x+z*(q+1))%q)=z%q := by
  unfold top
  rw [addReduce _ _ _ hq,Nat.mul_succ,Nat.add_comm (z*q),←Nat.add_assoc,
      Nat.add_assoc (x+z),Nat.add_comm (z*q),←Nat.add_assoc,periods _ _ _ hq,
      Nat.add_comm x z,Nat.add_assoc]
  have back := (Nat.add_comm x (q-x)).trans (CoinArithmetic.nsub_add hx)
  rw [back,period _ _ hq]

theorem below_capacity {q x h : Nat} (lt : x<q+1) (small : h<q) :
    x+h*(q+1)<q*(q+1) := by
  have est := Nat.mul_le_mul_right (q+1) (show h+1≤q from small)
  rw [Nat.succ_mul,Nat.add_comm (h*(q+1))] at est
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right lt _) est

theorem top_small {q n h : Nat} (eq : n%(q+1)+h*(q+1)=n) (lt : n<q*(q+1)) :
    h<q := by
  apply Nat.lt_of_not_ge
  intro big
  exact Nat.not_le_of_lt lt (Nat.le_trans (Nat.mul_le_mul_right _ big)
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq eq)))

theorem decode_iff {q : Nat} (hq : 0<q) (n : Nat) :
    decode q (n%(q+1)) (n%q)=n ↔ n<q*(q+1) := by
  have lt := modBound (Nat.succ_pos q) n
  constructor
  · intro eq
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq eq.symm) (below_capacity lt (modBound hq _))
  · intro cap
    obtain ⟨h,hh⟩ := rebuild (Nat.succ_pos q) n
    have low := Nat.le_of_lt_succ lt
    have e := top_rule (z:=h) hq low
    rw [hh,modSmall (top_small hh cap)] at e
    unfold decode
    rw [e,hh]

abbrev mask : Nat := 18446744073709551615
abbrev maximum : UInt64 := 18446744073709551615
abbrev capacity : Nat := mask*width

theorem mask_pos : 0<mask := by decide

theorem word_max (x : UInt64) : x.toNat≤mask :=
  Nat.le_of_lt_succ (word_bound x)

theorem fits_product (a b : UInt64) : a.toNat*b.toNat<capacity :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (word_max a))
    (Nat.mul_lt_mul_of_pos_left (word_bound b) mask_pos)

end VietaEngine

namespace VietaEngine
open WilsonWords WordRecoveryBasis

theorem trim (x : UInt64) : (vietaTrimWord x).toNat=x.toNat%mask := by
  unfold vietaTrimWord
  split
  next h => rw [h];rfl
  next h =>
    exact (modSmall (Nat.lt_of_le_of_ne (word_max x)
      (fun e => h (UInt64.toNat_inj.mp e)))).symm

theorem trimmed (x : UInt64) : (vietaTrimWord x).toNat<mask := by
  rw [trim]
  exact modBound mask_pos _

theorem cross (x y : UInt64) :
    (vietaCrossWord x y).toNat=(x.toNat*y.toNat)%mask := by
  unfold vietaCrossWord
  rw [fold_rule _ _ _ (trimmed x),trim]
  exact mulReduce _ _ _ mask_pos

theorem reduce_other {q : Nat} (h : 0<q) (a b : Nat) :
    (a+b%q)%q=(a+b)%q := by
  rw [Nat.add_comm,addReduce _ _ _ h,Nat.add_comm]

theorem joint (x y : UInt64) :
    (vietaJointWord x y).toNat=(x.toNat+y.toNat)%mask := by
  unfold vietaJointWord
  have sm := add_rule (p:=maximum) (trimmed x) (trimmed y)
  rw [sm,trim,trim]
  change ((x.toNat%mask)+(y.toNat%mask))%mask=_
  rw [addReduce _ _ _ mask_pos,reduce_other mask_pos]

theorem low_product (a b : UInt64) : (a*b).toNat=(a.toNat*b.toNat)%width :=
  UInt64.toNat_mul a b

end VietaEngine
namespace CoupledFactor
open VietaEngine
def duoUpperWord (low other : UInt64) : UInt64 :=
  vietaJointWord other (18446744073709551615-low)

end CoupledFactor
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace ChainTable
open MonotoneSubsequence
universe u v
variable {α : Type u}

theorem take_if {p : Prop} [e : Decidable p] {R : Type v} {x y : R} (h : p) :
    (if p then x else y) = x := by cases e with | isTrue _ => rfl | isFalse k => exact absurd h k
theorem skip_if {p : Prop} [e : Decidable p] {R : Type v} {x y : R} (h : ¬ p) :
    (if p then x else y) = y := by cases e with | isTrue k => exact absurd k h | isFalse _ => rfl

noncomputable def score (R : α → α → Prop) [DecidableRel R] (x : α) (xs : List α) : Nat :=
  depth R x xs

theorem split_score (R : α → α → Prop) [DecidableRel R] (x y : α) (ys : List α) :
    score R x (y::ys) =
      if R x y then (if score R x ys<score R y ys+1 then score R y ys+1 else score R x ys) else score R x ys :=
  chooseDepth R x y ys

theorem stay (R : α → α → Prop) [DecidableRel R] (x y : α) (ys : List α) :
    score R x ys ≤ score R x (y::ys) := skip R x y ys
theorem grow {R : α → α → Prop} [DecidableRel R] {x y : α} (h : R x y) (ys : List α) :
    score R y ys < score R x (y::ys) := takeStep h ys
theorem attained (R : α → α → Prop) [DecidableRel R]
    (tr : ∀ {a b c}, R a b → R b c → R a c) (x : α) (xs : List α) :
    ∃ l : List α, l.Sublist xs ∧ (x::l).Pairwise R ∧ l.length = score R x xs :=
  witness R tr x xs

theorem member {a z : α} {l : List α} : z∈a::l ↔ z=a ∨ z∈l := members
theorem unique_cons {a : α} {l : List α} : (a::l).Nodup ↔ a∉l ∧ l.Nodup := distinctCons

variable [LT α] [LE α] [DecidableLT α] [DecidableLE α]
noncomputable def tags (xs : List α) := ranks xs
theorem tag_cons (x : α) (xs : List α) :
    tags (x::xs)=(score (· < ·) x xs, score (· ≥ ·) x xs)::tags xs := rfl
theorem tag_size (xs : List α) : (tags xs).length=xs.length := by
  induction xs with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ ih

variable [Std.LawfulOrderLT α] [Std.IsLinearOrder α]
theorem tag_distinct (xs : List α) : (tags xs).Nodup := distinct xs

def Inside (r s : Nat) (p : Nat × Nat) := p.1<r ∧ p.2<s

theorem room_bound {l : List (Nat × Nat)} {r s : Nat} (nd : l.Nodup)
    (low : ∀ u ∈ l, Inside r s u) : l.length ≤ r*s := by
  have b := fit nd (box:=grid s r) (by intro u hu; exact inGrid _ _ _ _ (low u hu).1 (low u hu).2)
  rw [gridLen] at b;exact b

theorem count_subset {β : Type} {l box : List β} (nd : l.Nodup) (sub : l ⊆ box) :
    l.length ≤ box.length := fit nd sub

theorem listed (p : Nat × Nat) (l : List (Nat × Nat)) : p ∈ l ∨ p ∉ l := by
  induction l with
  | nil => exact .inr (fun h => nomatch h)
  | cons q qs ih =>
    cases ih with
    | inl z => exact .inl (.tail _ z)
    | inr z =>
      by_cases a : p.1=q.1
      · by_cases b : p.2=q.2
        · exact .inl (member.mpr (.inl (Prod.ext a b)))
        · exact .inr (fun h => (member.mp h).elim (fun e => b (congrArg Prod.snd e)) z)
      · exact .inr (fun h => (member.mp h).elim (fun e => a (congrArg Prod.fst e)) z)

theorem full_grid {xs : List α} {r s : Nat} (len : xs.length=r*s)
    (low : ∀ u ∈ tags xs, Inside r s u) (p : Nat × Nat) (good : Inside r s p) :
    p ∈ tags xs := by
  rcases listed p (tags xs) with h | h
  · exact h
  · have bad := room_bound (unique_cons.mpr ⟨h,tag_distinct xs⟩) (r:=r) (s:=s)
      (fun q hq => (member.mp hq).elim (fun e => e ▸ good) (low q))
    change (tags xs).length+1≤r*s at bad
    rw [tag_size,len] at bad
    exact absurd bad (Nat.lt_irrefl _)

end ChainTable

namespace ChainTable
open VietaEngine CoupledFactor
def chainLinkWord (mode x y : UInt64) : UInt64 :=
  if mode=0 then (if x<y then 1 else 0) else (if y≤x then 1 else 0)

def chainStepWord (cap old flag lead : UInt64) : UInt64 :=
  if old<cap then
    if flag=0 then old else if old≤lead then
      if lead<cap then lead+1 else cap
    else old
  else cap

def chainOverWord (cap old lost flag lead : UInt64) : UInt64 :=
  if lost=0 then
    if cap<old then 1 else if flag=0 then 0 else
      if cap≤lead then 1 else 0
  else 1

def chainHitWord (cap score : UInt64) : UInt64 :=
  if cap≤score then 1 else 0

def chainJoinWord (old flag : UInt64) : UInt64 :=
  if old=0 then flag else 1

def chainIndexWord (old next keep fresh : UInt64) : UInt64 :=
  if old<next then fresh else keep

def chainFreeWord (cap score : UInt64) : UInt64 :=
  if score<cap then cap-score else 0

def chainSlotWord (span i j : UInt64) : UInt64 :=
  i*span+j
def chainHighWord (r s : UInt64) : UInt64 :=
  duoUpperWord (r*s) (vietaCrossWord r s)

def chainRoomWord (r s : UInt64) : UInt64 :=
  let h:=chainHighWord r s
  if h=0 then 0 else if h=1 then if r*s=0 then 1 else 2 else 2

def chainLongWord (n r s : UInt64) : UInt64 :=
  if chainHighWord r s=0 then if r*s<n then 1 else 0 else 0

def chainSafeWord (r s i j : UInt64) : UInt64 :=
  if i<r then if j<s then if chainRoomWord r s=2 then 0 else 1 else 0 else 0
end ChainTable

namespace ChainTable
universe u
variable {α : Type u}

theorem upper {R : α → α → Prop} [DecidableRel R]
    {l xs : List α} {x : α} (part : l.Sublist xs)
    (chain : (x::l).Pairwise R) : l.length ≤ score R x xs := by
  induction part generalizing x with
  | slnil => exact Nat.zero_le _
  | @cons _ ys a _ ih => exact Nat.le_trans (ih chain) (stay R x a ys)
  | @cons_cons _ ys a _ ih =>
    cases chain with
    | cons h t => exact Nat.lt_of_le_of_lt (ih t) (grow (h a (.head _)) ys)

def Claim (R : α → α → Prop) (cap : Nat) (xs : List α) : Prop :=
  ∃ l : List α, l.Sublist xs ∧ l.Pairwise R ∧ cap<l.length

theorem claim_iff (R : α → α → Prop) [DecidableRel R]
    (tr : ∀ {a b c}, R a b → R b c → R a c) (cap : Nat) (x : α) (xs : List α) :
    Claim R cap (x::xs) ↔ cap≤score R x xs ∨ Claim R cap xs := by
  constructor
  · rintro ⟨l,s,w,h⟩
    cases s with
    | cons _ p => exact .inr ⟨l,p,w,h⟩
    | cons_cons _ p => exact .inl (Nat.le_trans (Nat.le_of_lt_succ h) (upper p w))
  · intro h
    cases h with
    | inl v =>
      obtain ⟨l,s,w,e⟩ := attained R tr x xs
      rw [←e] at v
      exact ⟨x::l,s.cons_cons _,w,Nat.succ_le_succ v⟩
    | inr v =>
      obtain ⟨l,s,w,h⟩:=v
      exact ⟨l,s.cons _,w,h⟩

theorem empty_claim (R : α → α → Prop) (cap : Nat) : ¬ Claim R cap [] := by
  rintro ⟨l,s,_,h⟩
  cases s with | slnil => exact Nat.not_lt_zero cap h

theorem score_limit {R : α → α → Prop} [DecidableRel R]
    (tr : ∀ {a b c}, R a b → R b c → R a c)
    {xs : List α} {cap : Nat} (quiet : ¬ Claim R cap xs) (z : α) :
    score R z xs ≤ cap := by
  obtain ⟨l,s,w,e⟩:=attained R tr z xs
  cases w with
  | cons _ t =>
    rw [←e]
    exact Nat.le_of_not_gt (fun h => quiet ⟨l,s,t,h⟩)

theorem score_irrelevant {R : α → α → Prop} [DecidableRel R] {x y : α}
    (no : ¬ R x y) (ys : List α) : score R x (y::ys)=score R x ys := by
  rw [split_score,skip_if no]

theorem score_bound {R : α → α → Prop} [DecidableRel R] {x y : α}
    {ys : List α} {n : Nat}
    (left : score R x ys ≤ n) (right : R x y → score R y ys < n) :
    score R x (y::ys) ≤ n := by
  rw [split_score]
  cases (inferInstance : Decidable (R x y)) with
  | isFalse h => rw [skip_if h];exact left
  | isTrue h =>
    rw [take_if h]
    by_cases v : score R x ys<score R y ys+1
    · rw [take_if v];exact right h
    · rw [skip_if v];exact left

def Avoid [LT α] [LE α] (r s : Nat) (xs : List α) : Prop :=
  ¬ Claim (· < ·) r xs ∧ ¬ Claim (· ≥ ·) s xs

theorem low_tags [LT α] [LE α] [DecidableLT α] [DecidableLE α]
    (lt : ∀ {a b c : α}, a<b → b<c → a<c)
    (ge : ∀ {a b c : α}, a≥b → b≥c → a≥c)
    {r s : Nat} {xs : List α} (h : Avoid r s xs) : ∀ p ∈ tags xs, Inside r s p := by
  induction xs with
  | nil => intro p hp;cases hp
  | cons a xs ih =>
    have u:=claim_iff (· < ·) lt r a xs
    have d:=claim_iff (· ≥ ·) ge s a xs
    intro p hp
    rw [tag_cons] at hp
    rcases member.mp hp with he | t
    · rw [he]
      exact ⟨Nat.lt_of_not_ge (fun z => h.1 (u.mpr (.inl z))), Nat.lt_of_not_ge (fun z => h.2 (d.mpr (.inl z)))⟩
    · exact ih ⟨fun z => h.1 (u.mpr (.inr z)),fun z => h.2 (d.mpr (.inr z))⟩ p t

end ChainTable

namespace ChainTable
open WilsonWords VietaEngine WordRecoveryBasis
def clip (c a : Nat) := if a<c then a else c
def choose (f : UInt64) (a b : Nat) :=
  if f=0 then a else if a<b+1 then b+1 else a
def lamp (p : Prop) [Decidable p] : UInt64 := if p then 1 else 0
theorem lit {p : Prop} [Decidable p] : lamp p=1 ↔ p := by
  unfold lamp
  by_cases h : p
  · rw [take_if h];exact ⟨fun _ => h,fun _ => rfl⟩
  · rw [skip_if h];exact ⟨fun v => absurd v (by decide),fun v => absurd v h⟩
theorem dark {p : Prop} [Decidable p] : lamp p=0 ↔ ¬p := by
  unfold lamp
  by_cases h : p
  · rw [take_if h];exact ⟨fun v => absurd v (by decide),fun v => absurd h v⟩
  · rw [skip_if h];exact ⟨fun _ => h,fun _ => rfl⟩
theorem lamp_same {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    lamp p=lamp q := by
  by_cases hp : p
  · exact (lit.mpr hp).trans (lit.mpr (h.mp hp)).symm
  · exact (dark.mpr hp).trans (dark.mpr (fun z => hp (h.mpr z))).symm
theorem no_light {p : Prop} [Decidable p] : lamp p≠0 ↔ p := by
  constructor
  · intro a; by_cases h : p
    · exact h
    · exact absurd (dark.mpr h) a
  · intro a v;exact (dark.mp v) a

theorem clip_left {a c : Nat} (h : a<c) : clip c a=a := take_if h
theorem clip_right {a c : Nat} (h : c≤a) : clip c a=c := skip_if (Nat.not_lt_of_ge h)
theorem clip_cap (a c : Nat) : clip c a≤c := by
  cases Nat.lt_or_ge a c with
  | inl h => rw [clip_left h];exact Nat.le_of_lt h
  | inr h => rw [clip_right h];exact Nat.le_refl _
theorem clip_le (a c : Nat) : clip c a≤a := by
  cases Nat.lt_or_ge a c with
  | inl h => rw [clip_left h];exact Nat.le_refl _
  | inr h => rw [clip_right h];exact h
theorem clip_exact {c n : Nat} : clip c n=n ↔ n≤c := by
  constructor
  · intro e;exact Nat.le_trans (Nat.le_of_eq e.symm) (clip_cap n c)
  · intro h
    cases Nat.lt_or_ge n c with
    | inl z => exact clip_left z
    | inr z => exact (clip_right z).trans (Nat.le_antisymm z h)
theorem clip_lower {c i n : Nat} (h : i≤c) : i≤clip c n ↔ i≤n := by
  constructor
  · intro hi;exact Nat.le_trans hi (clip_le n c)
  · intro z
    cases Nat.lt_or_ge n c with
    | inl v => rw [clip_left v];exact z
    | inr v => rw [clip_right v];exact h
theorem clip_mono {a b : Nat} (h : a≤b) (c : Nat) : clip c a≤clip c b :=
  (clip_lower (clip_cap a c)).mpr (Nat.le_trans (clip_le a c) h)
theorem clip_idem (a c : Nat) : clip c (clip c a)=clip c a := clip_exact.mpr (clip_cap a c)
theorem choose_le {f : UInt64} {a b c : Nat} :
    choose f a b≤c ↔ a≤c ∧ (f≠0 → b<c) := by
  unfold choose
  by_cases h : f=0
  · rw [take_if h]
    exact ⟨fun p => ⟨p,fun no => absurd h no⟩,fun p => p.1⟩
  · rw [skip_if h]
    by_cases q : a<b+1
    · rw [take_if q];exact ⟨fun p => ⟨Nat.le_trans (Nat.le_of_lt q) p,fun _ => p⟩,fun p => p.2 h⟩
    · rw [skip_if q]
      exact ⟨fun p => ⟨p,fun _ => Nat.le_trans (Nat.le_of_not_gt q) p⟩,fun p => p.1⟩
theorem always_stay (f : UInt64) (a b : Nat) : a ≤ choose f a b :=
  (choose_le.mp (Nat.le_refl (choose f a b))).1
theorem selected {f : UInt64} {a b c : Nat} :
    c<choose f a b ↔ c<a ∨ (f≠0 ∧ c≤b) := by
  constructor
  · intro h
    cases Nat.lt_or_ge c a with
    | inl t => exact .inl t
    | inr t =>
      by_cases e : f=0
      · exact absurd (choose_le.mpr ⟨t,fun z => absurd e z⟩) (Nat.not_le_of_lt h)
      · exact .inr ⟨e,Nat.le_of_not_gt (fun z => absurd (choose_le.mpr ⟨t,fun _ => z⟩) (Nat.not_le_of_lt h))⟩
  · intro h
    exact Nat.lt_of_not_ge (fun z => h.elim
      (fun p => Nat.not_le_of_lt p (choose_le.mp z).1)
      (fun p => Nat.not_le_of_lt ((choose_le.mp z).2 p.1) p.2))

theorem shadow_successor {v c : UInt64} {n : Nat}
    (h : v.toNat=clip c.toNat n) :
    (if v<c then v+1 else c).toNat=clip c.toNat (n+1) := by
  cases Nat.lt_or_ge n c.toNat with
  | inl t =>
    rw [clip_left t] at h
    have e : v<c := Nat.lt_of_le_of_lt (Nat.le_of_eq h) t
    have w : n+1<width:=Nat.lt_of_le_of_lt t (word_bound c)
    rw [take_if e,word_plus,h,show (1:UInt64).toNat=1 from rfl,modSmall w,clip_exact.mpr t]
  | inr t =>
    rw [clip_right t] at h
    have no : ¬v<c:=Nat.not_lt_of_ge (Nat.le_of_eq h.symm)
    rw [skip_if no,clip_right (Nat.le_trans t (Nat.le_succ n))]

theorem clipped_step {c u v : UInt64} (f : UInt64) {a b : Nat}
    (hu : u.toNat=clip c.toNat a) (hv : v.toNat=clip c.toNat b) :
    (chainStepWord c u f v).toNat=clip c.toNat (choose f a b) := by
  unfold chainStepWord
  cases Nat.lt_or_ge a c.toNat with
  | inr t =>
    rw [clip_right t] at hu
    have no : ¬u<c:=Nat.not_lt_of_ge (Nat.le_of_eq hu.symm)
    rw [skip_if no,clip_right (Nat.le_trans t (always_stay f a b))]
  | inl t =>
    rw [clip_left t] at hu
    have old : u<c:=Nat.lt_of_le_of_lt (Nat.le_of_eq hu) t
    rw [take_if old]
    unfold choose
    by_cases p : f=0
    · rw [take_if p,take_if p,hu,clip_left t]
    · rw [skip_if p,skip_if p]
      have same : u≤v ↔ a<b+1 := by
        change u.toNat≤v.toNat ↔ a<b+1
        rw [hu,hv]
        exact (clip_lower (Nat.le_of_lt t)).trans ⟨Nat.succ_le_succ,Nat.le_of_lt_succ⟩
      by_cases q : u≤v
      · rw [take_if q,take_if (same.mp q)];exact shadow_successor hv
      · rw [skip_if q,skip_if (fun z => q (same.mpr z)),hu,clip_left t]

end ChainTable

namespace ChainTable
open WilsonWords CoinArithmetic

theorem raw_step (c u f v : UInt64) :
    (chainStepWord c u f v).toNat=clip c.toNat (choose f u.toNat v.toNat) := by
  unfold chainStepWord
  cases Nat.lt_or_ge u.toNat c.toNat with
  | inr t =>
    rw [skip_if (show ¬u<c from Nat.not_lt_of_ge t),clip_right (Nat.le_trans t (always_stay ..))]
  | inl t =>
    rw [take_if (show u<c from t)]
    unfold choose
    by_cases p : f=0
    · rw [take_if p,take_if p,clip_left t]
    · rw [skip_if p,skip_if p]
      by_cases q : u≤v
      · rw [take_if q,take_if (show u.toNat<v.toNat+1 from Nat.succ_le_succ q)]
        cases Nat.lt_or_ge v.toNat c.toNat with
        | inl a => exact shadow_successor (clip_left a).symm
        | inr a =>
          rw [skip_if (show ¬v<c from Nat.not_lt_of_ge a),clip_right (Nat.le_trans a (Nat.le_succ _))]
      · rw [skip_if q,skip_if (show ¬u.toNat<v.toNat+1 from fun z => q (Nat.le_of_lt_succ z)),clip_left t]

theorem over_lamp (c u k f v : UInt64) :
    chainOverWord c u k f v = lamp (k≠0 ∨ c.toNat<u.toNat ∨ (f≠0 ∧ c.toNat≤v.toNat)) := by
  unfold chainOverWord
  symm
  by_cases z : k=0
  · rw [take_if z]
    by_cases h : c<u
    · rw [take_if h];exact lit.mpr (.inr (.inl h))
    · rw [skip_if h]
      by_cases x : f=0
      · rw [take_if x]
        exact dark.mpr (fun bad => bad.elim (fun a => a z) (fun a => a.elim h (fun a => a.1 x)))
      · rw [skip_if x]
        by_cases q : c≤v
        · rw [take_if q];exact lit.mpr (.inr (.inr ⟨x,q⟩))
        · rw [skip_if q]
          exact dark.mpr (fun bad => bad.elim (fun a => a z) (fun a => a.elim h (fun a => q a.2)))
  · rw [skip_if z];exact lit.mpr (.inl z)

theorem over_rule (c u k f v : UInt64) :
    chainOverWord c u k f v = lamp (k≠0 ∨ c.toNat<choose f u.toNat v.toNat) := by
  rw [over_lamp]
  exact lamp_same ⟨fun h => h.elim Or.inl (fun w => .inr (selected.mpr w)),
    fun h => h.elim Or.inl (fun w => .inr (selected.mp w))⟩

abbrev Words := UInt64 × UInt64
def feed (c : UInt64) (s d : Words) : Words :=
  (chainStepWord c s.1 d.1 d.2,chainOverWord c s.1 s.2 d.1 d.2)

def Report (c k : UInt64) (n : Nat) (s : Words) : Prop :=
  s.1.toNat=clip c.toNat n ∧ s.2=lamp (k≠0 ∨ c.toNat<n)

theorem first_report (c : UInt64) (s d : Words) :
    Report c s.2 (choose d.1 s.1.toNat d.2.toNat) (feed c s d) :=
  ⟨raw_step ..,over_rule ..⟩

theorem carry_report {c k : UInt64} {s : Words} {a b : Nat} {v : UInt64} (f : UInt64)
    (hu : Report c k a s) (hv : v.toNat=clip c.toNat b) :
    Report c k (choose f a b) (feed c s (f,v)) := by
  refine ⟨clipped_step f hu.1 hv,?_⟩
  change chainOverWord c s.1 s.2 f v = _
  rw [over_lamp,hu.2]
  apply lamp_same
  have top : ¬c.toNat<s.1.toNat := Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq hu.1) (clip_cap _ _))
  have test : c.toNat≤v.toNat ↔ c.toNat≤b:=by rw [hv]; exact clip_lower (Nat.le_refl _)
  constructor
  · intro h
    rcases h with z | z | ⟨e,z⟩
    · exact (no_light.mp z).elim Or.inl (fun y => .inr (selected.mpr (.inl y)))
    · exact absurd z top
    · exact .inr (selected.mpr (.inr ⟨e,test.mp z⟩))
  · intro h
    cases h with
    | inl a => exact .inl (no_light.mpr (.inl a))
    | inr a =>
      cases selected.mp a with
      | inl z => exact .inl (no_light.mpr (.inr z))
      | inr z => exact .inr (.inr ⟨z.1,test.mpr z.2⟩)

theorem clip_choose (c f : UInt64) (a b : Nat) :
    clip c.toNat (choose f a (clip c.toNat b))=clip c.toNat (choose f a b) := by
  apply Nat.le_antisymm
  · apply clip_mono
    apply choose_le.mpr
    exact ⟨always_stay ..,fun h => Nat.lt_of_le_of_lt (clip_le ..)
      ((choose_le.mp (Nat.le_refl (choose f a b))).2 h)⟩
  · cases Nat.lt_or_ge b c.toNat with
    | inl v => rw [clip_left v]; exact Nat.le_refl _
    | inr v =>
      by_cases p : f=0
      · unfold choose;rw [take_if p,take_if p];exact Nat.le_refl _
      · have z : c.toNat<choose f a (clip c.toNat b):=
          selected.mpr (.inr ⟨p,(clip_lower (Nat.le_refl _)).mpr v⟩)
        rw [clip_right (Nat.le_of_lt z)]
        exact clip_cap ..

theorem carry_raw {c k : UInt64} {s : Words} {a : Nat} (d : Words)
    (hu : Report c k a s) :
    Report c k (choose d.1 a d.2.toNat) (feed c s d) := by
  have z:=first_report c s d
  constructor
  · rw [z.1,hu.1]
    have h : clip c.toNat (choose d.1 (clip c.toNat a) d.2.toNat) =
        clip c.toNat (choose d.1 a d.2.toNat) := by
      cases Nat.lt_or_ge a c.toNat with
      | inl t => rw [clip_left t]
      | inr t =>
        rw [clip_right t,clip_right (always_stay ..),clip_right (Nat.le_trans t (always_stay ..))]
    exact h
  · rw [z.2,hu.2]
    apply lamp_same
    constructor
    · intro h
      cases h with
      | inl y => exact (no_light.mp y).elim Or.inl (fun t => .inr (selected.mpr (.inl t)))
      | inr y =>
        exact .inr (selected.mpr ((selected.mp y).elim
          (fun v => .inl (Nat.lt_of_lt_of_le v (Nat.le_trans (Nat.le_of_eq hu.1) (clip_le ..)))) Or.inr))
    · intro h
      cases h with
      | inl a => exact .inl (no_light.mpr (.inl a))
      | inr a =>
        cases selected.mp a with
        | inl t => exact .inl (no_light.mpr (.inr t))
        | inr t => exact .inr (selected.mpr (.inr t))

def exactStep (n : Nat) (d : Words) := choose d.1 n d.2.toNat
def live (c : UInt64) (s : Words) (d : Nat → Words) := trajectory (feed c) s d
def intent (s : Words) (d : Nat → Words) := trajectory exactStep s.1.toNat d

theorem all_times (c : UInt64) (s : Words) (d : Nat → Words) (n : Nat) :
    Report c s.2 (intent s d (n+1)) (live c s d (n+1)) := by
  induction n with
  | zero => exact first_report c s (d 0)
  | succ n ih => exact carry_raw (d (n+1)) ih

theorem faithful_iff {c k : UInt64} {n : Nat} {s : Words} (h : Report c k n s) :
    s.1.toNat=n ↔ n≤c.toNat := by rw [h.1];exact clip_exact
theorem alarm_free_iff {c k : UInt64} {n : Nat} {s : Words} (h : Report c k n s) :
    s.2=0 ↔ k=0 ∧ s.1.toNat=n := by
  rw [h.2]
  constructor
  · intro e; have no:=dark.mp e
    by_cases v : k=0
    · exact ⟨v,(faithful_iff h).mpr (Nat.le_of_not_gt (fun z => no (.inr z)))⟩
    · exact absurd (.inl v) no
  · intro e
    exact dark.mpr (fun p => p.elim (fun z => z e.1) (Nat.not_lt_of_ge ((faithful_iff h).mp e.2)))

theorem reported_hit {c k : UInt64} {n : Nat} {s : Words} (h : Report c k n s) :
    chainHitWord c s.1=1 ↔ c.toNat≤n :=
  lit.trans (by change c.toNat≤s.1.toNat ↔ c.toNat≤n;rw [h.1];exact clip_lower (Nat.le_refl _))

theorem hidden_excess :
    Report 1 0 2 (1,1) ∧ Report 1 0 3 (1,1) ∧ (2:Nat)≠3 :=
  ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,by decide⟩

end ChainTable

namespace ChainTable
open WilsonWords CoinArithmetic

theorem credit (c u : UInt64) :
    (chainFreeWord c u).toNat+clip c.toNat u.toNat=c.toNat := by
  unfold chainFreeWord
  by_cases q : u<c
  · rw [take_if q,difference c u (Nat.le_of_lt q),clip_left (show u.toNat<c.toNat from q)]
    exact nsub_add (Nat.le_of_lt q)
  · rw [skip_if q,show (0:UInt64).toNat=0 from rfl, Nat.zero_add,clip_right (show c.toNat≤u.toNat from Nat.le_of_not_gt q)]

def debit (c : UInt64) (s d : Words) : Nat :=
  clip c.toNat (exactStep s.1.toNat d) - clip c.toNat s.1.toNat

def Charge (c : UInt64) (s d t : Words) : Prop :=
  t.1.toNat≤c.toNat ∧
  (chainFreeWord c t.1).toNat + debit c s d=(chainFreeWord c s.1).toNat

def Invoice (c : UInt64) (s d t : Words) : Prop :=
  Charge c s d t ∧ t.2=lamp (s.2≠0 ∨ c.toNat<exactStep s.1.toNat d)

theorem debit_law (c : UInt64) (s d : Words) :
    debit c s d + clip c.toNat s.1.toNat=clip c.toNat (exactStep s.1.toNat d) :=
  nsub_add (clip_mono (always_stay ..) _)

theorem cancel_right {x y w : Nat} (h : x+w=y+w) : x=y :=
  Nat.le_antisymm (nadd_le_cancel w (Nat.le_of_eq h)) (nadd_le_cancel w (Nat.le_of_eq h.symm))

theorem charge_iff (c : UInt64) (s d t : Words) :
    Charge c s d t ↔ t.1.toNat=clip c.toNat (exactStep s.1.toNat d) := by
  have ht:=credit c t.1
  have hs:=credit c s.1
  have e:=debit_law c s d
  constructor
  · rintro ⟨le,k⟩
    rw [clip_exact.mpr le] at ht
    rw [←k,Nat.add_assoc,e] at hs
    exact cancel_right ((Nat.add_comm ..).trans (ht.trans (hs.symm.trans (Nat.add_comm ..))))
  · intro eq
    have le:=Nat.le_trans (Nat.le_of_eq eq) (clip_cap _ _)
    rw [clip_exact.mpr le,eq,←e,←Nat.add_assoc] at ht
    exact ⟨le,cancel_right (ht.trans hs.symm)⟩

theorem report_unique {c k : UInt64} {n : Nat} {s t : Words}
    (a : Report c k n s) (b : Report c k n t) : s=t :=
  Prod.ext (UInt64.toNat_inj.mp (a.1.trans b.1.symm)) (a.2.trans b.2.symm)

theorem invoice_iff (c : UInt64) (s d t : Words) : Invoice c s d t ↔ t=feed c s d := by
  have f:=first_report c s d
  constructor
  · intro i
    exact report_unique (k:=s.2) (n:=exactStep s.1.toNat d) (c:=c)
      ⟨(charge_iff c s d t).mp i.1,i.2⟩ f
  · intro h
    rw [h];exact ⟨(charge_iff ..).mpr f.1,f.2⟩

theorem invoices_iff (c : UInt64) (s : Words) (d t : Nat → Words) :
    (t 0=s ∧ ∀ n, Invoice c (t n) (d n) (t (n+1))) ↔
      ∀ n, t n=live c s d n := by
  constructor
  · intro cert n
    induction n with
    | zero => exact cert.1
    | succ n ih =>
      rw [(invoice_iff ..).mp (cert.2 n),ih]
      rfl
  · intro e; refine ⟨e 0,fun n => (invoice_iff ..).mpr ?_⟩
    rw [e n,e (n+1)];rfl

def paid (c : UInt64) (s : Words) (d : Nat → Words) : Nat → Nat
  | 0 => 0
  | n+1 => debit c (live c s d n) (d n) + paid c s d n

theorem telescope (c : UInt64) (s : Words) (d : Nat → Words) (n : Nat) :
    (chainFreeWord c (live c s d n).1).toNat + paid c s d n=(chainFreeWord c s.1).toNat := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have i:=((invoices_iff c s d (live c s d)).mpr (fun _ => rfl)).2 n
    rw [paid,←Nat.add_assoc,i.1.2,ih]

theorem total_budget (c : UInt64) (s : Words) (d : Nat → Words) (n : Nat) :
    paid c s d n + clip c.toNat s.1.toNat ≤ c.toNat := by
  have h:=credit c s.1
  rw [←telescope c s d n,Nat.add_assoc] at h
  exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h)

theorem pointer {c : UInt64} {s d : Words} (old fresh : UInt64)
    (ok : s.1.toNat≤c.toNat) :
    chainIndexWord s.1 (feed c s d).1 old fresh =
      if 0<debit c s d then fresh else old := by
  have h:=debit_law c s d
  rw [clip_exact.mpr ok] at h
  have k : debit c s d+s.1.toNat=(feed c s d).1.toNat := h.trans (first_report c s d).1.symm
  unfold chainIndexWord
  cases Nat.eq_zero_or_pos (debit c s d) with
  | inl t =>
    rw [t,Nat.zero_add] at k
    rw [skip_if (show ¬s.1<(feed c s d).1 from Nat.not_lt_of_ge (Nat.le_of_eq k.symm)),
        skip_if (show ¬0<debit c s d from Nat.not_lt_of_ge (Nat.le_of_eq t))]
  | inr t =>
    have g:=Nat.add_lt_add_right t s.1.toNat
    rw [Nat.zero_add,k] at g
    rw [take_if (show s.1<(feed c s d).1 from g),take_if t]

end ChainTable

namespace ChainTable

def Matching (m : UInt64) (R : Nat → Nat → Prop) : Prop :=
  ∀ x y : UInt64, chainLinkWord m x y≠0 ↔ R x.toNat y.toNat

theorem up_matches : Matching 0 (· < ·) := by
  intro x y
  unfold chainLinkWord;rw [take_if rfl]
  exact no_light (p:=x<y)

theorem down_matches {m : UInt64} (h : m≠0) : Matching m (· ≥ ·) := by
  intro x y
  unfold chainLinkWord;rw [skip_if h]
  exact no_light (p:=y≤x)

def readings (xs : List UInt64) := xs.map UInt64.toNat

noncomputable def table (m c : UInt64) (xs : List UInt64) : UInt64 → Words :=
  List.rec (motive:=fun _ : List UInt64 => UInt64 → Words)
    (fun _ => (0,0))
    (fun y _ t x => feed c (t x) (chainLinkWord m x y,(t y).1)) xs

theorem row (m c x y : UInt64) (ys : List UInt64) :
    table m c (y::ys) x=feed c (table m c ys x)
      (chainLinkWord m x y,(table m c ys y).1) := rfl

theorem read_next (y : UInt64) (ys : List UInt64) :
    readings (y::ys)=y.toNat :: readings ys := rfl

theorem score_as_max {m : UInt64} {R : Nat → Nat → Prop} [DecidableRel R]
    (ok : Matching m R) (x y : UInt64) (ys : List UInt64) :
    score R x.toNat (readings (y::ys)) =
      choose (chainLinkWord m x y) (score R x.toNat (readings ys)) (score R y.toNat (readings ys)) := by
  rw [read_next, split_score]
  unfold choose
  by_cases h : chainLinkWord m x y=0
  · rw [take_if h,skip_if (show ¬R x.toNat y.toNat from fun z => ((ok x y).mpr z) h)]
  · rw [skip_if h,take_if ((ok x y).mp h)]

theorem table_law {m : UInt64} {R : Nat → Nat → Prop} [DecidableRel R]
    (ok : Matching m R) (c x : UInt64) (xs : List UInt64) :
    Report c 0 (score R x.toNat (readings xs)) (table m c xs x) := by
  induction xs generalizing x with
  | nil =>
    change Report c 0 0 (0,0)
    exact ⟨(clip_exact.mpr (Nat.zero_le _)).symm,
      (dark.mpr (fun z => z.elim (fun h => h rfl) (Nat.not_lt_zero _))).symm⟩
  | cons y ys ih =>
    rw [row,score_as_max ok]
    exact carry_report _ (ih x) (ih y).1

noncomputable def scan (m c : UInt64) : List UInt64 → UInt64
  | [] => 0
  | x::xs => chainJoinWord (chainHitWord c (table m c xs x).1) (scan m c xs)

theorem join_hit {c k : UInt64} {s : Words} {n : Nat}
    (h : Report c k n s) (z : UInt64) :
    chainJoinWord (chainHitWord c s.1) z=1 ↔ c.toNat≤n ∨ z=1 := by
  unfold chainJoinWord
  cases Nat.lt_or_ge n c.toNat with
  | inl l =>
    have v : chainHitWord c s.1=0:=(dark (p:=c≤s.1)).mpr
      (fun p => Nat.not_le_of_lt l ((reported_hit h).mp ((lit (p:=c≤s.1)).mpr p)))
    rw [take_if v]
    exact ⟨Or.inr, fun t => t.resolve_left (Nat.not_le_of_lt l)⟩
  | inr l =>
    rw [(reported_hit h).mpr l,skip_if (show (1:UInt64)≠0 by decide)]
    exact ⟨fun _ => .inl l,fun _ => rfl⟩

theorem scan_iff {m : UInt64} {R : Nat → Nat → Prop} [DecidableRel R]
    (ok : Matching m R) (tr : ∀ {a b c}, R a b → R b c → R a c)
    (c : UInt64) (xs : List UInt64) :
    scan m c xs=1 ↔ Claim R c.toNat (readings xs) := by
  induction xs with
  | nil =>
    rw [scan]
    exact ⟨fun e => absurd e (by decide),fun v => absurd v (empty_claim R c.toNat)⟩
  | cons x xs ih =>
    rw [scan,read_next]
    exact (join_hit (table_law ok c x xs) _).trans
      ((or_congr Iff.rfl ih).trans (claim_iff R tr _ _ _).symm)

theorem rise_correct (c : UInt64) (xs : List UInt64) :
    scan 0 c xs=1 ↔ Claim (· < ·) c.toNat (readings xs) :=
  scan_iff up_matches Nat.lt_trans c xs
theorem fall_correct (c : UInt64) (xs : List UInt64) :
    scan 1 c xs=1 ↔ Claim (· ≥ ·) c.toNat (readings xs) :=
  scan_iff (down_matches (by decide)) (fun a b => Nat.le_trans b a) c xs

theorem reading_size (xs : List UInt64) : (readings xs).length=xs.length := by
  induction xs with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ ih

theorem lawful : Std.LawfulOrderLT Nat := ⟨fun _ _ =>
  ⟨fun p => ⟨Nat.le_of_lt p, Nat.not_le_of_lt p⟩,fun p => Nat.lt_of_not_ge p.2⟩⟩
theorem linear : Std.IsLinearOrder Nat where
  le_refl := Nat.le_refl
  le_trans := fun _ _ _ a b => Nat.le_trans a b
  le_antisymm := fun _ _ a b => Nat.le_antisymm a b
  le_total := Nat.le_total

theorem distinct_strict {xs : List UInt64} (nd : (readings xs).Nodup)
    {r s : UInt64} (long : r.toNat*s.toNat<xs.length) :
    (scan 0 r xs=1 ∧ Claim (· < ·) r.toNat (readings xs)) ∨
    (scan 1 s xs=1 ∧ Claim (· > ·) s.toNat (readings xs)) := by
  letI : Std.LawfulOrderLT Nat:=lawful
  letI : Std.IsLinearOrder Nat:=linear
  rw [←reading_size] at long
  obtain ⟨l,e,h | h⟩:=MonotoneSubsequence.strict (readings xs) nd r.toNat s.toNat long
  · have c : Claim (· < ·) r.toNat (readings xs):=⟨l,e,h.1,h.2⟩
    exact .inl ⟨(rise_correct r xs).mpr c,c⟩
  · have weaken : ∀ l : List Nat, l.Pairwise (· > ·) → l.Pairwise (· ≥ ·) := by
      intro q z
      induction z with
      | nil => exact .nil
      | cons h _ ih => exact .cons (fun x hx => Nat.le_of_lt (h x hx)) ih
    exact .inr ⟨(fall_correct s xs).mpr ⟨l,e,weaken l h.1,h.2⟩,⟨l,e,h.1,h.2⟩⟩

theorem machine_choice (r s : UInt64) (xs : List UInt64)
    (long : r.toNat*s.toNat<xs.length) : scan 0 r xs=1 ∨ scan 1 s xs=1 := by
  letI : Std.LawfulOrderLT Nat:=lawful
  letI : Std.IsLinearOrder Nat:=linear
  rw [←reading_size] at long
  obtain ⟨l,e,h | h⟩:=MonotoneSubsequence.erdosSzekeres (readings xs) r.toNat s.toNat long
  · exact .inl ((rise_correct r xs).mpr ⟨l,e,h.1,h.2⟩)
  · exact .inr ((fall_correct s xs).mpr ⟨l,e,h.1,h.2⟩)

end ChainTable

namespace ChainTable
open CoinArithmetic WilsonWords VietaEngine WordRecoveryBasis
theorem unavailable {R : Nat → Nat → Prop} [DecidableRel R] {x : Nat} {xs : List Nat}
    (no : ∀ y ∈ xs, ¬ R x y) : score R x xs=0 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [score_irrelevant (no y (.head _))]
    exact ih (fun z hz => no z (.tail _ hz))

theorem relax {r s : Nat} {xs : List Nat} (h : Avoid r s xs) : Avoid (r+1) s xs := by
  refine ⟨?_,h.2⟩
  rintro ⟨l,u,v,z⟩
  exact h.1 ⟨l,u,v,Nat.lt_trans (Nat.lt_succ_self _) z⟩

theorem attach {r s : Nat} {x : Nat} {xs : List Nat} (h : Avoid r s xs)
    (u : score (· < ·) x xs < r) (d : score (· ≥ ·) x xs < s) : Avoid r s (x::xs) := by
  constructor
  · intro a
    exact ((claim_iff (· < ·) Nat.lt_trans r x xs).mp a).elim (Nat.not_le_of_lt u) h.1
  · intro a
    exact ((claim_iff (· ≥ ·) (fun a b => Nat.le_trans b a) s x xs).mp a).elim (Nat.not_le_of_lt d) h.2

def prefixGroup (f : Nat → Nat) (xs : List Nat) : Nat → List Nat
  | 0 => xs
  | k+1 => f k :: prefixGroup f xs k

theorem group_length (f : Nat → Nat) (xs : List Nat) (k : Nat) :
    (prefixGroup f xs k).length=xs.length+k := by
  induction k with | zero => rfl | succ _ ih => exact congrArg Nat.succ ih

theorem group_member (f : Nat → Nat) (xs : List Nat) (k z : Nat)
    (h : z ∈ prefixGroup f xs k) : z ∈ xs ∨ ∃ i, i<k ∧ z=f i := by
  induction k with
  | zero => exact .inl h
  | succ k ih =>
    cases member.mp h with
    | inl t => exact .inr ⟨k,Nat.lt_succ_self _,t⟩
    | inr t =>
      cases ih t with
      | inl a => exact .inl a
      | inr a =>
        obtain ⟨i,u,v⟩:=a
        exact .inr ⟨i,Nat.lt_succ_of_lt u,v⟩

theorem group_unique {f : Nat → Nat} {xs : List Nat} {k hi : Nat}
    (nd : xs.Nodup) (bound : ∀ y ∈ xs, hi≤y)
    (gap : ∀ i, i<k → f i<hi) (strict : ∀ i j, i<j → j<k → f i<f j) :
    (prefixGroup f xs k).Nodup := by
  induction k with
  | zero => exact nd
  | succ k ih =>
    refine unique_cons.mpr ⟨?_,ih (fun i a => gap i (Nat.lt_succ_of_lt a))
      (fun i j a b => strict i j a (Nat.lt_succ_of_lt b))⟩
    intro h
    cases group_member _ _ _ _ h with
    | inl a => exact Nat.not_le_of_lt (gap k (Nat.lt_succ_self k)) (bound _ a)
    | inr a =>
      obtain ⟨i,t,e⟩:=a
      exact Nat.ne_of_gt (strict i k t (Nat.lt_succ_self k)) e

theorem group_limit {r s hi : Nat} {xs : List Nat} {f : Nat → Nat}
    (tail : Avoid r s xs) (bound : ∀ y ∈ xs, hi≤y)
    (gap : ∀ i, i<s → f i<hi) (mono : ∀ i j, i<j → j<s → f i≤f j)
    (k : Nat) (small : k≤s) :
    Avoid (r+1) s (prefixGroup f xs k) ∧
    ∀ x, x<hi → (∀ i, i<k → f i≤x) →
      score (· < ·) x (prefixGroup f xs k)≤r ∧ score (· ≥ ·) x (prefixGroup f xs k)≤k := by
  induction k with
  | zero =>
    refine ⟨relax tail, fun x a _ => ⟨score_limit (R:=fun a b : Nat => a<b) Nat.lt_trans tail.1 x,?_⟩⟩
    have h : score (· ≥ ·) x xs=0:=
      unavailable (fun y hy => Nat.not_le_of_lt (Nat.lt_of_lt_of_le a (bound y hy)))
    exact Nat.le_of_eq h
  | succ k ih =>
    obtain ⟨quiet,ih⟩:=ih (Nat.le_of_succ_le small)
    have h:=ih (f k) (gap k small) (fun i u => mono i k u small)
    refine ⟨attach quiet (Nat.succ_le_succ h.1) (Nat.lt_of_le_of_lt h.2 small),?_⟩
    intro x g q
    obtain ⟨up,down⟩:=ih x g (fun i u => q i (Nat.lt_succ_of_lt u))
    rw [prefixGroup]
    exact ⟨score_bound up (fun p => absurd p (Nat.not_lt_of_ge (q k (Nat.lt_succ_self k)))),
      score_bound (Nat.le_succ_of_le down) (fun _ => Nat.succ_le_succ h.2)⟩

def layers (f : Nat → Nat) (stride s : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | r+1,b => prefixGroup (fun j => b+f j) (layers f stride s r (b+stride)) s

theorem layer_size (f : Nat → Nat) (stride s r b : Nat) :
    (layers f stride s r b).length=r*s := by
  induction r generalizing b with
  | zero => exact (Nat.zero_mul _).symm
  | succ r ih => rw [layers,group_length,ih,Nat.succ_mul]

theorem layer_window {f : Nat → Nat} {stride s : Nat}
    (h : ∀ j, j<s → f j<stride) (r b : Nat) (y : Nat) (hy : y ∈ layers f stride s r b) :
    b≤y ∧ y<b+r*stride := by
  induction r generalizing b with
  | zero => cases hy
  | succ r ih =>
    rw [layers] at hy
    rw [Nat.succ_mul,Nat.add_comm (r*stride) stride,←Nat.add_assoc]
    cases group_member _ _ _ _ hy with
    | inl a =>
      have t:=ih _ a
      exact ⟨Nat.le_trans (Nat.le_add_right ..) t.1,t.2⟩
    | inr a =>
      obtain ⟨i,j,e⟩:=a
      rw [e]
      exact ⟨Nat.le_add_right .., Nat.lt_of_lt_of_le (Nat.add_lt_add_left (h i j) _) (Nat.le_add_right ..)⟩

theorem layer_avoid {f : Nat → Nat} {stride s : Nat}
    (h : ∀ j, j<s → f j<stride) (m : ∀ i j, i<j → j<s → f i≤f j) (r b : Nat) :
    Avoid r s (layers f stride s r b) := by
  induction r generalizing b with
  | zero => exact ⟨empty_claim _ _,empty_claim _ _⟩
  | succ r ih =>
    exact (group_limit (ih (b+stride)) (fun y v => (layer_window h r _ y v).1)
      (f:=fun i => b+f i) (fun i v => Nat.add_lt_add_left (h i v) _)
      (fun i j v w => Nat.add_le_add_left (m i j v w) _) s (Nat.le_refl _)).1

theorem layer_distinct (s r b : Nat) : (layers id s s r b).Nodup := by
  induction r generalizing b with
  | zero => exact .nil
  | succ r ih =>
    exact group_unique (ih (b+s))
      (fun y v => (layer_window (f:=id) (stride:=s) (fun _ a => a) r _ y v).1)
      (f:=fun i => b+id i) (fun i v => Nat.add_lt_add_left v _)
      (fun i j v _ => Nat.add_lt_add_left v _)

end ChainTable

namespace ChainTable
open WilsonWords CoinArithmetic WordRecoveryBasis
theorem pack_small {n : Nat} (h : n<width) : (UInt64.ofNat n).toNat=n := by
  change n%width=n
  exact modSmall h

def encode (xs : List Nat) := xs.map UInt64.ofNat
theorem pack_list {xs : List Nat} (h : ∀ y ∈ xs, y<width) :
    readings (encode xs)=xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (UInt64.ofNat a).toNat :: readings (encode xs)=_
    rw [pack_small (h a (.head _)),ih (fun y z => h y (.tail _ z))]

theorem avoid_sub {r s : Nat} {xs ys : List Nat} (h : Avoid r s xs)
    (part : ys.Sublist xs) : Avoid r s ys := by
  constructor
  · rintro ⟨l,u,v,z⟩;exact h.1 ⟨l,u.trans part,v,z⟩
  · rintro ⟨l,u,v,z⟩;exact h.2 ⟨l,u.trans part,v,z⟩

theorem portion (n : Nat) (xs : List Nat) (h : n≤xs.length) :
    ∃ ys : List Nat, ys.Sublist xs ∧ ys.length=n := by
  induction xs generalizing n with
  | nil => exact ⟨[],.slnil,(Nat.eq_zero_of_le_zero h).symm⟩
  | cons a xs ih =>
    cases n with
    | zero =>
      obtain ⟨l,s,e⟩:=ih 0 (Nat.zero_le _)
      exact ⟨l,s.cons _,e⟩
    | succ n =>
      obtain ⟨l,s,e⟩:=ih n (Nat.le_of_succ_le_succ h)
      exact ⟨a::l,s.cons_cons _,congrArg Nat.succ e⟩

theorem group_has (f : Nat → Nat) (xs : List Nat) (k y : Nat) :
    (y∈xs ∨ ∃ i, i<k ∧ y=f i) → y ∈ prefixGroup f xs k := by
  induction k with
  | zero =>
    intro h
    cases h with
    | inl z => exact z
    | inr z => obtain ⟨i,u,_⟩:=z;exact absurd u (Nat.not_lt_zero i)
  | succ k ih =>
    intro h
    cases h with
    | inl z => exact .tail _ (ih (.inl z))
    | inr z =>
      obtain ⟨i,u,e⟩:=z
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ u) with
      | inl v => exact .tail _ (ih (.inr ⟨i,v,e⟩))
      | inr v => rw [e,v];exact .head _

theorem layer_has (s r b y : Nat) (lo : b≤y) (hi : y<b+r*s) :
    y∈layers id s s r b := by
  induction r generalizing b with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero] at hi
    exact absurd hi (Nat.not_lt_of_ge lo)
  | succ r ih =>
    rw [layers]
    apply group_has
    cases Nat.lt_or_ge y (b+s) with
    | inr a =>
      rw [Nat.succ_mul,Nat.add_comm (r*s) s,←Nat.add_assoc] at hi
      exact .inl (ih _ a hi)
    | inl a =>
      have e : y=b+(y-b):=(nsub_add lo).symm.trans (Nat.add_comm _ _)
      have t : y-b<s:=Nat.lt_of_not_ge (fun z =>
        Nat.not_le_of_lt a (Nat.le_trans (Nat.add_le_add_left z _) (Nat.le_of_eq e.symm)))
      exact .inr ⟨_,t,e⟩

theorem choose_low (xs : List Nat) (n : Nat) :
    ∃ ys : List Nat, ys.Sublist xs ∧ (∀ y ∈ ys, y<n) ∧ (∀ y ∈ xs, y<n → y∈ys) := by
  induction xs with
  | nil => exact ⟨[],.slnil,(fun _ e => nomatch e),(fun _ e => nomatch e)⟩
  | cons a xs ih =>
    obtain ⟨l,u,v,w⟩:=ih
    cases Nat.lt_or_ge a n with
    | inl t =>
      exact ⟨a::l,u.cons_cons _,fun y h => (member.mp h).elim (fun e => e ▸ t) (v y),
        fun y h hy => (member.mp h).elim (fun e => member.mpr (.inl e))
          (fun m => .tail _ (w y m hy))⟩
    | inr t =>
      exact ⟨l,u.cons _,v,fun y h hy => (member.mp h).elim
        (fun e => absurd (show a<n from e ▸ hy) (Nat.not_lt_of_ge t)) (fun m => w y m hy)⟩

theorem countdown_size (n : Nat) : (prefixGroup id [] n).length=n :=
  (group_length ..).trans (Nat.zero_add _)
theorem countdown_unique (n : Nat) : (prefixGroup id [] n).Nodup :=
  group_unique (hi:=n) .nil (fun _ m => nomatch m) (fun _ t => t) (fun _ _ t _ => t)
theorem countdown_member (n y : Nat) : y∈prefixGroup id [] n ↔ y<n := by
  constructor
  · intro h
    cases group_member _ _ _ _ h with
    | inl a => cases a
    | inr a => obtain ⟨i,t,e⟩:=a; rw [e];exact t
  · intro h; exact group_has _ _ _ _ (.inr ⟨y,h,rfl⟩)

theorem low_prefix {n r s : Nat} (h : n≤r*s) :
    ∃ xs : List Nat, xs.length=n ∧ xs.Nodup ∧ (∀ y ∈ xs, y<n) ∧ Avoid r s xs := by
  have full : Avoid r s (layers id s s r 0):=
    layer_avoid (fun _ v => v) (fun _ _ v _ => Nat.le_of_lt v) _ _
  obtain ⟨l,sub,low,covers⟩:=choose_low (layers id s s r 0) n
  have card : (prefixGroup id [] n).length≤l.length:=by
    apply count_subset (countdown_unique n)
    intro y hy
    have t:=(countdown_member n y).mp hy
    have hi:=Nat.lt_of_lt_of_le t h
    exact covers y (layer_has s r 0 y (Nat.zero_le _) (by rw [Nat.zero_add];exact hi)) t
  rw [countdown_size] at card
  obtain ⟨xs,sel,len⟩:=portion n l card
  exact ⟨xs,len,(layer_distinct s r 0).sublist (sel.trans sub),
    fun y v => low y (sel.subset v),avoid_sub full (sel.trans sub)⟩

def Miss (r s : UInt64) (xs : List UInt64) : Prop :=
  scan 0 r xs≠1 ∧ scan 1 s xs≠1

theorem missing {r s : UInt64} {xs : List UInt64} :
    Miss r s xs ↔ Avoid r.toNat s.toNat (readings xs) :=
  ⟨fun h => ⟨fun v => h.1 ((rise_correct r xs).mpr v),fun v => h.2 ((fall_correct s xs).mpr v)⟩,
   fun h => ⟨fun v => h.1 ((rise_correct r xs).mp v),fun v => h.2 ((fall_correct s xs).mp v)⟩⟩

theorem no_more_than_words {xs : List UInt64} (h : (readings xs).Nodup) : xs.length≤width := by
  have u : ∀ y ∈ readings xs, y<width := by
    clear h
    induction xs with
    | nil => intro _ m;cases m
    | cons a xs ih =>
      rw [read_next]
      intro y m
      exact (member.mp m).elim (fun e => e ▸ word_bound a) (ih y)
  have size:=count_subset h (box:=prefixGroup id [] width)
    (fun y hy => (countdown_member width y).mpr (u y hy))
  rw [reading_size,countdown_size] at size
  exact size

theorem distinct_boundary (n : Nat) (r s : UInt64) :
    (∃ xs : List UInt64, xs.length=n ∧ (readings xs).Nodup ∧ Miss r s xs) ↔
      n≤width ∧ n≤r.toNat*s.toNat := by
  constructor
  · rintro ⟨xs,e,nd,h⟩
    rw [←e]
    exact ⟨no_more_than_words nd,Nat.le_of_not_gt (fun z =>
      (machine_choice r s xs z).elim h.1 h.2)⟩
  · rintro ⟨fit,short⟩
    obtain ⟨l,e,nd,sm,h⟩:=low_prefix short
    have inv:=pack_list (xs:=l) (fun y hy => Nat.lt_of_lt_of_le (sm y hy) fit)
    refine ⟨encode l,?_,?_,missing.mpr ?_⟩
    · rw [←reading_size,inv,e]
    · rw [inv];exact nd
    · rw [inv];exact h

theorem repeated_boundary (n : Nat) (r s : UInt64) :
    (∃ xs : List UInt64, xs.length=n ∧ Miss r s xs) ↔ n≤r.toNat*s.toNat := by
  constructor
  · rintro ⟨xs,e,h⟩
    rw [←e]
    exact Nat.le_of_not_gt (fun z => (machine_choice r s xs z).elim h.1 h.2)
  · intro size
    let f : Nat → Nat := fun _ => 0
    have k : ∀ j, j<s.toNat → f j<1:=fun _ _ => Nat.lt_succ_self 0
    have quiet:=layer_avoid k (fun _ _ _ _ => Nat.le_refl _) r.toNat 0
    rw [←layer_size f 1 s.toNat r.toNat 0] at size
    obtain ⟨l,sub,e⟩:=portion _ _ size
    have sm : ∀ y ∈ l, y<width := by
      intro y hy
      have g:=(layer_window k _ _ y (sub.subset hy)).2
      rw [Nat.zero_add,Nat.mul_one] at g
      exact Nat.lt_trans g (word_bound r)
    have inv:=pack_list sm
    refine ⟨encode l,?_,missing.mpr ?_⟩
    · rw [←reading_size,inv,e]
    · rw [inv];exact avoid_sub quiet sub

theorem all_tags {r s : UInt64} {xs : List UInt64} (exact_count : xs.length=r.toNat*s.toNat)
    (h : Miss r s xs) (i j : Nat) (hi : i<r.toNat) (hj : j<s.toNat) :
    (i,j) ∈ tags (readings xs) := by
  letI : Std.LawfulOrderLT Nat:=lawful
  letI : Std.IsLinearOrder Nat:=linear
  exact full_grid ((reading_size xs).trans exact_count)
    (low_tags Nat.lt_trans (fun a b => Nat.le_trans b a) (missing.mp h)) _ ⟨hi,hj⟩

end ChainTable

namespace ChainTable
open WilsonWords VietaEngine WordRecoveryBasis CoupledFactor

theorem upper_remainder (a b : UInt64) :
    (duoUpperWord a b).toNat=top mask a.toNat b.toNat := by
  unfold duoUpperWord
  rw [joint,difference maximum a (word_max a)]
  rfl

theorem area_law (r s : UInt64) :
    (r*s).toNat+(chainHighWord r s).toNat*width=r.toNat*s.toNat := by
  unfold chainHighWord
  rw [upper_remainder,low_product,cross]
  exact (decode_iff mask_pos _).mpr (fits_product r s)

theorem high_zero (r s : UInt64) : chainHighWord r s=0 ↔ r.toNat*s.toNat<width := by
  have e:=area_law r s
  constructor
  · intro h
    rw [h,show (0:UInt64).toNat=0 from rfl,Nat.zero_mul, Nat.add_zero] at e
    rw [←e];exact word_bound _
  · intro h
    cases Nat.eq_zero_or_pos (chainHighWord r s).toNat with
    | inl t => exact UInt64.toNat_inj.mp t
    | inr t =>
      have q:=Nat.mul_le_mul_right width t
      rw [Nat.one_mul] at q
      exact absurd (Nat.le_trans q (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq e))) (Nat.not_le_of_lt h)

theorem count_exact (r s : UInt64) :
    (r*s).toNat=r.toNat*s.toNat ↔ chainHighWord r s=0 :=
  (fits_iff _ _ (low_product r s)).trans (high_zero r s).symm

theorem zero_gap {h x : UInt64} (p : h≠0) :
    x.toNat+h.toNat*width=width ↔ h=1 ∧ x=0 := by
  constructor
  · intro e
    cases Nat.eq_zero_or_pos h.toNat with
    | inl z => exact absurd (UInt64.toNat_inj.mp z) p
    | inr z =>
      cases Nat.eq_or_lt_of_le z with
      | inl t =>
        have a : h=1:=UInt64.toNat_inj.mp t.symm
        rw [←t,Nat.one_mul] at e
        have b : x.toNat=0:=cancel_right (e.trans (Nat.zero_add width).symm)
        exact ⟨a,UInt64.toNat_inj.mp b⟩
      | inr t =>
        have too:=Nat.mul_lt_mul_of_pos_right t width_pos
        rw [Nat.one_mul] at too
        exact absurd (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq e)) (Nat.not_le_of_lt too)
  · rintro ⟨u,v⟩
    rw [u,v,show (0:UInt64).toNat=0 from rfl,show (1:UInt64).toNat=1 from rfl,Nat.one_mul,Nat.zero_add]

theorem room_cases (r s : UInt64) :
    (chainRoomWord r s=0 ∧ r.toNat*s.toNat<width) ∨
    (chainRoomWord r s=1 ∧ r.toNat*s.toNat=width) ∨
    (chainRoomWord r s=2 ∧ width<r.toNat*s.toNat) := by
  change ((if chainHighWord r s=0 then (0:UInt64) else if chainHighWord r s=1 then if r*s=0 then 1 else 2 else 2)=0 ∧ _) ∨ _
  by_cases z : chainHighWord r s=0
  · exact .inl ⟨take_if z,(high_zero r s).mp z⟩
  · refine .inr ?_
    have non:=Nat.le_of_not_gt (fun e => z ((high_zero r s).mpr e))
    have middle : r.toNat*s.toNat=width ↔ chainHighWord r s=1 ∧ r*s=0 := by
      exact (Iff.intro (fun h => (zero_gap z).mp ((area_law r s).trans h))
        (fun h => (area_law r s).symm.trans ((zero_gap z).mpr h)))
    cases Nat.eq_or_lt_of_le non with
    | inl a =>
      have ok:=middle.mp a.symm
      refine .inl ⟨?_,a.symm⟩
      unfold chainRoomWord
      rw [skip_if z,take_if ok.1,take_if ok.2]
    | inr a =>
      refine .inr ⟨?_,a⟩
      unfold chainRoomWord
      rw [skip_if z]
      by_cases q : chainHighWord r s=1
      · rw [take_if q,skip_if (show r*s≠0 from fun e => Nat.ne_of_gt a (middle.mpr ⟨q,e⟩))]
      · rw [skip_if q]

theorem safe_room (r s : UInt64) : chainRoomWord r s≠2 ↔ r.toNat*s.toNat≤width := by
  rcases room_cases r s with ⟨v,h⟩ | ⟨v,h⟩ | ⟨v,h⟩
  · rw [v];exact ⟨fun _ => Nat.le_of_lt h,fun _ => by decide⟩
  · rw [v];exact ⟨fun _ => Nat.le_of_eq h,fun _ => by decide⟩
  · exact ⟨fun z => absurd v z,fun z => absurd z (Nat.not_le_of_lt h)⟩

theorem threshold (n r s : UInt64) : chainLongWord n r s=1 ↔ r.toNat*s.toNat<n.toNat := by
  unfold chainLongWord
  by_cases z : chainHighWord r s=0
  · rw [take_if z]
    apply (lit (p:=r*s<n)).trans
    change (r*s).toNat<n.toNat ↔ _
    rw [(count_exact r s).mpr z]
  · rw [skip_if z]
    exact ⟨fun h => absurd h (by decide),fun h => absurd ((high_zero r s).mpr
      (Nat.lt_trans h (word_bound n))) z⟩

theorem guaranteed (n r s : UInt64) :
    chainLongWord n r s=1 ↔ ∀ xs : List UInt64, xs.length=n.toNat → scan 0 r xs=1 ∨ scan 1 s xs=1 := by
  constructor
  · intro h xs e;exact machine_choice r s xs (by rw [e];exact (threshold n r s).mp h)
  · intro ok
    apply (threshold n r s).mpr
    apply Nat.lt_of_not_ge
    intro small
    obtain ⟨xs,e,m⟩:=(repeated_boundary _ _ _).mpr small
    exact (ok xs e).elim m.1 m.2

theorem guaranteed_distinct (n r s : UInt64) :
    chainLongWord n r s=1 ↔ ∀ xs : List UInt64, xs.length=n.toNat → (readings xs).Nodup →
      scan 0 r xs=1 ∨ scan 1 s xs=1 := by
  constructor
  · intro h xs e _;exact (guaranteed n r s).mp h xs e
  · intro ok
    apply (threshold n r s).mpr
    apply Nat.lt_of_not_ge
    intro small
    obtain ⟨xs,e,nd,m⟩:=(distinct_boundary _ _ _).mpr ⟨Nat.le_of_lt (word_bound n),small⟩
    exact (ok xs e nd).elim m.1 m.2

theorem slot_shadow (s i j : UInt64) :
    (chainSlotWord s i j).toNat=(i.toNat*s.toNat+j.toNat)%width := by
  unfold chainSlotWord
  rw [word_plus,low_product,addReduce _ _ _ width_pos]

theorem slot_exact (s i j : UInt64) :
    (chainSlotWord s i j).toNat=i.toNat*s.toNat+j.toNat ↔ i.toNat*s.toNat+j.toNat<width :=
  fits_iff _ _ (slot_shadow ..)

theorem safe_iff (r s i j : UInt64) :
    chainSafeWord r s i j=1 ↔ i<r ∧ j<s ∧ r.toNat*s.toNat≤width := by
  unfold chainSafeWord
  by_cases a : i<r
  · rw [take_if a]
    by_cases b : j<s
    · rw [take_if b]
      by_cases q : chainRoomWord r s=2
      · rw [take_if q]
        exact ⟨fun v => absurd v (by decide),fun v => absurd q ((safe_room _ _).mpr v.2.2)⟩
      · rw [skip_if q]
        exact ⟨fun _ => ⟨a,b,(safe_room _ _).mp q⟩,fun _ => rfl⟩
    · rw [skip_if b];exact ⟨fun v => absurd v (by decide),fun v => absurd v.2.1 b⟩
  · rw [skip_if a];exact ⟨fun v => absurd v (by decide),fun v => absurd v.1 a⟩

end ChainTable

namespace ChainTable
open WilsonWords VietaEngine WordRecoveryBasis
theorem row_less {i j k s : Nat} (hi : i<k) (hj : j<s) : i*s+j<k*s := by
  have t:=Nat.mul_le_mul_right s hi
  change (i+1)*s≤k*s at t
  rw [Nat.succ_mul] at t
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) t

theorem row_unique {i j v w s : Nat} (hj : j<s) (hw : w<s)
    (e : i*s+j=v*s+w) : i=v ∧ j=w := by
  have u : i=v:=by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun z => Nat.not_le_of_lt (row_less z hw)
        (Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq e)))
    · exact Nat.le_of_not_gt (fun z => Nat.not_le_of_lt (row_less z hj)
        (Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq e.symm)))
  rw [u] at e
  exact ⟨u,cancel_right ((Nat.add_comm ..).trans (e.trans (Nat.add_comm ..)))⟩

theorem slot_ok {r s i j : UInt64} (q : chainSafeWord r s i j=1) :
    (chainSlotWord s i j).toNat=i.toNat*s.toNat+j.toNat := by
  obtain ⟨a,b,t⟩:=(safe_iff ..).mp q
  exact (slot_exact ..).mpr (Nat.lt_of_lt_of_le (row_less a b) t)

theorem slot_decode {r s i j v w : UInt64} (a : chainSafeWord r s i j=1)
    (b : chainSafeWord r s v w=1) :
    chainSlotWord s i j=chainSlotWord s v w ↔ i=v ∧ j=w := by
  constructor
  · intro u
    have e:=(slot_ok a).symm.trans ((UInt64.toNat_inj.mpr u).trans (slot_ok b))
    obtain ⟨x,y⟩:=row_unique (show j.toNat<s.toNat from ((safe_iff ..).mp a).2.1)
      (show w.toNat<s.toNat from ((safe_iff ..).mp b).2.1) e
    exact ⟨UInt64.toNat_inj.mp x,UInt64.toNat_inj.mp y⟩
  · rintro ⟨x,y⟩;rw [x,y]

theorem address_exists {s : Nat} (good : 0<s) (n : Nat) :
    ∃ i j : Nat, j<s ∧ i*s+j=n := by
  obtain ⟨k,e⟩:=rebuild good n
  exact ⟨k,_,modBound good _,(Nat.add_comm ..).trans e⟩

theorem address_fits {n i j r s : Nat} (size : n<r*s) (eq : i*s+j=n) : i<r := by
  apply Nat.lt_of_not_ge
  intro a
  exact Nat.not_le_of_lt size (Nat.le_trans (Nat.mul_le_mul_right s a)
    (Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq eq)))

theorem first_wrap {r s : UInt64} (over : width<r.toNat*s.toNat) :
    ∃ i j : UInt64, i<r ∧ j<s ∧ 0<i ∧ i.toNat*s.toNat+j.toNat=width ∧
      chainSlotWord s i j=chainSlotWord s 0 0 := by
  have hs : 0<s.toNat:=by
    cases Nat.eq_zero_or_pos s.toNat with
    | inr h => exact h
    | inl h => rw [h,Nat.mul_zero] at over; exact absurd over (Nat.not_lt_zero _)
  obtain ⟨i,j,hj,e⟩:=address_exists hs width
  have hi:=address_fits over e
  have q:=pack_small (Nat.lt_trans hi (word_bound r))
  have p:=pack_small (Nat.lt_trans hj (word_bound s))
  have pos : 0<i:=by
    cases Nat.eq_zero_or_pos i with
    | inr y => exact y
    | inl z =>
      rw [z,Nat.zero_mul,Nat.zero_add] at e
      exact absurd e (Nat.ne_of_lt (Nat.lt_trans hj (word_bound s)))
  refine ⟨UInt64.ofNat i, UInt64.ofNat j, Nat.lt_of_le_of_lt (Nat.le_of_eq q) hi,
    Nat.lt_of_le_of_lt (Nat.le_of_eq p) hj, Nat.lt_of_lt_of_le pos (Nat.le_of_eq q.symm),?_,?_⟩
  · rw [q,p,e]
  · apply UInt64.toNat_inj.mp
    rw [slot_shadow,slot_shadow,q,p,e,show (0:UInt64).toNat=0 from rfl,Nat.zero_mul,Nat.zero_add]
    exact (divide_iff width_pos).mp ⟨1,(Nat.mul_one width).symm⟩

def InjectiveGrid (r s : UInt64) : Prop :=
  ∀ i j v w : UInt64, i<r → j<s → v<r → w<s →
    chainSlotWord s i j=chainSlotWord s v w → i=v ∧ j=w

theorem can_pack (r s : UInt64) : InjectiveGrid r s ↔ r.toNat*s.toNat≤width := by
  constructor
  · intro inv
    apply Nat.le_of_not_gt
    intro z
    obtain ⟨i,j,a,b,t,_,e⟩:=first_wrap z
    have q:=inv i j 0 0 a b (Nat.lt_trans t a) (Nat.lt_of_le_of_lt (Nat.zero_le _) b) e
    exact Nat.ne_of_gt t (UInt64.toNat_inj.mpr q.1)
  · intro h i j v w a b c d
    exact (slot_decode ((safe_iff ..).mpr ⟨a,b,h⟩) ((safe_iff ..).mpr ⟨c,d,h⟩)).mp

theorem all_exact (r s : UInt64) :
    (∀ i j : UInt64, i<r → j<s → (chainSlotWord s i j).toNat=i.toNat*s.toNat+j.toNat) ↔
      InjectiveGrid r s := by
  constructor
  · intro same
    apply (can_pack ..).mpr
    apply Nat.le_of_not_gt
    intro z
    obtain ⟨i,j,a,b,_,e,_⟩:=first_wrap z
    exact Nat.ne_of_lt (word_bound _) ((same i j a b).trans e)
  · intro inv i j a b
    exact slot_ok ((safe_iff ..).mpr ⟨a,b,(can_pack ..).mp inv⟩)

theorem tape_collision {r s : UInt64} (over : width<r.toNat*s.toNat)
    {xs : List UInt64} (full : xs.length=r.toNat*s.toNat) (quiet : Miss r s xs) :
    ∃ i j : UInt64, (i.toNat,j.toNat) ∈ tags (readings xs) ∧
      (0,0) ∈ tags (readings xs) ∧ 0<i ∧ chainSlotWord s i j=chainSlotWord s 0 0 := by
  obtain ⟨i,j,a,b,t,_,e⟩:=first_wrap over
  exact ⟨i,j,all_tags full quiet _ _ a b,
    all_tags full quiet _ _ (Nat.lt_trans t a) (Nat.lt_of_le_of_lt (Nat.zero_le _) b), t, e⟩

theorem sharp_word_limit :
    (∃ xs : List UInt64, xs.length=width ∧ (readings xs).Nodup ∧ Miss 2 9223372036854775808 xs) ∧
    InjectiveGrid 2 9223372036854775808 ∧
    ((2:UInt64)*9223372036854775808).toNat≠width ∧
    ¬ InjectiveGrid 2 9223372036854775809 :=
  ⟨(distinct_boundary ..).mpr ⟨Nat.le_refl _,Nat.le_refl _⟩,(can_pack ..).mpr (Nat.le_refl _),
    by decide, fun h => absurd ((can_pack ..).mp h) (by decide)⟩

end ChainTable

namespace ChainTable
universe u
variable {α : Type u}

noncomputable def Candidate (R : α → α → Prop) [DecidableRel R] (x : α) : List α → Nat → Prop
  | [],_ => False
  | y::ys,n => (R x y ∧ n=score R y ys) ∨ Candidate R x ys n

theorem candidate_lt {R : α → α → Prop} [DecidableRel R]
    {x : α} {xs : List α} {n : Nat} (h : Candidate R x xs n) : n<score R x xs := by
  induction xs with
  | nil => exact False.elim h
  | cons y ys ih =>
    cases h with
    | inl v => rw [v.2];exact grow v.1 ys
    | inr v => exact Nat.lt_of_lt_of_le (ih v) (stay R x y ys)

theorem candidate_exact {R : α → α → Prop} [DecidableRel R]
    {x : α} {xs : List α} {n : Nat} (h : score R x xs=n+1) : Candidate R x xs n := by
  induction xs with
  | nil => exact absurd h (Nat.ne_of_lt (Nat.succ_pos n))
  | cons y ys ih =>
    rw [split_score] at h
    cases (inferInstance : Decidable (R x y)) with
    | isFalse a =>
      rw [skip_if a] at h
      exact Or.inr (ih h)
    | isTrue a =>
      rw [take_if a] at h
      by_cases q : score R x ys<score R y ys+1
      · rw [take_if q] at h
        exact Or.inl ⟨a,(Nat.succ.inj h).symm⟩
      · rw [skip_if q] at h
        exact Or.inr (ih h)

def Best (c : UInt64) (pool : Nat → Prop) (q : Words) : Prop :=
  (q.1=0 ∧ ∀ n, ¬pool n) ∨
    (q.1≠0 ∧ (∃ n, pool n ∧ q.2.toNat=clip c.toNat n) ∧
       ∀ n, pool n → clip c.toNat n≤q.2.toNat)

def merge (u v : Words) : Words :=
  if u.1=0 then v else if v.1=0 then u else if u.2<v.2 then v else u

theorem combine {c : UInt64} {p q : Nat → Prop} {u v : Words}
    (hu : Best c p u) (hv : Best c q v) : Best c (fun n => p n ∨ q n) (merge u v) := by
  unfold merge
  rcases hu with ⟨a,no⟩ | ⟨a,ok,bu⟩
  · rw [take_if a]
    rcases hv with ⟨b,none⟩ | ⟨b,⟨j,y,z⟩,bv⟩
    · exact .inl ⟨b,fun n h => h.elim (no n) (none n)⟩
    · exact .inr ⟨b,⟨j,.inr y,z⟩,fun n h => h.elim (fun v => absurd v (no n)) (bv n)⟩
  · rw [skip_if a]
    obtain ⟨i,x,t⟩:=ok
    rcases hv with ⟨b,none⟩ | ⟨b,⟨j,y,z⟩,bv⟩
    · rw [take_if b]
      exact .inr ⟨a,⟨i,.inl x,t⟩,fun n h => h.elim (bu n) (fun v => absurd v (none n))⟩
    · rw [skip_if b]
      cases Nat.lt_or_ge u.2.toNat v.2.toNat with
      | inl l =>
        rw [take_if (show u.2<v.2 from l)]
        exact .inr ⟨b,⟨j,.inr y,z⟩,
          fun n h => h.elim (fun x => Nat.le_trans (bu n x) (Nat.le_of_lt l)) (bv n)⟩
      | inr l =>
        rw [skip_if (show ¬u.2<v.2 from Nat.not_lt_of_ge l)]
        exact .inr ⟨a,⟨i,.inl x,t⟩,
          fun n h => h.elim (bu n) (fun x => Nat.le_trans (bv n x) l)⟩

theorem fresh (c : UInt64) : Report c 0 0 (0,0) :=
  ⟨(clip_exact.mpr (Nat.zero_le _)).symm,
    (dark.mpr (fun z => z.elim (fun h => h rfl) (Nat.not_lt_zero _))).symm⟩

theorem best_report {R : α → α → Prop} [DecidableRel R]
    {x : α} {xs : List α} {c : UInt64} {q : Words} (ok : Best c (Candidate R x xs) q) :
    Report c 0 (score R x xs) (feed c (0,0) q) := by
  cases e : score R x xs with
  | zero =>
    have off : q.1=0:=by
      rcases ok with a | ⟨_,⟨i,hi,_⟩,_⟩
      · exact a.1
      · exact absurd (candidate_lt (R:=R) hi) (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq e) (Nat.zero_le _)))
    have h:=first_report c (0,0) q
    unfold choose at h
    rw [take_if off] at h;exact h
  | succ n =>
    have t:=candidate_exact (R:=R) e
    rcases ok with ⟨_,no⟩ | ⟨a,⟨i,hi,p⟩,upper⟩
    · exact absurd t (no n)
    · have lt:=candidate_lt (R:=R) hi
      rw [e] at lt
      have eq:=Nat.le_antisymm (Nat.le_trans (Nat.le_of_eq p)
        (clip_mono (Nat.le_of_lt_succ lt) _)) (upper n t)
      have h:=carry_report q.1 (fresh c) eq
      unfold choose at h
      rw [skip_if a,take_if (Nat.succ_pos n)] at h
      exact h

theorem compressed {m : UInt64} {R : Nat → Nat → Prop} [DecidableRel R]
    (matchR : Matching m R)
    {xs : List UInt64} {x c : UInt64} {q : Words}
    (ok : Best c (Candidate R x.toNat (readings xs)) q) :
    feed c (0,0) q = table m c xs x :=
  report_unique (best_report (R:=R) ok) (table_law matchR c x xs)

theorem isolated {c : UInt64} {p : Prop} {n : Nat} {q : Words}
    (flag : q.1≠0 ↔ p) (h : q.2.toNat=clip c.toNat n) :
    Best c (fun k => p ∧ k=n) q := by
  by_cases z : q.1=0
  · exact .inl ⟨z,fun k a => flag.mpr a.1 z⟩
  · refine .inr ⟨z,⟨n,⟨flag.mp z,rfl⟩,h⟩,?_⟩
    intro k a
    rw [a.2,h]
    exact Nat.le_refl _

noncomputable def summarize (m c x : UInt64) : List UInt64 → Words
  | [] => (0,0)
  | y::ys => merge (chainLinkWord m x y,(table m c ys y).1) (summarize m c x ys)

theorem summary_ok {m : UInt64} {R : Nat → Nat → Prop} [DecidableRel R]
    (matchR : Matching m R) (c x : UInt64) (xs : List UInt64) :
    Best c (Candidate R x.toNat (readings xs)) (summarize m c x xs) := by
  induction xs with
  | nil => exact .inl ⟨rfl,fun _ h => h⟩
  | cons y ys ih =>
    exact combine (isolated (q:=(chainLinkWord m x y,(table m c ys y).1))
      (matchR x y) (table_law matchR c y ys).1) ih

theorem one_update {m : UInt64} {R : Nat → Nat → Prop} [DecidableRel R]
    (matchR : Matching m R) (c x : UInt64) (xs : List UInt64) :
    feed c (0,0) (summarize m c x xs) = table m c xs x :=
  compressed matchR (summary_ok matchR c x xs)

end ChainTable

namespace ChainTable

theorem invoices_and_reports (c : UInt64) (s : Words) (d t : Nat → Words) :
    (t 0=s ∧ ∀ n, Invoice c (t n) (d n) (t (n+1))) ↔
      (t 0=s ∧ ∀ n, Report c s.2 (intent s d (n+1)) (t (n+1))) := by
  constructor
  · intro receipts
    refine ⟨receipts.1,fun n => ?_⟩
    rw [(invoices_iff ..).mp receipts]
    exact all_times ..
  · rintro ⟨init,observed⟩
    apply (invoices_iff ..).mpr
    intro n
    cases n with
    | zero => exact init
    | succ n => exact report_unique (observed n) (all_times ..)

theorem receipts_keep (c : UInt64) (s : Words) (d t : Nat → Words)
    (cert : t 0=s ∧ ∀ n, Invoice c (t n) (d n) (t (n+1))) (n : Nat) :
    (t n).1.toNat=intent s d n ↔ n=0 ∨ intent s d n≤c.toNat := by
  cases n with
  | zero =>
    rw [cert.1]
    exact ⟨fun _ => .inl rfl,fun _ => rfl⟩
  | succ n =>
    have u:=faithful_iff (((invoices_and_reports ..).mp cert).2 n)
    exact ⟨fun e => .inr (u.mp e),fun v => v.elim (fun h => nomatch h) u.mpr⟩

theorem receipts_clean (c : UInt64) (s : Words) (d t : Nat → Words)
    (cert : t 0=s ∧ ∀ n, Invoice c (t n) (d n) (t (n+1))) (n : Nat) :
    (t n).2=0 ↔ s.2=0 ∧ (t n).1.toNat=intent s d n := by
  cases n with
  | zero =>
    rw [cert.1]
    exact ⟨fun a => ⟨a,rfl⟩,fun a => a.1⟩
  | succ n =>
    exact alarm_free_iff (((invoices_and_reports ..).mp cert).2 n)

theorem local_balance_alone :
    Charge 4 (0,0) (1,3) (4,1) ∧ ¬ Invoice 4 (0,0) (1,3) (4,1) := by
  refine ⟨(charge_iff ..).mpr rfl,?_⟩
  intro i
  have e:=i.2
  exact absurd (show (1:UInt64)=0 from e) (by decide)

theorem missing_cap :
    (chainFreeWord 4 9).toNat+debit 4 (0,0) (1,3)=(chainFreeWord 4 0).toNat ∧
    ¬ Charge 4 (0,0) (1,3) (9,0) :=
  ⟨rfl,fun h => absurd h.1 (by decide)⟩

end ChainTable
