set_option genInjectivity false
/-!
EXACT DECLARATION-LEVEL EXTRACT of a larger zero-import source (2145 lines; source sha256 prefixes: 9af2f72db4020dc8).
Kept: 144 target theorems and every declaration that their statements and proofs use.
Removed: all other declarations. The statement fingerprint of every target equals the one in the source.
Prose below was written for the full source and may mention declarations that are no longer present.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3200000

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

theorem addReduceR (x y m : Nat) (h : 0<m) : (x+(y%m))%m=(x+y)%m := by
  rw [Nat.add_comm x (y%m), addReduce _ _ _ h, Nat.add_comm]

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

set_option genCtorIdx false
namespace CyclotomicTable
noncomputable def nth {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nth d xs k

theorem and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> first | rfl | exact absurd h (fun e => Bool.noConfusion e)

theorem and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> first | rfl | exact absurd h (fun e => Bool.noConfusion e)

theorem bool_false_ne_true (h : false = true) : False := Bool.noConfusion h

theorem band_true_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact h
  · rfl

theorem band_true_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · exact (bool_false_ne_true h).elim
  · exact h

structure Q5 where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat

noncomputable def allN (n : Nat) (g : Nat → Bool) : Bool := Nat.rec true (fun i r => r && g i) n

theorem allN_sound (g : Nat → Bool) : ∀ n, allN n g = true → ∀ i, i < n → g i = true := by
  intro n
  induction n with
  | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro h i hi
    have h' : (allN n g && g n) = true := h
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl hlt => exact ih (band_true_l h') i hlt
    | inr heq => rw [heq]; exact band_true_r h'

theorem band_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by rw [ha, hb]; rfl

abbrev Pair := Int × Int
abbrev Four := Pair × Pair
abbrev Eight := Four × Four
noncomputable def pairAdd (a b : Pair) : Pair := (a.1+b.1,a.2+b.2)
noncomputable def pairMul (a b : Pair) : Pair := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1-a.2*b.2)
noncomputable def pairConj (a : Pair) : Pair := (a.1-a.2,-a.2)
noncomputable def pairN (n : Int) (a : Pair) : Pair := (n*a.1,n*a.2)
noncomputable def fourAdd (a b : Four) : Four := (pairAdd a.1 b.1,pairAdd a.2 b.2)
noncomputable def fourConj (a : Four) : Four := (pairConj a.1,pairConj a.2)
noncomputable def fourN (n : Int) (a : Four) : Four := (pairN n a.1,pairN n a.2)
noncomputable def fourMul (a b : Four) : Four := (pairAdd (pairMul a.1 b.1) (pairN 5 (pairMul a.2 b.2)),pairAdd (pairMul a.1 b.2) (pairMul a.2 b.1))
noncomputable def add8 (a b : Eight) : Eight := (fourAdd a.1 b.1,fourAdd a.2 b.2)
noncomputable def conj8 (a : Eight) : Eight := (fourConj a.1,fourConj a.2)
noncomputable def mul8 (a b : Eight) : Eight := (fourAdd (fourMul a.1 b.1) (fourN 3 (fourMul a.2 b.2)),fourAdd (fourMul a.1 b.2) (fourMul a.2 b.1))
noncomputable def eight (a b c d e f g h : Int) : Eight := (((a,b),(c,d)),((e,f),(g,h)))
noncomputable def integer (n : Int) := eight n 0 0 0 0 0 0 0

noncomputable def phases : List Eight := [eight (-4) (-4) 0 0 0 0 0 0,eight (-1) (-1) (-1) 1 0 0 0 0,eight (-1) (-1) 1 (-1) 0 0 0 0,eight 0 1 (-2) (-1) 0 0 0 0,eight 0 1 2 1 0 0 0 0,eight 0 4 0 0 0 0 0 0,eight 1 0 (-1) (-2) 0 0 0 0,eight 1 0 1 2 0 0 0 0,eight 4 0 0 0 0 0 0 0]

noncomputable def bank : List Q5 := [⟨0,0,1,8,6⟩,
⟨0,0,2,8,7⟩,
⟨0,0,3,8,3⟩,
⟨0,0,4,8,4⟩,
⟨0,0,6,8,1⟩,
⟨0,0,7,8,2⟩,
⟨0,1,0,6,8⟩,
⟨0,1,1,6,6⟩,
⟨0,2,0,7,8⟩,
⟨0,2,2,7,7⟩,
⟨0,3,0,3,8⟩,
⟨0,4,0,4,8⟩,
⟨0,6,0,1,8⟩,
⟨0,7,0,2,8⟩,
⟨1,0,6,6,1⟩,
⟨1,0,8,6,0⟩,
⟨1,1,4,8,4⟩,
⟨1,1,5,8,5⟩,
⟨1,4,1,4,8⟩,
⟨1,5,1,5,8⟩,
⟨1,6,0,1,6⟩,
⟨1,8,0,0,6⟩,
⟨2,0,7,7,2⟩,
⟨2,0,8,7,0⟩,
⟨2,2,3,8,3⟩,
⟨2,2,5,8,5⟩,
⟨2,3,2,3,8⟩,
⟨2,5,2,5,8⟩,
⟨2,7,0,2,7⟩,
⟨2,8,0,0,7⟩,
⟨3,0,8,3,0⟩,
⟨3,2,8,3,2⟩,
⟨3,3,7,5,7⟩,
⟨3,5,7,5,8⟩,
⟨3,7,3,7,5⟩,
⟨3,7,5,8,5⟩,
⟨3,8,0,0,3⟩,
⟨3,8,2,2,3⟩,
⟨4,0,8,4,0⟩,
⟨4,1,8,4,1⟩,
⟨4,4,6,5,6⟩,
⟨4,5,6,5,8⟩,
⟨4,6,4,6,5⟩,
⟨4,6,5,8,5⟩,
⟨4,8,0,0,4⟩,
⟨4,8,1,1,4⟩,
⟨5,1,8,5,1⟩,
⟨5,2,8,5,2⟩,
⟨5,3,8,5,7⟩,
⟨5,4,8,5,6⟩,
⟨5,6,6,4,4⟩,
⟨5,6,8,5,4⟩,
⟨5,7,7,3,3⟩,
⟨5,7,8,5,3⟩,
⟨5,8,1,1,5⟩,
⟨5,8,2,2,5⟩,
⟨5,8,3,7,5⟩,
⟨5,8,4,6,5⟩,
⟨5,8,6,4,5⟩,
⟨5,8,7,3,5⟩,
⟨6,0,8,1,0⟩,
⟨6,1,6,1,0⟩,
⟨6,4,5,6,4⟩,
⟨6,4,5,8,5⟩,
⟨6,5,4,4,6⟩,
⟨6,5,4,5,8⟩,
⟨6,6,1,0,1⟩,
⟨6,8,0,0,1⟩,
⟨7,0,8,2,0⟩,
⟨7,2,7,2,0⟩,
⟨7,3,5,7,3⟩,
⟨7,3,5,8,5⟩,
⟨7,5,3,3,7⟩,
⟨7,5,3,5,8⟩,
⟨7,7,2,0,2⟩,
⟨7,8,0,0,2⟩,
⟨8,1,6,0,0⟩,
⟨8,2,7,0,0⟩,
⟨8,3,3,0,0⟩,
⟨8,3,3,2,2⟩,
⟨8,4,4,0,0⟩,
⟨8,4,4,1,1⟩,
⟨8,5,5,1,1⟩,
⟨8,5,5,2,2⟩,
⟨8,5,5,3,7⟩,
⟨8,5,5,4,6⟩,
⟨8,5,5,6,4⟩,
⟨8,5,5,7,3⟩,
⟨8,6,1,0,0⟩,
⟨8,7,2,0,0⟩]
noncomputable def ph (j : Nat) := nth (integer 4) phases j
noncomputable def vect (q : Q5) (j : Nat) : Eight :=
  nth (integer 4) [integer 4,ph q.a,ph q.b,ph q.c,ph q.d,ph q.e] j

noncomputable def sumThree (a b c : Eight) := add8 a (add8 b c)
noncomputable def sum8 (f : Nat → Eight) : Eight := add8 (sumThree (f 0) (f 1) (f 2)) (sumThree (f 3) (f 4) (f 5))

noncomputable def rawDot (q r : Q5) := sum8 (fun j => mul8 (conj8 (vect q j)) (vect r j))

noncomputable def B9 (q : Q5) := q.a<9 ∧ q.b<9 ∧ q.c<9 ∧ q.d<9 ∧ q.e<9

noncomputable def pairData : List (List Pair) := [
[(16,0),(4,0),(4,0),(-4,-4),(-4,-4),(-16,-16),(0,4),(0,4),(0,16)],
[(4,0),(16,0),(-14,0),(14,14),(-16,-16),(-4,-4),(0,16),(0,-14),(0,4)],
[(4,0),(-14,0),(16,0),(-16,-16),(14,14),(-4,-4),(0,-14),(0,16),(0,4)],
[(0,4),(0,-14),(0,16),(16,0),(-14,0),(4,0),(14,14),(-16,-16),(-4,-4)],
[(0,4),(0,16),(0,-14),(-14,0),(16,0),(4,0),(-16,-16),(14,14),(-4,-4)],
[(0,16),(0,4),(0,4),(4,0),(4,0),(16,0),(-4,-4),(-4,-4),(-16,-16)],
[(-4,-4),(-16,-16),(14,14),(0,-14),(0,16),(0,4),(16,0),(-14,0),(4,0)],
[(-4,-4),(14,14),(-16,-16),(0,16),(0,-14),(0,4),(-14,0),(16,0),(4,0)],
[(-16,-16),(-4,-4),(-4,-4),(0,4),(0,4),(0,16),(4,0),(4,0),(16,0)]]
noncomputable def coef (i j : Nat) : Pair := nth (0,0) (nth [] pairData i) j
theorem pairData_ok : allN 9 (fun i => allN 9 (fun j => decide ((mul8 (conj8 (ph i)) (ph j)).1.1=coef i j)))=true := by decide +kernel
private theorem getCoef {i j : Nat} (hi : i<9) (hj : j<9) : (mul8 (conj8 (ph i)) (ph j)).1.1=coef i j :=
  of_decide_eq_true (allN_sound _ _ (allN_sound _ _ pairData_ok i hi) j hj)
noncomputable def pairDot (q r : Q5) := pairAdd (pairAdd (coef 8 8) (pairAdd (coef q.a r.a) (coef q.b r.b)))
  (pairAdd (coef q.c r.c) (pairAdd (coef q.d r.d) (coef q.e r.e)))
theorem dotCoef {q r : Q5} (b : B9 q) (c : B9 r) : (rawDot q r).1.1=pairDot q r := by
  obtain ⟨a,b,c',d,e⟩ := b
  obtain ⟨f,g,h,i,j⟩ := c
  unfold pairDot
  change pairAdd (pairAdd ((mul8 (conj8 (ph 8)) (ph 8)).1.1) (pairAdd ((mul8 (conj8 (ph q.a)) (ph r.a)).1.1) ((mul8 (conj8 (ph q.b)) (ph r.b)).1.1)))
    (pairAdd ((mul8 (conj8 (ph q.c)) (ph r.c)).1.1) (pairAdd ((mul8 (conj8 (ph q.d)) (ph r.d)).1.1) ((mul8 (conj8 (ph q.e)) (ph r.e)).1.1)))=_
  rw [getCoef (show 8<9 by decide) (show 8<9 by decide),getCoef a f,getCoef b g,getCoef c' h,getCoef d i,getCoef e j]
noncomputable def inRange (q : Q5) := decide (q.a<9) && (decide (q.b<9) && (decide (q.c<9) && (decide (q.d<9) && decide (q.e<9))))
theorem bankRange : bank.all inRange=true := by decide +kernel
theorem fromAll {A : Type} (P : A → Bool) : ∀ {l : List A}, l.all P=true → ∀ {x}, x ∈ l → P x=true := by
  intro l
  induction l with
  | nil => intro _ _ m; cases m
  | cons a t ih => intro c i m; cases m with
                   | head => exact and_left c
                   | tail _ n => exact ih (and_right c) n
theorem bankBound {q : Q5} (m : q ∈ bank) : B9 q := by
  have t := fromAll _ bankRange m
  exact ⟨of_decide_eq_true (and_left t),of_decide_eq_true (and_left (and_right t)),
    of_decide_eq_true (and_left (and_right (and_right t))),of_decide_eq_true (and_left (and_right (and_right (and_right t)))),
    of_decide_eq_true (and_right (and_right (and_right (and_right t))))⟩
end CyclotomicTable

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PhaseWitness
open CyclotomicTable WordRecoveryBasis
section
def group (d : UInt64) : UInt64 :=
  if d < 3 then 0 else if d < 6 then 1 else 2
def up (d : UInt64) : UInt64 :=
  if d = 0 then 1 else if d = 5 then 1 else if d = 8 then 1 else 0
def label (d : UInt64) : UInt64 :=
  let g := group d
  g + g + up d
def lane (a b : UInt64) : UInt64 :=
  let t : UInt64 := if group a = group b then 1 else 2
  if up a = up b then t else 5 - t
def valid (a b : UInt64) : UInt64 :=
  if a < 9 then (if b < 9 then 1 else 0) else 0
def ready (s r : UInt64) : UInt64 :=
  if s < 5 then (if r < 5 then 1 else 0) else 0
def transfer (s r : UInt64) : UInt64 :=
  let t := s + r
  if t < 5 then t else t - 5
def lift (s r : UInt64) : UInt64 :=
  if s + r < 5 then 0 else 1
def witness (r : UInt64) : UInt64 :=
  if r = 0 then 0 else if r < 5 then 1 else 0
def step (s a b : UInt64) : UInt64 :=
  transfer s (lane a b)
def paired (a b c d e u v w x y : UInt64) : UInt64 :=
  let s := step 1 a u
  let t := step s b v
  let r := step t c w
  let p := step r d x
  step p e y
end
end PhaseWitness

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PhaseWitness
open CyclotomicTable WordRecoveryBasis
section
abbrev U := UInt64

theorem word_read {x : Nat} (ok : x < UInt64.size) : (UInt64.ofNat x).toNat = x :=
  modSmall ok

theorem word_add {s r : U} (ok : s.toNat+r.toNat < UInt64.size) :
    (s+r).toNat=s.toNat+r.toNat := modSmall ok

theorem word_diff {s r : U} (ok : r.toNat≤s.toNat) :
    (s-r).toNat=s.toNat-r.toNat := by
  let M:=UInt64.size
  let a:=s.toNat
  let b:=r.toNat
  have ha:a<M:=UInt64.toNat_lt _
  have hb : b ≤ M := Nat.le_trans ok (Nat.le_of_lt ha)
  have x : (a-b)+(M-b+b)=M-b+(a-b+b) := by
    rw [←Nat.add_assoc,Nat.add_comm (a-b),Nat.add_assoc]
  have ba : a-b+b = a := putBack ok
  rw [putBack hb,ba] at x
  change (M-b+a)%M=a-b
  rw [←x,period _ _ (by decide : 0<M)]
  exact modSmall (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)

theorem legal (a b : U) : valid a b=1 ↔ a.toNat<9 ∧ b.toNat<9 := by
  unfold valid
  split
  · rename_i h
    split
    · rename_i k
      exact ⟨fun _=>⟨h,k⟩,fun _=>rfl⟩
    · rename_i k
      exact ⟨fun q=>False.elim ((by decide : (0:U)≠1) q),fun q=>False.elim (k q.2)⟩
  · rename_i h
    exact ⟨fun q=>False.elim ((by decide : (0:U)≠1) q),fun q=>False.elim (h q.1)⟩

theorem canonical (s r : U) : ready s r=1 ↔ s.toNat<5 ∧ r.toNat<5 := by
  unfold ready
  split
  · rename_i h
    split
    · rename_i k
      exact ⟨fun _=>⟨h,k⟩,fun _=>rfl⟩
    · rename_i k
      exact ⟨fun q=>False.elim ((by decide : (0:U)≠1) q),fun q=>False.elim (k q.2)⟩
  · rename_i h
    exact ⟨fun q=>False.elim ((by decide : (0:U)≠1) q),fun q=>False.elim (h q.1)⟩

theorem accepted (r : U) : witness r=1 ↔ r≠0 ∧ r.toNat<5 := by
  unfold witness
  split
  · rename_i z
    exact ⟨fun q=>False.elim ((by decide : (0:U)≠1) q),fun q=>False.elim (q.1 z)⟩
  · rename_i z
    split
    · rename_i h
      exact ⟨fun _=>⟨z,h⟩,fun _=>rfl⟩
    · rename_i k
      exact ⟨fun q=>False.elim ((by decide : (0:U)≠1) q),fun q=>False.elim (k q.2)⟩

theorem lift_small (s r : U) : (lift s r).toNat≤1 := by
  unfold lift
  split <;> decide

def Exact (s r : U) : Prop :=
  (transfer s r).toNat<5 ∧
  (transfer s r).toNat+5*(lift s r).toNat=s.toNat+r.toNat
end
end PhaseWitness

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PhaseWitness
open CyclotomicTable WordRecoveryBasis
section
theorem exact_local (s r : U) : Exact s r ↔ s.toNat+r.toNat<10 := by
  constructor
  · intro h
    rw [← h.2]
    have b := Nat.mul_le_mul_left 5 (lift_small s r)
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_lt_succ h.1) b)
      (by decide : 4+5*1<10)
  · intro ok
    have eq:=(word_add (s:=s) (r:=r) (Nat.lt_trans ok (by decide)))
    unfold Exact transfer lift
    dsimp only
    split
    · rename_i h
      rw [←eq]
      exact ⟨h,rfl⟩
    · rename_i h
      have sub : (5:U).toNat ≤ (s+r).toNat := Nat.le_of_not_gt h
      rw [word_diff sub,eq]
      change s.toNat+r.toNat-5<5 ∧ s.toNat+r.toNat-5+5=s.toNat+r.toNat
      rw [eq] at sub
      refine ⟨Nat.lt_of_not_ge ?_,putBack sub⟩
      intro wide
      exact Nat.not_le_of_gt ok
        (Nat.le_trans (Nat.add_le_add_right wide 5) (Nat.le_of_eq (putBack sub)))

theorem receipt_value {t r k : Nat} (small : r<5) (e : r+5*k=t) :
    r=t%5 := by
  rw [← e,Nat.mul_comm 5,periods _ _ _ (by decide),modSmall small]

theorem residue {s r : U} (ok : Exact s r) :
    (transfer s r).toNat=(s.toNat+r.toNat)%5 :=
  receipt_value ok.1 ok.2

theorem crossing {t r k : Nat} (small : r<5) (e : r+5*k=t) (bit : k≤1) :
    k=if t<5 then 0 else 1 := by
  cases k with
  | zero =>
    have u : r=t:=e
    rw [←u]
    split
    · rfl
    · rename_i h;exact False.elim (h small)
  | succ k =>
    have z := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ bit)
    rw [z] at e ⊢
    have h : 5 ≤ t := Nat.le_trans (Nat.le_add_left 5 r) (Nat.le_of_eq e)
    split
    · rename_i low; exact False.elim (Nat.not_lt_of_ge h low)
    · rfl

theorem carry_value {s r : U} (ok : Exact s r) :
    (lift s r).toNat=if s.toNat+r.toNat<5 then 0 else 1 :=
  crossing ok.1 ok.2 (lift_small _ _)

theorem local_guard {s r : U} (x : s.toNat<5) (y : r.toNat≤5) : Exact s r :=
  (exact_local s r).mpr (Nat.lt_of_le_of_lt
    (Nat.add_le_add (Nat.le_of_lt_succ x) y) (by decide : 4+5<10))

theorem guard_gap :
    ready 4 5=0 ∧ Exact 4 5 ∧ transfer 4 5=4 ∧ lift 4 5=1 ∧ ¬Exact 4 6 :=
  ⟨rfl,local_guard (by decide) (by decide),rfl,rfl,
    fun x => (by decide : ¬(4:U).toNat+(6:U).toNat<10) ((exact_local _ _).mp x)⟩

theorem wrapped :
    transfer 18446744073709551615 1=0 ∧ lift 18446744073709551615 1=0 ∧
    ¬Exact 18446744073709551615 1 :=
  ⟨rfl,rfl,fun x=>(by decide : ¬(18446744073709551615:U).toNat+(1:U).toNat<10)
    ((exact_local _ _).mp x)⟩
end
end PhaseWitness

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PhaseWitness
open CyclotomicTable WordRecoveryBasis
section
private theorem addRightCancel {a b : Nat} : (c : Nat) → a + c = b + c → a = b
  | 0, h => h
  | c + 1, h => addRightCancel c (Nat.succ.inj h)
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

def sumTo {α : Type} [Tally α] : Nat → (Nat → α) → α
  | 0, _ => Tally.zero
  | n + 1, f => Tally.add (sumTo n f) (f n)
def Balanced {A : Type} [Tally A] (s debit credit : Nat → A) (n : Nat) : Prop :=
  Tally.add (s n) (sumTo n debit) = Tally.add (s 0) (sumTo n credit)

theorem finite_balance {A : Type} [Tally A] (s debit credit : Nat → A) (N : Nat) :
    (∀ i, i<N → Tally.add (s (i+1)) (debit i) = Tally.add (s i) (credit i)) ↔
    (∀ n, n≤N → Balanced s debit credit n) := by
  constructor
  · intro step n
    induction n with
    | zero => intro; rfl
    | succ i ih =>
      intro hi
      have q := ih (Nat.le_of_succ_le hi)
      unfold Balanced at q ⊢
      rw [sumTo, sumTo, Tally.comm (sumTo i debit), ← Tally.assoc,
          step i hi, Tally.assoc (s i), Tally.comm (credit i), ← Tally.assoc,
          q, Tally.assoc]
  · intro total i hi
    have a := total i (Nat.le_of_lt hi)
    have b := total (i+1) hi
    unfold Balanced at a b
    rw [sumTo, sumTo, Tally.comm (sumTo i debit), ← Tally.assoc,
        ← Tally.assoc (s 0), ← a, Tally.assoc (s i), Tally.comm (sumTo i debit),
        ← Tally.assoc (s i)] at b
    exact Tally.cancel _ _ _ b

def bit (t : Nat) := if t<5 then 0 else 1

theorem bit_bound (t : Nat) : bit t≤1 := by unfold bit;split <;> decide

theorem unsigned_recovers {t : Nat} (cap : t<10) : t%5+5*bit t=t := by
  unfold bit
  split
  · rename_i h
    rw [modSmall h]
    rfl
  · rename_i h
    have big := Nat.le_of_not_gt h
    have lo:t-5<5:=by
      apply Nat.lt_of_not_ge
      intro wide
      exact Nat.not_le_of_gt cap (Nat.le_trans (Nat.add_le_add_right wide 5) (Nat.le_of_eq (putBack big)))
    rw [dropChunk (by decide : 0<5) big,modSmall lo]
    exact putBack big

def walk (x : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => a
  | i+1 => (walk x a i+x i)%5

def Conserved (s d x : Nat → Nat) (N : Nat) : Prop :=
  (∀ i, i<N → s (i+1)<5 ∧ d i≤1) ∧
  ∀ n, n≤N → Balanced s (fun i=>5*d i) x n

def Matches (s d x : Nat → Nat) (N : Nat) : Prop :=
  (∀ i, i≤N → s i=walk x (s 0) i) ∧
  ∀ i, i<N → walk x (s 0) i+x i < 10 ∧ d i=bit (walk x (s 0) i+x i)

theorem restore_all (s d x : Nat → Nat) (N : Nat) :
    Conserved s d x N ↔ Matches s d x N := by
  constructor
  · intro h
    have step:(∀ i, i<N → s (i+1)+5*d i=s i+x i):=
      (finite_balance s (fun i=>5*d i) x N).mpr h.2
    have e:∀ i, i≤N → s i=walk x (s 0) i:=by
      intro i
      induction i with
      | zero => intro; rfl
      | succ i ih =>
        intro hi
        have eq:=receipt_value (h.1 i hi).1 (step i hi)
        rw [eq,ih (Nat.le_of_succ_le hi),walk]
    refine ⟨e,?_⟩
    intro i hi
    rw [←e i (Nat.le_of_lt hi)]
    obtain ⟨r,b⟩:=h.1 i hi
    refine ⟨?_,crossing r (step i hi) b⟩
    rw [←step i hi]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_lt_succ r) (Nat.mul_le_mul_left 5 b))
      (by decide : 4+5*1<10)
  · intro h
    constructor
    · intro i hi
      rw [h.1 (i+1) hi,walk,(h.2 i hi).2]
      exact ⟨modBound (by decide) _,bit_bound _⟩
    · apply (finite_balance s (fun i=>5*d i) x N).mp
      intro i hi
      change s (i+1)+5*d i=s i+x i
      rw [h.1 _ hi,h.1 _ (Nat.le_of_lt hi),walk,(h.2 i hi).2]
      exact unsigned_recovers (h.2 i hi).1

theorem amounts (x : Nat → Nat) (a n : Nat) :
    walk x a n = (a+sumTo n x)%5 ∨ n=0 := by
  cases n with
  | zero => exact Or.inr rfl
  | succ n =>
    left
    induction n with
    | zero => rw [walk];change _=(a+(0+x 0))%5;rw [Nat.zero_add];rfl
    | succ i ih =>
      rw [walk,ih]
      change _=(a+(sumTo (i+1) x+x (i+1)))%5
      rw [←Nat.add_assoc,addReduce _ _ 5 (by decide)]
end
end PhaseWitness

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PhaseWitness
open CyclotomicTable WordRecoveryBasis
section
def machine (x : Nat → U) (a : U) : Nat → U
  | 0 => a
  | i+1 => transfer (machine x a i) (x i)

def reading (x : Nat → U) (i : Nat) := (x i).toNat
def releases (x : Nat → U) (a : U) (i : Nat) := (lift (machine x a i) (x i)).toNat

def Safe (x : Nat → U) (a : U) (N : Nat) : Prop :=
  ∀ i, i<N → (machine x a i).toNat+(x i).toNat<10

theorem same_words (x : Nat → U) (a : U) (N : Nat) :
    Conserved (reading (machine x a)) (releases x a) (reading x) N ↔
    Matches (reading (machine x a)) (releases x a) (reading x) N :=
  restore_all _ _ _ _

theorem limits (x : Nat → U) (a : U) (N : Nat) :
    Safe x a N ↔ Conserved (reading (machine x a)) (releases x a) (reading x) N := by
  constructor
  · intro h
    have e:∀ i, i<N → Exact (machine x a i) (x i) :=
      fun i hi=>(exact_local _ _).mpr (h i hi)
    refine ⟨fun i hi=>⟨(e i hi).1,lift_small _ _⟩,?_⟩
    exact (finite_balance _ _ _ _).mp (fun i hi=>(e i hi).2)
  · intro h i hi
    have step:=(finite_balance (reading (machine x a)) (fun j=>5*(releases x a j)) (reading x) N).mpr h.2
    exact (exact_local _ _).mp ⟨(h.1 i hi).1,step i hi⟩

theorem machine_exact (x : Nat → U) (a : U) (N : Nat) :
    Safe x a N ↔ Matches (reading (machine x a)) (releases x a) (reading x) N :=
  (limits x a N).trans (same_words x a N)

theorem chain_bound {x : Nat → U} {a : U} {N : Nat} (start : a.toNat<5)
    (small : ∀ i, i<N → (x i).toNat≤5) :
    Safe x a N ∧ (machine x a N).toNat<5 := by
  induction N with
  | zero => exact ⟨fun i h=>False.elim (Nat.not_lt_zero i h),start⟩
  | succ i ih =>
    obtain ⟨h,lt⟩:=ih (fun j hj=>small j (Nat.lt_trans hj (Nat.lt_succ_self _)))
    have e:=local_guard lt (small i (Nat.lt_succ_self i))
    refine ⟨?_,e.1⟩
    intro j hj
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
    | inl l => exact h j l
    | inr eq => rw [eq]; exact (exact_local _ _).mp e

theorem full_range (c : U) :
    (∀ (a : U) (x : Nat → U) (N : Nat), a.toNat<5 → (∀ i, i<N → (x i).toNat≤c.toNat) →
       Matches (reading (machine x a)) (releases x a) (reading x) N) ↔ c.toNat≤5 := by
  constructor
  · intro q
    apply Nat.le_of_not_gt
    intro wide
    have m:=(machine_exact _ _ _).mpr (q 4 (fun _=>6) 1 (by decide) (fun _ _=>wide))
    exact (by decide : ¬ (4:U).toNat+(6:U).toNat<10) (m 0 (Nat.lt_succ_self _))
  · intro bound a x N start small
    exact (machine_exact _ _ _).mp
      (chain_bound start (fun i hi=>Nat.le_trans (small i hi) bound)).1

theorem final_value {x : Nat → U} {a : U} {N : Nat} (start : a.toNat<5) (safe : Safe x a N) :
    (machine x a N).toNat=(a.toNat+sumTo N (reading x))%5 := by
  change reading (machine x a) N=_
  rw [((machine_exact _ _ _).mp safe).1 _ (Nat.le_refl _)]
  cases amounts (reading x) a.toNat N with
  | inl e => exact e
  | inr e =>
    rw [e]
    exact (modSmall start).symm

theorem striking :
    Balanced (fun _ : Nat=>0) (fun i=>if i=0 then 5 else 0)
      (fun i=>if i=0 then 2 else 3) 2 ∧
    ¬Conserved (fun _=>0) (fun i=>if i=0 then 1 else 0) (fun i=>if i=0 then 2 else 3) 2 := by
  constructor
  · rfl
  · intro h
    exact (by decide : ¬(5:Nat)=2) (h.2 1 (by decide))
end
end PhaseWitness

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PhaseWitness
open CyclotomicTable WordRecoveryBasis
section
def side (a : Nat) := if a=0 then 1 else if a=5 then 1 else if a=8 then 1 else 0
def stripe (a : Nat) := if a<3 then 0 else if a<6 then 1 else 2
def shape (a : Nat) := stripe a+stripe a+side a
def channel (a b : Nat) :=
  let v:=if stripe a=stripe b then 1 else 2
  if side a=side b then v else 5-v

def code (q r : Q5) : Nat := (1+channel q.a r.a+channel q.b r.b+
    channel q.c r.c+channel q.d r.d+channel q.e r.e)%5

def assign (q r : Q5) : U :=
  paired (UInt64.ofNat q.a) (UInt64.ofNat q.b) (UInt64.ofNat q.c)
    (UInt64.ofNat q.d) (UInt64.ofNat q.e)
    (UInt64.ofNat r.a) (UInt64.ofNat r.b) (UInt64.ofNat r.c)
    (UInt64.ofNat r.d) (UInt64.ofNat r.e)

theorem channel_small (i j : Nat) : 0<channel i j ∧ channel i j<5 := by
  unfold channel
  dsimp only
  split <;> split <;> decide

theorem words_agree :
    allN 9 (fun i=>allN 9 (fun j=>decide
      ((lane (UInt64.ofNat i) (UInt64.ofNat j)).toNat=channel i j)))=true := by
  decide +kernel

theorem labels_agree :
    allN 9 (fun i=>decide ((label (UInt64.ofNat i)).toNat=shape i ∧ shape i<6))=true := by
  decide +kernel

theorem label_exact {i : Nat} (ok : i<9) :
    (label (UInt64.ofNat i)).toNat=shape i ∧ shape i<6 :=
  of_decide_eq_true (allN_sound _ _ labels_agree i ok)

theorem lane_exact {i j : Nat} (a : i<9) (b : j<9) :
    (lane (UInt64.ofNat i) (UInt64.ofNat j)).toNat=channel i j :=
  of_decide_eq_true (allN_sound _ _ (allN_sound _ _ words_agree i a) j b)

theorem running {s : U} {v i j : Nat} (p : s.toNat=v%5) (a : i<9) (b : j<9) :
    let l:=UInt64.ofNat i
    let r:=UInt64.ofNat j
    (step s l r).toNat=(v+channel i j)%5 := by
  have sm:s.toNat<5:=by rw [p]; exact modBound (by decide) _
  have f:=lane_exact a b
  have c:=local_guard sm (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_of_eq f) (channel_small i j).2))
  dsimp only [step]
  rw [residue c,p,f,addReduce _ _ 5 (by decide)]

theorem paired_exact {q r : Q5} (a : B9 q) (b : B9 r) : (assign q r).toNat=code q r := by
  have x:=running (s:=1) (v:=1) rfl a.1 b.1
  have y:=running x a.2.1 b.2.1
  have z:=running y a.2.2.1 b.2.2.1
  have w:=running z a.2.2.2.1 b.2.2.2.1
  exact running w a.2.2.2.2 b.2.2.2.2

theorem code_range (q r : Q5) : code q r<5 := modBound (by decide) _
end
end PhaseWitness

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PhaseWitness
open CyclotomicTable WordRecoveryBasis
section
def spread : Int → Nat
  | .ofNat n => n
  | .negSucc n => 4*(n+1)

theorem sub_cancel (x y : Nat) :
    spread (Int.subNatNat x y)%5=(x+4*y)%5 := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => rfl
    | succ y => rw [Nat.zero_add];rfl
  | succ x ih =>
    cases y with
    | zero => unfold Int.subNatNat;rw [Nat.zero_sub];rfl
    | succ y =>
      have e:Int.subNatNat (x+1) (y+1)=Int.subNatNat x y:=by
        unfold Int.subNatNat
        rw [Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub]
      rw [e,ih,Nat.mul_succ 4,Nat.succ_add,←Nat.add_assoc]
      exact (period _ _ (by decide : 0<5)).symm

theorem sign_sum (x y : Int) : spread (x+y)%5=(spread x+spread y)%5 := by
  cases x with
  | ofNat u =>
    cases y with
    | ofNat v => rfl
    | negSucc v => exact sub_cancel u (v+1)
  | negSucc u =>
    cases y with
    | ofNat v => rw [Nat.add_comm];exact sub_cancel v (u+1)
    | negSucc v =>
      change 4*(u+v+1+1)%5=(4*(u+1)+4*(v+1))%5
      rw [←Nat.left_distrib,Nat.succ_add u (v+1)]
      rfl

theorem merge {a b c d : Nat} (l : a%5=c%5) (r : b%5=d%5) :
    (a+b)%5=(c+d)%5 := by
  have pos : 0<5 := by decide
  rw [←addReduce a b 5 pos,←addReduceR (a%5) b 5 pos,l,r,
      addReduceR _ _ _ pos,addReduce _ _ _ pos]

theorem shuffle (a b c d : Nat) : (a+b)+(c+d)=(a+c)+(b+d) := by
  rw [Nat.add_assoc,Nat.add_assoc,Nat.add_left_comm b]

def mark (p : Pair) : Nat := (spread p.1+(spread p.2+spread p.2))%5

theorem mark_add (p q : Pair) : mark (pairAdd p q)=(mark p+mark q)%5 := by
  have u:=sign_sum p.2 q.2
  have z:=merge (sign_sum p.1 q.1) (merge u u)
  unfold mark pairAdd
  dsimp only
  rw [z,shuffle (spread p.2),shuffle (spread p.1) (spread q.1),
      addReduce _ _ _ (by decide),addReduceR _ _ _ (by decide)]

theorem mark_bounded (p : Pair) : mark p<5 := modBound (by decide) _

theorem mark_zero : mark (0,0)=0 := rfl

theorem mark_facts :
    allN 9 (fun i=>allN 9 (fun j=>decide (mark (coef i j)=channel i j)))=true := by
  decide +kernel

theorem mark_channel {i j : Nat} (x : i<9) (y : j<9) : mark (coef i j)=channel i j :=
  of_decide_eq_true (allN_sound _ _ (allN_sound _ _ mark_facts i x) j y)
end
end PhaseWitness

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PhaseWitness
open CyclotomicTable WordRecoveryBasis
section
theorem merge_six (a b c d e f : Nat) :
    ((a+(b+c)%5)%5+(d+(e+f)%5)%5)%5=(a+b+c+d+e+f)%5 := by
  have pos : 0<5:=by decide
  rw [addReduceR a (b+c) 5 pos,addReduceR d (e+f) 5 pos,addReduce _ _ 5 pos,addReduceR _ _ 5 pos]
  repeat rw [←Nat.add_assoc]

theorem inner_projection {q r : Q5} (x : B9 q) (y : B9 r) : mark (pairDot q r)=code q r := by
  unfold pairDot
  rw [mark_add,mark_add,mark_add,mark_add,mark_add,
      mark_channel (by decide : 8<9) (by decide : 8<9),mark_channel x.1 y.1,
      mark_channel x.2.1 y.2.1,mark_channel x.2.2.1 y.2.2.1,
      mark_channel x.2.2.2.1 y.2.2.2.1,mark_channel x.2.2.2.2 y.2.2.2.2,merge_six]
  rfl

theorem signed_projection {q r : Q5} (x : B9 q) (y : B9 r) :
    (assign q r).toNat=mark (rawDot q r).1.1 := by
  rw [dotCoef x y,inner_projection x y,paired_exact x y]

theorem projective_test {q r : Q5} (x : B9 q) (y : B9 r) :
    witness (assign q r)=1 ↔ mark (rawDot q r).1.1≠0 := by
  apply (accepted _).trans
  have e:=signed_projection x y
  constructor
  · intro h bad
    exact h.1 (UInt64.toNat_inj.mp (e.trans bad))
  · intro h
    refine ⟨?_,Nat.lt_of_le_of_lt (Nat.le_of_eq e) (mark_bounded _)⟩
    intro z
    apply h
    rw [←e,z]
    rfl

theorem raw_not_zero {q r : Q5} (x : B9 q) (y : B9 r)
    (out : witness (assign q r)=1) : rawDot q r≠integer 0 := by
  intro z
  have h:=(projective_test x y).mp out
  rw [z] at h
  exact h rfl

theorem report_iff {q r : Q5} (x : B9 q) (y : B9 r) :
    witness (assign q r)=1 ↔ code q r≠0 := by
  apply (projective_test x y).trans
  rw [dotCoef x y,inner_projection x y]
end
end PhaseWitness

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PhaseWitness
open CyclotomicTable WordRecoveryBasis
section
def passes (q r : Q5) := !(Nat.beq (code q r) 0)

noncomputable def inside (k : Nat) :=
  bank.all (fun q=>if Nat.beq q.a k then bank.all (passes q) else true)

theorem self_equal : ∀ x : Nat, Nat.beq x x=true := by
  intro x
  induction x with
  | zero => rfl
  | succ x h => exact h

theorem join (g : Nat → Bool) (n : Nat) (a : allN n g=true) (b : g n=true) :
    allN (n+1) g=true := @band_intro (allN n g) (g n) a b

theorem blue0 : inside 0=true := by decide +kernel
theorem blue1 : inside 1=true := by decide +kernel
theorem blue2 : inside 2=true := by decide +kernel
theorem blue3 : inside 3=true := by decide +kernel
theorem blue4 : inside 4=true := by decide +kernel
theorem blue5 : inside 5=true := by decide +kernel
theorem blue6 : inside 6=true := by decide +kernel
theorem blue7 : inside 7=true := by decide +kernel
theorem blue8 : inside 8=true := by decide +kernel

theorem pass_all : allN 9 inside=true :=
  (join inside 8 (join inside 7 (join inside 6 (join inside 5 (join inside 4 (join inside 3 (join inside 2 (join inside 1 (join inside 0 (rfl : allN 0 inside=true) blue0) blue1) blue2) blue3) blue4) blue5) blue6) blue7) blue8)

theorem enough (q r : Q5) (m : q∈bank) (n : r∈bank) : code q r≠0 := by
  have t:=fromAll _ (allN_sound _ _ pass_all q.a (bankBound m).1) m
  change (if Nat.beq q.a q.a then bank.all (passes q) else true)=true at t
  rw [self_equal] at t
  have a:=fromAll _ t n
  change Bool.not (Nat.beq (code q r) 0)=true at a
  intro h
  rw [h] at a
  exact bool_false_ne_true a
end
end PhaseWitness

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PhaseWitness
open CyclotomicTable WordRecoveryBasis
section
theorem clears {q r : Q5} (x : q∈bank) (y : r∈bank) :
    witness (assign q r)=1 := (report_iff (bankBound x) (bankBound y)).mpr (enough _ _ x y)

theorem nonzero_at {q r : Q5} (x : q∈bank) (y : r∈bank) :
    rawDot q r≠integer 0 := raw_not_zero (bankBound x) (bankBound y) (clears x y)

theorem certifies_both {q r : Q5} (x : q∈bank) (y : r∈bank) :
    (assign q r).toNat=mark (rawDot q r).1.1 ∧ witness (assign q r)=1 ∧
    mark (rawDot q r).1.1≠0 ∧ rawDot q r≠integer 0 := by
  have a:=bankBound x
  have b:=bankBound y
  have h:=clears x y
  exact ⟨signed_projection a b,h,(projective_test a b).mp h,raw_not_zero a b h⟩

theorem faithful_transport {E : Type} (eval : Eight → E)
    (faithful : ∀ z, eval z=eval (integer 0) → z=integer 0)
    {q r : Q5} (x : q∈bank) (y : r∈bank) :
    eval (rawDot q r)≠eval (integer 0) :=
  fun h=>nonzero_at x y (faithful _ h)

def anchor : Q5 := ⟨8,8,8,8,8⟩

theorem collisions :
    assign anchor ⟨0,0,0,0,8⟩=0 ∧ rawDot anchor ⟨0,0,0,0,8⟩=eight (-32) (-64) 0 0 0 0 0 0 ∧
    assign anchor ⟨0,1,3,5,6⟩=0 ∧ rawDot anchor ⟨0,1,3,5,6⟩=eight 0 0 (-16) (-8) 0 0 0 0 ∧
    assign anchor ⟨0,0,5,5,8⟩=0 ∧ rawDot anchor ⟨0,0,5,5,8⟩=integer 0 := by decide +kernel

theorem witness_one_way :
    (∃ q r, B9 q ∧ B9 r ∧ assign q r=0 ∧ rawDot q r=integer 0) ∧
    (∃ q r, B9 q ∧ B9 r ∧ assign q r=0 ∧ (rawDot q r).1.1=(0,0) ∧ rawDot q r≠integer 0) := by
  constructor
  · exact ⟨anchor,⟨0,0,5,5,8⟩,by unfold B9;decide,by unfold B9;decide,collisions.2.2.2.2⟩
  · have e:=collisions.2.2.2.1
    exact ⟨anchor,⟨0,1,3,5,6⟩,by unfold B9;decide,by unfold B9;decide,
      collisions.2.2.1,by rw [e];rfl,by rw [e];decide⟩

theorem pending_nonzero :
    ∃ q r, B9 q ∧ B9 r ∧ witness (assign q r)=0 ∧ rawDot q r≠integer 0 := by
  refine ⟨anchor,⟨0,0,0,0,8⟩,by unfold B9;decide,by unfold B9;decide,?_,?_⟩
  · rw [collisions.1];rfl
  · rw [collisions.2.1];decide
end
end PhaseWitness

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PhaseWitness
open CyclotomicTable WordRecoveryBasis
section
def Additive (m : Nat) (f : Pair → Nat) : Prop :=
  f (0,0)=0 ∧ ∀ p q, f (pairAdd p q)=(f p+f q)%m

def Blocks (m : Nat) : Prop :=
  0<m ∧ ∃ f, Additive m f ∧ ∀ q r, q∈bank → r∈bank → f (rawDot q r).1.1≠0

theorem five_works : Blocks 5 :=
  ⟨by decide,mark,⟨mark_zero,mark_add⟩,fun _ _ x y=>(certifies_both x y).2.2.1⟩

def rowZero : Q5 := ⟨0,0,1,8,6⟩
def rowFourteen : Q5 := ⟨1,0,6,6,1⟩

theorem actual_pair : rowZero ∈ bank ∧ rowFourteen ∈ bank ∧
    (rawDot rowZero rowFourteen).1.1=(24,0) :=
  ⟨List.Mem.head _,List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))),by decide +kernel⟩

noncomputable def line : Nat → Pair
  | 0 => (0,0)
  | n+1 => pairAdd (line n) (1,0)

theorem measured_line {m : Nat} {f : Pair → Nat} (ok : 0<m) (a : Additive m f)
    (n : Nat) : f (line n)=n*f (1,0)%m := by
  induction n with
  | zero =>
    rw [line,a.1,Nat.zero_mul,modSmall ok]
  | succ n ih =>
    rw [line,a.2,ih,addReduce _ _ m ok,Nat.succ_mul]

theorem narrow {m : Nat} (pos : 0<m) (small : m<5) : 24%m=0 := by
  have t:allN 5 (fun j=>decide (j=0 ∨ 24%j=0))=true:=by decide +kernel
  cases of_decide_eq_true (allN_sound _ _ t m small) with
  | inl z => exact False.elim (Nat.ne_of_gt pos z)
  | inr h => exact h

theorem lower_limit {m : Nat} (h : Blocks m) : 5≤m := by
  obtain ⟨pos,f,a,all⟩:=h
  apply Nat.le_of_not_gt
  intro small
  have bad:=all _ _ actual_pair.1 actual_pair.2.1
  have row : line 24=(24,0) := by decide
  apply bad
  rw [actual_pair.2.2,←row,measured_line pos a,←mulReduce 24 _ m pos,narrow pos small,Nat.zero_mul,
    modSmall pos]

theorem least_choice : Blocks 5 ∧ ∀ m, Blocks m → 5≤m :=
  ⟨five_works,fun _=>lower_limit⟩

theorem within_budget (m : Nat) : (∃ d, d≤m ∧ Blocks d) ↔ 5≤m := by
  constructor
  · intro h
    obtain ⟨d,a,b⟩:=h
    exact Nat.le_trans (lower_limit b) a
  · intro h
    exact ⟨5,h,five_works⟩
end
end PhaseWitness

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PhaseWitness
open CyclotomicTable WordRecoveryBasis
section
def pick (q : Q5) : Nat → Nat
  | 0 => q.a
  | 1 => q.b
  | 2 => q.c
  | 3 => q.d
  | _ => q.e

theorem pick_bound {q : Q5} (x : B9 q) (i : Nat) : pick q i < 9 := by
  cases i with
  | zero => exact x.1
  | succ i =>
    cases i with
    | zero => exact x.2.1
    | succ i =>
      cases i with
      | zero => exact x.2.2.1
      | succ i =>
        cases i with
        | zero => exact x.2.2.2.1
        | succ _ => exact x.2.2.2.2

def stream (q r : Q5) (i : Nat) : U :=
  lane (UInt64.ofNat (pick q i)) (UInt64.ofNat (pick r i))

theorem stream_bound {q r : Q5} (x : B9 q) (y : B9 r) (i : Nat) :
    0<(stream q r i).toNat ∧ (stream q r i).toNat<5 := by
  unfold stream
  rw [lane_exact (pick_bound x i) (pick_bound y i)]
  exact channel_small _ _

theorem slots_valid {q r : Q5} (x : B9 q) (y : B9 r) (i : Nat) :
    valid (UInt64.ofNat (pick q i)) (UInt64.ofNat (pick r i))=1 := by
  have sm : 9<UInt64.size:=by decide
  apply (legal _ _).mpr
  rw [word_read (Nat.lt_trans (pick_bound x i) sm),word_read (Nat.lt_trans (pick_bound y i) sm)]
  exact ⟨pick_bound x i,pick_bound y i⟩

theorem machine_pair (q r : Q5) : machine (stream q r) 1 5=assign q r := rfl

theorem paid_for {q r : Q5} (x : B9 q) (y : B9 r) :
    Safe (stream q r) 1 5 :=
  (chain_bound (a:=1) (by decide)
    (fun i _=>Nat.le_of_lt (stream_bound x y i).2)).1

theorem direct_charge {q r : Q5} (x : B9 q) (y : B9 r) :
    (assign q r).toNat+sumTo 5 (fun i=>5*(releases (stream q r) 1 i))=
    1+sumTo 5 (reading (stream q r)) :=
  (limits _ _ _).mp (paid_for x y) |>.2 5 (Nat.le_refl _)

theorem integrated_machine {q r : Q5} (x : q∈bank) (y : r∈bank) :
    let a:=stream q r
    let s:=reading (machine a 1)
    let d:=releases a 1
    machine a 1 5=assign q r ∧
    Conserved s d (reading a) 5 ∧ Matches s d (reading a) 5 ∧
    witness (machine a 1 5)=1 ∧ rawDot q r≠integer 0 := by
  have h:=paid_for (bankBound x) (bankBound y)
  exact ⟨rfl,(limits _ _ _).mp h,(machine_exact _ _ _).mp h,clears x y,nonzero_at x y⟩
end
end PhaseWitness

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PhaseWitness
open CyclotomicTable WordRecoveryBasis
section
@[noinline] def baseFive (a : UInt64) : UInt64 := a * 5
@[noinline] def baseSix (a : UInt64) : UInt64 := a * 6
def digitOK (d : UInt64) : UInt64 :=
  if d = 0 then 0 else if d < 5 then 1 else 0
def checkFour (a b c d : UInt64) : UInt64 :=
  digitOK a * digitOK b * digitOK c * digitOK d
def stamp (a b c d : UInt64) : UInt64 :=
  a + baseFive (b + baseFive (c + baseFive d))
def tag (a b c d e : UInt64) : UInt64 :=
  label a + baseSix (label b + baseSix (label c +
    baseSix (label d + baseSix (label e))))
def pair (a b c d : UInt64) : UInt64 :=
  if a = c then (if b = d then 1 else 0) else 0
def choose (a largest : UInt64) : UInt64 :=
  if a < largest then largest else a
end
end PhaseWitness

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PhaseWitness
open CyclotomicTable WordRecoveryBasis
section
def Into (w : U) (x n : Nat) : Prop := w.toNat=x ∧ x<n

theorem word_product {s r : U} (ok : s.toNat*r.toNat < UInt64.size) :
    (s*r).toNat=s.toNat*r.toNat := modSmall ok

theorem step_place {x y m : Nat} (h : x<m) :
    x+y*m < (y+1)*m := by
  rw [Nat.succ_mul,Nat.add_comm (y*m)]
  exact Nat.add_lt_add_right h _

theorem place_in {a b k : U} {x y m n : Nat} (i : Into a x m) (j : Into b y n)
    (r : k.toNat=m) (small : n*m < UInt64.size) :
    Into (a+b*k) (x+y*m) (n*m) := by
  have cap:=Nat.lt_of_lt_of_le (step_place (y:=y) i.2) (Nat.mul_le_mul_right m j.2)
  have f : a.toNat+b.toNat*k.toNat<UInt64.size := by
    rw [i.1,j.1,r]
    exact Nat.lt_trans cap small
  have e:=word_product (s:=b) (r:=k) (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) f)
  refine ⟨?_,cap⟩
  rw [word_add (show a.toNat+(b*k).toNat<UInt64.size by rw [e]; exact f),e,i.1,j.1,r]

def read4 (a b c d : Nat) := a+(b+(c+d*5)*5)*5

theorem stamp_exact {a b c d : U}
    (i : a.toNat<5) (j : b.toNat<5) (k : c.toNat<5) (l : d.toNat<5) :
    Into (stamp a b c d) (read4 a.toNat b.toNat c.toNat d.toNat) 625 :=
  place_in (k:=5) ⟨rfl,i⟩ (place_in (k:=5) ⟨rfl,j⟩
    (place_in (k:=5) ⟨rfl,k⟩ ⟨rfl,l⟩ rfl (by decide)) rfl (by decide)) rfl (by decide)

theorem read_unique {x y z w m : Nat} (h : x<m) (k : z<m) (e : x+y*m=z+w*m) :
    x=z ∧ y=w := by
  have unique : ∀ a b : Nat, a<b → ∀ i j : Nat, i<m → i+a*m≠j+b*m := by
    intro a b lt i j ilt eq
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (step_place ilt)
      (Nat.le_trans (Nat.mul_le_mul_right m lt) (Nat.le_add_left _ _))) eq
  have t:=Nat.lt_of_le_of_lt (Nat.zero_le _) h
  have a:=congrArg (fun r : Nat=>r%m) e
  change (x+y*m)%m=(z+w*m)%m at a
  rw [periods _ _ _ t,periods _ _ _ t,modSmall h,modSmall k] at a
  exact ⟨a,Nat.le_antisymm (Nat.le_of_not_gt fun f=>unique _ _ f _ _ k e.symm)
    (Nat.le_of_not_gt fun f=>unique _ _ f _ _ h e)⟩

theorem digit_ok (a : U) : digitOK a=1 ↔ a≠0 ∧ a.toNat<5 := accepted a

theorem digit_bound (a : U) : digitOK a=0 ∨ digitOK a=1 := by
  unfold digitOK
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem join_bits {a b : U} (x : a=0 ∨ a=1) (y : b=0 ∨ b=1) :
    (a*b=0 ∨ a*b=1) ∧ (a*b=1 ↔ a=1 ∧ b=1) := by
  cases x <;> cases y <;> subst a <;> subst b <;> decide

theorem four_ok (a b c d : U) : checkFour a b c d=1 ↔
    (a≠0 ∧ a.toNat<5) ∧ (b≠0 ∧ b.toNat<5) ∧
    (c≠0 ∧ c.toNat<5) ∧ (d≠0 ∧ d.toNat<5) := by
  have p:=join_bits (digit_bound a) (digit_bound b)
  have q:=join_bits p.1 (digit_bound c)
  have r:=join_bits q.1 (digit_bound d)
  constructor
  · intro h
    obtain ⟨s,t⟩:=r.2.mp h
    obtain ⟨u,v⟩:=q.2.mp s
    obtain ⟨x,y⟩:=p.2.mp u
    exact ⟨(digit_ok _).mp x,(digit_ok _).mp y,(digit_ok _).mp v,(digit_ok _).mp t⟩
  · intro h
    exact r.2.mpr ⟨q.2.mpr ⟨p.2.mpr ⟨(digit_ok _).mpr h.1,(digit_ok _).mpr h.2.1⟩,
      (digit_ok _).mpr h.2.2.1⟩,(digit_ok _).mpr h.2.2.2⟩

theorem pairs_ok (a b c d : U) : pair a b c d=1 ↔ a=c ∧ b=d := by
  unfold pair
  split
  · rename_i h
    split
    · rename_i f
      exact ⟨fun _=>⟨h,f⟩,fun _=>rfl⟩
    · rename_i f
      exact ⟨fun e=>False.elim ((by decide : (0:U)≠1) e),fun q=>False.elim (f q.2)⟩
  · rename_i h
    exact ⟨fun e=>False.elim ((by decide : (0:U)≠1) e),fun q=>False.elim (h q.1)⟩

theorem larger (a b : U) : (choose a b=a ∨ choose a b=b) ∧
    a.toNat≤(choose a b).toNat ∧ b.toNat≤(choose a b).toNat := by
  unfold choose
  split
  · rename_i h
    exact ⟨Or.inr rfl,Nat.le_of_lt h,Nat.le_refl _⟩
  · rename_i h
    exact ⟨Or.inl rfl,Nat.le_refl _,Nat.le_of_not_gt h⟩
end
end PhaseWitness

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PhaseWitness
open CyclotomicTable WordRecoveryBasis
section
def portrait (q : Q5) : Nat := shape q.a +
    (shape q.b + (shape q.c + (shape q.d + shape q.e * 6) * 6) * 6) * 6

def readTag (q : Q5) : U :=
  tag (UInt64.ofNat q.a) (UInt64.ofNat q.b) (UInt64.ofNat q.c)
    (UInt64.ofNat q.d) (UInt64.ofNat q.e)

theorem portrait_exact {q : Q5} (x : B9 q) : Into (readTag q) (portrait q) 7776 :=
  place_in (k:=6) (label_exact x.1) (place_in (k:=6) (label_exact x.2.1)
    (place_in (k:=6) (label_exact x.2.2.1)
      (place_in (k:=6) (label_exact x.2.2.2.1) (label_exact x.2.2.2.2)
        rfl (by decide)) rfl (by decide)) rfl (by decide)) rfl (by decide)

def Same (q r : Q5) : Prop := shape q.a=shape r.a ∧ shape q.b=shape r.b ∧
  shape q.c=shape r.c ∧ shape q.d=shape r.d ∧ shape q.e=shape r.e

theorem portrait_iff {q r : Q5} (x : B9 q) (y : B9 r) : portrait q=portrait r ↔ Same q r := by
  constructor
  · intro h
    obtain ⟨a,t⟩:=read_unique (label_exact x.1).2 (label_exact y.1).2 h
    obtain ⟨b,t⟩:=read_unique (label_exact x.2.1).2 (label_exact y.2.1).2 t
    obtain ⟨c,t⟩:=read_unique (label_exact x.2.2.1).2 (label_exact y.2.2.1).2 t
    exact ⟨a,b,c,read_unique (label_exact x.2.2.2.1).2 (label_exact y.2.2.2.1).2 t⟩
  · intro h
    unfold portrait
    rw [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]

theorem tag_iff {q r : Q5} (x : B9 q) (y : B9 r) : readTag q=readTag r ↔ Same q r := by
  have a:=(portrait_exact x).1
  have b:=(portrait_exact y).1
  constructor
  · intro h
    rw [h,b] at a
    exact (portrait_iff x y).mp a.symm
  · intro h
    rw [(portrait_iff x y).mpr h] at a
    exact UInt64.toNat_inj.mp (a.trans b.symm)

theorem channels_preserved : allN 9 (fun i=>allN 9 (fun j=>allN 9 (fun k=>decide
    (shape i=shape j → channel i k=channel j k ∧ channel k i=channel k j))))=true := by
  decide +kernel

theorem both_edges {i j k : Nat} (x : i<9) (y : j<9) (z : k<9) (t : shape i=shape j) :
    channel i k=channel j k ∧ channel k i=channel k j := by
  have h:=allN_sound _ _ (allN_sound _ _ (allN_sound _ _ channels_preserved i x) j y) k z
  exact of_decide_eq_true h t

theorem code_congr {q r x y : Q5} (m : B9 q) (n : B9 r) (s : B9 x) (t : B9 y)
    (a : portrait q=portrait r) (b : portrait x=portrait y) :
    code q x=code r y := by
  have u:=(portrait_iff m n).mp a
  have v:=(portrait_iff s t).mp b
  unfold code
  rw [(both_edges m.1 n.1 s.1 u.1).1,(both_edges m.2.1 n.2.1 s.2.1 u.2.1).1,
    (both_edges m.2.2.1 n.2.2.1 s.2.2.1 u.2.2.1).1,
    (both_edges m.2.2.2.1 n.2.2.2.1 s.2.2.2.1 u.2.2.2.1).1,
    (both_edges m.2.2.2.2 n.2.2.2.2 s.2.2.2.2 u.2.2.2.2).1,
    (both_edges s.1 t.1 n.1 v.1).2,(both_edges s.2.1 t.2.1 n.2.1 v.2.1).2,
    (both_edges s.2.2.1 t.2.2.1 n.2.2.1 v.2.2.1).2,
    (both_edges s.2.2.2.1 t.2.2.2.1 n.2.2.2.1 v.2.2.2.1).2,
    (both_edges s.2.2.2.2 t.2.2.2.2 n.2.2.2.2 v.2.2.2.2).2]
end
end PhaseWitness

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PhaseWitness
open CyclotomicTable WordRecoveryBasis
section
noncomputable def pairsVal (j : Nat) : Nat := nth 0
  [90,
  272,
  454,
  726,
  817,
  1000,
  1182,
  1994,
  2085,
  2176,
  2267,
  2358,
  2449,
  2540,
  2631,
  3450,
  3541,
  3632,
  3723,
  3814,
  3905,
  3996,
  4087,
  4276,
  4458,
  4730,
  4821,
  5004,
  5186,
  5368,
  6180,
  6271,
  6362,
  6453,
  6544,
  6635,
  6726,
  6817,
  7006,
  7278,
  7369,
  7552,
  7734,
  7916,
  8098] j

noncomputable def tableVal (j : Nat) : Nat := nth 0
  [16541859283840234220424627676716,
  22715444942001336703029623827708,
  28085018188312050752468085390168,
  26090810950582890469799066151408,
  14248977705558090826000213669747,
  28399463341161005368420062240496,
  27175437857393303639791741902996,
  8751705940353051805862420802699,
  25892175570047459085037248669956,
  18485538299430221551101682365239,
  19298660792297630209793081794916,
  12801435946988242473217114290531,
  16343223903274948478236450182124,
  9661370224554109331007543953031,
  9749709125584828317819653332124,
  26801672507071894414116107007424,
  9661195612750917670674195289031,
  18485545004956299066055891192067,
  22027143780136603113094226394944,
  12801429241816483240121678714031,
  13614740914977185392392275119984,
  8840212187982195310601655732464,
  8751880552600101175322866504587,
  27175525162739949157371654826624,
  22715441588683228430068689217492,
  14248977705459891021615346288563,
  14722869321378390720273286842988,
  28084930882538849541755999529972,
  28399466694022713524928870151624,
  27909800912579081723323870930448,
  11335527232795019033017278869924,
  24191605912091511087777906214031,
  9088214987192315088154686539031,
  26438834204225699804496962632484,
  10907205508562103900528530567087,
  24619836977599975543514155769964,
  12823678852293705704863899004567,
  22703279680549120364068445107444,
  22597812850549213762111498589124,
  18574935893265478570858052492988,
  28299609778170734067879994726063,
  9846864486841530740048675592948,
  26551740229680535245132171404972,
  24732746356163304936790588889124,
  11229973097328177218147595467492] j

noncomputable def fourVal (j : Nat) : Nat := nth 0
  [281,
  423,
  298,
  193,
  322,
  181,
  216,
  359,
  246,
  184,
  446,
  561,
  544,
  296,
  334,
  189,
  536,
  232,
  284,
  316,
  319,
  324,
  307,
  574,
  372,
  613,
  623,
  172,
  169,
  163,
  244,
  366,
  286,
  339,
  557,
  534,
  182,
  449,
  294,
  288,
  313,
  198,
  197,
  224,
  422] j

def firstVal : Nat := 28403489212504918535306294764374

noncomputable def blocksVal (j : Nat) : Nat := nth 0
  [746187121395380702249257102562239158975183868945735740939873025872452655300603509658180988976931178505667447105791507683063440982262898841873394690741502841965906179475062370699609354517780102686766679151049782573665302714095777734393008007188918321255587500476449569921306966175973751398749992682563191106340642065125218008105165740819427510654708971092348117855868131712,
  574419528537846102583064632831263660594279136588626540897251022094315438964901506446754904776750698646791408568993523545771101231288056152921753329259572614887107539845541899548406137971715744510143803294852169629237408053710047418460462107604697081292742677775315291926142815848219774608820897022540303509604092948911810954768845548326130673276556958262344970931678744522,
  702064565820638830055930522008907293558238412550079655050859301785349705243894175314745809005490892830011689643275306910676267061752599014802502569648821438715093763831490937239293551439622716548494430207403808854546516557356522823410472647405826975472219659622484404718551642918303136588297239427124185396954398110738977378046804553167233102705648140398921118726257325149,
  746174945127121432562656211617461141861859147569483266912510369251270863414100036285055430328121480291498667634841786654246317426436050966448242237653389870901765937589062125102549824579956752338189506794052349633557141455231027406467171218299994261474041220166596175116292857109296351437913667230778989921433894187973417953783674890380761376164580140318794183284963870575,
  660361931003588154888705235852829847616996787700806794746259920347020991743422647394103322274306133738963210353211857663760134647478360400440175949929904855508913458692667435548168638984851754656302865687367908246063052259420635810218499919571203284285298165739328336942654585842351470286187893294998271782997052553851242720942852873383837968668900667729333238895692984357,
  889466022807830143363700793243701121164075025959891059586512499823396659327601411191611608143496471326728157490778123080399908141881985765272389414516552783707509902886472375673494337999020145267606527997113622712467887755595810844855747190989630436445813838994788682274001297040423496845005505252801666771066350654385141180237734624120260688958246887922682603907390907384,
  618610738385545815152415187859455655136233708550500495394550288478029620667965982905297142252561229551456786029645944093731801909649337406926024563379375637857847843829562580072117225450114292402754909167574589943272641257063546837774063625223345223761434336151702312243229731306643508152298486102750860407169674444823649865880955909516050317586183858693970125684663313634,
  848697539434931162315106451325977887597618147257523681550264653430970349362164532883801992744844880062730392482826454179278229262014550325417203777869358301446112604515273718816181998257985266769251004872687657935332681077583355212845221722840035808011015554235525898155887218833395704839068251779673165867037254954524311676116083497721850240583215752043834013395898867967,
  660605202188851757738734667989585919422515097019254027369018757239749073593781026962168351487072280601825885278412145870935178175291692826436497939269281484581399591200455735942947769791089054508638708396347061476483499873632843415520775559041121701018409967647318027506929095569186241325260767188033939720676552764800131421574510088544684667360179536694273997484240479150,
  469134606511394814323472957277066164553814705873772476762327044222710817048009348181508247791720801714485524031536697140264487409529283994655560949424276241277283742749503375622374447222711542826752574700036431309933544051824009999056184681052000602933044722796810948137479842314364029520301262606266977205896131586477173347390437173107368725823046818595646451256291876542,
  316882054215678571456734755661167651176533732694603720640278824982271566444483204120160115910844802156620963371540789536663042547646471019066058714593650665934361571586286408724404405884414483213862713204474018497978834793341630117272936166916148714437759902840185041062294536515570789171065078664350762791490077851485266881041180994785301733147985107794942268849502811600,
  618023194204706966958096985282157128819893837592827641911704676445387214742324302514951926888899160602941795826209153348686986292478937581693503353104368814895823499219833686645736019841246440260789836944703587752493224500217357679183508031218710514744835661591427827826700032304608189248991298934711816406114684771730071513610479985389808466661156357131799318668051073615,
  702530475612133620454628005995788608588787976025367435832011754353158883686593008094406509247532295829087532610905381786720663983390175303093256491640930976323611950912759512102737562745335023365644352251848515740239038607213303749181925899368716582807950775898650065085117898171120555330552111425650655259225897062877890256648530137714605813047448846662926609983932181589,
  871912749262259866640442095915661250572964202408327552590641410005619437844234552657271414399217294611744894700515944453517234762711386846234811554029224592683138432910171058249842216471321190730108298414838783780182402070078328883022967096100375848198037933120563829277496622085765232112397886284626656766665784527123591015581414212059435096702899491232042815642160524491,
  763728886467729716510721504442407766417665036357392438576722975026596058416953230609582752691700510867861296487849551018140146336372058808993961561366904649592460903390673489198062041274332302446950281545326896224495861225276630667375074731795906903279256975650081425682094064743891922369790017308387817288717142193633389692850271298680151810657507182976203717439849370947,
  660837018443323165807844250609561087307578815867256281490678392919467195729134070523404103557909674417241542099025148109587868784614815007633668955499214673539530258474126860588482983294055429845469643006328365981626637293654460383115549343330819053980554463928239394353223902076072176490405375268874320049938622176615650912723371486211454388498636211523029519769071510372,
  845779667773023687273245061068350220573913256169273356623807680581454381963682465878739136885848388163665327121497090918248904229163765120064617807301741895622601202009804221305885335353146708800285198368949441948801577516402226424185813364442562747799689690153217615944166870319571087973487630953547264751140570344407578682726587208218304057054381859765099026357073912934,
  469113730585632150317581210025593674685462723004793853554329560753243925393949975230853947884083598048826264101738076212729594620959959600047360814609056353073939636450373779591208733797342164686313605247924591903100473764797384137103966504846929344388073641012933989085057804124547477375350811915423988707895145108850306909619350930220236156751075159863797408749835338337,
  570636450693578612580299126919987091300294844603356584294597634052227977031724239059249873547941959264633182844087714869752474941415294758789108107582991524534079863758380342213640918290352787834136693811509100709857936889583160471553067359197024075490436659285012159401334662226810404195828217648935977515648941171501638455913373311264847293576342788693694019839317921139,
  591510327077809593021980451409470301788329991877845519339826747278218631197093270277606973644144973221179952534137913806871529022265480207803005798097660008975392389383208303755156255207990879374082540260977336597991264335033868952274606996011010801359268634779429393694245392401972517060328925649804267326567863579056589575364590068781270292257186685697221382143860308382,
  741337672574037610753828195353478461525225013892096033306160679313401886793990188633876737684675558387780800357693606514050225750299456899841527876331604474252764852010718633410561693764078171154557868083984262737212220677360858448065297813538087033404014948016265595647643461509938314794302140769041689259761619229969391973178267047066352273439615097867977676771841273414,
  763728887855902209267347298698337751222629686200268587799997045046429053918356889144147865154929819534825683578036023015602848814277191388695329996919390273113200769442133717160501183582349082579191092889955759577773051926764998942152276149733748830518871809147273968420517815709395060192214189917993370181796173321506848073393073293789636502782332138799814955550099445612,
  870986671551900102523880851945509993759608721364801164980061409014621244207538747513529581194644630583070811586716913021453718982958045053832266581058476295270306875331414326967217268355966868655052249516128342189246351229408357085610951280662500270733826072024715648458988159825435146179388988609345481692600608002766640145419062883656873398624214869451273819260236318674,
  743853301523325987688918678336095673417630854715407569168894305316672569473421674372778983482034110682042420172977383197970556450858156962425092946328966319813282503207352503125056817612430480770089481750780058837777375893116981427811617320435253751711746713973391413331962614447573060831807208840460685457305702975729085313368685936009195980127433289232963670259016913687,
  169826427450175006876525385903866981533146505110397927364586534364886509623426401659455195729452994803098767864805154542505643050435661755188768988484044569070605230095363518245468119716062536238115902520580074655352905946871994141038757210468416892770780282583212919836171002780692229701213518119270460434134505996279607454780527912821293881591065356350870038478958771415,
  660605196757996410247398390958409657300161999842128695838356562234707518124419188258783196942428106031201971045909407600673707675566648253392050766400348703150213577588546488799326395570038508298509314732382720259750956842547889974601615730219283727498719312095036949157270492858600593279081484345138006100449855682578557430196865072316362310083947229224424643757016373425,
  745976770252629342733205165608355574822198931109624784552791807707195216477336238099844433276643157771816234832441122690886986244601950906618362315150600047176685130897207136863874035577999721812861780266339079608422784949655084583673407061857179476283710472067464835028308874609282463400653113867111482966938697223074313717213372835831304945376171747478807951950000692267,
  487120104950935613522408095430984568074257203907366515961062114516482426439435075006663011490797704965354772151473442084126057082095443892489709855552122203485200195485947951870410657604115965719823713764276567209442044451896449234625127627053650288120984381260022798775415961551777063425233895901112289073233510700392620855908426209518314533532605769224102637730406065775,
  887527642896992792425547093963951867101705974521952160692754775523738656546073336519821452662877662851039723631144253369080308329088900239502623879700692559612800841810007457268348578930111133037031891060836524030968966520715077929191111225961643262435017925423466686518012512894638303417452573679373924046406430908316654936777833777698701079857666508829346754793396556139,
  746049634426540300955403147347525572553575141169279986151874876330169044552943773843271099836940660412139974729897387095166029744097814767211037061163917122489039794111566668198262220947333330274073454346802761902291674130685310410380455132135849591438189983591795208795027744854982212212747206295674778171015018322322271568257322011214454835878583586359275715464208374392,
  865738206424534492627543156400994793610661422920714497704842576011034267778562586322527065976324537300522367852381801441198514254431291652843003429481027733167640840468083982865823131227622400132369291819406224392950505648436697045827505316293936744895779472021424728017340911866204886881215353728008657661786563156232468636404362408637961846405632263222760573597638011337,
  702569651435649994048853001679191911439049196472394199311282769639331698781427302477026638742361311434534133618376228108971718731013273605807310262725893488816543262235509273486758395770371429126766730876630533196595508437356411649006877153226187333219239786051326773851944508647097507721849760864532804823137553844801899418884519758727949133508052573983505917954561437444,
  703301294987943970112373440464681312883347311112087906036934656995134174911942456492785870443095887205409706766258473848317919526233945353605026157640734305318109737656680367817382481778595239726682042618964205125080678311721270050925569273901970279403633261458204656224177323221360184247417256047134022585741257739465445221103232398955924227359700118601854492703776313827,
  617949875485305220392203744779134544157678677630395473526180567656966502874560222963807937432960590561234135762513126506147040784052600116772826422344827696115539474817541040327597573959011901770700133897433329691888040466373665427252941193514147436947028975414116094508773632382055619000278791396082877076782502489609957707325264866804453451613791201187225665133511006874,
  745270846237297789931323355379027024079821054198583921902814747343076984527421235711602305817402542047850102964588303266655696389526343913698709009190131727039796359633749101135754382610898317548855838355413418182670679288969596310800082328862247017558472611383299813356184191384756697156696618493125180532806240977391846023986380647999820764299166559178099776434577370014,
  616167270163890852970894579194840996210953727730001566409441116675600503771716316368326020465840424134616734403235289956335188829122777322975230150064798756589156761581515353257120571853444796294721522405326373906759068642117575185113306890940794126117970634873678984684747806557766252790922796212762104249370756187049358857791018787026360295085015505958512389100034454564,
  402284307873188249741027722318013934377225221864289069327502961675796658305295085785681588219067802687468291503038041708672596747714707700944942141641183516749092168701280028204924016828434612858209155907396256091543488492756331002664453296225832037202863542561197190917242773746364272350594278131499659387199412047544317975765948178197889980513623645324433459733774470047,
  591510096856601554317912417843004849474475581164444993755082131808970368463105644745547623312347147599878539898714805585587247389117562779593864416110640933337099386495925946692118889712298103009766257284435142904666423510248309403248516893836532848094118568396152963675194042138753631997928641777835730777147155013710535502549656196546940253185251029411974378344492267687,
  701600685397152356083890910150366895056516038316031189315277802525199361853004141583976157099913747179234597139524750658135903757240142925267463586309770685342298341354356313372855835292537180573155169475671048206078913467090194848752231375781236539140700693496152731192897228311964324918597285654809349896561172795667095942407159866572567250835654536993657283463390995284,
  487140944904452917884730753850872062535255441641711848740259076478089955446939495600515370604372437583886255932433408023665989514537145313710740301586972717144515136094709975981922283467804375039436663897703989934035888733350853887561347270947964898827785332742484829310228718546851868953302933465627381129070632287620843057939622646215694603471269378760882778316368540017,
  574326511181153375588619883783144080917446553213443324826998765315619891058985719714331657860403494243530151227714586694341679696324941313534732050631945825430930515984426600652856182216668943855880722874953095568062040333517829046626421770840254360383184459521707976627012854052223766238609561906827448131970835084069397764352492123336351471673307201086853462565169317175,
  724869533594534623426091127846410222775552245178313574267642399705087175206652622408782052297658661289640785964007471547781506538824933325110909208974446987664920354403701261938252632060090770537050690038523795049810963625471966594522676118907742263425589450959489872788760678966722197093429078786089364831112266817970453177739464194130796275774961611807059187335598074392,
  595200391970216658822881166979695890426151160071177870595101969645576562326159009582362140234913146775364877652002279357206986580335878305377030413739844725883475317712009249692644827887105423687696178873413156803805807192958182984549662199293947254212079165901072450359996454586721356413573563197109925708162126500868300076169085495417248766046316208081266278482079592755,
  618610049434311693877750666558655713494998859520770161246443013722878236916428333186453175530127749176685803278492424004618317536030445210795269653782816414761053587408122704558674128934601541166847967197469062119050134877547466306755586533618408876704037756572876555466623248010459959028989633900290953361651028600175946158227836471338275803873542133394174408027285076897,
  169826427337054715101882967981200642047123722085630167495497778822229437835347924437633566943724588848419627404775243579394427056094885949615211034922764429734901342356746180356108822564005156556080247159368922319999281880656705666531264641456619702800231011613085129711061790067343373843805401309278482878358945762163635619499083612011072480726122182389142147026528539875] j
end
end PhaseWitness

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PhaseWitness
open CyclotomicTable WordRecoveryBasis
section
theorem member_of_index {A : Type} (d : A) (l : List A) : ∀ i, i<l.length → nth d l i∈l := by
  induction l with
  | nil => exact fun i h=>False.elim (Nat.not_lt_zero i h)
  | cons a l ih =>
    intro i h
    cases i with
    | zero => exact List.Mem.head _
    | succ i => exact List.Mem.tail _ (ih _ (Nat.le_of_succ_le_succ h))

noncomputable def who (i : Nat) : Q5 := nth anchor bank (pairsVal i % 90)
noncomputable def twin (i : Nat) : Q5 := nth anchor bank (pairsVal i / 90)

def sameData (q r : Q5) := decide
  (q.a=r.a ∧ q.b=r.b ∧ q.c=r.c ∧ q.d=r.d ∧ q.e=r.e)

theorem data_eq {q r : Q5} (s : sameData q r=true) : q=r := by
  unfold sameData at s
  have t:=of_decide_eq_true s
  cases q with
  | mk a b c d e =>
    cases r with
    | mk x y z u v =>
      change a=x ∧ b=y ∧ c=z ∧ d=u ∧ e=v at t
      rw [t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2]

theorem data_self (q : Q5) : sameData q q=true :=
  decide_eq_true (show q.a=q.a ∧ q.b=q.b ∧ q.c=q.c ∧ q.d=q.d ∧ q.e=q.e
    from ⟨rfl,rfl,rfl,rfl,rfl⟩)

theorem pair_lengths : allN 45 (fun i=>decide
    (pairsVal i%90<bank.length ∧ pairsVal i/90<bank.length ∧
     portrait (who i)=portrait (twin i) ∧ sameData (who i) (twin i)=false))=true := by
  decide +kernel

theorem twin_members {i : Nat} (h : i<45) :
    who i∈bank ∧ twin i∈bank ∧ portrait (who i)=portrait (twin i) ∧ who i≠twin i := by
  obtain ⟨a,b,c,d⟩:=of_decide_eq_true (allN_sound _ _ pair_lengths i h)
  refine ⟨member_of_index _ _ _ a,member_of_index _ _ _ b,c,?_⟩
  intro e
  rw [e,data_self] at d
  exact bool_false_ne_true d.symm

theorem represented {i : Nat} (h : i<45) : who i∈bank := (twin_members h).1

noncomputable def someN (n : Nat) (g : Nat → Bool) : Bool :=
  Nat.rec false (fun i r => r || g i) n

theorem someN_sound (g : Nat → Bool) (n : Nat) (h : someN n g=true) :
    ∃ i, i<n ∧ g i=true := by
  induction n with
  | zero => exact False.elim (bool_false_ne_true h)
  | succ n ih =>
    change (someN n g || g n)=true at h
    cases p:someN n g with
    | false =>
      rw [p] at h
      exact ⟨n,Nat.lt_succ_self n,h⟩
    | true =>
      obtain ⟨i,u,v⟩:=ih p
      exact ⟨i,Nat.lt_trans u (Nat.lt_succ_self n),v⟩

noncomputable def identified (q : Q5) (i : Nat) := sameData q (who i) || sameData q (twin i)

theorem covered : bank.all (fun q=>someN 45 (identified q))=true := by decide +kernel

theorem pair_index {q : Q5} (h : q∈bank) : ∃ i, i<45 ∧ (q=who i ∨ q=twin i) := by
  obtain ⟨i,p,h⟩:=someN_sound (identified q) 45 (fromAll _ covered h)
  refine ⟨i,p,?_⟩
  unfold identified at h
  cases x:sameData q (who i) with
  | false =>
    rw [x] at h
    exact Or.inr (data_eq h)
  | true => exact Or.inl (data_eq x)

theorem to_index {q : Q5} {i : Nat} (u : i<45) (v : q=who i ∨ q=twin i) :
    portrait q=portrait (who i) := by
  cases v with
  | inl a => rw [a]
  | inr b => rw [b,(twin_members u).2.2.1]

theorem sample {q : Q5} (h : q∈bank) : ∃ i, i<45 ∧ portrait q=portrait (who i) := by
  obtain ⟨i,u,v⟩:=pair_index h
  exact ⟨i,u,to_index u v⟩
end
end PhaseWitness

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PhaseWitness
open CyclotomicTable WordRecoveryBasis
section
noncomputable def recordAt (i j : Nat) : Nat := tableVal i / 5^j % 5

theorem lookup_check : allN 45 (fun i=>allN 45 (fun j=>decide
    (recordAt i j=code (who i) (who j))))=true := by
  decide +kernel

theorem lookup {i j : Nat} (x : i<45) (y : j<45) :
    recordAt i j=code (who i) (who j) :=
  of_decide_eq_true (allN_sound _ _ (allN_sound _ _ lookup_check i x) j y)

noncomputable def scan (q : Q5) :=
  read4 (code q (who 0)) (code q (who 5)) (code q (who 16)) (code q (who 17))

noncomputable def scanWord (q : Q5) :=
  stamp (assign q (who 0)) (assign q (who 5)) (assign q (who 16)) (assign q (who 17))

noncomputable def scanCheck (q : Q5) :=
  checkFour (assign q (who 0)) (assign q (who 5)) (assign q (who 16)) (assign q (who 17))

theorem four_match : allN 45 (fun i=>decide (fourVal i=scan (who i)))=true := by
  decide +kernel

theorem four_injective : allN 45 (fun i=>allN 45 (fun j=>decide
    (fourVal i=fourVal j → i=j)))=true := by
  decide +kernel

theorem distinguish {i j : Nat} (a : i<45) (b : j<45)
    (e : scan (who i)=scan (who j)) : i=j := by
  have x:=of_decide_eq_true (allN_sound _ _ four_match i a)
  have y:=of_decide_eq_true (allN_sound _ _ four_match j b)
  rw [←x,←y] at e
  exact of_decide_eq_true (allN_sound _ _ (allN_sound _ _ four_injective i a) j b) e

theorem compareProbe {q r : Q5} (x : B9 q) (y : B9 r) (e : portrait q=portrait r)
    {i : Nat} (t : i<45) : code q (who i)=code r (who i) :=
  code_congr x y (bankBound (represented t)) (bankBound (represented t)) e rfl

theorem scan_uniform {q r : Q5} (x : B9 q) (y : B9 r) (e : portrait q=portrait r) :
    scan q=scan r := by
  have h:=@compareProbe q r x y e
  unfold scan
  rw [@h 0 (by decide),@h 5 (by decide),@h 16 (by decide),@h 17 (by decide)]

theorem scanning {q : Q5} (x : q∈bank) : Into (scanWord q) (scan q) 625 ∧ scanCheck q=1 := by
  have h : ∀ i, i<45 → assign q (who i) ≠ 0 ∧ (assign q (who i)).toNat<5 :=
    fun i m=>(accepted _).mp (clears x (represented m))
  have a:=h 0 (by decide)
  have b:=h 5 (by decide)
  have c:=h 16 (by decide)
  have d:=h 17 (by decide)
  have t:=stamp_exact a.2 b.2 c.2 d.2
  have p : ∀ i, i<45 → (assign q (who i)).toNat=code q (who i) :=
    fun i m=>paired_exact (bankBound x) (bankBound (represented m))
  rw [p 0 (by decide),p 5 (by decide),p 16 (by decide),p 17 (by decide)] at t
  exact ⟨t,(four_ok _ _ _ _).mpr ⟨a,b,c,d⟩⟩
end
end PhaseWitness

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PhaseWitness
open CyclotomicTable WordRecoveryBasis
section
theorem scan_iff {q r : Q5} (x : q∈bank) (y : r∈bank) :
    scan q=scan r ↔ portrait q=portrait r := by
  refine ⟨?_,scan_uniform (bankBound x) (bankBound y)⟩
  intro h
  obtain ⟨i,u,v⟩:=sample x
  obtain ⟨j,a,b⟩:=sample y
  have p:=scan_uniform (bankBound x) (bankBound (represented u)) v
  have t:=scan_uniform (bankBound y) (bankBound (represented a)) b
  rw [p,t] at h
  exact v.trans ((congrArg (fun k=>portrait (who k)) (distinguish u a h)).trans b.symm)

theorem scan_word {q r : Q5} (x : q∈bank) (y : r∈bank) :
    scanWord q=scanWord r ↔ scan q=scan r := by
  have a:=(scanning x).1.1
  have b:=(scanning y).1.1
  constructor
  · intro h
    rw [h,b] at a
    exact a.symm
  · intro h
    rw [h] at a
    exact UInt64.toNat_inj.mp (a.trans b.symm)

theorem tag_recovery {q r : Q5} (x : q∈bank) (y : r∈bank) :
    scanWord q=scanWord r ↔ readTag q=readTag r := by
  have i:=bankBound x
  have j:=bankBound y
  exact ((scan_word x y).trans (scan_iff x y)).trans ((portrait_iff i j).trans (tag_iff i j).symm)

theorem complete_observation {q r : Q5} (x : q∈bank) (y : r∈bank) :
    scanWord q=scanWord r ↔ ∀ z, z∈bank → assign q z=assign r z := by
  constructor
  · intro h z e
    have a:=bankBound x
    have b:=bankBound y
    have t:=bankBound e
    have p:=(scan_iff x y).mp ((scan_word x y).mp h)
    exact UInt64.toNat_inj.mp ((paired_exact a t).trans
      ((code_congr a b t t p rfl).trans (paired_exact b t).symm))
  · intro h
    unfold scanWord
    rw [h _ (represented (i:=0) (by decide)),h _ (represented (i:=5) (by decide)),
      h _ (represented (i:=16) (by decide)),h _ (represented (i:=17) (by decide))]

theorem same_index {q : Q5} (x : q∈bank) {i : Nat} (h : i<45) :
    scanWord q=scanWord (who i) ↔ q=who i ∨ q=twin i := by
  have y:=represented h
  have t:=(scan_word x y).trans (scan_iff x y)
  refine ⟨?_,fun v=>t.mpr (to_index h v)⟩
  intro e
  obtain ⟨j,a,b⟩:=pair_index x
  have eq:=((scan_iff x (represented a)).mpr (to_index a b)).symm.trans ((scan_word x y).mp e)
  rw [←distinguish a h eq]
  exact b

theorem two_left {q : Q5} (x : q∈bank) :
    ∃ a b, a∈bank ∧ b∈bank ∧ a≠b ∧
      ∀ r, r∈bank → ((∀ z, z∈bank → assign r z=assign q z) ↔ r=a ∨ r=b) := by
  obtain ⟨i,u,v⟩:=pair_index x
  obtain ⟨a,b,_,s⟩:=twin_members u
  refine ⟨who i,twin i,a,b,s,?_⟩
  intro r y
  have t:=(same_index x u).mpr v
  apply (complete_observation y x).symm.trans
  rw [t]
  exact same_index y u

theorem distinct_indices {i j : Nat} (x : i<45) (y : j<45) (d : i≠j) :
    scanWord (who i)≠scanWord (who j) := by
  intro e
  exact d (distinguish x y ((scan_word (represented x) (represented y)).mp e))
end
end PhaseWitness

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PhaseWitness
open CyclotomicTable WordRecoveryBasis
section
def prior (i : Nat) := firstVal / 5^i % 5

noncomputable def block (i j k : Nat) :=
  (blocksVal i / (45^5)^j) / 45^k % 45

noncomputable def later (i j : Nat) :=
  recordAt (block i j 0) j

noncomputable abbrev Compatible (i j a b w : Nat) :=
  recordAt w i=a ∧ recordAt w j=b

noncomputable abbrev Ensemble (i j p q a b c d e : Nat) :=
  a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<45 ∧
  Compatible i j p q a ∧ Compatible i j p q b ∧
  Compatible i j p q c ∧ Compatible i j p q d ∧ Compatible i j p q e

noncomputable def inspect (i j : Nat) := decide
  (Ensemble i j (prior i) (later i j) (block i j 0) (block i j 1)
    (block i j 2) (block i j 3) (block i j 4))

theorem all_choices : allN 45 (fun i=>allN 45 (inspect i))=true := by
  decide +kernel

theorem limits_after_two {i j : Nat} (x : i<45) (y : j<45) :
    ∃ a b c d e, Ensemble i j (prior i) (later i j) a b c d e := by
  have t:=allN_sound _ _ (allN_sound _ _ all_choices i x) j y
  exact ⟨block i j 0,block i j 1,block i j 2,block i j 3,block i j 4,of_decide_eq_true t⟩

noncomputable def TwoReplies (a b : Q5) (p q : Nat) (k : Nat) : Prop :=
  code (who k) a=p ∧ code (who k) b=q

theorem against_any {a b : Q5} {i j k p q : Nat}
    (sa : a∈bank) (sb : b∈bank) (x : i<45) (y : j<45) (z : k<45)
    (r : portrait a=portrait (who i)) (s : portrait b=portrait (who j))
    (h : Compatible i j p q k) : TwoReplies a b p q k := by
  have t:=bankBound (represented z)
  have f:=code_congr t t (bankBound sa) (bankBound (represented x)) rfl r
  have g:=code_congr t t (bankBound sb) (bankBound (represented y)) rfl s
  exact ⟨f.trans ((lookup z x).symm.trans h.1),g.trans ((lookup z y).symm.trans h.2)⟩
end
end PhaseWitness

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PhaseWitness
open CyclotomicTable WordRecoveryBasis
section
abbrev Linked (a b c d e : Nat) := a=b ∨ a=c ∨ a=d ∨ a=e ∨ b=c ∨ b=d ∨ b=e ∨ c=d ∨ c=e ∨ d=e

theorem finite_collision : allN 5 (fun a=>allN 5 (fun b=>allN 5 (fun c=>
    allN 5 (fun d=>allN 5 (fun e=>decide
    (a≠0 → b≠0 → c≠0 → d≠0 → e≠0 → Linked a b c d e))))))=true := by
  decide +kernel

theorem handful {a b c d e : Nat}
    (sa : a<5) (sb : b<5) (sc : c<5) (sd : d<5) (se : e<5)
    (ua : a≠0) (ub : b≠0) (uc : c≠0) (ud : d≠0) (ue : e≠0) :
    Linked a b c d e := by
  have t:=allN_sound _ _ (allN_sound _ _ finite_collision a sa) b sb
  have s:=allN_sound _ _ (allN_sound _ _ (allN_sound _ _ t c sc) d sd) e se
  exact of_decide_eq_true s ua ub uc ud ue

noncomputable def Clashes (u v w : Q5) (p q : Nat) : Prop :=
  ∃ x y, x∈bank ∧ y∈bank ∧ scanWord x≠scanWord y ∧
    code x u=p ∧ code y u=p ∧ code x v=q ∧ code y v=q ∧ code x w=code y w

theorem make_clash {u v w : Q5} {p q a b : Nat}
    (x : a<45) (y : b<45) (t : a<b)
    (r : TwoReplies u v p q a) (s : TwoReplies u v p q b)
    (e : code (who a) w=code (who b) w) : Clashes u v w p q :=
  ⟨who a,who b,represented x,represented y,distinct_indices x y (Nat.ne_of_lt t),
    r.1,s.1,r.2,s.2,e⟩

theorem ambiguity {u v w : Q5} {i j : Nat}
    (su : u∈bank) (sv : v∈bank) (sw : w∈bank) (x : i<45) (y : j<45)
    (r : portrait u=portrait (who i)) (s : portrait v=portrait (who j)) :
    Clashes u v w (prior i) (later i j) := by
  obtain ⟨a,b,c,d,e,pa,pb,pc,pd,pe,ka,kb,kc,kd,ke⟩:=limits_after_two x y
  have se:=pe
  have sd:=Nat.lt_trans pd se
  have sc:=Nat.lt_trans pc sd
  have sb:=Nat.lt_trans pb sc
  have sa:=Nat.lt_trans pa sb
  have ta:=against_any su sv x y sa r s ka
  have tb:=against_any su sv x y sb r s kb
  have tc:=against_any su sv x y sc r s kc
  have td:=against_any su sv x y sd r s kd
  have te:=against_any su sv x y se r s ke
  have nz : ∀ i, i<45 → code (who i) w≠0 := fun _ h=>enough _ _ (represented h) sw
  have hit:=handful (code_range (who a) w) (code_range (who b) w)
    (code_range (who c) w) (code_range (who d) w) (code_range (who e) w)
    (nz a sa) (nz b sb) (nz c sc) (nz d sd) (nz e se)
  rcases hit with hab|hac|had|hae|hbc|hbd|hbe|hcd|hce|hde
  · exact make_clash sa sb pa ta tb hab
  · exact make_clash sa sc (Nat.lt_trans pa pb) ta tc hac
  · exact make_clash sa sd (Nat.lt_trans pa (Nat.lt_trans pb pc)) ta td had
  · exact make_clash sa se (Nat.lt_trans pa (Nat.lt_trans pb (Nat.lt_trans pc pd))) ta te hae
  · exact make_clash sb sc pb tb tc hbc
  · exact make_clash sb sd (Nat.lt_trans pb pc) tb td hbd
  · exact make_clash sb se (Nat.lt_trans pb (Nat.lt_trans pc pd)) tb te hbe
  · exact make_clash sc sd pc tc td hcd
  · exact make_clash sc se (Nat.lt_trans pc pd) tc te hce
  · exact make_clash sd se pd td te hde
end
end PhaseWitness

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PhaseWitness
open CyclotomicTable WordRecoveryBasis
section
theorem first_branch {a b : Q5} {i j : Nat}
    (sa : a∈bank) (sb : b∈bank) (x : i<45) (y : j<45)
    (r : portrait a=portrait (who i)) (s : portrait b=portrait (who j)) :
    ∃ z, z∈bank ∧ code z a=prior i ∧ code z b=later i j := by
  obtain ⟨_,_,_,_,e,_,_,_,_,u,_,_,_,_,v⟩:=limits_after_two x y
  exact ⟨who e,represented u,against_any sa sb x y u r s v⟩

theorem prior_cost {a : Q5} (x : a∈bank) :
    ∃ p, (∃ h, h∈bank ∧ code h a=p) ∧ ∀ b, b∈bank →
      ∃ q, (∃ h, h∈bank ∧ code h a=p ∧ code h b=q) ∧ ∀ c, c∈bank → Clashes a b c p q := by
  obtain ⟨i,u,v⟩:=sample x
  obtain ⟨h,s,e,_⟩:=first_branch x x u u v v
  refine ⟨prior i,⟨h,s,e⟩,?_⟩
  intro b y
  obtain ⟨j,r,t⟩:=sample y
  exact ⟨later i j,first_branch x y u r v t,fun _ z=>ambiguity x y z u r v t⟩

theorem assign_word {q r : Q5} (x : q∈bank) (y : r∈bank) :
    assign q r=UInt64.ofNat (code q r) := by
  have cap:=Nat.lt_trans (code_range q r) (by decide : 5<UInt64.size)
  exact UInt64.toNat_inj.mp ((paired_exact (bankBound x) (bankBound y)).trans (word_read cap).symm)

def reads (a : Q5) (b : U → Q5) (c : U → U → Q5) (z : Q5) : U × U × U :=
  let p:=assign z a
  let q:=assign z (b p)
  (p,q,assign z (c p q))

noncomputable def LegalPlan (a : Q5) (b : U → Q5) (c : U → U → Q5) : Prop :=
  a∈bank ∧ ∀ z, z∈bank → b (assign z a)∈bank ∧ c (assign z a) (assign z (b (assign z a)))∈bank

theorem three_too_few {a : Q5} {b : U → Q5} {c : U → U → Q5}
    (h : LegalPlan a b c) :
    ∃ x y, x∈bank ∧ y∈bank ∧ reads a b c x=reads a b c y ∧
      scanWord x≠scanWord y ∧ readTag x≠readTag y := by
  obtain ⟨p,⟨u,x,hu⟩,r⟩:=prior_cost h.1
  have hb:=(h.2 u x).1
  rw [assign_word x h.1,hu] at hb
  obtain ⟨q,⟨v,y,hv,kv⟩,s⟩:=r _ hb
  have hc:=(h.2 v y).2
  rw [assign_word y h.1,hv,assign_word y hb,kv] at hc
  obtain ⟨m,n,f,g,d,e,t,k,l,w⟩:=s _ hc
  refine ⟨m,n,f,g,?_,d,fun eq=>d ((tag_recovery f g).mpr eq)⟩
  unfold reads
  dsimp only
  rw [assign_word f h.1,e,assign_word g h.1,t,assign_word f hb,k,assign_word g hb,l,
    assign_word f hc,w,assign_word g hc]

theorem decoder_limit {a : Q5} {b : U → Q5} {c : U → U → Q5}
    (h : LegalPlan a b c) (decode : U × U × U → U) :
    ¬∀ z, z∈bank → decode (reads a b c z)=readTag z := by
  intro ok
  obtain ⟨x,y,p,q,e,_,t⟩:=three_too_few h
  have hm:=ok x p
  rw [e,ok y q] at hm
  exact t hm.symm
end
end PhaseWitness

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PhaseWitness
open CyclotomicTable WordRecoveryBasis
section
noncomputable def seek (w : U) : Nat → Nat
  | 0 => 45
  | n+1 => if scanWord (who n)=w then n else seek w n

theorem search_result (w : U) (n : Nat) :
    (seek w n<n ∧ scanWord (who (seek w n))=w) ∨
    (seek w n=45 ∧ ∀ i, i<n → scanWord (who i)≠w) := by
  induction n with
  | zero => exact Or.inr ⟨rfl,fun _ h=>False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    rw [seek]
    split
    · rename_i h
      exact Or.inl ⟨Nat.lt_succ_self _,h⟩
    · rename_i h
      cases ih with
      | inl t => exact Or.inl ⟨Nat.lt_trans t.1 (Nat.lt_succ_self _),t.2⟩
      | inr t =>
        refine Or.inr ⟨t.1,?_⟩
        intro i l
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with
        | inl z => exact t.2 _ z
        | inr z => rw [z]; exact h

noncomputable def locate (w : U) := seek w 45

theorem impossible_scan (w : U) :
    locate w=45 ↔ ∀ q, q∈bank → scanWord q≠w := by
  cases search_result w 45 with
  | inl t =>
    exact ⟨fun h=>False.elim (Nat.ne_of_lt t.1 h),fun h=>False.elim (h _ (represented t.1) t.2)⟩
  | inr t =>
    refine ⟨?_,fun _=>t.1⟩
    intro _ q y e
    obtain ⟨i,u,v⟩:=pair_index y
    exact t.2 _ u (((same_index y u).mpr v).symm.trans e)

theorem found {q : Q5} (x : q∈bank) :
    locate (scanWord q)<45 ∧ scanWord (who (locate (scanWord q)))=scanWord q := by
  cases search_result (scanWord q) 45 with
  | inl t => exact t
  | inr t => exact False.elim ((impossible_scan _).mp t.1 _ x rfl)

noncomputable def decodeTag (w : U) := readTag (who (locate w))

theorem four_suffice {q : Q5} (x : q∈bank) :
    scanCheck q=1 ∧ (scanWord q).toNat<625 ∧ decodeTag (scanWord q)=readTag q ∧
    (q=who (locate (scanWord q)) ∨ q=twin (locate (scanWord q))) := by
  obtain ⟨u,v⟩:=found x
  exact ⟨(scanning x).2,Nat.lt_of_le_of_lt (Nat.le_of_eq (scanning x).1.1) (scanning x).1.2,
    (tag_recovery (represented u) x).mp v,
    (same_index x u).mp v.symm⟩

theorem sharp_cost (a : Q5) (b : U → Q5) (c : U → U → Q5) (h : LegalPlan a b c) :
    (∀ z, z∈bank → decodeTag (scanWord z)=readTag z) ∧
    (∀ decode : U × U × U → U, ¬∀ z, z∈bank → decode (reads a b c z)=readTag z) :=
  ⟨fun _ hq=>(four_suffice hq).2.2.1,decoder_limit h⟩
end
end PhaseWitness
