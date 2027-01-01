set_option genInjectivity false
/- SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
   Natsuki Yamaguchi · Copull
   https://copull.ai
   https://github.com/copull-ai/proofs

   A symplectic alphabet for unsigned Pauli supports. -/
namespace QldpcCongruentProof

inductive Letter where
  | one
  | x
  | z
  | y

namespace Letter

def bitX : Letter → Bool
  | one => false
  | x => true
  | z => false
  | y => true

def bitZ : Letter → Bool
  | one => false
  | x => false
  | z => true
  | y => true

def bits (a b : Bool) : Letter :=
  match a with
  | false => match b with
    | false => one
    | true => z
  | true => match b with
    | false => x
    | true => y

def fuse (a b : Letter) : Letter :=
  bits (Bool.xor a.bitX b.bitX) (Bool.xor a.bitZ b.bitZ)

def pair (a b : Letter) : Bool :=
  Bool.xor (a.bitX && b.bitZ) (a.bitZ && b.bitX)

end Letter

end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Pulse

/- A shared syndrome increment acts on every packed bit. -/
def step (value increment : UInt64) : UInt64 :=
  if increment < 1 then value else 18446744073709551615 - value

def bitStep (value increment : UInt64) : UInt64 :=
  if increment < 1 then value else if value < 1 then 1 else 0

def flag (word : UInt64) : Bool :=
  if word < 1 then false else true

def transport {A B I : Type} (f : A → I → A) (g : B → I → B)
    (view : A → B) : Prop :=
  ∀ s i, view (f s i) = g (view s) i

def trace {A I : Type} (f : A → I → A) (s : A) (input : Nat → I) : Nat → A
  | 0 => s
  | t+1 => f (trace f s input t) (input t)

theorem naturality {A B I : Type} (f : A → I → A) (g : B → I → B)
    (view : A → B) (stepLaw : transport f g view)
    (s : A) (input : Nat → I) (t : Nat) :
    view (trace f s input t) = trace g (view s) input t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact (stepLaw _ _).trans (congrArg (fun u => g u (input t)) ih)

def parity (s : Bool) (word : UInt64) : Bool := Bool.xor s (flag word)

theorem readBit : transport bitStep parity flag := by
  intro s u
  unfold bitStep parity
  by_cases hu : u < 1
  · rw [ite_eq_left hu]
    have he : flag u = false := ite_eq_left hu
    rw [he]
    cases flag s <;> rfl
  · rw [ite_eq_right hu]
    have he : flag u = true := ite_eq_right hu
    rw [he]
    by_cases hs : s < 1
    · have h : flag s = false := ite_eq_left hs
      rw [ite_eq_left hs,h]
      rfl
    · have h : flag s = true := ite_eq_right hs
      rw [ite_eq_right hs,h]
      rfl

theorem bitTruth (s : UInt64) (input : Nat → UInt64) (t : Nat) :
    flag (trace bitStep s input t) = trace parity (flag s) input t :=
  naturality _ _ _ readBit _ _ _

theorem distinct : flag (bitStep 0 0) ≠ flag (bitStep 0 1) := by
  intro h
  cases h

theorem rebuild {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    cases a with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ a =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

theorem strip (n m : Nat) : n + m - m = n := by
  induction m with
  | zero => rfl
  | succ m ih => exact (Nat.succ_sub_succ_eq_sub ..).trans ih

theorem once (m r : Nat) (h : r < m) : (m + r) % m = r := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le r) h
  have le : m ≤ m + r := Nat.le_add_right _ _
  have sub : m + r - m = r := (congrArg (fun n => n - m) (Nat.add_comm m r)).trans (strip r m)
  generalize he : m + r = u at *
  cases u with
  | zero => exact False.elim (Nat.not_le_of_gt hm le)
  | succ u =>
    change (if m ≤ u+1 then Nat.modCore (u+1) m else u+1) = r
    rw [ite_eq_left le]
    unfold Nat.modCore
    split
    · rw [Nat.modCore.go]
      split
      · rw [Nat.modCore.go]
        split
        · rename_i hle
          rw [sub] at hle
          exact False.elim (Nat.not_le_of_gt h hle)
        · exact sub
      · exact False.elim ((by assumption : ¬ m ≤ u + 1) le)
    · exact False.elim ((by assumption : ¬ 0 < m) hm)

end Pulse
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Pulse

def limit : Nat := 18446744073709551615

theorem wrapped (b a m : Nat) (h : b ≤ a) (lt : a < m) :
    (m - b + a) % m = a - b := by
  have t := Nat.lt_of_le_of_lt (Nat.sub_le a b) lt
  have rb := rebuild (Nat.le_of_lt (Nat.lt_of_le_of_lt h lt))
  have e : m - b + a = m + (a - b) := by
    calc
      _ = m - b + (a - b + b) := congrArg (fun u => m - b + u) (rebuild h).symm
      _ = _ := by rw [← Nat.add_assoc, Nat.add_right_comm, rb]
  rw [e]
  exact once _ _ t

theorem subtract (w : UInt64) :
    (18446744073709551615 - w).toNat = limit - w.toNat := by
  have h : w.toNat.succ ≤ limit.succ := w.toNat_lt_size
  have lt : limit < 2 ^ 64 := by decide
  rw [UInt64.toNat_sub]
  exact wrapped _ limit _ (Nat.le_of_succ_le_succ h) lt

def mirror (s : Nat) (word : UInt64) : Nat :=
  if word < 1 then s else limit - s

theorem readWord : transport step mirror UInt64.toNat := by
  intro value word
  unfold step mirror
  split
  · rfl
  · exact subtract value

theorem wordTruth (s : UInt64) (input : Nat → UInt64) (t : Nat) :
    (trace step s input t).toNat = trace mirror s.toNat input t :=
  naturality _ _ _ readWord _ _ _

end Pulse
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Pulse

def digit (b : Bool) : Nat := if b then 1 else 0

def pack (values : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t+1 => 2 * pack values t + digit (values t)

def ones : Nat → Nat
  | 0 => 0
  | t+1 => 2 * ones t + 1

theorem shuffle (a b c d : Nat) : a + b + (c + d) = a + c + (b + d) := by
  rw [← Nat.add_assoc, Nat.add_right_comm a b c, Nat.add_assoc]

theorem complement (values : Nat → Bool) (n : Nat) :
    pack values n + pack (fun i => !(values i)) n = ones n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have inv (v : Bool) : digit v + digit (!v) = 1 := by cases v <;> rfl
    change 2 * pack values n + digit (values n) +
      (2 * pack (fun i => !(values i)) n + digit (!(values n))) = 2 * ones n + 1
    rw [shuffle, ← Nat.mul_add, ih, inv]

def columns (values : Nat → Bool) (word : UInt64) : Nat → Bool :=
  if word < 1 then values else fun i => !(values i)

theorem mirrorPacked :
    transport columns mirror (fun v => pack v 64) := by
  intro v word
  unfold columns mirror
  split
  · rfl
  · have e : pack v 64 + pack (fun i => !(v i)) 64 = limit :=
      (complement v 64).trans (by rfl)
    rw [← e, Nat.add_comm (pack v 64), strip]

theorem allColumns (v : Nat → Bool) (w : UInt64) (init : w.toNat = pack v 64)
    (input : Nat → UInt64) (t : Nat) :
    (trace step w input t).toNat = pack (trace columns v input t) 64 ∧
    ∀ i, trace columns v input t i = trace parity (v i) input t := by
  have e := naturality _ _ _ mirrorPacked v input t
  constructor
  · exact (wordTruth w input t).trans
      ((congrArg (fun s => trace mirror s input t) init).trans e.symm)
  · intro i
    have law : transport columns parity (fun x => x i) := by
      intro x u
      change columns x u i = parity (x i) u
      unfold columns parity flag
      split
      · cases x i <;> rfl
      · change (!(x i)) = Bool.xor (x i) true
        cases x i <;> rfl
    exact naturality columns parity (fun x => x i) law v input t

end Pulse
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Grid

/- x is the absolute change of 2u+v, y the absolute change of v.
   In the equilateral grid the squared length is reported in quarters.
   In the rational grid it is reported in millionths. -/
def squared (x y form : UInt64) : UInt64 :=
  if x < 15 then
    if y < 9 then
      if form < 1 then x*x + 3*(y*y) else 251001*(x*x) + 753424*(y*y)
    else 50000000
  else 50000000

def value (x y form : Nat) : Nat :=
  if x < 15 then
    if y < 9 then
      if form < 1 then x*x + 3*(y*y) else 251001*(x*x) + 753424*(y*y)
    else 50000000
  else 50000000

theorem small {x m : Nat} (h : x < m) : x % m = x := by
  cases x with
  | zero => rfl
  | succ x =>
    change (if m ≤ x+1 then _ else _) = _
    split
    · exact False.elim (Nat.not_le_of_gt h (by assumption))
    · rfl

theorem boundedProduct (a b : UInt64) {u v : Nat}
    (hu : a.toNat ≤ u) (hv : b.toNat ≤ v) (lt : u*v < 2 ^ 64) :
    (a*b).toNat = a.toNat*b.toNat ∧ (a*b).toNat ≤ u*v := by
  have bound := Nat.mul_le_mul hu hv
  have e := (UInt64.toNat_mul a b).trans (small (Nat.lt_of_le_of_lt bound lt))
  exact ⟨e, e.symm ▸ bound⟩

theorem sum (a b : UInt64) {u v : Nat}
    (ha : a.toNat ≤ u) (hb : b.toNat ≤ v) (lt : u+v < 2 ^ 64) :
    (a+b).toNat = a.toNat+b.toNat :=
  (UInt64.toNat_add a b).trans (small (Nat.lt_of_le_of_lt (Nat.add_le_add ha hb) lt))

theorem toNatural (x y form : UInt64) :
    (squared x y form).toNat = value x.toNat y.toNat form.toNat := by
  unfold squared value
  by_cases a : x < 15
  · have ax : x.toNat < 15 := a
    rw [ite_eq_left a, ite_eq_left ax]
    by_cases b : y < 9
    · have byy : y.toNat < 9 := b
      rw [ite_eq_left b, ite_eq_left byy]
      have x2 := boundedProduct x x (Nat.le_of_lt ax) (Nat.le_of_lt ax) (by decide)
      have y2 := boundedProduct y y (Nat.le_of_lt byy) (Nat.le_of_lt byy) (by decide)
      by_cases c : form < 1
      · have cf : form.toNat < 1 := c
        have r := boundedProduct 3 (y*y) (show (3 : UInt64).toNat ≤ 3 from Nat.le_refl _) y2.2 (by decide)
        rw [ite_eq_left c, ite_eq_left cf, sum _ _ x2.2 r.2 (by decide), x2.1, r.1, y2.1]
        rfl
      · have cf : ¬form.toNat < 1 := c
        have l := boundedProduct 251001 (x*x)
          (show (251001 : UInt64).toNat ≤ 251001 from Nat.le_refl _) x2.2 (by decide)
        have r := boundedProduct 753424 (y*y)
          (show (753424 : UInt64).toNat ≤ 753424 from Nat.le_refl _) y2.2 (by decide)
        rw [ite_eq_right c, ite_eq_right cf, sum _ _ l.2 r.2 (by decide), l.1, r.1, x2.1, y2.1]
        rfl
    · have byy : ¬y.toNat < 9 := b
      rw [ite_eq_right b, ite_eq_right byy]
      rfl
  · have ax : ¬x.toNat < 15 := a
    rw [ite_eq_right a, ite_eq_right ax]
    rfl

def bound (form : Nat) : Nat := if form < 1 then 196 else 49000000

def metric (x y form : Nat) : Nat :=
  if form < 1 then x*x + 3*(y*y) else 251001*(x*x) + 753424*(y*y)

theorem sound (x y form : UInt64) (h : (squared x y form).toNat ≤ bound form.toNat) :
    metric x.toNat y.toNat form.toNat ≤ bound form.toNat := by
  have bad : ¬ 50000000 ≤ bound form.toNat := by
    unfold bound
    split <;> decide
  rw [toNatural] at h
  unfold value at h
  split at h
  · split at h
    · exact h
    · exact False.elim (bad h)
  · exact False.elim (bad h)

end Grid
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Enumerator

/- A natural-number version of the dual argument. The two arrays of the
   transform contain the positive and negative binomial terms. -/
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

def inner (f g : Nat → Nat) (n : Nat) : Nat :=
  total (fun i => f i * g i) n

theorem join (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total (fun i => f i + g i) n + (f n + g n) =
      total f n + f n + (total g n + g n)
    rw [ih, Pulse.shuffle]

theorem times (c : Nat) (f : Nat → Nat) (n : Nat) :
    c * total f n = total (fun i => c * f i) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Nat.mul_add _ _ _).trans (congrArg (fun u => u + c * f n) ih)

theorem agree (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have p := ih (fun i b => h i (Nat.lt_succ_of_lt b))
    exact (congrArg (fun u => u + f n) p).trans
      (congrArg (fun u => total g n + u) (h n (Nat.lt_succ_self _)))

theorem exchange (f : Nat → Nat → Nat) (m n : Nat) :
    total (fun i => total (f i) n) m =
      total (fun j => total (fun i => f i j) m) n := by
  induction n with
  | zero =>
    change total (fun _ => 0) m = 0
    induction m with
    | zero => rfl
    | succ m ih => exact ih
  | succ n ih =>
    exact (join (fun i => total (f i) n) (fun i => f i n) m).trans
      (congrArg (fun u => u + total (fun i => f i n) m) ih)

theorem group (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem adjoint (n : Nat) (f g : Nat → Nat) (k : Nat → Nat → Nat) :
    inner f (fun i => inner g (k i) n) n =
      inner g (fun j => inner f (fun i => k i j) n) n := by
  let t (i j : Nat) := f i * (g j * k i j)
  have pre := agree n (fun i => f i * inner g (k i) n)
    (fun i => total (t i) n) (fun _ _ => times _ _ _)
  have post := agree n (fun j => g j * inner f (fun i => k i j) n)
    (fun j => total (fun i => t i j) n) (by
      intro j _
      unfold inner
      rw [times]
      apply agree
      intro i _
      unfold t
      rw [← group, ← group, Nat.mul_comm (g j)])
  exact pre.trans ((exchange t n n).trans post.symm)

theorem strict (n : Nat) (f g : Nat → Nat) (origin : f 0 < g 0)
    (other : ∀ i, i ≤ n → f i ≤ g i) : total f (n+1) < total g (n+1) := by
  induction n with
  | zero =>
    change 0 + f 0 < 0 + g 0
    exact Nat.add_lt_add_left origin _
  | succ n ih =>
    have h := ih (fun i b => other i (Nat.le.step b))
    exact Nat.add_lt_add_of_lt_of_le h (other (n+1) (Nat.le_refl _))

def transform (k : Nat → Nat → Nat) (a : Nat → Nat) (m j : Nat) : Nat :=
  inner a (fun i => k i j) m

def dualValue (k : Nat → Nat → Nat) (w : Nat → Nat) (m i : Nat) : Nat :=
  inner w (k i) m

theorem excluded (n d s threshold : Nat) (a w : Nat → Nat)
    (p q : Nat → Nat → Nat) (identity : a 0 = 1)
    (support : ∀ j, d ≤ j → w j = 0)
    (mac : ∀ j, j < d → transform p a (n+1) j = transform q a (n+1) j + s * a j)
    (gap : dualValue q w (n+1) 0 + threshold * w 0 < dualValue p w (n+1) 0)
    (slack : ∀ i, i ≤ n →
      dualValue q w (n+1) i + threshold * w i ≤ dualValue p w (n+1) i) :
    threshold < s := by
  let m := n+1
  let lo (i : Nat) := a i * (dualValue q w m i + s * w i)
  let hi (i : Nat) := a i * dualValue p w m i
  let extra (i : Nat) := a i * (s * w i)
  have component (j : Nat) : w j * transform p a m j =
      w j * transform q a m j + extra j := by
    unfold extra
    cases Nat.lt_or_ge j d with
    | inl lt =>
      have h := mac j lt
      change transform p a m j = _ at h
      rw [h, Nat.mul_add]
      have r : w j * (s * a j) = a j * (s * w j) := by
        rw [← group, Nat.mul_comm (w j) s, Nat.mul_comm (s * w j)]
      rw [r]
    | inr ge => rw [support j ge, Nat.zero_mul, Nat.zero_mul, Nat.mul_zero, Nat.mul_zero]
  have equality : total hi m = total lo m := by
    have e := agree m lo (fun i => a i * dualValue q w m i + extra i)
      (fun _ _ => Nat.mul_add _ _ _)
    have l := agree m (fun j => w j * transform p a m j)
      (fun j => w j * transform q a m j + extra j) (fun j _ => component j)
    exact (adjoint m a w p).trans (l.trans
      ((join (fun j => w j * transform q a m j) extra m).trans
        ((congrArg (fun u => u + total extra m) (adjoint m a w q).symm).trans
          ((join (fun i => a i * dualValue q w m i) extra m).symm.trans e.symm))))
  apply Nat.lt_of_not_ge
  intro small
  have tight (i : Nat) := Nat.mul_le_mul_right (w i) small
  have first : lo 0 < hi 0 := by
    unfold lo hi
    rw [identity,Nat.one_mul,Nat.one_mul]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_refl _) (tight 0)) gap
  have rest (i : Nat) (b : i ≤ n) : lo i ≤ hi i :=
    Nat.mul_le_mul_left _ (Nat.le_trans
      (Nat.add_le_add (Nat.le_refl _) (tight i)) (slack i b))
  have ne := strict n lo hi first rest
  exact Nat.lt_irrefl _ (equality ▸ ne : total lo m < total lo m)

theorem patches (n k : Nat) (outside : Nat → Nat)
    (clean : ∀ i, i < 144 → k ≤ outside i)
    (count : total outside 144 = n * 136) : k * 144 ≤ n * 136 := by
  have t (r : Nat) (h : r ≤ 144) : k * r ≤ total outside r := by
    induction r with
    | zero => exact Nat.le_refl _
    | succ r ih =>
      rw [Nat.mul_succ]
      exact Nat.add_le_add (ih (Nat.le_of_lt h)) (clean r h)
  exact count ▸ t 144 (Nat.le_refl _)

end Enumerator
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Symplectic

open Letter

/- An entry 3q, 3q+1 or 3q+2 is X, Z or Y at q. Repetitions are
   permitted. A shortest expression is the physical Pauli weight. -/
abbrev Word := Nat → Letter
abbrev Row := List Nat

def label (t : Nat) : Letter :=
  if t % 3 = 0 then x else if t % 3 = 1 then z else y

def singleton (t q : Nat) : Letter :=
  if t / 3 = q then label t else one

def read : Row → Word
  | [] => fun _ => one
  | t::ts => fun q => (singleton t q).fuse (read ts q)

def test : Row → Word → Bool
  | [], _ => false
  | t::ts, v => Bool.xor ((label t).pair (v (t / 3))) (test ts v)

def legal (n : Nat) : Row → Prop
  | [] => True
  | t::ts => t < 3*n ∧ legal n ts

def normal (S : Row → Prop) (v : Word) : Prop :=
  ∀ r, S r → test r v = false

inductive InSpan (S : Row → Prop) : Word → Prop where
  | empty : InSpan S (fun _ => one)
  | next {r : Row} {w : Word} : S r → InSpan S w →
      InSpan S (fun i => (read r i).fuse (w i))
  | agree {a b : Word} : InSpan S a → (∀ i, a i = b i) → InSpan S b

variable {S : Row → Prop}

theorem point (u v : Nat) :
    (label u).pair (singleton v (u / 3)) = (label v).pair (singleton u (v / 3)) := by
  unfold singleton
  by_cases e : v / 3 = u / 3
  · rw [ite_eq_left e, ite_eq_left e.symm]
    cases label u <;> cases label v <;> rfl
  · rw [ite_eq_right e, ite_eq_right (fun h => e h.symm)]
    cases label u <;> cases label v <;> rfl

theorem distribute (a b c : Letter) :
    a.pair (b.fuse c) = Bool.xor (a.pair b) (a.pair c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bilinear (r : Row) (u v : Word) :
    test r (fun i => (u i).fuse (v i)) = Bool.xor (test r u) (test r v) := by
  induction r with
  | nil => rfl
  | cons t ts ih =>
    rw [test, distribute, ih, test, test]
    generalize (label t).pair (u (t/3)) = a
    generalize (label t).pair (v (t/3)) = b
    cases a <;> cases b <;> cases test ts u <;> cases test ts v <;> rfl

theorem zero (r : Row) : test r (fun _ => one) = false := by
  induction r with
  | nil => rfl
  | cons t ts ih =>
    rw [test, ih]
    cases label t <;> rfl

theorem leaf (r : Row) (t : Nat) : test r (singleton t) = (label t).pair (read r (t/3)) := by
  induction r with
  | nil =>
    rw [read, test]
    cases label t <;> rfl
  | cons u us ih => rw [test, ih, point u t, read, distribute]

theorem symmetric (r s : Row) : test r (read s) = test s (read r) := by
  induction r with
  | nil => exact (zero s).symm
  | cons t ts ih =>
    change _ = test s (fun i => (singleton t i).fuse (read ts i))
    rw [test, ih, bilinear, leaf]

theorem vanishes (u : Row) (v : Word) (hu : normal S (read u)) (hv : InSpan S v) :
    test u v = false := by
  induction hv with
  | empty => exact zero _
  | next h _ ih => rw [bilinear, symmetric, hu _ h, ih]; rfl
  | @agree a b _ eq ih =>
    have e (w : Row) : test w b = test w a := by
      induction w with
      | nil => rfl
      | cons t ts h => rw [test, test, eq, h]
    exact (e u).trans ih

def excludes (S : Row → Prop) (n d : Nat) : Prop :=
  ∀ r : Row, legal n r → normal S (read r) → r.length < d → InSpan S (read r)

def exactDistance (S : Row → Prop) (n d : Nat) : Prop :=
  (∃ r : Row, legal n r ∧ normal S (read r) ∧ ¬InSpan S (read r) ∧ r.length = d) ∧
  (∀ r : Row, legal n r → normal S (read r) → ¬InSpan S (read r) → d ≤ r.length)

theorem exactOfPair (n d : Nat) (upper dual : Row)
    (low : excludes S n d) (fits : legal n upper) (wt : upper.length = d)
    (a : normal S (read upper)) (b : normal S (read dual))
    (crossing : test upper (read dual) = true) : exactDistance S n d := by
  have outside : ¬InSpan S (read upper) := by
    intro inRows
    have contra := (symmetric upper dual).trans (vanishes _ _ b inRows)
    cases crossing.symm.trans contra
  exact ⟨⟨upper,fits,a,outside,wt⟩,
    fun r hr hn h => Nat.le_of_not_gt (fun hw => h (low r hr hn hw))⟩

end Symplectic
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Symplectic

open Pulse

def send (b : Bool) : UInt64 := if b then 1 else 0

def series (v : Word) : Row → Nat → UInt64
  | [] => fun _ => 0
  | t::ts => fun i =>
    match i with
    | 0 => send ((label t).pair (v (t / 3)))
    | k+1 => series v ts k

def checked (r : Row) (v : Word) : Bool :=
  flag (trace bitStep 0 (series v r) r.length)

theorem first {A I : Type} (f : A → I → A) (s : A) (input : Nat → I) (n : Nat) :
    trace f s input (n+1) =
      trace f (f s (input 0)) (fun j => input (j+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun u => f u (input (n+1))) ih

theorem linearTrace (s : Bool) (v : Word) (r : Row) :
    trace parity s (series v r) r.length = Bool.xor s (test r v) := by
  induction r generalizing s with
  | nil => cases s <;> rfl
  | cons t ts ih =>
    rw [List.length_cons, first]
    change trace parity (parity s (send _)) (series v ts) ts.length = _
    rw [ih, test]
    generalize (label t).pair (v (t/3)) = a
    cases s <;> cases a <;> cases test ts v <;> rfl

theorem checkRule (r : Row) (v : Word) : checked r v = test r v := by
  unfold checked
  rw [bitTruth, linearTrace]
  cases test r v <;> rfl

theorem packedRule (r : Row) (v : Word) (state : Nat → Bool) (x : UInt64)
    (start : x.toNat = pack state 64) :
    (trace step x (series v r) r.length).toNat =
      pack (trace columns state (series v r) r.length) 64 ∧
    ∀ i, trace columns state (series v r) r.length i = Bool.xor (state i) (test r v) := by
  have t := allColumns state x start (series v r) r.length
  exact ⟨t.1,fun i => (t.2 i).trans (linearTrace _ _ _)⟩

def commutes (S : Row → Prop) : Prop :=
  ∀ r, S r → normal S (read r)

theorem checkRows (S : Row → Prop)
    (h : ∀ r, S r → ∀ s, S s → checked s (read r) = false) : commutes S :=
  fun r hr s hs => (checkRule _ _).symm.trans (h r hr s hs)

end Symplectic
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Symplectic

open Letter

/- An incidence column lists the rows with X and Z bits at one site.
   A Y entry belongs to both lists. Positions in a fork alternate
   between its two children, starting on the left. -/
inductive Sheet where
  | leaf (xs zs : List Nat)
  | fork (left right : Sheet)

namespace Sheet

def atSite : Sheet → Nat → List Nat × List Nat
  | leaf xs zs => fun q => if q = 0 then (xs,zs) else ([],[])
  | fork l r => fun q =>
    if q % 2 = 0 then atSite l (q / 2) else atSite r (q / 2)

def hit (i j : Nat) : Bool := if i = j then true else false

def count (i : Nat) : List Nat → Bool
  | [] => false
  | h::t => Bool.xor (hit i h) (count i t)

theorem concat (i : Nat) (a b : List Nat) :
    count i (a ++ b) = Bool.xor (count i a) (count i b) := by
  induction a with
  | nil =>
    change count i b = Bool.xor false (count i b)
    cases count i b <;> rfl
  | cons u us ih =>
    change Bool.xor (hit i u) (count i (us ++ b)) =
      Bool.xor (Bool.xor (hit i u) (count i us)) (count i b)
    rw [ih]
    cases hit i u <;> cases count i us <;> cases count i b <;> rfl

def check (A : Sheet) (i : Nat) : Word :=
  fun q => bits (count i (A.atSite q).1) (count i (A.atSite q).2)

def incidence (A : Sheet) (m : Nat) (r : Row) : Prop :=
  ∃ i, i < m ∧ ∀ q, read r q = A.check i q

def contribution (a : Letter) (c : List Nat × List Nat) : List Nat :=
  (if a.bitX then c.2 else []) ++ (if a.bitZ then c.1 else [])

theorem single (a : Letter) (xs zs : List Nat) (i : Nat) :
    a.pair (bits (count i xs) (count i zs)) =
      count i (contribution a (xs,zs)) := by
  unfold contribution
  rw [concat]
  cases a
  · change _ = Bool.xor false false
    cases count i xs <;> cases count i zs <;> rfl
  · change _ = Bool.xor (count i zs) false
    cases count i xs <;> cases count i zs <;> rfl
  · change _ = Bool.xor false (count i xs)
    cases count i xs <;> cases count i zs <;> rfl
  · change _ = Bool.xor (count i zs) (count i xs)
    cases count i xs <;> cases count i zs <;> rfl

def collect (A : Sheet) : Row → List Nat
  | [] => []
  | t::ts => contribution (label t) (A.atSite (t / 3)) ++ collect A ts

theorem accumulated (A : Sheet) (i : Nat) (r : Row) :
    test r (A.check i) = count i (A.collect r) := by
  induction r with
  | nil => rfl
  | cons t ts ih =>
    rw [test,collect,concat,ih]
    exact congrArg (fun u => Bool.xor u (count i (A.collect ts)))
      (single _ (A.atSite (t / 3)).1 (A.atSite (t / 3)).2 i)

def dropMate (a : Nat) : List Nat → Option (List Nat)
  | [] => none
  | h::t =>
    if a = h then some t else
      match dropMate a t with
      | none => none
      | some rest => some (h::rest)

theorem remove (a i : Nat) (x y : List Nat) (h : dropMate a x = some y) :
    count i x = Bool.xor (hit i a) (count i y) := by
  induction x generalizing y with
  | nil => cases h
  | cons b xs ih =>
    rw [dropMate] at h
    split at h
    · rename_i e
      cases e
      cases h
      rfl
    · split at h
      · cases h
      · rename_i ys eq
        cases h
        rw [count,count,ih ys eq]
        cases hit i a <;> cases hit i b <;> cases count i ys <;> rfl

def balanced : Nat → List Nat → Bool
  | 0 => fun l => match l with
    | [] => true
    | _::_ => false
  | t+1 => fun l =>
    match l with
    | [] => true
    | a::xs => match dropMate a xs with
      | none => false
      | some ys => balanced t ys

theorem even (t i : Nat) (l : List Nat) (h : balanced t l = true) :
    count i l = false := by
  induction t generalizing l with
  | zero => cases l <;> first | rfl | cases h
  | succ t ih =>
    cases l with
    | nil => rfl
    | cons a xs =>
      rw [balanced] at h
      cases r : dropMate a xs with
      | none =>
        change (match dropMate a xs with | none => false | some ys => balanced t ys) = true at h
        rw [r] at h
        cases h
      | some ys =>
        change (match dropMate a xs with | none => false | some ys => balanced t ys) = true at h
        rw [r] at h
        rw [count,remove a i xs ys r,ih ys h]
        cases hit i a <;> rfl

theorem passes (A : Sheet) (m t : Nat) (w : Row) (h : balanced t (A.collect w) = true) :
    normal (A.incidence m) (read w) := by
  intro r hr
  obtain ⟨i,_,same⟩ := hr
  have eq (s : Row) : test s (read r) = test s (A.check i) := by
    induction s with
    | nil => rfl
    | cons a as ih => rw [test,test,same,ih]
  exact (symmetric r w).trans ((eq w).trans ((accumulated A i w).trans (even t i _ h)))

theorem exact (A : Sheet) (m n d : Nat) (w u : Row)
    (a : balanced 128 (A.collect w) = true) (b : balanced 128 (A.collect u) = true)
    (valid : legal n w) (weight : w.length = d) (odd : test w (read u) = true)
    (low : excludes (A.incidence m) n d) : exactDistance (A.incidence m) n d :=
  exactOfPair _ _ _ _ low valid weight (A.passes m _ _ a) (A.passes m _ _ b) odd

end Sheet
end Symplectic
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Symplectic

def selection (b : Nat → Row) (r : Nat) (x : Row) : Prop :=
  ∃ i, i < r ∧ x = b i

def covers (S : Row → Prop) (b : Nat → Row) (r : Nat) : Prop :=
  (∀ i, i < r → InSpan S (read (b i))) ∧
  ∀ x, S x → InSpan (selection b r) (read x)

def basisSize (S : Row → Prop) (r : Nat) : Prop :=
  ∃ b, covers S b r ∧ ∀ i, i < r → ¬InSpan (selection b i) (read (b i))

/- The ith pivot probe evaluates to one on the ith selected row and
   to zero on every earlier row. The original and selected rows are
   required to span each other. -/
def pivots (S : Row → Prop) (r : Nat) : Prop :=
  ∃ b t : Nat → Row, covers S b r ∧
    ∀ i, i < r → checked (b i) (read (t i)) = true ∧
      ∀ j, j < i → checked (b j) (read (t i)) = false

theorem dimension (S : Row → Prop) (r : Nat) (h : pivots S r) : basisSize S r := by
  obtain ⟨b,t,cover,diagonal⟩ := h
  refine ⟨b,cover,?_⟩
  intro i hi dep
  have check := diagonal i hi
  have dual : normal (selection b i) (read (t i)) := by
    intro x hx
    obtain ⟨j,hj,e⟩ := hx
    cases e
    exact (checkRule _ _).symm.trans (check.2 j hj)
  have no := (checkRule _ _).trans ((symmetric _ _).trans (vanishes _ _ dual dep))
  cases (check.1.symm.trans no)

def physical (S : Row → Prop) (n k r : Nat) : Prop :=
  commutes S ∧ basisSize S r ∧ k + r = n

theorem dimensionRule (S : Row → Prop) (n k r : Nat)
    (orthogonal : ∀ a, S a → ∀ b, S b → checked b (read a) = false)
    (cert : pivots S r) (count : k + r = n) : physical S n k r :=
  ⟨checkRows S orthogonal,dimension S r cert,count⟩

end Symplectic
namespace Enumerator

def feasible (n d s threshold : Nat) : Prop :=
  ∃ (a w : Nat → Nat) (p q : Nat → Nat → Nat),
    a 0 = 1 ∧ (∀ j, d ≤ j → w j = 0) ∧
    (∀ j, j < d → transform p a (n+1) j = transform q a (n+1) j + s * a j) ∧
    dualValue q w (n+1) 0 + threshold * w 0 < dualValue p w (n+1) 0 ∧
    (∀ i, i ≤ n →
      dualValue q w (n+1) i + threshold * w i ≤ dualValue p w (n+1) i)

theorem strip {a b : Nat} (c : Nat) (h : a+c ≤ b+c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.le_of_succ_le_succ h)

theorem ceiling (n d k r e u : Nat) (c : k+r = n) (bound : u+(e+1) = n)
    (proof : feasible n d (2^r) (2^e)) : k ≤ u := by
  obtain ⟨a,w,p,q,h₁,h₂,h₃,h₄,h₅⟩ := proof
  have small := excluded _ _ _ _ a w p q h₁ h₂ h₃ h₄ h₅
  have large : e < r := Nat.lt_of_not_ge
    (fun h => Nat.not_le_of_gt small (Nat.pow_le_pow_right (by decide) h))
  have eq := Nat.add_le_add (Nat.le_refl k) (show e+1 ≤ r from large)
  exact strip (e+1) (Nat.le_trans eq (Nat.le_of_eq (c.trans bound.symm)))

end Enumerator
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Enumerator

/- Integer quaternary Krawtchouk columns. No subtraction of signed
   binomial terms is needed. -/
def binomial (n : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => binomial n j * (n-j) / (j+1)

def summand (n i j a : Nat) : Nat :=
  binomial i a * (binomial (n-i) (j-a) * 3^(j-a))

def positive (n i j : Nat) : Nat :=
  total (fun a => if a % 2 = 0 then summand n i j a else 0) (j+1)

def negative (n i j : Nat) : Nat :=
  total (fun a => if a % 2 = 0 then 0 else summand n i j a) (j+1)

def table : List Nat → Nat → Nat
  | [] => fun _ => 0
  | h::t => fun i =>
    match i with
    | 0 => h
    | j+1 => table t j

def coefficient (d : Nat) (w : List Nat) (j : Nat) : Nat :=
  if j < d then table w j else 0

def dualCertificate (n d e : Nat) (w : List Nat) : Prop :=
  let v := coefficient d w
  dualValue (negative n) v (n+1) 0 + 2^e * v 0 < dualValue (positive n) v (n+1) 0 ∧
  ∀ i, i ≤ n →
    dualValue (negative n) v (n+1) i + 2^e * v i ≤ dualValue (positive n) v (n+1) i

def identityBelow (n d r : Nat) (a : Nat → Nat) : Prop :=
  a 0 = 1 ∧ ∀ j, j < d →
    transform (positive n) a (n+1) j = transform (negative n) a (n+1) j + 2^r * a j

theorem kBound (n d e u : Nat) (w : List Nat) (tot : u+(e+1) = n)
    (cert : dualCertificate n d e w) (k r : Nat) (size : k+r = n)
    (a : Nat → Nat) (law : identityBelow n d r a) : k ≤ u := by
  have zero (j : Nat) (h : d ≤ j) : coefficient d w j = 0 :=
    ite_eq_right (Nat.not_lt_of_ge h)
  exact ceiling n d k r e u size tot
    ⟨a,coefficient d w,positive n,negative n,law.1,zero,law.2,cert.1,cert.2⟩

end Enumerator
namespace Grid

def unit (form : Nat) : Nat := if form < 1 then 4 else 1000000

def separate (x y : Nat) : Prop := 2 ≤ x ∨ 2 ≤ y ∨ (1 ≤ x ∧ 1 ≤ y)

theorem monotone {x y u v : Nat} (form : Nat) (a : x ≤ u) (b : y ≤ v) :
    metric x y form ≤ metric u v form := by
  have p := Nat.mul_le_mul a a
  have q := Nat.mul_le_mul b b
  unfold metric
  split
  · exact Nat.add_le_add p (Nat.mul_le_mul_left _ q)
  · exact Nat.add_le_add (Nat.mul_le_mul_left _ p) (Nat.mul_le_mul_left _ q)

theorem spacing (x y form : Nat) (h : separate x y) : unit form ≤ metric x y form := by
  cases h with
  | inl a =>
    apply Nat.le_trans _ (monotone form a (Nat.zero_le y))
    unfold unit metric
    split <;> decide
  | inr h =>
    cases h with
    | inl b =>
      apply Nat.le_trans _ (monotone form (Nat.zero_le x) b)
      unfold unit metric
      split <;> decide
    | inr z =>
      apply Nat.le_trans _ (monotone form z.1 z.2)
      unfold unit metric
      split <;> decide

theorem rational (x y : Nat) (h : x*x+3*(y*y) ≤ 172) :
    251001*(x*x)+753424*(y*y) ≤ 49000000 := by
  have e : 251142 * 3 = 753426 := rfl
  have a := Nat.mul_le_mul_left 251142 h
  rw [Nat.mul_add,← Enumerator.group 251142 3,e] at a
  have b := Nat.add_le_add
    (Nat.mul_le_mul_right (x*x) (show 251001 ≤ 251142 by decide))
    (Nat.mul_le_mul_right (y*y) (show 753424 ≤ 753426 by decide))
  exact Nat.le_trans b (Nat.le_trans a (by decide))

structure Layout where
  dx : Nat → Nat → UInt64
  dy : Nat → Nat → UInt64
  layer : Nat → Bool

def same (g : Layout) (i j : Nat) : Prop :=
  (g.dx i j).toNat = 0 ∧ (g.dy i j).toNat = 0

def validSites (n : Nat) (g : Layout) : Prop :=
  ∀ i, i < n → ∀ j, j < n → i ≠ j →
    (same g i j ∧ g.layer i ≠ g.layer j) ∨ separate (g.dx i j).toNat (g.dy i j).toNat

def nearby (n : Nat) (g : Layout) (form : UInt64) (edges : Nat → Nat → Prop) : Prop :=
  (∀ i, i < n → ∀ j, j < n → i ≠ j →
    (same g i j ∧ g.layer i ≠ g.layer j) ∨
      unit form.toNat ≤ metric (g.dx i j).toNat (g.dy i j).toNat form.toNat) ∧
  ∀ i j, edges i j →
    metric (g.dx i j).toNat (g.dy i j).toNat form.toNat ≤ bound form.toNat

theorem layout (n : Nat) (g : Layout) (form : UInt64) (edges : Nat → Nat → Prop)
    (sites : validSites n g)
    (rowTest : ∀ i j, edges i j →
      (squared (g.dx i j) (g.dy i j) form).toNat ≤ bound form.toNat) :
    nearby n g form edges := by
  constructor
  · intro i hi j hj ne
    cases sites i hi j hj ne with
    | inl pair => exact Or.inl pair
    | inr far => exact Or.inr (spacing _ _ _ far)
  · exact fun i j h => sound _ _ _ (rowTest i j h)

end Grid
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Index

theorem digits (m : Nat) (hm : 0 < m) (s t : Nat) (lt : t < s) :
    m * Nat.div.go m hm s t lt + Nat.modCore.go m hm s t lt = t := by
  induction s generalizing t with
  | zero => exact False.elim (Nat.not_lt_zero t lt)
  | succ s ih =>
    rw [Nat.div.go, Nat.modCore.go]
    split
    · rename_i h
      rw [Nat.mul_succ,Nat.add_right_comm,ih]
      exact Pulse.rebuild h
    · exact Nat.zero_add _

theorem expand (t m : Nat) (hm : 0 < m) :
    m * (t / m) + t % m = t := by
  have equ : t % m = Nat.modCore t m := by
    unfold Nat.modCore
    rw [dite_eq_left hm, Nat.modCore.go]
    cases t with
    | zero =>
      rw [dite_eq_right (Nat.not_le_of_gt hm)]
      rfl
    | succ t =>
      change (if m ≤ t+1 then Nat.modCore (t+1) m else t+1) = _
      by_cases good : m ≤ t+1
      · rw [ite_eq_left good]
        unfold Nat.modCore
        rw [dite_eq_left hm,Nat.modCore.go]
      · rw [ite_eq_right good,dite_eq_right good]
  rw [equ]
  change m * Nat.div t m + Nat.modCore t m = t
  unfold Nat.div Nat.modCore
  rw [dite_eq_left hm,dite_eq_left hm]
  exact digits _ _ _ _ _

theorem below {t q m : Nat} (hm : 0 < m) (h : t < m*q) : t/m < q := by
  apply Nat.lt_of_not_ge
  intro u
  have hi := Nat.le_trans (Nat.mul_le_mul_left m u)
    (Nat.le_add_right (m * (t/m)) (t%m))
  rw [expand _ _ hm] at hi
  exact Nat.not_le_of_gt h hi

theorem above {t q m : Nat} (hm : 0 < m) (h : m*q ≤ t) : q ≤ t/m := by
  apply Nat.le_of_not_gt
  intro u
  have hi := Nat.le_trans (Nat.mul_le_mul_left m u) h
  have lo : m * (t / m) + t%m < m * (t/m+1) := by
    rw [Nat.mul_succ]
    exact Nat.add_lt_add_left (Nat.mod_lt _ hm) _
  rw [expand _ _ hm] at lo
  exact Nat.not_le_of_gt lo hi

theorem decode (q j : Nat) (small : j < 3) :
    (3*q+j)/3 = q ∧ (3*q+j)%3 = j := by
  have right : 3*q + j < 3*(q+1) := by
    rw [Nat.mul_succ]
    exact Nat.add_lt_add_left small _
  have top := below (by decide : 0 < 3) right
  have bottom := above (by decide : 0 < 3) (Nat.le_add_right (3*q) j)
  have e := Nat.le_antisymm (Nat.le_of_succ_le_succ top) bottom
  have eq := expand (3*q+j) 3 (by decide)
  rw [e] at eq
  have both := (Nat.add_comm _ _).trans (eq.trans (Nat.add_comm _ _))
  exact ⟨e,Nat.le_antisymm (Enumerator.strip _ (Nat.le_of_eq both))
    (Enumerator.strip _ (Nat.le_of_eq both.symm))⟩

end Index
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Symplectic

open Letter

def put (q : Nat) (r : Row) : Letter → Row
  | one => r
  | x => (3*q)::r
  | z => (3*q+1)::r
  | y => (3*q+2)::r

theorem singleSite (q j : Nat) (h : j < 3) (i : Nat) :
    singleton (3*q+j) i = if q = i then label j else one := by
  have t := Index.decode q j h
  unfold singleton label
  rw [t.1,t.2,Grid.small h]

theorem writeAt (q : Nat) (w : Row) (a : Letter) (i : Nat) :
    read (put q w a) i = (if q = i then a else one).fuse (read w i) := by
  cases a with
  | one =>
    rw [put]
    by_cases h : q = i
    · rw [ite_eq_left h]
      cases read w i <;> rfl
    · rw [ite_eq_right h]
      cases read w i <;> rfl
  | x =>
    exact congrArg (fun u : Letter => u.fuse (read w i)) (singleSite q 0 (by decide) i)
  | z =>
    exact congrArg (fun u : Letter => u.fuse (read w i)) (singleSite q 1 (by decide) i)
  | y =>
    exact congrArg (fun u : Letter => u.fuse (read w i)) (singleSite q 2 (by decide) i)

theorem presentation (v : Word) (n : Nat) :
    ∃ r : Row, ∀ i, read r i = if i < n then v i else one := by
  induction n with
  | zero =>
    exact ⟨[],fun i => (ite_eq_right (Nat.not_lt_zero i)).symm⟩
  | succ n ih =>
    obtain ⟨r,h⟩ := ih
    refine ⟨put n r (v n),?_⟩
    intro i
    rw [writeAt,h]
    by_cases e : n = i
    · cases e
      rw [ite_eq_left rfl,ite_eq_right (Nat.lt_irrefl n),ite_eq_left (Nat.lt_succ_self n)]
      cases v n <;> rfl
    · rw [ite_eq_right e]
      by_cases a : i < n
      · rw [ite_eq_left a,ite_eq_left (Nat.lt_succ_of_lt a)]
        cases v i <;> rfl
      · have b : ¬ i < n+1 := fun l =>
          e (Nat.le_antisymm (Nat.le_of_not_gt a) (Nat.le_of_succ_le_succ l))
        rw [ite_eq_right a,ite_eq_right b]
        rfl

namespace Sheet

theorem finite (A : Sheet) : ∃ n : Nat, ∀ q, n ≤ q → A.atSite q = ([],[]) := by
  induction A with
  | leaf a b =>
    refine ⟨1,?_⟩
    intro q h
    exact ite_eq_right (fun k => Nat.not_succ_le_zero _ (k ▸ h))
  | fork l r hl hr =>
    obtain ⟨s,a⟩ := hl
    obtain ⟨t,b⟩ := hr
    refine ⟨2*(s+t),?_⟩
    intro q h
    have d := Index.above (by decide : 0 < 2) h
    change (if q%2 = 0 then l.atSite (q/2) else r.atSite (q/2)) = ([],[])
    split
    · exact a _ (Nat.le_trans (Nat.le_add_right _ _) d)
    · exact b _ (Nat.le_trans (Nat.le_add_left _ _) d)

theorem realize (A : Sheet) (i : Nat) : ∃ r : Row, ∀ q, read r q = A.check i q := by
  obtain ⟨n,h⟩ := finite A
  obtain ⟨r,b⟩ := presentation (A.check i) n
  refine ⟨r,?_⟩
  intro q
  rw [b]
  split
  · rfl
  · unfold check
    rw [h q (Nat.le_of_not_gt (by assumption))]
    rfl

theorem syndrome (A : Sheet) (m : Nat) (s : Row) :
    normal (A.incidence m) (read s) ↔ ∀ i, i < m → test s (A.check i) = false := by
  have same (r : Row) (i : Nat) (hr : ∀ q, read r q = A.check i q) (w : Row) :
      test w (read r) = test w (A.check i) := by
    induction w with
    | nil => rfl
    | cons a t ih => rw [test,test,hr,ih]
  constructor
  · intro hn i hi
    obtain ⟨r,hr⟩ := realize A i
    exact (same r i hr s).symm.trans ((symmetric s r).trans (hn r ⟨i,hi,hr⟩))
  · intro hn r h
    obtain ⟨i,hi,hr⟩ := h
    exact (symmetric r s).trans ((same r i hr s).trans (hn i hi))

end Sheet
end Symplectic
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Symplectic
namespace Sheet
open Letter

/- At every site two check rows carry X and Z respectively. This is
   an independent exclusion of all physical weight-one errors. -/

theorem parts {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | cases h

end Sheet
end Symplectic
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Symplectic

theorem joinLength (u v : Row) : (u ++ v).length = u.length + v.length := by
  induction u with
  | nil => exact (Nat.zero_add _).symm
  | cons a t ih =>
    change (t ++ v).length + 1 = t.length.succ + v.length
    rw [ih,Nat.succ_add]

theorem joinLegal (n : Nat) (u v : Row) (a : legal n u) (b : legal n v) :
    legal n (u ++ v) := by
  induction u with
  | nil => exact b
  | cons x t ih => exact ⟨a.1,ih a.2⟩

theorem concatenate (u v : Row) (x : Word) :
    test (u ++ v) x = Bool.xor (test u x) (test v x) := by
  induction u with
  | nil =>
    change test v x = Bool.xor false (test v x)
    cases test v x <;> rfl
  | cons a t ih =>
    change Bool.xor ((label a).pair (x (a/3))) (test (t ++ v) x) =
      Bool.xor (Bool.xor ((label a).pair (x (a/3))) (test t x)) (test v x)
    rw [ih]
    cases (label a).pair (x (a/3)) <;> cases test t x <;> cases test v x <;> rfl

theorem divide (n a b : Nat) (r : Row) (l : legal n r) (s : r.length ≤ a+b) :
    ∃ u v : Row, legal n u ∧ legal n v ∧ u.length ≤ a ∧ v.length ≤ b ∧ u ++ v = r := by
  induction a generalizing r with
  | zero =>
    rw [Nat.zero_add] at s
    exact ⟨[],r,True.intro,l,Nat.zero_le _,s,rfl⟩
  | succ a ih =>
    cases r with
    | nil => exact ⟨[],[],True.intro,True.intro,Nat.zero_le _,Nat.zero_le _,rfl⟩
    | cons h t =>
      rw [Nat.succ_add] at s
      obtain ⟨u,v,lu,lv,wu,wv,eq⟩ := ih t l.2 (Nat.le_of_succ_le_succ s)
      exact ⟨h::u,v,⟨l.1,lu⟩,lv,Nat.succ_le_succ wu,wv,congrArg (List.cons h) eq⟩

namespace Sheet

/- For odd target distance the two radii are equal. For even distance
   one radius is smaller by one. Products of equal-syndrome errors must
   be stabilizers. This includes degenerate error classes. -/
def sameCosets (A : Sheet) (m n a b : Nat) : Prop :=
  ∀ u v : Row, legal n u → legal n v → u.length ≤ a → v.length ≤ b →
    (∀ i, i < m → count i (A.collect u) = count i (A.collect v)) →
    InSpan (A.incidence m) (read (u ++ v))

theorem equality (A : Sheet) (m : Nat) (u v : Row) :
    normal (A.incidence m) (read (u ++ v)) ↔
      ∀ i, i < m → count i (A.collect u) = count i (A.collect v) := by
  have law (i : Nat) : test (u ++ v) (A.check i) =
      Bool.xor (count i (A.collect u)) (count i (A.collect v)) := by
    rw [concatenate,accumulated,accumulated]
  constructor
  · intro hn i hi
    have e := (law i).symm.trans ((syndrome _ _ _).mp hn i hi)
    have eq (x y : Bool) (z : Bool.xor x y = false) : x = y := by
      cases x <;> cases y <;> first | rfl | cases z
    exact eq _ _ e
  · intro h
    apply (syndrome _ _ _).mpr
    intro i hi
    rw [law,h i hi]
    cases count i (A.collect v) <;> rfl

theorem criterion (A : Sheet) (m n a b : Nat) :
    sameCosets A m n a b ↔ excludes (A.incidence m) n (a+b+1) := by
  constructor
  · intro h r l hn lt
    obtain ⟨u,v,lu,lv,s,t,e⟩ := divide n a b r l (Nat.le_of_succ_le_succ lt)
    cases e
    exact h u v lu lv s t ((equality _ _ _ _).mp hn)
  · intro h u v lu lv s t eq
    have small : (u ++ v).length ≤ a+b := by
      rw [joinLength]
      exact Nat.add_le_add s t
    exact h _ (joinLegal _ _ _ lu lv) ((equality _ _ _ _).mpr eq) (Nat.succ_le_succ small)

end Sheet
end Symplectic
end QldpcCongruentProof

namespace QldpcCongruentProof
open Symplectic Symplectic.Sheet

def edge (A : Sheet) (m i j : Nat) : Prop :=
  ∃ t, t < m ∧ A.check t i ≠ Letter.one ∧ A.check t j ≠ Letter.one

def assembly (A : Sheet) (m n k r : Nat) : Prop :=
  let S := A.incidence m
  (∀ a, S a → ∀ b, S b → checked b (read a) = false) →
    pivots S r → physical S n k r

def placement (A : Sheet) (m n : Nat) (form : UInt64) : Prop :=
  ∀ g : Grid.Layout, Grid.validSites n g →
    (∀ i j, edge A m i j →
      (Grid.squared (g.dx i j) (g.dy i j) form).toNat ≤ Grid.bound form.toNat) →
    Grid.nearby n g form (edge A m)

def dimensionBounds (n d e u g : Nat) (coeffs : List Nat) : Prop :=
  (Enumerator.dualCertificate n d e coeffs →
    ∀ k r, k+r = n → ∀ a, Enumerator.identityBelow n d r a → k ≤ u) ∧
  ∀ k, ∀ remaining : Nat → Nat, (∀ i, i < 144 → k ≤ remaining i) →
    Enumerator.total remaining 144 = n*136 → k ≤ g

/- The explicit Pauli pair and the exclusion below two are closed.
   The higher distance uses an equal-syndrome coset condition.
   Rank, placement and universal bounds list their separate inputs. -/
def statement (A : Sheet) (m n k r d a b e u g : Nat) (form : UInt64)
    (w t coeffs : List Nat) : Prop :=
  let S := A.incidence m
  (legal n w ∧ normal S (read w) ∧ ¬InSpan S (read w) ∧ w.length = d) ∧
  (legal n t ∧ normal S (read t) ∧ test w (read t) = true) ∧
  excludes S n 2 ∧ ¬excludes S n (d+1) ∧
  ((A.sameCosets m n a b ↔ excludes S n d) ∧ (A.sameCosets m n a b → exactDistance S n d)) ∧
  assembly A m n k r ∧ placement A m n form ∧ dimensionBounds n d e u g coeffs ∧
  128*n < 19*k*(d*d)

end QldpcCongruentProof

namespace QldpcCongruentProof

namespace Cyclic

abbrev Col := List Nat × List Nat

def baseAt : List Col → Nat → Col
  | [] => fun _ => ([],[])
  | c::cs => fun i =>
    match i with
    | 0 => c
    | j+1 => baseAt cs j

/- The number r stores a row group and its shift at column zero.
   The two lists have respective slopes one and z. A mirror has
   z = p-1, and an ordinary lift has z = 1. -/
def slide (p t : Nat) (r : Nat) : Nat := p*(r/p)+(r+t)%p

def moved (p t : Nat) : List Nat → List Nat
  | [] => []
  | r::rs => slide p t r :: moved p t rs

def lifted (p z : Nat) (cols : List Col) (q : Nat) : Col :=
  let c := baseAt cols (q/p)
  (moved p q c.1,moved p (z*q) c.2)

/- The tree gives random access to the columns and is finite even on
   malformed data. On a domain of length n we choose depth with 2^depth ≥ n. -/
def page (col : Nat → Col) (q : Nat) : Symplectic.Sheet :=
  .leaf (col q).1 (col q).2

def expand (col : Nat → Col) : Nat → Nat → Nat → Nat → Symplectic.Sheet
  | 0 => fun _ q _ => page col q
  | d+1 => fun n q s =>
    if n < 2 then page col q else
      .fork (expand col d ((n+1)/2) q (s+s)) (expand col d (n/2) (q+s) (s+s))

def array (p z : Nat) (cols : List Col) (n : Nat) :=
  expand (lifted p z cols) 10 n 0 1

end Cyclic
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Cyclic

def capacity : Nat → Nat
  | 0 => 1
  | d+1 => 2 * capacity d

theorem leafAt (C : Nat → Col) (q x s : Nat) (lt : q < 1) :
    (page C x).atSite q = C (x+q*s) := by
  have e : q = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ lt)
  rw [e,Nat.zero_mul]
  rfl

theorem lookup (C : Nat → Col) (d n x s q : Nat) (size : n ≤ capacity d) (lt : q < n) :
    (expand C d n x s).atSite q = C (x+q*s) := by
  induction d generalizing n x s q with
  | zero => exact leafAt C _ _ _ (Nat.lt_of_lt_of_le lt size)
  | succ d ih =>
    change (if n < 2 then page C x else Symplectic.Sheet.fork
      (expand C d ((n+1)/2) x (s+s)) (expand C d (n/2) (x+s) (s+s))).atSite q = _
    split
    · exact leafAt _ _ _ _ (Nat.lt_of_lt_of_le lt (Nat.le_of_succ_le_succ (by assumption)))
    · have h : n ≤ 2*capacity d := size
      have a : (n+1)/2 ≤ capacity d :=
        Nat.le_of_succ_le_succ (Index.below (by decide : 0 < 2)
          (show n+1 < 2*(capacity d+1) by rw [Nat.mul_succ]; exact Nat.succ_le_succ (Nat.succ_le_succ h)))
      have b : n/2 ≤ capacity d :=
        Nat.le_of_succ_le_succ (Index.below (by decide : 0 < 2)
          (show n < 2*(capacity d+1) by rw [Nat.mul_succ]; exact Nat.le_trans (Nat.succ_le_succ h) (Nat.le_succ _)))
      have eq := Index.expand q 2 (by decide)
      have scale : (q/2)*(s+s) = 2*(q/2)*s := by
        rw [Nat.mul_add,Enumerator.group,Nat.two_mul]
      change (if q%2 = 0 then (expand C d ((n+1)/2) x (s+s)).atSite (q/2)
        else (expand C d (n/2) (x+s) (s+s)).atSite (q/2)) = _
      by_cases even : q%2 = 0
      · rw [even] at eq
        have le : 2*(q/2+1) ≤ n+1 := by
          rw [Nat.mul_succ]
          exact Nat.succ_le_succ (Nat.lt_of_le_of_lt (Nat.le_of_eq eq) lt)
        rw [ite_eq_left even,ih _ _ _ _ a (Index.above (by decide : 0 < 2) le),scale]
        exact congrArg (fun t => C (x+t*s)) eq
      · have some : 1 ≤ q%2 :=
          Nat.succ_le_of_lt (Nat.lt_of_not_ge (fun z => even (Nat.eq_zero_of_le_zero z)))
        have one : q%2 = 1 :=
          Nat.le_antisymm (Nat.le_of_succ_le_succ (Nat.mod_lt q (by decide : 0 < 2))) some
        rw [one] at eq
        have le : 2*(q/2+1) ≤ n := by
          rw [Nat.mul_succ]
          exact Nat.lt_of_le_of_lt (Nat.le_of_eq eq) lt
        rw [ite_eq_right even,ih _ _ _ _ b (Index.above (by decide : 0 < 2) le),scale]
        rw [Nat.add_right_comm, Nat.add_assoc, ← Nat.succ_mul]
        exact congrArg (fun t => C (x+t*s)) eq

theorem address (C : Nat → Col) (n q : Nat) (h : n ≤ 1024) (hq : q < n) :
    (expand C 10 n 0 1).atSite q = C q := by
  rw [lookup C 10 n 0 1 q h hq, Nat.zero_add,Nat.mul_one]

end Cyclic
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Cyclic
open Symplectic Symplectic.Sheet

/- The leading incidence needs only its band, not the current
   translate within it. These tests are made once per orbit. -/
def apart (p i : Nat) : List Nat → Bool
  | [] => true
  | h::t => if i = h/p then false else apart p i t

def singled (m p : Nat) (other : List Nat) : List Nat → Bool
  | [] => false
  | h::t => if p*(h/p+1) ≤ m then apart p (h/p) (t ++ other) else false

def marked (m p : Nat) (a : Col) : Bool :=
  singled m p [] a.1 && singled m p a.1 a.2

def compact (m p : Nat) : List Col → Bool
  | [] => true
  | h::t => marked m p h && compact m p t

theorem point (m p : Nat) (C : List Col) (h : compact m p C = true)
    (i : Nat) (lt : i < C.length) : marked m p (baseAt C i) = true := by
  induction C generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ lt)
  | cons c cs ih =>
    rw [compact] at h
    cases i with
    | zero => exact (parts h).1
    | succ i => exact ih (parts h).2 i (Nat.le_of_succ_le_succ lt)

theorem band (p t r : Nat) (hp : 0 < p) :
    slide p t r < p*(r/p+1) ∧ (slide p t r)/p = r/p := by
  have up : slide p t r < p*(r/p+1) := by
    rw [Nat.mul_succ]
    exact Nat.add_lt_add_left (Nat.mod_lt _ hp) _
  exact ⟨up,Nat.le_antisymm (Nat.le_of_succ_le_succ (Index.below hp up))
    (Index.above hp (Nat.le_add_right _ _))⟩

theorem splitApart (p i : Nat) (a b : List Nat) (h : apart p i (a ++ b) = true) :
    apart p i a = true ∧ apart p i b = true := by
  induction a with
  | nil => exact ⟨rfl,h⟩
  | cons x xs ih =>
    change (if i = x/p then false else apart p i (xs ++ b)) = true at h
    split at h
    · cases h
    · have r := ih h
      rw [apart,ite_eq_right (by assumption)]
      exact ⟨r.1,r.2⟩

theorem absent (p i t : Nat) (hp : 0 < p) (a : List Nat)
    (h : apart p (i/p) a = true) : count i (moved p t a) = false := by
  induction a with
  | nil => rfl
  | cons r rs ih =>
    rw [apart] at h
    split at h
    · cases h
    · rename_i e
      have neq : i ≠ slide p t r := by
        intro same
        exact e ((congrArg (fun u => u/p) same).trans (band _ _ _ hp).2)
      rw [moved,count,ih h]
      unfold hit
      rw [ite_eq_right neq]
      rfl

theorem selected (m p u v : Nat) (hp : 0 < p) (a b : List Nat)
    (h : singled m p b a = true) :
    ∃ i, i < m ∧ count i (moved p u a) = true ∧ count i (moved p v b) = false := by
  cases a with
  | nil => cases h
  | cons r rs =>
    rw [singled] at h
    split at h
    · rename_i lt
      have z := band p u r hp
      rw [← z.2] at h
      obtain ⟨s,t⟩ := splitApart _ _ _ _ h
      refine ⟨_,Nat.lt_of_lt_of_le z.1 lt,?_,absent _ _ _ hp _ t⟩
      rw [moved,count,absent _ _ _ hp _ s]
      have id : hit (slide p u r) (slide p u r) = true := ite_eq_left rfl
      rw [id]
      rfl
    · cases h

end Cyclic
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Cyclic
open Letter Symplectic Symplectic.Sheet

def splits (A : Sheet) (m q : Nat) : Prop :=
  (∃ i, i < m ∧ (A.check i q).bitX = true) ∧ (∃ j, j < m ∧ A.check j q = z)

theorem liftMark (m p z' u : Nat) (hp : 0 < p) (a : Col)
    (h : marked m p a = true) :
    let b := moved p u a.1
    let c := moved p (z'*u) a.2
    (∃ i, i < m ∧ (bits (count i b) (count i c)).bitX = true) ∧
      (∃ j, j < m ∧ bits (count j b) (count j c) = z) := by
  obtain ⟨i,hi,xi,_⟩ := selected m p u 0 hp _ _ (parts h).1
  obtain ⟨j,hj,zj,xj⟩ := selected m p (z'*u) u hp _ _ (parts h).2
  refine ⟨⟨i,hi,?_⟩,j,hj,?_⟩
  · rw [xi]
    cases count i (moved p (z'*u) a.2) <;> rfl
  · rw [xj,zj]
    rfl

theorem singles (m n : Nat) (A : Sheet) (h : ∀ q, q < n → splits A m q) :
    excludes (A.incidence m) n 2 := by
  intro r valid hn lt
  cases r with
  | nil => exact InSpan.empty
  | cons a t =>
    cases t with
    | cons h t =>
      exact False.elim (Nat.not_lt_zero _
        (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ lt)))
    | nil =>
      obtain ⟨⟨i,hi,xi⟩,j,hj,zj⟩ := h (a/3) (Index.below (by decide : 0 < 3) valid.1)
      have p := (syndrome A m [a]).mp hn
      have b := p i hi
      have c := p j hj
      rw [test] at b
      rw [test,zj] at c
      unfold label at b c
      split at c
      · cases c
      · rename_i h
        rw [ite_eq_right h] at b
        split at c
        · rw [ite_eq_left (by assumption)] at b
          cases k : A.check i (a/3) <;> rw [k] at xi b <;> cases xi <;> cases b
        · cases c

theorem orbit (m n p z' : Nat) (cols : List Col) (hp : 0 < p)
    (size : n = p*cols.length) (cap : n ≤ 1024) (good : compact m p cols = true) :
    excludes ((array p z' cols n).incidence m) n 2 := by
  apply singles
  intro q hq
  have within : q/p < cols.length := Index.below hp (size ▸ hq)
  have f := liftMark m p z' q hp _ (point _ _ _ good _ within)
  unfold splits check array
  rw [address _ _ _ cap hq]
  exact f

end Cyclic
end QldpcCongruentProof

namespace QldpcCongruentProof
open Symplectic Symplectic.Sheet

theorem confirmed (A : Sheet) (m n k r d a b e u g : Nat) (form : UInt64)
    (w t coeffs : List Nat)
    (support : excludes (A.incidence m) n 2)
    (first : balanced 128 (collect A w) = true)
    (second : balanced 128 (collect A t) = true)
    (good : legal n w) (other : legal n t) (wt : w.length = d)
    (cross : test w (read t) = true)
    (size : k+r = n) (radii : a+b+1 = d) (sum : u+(e+1) = n)
    (rounding : n*136 < (g+1)*144) (score : 128*n < 19*k*(d*d)) :
    statement A m n k r d a b e u g form w t coeffs := by
  have x := A.passes m _ _ first
  have y := A.passes m _ _ second
  have outside : ¬InSpan (A.incidence m) (read w) := by
    intro dep
    cases cross.symm.trans ((symmetric w t).trans (vanishes _ _ y dep))
  refine ⟨⟨good,x,outside,wt⟩,⟨other,y,cross⟩,support,?_,?_,?_,?_,?_,score⟩
  · intro more
    exact outside (more w good x (Nat.succ_le_succ (Nat.le_of_eq wt)))
  · have c := criterion A m n a b
    rw [radii] at c
    exact ⟨c,fun h => Sheet.exact _ _ _ _ _ _ first second good wt cross (c.mp h)⟩
  · exact fun orthogonal basis => dimensionRule _ _ _ _ orthogonal basis size
  · exact fun g => Grid.layout n g form (edge A m)
  · refine ⟨Enumerator.kBound n d e u coeffs sum,?_⟩
    intro k remaining clean count
    apply Nat.le_of_not_gt
    intro big
    have low := Nat.mul_le_mul_right 144 big
    exact Nat.not_le_of_gt rounding
      (Nat.le_trans low (Enumerator.patches _ _ _ clean count))

end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Receiver

open Pulse Symplectic Symplectic.Sheet

/- The same arbitrary initial word is used on both errors for each
   row. Comparisons are of the zero/nonzero flags, including at time
   zero. Initial words may differ across the rows. -/
def lastBit (s : UInt64) (v : Word) (u : Row) : Bool :=
  flag (trace bitStep s (series v u) u.length)

theorem cancellation (c x y : Bool) : Bool.xor c x = Bool.xor c y ↔ x = y := by
  constructor
  · intro h
    cases c <;> cases x <;> cases y <;> first | rfl | cases h
  · intro h
    cases h
    rfl

theorem decoded (A : Sheet) (i : Nat) (s : UInt64) (u v : Row) :
    lastBit s (A.check i) u = lastBit s (A.check i) v ↔
    count i (A.collect u) = count i (A.collect v) := by
  unfold lastBit
  rw [bitTruth,bitTruth,linearTrace,linearTrace,accumulated,accumulated]
  exact cancellation _ _ _

def reliable (A : Sheet) (m n a b : Nat) (init : Nat → UInt64) : Prop :=
  ∀ u v : Row, legal n u → legal n v → u.length ≤ a → v.length ≤ b →
    (∀ i, i < m → lastBit (init i) (A.check i) u = lastBit (init i) (A.check i) v) →
    InSpan (A.incidence m) (read (u ++ v))

theorem transportRule (A : Sheet) (m n a b : Nat) (init : Nat → UInt64) :
    reliable A m n a b init ↔ A.sameCosets m n a b := by
  constructor
  · intro e u v x y s t h
    exact e _ _ x y s t (fun i j => (decoded _ _ _ _ _).mpr (h i j))
  · intro e u v x y s t h
    exact e _ _ x y s t (fun i j => (decoded _ _ _ _ _).mp (h i j))

theorem decision (A : Sheet) (m n a b : Nat) (init : Nat → UInt64) :
    reliable A m n a b init ↔ excludes (A.incidence m) n (a+b+1) :=
  (transportRule _ _ _ _ _ _).trans (criterion _ _ _ _ _)

theorem minimum {A : Sheet} {m n k r d a b e u g : Nat} {form : UInt64}
    {w t coefficients : List Nat}
    (entry : statement A m n k r d a b e u g form w t coefficients)
    (init : Nat → UInt64) (h : reliable A m n a b init) :
    exactDistance (A.incidence m) n d :=
  entry.2.2.2.2.1.2 ((transportRule _ _ _ _ _ _).mp h)

/- A packed transition broadcasts one commutation bit to all lanes.
   Equality with this value covers arbitrary initial lane patterns. -/
theorem lanes (u : Row) (v : Word) (pattern : Nat → Bool) (x : UInt64)
    (hx : x.toNat = pack pattern 64) :
    (trace step x (series v u) u.length).toNat =
      pack (fun i => Bool.xor (pattern i) (test u v)) 64 := by
  obtain ⟨eq,h⟩ := packedRule u v pattern x hx
  have same (a b : Nat → Bool) (e : ∀ i, a i = b i) (n : Nat) : pack a n = pack b n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pack,pack,e,ih]
  exact eq.trans (same _ _ h 64)

end Receiver
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Rate

/- N surviving qubits, r independent checks, t total weight, s saved
   weight. The hypotheses here are the counting inequalities after
   removing one-site stabilizers and choosing a lightest basis. -/
theorem sumScale (a b n : Nat) : (a+b)*n = a*n + b*n := by
  rw [Nat.mul_comm,Nat.mul_add,Nat.mul_comm n a,Nat.mul_comm n b]

end Rate
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Rate

theorem dimension {n k r a b u : Nat} (mass : a*n ≤ (a+b)*r)
    (size : k+r = n) (target : b*n < (a+b)*(u+1)) : k ≤ u := by
  have raw := Nat.add_le_add (Nat.le_refl ((a+b)*k)) mass
  rw [← Nat.mul_add,size,sumScale a b n,Nat.add_comm (a*n)] at raw
  apply Nat.le_of_not_gt
  intro small
  have total := Nat.le_trans (Nat.mul_le_mul_left (a+b) small)
    (Enumerator.strip (a*n) raw)
  exact Nat.not_le_of_gt target total

end Rate
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Rate

/- The loss at one site is the reduction in the weight budget of the
   basis obtained by including its short stabilizer. The three exceptional
   degrees are 2, 3 and 4. Every other case follows from disjointness. -/
def credit (s p a : Nat) : Prop :=
  2 ≤ s ∧ p+p ≤ s ∧ (s = 2 → 2 ≤ a) ∧
  (s = 3 → p = 1 → 1 ≤ a) ∧ (s = 4 → p = 2 → 1 ≤ a)

theorem allowance {s p a : Nat} (h : credit s p a) : 3+p ≤ s+a := by
  obtain ⟨vis,dis,d₂,d₃,d₄⟩ := h
  by_cases enough : 3+p ≤ s
  · exact Nat.le_trans enough (Nat.le_add_right _ _)
  have short : s < 3+p := Nat.lt_of_not_ge enough
  cases p with
  | zero =>
    have e : s = 2 := Nat.le_antisymm (Nat.le_of_succ_le_succ short) vis
    exact Nat.le_trans (by decide : 3 ≤ 2+2) (Nat.add_le_add vis (d₂ e))
  | succ p =>
    cases p with
    | zero =>
      by_cases eq : s = 2
      · exact (Nat.add_le_add vis (d₂ eq) : 2+2 ≤ s+a)
      have lo : 3 ≤ s := Nat.lt_of_le_of_ne vis (fun t => eq t.symm)
      have e : s = 3 := Nat.le_antisymm (Nat.le_of_succ_le_succ short) lo
      exact Nat.add_le_add lo (d₃ e rfl)
    | succ p =>
      cases p with
      | zero =>
        have e : s = 4 := Nat.le_antisymm (Nat.le_of_succ_le_succ short) dis
        exact (Nat.add_le_add dis (d₄ e rfl) : 4+1 ≤ s+a)
      | succ p =>
        exact False.elim (enough (Nat.le_trans
          (Nat.add_le_add (Nat.le_add_left 3 p) (Nat.le_refl (p+3))) dis))

theorem summed (m : Nat) (s p a : Nat → Nat)
    (localBound : ∀ i, i < m → credit (s i) (p i) (a i)) :
    3*m + Enumerator.total p m ≤ Enumerator.total s m + Enumerator.total a m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    have h := ih (fun i hi => localBound i (Nat.lt_succ_of_lt hi))
    have z := Nat.add_le_add h (allowance (localBound m (Nat.lt_succ_self _)))
    rw [Pulse.shuffle, Pulse.shuffle (Enumerator.total s m)] at z
    rw [Nat.mul_succ,Enumerator.total,Enumerator.total,Enumerator.total]
    exact z

/- There are g disjoint degree-two sites and m remaining sites.
   Each matched pair must anticommute again outside the matching.
   The final budget accounts for simultaneous independent repairs. -/
def account (n w bound : Nat) : Prop :=
  ∀ N k r g m : Nat, ∀ s p a : Nat → Nat,
    N ≤ n → k+r = N → m+g = N →
    g ≤ Enumerator.total p m →
    (∀ i, i < m → credit (s i) (p i) (a i)) →
    Enumerator.total s m + Enumerator.total a m + 2*g ≤ w*r → k ≤ bound

theorem matchingCap (n w u b : Nat) (parts : w = 3+b) (round : b*n < (3+b)*(u+1)) :
    account n w u := by
  intro N k r g m s p a active size length paired bound budget
  have mass : 3*N ≤ w*r := by
    calc
      _ = 3*m+g+2*g := by
        rw [← length,Nat.mul_add]
        have e := sumScale 1 2 g
        rw [Nat.one_mul] at e
        rw [Nat.add_assoc,e]
      _ ≤ 3*m+Enumerator.total p m+2*g :=
        Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) paired) (Nat.le_refl _)
      _ ≤ _ := Nat.le_trans
        (Nat.add_le_add (summed m s p a bound) (Nat.le_refl _)) budget
  rw [parts] at mass
  exact dimension mass size (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left b active) round)

end Rate
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Rate

/- After pivot removal, a unit column can occur at most once in a
   row. The three counts refer to all columns, columns of degree two,
   and, for distance seven, edges from the unit rows to the other rows. -/

theorem weighted (p q m a b s t : Nat) (first : 2*m ≤ t+a)
    (second : 3*m ≤ t+(2*a+b)) (graph : q*b ≤ (p+q*2)*s) :
    (p*2+q*3)*m ≤ (p+q)*t+(p+q*2)*(a+s) := by
  calc
    _ = p*(2*m)+q*(3*m) := by rw [sumScale,Enumerator.group,Enumerator.group]
    _ ≤ p*(t+a)+q*(t+(2*a+b)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ first) (Nat.mul_le_mul_left _ second)
    _ = (p+q)*t+((p+q*2)*a+q*b) := by
      rw [Nat.mul_add p,Nat.mul_add q,Nat.mul_add q,Pulse.shuffle,← Nat.add_assoc (p*a),
        sumScale p q t,sumScale p (q*2) a,Enumerator.group]
    _ ≤ _ := by
      rw [Nat.mul_add (p+q*2)]
      exact Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add (Nat.le_refl _) graph)

theorem restore (n r h m t c u v w : Nat)
    (count : m+h = 2*n) (budget : t+3*h ≤ w*r)
    (bound : c*m ≤ u*t+v*r) (size : c ≤ u*3) :
    c*2*n ≤ (u*w+v)*r := by
  calc
    _ = c*m+c*h := by rw [Enumerator.group,← count,Nat.mul_add]
    _ ≤ u*t+v*r+u*3*h := Nat.add_le_add bound (Nat.mul_le_mul_right h size)
    _ = u*(t+3*h)+v*r := by
      rw [Nat.add_right_comm,Enumerator.group,Nat.mul_add]
    _ ≤ _ := by
      rw [sumScale,Enumerator.group]
      exact Nat.add_le_add (Nat.mul_le_mul_left u budget) (Nat.le_refl _)

def incidenceCap (n w p q val : Nat) : Prop :=
  ∀ k r h m t a s b : Nat, k+r = n → m+h = 2*n → a+s = r →
    t+3*h ≤ w*r → 2*m ≤ t+a → 3*m ≤ t+(2*a+b) → q*b ≤ (p+q*2)*s → k ≤ val

theorem binaryBound (n w p q u c : Nat) (total : (p+q)*w+(p+q*2) = (p*2+q*3)*2+c)
    (round : c*n < ((p*2+q*3)*2+c)*(u+1)) :
    incidenceCap n w p q u := by
  intro k r h m t a s b size count rows budget low high graph
  have h₁ := weighted p q m a b s t low high graph
  rw [rows] at h₁
  have h₂ : p*2+q*3 ≤ (p+q)*3 := by
    rw [sumScale p q]
    exact Nat.add_le_add (Nat.mul_le_mul_left p (by decide : 2 ≤ 3)) (Nat.le_refl _)
  have h₃ := restore _ _ _ _ _ _ _ _ _ count budget h₁ h₂
  rw [total] at h₃
  exact dimension h₃ size round

end Rate
end QldpcCongruentProof

namespace QldpcCongruentProof

namespace Q234K27D14

open Symplectic Symplectic.Sheet

def upper : Row := [2,63,118,139,339,348,373,430,517,547,576,587,664,673]
def partner : Row := [18,33,54,93,136,145,196,228,250,279,370,372,463,535,564,630]
def factors : List Nat := [157193287000660,5366261721808,2759789184832,172041306886,61206456466,4401392932,1205955604,83653920,18442536,1047816,187656,6468,924]

def columns : List Cyclic.Col := [
  ([52,78,130], [197,99]),
  ([0,104], [33,2,206]),
  ([94,156], [26,148,180]),
  ([104,147], [171,115,206]),
  ([0,95,182], [51,206]),
  ([52,111,207], [26,68]),
  ([0,127,130], [52,106,174]),
  ([52,99,143], [175,99,130]),
  ([0,26,175], [52,25,33])]

def checks : Sheet := Cyclic.array 26 25 columns 234

theorem visible : excludes (checks.incidence 208) 234 2 :=
  Cyclic.orbit 208 234 26 25 columns (by decide) rfl (by decide) rfl

theorem leftClosed : balanced 128 (collect checks upper) = true := by rfl
theorem rightClosed : balanced 128 (collect checks partner) = true := by rfl

theorem witness : legal 234 upper := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem companion : legal 234 partner := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem crossing : test upper (read partner) = true := by rfl

theorem record :
    statement checks 208 234 27 207 14 6 7 47 186 221 1 upper partner factors :=
  confirmed checks 208 234 27 207 14 6 7 47 186 221 1 upper partner factors
    visible leftClosed rightClosed witness companion rfl crossing rfl rfl rfl (by decide) (by decide)

end Q234K27D14

open Symplectic Symplectic.Sheet

namespace Q234K27D14

theorem rate : Rate.account 234 6 117 :=
  Rate.matchingCap 234 6 117 3 rfl (by decide)

theorem measured (init : Nat → UInt64)
    (collision : Receiver.reliable checks 208 234 6 7 init) :
    exactDistance (checks.incidence 208) 234 14 :=
  Receiver.minimum record init collision

end Q234K27D14
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Symplectic
namespace Separate

open Letter

def axis (b : Bool) : Letter := if b then x else z
def part (b : Bool) (u : Letter) : Letter :=
  if b then bits u.bitX false else bits false u.bitZ

def row (b : Bool) : Row → Row
  | [] => []
  | t::ts => put (t/3) (row b ts) (part b (label t))

theorem image (b : Bool) (r : Row) (i : Nat) :
    read (row b r) i = part b (read r i) := by
  induction r with
  | nil => cases b <;> rfl
  | cons t ts ih =>
    rw [row,writeAt,ih,read]
    unfold singleton
    change _ = part b ((if t/3 = i then label t else one).fuse (read ts i))
    by_cases h : t/3 = i
    · rw [ite_eq_left h,ite_eq_left h]
      cases b <;> cases label t <;> cases read ts i <;> rfl
    · rw [ite_eq_right h,ite_eq_right h]
      cases b <;> cases read ts i <;> rfl

theorem appendTest (q : Nat) (r : Row) (v : Word) (u : Letter) :
    test (put q r u) v = Bool.xor (u.pair (v q)) (test r v) := by
  cases u with
  | one => rw [put]; cases v q <;> cases test r v <;> rfl
  | x =>
    have t := Index.decode q 0 (by decide)
    change test ((3*q+0)::r) v = _
    rw [test,t.1]
    unfold label
    rw [t.2]
    rfl
  | z =>
    have t := Index.decode q 1 (by decide)
    rw [put,test,t.1]
    unfold label
    rw [t.2]
    rfl
  | y =>
    have t := Index.decode q 2 (by decide)
    rw [put,test,t.1]
    unfold label
    rw [t.2]
    rfl

theorem adjoint (b : Bool) (r : Row) (v : Word) :
    test (row b r) v = test r (fun i => part (!b) (v i)) := by
  induction r with
  | nil => rfl
  | cons t ts ih =>
    rw [row,appendTest,ih,test]
    have eq (a c : Letter) : (part b a).pair c = a.pair (part (!b) c) := by
      cases b <;> cases a <;> cases c <;> rfl
    rw [eq]

def homogeneous (v : Word) : Prop :=
  ∃ b, ∀ i, v i = one ∨ v i = axis b

theorem testEqual (r : Row) (v w : Word) (e : ∀ i, v i = w i) :
    test r v = test r w := by
  induction r with
  | nil => rfl
  | cons t ts ih => rw [test,test,e,ih]

theorem projected {S : Row → Prop} (css : ∀ h, S h → homogeneous (read h))
    (b : Bool) (r : Row) (hn : normal S (read r)) : normal S (read (row b r)) := by
  intro u hu
  rw [symmetric,adjoint]
  obtain ⟨c,p⟩ := css u hu
  have eq (i : Nat) : part (!b) (read u i) =
      (if c = !b then read u i else one) := by
    cases p i with
    | inl t => rw [t]; cases b <;> cases c <;> rfl
    | inr t => rw [t]; cases b <;> cases c <;> rfl
  by_cases e : c = !b
  · have yes (i : Nat) := (eq i).trans (ite_eq_left e)
    exact (testEqual r _ (read u) yes).trans ((symmetric _ _).trans (hn u hu))
  · have no (i : Nat) := (eq i).trans (ite_eq_right e)
    exact (testEqual r _ (fun _ => one) no).trans (zero r)

theorem together {S : Row → Prop} {u v : Word} (h : InSpan S u) (g : InSpan S v) :
    InSpan S (fun i => (u i).fuse (v i)) := by
  induction h with
  | empty =>
    apply InSpan.agree g
    intro i
    cases v i <;> rfl
  | @next r w hr _ ih =>
    apply InSpan.agree (InSpan.next hr ih)
    intro i
    change _ = ((read r i).fuse (w i)).fuse (v i)
    cases read r i <;> cases w i <;> cases v i <;> rfl
  | @agree a b _ e ih =>
    apply InSpan.agree ih
    intro i
    rw [e]

def pureAxis (b : Bool) : Row → Prop
  | [] => True
  | t::ts => label t = axis b ∧ pureAxis b ts

theorem typed (n : Nat) (b : Bool) (r : Row) (h : legal n r) :
    legal n (row b r) ∧ pureAxis b (row b r) ∧ (row b r).length ≤ r.length := by
  induction r with
  | nil => exact ⟨True.intro,True.intro,Nat.le_refl _⟩
  | cons t ts ih =>
    obtain ⟨l,p,w⟩ := ih h.2
    have low := Nat.mul_le_mul_left 3 (Index.below (by decide : 0 < 3) h.1)
    rw [Nat.mul_succ] at low
    have ok (j : Nat) (k : j < 3) : 3*(t/3)+j < 3*n :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left k _) low
    have top (j : Nat) (k : j < 3) : label (3*(t/3)+j) = label j := by
      unfold label
      rw [(Index.decode _ j k).2,Grid.small k]
    have same := Nat.le_trans w (Nat.le_succ _)
    have more := Nat.succ_le_succ w
    rw [row]
    cases b <;> cases label t <;>
      first
      | exact ⟨l,p,same⟩
      | exact ⟨⟨ok 0 (by decide),l⟩,⟨top 0 (by decide),p⟩,more⟩
      | exact ⟨⟨ok 1 (by decide),l⟩,⟨top 1 (by decide),p⟩,more⟩

end Separate
end Symplectic
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Symplectic.Separate

open Letter

def tally : Nat → Bool
  | 0 => false
  | n+1 => !(tally n)

def full (n : Nat) (b : Bool) : Word :=
  fun i => if i < n then axis b else one

theorem signal (n : Nat) (b : Bool) (r : Row) (l : legal n r) (p : pureAxis b r) :
    test r (full n (!b)) = tally r.length := by
  induction r with
  | nil => rfl
  | cons t ts ih =>
    have h := ih l.2 p.2
    have e : full n (!b) (t/3) = axis (!b) :=
      ite_eq_left (Index.below (by decide : 0 < 3) l.1)
    rw [test,h,e,p.1,List.length_cons,tally]
    cases b <;> cases tally ts.length <;> rfl

def pureBelow (S : Row → Prop) (n d : Nat) : Prop :=
  ∀ b r, legal n r → pureAxis b r → normal S (read r) →
    r.length < d → InSpan S (read r)

theorem reduce {S : Row → Prop} {n d : Nat}
    (css : ∀ a, S a → homogeneous (read a)) (sides : pureBelow S n d) :
    excludes S n d := by
  intro r l h w
  have within (b : Bool) : InSpan S (read (row b r)) := by
    obtain ⟨j,p,t⟩ := typed n b r l
    exact sides _ _ j p (projected css b r h) (Nat.lt_of_le_of_lt t w)
  apply InSpan.agree (together (within true) (within false))
  intro i
  rw [image,image]
  cases read r i <;> rfl

/- The final odd weight is excluded by an all-ones parity check on
   each side. In particular 15 steps to 16 with no extra search. -/
theorem nextEven {S : Row → Prop} {n d : Nat}
    (css : ∀ a, S a → homogeneous (read a))
    (ones : ∀ b, InSpan S (full n b))
    (odd : tally d = true)
    (sides : pureBelow S n d) : excludes S n (d+1) := by
  apply reduce css
  intro b r l p h w
  have e := (signal n b r l p).symm.trans (vanishes _ _ h (ones (!b)))
  have neq : r.length ≠ d := by
    intro eq
    rw [eq,odd] at e
    cases e
  exact sides b r l p h (Nat.lt_of_le_of_ne (Nat.le_of_succ_le_succ w) neq)

end Symplectic.Separate
end QldpcCongruentProof

namespace QldpcCongruentProof

namespace Q300K50D16

open Symplectic Symplectic.Sheet

def upper : Row := [24,30,57,60,96,102,357,432,534,570,618,654,765,801,846,885]
def partner : Row := [13,22,85,94,136,286,310,352,358,463,508,532,652,685,688,757]
def factors : List Nat := [89145813160330606,2770263093967048,1422149715004852,83084076841060,29508453437716,2069055464554,568701816166,40829367730,9137033138,598068144,111148452,5771964,889548,27456,3432]

def columns : List Cyclic.Col := [
  ([50,75,100], [175,200,225]),
  ([50,76,112], [175,201,237]),
  ([25,90,109], [150,210,226]),
  ([25,78,123], [150,223,240]),
  ([0,79,112], [125,201,241]),
  ([0,77,123], [125,224,227]),
  ([0,25,50], [128,150,176]),
  ([0,43,54], [128,168,180]),
  ([0,37,65,113], [140,165,176,227]),
  ([0,40,66,102], [140,168,177,241]),
  ([0,41,51,80], [126,165,180,201]),
  ([0,26,73,78], [126,150,177,224])]

def checks : Sheet := Cyclic.array 25 1 columns 300

theorem visible : excludes (checks.incidence 250) 300 2 :=
  Cyclic.orbit 250 300 25 1 columns (by decide) rfl (by decide) rfl

theorem leftClosed : balanced 128 (collect checks upper) = true := by rfl
theorem rightClosed : balanced 128 (collect checks partner) = true := by rfl

theorem witness : legal 300 upper := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem companion : legal 300 partner := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem crossing : test upper (read partner) = true := by rfl

theorem record :
    statement checks 250 300 50 250 16 7 8 56 243 283 0 upper partner factors :=
  confirmed checks 250 300 50 250 16 7 8 56 243 283 0 upper partner factors
    visible leftClosed rightClosed witness companion rfl crossing rfl rfl rfl (by decide) (by decide)

end Q300K50D16

open Symplectic Symplectic.Sheet

namespace Q300K50D16

theorem rate : Rate.incidenceCap 300 8 33 16 150 :=
  Rate.binaryBound 300 8 33 16 150 229 rfl (by decide)

theorem fromParity
    (css : ∀ a, checks.incidence 250 a → Separate.homogeneous (read a))
    (ones : ∀ b, InSpan (checks.incidence 250) (Separate.full 300 b))
    (sides : Separate.pureBelow (checks.incidence 250) 300 15) :
    exactDistance (checks.incidence 250) 300 16 :=
  Sheet.exact _ _ _ _ _ _ leftClosed rightClosed witness rfl crossing
    (Separate.nextEven css ones rfl sides)

theorem measured (init : Nat → UInt64)
    (collision : Receiver.reliable checks 250 300 7 8 init) :
    exactDistance (checks.incidence 250) 300 16 :=
  Receiver.minimum record init collision

end Q300K50D16
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Cyclic
open Letter Symplectic Symplectic.Sheet

/- Common translations are bijections on each row band. This version
   allows opposite Pauli labels to occur at different shifts of a band. -/
theorem ordered (p t : Nat) (hp : 0 < p) {r s : Nat}
    (same : slide p t r = slide p t s) : s ≤ r := by
  apply Nat.le_of_not_gt
  intro small
  have layer : r/p = s/p := (band p t r hp).2.symm.trans
    ((congrArg (fun v => v/p) same).trans (band p t s hp).2)
  unfold slide at same
  rw [layer,Nat.add_comm (p*(s/p)),Nat.add_comm (p*(s/p))] at same
  have residue : (r+t)%p = (s+t)%p :=
    Nat.le_antisymm (Enumerator.strip _ (Nat.le_of_eq same))
      (Enumerator.strip _ (Nat.le_of_eq same.symm))
  have gap : (r+t)/p < (s+t)/p := by
    apply Nat.lt_of_not_ge
    intro reverse
    have le := Nat.add_le_add (Nat.mul_le_mul_left p reverse) (Nat.le_of_eq residue.symm)
    rw [Index.expand _ _ hp,Index.expand _ _ hp] at le
    exact Nat.not_le_of_gt small (Enumerator.strip t le)
  have size := Nat.add_le_add (Nat.mul_le_mul_left p gap) (Nat.le_of_eq residue)
  rw [Nat.mul_succ,Nat.add_right_comm,Index.expand _ _ hp,Index.expand _ _ hp,
      Nat.add_right_comm] at size
  have top : s < p*(s/p+1) := by
    rw [Nat.mul_succ]
    have up := Nat.add_lt_add_left (Nat.mod_lt s hp) (p*(s/p))
    rw [Index.expand _ _ hp] at up
    exact up
  have bottom : p*(s/p) ≤ r := by
    rw [← layer]
    have up := Nat.le_add_right (p*(r/p)) (r%p)
    rw [Index.expand _ _ hp] at up
    exact up
  rw [Nat.mul_succ] at top
  exact Nat.not_le_of_gt top (Nat.le_trans (Nat.add_le_add_right bottom p)
    (Enumerator.strip t size))

theorem injective (p t r s : Nat) (hp : 0 < p)
    (same : slide p t r = slide p t s) : r = s :=
  Nat.le_antisymm (ordered _ _ hp same.symm) (ordered _ _ hp same)

def avoids (i : Nat) : List Nat → Bool
  | [] => true
  | r::rs => if i = r then false else avoids i rs

theorem clear (p t i : Nat) (hp : 0 < p) (a : List Nat) (h : avoids i a = true) :
    count (slide p t i) (moved p t a) = false := by
  induction a with
  | nil => rfl
  | cons r rs ih =>
    rw [avoids] at h
    split at h
    · cases h
    · rename_i different
      have neq : slide p t i ≠ slide p t r := fun eq => different (injective _ _ _ _ hp eq)
      rw [moved,count,ih h]
      unfold hit
      rw [ite_eq_right neq]
      rfl

end Cyclic
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Cyclic
open Letter Symplectic Symplectic.Sheet

/- Multiple shifts of a single band may be present in either half.
   A common translation is injective even on points of one band. -/
def distinctHead (m p : Nat) : List Nat → Bool
  | [] => false
  | h::t => if p*(h/p+1) ≤ m then avoids h t else false

def signalled (m p : Nat) (a : Col) : Bool :=
  distinctHead m p a.1 && (distinctHead m p a.2 &&
    match a.2 with
    | [] => false
    | i::_ => avoids i a.1)

def complete (m p : Nat) : List Col → Bool
  | [] => true
  | h::t => signalled m p h && complete m p t

theorem singleHead (m p t : Nat) (hp : 0 < p) (h : Nat) (u : List Nat)
    (ok : distinctHead m p (h::u) = true) :
    slide p t h < m ∧ count (slide p t h) (moved p t (h::u)) = true := by
  rw [distinctHead] at ok
  split at ok
  · rename_i inside
    have same : hit (slide p t h) (slide p t h) = true := ite_eq_left rfl
    refine ⟨Nat.lt_of_lt_of_le (band p t h hp).1 inside,?_⟩
    rw [moved,count,clear _ _ _ hp _ ok,same]
    rfl
  · cases ok

theorem pairedSignals (m p t : Nat) (hp : 0 < p) (a : Col)
    (h : signalled m p a = true) :
    (∃ i, i < m ∧ (bits (count i (moved p t a.1)) (count i (moved p t a.2))).bitX = true) ∧
    (∃ j, j < m ∧ bits (count j (moved p t a.1)) (count j (moved p t a.2)) = z) := by
  cases a with
  | mk x y =>
    unfold signalled at h
    obtain ⟨hx,hy⟩ := parts h
    cases x with
    | nil => cases hx
    | cons i u =>
      cases y with
      | nil => cases (parts hy).1
      | cons j v =>
        obtain ⟨ltx,seen⟩ := singleHead m p t hp i u hx
        obtain ⟨lty,markedZ⟩ := singleHead m p t hp j v (parts hy).1
        have empty := clear p t j hp (i::u) (parts hy).2
        refine ⟨⟨_,ltx,?_⟩,⟨_,lty,?_⟩⟩
        · change (bits (count _ (moved p t (i::u))) (count _ (moved p t (j::v)))).bitX = true
          rw [seen]
          cases count (slide p t i) (moved p t (j::v)) <;> rfl
        · change bits (count _ (moved p t (i::u))) (count _ (moved p t (j::v))) = z
          rw [empty,markedZ]
          rfl

theorem dense (m n p : Nat) (cols : List Col) (hp : 0 < p)
    (size : n = p*cols.length) (cap : n ≤ 1024) (good : complete m p cols = true) :
    excludes ((array p 1 cols n).incidence m) n 2 := by
  have visit (C : List Col) (h : complete m p C = true) (i : Nat) (lt : i < C.length) :
      signalled m p (baseAt C i) = true := by
    induction C generalizing i with
    | nil => exact False.elim (Nat.not_lt_zero _ lt)
    | cons c cs ih =>
      rw [complete] at h
      cases i with
      | zero => exact (parts h).1
      | succ i => exact ih (parts h).2 i (Nat.le_of_succ_le_succ lt)
  apply singles
  intro q hq
  have within : q/p < cols.length := Index.below hp (size ▸ hq)
  have f := pairedSignals m p q hp _ (visit _ good _ within)
  unfold splits check array
  rw [address _ _ _ cap hq]
  unfold lifted
  rw [Nat.one_mul]
  exact f

end Cyclic
end QldpcCongruentProof

namespace QldpcCongruentProof

namespace Q195K40D14

open Symplectic Symplectic.Sheet

def upper : Row := [41,57,61,203,275,302,314,411,419,423,429,508,514,521]
def partner : Row := [44,60,64,206,278,305,317,414,422,426,432,511,517,524]
def factors : List Nat := [52055216391088,2131825945600,1102477688992,82018450144,29548553644,2523082654,703470790,57735846,12966702,870912,158172,6468,924]

def columns : List Cyclic.Col := [
  ([0,39,72,117,118,119], [78,0,72,118]),
  ([0,74,107,147], [68,0,74,106,107,108]),
  ([9,104,117,121], [0,9,70,104]),
  ([0,32,39,61], [106,0,32,151]),
  ([9,46,78,113], [0,9,46,130])]

def checks : Sheet := Cyclic.array 39 1 columns 195

theorem visible : excludes (checks.incidence 156) 195 2 :=
  Cyclic.dense 156 195 39 columns (by decide) rfl (by decide) rfl

theorem leftClosed : balanced 128 (collect checks upper) = true := by rfl
theorem rightClosed : balanced 128 (collect checks partner) = true := by rfl

theorem witness : legal 195 upper := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem companion : legal 195 partner := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem crossing : test upper (read partner) = true := by rfl

theorem record :
    statement checks 156 195 40 155 14 6 7 45 149 184 0 upper partner factors :=
  confirmed checks 156 195 40 155 14 6 7 45 149 184 0 upper partner factors
    visible leftClosed rightClosed witness companion rfl crossing rfl rfl rfl (by decide) (by decide)

end Q195K40D14

open Symplectic Symplectic.Sheet

namespace Q195K40D14

theorem rate : Rate.account 195 8 121 :=
  Rate.matchingCap 195 8 121 5 rfl (by decide)

theorem measured (init : Nat → UInt64)
    (collision : Receiver.reliable checks 156 195 6 7 init) :
    exactDistance (checks.incidence 156) 195 14 :=
  Receiver.minimum record init collision

end Q195K40D14
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Receiver

open Symplectic Symplectic.Sheet

/- A test carried out at one pair of radii determines the outcome of
   every other split, even for differently seeded row accumulators. -/
def cutoff (A : Sheet) (m n d : Nat) : Prop :=
  ∀ x y : Nat, ∀ init : Nat → UInt64, reliable A m n x y init ↔ x+y < d

theorem upperLimit {A : Sheet} {m n d : Nat} {w : Row}
    (admitted : legal n w) (quiet : normal (A.incidence m) (read w))
    (logical : ¬InSpan (A.incidence m) (read w)) (weight : w.length = d)
    {x y : Nat} {init : Nat → UInt64} (h : reliable A m n x y init) : x+y < d := by
  apply Nat.lt_of_not_ge
  intro long
  have within : w.length < x+y+1 := Nat.succ_le_succ (Nat.le_trans (Nat.le_of_eq weight) long)
  exact logical ((decision _ _ _ _ _ _).mp h w admitted quiet within)

theorem allSplits {A : Sheet} {m n k r d a b e u g : Nat} {form : UInt64}
    {w t coefficients : List Nat}
    (entry : statement A m n k r d a b e u g form w t coefficients)
    (init : Nat → UInt64) (accepted : reliable A m n a b init) :
    exactDistance (A.incidence m) n d ∧ cutoff A m n d := by
  have evidence := (transportRule _ _ _ _ _ _).mp accepted
  have below := entry.2.2.2.2.1.1.mp evidence
  refine ⟨minimum entry _ accepted,?_⟩
  intro x y init'
  constructor
  · exact upperLimit entry.1.1 entry.1.2.1 entry.1.2.2.1 entry.1.2.2.2
  · intro short
    apply (decision _ _ _ _ _ _).mpr
    intro v h q f
    exact below v h q (Nat.lt_of_lt_of_le f short)

theorem exactTest {A : Sheet} {m n k r d a b e u g : Nat} {form : UInt64}
    {w t coefficients : List Nat}
    (entry : statement A m n k r d a b e u g form w t coefficients)
    (radius : a+b+1 = d) (init : Nat → UInt64) :
    reliable A m n a b init ↔ cutoff A m n d := by
  constructor
  · exact fun ready => (allSplits entry init ready).2
  · intro sharp
    exact (sharp a b init).mpr (Nat.le_of_eq radius)

end Receiver
end QldpcCongruentProof

namespace QldpcCongruentProof
open Symplectic Symplectic.Sheet

namespace Receiver

/- The two confusable errors are fixed before any receiver chooses its
   initial words. The construction splits an explicit minimum logical. -/
theorem ambiguity (A : Sheet) (m n d : Nat)
    (minimumWeight : exactDistance (A.incidence m) n d) (x y : Nat) :
    d ≤ x+y ↔
    ∃ u v : Row, legal n u ∧ legal n v ∧ u.length ≤ x ∧ v.length ≤ y ∧
      (∀ init : Nat → UInt64, ∀ i, i < m →
        lastBit (init i) (A.check i) u = lastBit (init i) (A.check i) v) ∧
      ¬InSpan (A.incidence m) (read (u ++ v)) := by
  constructor
  · intro wide
    obtain ⟨r,h,l,t,e⟩ := minimumWeight.1
    obtain ⟨u,v,lu,lv,wu,wv,eq⟩ := divide n x y r h (Nat.le_trans (Nat.le_of_eq e) wide)
    cases eq
    exact ⟨u,v,lu,lv,wu,wv,fun init i hi =>
      (decoded A i (init i) u v).mpr ((Sheet.equality A m u v).mp l i hi),t⟩
  · intro pair
    obtain ⟨u,v,lu,lv,wu,wv,same,outside⟩ := pair
    have quiet : normal (A.incidence m) (read (u ++ v)) :=
      (Sheet.equality A m u v).mpr
        (fun i hi => (decoded A i 0 u v).mp (same (fun _ => 0) i hi))
    have low := minimumWeight.2 _ (joinLegal n u v lu lv) quiet outside
    rw [joinLength] at low
    exact Nat.le_trans low (Nat.add_le_add wu wv)

/- For any radius and any other seed, increasing the right radius by a
   single site detects the exact boundary. -/
theorem threshold (A : Sheet) (m n d : Nat) (sharp : cutoff A m n d)
    (x y : Nat) (init next : Nat → UInt64) :
    reliable A m n x y init ∧ ¬reliable A m n x (y+1) next ↔ x+y+1 = d := by
  constructor
  · intro crossing
    have low := (sharp x y init).mp crossing.1
    have high : ¬ x+(y+1) < d := fun long => crossing.2 ((sharp x (y+1) next).mpr long)
    exact Nat.le_antisymm low (Nat.le_of_not_gt high)
  · intro e
    exact ⟨(sharp x y init).mpr (Nat.le_of_eq e),fun ok =>
      Nat.not_lt_of_ge (Nat.le_of_eq e.symm) ((sharp x (y+1) next).mp ok)⟩

/- Clipping a reliable test does not require the same row initializers. -/
theorem retarget (A : Sheet) (m n a b x y : Nat) (init next : Nat → UInt64)
    (observed : reliable A m n a b init) (limit : x+y ≤ a+b) :
    reliable A m n x y next := by
  apply (decision _ _ _ _ _ _).mpr
  intro r l h short
  exact (decision _ _ _ _ _ _).mp observed r l h
    (Nat.lt_of_lt_of_le short (Nat.succ_le_succ limit))

/- The certificate for the complementary radii gives a sharp criterion
   for a collision, including its nontriviality in the quotient. -/
theorem firstConfusion {A : Sheet} {m n k r d a b e u g : Nat} {form : UInt64}
    {w t coefficients : List Nat}
    (entry : statement A m n k r d a b e u g form w t coefficients)
    (init : Nat → UInt64) (ready : reliable A m n a b init)
    (x y : Nat) (next : Nat → UInt64) :
    (¬reliable A m n x y next) ↔
      ∃ f h : Row, legal n f ∧ legal n h ∧ f.length ≤ x ∧ h.length ≤ y ∧
        (∀ seed : Nat → UInt64, ∀ i, i < m →
          lastBit (seed i) (A.check i) f = lastBit (seed i) (A.check i) h) ∧
        ¬InSpan (A.incidence m) (read (f ++ h)) := by
  obtain ⟨small,sharp⟩ := allSplits entry init ready
  constructor
  · intro fail
    exact (ambiguity A m n d small x y).mp
      (Nat.le_of_not_gt (fun short => fail ((sharp x y next).mpr short)))
  · intro pair ok
    exact Nat.not_lt_of_ge ((ambiguity A m n d small x y).mpr pair)
      ((sharp x y next).mp ok)

end Receiver

namespace Q234K27D14

theorem observer (init : Nat → UInt64) :
    Receiver.reliable checks 208 234 6 7 init ↔ Receiver.cutoff checks 208 234 14 :=
  Receiver.exactTest record rfl init

/- The comparison uses the distance recovered from the crossing, so
   the target score bound holds for every measured split. -/
theorem scored (init : Nat → UInt64) (ready : Receiver.reliable checks 208 234 6 7 init)
    (x y : Nat) (first next : Nat → UInt64)
    (passes : Receiver.reliable checks 208 234 x y first)
    (fails : ¬Receiver.reliable checks 208 234 x (y+1) next) :
    67*(128*234) < 20*(19*27*((x+y+1)*(x+y+1))) := by
  have observed := (Receiver.threshold _ _ _ _ ((observer init).mp ready) x y first next).mp
    ⟨passes,fails⟩
  rw [observed]
  decide

end Q234K27D14

namespace Q300K50D16

theorem observer (init : Nat → UInt64) :
    Receiver.reliable checks 250 300 7 8 init ↔ Receiver.cutoff checks 250 300 16 :=
  Receiver.exactTest record rfl init

end Q300K50D16

namespace Q195K40D14

theorem observer (init : Nat → UInt64) :
    Receiver.reliable checks 156 195 6 7 init ↔ Receiver.cutoff checks 156 195 14 :=
  Receiver.exactTest record rfl init

/- Weight thirteen is decisive once all lighter logicals are excluded. -/
theorem lastWeight (init next : Nat → UInt64)
    (previous : Receiver.reliable checks 156 195 6 6 init) :
    (∀ v : Row, legal 195 v → normal (checks.incidence 156) (read v) →
       v.length = 13 → InSpan (checks.incidence 156) (read v)) ↔
    Receiver.reliable checks 156 195 6 7 next := by
  constructor
  · intro testLast
    apply (Receiver.decision _ _ _ _ _ _).mpr
    intro v h q short
    have bound : v.length ≤ 13 := Nat.le_of_succ_le_succ short
    cases Nat.lt_or_eq_of_le bound with
    | inl smaller => exact (Receiver.decision _ _ _ _ _ _).mp previous v h q smaller
    | inr here => exact testLast v h q here
  · intro full v h q e
    exact (Receiver.decision _ _ _ _ _ _).mp full v h q (Nat.succ_le_succ (Nat.le_of_eq e))

end Q195K40D14

end QldpcCongruentProof
