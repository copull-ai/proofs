/- Copyright (c) 2026 Natsuki Yamaguchi. Licensed under CC BY-NC 4.0 (https://creativecommons.org/licenses/by-nc/4.0/). No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. -/
set_option genInjectivity false
set_option genInjectivity false
/-!
# Exact products, quotients and intervals over fixed-width words

The most significant half of a word is recovered by 32 bounded comparisons.
Four half-width products recover the entire product. Two additional unsigned
words fit even when both additions wrap. The resulting recurrence multiplies
arbitrary lists of words in least-significant-first order. The same operations
check a proposed quotient and remainder, signed rational comparisons, and
a signed product in a closed interval with a positive scale.
-/
/-!
# Circuits of additions and multiplications: one transfer principle, many readers

A circuit is built from constants, inputs, `+` and `*` (with shared wires).  A *reader* says what a
constant, a sum and a product are.  The transfer principle (Part 2) states that every correspondence
between two readers that is kept by constants, sums and products is kept by every circuit.  All other
results are instances of it:

* order (Part 3): circuits are monotone, so one evaluation at the upper corner of a box bounds the
  whole box;
* remainders (Part 3): reducing at every gate or once at the end gives the same remainder;
* machine words of 64, 32, 16 and 8 bits (Part 4): the word returned by the machine is the true value
  modulo the word size, whatever happens on the wires; it is the true value exactly when the true
  value fits, and for a box of inputs this is equivalent to the corner fitting in a word;
* polynomials (Part 6): reading a circuit on normal forms decides identities and coefficientwise
  bounds by computation; a decided identity holds on all words and for all moduli;
* signed values (Part 7): a circuit with subtraction is read on pairs of naturals `(pos, neg)` using
  `+` and `*` only; the machine word satisfies `w + neg = pos` modulo `2^64` and is the exact two's
  complement code of `pos - neg` whenever that value lies in the signed window.

Part 8 applies the theorems to ordinary functions on words (multiply-add, a quartic that is one text
read three ways, a shared wire, two identities, a bound, and the orientation test of three integer
points).  Parts 0 and 0b are the shared arithmetic kits (remainders by repeated subtraction; normal
forms of polynomials with natural coefficients).
-/
set_option autoImplicit false
set_option genInjectivity false
set_option maxRecDepth 100000
set_option maxHeartbeats 3200000

/-! ## Part 0. Remainders by repeated subtraction (shared kit) -/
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

end WordRecoveryBasis

/-! ## Part 0b. Normal forms of polynomials with natural coefficients (shared kit) -/
namespace NatPoly

/-- A monomial is a sorted list of atom indices; a polynomial is a list of monomials with coefficients, sorted
by the lexicographic monomial order `cmpMon`. -/
abbrev Mon := List Nat
abbrev Poly := List (Mon × Nat)
noncomputable def monEval (ρ : Nat → Nat) : Mon → Nat
  | [] => 1 | i :: m => ρ i * monEval ρ m
noncomputable def polyEval (ρ : Nat → Nat) : Poly → Nat
  | [] => 0 | (m, c) :: p => c * monEval ρ m + polyEval ρ p
noncomputable def insV (i : Nat) : Mon → Mon
  | [] => [i]
  | j :: m => match Nat.ble i j with | true => i :: j :: m | false => j :: insV i m
noncomputable def mulMon : Mon → Mon → Mon
  | [], m => m | i :: m1, m2 => insV i (mulMon m1 m2)
/-- Lexicographic order on exponent vectors (a monomial order: it is preserved by multiplication). -/
noncomputable def cmpMon : Mon → Mon → Ordering
  | [], [] => .eq
  | [], _ :: _ => .gt
  | _ :: _, [] => .lt
  | a :: as, b :: bs => match Nat.blt a b with
    | true => .lt
    | false => match Nat.blt b a with | true => .gt | false => cmpMon as bs
/-- Merge of two sorted polynomials; the first argument bounds the number of steps. -/
noncomputable def mergeP : Nat → Poly → Poly → Poly
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, (m, c) :: p, [] => (m, c) :: p
  | f + 1, (m, c) :: p, (m', c') :: q => match cmpMon m m' with
    | .lt => (m, c) :: mergeP f p ((m', c') :: q)
    | .eq => (m', c + c') :: mergeP f p q
    | .gt => (m', c') :: mergeP f ((m, c) :: p) q
noncomputable def addP (p q : Poly) : Poly := mergeP (p.length + q.length) p q
noncomputable def mulT (m : Mon) (c : Nat) : Poly → Poly
  | [] => [] | (m', c') :: p => (mulMon m m', c * c') :: mulT m c p
noncomputable def mulP : Poly → Poly → Poly
  | [], _ => [] | (m, c) :: p, q => addP (mulT m c q) (mulP p q)

end NatPoly

namespace IntegerCore
open WordRecoveryBasis NatPoly

/-! ## Part 1. Circuits of additions and multiplications -/

/-- What a reader of circuits must supply: constants, a sum and a product. -/
structure Alg (α : Type) where
  const : Nat → α
  add : α → α → α
  mul : α → α → α

/-! ## Part 5. Inputs given as lists -/

/-- Every word of the first list is at most the bound at the same place of the second. -/
def Within : List UInt64 → List Nat → Prop
  | [] => fun _ => True
  | w :: ws => fun bs =>
    match bs with
    | [] => False
    | b :: bs' => w.toNat ≤ b ∧ Within ws bs'

/-! ## Part 6. The polynomial reader: identities and bounds decided by computation

Reading a circuit on polynomials in normal form gives its polynomial.  Two circuits with the same
normal form are equal on all natural numbers, hence on all remainders and all machine words; a
circuit whose coefficients are dominated is bounded on all natural numbers. -/

noncomputable def polyAlg : Alg Poly :=
  ⟨fun k => match k with | 0 => [] | j + 1 => [([], j + 1)], addP, mulP⟩

end IntegerCore

/-!
# A quotient is accepted by multiplication and comparison

Division, remainder and shifts of machine words are not available without axioms, but they are not
needed to *use* a quotient: a quotient supplied from outside is accepted by a test made of one product,
one difference and comparisons, and an accepted quotient is the true floor quotient.  First use: the
fixed-point product with sixteen fractional bits.  The first part is the shared kit for division with
remainder of natural numbers.
-/
set_option autoImplicit false
set_option genInjectivity false
set_option maxRecDepth 100000
set_option maxHeartbeats 3200000

namespace WordArithmetic

private theorem subAdd {a b : Nat} (h : b≤a) : a-b+b=a := by
  obtain ⟨k,hk⟩ := Nat.le.dest h
  subst a
  induction b generalizing k with
  | zero => rw [Nat.zero_add]; rfl
  | succ b ih =>
    rw [Nat.succ_add,Nat.succ_sub_succ_eq_sub]
    exact congrArg Nat.succ (ih k (Nat.le_add_right _ _))

private theorem modSmall (x y : Nat) (h : x<y) : Nat.modCore x y=x := by
  unfold Nat.modCore
  split
  · rw [Nat.modCore.go]
    split
    · exact False.elim (Nat.not_le_of_gt h (by assumption))
    · rfl
  · rfl

private theorem modCore (x y : Nat) (hy : 0<y) : Nat.modCore x y=x%y := by
  cases x with
  | zero => exact modSmall 0 y hy
  | succ n =>
    change Nat.modCore (n+1) y = (if y≤n+1 then Nat.modCore (n+1) y else n+1)
    split
    · rfl
    · exact modSmall _ _ (Nat.lt_of_not_ge (by assumption))

private theorem pairGo (y : Nat) (hy : 0<y) (f x : Nat) (hf : x<f) :
    y * Nat.div.go y hy f x hf + Nat.modCore.go y hy f x hf = x := by
  induction f generalizing x with
  | zero => exact False.elim (Nat.not_succ_le_zero x hf)
  | succ f ih =>
    rw [Nat.div.go, Nat.modCore.go]
    split
    · rename_i hx
      rw [Nat.mul_succ,Nat.add_right_comm,ih,subAdd hx]
    · exact Nat.zero_add x

private theorem division (x y : Nat) (hy : 0<y) : y*(x/y)+x%y=x := by
  rw [←modCore x y hy]
  change y*Nat.div x y+Nat.modCore x y=x
  unfold Nat.div Nat.modCore
  split
  · apply pairGo
  · contradiction

private theorem uniqueQuot {y q r q' r' : Nat} (hr : r<y) (hs : r'<y)
    (h : y*q+r=y*q'+r') : q=q' := by
  have forbid : ∀ a b c d : Nat, c<y → a<b → y*a+c≠y*b+d := by
    intro a b c d hc hab e
    have lt : y*a+c<y*(a+1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left hc _
    have le := Nat.le_trans (Nat.mul_le_mul_left y hab) (Nat.le_add_right (y*b) d)
    exact Nat.lt_irrefl _ (e ▸ Nat.lt_of_lt_of_le lt le)
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun hab => forbid _ _ _ _ hs hab h.symm))
    (Nat.le_of_not_gt (fun hab => forbid _ _ _ _ hr hab h))

private theorem remainder_lt (x y : Nat) (hy : 0<y) : x%y<y := by
  rw [←modCore _ _ hy]
  exact Nat.modCore_lt hy

private theorem cancelAdd (a : Nat) {b c : Nat} (h : a+b=a+c) : b=c := by
  induction a with
  | zero => rw [Nat.zero_add,Nat.zero_add] at h; exact h
  | succ a ih => rw [Nat.succ_add,Nat.succ_add] at h; exact ih (Nat.succ.inj h)

private theorem components (x y q r : Nat) (hy : 0<y) (hr : r<y) (e : y*q+r=x) :
    x/y=q ∧ x%y=r := by
  have k := division x y hy
  have t := k.trans e.symm
  have l := uniqueQuot (remainder_lt _ _ hy) hr t
  rw [l] at t
  exact ⟨l,cancelAdd _ t⟩

end WordArithmetic

namespace ExactProduct

theorem decompose (x y : Nat) (hy : 0 < y) : y*(x/y) + x%y = x :=
  WordArithmetic.division x y hy

theorem recover (x y q r : Nat) (hy : 0 < y) (hr : r < y) (e : y*q+r = x) :
    x/y=q ∧ x%y=r :=
  WordArithmetic.components x y q r hy hr e

end ExactProduct

set_option autoImplicit false
set_option genCtorIdx false
set_option genInjectivity false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192
open WordRecoveryBasis
namespace ExactProduct

abbrev width : Nat := 18446744073709551616

theorem word_bound (x : UInt64) : x.toNat < width := UInt64.toNat_lt x

end ExactProduct

set_option autoImplicit false
set_option genCtorIdx false
set_option genInjectivity false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open WordRecoveryBasis

set_option autoImplicit false
set_option genCtorIdx false
set_option genInjectivity false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open WordRecoveryBasis
namespace ExactProduct

def pair (h l : UInt64) : Nat := width*h.toNat + l.toNat

theorem pair_inj (h l k r : UInt64) (e : pair h l = pair k r) : h=k ∧ l=r := by
  have a := recover (pair k r) _ _ _ (by decide : 0 < width) (word_bound l) e
  have b := recover (pair k r) _ k.toNat _ (by decide : 0 < width) (word_bound r) rfl
  exact ⟨UInt64.toNat_inj.mp (a.1.symm.trans b.1), UInt64.toNat_inj.mp (a.2.symm.trans b.2)⟩

end ExactProduct

set_option autoImplicit false
set_option genCtorIdx false
set_option genInjectivity false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open WordRecoveryBasis

set_option autoImplicit false
set_option genCtorIdx false
set_option genInjectivity false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open WordRecoveryBasis

set_option autoImplicit false
set_option genCtorIdx false
set_option genInjectivity false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open WordRecoveryBasis

set_option autoImplicit false
set_option genCtorIdx false
set_option genInjectivity false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open WordRecoveryBasis

set_option autoImplicit false
set_option genCtorIdx false
set_option genInjectivity false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

set_option autoImplicit false
set_option genCtorIdx false
set_option genInjectivity false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
noncomputable section

/-!
# Erdős Problem 939: sums of `r - 2` coprime `r`-powerful numbers that are `r`-powerful (`r = 7, 8`)

*Reference:* erdosproblems.com/939, and `erdos_939.variants.seven`, `erdos_939.variants.eight` in
the `formal-conjectures` repository.

> If `r ≥ 4`, can the sum of `r - 2` coprime `r`-powerful numbers ever be itself `r`-powerful?

A number is `r`-powerful (`r`-full) if every prime dividing it divides it at least `r` times.
This file exhibits explicit solutions for `r = 7` (five summands) and `r = 8` (six summands),
obtained from the binomial identity

  `(X + Y)^r = (X - Y)^r + Σ_{j odd} 2 * C(r, j) * X^(r - j) * Y^j`

with `X = q^r`, `Y = B^r`, where `B` contains every prime of the coefficients and `q = B + 1`:

* `r = 7`, `B = 210`, `q = 211`:
  `(211^7 + 210^7)^7 = (211^7 - 210^7)^7 + 14 (211^6·210)^7 + 70 (211^4·210^3)^7
     + 42 (211^2·210^5)^7 + 2 (210^7)^7`;
* `r = 8`, `B = 42`, `q = 43` (the middle coefficient `112` is split as `48 + 64`):
  `(43^8 + 42^8)^8 = (43^8 - 42^8)^8 + 16 (43^7·42)^8 + 48 (43^5·42^3)^8 + 64 (43^5·42^3)^8
     + 112 (43^3·42^5)^8 + 16 (43·42^7)^8`.

Every summand is `c * m ^ r` with `c ∣ m ^ r`, hence `r`-powerful by Euclid's lemma (proved here
from scratch); the arithmetic on the 100-digit numbers is done by the Lean kernel.

Encoding: a solution is a list of `r - 2` pairwise distinct positive integers whose greatest

-/

namespace Crystal.Erdos939

/-- `p` is a prime number. -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- `n` is `r`-powerful: every prime dividing `n` divides it at least `r` times. -/
def Full (r n : Nat) : Prop := ∀ p, IsPrime p → p ∣ n → p ^ r ∣ n

/-- `l` lists `r - 2` pairwise distinct positive `r`-powerful numbers with greatest common
divisor `1` whose sum is `r`-powerful. -/
def IsSolution (r : Nat) (l : List Nat) : Prop :=
  l.length = r - 2 ∧ l.Pairwise (· ≠ ·) ∧ l.foldr Nat.gcd 0 = 1 ∧ Full r l.sum ∧
    ∀ s ∈ l, 0 < s ∧ Full r s

/-! ## Euclid's lemma -/

private theorem nat_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with | zero => rfl | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← nat_mul_assoc, Nat.mul_comm a b, nat_mul_assoc]

private theorem nat_add_right_cancel {a b : Nat} (k : Nat) (h : a + k = b + k) : a = b := by
  induction k with | zero => exact h | succ k ih => exact ih (Nat.succ.inj h)

private theorem strong_ind (P : Nat → Prop) (h : ∀ n, (∀ m, m < n → P m) → P n) (n : Nat) : P n := by
  have key : ∀ n, ∀ m, m < n → P m := by
    intro n
    induction n with
    | zero => intro m hm; exact absurd hm (Nat.not_lt_zero m)
    | succ n ih => intro m hm; exact h m (fun k hk => ih k (Nat.lt_of_lt_of_le hk (Nat.le_of_lt_succ hm)))
  exact key (n + 1) n (Nat.lt_succ_self n)

private theorem nat_add_left_cancel {a b : Nat} (k : Nat) (h : k + a = k + b) : a = b :=
  nat_add_right_cancel k (by rw [Nat.add_comm a, Nat.add_comm b]; exact h)

private theorem dvd_refl' (a : Nat) : a ∣ a := ⟨1, (Nat.mul_one a).symm⟩

private theorem dvd_trans' {a b c : Nat} : a ∣ b → b ∣ c → a ∣ c
  | ⟨d, hd⟩, ⟨e, he⟩ => ⟨d * e, by rw [he, hd, nat_mul_assoc]⟩

private theorem dvd_mul_of_right {a b : Nat} (c : Nat) (h : a ∣ b) : a ∣ c * b := dvd_trans' h (Nat.dvd_mul_left b c)

private theorem dvd_add' {a b c : Nat} : a ∣ b → a ∣ c → a ∣ b + c
  | ⟨d, hd⟩, ⟨e, he⟩ => ⟨d + e, by rw [hd, he, Nat.mul_add]⟩

private theorem dvd_of_dvd_add {a b c : Nat} (hbc : a ∣ b + c) (hb : a ∣ b) : a ∣ c := by
  obtain ⟨d, hd⟩ := hbc
  obtain ⟨e, he⟩ := hb
  cases a with
  | zero =>
    rw [Nat.zero_mul] at hd he
    rw [he, Nat.zero_add] at hd
    exact ⟨0, hd⟩
  | succ a =>
    have le : e ≤ d := Nat.le_of_mul_le_mul_left (by rw [← he, ← hd]; exact Nat.le_add_right b c) (Nat.succ_pos a)
    obtain ⟨f, hf⟩ := Nat.le.dest le
    refine ⟨f, nat_add_left_cancel b ?_⟩
    rw [hd, ← hf, Nat.mul_add, he]

private theorem dvd_le' {a b : Nat} (h : a ∣ b) (hb : 0 < b) : a ≤ b := by
  obtain ⟨c, rfl⟩ := h
  cases c with
  | zero => exact absurd hb (Nat.lt_irrefl 0)
  | succ c => rw [Nat.mul_succ]; exact Nat.le_add_left a (a * c)

private theorem div_exists (a : Nat) (ha : 0 < a) (n : Nat) : ∃ q r, n = a * q + r ∧ r < a := by
  induction n with
  | zero => exact ⟨0, 0, rfl, ha⟩
  | succ n ih =>
    obtain ⟨q, r, hn, hr⟩ := ih
    cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hr) with
    | inl h => exact ⟨q, r + 1, by rw [hn]; rfl, h⟩
    | inr h => exact ⟨q + 1, 0, by rw [hn, Nat.mul_succ, Nat.add_zero, Nat.add_assoc]; exact congrArg _ h, ha⟩

private theorem euclid {p : Nat} (hp : IsPrime p) (a : Nat) : ∀ b, p ∣ a * b → p ∣ a ∨ p ∣ b := by
  refine strong_ind (fun a => ∀ b, p ∣ a * b → p ∣ a ∨ p ∣ b) ?_ a
  intro a ih b hab
  have p0 : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp.1
  cases Nat.lt_or_ge a p with
  | inr hge =>
    obtain ⟨a', rfl⟩ := Nat.le.dest hge
    have h1 : p ∣ a' * b := dvd_of_dvd_add (by rw [← nat_add_mul]; exact hab) (Nat.dvd_mul_right p b)
    exact (ih a' (Nat.lt_add_of_pos_left p0) b h1).elim (fun h => Or.inl (dvd_add' (dvd_refl' p) h)) Or.inr
  | inl hlt =>
    cases a with
    | zero => exact Or.inl ⟨0, rfl⟩
    | succ a0 =>
      obtain ⟨q, r, hq, hr⟩ := div_exists (a0 + 1) (Nat.succ_pos a0) p
      cases r with
      | zero =>
        cases hp.2 (a0 + 1) ⟨q, hq⟩ with
        | inl h1 => rw [h1, Nat.one_mul] at hab; exact Or.inr hab
        | inr h2 => exact absurd hlt (by rw [h2]; exact Nat.lt_irrefl p)
      | succ r0 =>
        have key : p * b = q * ((a0 + 1) * b) + (r0 + 1) * b := by
          rw [hq,nat_add_mul,Nat.mul_comm (a0+1) q,nat_mul_assoc]
        have h2 : p ∣ (r0 + 1) * b := dvd_of_dvd_add (key ▸ Nat.dvd_mul_right p b) (dvd_mul_of_right q hab)
        exact (ih (r0 + 1) hr b h2).elim
          (fun h => absurd (Nat.lt_of_le_of_lt (dvd_le' h (Nat.succ_pos r0)) (Nat.lt_trans hr hlt)) (Nat.lt_irrefl p)) Or.inr

private theorem mulFact {a b c d : Nat} (h : a ∣ b) (g : c ∣ d) : a*c ∣ b*d := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := g
  exact ⟨u*v, by rw [hu,hv,nat_mul_assoc,nat_mul_assoc,nat_mul_left_comm u c v]⟩
private theorem powFactor {a b : Nat} (h : a ∣ b) : ∀ n : Nat, a^n ∣ b^n
  | 0 => ⟨1,rfl⟩
  | n+1 => mulFact (powFactor h n) h
private theorem iteY {P : Prop} {s : Decidable P} (h : P) {A : Sort _} {a b : A} :
    @ite A P s a b=a := by cases s with | isTrue _ => rfl | isFalse e => exact (e h).elim
private theorem iteN {P : Prop} {s : Decidable P} (h : ¬P) {A : Sort _} {a b : A} :
    @ite A P s a b=b := by cases s with | isFalse _ => rfl | isTrue e => exact (h e).elim
private theorem dYes {P : Prop} {s : Decidable P} (h : P) {A : Sort _} {f : P → A} {g : ¬P → A} :
    @dite A P s f g=f h := by cases s with | isTrue _ => rfl | isFalse e => exact (e h).elim
private theorem dNo {P : Prop} {s : Decidable P} (h : ¬P) {A : Sort _} {f : P → A} {g : ¬P → A} :
    @dite A P s f g=g h := by cases s with | isFalse _ => rfl | isTrue e => exact (h e).elim
private theorem tailSub (y k : Nat) : (y+k)-y=k := by
  induction y with
  | zero => rw [Nat.zero_add]; rfl
  | succ y ih => rw [Nat.succ_add,Nat.succ_sub_succ,ih]
private theorem subRecover {x y : Nat} (h : y≤x) : y+(x-y)=x := by
  obtain ⟨k,e⟩:=Nat.le.dest h; rw [← e,tailSub]
private noncomputable def count : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | fuel+1,x,y => if y≤x then count fuel (x-y) y+1 else 0
private theorem countSpec (y : Nat) (hy : 0<y) (f x : Nat) (hx : x<f) :
    y*count f x y+Nat.modCore.go y hy f x hx=x := by
  induction f generalizing x with
  | zero => exact (Nat.not_lt_zero _ hx).elim
  | succ f ih =>
    rw [Nat.modCore.go.eq_1]; unfold count
    cases Nat.decLe y x with
    | isTrue h =>
      simp only [iteY h,dYes (A:=Nat) h]; rw [Nat.mul_succ,Nat.add_comm (y*_ ) y,Nat.add_assoc,ih,subRecover h]
    | isFalse h => simp only [iteN h,dNo (A:=Nat) h]; exact Nat.zero_add _
private noncomputable def quotient (x y : Nat) := count (x+1) x y
private theorem qr (x y : Nat) (hy : 0<y) : y*quotient x y+x%y=x := by
  cases x with
  | zero => unfold quotient count; rw [iteN (Nat.not_le_of_lt hy)]; rfl
  | succ x =>
    change y*quotient (x+1) y+Nat.mod (x+1) y=x+1
    rw [Nat.mod.eq_2]
    cases Nat.decLe y (x+1) with
    | isTrue h =>
      simp only [iteY h]; unfold Nat.modCore; simp only [dYes hy]
      exact countSpec y hy _ _ _
    | isFalse h =>
      simp only [iteN h]; unfold quotient count; simp only [iteN h]; exact Nat.zero_add _

private theorem bands {a b : Bool} (h : (a && b) = true) : a=true ∧ b=true := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | cases h
private theorem ofAll {A : Type} (f : A → Bool) : ∀ {l : List A}, l.all f = true → ∀ {a}, a ∈ l → f a = true := by
  intro l; induction l with
  | nil => intro _ _ h; cases h
  | cons a t ih => intro h x hx; cases hx with | head => exact (bands h).1 | tail _ ht => exact ih (bands h).2 ht
private theorem ofMap {A B : Type} (f : A → B) : ∀ {l : List A} {b}, b ∈ l.map f → ∃ a, a ∈ l ∧ f a=b := by
  intro l; induction l with
  | nil => intro b h; cases h
  | cons a l ih =>
    intro b h
    cases h with
    | head => exact ⟨a,.head _,rfl⟩
    | tail _ ht => obtain ⟨x,hx,e⟩ := ih ht; exact ⟨x,.tail _ hx,e⟩
private theorem separated (l : List Nat) (x : Nat) (h : l.all (fun y => Bool.not (Nat.beq x y))=true) {y : Nat} (hy : y ∈ l) : x ≠ y := by
  intro e; cases e
  have g := ofAll _ h hy
  have reflB : ∀ a : Nat, Nat.beq a a=true := by intro a; induction a with | zero => rfl | succ a ih => exact ih
  change Bool.not (Nat.beq x x)=true at g
  rw [reflB] at g; cases g
private noncomputable def distinctB : List Nat → Bool
  | [] => true
  | x::xs => xs.all (fun y => Bool.not (Nat.beq x y)) && distinctB xs
private theorem distinctSound : ∀ l : List Nat, distinctB l=true → l.Pairwise (· ≠ ·)
  | [],_ => .nil
  | x::xs,h => .cons (fun _ hy => separated xs x (bands h).1 hy) (distinctSound xs (bands h).2)
private theorem divFromZero (x y : Nat) (h : x%y=0) : y ∣ x := by
  cases y with
  | zero =>
    have e : x%0=x := by
      cases x with
      | zero => rfl
      | succ x =>
        change Nat.mod (Nat.succ x) 0=_
        rw [Nat.mod.eq_2,iteY (Nat.zero_le _)]; unfold Nat.modCore; rw [dNo (Nat.lt_irrefl 0)]
    exact ⟨0,e.symm.trans h⟩
  | succ y =>
    have e := qr x (y+1) (Nat.succ_pos y)
    rw [h] at e
    exact ⟨_,e.symm⟩

theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a*b) : p ∣ a ∨ p ∣ b := euclid hp a b h
theorem IsPrime.dvd_of_dvd_pow {p m : Nat} (hp : IsPrime p) : ∀ k, p ∣ m^k → p ∣ m
  | 0,h => (Nat.not_le_of_gt hp.1 (dvd_le' h (by decide : 0<1))).elim
  | k+1,h => (hp.dvd_mul h).elim (hp.dvd_of_dvd_pow k) id
theorem pow_dvd_pow_of_dvd {a b : Nat} (h : a ∣ b) : ∀ n, a^n ∣ b^n := powFactor h

/-- `c * m ^ r` is `r`-powerful as soon as `c` divides `m ^ r`. -/
theorem full_of (r c m : Nat) (hc : c ∣ m ^ r) : Full r (c * m ^ r) := fun p hp hdiv =>
  have hpm : p ∣ m :=
    (hp.dvd_mul hdiv).elim (fun h => hp.dvd_of_dvd_pow r (dvd_trans' h hc)) (hp.dvd_of_dvd_pow r)
  dvd_trans' (pow_dvd_pow_of_dvd hpm r) (Nat.dvd_mul_left _ _)

/-! ## From a table of pairs `(c, m)` to a solution -/

/-- The numbers `c * m ^ r` for the pairs `(c, m)` of a table. -/
def values (r : Nat) (terms : List (Nat × Nat)) : List Nat := terms.map fun cm => cm.1 * cm.2 ^ r

theorem solution_of_terms (r : Nat) (terms : List (Nat × Nat)) (M : Nat)
    (hlen : (values r terms).length = r - 2)
    (hne : (values r terms).Pairwise (· ≠ ·))
    (hgcd : (values r terms).foldr Nat.gcd 0 = 1)
    (hsum : (values r terms).sum = 1 * M ^ r)
    (hok : terms.all (fun cm => Nat.beq (cm.2 ^ r % cm.1) 0 && Nat.ble 1 (cm.1 * cm.2 ^ r)) = true) :
    IsSolution r (values r terms) :=
  ⟨hlen, hne, hgcd, hsum ▸ full_of r 1 M ⟨_,(Nat.one_mul _).symm⟩, fun _ hs =>
    let ⟨cm, hcm, e⟩ := ofMap (fun cm : Nat × Nat => cm.1*cm.2^r) hs
    have hb := bands (ofAll _ hok hcm)
    e ▸ ⟨Nat.le_of_ble_eq_true hb.2,
      full_of r cm.1 cm.2 (divFromZero _ _ (Nat.eq_of_beq_eq_true hb.1))⟩⟩

/-! ## `r = 7` -/

/-- The pairs `(c, m)` of the five summands `c * m ^ 7`. -/
def terms7 : List (Nat × Nat) :=
  [(1, 211 ^ (7 : Nat) - 210 ^ (7 : Nat)), (14, 211 ^ (6 : Nat) * 210), (70, 211 ^ (4 : Nat) * 210 ^ (3 : Nat)), (42, 211 ^ (2 : Nat) * 210 ^ (5 : Nat)),
   (2, 210 ^ (7 : Nat))]

/-- **`erdos_939.variants.seven`.**  Five pairwise distinct coprime `7`-powerful numbers whose sum
`(211 ^ 7 + 210 ^ 7) ^ 7` is `7`-powerful. -/
theorem solution_seven : IsSolution 7 (values 7 terms7) :=
  solution_of_terms 7 terms7 (211 ^ (7 : Nat) + 210 ^ (7 : Nat)) (by decide +kernel) (distinctSound _ (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## `r = 8` -/

/-- The pairs `(c, m)` of the six summands `c * m ^ 8`. -/
def terms8 : List (Nat × Nat) :=
  [(1, 43 ^ (8 : Nat) - 42 ^ (8 : Nat)), (16, 43 ^ (7 : Nat) * 42), (48, 43 ^ (5 : Nat) * 42 ^ (3 : Nat)), (64, 43 ^ (5 : Nat) * 42 ^ (3 : Nat)),
   (112, 43 ^ (3 : Nat) * 42 ^ (5 : Nat)), (16, 43 * 42 ^ (7 : Nat))]

/-- **`erdos_939.variants.eight`.**  Six pairwise distinct coprime `8`-powerful numbers whose sum
`(43 ^ 8 + 42 ^ 8) ^ 8` is `8`-powerful. -/
theorem solution_eight : IsSolution 8 (values 8 terms8) :=
  solution_of_terms 8 terms8 (43 ^ (8 : Nat) + 42 ^ (8 : Nat)) (by decide +kernel) (distinctSound _ (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Crystal.Erdos939
end

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PowerRegisters
open WordRecoveryBasis ExactProduct Crystal.Erdos939
noncomputable section

/-- A word and the rules of its machine, in any radix above two. -/
structure Counter (W : Type) where
  base : Nat
  large : 2<base
  unit : W→Nat
  put : Nat→W
  plus : W→W→W
  less : W→W→W→W→W
  minus : W→W→W
  unique : ∀ {x y : W}, unit x=unit y → x=y
  bound : ∀ x, unit x<base
  load : ∀ k, unit (put k)=k%base
  add : ∀ x y, unit (plus x y)=(unit x + unit y)%base
  sub : ∀ x y, unit (minus x y)=(base - unit y + unit x)%base
  selectLt : ∀ x y yes no, unit x < unit y → less x y yes no=yes
  selectGe : ∀ x y yes no, unit y ≤ unit x → less x y yes no=no

variable {W : Type} (D : Counter W)

theorem base_pos : 0<D.base := Nat.lt_trans (by decide : 0<2) D.large

theorem read_small (m : Nat) (small : m<D.base) : D.unit (D.put m)=m :=
  (D.load m).trans (modSmall small)

theorem word_zero : D.unit (D.put 0)=0 := read_small D 0 (base_pos D)

theorem word_one : D.unit (D.put 1)=1 :=
  read_small D 1 (Nat.lt_trans (by decide : 1<2) D.large)

def spill (x y : W) : W := D.less (D.plus x y) x (D.put 1) (D.put 0)

def payload (x y c : W) : W := D.plus (D.plus x y) c

def overflow (x y c : W) : W := D.plus (spill D x y) (spill D (D.plus x y) c)

def inverse (z x c : W) : W := D.minus (D.minus z c) x

theorem recover_operand (x y : W) : D.minus (D.plus x y) x=y := by
  apply D.unique
  rw [D.sub,D.add,addReduceR _ _ _ (base_pos D),←Nat.add_assoc,
      putBack (Nat.le_of_lt (D.bound x)),Nat.add_comm,period _ _ (base_pos D),modSmall (D.bound y)]

theorem recover_other (x y : W) : D.minus (D.plus x y) y=x := by
  have swap : D.plus x y=D.plus y x :=
    D.unique ((D.add _ _).trans ((congrArg (fun z=>z%D.base)
      (Nat.add_comm _ _)).trans (D.add _ _).symm))
  rw [swap,recover_operand]

theorem undo (x y c : W) : inverse D (payload D x y c) x c=y := by
  unfold inverse payload
  rw [recover_other,recover_operand]

theorem advance (x c z : W) : payload D x (inverse D z x c) c=z := by
  have step (a b : W) : D.plus (D.minus a b) b=a := by
    apply D.unique
    rw [D.add,D.sub,addReduce _ _ _ (base_pos D),Nat.add_right_comm,
      putBack (Nat.le_of_lt (D.bound b)),Nat.add_comm,period _ _ (base_pos D),modSmall (D.bound a)]
  have turn (a b : W) : D.plus a b=D.plus b a := by
    apply D.unique;rw [D.add,D.add,Nat.add_comm]
  unfold payload inverse
  rw [turn x,step,step]

theorem local_bijection (x y c z : W) : payload D x y c=z ↔ inverse D z x c=y :=
  ⟨fun h=>h ▸ undo D x y c, fun h=>by rw [←h,advance]⟩

end
end PowerRegisters

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PowerRegisters
open WordRecoveryBasis ExactProduct Crystal.Erdos939
noncomputable section

variable {W : Type} (D : Counter W)

theorem no_spill (x y : W) (small : D.unit x+D.unit y<D.base) :
    D.unit (spill D x y)=0 ∧ D.unit (D.plus x y)=D.unit x+D.unit y := by
  have eq := (D.add x y).trans (modSmall small)
  have ge : D.unit x ≤ D.unit (D.plus x y) := eq.symm ▸ Nat.le_add_right _ (D.unit y)
  unfold spill
  rw [D.selectGe _ _ _ _ ge]
  exact ⟨word_zero D,eq⟩

theorem with_spill (x y : W) (wide : D.base≤D.unit x+D.unit y) :
    D.unit (spill D x y)=1 ∧ D.base+D.unit (D.plus x y)=D.unit x+D.unit y := by
  obtain ⟨r,er⟩ := Nat.le.dest wide
  have below : r<D.unit x := by
    apply Nat.lt_of_not_ge
    intro bad
    have contra : D.unit x+D.unit y < D.base+r := by
      rw [Nat.add_comm]
      exact Nat.add_lt_add_of_lt_of_le (D.bound y) bad
    exact Nat.not_le_of_lt contra (Nat.le_of_eq er)
  have eq : D.unit (D.plus x y)=r := by
    rw [D.add,←er,Nat.add_comm,period _ _ (base_pos D),modSmall (Nat.lt_trans below (D.bound x))]
  have lt : D.unit (D.plus x y)<D.unit x := by rw [eq]; exact below
  unfold spill
  rw [D.selectLt _ _ _ _ lt,word_one,eq]
  exact ⟨rfl,er⟩

theorem one_column (x y : W) :
    D.unit (spill D x y)≤1 ∧
    D.base*D.unit (spill D x y)+D.unit (D.plus x y)=D.unit x+D.unit y := by
  cases Nat.lt_or_ge (D.unit x+D.unit y) D.base with
  | inl yes =>
    obtain ⟨z,e⟩ := no_spill D x y yes
    rw [z,e,Nat.mul_zero,Nat.zero_add]
    exact ⟨by decide,rfl⟩
  | inr no =>
    obtain ⟨z,e⟩ := with_spill D x y no
    rw [z,Nat.mul_one]
    exact ⟨Nat.le_refl _,e⟩

theorem surcharge (x y c : W) :
    D.unit (overflow D x y c)=D.unit (spill D x y)+D.unit (spill D (D.plus x y) c) ∧
    D.unit (overflow D x y c)≤2 := by
  have b := Nat.add_le_add (one_column D x y).1 (one_column D (D.plus x y) c).1
  unfold overflow
  rw [D.add,modSmall (Nat.lt_of_le_of_lt b D.large)]
  exact ⟨rfl,b⟩

theorem cell_total (x y c : W) :
    D.base*D.unit (overflow D x y c)+D.unit (payload D x y c)=D.unit x+D.unit y+D.unit c := by
  unfold payload
  rw [(surcharge D x y c).1,Nat.mul_add,Nat.add_assoc,
     (one_column D (D.plus x y) c).2,←Nat.add_assoc,(one_column D x y).2]

theorem small_surcharge (x y c : W) (h : D.unit c≤1) :
    D.unit (overflow D x y c)≤1 := by
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_not_ge
  intro bad
  have a : D.unit y+D.unit c≤D.base :=
    Nat.le_trans (Nat.add_le_add_left h _) (D.bound y)
  have large := Nat.le_trans (Nat.mul_le_mul_left D.base bad)
    (Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq (cell_total D x y c)))
  rw [Nat.mul_succ,Nat.mul_one,Nat.add_assoc] at large
  exact Nat.not_le_of_lt (Nat.add_lt_add_of_lt_of_le (D.bound x) a) large

end
end PowerRegisters

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PowerRegisters
open WordRecoveryBasis ExactProduct Crystal.Erdos939
noncomputable section

variable {W : Type} (D : Counter W)

def space (n : Nat) := D.base^n

def level : List W → Nat
  | [] => 0
  | x::xs => D.base*level xs+D.unit x

def putAt (x : Nat) : Nat → List W
  | 0 => []
  | k+1 => D.put x :: putAt (x/D.base) k

def outside (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => outside (x/D.base) k

theorem next_space (n : Nat) : space D (n+1)=D.base*space D n := by
  unfold space
  rw [Nat.pow_succ,Nat.mul_comm]

theorem space_pos (n : Nat) : 0<space D n := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ k ih => rw [next_space]; exact Nat.mul_pos (base_pos D) ih

theorem level_limit (xs : List W) : level D xs<space D xs.length := by
  induction xs with
  | nil => exact Nat.zero_lt_succ _
  | cons x xs ih =>
    rw [List.length_cons,next_space,level]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (D.bound x) _)
      (by rw [←Nat.mul_succ];exact Nat.mul_le_mul_left _ ih)

theorem put_size (x n : Nat) : (putAt D x n).length=n := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => rw [putAt,List.length_cons,ih]

theorem put_total (x n : Nat) :
    space D n*outside D x n + level D (putAt D x n)=x := by
  induction n generalizing x with
  | zero =>
    change 1*x+0=x
    rw [Nat.one_mul,Nat.add_zero]
  | succ k ih =>
    rw [next_space,outside,putAt,level,natMulAssoc,←Nat.add_assoc,←Nat.mul_add,ih,D.load]
    exact decompose _ _ (base_pos D)

theorem put_read (x n : Nat) :
    x/space D n=outside D x n ∧ x%space D n=level D (putAt D x n) := by
  have limit := level_limit D (putAt D x n)
  rw [put_size] at limit
  exact recover _ _ _ _ (space_pos D n) limit (put_total D x n)

theorem representable (x n : Nat) : level D (putAt D x n)=x ↔ x<space D n := by
  constructor
  · intro equality
    have low := level_limit D (putAt D x n)
    rw [put_size,equality] at low
    exact low
  intro small
  exact (put_read D x n).2.symm.trans (modSmall small)

theorem space_comparison (k n : Nat) (le : k≤n) : space D k≤space D n := by
  induction le with
  | refl => exact Nat.le_refl _
  | step h ih =>
    rw [next_space]
    apply Nat.le_trans ih
    exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.mul_le_mul_right _ (base_pos D))

theorem same_level {xs ys : List W} (size : xs.length=ys.length)
    (e : level D xs=level D ys) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => exact False.elim (Nat.noConfusion size)
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (Nat.noConfusion size)
    | cons y ys =>
      have a := recover (level D (y::ys)) _ (level D xs) _ (base_pos D) (D.bound x) e
      have b := recover (level D (y::ys)) _ (level D ys) _ (base_pos D) (D.bound y) rfl
      have h := ih (Nat.succ.inj size) (a.1.symm.trans b.1)
      rw [h,D.unique (a.2.symm.trans b.2)]

theorem normal_form (xs : List W) : putAt D (level D xs) xs.length=xs :=
  same_level D (put_size _ _ _) ((representable _ _ _).mpr (level_limit _ _))

end
end PowerRegisters

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PowerRegisters
open WordRecoveryBasis ExactProduct Crystal.Erdos939
noncomputable section

variable {W : Type} (D : Counter W)

def lead : List W → W
  | [] => D.put 0
  | x::_ => x

def tailDigits {W : Type} : List W → List W
  | [] => []
  | _::xs => xs

def highTail {W : Type} : Nat → List W → List W
  | 0, xs => xs
  | k+1,xs => highTail k (tailDigits xs)

def lowDigits : Nat → List W → List W
  | 0,_ => []
  | k+1,xs => lead D xs :: lowDigits k (tailDigits xs)

theorem step_level (xs : List W) :
    D.base*level D (tailDigits xs)+D.unit (lead D xs)=level D xs := by
  cases xs with
  | nil =>
    change D.base*0+D.unit (D.put 0)=0
    rw [Nat.mul_zero,word_zero]
  | cons => rfl

theorem low_size (k : Nat) (xs : List W) : (lowDigits D k xs).length=k := by
  induction k generalizing xs with
  | zero => rfl
  | succ n ih => rw [lowDigits,List.length_cons,ih]

theorem reconstruction (k : Nat) (xs : List W) :
    space D k*level D (highTail k xs)+level D (lowDigits D k xs)=level D xs := by
  induction k generalizing xs with
  | zero =>
    change 1*level D xs+0=level D xs
    rw [Nat.one_mul,Nat.add_zero]
  | succ n ih =>
    rw [next_space,highTail,lowDigits,level,natMulAssoc,←Nat.add_assoc,←Nat.mul_add,ih,step_level]

theorem low_equation (k : Nat) (xs : List W) :
    level D xs%space D k=level D (lowDigits D k xs) := by
  have limit := level_limit D (lowDigits D k xs)
  rw [low_size] at limit
  exact (recover _ _ _ _ (space_pos D k) limit (reconstruction D k xs)).2

theorem low_read (k : Nat) (xs : List W) :
    lowDigits D k xs=putAt D (level D xs) k :=
  same_level D ((low_size D _ _).trans (put_size _ _ _).symm)
     ((low_equation D _ _).symm.trans (put_read D _ _).2)

theorem low_when_exact (k : Nat) (xs : List W) (h : xs.length=k) :
    lowDigits D k xs=xs := by
  rw [low_read,←h,normal_form]

theorem high_clear {W : Type} (k : Nat) (xs : List W) (h : xs.length≤k) :
    highTail k xs=[] := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons => exact False.elim (Nat.not_succ_le_zero _ h)
  | succ n ih =>
    rw [highTail]
    cases xs with
    | nil => exact ih [] (Nat.zero_le _)
    | cons => exact ih _ (Nat.le_of_succ_le_succ h)

end
end PowerRegisters

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PowerRegisters
open WordRecoveryBasis ExactProduct Crystal.Erdos939
noncomputable section

variable {W : Type} (D : Counter W)

/-- Exactly n cells from the low end. The second component is the pulse leaving cell n. -/
def move : Nat → List W → List W → W → List W × W
  | 0,_,_,c => ([],c)
  | k+1,xs,ys,c =>
    let p := lead D xs
    let q := lead D ys
    let r := move k (tailDigits xs) (tailDigits ys) (overflow D p q c)
    (payload D p q c :: r.1,r.2)

def outflow (n : Nat) (xs ys : List W) (c : W) : Nat :=
  level D (highTail n xs)+level D (highTail n ys)+D.unit (move D n xs ys c).2

theorem digits_size (n : Nat) (xs ys : List W) (c : W) :
    (move D n xs ys c).1.length=n := by
  induction n generalizing xs ys c with
  | zero => rfl
  | succ k ih => rw [move,List.length_cons,ih]

theorem last_binary (n : Nat) (xs ys : List W) (c : W) (h : D.unit c≤1) :
    D.unit (move D n xs ys c).2≤1 := by
  induction n generalizing xs ys c with
  | zero => exact h
  | succ k ih =>
    rw [move]
    exact ih _ _ _ (small_surcharge _ _ _ _ h)

theorem cell_shift (p q c : W) (a b : Nat) :
    D.base*(a+b+D.unit (overflow D p q c))+D.unit (payload D p q c)=
      (D.base*a+D.unit p)+(D.base*b+D.unit q)+D.unit c := by
  rw [Nat.mul_add,Nat.add_assoc,cell_total,Nat.mul_add]
  rw [←Nat.add_assoc (D.base*a+D.base*b),Nat.add_assoc (D.base*a),
      Nat.add_left_comm (D.base*b),←Nat.add_assoc (D.base*a)]

theorem conservation (n : Nat) (xs ys : List W) (c : W) :
    space D n*outflow D n xs ys c + level D (move D n xs ys c).1 =
      level D xs + level D ys + D.unit c := by
  induction n generalizing xs ys c with
  | zero =>
    change 1*(level D xs+level D ys+D.unit c)+0=_
    rw [Nat.one_mul,Nat.add_zero]
  | succ k ih =>
    let a := tailDigits xs
    let b := tailDigits ys
    let p := lead D xs
    let q := lead D ys
    let u := overflow D p q c
    change space D (k+1)*outflow D k a b u +
      (D.base*level D (move D k a b u).1+D.unit (payload D p q c)) = _
    rw [next_space,natMulAssoc,←Nat.add_assoc,←Nat.mul_add,ih]
    apply (cell_shift D p q c (level D a) (level D b)).trans
    unfold p q a b
    rw [step_level,step_level]

theorem cell_bound (n : Nat) (xs ys : List W) (c : W) :
    level D (move D n xs ys c).1 < space D n := by
  have b := level_limit D (move D n xs ys c).1
  rw [digits_size] at b
  exact b

theorem machine_read (n : Nat) (xs ys : List W) (c : W) :
    (level D xs+level D ys+D.unit c)/space D n = outflow D n xs ys c ∧
    (level D xs+level D ys+D.unit c)%space D n = level D (move D n xs ys c).1 :=
  recover _ _ _ _ (space_pos D n) (cell_bound D n xs ys c) (conservation D n xs ys c)

theorem physical_equivalence (n : Nat) (xs ys : List W) (c : W) :
    level D xs+level D ys+D.unit c<space D n ↔
      level D (move D n xs ys c).1=level D xs+level D ys+D.unit c :=
  ⟨fun h=> (machine_read D n xs ys c).2.symm.trans (modSmall h),
   fun e=>e ▸ cell_bound D n xs ys c⟩

theorem no_loss (n : Nat) (xs ys : List W) (c : W) :
    outflow D n xs ys c=0 ↔
      level D (move D n xs ys c).1=level D xs+level D ys+D.unit c := by
  constructor
  · intro h
    have e := conservation D n xs ys c
    rw [h,Nat.mul_zero,Nat.zero_add] at e
    exact e
  intro eq
  cases h : outflow D n xs ys c with
  | zero => rfl
  | succ t =>
    have e := conservation D n xs ys c
    rw [h,Nat.mul_succ] at e
    have le : space D n ≤ level D xs+level D ys+D.unit c :=
      Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq e))
    exact False.elim (Nat.not_le_of_lt ((physical_equivalence D n xs ys c).mpr eq) le)

end
end PowerRegisters

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PowerRegisters
open WordRecoveryBasis ExactProduct Crystal.Erdos939
noncomputable section

variable {W : Type} (D : Counter W)

/-- Decode the low words of one incoming lot, starting with the known incoming pulse. -/
def decode : Nat → List W → List W → W → List W
  | 0,_,_,_ => []
  | k+1,xs,zs,c =>
    let y := inverse D (lead D zs) (lead D xs) c
    y :: decode k (tailDigits xs) (tailDigits zs) (overflow D (lead D xs) y c)

theorem read_after_move (n : Nat) (xs ys : List W) (c : W) :
    decode D n xs (move D n xs ys c).1 c=lowDigits D n ys := by
  induction n generalizing xs ys c with
  | zero => rfl
  | succ k ih =>
    rw [move,decode,lowDigits]
    let p := lead D xs
    let q := lead D ys
    change inverse D (payload D p q c) p c :: decode D k (tailDigits xs)
      (move D k (tailDigits xs) (tailDigits ys) (overflow D p q c)).1
      (overflow D p (inverse D (payload D p q c) p c) c) = _
    rw [undo,ih]

theorem move_after_read (n : Nat) (xs zs : List W) (c : W) :
    (move D n xs (decode D n xs zs c) c).1=lowDigits D n zs := by
  induction n generalizing xs zs c with
  | zero => rfl
  | succ k ih =>
    rw [decode,move,lowDigits]
    let y := inverse D (lead D zs) (lead D xs) c
    change payload D (lead D xs) (inverse D _ _ _) c ::
      (move D k (tailDigits xs)
        (decode D k (tailDigits xs) (tailDigits zs) (overflow D (lead D xs) y c))
        (overflow D (lead D xs) y c)).1 = _
    rw [advance,ih]

theorem low_again (n : Nat) (xs ys : List W) (c : W) :
    (move D n xs (lowDigits D n ys) c).1=(move D n xs ys c).1 := by
  have eq := move_after_read D n xs (move D n xs ys c).1 c
  rw [read_after_move,low_when_exact D _ _ (digits_size _ _ _ _ _)] at eq
  exact eq

theorem same_readout (n : Nat) (xs ys zs : List W) (c : W) :
    (move D n xs ys c).1=(move D n xs zs c).1 ↔
      lowDigits D n ys=lowDigits D n zs := by
  constructor
  · intro equality
    rw [← read_after_move D n xs ys c,←read_after_move D n xs zs c,equality]
  intro equality
  rw [←low_again D n xs ys c,←low_again D n xs zs c,equality]

theorem full_inverse (n : Nat) (xs ys zs : List W) (c : W)
    (hy : ys.length=n) (hz : zs.length=n) :
    (move D n xs ys c).1=zs ↔ decode D n xs zs c=ys := by
  constructor
  · intro equality
    rw [←equality,read_after_move,low_when_exact D n ys hy]
  intro equality
  rw [←equality,move_after_read,low_when_exact D n zs hz]

theorem reverse_modular (n : Nat) (xs ys zs : List W) (c : W) :
    (move D n xs ys c).1=(move D n xs zs c).1 ↔
      level D ys%space D n = level D zs%space D n := by
  rw [low_equation,low_equation]
  exact (same_readout D n xs ys zs c).trans
    ⟨congrArg (level D),same_level D ((low_size D _ _).trans (low_size D _ _).symm)⟩

end
end PowerRegisters

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PowerRegisters
open WordRecoveryBasis ExactProduct Crystal.Erdos939
noncomputable section

variable {W : Type} (D : Counter W)

/-- The retained high pulse is written once at the top. -/
def capstone {W : Type} : List W → W → List W
  | [],c => [c]
  | x::xs,c => x::capstone xs c

theorem height {W : Type} (xs : List W) (c : W) : (capstone xs c).length=xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [capstone,List.length_cons,ih,List.length_cons]

theorem stored (xs : List W) (c : W) :
    level D (capstone xs c)=space D xs.length*D.unit c+level D xs := by
  induction xs with
  | nil =>
    change D.base*0+D.unit c=1*D.unit c+0
    rw [Nat.mul_zero,Nat.zero_add,Nat.one_mul,Nat.add_zero]
  | cons x xs ih =>
    rw [capstone,level,ih,List.length_cons,next_space,level,Nat.mul_add,
        natMulAssoc,Nat.add_assoc]

def span (a b : Nat) := if a≤b then b else a

theorem encloses (a b : Nat) : a ≤ span a b ∧ b ≤ span a b := by
  unfold span
  split
  · rename_i h;exact ⟨h,Nat.le_refl _⟩
  · rename_i h;exact ⟨Nat.le_refl _,Nat.le_of_lt (Nat.lt_of_not_ge h)⟩

def stack (xs ys : List W) (c : W) :=
  let work := move D (span xs.length ys.length) xs ys c
  capstone work.1 work.2

theorem wider (xs ys : List W) (c : W) :
    (stack D xs ys c).length=span xs.length ys.length+1 :=
  (height _ _).trans (congrArg Nat.succ (digits_size _ _ _ _ _))

theorem stack_exact (xs ys : List W) (c : W) :
    level D (stack D xs ys c)=level D xs+level D ys+D.unit c := by
  let k := span xs.length ys.length
  have eq := conservation D k xs ys c
  obtain ⟨a,b⟩ := encloses xs.length ys.length
  unfold outflow at eq
  rw [high_clear k xs a,high_clear k ys b,level,Nat.zero_add] at eq
  unfold stack
  rw [stored,digits_size]
  exact eq

theorem freeze (n : Nat) (xs ys : List W) (c : W) :
    lowDigits D n (stack D xs ys c)=(move D n xs ys c).1 := by
  refine same_level D ((low_size D _ _).trans (digits_size _ _ _ _ _).symm) ?_
  rw [←low_equation,stack_exact]
  exact (machine_read D _ _ _ _).2

theorem no_shortcut (n : Nat) (xs ys : List W) (c : W) :
    level D (stack D xs ys c)<space D n ↔
      level D (move D n xs ys c).1=level D (stack D xs ys c) := by
  rw [stack_exact]
  exact physical_equivalence _ _ _ _ _

end
end PowerRegisters

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PowerRegisters
open WordRecoveryBasis ExactProduct Crystal.Erdos939
noncomputable section

variable {W : Type} (D : Counter W)

def push (n : Nat) (xs ys : List W) := (move D n xs ys (D.put 0)).1

def free (xs ys : List W) := stack D xs ys (D.put 0)

def sumTo (u : Nat → List W) : Nat → Nat
  | 0 => 0
  | t+1 => sumTo u t+level D (u t)

def line (xs : List W) (u : Nat → List W) : Nat → List W
  | 0 => xs
  | t+1 => free D (line xs u t) (u t)

def clock (n : Nat) (xs : List W) (u : Nat → List W) : Nat → List W
  | 0 => lowDigits D n xs
  | t+1 => push D n (clock n xs u t) (u t)

def shipped (n : Nat) (xs : List W) (u : Nat → List W) : Nat → Nat
  | 0 => level D (highTail n xs)
  | t+1 => shipped n xs u t + outflow D n (clock D n xs u t) (u t) (D.put 0)

theorem true_push (xs ys : List W) : level D (free D xs ys)=level D xs+level D ys := by
  unfold free
  rw [stack_exact,word_zero,Nat.add_zero]

theorem clipped_push (n : Nat) (xs ys : List W) :
    level D (push D n xs ys)=(level D xs+level D ys)%space D n := by
  have eq := (machine_read D n xs ys (D.put 0)).2
  rw [word_zero,Nat.add_zero] at eq
  exact eq.symm

theorem ideal_line (xs : List W) (u : Nat → List W) (t : Nat) :
    level D (line D xs u t)=level D xs+sumTo D u t := by
  induction t with
  | zero => rfl
  | succ k ih => rw [line,true_push,ih,sumTo,Nat.add_assoc]

theorem fixed_size (n : Nat) (xs : List W) (u : Nat → List W) (t : Nat) :
    (clock D n xs u t).length=n := by
  cases t with
  | zero => exact low_size _ _ _
  | succ => exact digits_size _ _ _ _ _

theorem accounted (n : Nat) (xs : List W) (u : Nat → List W) (t : Nat) :
    space D n*shipped D n xs u t+level D (clock D n xs u t)=level D (line D xs u t) := by
  induction t with
  | zero => exact reconstruction _ _ _
  | succ k ih =>
    rw [shipped,Nat.mul_add,Nat.add_assoc,clock,line,true_push]
    unfold push
    rw [conservation,word_zero,Nat.add_zero,←Nat.add_assoc,ih]

theorem time_result (n : Nat) (xs : List W) (u : Nat → List W) (t : Nat) :
    level D (line D xs u t)/space D n=shipped D n xs u t ∧
    level D (line D xs u t)%space D n=level D (clock D n xs u t) := by
  have h := level_limit D (clock D n xs u t)
  rw [fixed_size] at h
  exact recover _ _ _ _ (space_pos D n) h (accounted D n xs u t)

theorem exact_result (n : Nat) (xs : List W) (u : Nat → List W) (t : Nat) :
    level D (line D xs u t)<space D n ↔
      level D (clock D n xs u t)=level D (line D xs u t) := by
  constructor
  · intro h
    exact (time_result D n xs u t).2.symm.trans (modSmall h)
  intro h
  have b := level_limit D (clock D n xs u t)
  rw [fixed_size,h] at b
  exact b

theorem visible_line (n : Nat) (xs : List W) (u : Nat → List W) (t : Nat) :
    clock D n xs u t=lowDigits D n (line D xs u t) := by
  apply same_level D ((fixed_size D _ _ _ _).trans (low_size D _ _).symm)
  rw [← low_equation,(time_result D n xs u t).2]

end
end PowerRegisters

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PowerRegisters
open WordRecoveryBasis ExactProduct Crystal.Erdos939
noncomputable section

variable {W : Type} (D : Counter W)

def Enclosed (n : Nat) (xs : List W) (u : Nat → List W) (t : Nat) : Prop :=
  ∀ j, j≤t → level D (line D xs u j)<space D n

def Accurate (n : Nat) (xs : List W) (u : Nat → List W) (t : Nat) : Prop :=
  ∀ j, j≤t → level D (clock D n xs u j)=level D xs+sumTo D u j

theorem chronological (xs : List W) (u : Nat → List W) {i j : Nat} (h : i≤j) :
    level D (line D xs u i)≤level D (line D xs u j) := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => rw [line,true_push]; exact Nat.le_trans ih (Nat.le_add_right ..)

theorem end_controls_all (n : Nat) (xs : List W) (u : Nat → List W) (t : Nat) :
    Enclosed D n xs u t ↔ level D xs+sumTo D u t<space D n := by
  rw [←ideal_line]
  exact ⟨fun h=>h _ (Nat.le_refl _),fun h _ le=>Nat.lt_of_le_of_lt (chronological D xs u le) h⟩

theorem replay_law (n : Nat) (xs : List W) (u : Nat → List W) (t : Nat) :
    Enclosed D n xs u t ↔ Accurate D n xs u t := by
  constructor
  · intro h j le
    exact ((exact_result D n xs u j).mp (h j le)).trans (ideal_line D xs u j)
  intro h j le
  exact (exact_result D n xs u j).mpr ((h j le).trans (ideal_line D xs u j).symm)

theorem lossless (n : Nat) (xs : List W) (u : Nat → List W) (t : Nat) :
    shipped D n xs u t=0 ↔ Accurate D n xs u t := by
  constructor
  · intro z
    have e := accounted D n xs u t
    rw [z,Nat.mul_zero,Nat.zero_add] at e
    apply (replay_law D n xs u t).mp
    apply (end_controls_all D n xs u t).mpr
    rw [←ideal_line]
    exact (exact_result D n xs u t).mpr e
  intro accurate
  have room := (replay_law D n xs u t).mpr accurate t (Nat.le_refl _)
  have both := recover _ _ 0 _ (space_pos D n) room
    (by rw [Nat.mul_zero,Nat.zero_add])
  exact (time_result D n xs u t).1.symm.trans both.1

theorem each_covered (n : Nat) (xs : List W) (u : Nat → List W) (t : Nat)
    (room : Enclosed D n xs u t) (j : Nat) (hj : j<t) :
    level D (u j)<space D n := by
  have within := room (j+1) hj
  rw [line,true_push] at within
  exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) within

theorem read_next (n : Nat) (xs : List W) (u : Nat → List W) (t : Nat) :
    decode D n (clock D n xs u t) (clock D n xs u (t+1)) (D.put 0)=lowDigits D n (u t) :=
  read_after_move _ _ _ _ _

theorem recorded (n : Nat) (xs : List W) (u : Nat → List W) (t : Nat) (safe : Accurate D n xs u t)
    (j : Nat) (before : j<t) :
    level D (decode D n (clock D n xs u j) (clock D n xs u (j+1)) (D.put 0))=level D (u j) := by
  rw [read_next,←low_equation]
  exact modSmall (each_covered D n xs u t ((replay_law D n xs u t).mpr safe) j before)

theorem recovered_from_equal_tracks (n : Nat) (xs ys : List W) (u v : Nat → List W)
    (t : Nat) (a : Accurate D n xs u t) (b : Accurate D n ys v t)
    (matchUp : ∀ i, i≤t → clock D n xs u i=clock D n ys v i) (j : Nat) (before : j<t) :
    level D (u j)=level D (v j) := by
  rw [←recorded D n xs u t a j before,←recorded D n ys v t b j before]
  rw [matchUp j (Nat.le_of_lt before),matchUp (j+1) before]

end
end PowerRegisters

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PowerRegisters
open WordRecoveryBasis ExactProduct Crystal.Erdos939
noncomputable section

theorem peel {a b k : Nat} (h : k+a=k+b) : a=b := by
  rw [Nat.add_comm k a,Nat.add_comm k b] at h
  exact (subTail a k).symm.trans ((congrArg (fun x=>x-k) h).trans (subTail b k))

theorem common_add {u a b : Nat} (h : u∣a) (k : u∣b) : u∣a+b := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := k
  exact ⟨i+j,(Nat.mul_add _ _ _).symm⟩

theorem common_sub {u a b : Nat} (h : u∣a) (k : u∣a+b) : u∣b := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,eq⟩ := k
  cases u with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_mul,Nat.zero_add] at eq
    exact ⟨0,eq⟩
  | succ u =>
    have le : i≤j := by
      apply Nat.le_of_not_lt
      intro lt
      have impossible := Nat.mul_lt_mul_of_pos_left lt (Nat.succ_pos u)
      exact Nat.not_le_of_lt impossible (Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq eq))
    obtain ⟨r,e⟩ := Nat.le.dest le
    rw [←e,Nat.mul_add] at eq
    exact ⟨r,peel eq⟩

theorem take_mod (d a b : Nat) (pos : 0<a) (h : d∣a) : d∣b%a ↔ d∣b := by
  have one : d∣a*(b/a) := by
    obtain ⟨i,e⟩ := h
    exact ⟨i*(b/a),(congrArg (fun z=>z*(b/a)) e).trans (natMulAssoc _ _ _)⟩
  constructor
  · intro two
    exact (decompose b a pos) ▸ common_add one two
  intro yes
  exact common_sub one (show d∣a*(b/a)+b%a by rw [decompose _ _ pos];exact yes)

theorem one_only (d : Nat) (a : d∣1) : d=1 := by
  obtain ⟨k,e⟩ := a
  cases k with
  | zero => exact False.elim (Nat.noConfusion (show 1=0 from e))
  | succ k =>
    have le : d≤1 := Nat.le_trans (Nat.le_add_left _ (d*k))
      (Nat.le_of_eq ((Nat.mul_succ d k).symm.trans e.symm))
    cases d with
    | zero => rw [Nat.zero_mul] at e; exact False.elim (Nat.noConfusion e)
    | succ d => exact Nat.le_antisymm le (Nat.succ_le_succ (Nat.zero_le d))

end
end PowerRegisters

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PowerRegisters
open WordRecoveryBasis ExactProduct Crystal.Erdos939
noncomputable section

/-- The arithmetic recursion of the library, specialized to preservation of common divisors. -/
private abbrev Inputs := (_ : Nat) ×' Nat
private def measurePair (t : Inputs) : Nat := PSigma.casesOn t (fun a _ => a)
private def nextPair (t : Inputs)
    (rec : ∀ s : Inputs, InvImage (fun x y : Nat => x<y) measurePair s t → Nat) : Nat :=
  PSigma.casesOn (motive:=fun q => (∀ s : Inputs, InvImage (fun x y : Nat => x<y)
    measurePair s q → Nat) → Nat) t
    (fun a b next => if h : a=0 then b else next ⟨b%a,a⟩ (modBound (Nat.pos_of_ne_zero h) b)) rec
private abbrev inspectPair (fuel a b : Nat) (h : a<fuel) :=
  WellFounded.Nat.fix.go (motive:=fun _ : Inputs => Nat) measurePair nextPair fuel ⟨a,b⟩ h

private theorem inspect_common (d fuel a b : Nat) (h : a<fuel) :
    d∣inspectPair fuel a b h ↔ d∣a ∧ d∣b := by
  induction fuel generalizing a b with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ f ih =>
    cases a with
    | zero =>
      change d∣b ↔ d∣0 ∧ d∣b
      exact ⟨fun hb=>⟨⟨0,(Nat.mul_zero _).symm⟩,hb⟩,And.right⟩
    | succ a =>
      have bound : b%(a+1)<f :=
        Nat.lt_of_lt_of_le (modBound (Nat.succ_pos a) _) (Nat.le_of_lt_succ h)
      change d∣inspectPair f (b%(a+1)) (a+1) bound ↔ _
      apply (ih (b%(a+1)) (a+1) bound).trans
      exact ⟨fun z=>⟨z.2,(take_mod _ _ _ (Nat.succ_pos a) z.2).mp z.1⟩,
        fun z=>⟨(take_mod _ _ _ (Nat.succ_pos a) z.1).mpr z.2,z.1⟩⟩

theorem common_pair (d a b : Nat) : d∣Nat.gcd a b ↔ d∣a ∧ d∣b := by
  delta Nat.gcd Nat.gcd._unary
  change d∣WellFounded.Nat.fix measurePair nextPair ⟨a,b⟩ ↔ _
  unfold WellFounded.Nat.fix
  exact inspect_common _ _ a b _

theorem common_list (d : Nat) (xs : List Nat) :
    d∣xs.foldr Nat.gcd 0 ↔ ∀ x∈xs, d∣x := by
  induction xs with
  | nil =>
    exact ⟨fun _ _ h=>(by cases h),fun _=>⟨0,(Nat.mul_zero _).symm⟩⟩
  | cons x xs ih =>
    change d∣Nat.gcd x (xs.foldr Nat.gcd 0) ↔ _
    apply (common_pair _ _ _).trans
    constructor
    · intro both y mem
      cases mem with
      | head => exact both.1
      | tail _ h => exact ih.mp both.2 _ h
    intro all
    exact ⟨all x (.head _),ih.mpr (fun z h=>all z (.tail _ h))⟩

end
end PowerRegisters

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PowerRegisters
open WordRecoveryBasis ExactProduct Crystal.Erdos939
noncomputable section

theorem member_transport {A : Type} {xs ys : List A} (p : xs.Perm ys) {x : A}
    (h : x∈xs) : x∈ys := by
  induction p with
  | nil => exact h
  | cons a _ ih =>
    cases h with
    | head => exact .head _
    | tail _ h => exact .tail _ (ih h)
  | swap a b _ =>
    cases h with
    | head => exact .tail _ (.head _)
    | tail _ h =>
      cases h with
      | head => exact .head _
      | tail _ h => exact .tail _ (.tail _ h)
  | trans _ _ left right => exact right (left h)

theorem keep_count {A : Type} {xs ys : List A} (p : xs.Perm ys) :
    xs.length=ys.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih
  | swap => rfl
  | trans _ _ left right => exact left.trans right

theorem keep_total {xs ys : List Nat} (p : xs.Perm ys) :
    xs.sum=ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap a b xs =>
    rw [List.sum_cons,List.sum_cons,List.sum_cons,List.sum_cons,Nat.add_left_comm]
  | trans _ _ left right => exact left.trans right

theorem keep_distinct {A : Type} {xs ys : List A} (p : xs.Perm ys)
    (h : xs.Pairwise (· ≠ ·)) : ys.Pairwise (· ≠ ·) := by
  induction p with
  | nil => exact h
  | cons a prior ih =>
    obtain ⟨avoid,d⟩ := List.pairwise_cons.mp h
    exact .cons (fun _ m=> avoid _ (member_transport prior.symm m)) (ih d)
  | swap a b xs =>
    obtain ⟨avoidB,d⟩ := List.pairwise_cons.mp h
    obtain ⟨avoidA,t⟩ := List.pairwise_cons.mp d
    refine .cons ?_ (.cons (fun _ m=>avoidB _ (.tail _ m)) t)
    intro x m
    cases m with
    | head => exact fun eq=>avoidB _ (.head _) eq.symm
    | tail _ yes => exact avoidA _ yes
  | trans _ _ left right => exact right (left h)

theorem keep_unit {xs ys : List Nat} (p : xs.Perm ys) (g : xs.foldr Nat.gcd 0=1) :
    ys.foldr Nat.gcd 0=1 := by
  let d := ys.foldr Nat.gcd 0
  have every := (common_list d ys).mp ⟨1,(Nat.mul_one d).symm⟩
  have divides := (common_list d xs).mpr (fun x mem=>every x (member_transport p mem))
  rw [g] at divides
  exact one_only _ divides

theorem solution_of_permutation {r : Nat} {xs ys : List Nat} (p : xs.Perm ys)
    (h : IsSolution r xs) : IsSolution r ys := by
  obtain ⟨count,distinct,unit,full,each⟩ := h
  exact ⟨(keep_count p).symm.trans count,keep_distinct p distinct,keep_unit p unit,
    (keep_total p) ▸ full,fun x mem=> each x (member_transport p.symm mem)⟩

end
end PowerRegisters

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PowerRegisters
open WordRecoveryBasis ExactProduct Crystal.Erdos939
noncomputable section

variable {W : Type} (D : Counter W)

/-- Each number is transmitted in m words. Empty input slots contribute zero. -/
def source (m : Nat) : List Nat → Nat → List W
  | [],_ => []
  | a::xs,t => match t with
    | 0 => putAt D a m
    | j+1 => source m xs j

theorem source_step (m : Nat) (x : Nat) (xs : List Nat) (t : Nat) :
    sumTo D (source D m (x::xs)) (t+1) =
      level D (putAt D x m)+sumTo D (source D m xs) t := by
  induction t with
  | zero =>
    change 0+level D (putAt D x m)=level D (putAt D x m)+0
    rw [Nat.zero_add,Nat.add_zero]
  | succ k ih =>
    rw [sumTo,ih,sumTo,Nat.add_assoc]
    rfl

theorem through_wire (m : Nat) (xs : List Nat) (fitsAll : ∀ a ∈ xs, a<space D m) :
    sumTo D (source D m xs) xs.length=xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,source_step,List.sum_cons,
      (representable D x m).mpr (fitsAll x (.head _)),ih (fun _ h=> fitsAll _ (.tail _ h))]

theorem member_budget {xs : List Nat} {a : Nat} (h : a∈xs) : a≤xs.sum := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [List.sum_cons]
    cases h with
    | head => exact Nat.le_add_right _ _
    | tail _ t => exact Nat.le_trans (ih t) (Nat.le_add_left _ _)

theorem light_wire (m : Nat) (xs : List Nat) (room : xs.sum<space D m) :
    sumTo D (source D m xs) xs.length=xs.sum :=
  through_wire D m xs (fun _ h=> Nat.lt_of_le_of_lt (member_budget h) room)

theorem final_read (m n : Nat) (xs : List Nat) (room : xs.sum<space D m) :
    clock D n [] (source D m xs) xs.length=putAt D xs.sum n := by
  apply same_level D ((fixed_size D _ _ _ _).trans (put_size _ _ _).symm)
  rw [←(time_result D n [] (source D m xs) xs.length).2,ideal_line,
    light_wire D m xs room,level,Nat.zero_add]
  exact (put_read D _ _).2

theorem terminal_room (m n : Nat) (xs : List Nat) (room : xs.sum<space D m) :
    Accurate D n [] (source D m xs) xs.length ↔ xs.sum<space D n := by
  apply (replay_law D _ _ _ _).symm.trans
  apply (end_controls_all D _ _ _ _).trans
  rw [light_wire D _ _ room,level,Nat.zero_add]

end
end PowerRegisters

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PowerRegisters
open WordRecoveryBasis ExactProduct Crystal.Erdos939
noncomputable section

variable {W : Type} (D : Counter W)

/-- Use only the signal at consecutive times and the number of columns. -/
def observation (n : Nat) (signal : Nat→List W) (t : Nat) :=
  level D (decode D n (signal t) (signal (t+1)) (D.put 0))

def samples : Nat → (Nat→Nat) → List Nat
  | 0,_ => []
  | k+1,f => f 0 :: samples k (fun j=>f (j+1))

def history (n : Nat) (signal : Nat→List W) (count : Nat) : List Nat :=
  samples count (observation D n signal)

def recovered (m n : Nat) (init : List W) (xs : List Nat) : List Nat :=
  history D n (clock D n init (source D m xs)) xs.length

theorem signal_item (n : Nat) (init : List W) (u : Nat→List W) (t : Nat) :
    observation D n (clock D n init u) t=level D (u t)%space D n := by
  unfold observation
  rw [read_next,low_equation]

theorem samples_agree (n : Nat) (f g : Nat→Nat) (h : ∀ i, i<n → f i=g i) :
    samples n f=samples n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [samples,samples,h _ (Nat.succ_pos k)]
    exact congrArg (List.cons _) (ih _ _ (fun j l=>h _ (Nat.succ_lt_succ l)))

theorem signal_history (n : Nat) (init : List W) (u : Nat→List W) (t : Nat) :
    history D n (clock D n init u) t = samples t (fun j=>level D (u j)%space D n) :=
  samples_agree _ _ _ (fun j _=>signal_item _ _ _ _ j)

theorem wire_history (m n : Nat) (init : List W) (xs : List Nat) :
    recovered D m n init xs=xs.map (fun x=>x%space D m%space D n) := by
  unfold recovered
  rw [signal_history]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,samples,List.map_cons]
    change level D (putAt D x m)%space D n ::
      samples xs.length (fun j=>level D (source D m xs j)%space D n) = _
    rw [←(put_read D x m).2,ih]

theorem distinguish (m n x : Nat) :
    x%space D m%space D n=x ↔ x<space D m ∧ x<space D n := by
  constructor
  · intro equality
    have low := modBound (space_pos D n) (x%space D m)
    rw [equality] at low
    have le : x%space D m%space D n ≤ x%space D m :=
      Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq (decompose _ _ (space_pos D n)))
    rw [equality] at le
    exact ⟨Nat.lt_of_le_of_lt le (modBound (space_pos D m) x),low⟩
  intro small
  rw [modSmall small.1,modSmall small.2]

theorem faithful (m n : Nat) (init : List W) (xs : List Nat) :
    recovered D m n init xs=xs ↔ ∀ x∈xs, x<space D m ∧ x<space D n := by
  rw [wire_history]
  induction xs with
  | nil => exact ⟨fun _ _ h=>(by cases h),fun _=>rfl⟩
  | cons x xs ih =>
    rw [List.map_cons]
    constructor
    · intro eq y h
      cases h with
      | head => exact (distinguish D m n x).mp (List.cons.inj eq).1
      | tail _ mem => exact ih.mp (List.cons.inj eq).2 _ mem
    intro all
    rw [(distinguish D m n x).mpr (all _ (.head _)),ih.mpr (fun _ h=>all _ (.tail _ h))]

end
end PowerRegisters

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PowerRegisters
open WordRecoveryBasis ExactProduct Crystal.Erdos939
noncomputable section

variable {W : Type} (D : Counter W)

def readout (m n : Nat) (xs : List Nat) : List W :=
  clock D n [] (source D m xs) xs.length

def Certified (r m n : Nat) (xs : List Nat) : Prop :=
  IsSolution r (recovered D m n [] xs) ∧
  recovered D m n [] xs=xs ∧
  level D (readout D m n xs)=(recovered D m n [] xs).sum ∧
  Full r (level D (readout D m n xs))

theorem physical_solution (r m n : Nat) (xs : List Nat) (solution : IsSolution r xs)
    (wire : xs.sum<space D m) :
    Certified D r m n xs ↔ xs.sum<space D n := by
  constructor
  · rintro ⟨_,read,e,_⟩
    rw [read] at e
    unfold readout at e
    rw [final_read D _ _ _ wire] at e
    exact (representable D _ _).mp e
  intro room
  have observed : recovered D m n [] xs=xs :=
    (faithful D _ _ _ _).mpr (fun _ h=>⟨Nat.lt_of_le_of_lt (member_budget h) wire,
      Nat.lt_of_le_of_lt (member_budget h) room⟩)
  have receipt : level D (readout D m n xs)=xs.sum := by
    unfold readout
    rw [final_read D m n xs wire]
    exact (representable D _ _).mpr room
  rw [Certified,observed,receipt]
  exact ⟨solution,rfl,rfl,solution.2.2.2.1⟩

theorem certificate_at_every_time (r m n : Nat) (xs : List Nat) (solution : IsSolution r xs)
    (wire : xs.sum<space D m) :
    Certified D r m n xs ↔ Accurate D n [] (source D m xs) xs.length :=
  (physical_solution D _ _ _ xs solution wire).trans (terminal_room _ _ _ _ wire).symm

theorem same_record {xs ys : List Nat} (perm : xs.Perm ys)
    (m n : Nat) (h : xs.sum<space D m) : readout D m n xs=readout D m n ys := by
  have g : ys.sum<space D m := by rw [←keep_total perm];exact h
  unfold readout
  rw [final_read D _ _ _ h,final_read D _ _ _ g,keep_total perm]

theorem universal_book {xs : List Nat} (r m n : Nat) (ok : IsSolution r xs)
    (h : xs.sum<space D m) (ys : List Nat) (perm : xs.Perm ys) :
    IsSolution r ys ∧ readout D m n ys=putAt D xs.sum n ∧
    (Enclosed D n [] (source D m ys) ys.length ↔ xs.sum<space D n) ∧
    (Accurate D n [] (source D m ys) ys.length ↔ xs.sum<space D n) ∧
    (Certified D r m n ys ↔ xs.sum<space D n) := by
  have g : ys.sum<space D m := by rw [←keep_total perm];exact h
  have a := solution_of_permutation perm ok
  have b := terminal_room D m n ys g
  rw [keep_total perm]
  exact ⟨a,final_read D _ _ _ g,(replay_law D _ _ _ _).trans b,b,
    physical_solution D r m n ys a g⟩

end
end PowerRegisters

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PowerRegisters
open WordRecoveryBasis ExactProduct Crystal.Erdos939
noncomputable section

private theorem branchYes {p : Prop} [d : Decidable p] {A : Type} (x y : A) (ok : p) :
    (if p then x else y)=x := by
  cases d with
  | isTrue => rfl
  | isFalse h => exact (h ok).elim

private theorem branchNo {p : Prop} [d : Decidable p] {A : Type} (x y : A) (bad : ¬p) :
    (if p then x else y)=y := by
  cases d with
  | isTrue h => exact (bad h).elim
  | isFalse => rfl

def machine : Counter UInt64 where
  base := 18446744073709551616
  large := by decide
  unit := UInt64.toNat
  put := UInt64.ofNat
  plus := (· + ·)
  less := fun x y a b=> if x<y then a else b
  minus := (· - ·)
  unique := UInt64.toNat_inj.mp
  bound := word_bound
  load := fun _=>rfl
  add := UInt64.toNat_add
  sub := UInt64.toNat_sub
  selectLt := fun _ _ _ _ h=>branchYes _ _ h
  selectGe := fun _ _ _ _ h=>branchNo _ _ (Nat.not_lt_of_ge h)

def drum (b : Nat) (ok : 2<b) : Counter (Fin b) :=
  let make := fun x : Nat => (⟨x%b,modBound (Nat.lt_trans (by decide : 0<2) ok) x⟩ : Fin b)
  { base := b
    large := ok
    unit := Fin.val
    put := make
    plus := fun i j=>make (i.val+j.val)
    less := fun i j x y=>if i.val<j.val then x else y
    minus := fun i j=>make (b-j.val+i.val)
    unique := Fin.ext
    bound := fun x=>x.isLt
    load := fun _=>rfl
    add := fun _ _=>rfl
    sub := fun _ _=>rfl
    selectLt := fun _ _ _ _ h=>branchYes _ _ h
    selectGe := fun _ _ _ _ h=>branchNo _ _ (Nat.not_lt_of_ge h) }

theorem unlimited_bases (b : Nat) (valid : 2<b) (n : Nat) (xs : List (Fin b))
    (u : Nat→List (Fin b)) (t : Nat) :
    Enclosed (drum b valid) n xs u t ↔ Accurate (drum b valid) n xs u t :=
  replay_law _ _ _ _ _

theorem single_control :
    payload (drum 10 (by decide)) ⟨7,by decide⟩ ⟨9,by decide⟩ ⟨1,by decide⟩=⟨7,by decide⟩ ∧
    overflow (drum 10 (by decide)) ⟨7,by decide⟩ ⟨9,by decide⟩ ⟨1,by decide⟩=⟨1,by decide⟩ :=
  ⟨rfl,rfl⟩

def spill64 (x y : UInt64) : UInt64 := if x+y<x then 1 else 0
def payload64 (x y c : UInt64) : UInt64 := x+y+c
def overflow64 (x y c : UInt64) : UInt64 := spill64 x y + spill64 (x+y) c
def reverse64 (v x c : UInt64) : UInt64 := v-c-x

theorem word_operations :
    spill machine=spill64 ∧ payload machine=payload64 ∧
    overflow machine=overflow64 ∧ inverse machine=reverse64 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem true_word (x y c : UInt64) :
    width*(overflow64 x y c).toNat+(payload64 x y c).toNat=x.toNat+y.toNat+c.toNat ∧
    (overflow64 x y c).toNat≤2 ∧
    (c.toNat≤1 → (overflow64 x y c).toNat≤1) ∧
    reverse64 (payload64 x y c) x c=y :=
  ⟨cell_total machine _ _ _,(surcharge machine _ _ _).2,
     small_surcharge machine _ _ _,undo machine _ _ _⟩

theorem cell_certificate (x y c k v : UInt64) :
    width*k.toNat+v.toNat=x.toNat+y.toNat+c.toNat ↔
      k=overflow64 x y c ∧ v=payload64 x y c := by
  constructor
  · intro law
    exact pair_inj _ _ _ _ (law.trans (true_word x y c).1.symm)
  rintro ⟨rfl,rfl⟩
  exact (true_word x y c).1

theorem hidden_overflow (x : UInt64) :
    payload64 x 18446744073709551615 1=x ∧ overflow64 x 18446744073709551615 1=1 := by
  have law : width*(1:UInt64).toNat+x.toNat=
      x.toNat+(18446744073709551615:UInt64).toNat+(1:UInt64).toNat := by
    change width*1+x.toNat=x.toNat+18446744073709551615+1
    rw [Nat.mul_one,Nat.add_assoc,Nat.add_comm]
  have eq := (cell_certificate _ _ _ _ _).mp law
  exact ⟨eq.2.symm,eq.1.symm⟩

theorem maximum_pulse :
    overflow64 18446744073709551615 18446744073709551615 18446744073709551615=2 ∧
    overflow64 0 18446744073709551615 1=1 ∧ spill64 0 18446744073709551615=0 :=
  ⟨rfl,rfl,rfl⟩

end
end PowerRegisters

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PowerRegisters
open WordRecoveryBasis ExactProduct Crystal.Erdos939
noncomputable section

variable {W : Type} (D : Counter W)

def WidthFor (k total : Nat) := space D k≤total ∧ total<space D (k+1)

theorem minimum_width (k total : Nat) (fit : WidthFor D k total) (n : Nat) :
    total<space D n ↔ k+1≤n := by
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro low
    exact Nat.not_le_of_lt h (Nat.le_trans (space_comparison _ _ _ low) fit.1)
  exact fun h => Nat.lt_of_lt_of_le fit.2 (space_comparison _ _ _ h)

def Admits (r m n : Nat) (xs : List Nat) : Prop :=
  ∀ ys : List Nat, xs.Perm ys → Certified D r m n ys

theorem optimal_on_permutations {xs : List Nat} (r m k n : Nat)
    (solution : IsSolution r xs) (wire : xs.sum<space D m) (exactWidth : WidthFor D k xs.sum) :
    Admits D r m n xs ↔ k+1≤n := by
  have law := minimum_width D _ _ exactWidth n
  constructor
  · intro h
    exact law.mp ((physical_solution D _ _ _ xs solution wire).mp (h xs (.refl _)))
  intro h ys perm
  exact (universal_book D _ m n solution wire ys perm).2.2.2.2.mpr (law.mpr h)

theorem all_orders {xs : List Nat} (r m k n : Nat)
    (solution : IsSolution r xs) (wire : xs.sum<space D m) (exactWidth : WidthFor D k xs.sum)
    (ys : List Nat) (perm : xs.Perm ys) :
    IsSolution r ys ∧
    readout D m n ys=putAt D xs.sum n ∧
    (Enclosed D n [] (source D m ys) ys.length ↔ k+1≤n) ∧
    (Accurate D n [] (source D m ys) ys.length ↔ k+1≤n) ∧
    (Certified D r m n ys ↔ k+1≤n) ∧
    (shipped D n [] (source D m ys) ys.length=0 ↔ k+1≤n) := by
  obtain ⟨a,b,c,d,e⟩ := universal_book D _ m n solution wire ys perm
  have eq := minimum_width D _ _ exactWidth n
  exact ⟨a,b,c.trans eq,d.trans eq,e.trans eq,(lossless D _ _ _ _).trans (d.trans eq)⟩

theorem midstep {xs : List Nat} (m k n : Nat) (wire : xs.sum<space D m)
    (exactWidth : WidthFor D k xs.sum) (ok : k+1≤n)
    (ys : List Nat) (order : xs.Perm ys) (t : Nat) (before : t≤ys.length) :
    level D (clock D n [] (source D m ys) t)=sumTo D (source D m ys) t ∧
    sumTo D (source D m ys) t≤xs.sum ∧
    shipped D n [] (source D m ys) t=0 := by
  have room := (minimum_width D _ _ exactWidth n).mpr ok
  have yy := keep_total order
  rw [yy] at wire room
  have all := (terminal_room D m n ys wire).mpr room
  have now := all t before
  have le := chronological D [] (source D m ys) before
  rw [ideal_line,ideal_line,light_wire D _ _ wire,level,Nat.zero_add,Nat.zero_add] at le
  rw [level,Nat.zero_add] at now
  rw [yy]
  exact ⟨now,le,(lossless D _ _ _ _).mpr (fun i h=>all i (Nat.le_trans h before))⟩

end
end PowerRegisters

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PowerRegisters
open WordRecoveryBasis ExactProduct Crystal.Erdos939
noncomputable section

/-- The arithmetic of the original two representations. -/
def seven := values 7 terms7
def eight := values 8 terms8
def amount7 := (211^7+210^7)^7
def amount8 := (43^8+42^8)^8

theorem sum_seven : seven.sum=amount7 := by decide +kernel
theorem sum_eight : eight.sum=amount8 := by decide +kernel

theorem true_bits :
    2^385≤amount7 ∧ amount7<2^386 ∧ 2^354≤amount8 ∧ amount8<2^355 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem size_seven : WidthFor machine 6 seven.sum := by
  rw [sum_seven]
  exact ⟨by decide +kernel,by decide +kernel⟩

theorem size_eight : WidthFor machine 5 eight.sum := by
  rw [sum_eight]
  exact ⟨by decide +kernel,by decide +kernel⟩

theorem wire_seven : seven.sum<space machine 7 := size_seven.2

theorem wire_eight : eight.sum<space machine 7 :=
  Nat.lt_of_lt_of_le size_eight.2 (space_comparison _ _ _ (by decide))

theorem stored_seven (n : Nat) (ys : List Nat) (order : seven.Perm ys) :
    IsSolution 7 ys ∧
    readout machine 7 n ys=putAt machine amount7 n ∧
    (Enclosed machine n [] (source machine 7 ys) ys.length ↔ 7≤n) ∧
    (Accurate machine n [] (source machine 7 ys) ys.length ↔ 7≤n) ∧
    (Certified machine 7 7 n ys ↔ 7≤n) ∧
    (shipped machine n [] (source machine 7 ys) ys.length=0 ↔ 7≤n) := by
  rw [←sum_seven]
  exact all_orders machine 7 7 6 n solution_seven wire_seven size_seven ys order

theorem stored_eight (n : Nat) (ys : List Nat) (order : eight.Perm ys) :
    IsSolution 8 ys ∧
    readout machine 7 n ys=putAt machine amount8 n ∧
    (Enclosed machine n [] (source machine 7 ys) ys.length ↔ 6≤n) ∧
    (Accurate machine n [] (source machine 7 ys) ys.length ↔ 6≤n) ∧
    (Certified machine 8 7 n ys ↔ 6≤n) ∧
    (shipped machine n [] (source machine 7 ys) ys.length=0 ↔ 6≤n) := by
  rw [←sum_eight]
  exact all_orders machine 8 7 5 n solution_eight wire_eight size_eight ys order

theorem machine_minima (n : Nat) :
    (Admits machine 7 7 n seven ↔ 7≤n) ∧
    (Admits machine 8 7 n eight ↔ 6≤n) :=
  ⟨optimal_on_permutations machine 7 7 6 n solution_seven wire_seven size_seven,
   optimal_on_permutations machine 8 7 5 n solution_eight wire_eight size_eight⟩

theorem fails_one_short :
    (∀ ys : List Nat, seven.Perm ys → ¬Certified machine 7 7 6 ys) ∧
    (∀ ys : List Nat, eight.Perm ys → ¬Certified machine 8 7 5 ys) :=
  ⟨fun ys p h=>(by decide : ¬7≤6) ((stored_seven 6 ys p).2.2.2.2.1.mp h),
   fun ys p h=>(by decide : ¬6≤5) ((stored_eight 5 ys p).2.2.2.2.1.mp h)⟩

end
end PowerRegisters

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PowerRegisters
open WordRecoveryBasis ExactProduct Crystal.Erdos939
noncomputable section

variable {W : Type} (D : Counter W)

theorem measured_solution (r m n : Nat) (xs : List Nat)
    (ok : IsSolution r xs) (a : xs.sum<space D m) (b : xs.sum<space D n)
    (ys : List Nat) (order : xs.Perm ys) :
    IsSolution r (recovered D m n [] ys) ∧
    recovered D m n [] ys=ys ∧
    level D (readout D m n ys)=xs.sum ∧ Full r (level D (readout D m n ys)) := by
  obtain ⟨_,_,_,_,claim⟩ := universal_book D _ m n ok a ys order
  obtain ⟨solution,exactOrder,exactValue,full⟩ := claim.mpr b
  rw [exactOrder,←keep_total order] at exactValue
  exact ⟨solution,exactOrder,exactValue,full⟩

theorem measured_seven (ys : List Nat) (order : seven.Perm ys) :
    IsSolution 7 (recovered machine 7 7 [] ys) ∧
    recovered machine 7 7 [] ys=ys ∧
    level machine (readout machine 7 7 ys)=amount7 ∧
    Full 7 (level machine (readout machine 7 7 ys)) := by
  rw [←sum_seven]
  exact measured_solution machine 7 7 7 seven solution_seven wire_seven wire_seven ys order

theorem measured_eight (ys : List Nat) (order : eight.Perm ys) :
    IsSolution 8 (recovered machine 7 6 [] ys) ∧
    recovered machine 7 6 [] ys=ys ∧
    level machine (readout machine 7 6 ys)=amount8 ∧
    Full 8 (level machine (readout machine 7 6 ys)) := by
  rw [←sum_eight]
  exact measured_solution machine 8 7 6 eight solution_eight wire_eight size_eight.2 ys order

theorem along_seven (ys : List Nat) (order : seven.Perm ys) (t : Nat) (before : t≤ys.length) :
    level machine (clock machine 7 [] (source machine 7 ys) t)=sumTo machine (source machine 7 ys) t ∧
    sumTo machine (source machine 7 ys) t≤amount7 ∧
    shipped machine 7 [] (source machine 7 ys) t=0 := by
  rw [←sum_seven]
  exact midstep machine 7 6 7 wire_seven size_seven (Nat.le_refl _) ys order t before

theorem along_eight (ys : List Nat) (order : eight.Perm ys) (t : Nat) (before : t≤ys.length) :
    level machine (clock machine 6 [] (source machine 7 ys) t)=sumTo machine (source machine 7 ys) t ∧
    sumTo machine (source machine 7 ys) t≤amount8 ∧
    shipped machine 6 [] (source machine 7 ys) t=0 := by
  rw [←sum_eight]
  exact midstep machine 7 5 6 wire_eight size_eight (Nat.le_refl _) ys order t before

theorem original_seven : ∃ xs, IsSolution 7 xs :=
  ⟨recovered machine 7 7 [] seven,(measured_seven seven (.refl _)).1⟩

theorem original_eight : ∃ xs, IsSolution 8 xs :=
  ⟨recovered machine 7 6 [] eight,(measured_eight eight (.refl _)).1⟩

end
end PowerRegisters

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PowerRegisters
open WordRecoveryBasis ExactProduct Crystal.Erdos939
noncomputable section

variable {W : Type} (D : Counter W)

def schedule {W : Type} : List (List W) → Nat → List W
  | [],_ => []
  | x::xs,t => match t with
    | 0 => x
    | j+1 => schedule xs j

def deposits (lots : List (List W)) := (lots.map (level D)).sum

def endpoint (n : Nat) (init : List W) (lots : List (List W)) :=
  clock D n init (schedule lots) lots.length

theorem deposit_step (lot : List W) (lots : List (List W)) (t : Nat) :
    sumTo D (schedule (lot::lots)) (t+1) =
      level D lot+sumTo D (schedule lots) t := by
  induction t with
  | zero =>
    change 0+level D lot=level D lot+0
    rw [Nat.zero_add,Nat.add_zero]
  | succ k ih => rw [sumTo,ih,sumTo,Nat.add_assoc];rfl

theorem deposit_total (lots : List (List W)) :
    sumTo D (schedule lots) lots.length=deposits D lots := by
  unfold deposits
  induction lots with
  | nil => rfl
  | cons lot lots ih => rw [List.length_cons,deposit_step,ih,List.map_cons,List.sum_cons]

theorem same_deposits {first second : List (List W)} (p : first.Perm second) :
    deposits D first=deposits D second := by
  unfold deposits
  apply keep_total
  induction p with
  | nil => exact .nil
  | cons x _ ih => exact .cons _ ih
  | swap x y rest => exact .swap _ _ _
  | trans _ _ left right => exact left.trans right

theorem endpoint_digits (n : Nat) (init : List W) (lots : List (List W)) :
    endpoint D n init lots=putAt D (level D init+deposits D lots) n := by
  unfold endpoint
  apply same_level D ((fixed_size D _ _ _ _).trans (put_size _ _ _).symm)
  rw [←(time_result D n init (schedule lots) lots.length).2,
     ideal_line,deposit_total,(put_read D _ _).2]

theorem endpoint_same {first second : List (List W)} (p : first.Perm second)
    (n : Nat) (init : List W) :
    endpoint D n init first=endpoint D n init second := by
  rw [endpoint_digits,endpoint_digits,same_deposits D p]

theorem endpoint_need (n : Nat) (init : List W) (lots : List (List W)) :
    Accurate D n init (schedule lots) lots.length ↔ level D init+deposits D lots<space D n := by
  apply (replay_law D _ _ _ _).symm.trans
  apply (end_controls_all D _ _ _ _).trans
  rw [deposit_total]

theorem endpoint_truth (n : Nat) (init : List W) (lots : List (List W)) :
    level D (endpoint D n init lots)=level D init+deposits D lots ↔
      Accurate D n init (schedule lots) lots.length := by
  apply Iff.trans _ (endpoint_need D n init lots).symm
  rw [endpoint_digits]
  exact representable _ _ _

theorem order_invariant (n : Nat) (init : List W) (xs : List (List W)) :
    (∀ ys : List (List W), xs.Perm ys → Accurate D n init (schedule ys) ys.length) ↔
      level D (endpoint D n init xs)=level D init+deposits D xs := by
  apply Iff.trans _ (endpoint_truth D _ _ _).symm
  constructor
  · intro h; exact h xs (.refl _)
  intro h ys p
  apply (endpoint_need D _ _ _).mpr
  rw [← same_deposits D p]
  exact (endpoint_need D _ _ _).mp h

end
end PowerRegisters

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PowerRegisters
open WordRecoveryBasis ExactProduct Crystal.Erdos939
noncomputable section

variable {W : Type} (D : Counter W)

theorem low_period (n a : Nat) : putAt D (a+space D n) n=putAt D a n := by
  apply same_level D ((put_size D _ _).trans (put_size D _ _).symm)
  rw [←(put_read D _ _).2,←(put_read D _ _).2,period _ _ (space_pos D n)]

theorem full_at_boundary (n : Nat) :
    level D (putAt D (space D n-1) n)=space D n-1 ∧ level D (putAt D (space D n) n)=0 := by
  have pos := space_pos D n
  have eq : space D n-1+1=space D n := putBack pos
  refine ⟨(representable _ _ _).mpr (Nat.le_of_eq eq),?_⟩
  have same := low_period D n 0
  rw [Nat.zero_add] at same
  rw [same]
  exact (representable D _ _).mpr pos

theorem full_cannot_hide (n : Nat) (init : List W) (lots : List (List W))
    (h : level D init+deposits D lots=space D n) :
    level D (endpoint D n init lots)=0 ∧
    shipped D n init (schedule lots) lots.length=1 := by
  have eq := (time_result D n init (schedule lots) lots.length).1
  rw [ideal_line,deposit_total,h] at eq
  have one := recover (space D n) _ 1 0 (space_pos D n) (space_pos D n)
    (by rw [Nat.mul_one,Nat.add_zero])
  rw [endpoint_digits,h]
  exact ⟨(full_at_boundary D n).2,eq.symm.trans one.1⟩

theorem observation_independent_of_initial (m n : Nat) (left right : List W) (xs : List Nat) :
    recovered D m n left xs=recovered D m n right xs := by
  rw [wire_history,wire_history]

theorem final_parts (m n : Nat) (xs : List Nat) (safe : ∀ a∈xs, a<space D m) :
    xs.sum/space D n = shipped D n [] (source D m xs) xs.length ∧
    xs.sum%space D n = level D (readout D m n xs) := by
  have law := time_result D n [] (source D m xs) xs.length
  rw [ideal_line,through_wire D _ _ safe,level,Nat.zero_add] at law
  exact law

theorem report_agrees_but_sum_lost :
    recovered machine 1 1 [] [18446744073709551615,1]=[18446744073709551615,1] ∧
    level machine (readout machine 1 1 [18446744073709551615,1])=0 ∧
    shipped machine 1 [] (source machine 1 [18446744073709551615,1]) 2=1 :=
  by
    have once : ∀ a∈[18446744073709551615,1], a<space machine 1 := by
      intro a h
      cases h with
      | head => decide
      | tail _ h =>
        cases h with
        | head => decide
        | tail _ h => cases h
    obtain ⟨q,r⟩ := final_parts machine 1 1 _ once
    refine ⟨(faithful _ _ _ _ _).mpr (fun a h=>⟨once a h,once a h⟩),r.symm.trans ?_,q.symm.trans ?_⟩
    · decide +kernel
    · decide +kernel

theorem report_loses_whole_unit :
    recovered machine 2 1 [] [18446744073709551616]=recovered machine 2 1 [] [0] ∧
    readout machine 2 1 [18446744073709551616]=readout machine 2 1 [0] ∧
    shipped machine 1 [] (source machine 2 [18446744073709551616]) 1=1 ∧
    shipped machine 1 [] (source machine 2 [0]) 1=0 :=
  by
    have m : ∀ a∈[18446744073709551616], a<space machine 2 := by
      intro a h
      cases h with
      | head => decide
      | tail _ h => cases h
    have z : ∀ a∈[0], a<space machine 2 := by
      intro a h
      cases h with
      | head => decide
      | tail _ h => cases h
    obtain ⟨q,r⟩ := final_parts machine 2 1 _ m
    obtain ⟨q0,r0⟩ := final_parts machine 2 1 _ z
    refine ⟨?_,?_,q.symm.trans ?_,q0.symm.trans ?_⟩
    · rw [wire_history,wire_history]
      decide +kernel
    · apply same_level machine ((fixed_size machine 1 [] _ _).trans
        (fixed_size machine 1 [] _ _).symm)
      exact r.symm.trans ((by decide +kernel : [18446744073709551616].sum%space machine 1=
        [0].sum%space machine 1).trans r0)
    · decide +kernel
    · decide +kernel

theorem exchanged :
    readout machine 1 1 [23,29]=readout machine 1 1 [29,23] ∧
    recovered machine 1 1 [] [23,29]≠recovered machine 1 1 [] [29,23] := by
  refine ⟨same_record machine (.swap _ _ _) 1 1 (by decide +kernel),?_⟩
  rw [wire_history,wire_history]
  decide +kernel

theorem excess_at_start :
    level machine (clock machine 1 [23,29] (fun _=>[]) 0)=23 ∧
    shipped machine 1 [23,29] (fun _=>[]) 0=29 ∧
    level machine (line machine [23,29] (fun _=>[]) 0)=width*29+23 :=
  ⟨rfl,rfl,rfl⟩

end
end PowerRegisters

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PowerRegisters
open WordRecoveryBasis ExactProduct Crystal.Erdos939
noncomputable section

variable {W : Type} (D : Counter W)

def Feeds (m : Nat) (xs : List Nat) : Prop := ∀ x∈xs, x<space D m

theorem sufficient (n : Nat) (xs : List Nat) (h : xs.sum<space D n) : Feeds D n xs :=
  fun _ mem=>Nat.lt_of_le_of_lt (member_budget mem) h

theorem counted_value (m n : Nat) (xs : List Nat) (safe : Feeds D m xs) :
    level D (readout D m n xs)=xs.sum ↔ xs.sum<space D n := by
  constructor
  · intro equality
    have low := level_limit D (clock D n [] (source D m xs) xs.length)
    rw [fixed_size] at low
    exact equality ▸ (show level D (readout D m n xs)<space D n from low)
  intro room
  exact (final_parts D m n xs safe).2.symm.trans (modSmall room)

theorem both_widths (r m n : Nat) (xs : List Nat) (ok : IsSolution r xs) :
    Certified D r m n xs ↔ Feeds D m xs ∧ xs.sum<space D n := by
  constructor
  · rintro ⟨_,eq,total,_⟩
    have safe : Feeds D m xs := fun x h=>((faithful D _ _ _ _).mp eq x h).1
    rw [eq] at total
    exact ⟨safe,(counted_value D _ _ _ safe).mp total⟩
  rintro ⟨safe,room⟩
  have observed : recovered D m n [] xs=xs :=
    (faithful D m n [] xs).mpr (fun x mem=>⟨safe _ mem,sufficient D _ _ room x mem⟩)
  have receipt := (counted_value D _ _ _ safe).mpr room
  rw [Certified,observed,receipt]
  exact ⟨ok,rfl,rfl,ok.2.2.2.1⟩

theorem independent_widths {r k : Nat} {xs : List Nat} (ok : IsSolution r xs)
    (bound : WidthFor D k xs.sum) (hit : ∃ a∈xs, space D k≤a) (m n : Nat) :
    Certified D r m n xs ↔ k+1≤m ∧ k+1≤n := by
  apply (both_widths D r m n xs ok).trans
  constructor
  · rintro ⟨fits,room⟩
    obtain ⟨a,ma,size⟩ := hit
    have least : k<m := by
      apply Nat.lt_of_not_ge
      intro contradiction
      exact Nat.not_le_of_lt (fits a ma) (Nat.le_trans (space_comparison _ _ _ contradiction) size)
    exact ⟨least,(minimum_width D _ _ bound _).mp room⟩
  rintro ⟨mFit,nFit⟩
  exact ⟨sufficient D m xs ((minimum_width D _ _ bound m).mpr mFit),
    (minimum_width D _ _ bound n).mpr nFit⟩

theorem arbitrary_order {r k : Nat} {xs : List Nat} (ok : IsSolution r xs)
    (bound : WidthFor D k xs.sum) (hit : ∃ a∈xs, space D k≤a)
    (m n : Nat) (ys : List Nat) (order : xs.Perm ys) :
    Certified D r m n ys ↔ k+1≤m ∧ k+1≤n := by
  obtain ⟨a,ma,size⟩ := hit
  apply independent_widths D (k:=k) (solution_of_permutation order ok)
  · rw [←keep_total order]
    exact bound
  exact ⟨a,member_transport order ma,size⟩

theorem high_term_seven : ∃ a∈seven, space machine 6≤a :=
  ⟨70*(211^4*210^3)^7,.tail _ (.tail _ (.head _)),by decide +kernel⟩

theorem high_term_eight : ∃ a∈eight, space machine 5≤a :=
  ⟨(1:Nat)*(43^8-42^8)^8,.head _,by decide +kernel⟩

theorem seven_ports (m n : Nat) (ys : List Nat) (order : seven.Perm ys) :
    Certified machine 7 m n ys ↔ 7≤m ∧ 7≤n :=
  arbitrary_order machine solution_seven size_seven high_term_seven m n ys order

theorem eight_ports (m n : Nat) (ys : List Nat) (order : eight.Perm ys) :
    Certified machine 8 m n ys ↔ 6≤m ∧ 6≤n :=
  arbitrary_order machine solution_eight size_eight high_term_eight m n ys order

end
end PowerRegisters

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PowerRegisters
open WordRecoveryBasis ExactProduct Crystal.Erdos939
noncomputable section

variable {W : Type} (D : Counter W)

/-- The retained cells and the outgoing quantity account for all incoming units. -/
theorem register_balance (n : Nat) (start : List W) (u : Nat→List W) (t : Nat) :
    (clock D n start u t).length=n ∧
    level D (line D start u t)=level D start+sumTo D u t ∧
    space D n*shipped D n start u t+level D (clock D n start u t)=level D (line D start u t) ∧
    (Enclosed D n start u t ↔ Accurate D n start u t) ∧
    (shipped D n start u t=0 ↔ Accurate D n start u t) ∧
    (∀ i, i<t → observation D n (clock D n start u) i=level D (u i)%space D n) :=
  ⟨fixed_size _ _ _ _ _,ideal_line _ _ _ _,accounted _ _ _ _ _,
    replay_law _ _ _ _ _,lossless _ _ _ _ _,fun i _=>signal_item _ _ _ _ i⟩

theorem machine_balance (n : Nat) (start : List UInt64) (u : Nat→List UInt64) (t : Nat) :
    space machine n * shipped machine n start u t+level machine (clock machine n start u t)
      =level machine start + sumTo machine u t ∧
    (level machine start + sumTo machine u t < space machine n ↔
      Accurate machine n start u t) ∧
    (Accurate machine n start u t → ∀ i, i<t →
      observation machine n (clock machine n start u) i=level machine (u i)) :=
  ⟨(accounted _ _ _ _ _).trans (ideal_line _ _ _ _),
   (end_controls_all _ _ _ _ _).symm.trans (replay_law _ _ _ _ _),
   fun a i hi=>recorded _ _ _ _ _ a i hi⟩

theorem representations (m n : Nat) :
    (∀ ys : List Nat, seven.Perm ys → (Certified machine 7 m n ys ↔ 7≤m ∧ 7≤n)) ∧
    (∀ ys : List Nat, eight.Perm ys → (Certified machine 8 m n ys ↔ 6≤m ∧ 6≤n)) ∧
    (∃ xs, IsSolution 7 xs) ∧ (∃ xs, IsSolution 8 xs) :=
  ⟨seven_ports _ _,eight_ports _ _,original_seven,original_eight⟩

theorem minimal_records (ys zs : List Nat) (a : seven.Perm ys) (b : eight.Perm zs) :
    IsSolution 7 (history machine 7 (clock machine 7 [] (source machine 7 ys)) ys.length) ∧
    IsSolution 8 (history machine 6 (clock machine 6 [] (source machine 6 zs)) zs.length) ∧
    level machine (readout machine 7 7 ys)=(211^7+210^7)^7 ∧
    level machine (readout machine 6 6 zs)=(43^8+42^8)^8 ∧
    readout machine 7 7 ys=putAt machine amount7 7 ∧
    readout machine 6 6 zs=putAt machine amount8 6 := by
  have u := measured_seven ys a
  have v := measured_solution machine 8 6 6 eight solution_eight size_eight.2 size_eight.2 zs b
  have size : zs.sum<space machine 6 := by rw [←keep_total b];exact size_eight.2
  have eq := final_read machine 6 6 zs size
  rw [←keep_total b,sum_eight] at eq
  exact ⟨u.1,v.1,u.2.2.1,v.2.2.1.trans sum_eight,(stored_seven 7 ys a).2.1,eq⟩

end
end PowerRegisters
