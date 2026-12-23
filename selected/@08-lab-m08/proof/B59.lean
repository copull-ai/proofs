/- Copyright (c) 2026 Natsuki Yamaguchi. Licensed under CC BY-NC 4.0 (https://creativecommons.org/licenses/by-nc/4.0/). No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. -/
set_option genInjectivity false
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

end
end PowerRegisters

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

namespace PowerRegisters
open WordRecoveryBasis ExactProduct Crystal.Erdos939
noncomputable section

variable {W : Type} (D : Counter W)

/-- The retained high pulse is written once at the top. -/
def capstone {W : Type} : List W → W → List W
  | [],c => [c]
  | x::xs,c => x::capstone xs c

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

namespace PowerRegisters
open WordRecoveryBasis ExactProduct Crystal.Erdos939
noncomputable section

theorem keep_total {xs ys : List Nat} (p : xs.Perm ys) :
    xs.sum=ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap a b xs =>
    rw [List.sum_cons,List.sum_cons,List.sum_cons,List.sum_cons,Nat.add_left_comm]
  | trans _ _ left right => exact left.trans right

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

end
end PowerRegisters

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

def spill64 (x y : UInt64) : UInt64 := if x+y<x then 1 else 0
def payload64 (x y c : UInt64) : UInt64 := x+y+c
def overflow64 (x y c : UInt64) : UInt64 := spill64 x y + spill64 (x+y) c
def reverse64 (v x c : UInt64) : UInt64 := v-c-x

theorem true_word (x y c : UInt64) :
    width*(overflow64 x y c).toNat+(payload64 x y c).toNat=x.toNat+y.toNat+c.toNat ∧
    (overflow64 x y c).toNat≤2 ∧
    (c.toNat≤1 → (overflow64 x y c).toNat≤1) ∧
    reverse64 (payload64 x y c) x c=y :=
  ⟨cell_total machine _ _ _,(surcharge machine _ _ _).2,
     small_surcharge machine _ _ _,undo machine _ _ _⟩

end
end PowerRegisters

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

end
end PowerRegisters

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

namespace BitRegister
open WordRecoveryBasis ExactProduct Crystal.Erdos939 PowerRegisters
noncomputable section

/-- A low-end observation of an unbounded nonnegative quantity. -/
def low (k x : Nat) : Nat := x % 2^k

theorem dyadic_positive (k : Nat) : 0<2^k := by
  induction k with
  | zero => exact Nat.succ_pos 0
  | succ k h =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos h (by decide)

theorem subscale {j k : Nat} (h : j≤k) : 2^j∣2^k := by
  induction h with
  | refl => exact ⟨1,(Nat.mul_one _).symm⟩
  | step _ ih =>
    obtain ⟨n,e⟩ := ih
    refine ⟨n*2,?_⟩
    rw [Nat.pow_succ,e,natMulAssoc]

theorem subwindow {m q : Nat} (pm : 0<m) (pq : 0<q) (factor : q∣m) (x : Nat) :
    x%m%q=x%q := by
  obtain ⟨d,r⟩ := rebuild pm x
  obtain ⟨a,e⟩ := factor
  have t : d*m=d*a*q := by
    rw [e,Nat.mul_comm q a,natMulAssoc]
  calc
    x%m%q = (x%m+d*a*q)%q := (periods _ _ _ pq).symm
    _ = x%q := by rw [←t,r]

theorem refine_low {j k : Nat} (h : j≤k) (x : Nat) : low j (low k x) = low j x :=
  subwindow (dyadic_positive _) (dyadic_positive _) (subscale h) x

theorem shadows {j k x y : Nat} (le : j≤k) (eq : low k x=low k y) :
    low j x=low j y := by
  rw [←refine_low le x,eq,refine_low le]

theorem low_translation (k a x y : Nat) (eq : low k x=low k y) :
    low k (a+x)=low k (a+y) := by
  have p := dyadic_positive k
  exact (addReduceR a x _ p).symm.trans ((congrArg (fun z=>low k (a+z)) eq).trans
    (addReduceR a y _ p))

theorem offset_clear (k c x : Nat) :
    low k ((2^k-low k c)+(c+x))=low k x := by
  have p := dyadic_positive k
  have eq := putBack (Nat.le_of_lt (modBound p c))
  rw [←Nat.add_assoc]
  have first : low k (2^k-low k c+c)=low k (2^k) := by
    exact (addReduceR _ c _ p).symm.trans (congrArg (low k) eq)
  have h := low_translation k x _ _ first
  rw [Nat.add_comm x (2^k-low k c+c),Nat.add_comm x (2^k)] at h
  exact h.trans (by rw [Nat.add_comm]; exact period _ _ p)

theorem same_offset (k c x y : Nat) : low k (c+x)=low k (c+y) ↔ low k x=low k y := by
  constructor
  · intro h
    exact (offset_clear k c x).symm.trans
      ((low_translation k _ _ _ h).trans (offset_clear k c y))
  exact low_translation k c _ _

theorem low_zero (k : Nat) : low k 0=0 := modSmall (dyadic_positive k)

theorem hidden_add (k a b : Nat) (hb : low k b=0) : low k (a+b)=low k a := by
  have t := low_translation k a b 0 (hb.trans (low_zero k).symm)
  rw [Nat.add_zero] at t
  exact t

theorem low_sum (k a b : Nat) :
    low k (low k a+low k b)=low k (a+b) :=
  (addReduce a _ _ (dyadic_positive k)).trans (addReduceR _ _ _ (dyadic_positive k))

end
end BitRegister

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace BitRegister
open WordRecoveryBasis ExactProduct Crystal.Erdos939 PowerRegisters
noncomputable section

/-- Each selection records two independent switches and their total contribution.
An ordinary single switch leaves the second field false. -/
structure Entry where
  left : Bool
  right : Bool
  charge : Nat

structure Stage where
  bits : Nat
  choices : List Entry

abbrev Plan := List Stage
abbrev Record := List Entry

def Allowed : Plan → Record → Prop
  | [],xs => xs=[]
  | s::ss,xs => match xs with
    | [] => False
    | y::ys => y∈s.choices ∧ Allowed ss ys

def payment (r : Record) := (r.map Entry.charge).sum
def stamp (bits start : Nat) (r : Record) := low bits (start+payment r)

theorem charge_step (e : Entry) (r : Record) : payment (e::r)=e.charge+payment r := by
  unfold payment
  rw [List.map_cons,List.sum_cons]

theorem record_length (d : Plan) (r : Record) (h : Allowed d r) : r.length=d.length := by
  induction d generalizing r with
  | nil => rw [show r=[] from h]; rfl
  | cons s ss ih =>
    cases r with
    | nil => exact False.elim h
    | cons e es =>
      have t : e∈s.choices ∧ Allowed ss es := h
      rw [List.length_cons,List.length_cons,ih es t.2]

theorem checked_and (a b : Bool) (h : (a && b)=true) : a=true ∧ b=true := by
  cases a with
  | false => cases h
  | true => exact ⟨rfl,h⟩

def everyEntry (test : Entry → Bool) : Record → Bool
  | [] => true
  | e::es => test e && everyEntry test es

theorem entry_checked {test : Entry → Bool} {items : Record}
    (h : everyEntry test items=true) {e : Entry} (inside : e∈items) : test e=true := by
  induction items with
  | nil => cases inside
  | cons x xs ih =>
    rw [everyEntry] at h
    have both := checked_and _ _ h
    cases inside with
    | head => exact both.1
    | tail _ rest => exact ih both.2 rest

def separate (b : Nat) : Record → Bool
  | [] => true
  | e::es =>
    everyEntry (fun y=>decide (low b e.charge ≠ low b y.charge)) es && separate b es

theorem no_tie {b : Nat} {xs : Record} (checked : separate b xs=true)
    {e f : Entry} (he : e∈xs) (hf : f∈xs) (eq : low b e.charge=low b f.charge) : e=f := by
  induction xs with
  | nil => cases he
  | cons x xs ih =>
    rw [separate] at checked
    have both := checked_and _ _ checked
    cases he with
    | head =>
      cases hf with
      | head => rfl
      | tail _ h => exact False.elim ((of_decide_eq_true (entry_checked both.1 h)) eq)
    | tail _ h =>
      cases hf with
      | head => exact False.elim ((of_decide_eq_true (entry_checked both.1 h)) eq.symm)
      | tail _ t => exact ih both.2 h t

def invisible (b : Nat) : Plan → Bool
  | [] => true
  | s::ss => everyEntry (fun e=>decide (low b e.charge=0)) s.choices && invisible b ss

theorem invisible_records {b : Nat} (d : Plan) (r : Record)
    (test : invisible b d=true) (h : Allowed d r) : low b (payment r)=0 := by
  induction d generalizing r with
  | nil => rw [show r=[] from h]; exact low_zero b
  | cons s ss ih =>
    rw [invisible] at test
    have both := checked_and _ _ test
    cases r with
    | nil => exact False.elim h
    | cons e es =>
      have t : e∈s.choices ∧ Allowed ss es := h
      rw [charge_step,hidden_add _ _ _ (ih _ both.2 t.2)]
      exact of_decide_eq_true (entry_checked both.1 t.1)

def check (bits : Nat) : Plan → Bool
  | [] => true
  | s::ss => decide (s.bits≤bits) &&
    (separate s.bits s.choices && (invisible s.bits ss && check bits ss))

theorem test_step {b : Nat} {s : Stage} {ss : Plan}
    (ok : check b (s::ss)=true) : s.bits≤b ∧ separate s.bits s.choices=true ∧
    invisible s.bits ss=true ∧ check b ss=true := by
  rw [check] at ok
  have t := checked_and _ _ ok
  have u := checked_and _ _ t.2
  exact ⟨of_decide_eq_true t.1,u.1,checked_and _ _ u.2⟩

end
end BitRegister

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace BitRegister
open WordRecoveryBasis ExactProduct Crystal.Erdos939 PowerRegisters
noncomputable section

/-- Choose the first locally matching entry. A fallback is not a validity certificate. -/
def seek (observe : Nat→Nat) (start reading : Nat) : Record → Entry
  | [] => ⟨false,false,0⟩
  | x::xs => if observe (start+x.charge)=observe reading then x
              else seek observe start reading xs

theorem seek_exact (observe : Nat→Nat) (start reading : Nat) (xs : Record) (e : Entry)
    (allowed : e∈xs) (found : observe (start+e.charge)=observe reading)
    (alone : ∀ f∈xs, observe (start+f.charge)=observe reading → f=e) :
    seek observe start reading xs=e := by
  induction xs with
  | nil => cases allowed
  | cons x xs ih =>
    rw [seek]
    split
    · rename_i h
      exact alone x (.head _) h
    rename_i h
    cases allowed with
    | head => exact False.elim (h found)
    | tail _ rest => exact ih rest (fun f mem=>alone f (.tail _ mem))

def walk (probe : Nat→Nat→Nat) (reading : Nat) : Nat → Plan → Record
  | _,[] => []
  | start,s::ss =>
    let x := seek (probe s.bits) start reading s.choices
    x :: walk probe reading (start+x.charge) ss

theorem walk_step (probe : Nat→Nat→Nat) (reading start : Nat) (s : Stage) (ss : Plan)
    (e : Entry) (es : Record) (here : seek (probe s.bits) start reading s.choices=e)
    (rest : walk probe reading (start+e.charge) ss=es) :
    walk probe reading start (s::ss)=e::es := by
  rw [walk]
  change seek (probe s.bits) start reading s.choices ::
    walk probe reading (start+(seek (probe s.bits) start reading s.choices).charge) ss=e::es
  rw [here,rest]

theorem seek_low {b : Nat} {xs : Record} (checked : separate b xs=true)
    {e : Entry} (inside : e∈xs) (start reading : Nat)
    (matchHere : low b (start+e.charge)=low b reading) : seek (low b) start reading xs=e :=
  seek_exact _ _ _ _ _ inside matchHere (fun _ mem eq=>
    no_tie checked mem inside ((same_offset _ _ _ _).mp (eq.trans matchHere.symm)))

theorem decoded {b : Nat} (d : Plan) (r : Record) (test : check b d=true)
    (h : Allowed d r) (start reading : Nat) (eq : low b reading=stamp b start r) :
    walk low reading start d=r := by
  induction d generalizing start r with
  | nil => exact (show r=[] from h).symm
  | cons s ss ih =>
    cases r with
    | nil => exact False.elim h
    | cons e es =>
      have t : e∈s.choices ∧ Allowed ss es := h
      obtain ⟨scale,apart,skip,later⟩ := test_step test
      rw [stamp,charge_step,←Nat.add_assoc] at eq
      have u := shadows scale eq
      rw [hidden_add _ _ _ (invisible_records ss es skip t.2)] at u
      exact walk_step _ _ _ _ _ _ _ (seek_low apart t.1 _ _ u.symm)
        (ih es later t.2 (start+e.charge) eq)

theorem read_stamp {b k : Nat} (d : Plan) (r : Record) (test : check b d=true)
    (h : Allowed d r) (start : Nat) (window : b≤k) :
    walk low (stamp k start r) start d=r :=
  decoded d r test h start _ (refine_low window _)

theorem separating {b k : Nat} (d : Plan) {r t : Record} (test : check b d=true)
    (hr : Allowed d r) (ht : Allowed d t) (start : Nat) (window : b≤k) :
    stamp k start r=stamp k start t ↔ r=t := by
  constructor
  · intro eq
    exact (read_stamp d r test hr start window).symm.trans
      ((congrArg (fun z=>walk low z start d) eq).trans (read_stamp d t test ht start window))
  intro e
  rw [e]

def Accept (d : Plan) (k start reading : Nat) : Prop :=
  Allowed d (walk low reading start d) ∧ stamp k start (walk low reading start d)=reading

theorem accept_iff {b k : Nat} (d : Plan) (test : check b d=true)
    (start reading : Nat) (window : b≤k) : Accept d k start reading ↔
      ∃ r, Allowed d r ∧ stamp k start r=reading := by
  constructor
  · exact fun h=>⟨_,h.1,h.2⟩
  rintro ⟨r,h,e⟩
  rw [Accept,←e,read_stamp d r test h start window]
  exact ⟨h,rfl⟩

end
end BitRegister

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace BitRegister
open WordRecoveryBasis ExactProduct Crystal.Erdos939 PowerRegisters
noncomputable section

/- Signals are read from the same clock, including both truncations. -/
variable {W : Type} (D : Counter W)

def display (m n start : Nat) (lots : List Nat) : Nat :=
  level D (clock D n (putAt D start n) (source D m lots) lots.length)

def observe (m n k start : Nat) (lots : List Nat) :=
  low k (display D m n start lots)

theorem low_wire {m k : Nat} (fits : 2^k ∣ space D m) (lots : List Nat) :
    low k (sumTo D (source D m lots) lots.length)=low k lots.sum := by
  induction lots with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,source_step,List.sum_cons,←(put_read D _ _).2]
    have first : low k (x%space D m)=low k x :=
      subwindow (space_pos _ _) (dyadic_positive _) fits x
    rw [←low_sum k (x%space D m),first,ih,low_sum]

theorem display_quotient (m n start : Nat) (lots : List Nat) :
    display D m n start lots=(start+sumTo D (source D m lots) lots.length)%space D n := by
  rw [display,←(time_result _ _ _ _ _).2,ideal_line,←(put_read _ _ _).2]
  exact addReduce _ _ _ (space_pos _ _)

theorem low_display {m n k : Nat} (send : 2^k ∣ space D m) (store : 2^k ∣ space D n)
    (start : Nat) (lots : List Nat) :
    low k (display D m n start lots)=low k (start+lots.sum) := by
  rw [display_quotient]
  exact (subwindow (space_pos _ _) (dyadic_positive _) store _).trans
    (low_translation _ _ _ _ (low_wire D send _))

theorem low_signal {m n k b : Nat} (send : 2^b ∣ space D m)
    (store : 2^b ∣ space D n) (width : b≤k) (start : Nat) (lots : List Nat) :
    low b (observe D m n k start lots)=low b (start+lots.sum) := by
  rw [observe,refine_low width]
  exact low_display D send store start lots

theorem display_empty (n start : Nat) (lots : List Nat) :
    display D 0 n start lots=start%space D n := by
  suffices h : sumTo D (source D 0 lots) lots.length=0 by
    rw [display_quotient,h,Nat.add_zero]
  induction lots with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,source_step,ih]
    rfl

theorem empty_output (m start : Nat) (lots : List Nat) :
    display D m 0 start lots=0 := by
  rw [display,visible_line]
  rfl

theorem space_shift {n : Nat} (pos : 0<n) : D.base∣space D n := by
  cases n with
  | zero => cases pos
  | succ k =>
    rw [next_space]
    exact ⟨_,rfl⟩

theorem one_word {n b : Nat} (pos : 0<n) (width : b≤64) : 2^b ∣ space machine n := by
  obtain ⟨d,hd⟩ := subscale width
  obtain ⟨c,hc⟩ := space_shift machine pos
  have e : machine.base=2^64 := rfl
  exact ⟨d*c,by rw [hc,e,hd,natMulAssoc]⟩

theorem any_word {m n b k : Nat} (wire : 0<m) (reserve : 0<n) (room : b≤64)
    (width : b≤k) (start : Nat) (lots : List Nat) :
    low b (observe machine m n k start lots)=low b (start+lots.sum) :=
  low_signal machine (one_word wire room) (one_word reserve room) width start lots

theorem rearranged {m n b k : Nat} (wire : 0<m) (reserve : 0<n) (room : b≤64)
    (width : b≤k) (start : Nat) {r : Record} {lots : List Nat}
    (arrival : (r.map Entry.charge).Perm lots) :
    low b (observe machine m n k start lots)=stamp b start r := by
  rw [any_word wire reserve room width,←keep_total arrival]
  rfl

end
end BitRegister

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace BitRegister
open WordRecoveryBasis ExactProduct Crystal.Erdos939 PowerRegisters
noncomputable section

/-- A description includes the data, not a proof of its claimed threshold. -/
structure Book (X : Type) where
  plan : Plan
  code : X → Record
  read : Record → X
  input : X → List Nat
  below : Nat
  first : X
  second : X

variable {X : Type} (C : Book X)

def Fits : Prop :=
  C.below+1≤64 ∧ check (C.below+1) C.plan=true ∧
  (∀ a, Allowed C.plan (C.code a)) ∧ (∀ a, C.read (C.code a)=a) ∧
  (∀ a, (C.input a).sum=payment (C.code a)) ∧
  C.first≠C.second ∧ low C.below (C.input C.first).sum=low C.below (C.input C.second).sum

def identify (start reading : Nat) := C.read (walk low reading start C.plan)

def Correct (m n k start : Nat) : Prop :=
  ∀ a xs, (C.input a).Perm xs → identify C start (observe machine m n k start xs)=a

def Unique (m n k start : Nat) : Prop :=
  ∀ a b xs ys, (C.input a).Perm xs → (C.input b).Perm ys →
    observe machine m n k start xs=observe machine m n k start ys → a=b

def Adequate (m n k : Nat) : Prop := 0<m ∧ 0<n ∧ C.below+1≤k

theorem read_after_sum (valid : Fits C) {m n k : Nat} (space : Adequate C m n k)
    (start : Nat) (a : X) (xs : List Nat) (total : (C.input a).sum=xs.sum) :
    identify C start (observe machine m n k start xs)=a := by
  obtain ⟨room,checked,legal,reflect,value,_⟩ := valid
  have eq := any_word space.1 space.2.1 room space.2.2 start xs
  rw [←total,value] at eq
  have exactRecord := decoded _ _ checked (legal a) start _ eq
  exact (congrArg C.read exactRecord).trans (reflect a)

theorem read_after_arrival (valid : Fits C) {m n k : Nat} (space : Adequate C m n k)
    (start : Nat) : Correct C m n k start :=
  fun a xs order=>read_after_sum C valid space start a xs (keep_total order)

theorem unique_if_reader {m n k start : Nat} (reader : Correct C m n k start) :
    Unique C m n k start := by
  intro a b xs ys ax bys eq
  exact (reader a xs ax).symm.trans ((congrArg (identify C start) eq).trans (reader b ys bys))

theorem tie_low {m n k : Nat} (valid : Fits C) (wire : 0<m) (reserve : 0<n)
    (short : k≤C.below) (start : Nat) :
    observe machine m n k start (C.input C.first)=observe machine m n k start (C.input C.second) := by
  have small : k≤64 := Nat.le_trans short (Nat.le_trans (Nat.le_succ _) valid.1)
  have both := low_translation k start _ _ (shadows short valid.2.2.2.2.2.2)
  rw [observe,observe,low_display machine (one_word wire small) (one_word reserve small),
    low_display machine (one_word wire small) (one_word reserve small)]
  exact both

theorem fails_at_boundary {m n k : Nat} (valid : Fits C) (bad : ¬ Adequate C m n k)
    (start : Nat) :
    observe machine m n k start (C.input C.first)=observe machine m n k start (C.input C.second) := by
  cases m with
  | zero => rw [observe,observe,display_empty,display_empty]
  | succ a =>
    cases n with
    | zero => rw [observe,observe,empty_output,empty_output]
    | succ b =>
      have short : k≤C.below :=
        Nat.le_of_not_gt (fun hk=>bad ⟨Nat.succ_pos a,Nat.succ_pos b,hk⟩)
      exact tie_low C valid (Nat.succ_pos _) (Nat.succ_pos _) short start

theorem necessity {m n k start : Nat} (valid : Fits C) (unique : Unique C m n k start) :
    Adequate C m n k := by
  have noTie : observe machine m n k start (C.input C.first)≠
      observe machine m n k start (C.input C.second) :=
    fun h=>valid.2.2.2.2.2.1 (unique _ _ _ _ (.refl _) (.refl _) h)
  by_cases a : 0<m
  · by_cases b : 0<n
    · exact ⟨a,b,Nat.lt_of_not_ge (fun short=>noTie (tie_low C valid a b short start))⟩
    exact False.elim (noTie (fails_at_boundary C valid (fun h=>b h.2.1) start))
  exact False.elim (noTie (fails_at_boundary C valid (fun h=>a h.1) start))

theorem resolution_iff (valid : Fits C) (m n k start : Nat) :
    Unique C m n k start ↔ Adequate C m n k :=
  ⟨necessity C valid,fun h=>unique_if_reader C (read_after_arrival C valid h start)⟩

theorem reader_iff (valid : Fits C) (m n k start : Nat) :
    Correct C m n k start ↔ Adequate C m n k :=
  ⟨fun h=>necessity C valid (unique_if_reader C h),fun h=>read_after_arrival C valid h start⟩

theorem any_reader_iff (valid : Fits C) (m n k start : Nat) :
    (∃ f : Nat→X, ∀ a xs, (C.input a).Perm xs →
      f (observe machine m n k start xs)=a) ↔ Adequate C m n k := by
  constructor
  · rintro ⟨f,law⟩
    apply (resolution_iff C valid m n k start).mp
    intro a b xs ys ax bys eq
    exact (law a xs ax).symm.trans ((congrArg f eq).trans (law b ys bys))
  intro enough
  exact ⟨identify C start,read_after_arrival C valid enough start⟩

end
end BitRegister

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace BitRegister
open WordRecoveryBasis ExactProduct Crystal.Erdos939 PowerRegisters
noncomputable section

/-- A false switch contributes no item to the arrival list. -/
def active : Bool→Nat→Nat
  | false,_ => 0
  | true,x => x

def requests : List Bool → List Nat → List Nat
  | [],_ => []
  | b::bs,xs => match xs with
    | [] => []
    | x::xs => if b then x::requests bs xs else requests bs xs

def weighted : List Bool → List Nat → Nat
  | [],_ => 0
  | b::bs,xs => match xs with
    | [] => 0
    | x::xs => active b x+weighted bs xs

theorem requested_total (bs : List Bool) (xs : List Nat) :
    (requests bs xs).sum=weighted bs xs := by
  induction bs generalizing xs with
  | nil => rfl
  | cons b bs ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases b with
      | false =>
        change (requests bs xs).sum=0+weighted bs xs
        rw [Nat.zero_add,ih]
      | true =>
        change (x::requests bs xs).sum=x+weighted bs xs
        rw [List.sum_cons,ih]

theorem sum_append (xs ys : List Nat) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil =>
    change ys.sum=0+ys.sum
    rw [Nat.zero_add]
  | cons x xs ih =>
    change (x::(xs++ys)).sum=(x::xs).sum+ys.sum
    rw [List.sum_cons,List.sum_cons,ih,Nat.add_assoc]

structure Five where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool

structure Six where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool

def Five.switches (p : Five) := [p.a,p.b,p.c,p.d,p.e]
def Six.switches (p : Six) := [p.a,p.b,p.c,p.d,p.e,p.f]
def sendSeven (p : Five) := requests p.switches seven
def sendEight (p : Six) := requests p.switches eight
def sendTogether (p : Five × Six) := sendSeven p.1 ++ sendEight p.2

def offFive : Five := ⟨false,false,false,false,false⟩
def offSix : Six := ⟨false,false,false,false,false,false⟩
def lastFive : Five := ⟨false,false,false,false,true⟩
def lastSix : Six := ⟨false,false,false,false,false,true⟩
def allFive : Five := ⟨true,true,true,true,true⟩
def allSix : Six := ⟨true,true,true,true,true,true⟩

theorem original_slots : sendSeven allFive=seven ∧ sendEight allSix=eight ∧
    IsSolution 7 (sendSeven allFive) ∧ IsSolution 8 (sendEight allSix) :=
  ⟨rfl,rfl,solution_seven,solution_eight⟩

theorem switched_off : sendSeven offFive=[] ∧ sendEight offSix=[] ∧
    sendTogether (offFive,offSix)=[] := ⟨rfl,rfl,rfl⟩

def single (u : Nat) (a : Bool) : Entry := ⟨a,false,active a u⟩
def twins (u v : Nat) (a b : Bool) : Entry := ⟨a,b,active a u + active b v⟩
def stageOne (bits u : Nat) : Stage := ⟨bits,[single u false,single u true]⟩
def stageTwo (bits u v : Nat) : Stage :=
  ⟨bits,[twins u v false false,twins u v true false,twins u v false true,twins u v true true]⟩

theorem enter_one (b u : Nat) (a : Bool) :
    single u a∈(stageOne b u).choices := by
  cases a with
  | false => exact .head _
  | true => exact .tail _ (.head _)

theorem enter_two (b u v : Nat) (a c : Bool) :
    twins u v a c∈(stageTwo b u v).choices := by
  cases a <;> cases c
  · exact .head _
  · exact .tail _ (.tail _ (.head _))
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.tail _ (.head _)))

end
end BitRegister

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace BitRegister
open WordRecoveryBasis ExactProduct Crystal.Erdos939 PowerRegisters
noncomputable section

/-- The order here is the original order of the two published witnesses. -/
def va : Nat := 1*(211^7-210^7)^7
def vb : Nat := 14*(211^6*210)^7
def vc : Nat := 70*(211^4*210^3)^7
def vd : Nat := 42*(211^2*210^5)^7
def ve : Nat := 2*(210^7)^7
def wa : Nat := 1*(43^8-42^8)^8
def wb : Nat := 16*(43^7*42)^8
def wc : Nat := 48*(43^5*42^3)^8
def wd : Nat := 64*(43^5*42^3)^8
def we : Nat := 112*(43^3*42^5)^8
def wf : Nat := 16*(43*42^7)^8

theorem data_order : seven=[va,vb,vc,vd,ve] ∧ eight=[wa,wb,wc,wd,we,wf] := ⟨rfl,rfl⟩

def exactBit (b x : Nat) := low b x=0 ∧ low (b+1) x=2^b

theorem individual_bits : exactBit 0 va ∧ exactBit 8 vb ∧ exactBit 22 vc ∧
    exactBit 36 vd ∧ exactBit 50 ve ∧ exactBit 0 wa ∧ exactBit 12 wb ∧ exactBit 28 wc ∧
    exactBit 30 wd ∧ exactBit 44 we ∧ exactBit 60 wf := by
  unfold exactBit
  decide +kernel

theorem odd_pair : low 3 va=3 ∧ low 3 wa=1 ∧ low 3 (va+wa)=4 := by decide +kernel

def sevenPlan : Plan :=
  [stageOne 1 va,stageOne 9 vb,stageOne 23 vc,stageOne 37 vd,stageOne 51 ve]
def eightPlan : Plan :=
  [stageOne 1 wa,stageOne 13 wb,stageOne 29 wc,stageOne 31 wd,
   stageOne 45 we,stageOne 61 wf]
def jointPlan : Plan :=
  [stageTwo 3 va wa,stageOne 9 vb,stageOne 13 wb,stageOne 23 vc,
   stageOne 29 wc,stageOne 31 wd,stageOne 37 vd,stageOne 45 we,
   stageOne 51 ve,stageOne 61 wf]

theorem checked_plans : check 51 sevenPlan=true ∧ check 61 eightPlan=true ∧
    check 61 jointPlan=true := by decide +kernel

def sevenRecord (p : Five) : Record :=
  [single va p.a,single vb p.b,single vc p.c,single vd p.d,single ve p.e]
def eightRecord (q : Six) : Record :=
  [single wa q.a,single wb q.b,single wc q.c,single wd q.d,
   single we q.e,single wf q.f]
def jointRecord (x : Five × Six) : Record :=
  let p:=x.1
  let q:=x.2
  [twins va wa p.a q.a,single vb p.b,single wb q.b,single vc p.c,
   single wc q.c,single wd q.d,single vd p.d,single we q.e,
   single ve p.e,single wf q.f]

theorem seven_allowed (p : Five) : Allowed sevenPlan (sevenRecord p) :=
  ⟨enter_one 1 va p.a,enter_one 9 vb p.b,enter_one 23 vc p.c,enter_one 37 vd p.d,
   enter_one 51 ve p.e,rfl⟩

theorem eight_allowed (q : Six) : Allowed eightPlan (eightRecord q) :=
  ⟨enter_one 1 wa q.a,enter_one 13 wb q.b,enter_one 29 wc q.c,enter_one 31 wd q.d,
   enter_one 45 we q.e,enter_one 61 wf q.f,rfl⟩

theorem joint_allowed (x : Five × Six) : Allowed jointPlan (jointRecord x) :=
  ⟨enter_two 3 va wa x.1.a x.2.a,enter_one 9 vb x.1.b,enter_one 13 wb x.2.b,
   enter_one 23 vc x.1.c,enter_one 29 wc x.2.c,enter_one 31 wd x.2.d,enter_one 37 vd x.1.d,
   enter_one 45 we x.2.e,enter_one 51 ve x.1.e,enter_one 61 wf x.2.f,rfl⟩

def entryAt : Nat → Record → Entry
  | 0,r => match r with
    | [] => ⟨false,false,0⟩
    | e::_ => e
  | j+1,r => match r with
    | [] => ⟨false,false,0⟩
    | _::es => entryAt j es

def singleRead (r : Record) (i : Nat) : Bool := (entryAt i r).left

def readSeven (r : Record) : Five :=
  ⟨singleRead r 0,singleRead r 1,singleRead r 2,singleRead r 3,singleRead r 4⟩

def readEight (r : Record) : Six :=
  ⟨singleRead r 0,singleRead r 1,singleRead r 2,singleRead r 3,singleRead r 4,singleRead r 5⟩

def readJoint (r : Record) : Five × Six :=
  (⟨singleRead r 0,singleRead r 1,singleRead r 3,singleRead r 6,singleRead r 8⟩,
   ⟨(entryAt 0 r).right,singleRead r 2,singleRead r 4,singleRead r 5,singleRead r 7,singleRead r 9⟩)

theorem read_order (x : Five × Six) :
    readSeven (sevenRecord x.1)=x.1 ∧ readEight (eightRecord x.2)=x.2 ∧
    readJoint (jointRecord x)=x := ⟨rfl,rfl,rfl⟩

end
end BitRegister

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace BitRegister
open WordRecoveryBasis ExactProduct Crystal.Erdos939 PowerRegisters
noncomputable section

theorem charge_seven (p : Five) : (sendSeven p).sum=payment (sevenRecord p) :=
  requested_total p.switches seven

theorem charge_eight (q : Six) : (sendEight q).sum=payment (eightRecord q) :=
  requested_total q.switches eight

theorem reblock (a b c d e f g h i j k : Nat) :
    (a+(b+(c+(d+(e+0))))) + (f+(g+(h+(i+(j+(k+0)))))) =
      (a+f)+(b+(g+(c+(h+(i+(d+(j+(e+(k+0))))))))) := by
  rw [Nat.add_zero e,Nat.add_assoc a,Nat.add_assoc b,Nat.add_assoc c,Nat.add_assoc d,
    Nat.add_assoc a f,
    Nat.add_left_comm e f,
    Nat.add_left_comm d f,
    Nat.add_left_comm c f,
    Nat.add_left_comm b f,
    Nat.add_left_comm e g,
    Nat.add_left_comm d g,
    Nat.add_left_comm c g,
    Nat.add_left_comm e h,
    Nat.add_left_comm d h,
    Nat.add_left_comm e i,
    Nat.add_left_comm d i,
    Nat.add_left_comm e j]

theorem charge_joint (x : Five × Six) : (sendTogether x).sum=payment (jointRecord x) := by
  rw [sendTogether,sum_append,charge_seven,charge_eight]
  exact reblock (active x.1.a va) (active x.1.b vb) (active x.1.c vc) (active x.1.d vd)
    (active x.1.e ve) (active x.2.a wa) (active x.2.b wb) (active x.2.c wc)
    (active x.2.d wd) (active x.2.e we) (active x.2.f wf)

def sevenBook : Book Five :=
  ⟨sevenPlan,sevenRecord,readSeven,sendSeven,50,offFive,lastFive⟩
def eightBook : Book Six :=
  ⟨eightPlan,eightRecord,readEight,sendEight,60,offSix,lastSix⟩
def jointBook : Book (Five × Six) :=
  ⟨jointPlan,jointRecord,readJoint,sendTogether,60,(offFive,offSix),(offFive,lastSix)⟩

theorem first_pair : offFive≠lastFive ∧
    low 50 (sendSeven offFive).sum=low 50 (sendSeven lastFive).sum := by
  constructor
  · intro h
    have e : false=true := congrArg Five.e h
    cases e
  decide +kernel

theorem second_pair : offSix≠lastSix ∧
    low 60 (sendEight offSix).sum=low 60 (sendEight lastSix).sum := by
  constructor
  · intro h
    have e : false=true := congrArg Six.f h
    cases e
  decide +kernel

theorem fixed_seven : Fits sevenBook :=
  ⟨by decide,checked_plans.1,seven_allowed,fun _=>rfl,charge_seven,first_pair⟩

theorem fixed_eight : Fits eightBook :=
  ⟨by decide,checked_plans.2.1,eight_allowed,fun _=>rfl,charge_eight,second_pair⟩

theorem fixed_joint : Fits jointBook :=
  ⟨by decide,checked_plans.2.2,joint_allowed,fun _=>rfl,charge_joint,
   fun h=>second_pair.1 (congrArg Prod.snd h),second_pair.2⟩

theorem all_orders_seven (m n k start : Nat) :
    Unique sevenBook m n k start ↔ 0<m ∧ 0<n ∧ 51≤k :=
  resolution_iff sevenBook fixed_seven m n k start

theorem all_orders_eight (m n k start : Nat) :
    Unique eightBook m n k start ↔ 0<m ∧ 0<n ∧ 61≤k :=
  resolution_iff eightBook fixed_eight m n k start

theorem all_orders_joint (m n k start : Nat) :
    Unique jointBook m n k start ↔ 0<m ∧ 0<n ∧ 61≤k :=
  resolution_iff jointBook fixed_joint m n k start

theorem full_resolution (m n k start : Nat) :
    (Correct sevenBook m n k start ↔ 0<m ∧ 0<n ∧ 51≤k) ∧
    (Correct eightBook m n k start ↔ 0<m ∧ 0<n ∧ 61≤k) ∧
    (Correct jointBook m n k start ↔ 0<m ∧ 0<n ∧ 61≤k) :=
  ⟨reader_iff _ fixed_seven _ _ _ _,reader_iff _ fixed_eight _ _ _ _,
   reader_iff _ fixed_joint _ _ _ _⟩

end
end BitRegister

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace BitRegister
open WordRecoveryBasis ExactProduct Crystal.Erdos939 PowerRegisters
noncomputable section

/-- This fold is the low word alone. Each transmitted number is reduced first. -/
def stream (start : UInt64) : List Nat → UInt64
  | [] => start
  | x::xs => stream (payload64 start (machine.put x) 0) xs

theorem word_low (a x : UInt64) : (payload64 a x 0).toNat=low 64 (a.toNat+x.toNat) := by
  have er := (true_word a x 0).1
  change _+_=a.toNat+x.toNat+0 at er
  rw [Nat.add_zero] at er
  exact (recover _ _ _ _ (by decide : 0<ExactProduct.width)
    (word_bound (payload64 a x 0)) er).2.symm

theorem transmit (a : UInt64) (x : Nat) :
    (payload64 a (machine.put x) 0).toNat=low 64 (a.toNat+x) := by
  have e : (machine.put x).toNat=x%2^64 := machine.load x
  rw [word_low,e]
  exact addReduceR _ _ _ (dyadic_positive 64)

theorem stream_nat (a : UInt64) (xs : List Nat) :
    (stream a xs).toNat=low 64 (a.toNat+xs.sum) := by
  induction xs generalizing a with
  | nil =>
    change a.toNat=low 64 (a.toNat+0)
    rw [Nat.add_zero]
    exact (modSmall (word_bound a)).symm
  | cons x xs ih =>
    rw [stream,ih,transmit,List.sum_cons,←Nat.add_assoc]
    exact addReduce _ _ _ (dyadic_positive 64)

theorem run_low (start : Nat) (xs : List Nat) :
    (stream (machine.put start) xs).toNat=low 64 (start+xs.sum) := by
  have e : (machine.put start).toNat=start%2^64 := machine.load start
  rw [stream_nat,e]
  exact addReduce _ _ _ (dyadic_positive 64)

theorem board_low (start : Nat) (xs : List Nat) :
    (stream (machine.put start) xs).toNat=display machine 1 1 start xs := by
  have e : display machine 1 1 start xs<2^64 := by
    rw [display_quotient]
    exact modBound (space_pos _ _) _
  rw [run_low,←low_display machine (one_word (by decide : 0<1) (Nat.le_refl 64))
    (one_word (by decide : 0<1) (Nat.le_refl 64)) start xs]
  exact modSmall e

theorem subtract_initial (a x : UInt64) :
    low 64 (a.toNat+(reverse64 x a 0).toNat)=x.toNat := by
  rw [←word_low]
  exact congrArg UInt64.toNat (show payload64 a (reverse64 x a 0) 0=x from
    advance machine a 0 x)

theorem subtract_equivalence (x y : UInt64) {k : Nat} (h : k≤64) :
    low k (reverse64 x y 0).toNat=0 ↔ low k x.toNat=low k y.toNat := by
  have eq := congrArg (low k) (subtract_initial y x)
  rw [refine_low h] at eq
  have t := same_offset k y.toNat (reverse64 x y 0).toNat 0
  rw [Nat.add_zero,low_zero,eq] at t
  exact t.symm

theorem undo_whole_stream (a : UInt64) (xs : List Nat) :
    (reverse64 (stream a xs) a 0).toNat=low 64 xs.sum := by
  have e := (same_offset 64 a.toNat _ xs.sum).mp
    ((subtract_initial a (stream a xs)).trans (stream_nat a xs))
  exact (modSmall (word_bound _)).symm.trans e

theorem word_difference (a b : UInt64) (xs ys : List Nat) {k : Nat} (h : k≤64) :
    low k (reverse64 (stream a xs) (stream b ys) 0).toNat=0 ↔
    low k (a.toNat+xs.sum)=low k (b.toNat+ys.sum) := by
  have t := subtract_equivalence (stream a xs) (stream b ys) h
  rw [stream_nat,stream_nat,refine_low h,refine_low h] at t
  exact t

end
end BitRegister

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace BitRegister
open WordRecoveryBasis ExactProduct Crystal.Erdos939 PowerRegisters
noncomputable section

variable {X : Type} (C : Book X)

def receipt (k : Nat) (a : UInt64) (xs : List Nat) := low k (stream a xs).toNat

theorem read_receipt (k : Nat) (start : UInt64) (xs : List Nat) :
    receipt k start xs=observe machine 1 1 k start.toNat xs := by
  have eq : machine.put start.toNat=start :=
    machine.unique ((machine.load _).trans (modSmall (machine.bound start)))
  rw [receipt,observe,←board_low,eq]

theorem observe_iff (ok : Fits C) (k : Nat) (a : UInt64) :
    (∃ f : Nat→X, ∀ b xs, (C.input b).Perm xs → f (receipt k a xs)=b) ↔ C.below+1≤k := by
  constructor
  · rintro ⟨f,h⟩
    have e : Adequate C 1 1 k :=
      (any_reader_iff C ok 1 1 k a.toNat).mp ⟨f,by
        intro b xs order
        rw [←read_receipt]
        exact h b xs order⟩
    exact e.2.2
  intro width
  refine ⟨identify C a.toNat,?_⟩
  intro b xs order
  rw [read_receipt]
  exact read_after_arrival C ok ⟨by decide,by decide,width⟩ a.toNat _ _ order

theorem identify_exact (ok : Fits C) (k : Nat) (h : C.below+1≤k)
    (a : UInt64) (x : X) (xs : List Nat) (p : (C.input x).Perm xs) :
    identify C a.toNat (receipt k a xs)=x := by
  rw [read_receipt]
  exact read_after_arrival C ok ⟨by decide,by decide,h⟩ a.toNat _ _ p

theorem order_free (a : UInt64) {xs ys : List Nat} (p : xs.Perm ys) :
    stream a xs=stream a ys := by
  apply machine.unique
  change (stream a xs).toNat=(stream a ys).toNat
  rw [stream_nat,stream_nat,keep_total p]

theorem identity_from_difference (ok : Fits C) (k : Nat) (lo : C.below+1≤k)
    (hi : k≤64) (a : UInt64) (x y : X) (xs ys : List Nat)
    (p : (C.input x).Perm xs) (q : (C.input y).Perm ys) :
    low k (reverse64 (stream a xs) (stream a ys) 0).toNat=0 ↔ x=y := by
  constructor
  · intro test
    have eq : receipt k a xs=receipt k a ys :=
      (subtract_equivalence _ _ hi).mp test
    exact (identify_exact C ok k lo a x xs p).symm.trans
      ((congrArg (identify C a.toNat) eq).trans (identify_exact C ok k lo a y ys q))
  intro e
  apply (word_difference _ _ _ _ hi).mpr
  rw [←keep_total p,←keep_total q,e]

theorem uncertain_offset (x y : Nat) {k : Nat} (h : k≤64) :
    receipt k (machine.put y) [x]=receipt k (machine.put x) [y] := by
  rw [receipt,receipt,run_low,run_low,refine_low h,refine_low h]
  change low k (y+(x+0))=low k (x+(y+0))
  rw [Nat.add_zero,Nat.add_zero,Nat.add_comm]

theorem order_alias (a : UInt64) :
    [va,wa]≠[wa,va] ∧ stream a [va,wa]=stream a [wa,va] := by
  refine ⟨?_,order_free a (.swap _ _ _)⟩
  intro h
  have different : low 3 va≠low 3 wa := by decide +kernel
  exact different (congrArg (low 3) (List.cons.inj h).1)

def copies (x : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => x::copies x n

theorem copies_amount (x n : Nat) : (copies x n).sum=x*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies,List.sum_cons,ih,Nat.mul_succ,Nat.add_comm]

theorem every_period (x k : Nat) (h : k≤64) (a : UInt64) :
    receipt k a (copies x (2^k))=receipt k a [] := by
  rw [receipt,receipt,stream_nat,stream_nat,refine_low h,refine_low h,copies_amount]
  change low k (a.toNat+x*2^k)=low k (a.toNat+0)
  rw [Nat.add_zero]
  exact periods _ _ _ (dyadic_positive k)

theorem double_last (a : UInt64) :
    receipt 61 a [wf,wf]=receipt 61 a [] ∧ receipt 62 a [wf,wf]≠receipt 62 a [] := by
  have same : low 61 [wf,wf].sum=low 61 ([] : List Nat).sum := by decide +kernel
  have changed : low 62 [wf,wf].sum≠low 62 ([] : List Nat).sum := by decide +kernel
  constructor
  · rw [receipt,receipt,stream_nat,stream_nat,refine_low (by decide : 61≤64),
      refine_low (by decide : 61≤64)]
    exact low_translation _ _ _ _ same
  rw [receipt,receipt,stream_nat,stream_nat,refine_low (by decide : 62≤64),
    refine_low (by decide : 62≤64)]
  exact fun eq=>changed ((same_offset _ _ _ _).mp eq)

theorem sixteen_last (a : UInt64) : stream a (copies wf 16)=a := by
  apply machine.unique
  change (stream a (copies wf 16)).toNat=a.toNat
  rw [stream_nat,copies_amount,hidden_add _ _ _ (by decide +kernel : low 64 (wf*16)=0)]
  exact modSmall (word_bound a)

end
end BitRegister

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace BitRegister
open WordRecoveryBasis ExactProduct Crystal.Erdos939 PowerRegisters
noncomputable section

/-- Two intermediate windows identify complementary parts of the input. -/
abbrev Both := Five × Six

def blindTail (x : Both) : Both :=
  (⟨x.1.a,x.1.b,x.1.c,x.1.d,false⟩,⟨x.2.a,x.2.b,x.2.c,x.2.d,x.2.e,false⟩)

def blindLast (x : Both) : Both :=
  (x.1,⟨x.2.a,x.2.b,x.2.c,x.2.d,x.2.e,false⟩)

def partialTable : Plan := jointPlan.take 8
def nextTable : Plan := jointPlan.take 9
def partialRecord (x : Both) : Record := (jointRecord x).take 8
def nextRecord (x : Both) : Record := (jointRecord x).take 9

theorem middle_checks : check 45 partialTable=true ∧ check 51 nextTable=true := by decide +kernel

theorem partial_allowed (x : Both) : Allowed partialTable (partialRecord x) :=
  ⟨enter_two 3 va wa x.1.a x.2.a,enter_one 9 vb x.1.b,enter_one 13 wb x.2.b,
   enter_one 23 vc x.1.c,enter_one 29 wc x.2.c,enter_one 31 wd x.2.d,enter_one 37 vd x.1.d,
   enter_one 45 we x.2.e,rfl⟩

theorem next_allowed (x : Both) : Allowed nextTable (nextRecord x) :=
  ⟨enter_two 3 va wa x.1.a x.2.a,enter_one 9 vb x.1.b,enter_one 13 wb x.2.b,
   enter_one 23 vc x.1.c,enter_one 29 wc x.2.c,enter_one 31 wd x.2.d,enter_one 37 vd x.1.d,
   enter_one 45 we x.2.e,enter_one 51 ve x.1.e,rfl⟩

theorem prefix_costs (x : Both) :
    payment (jointRecord x)=payment (nextRecord x)+active x.2.f wf ∧
    payment (nextRecord x)=payment (partialRecord x)+active x.1.e ve := by
  have append_charge (r : Record) (v : Entry) :
      payment (r++[v])=payment r+v.charge := by
    induction r with
    | nil =>
      change v.charge+0=0+v.charge
      rw [Nat.zero_add,Nat.add_zero]
    | cons h t ih =>
      change payment (h::(t++[v]))=payment (h::t)+v.charge
      rw [charge_step,charge_step,ih,Nat.add_assoc]
  exact ⟨append_charge (nextRecord x) (single wf x.2.f),
    append_charge (partialRecord x) (single ve x.1.e)⟩

theorem selected_hidden {k j x : Nat} (width : k≤j) (zero : low j x=0) (b : Bool) :
    low k (active b x)=0 := by
  cases b with
  | false => exact low_zero _
  | true =>
    have e := shadows width (zero.trans (low_zero _).symm)
    exact e.trans (low_zero k)

theorem measured_middle (x : Both) (start : Nat) {k : Nat} (width : k≤60) :
    low k (start+(sendTogether x).sum)=stamp k start (nextRecord x) := by
  rw [charge_joint,(prefix_costs x).1,←Nat.add_assoc]
  exact hidden_add _ _ _ (selected_hidden width (by decide +kernel : low 60 wf=0) x.2.f)

theorem measured_early (x : Both) (start : Nat) {k : Nat} (width : k≤50) :
    low k (start+(sendTogether x).sum)=stamp k start (partialRecord x) := by
  rw [measured_middle x start (Nat.le_trans width (by decide)),stamp,
    (prefix_costs x).2,←Nat.add_assoc]
  exact hidden_add _ _ _ (selected_hidden width (by decide +kernel : low 50 ve=0) x.1.e)

theorem channels_middle {k : Nat} (lo : 51≤k) (hi : k≤60)
    (x y : Both) (start : Nat) :
    low k (start+(sendTogether x).sum)=low k (start+(sendTogether y).sum) ↔
      blindLast x=blindLast y := by
  rw [measured_middle _ _ hi,measured_middle _ _ hi]
  apply (separating _ middle_checks.2 (next_allowed x) (next_allowed y) start lo).trans
  exact ⟨fun h=>congrArg readJoint h,fun h=>show nextRecord (blindLast x)=nextRecord (blindLast y) from congrArg nextRecord h⟩

theorem channels_early {k : Nat} (lo : 45≤k) (hi : k≤50)
    (x y : Both) (start : Nat) :
    low k (start+(sendTogether x).sum)=low k (start+(sendTogether y).sum) ↔
      blindTail x=blindTail y := by
  rw [measured_early _ _ hi,measured_early _ _ hi]
  apply (separating _ middle_checks.1 (partial_allowed x) (partial_allowed y) start lo).trans
  exact ⟨fun h=>congrArg readJoint h,fun h=>show partialRecord (blindTail x)=partialRecord (blindTail y) from congrArg partialRecord h⟩

theorem matches_observed {k : Nat} (hi : k≤64) (x y : Both) (a : UInt64) :
    low k (reverse64 (stream a (sendTogether x)) (stream a (sendTogether y)) 0).toNat=0 ↔
      low k (a.toNat+(sendTogether x).sum)=low k (a.toNat+(sendTogether y).sum) :=
  word_difference _ _ _ _ hi

end
end BitRegister

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace BitRegister
open WordRecoveryBasis ExactProduct Crystal.Erdos939 PowerRegisters
noncomputable section

variable {X : Type} (C : Book X)

def Confirmed (k : Nat) (a : UInt64) (reading : Nat) : Prop :=
  receipt k a (C.input (identify C a.toNat reading))=reading

theorem confirm_iff (ok : Fits C) {k : Nat} (h : C.below+1≤k) (a : UInt64) (r : Nat) :
    Confirmed C k a r ↔ ∃ x, receipt k a (C.input x)=r := by
  constructor
  · intro test
    exact ⟨identify C a.toNat r,test⟩
  rintro ⟨x,e⟩
  rw [Confirmed,←e,identify_exact C ok _ h a x _ (.refl _)]

theorem no_guess (ok : Fits C) {k : Nat} (h : C.below+1≤k) (a : UInt64)
    (r : Nat) (x : X) :
    receipt k a (C.input x)=r ↔ Confirmed C k a r ∧ identify C a.toNat r=x := by
  constructor
  · intro source
    exact ⟨(confirm_iff C ok h a r).mpr ⟨x,source⟩,by
      rw [←source,identify_exact C ok _ h a x _ (.refl _)]⟩
  rintro ⟨test,eq⟩
  rw [←eq];exact test

theorem suppress_unknown (ok : Fits C) (k : Nat) :
    ¬ ∃ f : Nat→X, ∀ a : UInt64, ∀ x, f (receipt k a (C.input x))=x := by
  rintro ⟨f,law⟩
  let ac := (C.input C.first).sum
  let bc := (C.input C.second).sum
  have eq : receipt k (machine.put bc) (C.input C.first)=
      receipt k (machine.put ac) (C.input C.second) := by
    rw [receipt,receipt,run_low,run_low,Nat.add_comm bc]
  have same := congrArg f eq
  rw [law,law] at same
  exact ok.2.2.2.2.2.1 same

def indistinct (k : Nat) (a : UInt64) (x y : Both) : Prop :=
  low k (reverse64 (stream a (sendTogether x)) (stream a (sendTogether y)) 0).toNat=0

theorem first_plateau {k : Nat} (lo : 45≤k) (hi : k≤50)
    (a : UInt64) (x y : Both) : indistinct k a x y ↔ blindTail x=blindTail y :=
  (matches_observed (Nat.le_trans hi (by decide)) _ _ _).trans (channels_early lo hi x y a.toNat)

theorem second_plateau {k : Nat} (lo : 51≤k) (hi : k≤60)
    (a : UInt64) (x y : Both) : indistinct k a x y ↔ blindLast x=blindLast y :=
  (matches_observed (Nat.le_trans hi (by decide)) _ _ _).trans (channels_middle lo hi x y a.toNat)

theorem last_plateau {k : Nat} (lo : 61≤k) (hi : k≤64)
    (a : UInt64) (x y : Both) : indistinct k a x y ↔ x=y :=
  identity_from_difference jointBook fixed_joint k lo hi a x y _ _ (.refl _) (.refl _)

theorem tested_resolutions (a : UInt64) (x y : Both) :
    (indistinct 50 a x y ↔ blindTail x=blindTail y) ∧
    (indistinct 51 a x y ↔ blindLast x=blindLast y) ∧
    (indistinct 60 a x y ↔ blindLast x=blindLast y) ∧
    (indistinct 61 a x y ↔ x=y) :=
  ⟨first_plateau (by decide) (by decide) a x y,second_plateau (by decide) (by decide) a x y,
   second_plateau (by decide) (by decide) a x y,last_plateau (by decide) (by decide) a x y⟩

theorem endpoints_only (k : Nat) (a : UInt64) :
    ((∃ f : Nat→Five, ∀ x xs, (sendSeven x).Perm xs → f (receipt k a xs)=x) ↔ 51≤k) ∧
    ((∃ f : Nat→Six, ∀ x xs, (sendEight x).Perm xs → f (receipt k a xs)=x) ↔ 61≤k) ∧
    ((∃ f : Nat→Both, ∀ x xs, (sendTogether x).Perm xs → f (receipt k a xs)=x) ↔ 61≤k) :=
  ⟨observe_iff _ fixed_seven k a,observe_iff _ fixed_eight k a,observe_iff _ fixed_joint k a⟩

theorem solution_recovered (a : UInt64) (xs ys : List Nat)
    (order7 : seven.Perm xs) (order8 : eight.Perm ys) :
    let x := identify sevenBook a.toNat (receipt 51 a xs)
    let y := identify eightBook a.toNat (receipt 61 a ys)
    x=allFive ∧ y=allSix ∧ sendSeven x=seven ∧ sendEight y=eight ∧
    IsSolution 7 (sendSeven x) ∧ IsSolution 8 (sendEight y) ∧
    (sendSeven x).sum=amount7 ∧ (sendEight y).sum=amount8 := by
  have x := identify_exact sevenBook fixed_seven 51 (by decide) a allFive xs order7
  have y := identify_exact eightBook fixed_eight 61 (by decide) a allSix ys order8
  dsimp only
  rw [x,y]
  exact ⟨rfl,rfl,rfl,rfl,solution_seven,solution_eight,sum_seven,sum_eight⟩

theorem all_and_only (a : UInt64) (x : Both) (lots : List Nat)
    (order : (sendTogether x).Perm lots) :
    identify jointBook a.toNat (receipt 61 a lots)=x ∧
    Confirmed jointBook 61 a (receipt 61 a lots) ∧
    (∀ y : Both, receipt 61 a (sendTogether y)=receipt 61 a lots → y=x) := by
  have e := identify_exact jointBook fixed_joint 61 (by decide) a x lots order
  have h : receipt 61 a (sendTogether x)=receipt 61 a lots := by
    rw [receipt,receipt,order_free a order]
  refine ⟨e,(confirm_iff jointBook fixed_joint (by decide) _ _).mpr ⟨x,h⟩,?_⟩
  intro y same
  exact ((no_guess jointBook fixed_joint (by decide) a _ y).mp same).2.symm.trans e

end
end BitRegister
