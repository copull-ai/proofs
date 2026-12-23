set_option genInjectivity false
/- Copyright (c) 2026 Natsuki Yamaguchi. Licensed under CC BY-NC 4.0 (https://creativecommons.org/licenses/by-nc/4.0/). No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. -/
/-!
EXACT DECLARATION-LEVEL EXTRACT of a larger zero-import source (4037 lines; source sha256 prefixes: 4da36335c63c3337).
Kept: 282 target theorems and every declaration that their statements and proofs use.
Removed: all other declarations. The statement fingerprint of every target equals the one in the source.
Prose below was written for the full source and may mention declarations that are no longer present.
-/

set_option autoImplicit false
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

end WordRecoveryBasis

namespace SequenceKernelSupport
private def listRecExecutable.{u,v} {α : Type u} {C : List α → Sort v} (z : C [])
    (step : (a : α) → (t : List α) → C t → C (a::t)) (xs : List α) : C xs :=
  (measure (List.length (α := α))).wf.fix (C := C) (fun l => match l with
    | [] => fun _ => z
    | a :: t => fun recur => step a t (recur t (Nat.lt_succ_self t.length))) xs

@[implemented_by listRecExecutable] private noncomputable def listRecKernel : type_of% @List.rec := @List.rec
private theorem listRecForm : @List.rec = @listRecKernel := rfl
end SequenceKernelSupport

/-! Constructive arithmetic, finite search, multiplicative orders and lattice-point bounds. -/

set_option maxHeartbeats 0

set_option maxRecDepth 16000

namespace GeneralArithmetic

private theorem dist (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm (a+b), Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem assoc (a b c : Nat) : (a*b)*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change (a*b)*c+a*b = a*(b*c+b)
    rw [Nat.mul_add, ih]

private theorem cancel {a b : Nat} (c : Nat) (h : a+c=b+c) : a=b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.succ.inj h)

def Prime (p : Nat) := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem divides_transitive {a b c : Nat} (h : a ∣ b) (k : b ∣ c) : a ∣ c := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,hw⟩ := k
  exact ⟨v*w, hw.trans ((congrArg (fun t => t*w) hv).trans (assoc a v w))⟩

theorem divisor_le_positive {d n : Nat} (hn : 0<n) (h : d ∣ n) : d ≤ n := by
  obtain ⟨k,hk⟩ := h
  cases k with
  | zero => exact False.elim ((Nat.ne_of_gt hn) hk)
  | succ k =>
    rw [hk]
    exact Nat.le_add_left d (d*k)

private theorem divides_sum {p a b : Nat} (ha : p ∣ a) (hb : p ∣ b) : p ∣ a+b := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  exact ⟨u+v, by rw [hu,hv,Nat.mul_add]⟩

private theorem divides_diff {p a b : Nat} (hp : 0 < p) (hs : p ∣ a+b) (ha : p ∣ a) : p ∣ b := by
  obtain ⟨k,hk⟩ := hs
  obtain ⟨u,hu⟩ := ha
  have le : p*u ≤ p*k := hu ▸ hk ▸ Nat.le_add_right a b
  obtain ⟨t,ht⟩ := Nat.le.dest (Nat.le_of_mul_le_mul_left le hp)
  refine ⟨t,cancel (p*u) ?_⟩
  rw [← ht, Nat.mul_add, hu] at hk
  exact (Nat.add_comm _ _).trans (hk.trans (Nat.add_comm _ _))

-- Subtractive Euclid transports every predicate closed under positive differences.

theorem euclidean_predicate_descent_core (n a b : Nat) (h : a+b=n) (P : Nat → Prop) (ha : P a) (hb : P b)
    (diff : ∀ x y, P (x+y) → P x → P y) : ∃ g, g ∣ a ∧ g ∣ b ∧ P g := by
  induction n using Nat.strongRecOn generalizing a b with
  | ind n ih =>
    have self (k : Nat) : k ∣ k := ⟨1,(Nat.mul_one k).symm⟩
    cases a with
    | zero => exact ⟨b,⟨0,rfl⟩,self b,hb⟩
    | succ a =>
      cases b with
      | zero => exact ⟨a+1,self _,⟨0,rfl⟩,ha⟩
      | succ b =>
        cases Nat.le_total (a+1) (b+1) with
        | inl le =>
          obtain ⟨t,ht⟩ := Nat.le.dest le
          have less : a+1+t < n := by rw [ht,← h]; exact Nat.lt_add_of_pos_left (Nat.succ_pos _)
          obtain ⟨g,ga,gt,pg⟩ := ih _ less _ _ rfl ha (diff _ _ (ht ▸ hb) ha)
          exact ⟨g,ga,ht ▸ divides_sum ga gt,pg⟩
        | inr le =>
          obtain ⟨t,ht⟩ := Nat.le.dest le
          have less : b+1+t < n := by rw [ht,← h]; exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
          obtain ⟨g,gb,gt,pg⟩ := ih _ less _ _ rfl hb (diff _ _ (ht ▸ ha) hb)
          exact ⟨g,ht ▸ divides_sum gb gt,gb,pg⟩

theorem prime_divides_product {p a b : Nat} (hp : Prime p) (h : p ∣ a*b) : p ∣ a ∨ p ∣ b := by
  let P := fun t => p ∣ t*b
  obtain ⟨g,gp,ga,pg⟩ := euclidean_predicate_descent_core (p+a) p a rfl P ⟨b,rfl⟩ h (by
    intro x y hs hx
    apply divides_diff (Nat.lt_of_lt_of_le (by decide : 0<2) hp.1) _ hx
    exact (dist x y b) ▸ hs)
  cases hp.2 g gp with
  | inl e => rw [e] at pg; exact Or.inr ((Nat.one_mul b) ▸ pg)
  | inr e => exact Or.inl (e ▸ ga)

noncomputable def bounded_decidable {P : Nat → Prop} (d : ∀ j, Decidable (P j)) (n : Nat) :
    Decidable (∀ j, j<n → P j) :=
  match n with
  | 0 => isTrue fun j h => False.elim (Nat.not_lt_zero j h)
  | k+1 =>
    match bounded_decidable d k with
    | isFalse h => isFalse fun u => h (fun j hj => u j (Nat.lt_succ_of_lt hj))
    | isTrue h => match d k with
      | isFalse v => isFalse fun u => v (u k (Nat.lt_succ_self k))
      | isTrue v => isTrue fun j hj =>
        match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
        | .inl lt => h j lt
        | .inr eq => eq ▸ v

private def bounded_decidableKernelExecutable : type_of% @GeneralArithmetic.bounded_decidable :=
  (show { g : type_of% @GeneralArithmetic.bounded_decidable // @Eq (type_of% @GeneralArithmetic.bounded_decidable) (@g) (@GeneralArithmetic.bounded_decidable) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta GeneralArithmetic.bounded_decidable Nat.brecOn Nat.brecOn.go GeneralArithmetic.bounded_decidable._f
      rfl).val
attribute [implemented_by bounded_decidableKernelExecutable] GeneralArithmetic.bounded_decidable

private noncomputable def slowDiv (p n : Nat) (hp : 0<p) : Decidable (p ∣ n) :=
  match bounded_decidable (P := fun j => n ≠ p*j) (fun _ => inferInstance) (n+1) with
  | isTrue h => isFalse fun ⟨j,hj⟩ => h j (Nat.lt_succ_of_le (by
      rw [hj]; have l := Nat.mul_le_mul_right j hp; rw [Nat.one_mul] at l; exact l)) hj
  | isFalse h => seek (n+1) h
where
  seek (k : Nat) (h : ¬ ∀ j, j<k → n≠p*j) : Decidable (p ∣ n) :=
    match k with
    | 0 => False.elim (h fun j hj => False.elim (Nat.not_lt_zero j hj))
    | k+1 => if e : n=p*k then isTrue ⟨k,e⟩ else
      seek k (fun u => h (fun j hj => match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
        | .inl lt => u j lt | .inr eq => eq ▸ e))

private def seekKernelExecutable : type_of% @GeneralArithmetic.slowDiv.seek :=
  (show { g : type_of% @GeneralArithmetic.slowDiv.seek // @Eq (type_of% @GeneralArithmetic.slowDiv.seek) (@g) (@GeneralArithmetic.slowDiv.seek) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta GeneralArithmetic.slowDiv.seek Nat.brecOn Nat.brecOn.go GeneralArithmetic.slowDiv.seek._f
      rfl).val
attribute [implemented_by seekKernelExecutable] GeneralArithmetic.slowDiv.seek

private def slowDivKernelExecutable : type_of% @GeneralArithmetic.slowDiv :=
  (show { g : type_of% @GeneralArithmetic.slowDiv // @Eq (type_of% @GeneralArithmetic.slowDiv) (@g) (@GeneralArithmetic.slowDiv) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta GeneralArithmetic.slowDiv
      rfl).val
attribute [implemented_by slowDivKernelExecutable] GeneralArithmetic.slowDiv

-- Use a computed quotient only after checking a witness or a separating interval.

def divides_decidable (p n : Nat) : Decidable (p ∣ n) :=
  if e : n=p*(n/p) then isTrue ⟨_,e⟩ else
  if gap : p*(n/p)<n ∧ n<p*((n/p)+1) then isFalse (fun ⟨k,hk⟩ =>
    match Nat.le_total k (n/p) with
    | .inl le => (Nat.not_le_of_gt gap.1) (calc n = p*k := hk
                                           _ ≤ _ := Nat.mul_le_mul_left p le)
    | .inr le => match Nat.eq_or_lt_of_le le with
      | .inl eq => e (eq ▸ hk)
      | .inr lt => (Nat.not_le_of_gt gap.2) (calc _ ≤ p*k := Nat.mul_le_mul_left p lt
                                                _ = n := hk.symm))
  else match p with
    | 0 => isFalse fun ⟨k,hk⟩ => e (hk.trans ((Nat.zero_mul k).trans (Nat.zero_mul _).symm))
    | k+1 => slowDiv (k+1) n (Nat.succ_pos k)

def prime_decidable (p : Nat) : Decidable (Prime p) :=
  if hp : 2 ≤ p then
    let P := fun d => d ∣ p → d=1 ∨ d=p
    let inst (d : Nat) : Decidable (P d) := letI := divides_decidable d p; inferInstanceAs (Decidable (_ → _))
    match bounded_decidable inst (p+1) with
    | isTrue h => isTrue ⟨hp, fun d hd => h d (Nat.lt_succ_of_le (divisor_le_positive (Nat.lt_of_lt_of_le (by decide : 0<2) hp) hd)) hd⟩
    | isFalse h => isFalse fun u => h (fun d _ => u.2 d)
  else isFalse fun u => hp u.1

private def selected (p n : Nat) : Bool :=
  @decide (p ∣ n) (divides_decidable p n) && @decide (Prime p) (prime_decidable p)

-- At slot p use p once for the product and one once for the count.

private def factorAt (p n : Nat) := match selected p n with | true => p | false => 1

private def countAt (p n : Nat) := match selected p n with | true => 1 | false => 0

noncomputable def prefixRad (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => prefixRad n k * factorAt (k+1) n

private def prefixRadKernelExecutable : type_of% @GeneralArithmetic.prefixRad :=
  (show { g : type_of% @GeneralArithmetic.prefixRad // @Eq (type_of% @GeneralArithmetic.prefixRad) (@g) (@GeneralArithmetic.prefixRad) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta GeneralArithmetic.prefixRad Nat.brecOn Nat.brecOn.go GeneralArithmetic.prefixRad._f
      rfl).val
attribute [implemented_by prefixRadKernelExecutable] GeneralArithmetic.prefixRad

noncomputable def prefixCount (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => prefixCount n k + countAt (k+1) n

private def prefixCountKernelExecutable : type_of% @GeneralArithmetic.prefixCount :=
  (show { g : type_of% @GeneralArithmetic.prefixCount // @Eq (type_of% @GeneralArithmetic.prefixCount) (@g) (@GeneralArithmetic.prefixCount) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta GeneralArithmetic.prefixCount Nat.brecOn Nat.brecOn.go GeneralArithmetic.prefixCount._f
      rfl).val
attribute [implemented_by prefixCountKernelExecutable] GeneralArithmetic.prefixCount

private theorem yesIf {c : Prop} [d : Decidable c] (h : c) {α : Type} {a b : α} :
    (if c then a else b)=a := by cases d with | isTrue _ => rfl | isFalse v => exact False.elim (v h)

private theorem noIf {c : Prop} [d : Decidable c] (h : ¬c) {α : Type} {a b : α} :
    (if c then a else b)=b := by cases d with | isFalse _ => rfl | isTrue v => exact False.elim (h v)

-- Count prime-exponent tuples. The inclusive exponent cap E can be taken as R:
-- every prime power dividing a positive number at most R has exponent at most R.

private noncomputable def sumAt (f : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => f s + sumAt f (s+1) k

private def sumAtKernelExecutable : type_of% @GeneralArithmetic.sumAt :=
  (show { g : type_of% @GeneralArithmetic.sumAt // @Eq (type_of% @GeneralArithmetic.sumAt) (@g) (@GeneralArithmetic.sumAt) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta GeneralArithmetic.sumAt Nat.brecOn Nat.brecOn.go GeneralArithmetic.sumAt._f
      rfl).val
attribute [implemented_by sumAtKernelExecutable] GeneralArithmetic.sumAt

noncomputable def tuples (R E : Nat) : List Nat → Nat → Nat
  | [], a => if a≤R then 1 else 0
  | p::ps, a => sumAt (fun e => tuples R E ps (a*p^e)) 0 (E+1)

private def tuplesKernelExecutable : type_of% @GeneralArithmetic.tuples :=
  (show { g : type_of% @GeneralArithmetic.tuples // @Eq (type_of% @GeneralArithmetic.tuples) (@g) (@GeneralArithmetic.tuples) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta GeneralArithmetic.tuples List.brecOn List.brecOn.go GeneralArithmetic.tuples._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by tuplesKernelExecutable] GeneralArithmetic.tuples

noncomputable def primeProduct : List Nat → Nat
  | [] => 1
  | p::ps => p * primeProduct ps

private def primeProductKernelExecutable : type_of% @GeneralArithmetic.primeProduct :=
  (show { g : type_of% @GeneralArithmetic.primeProduct // @Eq (type_of% @GeneralArithmetic.primeProduct) (@g) (@GeneralArithmetic.primeProduct) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta GeneralArithmetic.primeProduct List.brecOn List.brecOn.go GeneralArithmetic.primeProduct._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by primeProductKernelExecutable] GeneralArithmetic.primeProduct

theorem pow_add (a m n : Nat) : a^(m+n)=a^m*a^n := by
  induction n with
  | zero => exact (Nat.mul_one _).symm
  | succ n ih => exact (congrArg (fun z => z*a) ih).trans (assoc _ _ _)

theorem pow_mul (a k e : Nat) : a^(k*e)=(a^k)^e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    change a^(k*e+k)=(a^k)^e*a^k
    rw [pow_add,ih]

-- An upper bound F(j) counts the remaining choices after spending j binary-weight units.

theorem trial_sqrt_prime (p K : Nat) (lo : 2≤p) (cap : p<K*K)
    (ht : ∀ d, d<K → (2≤d ∧ d<p) → ¬d ∣ p) : Prime p := by
  refine ⟨lo,?_⟩
  intro d hd
  if h1 : d=1 then exact Or.inl h1 else
    if h2 : d=p then exact Or.inr h2 else
      obtain ⟨t,ht'⟩ := hd
      have pos := Nat.lt_of_lt_of_le (by decide : 0<2) lo
      have dt : t ∣ p := ⟨d,ht'.trans (Nat.mul_comm _ _)⟩
      have gt (a b : Nat) (e : p=a*b) (n1 : a≠1) : 2≤a := by
        cases a with
        | zero => exact False.elim ((Nat.ne_of_gt pos) (e.trans (Nat.zero_mul _)))
        | succ a => cases a with | zero => exact False.elim (n1 rfl) | succ a => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
      have small (a : Nat) (da : a ∣ p) (neq : a≠p) : a<p :=
        match Nat.eq_or_lt_of_le (divisor_le_positive pos da) with | .inl e => False.elim (neq e) | .inr l => l
      have t1 : t≠1 := fun e => h2 ((ht'.trans ((congrArg (fun v => d*v) e).trans (Nat.mul_one d))).symm)
      have tp : t≠p := by
        intro e
        have eq : d*t=1*t := ht'.symm.trans (e.symm.trans (Nat.one_mul t).symm)
        exact h1 (Nat.eq_of_mul_eq_mul_right (Nat.lt_of_lt_of_le (by decide) (gt t d (ht'.trans (Nat.mul_comm _ _)) t1)) eq)
      have hd' : d ∣ p := ⟨t,ht'⟩
      have notD := ht d
      cases Nat.lt_or_ge d K with
      | inl lt => exact False.elim (notD lt ⟨gt d t ht' h1,small d hd' h2⟩ hd')
      | inr le =>
        cases Nat.lt_or_ge t K with
        | inl lt => exact False.elim (ht t lt ⟨gt t d (ht'.trans (Nat.mul_comm _ _)) t1,small t dt tp⟩ dt)
        | inr le' => exact False.elim ((Nat.not_le_of_gt cap) (ht' ▸ Nat.mul_le_mul le le'))

def Cong (n a b : Nat) := ∃ u v, a+n*u=b+n*v

theorem cong_refl (n a : Nat) : Cong n a a := ⟨0,0,rfl⟩

theorem cong_symm {n a b : Nat} (h : Cong n a b) : Cong n b a :=
  let ⟨u,v,e⟩ := h; ⟨v,u,e.symm⟩

theorem cong_trans {n a b c : Nat} (h : Cong n a b) (k : Cong n b c) : Cong n a c := by
  obtain ⟨u,v,e⟩ := h
  obtain ⟨s,t,f⟩ := k
  refine ⟨u+s,t+v,?_⟩
  rw [Nat.mul_add,Nat.mul_add,←Nat.add_assoc,e,Nat.add_right_comm b, f,Nat.add_assoc]

private theorem mulC {n a b : Nat} (h : Cong n a b) (c : Nat) : Cong n (a*c) (b*c) := by
  obtain ⟨u,v,e⟩ := h
  refine ⟨u*c,v*c,?_⟩
  rw [←assoc,←assoc,←dist,←dist,e]

private theorem mulLC {n a b : Nat} (c : Nat) (h : Cong n a b) : Cong n (c*a) (c*b) := by
  rw [Nat.mul_comm c a,Nat.mul_comm c b];exact mulC h c

theorem cong_mul {n a b c d : Nat} (h : Cong n a b) (k : Cong n c d) :
    Cong n (a*c) (b*d) := cong_trans (mulC h c) (mulLC b k)

private theorem plusOneC {n a b : Nat} (h : Cong n a b) : Cong n (a+1) (b+1) := by
  obtain ⟨u,v,e⟩ := h
  exact ⟨u,v,by rw [Nat.add_right_comm a,Nat.add_right_comm b,e]⟩

theorem cong_of_quotient {n a b q : Nat} (h : a=b+n*q) : Cong n a b := ⟨0,q,h⟩

theorem cong_of_divisor {d n a b : Nat} (hd : d ∣ n) (h : Cong n a b) : Cong d a b := by
  obtain ⟨k,hk⟩ := hd
  obtain ⟨u,v,e⟩ := h
  exact ⟨k*u,k*v,by rw [←assoc,←assoc,←hk];exact e⟩

noncomputable def residue (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if residue n k+1=n then 0 else residue n k+1

private def residueKernelExecutable : type_of% @GeneralArithmetic.residue :=
  (show { g : type_of% @GeneralArithmetic.residue // @Eq (type_of% @GeneralArithmetic.residue) (@g) (@GeneralArithmetic.residue) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta GeneralArithmetic.residue Nat.brecOn Nat.brecOn.go GeneralArithmetic.residue._f
      rfl).val
attribute [implemented_by residueKernelExecutable] GeneralArithmetic.residue

theorem residue_spec (n : Nat) (hn : 0<n) (k : Nat) :
    residue n k < n ∧ Cong n k (residue n k) := by
  induction k with
  | zero => exact ⟨hn,cong_refl _ _⟩
  | succ k ih =>
    unfold residue
    if e : residue n k+1=n then
      rw [yesIf e]
      refine ⟨hn,cong_trans (plusOneC ih.2) ?_⟩
      rw [e];exact ⟨0,1,by rw [Nat.mul_one,Nat.zero_add];rfl⟩
    else
      rw [noIf e]
      exact ⟨match Nat.eq_or_lt_of_le ih.1 with | .inl h => False.elim (e h) | .inr h => h,plusOneC ih.2⟩

theorem pigeonhole_no_injection (n : Nat) (f : Nat → Nat) (bound : ∀ i, i≤n → f i<n)
    (inj : ∀ i j, i≤n → j≤n → f i=f j → i=j) : False := by
  induction n generalizing f with
  | zero => exact Nat.not_lt_zero _ (bound 0 (Nat.le_refl _))
  | succ n ih =>
    let terminalRow := f (n+1)
    let g := fun i => if f i=n then terminalRow else f i
    have small (i : Nat) (hi : i≤n) : f i≠terminalRow := by
      intro e
      have bad := inj i _ (Nat.le_succ_of_le hi) (Nat.le_refl _) e
      rw [bad] at hi;exact Nat.not_succ_le_self _ hi
    apply ih g
    · intro i hi
      unfold g
      if e : f i=n then
        rw [yesIf e]
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (bound (n+1) (Nat.le_refl _))) with
        | inl he => exact False.elim (small i hi (e.trans he.symm))
        | inr hl => exact hl
      else
        rw [noIf e]
        exact match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (bound i (Nat.le_succ_of_le hi))) with
          | .inl he => False.elim (e he) | .inr hl => hl
    · intro i j hi hj e
      apply inj i j (Nat.le_succ_of_le hi) (Nat.le_succ_of_le hj)
      unfold g at e
      if ai : f i=n then
        rw [yesIf ai] at e
        if aj : f j=n then exact ai.trans aj.symm else
          rw [noIf aj] at e;exact False.elim (small j hj e.symm)
      else
        rw [noIf ai] at e
        if aj : f j=n then
          rw [yesIf aj] at e;exact False.elim (small i hi e)
        else rw [noIf aj] at e;exact e

noncomputable def CertifiedFactors : List Nat → Prop
  | [] => True
  | p::ps => Prime p ∧ CertifiedFactors ps

private def CertifiedFactorsKernelExecutable : type_of% @GeneralArithmetic.CertifiedFactors :=
  (show { g : type_of% @GeneralArithmetic.CertifiedFactors // @Eq (type_of% @GeneralArithmetic.CertifiedFactors) (@g) (@GeneralArithmetic.CertifiedFactors) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta GeneralArithmetic.CertifiedFactors List.brecOn List.brecOn.go GeneralArithmetic.CertifiedFactors._f
      rw [SequenceKernelSupport.listRecForm] <;> rfl).val
attribute [implemented_by CertifiedFactorsKernelExecutable] GeneralArithmetic.CertifiedFactors

private theorem factorOccurs {a b : Nat} (ps : List Nat) (hv : a*b=(primeProduct ps))
    (all : CertifiedFactors ps) (hb : 1<b) : ∃ p, p∈ps ∧ p∣b := by
  induction ps generalizing a with
  | nil =>
    have ha : 0<a := by cases a with | zero => exact False.elim ((by decide : (0:Nat)≠1) ((Nat.zero_mul b).symm.trans hv)) | succ a => exact Nat.succ_pos _
    have le := Nat.mul_le_mul_right b ha
    rw [Nat.one_mul,hv] at le
    exact False.elim ((Nat.not_le_of_gt hb) le)
  | cons p ps ih =>
    have div : p ∣ a*b := ⟨(primeProduct ps),hv⟩
    cases prime_divides_product all.1 div with
    | inr h => exact ⟨p,List.Mem.head _,h⟩
    | inl h =>
      obtain ⟨x,hx⟩ := h
      have m : p*(x*b)=p*(primeProduct ps) := (assoc p x b).symm.trans ((congrArg (fun z => z*b) hx.symm).trans hv)
      have pp := Nat.lt_of_lt_of_le (by decide : 0<2) all.1.1
      obtain ⟨q,mem,qd⟩ := ih (Nat.eq_of_mul_eq_mul_left pp m) all.2
      exact ⟨q,List.Mem.tail _ mem,qd⟩

private theorem liftCOne {n g k : Nat} (h : Cong n (g^k) 1) (s : Nat) : Cong n (g^(k*s)) 1 := by
  induction s with
  | zero => exact cong_refl _ _
  | succ s ih =>
    rw [Nat.mul_succ,pow_add]
    exact cong_mul ih h

private theorem diffCOne {n g x y : Nat} (h : Cong n (g^(x+y)) 1) (k : Cong n (g^x) 1) :
    Cong n (g^y) 1 := by
  rw [pow_add] at h
  have m := mulC k (g^y)
  rw [Nat.one_mul] at m
  exact cong_trans (cong_symm m) h

theorem bezout_separates_order {n d r g s i j : Nat} (hd : d ∣ n) (hh : 1<d)
    (modulus : Cong n (g^s) (r+1)) (bez : n*i=1+r*j) : ¬Cong d (g^s) 1 := by
  intro one
  obtain ⟨u,v,e⟩ := cong_trans (cong_symm (cong_of_divisor hd modulus)) one
  have m : r+d*u=d*v := cancel 1 (by rw [Nat.add_right_comm r,Nat.add_comm 1 (d*v)] at e;exact e)
  have pos := Nat.lt_trans (by decide : 0<1) hh
  have rd : d∣r := divides_diff pos ((Nat.add_comm r (d*u)) ▸ (show d∣r+d*u from ⟨v,m⟩)) ⟨u,rfl⟩
  have d1 : d∣1 := divides_diff pos ((Nat.add_comm 1 (r*j)) ▸ (bez ▸ divides_transitive hd ⟨i,rfl⟩)) (divides_transitive rd ⟨j,rfl⟩)
  exact (Nat.not_le_of_gt hh) (divisor_le_positive (by decide) d1)

theorem order_factor_primality {n g L K : Nat} (ps : List Nat) (fac : CertifiedFactors ps)
    (prod : (primeProduct ps)=L) (lo : 2≤n) (cap : n<K*K) (kl : K≤L) (done : Cong n (g^L) 1)
    (guard : ∀ q, q∈ps → ∃ s, q*s=L ∧ ∀ d, d∣n → 1<d → ¬Cong d (g^s) 1) : Prime n := by
  apply trial_sqrt_prime n K lo cap
  intro d dk dd dn
  let P := fun k => Cong d (g^k) 1
  have fin : P L := cong_of_divisor dn done
  have noPeriod (e : Nat) (ep : 0<e) (small : e<L) (period : P e) : False := by
    obtain ⟨t,tl,te,periodT⟩ := euclidean_predicate_descent_core (L+e) L e rfl P fin period (fun _ _ => diffCOne)
    obtain ⟨u,hu⟩ := tl
    have ub : 1<u := by
      cases u with
      | zero => exact False.elim ((Nat.not_lt_zero _) (hu ▸ small))
      | succ u => cases u with
        | zero =>
          rw [Nat.mul_one] at hu
          exact False.elim ((Nat.not_le_of_gt small) (hu ▸ divisor_le_positive ep te))
        | succ u => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
    obtain ⟨q,mem,um⟩ := factorOccurs ps (hu.symm.trans prod.symm) fac ub
    obtain ⟨s,hs,exclude⟩ := guard q mem
    obtain ⟨h,hq⟩ := um
    have qpos : 0<q := by
      cases q with
      | zero => rw [Nat.zero_mul] at hq;exact False.elim ((Nat.not_lt_zero _) (hq ▸ ub))
      | succ q => exact Nat.succ_pos _
    have m : q*(t*h)=q*s := by rw [←assoc,Nat.mul_comm q t,assoc,←hq,←hu,hs]
    have eqn := Nat.eq_of_mul_eq_mul_left qpos m
    exact exclude d dn dd.1 (eqn ▸ liftCOne periodT h)
  let f := fun i => residue d (g^i)
  apply pigeonhole_no_injection d f (fun i _ => (residue_spec d (Nat.lt_of_lt_of_le (by decide) dd.1) _).1)
  intro i j hi hj eq
  have unequal (i j : Nat) (hi : i≤d) (hj : j≤d) (lt : i<j) (eq : f i=f j) : False := by
    obtain ⟨v,hv⟩ := Nat.le.dest lt
    have delta : i+(v+1)=j := (Nat.add_succ _ _).trans ((Nat.succ_add _ _).symm.trans hv)
    have leDelta : v+1≤j := delta ▸ Nat.le_add_left _ i
    have eSmall : v+1<L := Nat.lt_of_le_of_lt (Nat.le_trans leDelta hj) (Nat.lt_of_lt_of_le dk kl)
    have il : i≤L := Nat.le_trans hi (Nat.le_of_lt (Nat.lt_of_lt_of_le dk kl))
    obtain ⟨z,hz⟩ := Nat.le.dest il
    have dpos := Nat.lt_of_lt_of_le (by decide : 0<2) dd.1
    have ri : Cong d (g^i) (f i) := (residue_spec d dpos (g^i)).2
    have rj : Cong d (g^j) (f j) := (residue_spec d dpos (g^j)).2
    rw [eq] at ri
    have eqpow := cong_trans ri (cong_symm rj)
    have eqmul := mulC eqpow (g^z)
    rw [←pow_add,←pow_add,hz,←delta,Nat.add_right_comm i,hz] at eqmul
    exact noPeriod (v+1) (Nat.succ_pos _) eSmall (diffCOne (cong_trans (cong_symm eqmul) fin) fin)
  cases Nat.lt_trichotomy i j with
  | inl lt => exact False.elim (unequal i j hi hj lt eq)
  | inr z => cases z with
    | inl e => exact e
    | inr lt => exact False.elim (unequal j i hj hi lt eq.symm)

theorem least_witness_bounded (P : Nat → Prop) (d : ∀ j, Decidable (P j)) (k : Nat) :
    (∀ j, j≤k → ¬P j) ∨ ∃ p, P p ∧ p≤k ∧ ∀ j, j<p → ¬P j := by
  induction k with
  | zero =>
    cases d 0 with
    | isTrue yes => exact Or.inr ⟨0,yes,Nat.le_refl _,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | isFalse no => exact Or.inl (fun j hj => (Nat.eq_zero_of_le_zero hj) ▸ no)
  | succ k ih =>
    cases ih with
    | inr hit =>
      obtain ⟨p,hp,le,minimal⟩ := hit
      exact Or.inr ⟨p,hp,Nat.le_succ_of_le le,minimal⟩
    | inl none =>
      cases d (k+1) with
      | isTrue yes => exact Or.inr ⟨k+1,yes,Nat.le_refl _, fun j hj => none j (Nat.le_of_lt_succ hj)⟩
      | isFalse no => exact Or.inl (fun j hj => match Nat.lt_or_eq_of_le hj with
        | .inl lt => none j (Nat.le_of_lt_succ lt)
        | .inr eq => eq ▸ no)

theorem exists_prime_factor (n : Nat) (hn : 2≤n) : ∃ p, Prime p ∧ p ∣ n := by
  let P := fun j => 2≤j ∧ j ∣ n
  let d (j : Nat) : Decidable (P j) := by unfold P; letI := divides_decidable j n; infer_instance
  cases least_witness_bounded P d n with
  | inl none => exact False.elim (none n (Nat.le_refl _) ⟨hn,1,(Nat.mul_one n).symm⟩)
  | inr hit =>
    obtain ⟨p,⟨hp,hd⟩,_,minimal⟩ := hit
    refine ⟨p,⟨hp,?_⟩,hd⟩
    intro j hj
    cases Nat.lt_or_eq_of_le (divisor_le_positive (Nat.lt_of_lt_of_le (by decide : 0<2) hp) hj) with
    | inr eq => exact Or.inr eq
    | inl lt =>
      cases j with
      | zero =>
        obtain ⟨v,hv⟩ := hj
        exact False.elim ((Nat.not_le_of_gt (by decide : 0<2)) ((hv.trans (Nat.zero_mul _)) ▸ hp))
      | succ j => cases j with
        | zero => exact Or.inl rfl
        | succ j => exact False.elim (minimal _ lt ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)),divides_transitive hj hd⟩)

def exists_bounded_decidable (P : Nat → Prop) (dec : ∀ j, Decidable (P j)) (k : Nat) :
    Decidable (∃ j, j≤k ∧ P j) := by
  induction k with
  | zero =>
    cases dec 0 with
    | isTrue h => exact isTrue ⟨0,Nat.le_refl _,h⟩
    | isFalse h => exact isFalse (fun ⟨j,hj,hp⟩ => h ((Nat.eq_zero_of_le_zero hj) ▸ hp))
  | succ k ih =>
    cases ih with
    | isTrue h => exact isTrue (match h with | ⟨i,hi,hp⟩ => ⟨i,Nat.le_succ_of_le hi,hp⟩)
    | isFalse h =>
      cases dec (k+1) with
      | isTrue yes => exact isTrue ⟨_,Nat.le_refl _,yes⟩
      | isFalse no => exact isFalse (fun ⟨i,hi,hp⟩ => match Nat.lt_or_eq_of_le hi with
          | .inl s => h ⟨i,Nat.le_of_lt_succ s,hp⟩ | .inr e => no (e ▸ hp))

theorem pigeonhole_nat (n : Nat) (f : Nat → Nat) (bounds : ∀ i, i≤n → f i<n) :
    ∃ i, i≤n ∧ ∃ j, j≤n ∧ i≠j ∧ f i=f j := by
  let P := fun i => ∃ j, j≤n ∧ i≠j ∧ f i=f j
  let dec (i : Nat) : Decidable (P i) := exists_bounded_decidable _ (fun _ => inferInstance) n
  cases exists_bounded_decidable P dec n with
  | isTrue h => exact h
  | isFalse h =>
    exact False.elim (pigeonhole_no_injection n f bounds (fun i j hi hj eq => by
      cases Nat.decEq i j with
      | isTrue e => exact e
      | isFalse ne => exact False.elim (h ⟨i,hi,j,hj,ne,eq⟩)))

theorem pocklington_factor_witness {n g F r K : Nat} (factors : List Nat) (hf : CertifiedFactors factors)
    (product : primeProduct factors=F) (lo : 2≤n) (cap : n<K*K) (size : K≤F)
    (fermat : Cong n (g^(r*F)) 1)
    (check : ∀ q, q∈factors → ∃ s, q*s=F ∧ ∃ t i j,
      Cong n (g^(r*s)) (t+1) ∧ n*i=1+t*j) : Prime n := by
  apply order_factor_primality (g:=g^r) factors hf product lo cap size
  · exact pow_mul g r F ▸ fermat
  · intro q hq
    obtain ⟨s,eq,t,i,j,h,b⟩ := check q hq
    exact ⟨s,eq,fun d dn hd => bezout_separates_order dn hd (pow_mul g r s ▸ h) b⟩

noncomputable def twos : Nat → List Nat
  | 0 => []
  | k+1 => 2 :: twos k

private def twosKernelExecutable : type_of% @GeneralArithmetic.twos :=
  (show { g : type_of% @GeneralArithmetic.twos // @Eq (type_of% @GeneralArithmetic.twos) (@g) (@GeneralArithmetic.twos) } from by
    refine ⟨?_, ?_⟩
    case refine_2 =>
      delta GeneralArithmetic.twos Nat.brecOn Nat.brecOn.go GeneralArithmetic.twos._f
      rfl).val
attribute [implemented_by twosKernelExecutable] GeneralArithmetic.twos

end GeneralArithmetic

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
noncomputable section

/- Erdős 493. Schinzel's product-minus-sum problem. -/
namespace Erdos493

private theorem dropRight (a : Nat) : ∀ b, (a+b)-b=a
  | 0 => rfl
  | b+1 => by rw [Nat.add_succ,Nat.succ_sub_succ,dropRight]
end Erdos493

end

-- Main results below
namespace Erdos493
namespace Layout
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
noncomputable section
open WordRecoveryBasis GeneralArithmetic
/- Binary traces for order certificates. Only small residues, never unbounded powers, are reduced. -/
def powerIndex : List Bool → Nat
  | [] => 0
  | b::u => if b then powerIndex u+powerIndex u+1 else powerIndex u+powerIndex u

def smallPower (n g : Nat) : List Bool → Nat
  | [] => 1
  | b::u =>
    let z := smallPower n g u
    if b then z*z*g % n else z*z % n

theorem take_mod (n a : Nat) (h : 0<n) : Cong n a (a%n) := by
  obtain ⟨k,e⟩ := rebuild h a
  exact cong_of_quotient (q:=k) (e.symm.trans (by rw [Nat.mul_comm k]))

theorem power_trace {n : Nat} (h : 0<n) (g : Nat) (u : List Bool) :
    Cong n (g^powerIndex u) (smallPower n g u) := by
  induction u with
  | nil => exact cong_refl _ _
  | cons b u ih =>
    cases b
    · change Cong n (g^(powerIndex u+powerIndex u)) (_%n)
      rw [pow_add]
      exact cong_trans (cong_mul ih ih) (take_mod _ _ h)
    · change Cong n (g^(powerIndex u+powerIndex u+1)) (_%n)
      rw [Nat.pow_succ,pow_add]
      exact cong_trans (cong_mul (cong_mul ih ih) (cong_refl _ _)) (take_mod _ _ h)

theorem power_certificate {n g k v : Nat} (u : List Bool) (h : 0<n)
    (index : powerIndex u=k) (answer : smallPower n g u=v) : Cong n (g^k) v := by
  rw [←index,←answer]
  exact power_trace h g u

theorem divides_remainder {n d : Nat} (pos : 0<d) (h : d∣n) : n%d=0 := by
  obtain ⟨t,rfl⟩ := h
  have e := periods 0 t d pos
  rw [Nat.zero_add,Nat.mul_comm,modSmall pos] at e
  exact e

def checkBefore (n : Nat) : Nat → Bool
  | 0 => true
  | k+1 => if k≤1 then true else if n%k=0 then false else checkBefore n k

def NoSmaller (n t : Nat) : Prop := ∀ d, d∣n → 2≤d → t≤d

theorem checked (n t : Nat) (ok : checkBefore n t = true) : NoSmaller n t := by
  intro d h hd
  induction t with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [checkBefore] at ok
    split at ok
    next s => exact Nat.le_trans (Nat.succ_le_succ s) hd
    next =>
      split at ok
      next => cases ok
      next e =>
        apply Nat.lt_of_le_of_ne (ih ok)
        intro r;subst k
        exact e (divides_remainder (Nat.lt_of_lt_of_le (by decide : 0<2) hd) h)

theorem small_trial {p k : Nat} (low : 2≤p) (s : p<k*k)
    (t : checkBefore p k=true) : Prime p :=
  trial_sqrt_prime p k low s (fun d j hd e => Nat.not_le_of_gt j (checked _ _ t d e hd.1))

theorem prime_separates {p x : Nat} (h : Prime p) (e : x≤p) : NoSmaller p x := by
  intro d f hd
  cases h.2 _ f with
  | inl z => rw [z] at hd; exact False.elim (Nat.not_le_of_gt (by decide : 1<2) hd)
  | inr z => rw [z];exact e

theorem multiply_barrier {a b k : Nat} (u : NoSmaller a k) (v : NoSmaller b k) :
    NoSmaller (a*b) k := by
  intro d h l
  obtain ⟨p,hp,f⟩ := exists_prime_factor d l
  have le : k≤p := by
    cases prime_divides_product hp (divides_transitive f h) with
    | inl s => exact u p s hp.1
    | inr s => exact v p s hp.1
  exact Nat.le_trans le (divisor_le_positive (Nat.lt_of_lt_of_le (by decide : 0<2) l) f)

theorem traced_order {n g F r K : Nat} (factors : List Nat) (hf : CertifiedFactors factors)
    (product : primeProduct factors=F) (lo : 2≤n) (cap : n<K*K) (size : K≤F)
    (u : List Bool) (index : powerIndex u=r*F) (fermat : smallPower n g u=1)
    (check : ∀ q, q∈factors → ∃ s, q*s=F ∧ ∃ t i j, (∃ v, powerIndex v=r*s ∧ smallPower n g v=t+1) ∧
        n*i=1+t*j) : Prime n := by
  have pos := Nat.lt_of_lt_of_le (by decide : 0<2) lo
  apply pocklington_factor_witness (g:=g) (r:=r) factors hf product lo cap size
  · exact power_certificate u pos index fermat
  · intro q e
    obtain ⟨s,a,t,i,j,⟨v,h,b⟩,c⟩ := check q e
    exact ⟨s,a,t,i,j,power_certificate v pos h b,c⟩

theorem verified827 : Prime 827 := by
  exact small_trial (k:=29) (by decide) (by decide) rfl

theorem verified1231 : Prime 1231 := by
  exact small_trial (k:=36) (by decide) (by decide) rfl

theorem verified278207 : Prime 278207 := by
  refine traced_order (g:=2) (F:=1231) (r:=226) (K:=528)
    [1231] ⟨verified1231,trivial⟩ rfl (by decide) (by decide) (by decide)
    [false,true,true,true,true,true,false,true,false,true,true,true,true,true,false,false,false,false,true] rfl rfl ?_
  intro q h
  cases h with
  | head =>
    exact ⟨1,rfl,109142,105767,269604,
      ⟨[false,true,false,false,false,true,true,true],rfl,rfl⟩,rfl⟩
  | tail _ h => cases h

theorem verified3894899 : Prime 3894899 := by
  refine traced_order (g:=2) (F:=278207) (r:=14) (K:=1974)
    [278207] ⟨verified278207,trivial⟩ rfl (by decide) (by decide) (by decide)
    [false,true,false,false,true,true,true,false,false,true,true,true,false,true,true,false,true,true,false,true,true,true] rfl rfl ?_
  intro q h
  cases h with
  | head =>
    exact ⟨1,rfl,16383,3935,935508,
      ⟨[false,true,true,true],rfl,rfl⟩,rfl⟩
  | tail _ h => cases h

theorem verified613 : Prime 613 := by
  exact small_trial (k:=25) (by decide) (by decide) rfl

theorem verified116471 : Prime 116471 := by
  refine traced_order (g:=2) (F:=613) (r:=190) (K:=342)
    [613] ⟨verified613,trivial⟩ rfl (by decide) (by decide) (by decide)
    [false,true,true,false,true,true,true,true,false,true,true,false,false,false,true,true,true] rfl rfl ?_
  intro q h
  cases h with
  | head =>
    exact ⟨1,rfl,3629,2243,71988,
      ⟨[false,true,true,true,true,true,false,true],rfl,rfl⟩,rfl⟩
  | tail _ h => cases h

theorem verified5726879071 : Prime 5726879071 := by
  refine traced_order (g:=2) (F:=116471) (r:=49170) (K:=75677)
    [116471] ⟨verified116471,trivial⟩ rfl (by decide) (by decide) (by decide)
    [false,true,true,true,true,false,true,false,true,false,true,true,true,true,false,false,true,false,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true] rfl rfl ?_
  intro q h
  cases h with
  | head =>
    exact ⟨1,rfl,1857131212,463288019,1428652129,
      ⟨[false,true,false,false,true,false,false,false,false,false,false,false,false,false,true,true],rfl,rfl⟩,rfl⟩
  | tail _ h => cases h

theorem verified43 : Prime 43 := by
  exact small_trial (k:=7) (by decide) (by decide) rfl

theorem verified5 : Prime 5 := by
  exact small_trial (k:=3) (by decide) (by decide) rfl

theorem verified32251 : Prime 32251 := by
  refine traced_order (g:=3) (F:=215) (r:=150) (K:=180)
    [43, 5] ⟨verified43,verified5,trivial⟩ rfl (by decide) (by decide) (by decide)
    [false,true,false,true,true,true,true,true,true,false,true,true,true,true,true] rfl rfl ?_
  intro q h
  cases h with
  | head =>
    exact ⟨5,rfl,6493,3914,19441,
      ⟨[false,true,true,true,false,true,true,true,false,true],rfl,rfl⟩,rfl⟩
  | tail _ h =>
  cases h with
  | head =>
    exact ⟨43,rfl,10973,9741,28630,
      ⟨[false,true,false,false,true,true,false,false,true,false,false,true,true],rfl,rfl⟩,rfl⟩
  | tail _ h => cases h

theorem verified139646831 : Prime 139646831 := by
  refine traced_order (g:=2) (F:=32251) (r:=4330) (K:=11818)
    [32251] ⟨verified32251,trivial⟩ rfl (by decide) (by decide) (by decide)
    [false,true,true,true,false,true,true,false,true,true,true,false,true,false,true,true,false,true,false,false,true,false,true,false,false,false,false,true] rfl rfl ?_
  intro q h
  cases h with
  | head =>
    exact ⟨1,rfl,97930812,69597539,99244309,
      ⟨[false,true,false,true,false,true,true,true,false,false,false,false,true],rfl,rfl⟩,rfl⟩
  | tail _ h => cases h

theorem verified367 : Prime 367 := by
  exact small_trial (k:=20) (by decide) (by decide) rfl

theorem verified16883 : Prime 16883 := by
  refine traced_order (g:=2) (F:=367) (r:=46) (K:=130)
    [367] ⟨verified367,trivial⟩ rfl (by decide) (by decide) (by decide)
    [false,true,false,false,true,true,true,true,true,false,false,false,false,false,true] rfl rfl ?_
  intro q h
  cases h with
  | head =>
    exact ⟨1,rfl,16797,6836,6871,
      ⟨[false,true,true,true,false,true],rfl,rfl⟩,rfl⟩
  | tail _ h => cases h

theorem verified337661 : Prime 337661 := by
  refine traced_order (g:=2) (F:=16883) (r:=20) (K:=582)
    [16883] ⟨verified16883,trivial⟩ rfl (by decide) (by decide) (by decide)
    [false,false,true,true,true,true,true,true,false,true,true,false,false,true,false,false,true,false,true] rfl rfl ?_
  intro q h
  cases h with
  | head =>
    exact ⟨1,rfl,35592,25637,243218,
      ⟨[false,false,true,false,true],rfl,rfl⟩,rfl⟩
  | tail _ h => cases h

theorem verified53350439 : Prime 53350439 := by
  refine traced_order (g:=2) (F:=337661) (r:=158) (K:=7305)
    [337661] ⟨verified337661,trivial⟩ rfl (by decide) (by decide) (by decide)
    [false,true,true,false,false,true,false,false,false,false,false,false,true,false,false,false,false,true,true,true,false,true,false,false,true,true] rfl rfl ?_
  intro q h
  cases h with
  | head =>
    exact ⟨1,rfl,52432508,7967827,8107319,
      ⟨[false,true,true,true,true,false,false,true],rfl,rfl⟩,rfl⟩
  | tail _ h => cases h

theorem verified66047843483 : Prime 66047843483 := by
  refine traced_order (g:=2) (F:=53350439) (r:=1238) (K:=256998)
    [53350439] ⟨verified53350439,trivial⟩ rfl (by decide) (by decide) (by decide)
    [false,true,false,true,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,false,false,false,true,true,false,false,false,false,false,true,true,false,true,true,true,true] rfl rfl ?_
  intro q h
  cases h with
  | head =>
    exact ⟨1,rfl,52433415536,4220574275,5316453759,
      ⟨[false,true,true,false,true,false,true,true,false,false,true],rfl,rfl⟩,rfl⟩
  | tail _ h => cases h

theorem verified132095686967 : Prime 132095686967 := by
  refine traced_order (g:=2) (F:=66047843483) (r:=2) (K:=363450)
    [66047843483] ⟨verified66047843483,trivial⟩ rfl (by decide) (by decide) (by decide)
    [false,true,true,false,true,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,false,false,false,true,true,false,false,false,false,false,true,true,false,true,true,true,true] rfl rfl ?_
  intro q h
  cases h with
  | head =>
    exact ⟨1,rfl,3,2,88063791311,
      ⟨[false,true],rfl,rfl⟩,rfl⟩
  | tail _ h => cases h

theorem verified41 : Prime 41 := by
  exact small_trial (k:=7) (by decide) (by decide) rfl

theorem verified11071 : Prime 11071 := by
  refine traced_order (g:=2) (F:=205) (r:=54) (K:=106)
    [41, 5] ⟨verified41,verified5,trivial⟩ rfl (by decide) (by decide) (by decide)
    [false,true,true,true,true,true,false,false,true,true,false,true,false,true] rfl rfl ?_
  intro q h
  cases h with
  | head =>
    exact ⟨5,rfl,10795,3481,3570,
      ⟨[false,true,true,true,false,false,false,false,true],rfl,rfl⟩,rfl⟩
  | tail _ h =>
  cases h with
  | head =>
    exact ⟨41,rfl,7036,1463,2302,
      ⟨[false,true,true,false,false,true,false,true,false,false,false,true],rfl,rfl⟩,rfl⟩
  | tail _ h => cases h

theorem verified419 : Prime 419 := by
  exact small_trial (k:=21) (by decide) (by decide) rfl

theorem verified7 : Prime 7 := by
  exact small_trial (k:=3) (by decide) (by decide) rfl

theorem verified211177 : Prime 211177 := by
  refine traced_order (g:=2) (F:=2933) (r:=72) (K:=460)
    [419, 7] ⟨verified419,verified7,trivial⟩ rfl (by decide) (by decide) (by decide)
    [false,false,false,true,false,true,true,true,false,false,false,true,true,true,false,false,true,true] rfl rfl ?_
  intro q h
  cases h with
  | head =>
    exact ⟨7,rfl,136757,105236,162503,
      ⟨[false,false,false,true,true,true,true,true,true],rfl,rfl⟩,rfl⟩
  | tail _ h =>
  cases h with
  | head =>
    exact ⟨419,rfl,208151,101324,102797,
      ⟨[false,false,false,true,true,false,true,true,true,false,true,false,true,true,true],rfl,rfl⟩,rfl⟩
  | tail _ h => cases h

theorem verified844709 : Prime 844709 := by
  refine traced_order (g:=2) (F:=211177) (r:=4) (K:=920)
    [211177] ⟨verified211177,trivial⟩ rfl (by decide) (by decide) (by decide)
    [false,false,true,false,false,true,false,true,true,true,false,false,false,true,true,true,false,false,true,true] rfl rfl ?_
  intro q h
  cases h with
  | head =>
    exact ⟨1,rfl,15,14,788395,
      ⟨[false,false,true],rfl,rfl⟩,rfl⟩
  | tail _ h => cases h

theorem verified5851 : Prime 5851 := by
  exact small_trial (k:=77) (by decide) (by decide) rfl

theorem verified58511 : Prime 58511 := by
  refine traced_order (g:=2) (F:=5851) (r:=10) (K:=242)
    [5851] ⟨verified5851,trivial⟩ rfl (by decide) (by decide) (by decide)
    [false,true,true,true,false,false,false,true,false,false,true,false,false,true,true,true] rfl rfl ?_
  intro q h
  cases h with
  | head =>
    exact ⟨1,rfl,1023,578,33059,
      ⟨[false,true,false,true],rfl,rfl⟩,rfl⟩
  | tail _ h => cases h

theorem verified117023 : Prime 117023 := by
  refine traced_order (g:=2) (F:=58511) (r:=2) (K:=343)
    [58511] ⟨verified58511,trivial⟩ rfl (by decide) (by decide) (by decide)
    [false,true,true,true,true,false,false,false,true,false,false,true,false,false,true,true,true] rfl rfl ?_
  intro q h
  cases h with
  | head =>
    exact ⟨1,rfl,3,2,78015,
      ⟨[false,true],rfl,rfl⟩,rfl⟩
  | tail _ h => cases h

theorem verified1972539689 : Prime 1972539689 := by
  refine traced_order (g:=2) (F:=117023) (r:=16856) (K:=44414)
    [117023] ⟨verified117023,trivial⟩ rfl (by decide) (by decide) (by decide)
    [false,false,false,true,false,true,false,false,true,false,false,false,true,false,false,true,false,true,false,false,true,false,false,true,true,false,true,false,true,true,true] rfl rfl ?_
  intro q h
  cases h with
  | head =>
    exact ⟨1,rfl,485179804,343910597,1398197733,
      ⟨[false,false,false,true,true,false,true,true,true,false,false,false,false,false,true],rfl,rfl⟩,rfl⟩
  | tail _ h => cases h

theorem verified73 : Prime 73 := by
  exact small_trial (k:=9) (by decide) (by decide) rfl

theorem verified15331 : Prime 15331 := by
  refine traced_order (g:=2) (F:=511) (r:=30) (K:=124)
    [73, 7] ⟨verified73,verified7,trivial⟩ rfl (by decide) (by decide) (by decide)
    [false,true,false,false,false,true,true,true,true,true,false,true,true,true] rfl rfl ?_
  intro q h
  cases h with
  | head =>
    exact ⟨7,rfl,7852,4547,8878,
      ⟨[false,true,false,false,true,false,true,true],rfl,rfl⟩,rfl⟩
  | tail _ h =>
  cases h with
  | head =>
    exact ⟨73,rfl,5885,3021,7870,
      ⟨[false,true,true,true,false,false,false,true,false,false,false,true],rfl,rfl⟩,rfl⟩
  | tail _ h => cases h

theorem verified2131 : Prime 2131 := by
  exact small_trial (k:=47) (by decide) (by decide) rfl

theorem verified5594472617641 : Prime 5594472617641 := by
  refine traced_order (g:=2) (F:=32670361) (r:=171240) (K:=2365264)
    [15331, 2131] ⟨verified15331,verified2131,trivial⟩ rfl (by decide) (by decide) (by decide)
    [false,false,false,true,false,true,false,true,false,true,true,false,true,false,false,true,true,false,true,true,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,false,true,false,false,false,true,false,true] rfl rfl ?_
  intro q h
  cases h with
  | head =>
    exact ⟨2131,rfl,1852426820962,805533936409,2432774940864,
      ⟨[false,false,false,true,true,true,false,false,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,false,true,false,true],rfl,rfl⟩,rfl⟩
  | tail _ h =>
  cases h with
  | head =>
    exact ⟨15331,rfl,1346892610174,881435800009,3661144481832,
      ⟨[false,false,false,true,true,true,false,true,true,false,false,true,true,false,false,true,false,true,false,true,true,true,true,false,false,false,true,true,true,false,false,true],rfl,rfl⟩,rfl⟩
  | tail _ h => cases h

theorem verified18446744073709551557 : Prime 18446744073709551557 := by
  refine traced_order (g:=2) (F:=5594472617641) (r:=3297316) (K:=4294967296)
    [5594472617641] ⟨verified5594472617641,trivial⟩ rfl (by decide) (by decide) (by decide)
    [false,false,true,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] rfl rfl ?_
  intro q h
  cases h with
  | head =>
    exact ⟨1,rfl,11493017446059487015,10310109627730547523,16548130599057116354,
      ⟨[false,false,true,false,false,true,false,false,false,false,false,false,true,false,true,false,false,true,false,false,true,true],rfl,rfl⟩,rfl⟩
  | tail _ h => cases h

theorem large_jump33 : NoSmaller 18446744073709551583 827 :=
  (multiply_barrier (prime_separates verified827 (by decide : 827 ≤ 827)) (multiply_barrier (prime_separates verified3894899 (by decide : 827 ≤ 3894899)) (prime_separates verified5726879071 (by decide : 827 ≤ 5726879071))))

theorem large_jump39 : NoSmaller 18446744073709551577 139646831 :=
  (multiply_barrier (prime_separates verified139646831 (by decide : 139646831 ≤ 139646831)) (prime_separates verified132095686967 (by decide : 139646831 ≤ 132095686967)))

theorem large_jump45 : NoSmaller 18446744073709551571 11071 :=
  (multiply_barrier (prime_separates verified11071 (by decide : 11071 ≤ 11071)) (multiply_barrier (prime_separates verified844709 (by decide : 11071 ≤ 844709)) (prime_separates verified1972539689 (by decide : 11071 ≤ 1972539689))))

theorem large_jump59 : NoSmaller 18446744073709551557 18446744073709551557 :=
  (prime_separates verified18446744073709551557 (by decide : 18446744073709551557 ≤ 18446744073709551557))

/- The original uses unrestricted integers. Keep the signs and full operator order. -/
def ProductMinus (a b n : Nat) : Prop :=
  2 ≤ a ∧ 2 ≤ b ∧ a*b=n+(a+b)

def Possible (A B n : Nat) : Prop :=
  ∃ a b, a ≤ A ∧ b ≤ B ∧ ProductMinus a b n

def Full (m A B : Nat) : Prop := ∀ n, n<m → Possible A B n

theorem erase_suffix {c a b : Nat} (e : a+c=b+c) : a=b := by
  induction c with
  | zero => exact e
  | succ c ih => exact ih (Nat.succ.inj e)

theorem erase_prefix {c a b : Nat} (e : c+a=c+b) : a=b :=
  erase_suffix (c:=c) ((Nat.add_comm _ _).trans (e.trans (Nat.add_comm _ _)))

theorem at_least {n a : Nat} (h : a ≤ n) : ∃ t, n=t+a :=
  ⟨n-a,(putBack h).symm⟩

theorem factor_formula (x y : Nat) :
    (x+1)*(y+1)+1=x*y+((x+1)+(y+1)) := by
  rw [Nat.mul_succ,Nat.succ_mul,Nat.add_assoc (x*y),Nat.add_comm y,
      Nat.add_assoc, Nat.add_assoc]

theorem factors_iff (x y n : Nat) :
    ProductMinus (x+1) (y+1) n ↔ 0<x ∧ 0<y ∧ x*y=n+1 := by
  constructor
  · rintro ⟨u,v,e⟩
    refine ⟨Nat.le_of_succ_le_succ u,Nat.le_of_succ_le_succ v,?_⟩
    apply erase_suffix (c:=(x+1)+(y+1))
    rw [←factor_formula,e,Nat.add_right_comm]
  · rintro ⟨u,v,e⟩
    refine ⟨Nat.succ_le_succ u,Nat.succ_le_succ v,?_⟩
    apply erase_suffix (c:=1)
    rw [factor_formula,e,Nat.add_right_comm n]

theorem representation (a b n : Nat) : ProductMinus a b n ↔
    ∃ x y, a=x+1 ∧ b=y+1 ∧ 0<x ∧ 0<y ∧ x*y=n+1 := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := at_least (Nat.le_trans (by decide : 1≤2) h.1)
    obtain ⟨y,hy⟩ := at_least (Nat.le_trans (by decide : 1≤2) h.2.1)
    subst a;subst b
    exact ⟨x,y,rfl,rfl,(factors_iff x y n).mp h⟩
  · rintro ⟨x,y,rfl,rfl,e⟩
    exact (factors_iff _ _ _).mpr e

theorem unbounded_pair (n : Nat) : ProductMinus 2 (n+2) n :=
  (factors_iff 1 (n+1) n).mpr ⟨by decide,Nat.zero_lt_succ _,Nat.one_mul _⟩

theorem positive_difference (n t : Nat) : Int.subNatNat (n+t) t=Int.ofNat n := by
  have z : t-(n+t)=0 := by
    induction t with
    | zero => exact Nat.zero_sub _
    | succ t ih => exact (Nat.succ_sub_succ _ _).trans ih
  unfold Int.subNatNat
  rw [z,subTail]

theorem read_difference (n t : Nat) : (↑(n+t) : Int) - ↑t = Int.ofNat n := by
  cases t with
  | zero => rfl
  | succ t => exact positive_difference n (t+1)

def twoPorts (a b : Nat) (i : Fin 2) : Int := Int.ofNat (if i.val=0 then a else b)

def Evaluates (f : Fin 2 → Int) (n : Int) : Prop :=
  (∀ i, 2 ≤ f i) ∧ ((List.ofFn f).foldr (· * ·) 1) - (List.ofFn f).sum = n

theorem legacy_read {a b n : Nat} (s : ProductMinus a b n) :
    Evaluates (twoPorts a b) (Int.ofNat n) := by
  constructor
  · intro i
    unfold twoPorts
    split
    · obtain ⟨x,hx⟩ := at_least s.1
      subst a
      change Int.NonNeg (Int.subNatNat (x+2) 2);rw [positive_difference];exact .mk _
    · obtain ⟨x,hx⟩ := at_least s.2.1
      subst b
      change Int.NonNeg (Int.subNatNat (x+2) 2);rw [positive_difference];exact .mk _
  · change (↑(a*(b*1)) : Int) - ↑(a+(b+0))=Int.ofNat n
    rw [Nat.mul_one,s.2.2]
    exact read_difference n _

theorem two_ports_suffice (n : Int) (hn : 0 ≤ n) : ∃ f, Evaluates f n := by
  cases n with
  | negSucc x => change Int.NonNeg (Int.negSucc x) at hn;cases hn
  | ofNat m => exact ⟨_,legacy_read (unbounded_pair m)⟩

theorem original_goal :
    ∃ k : Nat, ∃ N : Int, ∀ n : Int, N ≤ n → ∃ a : Fin k → Int,
      (∀ i, 2 ≤ a i) ∧ ((List.ofFn a).foldr (· * ·) 1) - (List.ofFn a).sum = n :=
  ⟨2,0,two_ports_suffice⟩

theorem large_input (N : Int) : ∃ t : Nat, N ≤ Int.ofNat (2+t) := by
  cases N with
  | negSucc x => exact ⟨0,Int.NonNeg.mk _⟩
  | ofNat x =>
    refine ⟨x,?_⟩
    change Int.NonNeg ((↑(2+x) : Int)-↑x)
    rw [read_difference]
    exact .mk _

theorem single_yield (a : Int) : a*1-(a+0)=0 := by
  rw [Int.add_zero]
  cases a with
  | ofNat x =>
    change Int.ofNat (x*1) - Int.ofNat x=0
    rw [Nat.mul_one]
    have h := read_difference 0 x
    rw [Nat.zero_add] at h
    exact h
  | negSucc x =>
    change Int.negOfNat ((x+1)*1) - Int.negSucc x=0
    rw [Nat.mul_one]
    have h := positive_difference 0 (x+1)
    rw [Nat.zero_add] at h
    exact h

theorem no_shorter : ¬∃ k : Nat, k<2 ∧ ∃ N : Int, ∀ n : Int, N≤n →
    ∃ f : Fin k → Int, ((List.ofFn f).foldr (· * ·) 1) - (List.ofFn f).sum = n := by
  rintro ⟨k,small,N,h⟩
  obtain ⟨t,up⟩ := large_input N
  obtain ⟨a,ha⟩ := h _ up
  rw [Nat.add_comm] at ha
  cases k with
  | zero =>
    change Int.ofNat 1=Int.ofNat (t+2) at ha
    have e : 2≤t+2 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
    rw [← Int.ofNat.inj ha] at e
    exact Nat.not_le_of_gt (by decide : 1<2) e
  | succ k =>
    cases k with
    | zero =>
      let i : Fin 1 := ⟨0,Nat.le_refl 1⟩
      change a i*1-(a i+0)=Int.ofNat (t+2) at ha
      rw [single_yield] at ha
      have e : 1≤t+2 := Nat.succ_le_succ (Nat.zero_le _)
      change Int.ofNat 0=Int.ofNat (t+2) at ha
      rw [← Int.ofNat.inj ha] at e
      exact Nat.not_le_of_gt (by decide : 0<1) e
    | succ t => exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) small)

abbrev U := UInt64
abbrev M : Nat := 18446744073709551616
abbrev P : Nat := 18446744073709551557

theorem word_bound (w : U) : w.toNat<M := UInt64.toNat_lt w

theorem short_lower {d n a b : Nat} (minimal : NoSmaller (n+1) d)
    (board : ProductMinus a b n) : n+2≤b ∨ d+1≤a := by
  obtain ⟨x,y,rfl,rfl,hx,_,e⟩ := (representation _ _ _).mp board
  cases Nat.decEq x 1 with
  | isTrue t => rw [t,Nat.one_mul] at e;rw [e];exact Or.inl (Nat.le_refl _)
  | isFalse t =>
    have lo : 2≤x := Nat.lt_of_le_of_ne hx (fun h => t h.symm)
    exact Or.inr (Nat.succ_le_succ (minimal x ⟨y,e.symm⟩ lo))

theorem either_edge {A B d n : Nat} (g : Possible A B n) (h : NoSmaller (n+1) d) :
    n+2≤B ∨ d+1≤A := by
  obtain ⟨_,_,a,b,u⟩ := g
  cases short_lower h u with
  | inl v => exact Or.inl (Nat.le_trans v b)
  | inr v => exact Or.inr (Nat.le_trans v a)

/- Exact bounds when the shorter side is configured first. -/
def Edges (A B : Nat) : Prop :=
  18446744073709551558≤B ∧ 4≤A ∧
  (18446744073709551614≤B ∨ 14≤A) ∧
  (18446744073709551602≤B ∨ 54≤A) ∧
  (18446744073709551584≤B ∨ 828≤A) ∧
  (18446744073709551578≤B ∨ 139646832≤A)

def Six (A B : Nat) : Prop :=
  Possible A B 18446744073709551556 ∧ Possible A B 18446744073709551614 ∧
  Possible A B 18446744073709551612 ∧ Possible A B 18446744073709551600 ∧
  Possible A B 18446744073709551582 ∧ Possible A B 18446744073709551576

theorem six_required {A B : Nat} (ok : Full M A B) : Six A B :=
  ⟨ok _ (by decide),ok _ (by decide),ok _ (by decide),
   ok _ (by decide),ok _ (by decide),ok _ (by decide)⟩

theorem bounds_of_six {A B : Nat} (order : A≤B) (small : B<M) (s : Six A B) : Edges A B := by
  obtain ⟨p,q,r,t,u,v⟩ := s
  refine ⟨?_,?_,either_edge r (checked _ _ rfl),either_edge t (checked _ _ rfl),
    either_edge u large_jump33,either_edge v large_jump39⟩
  · cases either_edge p large_jump59 with
    | inl e => exact e
    | inr e => exact Nat.le_trans e order
  · cases either_edge q (checked _ 3 rfl) with
    | inl e => exact False.elim (Nat.not_le_of_gt small e)
    | inr e => exact e

def MinimalBox (A B : Nat) : Prop :=
  (A=4 ∧ B=18446744073709551614) ∨
  (A=14 ∧ B=18446744073709551602) ∨
  (A=54 ∧ B=18446744073709551584) ∨
  (A=828 ∧ B=18446744073709551578) ∨
  (A=139646832 ∧ B=18446744073709551558)

theorem one_of_five {A B : Nat} (e : Edges A B) :
    ∃ a b, MinimalBox a b ∧ a≤A ∧ b≤B := by
  obtain ⟨l,u,b,c,d,f⟩ := e
  cases b with
  | inl v => exact ⟨_,_,.inl ⟨rfl,rfl⟩,u,v⟩
  | inr v =>
    cases c with
    | inl w => exact ⟨_,_,.inr (.inl ⟨rfl,rfl⟩),v,w⟩
    | inr w =>
      cases d with
      | inl y => exact ⟨_,_,.inr (.inr (.inl ⟨rfl,rfl⟩)),w,y⟩
      | inr y =>
        cases f with
        | inl z => exact ⟨_,_,.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))),y,z⟩
        | inr z => exact ⟨_,_,.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))),z,l⟩

theorem edge_up {a b A B : Nat} (u : a≤A) (v : b≤B) (e : Edges a b) : Edges A B := by
  obtain ⟨j,k,l,m,n,o⟩ := e
  have move {s t : Nat} (h : s≤b ∨ t≤a) : s≤B ∨ t≤A :=
    h.elim (fun p => .inl (Nat.le_trans p v)) (fun p => .inr (Nat.le_trans p u))
  exact ⟨Nat.le_trans j v,Nat.le_trans k u,move l,move m,move n,move o⟩

theorem boxes {a b : Nat} (s : MinimalBox a b) : a ≤ b ∧ b < M ∧ Edges a b := by
  rcases s with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> unfold Edges <;> decide

theorem antichain {a b x y : Nat} (s : MinimalBox a b) (t : MinimalBox x y)
    (l : a≤x) (r : b≤y) : a=x ∧ b=y := by
  rcases s with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    rcases t with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
      revert l r <;> decide

def edgeA (n : U) : U :=
  if n < 18446744073709551586 then
    if n < 18446744073709551571 then
      if n < 18446744073709551564 then
        if n < 18446744073709551560 then
          if n < 18446744073709551558 then
            3
          else
            if n < 18446744073709551559 then
              42
            else
              3
        else
          if n < 18446744073709551562 then
            if n < 18446744073709551561 then
              4
            else
              3
          else
            if n < 18446744073709551563 then
              30
            else
              3
      else
        if n < 18446744073709551567 then
          if n < 18446744073709551565 then
            6
          else
            if n < 18446744073709551566 then
              3
            else
              4
        else
          if n < 18446744073709551569 then
            if n < 18446744073709551568 then
              3
            else
              32
          else
            if n < 18446744073709551570 then
              3
            else
              11072
    else
      if n < 18446744073709551578 then
        if n < 18446744073709551574 then
          if n < 18446744073709551572 then
            3
          else
            if n < 18446744073709551573 then
              4
            else
              3
        else
          if n < 18446744073709551576 then
            if n < 18446744073709551575 then
              6
            else
              3
          else
            if n < 18446744073709551577 then
              139646832
            else
              3
      else
        if n < 18446744073709551582 then
          if n < 18446744073709551580 then
            if n < 18446744073709551579 then
              4
            else
              3
          else
            if n < 18446744073709551581 then
              18
            else
              3
        else
          if n < 18446744073709551584 then
            if n < 18446744073709551583 then
              828
            else
              3
          else
            if n < 18446744073709551585 then
              4
            else
              3
  else
    if n < 18446744073709551601 then
      if n < 18446744073709551593 then
        if n < 18446744073709551589 then
          if n < 18446744073709551587 then
            14
          else
            if n < 18446744073709551588 then
              3
            else
              12
        else
          if n < 18446744073709551591 then
            if n < 18446744073709551590 then
              3
            else
              4
          else
            if n < 18446744073709551592 then
              3
            else
              8
      else
        if n < 18446744073709551597 then
          if n < 18446744073709551595 then
            if n < 18446744073709551594 then
              3
            else
              6
          else
            if n < 18446744073709551596 then
              3
            else
              4
        else
          if n < 18446744073709551599 then
            if n < 18446744073709551598 then
              3
            else
              20
          else
            if n < 18446744073709551600 then
              3
            else
              54
    else
      if n < 18446744073709551608 then
        if n < 18446744073709551604 then
          if n < 18446744073709551602 then
            3
          else
            if n < 18446744073709551603 then
              4
            else
              3
        else
          if n < 18446744073709551606 then
            if n < 18446744073709551605 then
              6
            else
              3
          else
            if n < 18446744073709551607 then
              8
            else
              3
      else
        if n < 18446744073709551612 then
          if n < 18446744073709551610 then
            if n < 18446744073709551609 then
              4
            else
              3
          else
            if n < 18446744073709551611 then
              12
            else
              3
        else
          if n < 18446744073709551614 then
            if n < 18446744073709551613 then
              14
            else
              3
          else
            if n < 18446744073709551615 then
              4
            else
              3

def edgeB (n : U) : U :=
  if n < 18446744073709551586 then
    if n < 18446744073709551571 then
      if n < 18446744073709551564 then
        if n < 18446744073709551560 then
          if n < 18446744073709551558 then
            9223372036854775780
          else
            if n < 18446744073709551559 then
              449920587163647600
            else
              9223372036854775781
        else
          if n < 18446744073709551562 then
            if n < 18446744073709551561 then
              6148914691236517188
            else
              9223372036854775782
          else
            if n < 18446744073709551563 then
              636094623231363848
            else
              9223372036854775783
      else
        if n < 18446744073709551567 then
          if n < 18446744073709551565 then
            3689348814741910314
          else
            if n < 18446744073709551566 then
              9223372036854775784
            else
              6148914691236517190
        else
          if n < 18446744073709551569 then
            if n < 18446744073709551568 then
              9223372036854775785
            else
              595056260442243600
          else
            if n < 18446744073709551570 then
              9223372036854775786
            else
              1666222028155502
    else
      if n < 18446744073709551578 then
        if n < 18446744073709551574 then
          if n < 18446744073709551572 then
            9223372036854775787
          else
            if n < 18446744073709551573 then
              6148914691236517192
            else
              9223372036854775788
        else
          if n < 18446744073709551576 then
            if n < 18446744073709551575 then
              3689348814741910316
            else
              9223372036854775789
          else
            if n < 18446744073709551577 then
              132095686968
            else
              9223372036854775790
      else
        if n < 18446744073709551582 then
          if n < 18446744073709551580 then
            if n < 18446744073709551579 then
              6148914691236517194
            else
              9223372036854775791
          else
            if n < 18446744073709551581 then
              1085102592571150094
            else
              9223372036854775792
        else
          if n < 18446744073709551584 then
            if n < 18446744073709551583 then
              22305615566758830
            else
              9223372036854775793
          else
            if n < 18446744073709551585 then
              6148914691236517196
            else
              9223372036854775794
  else
    if n < 18446744073709551601 then
      if n < 18446744073709551593 then
        if n < 18446744073709551589 then
          if n < 18446744073709551587 then
            1418980313362273200
          else
            if n < 18446744073709551588 then
              9223372036854775795
            else
              1676976733973595600
        else
          if n < 18446744073709551591 then
            if n < 18446744073709551590 then
              9223372036854775796
            else
              6148914691236517198
          else
            if n < 18446744073709551592 then
              9223372036854775797
            else
              2635249153387078800
      else
        if n < 18446744073709551597 then
          if n < 18446744073709551595 then
            if n < 18446744073709551594 then
              9223372036854775798
            else
              3689348814741910320
          else
            if n < 18446744073709551596 then
              9223372036854775799
            else
              6148914691236517200
        else
          if n < 18446744073709551599 then
            if n < 18446744073709551598 then
              9223372036854775800
            else
              970881267037344822
          else
            if n < 18446744073709551600 then
              9223372036854775801
            else
              348051774975651918
    else
      if n < 18446744073709551608 then
        if n < 18446744073709551604 then
          if n < 18446744073709551602 then
            9223372036854775802
          else
            if n < 18446744073709551603 then
              6148914691236517202
            else
              9223372036854775803
        else
          if n < 18446744073709551606 then
            if n < 18446744073709551605 then
              3689348814741910322
            else
              9223372036854775804
          else
            if n < 18446744073709551607 then
              2635249153387078802
            else
              9223372036854775805
      else
        if n < 18446744073709551612 then
          if n < 18446744073709551610 then
            if n < 18446744073709551609 then
              6148914691236517204
            else
              9223372036854775806
          else
            if n < 18446744073709551611 then
              1676976733973595602
            else
              9223372036854775807
        else
          if n < 18446744073709551614 then
            if n < 18446744073709551613 then
              1418980313362273202
            else
              9223372036854775808
          else
            if n < 18446744073709551615 then
              6148914691236517206
            else
              9223372036854775809

def budget (n : Nat) : Nat :=
  if 18446744073709551612<n then 4 else
  if 18446744073709551600<n then 14 else
  if 18446744073709551582<n then 54 else
  if 18446744073709551576<n then 828 else 139646832

theorem sufficient_budget {A B n : Nat} (e : Edges A B) (h : B<n+2) :
    budget n ≤ A := by
  obtain ⟨_,u,v,w,x,y⟩ := e
  have grow {d t : Nat} (tag : d+2≤B ∨ t≤A) (s : ¬d<n) : t≤A := by
    cases tag with
    | inr b => exact b
    | inl a => exact False.elim (Nat.not_le_of_gt h
        (Nat.le_trans (Nat.add_le_add_right (Nat.le_of_not_gt s) 2) a))
  unfold budget
  split
  next => exact u
  next i =>
    split
    next => exact grow v i
    next j =>
      split
      next => exact grow w j
      next k =>
        split
        next => exact grow x k
        next l => exact grow y l

def Record (n : Nat) : Prop :=
  let a := (edgeA (UInt64.ofNat n)).toNat
  let b := (edgeB (UInt64.ofNat n)).toNat
  2≤a ∧ b≤P+1 ∧ a≤b ∧ NoSmaller (n+1) (a-1) ∧ (a≤budget n ∧ a*b=n+(a+b))

def Span (i j : Nat) : Prop := ∀ n, i≤n → n<j → Record n

theorem empty_span {i : Nat} : Span i i := fun _ h w => False.elim (Nat.not_le_of_gt w h)

theorem next_row {i j : Nat} (u : Record i) (v : Span (i+1) j) : Span i j := by
  intro n h s
  cases Nat.decEq i n with
  | isTrue f => rw [←f];exact u
  | isFalse f => exact v n (Nat.lt_of_le_of_ne h f) s

theorem join_span {i j k : Nat} (l : Span i j) (r : Span j k) : Span i k := by
  intro n h s
  cases Nat.decLt n j with
  | isTrue a => exact l _ h a
  | isFalse a => exact r _ (Nat.le_of_not_gt a) s

theorem point58 : Record 18446744073709551557 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem point57 : Record 18446744073709551558 :=
  ⟨by decide,by decide,by decide,checked _ 41 rfl,by decide⟩

theorem point56 : Record 18446744073709551559 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem point55 : Record 18446744073709551560 :=
  ⟨by decide,by decide,by decide,checked _ 3 rfl,by decide⟩

theorem point54 : Record 18446744073709551561 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem point53 : Record 18446744073709551562 :=
  ⟨by decide,by decide,by decide,checked _ 29 rfl,by decide⟩

theorem point52 : Record 18446744073709551563 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem point51 : Record 18446744073709551564 :=
  ⟨by decide,by decide,by decide,checked _ 5 rfl,by decide⟩

theorem point50 : Record 18446744073709551565 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem point49 : Record 18446744073709551566 :=
  ⟨by decide,by decide,by decide,checked _ 3 rfl,by decide⟩

theorem point48 : Record 18446744073709551567 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem point47 : Record 18446744073709551568 :=
  ⟨by decide,by decide,by decide,checked _ 31 rfl,by decide⟩

theorem point46 : Record 18446744073709551569 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem point45 : Record 18446744073709551570 :=
  ⟨by decide,by decide,by decide,large_jump45,by decide⟩

theorem point44 : Record 18446744073709551571 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem point43 : Record 18446744073709551572 :=
  ⟨by decide,by decide,by decide,checked _ 3 rfl,by decide⟩

theorem point42 : Record 18446744073709551573 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem point41 : Record 18446744073709551574 :=
  ⟨by decide,by decide,by decide,checked _ 5 rfl,by decide⟩

theorem point40 : Record 18446744073709551575 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem point39 : Record 18446744073709551576 :=
  ⟨by decide,by decide,by decide,large_jump39,by decide⟩

theorem point38 : Record 18446744073709551577 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem point37 : Record 18446744073709551578 :=
  ⟨by decide,by decide,by decide,checked _ 3 rfl,by decide⟩

theorem point36 : Record 18446744073709551579 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem point35 : Record 18446744073709551580 :=
  ⟨by decide,by decide,by decide,checked _ 17 rfl,by decide⟩

theorem point34 : Record 18446744073709551581 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem point33 : Record 18446744073709551582 :=
  ⟨by decide,by decide,by decide,large_jump33,by decide⟩

theorem point32 : Record 18446744073709551583 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem point31 : Record 18446744073709551584 :=
  ⟨by decide,by decide,by decide,checked _ 3 rfl,by decide⟩

theorem point30 : Record 18446744073709551585 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem point29 : Record 18446744073709551586 :=
  ⟨by decide,by decide,by decide,checked _ 13 rfl,by decide⟩

theorem point28 : Record 18446744073709551587 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem point27 : Record 18446744073709551588 :=
  ⟨by decide,by decide,by decide,checked _ 11 rfl,by decide⟩

theorem point26 : Record 18446744073709551589 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem point25 : Record 18446744073709551590 :=
  ⟨by decide,by decide,by decide,checked _ 3 rfl,by decide⟩

theorem point24 : Record 18446744073709551591 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem point23 : Record 18446744073709551592 :=
  ⟨by decide,by decide,by decide,checked _ 7 rfl,by decide⟩

theorem point22 : Record 18446744073709551593 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem point21 : Record 18446744073709551594 :=
  ⟨by decide,by decide,by decide,checked _ 5 rfl,by decide⟩

theorem point20 : Record 18446744073709551595 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem point19 : Record 18446744073709551596 :=
  ⟨by decide,by decide,by decide,checked _ 3 rfl,by decide⟩

theorem point18 : Record 18446744073709551597 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem point17 : Record 18446744073709551598 :=
  ⟨by decide,by decide,by decide,checked _ 19 rfl,by decide⟩

theorem point16 : Record 18446744073709551599 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem point15 : Record 18446744073709551600 :=
  ⟨by decide,by decide,by decide,checked _ 53 rfl,by decide⟩

theorem point14 : Record 18446744073709551601 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem point13 : Record 18446744073709551602 :=
  ⟨by decide,by decide,by decide,checked _ 3 rfl,by decide⟩

theorem point12 : Record 18446744073709551603 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem point11 : Record 18446744073709551604 :=
  ⟨by decide,by decide,by decide,checked _ 5 rfl,by decide⟩

theorem point10 : Record 18446744073709551605 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem point9 : Record 18446744073709551606 :=
  ⟨by decide,by decide,by decide,checked _ 7 rfl,by decide⟩

theorem point8 : Record 18446744073709551607 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem point7 : Record 18446744073709551608 :=
  ⟨by decide,by decide,by decide,checked _ 3 rfl,by decide⟩

theorem point6 : Record 18446744073709551609 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem point5 : Record 18446744073709551610 :=
  ⟨by decide,by decide,by decide,checked _ 11 rfl,by decide⟩

theorem point4 : Record 18446744073709551611 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem point3 : Record 18446744073709551612 :=
  ⟨by decide,by decide,by decide,checked _ 13 rfl,by decide⟩

theorem point2 : Record 18446744073709551613 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem point1 : Record 18446744073709551614 :=
  ⟨by decide,by decide,by decide,checked _ 3 rfl,by decide⟩

theorem point0 : Record 18446744073709551615 :=
  ⟨by decide,by decide,by decide,checked _ 2 rfl,by decide⟩

theorem bundle0 : Span 18446744073709551557 18446744073709551565 :=
  next_row point58 ( next_row point57 ( next_row point56 ( next_row point55 ( next_row point54 ( next_row point53 ( next_row point52 ( next_row point51 (empty_span))))))))

theorem bundle8 : Span 18446744073709551565 18446744073709551573 :=
  next_row point50 ( next_row point49 ( next_row point48 ( next_row point47 ( next_row point46 ( next_row point45 ( next_row point44 ( next_row point43 (empty_span))))))))

theorem bundle16 : Span 18446744073709551573 18446744073709551581 :=
  next_row point42 ( next_row point41 ( next_row point40 ( next_row point39 ( next_row point38 ( next_row point37 ( next_row point36 ( next_row point35 (empty_span))))))))

theorem bundle24 : Span 18446744073709551581 18446744073709551589 :=
  next_row point34 ( next_row point33 ( next_row point32 ( next_row point31 ( next_row point30 ( next_row point29 ( next_row point28 ( next_row point27 (empty_span))))))))

theorem bundle32 : Span 18446744073709551589 18446744073709551597 :=
  next_row point26 ( next_row point25 ( next_row point24 ( next_row point23 ( next_row point22 ( next_row point21 ( next_row point20 ( next_row point19 (empty_span))))))))

theorem bundle40 : Span 18446744073709551597 18446744073709551605 :=
  next_row point18 ( next_row point17 ( next_row point16 ( next_row point15 ( next_row point14 ( next_row point13 ( next_row point12 ( next_row point11 (empty_span))))))))

theorem bundle48 : Span 18446744073709551605 18446744073709551613 :=
  next_row point10 ( next_row point9 ( next_row point8 ( next_row point7 ( next_row point6 ( next_row point5 ( next_row point4 ( next_row point3 (empty_span))))))))

theorem bundle56 : Span 18446744073709551613 18446744073709551616 :=
  next_row point2 ( next_row point1 ( next_row point0 (empty_span)))

theorem validated : Span P M :=
  join_span bundle0 ( join_span bundle8 ( join_span bundle16 ( join_span bundle24 ( join_span bundle32 ( join_span bundle40 ( join_span bundle48 (bundle56)))))))

def direct (n b : U) : U :=
  if n<b then if n+1<b then 1 else 0 else 0

def height (n b : U) : U :=
  if direct n b < 1 then edgeA n else 2

def width (n b : U) : U :=
  if direct n b < 1 then edgeB n else n+2

def mounted (a b n : U) : U :=
  if b < 18446744073709551558 then 0 else if a < height n b then 0 else 1

theorem pack {n : Nat} (h : n<M) : (UInt64.ofNat n).toNat=n := modSmall h

theorem unpack (x : U) : UInt64.ofNat x.toNat = x :=
  UInt64.toNat_inj.mp (pack (word_bound x))

theorem word_plus {x y : U} (h : x.toNat+y.toNat<M) : (x+y).toNat=x.toNat+y.toNat :=
  modSmall h

theorem word_times {x y : U} (h : x.toNat*y.toNat<M) : (x*y).toNat=x.toNat*y.toNat :=
  modSmall h

theorem word_drop {x y : U} (h : y.toNat ≤ x.toNat) :
    (x-y).toNat=x.toNat-y.toNat := by
  change (M-y.toNat+x.toNat)%M=_
  have e : M-y.toNat+x.toNat=(x.toNat-y.toNat)+M :=
    calc
      _ = M-y.toNat+((x.toNat-y.toNat)+y.toNat) :=
        congrArg (fun w => M-y.toNat+w) (putBack h).symm
      _ = _ := by
        rw [← Nat.add_assoc,Nat.add_right_comm,putBack (Nat.le_of_lt (word_bound y)),Nat.add_comm]
  rw [e,period _ _ (by decide : 0<M)]
  exact modSmall (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (word_bound x))

theorem early (n b : U) (low : n.toNat+2≤b.toNat) :
    direct n b=1 ∧ (height n b).toNat=2 ∧ (width n b).toNat=n.toNat+2 := by
  have one : n.toNat+1<b.toNat := low
  have z : n.toNat<b.toNat := Nat.lt_trans (Nat.lt_succ_self _) one
  have u : n+1<b := by
    change (n+1).toNat<b.toNat
    rw [word_plus (Nat.lt_trans one (word_bound b))]
    exact one
  have e : direct n b=1 := by
    unfold direct
    split
    next => exact rfl
    next neg => exact False.elim (neg z)
  refine ⟨e,?_⟩
  unfold height width
  rw [e]
  exact ⟨rfl,word_plus (Nat.lt_of_le_of_lt low (word_bound b))⟩

theorem late (n b : U) (high : b.toNat<n.toNat+2) :
    direct n b=0 ∧ height n b=edgeA n ∧ width n b=edgeB n := by
  have e : direct n b=0 := by
    unfold direct
    split
    next h =>
      split
      next v =>
        change (n+1).toNat<b.toNat at v
        have s : n.toNat+1<M := Nat.lt_of_le_of_lt h (word_bound b)
        rw [word_plus s] at v
        exact False.elim (Nat.not_le_of_gt high v)
      next => rfl
    next => rfl
  unfold height width
  rw [e]
  exact ⟨rfl,rfl,rfl⟩

theorem near_end {n b : Nat} (h : P+1≤b) (lateStep : b<n+2) : P≤n :=
  Nat.le_of_succ_le_succ (Nat.le_trans h (Nat.le_of_lt_succ lateStep))

def Optimal (n B a b : Nat) : Prop :=
  b≤B ∧ ProductMinus a b n ∧
  ∀ x y, y≤B → ProductMinus x y n → a≤x

theorem lightest (n b : U) (room : P+1≤b.toNat) :
    Optimal n.toNat b.toNat (height n b).toNat (width n b).toNat := by
  cases Nat.decLe (n.toNat+2) b.toNat with
  | isTrue t =>
    obtain ⟨_,u,v⟩ := early n b t
    rw [u,v]
    exact ⟨t,unbounded_pair _,fun _ _ _ e => e.1⟩
  | isFalse t =>
    have h := Nat.lt_of_not_ge t
    obtain ⟨_,u,v⟩ := late n b h
    have q := validated _ (near_end room h) (word_bound n)
    unfold Record at q
    rw [unpack] at q
    obtain ⟨l,r,order,small,_,cost⟩ := q
    rw [u,v]
    refine ⟨Nat.le_trans r room,⟨l,Nat.le_trans l order,cost⟩,?_⟩
    intro x y yb charge
    cases short_lower small charge with
    | inl z => exact False.elim (t (Nat.le_trans z yb))
    | inr z =>
      rw [putBack (Nat.le_trans (by decide : 1≤2) l)] at z
      exact z

theorem enough (n b : U) {a : Nat} (e : Edges a b.toNat) : (height n b).toNat≤a := by
  cases Nat.decLe (n.toNat+2) b.toNat with
  | isTrue t =>
    rw [(early n b t).2.1]
    exact Nat.le_trans (by decide : 2≤4) e.2.1
  | isFalse t =>
    have hi := Nat.lt_of_not_ge t
    have q := validated _ (near_end e.1 hi) (word_bound n)
    unfold Record at q
    rw [unpack] at q
    rw [(late n b hi).2.1]
    exact Nat.le_trans q.2.2.2.2.1 (sufficient_budget e hi)

theorem certify_board (a b n : U) :
    mounted a b n=1 ↔ P+1≤b.toNat ∧ Possible a.toNat b.toNat n.toNat := by
  unfold mounted
  split
  next h =>
    constructor
    · intro v;exact False.elim ((by decide : (0:U)≠1) v)
    · intro v;exact False.elim (Nat.not_le_of_gt h v.1)
  next h =>
    have l : P+1≤b.toNat := Nat.le_of_not_gt h
    obtain ⟨u,v,z⟩ := lightest n b l
    split
    next f =>
      constructor
      · intro w;exact False.elim ((by decide : (0:U)≠1) w)
      · rintro ⟨_,x,y,r,s,t⟩
        exact False.elim (Nat.not_le_of_gt f (Nat.le_trans (z _ _ s t) r))
    next f =>
      exact ⟨fun _ => ⟨l,_,_,Nat.le_of_not_gt f,u,v⟩,fun _ => rfl⟩

theorem realize {a b : Nat} (cap : b<M) (edges : Edges a b) : Full M a b := by
  intro n h
  have v := pack cap
  have u := pack h
  have w : Edges a (UInt64.ofNat b).toNat := by rw [v];exact edges
  obtain ⟨hb,p,_⟩ := lightest (UInt64.ofNat n) (UInt64.ofNat b) w.1
  rw [v] at hb
  rw [u] at p
  exact ⟨_,_,enough _ _ w,hb,p⟩

theorem frontier {a b : Nat} (order : a≤b) (cap : b<M) : Full M a b ↔ Edges a b :=
  ⟨fun h => bounds_of_six order cap (six_required h),realize cap⟩

theorem six_samples {a b : Nat} (order : a≤b) (cap : b<M) : Full M a b ↔ Six a b :=
  ⟨six_required,fun h => realize cap (bounds_of_six order cap h)⟩

theorem all_rectangles {a b : Nat} (order : a≤b) (cap : b<M) :
    Full M a b ↔ ∃ x y, MinimalBox x y ∧ x≤a ∧ y≤b := by
  apply (frontier order cap).trans
  constructor
  · exact one_of_five
  · rintro ⟨_,_,h,s,t⟩
    exact edge_up s t (boxes h).2.2

def Best (a b : Nat) : Prop :=
  a≤b ∧ b<M ∧ Full M a b ∧ ∀ x y, x≤y → x≤a → y≤b → Full M x y → a=x ∧ b=y

theorem exact_tradeoff (a b : Nat) : Best a b ↔ MinimalBox a b := by
  constructor
  · rintro ⟨s,t,u,f⟩
    obtain ⟨x,y,h,r,l⟩ := (all_rectangles s t).mp u
    obtain ⟨v,w,z⟩ := boxes h
    obtain ⟨rfl,rfl⟩ := f x y v r l (realize w z)
    exact h
  · intro h
    obtain ⟨v,w,z⟩ := boxes h
    refine ⟨v,w,realize w z,?_⟩
    intro x y s u f e
    obtain ⟨r,t,h1,h2,h3⟩ := (all_rectangles s (Nat.lt_of_le_of_lt f w)).mp e
    obtain ⟨er,et⟩ := antichain h1 h (Nat.le_trans h2 u) (Nat.le_trans h3 f)
    rw [er] at h2
    rw [et] at h3
    exact ⟨Nat.le_antisymm h2 u,Nat.le_antisymm h3 f⟩

def crucial (a : U) : U :=
  if a < 4 then 18446744073709551614 else
  if a < 14 then 18446744073709551612 else
  if a < 54 then 18446744073709551600 else
  if a < 828 then 18446744073709551582 else
  if a < 139646832 then 18446744073709551576 else 18446744073709551556

def available (a b : U) : U :=
  direct (crucial a) b

theorem direct_test (n b : U) : direct n b=1 ↔ n.toNat+2≤b.toNat := by
  constructor
  · intro t
    cases Nat.decLe (n.toNat+2) b.toNat with
    | isTrue s => exact s
    | isFalse s =>
      rw [(late n b (Nat.lt_of_not_ge s)).1] at t
      exact False.elim ((by decide : (0:U)≠1) t)
  · exact fun h => (early n b h).1

theorem decisive {A B n d : Nat} (v : NoSmaller (n+1) d) (low : A<d+1)
    (p : Possible A B n) : n+2≤B := by
  cases either_edge p v with
  | inl h => exact h
  | inr h => exact False.elim (Nat.not_le_of_gt low h)

theorem one_required (a b : U) (order : a.toNat≤b.toNat)
    (u : Possible a.toNat b.toNat (crucial a).toNat) : (crucial a).toNat+2≤b.toNat := by
  revert u
  unfold crucial
  split
  next v => exact decisive (checked _ 3 rfl) v
  next =>
    split
    next v => exact decisive (checked _ 13 rfl) v
    next =>
      split
      next v => exact decisive (checked _ 53 rfl) v
      next =>
        split
        next v => exact decisive large_jump33 v
        next =>
          split
          next v => exact decisive large_jump39 v
          next =>
            intro u
            cases either_edge u large_jump59 with
            | inl h => exact h
            | inr h => exact Nat.le_trans h order

theorem one_enough (a b : U) (w : (crucial a).toNat+2≤b.toNat) :
    Edges a.toNat b.toNat := by
  have get {i j : Nat} (e : MinimalBox i j) (l : ¬ a.toNat<i) (r : j≤b.toNat) :
      Edges a.toNat b.toNat :=
    edge_up (Nat.le_of_not_gt l) r (boxes e).2.2
  unfold crucial at w
  split at w
  next => exact False.elim (Nat.not_le_of_gt (word_bound b) w)
  next l4 =>
    split at w
    next => exact get (.inl ⟨rfl,rfl⟩) l4 w
    next l14 =>
      split at w
      next => exact get (.inr (.inl ⟨rfl,rfl⟩)) l14 w
      next l54 =>
        split at w
        next => exact get (.inr (.inr (.inl ⟨rfl,rfl⟩))) l54 w
        next l828 =>
          split at w
          next => exact get (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))) l828 w
          next last => exact get (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩)))) last w

theorem one_sample (a b : U) (order : a.toNat≤b.toNat) :
    Full M a.toNat b.toNat ↔ Possible a.toNat b.toNat (crucial a).toNat :=
  ⟨fun h => h _ (word_bound _),fun s =>
    realize (word_bound b) (one_enough a b (one_required a b order s))⟩

theorem universal_bit (a b : U) (order : a.toNat≤b.toNat) :
    available a b=1 ↔ Full M a.toNat b.toNat := by
  unfold available
  apply (direct_test _ _).trans
  exact ⟨fun h => realize (word_bound b) (one_enough a b h),
      fun h => one_required a b order (h _ (word_bound _))⟩

theorem all_requests (a b : U) (order : a.toNat≤b.toNat) :
    available a b=1 ↔ ∀ n : U, mounted a b n=1 := by
  apply (universal_bit a b order).trans
  constructor
  · intro h n
    exact (certify_board a b n).mpr ⟨((frontier order (word_bound _)).mp h).1,h _ (word_bound _)⟩
  · intro h
    exact (one_sample a b order).mpr ((certify_board _ _ _).mp (h _)).2

/- The order of choosing the tests matters. A fixed list must include six targets. -/
def Key (n : Nat) : Prop :=
  n=18446744073709551556 ∨ n=18446744073709551614 ∨ n=18446744073709551612 ∨
  n=18446744073709551600 ∨ n=18446744073709551582 ∨ n=18446744073709551576

def Separates (k A B : Nat) : Prop :=
  A≤B ∧ B<M ∧ k<M ∧ ¬ Possible A B k ∧ ∀ n, n<M → n≠k → Possible A B n

theorem cheap_earlier {a b k n : Nat} (w : k+1=b) (lo : 2≤a) (low : n<k) :
    Possible a b n :=
  ⟨_,_,lo,w ▸ Nat.succ_le_succ low,unbounded_pair n⟩

theorem table_feasible {a b n : Nat} (hi : P≤n) (s : n<M)
    (wide : P+1≤b) (l : budget n≤a) : Possible a b n := by
  obtain ⟨f,g,h,_,i,j⟩ := validated n hi s
  exact ⟨_,_,Nat.le_trans i l,Nat.le_trans g wide,f,Nat.le_trans f h,j⟩

theorem isolates {k a d : Nat} (c : NoSmaller (k+1) d) (miss : a<d+1)
    (order : a≤k+1) (cap : k+1<M) (room : P≤k) (lo : 2≤a)
    (floor : ∀ n, k<n → budget n≤a) : Separates k a (k+1) := by
  refine ⟨order,cap,Nat.lt_trans (Nat.lt_succ_self _) cap,?_,?_⟩
  · intro p
    have e := decisive c miss p
    exact Nat.not_le_of_gt (Nat.lt_succ_self (k+1)) e
  · intro n h ne
    cases Nat.decLt n k with
    | isTrue l => exact cheap_earlier rfl lo l
    | isFalse l =>
      have f := Nat.lt_of_le_of_ne (Nat.le_of_not_gt l) (fun u => ne u.symm)
      exact table_feasible (Nat.le_trans room (Nat.le_of_lt f)) h (Nat.succ_le_succ room) (floor n f)

theorem prime_cut : Separates 18446744073709551556 139646832 P := by
  refine ⟨by decide,by decide,by decide,?_,?_⟩
  · intro p
    exact Nat.not_le_of_gt (by decide : P<18446744073709551558)
      (decisive large_jump59 (by decide) p)
  · intro n h ne
    cases Nat.decLt n 18446744073709551556 with
    | isTrue l => exact cheap_earlier rfl (by decide) l
    | isFalse l =>
      have f : P≤n := Nat.lt_of_le_of_ne (Nat.le_of_not_gt l) (fun u => ne u.symm)
      obtain ⟨a,b,c,_,d,e⟩ := validated _ f h
      have u : budget n≤139646832 := by unfold budget;split <;> first | decide | split <;> first | decide | split <;> first | decide | split <;> decide
      have strict : (edgeB (UInt64.ofNat n)).toNat ≤ P := by
        cases Nat.decLe (edgeB (UInt64.ofNat n)).toNat P with
        | isTrue s => exact s
        | isFalse s =>
          have g := Nat.le_antisymm b (Nat.lt_of_not_ge s)
          have fg := (representation _ _ _).mp ⟨a,Nat.le_trans a c,e⟩
          obtain ⟨x,y,z,j,_,_,product⟩ := fg
          have j2 : y=P := Nat.succ.inj (j.symm.trans g)
          rw [j2] at product
          cases Nat.decLe 2 x with
          | isTrue t =>
            have mx := Nat.le_trans (Nat.mul_le_mul_right P t) (Nat.le_of_eq product)
            exact False.elim (Nat.not_le_of_gt (by decide : M<2*P) (Nat.le_trans mx h))
          | isFalse t =>
            have w : x≤1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge t)
            have mx := Nat.le_trans (Nat.le_of_eq product.symm) (Nat.mul_le_mul_right P w)
            rw [Nat.one_mul] at mx
            exact False.elim (Nat.not_le_of_gt (Nat.lt_succ_self n) (Nat.le_trans mx f))
      exact ⟨_,_,Nat.le_trans d u,strict,a,Nat.le_trans a c,e⟩

theorem odd_cut : Separates 18446744073709551614 3 18446744073709551615 := by
  refine ⟨by decide,by decide,by decide,?_,?_⟩
  · intro p
    have e := decisive (checked _ 3 rfl) (by decide) p
    exact Nat.not_le_of_gt (by decide : 18446744073709551615 < 18446744073709551616) e
  · intro n h ne
    cases Nat.decLt n 18446744073709551614 with
    | isTrue l => exact cheap_earlier rfl (by decide) l
    | isFalse l =>
      have f := Nat.lt_of_le_of_ne (Nat.le_of_not_gt l) (fun u => ne u.symm)
      have e : n=18446744073709551615 := Nat.le_antisymm (Nat.le_of_lt_succ h) f
      subst n
      exact ⟨3,9223372036854775809,by decide,by decide,by unfold ProductMinus;decide⟩

theorem isolate13 : Separates 18446744073709551612 13 18446744073709551613 := by
  apply isolates (checked _ 13 rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
  intro n z
  unfold budget
  repeat' first | decide | split | contradiction

theorem isolate53 : Separates 18446744073709551600 53 18446744073709551601 := by
  apply isolates (checked _ 53 rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
  intro n z
  unfold budget
  repeat' first | decide | split | contradiction

theorem isolate827 : Separates 18446744073709551582 827 18446744073709551583 := by
  apply isolates large_jump33 (by decide) (by decide) (by decide) (by decide) (by decide)
  intro n z
  unfold budget
  repeat' first | decide | split | contradiction

theorem isolate139646831 : Separates 18446744073709551576 139646831 18446744073709551577 := by
  apply isolates large_jump39 (by decide) (by decide) (by decide) (by decide) (by decide)
  intro n z
  unfold budget
  repeat' first | decide | split | contradiction

theorem sharp_cases {k : Nat} (u : Key k) : ∃ a b, Separates k a b := by
  rcases u with (rfl|rfl|rfl|rfl|rfl|rfl)
  · exact ⟨_,_,prime_cut⟩
  · exact ⟨_,_,odd_cut⟩
  · exact ⟨_,_,isolate13⟩
  · exact ⟨_,_,isolate53⟩
  · exact ⟨_,_,isolate827⟩
  · exact ⟨_,_,isolate139646831⟩

def Complete (Q : Nat → Prop) : Prop :=
  ∀ a b, a≤b → b<M → (∀ n, n<M → Q n → Possible a b n) → Full M a b

theorem unavoidable {Q : Nat → Prop} (c : Complete Q) {k : Nat} (h : Key k) : ¬¬Q k := by
  intro missed
  obtain ⟨a,b,w,s,low,z,others⟩ := sharp_cases h
  exact z (c _ _ w s (fun n t i => others n t (fun e => missed (e ▸ i))) k low)

theorem complete_iff (Q : Nat → Prop) : Complete Q ↔ ∀ k, Key k → ¬¬Q k := by
  constructor
  · exact fun h _ k => unavoidable h k
  · intro d a b order cap earned
    have stable : ¬¬ Six a b → Full M a b := by
      intro c
      have dd : Decidable (Edges a b) := by unfold Edges;infer_instance
      cases dd with
      | isTrue u => exact realize cap u
      | isFalse w => exact False.elim (c (fun s => w (bounds_of_six order cap s)))
    apply stable
    intro no
    apply d 18446744073709551556 (.inl rfl)
    intro x
    apply d 18446744073709551614 (.inr (.inl rfl))
    intro y
    apply d 18446744073709551612 (.inr (.inr (.inl rfl)))
    intro z
    apply d 18446744073709551600 (.inr (.inr (.inr (.inl rfl))))
    intro u
    apply d 18446744073709551582 (.inr (.inr (.inr (.inr (.inl rfl)))))
    intro v
    apply d 18446744073709551576 (.inr (.inr (.inr (.inr (.inr rfl)))))
    intro w
    exact no ⟨earned _ (by decide) x,earned _ (by decide) y,earned _ (by decide) z,
      earned _ (by decide) u,earned _ (by decide) v,earned _ (by decide) w⟩

theorem minimal_suite (mask : Nat → Bool) :
    Complete (fun n => mask n=true) ↔ ∀ k, Key k → mask k=true := by
  apply (complete_iff _).trans
  constructor
  · intro h k v
    cases b : mask k with
    | false => exact False.elim (h k v (fun z => by rw [b] at z;cases z))
    | true => rfl
  · exact fun h k v n => n (h k v)

/- Build a panel from a two-by-two seed. The two sets of drains are distinct. -/
abbrev Place := Nat × Nat

def total (p : Place) : Nat := p.1+p.2
def net (p : Place) : Nat := p.1*p.2+p.1+p.2
def fees (p : Place) : Nat := (p.1+2)+(p.2+2)
def gross (p : Place) : Nat := (p.1+2)*(p.2+2)
def Inside (q p : Place) : Prop := p.1≤q.1 ∧ p.2≤q.2

theorem packed_formula (p : Place) :
    (p.1+1)*(p.2+1)=net p+1 := by
  unfold net
  rw [Nat.mul_succ,Nat.succ_mul,Nat.add_right_comm _ p.2,Nat.add_assoc (p.1*p.2)]
  rw [Nat.add_right_comm p.1 1,← Nat.add_assoc,← Nat.add_assoc]

theorem meters (p : Place) (n : Nat) :
    ProductMinus (p.1+2) (p.2+2) n ↔ net p=n := by
  apply (factors_iff _ _ _).trans
  constructor
  · intro e;exact Nat.succ.inj ((packed_formula p).symm.trans e.2.2)
  · intro e; exact ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _,(packed_formula p).trans (congrArg Nat.succ e)⟩

theorem split_bill (p : Place) : gross p=net p+fees p :=
  ((meters p _).mpr rfl).2.2

theorem mass_unique (p q : Place) (u : Inside q p) (e : total q≤total p) : p=q := by
  have x : p.1=q.1 := by
    cases Nat.decEq p.1 q.1 with
    | isTrue t => exact t
    | isFalse t =>
      exact False.elim (Nat.not_le_of_gt (Nat.add_lt_add_of_lt_of_le (Nat.lt_of_le_of_ne u.1 t) u.2) e)
  have y : p.2=q.2 := by
    cases Nat.decEq p.2 q.2 with
    | isTrue t => exact t
    | isFalse t =>
      exact False.elim (Nat.not_le_of_gt (Nat.add_lt_add_of_le_of_lt u.1 (Nat.lt_of_le_of_ne u.2 t)) e)
  exact Prod.ext x y

theorem total_le_net (p : Place) : total p≤net p :=
  Nat.add_le_add_right (Nat.le_add_left _ _) _

theorem net_limit {p q : Place} (u : Inside q p) : net p≤net q :=
  Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul u.1 u.2) u.1) u.2

theorem net_unique (p q : Place) (u : Inside q p) (e : net p=net q) : p=q := by
  apply mass_unique p q u
  have m := Nat.mul_le_mul u.1 u.2
  have h : p.1*p.2+total p=q.1*q.2+total q :=
    (Nat.add_assoc _ _ _).symm.trans (e.trans (Nat.add_assoc _ _ _))
  cases Nat.decLe (total q) (total p) with
  | isTrue t => exact t
  | isFalse t =>
    exact False.elim (Nat.not_le_of_gt (Nat.add_lt_add_of_le_of_lt m (Nat.lt_of_not_ge t))
      (Nat.le_of_eq h.symm))

set_option genCtorIdx true in
inductive Action where
  | idle
  | row
  | column

def Allowed (q p : Place) (u : Action) : Prop :=
  match u with
  | .idle => p=q
  | .row => p.1<q.1
  | .column => p.2<q.2

def next (p : Place) (u : Action) : Place :=
  match u with
  | .idle => p
  | .row => (p.1+1,p.2)
  | .column => (p.1,p.2+1)

def credit (p : Place) (u : Action) : Nat :=
  match u with
  | .idle => 0
  | .row => p.2+1
  | .column => p.1+1

def dispatch (q p : Place) (w : U) : Action :=
  if p.1<q.1 then
    if p.2<q.2 then (if w<1 then .row else .column) else .row
  else if p.2<q.2 then .column else .idle

theorem ready {q p : Place} (v : Inside q p) (w : U) : Allowed q p (dispatch q p w) := by
  unfold dispatch
  split
  next s =>
    split
    next t =>
      split
      next => exact s
      next => exact t
    next => exact s
  next s =>
    split
    next t => exact t
    next t =>
      exact Prod.ext (Nat.le_antisymm v.1 (Nat.le_of_not_gt s)) (Nat.le_antisymm v.2 (Nat.le_of_not_gt t))

theorem respects {q p : Place} {u : Action} (v : Inside q p) (h : Allowed q p u) :
    Inside q (next p u) := by
  cases u with
  | idle => exact v
  | row => exact ⟨h,v.2⟩
  | column => exact ⟨v.1,h⟩

theorem grows (p : Place) (u : Action) : net (next p u)=net p+credit p u := by
  cases u with
  | idle => rfl
  | row =>
    change (p.1+1)*p.2+(p.1+1)+p.2=net p+(p.2+1)
    unfold net
    rw [Nat.succ_mul, Nat.add_right_comm (p.1*p.2) p.2, Nat.add_assoc (p.1*p.2),
        Nat.add_right_comm p.1, ← Nat.add_assoc, ← Nat.add_assoc, Nat.add_right_comm, Nat.add_assoc]
  | column =>
    change p.1*(p.2+1)+p.1+(p.2+1)=net p+(p.1+1)
    unfold net
    rw [Nat.mul_succ, Nat.add_assoc _ p.1 (p.2+1), Nat.add_comm p.1, Nat.add_assoc _ 1, Nat.add_comm 1,
        ← Nat.add_assoc]

def build (q p : Place) (c : Nat → U) : Nat → Place
  | 0 => p
  | t+1 =>
    let z := build q p c t
    next z (dispatch q z (c t))

theorem inside_all {q p : Place} (v : Inside q p) (c : Nat → U) (t : Nat) : Inside q (build q p c t) := by
  induction t with
  | zero => exact v
  | succ t ih => exact respects ih (ready ih (c t))

theorem increase {q p : Place} {u : Action} (ok : Allowed q p u) :
    next p u=q ∨ total (next p u)=total p+1 := by
  cases u with
  | idle => exact .inl ok
  | row => exact .inr (Nat.succ_add _ _)
  | column => exact .inr rfl

theorem walk_length {q p : Place} (v : Inside q p) (c : Nat → U) (t : Nat) :
    total (build q p c t) ≤ total p+t ∧
    (build q p c t=q ∨ total (build q p c t)=total p+t) := by
  induction t with
  | zero => exact ⟨Nat.le_refl _,.inr rfl⟩
  | succ t ih =>
    let z := build q p c t
    let u := dispatch q z (c t)
    have h : Allowed q z u := ready (inside_all v _ t) _
    have a : total (next z u) ≤ total z+1 := by
      cases u with
      | idle => exact Nat.le_succ _
      | row => exact Nat.le_of_eq (Nat.succ_add _ _)
      | column => exact Nat.le_refl _
    refine ⟨Nat.le_trans a (Nat.succ_le_succ ih.1),?_⟩
    cases increase h with
    | inl e => exact .inl e
    | inr e =>
      cases ih.2 with
      | inr g => exact .inr (e.trans (congrArg Nat.succ g))
      | inl g =>
        apply Or.inl
        apply mass_unique _ _ (inside_all v _ _)
        change total q≤total (next z u)
        rw [e]
        change total q≤total (build q p c t)+1
        rw [g]
        exact Nat.le_succ _

theorem deadline {q p : Place} (v : Inside q p) (c : Nat → U) (t : Nat) :
    build q p c t=q ↔ total q ≤ total p+t := by
  obtain ⟨a,b⟩ := walk_length v c t
  constructor
  · intro e;rw [e] at a;exact a
  · intro f
    cases b with
    | inl e => exact e
    | inr e => exact mass_unique _ _ (inside_all v c t) (Nat.le_trans f (Nat.le_of_eq e.symm))

/- The charge unit may lie in any additive system satisfying these three measurement laws. -/
variable {R : Type}

structure Gauge (R : Type) where
  join : R → R → R
  mark : Nat → R
  combine : ∀ i j, join (mark i) (mark j)=mark (i+j)
  reflect : ∀ i j, mark i=mark j → i=j
  remove : ∀ x y k, join x (mark k)=join y (mark k) → x=y

def ordinary : Gauge Nat := ⟨(· + ·),id,fun _ _ => rfl,fun _ _ h => h,fun _ _ _ h => erase_suffix h⟩

def Balanced (G : Gauge R) (p : Place) (z : R) : Prop :=
  G.join z (G.mark (fees p))=G.mark (gross p)

theorem charge_iff (G : Gauge R) (p : Place) (z : R) :
    Balanced G p z ↔ z=G.mark (net p) := by
  have v : Balanced G p (G.mark (net p)) :=
    (G.combine _ _).trans (congrArg G.mark (split_bill p).symm)
  exact ⟨fun h => G.remove _ _ _ (h.trans v.symm),fun h => h.symm ▸ v⟩

theorem measure (G : Gauge R) (p : Place) (n : Nat) :
    Balanced G p (G.mark n) ↔ ProductMinus (p.1+2) (p.2+2) n := by
  apply (charge_iff _ _ _).trans
  apply Iff.trans _ (meters _ _).symm
  exact ⟨fun h => G.reflect _ _ h.symm,fun h => congrArg G.mark h.symm⟩

theorem conservation (G : Gauge R) (p : Place) (u : Action) {z z' : R} (before : Balanced G p z) :
    Balanced G (next p u) z' ↔ z'=G.join z (G.mark (credit p u)) := by
  apply (charge_iff _ _ _).trans
  rw [grows,(charge_iff _ _ _).mp before,G.combine]

def Books (G : Gauge R) (q p : Place) (c : Nat → U) (x : Nat → R) : Prop :=
  ∀ t, Balanced G (build q p c t) (x t)

def Flow (G : Gauge R) (q p : Place) (c : Nat → U) (x : Nat → R) : Prop :=
  x 0=G.mark (net p) ∧ ∀ t,
    let z := build q p c t
    x (t+1)=G.join (x t) (G.mark (credit z (dispatch q z (c t))))

theorem all_balances (G : Gauge R) (q p : Place) (c : Nat → U) (x : Nat → R) :
    Books G q p c x ↔ Flow G q p c x := by
  constructor
  · intro h
    exact ⟨(charge_iff _ _ _).mp (h 0),fun t => (conservation _ _ _ (h t)).mp (h (t+1))⟩
  · rintro ⟨i,f⟩ t
    induction t with
    | zero => exact (charge_iff G p _).mpr i
    | succ t ih => exact (conservation _ _ _ ih).mpr (f t)

theorem charge_path (G : Gauge R) (q p : Place) (c : Nat → U) :
    Flow G q p c (fun t => G.mark (net (build q p c t))) :=
  (all_balances _ _ _ _ _).mp (fun _ => (charge_iff _ _ _).mpr rfl)

theorem time_test {q p : Place} (v : Inside q p) {c : Nat → U} {x : Nat → R} {G : Gauge R}
    (law : Flow G q p c x) (t : Nat) : x t=G.mark (net q) ↔ total q ≤ total p+t := by
  apply Iff.trans _ (deadline v c t)
  have z := (charge_iff _ _ _).mp ((all_balances _ _ _ _ _).mpr law t)
  rw [z]
  exact ⟨fun h => net_unique _ _ (inside_all v _ _) (G.reflect _ _ h),
    fun h => congrArg G.mark (congrArg net h)⟩

def Strip (p : Place) : Prop := p.1=0 ∨ p.2=0

theorem time_bound (p : Place) : total p≤net p ∧ (total p=net p ↔ Strip p) := by
  refine ⟨total_le_net _,?_,?_⟩
  · intro h
    have e : 0=p.1*p.2 := by
      apply erase_suffix (c:=p.1)
      apply erase_suffix (c:=p.2)
      rw [Nat.zero_add]
      exact h
    cases t : p.1 with
    | zero => exact .inl t
    | succ a =>
      cases w : p.2 with
      | zero => exact .inr w
      | succ b =>
        rw [t,w] at e
        have l := Nat.mul_pos (Nat.zero_lt_succ a) (Nat.zero_lt_succ b)
        exact False.elim (Nat.not_le_of_gt l (Nat.le_of_eq e.symm))
  · unfold Strip net total
    rintro (e|e)
    · rw [e,Nat.zero_mul,Nat.zero_add]
    · rw [e,Nat.mul_zero,Nat.zero_add]

def clamp (v m : U) : U :=
  if v < m then v else m

def interior (ok side : U) : U :=
  if ok < 1 then 0 else if side < 2 then 0 else side-2

def calculate (x y : U) : U :=
  x*y+x+y

def lengthTag (x y : U) : U :=
  x+y

def choosePort (x y a b w : U) : U :=
  if x < a then
    if y < b then (if w < 1 then 1 else 2) else 1
  else if y < b then 2 else 0

def horizontal (f x : U) : U :=
  if f < 1 then x else if f < 2 then x+1 else x

def vertical (f y : U) : U :=
  if f < 2 then y else y+1

def amount (f x y : U) : U :=
  if f < 1 then 0 else if f < 2 then y+1 else x+1

def update (f x y z : U) : U :=
  z+amount f x y

abbrev Cell := U × U

def view (p : Cell) : Place := (p.1.toNat,p.2.toNat)

def measured (p : Cell) : U := calculate p.1 p.2

def portable (q : Cell) : Prop := net (view q)<M

def start (q raw : Cell) : Cell :=
  (clamp raw.1 q.1,clamp raw.2 q.2)

def model (a b n : U) : Cell :=
  let v := mounted a b n
  (interior v (height n b),interior v (width n b))

def code : Action → U
  | .idle => 0
  | .row => 1
  | .column => 2

def instruction (q p : Cell) (w : U) : U :=
  choosePort p.1 p.2 q.1 q.2 w

def evolve (q p : Cell) (w : U) : Cell :=
  let f := instruction q p w
  (horizontal f p.1,vertical f p.2)

theorem clip_le (v m : U) : (clamp v m).toNat ≤ m.toNat := by
  unfold clamp
  split
  next h => exact Nat.le_of_lt h
  next => exact Nat.le_refl _

theorem clip_id {v m : U} (h : v.toNat≤m.toNat) : clamp v m=v := by
  unfold clamp
  split
  next => rfl
  next f => exact UInt64.toNat_inj.mp (Nat.le_antisymm (Nat.le_of_not_gt f) h)

theorem initial (q raw : Cell) : Inside (view q) (view (start q raw)) :=
  ⟨clip_le _ _,clip_le _ _⟩

theorem exact_measure {p : Cell} (safe : portable p) : (measured p).toNat=net (view p) := by
  have v : p.1.toNat*p.2.toNat+p.1.toNat<M := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) safe
  have w : p.1.toNat*p.2.toNat<M := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) v
  have u : (p.1*p.2+p.1).toNat=p.1.toNat*p.2.toNat+p.1.toNat := by
    have j : (p.1*p.2).toNat+p.1.toNat<M := by rw [word_times w];exact v
    rw [word_plus j,word_times w]
  have e : (p.1*p.2+p.1).toNat+p.2.toNat<M := by rw [u];exact safe
  unfold measured calculate
  rw [word_plus e,u];rfl

theorem exact_length {q : Cell} (h : portable q) :
    (lengthTag q.1 q.2).toNat=total (view q) :=
  word_plus (Nat.lt_of_le_of_lt (total_le_net (view q)) h)

theorem issue (q p : Cell) (w : U) :
    instruction q p w=code (dispatch (view q) (view p) w) := by
  unfold instruction choosePort dispatch view
  dsimp only
  have iff_lt (x y : U) (u v : Action) :
      (if x < y then code u else code v) = code (if x.toNat < y.toNat then u else v) := by
    change (if x.toNat < y.toNat then code u else code v) = _
    split <;> rfl
  have e : (if w < 1 then (1:U) else 2) = code (if w<1 then .row else .column) := by
    split <;> rfl
  erw [e,iff_lt p.2 q.2 (if w<1 then .row else .column) .row,
    iff_lt p.2 q.2 .column .idle,iff_lt]

theorem coordinate {q : Cell} (p : Cell) (u : Action)
    (ok : Allowed (view q) (view p) u) :
    view (horizontal (code u) p.1,vertical (code u) p.2)=next (view p) u := by
  cases u with
  | idle => rfl
  | row =>
    have s : p.1.toNat+1<M := Nat.lt_of_le_of_lt ok (word_bound q.1)
    exact Prod.ext (word_plus s) rfl
  | column =>
    have s : p.2.toNat+1<M := Nat.lt_of_le_of_lt ok (word_bound q.2)
    exact Prod.ext rfl (word_plus s)

theorem movement {q p : Cell} (v : Inside (view q) (view p)) (w : U) :
    view (evolve q p w)=next (view p) (dispatch (view q) (view p) w) := by
  unfold evolve
  rw [issue]
  exact coordinate _ _ (ready v _)

theorem add_credit {p : Cell} {u : Action} (fit : credit (view p) u<M) :
    (amount (code u) p.1 p.2).toNat=credit (view p) u := by
  cases u with
  | idle => rfl
  | row => exact word_plus (x:=p.2) (y:=1) fit
  | column => exact word_plus (x:=p.1) (y:=1) fit

theorem change_exact {q p : Cell} (v : Inside (view q) (view p)) (fit : portable q)
    (w z : U) (t : z.toNat=net (view p)) :
    (update (instruction q p w) p.1 p.2 z).toNat=net (view (evolve q p w)) := by
  let u := dispatch (view q) (view p) w
  have e : net (view p)+credit (view p) u<M := by
    rw [←grows]
    exact Nat.lt_of_le_of_lt (net_limit (respects v (ready v _))) fit
  have f : credit (view p) u<M := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) e
  unfold update
  rw [movement v,issue,grows]
  have l : z.toNat+(amount (code u) p.1 p.2).toNat<M := by rw [t,add_credit f];exact e
  rw [word_plus l,t,add_credit f]

def motion (q raw : Cell) (c : Nat → U) : Nat → Cell
  | 0 => start q raw
  | t+1 => evolve q (motion q raw c t) (c t)

def meter (q raw : Cell) (c : Nat → U) : Nat → U
  | 0 => measured (start q raw)
  | t+1 =>
    let p := motion q raw c t
    update (instruction q p (c t)) p.1 p.2 (meter q raw c t)

theorem location (q raw : Cell) (c : Nat → U) (t : Nat) :
    view (motion q raw c t)=build (view q) (view (start q raw)) c t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : Inside (view q) (view (motion q raw c t)) := by
      rw [ih]
      exact inside_all (initial _ _) _ _
    rw [motion,movement e,ih]
    rfl

theorem interior_all (q raw : Cell) (c : Nat → U) (t : Nat) :
    Inside (view q) (view (motion q raw c t)) := by
  rw [location]
  exact inside_all (initial _ _) _ _

theorem meter_truth {q : Cell} (safe : portable q) (raw : Cell) (c : Nat → U) (t : Nat) :
    (meter q raw c t).toNat=net (view (motion q raw c t)) := by
  induction t with
  | zero => exact exact_measure (p:=start q raw) (Nat.lt_of_le_of_lt (net_limit (initial q raw)) safe)
  | succ t ih => exact change_exact (interior_all _ _ _ _) safe (c t) _ ih

theorem read_all {q : Cell} (safe : portable q) (raw : Cell) (c : Nat → U) (t : Nat) :
    meter q raw c t=measured (motion q raw c t) := by
  apply UInt64.toNat_inj.mp
  rw [meter_truth safe,exact_measure (p:=motion q raw c t)
      (Nat.lt_of_le_of_lt (net_limit (interior_all _ _ _ _)) safe)]

theorem balances_from_words {q : Cell} (safe : portable q) (G : Gauge R) (raw : Cell)
    (c : Nat → U) (x : Nat → R) :
    Books G (view q) (view (start q raw)) c x ↔ ∀ t, x t=G.mark (meter q raw c t).toNat := by
  constructor
  · intro h t
    rw [meter_truth safe,location]
    exact (charge_iff _ _ _).mp (h t)
  · intro h t
    apply (charge_iff _ _ _).mpr
    rw [h t,meter_truth safe,location]

theorem charge_meter {q : Cell} (safe : portable q) (G : Gauge R) (raw : Cell)
    (c : Nat → U) (x : Nat → R) :
    Flow G (view q) (view (start q raw)) c x ↔ ∀ t, x t=G.mark (meter q raw c t).toNat :=
  (all_balances _ _ _ _ _).symm.trans (balances_from_words safe G raw c x)

theorem word_deadline {q : Cell} (safe : portable q) (raw : Cell) (c : Nat → U) (t : Nat) :
    (meter q raw c t).toNat=net (view q) ↔
      (lengthTag q.1 q.2).toNat ≤ total (view (start q raw))+t := by
  rw [exact_length safe]
  have z : Flow ordinary (view q) (view (start q raw)) c (fun s => (meter q raw c s).toNat) :=
    (charge_meter safe _ _ _ _).mpr (fun _ => rfl)
  exact time_test (initial q raw) z t

theorem finite_time {q : Cell} (safe : portable q) (raw : Cell) (c : Nat → U) :
    meter q raw c (net (view q))=measured q := by
  apply UInt64.toNat_inj.mp
  rw [exact_measure safe]
  apply (word_deadline safe raw c _).mpr
  rw [exact_length safe]
  exact Nat.le_trans (total_le_net _) (Nat.le_add_left _ _)

theorem open_area {a b n : U} (s : mounted a b n=1) :
    (view (model a b n)).1+2=(height n b).toNat ∧
    (view (model a b n)).2+2=(width n b).toNat ∧
    (height n b).toNat≤a.toNat ∧ (width n b).toNat≤b.toNat ∧
    ProductMinus (height n b).toNat (width n b).toNat n.toNat := by
  obtain ⟨room,x,y,u,v,r⟩ := (certify_board a b n).mp s
  obtain ⟨h,p,t⟩ := lightest n b room
  have shift (z : U) (l : 2≤z.toNat) : (interior 1 z).toNat+2=z.toNat := by
    have d : ¬z<2 := Nat.not_lt_of_ge l
    unfold interior
    split
    next f => exact False.elim ((by decide : ¬(1:U)<1) f)
    next =>
      change (z-2).toNat+2=z.toNat
      rw [word_drop (x:=z) (y:=2) l]
      exact putBack l
  unfold model view
  rw [s]
  exact ⟨shift _ p.1,shift _ p.2.1,Nat.le_trans (t _ _ v r) u,h,p⟩

theorem correct_yield {a b n : U} (s : mounted a b n=1) : net (view (model a b n))=n.toNat := by
  obtain ⟨x,y,_,_,e⟩ := open_area s
  apply (meters _ _).mp
  rw [x,y]
  exact e

theorem no_open {a b n : U} (s : mounted a b n ≠ 1) :
    mounted a b n=0 ∧ model a b n=(0,0) := by
  have v : mounted a b n=0 := by
    revert s
    unfold mounted
    repeat' first | split | exact fun _ => rfl | exact fun h => False.elim (h rfl)
  unfold model
  rw [v]
  exact ⟨rfl,rfl⟩

theorem all_targets (a b n : U) : portable (model a b n) := by
  cases decEq (mounted a b n) 1 with
  | isTrue t => unfold portable;rw [correct_yield t];exact word_bound n
  | isFalse t => rw [(no_open t).2];exact (by decide : 0<M)

def Certified (G : Gauge R) (a b n : U) : Prop :=
  let q := model a b n
  (view q).1+2≤a.toNat ∧ (view q).2+2≤b.toNat ∧
  Balanced G (view q) (G.mark n.toNat)

theorem rectangle_meter (a b n : U) (s : mounted a b n=1) (G : Gauge R) :
    Certified G a b n ∧
    Evaluates (twoPorts (height n b).toNat (width n b).toNat) (Int.ofNat n.toNat) ∧
    measured (model a b n)=n := by
  obtain ⟨x,y,u,v,p⟩ := open_area s
  refine ⟨⟨Nat.le_trans (Nat.le_of_eq x) u,Nat.le_trans (Nat.le_of_eq y) v,
    (charge_iff _ _ _).mpr (congrArg G.mark (correct_yield s).symm)⟩,legacy_read p,?_⟩
  exact UInt64.toNat_inj.mp ((exact_measure (all_targets a b n)).trans (correct_yield s))

theorem time_paid {a b n : U} (s : mounted a b n=1) (raw : Cell) (c : Nat → U) (t : Nat) :
    let q := model a b n
    meter q raw c t=n ↔ (lengthTag q.1 q.2).toNat ≤ total (view (start q raw))+t := by
  let q := model a b n
  have e := word_deadline (all_targets a b n) raw c t
  rw [correct_yield s] at e
  exact ⟨fun h => e.mp (congrArg UInt64.toNat h),fun h => UInt64.toNat_inj.mp (e.mpr h)⟩

theorem deadline_fits {a b n : U} (s : mounted a b n=1) :
    let q := model a b n
    (lengthTag q.1 q.2).toNat≤n.toNat ∧
      ((lengthTag q.1 q.2).toNat=n.toNat ↔ height n b=2 ∨ width n b=2) := by
  dsimp only
  rw [exact_length (all_targets _ _ _)]
  obtain ⟨l,r,_,_,_⟩ := open_area s
  have w := time_bound (view (model a b n))
  rw [correct_yield s] at w
  have f (i : Nat) (x : U) (e : i+2=x.toNat) : i=0 ↔ x=2 := by
    constructor
    · intro z;subst i;exact UInt64.toNat_inj.mp e.symm
    · intro z;rw [z] at e;exact erase_suffix (c:=2) e
  exact ⟨w.1,w.2.trans ⟨fun z => z.elim (fun h => .inl ((f _ _ l).mp h)) (fun h => .inr ((f _ _ r).mp h)),
    fun z => z.elim (fun h => .inl ((f _ _ l).mpr h)) (fun h => .inr ((f _ _ r).mpr h))⟩⟩

theorem finish {a b n : U} (s : mounted a b n=1) (raw : Cell) (c : Nat → U) :
    meter (model a b n) raw c n.toNat=n := by
  apply (time_paid s raw c _).mpr
  exact Nat.le_trans (deadline_fits s).1 (Nat.le_add_left _ _)

def Service (G : Gauge R) (a b n : U) : Prop :=
  let q := model a b n
  Certified G a b n ∧
  Evaluates (twoPorts (height n b).toNat (width n b).toNat) (Int.ofNat n.toNat) ∧
  ∀ raw c,
    (∀ x, Flow G (view q) (view (start q raw)) c x ↔ ∀ t, x t=G.mark (meter q raw c t).toNat) ∧
    (∀ t, meter q raw c t=measured (motion q raw c t)) ∧
    (∀ t, meter q raw c t=n ↔ (lengthTag q.1 q.2).toNat ≤ total (view (start q raw))+t) ∧
    meter q raw c n.toNat=n

theorem delivered {a b n : U} (s : mounted a b n=1) (G : Gauge R) :
    Service G a b n := by
  obtain ⟨l,r,_⟩ := rectangle_meter a b n s G
  exact ⟨l,r,fun raw c => ⟨charge_meter (all_targets _ _ _) G raw c,
    read_all (all_targets _ _ _) raw c,time_paid s raw c,finish s raw c⟩⟩

theorem under_budget {a b n : U} {G : Gauge R} (e : Certified G a b n) :
    Possible a.toNat b.toNat n.toNat := ⟨_,_,e.1,e.2.1,(measure _ _ _).mp e.2.2⟩

theorem congruence (a b : U) (order : a.toNat≤b.toNat) (G : Gauge R) :
    available a b=1 ↔ ∀ n : U, Service G a b n := by
  constructor
  · intro h n
    exact delivered ((all_requests _ _ order).mp h n) G
  · intro h
    apply (universal_bit _ _ order).mpr
    apply (one_sample _ _ order).mpr
    exact under_budget (h _).1

theorem all_unsigned (n : U) :
    Service ordinary 139646832 18446744073709551558 n :=
  (congruence _ _ (by decide) _).mp rfl n

/- The net reading can hide the order of the openings. Clues need only be
   recorded at the even times preceding the shorter side's length. -/
abbrev zero : Place := (0,0)
abbrev Request := Nat → U
abbrev Bits := Nat → Bool

def Shallower (q : Place) (d : Nat) : Prop :=
  d≤q.1 ∧ d≤q.2 ∧ (q.1≤d ∨ q.2≤d)

def reached (q : Place) (c : Request) (t : Nat) := build q zero c t

def Reports (q : Place) (c v : Request) (n : Nat) : Prop :=
  ∀ t, t≤n → net (reached q c t)=net (reached q v t)

def Same (q : Place) (c v : Request) (n : Nat) : Prop :=
  ∀ t, t≤n → reached q c t=reached q v t

def direction (a : Action) : Bool :=
  match a with
  | .row => true
  | .idle => false
  | .column => false

def clue (q : Place) (c : Request) (i : Nat) : Bool :=
  direction (dispatch q (reached q c (i+i)) (c (i+i)))

theorem empty_inside (q : Place) : Inside q zero := ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem unequal_zero (i : Nat) : 0≠i+1 :=
  fun h => Nat.not_le_of_gt (Nat.zero_lt_succ i) (Nat.le_of_eq h.symm)

theorem identify {p q : Place} {u v : Action}
    (hu : Allowed q p u) (hv : Allowed q p v) (paid : net (next p u)=net (next p v))
    (note : p.1=p.2 → p.1<q.1 → p.2<q.2 → direction u=direction v) : u=v := by
  rw [grows,grows] at paid
  have e := erase_prefix paid
  cases u <;> cases v
  · rfl
  · exact False.elim (unequal_zero _ e)
  · exact False.elim (unequal_zero _ e)
  · exact False.elim (unequal_zero _ e.symm)
  · rfl
  · have c := note (Nat.succ.inj e.symm) hu hv
    exact False.elim ((by decide : true≠false) c)
  · exact False.elim (unequal_zero _ e.symm)
  · have c := note (Nat.succ.inj e) hv hu
    exact False.elim ((by decide : false≠true) c)
  · rfl

theorem at_crossing {q : Place} (c : Request) (t : Nat) (d : Nat) (m : Shallower q d)
    (e : (reached q c t).1=(reached q c t).2)
    (x : (reached q c t).1<q.1) (y : (reached q c t).2<q.2) :
    (reached q c t).1<d ∧ t=(reached q c t).1+(reached q c t).1 := by
  constructor
  · cases m.2.2 with
    | inl a => exact Nat.lt_of_lt_of_le x a
    | inr b => rw [e];exact Nat.lt_of_lt_of_le y b
  · cases (walk_length (empty_inside q) c t).2 with
    | inl w =>
      change reached q c t=q at w
      rw [w] at x
      exact False.elim (Nat.not_le_of_gt x (Nat.le_refl _))
    | inr w =>
      change (reached q c t).1+(reached q c t).2=0+t at w
      rw [Nat.zero_add,← e] at w
      exact w.symm

theorem read_path {q : Place} {c v : Request} {d n : Nat} (m : Shallower q d) (r : Reports q c v n)
    (saved : ∀ i, i<d → i+i<n → clue q c i=clue q v i) : Same q c v n := by
  intro t le
  induction t with
  | zero => rfl
  | succ t ih =>
    have i := ih (Nat.le_trans (Nat.le_succ _) le)
    have u := inside_all (empty_inside q) c t
    change Inside q (reached q c t) at u
    let p := reached q c t
    have j := r (t+1) le
    change net (next p (dispatch q p (c t))) =
      net (next (reached q v t) (dispatch q (reached q v t) (v t))) at j
    rw [←i] at j
    have h : dispatch q p (c t)=dispatch q p (v t) := by
      apply identify (ready u _) (ready u _) j
      intro e x y
      obtain ⟨l,s⟩ := at_crossing c t d m e x y
      have z := saved _ l (Nat.lt_of_le_of_lt (Nat.le_of_eq s.symm) (show t<n from le))
      unfold clue at z
      rw [←s,←i] at z
      exact z
    change next p (dispatch q p (c t))=next (reached q v t) (dispatch q (reached q v t) (v t))
    rw [←i,h]

def pairStart (b : Bool) : U := if b then 0 else 1
def pairEnd (b : Bool) : U := if b then 1 else 0

def zig : Bits → Nat → U
  | b,0 => pairStart (b 0)
  | b,1 => pairEnd (b 0)
  | b,t+2 => zig (fun i => b (i+1)) t

def middle (i : Nat) (v : Bool) : Place :=
  if v then (i+1,i) else (i,i+1)

theorem twice_step (i : Nat) : i+1+(i+1)=i+i+2 := by rw [Nat.succ_add];rfl

theorem even_zig (b : Bits) (i : Nat) : zig b (i+i)=pairStart (b i) := by
  induction i generalizing b with
  | zero => rfl
  | succ i ih =>
    rw [twice_step]
    exact ih (fun j => b (j+1))

theorem odd_zig (b : Bits) (i : Nat) : zig b (i+i+1)=pairEnd (b i) := by
  induction i generalizing b with
  | zero => rfl
  | succ i ih =>
    rw [twice_step]
    exact ih (fun j => b (j+1))

theorem even_odd : ∀ t : Nat, ∃ i, t=i+i ∨ t=i+i+1
  | 0 => ⟨0,.inl rfl⟩
  | 1 => ⟨0,.inr rfl⟩
  | t+2 => by
    obtain ⟨i,h⟩ := even_odd t
    refine ⟨i+1,?_⟩
    rw [twice_step]
    cases h with
    | inl v => exact .inl (congrArg (· + 2) v)
    | inr v => exact .inr (congrArg (· + 2) v)

theorem start_step {q : Place} {i : Nat} (a : i<q.1) (b : i<q.2) (v : Bool) :
    next (i,i) (dispatch q (i,i) (pairStart v))=middle i v := by
  unfold dispatch
  dsimp only
  split
  next => cases v <;> first | rfl | split <;> first | rfl | contradiction
  next h => exact False.elim (h a)

theorem end_step {q : Place} {i : Nat} (a : i<q.1) (b : i<q.2) (v : Bool) :
    next (middle i v) (dispatch q (middle i v) (pairEnd v))=(i+1,i+1) := by
  cases v
  · change next (i,i+1) (dispatch q (i,i+1) 0)=_
    unfold dispatch
    dsimp only
    split
    next =>
      split
      next => rfl
      next => rfl
    next f => exact False.elim (f a)
  · change next (i+1,i) (dispatch q (i+1,i) 1)=_
    unfold dispatch
    dsimp only
    split <;> first | rfl | split <;> first | rfl | contradiction

theorem reached_next (q : Place) (c : Request) (t : Nat) :
    reached q c (t+1)=next (reached q c t) (dispatch q (reached q c t) (c t)) := rfl

theorem square_at {q : Place} {i : Nat} (a : i≤q.1) (b : i≤q.2) (v : Bits) :
    reached q (zig v) (i+i)=(i,i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [twice_step,reached_next,reached_next,ih (Nat.le_of_succ_le a) (Nat.le_of_succ_le b),
      even_zig,odd_zig,start_step a b,end_step a b]

theorem between {q : Place} {i : Nat} (a : i<q.1) (b : i<q.2) (v : Bits) :
    reached q (zig v) (i+i+1)=middle i (v i) := by
  rw [reached_next,square_at (Nat.le_of_lt a) (Nat.le_of_lt b),even_zig,start_step a b]

theorem no_hint (i : Nat) (a b : Bool) : net (middle i a)=net (middle i b) := by
  have e : net (i+1,i)=net (i,i+1) := by
    change (i+1)*i+(i+1)+i=i*(i+1)+i+(i+1)
    rw [Nat.mul_comm,Nat.add_right_comm]
  cases a <;> cases b
  · rfl
  · exact e.symm
  · exact e
  · rfl

theorem distinguish {i : Nat} {a b : Bool} (h : middle i a=middle i b) : a=b := by
  have j := congrArg Prod.fst h
  have no : i≠i+1 := fun v => Nat.not_le_of_gt (Nat.lt_succ_self i) (Nat.le_of_eq v.symm)
  cases a <;> cases b
  · rfl
  · exact False.elim (no j)
  · exact False.elim (no j.symm)
  · rfl

def boundBits (d : Nat) (v : Bits) (i : Nat) := if i<d then v i else false

theorem after_all {d t : Nat} (a b : Bits) (h : d+d≤t) :
    zig (boundBits d a) t=zig (boundBits d b) t := by
  have same {i : Nat} (e : d+d≤i+i+1) : boundBits d a i=boundBits d b i := by
    unfold boundBits
    split
    next v =>
      have f : i+i+2≤d+d := (twice_step i) ▸ Nat.add_le_add v v
      exact False.elim (Nat.not_le_of_gt (Nat.lt_succ_self _) (Nat.le_trans f e))
    next => rfl
  obtain ⟨i,e⟩ := even_odd t
  cases e with
  | inl f =>
    subst t
    rw [even_zig,even_zig,same (Nat.le_trans h (Nat.le_succ _))]
  | inr f =>
    subst t
    rw [odd_zig,odd_zig,same h]

def paired (d : Nat) (v : Bits) : Request := zig (boundBits d v)

theorem indistinguishable {q : Place} {d : Nat} (short : Shallower q d) (a b : Bits) (t : Nat) :
    net (reached q (paired d a) t)=net (reached q (paired d b) t) := by
  cases Nat.decLe (d+d) t with
  | isTrue l =>
    obtain ⟨s,rfl⟩ := at_least l
    clear l
    apply congrArg net
    rw [Nat.add_comm s]
    induction s with
    | zero =>
      unfold paired
      rw [Nat.add_zero,square_at short.1 short.2.1,square_at short.1 short.2.1]
    | succ i ih =>
      rw [Nat.add_succ,reached_next,reached_next,ih]
      exact congrArg (fun w => next _ (dispatch q (reached q (paired d b) (d+d+i)) w))
        (after_all a b (Nat.le_add_right _ _))
  | isFalse l =>
    obtain ⟨i,h⟩ := even_odd t
    have low : i<d := by
      cases Nat.decLt i d with
      | isTrue e => exact e
      | isFalse e =>
        have w := Nat.le_of_not_gt e
        have u := Nat.add_le_add w w
        cases h with
        | inl z => exact False.elim (l (z.symm ▸ u))
        | inr z => exact False.elim (l (z.symm ▸ Nat.le_trans u (Nat.le_succ _)))
    have x := Nat.lt_of_lt_of_le low short.1
    have y := Nat.lt_of_lt_of_le low short.2.1
    unfold paired
    cases h with
    | inl z => rw [z,square_at (Nat.le_of_lt x) (Nat.le_of_lt y),square_at (Nat.le_of_lt x) (Nat.le_of_lt y)]
    | inr z => rw [z,between x y,between x y]; exact no_hint _ _ _

def put (v : Bits) : Nat → Nat
  | 0 => 0
  | i+1 => if v i then put v i + 2^i else put v i

theorem put_range (v : Bits) (i : Nat) : put v i < 2^i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [put,Nat.pow_succ,Nat.mul_two]
    split
    next => exact Nat.add_lt_add_of_lt_of_le ih (Nat.le_refl _)
    next => exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)

theorem put_injective (a b : Bits) (t : Nat) (e : put a t=put b t) :
    ∀ i, i<t → a i=b i := by
  induction t with
  | zero => exact fun i h => False.elim (Nat.not_lt_zero i h)
  | succ t ih =>
    have ex : a t=b t ∧ put a t=put b t := by
      rw [put,put] at e
      cases ha : a t <;> cases hb : b t <;> rw [ha,hb] at e
      · exact ⟨rfl,e⟩
      · have le : 2^t≤put a t := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq e.symm)
        exact False.elim (Nat.not_le_of_gt (put_range a t) le)
      · have le : 2^t≤put b t := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq e)
        exact False.elim (Nat.not_le_of_gt (put_range b t) le)
      · exact ⟨rfl,erase_suffix (c:=2^t) e⟩
    intro i u
    cases Nat.decEq i t with
    | isTrue s => rw [s];exact ex.1
    | isFalse s => exact ih ex.2 i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ u) s)

def reduced (h i : Nat) : Nat := if i<h then i else i-h
def lastDigit (h i : Nat) : Bool := if i<h then false else true

theorem smaller_row {h i : Nat} (e : i<h+h) : reduced h i<h := by
  unfold reduced
  split
  next v => exact v
  next v =>
    have k := putBack (Nat.le_of_not_gt v)
    cases Nat.decLt (i-h) h with
    | isTrue u => exact u
    | isFalse u =>
      have s := Nat.add_le_add_right (Nat.le_of_not_gt u) h
      rw [k] at s
      exact False.elim (Nat.not_le_of_gt e s)

theorem last_pair (h i : Nat) : (if lastDigit h i then reduced h i+h else reduced h i)=i := by
  unfold lastDigit reduced
  split
  next => rfl
  next f => exact putBack (Nat.le_of_not_gt f)

theorem separate_names (d : Nat) :
    ∃ f : Nat → Bits, ∀ i j, i<2^d → j<2^d → (∀ k, k<d → f i k=f j k) → i=j := by
  induction d with
  | zero =>
    refine ⟨fun _ _ => false,?_⟩
    intro i j l r _
    have unit {n : Nat} (h : n<1) : n=0 := Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.zero_le _)
    exact (unit l).trans (unit r).symm
  | succ d ih =>
    obtain ⟨f,who⟩ := ih
    let h := 2^d
    let g (i k : Nat) := if k<d then f (reduced h i) k else lastDigit h i
    refine ⟨g,?_⟩
    intro i j l r e
    rw [Nat.pow_succ,Nat.mul_two] at l r
    have low : reduced h i=reduced h j := by
      apply who _ _ (smaller_row l) (smaller_row r)
      intro k s
      have u := e _ (Nat.lt_trans s (Nat.lt_succ_self _))
      unfold g at u
      split at u
      next => exact u
      next t => exact False.elim (t s)
    have high : lastDigit h i=lastDigit h j := by
      have u := e d (Nat.lt_succ_self _)
      unfold g at u
      split at u
      next t => exact False.elim (Nat.not_le_of_gt t (Nat.le_refl d))
      next => exact u
    have a := last_pair h i
    rw [low,high,last_pair] at a
    exact a.symm

def Recover (q : Place) (K : Nat) : Prop :=
  ∃ advice : Request → Nat, (∀ c, advice c < K) ∧ ∀ c v, advice c=advice v →
    (∀ t, net (reached q c t)=net (reached q v t)) → ∀ t, reached q c t=reached q v t

theorem same_bits {q : Place} {d : Nat} (m : Shallower q d) (x y : Bits)
    (e : ∀ t, reached q (paired d x) t=reached q (paired d y) t) :
    ∀ i, i<d → x i=y i := by
  intro i h
  have a := Nat.lt_of_lt_of_le h m.1
  have b := Nat.lt_of_lt_of_le h m.2.1
  have w := e (i+i+1)
  unfold paired at w
  rw [between a b,between a b] at w
  have v := distinguish w
  unfold boundBits at v
  split at v
  next => exact v
  next g => exact False.elim (g h)

theorem cost_lower {q : Place} {d K : Nat} (m : Shallower q d) (law : Recover q K) :
    2^d≤K := by
  obtain ⟨guess,room,f⟩ := law
  cases Nat.decLe (2^d) K with
  | isTrue a => exact a
  | isFalse a =>
    have s := Nat.lt_of_not_ge a
    obtain ⟨family,h⟩ := separate_names d
    obtain ⟨i,u,j,v,diff,e⟩ := pigeonhole_nat K (fun t => guess (paired d (family t))) (fun _ _ => room _)
    have link := f _ _ e (indistinguishable m _ _)
    exact False.elim (diff (h i j (Nat.lt_of_le_of_lt u s) (Nat.lt_of_le_of_lt v s)
       (same_bits m _ _ link)))

theorem cost_exact {q : Place} {d : Nat} (m : Shallower q d) (K : Nat) :
    Recover q K ↔ 2^d≤K := by
  constructor
  · exact cost_lower m
  · intro l
    refine ⟨fun v => put (clue q v) d,fun _ => Nat.lt_of_lt_of_le (put_range _ _) l,?_⟩
    intro c v e histories t
    exact read_path (q:=q) (c:=c) (v:=v) (n:=t) m (fun j _ => histories j)
      (fun i a _ => put_injective _ _ d e i a) _ (Nat.le_refl t)

theorem net_flip (a b : Nat) : net (a,b)=net (b,a) := by
  change a*b+a+b=b*a+b+a
  rw [Nat.mul_comm a b, Nat.add_right_comm]

theorem sorted {q : Place} {x : Nat} (a : Shallower q x) :
    ∃ y, x≤y ∧ total q=x+y ∧ net q=net (x,y) := by
  cases a.2.2 with
  | inl l =>
    have e := Nat.le_antisymm a.1 l
    exact ⟨q.2,a.2.1,by rw [e] <;> rfl,by rw [e] <;> rfl⟩
  | inr r =>
    have e := Nat.le_antisymm a.2.1 r
    exact ⟨q.1,a.1,by rw [e,Nat.add_comm];rfl,by rw [e,net_flip] <;> rfl⟩

theorem footprint (x y : Nat) : (x+1)*(x+y)=net (x,y)+x*x := by
  change (x+1)*(x+y)=x*y+x+y+x*x
  rw [Nat.succ_mul,Nat.mul_add]
  conv => lhs; simp only [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
  conv => rhs; simp only [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]

theorem overhead (x u v : Nat) :
    net (u+x,v+x)+x*x=(x+1)*(u+x+(v+x))+u*v := by
  change (u+x)*(v+x)+(u+x)+(v+x)+x*x=(x+1)*(u+x+(v+x))+u*v
  rw [Nat.succ_mul,Nat.mul_comm (u+x),Nat.mul_add,Nat.mul_comm (v+x) u,
    Nat.mul_comm (v+x) x,Nat.mul_add u v,Nat.mul_comm u x]
  conv => lhs; simp only [Nat.mul_add,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
  conv => rhs; simp only [Nat.mul_add,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]

theorem quicker {p q : Place} {x y : Nat} (a : Shallower p x) (b : Shallower q y)
    (e : net p=net q) (h : x<y) : total q<total p := by
  obtain ⟨z,_,sz,vz⟩ := sorted a
  obtain ⟨w,wy,sw,vw⟩ := sorted b
  obtain ⟨u,eu⟩ := at_least (Nat.le_of_lt h)
  obtain ⟨v,ev⟩ := at_least (Nat.le_trans (Nat.le_of_lt h) wy)
  have ep : (x+1)*total p=(x+1)*total q+u*v := by
    rw [sz,sw,footprint,← vz,e,vw,eu,ev,overhead]
  have up : 0<u := by
    cases u with
    | zero => rw [Nat.zero_add] at eu; exact False.elim ((Nat.ne_of_lt h) eu.symm)
    | succ i => exact Nat.zero_lt_succ i
  have vp : 0<v := by
    cases v with
    | zero => rw [Nat.zero_add] at ev; exact False.elim ((Nat.ne_of_lt (Nat.lt_of_lt_of_le h wy)) ev.symm)
    | succ i => exact Nat.zero_lt_succ i
  apply Nat.lt_of_not_ge
  intro bad
  have lt : (x+1)*total q < (x+1)*total p := by
    rw [ep]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos up vp)
  exact (Nat.not_le_of_lt lt) (Nat.mul_le_mul_left _ bad)

theorem same_length {p q : Place} {x : Nat} (a : Shallower p x) (b : Shallower q x)
    (e : net p=net q) : total p=total q := by
  obtain ⟨z,_,sz,vz⟩ := sorted a
  obtain ⟨w,_,sw,vw⟩ := sorted b
  rw [sz,sw]
  have h := vz.symm.trans (e.trans vw)
  have f : (x,z)=(x,w) := by
    cases Nat.le_total z w with
    | inl l => exact net_unique _ _ ⟨Nat.le_refl _,l⟩ h
    | inr l => exact (net_unique (x,w) (x,z) ⟨Nat.le_refl _,l⟩ h.symm).symm
  exact congrArg total f

theorem time_bits {p q : Place} {x y : Nat} (a : Shallower p x) (b : Shallower q y)
    (e : net p=net q) : total q<total p ↔ x<y := by
  refine ⟨?_,quicker a b e⟩
  intro t
  apply Nat.lt_of_not_ge
  intro l
  cases Nat.eq_or_lt_of_le l with
  | inl g => rw [g] at b; exact (Nat.ne_of_lt t) (same_length b a e.symm)
  | inr g => exact (Nat.not_le_of_lt t) (Nat.le_of_lt (quicker b a e.symm g))

theorem storage_inc {j k : Nat} (h : j<k) : 2^j < (2:Nat)^k := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_two]
    have lt : 2^k < 2^k+(2:Nat)^k := Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl e => rw [e];exact lt
    | inr g => exact Nat.lt_trans (ih g) lt

theorem storage_iff (j k : Nat) : 2^j ≤ (2:Nat)^k ↔ j≤k := by
  constructor
  · intro l
    exact Nat.le_of_not_gt fun h => (Nat.not_le_of_lt (storage_inc h)) l
  · intro l
    cases Nat.eq_or_lt_of_le l with
    | inl e => rw [e];exact Nat.le_refl _
    | inr g => exact Nat.le_of_lt (storage_inc g)

def Archive (q : Place) (j : Nat) : Prop := Recover q (2^j)

theorem bits_needed {q : Place} {d : Nat} (a : Shallower q d) (j : Nat) :
    Archive q j ↔ d≤j := (cost_exact a (2^j)).trans (storage_iff d j)

theorem short_side (p : Place) : ∃ d, Shallower p d := by
  cases Nat.le_total p.1 p.2 with
  | inl l => exact ⟨p.1,Nat.le_refl _,l,Or.inl (Nat.le_refl _)⟩
  | inr l => exact ⟨p.2,l,Nat.le_refl _,Or.inr (Nat.le_refl _)⟩

theorem faster_iff {p q : Place} (e : net p=net q) :
    total q<total p ↔ ∃ j, Archive p j ∧ ¬ Archive q j := by
  obtain ⟨x,a⟩ := short_side p
  obtain ⟨y,b⟩ := short_side q
  apply (time_bits a b e).trans
  constructor
  · intro l
    exact ⟨x,(bits_needed a x).mpr (Nat.le_refl _),fun f => (Nat.not_le_of_lt l) ((bits_needed b x).mp f)⟩
  · rintro ⟨j,r,s⟩
    exact Nat.lt_of_not_ge fun l => s ((bits_needed b j).mpr (Nat.le_trans l ((bits_needed a j).mp r)))

abbrev fresh : Cell := (0,0)

def Logbook (q : Cell) (j : Nat) : Prop :=
  ∃ advice : Request → Nat, (∀ c, advice c < 2^j) ∧ ∀ c v, advice c=advice v →
    (∀ t, meter q fresh c t=meter q fresh v t) → ∀ t, motion q fresh c t=motion q fresh v t

theorem clear (q : Cell) : view (start q fresh)=zero := by
  change view (clamp 0 q.1,clamp 0 q.2)=zero
  have z (r : U) : clamp 0 r=0 := clip_id (Nat.zero_le _)
  rw [z,z];rfl

theorem consistent (q : Cell) (c : Request) (t : Nat) :
    view (motion q fresh c t)=reached (view q) c t := by
  rw [location,clear];rfl

theorem level {q : Cell} (safe : portable q) (c : Request) (t : Nat) :
    (meter q fresh c t).toNat=net (reached (view q) c t) := by
  rw [meter_truth safe,consistent]

theorem fresh_deadline {q : Cell} (safe : portable q) (c : Request) (t : Nat) :
    (meter q fresh c t).toNat=net (view q) ↔ total (view q)≤t := by
  apply (word_deadline safe fresh c t).trans
  rw [clear,exact_length safe]
  change total (view q) ≤ 0+t ↔ _
  rw [Nat.zero_add]

theorem separate {x y : Cell} (e : view x=view y) : x=y := by
  have a : x.1=y.1 := UInt64.toNat_inj.mp (congrArg Prod.fst e)
  have b : x.2=y.2 := UInt64.toNat_inj.mp (congrArg Prod.snd e)
  exact Prod.ext a b

theorem logbook_iff {q : Cell} (safe : portable q) (j : Nat) :
    Logbook q j ↔ Archive (view q) j := by
  constructor
  · rintro ⟨g,b,f⟩
    refine ⟨g,b,?_⟩
    intro c v e r t
    have same (i : Nat) : meter q fresh c i=meter q fresh v i :=
      UInt64.toNat_inj.mp ((level safe c i).trans ((r i).trans (level safe v i).symm))
    exact (consistent q c t).symm.trans ((congrArg view (f c v e same t)).trans (consistent q v t))
  · rintro ⟨g,b,f⟩
    refine ⟨g,b,?_⟩
    intro c v e r t
    have same (i : Nat) : net (reached (view q) c i)=net (reached (view q) v i) :=
      (level safe c i).symm.trans ((congrArg UInt64.toNat (r i)).trans (level safe v i))
    exact separate ((consistent q c t).trans ((f c v e same t).trans (consistent q v t).symm))

theorem log_cost {q : Cell} (safe : portable q) {x : Nat} (a : Shallower (view q) x) (j : Nat) :
    Logbook q j ↔ x≤j := (logbook_iff safe j).trans (bits_needed a j)

theorem comparison {p q : Cell} (s : portable p) (e : net (view p)=net (view q)) :
    lengthTag q.1 q.2 < lengthTag p.1 p.2 ↔ ∃ j, Logbook p j ∧ ¬ Logbook q j := by
  have t : portable q := Nat.lt_of_le_of_lt (Nat.le_of_eq e.symm) s
  change (lengthTag q.1 q.2).toNat < (lengthTag p.1 p.2).toNat ↔ _
  rw [exact_length t,exact_length s]
  apply (faster_iff e).trans
  constructor
  · rintro ⟨j,h,g⟩
    exact ⟨j,(logbook_iff s j).mpr h,fun u => g ((logbook_iff t j).mp u)⟩
  · rintro ⟨j,h,g⟩
    exact ⟨j,(logbook_iff s j).mp h,fun u => g ((logbook_iff t j).mpr u)⟩

theorem rotate_yield {a b n : Nat} (p : ProductMinus a b n) : ProductMinus b a n :=
  ⟨p.2.1,p.1,by rw [Nat.mul_comm,Nat.add_comm b]; exact p.2.2⟩

def Fits (a b n : U) (q : Cell) : Prop :=
  (view q).1+2≤a.toNat ∧ (view q).2+2≤b.toNat ∧ net (view q)=n.toNat

theorem factory {a b n : U} (s : mounted a b n=1) : Fits a b n (model a b n) := by
  obtain ⟨x,y,u,v,_⟩ := open_area s
  exact ⟨Nat.le_trans (Nat.le_of_eq x) u,Nat.le_trans (Nat.le_of_eq y) v,correct_yield s⟩

theorem chosen {a b n : U} (order : a.toNat≤b.toNat) (s : mounted a b n=1)
    {q : Cell} (f : Fits a b n q) :
    (view (model a b n)).1≤(view q).1 ∧ (view (model a b n)).1≤(view q).2 := by
  have minH := (lightest n b (((certify_board a b n).mp s).1)).2.2
  have step (i : Nat) (l : (height n b).toNat≤i+2) : (view (model a b n)).1≤i :=
    Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq (open_area s).1) l))
  have g := (meters (view q) _).mpr f.2.2
  exact ⟨step _ (minH _ _ f.2.1 g),step _ (minH _ _ (Nat.le_trans f.1 order) (rotate_yield g))⟩

theorem least_log {a b n : U} (order : a.toNat≤b.toNat) (s : mounted a b n=1) (j : Nat) :
    Logbook (model a b n) j ↔ (view (model a b n)).1≤j := by
  have c := chosen order s (factory s)
  exact log_cost (all_targets a b n) ⟨c.1,c.2,Or.inl c.1⟩ j

theorem economy {a b n : U} (order : a.toNat≤b.toNat) (s : mounted a b n=1)
    {q : Cell} (f : Fits a b n q) :
    let p := model a b n
    (∀ j, Logbook q j → Logbook p j) ∧ (lengthTag q.1 q.2).toNat≤(lengthTag p.1 p.2).toNat := by
  have fit : portable q := Nat.lt_of_le_of_lt (Nat.le_of_eq f.2.2) (word_bound n)
  have link (j : Nat) (r : Logbook q j) : Logbook (model a b n) j := by
    obtain ⟨d,m⟩ := short_side (view q)
    apply (least_log order s j).mpr
    apply Nat.le_trans _ ((log_cost fit m j).mp r)
    cases m.2.2 with
    | inl l => exact Nat.le_trans (chosen order s f).1 l
    | inr l => exact Nat.le_trans (chosen order s f).2 l
  refine ⟨link,?_⟩
  apply Nat.le_of_not_gt
  intro l
  obtain ⟨j,r,h⟩ := (comparison fit (f.2.2.trans (correct_yield s).symm)).mp l
  exact h (link j r)

theorem speed {p : Cell} {d : Nat} (square : view p=(d,d)) (s : portable p)
    {q : Cell} (e : net (view q)=net (view p)) :
    (∀ j, Logbook p j → Logbook q j) ∧ (lengthTag p.1 p.2).toNat≤(lengthTag q.1 q.2).toNat := by
  have fit : portable q := Nat.lt_of_le_of_lt (Nat.le_of_eq e) s
  have link (j : Nat) (r : Logbook p j) : Logbook q j := by
    obtain ⟨x,m⟩ := short_side (view q)
    have h : Shallower (view p) d := by
      rw [square];exact ⟨Nat.le_refl _,Nat.le_refl _,Or.inl (Nat.le_refl _)⟩
    apply (log_cost fit m j).mpr
    apply Nat.le_trans _ ((log_cost s h j).mp r)
    apply Nat.le_of_not_gt
    intro l
    have u : Inside (view q) (view p) := by
      rw [square];exact ⟨Nat.le_trans (Nat.le_of_lt l) m.1,Nat.le_trans (Nat.le_of_lt l) m.2.1⟩
    rw [← net_unique _ _ u e.symm,square] at m
    exact (Nat.not_le_of_lt l) m.1
  refine ⟨link,?_⟩
  apply Nat.le_of_not_gt
  intro l
  obtain ⟨j,r,h⟩ := (comparison s e.symm).mp l
  exact h (link j r)

abbrev panel : U := 4294967297
abbrev beam : U := 18446744073709551558
abbrev largest : U := 18446744073709551615
abbrev strip : Cell := (1,9223372036854775807)
abbrev slab : Cell := (4294967295,4294967295)

theorem extreme_pair :
    Fits panel beam largest strip ∧ Fits panel beam largest slab ∧
    model panel beam largest=strip ∧
    (∀ j, Logbook strip j ↔ 1≤j) ∧ (∀ j, Logbook slab j ↔ 4294967295≤j) ∧
    (∀ c t, meter strip fresh c t=largest ↔ 9223372036854775808≤t) ∧
    (∀ c t, meter slab fresh c t=largest ↔ 8589934590≤t) := by
  have a : Fits panel beam largest strip := ⟨by decide,by decide,rfl⟩
  have b : Fits panel beam largest slab := ⟨by decide,by decide,rfl⟩
  have reach (q : Cell) (v : portable q) (e : net (view q)=largest.toNat) (c : Request) (t : Nat) :
      meter q fresh c t=largest ↔ total (view q)≤t := by
    have r := fresh_deadline v c t
    rw [e] at r
    exact ⟨fun h => r.mp (congrArg UInt64.toNat h),fun h => UInt64.toNat_inj.mp (r.mpr h)⟩
  have vs : portable strip := word_bound largest
  have vb : portable slab := word_bound largest
  have sa : Shallower (view strip) 1 := ⟨by decide,by decide,Or.inl (by decide)⟩
  have sb : Shallower (view slab) 4294967295 := ⟨by decide,by decide,Or.inl (by decide)⟩
  exact ⟨a,b,rfl,log_cost vs sa,log_cost vb sb,reach strip vs a.2.2,reach slab vb b.2.2⟩

theorem extreme_all {q : Cell} (f : Fits panel beam largest q) :
    (8589934590≤(lengthTag q.1 q.2).toNat ∧ (lengthTag q.1 q.2).toNat≤9223372036854775808) ∧
    Logbook q 4294967295 ∧ ¬ Logbook q 0 := by
  have a := economy (by decide : panel.toNat≤beam.toNat) (n:=largest) rfl f
  have b := speed (p:=slab) (d:=4294967295) rfl (word_bound largest) (q:=q) f.2.2
  obtain ⟨_,_,_,x,y,_⟩ := extreme_pair
  exact ⟨⟨b.2,a.2⟩,b.1 _ ((y _).mpr (Nat.le_refl _)),fun h => Nat.not_lt_zero 0 ((x 0).mp (a.1 0 h))⟩

end
end Layout
end Erdos493
