set_option genInjectivity false
/-!
EXACT DECLARATION-LEVEL EXTRACT of a larger zero-import source (4146 lines; source sha256 prefixes: c2e044922384facc).
Kept: 218 target theorems and every declaration that their statements and proofs use.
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

theorem natMulAssoc (a b c : Nat) : (a*b)*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

end WordRecoveryBasis

namespace WordArithmetic

theorem subAdd {a b : Nat} (h : b≤a) : a-b+b=a := by
  obtain ⟨k,hk⟩ := Nat.le.dest h
  subst a
  induction b generalizing k with
  | zero => rw [Nat.zero_add]; rfl
  | succ b ih =>
    rw [Nat.succ_add,Nat.succ_sub_succ_eq_sub]
    exact congrArg Nat.succ (ih k (Nat.le_add_right _ _))

theorem modSmall (x y : Nat) (h : x<y) : Nat.modCore x y=x := by
  unfold Nat.modCore
  split
  · rw [Nat.modCore.go]
    split
    · exact False.elim (Nat.not_le_of_gt h (by assumption))
    · rfl
  · rfl

theorem modCore (x y : Nat) (hy : 0<y) : Nat.modCore x y=x%y := by
  cases x with
  | zero => exact modSmall 0 y hy
  | succ n =>
    change Nat.modCore (n+1) y = (if y≤n+1 then Nat.modCore (n+1) y else n+1)
    split
    · rfl
    · exact modSmall _ _ (Nat.lt_of_not_ge (by assumption))

theorem pairGo (y : Nat) (hy : 0<y) (f x : Nat) (hf : x<f) :
    y * Nat.div.go y hy f x hf + Nat.modCore.go y hy f x hf = x := by
  induction f generalizing x with
  | zero => exact False.elim (Nat.not_succ_le_zero x hf)
  | succ f ih =>
    rw [Nat.div.go, Nat.modCore.go]
    split
    · rename_i hx
      rw [Nat.mul_succ,Nat.add_right_comm,ih,subAdd hx]
    · exact Nat.zero_add x

theorem division (x y : Nat) (hy : 0<y) : y*(x/y)+x%y=x := by
  rw [←modCore x y hy]
  change y*Nat.div x y+Nat.modCore x y=x
  unfold Nat.div Nat.modCore
  split
  · apply pairGo
  · contradiction

theorem uniqueQuot {y q r q' r' : Nat} (hr : r<y) (hs : r'<y)
    (h : y*q+r=y*q'+r') : q=q' := by
  have forbid : ∀ a b c d : Nat, c<y → a<b → y*a+c≠y*b+d := by
    intro a b c d hc hab e
    have lt : y*a+c<y*(a+1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left hc _
    have le := Nat.le_trans (Nat.mul_le_mul_left y hab) (Nat.le_add_right (y*b) d)
    exact Nat.lt_irrefl _ (e ▸ Nat.lt_of_lt_of_le lt le)
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun hab => forbid _ _ _ _ hs hab h.symm))
    (Nat.le_of_not_gt (fun hab => forbid _ _ _ _ hr hab h))

theorem remainder_lt (x y : Nat) (hy : 0<y) : x%y<y := by
  rw [←modCore _ _ hy]
  exact Nat.modCore_lt hy

theorem cancelAdd (a : Nat) {b c : Nat} (h : a+b=a+c) : b=c := by
  induction a with
  | zero => rw [Nat.zero_add,Nat.zero_add] at h; exact h
  | succ a ih => rw [Nat.succ_add,Nat.succ_add] at h; exact ih (Nat.succ.inj h)

theorem components (x y q r : Nat) (hy : 0<y) (hr : r<y) (e : y*q+r=x) :
    x/y=q ∧ x%y=r := by
  have k := division x y hy
  have t := k.trans e.symm
  have l := uniqueQuot (remainder_lt _ _ hy) hr t
  rw [l] at t
  exact ⟨l,cancelAdd _ t⟩

end WordArithmetic

namespace Firmware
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

theorem rightDistrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

local macro "nac" : tactic => `(tactic| (simp only [-eq_self, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]; rfl))

/-! ## Wrapping subtraction of natural numbers modulo `M` -/

/-- Subtraction without borrow is exact. -/
theorem wrapSubExact {M a b : Nat} (hM : 0 < M) (hab : b ≤ a) (ha : a < M) : (M - b + a) % M = a - b := by
  have hb : b ≤ M := Nat.le_trans hab (Nat.le_of_lt ha)
  have x : (a - b) + (M - b + b) = M - b + ((a - b) + b) := by nac
  rw [putBack hb, putBack hab] at x
  rw [← x, period _ _ hM]
  exact modSmall (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)

end Firmware
/-! Finite prime powers, factorials, and integer Chebyshev bounds. -/
set_option genInjectivity false
set_option genCtorIdx false
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace ExplicitANT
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

universe u
private theorem branchYes {p : Prop} [i : Decidable p] {α : Sort u} {f : p → α} {g : ¬ p → α}
    (h : p) : dite p f g = f h := by cases i with | isTrue _ => rfl | isFalse no => exact False.elim (no h)

private theorem branchNo {p : Prop} [i : Decidable p] {α : Sort u} {f : p → α} {g : ¬ p → α}
    (h : ¬p) : dite p f g = g h := by cases i with | isTrue yes => exact False.elim (h yes) | isFalse _ => rfl

private theorem subtractTail (x n : Nat) : x+n-n=x := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Nat.succ_sub_succ_eq_sub _ _).trans ih

private theorem quotientFuel (d : Nat) (hd : 0<d) (fuel x : Nat) (hf : x<fuel)
    (q r : Nat) (hr : r<d) (hx : x=d*q+r) : Nat.div.go d hd fuel x hf=q := by
  induction fuel generalizing x q with
  | zero => exact False.elim (Nat.not_lt_zero _ hf)
  | succ f ih =>
    rw [Nat.div.go.eq_1]; cases q with
    | zero => have e : x=r := hx.trans (Nat.zero_add _); exact branchNo (e ▸ Nat.not_le_of_gt hr)
    | succ q =>
      have e : x=d*q+r+d := hx.trans (Nat.add_right_comm _ _ _)
      have le : d≤x := e ▸ Nat.le_add_left _ _
      rw [branchYes le]; apply congrArg Nat.succ;apply ih
      rw [e];exact subtractTail _ _
theorem floor_of_remainder (d q r : Nat) (hr : r<d) : (d*q+r)/d=q := by
  have hd := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  change Nat.div _ _=_;rw [Nat.div.eq_def,branchYes hd];exact quotientFuel d hd _ _ _ q r hr rfl
private theorem remainder_exists (d n : Nat) (hd : 0<d) : ∃ q r, n=d*q+r ∧ r<d := by
  induction n with
  | zero => exact ⟨0,0,rfl,hd⟩
  | succ n ih =>
    obtain ⟨q,r,e,hr⟩ := ih
    cases Nat.lt_or_eq_of_le hr with
    | inl l => exact ⟨q,r+1,congrArg Nat.succ e,l⟩
    | inr h => exact ⟨q+1,0,(congrArg Nat.succ e).trans (congrArg (d*q+·) h),hd⟩

def divB (d n : Nat) := decide (n=d*(n/d))
theorem divB_sound (d n : Nat) (hd : 0<d) : divB d n=true ↔ d ∣ n := by
  constructor
  · intro h;exact ⟨n/d,of_decide_eq_true h⟩
  · intro ⟨q,h⟩;apply decide_eq_true;rw [h];exact congrArg (d*·) (floor_of_remainder d q 0 hd).symm

def sum (n : Nat) (f : Nat → Nat) : Nat := Nat.rec 0 (fun i a => a+f (i+1)) n
def product (n : Nat) (f : Nat → Nat) : Nat := Nat.rec 1 (fun i a => a*f (i+1)) n
def factorial (n : Nat) := product n id

def allBelow (n : Nat) (f : Nat → Bool) : Bool := Nat.rec true (fun i a => a && f i) n
private theorem and_true {a b : Bool} : (a && b)=true ↔ a=true ∧ b=true := by
  cases a <;> cases b <;> constructor <;> intro h <;> first | exact ⟨rfl,rfl⟩ | rfl | exact False.elim (Bool.noConfusion h.1) | exact False.elim (Bool.noConfusion h.2) | exact False.elim (Bool.noConfusion h)
private theorem all_iff (n : Nat) (f : Nat → Bool) : allBelow n f=true ↔ ∀ i, i<n → f i=true := by
  induction n with
  | zero => exact ⟨fun _ i h => False.elim (Nat.not_lt_zero i h),fun _ => rfl⟩
  | succ n ih =>
    change (allBelow n f && f n)=true ↔ _
    constructor
    · intro h i hi;have pair := and_true.mp h
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl l => exact ih.mp pair.1 i l
      | inr e => exact e ▸ pair.2
    · intro h;exact and_true.mpr ⟨ih.mpr (fun i hi => h i (Nat.lt_succ_of_lt hi)),h n (Nat.lt_succ_self n)⟩
def primeB (p : Nat) := decide (2≤p) && allBelow p (fun d => if d<2 then true else !(divB d p))
theorem primeB_correct (p : Nat) : primeB p=true ↔ Prime p := by
  constructor
  · intro h;obtain ⟨lo,all⟩ := and_true.mp h
    have ge : 2≤p := of_decide_eq_true lo;refine ⟨ge,fun d hd => ?_⟩
    cases Nat.lt_or_eq_of_le (divisor_le_positive (Nat.lt_of_lt_of_le (by decide : 0<2) ge) hd) with
    | inr e => exact .inr e
    | inl lt =>
      cases d with
      | zero => obtain ⟨k,e⟩ := hd;rw [e,Nat.zero_mul] at ge;exact False.elim (Nat.not_succ_le_zero _ ge)
      | succ d => cases d with
        | zero => exact .inl rfl
        | succ d =>
          have yes := (all_iff _ _).mp all _ lt
          have no : ¬ d+2<2 := fun l => Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ l))
          change (if d+2<2 then true else !(divB (d+2) p))=true at yes
          rw [show (if d+2<2 then true else !(divB (d+2) p)) = !(divB (d+2) p) by split <;> first | contradiction | rfl,(divB_sound _ _ (Nat.succ_pos _)).mpr hd] at yes;cases yes
  · intro ⟨ge,hp⟩;apply and_true.mpr;refine ⟨decide_eq_true ge,(all_iff _ _).mpr ?_⟩
    intro d lt;split
    · rfl
    · rename_i hn;cases b : divB d p with
      | false => rfl
      | true =>
        have le:=Nat.le_of_not_gt hn;have hd := (divB_sound _ _ (Nat.lt_of_lt_of_le (by decide : 0<2) le)).mp b
        cases hp d hd with
        | inl e => exact False.elim (hn (e ▸ Nat.lt_succ_self 1))
        | inr e => exact False.elim (Nat.ne_of_lt lt e)

private theorem powPos (d k : Nat) (hd : 0<d) : 0<d^k := by
  induction k with | zero => exact Nat.zero_lt_one | succ k ih => exact Nat.mul_pos ih hd
private theorem power_grows (p k : Nat) (hp : 2≤p) : k+1≤p^k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have cmp := Nat.mul_le_mul_left (p^k) hp
    have pos := powPos p k (Nat.lt_of_lt_of_le (by decide : 0<2) hp)
    exact Nat.le_trans (Nat.add_le_add ih pos) (Nat.le_trans (Nat.le_of_eq (Nat.mul_two _).symm) cmp)

private theorem prod_congr {f g : Nat → Nat} (n : Nat) (h : ∀ i, 0<i → i≤n → f i=g i) : product n f=product n g := by
  induction n with
  | zero => rfl
  | succ n ih => change product n f*f (n+1)=product n g*g (n+1);rw [ih (fun i l u => h i l (Nat.le_succ_of_le u)),h _ (Nat.succ_pos _) (Nat.le_refl _)]

private theorem floor_pos {n d : Nat} (hd : 0<d) (cap : d≤n) : 0<n/d := by
  obtain ⟨q,r,e,hr⟩ := remainder_exists d n hd;rw [e,floor_of_remainder _ _ _ hr]
  cases q with
  | zero => rw [e,Nat.mul_zero,Nat.zero_add] at cap;exact False.elim (Nat.not_le_of_gt hr cap)
  | succ q => exact Nat.succ_pos _
private theorem powers_mono {p i j : Nat} (hp : 0<p) (h : i≤j) : p^i≤p^j := by
  induction h with | refl => exact Nat.le_refl _ | step _ ih => exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ hp)

def primeCount (n : Nat) := sum n (fun p => if primeB p then 1 else 0)
def primorial (n : Nat) := product n (fun p => if primeB p then p else 1)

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

/-- Divisor witnesses and trial division to a proven square-root cap. -/
def trialPrime (p : Nat) := decide (2≤p) && allBelow 101 (fun d =>
  if 2≤d ∧ d<p then !(divB d p) else true)
theorem trial_correct (p : Nat) (cap : p<101*101) : trialPrime p=true ↔ Prime p := by
  constructor
  · intro h;obtain ⟨lo,h⟩ := and_true.mp h
    apply trial_sqrt_prime p 101 (of_decide_eq_true lo) cap
    intro d bound ok divides;have e := (all_iff _ _).mp h d bound
    change (if 2≤d ∧ d<p then !(divB d p) else true)=true at e
    split at e
    · rw [(divB_sound _ _ (Nat.lt_of_lt_of_le (by decide : 0<2) ok.1)).mpr divides] at e;cases e
    · contradiction
  · intro h;apply and_true.mpr;refine ⟨decide_eq_true h.1,(all_iff _ _).mpr ?_⟩
    intro d _;split
    · rename_i ok;cases e : divB d p with
      | false => rfl
      | true => cases h.2 d ((divB_sound _ _ (Nat.lt_of_lt_of_le (by decide : 0<2) ok.1)).mp e) with
                | inl one => exact False.elim (Nat.not_succ_le_self 1 (Nat.le_trans ok.1 (Nat.le_of_eq one)))
                | inr eq => exact False.elim (Nat.ne_of_lt ok.2 eq)
    · rfl

def primePowerTest (p n : Nat) := !(allBelow 14 (fun i => !(decide (p^(i+1)=n))))
private theorem any_true (n : Nat) (f : Nat → Bool) :
    (!(allBelow n (fun i => !(f i))))=true ↔ ∃ i, i<n ∧ f i=true := by
  constructor
  · induction n with
    | zero => intro h;cases h
    | succ n ih =>
      intro h;cases e : f n with
      | true => exact ⟨n,Nat.lt_succ_self _,e⟩
      | false =>
        change (!(allBelow n _ && !(f n)))=true at h;rw [e] at h
        have prev : (!(allBelow n (fun i => !(f i))))=true := by cases b : allBelow n (fun i => !(f i)) <;> first | rfl | rw [b] at h;cases h
        obtain ⟨i,l,yes⟩ := ih prev;exact ⟨i,Nat.lt_succ_of_lt l,yes⟩
  · intro ⟨i,b,e⟩;cases fAll : allBelow n (fun j => !(f j)) with
    | false => rfl
    | true => have no := (all_iff _ _).mp fAll i b;rw [e] at no;cases no
private theorem powerBase_mono {a b : Nat} (h : a≤b) (k : Nat) : a^k≤b^k := by
  induction k with | zero => exact Nat.le_refl _ | succ k ih => exact Nat.mul_le_mul ih h
private theorem prime_of_power_divisor {p q : Nat} (hp : Prime p) (hq : Prime q) (k : Nat) (d : p ∣ q^k) : p=q := by
  induction k with
  | zero => exact False.elim (Nat.not_succ_le_self 1 (Nat.le_trans hp.1 (divisor_le_positive Nat.zero_lt_one d)))
  | succ k ih => cases prime_divides_product hp d with
    | inl dd => exact ih dd
    | inr dd => cases hq.2 p dd with
                | inl eq => exact False.elim (Nat.not_succ_le_self 1 (Nat.le_trans hp.1 (Nat.le_of_eq eq)))
                | inr eq => exact eq

def BaseOK (n p : Nat) := trialPrime p && decide (p≤n) && divB p n
private theorem base_sound {n p : Nat} (hcap : n≤10000) (h : BaseOK n p=true) : Prime p ∧ p ∣ n := by
  obtain ⟨ab,c⟩ := and_true.mp h;obtain ⟨aa,b⟩ := and_true.mp ab
  have cap := Nat.le_trans (of_decide_eq_true b) hcap
  have hp := (trial_correct p (Nat.lt_of_le_of_lt cap (by decide))).mp aa
  exact ⟨hp,(divB_sound _ _ (Nat.lt_of_lt_of_le (by decide : 0<2) hp.1)).mp c⟩

theorem prime_power_test_sound {n p : Nat} (cap : n≤10000) (base : BaseOK n p=true) :
    primePowerTest p n=true ↔ ∃ q k, Prime q ∧ 0<k ∧ n=q^k := by
  obtain ⟨hp,d⟩ := base_sound cap base
  constructor
  · intro h;obtain ⟨i,_,e⟩ := (any_true 14 (fun i => decide (p^(i+1)=n))).mp h
    exact ⟨p,i+1,hp,Nat.succ_pos _,(of_decide_eq_true e).symm⟩
  · intro ⟨q,k,hq,lo,e⟩
    have eq := prime_of_power_divisor hp hq k (e ▸ d);subst q;cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ lo)
    | succ k =>
      apply (any_true 14 (fun i => decide (p^(i+1)=n))).mpr;refine ⟨k,?_,decide_eq_true e.symm⟩
      apply Nat.lt_of_not_ge;intro large
      have z := Nat.le_trans (powerBase_mono hp.1 14) (powers_mono (Nat.lt_of_lt_of_le (by decide : 0<2) hp.1) (Nat.le_succ_of_le large))
      exact (by decide : ¬2^14≤10000) (Nat.le_trans z (e ▸ cap))

private def packet (b : Nat) : Nat :=
  (if b<50 then (if b<25 then (if b<12 then (if b<6 then (if b<3 then (if b<1 then 0x6080020a081820e08002060828200081820008382060800200081820008282060800200081820a0800206083820008182000800206080020a0818200080020608282000818200080020608002000818200080020000000 else (if b<2 then 0x8002060800200081821608282060800200081820a0800206086820008182000838206080020a08182000800206082821608182000800206083820008182000828206085820e081820a08002060800200081820008002 else 0x1a081820a0800206088820e08182000800206080020a081820008002060828200081820e08002060858200081821a08282060800200081820a0800206080020008182000868206083820a08182000858206082820e08182)) else (if b<4 then 0x6080020a08182220800206082820008182000868206080020e081820008282060898200081820a08002060800200081820e0858206080020a0818200083820608282220818216080020608002000818200082820608382 else (if b<5 then 0x8382060888200081820008282060868200081820a0858206083820008182000800206080020a081821608002060828200081820008982060800200081820e08282060800200081820a08382060800216081821a08002 else 0x81820a0800206089820008182160838206080020a081820008002060828200081821a0800206083822608182000828206080020e081820a086820608b822208182000800206085820a081820e0800206082820008182))) else (if b<9 then (if b<7 then 0x6088820a081820008682060828200081820e08002060800216081822e08282060800200081820a0800206085820008182000800206083820a08182000888206082820e08182000800206080021a0818200082820608002 else (if b<8 then 0x220800206086820e081820008282060858226081820a0800206080021a081820e0800206080020a081820008382060828200081820008582060800222081820008282060838200081820a08b8206080020e081822608002 else 0x3a081820a0898206083820008182000800206080020a081821a0858206082820008182000800206080022e081820e082820608e8200081820a0838206080020008182000800206089820a08182000800206082821608182)) else (if b<10 then 0x6080020a081820008b820608282000818216080020608382000818200082820608f820e081820a08002060868200081822e0800206080020a081820e0800206082821a0818200083820608582000818200082820608882 else (if b<11 then 0xe080020608002000818200082820608b821a081820a08e8206080021608182000800206083820a08182000800206082820e081820008882060800200081821a08282060800200081820a08002060800226081822208382 else 0x16081820a080020608e8200081820e0800206085820a081820008382060828200081822608682060800200081823e08282060838222081820a0858206080020e08182000898206080020a08182160800206082820008182)))) else (if b<18 then (if b<15 then (if b<13 then 0x6080020a08182000800206082820008182000800206089823e081820e08282060868200081820a0838206080023a08182160888206080020a081820008002060828200081822e0800206080020e0818222082820608002 else (if b<14 then 0x858206083821a08182260828206080020e081820a08002060928200081823a080020608b820a081820e08982060828222081821a083820608f8216081820008282060800200081820a08682060838200081820008002 else 0x81820a0800206080020008182000800206083820a08182000868206082820e081820008f82060800200081820008282060858200081820a0800206080020008182000838206086820a08182220800206082822e08182)) else (if b<16 then 0x6080020a081824a08382060828200081820008982060858200081820008282060838200081820a0800206080020e081820008b820608e820a081820008582060828200081820e092820608882000818216082820608982 else (if b<17 then 0x8002060800226081820e0828206094822e081820a0838206080020008182000858206080020a081821a0888206082823e0818216080020608b820e081820008282060800200081820a08002060800200081820e08002 else 0xe081820a0858206080020008182000868206080020a081820e08e8206082825208182000838206080022208182000828206080024a081820a0800206083821608182000800206088820a081823a0800206082821a08182))) else (if b<21 then (if b<19 then 0x6083820a081823e0800206082820e081820008002060800200081820008282060800216081820a0888206095820008182260838206085820a081820008f82060828200081822208b82060838200081821a082820608002 else (if b<20 then 0x8002060800216081820008282060838200081820a0800206085820e081821a0928206089820a08182000800206082823a081820e08682060800200081825208282060888226081820a080020608b8200081821608002 else 0x81820a083820608002000818200080020608f820a081822608002060828200081823a0858206080020e081822e08282060868200081820a08982060800200081820e0958206080020a08182000838206082820008182)) else (if b<23 then (if b<22 then 0x6086820a081820e0858206082824a08182000838206094821a081821608282060800222081820a0800206083822608182000800206080020a081820008002060828216081821a08e82060800200081820e082820608582 else 0x160800206080023a081820008282060800256081820a08002060800200081823e0838206092820a08182000868206082820008182000800206083822e08182220828206080020e081820a08002060978200081820008f82) else (if b<24 then 0x81820a0800206080020e08182000800206080020a081820008b82060828222081820e08002060868200081820008282060800200081820a0800206088821a081822e0858206083820a08182000800206082820e08182 else 0x6085820a081825e0898206082821a081824a0800206080020e0818200082820608b8200081820a085820608f8200081820e0800206080020a081821608382060828200081825208002060898200081823a082820608382))))) else (if b<37 then (if b<31 then (if b<28 then (if b<26 then 0x2e08382060800200081821a082820608e8200081820a08f8206083822208182160868206080020a081820008002060828200081820009582060888200081820e08282060800216081820a0838206086822e081820009482 else (if b<27 then 0x81820a0800206080020008182000838206080020a08182000888206082820008182000800206083821608182000828206089820e081820a0800206085824a08182560800206080020a081820e0800206082822608182 else 0x6080020a081820008002060828216081820e0800206097822208182000828206085823e081820a08002060800252081821a0800206083820a08182000800206082820e0818200085820608002000818200082820609282)) else (if b<29 then 0x1a0800206085820e081820008282060958200081820a0868206089825e081820e0800206080020a081820008382060828200081822208002060800226081821608282060838200081820a08e820609a820e081820008002 else (if b<30 then 0x81820a0948206083823a08182260858206086820a08182000800206082820008182160800206080021a081820e08282060888200081820a083820608e8200081824a08b8206080020a08182520800206082820008182 else 0x6089820a08182160800206082820008182000888206083824a08182000828206080020e081820a0958206080021608182220800206080020a081820e086820608282000818200083820608b8200081823e082820608002))) else (if b<34 then (if b<32 then 0xe08b820608f8200081820008282060800216081820a08982060800200081820008e8206083820a081822e0978206082820e08182560800206086823e081826a08282060800200081820a0858206080021a081823a08382 else (if b<33 then 0x81820a09282060858226081820e088820608e820a08182000838206082821a081820008002060800200081822208282060838252081820a09a8206080020e08182160800206080020a081821a0800206082820008182 else 0x6095820a081820008002060828222081823e08582060800200081820e08282060800200081820a0838206088820008182000868206097820a081820008002060828200081820008f8206080020e0818200082820608002)) else (if b<35 then 0x86820608382000818216082820609d820e081820a08b8206080020008182000800206080020a081820e0800206082821608182260838206080025e081822e0828206085821a081820a08002060838200081825208982 else (if b<36 then 0x76081820a0800206092822208182000800206083820a08182000958206082820e08182000800206085826a081820008282060800200081820a08002060800200081821a0838206080020a08182000858206082823e08182 else 0x6080020a08182000838206082823a081821a08002060800200081822608282060838200081820a0868206094820e08182000858206080020a081820008982060828200081820e0800206080022e0818200082820608682)))) else (if b<43 then (if b<40 then (if b<38 then 0x3a08002060800222081820e08282060898200081820a08382060800200081826a0800206086820a081821608b8206082822608182000928206080020e0818200082820609e8200081820a09782060800216081820e08002 else (if b<39 then 0xe081820a0888206080021a08182160800206080020a081820e09a820608282000818222083820608002000818200082820608b8216081820a0800206083825608182000800206085820a081824a0868206082820008182 else 0x6083820a081821a0800206082820e081822e094820608e821608182000828206088824a081820a09d820608582000818200083820608f820a0818200080020608282000818200080020608382000818200082820609782)) else (if b<41 then 0x8882060800200081827a08282060838200081820a0800206086820e081822208f8206080020a08182000800206082821a081820e0858206092823a081820008282060800200081820a08002060898200081820008002 else (if b<42 then 0x1a081820a083820609d826a081825e0928206080020a08182560858206082822e08182000800206080020e081821608282060948200081820a08002060800200081820e086820608b820a08182000838206082821608182 else 0x6080020a081820e08002060828200081821608382060800200081822208282060800200081820a0800206083823e08182000800206089820a081820008002060828252081820008002060858200081820e082820608002))) else (if b<46 then (if b<44 then 0x6a080020608b820008182520828206086823a081820a0800206088821608182000838206080020a08182260800206082825608182000800206083827a0818200082820608e820e081820a089820608f8276081821a08582 else (if b<45 then 0x16081820a08002060a1820e08182000800206085820a081822209482060828200081820e080020609e820008182000828206080022e081820a0858206095822608182000800206083820a08182160800206082820e08182 else 0x6080020a081820008682060828200081822608b8206088820e08182000828206080025e081820a08e82060800200081820e0898206086820a081822e0838206082820008182000800206080021a0818200082820608382)) else (if b<48 then (if b<47 then 0x4a083820608682000818256082820608f8200081820a0800206083821a081820009d8206080020a081820008002060828200081820008002060948216081820e0828206080023e081820a08382060858222081820009582 else 0x81820a0800206080020008182000838206088820a081821a0898206082821608182000a182060838200081825e0828206085820e081820a0800206080023a0818200080020609a820a081820e0888206082820008182) else (if b<49 then 0x609d820a081828608002060828226081820e08002060858200081823e08282060800256081820a08b8206086824a081823a0978206083820a08182000858206082820e081827a080020608002220818216082820608002 else 0x898206080020e08182000828206088821a081820a08002060800200081820e0858206080020a081820008382060828200081821608002060800200081821a08282060838200081820a0888206080020e081820008682)))))) else (if b<75 then (if b<62 then (if b<56 then (if b<53 then (if b<51 then 0x81820a08582060838200081821a0800206080020a08182160928206082827a0818200086820608f8200081820e08282060a38200081820a083820609782160818200080020608e820a08182000800206082820008182 else (if b<52 then 0x6080020a081823a0800206082828e081820008f8206083820008182000828206086820e081820a08002060898200081824a09a8206085820a081820e08b8206082825e0818200083820608002260818200082820608002 else 0xe08002060a18216081822208282060800200081820a0800206085822e08182260800206083820a081827608e8206082820e081821a080020608002000818200082820608b8222081820a08682060800252081821608382)) else (if b<54 then 0x81820a08002060888200081820e0800206089820a08182520838206082823e081822e085820609a8200081820008282060838226081820a08002060a4820e08182000888206086820a081825e0800206082820008182 else (if b<55 then 0x608b820a081822208582060828200081820008002060868200081820e0828206095826a081820a0838206080021a08182000800206080020a081820009e8206082821608182000800206080020e0818200082820608582 else 0x1608e82060838200081824a0828206080020e081820a0800206080022608182000a18206080020a081820e08f8206082822e081823a08382060858200081820008282060800200081820a09282060838200081820008002))) else (if b<59 then (if b<57 then 0x52081820a0800206080021608182000868206083820a081826a0800206082820e081820008002060800200081820008282060800200081820a0958206086822208182000838206094820a081823e0a38206082821a08182 else (if b<58 then 0x6085820a081820008382060828200081820009a820608b823a08182920828206083821a081820a0858206080020e08182000800206080020a081821608882060828276081820e080020608e8200081821a082820608002 else 0x2208002060a38256081820e08282060800200081820a0838206080020008182160800206080020a08182000800206082820008182000868206089820e081820008282060800216081820a08002060928200081820e08002)) else (if b<60 then 0xe081820a086820609a8200081823e0800206095820a081820e09782060828286081827608382060800216081822608282060868200081820a08882060838200081820008f820609e820a081822e0898206082820008182 else (if b<61 then 0x6083820a08182000800206082820e081820009d8206080021a081820008282060858292081820a080020608b820008182000838206080020a081824a08002060828226081821a085820608382000818200082820608882 else 0x8002060858252081822e0828206083824a081820a080020608f820e081820009e8206097820a081820008582060828200081820e0888206080020008182160828206080023a081820a0800206094823e081822208002)))) else (if b<68 then (if b<65 then (if b<63 then 0x81820a08382060898200081827a0858206080020a08182000800206082820008182160800206086820e081820008282060a78222081820a08b8206080021a081820e0800206080020a08182000838206082820008182 else (if b<64 then 0x6080020a081820e0800206082821a08182000838206080022e081820008282060800200081820a0800206083821608182000888206080020a081821a08002060828200081828e080020609d8200081820e082820608002 else 0x860a482060958200081821a08282060800216081820a0800206080023a081822e0838206085820a081820008002060828222081825e0948206083827608182000828206080020e081820a08582060868256081822609282)) else (if b<66 then 0x81820a0898206085820e081823a0800206080020a081820008002060828200081820e0a7820608002000818200082820608f821a081820a0978206080027a08182160800206083820a081822208b8206082820e08182 else (if b<67 then 0x6092820a08182000800206082825208182000858206080020e081827608282060800200081820a080020609e8222081820e08e8206080020a08182260838206082824a0818200086820608882160818200082820608382 else 0x1a08382060800200081821608282060800200081820a086820608382860818200080020608e820a081825608882060828216081822e0800206080026a081820e08282060858200081820a08382060800226081820008002))) else (if b<71 then (if b<69 then 0x81820a09e82060a9828e08182000838206086820a08182000800206082820008182260800206083821a08182520828206080020e081820a0800206080020008182000898206088820a081820e0858206082820008182 else (if b<70 then 0x6080020a081820008e82060828200081820e08002060898200081820008282060800200081820a08882060800200081826a0858206083820a081823a0868206082820e0818216080020608f8200081820008282060a182 else 0x3e0978206094820e081822608282060a48200081820a0858206080024a081820e08b8206080020a081821608382060828200081820008f8206086829e081820008282060838200081820a0800206095820e081825e08002)) else (if b<73 then (if b<72 then 0x2e081820a0800206083820008182160958206080020a081828e0a18206082821a0818200088820608b8200081820e08282060928216081820a0838206080020008182220800206085820a081821a0800206082820008182 else 0x6080020a081822e09282060828200081823a08982060838216081821a082820609a820e081820a0800206085820008182000868206080020a081820e0800206082823e0818200083820608002000818200082820608982) else (if b<74 then 0xe0868206080022608182a60828206085825e081820a0a48206080026a081824a0888206083820a08182000800206082820e08182520858206080020008182220828206080021a081820a0a382060800200081828608382 else 0x81820a09d82060800200081820e0800206080020a081823e083820608282220818200080020608e8200081821608282060838256081820a0800206088820e081821a0948206080020a081820008f8206082821608182))))) else (if b<88 then (if b<81 then (if b<78 then (if b<76 then 0x60a3820a081820008002060828200081821608002060800286081820e08282060800200081820a0838206080020008182260800206080020a08182220800206082820008182920800206085820e0818200082820608682 else (if b<77 then 0x958206083820008182000828206080020e081820a08002060800216081829e0978206086820a081820e0800206082820008182000838206088821a081823a08282060800226081820a08b82060838200081820008582 else 0x16081820a0800206080021a081825608f8206083820a08182260888206082820e08182000800206080022e081827a0828206080028e081820a085820609d820008182000838206080020a08182160868206082820008182)) else (if b<79 then 0x609a820a081821a0838206082820008182000800206080022208182000828206083823a081820a0800206097820e08182160800206088820a081825208002060828200081820e08002060868292081824a082820608e82 else (if b<80 then 0x260858206080027a081820e082820608b829e081820a0838206086823e081820008982060a4820a08182000800206082821a08182220800206080020e081820008282060ac8200081820a09482060858200081820e08002 else 0xe081820a0800206080020008182760800206094820a081820e080020608282160818200083820608002a6081821a08282060858200081820a08e8206083822e081828e0868206080020a08182000800206082826a08182))) else (if b<84 then (if b<82 then 0x6083820a08182000898206082820e081820008682060858200081820008282060800252081820a08f820608e8200081822208382060a7820a081825e08582060828200081822e080020608382000818216082820608002 else (if b<83 then 0x5608002060800200081820008282060838222081820a0800206080020e0818200085820608b820a081824a0a482060828200081820e08002060800200081822608282060800200081820a0958206080023a081821a09d82 else 0x4a081820a0838206080020008182a60888206080020a081821608002060828200081821a09e8206080020e08182220828206089823e081820a08682060800216081820e09a8206080020a08182000838206082822608182)) else (if b<86 then (if b<85 then 0x608e820a081820e08682060828222081827a08382060928256081820008282060800216081820a0a782060838200081820008b8206085820a08182000800206082820008182000898206097821a081820e082820608f82 else 0x8002060868216081823e0828206080022e081820a0800206085821a08182000838206095820a08182220a98206082820008182000800206083822608182000828206080020e081820a08002060a1825e081821608002) else (if b<87 then 0x81820a0800206080020e08182260800206080020a081821a08002060828200081820e0858206088825208182000828206080026a081820a0ac8206080020008182000928206083820a081829e0800206082820e08182 else 0x6089820a08182760858206082820008182000a1820608f820e081821608282060800226081820a08002060868200081820e0800206080020a081820008382060828216081820008b8206080023e0818200082820608382)))) else (if b<94 then (if b<91 then (if b<89 then 0x1608382060800222081820008282060a9821a081820a0898206083820008182000800206088820a081826a0800206082824a081820008002060858200081820e08282060800200081820a083820608b8200081820008682 else (if b<90 then 0x81820a08882060ac8216081821a0838206097820a081820008002060828200081822208682060838200081822e0828206080020e081820a0800206080029e08182000858206092820a081820e09d8206082823a08182 else 0x6085820a081820009e8206082823e081820e08e8206095825e081820008282060868200081820a085820608002a608182000800206083820a08182160800206082820e081823a0a3820608002000818200082820608002)) else (if b<92 then 0x88820608e820e081820008282060800286081820a080020609a82b2081820e0800206080020a081820008382060828252081821a0800206080022e081820008282060838216081820a0868206080020e081820008982 else (if b<93 then 0x22081820a0800206083824a08182000800206080020a081829208682060828276081825e08002060898216081820e08282060800200081820a08382060858200081822e0800206086820a081827a0800206082820008182 else 0x6080020a08182000948206082821608182a60800206083820008182220828206085820e081820a0978206080021a08182000800206080020a081820e08982060828200081820008382060a18200081825208282060a382))) else (if b<97 then (if b<95 then 0xe08002060858200081826a08282060898200081820a0800206088820008182000800206083820a081821a0858206082820e081820008002060800200081821608282060800200081820a08002060b0822e081820008382 else (if b<96 then 0x3a081820a09a82060958200081820e085820609e820a081822208382060828292081821608982060948200081820008282060838200081820a0800206086820e08182b2080020608f820a08182000928206082821a08182 else 0x6080020a08182160800206082822e081820008002060888226081820e0828206080021a081820a08382060800216081820008f820608b820a081820008002060828200081820009d8206080020e081821a082820608002)) else (if b<99 then (if b<98 then 0x520b08206083820008182000828206080020e081820a08e82060800200081821a0958206085820a081820e0800206082820008182000838206080024a081828e08282060800200081820a08582060838222081823e0ac82 else 0x26081820a0868206085820008182000948206083820a08182000a38206082820e0818200080020609d8200081825608282060868200081820a0800206080023e08182160838206080020a08182000888206082820008182) else (if b<100 then 0x6086820a08182c20838206082828608182220858206080021a08182000828206083822e081820a0928206080020e081827a0800206089820a081820008002060828200081820e097820608b82160818200082820608002 else 0x8b82060800200081820e08282060888200081820a08382060800200081823a08002060ac820a081822608682060828216081820008002060a7820e081824a08282060858256081820a08882060800200081820e0a482)))))))
private def baseOf (n b i : Nat) : Nat :=
  let digit := ((packet b) >>> (7*i))%128
  if digit=0 then n else digit
private def inversePacket (b : Nat) : Nat :=
  (if b<50 then (if b<25 then (if b<12 then (if b<6 then (if b<3 then (if b<1 then 0x0 else (if b<2 then 0x3140000258000000000001e000002700000000000000000000000000000000026000000b00000000000000000000940000000000000000000cc000000000001bc00000000000000000005800000000000000000015c0000118000000000000000000000000000000000d00000090000000000000000000170000000000001700000000000000000000000000000000000000000000000164000000000000280000074000000000001940000190000 else 0x1f40000000000000000000000000000000044800000c40000000000005400000000000000000038800000a40000000000000000000500000000000000000003980000000000000000000f8000000000000000000000000000000002780000210000000000000000000194000000000002a80000340000000000001000000000000000000000000000000000000000000ac00000000000000000000000000000000000000)) else (if b<4 then 0x13c000000000000000000000000034c000000000000000000210000000000000e40000000000000000003100000000000000000000a800000000000000000000000002e00000000000000000003080000000000048400000cc0000000000000000000000000000000020000000000000000000018000000000000000000000000000000000000000000000004ec000000000000d000003a400000000000474000000000000000000000000 else (if b<5 then 0x5c00000000000000000000000000684000000000006d400000000000000000000000003c80000000000000000000000000000000000000003b8000000000004e000001840000000000028c000000000000000000000000029800000000000000000048c000000000004e00000000000000000005b4000007c0000000000000000000000000000000032000003d80000000000000000000000000000000017400000000000000000000000005f0000 else 0xf80000000000000000009300000000000000000001a80000000000000000000000000000000001c00000000000000000077c00006880000000000000000007980000000000000000000340000000000000000000000000000000000c0000000000000000007080000000000000000000000000000000000000000000000000000000000000bc000030c0000000000000000000000000000000000000005280000000000000000001f40000000000))) else (if b<9 then (if b<7 then 0x85400000000000000000000000001e40000000000000000003ac0000000000089000000000000000000000000000000000000000045000008600000000000000000000500000000000000000007dc0000000000092800006c80000000000000000000000000000000006c00000000000000000000000000000000000000006800008d4000000000004a00000000000000000003180000000000000000004bc000 else (if b<8 then 0xb38000000000000000000000000000000002ac000000000000000000000000000000000000000000000082c000000000007200000000000000000000000000444000000000004b0000000000000000000a040000000000000000000000000b30000000000005740000000000000000003840000000000000000004640000000000000000000000000020000000000000000000000000000000002a800000000000000000000000002e4000 else 0x534000000000003dc0000a080000000000047c00000000000000000000000000000000000000000000004d400000000000604000075400000000000b800000000000000000000000000000000000000000000000cb8000000000000000000000000000000006440000abc000000000009ac00003300000000000000000000000000000000033000002040000000000000000000000000000000)) else (if b<10 then 0x5580000000000000000005000000000000000000000000000cbc00000000000000000035c000000000000000000c3c000000000005240000000000000000000000000000000000000000000000010000000000000000000cf000000000000000000087800000000000dbc0000000000000000000000000a6c00000000000000000000000000000000a0400000000000000000000000008580000000000083c000000000000000000000000 else (if b<11 then 0x86000000000000b4800010b400000000000b4c0000000000000000000000000000000000000000000000000000000000003400000000000000000007fc0000f9400000000000000000000000000000000e180000378000000000000000000000000000000000c00000000000000000002f00000abc00000000000000000000000000000000ce800000240000000000000000008d4000000000003400000000000000000000000000000000 else 0x740000000000000000006880000000000000000002380000000000000000000000000000000088c000000000000000000000000029c000000000000000000000000000000008dc000046c000000000000000000000000000000000000000000000000000000000000000000000000009180000000000000000002b8000000000000000000df400000000000000000000000004a0000000000000000000dbc0000000000)))) else (if b<18 then (if b<15 then (if b<13 then 0xce40000000000000000000e40000e700000000000000000010c40000000000085c0000d4c00000000000000000000000000000000000000000000000000000000000118c00000000000000000000000000000000fc00000000000000000000000000000000000000005c40000000000000000001500000f50000000000000000000a0400000000000000000088c0000000000004c000000000000000000000000000000000000001194000 else (if b<14 then 0x3dc00000000000000000000000000000000000000000000000000000000000022c00000000000000000000000006480000000000000000008e0000000000000000001254000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012f0000000000000000000e240000430000000000000000000000000000000000000000850000000000010140000858000 else 0x141c000000000000000000f380000000000082000008fc0000000000016c00005c0000000000000000000000000000000001140000000000000000000000000000000000000011880000000000000000002600000eb40000000000113400000000000000000000000008d00000000000000000004740000000000062c0000744000000000004e800000000000000000000000000000000000000000000007b40000000000000000000000000000000)) else (if b<16 then 0x16080000000000000000000000000000000000000000000000a840000000000156800000000000000000000000009dc00000000000ef80000000000000000000000000f7c000000000000000000cac0000000000123c00000000000000000175c000000000000000000000000000000000000000c840000000000000000000000001698000000000000000000000000000000000000000dfc00000000000000000000000000000000000000 else (if b<17 then 0xfb400005380000000000172c00000000000000000000000000000000000000000000000000000000000000000000000000000000001c000131800000000000a14000000000000000000cc80000000000000000000000000000000000000000000000000000000000000000000160000000000000000000000000000000013ec00000000000000000015c00017bc000000000000000000f0000000000000b98000025800000000000000000143c000 else 0x10a80000a640000000000104c00000000000000000129c000000000000000000000000000000000000000000000000000000000000d140000000000000000011dc000000000000000000d040000000000000000006c800000000000000000000000012fc00000000000000000000000000000001a0800017640000000000000000000000000000000000000008b80000000000000000000000000000000))) else (if b<21 then (if b<19 then 0x1a04000000000000000000000000000000010b400007c80000000000059c00012b400000000001a78000000000000000000d500000000000000000000000000000000000000000000000c3c0000000000000000000000000000000000000000000000000000139c000000000000000000000000149800000000000000000000000000000000000000175c00000000000000000000000000000000df8000 else (if b<20 then 0x19a80000b7000000000001ac400000000000000000096800000000000000000000000018e80000000000000000014d80000000000000000000000000000000000000000000000000000000000000000000000000058800015dc00000000000000000000000000000000000000000000000000000058000145400000000000000000000000000000000000000000000000000000000000070c000000000000000000690000000000000000001674000 else 0xfc00000000000000000000000000000000026800012a0000000000001b400000d00000000000000000000000000000000000000011b0000000000000000000bfc00000000000000000000000000000000344000000000000000000000000000000000000000000000197c000000000000000000000000000000004ec000167400000000000000000000000000000001e64000000000000000000ff00000000000000000000000001d4c0000000000)) else (if b<23 then (if b<22 then 0x114000000000000000000000000000000000000000000000000000000000000158c0000000000000000000000000b90000000000000000000000000000000020f8000004400000000000008000000000000000000adc0000e2c0000000000000000000000000000000000000000000000000000004400010ec00000000000000000000000000000000000000 else 0x15680000000000032000000000000000000063c00000000000000000057400000000000000000000000008c40000000000098c000098400000000000000000000000000000000000000000000000000001840000000000000000000000000034000000000001924000073c00000000000000000000000000000000000000000000000000001a140000000000000000000000000f0c000000000000000000dd4000000000021400000000000) else (if b<24 then 0x158c000000000000000000ef800000000001fe00000000000000000022580001204000000000009900000000000000000009ec00000000000000000000000000000000000000000000020880000000000000000013c800000000001a100000000000000000012f4000170800000000000000000026c0000000000000000000000000000000000000000000000000000000000000000000000000166800002a00000000000000000000000000000000 else 0x20800000000000007c000000000000000001680000000000000000000000000100000000000000000000000000000000000000000136c00000000000000000218c00000000002504000000000000000000000000000000000000000000000000c0000000000000000002f00000000000000000008bc00000000000000000000000000000000000000))))) else (if b<37 then (if b<31 then (if b<28 then (if b<26 then 0x1580000538000000000000000000000000000000000000000bd400000000000000000000000000000000000000000000000000000000000000000000000002450000000000000000001fb4000001c000000000000000000fa400000000000968000000000000000000000000011800000000000000000000000000000000fdc0000000000000000000000000000000000000000000000000000000000003a00000000000 else (if b<27 then 0x12d00000000000000000028d8000000000009180000f8800000000000eac000000000000000002580000000000000000002174000000000000000000000000132c000000000014040000b3c000000000000000000000000000000024540000000000000000000000000000000000000000000000a8c00000000000000000000000000000000000000262800000000001cd8000000000000000000000000248c0000000000000000000000000000000 else 0x28c0000000000000000000a2c00006e0000000000000000000000000000000000000001b740000000000000000000000000000000275c0000000000000000000000000000000000000000000000998000000000000bc0000000000000000000000000d20000000000000000000000000000000015f000021f80000000000000000000000000000000039c000000000000000000a0c000018c0000000000189c000000000000000000000000)) else (if b<29 then 0x778000000000000000000000000000000019140000000000000000000000000dc4000000000000000000000000000000000000000000000000000000000001608000000000003b40000000000000000026fc000000000000000000000000139400000000000000000031c000000000006a80000000000000000000000000000000000000000000000170000000000000000000000000000000000000000000000000000003440000518000 else (if b<30 then 0x1f3c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026c40001a9c00000000000000000157c00000000000000000020c00000000000044000000000000000000000000000000000000000000000132c00000000000000000000000000000000000000192800000000000000000000000000000002bb000000000000000000000000013b4000000000000000002ca00000000000 else 0x2f3400000000000000000215c00000000002508000000000000000000000000000000000000001dbc000000000000000000c900000000000000000000000000000000000000017b000000000000000000000000004680000000000243800000000000000000000000000000000000000000000007d8000000000007b00000000000000000000000002764000000000000000000000000000000001a0000))) else (if b<34 then (if b<32 then 0x46800000000001110000000000000000002e68000000000000000000000000000000000000002a7c0002f24000000000027040000000000000000000000000000000000000000000000000000000000000000000000000000000000000001100000000000000000000000000000000000000000000000000000020300000d7000000000000000000000000000000000f080000000000000000000000000000000 else (if b<33 then 0x28f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f400000000000000000000000000000000000000026600002d380000000000201400006480000000000000000000000000000000000000000000000000000000000000000000000000325c0000000000000000000000002c48000000000018c4000000000000000000000000236400000000000000000202c0000000000 else 0x17f4000149800000000000000000000000000000000000000000000000000002b6c000329000000000000000000000000000000002cbc000181800000000000000000000000000000000000000126800000000001ca80000000000000000000000000000000000000012900002a140000000000000000022340000000000320000000000000000000180c00000000000000000301c0000000000000000024d8000)) else (if b<35 then 0x2f780000000000000000000000000ec400000000000000000000000000000000000000000000000000000000000000000000000002bb40001b880000000000050c00029140000000000310c000000000000000000000000300c000000000000000000000000000000000000000000000000000009580000000000000000000000000000000000000000000000000000000000000000001840000000000000000003104000000000000000000000000 else (if b<36 then 0xd7c000000000000000000000000000000027b80002778000000000000000000000000000000006600000000000000000000000000000000000000020e4000091800000000000000000000000000000002424000000000000000002f0400016b4000000000000000000328000000000000b000004ac0000000000000000000000000000000032400000000000000000115400000000000000000000000000000000000000 else 0x1f5c00000000000000000157c00000000000000000000000000000000000000000000034c4000000000008bc00036d000000000000000000000000000000000000000314400000000000000000000000000000000000000000000000000000b7c0000000000000000003980000000000000000032a00000000000000000000000002c740000000000000000002c800000000002490000000000000000002ef4000000000000000000000000)))) else (if b<43 then (if b<40 then (if b<38 then 0x2b28000000000021b40000000000000000000000000000000000000000000001250000000000000000000000000000000026cc00027700000000000000000016d400000000000000000000000000000000000000000000000000000000000000000000000002e7c0000000000000000031a80000000000000000001880000000000000000000000000ed400000000000000000000000000000003224000000000000000000000000228c000 else (if b<39 then 0x11c40000000000000000000000000ea8000000000011a80000000000000000000000000000000000000000000001d4c000000000000000000000000000000009040002664000000000024080000000000000000000000000000000000000000000001bac000000000000000000000000000000029b80001afc0000000000000000000000000000000000000000000000000000000000026a80000000000 else 0x10b400000000000000000000000000000000000000000000000000000000000000000000000001e3800000000000000000000000000000000000000000000000000000000000000000013a800000000000fe800000000000000000000000000000000000000172c00010dc000000000000000001d24000000000007fc00033f4000000000000000002160000000000020bc000000000000000000000000)) else (if b<41 then 0x2c40000000000000000003da800026e80000000000000000000000000000000000000014e400000000000000000133c0000000000000000000000000000000000000000000000000000382c0000000000000000013ec00017b400000000000000000000000000000000000000000000000000000000000000000000000003078000000000000000000b2400018e0000000000000000001b2c0000000000000000007d800000000001678000153c000 else (if b<42 then 0x28400000000000000000000000000000000000000000000000000000000000018c400040040000000000294800000000000000000000000000000000000000000000037ec000000000000000001284000000000017f80000e1c00000000000000000000000000000000000000000000000000003a8800000000000000000000000000000000000000 else 0x31b0000000000000000000000000012c000000000000000003f38000000000000000000000000000000014bc0003bdc000000000000000000000000000000034d80002de000000000000000000306000000000000000000000000000000001b480000c5c00000000000000000000000000000001a380002c8800000000000000000000000000000003f5800013e800000000000000000328c00000000000000000000000000000003694000))) else (if b<46 then (if b<44 then 0x1d60000000000000000000994000000000000000000000000000000000000000000000000000000000003bd80000000000000000000000000000000041800000000000000000407c0000000000000000000000002b74000000000000000000000000000000035a40002ef000000000000000000000000000000001a780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else (if b<45 then 0x3978000000000000000000000000000000042f4000187400000000000000000000000000000000000000000000000000000000000432c0000000000000000038a40000000000000000029b000000000002f000000000000000000038940000000000000000000000000000000000000000000000000000000000014a000040040000000000000000000000000000000000000027fc0000000000000000000000000000000 else 0x3f14000000000000000002a4000000000000000000000000015ac0000000000000000000000000000000000000000000000000000227800000000000000000276c000000000000000000000000000000000000002e0000038a400000000000000000000000000000000000000000000000000000000000000000000000000000000403c000000000024840000a300000000000242c0000000000000000025a8000000000000000000000000)) else (if b<48 then (if b<47 then 0x2adc0000000000000000000000000000000000000037340000000000000000013ac00000000000000000000000000000000b8000000000000000000254000000000000000000021c0002270000000000000000001a6c00000000002b2c00044dc000000000000000000000000000000000000000000000000000011a0000000000000000000000000000000000000000000000000000000000003d500000000000 else 0x1184000000000000000000a7800000000001f9c000391800000000000b380000000000000000000000000000000000000000000000000000000000000000000000000000000001b400000000000000000000000036f400000000000000000000000000000000000000000000000000000000000054000000000000a900000000000000000015e00000c1c0000000000000000000000000000000000000000000000000000000000026d00000000000) else (if b<49 then 0x27640000000000000000000000000000000000000011fc0000000000000000026740000000000000000000000000000000166800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061400000000000000000000000000000000000000000000005c0000000000023c00000000000000000000000000000000000000049b4000 else 0x2160000000000000000003c78000000000000000000254000000000000000000000000000000000000000000000433000000000003b0c0002cf8000000000000000000000000000000026380000000000000000043080000000000000000000000002e24000000000000000002744000000000034500001d9800000000000000000000000000000000000000327c00000000000000000000000000000001e240000000000000000021cc0000000000)))))) else (if b<75 then (if b<62 then (if b<56 then (if b<53 then (if b<51 then 0x2bdc0000000000000000000000000000000000000042d40000000000000000044c000000000004b380000000000000000000000000000000000000000000000000000000000034900000000000000000000000002d30000000000000000000000000000000000000000388000000000000000000000000000000000000000000000000000042940002ca400000000000000000000000000000003e000001118000000000000000001adc0000000000 else (if b<52 then 0x44040000000000000000000000003658000000000000000000000000000000002a0000000000000000000000000405400000000000054000000000000000000000000000000000000000000000291400000000000000000387c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004758000000000000000004c08000000000000000003328000000000000000003590000 else 0x3f5c00000000000000000000000000000000000000000000000000001d8800028480000000000000000043300000000000000000000000000000000000000009c400000000000000000000000000000000000000000000000000000000000000000000000000000000056000000000000874000297400000000000480000000000000000000000000000000000000000000000000000000000002b100000000000000000000000000000000)) else (if b<54 then 0x4248000000000000000003edc0000000000000000041c400000000000000000209800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000365c0000000000468400000000000000000000000000000000000000000000047d8000000000000000000000000000000015780000000000000000000000000000000000000000000000dfc00000000000000000218c0000000000 else (if b<55 then 0x1f3000000000000fc8000387c0000000000000000002d0000000000000000000000000000000000000000000000000000000000000000000000000032d00000000000000000009e400004180000000000305c000000000000000002568000000000000000000000000000000000000000b3c0001be80000000000406400000000000000000016c000000000000000000000000 else 0x26000000000000000000000000000000000ed400000000000000000000000003f40000000000421c000000000000000003644000000000000000001fd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041fc000000000031c80000000000000000030fc0003dec0000000000000000000000000000000000000014f400000000001c5000043c4000))) else (if b<59 then (if b<57 then 0x18c8000000000012980000000000000000048b00000000000000000000000000000000000000000000001448000000000000000000000000000000004c800044ac000000000044cc00008e400000000003f5c000000000000000001bf80000364000000000000000000000000000000000000000000000000000013a000000000000000000000000000000000000000000000000000000000000000000000000000000000 else (if b<58 then 0x559c000000000000000000000000580c00000000002e340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029b80000000000000000037700001c20000000000029b00000000000000000000000000000000000000000000000000000000000000000005148000000000000000002b8c00000000000000000000000000000004038000 else 0x410000000000000000000000000000000000000000000000000000045c00001dac000000000000000000000000000000009180002720000000000000000005050000000000044c8000000000000000001c2000007f4000000000000000000c14000000000039f800000000000000000000000000000000000000091000000000000000000529400000000000000000000000016f4000000000000000001b2c000000000000000003754000)) else (if b<60 then 0x3314000000000000000003c3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000279c00000000000000000000000000000000000000000000020ac000000000000000000000000000000000000005224000000000024240000000000000000000000000000000000000000000000000000000000000000000d640000000000 else (if b<61 then 0x54a0000506c000000000000000000000000000000059a80000000000000000055280000000000000000023e400000000000000000000000000000000000000000000046c000000000000000000064400000000005c18000000000000000002f280000000000000000000000004d2000000000000000000000000000000000000000000000000000000000000366800000000001164000000000000000000000000 else 0x5cc0000b000000000000000000000000000000000000000000000000000000000000000000000000000000000022a800000000000000000000000000000003fe0000000000000000000000000000000000000001ad00000000000000000000000005b7c0000000000000000000000000000000192c0002f8400000000000000000000000000000002158000000000000000000000000273800000000000000000000000000000000000000549c000)))) else (if b<68 then (if b<65 then (if b<63 then 0x310000000000000000000000000000000000000000ad400000000000000000000000000000003060000000000000000000d880000c340000000000000000003a400000000000000000583c00000000000000000000000000000002f880000000000000000000000000000000000000000000000000000000000013e40000000000000000000000002a8c00000000004ef400000000000000000293000000000000000000000000058000000000000 else (if b<64 then 0x26c00000000000000000000000002b14000000000000000000000000000000052e4000000000000000002bd0000000000000000000a5000000000000000000148400061f4000000000000000002e58000000000000000000000000000000028140000000000000000049ec0000000000000000000000001d940000000000000000037940000000000000000056340000000000000000028c800000000000000000000000000000004840000 else 0x5cd800000000000000000000000000000005eac0000000000000000000000002be4000000000012480000000000000000000000000000000000000000000000000000000000027f80001af800000000000000000000000000000000000000000000000000000000000000000000000005330000000000000000000f340000000000000000000000000000000000000000000000000000000000000000000000000)) else (if b<66 then 0x4f740000000000000000000000000000000000000000000000000000000000032480000000000110c0000000000000000044040000038000000000000000005c680000000000000000000000000000000614000033c0000000000055040000000000000000000000000000000000000000000000000000000000007380000000000000000000000003cb40000000000000000000000000000000000000000000000000000000000000000000000000 else (if b<67 then 0x346400042cc00000000000000000000000000000002c10000000000000000001824000000000000000000000000000000000000005db40001afc0000000000000000036fc000000000000000000000000000000000000000000000000000045dc000000000000000000000000000000000000000000000000000000000003b30000000000000000000000000000000000000001f74000000000000000000000000 else 0x62d800063c000000000000000000000000000000002d180001008000000000000000000000000000000000000000000000000000000300004a280000000000000000000000000000000000000000000000000000000000000000000000000000000005a400000000001a7800000000000000000000000000000000000000000000058f400000000000000000000000000000001768000000000000000002f000001304000))) else (if b<71 then (if b<69 then 0x408c000000000000000000000000000000000000000000000000000063e4000000000000000000000000000000000000001a440000db4000000000000000002d0000000000000000000061c000000000000000000000000000000000000000000000000000069fc0000000000000000000000004d7000000000001b9c000086c0000000000033800000000000000000000000000000000000000000000000000000000000000000018300000000000 else (if b<70 then 0x67800000000000000000052640000000000000000000000000aa80000000000000000056f800000000000000000018c000000000002c80000000000000000035000003c8000000000000000000000000000000001a78000566000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000616400000000000000000500c00000000001e84000000000000000000000000 else 0x63dc000000000000000000000000000000062740000000000000000000000000000000000000045200000000000000000000000000000000000000000000003c5000000000005f580000000000000000000000000000000000000033340000000000000000000000002c580000000000000000017d0000000000000000000000000000000000000006500000)) else (if b<73 then (if b<72 then 0x296c000000000000000002324000000000000000000000000000000022240000000000000000000000000000000000000000000000000000000000046680000000000000000000000006d6c0000000000000000000000000000000000000000000000000000000000000000000000000121400058b80000000000000000023100000000000000000000000000000000000000065f800000000000000000557c0000000000 else 0x25bc000000000000000000000000000000000000000000000089800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000247c0000000000000000059f00000000000504c0000000000000000026d400000000000000000000000035b400000000000000000000000000000005164000000000000000002c68000565000000000001a68000000000000000000000000) else (if b<74 then 0x5a0000000000000000000000000000000000000000000000000000000000000000000000000000000005df8000000000000000000000000000000000000000000000000000000000002818000660800000000000000000000000000000000000000000000000000003c7400050a8000000000000000000000000000000006fc00000000000000000000000000000000000000713000025ac000000000000000000000000 else 0x4b5c00000000000000000000000000000005e640001c00000000000000000004ad000000000005478000000000000000000000000000000000000000000000000000000000002b180002420000000000000000005f6c000000000000000000000000000000000000000000000000000000000003fd40000000000000000000000000000000000000000000000000000625c000000000000000002eec00000000000000000000000000000000000000))))) else (if b<88 then (if b<81 then (if b<78 then (if b<76 then 0x3e200001954000000000000000002b78000000000000000007450000000000036cc0000000000000000000000000000000000000051300006f18000000000000000000000000000000047dc000656c000000000000000005b0c00000000002f140000000000000000000000006164000000000000000003b08000000000000000001c0c00000000000000000000000000000004338000000000000000000000000 else (if b<77 then 0x5f940000000000000000000000003dd000000000004718000000000000000000d6c00000000000000000000000001b4000000000062580000000000000000000000000000000000000000000000000000000000000000002d00000000000000000007704000000000074dc000000000000000000000000000000000000000000000000000000000004d78000000000000000000000000000000000000000000000142c00000000006b500000000000 else 0x60000000000000af80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b00005f580000000000638c0000000000000000000000000000000000000003340000000000000000000000000000000000000000000006988000000000019600000000000000000000b800000000000000000000000000000000000000000000054500000000000)) else (if b<79 then 0x3d90000000000050700005e64000000000016a00000000000000000057500000000000000000000000000000000000000000000004c44000000000000000000000000000000000000002d000000000000000000000000000000000000000066bc000000000000000003d2400000000000000000033800000000000000000000000000000000000000000000000000000000000 else (if b<80 then 0x4adc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006eb00000000000000000000000000000000000000074f800035540000000000000000000000000000000000000039500000000000521c0000000000000000014600000000000000000000000001b0c0000000000000000000000000000000000000076ec00000000000000000208c000 else 0x3e7c00000000000b3c0003a14000000000000000006bb0000000000000000000000000000000000000002c90000000000000000000000000000000000ec0000000000000000061540000000000000000000000000000000000000000000005d080000000000000000000000000000000000000000000000000000000000000000000000000670c0000000000000000064f000054c40000000000000000000000000000000))) else (if b<84 then (if b<82 then 0x190c0000000000000000000000000000000000000013540000000000000000000000001110000000000075c800000000000000000713c0000000000000000000000000000000000000000000001ad000000000000000000000000000000000000000000000000000000000000000000000000000000000289c0000000000000000034fc000000000000000000c7c00000000000000000000000000000002514000 else (if b<83 then 0x3728000000000018d80005c8c00000000002530000000000000000000000000000000000000000000000221400000000004f180000000000000000061480000000000000000000000000000000000000000000000000000000000000000006af0000000000000000005af000000000006a3800011e800000000000000000000000000000005838000228c000000000000000000000000000000077280000000000000000000000000000000 else 0x12400001d74000000000000000000000000000000006240000000000000000000000001d0800000000000000000276000000000000000000000000000000007a24000000000000000000000000000000000000000000000000000000000000000000000000000000003ab400000000000000000000000000000000000000430c000000000000000005c6000000000000000000000000000000000000000)) else (if b<86 then (if b<85 then 0x60080000000000000000032140000000000000000000000000000000000000000000000dc0000000000056a400000000000000000000000000000000000000579800027b000000000000000000465c000000000080c0000000000000000000000000000000000000000000000000000000000000000000 else 0x831c0007d8000000000000000000000000000000000000000000000000000006400000000000000000000000000585400000000000000000000000000000004cb40000000000000000000000000000000000000000000000000000000000000000002e98000000000054580003d1400000000000000000000000000000002c8400000000000000000373c0000000000000000000000003f20000000000000000000000000000000000000002eb8000) else (if b<87 then 0x5b34000000000000000003a3800000000007c1c000000000000000000000000390c00000000004d9c00000000000000000000000086740000000000000000040fc000000000000000000000000000000000000000000000000000063c80000000000000000011f0000000000000000000000000000000000000003fc8000671c000000000022f00000000000000000000000000000000000000000000007dbc0000000000000000000000000000000 else 0x63a0000000000062fc0000000000000000000000000000000000000000000000000000000000002700000000000000000000000002f2c0000000000000000008f80000000000000000064e800000000003230000000000000000007fbc0000000000000000000000000000000000000086480000000000000000028cc0000000000000000003d4000000000000000000000000)))) else (if b<94 then (if b<91 then (if b<89 then 0x5048000000000000000007e940000000000000000000000000000000000000000000000000000000000000000001e6000000000000ac0000384400000000000000000000000000000000000000840c0000000000000000000000000000000453c0004f9c0000000000000000076c400000000000000000000000000000005b8400075d0000000000000000000000000000000000000004030000000000042700000000000 else (if b<90 then 0x4b2400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006bdc000424400000000000000000218c00000000000000000000000000000000000000447400000000000000000000000000000005fb40000000000000000000000004ce40000000000232000000000000000000772800000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x4f240000000000000000000000000000000000000000000000000000000000000000000000000000000078500000000000000000000000007c78000000000000000000000000000000083f80000000000000000012680001d9c00000000000000000000000000000000000000036800000000000000000000000000000000000000000000000000005a9c0007c4400000000006f90000000000000000007230000)) else (if b<92 then 0x60c8000000000000000000000000000000000000006a540000000000000000036a4000000000000000000000000842400000000000000000000000000000000000000167800000000000a8c0000000000000000006b000000000000000000000000000000000000000000000036a400000000006afc000000000000000005984000000000000000000000000000000000000000000000000000000000008ad00000000000000000074a40000000000 else (if b<93 then 0x3b1800000000000000000000000000000006b740007df0000000000076d800000000000000000000000000000000000000000000000000000000000000000021ac0000000000000000000000000000000000000000000000000000802800010ac0000000000000000000000000000000000000001680000000000000000051440000000000000000000000000000000000000063e0000000000000000005ee00000000000 else 0x4604000000000000000002c640000000000000000000000000000000000000000000008d2c00000000000000000897800000000000000000000000000000000000000000000000000000000000000000000000007a44000000000000000006b140007c20000000000028a4000000000000000000000000000000000000000000000202c000000000008b80000000000000000000000008fb800000000000000000000000000000000000000))) else (if b<97 then (if b<95 then 0x608000000000000000006930000000000000000000000000000000000000006e58000000000000000002ee000000000000000000871000000000000804000547c000000000000000000000000000000000000000000000000000000000000000000000000021f40002424000000000084480001db80000000000000000000000000000000456800044c4000000000000000000bf4000000000000000000000000000000033bc0000000000 else (if b<96 then 0x887000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000617c00000000008fac0000000000000000000000008ca0000000000000000006f1c00000000000000000000000000000000000000810c00000000000000000000000000000006db800000000000000000000000000000000000000 else 0x7bac000000000000000000000000895c00000000000000000000000000000004d6800076a8000000000000000000000000000000000000000000000000000017b40000000000000000000000000000000000000059780000000000000000092f4000000000000000000000000000000000000005ecc000821800000000000000000099800000000004970000000000000000000300000000000000000000000000000000000000001edc000)) else (if b<99 then (if b<98 then 0x59ac0000000000560c000000000000000005c94000000000000000000000000000000000000003d0800064d80000000000000000000000000000000000000000000000000000000000025600000000000000000070b400000000003d480000000000000000003580000000000000000000000000000000000000015640008a6c000000000000000000000000000000000000000000000000000000000000000000 else 0x980c000000000098740000000000000000000000000000000000000089680000000000000000000000000000000000000073d00001664000000000000000003a240000000000000000000000000000000000000089b400000000000000000204800000000005d1c00000000000000000000000000000000000000607c00000000000000000835000000000000000000000000012140000000000) else (if b<100 then 0x5824000000000000000005950000000000000000000000000000000000000000000000000000000000006f7c00000000000000000000000043e0000000000000000000000000000000039680003cd0000000000000000002c2800000000000000000000000000000000000000000000000000004a2c000000000000000006d94000 else 0x93a800000000000000000177c00011580000000000000000000000000000000000000063f8000000000000000000000000000000001280008ee40000000000000000021c0000000000000000000000000000000000000000000000000000000000000000000000000057d000071380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129c0005458000000000000000000000000)))))))
private def smallFactorial : Nat := 93326215443944152681699238856266700490715968264381621468592963895217599993229915608941463976156518286253697920827223758251185210916864000000000000000000000000
private def smallFlag (p : Nat) := decide (((159085582874019712269820766380 : Nat) >>> p)%2=1)

private theorem small_factorial_value : smallFactorial=factorial 100 := rfl
private theorem small_flags : allBelow 101 (fun p => decide (smallFlag p=trialPrime p))=true := rfl
private theorem divides_factorial {d n : Nat} (hd : 0<d) (cap : d≤n) : d ∣ factorial n := by
  induction n with
  | zero => exact False.elim (Nat.not_le_of_gt hd cap)
  | succ n ih => cases Nat.lt_or_eq_of_le cap with
    | inr e => exact ⟨factorial n,(Nat.mul_comm _ _).trans (congrArg (·*factorial n) e.symm)⟩
    | inl l => obtain ⟨q,e⟩:=ih (Nat.le_of_lt_succ l);exact ⟨q*(n+1),(congrArg (·*(n+1)) e).trans (assoc _ _ _)⟩
private def primeEvidence (p u : Nat) : Bool := if p≤100 then smallFlag p else
  decide (smallFactorial*u=p*((smallFactorial*u-1)/p)+1)
private theorem evidence_sound (p u : Nat) (cap : p<101*101) (h : primeEvidence p u=true) : Prime p := by
  unfold primeEvidence at h;split at h
  · rename_i le;have eq := of_decide_eq_true ((all_iff _ _).mp small_flags p (Nat.lt_succ_of_le le));exact (trial_correct p cap).mp (eq ▸ h)
  · rename_i big;have lo : 2≤p := Nat.le_trans (by decide : 2≤101) (Nat.lt_of_not_ge big)
    have e : smallFactorial*u=p*((smallFactorial*u-1)/p)+1 := of_decide_eq_true h
    apply trial_sqrt_prime p 101 lo cap;intro d lt req dp
    have pos := Nat.lt_of_lt_of_le (by decide : 0<2) req.1
    have dm : d∣smallFactorial := small_factorial_value.symm ▸ divides_factorial pos (Nat.le_of_lt_succ lt)
    have l := divides_transitive dm (show smallFactorial ∣ smallFactorial*u from ⟨u,rfl⟩)
    have r := divides_transitive dp (show p∣p*((smallFactorial*u-1)/p) from ⟨_,rfl⟩)
    have one := divides_diff pos (e ▸ l) r
    exact Nat.not_succ_le_self 1 (Nat.le_trans req.1 (divisor_le_positive Nat.zero_lt_one one))
private def rowCheck (n b i : Nat) :=
  let p:=baseOf n b i
  primeEvidence p (((inversePacket b) >>> (14*i))%16384) && decide (p≤n) && divB p n
private def checkBlock (b : Nat) := allBelow 100 (fun i =>
  let n:=100*b+i
  if n<2 then true else rowCheck n b i)
private theorem checked_blocks : allBelow 101 checkBlock=true := rfl

def primeDivisor (n : Nat) := baseOf n (n/100) (n-100*(n/100))
theorem table_checked (n : Nat) (lo : 2≤n) (cap : n≤10000) : BaseOK n (primeDivisor n)=true := by
  obtain ⟨b,i,e,lt⟩ := remainder_exists 100 n (by decide)
  have bcap : b<101 := by
    apply Nat.lt_of_not_ge;intro large
    have bound := Nat.le_trans (Nat.mul_le_mul_left 100 large) (Nat.le_add_right (100*b) i)
    exact (by decide : ¬100*101≤10000) (Nat.le_trans bound (e ▸ cap))
  have yes := (all_iff _ _).mp ((all_iff _ _).mp checked_blocks b bcap) i lt
  change (if 100*b+i<2 then true else rowCheck (100*b+i) b i)=true at yes
  split at yes
  · rename_i h;exact False.elim (Nat.not_lt_of_ge lo (e ▸ h))
  · unfold primeDivisor;rw [e,floor_of_remainder 100 b i lt,Nat.add_comm (100*b) i,subtractTail];rw [Nat.add_comm i (100*b)]
    obtain ⟨ab,c⟩ := and_true.mp yes;obtain ⟨proof,le⟩ := and_true.mp ab
    have small : baseOf (100*b+i) b i<101*101 := Nat.lt_of_le_of_lt (Nat.le_trans (of_decide_eq_true le) (e ▸ cap)) (by decide)
    exact and_true.mpr ⟨and_true.mpr ⟨(trial_correct _ small).mpr (evidence_sound _ _ small proof),le⟩,c⟩

def thetaFactor (n : Nat) := if n<2 then 1 else if primeDivisor n=n then n else 1
def psiFactor (n : Nat) := if n<2 then 1 else if primePowerTest (primeDivisor n) n then primeDivisor n else 1

theorem theta_factor_correct (n : Nat) (cap : n≤10000) : thetaFactor n=(if primeB n then n else 1) := by
  unfold thetaFactor;split
  · rename_i lt;cases e : primeB n with
    | false => rfl
    | true => exact False.elim (Nat.not_lt_of_ge ((primeB_correct n).mp e).1 lt)
  · rename_i h;have valid:=base_sound cap (table_checked n (Nat.le_of_not_gt h) cap)
    cases e : primeB n with
    | false => split
               · rename_i yes;have flag:primeB n=true := (primeB_correct n).mpr (yes ▸ valid.1);rw [e] at flag;cases flag
               · rfl
    | true =>
      cases ((primeB_correct n).mp e).2 _ valid.2 with
      | inl one => exact False.elim (Nat.not_succ_le_self 1 (Nat.le_trans valid.1.1 (Nat.le_of_eq one)))
      | inr eq => rw [eq];change (if n=n then n else 1)=n;split <;> first | rfl | contradiction

theorem psi_at_prime_power (n p k : Nat) (cap : n≤10000) (hp : Prime p) (hk : 0<k) (e : n=p^k) : psiFactor n=p := by
  have lo : 2≤n := e ▸ Nat.le_trans (Nat.succ_le_succ hk) (power_grows p k hp.1)
  have base := table_checked n lo cap;have v:=base_sound cap base
  have eq:=prime_of_power_divisor v.1 hp k (e ▸ v.2)
  have test := (prime_power_test_sound cap base).mpr ⟨p,k,hp,hk,e⟩
  unfold psiFactor;split
  · exact False.elim (Nat.not_lt_of_ge lo (by assumption))
  · exact eq

theorem psi_elsewhere (n : Nat) (cap : n≤10000) (none : ¬∃ p k, Prime p ∧ 0<k ∧ n=p^k) : psiFactor n=1 := by
  unfold psiFactor;split
  · rfl
  · rename_i h;cases e : primePowerTest (primeDivisor n) n with
    | false => rfl
    | true => exact False.elim (none ((prime_power_test_sound cap (table_checked n (Nat.le_of_not_gt h) cap)).mp e))

def thetaProduct (n : Nat) := product n thetaFactor
def psiProduct (n : Nat) := product n psiFactor
theorem theta_product_correct (n : Nat) (cap : n≤10000) : thetaProduct n=primorial n :=
  prod_congr n (fun p _ h => theta_factor_correct p (Nat.le_trans h cap))

private noncomputable def widthFuel : Nat → Nat → Nat := Nat.rec (fun _ => 0) (fun _ ih n => (Nat.ble 2 n).rec 0 ((ih (n/2)).succ))
private theorem width_bounds (fuel n : Nat) (cap : n≤fuel) (pos : 0<n) :
    2^widthFuel fuel n≤n ∧ n<2^(widthFuel fuel n+1) := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_le_of_gt pos cap)
  | succ f ih =>
    cases en : Nat.ble 2 n with
    | false =>
      have hn : n<2 := Nat.lt_of_not_ge (fun ge => Bool.noConfusion (en.symm.trans (Nat.ble_eq_true_of_le ge)))
      have z : widthFuel (f+1) n=0 := by change (Nat.ble 2 n).rec 0 _=0;rw [en]
      rw [z];exact ⟨pos,hn⟩
    | true =>
      have ge:=Nat.le_of_ble_eq_true en;obtain ⟨q,r,e,hr⟩ := remainder_exists 2 n (by decide)
      have qp := floor_pos (d:=2) (by decide) ge;have eq : n/2=q := e ▸ floor_of_remainder _ q r hr;rw [eq] at qp
      have ql : q<n := by rw [e,Nat.two_mul];exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right qp) (Nat.le_add_right _ _)
      obtain ⟨lo,hi⟩ := ih q (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le ql cap)) qp
      have z : widthFuel (f+1) n=widthFuel f q+1 := by change Bool.rec (motive:=fun _ => Nat) 0 ((widthFuel f (n/2)).succ) (Nat.ble 2 n)=widthFuel f q+1;rw [en,eq]
      rw [z,e,Nat.two_mul];constructor
      · exact Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.mul_two _)) (Nat.add_le_add lo lo)) (Nat.le_add_right _ _)
      · have small : q+q+r<(q+1)+(q+1) := by rw [Nat.succ_add];exact Nat.add_lt_add_left hr (q+q)
        exact Nat.lt_of_lt_of_le small (Nat.le_trans (Nat.add_le_add hi hi) (Nat.le_of_eq (Nat.mul_two _).symm))

/-- The two columns give rational multiples of log 2, with denominator eight. -/
def logIndex (x : Nat) := (x^8).log2
theorem eighth_power_bracket (x : Nat) (pos : 0<x) :
    2^(logIndex x)≤x^8 ∧ x^8<2^(logIndex x+1) := width_bounds (x^8) (x^8) (Nat.le_refl _) (powPos _ _ pos)

/-- Exact unreduced numerator and denominator of the first t terms of
2 times the odd power series for arctanh(1/3). -/
def logTwoSeries (t : Nat) : Nat × Nat := Nat.rec (motive:=fun _ => Nat × Nat) (0,1)
  (fun j s => let d:=(2*j+1)*3^(2*j+1); (s.1*d+2*s.2,s.2*d)) t

/-- The upper tail is bounded by the geometric series with common ratio 1/9. -/
theorem log_two_series_certificate :
    let s:=logTwoSeries 16
    let e:=4*33*3^33
    693147180559*s.2<10^12*s.1 ∧ 10^12*(s.1*e+9*s.2)<693147180560*(s.2*e) := by decide

/-- A logarithm interface for transporting the integer certificates to any actual
ordered logarithm. Natural scalar multiplication is the repeated additive operation. -/
structure LogScale (R : Type) where
  unit : R
  le : R → R → Prop
  lt : R → R → Prop
  scale : Nat → R → R
  log : Nat → R
  leTrans : ∀ {a b c}, le a b → le b c → le a c
  ltTrans : ∀ {a b c}, lt a b → lt b c → lt a c
  scaleCompose : ∀ i j x, scale i (scale j x)=scale (i*j) x
  scaleLe : ∀ k {a b}, le a b → le (scale k a) (scale k b)
  scaleLt : ∀ k {a b}, 0<k → lt a b → lt (scale k a) (scale k b)
  mono : ∀ {a b}, 0<a → a≤b → le (log a) (log b)
  strict : ∀ {a b}, 0<a → a<b → lt (log a) (log b)
  logPower : ∀ n k, 0<n → log (n^k)=scale k (log n)

def lowerNumerator (P : Nat) := logIndex P*693147180559
def upperNumerator (P : Nat) := (logIndex P+1)*693147180560

/-- The rational endpoints in the prefix file have common denominator 8·10¹². -/
theorem natural_log_bracket {R : Type} (L : LogScale R) (P : Nat) (pos : 0<P)
    (lowTwo : L.le (L.scale 693147180559 L.unit) (L.scale (10^12) (L.log 2)))
    (highTwo : L.lt (L.scale (10^12) (L.log 2)) (L.scale 693147180560 L.unit)) :
    L.le (L.scale (lowerNumerator P) L.unit) (L.scale 8000000000000 (L.log P)) ∧
    L.lt (L.scale 8000000000000 (L.log P)) (L.scale (upperNumerator P) L.unit) := by
  let k:=logIndex P
  obtain ⟨lo,hi⟩:=eighth_power_bracket P pos
  have left := L.scaleLe (10^12) (L.mono (powPos 2 k (by decide)) lo)
  have right := L.scaleLt (10^12) (by decide) (L.strict (powPos P 8 pos) hi)
  have lo2:=L.scaleLe k lowTwo;have hi2:=L.scaleLt (k+1) (Nat.succ_pos _) highTwo
  rw [L.logPower 2 k (by decide),L.logPower P 8 pos,L.scaleCompose,L.scaleCompose] at left
  rw [L.logPower P 8 pos,L.logPower 2 (k+1) (by decide),L.scaleCompose,L.scaleCompose] at right
  rw [L.scaleCompose,L.scaleCompose,Nat.mul_comm k (10^12)] at lo2
  rw [L.scaleCompose,L.scaleCompose,Nat.mul_comm (k+1) (10^12)] at hi2
  exact ⟨L.leTrans lo2 left,L.ltTrans right hi2⟩
end ExplicitANT

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
@[noinline] def fitProduct (q d : UInt64) : UInt64 := q * d
def takePart (t d q trial : UInt64) : UInt64 :=
  let q' := q + trial
  if t < fitProduct q' d then q else q'
def shortQuot (t d : UInt64) : UInt64 :=
  let q1 := takePart t d 0 32768
  let q2 := takePart t d q1 16384
  let q3 := takePart t d q2 8192
  let q4 := takePart t d q3 4096
  let q5 := takePart t d q4 2048
  let q6 := takePart t d q5 1024
  let q7 := takePart t d q6 512
  let q8 := takePart t d q7 256
  let q9 := takePart t d q8 128
  let q10 := takePart t d q9 64
  let q11 := takePart t d q10 32
  let q12 := takePart t d q11 16
  let q13 := takePart t d q12 8
  let q14 := takePart t d q13 4
  let q15 := takePart t d q14 2
  let q16 := takePart t d q15 1
  q16
def smallInput (n : UInt64) : UInt64 := if 10000 < n then 0 else 1
def checkDigit (digit a carry : UInt64) : UInt64 :=
  if 4294967295 < digit then 0 else
    if a < 65537 then (if carry < a then 1 else 0) else 0
def validQuot (t d : UInt64) : UInt64 :=
  if 4294967296 < d then 0 else
    if t < fitProduct d 65536 then 1 else 0
def quotient (t d : UInt64) : UInt64 := shortQuot t d
def carry (digit f carry : UInt64) : UInt64 :=
  shortQuot (digit*f+carry) 4294967296
def digit (digit f carry q : UInt64) : UInt64 :=
  digit * f + carry - fitProduct q 4294967296
def least (n candidate saved : UInt64) : UInt64 :=
  if candidate < saved then
    if candidate * shortQuot n candidate = n then candidate else saved
  else saved
def power (n d v : UInt64) : UInt64 :=
  if v < n then
    let w := v*d
    if n < w then n+1 else w
  else v
def theta (n d : UInt64) : UInt64 :=
  if n < 2 then 1 else if n = d then n else 1
def psi (n d v : UInt64) : UInt64 :=
  if n < 2 then 1 else if n = v then d else 1
def count (n d s : UInt64) : UInt64 :=
  if n < 2 then s else if n = d then s+1 else s
def mark (a test mark k : UInt64) : UInt64 := if a < test then mark else k
def double (a : UInt64) : UInt64 := a + a
def width (l h : UInt64) : UInt64 := fitProduct 32 l + h
def low (k : UInt64) : UInt64 := k * 693147180559
def high (k : UInt64) : UInt64 := (k+1) * 693147180560
def bracketOK (k : UInt64) : UInt64 := if 26613025 < k then 0 else 1
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
abbrev U := UInt64
abbrev radix : Nat := 4294967296
abbrev span : Nat := 65536

theorem radix_pos : 0 < radix := by decide
theorem span_pos : 0 < span := by decide
theorem radix_mem : radix < UInt64.size := by decide

theorem double_span (v : Nat) : 2^(v+1)=2^v+2^v := by
  show 2^v*2 = _
  rw [Nat.mul_succ,Nat.mul_one]

theorem grows {a b : Nat} (h : a ≤ b) : 2^a ≤ 2^b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (by rw [double_span]; exact Nat.le_add_right _ _)

theorem power_le {a b : Nat} (h : 2^a < 2^(b+1)) : a ≤ b :=
  Nat.le_of_not_gt (fun z => Nat.not_le_of_gt h (grows z))

theorem value (v : Nat) (ok : v < UInt64.size) : (UInt64.ofNat v).toNat = v :=
  modSmall ok

theorem sum_value (a b : U) (ok : a.toNat+b.toNat < UInt64.size) :
    (a+b).toNat=a.toNat+b.toNat := modSmall ok

theorem diff_value (a b : U) (ok : b.toNat ≤ a.toNat) :
    (a-b).toNat=a.toNat-b.toNat := wrapSubExact (by decide) ok (UInt64.toNat_lt a)

theorem product_value (a b : U) (ok : a.toNat*b.toNat < UInt64.size) :
    (a*b).toNat=a.toNat*b.toNat := modSmall ok

theorem small_mul {a b : Nat} (ha : a ≤ span) (hb : b ≤ radix) :
    a*b < UInt64.size :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul ha hb) (by decide)

theorem mul_small {a b : Nat} (ha : a ≤ radix) (hb : b ≤ span) :
    a*b < UInt64.size :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul ha hb) (by decide)

def Box (t d q : U) (size : Nat) : Prop :=
  q.toNat*d.toNat ≤ t.toNat ∧ t.toNat < (q.toNat+size)*d.toNat ∧ q.toNat+size ≤ span

theorem split_box {t d q : U} {v : Nat} (small : d.toNat ≤ radix)
    (ok : Box t d q (v+v)) :
    Box t d (takePart t d q (UInt64.ofNat v)) v := by
  obtain ⟨a,b,c⟩ := ok
  have limit : q.toNat+v ≤ span :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ v) _) c
  have vv : v < UInt64.size :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) limit) (by decide)
  have read : (q+UInt64.ofNat v).toNat = q.toNat+v := by
    rw [sum_value,value v vv]
    rw [value v vv]
    exact Nat.lt_of_le_of_lt limit (by decide)
  have mul : (fitProduct (q+UInt64.ofNat v) d).toNat=(q.toNat+v)*d.toNat := by
    unfold fitProduct
    rw [product_value,read]
    rw [read]
    exact small_mul limit small
  unfold takePart
  dsimp only
  split
  · rename_i h
    change t.toNat < (fitProduct (q+UInt64.ofNat v) d).toNat at h
    rw [mul] at h
    exact ⟨a,h,limit⟩
  · rename_i h
    change ¬ t.toNat < (fitProduct (q+UInt64.ofNat v) d).toNat at h
    rw [mul] at h
    unfold Box
    rw [read,Nat.add_assoc]
    exact ⟨Nat.le_of_not_gt h,b,c⟩
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
def descend (t d : U) : Nat → U → U
  | 0,q => q
  | k+1,q => descend t d k (takePart t d q (UInt64.ofNat (2^k)))

theorem unrolled (t d : U) : shortQuot t d = descend t d 16 0 := rfl

theorem descend_box {d t : U} (small : d.toNat ≤ radix)
    (k : Nat) (q : U) (good : Box t d q (2^k)) :
    Box t d (descend t d k q) 1 := by
  induction k generalizing q with
  | zero => exact good
  | succ k ih =>
    rw [double_span] at good
    exact ih _ (split_box small good)

theorem descend_size (d t : U) (k : Nat) (q : U) (upper : q.toNat+2^k ≤ span) :
    (descend t d k q).toNat < span := by
  induction k generalizing q with
  | zero => exact upper
  | succ k ih =>
    rw [double_span] at upper
    have mid : q.toNat+2^k ≤ span :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ (2^k)) _) upper
    have r : 2^k < UInt64.size :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) mid) (by decide)
    apply ih
    unfold takePart
    dsimp only
    split
    · exact mid
    · rw [sum_value,value _ r,Nat.add_assoc]
      · exact upper
      · rw [value _ r]
        exact Nat.lt_of_le_of_lt mid (by decide)

theorem quotient_size (t d : U) : (shortQuot t d).toNat < span := by
  rw [unrolled]
  exact descend_size d t 16 0 (by decide)

theorem quotient_window {t d : U} (small : d.toNat ≤ radix)
    (range : t.toNat < span*d.toNat) :
    Box t d (shortQuot t d) 1 := by
  rw [unrolled]
  apply descend_box small
  change 0*d.toNat ≤ t.toNat ∧ t.toNat < span*d.toNat ∧ span ≤ span
  rw [Nat.zero_mul]
  exact ⟨Nat.zero_le _,range,Nat.le_refl _⟩

theorem box_result {t d q : U} (h : Box t d q 1) :
    q.toNat=t.toNat/d.toNat ∧
    t.toNat-q.toNat*d.toNat=t.toNat%d.toNat ∧ t.toNat-q.toNat*d.toNat<d.toNat := by
  obtain ⟨a,b,_⟩ := h
  have eq := putBack a
  have r : t.toNat-q.toNat*d.toNat < d.toNat := by
    apply Nat.lt_of_not_ge
    intro k
    have x := Nat.add_le_add_right k (q.toNat*d.toNat)
    rw [eq,Nat.add_comm] at x
    rw [Nat.succ_mul] at b
    exact Nat.not_le_of_gt b x
  have g : d.toNat*q.toNat+(t.toNat-q.toNat*d.toNat)=t.toNat := by
    rw [Nat.mul_comm,Nat.add_comm]
    exact eq
  have m:=WordArithmetic.components _ _ _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) r) r g
  exact ⟨m.1.symm,m.2.symm,r⟩
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
theorem quotient_read {t d : U} (small : d.toNat ≤ radix)
    (range : t.toNat < span*d.toNat) :
    (shortQuot t d).toNat=t.toNat/d.toNat :=
  (box_result (quotient_window small range)).1

theorem floor_range {a d : Nat} (hd : 0<d) (short : a/d < span) : a < span*d := by
  have h := Nat.add_lt_add_left (WordArithmetic.remainder_lt a d hd) (d*(a/d))
  rw [WordArithmetic.division _ _ hd,← Nat.mul_succ] at h
  rw [Nat.mul_comm span d]
  exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left _ short)

theorem quotient_exact_iff {t d : U} (small : d.toNat ≤ radix) (hd : 0<d.toNat) :
    (shortQuot t d).toNat=t.toNat/d.toNat ↔ t.toNat<span*d.toNat := by
  constructor
  · intro e
    apply floor_range hd
    rw [← e]
    exact quotient_size t d
  · exact quotient_read small

theorem valid_quotient (t d : U) : validQuot t d=1 ↔
    d.toNat ≤ radix ∧ t.toNat<span*d.toNat := by
  unfold validQuot
  split
  · rename_i h
    change radix < d.toNat at h
    constructor
    · intro z;exact False.elim ((by decide : (0:U)≠1) z)
    · intro z;exact False.elim (Nat.not_le_of_gt h z.1)
  · rename_i h
    change ¬radix < d.toNat at h
    have le:=Nat.le_of_not_gt h
    have prod : (fitProduct d 65536).toNat=span*d.toNat := by
      exact (product_value d 65536 (mul_small le (Nat.le_refl span))).trans
        (Nat.mul_comm _ _)
    split
    · rename_i gt
      change t.toNat < (fitProduct d 65536).toNat at gt
      rw [prod] at gt
      exact ⟨fun _ => ⟨le,gt⟩,fun _ => rfl⟩
    · rename_i gt
      change ¬t.toNat < (fitProduct d 65536).toNat at gt
      rw [prod] at gt
      exact ⟨fun z => False.elim ((by decide : (0:U)≠1) z),
        fun z => False.elim (gt z.2)⟩

theorem division_certificate (t d : U) : validQuot t d=1 ↔
    d.toNat ≤ radix ∧ 0<d.toNat ∧ (quotient t d).toNat=t.toNat/d.toNat := by
  apply (valid_quotient t d).trans
  constructor
  · intro h
    have pos : 0<d.toNat := by
      apply Nat.lt_of_not_ge
      intro z
      have eq := Nat.le_antisymm z (Nat.zero_le _)
      have x := h.2
      rw [eq,Nat.mul_zero] at x
      exact Nat.not_lt_zero _ x
    exact ⟨h.1,pos,quotient_read h.1 h.2⟩
  · intro h
    exact ⟨h.1,(quotient_exact_iff h.1 h.2.1).mp h.2.2⟩

theorem divides_exact {t d : U} (small : d.toNat ≤ radix)
    (range : t.toNat<span*d.toNat) (hd : 0<d.toNat) :
    d * shortQuot t d = t ↔ d.toNat ∣ t.toNat := by
  have eq := product_value d (shortQuot t d)
    (mul_small small (Nat.le_of_lt (quotient_size t d)))
  rw [quotient_read small range] at eq
  constructor
  · intro z;exact ⟨t.toNat/d.toNat,(congrArg UInt64.toNat z).symm.trans eq⟩
  · intro z
    have v := of_decide_eq_true ((divB_sound _ _ hd).mpr z)
    exact UInt64.toNat_inj.mp (eq.trans v.symm)

theorem rejected_zero (t : U) : validQuot t 0 = 0 := by
  unfold validQuot
  rw [iteFalse (by decide : ¬(4294967296:U)<0)]
  exact iteFalse (Nat.not_lt_zero t.toNat) 1 0
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
def DigitSpec (x f c : U) : Prop :=
  x.toNat < radix ∧ f.toNat ≤ span ∧ c.toNat < f.toNat

theorem digit_spec (x f c : U) :
    checkDigit x f c = 1 ↔ DigitSpec x f c := by
  have ne : (0:U)≠1 := by decide
  unfold checkDigit
  split
  · rename_i h
    change 4294967295<x.toNat at h
    exact ⟨fun z=>False.elim (ne z),fun z=>False.elim (Nat.not_lt_of_ge h z.1)⟩
  · rename_i h
    change ¬4294967295<x.toNat at h
    have low : x.toNat<radix := Nat.succ_le_succ (Nat.le_of_not_gt h)
    split
    · rename_i k
      change f.toNat<65537 at k
      have small : f.toNat≤span := Nat.le_of_succ_le_succ k
      split
      · rename_i u
        exact ⟨fun _=>⟨low,small,u⟩,fun _=>rfl⟩
      · rename_i u
        exact ⟨fun z=>False.elim (ne z),fun z=>False.elim (u z.2.2)⟩
    · rename_i k
      exact ⟨fun z=>False.elim (ne z),fun z=>False.elim (k (Nat.succ_le_succ z.2.1))⟩

theorem column_lt {x f c : Nat} (digit : x<radix) (small : c<f) :
    x*f+c<radix*f := by
  have u := Nat.add_lt_add_left small (x*f)
  rw [← Nat.succ_mul] at u
  exact Nat.lt_of_lt_of_le u (Nat.mul_le_mul_right f digit)

theorem column_word {x f c : U} (ok : DigitSpec x f c) :
    (x*f+c).toNat = x.toNat*f.toNat+c.toNat := by
  have m := mul_small (Nat.le_of_lt ok.1) ok.2.1
  have t := Nat.lt_trans (column_lt ok.1 ok.2.2) (mul_small (Nat.le_refl _) ok.2.1)
  rw [sum_value,product_value _ _ m]
  rw [product_value _ _ m]
  exact t

theorem column_divide {x f c : U} (ok : DigitSpec x f c) :
    Box (x*f+c) 4294967296 (carry x f c) 1 := by
  apply quotient_window (t:=x*f+c) (d:=4294967296) (Nat.le_refl radix)
  rw [column_word ok,Nat.mul_comm span]
  exact Nat.lt_of_lt_of_le (column_lt ok.1 ok.2.2) (Nat.mul_le_mul_left radix ok.2.1)

theorem carry_fits {x f c : U} (ok : DigitSpec x f c) :
    (carry x f c).toNat < f.toNat := by
  have r := (column_divide ok).1
  rw [column_word ok] at r
  apply Nat.lt_of_not_ge
  intro below
  have t := Nat.mul_le_mul_right radix below
  rw [Nat.mul_comm f.toNat] at t
  exact Nat.not_le_of_gt (column_lt ok.1 ok.2.2) (Nat.le_trans t r)
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
def paid (x f c : U) : U := digit x f c (carry x f c)

def Sealed (x f c r q : Nat) : Prop :=
  r<radix ∧ x*f+c = r+radix*q

def Genuine (x f c r q : Nat) : Prop :=
  r=(x*f+c)%radix ∧ q=(x*f+c)/radix

theorem single_digit (x f c r q : Nat) :
    Sealed x f c r q ↔ Genuine x f c r q := by
  constructor
  · intro h
    have e := (Nat.add_comm _ _).trans h.2.symm
    have s := WordArithmetic.components _ _ _ _ radix_pos h.1 e
    exact ⟨s.2.symm,s.1.symm⟩
  · intro h
    unfold Sealed
    rw [h.1,h.2,Nat.add_comm ((x*f+c)%radix)]
    exact ⟨modBound radix_pos _,(WordArithmetic.division _ _ radix_pos).symm⟩

theorem paid_value {x f c : U} (ok : DigitSpec x f c) :
    (paid x f c).toNat=(x*f+c).toNat - (carry x f c).toNat*radix := by
  have cap := Nat.le_trans (Nat.le_of_lt (carry_fits ok)) ok.2.1
  have eq := product_value (carry x f c) 4294967296 (small_mul cap (Nat.le_refl radix))
  have fits : (fitProduct (carry x f c) 4294967296).toNat ≤ (x*f+c).toNat := by
    unfold fitProduct
    rw [eq]
    exact (column_divide ok).1
  unfold paid digit
  rw [diff_value _ _ fits]
  unfold fitProduct
  rw [eq]
  rfl

theorem paid_sealed {x f c : U} (ok : DigitSpec x f c) :
    Sealed x.toNat f.toNat c.toNat (paid x f c).toNat (carry x f c).toNat := by
  have u := column_divide ok
  have h := (box_result u).2.2
  unfold Sealed
  rw [paid_value ok,←column_word ok,Nat.mul_comm radix]
  exact ⟨h,(putBack u.1).symm⟩

theorem real_digit {x f c : U} (ok : DigitSpec x f c) :
    Genuine x.toNat f.toNat c.toNat (paid x f c).toNat (carry x f c).toNat :=
  (single_digit _ _ _ _ _).mp (paid_sealed ok)

theorem accepts_all_words (x f c : U) :
    checkDigit x f c=1 ↔ x.toNat<radix ∧ f.toNat≤span ∧ c.toNat<f.toNat ∧
      Genuine x.toNat f.toNat c.toNat (paid x f c).toNat (carry x f c).toNat := by
  constructor
  · intro y
    have v := (digit_spec x f c).mp y
    exact ⟨v.1,v.2.1,v.2.2,real_digit v⟩
  · intro v
    exact (digit_spec x f c).mpr ⟨v.1,v.2.1,v.2.2.1⟩
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
theorem sharp_top (f : U) (large : span < f.toNat) :
    ¬ Genuine 4294967295 f.toNat span (paid 4294967295 f 65536).toNat
      (carry 4294967295 f 65536).toNat := by
  intro good
  obtain ⟨small,eq⟩ := (single_digit _ _ _ _ _).mpr good
  have huge : radix*span ≤ 4294967295*f.toNat + span :=
    Nat.le_trans (show radix*span≤4294967295*(span+1)+span by decide)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ large) _)
  have bound : (carry 4294967295 f 65536).toNat < span := quotient_size _ _
  have lt := Nat.add_lt_add_right small (radix*(carry 4294967295 f 65536).toNat)
  rw [Nat.add_comm radix,← Nat.mul_succ] at lt
  rw [eq] at huge
  exact Nat.not_lt_of_ge huge (Nat.lt_of_lt_of_le lt (Nat.mul_le_mul_left _ bound))

theorem sharp_multiplier (f : U) :
    (∀ x c : U, x.toNat < radix → c.toNat<f.toNat →
      Genuine x.toNat f.toNat c.toNat (paid x f c).toNat (carry x f c).toNat) ↔
    f.toNat ≤ span := by
  constructor
  · intro all
    exact Nat.le_of_not_gt (fun too => sharp_top f too
      (all 4294967295 65536 (by decide) too))
  · intro cond x c hx hc
    exact real_digit ⟨hx,cond,hc⟩

theorem first_loss :
    ¬ Genuine 4294967295 65537 65536 (paid 4294967295 65537 65536).toNat
      (carry 4294967295 65537 65536).toNat :=
  sharp_top 65537 (by decide)

theorem ambiguous :
    4294967295 + radix*1 = 8589934591 + radix*0 ∧
    4294967295 < radix ∧ ¬8589934591 < radix := by decide

theorem usable_multiplier (f : U) :
    ((∃ c : U, c.toNat<f.toNat) ∧
     ∀ x c : U, x.toNat < radix → c.toNat<f.toNat →
      Genuine x.toNat f.toNat c.toNat (paid x f c).toNat (carry x f c).toNat) ↔
    0 < f.toNat ∧ f.toNat ≤ span := by
  constructor
  · intro h
    obtain ⟨c,e⟩:=h.1
    exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) e,(sharp_multiplier f).mp h.2⟩
  · intro h; exact ⟨⟨0,h.1⟩,(sharp_multiplier f).mpr h.2⟩
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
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

/-! ## Sums over the cells of a ring -/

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

structure Places (A : Type) [Tally A] where
  shift : A → A
  weigh : Nat → A → A
  next : ∀ i x, weigh (i+1) x=weigh i (shift x)
  split : ∀ i x y, weigh i (Tally.add x y)=Tally.add (weigh i x) (weigh i y)
  read : ∀ i x y, weigh i x=weigh i y → x=y

def stage {A : Type} [Tally A] (p : Places A) (x : Nat → A) (i : Nat) := p.weigh i (x i)

theorem through_places {A : Type} [Tally A] (p : Places A) (x y c : Nat → A) (N : Nat) :
    (∀ i, i<N → Tally.add (p.shift (c (i+1))) (y i) = Tally.add (c i) (x i)) ↔
    (∀ n, n≤N → Balanced (stage p c) (stage p y) (stage p x) n) := by
  apply Iff.trans _ (finite_balance _ _ _ _)
  constructor
  · intro step i hi
    unfold stage
    rw [p.next,←p.split,←p.split,step i hi]
  · intro costs i hi
    apply p.read i
    have a:=costs i hi
    unfold stage at a
    rw [p.next,←p.split,←p.split] at a
    exact a
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
theorem power_pos {b : Nat} (good : 0<b) (n : Nat) : 0<b^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos ih good

def weights (b : Nat) (good : 0<b) : Places Nat where
  shift x := b*x
  weigh i x := b^i*x
  next i x := natMulAssoc _ _ _
  split i x y := Nat.left_distrib _ _ _
  read i x y h :=
    Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h) (power_pos good i))
      (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h.symm) (power_pos good i))

def prefixValue (x : Nat → Nat) (n : Nat) : Nat :=
  sumTo n (fun i => radix^i*x i)

theorem prefix_succ (x : Nat → Nat) (i : Nat) :
    prefixValue x (i+1)=prefixValue x i+radix^i*x i := rfl

theorem distribute_prefix (x : Nat → Nat) (f n : Nat) :
    prefixValue (fun i=>x i*f) n=prefixValue x n*f := by
  induction n with
  | zero => exact (Nat.zero_mul _).symm
  | succ n ih =>
    rw [prefix_succ,prefix_succ,ih,rightDistrib,← natMulAssoc (radix^n)]

def Conserve (x y c : Nat → Nat) (f n : Nat) : Prop :=
  prefixValue x n*f+c 0=prefixValue y n+radix^n*c n

theorem unfold_places (x y c : Nat → Nat) (f n : Nat) :
    Balanced (stage (weights radix radix_pos) c) (stage (weights radix radix_pos) y)
      (stage (weights radix radix_pos) (fun i => x i*f)) n ↔ Conserve x y c f n := by
  change (radix^n*c n+prefixValue y n=1*c 0+prefixValue (fun i => x i*f) n) ↔ _
  rw [Nat.one_mul,distribute_prefix,Nat.add_comm (c 0),Nat.add_comm (radix^n*c n)]
  exact ⟨Eq.symm,Eq.symm⟩

theorem column_prefix (x y c : Nat → Nat) (f N : Nat) :
    (∀ i, i<N → x i*f+c i=y i+radix*c (i+1)) ↔
    (∀ n, n≤N → Conserve x y c f n) := by
  let p:=weights radix radix_pos
  have t:=through_places p (fun i=>x i*f) y c N
  constructor
  · intro step n hn
    apply (unfold_places x y c f n).mp
    apply t.mp _ _ hn
    intro i hi
    change radix*c (i+1)+y i=c i+x i*f
    rw [Nat.add_comm _ (y i),Nat.add_comm (c i)]
    exact (step i hi).symm
  · intro total i hi
    have q:=t.mpr (fun n hn=>(unfold_places x y c f n).mpr (total n hn)) i hi
    change radix*c (i+1)+y i=c i+x i*f at q
    rw [Nat.add_comm _ (y i),Nat.add_comm (c i)] at q
    exact q.symm
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
def nextCarry (x : Nat → Nat) (f initial : Nat) : Nat → Nat
  | 0 => initial
  | n+1 => (x n*f+nextCarry x f initial n)/radix

def nextDigit (x : Nat → Nat) (f initial : Nat) (i : Nat) : Nat :=
  (x i*f + nextCarry x f initial i)%radix

def Same (x y c : Nat → Nat) (f N : Nat) : Prop :=
  (∀ i, i<N → y i=nextDigit x f (c 0) i) ∧
  (∀ i, i≤N → c i=nextCarry x f (c 0) i)

def Ledger (x y c : Nat → Nat) (f N : Nat) : Prop :=
  (∀ i, i<N → y i<radix) ∧ ∀ n, n≤N → Conserve x y c f n

theorem read_next (x y c : Nat → Nat) (f N : Nat) :
    (∀ i, i<N → Genuine (x i) f (c i) (y i) (c (i+1))) ↔ Same x y c f N := by
  constructor
  · intro step
    have eq : ∀ i, i≤N → c i=nextCarry x f (c 0) i := by
      intro i
      induction i with
      | zero => intro; rfl
      | succ i ih =>
        intro h
        rw [nextCarry,←ih (Nat.le_of_succ_le h)]
        exact (step i h).2
    refine ⟨?_,eq⟩
    intro i h
    unfold nextDigit
    rw [←eq i (Nat.le_of_lt h)]
    exact (step i h).1
  · intro h i hi
    have a:=h.2 (i+1) hi
    have b:=h.1 i hi
    unfold nextDigit at b
    rw [nextCarry] at a
    rw [← h.2 i (Nat.le_of_lt hi)] at a b
    exact ⟨b,a⟩

theorem trace_equivalence (x y c : Nat → Nat) (f N : Nat) :
    Ledger x y c f N ↔ Same x y c f N := by
  apply Iff.trans _ (read_next x y c f N)
  constructor
  · intro h i hi
    exact (single_digit _ _ _ _ _).mp ⟨h.1 i hi,(column_prefix x y c f N).mpr h.2 i hi⟩
  · intro h
    have q:=fun i hi => (single_digit _ _ _ _ _).mpr (h i hi)
    exact ⟨fun i hi=>(q i hi).1,(column_prefix _ _ _ _ _).mp (fun i hi=>(q i hi).2)⟩

def adversary (a b : Nat) : Nat → Nat
  | 0 => a
  | _+1 => b

theorem final_only :
    Conserve (adversary 4294967295 0) (adversary 4294967294 1) (fun _=>0) 2 2 ∧
    ¬Conserve (adversary 4294967295 0) (adversary 4294967294 1) (fun _=>0) 2 1 := by
  constructor
  · change 4294967295*2=4294967294+radix
    decide
  · change ¬4294967295*2=4294967294
    decide
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
abbrev Tape := Nat → U
def values (x : Tape) (i : Nat) : Nat := (x i).toNat

def state (x : Tape) (f initial : U) : Tape
  | 0 => initial
  | i+1 => carry (x i) f (state x f initial i)

def output (x : Tape) (f initial : U) (i : Nat) : U :=
  paid (x i) f (state x f initial i)

def Authorised (x : Tape) (f initial : U) (N : Nat) : Prop :=
  ∀ i, i<N → checkDigit (x i) f (state x f initial i)=1

def Prepared (x : Tape) (f initial : U) (N : Nat) : Prop :=
  f.toNat ≤ span ∧ initial.toNat < f.toNat ∧ ∀ i, i<N → (x i).toNat<radix

def Accounted (x : Tape) (f initial : U) (N : Nat) : Prop :=
  Ledger (values x) (values (output x f initial)) (values (state x f initial)) f.toNat N

def Correct (x : Tape) (f initial : U) (N : Nat) : Prop :=
  Same (values x) (values (output x f initial)) (values (state x f initial)) f.toNat N

theorem prepared_state {x : Tape} {f initial : U} {N : Nat} (ok : Prepared x f initial N)
    (i : Nat) (hi : i≤N) : (state x f initial i).toNat < f.toNat := by
  induction i with
  | zero => exact ok.2.1
  | succ i ih =>
    exact carry_fits ⟨ok.2.2 i hi,ok.1,ih (Nat.le_of_succ_le hi)⟩

theorem all_guards (x : Tape) (f initial : U) (N : Nat) :
    Authorised x f initial N ↔ N=0 ∨ Prepared x f initial N := by
  constructor
  · intro h
    cases N with
    | zero => exact Or.inl rfl
    | succ n =>
      have q := (digit_spec _ _ _).mp (h 0 (Nat.succ_pos n))
      exact Or.inr ⟨q.2.1,q.2.2,fun i hi=>((digit_spec _ _ _).mp (h i hi)).1⟩
  · intro h i hi
    cases h with
    | inl z => exact False.elim (Nat.not_lt_zero i (z ▸ hi))
    | inr p => exact (digit_spec _ _ _).mpr ⟨p.2.2 i hi,p.1,prepared_state p i (Nat.le_of_lt hi)⟩

theorem tape_conservation {x : Tape} {f initial : U} {N : Nat} (ok : Authorised x f initial N) :
    Accounted x f initial N := by
  have sealed:=fun i hi=>paid_sealed ((digit_spec _ _ _).mp (ok i hi))
  exact ⟨fun i hi=>(sealed i hi).1,
    (column_prefix (values x) (values (output x f initial)) (values (state x f initial))
      f.toNat N).mp (fun i hi=>(sealed i hi).2)⟩

theorem tape_iff (x : Tape) (f initial : U) (N : Nat) :
    Accounted x f initial N ↔ Correct x f initial N :=
  trace_equivalence _ _ _ _ _

theorem tape_correct {x : Tape} {f initial : U} {N : Nat} (ok : Authorised x f initial N) :
    Correct x f initial N := (tape_iff _ _ _ _).mp (tape_conservation ok)

theorem any_words (x : Tape) (f initial : U) (N : Nat) :
    Authorised x f initial N ↔
    (N=0 ∨ Prepared x f initial N) ∧ Accounted x f initial N ∧ Correct x f initial N :=
  ⟨fun ok => ⟨(all_guards _ _ _ _).mp ok,tape_conservation ok,tape_correct ok⟩,
   fun claim => (all_guards _ _ _ _).mpr claim.1⟩
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
abbrev Digits := List U

def number : Digits → Nat
  | [] => 0
  | x :: xs => x.toNat+radix*number xs

def Proper : Digits → Prop
  | [] => True
  | x :: xs => x.toNat<radix ∧ 0<number (x::xs) ∧ Proper xs

def Canon (w : Digits) := Proper w ∧ 0<number w

def finish (c : U) : Digits :=
  if c=0 then [] else [c]

def column (f : U) : Digits → U → Digits
  | [],c => finish c
  | x :: xs,c => paid x f c :: column f xs (carry x f c)

def Allowed (f : U) : Digits → U → Prop
  | [],_ => True
  | x :: xs,c => checkDigit x f c=1 ∧ Allowed f xs (carry x f c)

theorem final_carry (c : U) : number (finish c)=c.toNat := by
  unfold finish
  split
  · rename_i h; rw [h];rfl
  · change c.toNat+radix*0=c.toNat
    rw [Nat.mul_zero,Nat.add_zero]

theorem final_proper {c : U} (h : c.toNat<radix) : Proper (finish c) := by
  unfold finish
  split
  · trivial
  · rename_i z
    have low : 0<c.toNat := by
      apply Nat.lt_of_not_ge
      intro q
      exact z (UInt64.toNat_inj.mp (Nat.le_antisymm q (Nat.zero_le _)))
    exact ⟨h,Nat.lt_of_lt_of_le low (Nat.le_add_right c.toNat (radix*number [])),True.intro⟩

theorem distribute_digit {x f c r q : Nat} (high : Nat) (h : Sealed x f c r q) :
    r+radix*(high*f+q)=(x+radix*high)*f+c := by
  rw [Nat.add_comm (high*f),Nat.left_distrib,←Nat.add_assoc,←h.2,
    rightDistrib x,natMulAssoc radix,Nat.add_right_comm (x*f)]

theorem digit_recorder {f c : U} (w : Digits) (p : Proper w)
    (small : f.toNat ≤ span) (low : c.toNat<f.toNat) :
    Allowed f w c ∧ number (column f w c)=number w*f.toNat+c.toNat := by
  induction w generalizing c with
  | nil =>
    change True ∧ number (finish c)=0*f.toNat+c.toNat
    rw [final_carry,Nat.zero_mul,Nat.zero_add]
    exact ⟨True.intro,rfl⟩
  | cons a xs ih =>
    have u:DigitSpec a f c := ⟨p.1,small,low⟩
    have v := ih p.2.2 (carry_fits u)
    refine ⟨⟨(digit_spec _ _ _).mpr u,v.1⟩,?_⟩
    rw [column,number,v.2,number]
    exact distribute_digit _ (paid_sealed u)
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
theorem column_length (f c : U) (w : Digits) :
    w.length≤(column f w c).length ∧ (column f w c).length ≤ w.length+1 := by
  induction w generalizing c with
  | nil =>
    change 0 ≤ (finish c).length ∧ (finish c).length≤1
    unfold finish
    split
    · decide
    · exact ⟨Nat.zero_le _,Nat.le_refl 1⟩
  | cons a xs ih =>
    have u:=ih (carry a f c)
    exact ⟨Nat.succ_le_succ u.1,Nat.succ_le_succ u.2⟩

theorem column_proper {f c : U} (w : Digits) (p : Proper w)
    (small : f.toNat ≤ span) (low : c.toNat<f.toNat) :
    Proper (column f w c) := by
  induction w generalizing c with
  | nil => exact final_proper (Nat.lt_of_lt_of_le low
      (Nat.le_trans small (by decide : span ≤ radix)))
  | cons a xs ih =>
    have u:DigitSpec a f c:=⟨p.1,small,low⟩
    have r := (digit_recorder (a::xs) p small low).2
    have pos : 0 < number (column f (a::xs) c) := by
      rw [r]
      exact Nat.lt_of_lt_of_le
        (Nat.mul_pos p.2.1 (Nat.lt_of_le_of_lt (Nat.zero_le _) low)) (Nat.le_add_right _ _)
    exact ⟨(paid_sealed u).1,pos,ih p.2.2 (carry_fits u)⟩

theorem column_exact {w : Digits} {f : U} (p : Canon w) (positive : 0<f.toNat)
    (small : f.toNat ≤ span) :
    Allowed f w 0 ∧ Canon (column f w 0) ∧ number (column f w 0)=number w*f.toNat := by
  have t := digit_recorder (c:=0) w p.1 small positive
  have h : number (column f w 0)=number w*f.toNat := t.2
  have r : 0<number (column f w 0) := by rw [h];exact Nat.mul_pos p.2 positive
  exact ⟨t.1,⟨column_proper w p.1 small positive,r⟩,h⟩

theorem one_canon : Canon [1] :=
  ⟨⟨by decide,by decide,True.intro⟩,by decide⟩

theorem singleton_value (a : U) : number [a] = a.toNat := by
  change a.toNat+radix*0=a.toNat
  rw [Nat.mul_zero,Nat.add_zero]
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
def leading (first : U) : Digits → U
  | [] => first
  | a :: xs => leading a xs

theorem shift_price (b n k : Nat) : b*(b^n*k)=b^(n+1)*k := by
  rw [←natMulAssoc, Nat.mul_comm b (b^n)]
  rfl

theorem upper_head {a n u : Nat} (small : a<radix) (less : n<u) :
    a+radix*n<radix*u := by
  have t := Nat.add_lt_add_right small (radix*n)
  rw [Nat.add_comm radix,← Nat.mul_succ] at t
  exact Nat.lt_of_lt_of_le t (Nat.mul_le_mul_left _ less)

theorem highest_charge (a : U) (xs : Digits) (p : Proper (a::xs)) :
    0<(leading a xs).toNat ∧ (leading a xs).toNat < radix ∧
    radix^xs.length*(leading a xs).toNat ≤ number (a::xs) ∧
    number (a::xs) < radix^xs.length*((leading a xs).toNat+1) := by
  induction xs generalizing a with
  | nil =>
    have pos := p.2.1
    rw [singleton_value] at pos
    change 0<a.toNat ∧ a.toNat<radix ∧ 1*a.toNat ≤ number [a] ∧ number [a]<1*(a.toNat+1)
    rw [singleton_value,Nat.one_mul,Nat.one_mul]
    exact ⟨pos,p.1,Nat.le_refl _,Nat.lt_succ_self _⟩
  | cons b ys ih =>
    obtain ⟨h1,h2,h3,h4⟩ := ih b p.2.2
    have low := Nat.le_trans (Nat.mul_le_mul_left radix h3) (Nat.le_add_left _ a.toNat)
    have hi := upper_head p.1 h4
    rw [shift_price] at low hi
    exact ⟨h1,h2,low,hi⟩

theorem exponent_split (n k : Nat) : 2^(n+k)=2^n*2^k := by
  induction k with
  | zero => exact (Nat.mul_one _).symm
  | succ k ih =>
    change 2^(n+k)*2=2^n*(2^k*2)
    rw [ih,natMulAssoc]

theorem radix_power (n : Nat) : 2^(32*n)=radix^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,exponent_split,ih]
    rfl

theorem low_bit {a : U} {xs : Digits} (p : Proper (a::xs)) :
    2^(32*xs.length)≤number (a::xs) := by
  obtain ⟨pos,_,h,_⟩ := highest_charge _ _ p
  rw [radix_power]
  have z:=Nat.mul_le_mul_left (radix^xs.length) (show 1≤(leading a xs).toNat from pos)
  rw [Nat.mul_one] at z
  exact Nat.le_trans z h
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
def testBit : Nat → U
  | 0 => 1
  | i+1 => double (testBit i)

def seek (a : U) : Nat → U
  | 0 => 0
  | i+1 => mark a (testBit i) (seek a i) (UInt64.ofNat i)

theorem doubled (i : Nat) (size : i≤32) :
    (testBit i).toNat=2^i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have prev := ih (Nat.le_of_succ_le size)
    rw [testBit,double,sum_value,prev,← double_span]
    rw [prev,← double_span]
    exact Nat.lt_of_le_of_lt (grows size) radix_mem

theorem seek_step {a : U} (pos : 0<a.toNat) (i : Nat) (cap : i≤32) :
    2^(seek a i).toNat ≤ a.toNat ∧
    (2^i≤a.toNat ∨ a.toNat<2^((seek a i).toNat+1)) := by
  induction i with
  | zero => exact ⟨pos, Or.inl pos⟩
  | succ i ih =>
    have h:=Nat.le_of_succ_le cap
    have old:=ih h
    rw [seek,mark]
    split
    · rename_i e
      change a.toNat < (testBit i).toNat at e
      rw [doubled i h] at e
      refine ⟨old.1,Or.inr ?_⟩
      cases old.2 with
      | inl z => exact False.elim (Nat.not_le_of_gt e z)
      | inr z => exact z
    · rename_i e
      change ¬a.toNat < (testBit i).toNat at e
      rw [doubled i h] at e
      rw [value i (Nat.lt_of_le_of_lt h (by decide))]
      refine ⟨Nat.le_of_not_gt e,?_⟩
      cases Nat.lt_or_ge a.toNat (2^(i+1)) with
      | inl l => exact Or.inr l
      | inr g => exact Or.inl g

def Around (k x : Nat) : Prop := 2^k≤x ∧ x<2^(k+1)

theorem mark_exact {a : U} (pos : 0<a.toNat) (cap : a.toNat<radix) :
    Around (seek a 32).toNat a.toNat ∧ (seek a 32).toNat < 32 := by
  obtain ⟨lo,p⟩:=seek_step pos 32 (Nat.le_refl _)
  have size := Nat.lt_of_le_of_lt lo cap
  have t : (seek a 32).toNat ≤ 31 := power_le (b:=31) size
  cases p with
  | inl g => exact False.elim (Nat.not_le_of_gt cap g)
  | inr h => exact ⟨⟨lo,h⟩,Nat.succ_le_succ t⟩

theorem unique_width {a b x : Nat} (l : Around a x) (q : Around b x) : a=b :=
  Nat.le_antisymm (power_le (Nat.lt_of_le_of_lt l.1 q.2))
    (power_le (Nat.lt_of_le_of_lt q.1 l.2))
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
def readWidth : Digits → U
  | [] => 0
  | a::xs => width (UInt64.ofNat xs.length) (seek (leading a xs) 32)

theorem high_bit {a : U} {xs : Digits} (p : Proper (a::xs)) :
    number (a::xs)<2^(32*(xs.length+1)) := by
  obtain ⟨_,u,_,h⟩:=highest_charge _ _ p
  rw [radix_power]
  exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left _ u)

theorem necessary_cells {w : Digits} (ok : Canon w) (capacity : Nat) :
    w.length≤capacity ↔ number w < 2^(32*capacity) := by
  cases w with
  | nil => exact False.elim (Nat.lt_irrefl _ ok.2)
  | cons a xs =>
    constructor
    · intro l
      exact Nat.lt_of_lt_of_le (high_bit ok.1) (grows (Nat.mul_le_mul_left 32 l))
    · intro bound
      change xs.length<capacity
      apply Nat.lt_of_not_ge
      intro h
      have e:=Nat.le_trans (grows (Nat.mul_le_mul_left 32 h)) (low_bit ok.1)
      exact Nat.not_le_of_gt bound e

theorem distribute_mark {a : U} {xs : Digits} (p : Proper (a::xs)) :
    Around (32*xs.length+(seek (leading a xs) 32).toNat) (number (a::xs)) := by
  obtain ⟨pos,lim,l,h⟩:=highest_charge _ _ p
  obtain ⟨⟨small,big⟩,_⟩:=mark_exact pos lim
  constructor
  · rw [exponent_split,radix_power]
    exact Nat.le_trans (Nat.mul_le_mul_left _ small) l
  · rw [Nat.add_assoc,exponent_split,radix_power]
    exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left _ big)

theorem width_machine {a : U} {xs : Digits} (p : Proper (a::xs)) (size : xs.length≤35000) :
    (readWidth (a::xs)).toNat = 32*xs.length+(seek (leading a xs) 32).toNat ∧
    (readWidth (a::xs)).toNat ≤ 1120031 := by
  obtain ⟨pos,lim,_⟩:=highest_charge _ _ p
  have v: (seek (leading a xs) 32).toNat ≤ 31 := Nat.le_of_succ_le_succ (mark_exact pos lim).2
  have w := value _ (Nat.lt_of_le_of_lt size (by decide))
  have small : (UInt64.ofNat xs.length).toNat≤span := by
    rw [w];exact Nat.le_trans size (by decide)
  have m : (fitProduct 32 (UInt64.ofNat xs.length)).toNat = 32*xs.length := by
    unfold fitProduct
    rw [product_value,w]
    · rfl
    exact mul_small (a:=32) (by decide) small
  have q:32*xs.length+(seek (leading a xs) 32).toNat≤1120031 :=
    Nat.add_le_add (Nat.mul_le_mul_left 32 size) v
  have s : (fitProduct 32 (UInt64.ofNat xs.length)).toNat+
      (seek (leading a xs) 32).toNat < UInt64.size := by
    rw [m];exact Nat.lt_of_le_of_lt q (by decide)
  rw [readWidth,width,sum_value _ _ s,m]
  exact ⟨rfl,q⟩

def Stored (w : Digits) := Canon w ∧ w.length≤35001

theorem read_index {w : Digits} (s : Stored w) :
    Around (readWidth w).toNat (number w) ∧ (readWidth w).toNat ≤ 1120031 := by
  cases w with
  | nil => exact False.elim (Nat.lt_irrefl _ s.1.2)
  | cons a xs =>
    have u:=width_machine s.1.1 (Nat.le_of_succ_le_succ s.2)
    refine ⟨?_,u.2⟩
    rw [u.1]
    exact distribute_mark s.1.1
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
def Price (k : U) : Prop :=
  (low k).toNat=k.toNat*693147180559 ∧
  (high k).toNat=(k.toNat+1)*693147180560

theorem law_range (k : U) : bracketOK k=1 ↔ k.toNat≤26613025 := by
  unfold bracketOK
  split
  · rename_i h
    exact ⟨fun z=>False.elim ((by decide : (0:U)≠1) z),
      fun z=>False.elim (Nat.not_le_of_gt h z)⟩
  · rename_i h; exact ⟨fun _=>Nat.le_of_not_gt h,fun _=>rfl⟩

theorem limit_fits {k : U} (ok : k.toNat ≤ 26613025) : Price k := by
  have cap : k.toNat+1 < UInt64.size :=
    Nat.lt_of_le_of_lt (Nat.succ_le_succ ok) (by decide)
  have read : (k+1).toNat=k.toNat+1 := sum_value k 1 cap
  constructor
  · exact product_value k 693147180559
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 693147180559 ok) (by decide))
  · have u:(k+1).toNat*693147180560<UInt64.size := by
      rw [read]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.succ_le_succ ok)) (by decide)
    exact (product_value (k+1) 693147180560 u).trans
      (congrArg (fun x=>x*693147180560) read)

theorem bracket_range (k : U) : bracketOK k=1 ↔ Price k := by
  apply (law_range k).trans
  constructor
  · exact limit_fits
  · intro h
    apply Nat.le_of_not_gt
    intro big
    have ov : UInt64.size ≤ (k.toNat+1)*693147180560 :=
      Nat.le_trans (show UInt64.size≤26613027*693147180560 by decide)
        (Nat.mul_le_mul_right _ (Nat.succ_le_succ big))
    rw [← h.2] at ov
    exact Nat.not_le_of_gt (UInt64.toNat_lt _) ov

theorem just_outside :
    bracketOK 26613025=1 ∧ bracketOK 26613026=0 ∧
    (low 26613026).toNat=18446743938043361534 ∧
    (high 26613026).toNat=557507603504 ∧ high 26613026<low 26613026 := by
  decide

theorem eighth_price {w : Digits} {P : Nat} (s : Stored w) (positive : 0<P)
    (agree : number w=P^8) :
    let k := readWidth w
    bracketOK k=1 ∧ k.toNat=logIndex P ∧
    (low k).toNat=lowerNumerator P ∧ (high k).toNat=upperNumerator P := by
  obtain ⟨size,cap⟩:=read_index s
  rw [agree] at size
  have same := unique_width size (show Around (logIndex P) (P^8) from eighth_power_bracket P positive)
  have ok := (law_range _).mpr (Nat.le_trans cap (by decide))
  obtain ⟨u,v⟩:=(bracket_range _).mp ok
  rw [same] at u v
  exact ⟨ok,same,u,v⟩
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
def Bounded (n : U) : Prop := n.toNat≤10000

theorem small_input (n : U) : smallInput n=1 ↔ Bounded n := by
  unfold smallInput
  split
  · rename_i h
    exact ⟨fun z=>False.elim ((by decide : (0:U)≠1) z),
      fun z=>False.elim (Nat.not_le_of_gt h z)⟩
  · rename_i h
    exact ⟨fun _=>Nat.le_of_not_gt h,fun _=>rfl⟩

theorem small_quot {n d : U} (cap : Bounded n) (pos : 2≤d.toNat) :
    n.toNat<span*d.toNat :=
  Nat.lt_of_le_of_lt cap
    (Nat.lt_of_lt_of_le (by decide : 10000<span*2) (Nat.mul_le_mul_left span pos))

def Division (n d : Nat) : Prop := 2≤d ∧ d ∣ n

theorem step_divisor {n j s : U} (cap : Bounded n) (bot : 2≤j.toNat) (top : j.toNat≤100)
    (divides : Division n.toNat s.toNat) :
    let a := (least n j s).toNat
    Division n.toNat a ∧ a≤s.toNat ∧ (j.toNat ∣ n.toNat → a≤j.toNat) := by
  have good := divides_exact (Nat.le_trans top (by decide)) (small_quot cap bot)
    (Nat.lt_of_lt_of_le (by decide : 0<2) bot)
  dsimp only [least]
  split
  · rename_i h
    split
    · rename_i yes
      exact ⟨⟨bot,good.mp yes⟩,Nat.le_of_lt h,fun _=>Nat.le_refl _⟩
    · rename_i no
      exact ⟨divides,Nat.le_refl _,fun falseCase=>False.elim (no (good.mpr falseCase))⟩
  · rename_i e
    exact ⟨divides,Nat.le_refl _,fun _=>Nat.le_of_not_gt e⟩

theorem transitive_factor {a b n : Nat} (ab : a ∣ b) (bn : b ∣ n) : a ∣ n := by
  obtain ⟨c,u⟩ := ab
  obtain ⟨d,v⟩ := bn
  exact ⟨c*d,v.trans ((congrArg (fun x => x*d) u).trans (natMulAssoc _ _ _))⟩
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
def descendDivisors (n : U) : Nat → U → U
  | 0,s => s
  | k+1,s => descendDivisors n k (least n (UInt64.ofNat (k+2)) s)

def base (n : U) := descendDivisors n 99 n

theorem divisor_walk {n : U} (cap : Bounded n) (k : Nat) (size : k≤99)
    (s : U) (init : Division n.toNat s.toNat) :
    let a := (descendDivisors n k s).toNat
    Division n.toNat a ∧ a≤s.toNat ∧
    ∀ j, j<k+2 → Division n.toNat j → a≤j := by
  induction k generalizing s with
  | zero =>
    exact ⟨init,Nat.le_refl _,fun _ l h=> False.elim (Nat.not_le_of_gt l h.1)⟩
  | succ k ih =>
    have top:k+2≤100 := Nat.succ_le_succ size
    have read:=value (k+2) (Nat.lt_of_le_of_lt top (by decide))
    have low:2≤(UInt64.ofNat (k+2)).toNat := by rw [read];exact Nat.le_add_left _ _
    have small:(UInt64.ofNat (k+2)).toNat≤100 := by rw [read];exact top
    obtain ⟨new,le,test⟩:=step_divisor cap low small init
    obtain ⟨same,q,v⟩:=ih (Nat.le_of_succ_le size) _ new
    refine ⟨same,Nat.le_trans q le,?_⟩
    intro j lt div
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with
    | inl l => exact v j l div
    | inr e =>
      have u : (UInt64.ofNat (k+2)).toNat = j := read.trans e.symm
      have d : (UInt64.ofNat (k+2)).toNat ∣ n.toNat := by rw [u];exact div.2
      exact Nat.le_trans q (Nat.le_trans (test d) (Nat.le_of_eq u))

theorem scanned {n : U} (cap : Bounded n) (lo : 2≤n.toNat) :
    Division n.toNat (base n).toNat ∧ (base n).toNat ≤ n.toNat ∧
    ∀ j, j<101 → Division n.toNat j → (base n).toNat≤j :=
  divisor_walk cap 99 (Nat.le_refl _) n ⟨lo,⟨1,(Nat.mul_one _).symm⟩⟩

theorem found_prime {n : U} (cap : Bounded n) (lo : 2≤n.toNat) : Prime (base n).toNat := by
  obtain ⟨div,size,best⟩:=scanned cap lo
  apply trial_sqrt_prime _ 101 div.1
    (Nat.lt_of_le_of_lt (Nat.le_trans size cap) (by decide))
  intro d small ok dn
  exact Nat.not_le_of_gt ok.2 (best _ small ⟨ok.1,transitive_factor dn div.2⟩)
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
theorem prime_equals {n d : Nat} (prime : Prime n) (div : Division n d) : d=n := by
  cases prime.2 _ div.2 with
  | inl a => exact False.elim ((by decide : ¬2≤1) (Nat.le_trans div.1 (Nat.le_of_eq a)))
  | inr e => exact e

theorem minimal {n : U} (cap : Bounded n) (lo : 2≤n.toNat)
    (j : Nat) (div : Division n.toNat j) : (base n).toNat ≤ j := by
  obtain ⟨_,bound,best⟩:=scanned cap lo
  cases Nat.lt_or_ge j 101 with
  | inl small => exact best _ small div
  | inr large =>
    apply Nat.le_of_not_gt
    intro err
    have p : Prime n.toNat := by
      apply trial_sqrt_prime _ 101 lo (Nat.lt_of_le_of_lt cap (by decide))
      intro d tiny ok h
      exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le tiny large)
        (Nat.le_trans (Nat.le_of_lt err) (best d tiny ⟨ok.1,h⟩))
    exact Nat.not_le_of_gt err (Nat.le_trans bound (Nat.le_of_eq (prime_equals p div).symm))

theorem base_prime {n : U} (cap : Bounded n) (lo : 2≤n.toNat) :
    n=base n ↔ Prime n.toNat := by
  constructor
  · intro h
    have p:=found_prime cap lo
    exact (congrArg UInt64.toNat h).symm ▸ p
  · intro p
    exact UInt64.toNat_inj.mp (prime_equals p (scanned cap lo).1).symm

theorem base_witness {n : U} (cap : Bounded n) (lo : 2≤n.toNat) :
    BaseOK n.toNat (base n).toNat=true := by
  obtain ⟨div,size,_⟩:=scanned cap lo
  have pos:=Nat.lt_of_lt_of_le (by decide : 0<2) div.1
  have small:=(Nat.lt_of_le_of_lt (Nat.le_trans size cap) (by decide : 10000<101*101))
  have a:=(trial_correct _ small).mpr (found_prime cap lo)
  have b:=decide_eq_true size
  have c:=(divB_sound _ _ pos).mpr div.2
  unfold BaseOK
  rw [a,b,c]
  rfl

theorem strict_prime {n : U} (cap : Bounded n) :
    2≤n.toNat ∧ n=base n ↔ primeB n.toNat=true := by
  apply Iff.trans _ (primeB_correct _).symm
  exact ⟨fun h=>(base_prime cap h.1).mp h.2,fun h=>⟨h.1,(base_prime cap h.1).mpr h⟩⟩
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
def tries (n d : U) : Nat → U
  | 0 => 1
  | i+1 => power n d (tries n d i)

def Crossed (n d v : U) (k : Nat) : Prop :=
  (v=n ∧ ∃ j, j<k ∧ d.toNat^(j+1)=n.toNat) ∨
  (v<n ∧ v.toNat=d.toNat^k) ∨
  (n<v ∧ n.toNat<d.toNat^k)

theorem power_lock {n d v : U} (frozen : n.toNat≤v.toNat) : power n d v=v := by
  unfold power
  split
  · rename_i h;exact False.elim (Nat.not_le_of_gt h frozen)
  · rfl

theorem fresh_product {n d v : U} {i : Nat} (cap : Bounded n) (small : Bounded d)
    (lt : v<n) (eq : v.toNat=d.toNat^i) : Crossed n d (power n d v) (i+1) := by
  have sm : v.toNat≤radix := Nat.le_trans (Nat.le_of_lt lt) (Nat.le_trans cap (by decide))
  have dn : d.toNat≤span := Nat.le_trans small (by decide)
  have read : (v*d).toNat=d.toNat^(i+1) := by
    rw [product_value _ _ (mul_small sm dn),eq]
    rfl
  unfold power
  rw [iteTrue lt]
  dsimp only
  split
  · rename_i h
    change n.toNat < (v*d).toNat at h
    rw [read] at h
    have q : (n+1).toNat=n.toNat+1 :=
      sum_value n 1 (Nat.lt_of_le_of_lt (Nat.succ_le_succ cap) (by decide))
    refine Or.inr (Or.inr ⟨?_,h⟩)
    change n.toNat < (n+1).toNat
    rw [q]
    exact Nat.lt_succ_self _
  · rename_i h
    change ¬n.toNat < (v*d).toNat at h
    cases Nat.lt_or_eq_of_le (Nat.le_of_not_gt h) with
    | inl l => exact Or.inr (Or.inl ⟨l,read⟩)
    | inr e => exact Or.inl ⟨UInt64.toNat_inj.mp e,i,Nat.lt_succ_self _,read.symm.trans e⟩

theorem walked {n d : U} (cap : Bounded n) (lo : 2≤n.toNat)
    (small : Bounded d) (pos : 2≤d.toNat) (k : Nat) :
    Crossed n d (tries n d k) k := by
  induction k with
  | zero => exact Or.inr (Or.inl ⟨lo,rfl⟩)
  | succ k ih =>
    rw [tries]
    cases ih with
    | inl ok =>
      obtain ⟨eq,j,l,h⟩:=ok
      rw [eq,power_lock (Nat.le_refl _)]
      exact Or.inl ⟨rfl,j,Nat.lt_succ_of_lt l,h⟩
    | inr h =>
      cases h with
      | inl u => exact fresh_product cap small u.1 u.2
      | inr v =>
        rw [power_lock (Nat.le_of_lt v.1)]
        have q:1≤d.toNat:=Nat.le_trans (by decide) pos
        have g:=Nat.mul_le_mul_left (d.toNat^k) q
        rw [Nat.mul_one] at g
        exact Or.inr (Or.inr ⟨v.1,Nat.lt_of_lt_of_le v.2 g⟩)
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
def Event (n : Nat) : Prop := ∃ p k, Prime p ∧ 0<k ∧ n=p^k

def trial (n : U) : U := tries n (base n) 14

theorem stays {n d : U} {i j : Nat} (past : tries n d i=n) (later : i≤j) :
    tries n d j=n := by
  induction later with
  | refl => exact past
  | step h ih => rw [tries,ih,power_lock (Nat.le_refl _)]

theorem crossing_at {n d : U} (cap : Bounded n) (lo : 2≤n.toNat)
    (small : Bounded d) (pos : 2≤d.toNat) (k : Nat) (at_k : d.toNat^k=n.toNat) :
    tries n d k=n := by
  cases walked cap lo small pos k with
  | inl z => exact z.1
  | inr e =>
    cases e with
    | inl u =>
      have q := UInt64.toNat_inj.mp (u.2.trans at_k)
      exact q
    | inr u => exact False.elim (Nat.lt_irrefl _ (at_k ▸ u.2))

theorem miss_all {n d : U} (cap : Bounded n) (lo : 2≤n.toNat)
    (small : Bounded d) (pos : 2≤d.toNat) (k : Nat) (miss : tries n d k≠n) :
    allBelow k (fun i => !(decide (d.toNat^(i+1)=n.toNat)))=true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have prev:=ih (fun z=>miss (stays z (Nat.le_succ k)))
    have fail:¬d.toNat^(k+1)=n.toNat :=
      fun z => miss (crossing_at cap lo small pos (k+1) z)
    change (allBelow k _ && !(decide (d.toNat^(k+1)=n.toNat)))=true
    rw [prev,decide_eq_false fail]
    rfl

theorem successful_trial {n : U} (cap : Bounded n) (lo : 2≤n.toNat) :
    trial n=n ↔ Event n.toNat := by
  obtain ⟨de,sz,_⟩:=scanned cap lo
  have sm:Bounded (base n):=Nat.le_trans sz cap
  constructor
  · intro eq
    cases walked cap lo sm de.1 14 with
    | inl h =>
      obtain ⟨j,_,e⟩:=h.2
      exact ⟨(base n).toNat,j+1,found_prime cap lo,Nat.succ_pos _,e.symm⟩
    | inr h =>
      change tries n (base n) 14=n at eq
      rw [eq] at h
      cases h with
      | inl x => exact False.elim (Nat.lt_irrefl _ x.1)
      | inr x => exact False.elim (Nat.lt_irrefl _ x.1)
  · intro ev
    if e : trial n=n then exact e else
      have positive := (prime_power_test_sound cap (base_witness cap lo)).mpr ev
      unfold primePowerTest at positive
      rw [miss_all cap lo sm de.1 14 e] at positive
      cases positive

theorem event_floor {n : Nat} (ev : Event n) : 2≤n := by
  obtain ⟨p,k,h,g,e⟩:=ev
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ g)
  | succ k =>
    have s := Nat.mul_le_mul_right p
      (show 1≤p^k from power_pos (Nat.lt_of_lt_of_le (by decide : 0<2) h.1) k)
    rw [Nat.one_mul] at s
    rw [e]
    exact Nat.le_trans h.1 s
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
def kind : Bool → Nat → Prop
  | false => Prime
  | true => Event

def targetFactor : Bool → Nat → Nat
  | false => thetaFactor
  | true => psiFactor

def targetProduct : Bool → Nat → Nat
  | false => thetaProduct
  | true => psiProduct

def factor (m : Bool) (n : U) : U :=
  if m then psi n (base n) (trial n) else theta n (base n)

def Agrees (answer : U) (target : Nat) (active : Prop) : Prop :=
  answer.toNat=target ∧ 0<answer.toNat ∧ answer.toNat≤10000 ∧ (1<answer.toNat ↔ active)

theorem dormant {z : Nat} {e : Prop} (one : z=1) (no : ¬e) :
    Agrees 1 z e :=
  ⟨one.symm,by decide,by decide,⟨fun h=>False.elim (Nat.lt_irrefl 1 h),
    fun h=>False.elim (no h)⟩⟩

theorem lit {a : U} {z : Nat} {e : Prop} (eq : z=a.toNat)
    (floor : 2≤a.toNat) (cap : Bounded a) (yes : e) : Agrees a z e :=
  ⟨eq.symm,Nat.lt_of_lt_of_le (by decide : 0<2) floor,cap,⟨fun _=>yes,fun _=>floor⟩⟩

theorem theta_correct {n : U} (cap : Bounded n) :
    Agrees (theta n (base n)) (thetaFactor n.toNat) (Prime n.toNat) := by
  rw [theta_factor_correct _ cap]
  unfold theta
  split
  · rename_i h
    have no : ¬Prime n.toNat := fun p=>Nat.not_le_of_gt h p.1
    exact dormant (iteFalse (fun f=>no ((primeB_correct _).mp f)) _ _) no
  · rename_i h
    have ok : 2≤n.toNat:=Nat.le_of_not_gt h
    split
    · rename_i e
      have flag := (strict_prime cap).mp ⟨ok,e⟩
      exact lit (iteTrue flag _ _) ok cap ((primeB_correct _).mp flag)
    · rename_i e
      have no : ¬Prime n.toNat:=fun p=>e ((base_prime cap ok).mpr p)
      exact dormant (iteFalse (fun f=>no ((primeB_correct _).mp f)) _ _) no

theorem event_exact {n : U} (cap : Bounded n) (lo : 2≤n.toNat) (eq : n=trial n) :
    psiFactor n.toNat = (base n).toNat := by
  obtain ⟨div,size,_⟩ := scanned cap lo
  have sm:Bounded (base n):=Nat.le_trans size cap
  cases walked cap lo sm div.1 14 with
  | inl h =>
    obtain ⟨j,_,e⟩ := h.2
    exact psi_at_prime_power _ _ _ cap (found_prime cap lo) (Nat.succ_pos j) e.symm
  | inr h =>
    change n=tries n (base n) 14 at eq
    rw [←eq] at h
    cases h with
    | inl u => exact False.elim (Nat.lt_irrefl _ u.1)
    | inr u => exact False.elim (Nat.lt_irrefl _ u.1)

theorem psi_correct {n : U} (cap : Bounded n) :
    Agrees (psi n (base n) (trial n)) (psiFactor n.toNat) (Event n.toNat) := by
  unfold psi
  split
  · rename_i h
    have no : ¬Event n.toNat := fun ev=>Nat.not_le_of_gt h (event_floor ev)
    exact dormant (psi_elsewhere _ cap no) no
  · rename_i h
    have lo : 2≤n.toNat:=Nat.le_of_not_gt h
    split
    · rename_i e
      obtain ⟨div,size,_⟩:=scanned cap lo
      exact lit (event_exact cap lo e) div.1 (Nat.le_trans size cap)
        ((successful_trial cap lo).mp e.symm)
    · rename_i e
      have no : ¬Event n.toNat:=fun ev => e ((successful_trial cap lo).mpr ev).symm
      exact dormant (psi_elsewhere _ cap no) no

theorem factor_exact (m : Bool) {n : U} (cap : Bounded n) :
    Agrees (factor m n) (targetFactor m n.toNat) (kind m n.toNat) := by
  cases m with
  | false => exact theta_correct cap
  | true => exact psi_correct cap
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
def tick (n : Nat) := if primeB n then 1 else 0

theorem tick_low (n : Nat) : tick n≤1 := by
  unfold tick
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

theorem tick_fires (n : Nat) : tick n=1 ↔ Prime n := by
  apply Iff.trans _ (primeB_correct n)
  unfold tick
  split
  · rename_i h;exact ⟨fun _=>h,fun _=>rfl⟩
  · rename_i h;exact ⟨fun e=>False.elim ((by decide : (0:Nat)≠1) e),
      fun e=>False.elim (h e)⟩

theorem count_succ (n : Nat) : primeCount (n+1)=primeCount n+tick (n+1) := rfl

theorem count_bounded (n : Nat) : primeCount n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add ih (tick_low _)

theorem count_rise (n : Nat) :
    primeCount n < primeCount (n+1) ↔ Prime (n+1) := by
  apply Iff.trans _ (tick_fires _)
  rw [count_succ]
  constructor
  · intro h
    apply Nat.le_antisymm (tick_low _)
    apply Nat.lt_of_not_ge
    intro z
    have q:=Nat.add_le_add_left z (primeCount n)
    exact Nat.not_le_of_gt h q
  · intro h; rw [h];exact Nat.lt_succ_self _

theorem index_read {n : Nat} (cap : n≤10000) : (UInt64.ofNat n).toNat=n :=
  value _ (Nat.lt_of_le_of_lt cap (by decide))

theorem index_good {n : Nat} (cap : n≤10000) : Bounded (UInt64.ofNat n) := by
  unfold Bounded
  rw [index_read cap]
  exact cap

theorem count_word {n s : U} (cap : Bounded n) (size : s.toNat<10000) :
    (count n (base n) s).toNat=s.toNat + tick n.toNat := by
  unfold count tick
  split
  · rename_i h
    have notp : ¬primeB n.toNat=true :=
      fun z=>Nat.not_le_of_gt h ((strict_prime cap).mpr z).1
    rw [iteFalse notp,Nat.add_zero]
  · rename_i h
    have lo : 2≤n.toNat:=Nat.le_of_not_gt h
    split
    · rename_i e
      rw [iteTrue ((strict_prime cap).mp ⟨lo,e⟩)]
      exact sum_value s 1 (Nat.lt_of_le_of_lt size (by decide))
    · rename_i ne
      have notp : ¬primeB n.toNat=true :=fun z=>ne ((strict_prime cap).mpr z).2
      rw [iteFalse notp,Nat.add_zero]

def countRun : Nat → U
  | 0 => count 0 (base 0) 0
  | n+1 => count (UInt64.ofNat (n+1)) (base (UInt64.ofNat (n+1))) (countRun n)

theorem count_all {n : Nat} (cap : n≤10000) : (countRun n).toNat=primeCount n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev := ih (Nat.le_of_succ_le cap)
    have size : (countRun n).toNat<10000 := by
      rw [prev];exact Nat.lt_of_le_of_lt (count_bounded _) cap
    rw [countRun,count_word (index_good cap) size,index_read cap,prev,count_succ]
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
def picked (m : Bool) (n : Nat) := factor m (UInt64.ofNat n)

theorem read_event (m : Bool) {n : Nat} (cap : n≤10000) :
    Agrees (picked m n) (targetFactor m n) (kind m n) := by
  have t:=factor_exact m (index_good cap)
  rw [index_read cap] at t
  exact t

theorem product_zero (m : Bool) : targetProduct m 0=1 := by cases m <;> rfl

theorem factor_zero (m : Bool) : picked m 0=1 := by cases m <;> rfl

theorem product_go (m : Bool) (i : Nat) :
    targetProduct m (i+1)=targetProduct m i*targetFactor m (i+1) := by
  cases m <;> rfl

theorem target_good (m : Bool) {n : Nat} (cap : n≤10000) :
    0<targetProduct m n ∧ targetProduct m n≤2^(14*n) := by
  induction n with
  | zero =>
    rw [product_zero]
    exact ⟨Nat.zero_lt_one,Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨pos,size⟩:=ih (Nat.le_of_succ_le cap)
    obtain ⟨eq,a,b,_⟩:=read_event m cap
    rw [product_go,←eq,Nat.mul_succ,exponent_split]
    exact ⟨Nat.mul_pos pos a,Nat.mul_le_mul size (Nat.le_trans b (by decide))⟩

theorem normal_multiply (a b k : Nat) : (a*b)^k=a^k*b^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (a*b)^k*(a*b)=(a^k*a)*(b^k*b)
    rw [ih,natMulAssoc (a^k) a (b^k*b),natMulAssoc (a^k) (b^k) (a*b),
      ←natMulAssoc (b^k),Nat.mul_comm (b^k) a,natMulAssoc a (b^k) b]

theorem pow_composed (n k : Nat) : (2^n)^k=2^(n*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (2^n)^k*2^n=2^(n*(k+1))
    rw [ih,Nat.mul_succ,exponent_split]

theorem grow_power {a b : Nat} (le : a≤b) (j : Nat) : a^j ≤ b^j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => exact Nat.mul_le_mul ih le

theorem extra_bits {a b : Nat} (h : a<b) : 2^a<2^b := by
  have pos := power_pos (by decide : 0<2) a
  have tr : 2^a<2^(a+1) := by
    rw [double_span]
    exact Nat.lt_add_of_pos_right pos
  exact Nat.lt_of_lt_of_le tr (grows h)

def vault (cells : Nat) := 2^(32*cells)

theorem reserve (m : Bool) {n cells : Nat} (cap : n≤10000) (size : 14*n*8 < 32*cells) :
    targetProduct m n^8 < vault cells := by
  have q:=grow_power (target_good m cap).2 8
  rw [pow_composed] at q
  exact Nat.lt_of_le_of_lt q (extra_bits size)

theorem reserve_cap {n : Nat} (cap : n≤10000) : 14*n*8 < 32*35001 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_left 14 cap)) (by decide)
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
def layers (w : Digits) (f : U) : Nat → Digits
  | 0 => w
  | j+1 => column f (layers w f j) 0

def Within (w : Digits) (f : U) (cells passes : Nat) : Prop :=
  ∀ i, i ≤ passes → Canon (layers w f i) ∧ (layers w f i).length ≤ cells ∧
    (i<passes → Allowed f (layers w f i) 0)

theorem layer_value {w : Digits} {f : U} (ok : Canon w) (positive : 0<f.toNat)
    (small : f.toNat ≤ span) (i : Nat) :
    Canon (layers w f i) ∧ number (layers w f i)=number w*f.toNat^i := by
  induction i with
  | zero => exact ⟨ok,(Nat.mul_one _).symm⟩
  | succ i ih =>
    obtain ⟨_,yes,eq⟩:=column_exact ih.1 positive small
    rw [layers,eq,ih.2]
    exact ⟨yes,natMulAssoc _ _ _⟩

theorem layer_order (w : Digits) (f : U) {i j : Nat} (h : i≤j) :
    (layers w f i).length ≤ (layers w f j).length := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (column_length f 0 _).1

theorem memory_exact {w : Digits} {f : U} (ok : Canon w) (positive : 0<f.toNat)
    (small : f.toNat ≤ span) (cells passes : Nat) :
    Within w f cells passes ↔ number w*f.toNat^passes < vault cells := by
  have g:=layer_value ok positive small passes
  have law:=necessary_cells g.1 cells
  constructor
  · intro h
    rw [←g.2]
    exact law.mp (h passes (Nat.le_refl _)).2.1
  · intro room i hi
    have q:=layer_value ok positive small i
    rw [←g.2] at room
    exact ⟨q.1,Nat.le_trans (layer_order w f hi) (law.mpr room),
      fun _=>(column_exact q.1 positive small).1⟩

theorem append_condition (w : Digits) (f c : U) (cells : Nat)
    (source : w.length≤cells) :
    (column f w c).length ≤ cells ↔
    ((column f w c).length=w.length ∨ w.length<cells) := by
  obtain ⟨lo,hi⟩:=column_length f c w
  constructor
  · intro good
    cases Nat.lt_or_eq_of_le lo with
    | inl l => exact Or.inr (Nat.lt_of_lt_of_le l good)
    | inr e => exact Or.inl e.symm
  · intro q
    cases q with
    | inl e => exact Nat.le_trans (Nat.le_of_eq e) source
    | inr l => exact Nat.le_trans hi l
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
def advance (w : Digits) (f : U) : Digits :=
  if 1<f then layers w f 8 else w

theorem advance_value {w : Digits} {f : U} (ok : Canon w) (positive : 0<f.toNat)
    (small : f.toNat ≤ span) :
    Canon (advance w f) ∧ number (advance w f)=number w*f.toNat^8 := by
  unfold advance
  split
  · exact layer_value ok positive small 8
  · rename_i h
    have one : f.toNat=1:=Nat.le_antisymm (Nat.le_of_not_gt h) positive
    rw [one]
    exact ⟨ok,(Nat.mul_one _).symm⟩

theorem all_eight {w : Digits} {f : U} {cells : Nat} (ok : Canon w)
    (positive : 0<f.toNat) (small : f.toNat ≤ span)
    (room : number w*f.toNat^8 < vault cells) :
    Within w f cells 8 ∧ Canon (advance w f) ∧ (advance w f).length≤cells := by
  obtain ⟨next,eq⟩:=advance_value ok positive small
  have within:=(memory_exact ok positive small cells _).mpr room
  rw [←eq] at room
  exact ⟨within,next,(necessary_cells next _).mpr room⟩

def Position (m : Bool) (n : Nat) (w : Digits) : Prop :=
  Stored w ∧ number w = targetProduct m n^8

theorem flow (m : Bool) {n : Nat} {w : Digits} (pos : Position m n w)
    (cap : n+1≤10000) :
    Within w (picked m (n+1)) 35001 8 ∧ Position m (n+1) (advance w (picked m (n+1))) := by
  obtain ⟨eq,a,b,_⟩:=read_event m cap
  have sm:=Nat.le_trans b (by decide : 10000≤span)
  have update : number w*(picked m (n+1)).toNat^8=targetProduct m (n+1)^8 := by
    rw [pos.2,eq,product_go,normal_multiply]
  have budget := reserve m cap (reserve_cap cap)
  rw [←update] at budget
  obtain ⟨check,g,k⟩:=all_eight pos.1.1 a sm budget
  exact ⟨check,⟨g,k⟩,(advance_value pos.1.1 a sm).2.trans update⟩

def buffer (m : Bool) : Nat → Digits
  | 0 => advance [1] (picked m 0)
  | n+1 => advance (buffer m n) (picked m (n+1))

theorem first_product (m : Bool) : Position m 0 (buffer m 0) := by
  rw [buffer,factor_zero]
  unfold Position
  rw [product_zero]
  exact ⟨⟨one_canon,by decide⟩,rfl⟩

theorem prefix_position (m : Bool) {n : Nat} (cap : n≤10000) :
    Position m n (buffer m n) := by
  induction n with
  | zero => exact first_product m
  | succ n ih => exact (flow m (ih (Nat.le_of_succ_le cap)) cap).2

theorem all_substeps (m : Bool) {n : Nat} (cap : n+1≤10000) :
    Within (buffer m n) (picked m (n+1)) 35001 8 :=
  (flow m (prefix_position m (Nat.le_of_succ_le cap)) cap).1
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
structure Row where
  index : UInt32
  tally : UInt32
  multiplier : UInt32
  cells : UInt32
  k : UInt32
  lo : U
  hi : U

def emit (m : Bool) (n : Nat) : Row :=
  let w := buffer m n
  let k := readWidth w
  ⟨UInt32.ofNat n,(countRun n).toUInt32,(picked m n).toUInt32,
    UInt32.ofNat w.length,k.toUInt32,low k,high k⟩

def Shows (m : Bool) (n : Nat) (r : Row) : Prop :=
  r.index.toNat=n ∧ r.tally.toNat=primeCount n ∧ r.multiplier.toNat=targetFactor m n ∧
  r.cells.toNat=(buffer m n).length ∧ r.k.toNat=logIndex (targetProduct m n) ∧
  r.lo.toNat=lowerNumerator (targetProduct m n) ∧ r.hi.toNat=upperNumerator (targetProduct m n)

theorem shrink (x : U) (cap : x.toNat<radix) : x.toUInt32.toNat=x.toNat :=
  modSmall cap

theorem packed (v : Nat) (cap : v<radix) : (UInt32.ofNat v).toNat=v :=
  modSmall cap

theorem prices_present (m : Bool) {n : Nat} (cap : n≤10000) :
    let k := readWidth (buffer m n)
    bracketOK k=1 ∧ k.toNat=logIndex (targetProduct m n) ∧
    (low k).toNat=lowerNumerator (targetProduct m n) ∧
    (high k).toNat=upperNumerator (targetProduct m n) :=
  eighth_price (prefix_position m cap).1 (target_good m cap).1 (prefix_position m cap).2

theorem clock_exact (m : Bool) {n : Nat} (cap : n≤10000) :
    Shows m n (emit m n) := by
  obtain ⟨buff,_⟩:=prefix_position m cap
  obtain ⟨_,idx,left,right⟩:=prices_present m cap
  obtain ⟨eq,_,top,_⟩:=read_event m cap
  have sm : n<radix:=Nat.lt_of_le_of_lt cap (by decide)
  have size := Nat.lt_of_le_of_lt buff.2 (by decide : 35001<radix)
  have bound := Nat.lt_of_le_of_lt (read_index buff).2 (by decide : 1120031<radix)
  have width : (countRun n).toNat < radix := by
    rw [count_all cap]
    exact Nat.lt_of_le_of_lt (count_bounded _) sm
  exact ⟨packed _ sm,(shrink _ width).trans (count_all cap),
    (shrink _ (Nat.lt_of_le_of_lt top (by decide))).trans eq,
    packed _ size,(shrink _ bound).trans idx,left,right⟩

theorem same_clock (m : Bool) {n : Nat} (cap : n≤10000) :
    Shows m n (emit m n) ∧ Position m n (buffer m n) ∧
    bracketOK (readWidth (buffer m n))=1 ∧
    (1 < (emit m n).multiplier.toNat ↔ kind m n) := by
  have a:=clock_exact m cap
  have e:=read_event m cap
  have s : (emit m n).multiplier.toNat=(picked m n).toNat:=a.2.2.1.trans e.1.symm
  refine ⟨a,prefix_position m cap,(prices_present m cap).1,?_⟩
  rw [s]
  exact e.2.2.2
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
theorem decode {a : U} {xs : Digits} (pa : Proper (a::xs)) :
    number (a::xs)/radix=number xs ∧ number (a::xs)%radix=a.toNat := by
  apply WordArithmetic.components _ _ _ _ radix_pos pa.1
  exact Nat.add_comm _ _

theorem single_representation {x y : Digits} (px : Proper x) (py : Proper y)
    (value : number x=number y) : x=y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons b ys => exact False.elim (Nat.not_le_of_gt py.2.1 (Nat.le_of_eq value.symm))
  | cons a xs ih =>
    cases y with
    | nil => exact False.elim (Nat.not_le_of_gt px.2.1 (Nat.le_of_eq value))
    | cons b ys =>
      have q := decode px
      have r := decode py
      rw [value] at q
      have heads:=UInt64.toNat_inj.mp (q.2.symm.trans r.2)
      have tails:=ih px.2.2 py.2.2 (q.1.symm.trans r.1)
      rw [heads,tails]

structure Snapshot where
  primes : U
  limbs : Digits

def snapshot (m : Bool) (n : Nat) : Snapshot := ⟨countRun n,buffer m n⟩

def step (m : Bool) (i : Nat) (s : Snapshot) : Snapshot :=
  let n:=UInt64.ofNat i
  ⟨count n (base n) s.primes, advance s.limbs (picked m i)⟩

def Restart (m : Bool) (i : Nat) (s : Snapshot) : Prop :=
  s.primes.toNat=primeCount i ∧ Position m i s.limbs

def resume (m : Bool) (start : Nat) (s : Snapshot) : Nat → Snapshot
  | 0 => s
  | k+1 => step m (start+k+1) (resume m start s k)

theorem restart_exact (m : Bool) {i : Nat} (cap : i≤10000) (s : Snapshot) :
    Restart m i s ↔ s=snapshot m i := by
  cases s with
  | mk count0 cells =>
    constructor
    · intro s
      have r:=prefix_position m cap
      have tally:count0=countRun i:=UInt64.toNat_inj.mp (s.1.trans (count_all cap).symm)
      have w : cells=buffer m i:=single_representation s.2.1.1.1 r.1.1.1
        (s.2.2.trans r.2.symm)
      rw [tally,w]
      rfl
    · intro e
      rw [e]
      exact ⟨count_all cap,prefix_position m cap⟩

theorem restart_all (m : Bool) (i : Nat) (s : Snapshot) (k : Nat) (stop : i+k≤10000) :
    Restart m i s ↔ ∀ j, j≤k →
      Restart m (i+j) (resume m i s j) ∧ resume m i s j=snapshot m (i+j) := by
  constructor
  · intro ok j hj
    have cap:=Nat.le_trans (Nat.add_le_add_left hj i) stop
    have eq: resume m i s j=snapshot m (i+j) := by
      have start : i≤10000 := Nat.le_trans (Nat.le_add_right i k) stop
      rw [(restart_exact m start s).mp ok]
      clear cap hj
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [resume,ih]
        rfl
    exact ⟨(restart_exact m cap _).mpr eq,eq⟩
  · intro r
    exact (r 0 (Nat.zero_le _)).1
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
def signal (m : Bool) (n : Nat) := (emit m n).k.toNat

theorem signal_exact (m : Bool) {n : Nat} (cap : n≤10000) :
    signal m n=logIndex (targetProduct m n) :=
  (clock_exact m cap).2.2.2.2.1

theorem signal_bracket (m : Bool) {n : Nat} (cap : n≤10000) :
    Around (signal m n) (targetProduct m n^8) := by
  rw [signal_exact m cap]
  exact eighth_power_bracket _ (target_good m cap).1

theorem active_floor (m : Bool) {n : Nat} (cap : n+1≤10000) (ev : kind m (n+1)) :
    signal m n+8 ≤ signal m (n+1) := by
  obtain ⟨eq,_,_,f⟩:=read_event m cap
  have large : 2≤targetFactor m (n+1) := by rw [←eq];exact f.mpr ev
  have h:=Nat.mul_le_mul (signal_bracket m (Nat.le_of_succ_le cap)).1 (grow_power large 8)
  rw [← exponent_split,←normal_multiply,←product_go] at h
  exact power_le (Nat.lt_of_le_of_lt h (signal_bracket m cap).2)

theorem inactive_equal (m : Bool) {n : Nat} (cap : n+1≤10000)
    (miss : ¬kind m (n+1)) :
    signal m (n+1)=signal m n := by
  obtain ⟨eq,pos,_,f⟩:=read_event m cap
  have one : (picked m (n+1)).toNat=1:=Nat.le_antisymm
    (Nat.le_of_not_gt (fun z=>miss (f.mp z))) pos
  rw [signal_exact m cap,signal_exact m (Nat.le_of_succ_le cap),product_go,
    ←eq,one,Nat.mul_one]

theorem growth_ceiling (m : Bool) {n : Nat} (cap : n+1≤10000) :
    signal m (n+1)≤signal m n+112 := by
  obtain ⟨eq,_,sm,_⟩:=read_event m cap
  have p := signal_bracket m (Nat.le_of_succ_le cap)
  have f : targetFactor m (n+1)^8 ≤ 2^112 := by
    have q:=grow_power (Nat.le_trans sm (by decide : 10000≤2^14)) 8
    rw [eq,pow_composed] at q
    exact q
  have a:=Nat.mul_le_mul_left (targetProduct m n^8) f
  rw [←normal_multiply,←product_go] at a
  have b:=Nat.mul_lt_mul_of_pos_right p.2 (power_pos (by decide : 0<2) 112)
  rw [←exponent_split,Nat.add_right_comm (signal m n) 1] at b
  exact power_le (Nat.lt_of_le_of_lt (signal_bracket m cap).1 (Nat.lt_of_le_of_lt a b))

theorem signal_law (m : Bool) {n : Nat} (cap : n+1≤10000) :
    signal m (n+1)≤signal m n+112 ∧
    ((signal m (n+1)=signal m n ∧ ¬kind m (n+1)) ∨
     (signal m n+8≤signal m (n+1) ∧ kind m (n+1))) := by
  refine ⟨growth_ceiling m cap,?_⟩
  have q:=(read_event m cap).2.2.2
  cases Nat.lt_or_ge 1 (picked m (n+1)).toNat with
  | inl l => exact Or.inr ⟨active_floor m cap (q.mp l),q.mp l⟩
  | inr h =>
    have no : ¬kind m (n+1):=fun ev => Nat.not_le_of_gt (q.mpr ev) h
    exact Or.inl ⟨inactive_equal m cap no,no⟩
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
theorem narrower {P f : Nat} (pos : 0<P) (fit : 0<f) (cap : f≤10000) :
    logIndex (P*f)≤logIndex P+107 := by
  have a:=eighth_power_bracket P pos
  have b:=eighth_power_bracket (P*f) (Nat.mul_pos pos fit)
  have size := Nat.le_trans (grow_power cap 8) (by decide : 10000^8≤2^107)
  have u := Nat.mul_le_mul_left (P^8) size
  rw [←normal_multiply] at u
  have q:=Nat.mul_lt_mul_of_pos_right a.2 (power_pos (by decide : 0<2) 107)
  rw [←exponent_split,Nat.add_right_comm (logIndex P) 1] at q
  exact power_le (Nat.lt_of_le_of_lt (Nat.le_trans b.1 u) q)

theorem attainable_width : Around 33 (19^8) ∧ Around 140 ((19*9973)^8) ∧
    logIndex (19*9973)=logIndex 19+107 := by
  have one:Around 33 (19^8):=⟨by decide,by decide⟩
  have two:Around 140 ((19*9973)^8):=⟨by decide,by decide⟩
  have a:=unique_width one (b:=logIndex 19) (eighth_power_bracket 19 (by decide))
  have b:=unique_width two (b:=logIndex (19*9973)) (eighth_power_bracket (19*9973) (by decide))
  refine ⟨one,two,?_⟩
  rw [←a,←b]

theorem width_wall (m : Bool) {n : Nat} (cap : n+1≤10000) :
    signal m (n+1)≤signal m n+107 := by
  obtain ⟨e,pos,top,_⟩:=read_event m cap
  rw [signal_exact m cap,signal_exact m (Nat.le_of_succ_le cap),product_go,←e]
  exact narrower (target_good m (Nat.le_of_succ_le cap)).1 pos top

theorem jump_iff (m : Bool) {n : Nat} (cap : n+1≤10000) :
    signal m n<signal m (n+1) ↔ kind m (n+1) := by
  constructor
  · intro l
    cases (signal_law m cap).2 with
    | inl z => exact False.elim (Nat.not_le_of_gt l (Nat.le_of_eq z.1))
    | inr z => exact z.2
  · intro ev
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0<8)) (active_floor m cap ev)

theorem subsequent (m : Bool) {n : Nat} (cap : n+1≤10000) :
    signal m n≤signal m (n+1) := by
  cases (signal_law m cap).2 with
  | inl z => exact Nat.le_of_eq z.1.symm
  | inr z => exact Nat.le_of_lt ((jump_iff m cap).mpr z.2)

theorem product_two (m : Bool) :
    targetProduct m 1 = 1 ∧ targetProduct m 2 = 2 := by
  cases m <;> decide

theorem first_jump (m : Bool) : signal m 1=0 ∧ signal m 2=8 := by
  rw [signal_exact m (by decide : 1≤10000),signal_exact m (by decide : 2≤10000),
      (product_two m).1,(product_two m).2]
  exact ⟨unique_width (eighth_power_bracket 1 (by decide)) ⟨by decide,by decide⟩,
    unique_width (eighth_power_bracket 2 (by decide)) ⟨by decide,by decide⟩⟩
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
def arrival (m : Bool) (n : Nat) : Nat := if 1<targetFactor m n then 1 else 0

def quantity (m : Bool) (n : Nat) : Nat := sum n (arrival m)

def transition (s : Nat → Nat) (i : Nat) : Nat := if s i<s (i+1) then 1 else 0

def observed (s : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => observed s i+transition s i

theorem signal_identifies (m : Bool) {n : Nat} (cap : n≤10000) :
    1<targetFactor m n ↔ kind m n := by
  obtain ⟨eq,_,_,ok⟩:=read_event m cap
  rw [←eq];exact ok

theorem quantity_low (m : Bool) (n : Nat) : quantity m n≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    change quantity m n+arrival m (n+1)≤n+1
    apply Nat.add_le_add ih
    unfold arrival
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _

theorem quantity_is_count {n : Nat} (cap : n≤10000) : quantity false n=primeCount n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change quantity false n+arrival false (n+1)=primeCount n+tick (n+1)
    rw [ih (Nat.le_of_succ_le cap)]
    have t : 1<targetFactor false (n+1) ↔ primeB (n+1)=true :=
      (signal_identifies false cap).trans (primeB_correct _).symm
    unfold arrival tick
    split
    · rename_i h; rw [iteTrue (t.mp h)]
    · rename_i h; rw [iteFalse (fun u=>h (t.mpr u))]

def Faithful (m : Bool) (s : Nat → Nat) (n : Nat) : Prop :=
  ∀ i, i+1≤n → (s i<s (i+1) ↔ kind m (i+1))

theorem recovering (m : Bool) (s : Nat → Nat) {n : Nat} (cap : n≤10000)
    (good : Faithful m s n) :
    observed s n=quantity m n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev:=ih (Nat.le_of_succ_le cap) (fun i l=>good i (Nat.le_succ_of_le l))
    have t:=(good n (Nat.le_refl _)).trans (signal_identifies m cap).symm
    change observed s n+transition s n=quantity m n+arrival m (n+1)
    rw [prev]
    unfold transition arrival
    split
    · rename_i h;rw [iteTrue (t.mp h)]
    · rename_i h;rw [iteFalse (fun z=>h (t.mpr z))]

theorem read_all (m : Bool) {n : Nat} (cap : n≤10000) :
    observed (signal m) n=quantity m n :=
  recovering m _ cap (fun _ q=>jump_iff m (Nat.le_trans q cap))

theorem only_positions {n : Nat} (cap : n≤10000) :
    observed (signal false) n=primeCount n :=
  (read_all false cap).trans (quantity_is_count cap)
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
def LogReady {R : Type} (L : LogScale R) : Prop :=
  L.le (L.scale 693147180559 L.unit) (L.scale (10^12) (L.log 2)) ∧
  L.lt (L.scale (10^12) (L.log 2)) (L.scale 693147180560 L.unit)

def InLog {R : Type} (L : LogScale R) (P : Nat) (r : Row) : Prop :=
  L.le (L.scale r.lo.toNat L.unit) (L.scale 8000000000000 (L.log P)) ∧
  L.lt (L.scale 8000000000000 (L.log P)) (L.scale r.hi.toNat L.unit)

theorem physical_prices {R : Type} (L : LogScale R) (known : LogReady L)
    (m : Bool) {n : Nat} (cap : n≤10000) :
    InLog L (targetProduct m n) (emit m n) := by
  obtain ⟨_,_,_,_,_,lo,hi⟩:=clock_exact m cap
  unfold InLog
  rw [lo,hi]
  exact natural_log_bracket L _ (target_good m cap).1 known.1 known.2

theorem simultaneous {R : Type} (L : LogScale R) (known : LogReady L)
    {n : Nat} (cap : n≤10000) :
    (emit false n).tally.toNat=primeCount n ∧
    (emit true n).tally.toNat=primeCount n ∧
    InLog L (primorial n) (emit false n) ∧
    InLog L (psiProduct n) (emit true n) := by
  refine ⟨(clock_exact false cap).2.1,(clock_exact true cap).2.1,?_,
    physical_prices L known true cap⟩
  rw [←theta_product_correct _ cap]
  exact physical_prices L known false cap

theorem series_arithmetic :
    let a:=logTwoSeries 16
    let r:=4*33*3^33
    693147180559*a.2<10^12*a.1 ∧ 10^12*(a.1*r+9*a.2)<693147180560*(a.2*r) :=
  log_two_series_certificate

theorem numeral_gap (m : Bool) {n : Nat} (cap : n≤10000) :
    (emit m n).lo.toNat + (signal m n + 693147180560) = (emit m n).hi.toNat := by
  obtain ⟨_,_,_,_,_,lo,hi⟩:=clock_exact m cap
  rw [lo,hi,signal_exact m cap]
  unfold lowerNumerator upperNumerator
  rw [Nat.succ_mul,←Nat.add_assoc]
  rfl
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
theorem power_add (b i j : Nat) : b^(i+j)=b^i*b^j := by
  induction j with
  | zero => exact (Nat.mul_one _).symm
  | succ j ih =>
    change b^(i+j)*b=b^i*(b^j*b)
    rw [ih,natMulAssoc]

theorem power_nest (b i j : Nat) : (b^i)^j=b^(i*j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (b^i)^j*b^i=b^(i*(j+1))
    rw [ih,Nat.mul_succ,power_add]

theorem strict_power {a b k : Nat} (h : a<b) (ok : 0<k) : a^k < b^k := by
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ ok)
  | succ k =>
    have u:=Nat.mul_le_mul_right a (grow_power (Nat.le_of_lt h) k)
    have v:=Nat.mul_lt_mul_of_pos_left h (power_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) h) k)
    exact Nat.lt_of_le_of_lt u v

def power_measure (den num : Nat) (positive : 0<num) : LogScale Nat where
  unit := 2^den
  le := Nat.le
  lt := Nat.lt
  scale i x := x^i
  log n := n^num
  leTrans := Nat.le_trans
  ltTrans := Nat.lt_trans
  scaleCompose i j x := (power_nest x j i).trans (congrArg (fun z=>x^z) (Nat.mul_comm j i))
  scaleLe i := fun e => grow_power e i
  scaleLt _ := fun g e=>strict_power e g
  mono := fun _ h=>grow_power h num
  strict := fun _ h=>strict_power h positive
  logPower n k _ := by
    change (n^k)^num=(n^num)^k
    rw [power_nest,power_nest,Nat.mul_comm k num]

theorem power_brackets {d k a b c : Nat} (eq : k*b=d*a) (sm : 0<d) (next : a<c) :
    (2^d)^a ≤ (2^k)^b ∧ (2^k)^b < (2^d)^c := by
  rw [power_nest,power_nest,power_nest,eq]
  exact ⟨Nat.le_refl _, extra_bits (Nat.mul_lt_mul_of_pos_left next sm)⟩

def Ratios (L : LogScale Nat) (a b c : Nat) : Prop :=
  L.le (L.scale a L.unit) (L.scale b (L.log 2)) ∧ L.lt (L.scale b (L.log 2)) (L.scale c L.unit)

theorem power_inputs {d k a b c : Nat} (pos : 0<k) (eq : k*b=d*a) (sm : 0<d) (next : a<c) :
    Ratios (power_measure d k pos) a b c :=
  power_brackets eq sm next

theorem reuse_ratio (L : LogScale Nat) (raw : Ratios L 693147180559 (10^12) 693147180560) :
    LogReady L := raw

theorem unit_prices {d k : Nat} (hd : d=10^12) (hk : k=693147180559) (pos : 0<k) :
    LogReady (power_measure d k pos) := by
  have sm : 0<d:=by rw [hd];decide
  have eq:k*10^12=d*693147180559:=by rw [←hd,←hk,Nat.mul_comm]
  exact reuse_ratio _ (power_inputs pos eq sm (show 693147180559<693147180560 by decide))

theorem logarithm_witness :
    ∃ L : LogScale Nat, LogReady L ∧ L.le=Nat.le ∧ L.lt=Nat.lt :=
  ⟨power_measure (10^12) 693147180559 (by decide),unit_prices rfl rfl _,rfl,rfl⟩
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
def band (m : Bool) (d i : Nat) := signal m i / d

theorem floor_frame (x d : Nat) (pos : 0<d) :
    d*(x/d)≤x ∧ x<d*(x/d+1) := by
  have eq:=WordArithmetic.division x d pos
  have a:=Nat.le_add_right (d*(x/d)) (x%d)
  have b:=Nat.add_lt_add_left (WordArithmetic.remainder_lt x d pos) (d*(x/d))
  rw [eq] at a b
  rw [Nat.mul_succ]
  exact ⟨a,b⟩

theorem advance_band {x y d : Nat} (pos : 0<d) (rise : x+d≤y) : x/d<y/d := by
  apply Nat.lt_of_not_ge
  intro wrong
  have a:=Nat.le_trans (Nat.mul_le_mul_left d wrong) (floor_frame x d pos).1
  have b:=(floor_frame y d pos).2
  rw [Nat.mul_succ] at b
  exact Nat.not_lt_of_ge rise (Nat.lt_of_lt_of_le b (Nat.add_le_add_right a d))

theorem zero_band {x d : Nat} (below : x<d) : x/d=0 := by
  have u:=floor_of_remainder d 0 x below
  rw [Nat.mul_zero,Nat.zero_add] at u
  exact u

theorem exact_pulse (m : Bool) {n d : Nat} (cap : n≤10000) (pos : 0<d)
    (small : d≤8) : Faithful m (band m d) n := by
  intro i hi
  have s := Nat.le_trans hi cap
  constructor
  · intro l
    cases (signal_law m s).2 with
    | inl z =>
      unfold band at l
      rw [z.1] at l
      exact False.elim (Nat.lt_irrefl _ l)
    | inr z => exact z.2
  · intro e
    exact advance_band pos
      (Nat.le_trans (Nat.add_le_add_left small _) (active_floor m s e))

theorem precision_needed (m : Bool) {n d : Nat} (enough : 2≤n) (cap : n≤10000)
    (pos : 0<d) : Faithful m (band m d) n ↔ d≤8 := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro big
    obtain ⟨old,now⟩:=first_jump m
    have advance : signal m 1<signal m 2:=by rw [old,now];decide
    have hit := (jump_iff m (by decide : 1+1≤10000)).mp advance
    have u:band m d 1<band m d 2:=(h 1 enough).mpr hit
    unfold band at u
    rw [old,now,zero_band pos,zero_band big] at u
    exact Nat.lt_irrefl _ u
  · exact exact_pulse m cap pos

theorem exact_amount (m : Bool) {n d : Nat} (cap : n≤10000) (pos : 0<d)
    (small : d≤8) : observed (band m d) n=quantity m n :=
  recovering m _ cap (exact_pulse m cap pos small)

theorem misses_first (m : Bool) {d : Nat} (large : 8<d) :
    band m d 1=0 ∧ band m d 2=0 ∧ kind m 2 := by
  obtain ⟨a,b⟩:=first_jump m
  have p := (jump_iff m (by decide : 1+1≤10000)).mp (by
    change signal m 1<signal m 2
    rw [a,b]
    decide)
  unfold band
  rw [a,b]
  exact ⟨zero_band (Nat.lt_trans (by decide : 0<8) large),zero_band large,p⟩
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
def single (w : Digits) (f : U) : Digits :=
  if 1<f then column f w 0 else w

def plain (m : Bool) : Nat → Digits
  | 0 => single [1] (picked m 0)
  | i+1 => single (plain m i) (picked m (i+1))

def ExactProduct (m : Bool) (n : Nat) (w : Digits) : Prop :=
  Canon w ∧ w.length≤4376 ∧ number w=targetProduct m n

theorem single_pass {w : Digits} {f : U} (ok : Canon w) (positive : 0<f.toNat)
    (small : f.toNat ≤ span) :
    Allowed f w 0 ∧ Canon (single w f) ∧ number (single w f)=number w*f.toNat := by
  obtain ⟨check,g,v⟩:=column_exact ok positive small
  refine ⟨check,?_⟩
  unfold single
  split
  · exact ⟨g,v⟩
  · rename_i h
    have one : f.toNat=1:=Nat.le_antisymm (Nat.le_of_not_gt h) positive
    rw [one,Nat.mul_one]
    exact ⟨ok,rfl⟩

theorem reduced_room {w : Digits} (ok : Canon w) {k cells : Nat}
    (size : number w ≤ 2^k) (bound : k < 32*cells) : w.length≤cells :=
  (necessary_cells ok _).mpr (Nat.lt_of_le_of_lt size (extra_bits bound))

theorem plain_flow (m : Bool) {n : Nat} {w : Digits} (ok : ExactProduct m n w)
    (cap : n+1≤10000) :
    Allowed (picked m (n+1)) w 0 ∧
    ExactProduct m (n+1) (single w (picked m (n+1))) := by
  obtain ⟨a,pos,lim,_⟩:=read_event m cap
  obtain ⟨c,p,eq⟩:=single_pass ok.1 pos (Nat.le_trans lim (by decide : 10000≤span))
  rw [ok.2.2,a,←product_go] at eq
  have b : number (single w (picked m (n+1))) ≤ 2^(14*(n+1)) :=
    Nat.le_trans (Nat.le_of_eq eq) (target_good m cap).2
  have bit : 14*(n+1) < 32*4376 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 14 cap) (by decide)
  exact ⟨c,p,reduced_room p b bit,eq⟩

theorem exact_plain (m : Bool) {n : Nat} (cap : n≤10000) :
    ExactProduct m n (plain m n) := by
  induction n with
  | zero =>
    rw [plain,factor_zero]
    unfold ExactProduct
    rw [product_zero]
    exact ⟨one_canon,by decide,rfl⟩
  | succ n ih => exact (plain_flow m (ih (Nat.le_of_succ_le cap)) cap).2

theorem plain_guard (m : Bool) {n : Nat} (cap : n+1≤10000) :
    Allowed (picked m (n+1)) (plain m n) 0 :=
  (plain_flow m (exact_plain m (Nat.le_of_succ_le cap)) cap).1

theorem less_room (m : Bool) {n : Nat} (cap : n≤10000) : Stored (plain m n) :=
  ⟨(exact_plain m cap).1,Nat.le_trans (exact_plain m cap).2.1 (by decide)⟩
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
def reduced (m : Bool) (n : Nat) : U := readWidth (plain m n)

theorem power_order {i j : Nat} (h : 2^i≤2^j) : i≤j :=
  Nat.le_of_not_gt (fun z=>Nat.not_le_of_gt (extra_bits z) h)

theorem fine_floor {P i k : Nat} (baseBit : Around i P) (fineBit : Around k (P^8)) :
    i=k/8 := by
  have a:=grow_power baseBit.1 8
  have b:=strict_power baseBit.2 (by decide : 0<8)
  rw [pow_composed,Nat.mul_comm i] at a
  rw [pow_composed,Nat.mul_comm (i+1)] at b
  have frame := floor_frame k 8 (by decide)
  have short : 8*i≤k:=power_le (Nat.lt_of_le_of_lt a fineBit.2)
  have high : k<8*(i+1):=by
    apply Nat.lt_of_not_ge
    intro q
    exact Nat.not_lt_of_ge (Nat.le_trans (grows q) fineBit.1) b
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro h
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left 8 h) short) frame.2
  · apply Nat.le_of_not_gt
    intro h
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left 8 h) frame.1) high

theorem plain_bracket (m : Bool) {n : Nat} (cap : n≤10000) :
    Around (reduced m n).toNat (targetProduct m n) := by
  have q:=(read_index (less_room m cap)).1
  rw [(exact_plain m cap).2.2] at q
  exact q

theorem match_signal (m : Bool) {n : Nat} (cap : n≤10000) :
    (reduced m n).toNat=band m 8 n :=
  fine_floor (plain_bracket m cap) (signal_bracket m cap)

theorem precision_cost (m : Bool) {n : Nat} (cap : n≤10000) :
    8*(reduced m n).toNat ≤ signal m n ∧
    signal m n < 8*(reduced m n).toNat+8 := by
  rw [match_signal m cap,←Nat.mul_succ]
  exact floor_frame _ 8 (by decide)

theorem reduced_zero (m : Bool) : (reduced m 0).toNat=0 := by
  have p := plain_bracket m (by decide : 0≤10000)
  rw [product_zero] at p
  exact unique_width p ⟨by decide,by decide⟩

theorem reduced_bound (m : Bool) {n : Nat} (cap : n≤10000) :
    (reduced m n).toNat≤14*n :=
  power_order (Nat.le_trans (plain_bracket m cap).1 (target_good m cap).2)
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
def sample (m : Bool) (i : Nat) := (reduced m i).toNat

theorem reduced_identifies (m : Bool) {n : Nat} (cap : n≤10000) :
    Faithful m (sample m) n := by
  intro i hi
  unfold sample
  rw [match_signal m (Nat.le_trans (Nat.le_of_succ_le hi) cap),
    match_signal m (Nat.le_trans hi cap)]
  exact exact_pulse m cap (by decide : 0<8) (Nat.le_refl _) i hi

theorem recovered (m : Bool) {n : Nat} (cap : n≤10000) :
    observed (sample m) n=quantity m n :=
  recovering m _ cap (reduced_identifies m cap)

def flag (before current : U) : U := mark before current 1 0

def pulse (m : Bool) : Nat → U
  | 0 => flag 0 (reduced m 0)
  | i+1 => flag (reduced m i) (reduced m (i+1))

theorem first_quiet (m : Bool) : pulse m 0=0 := by
  have eq:reduced m 0=0:=UInt64.toNat_inj.mp (reduced_zero m)
  rw [pulse,eq]
  rfl

theorem read_pulse (m : Bool) (i : Nat) :
    (pulse m (i+1)).toNat=transition (sample m) i := by
  unfold transition
  rw [pulse,flag,mark]
  split
  · rename_i h
    have t : sample m i < sample m (i+1):=h
    rw [iteTrue t]
    rfl
  · rename_i h
    have t : ¬sample m i < sample m (i+1):=h
    rw [iteFalse t]
    rfl

theorem machine_event (m : Bool) {n : Nat} (cap : n≤10000) :
    pulse m n=1 ↔ kind m n := by
  cases n with
  | zero =>
    rw [first_quiet]
    constructor
    · intro h; exact False.elim ((by decide : (0:U)≠1) h)
    · intro h
      have q := (read_event m cap).2.2.2.mpr h
      rw [factor_zero] at q
      exact False.elim (Nat.lt_irrefl 1 q)
  | succ i =>
    have e:=(reduced_identifies m cap) i (Nat.le_refl _)
    rw [pulse,flag,mark]
    split
    · rename_i h;exact ⟨fun _=>e.mp h,fun _=>rfl⟩
    · rename_i h
      exact ⟨fun z=>False.elim ((by decide : (0:U)≠1) z),fun z=>False.elim (h (e.mpr z))⟩

theorem pulse_fits (m : Bool) (n : Nat) : (pulse m n).toNat ≤ 1 := by
  cases n with
  | zero => rw [first_quiet];decide
  | succ i => rw [pulse,flag,mark];split <;> decide
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
def riseCount (m : Bool) : Nat → U
  | 0 => 0 + pulse m 0
  | i+1 => riseCount m i + pulse m (i+1)

theorem one_pass (m : Bool) {n : Nat} (cap : n≤10000) :
    (riseCount m n).toNat = observed (sample m) n := by
  induction n with
  | zero =>
    rw [riseCount,first_quiet]
    rfl
  | succ i ih =>
    have pc:=Nat.le_of_succ_le cap
    have low: (riseCount m i).toNat≤i := by
      rw [ih pc,recovered m pc]
      exact quantity_low _ _
    have ok := Nat.lt_of_le_of_lt (Nat.add_le_add low (pulse_fits m (i+1)))
      (Nat.lt_of_le_of_lt cap (by decide : 10000<UInt64.size))
    rw [riseCount,sum_value _ _ ok,ih pc,read_pulse,observed]

theorem events_exact (m : Bool) {n : Nat} (cap : n≤10000) :
    (riseCount m n).toNat = quantity m n :=
  (one_pass m cap).trans (recovered m cap)

theorem joint_count {n : Nat} (cap : n≤10000) :
    (riseCount false n).toNat=primeCount n ∧ riseCount false n=countRun n := by
  have t:=(events_exact false cap).trans (quantity_is_count cap)
  exact ⟨t, UInt64.toNat_inj.mp (t.trans (count_all cap).symm)⟩
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
structure EventRow where
  index : UInt32
  tally : UInt32
  multiplier : UInt32
  cells : UInt32
  k : UInt32
  events : UInt32
  jump : UInt32

def announce (m : Bool) (n : Nat) : EventRow :=
  ⟨UInt32.ofNat n,(countRun n).toUInt32,(picked m n).toUInt32,
    UInt32.ofNat (plain m n).length,(reduced m n).toUInt32,
    (riseCount m n).toUInt32,(pulse m n).toUInt32⟩

def Decodes (m : Bool) (n : Nat) (r : EventRow) : Prop :=
  r.index.toNat=n ∧ r.tally.toNat=primeCount n ∧ r.multiplier.toNat=targetFactor m n ∧
  r.cells.toNat=(plain m n).length ∧ r.k.toNat=signal m n/8 ∧
  r.events.toNat=quantity m n ∧ r.jump.toNat=(pulse m n).toNat ∧
  (r.jump.toNat=1 ↔ kind m n)

theorem announce_exact (m : Bool) {n : Nat} (cap : n≤10000) :
    Decodes m n (announce m n) := by
  obtain ⟨eq,_,top,_⟩:=read_event m cap
  have sm : n<radix:=Nat.lt_of_le_of_lt cap (by decide)
  have size := Nat.lt_of_le_of_lt (exact_plain m cap).2.1 (by decide : 4376<radix)
  have bound := Nat.lt_of_le_of_lt
    (Nat.le_trans (reduced_bound m cap) (Nat.mul_le_mul_left 14 cap)) (by decide : 14*10000<radix)
  have width : (countRun n).toNat < radix := by
    rw [count_all cap]
    exact Nat.lt_of_le_of_lt (count_bounded _) sm
  have acts : (riseCount m n).toNat < radix := by
    rw [events_exact m cap]
    exact Nat.lt_of_le_of_lt (quantity_low _ _) sm
  have tiny := shrink _ (Nat.lt_of_le_of_lt (pulse_fits m n) (by decide))
  refine ⟨packed _ sm,(shrink _ width).trans (count_all cap),
    (shrink _ (Nat.lt_of_le_of_lt top (by decide))).trans eq,
    packed _ size,(shrink _ bound).trans (match_signal m cap),
    (shrink _ acts).trans (events_exact m cap),tiny,?_⟩
  change (pulse m n).toUInt32.toNat = 1 ↔ _
  rw [tiny]
  exact ⟨fun h => (machine_event m cap).mp (UInt64.toNat_inj.mp h),
    fun h => congrArg UInt64.toNat ((machine_event m cap).mpr h)⟩

theorem integrated (m : Bool) {n : Nat} (cap : n≤10000) :
    Shows m n (emit m n) ∧ Position m n (buffer m n) ∧
    Decodes m n (announce m n) ∧ ExactProduct m n (plain m n) ∧
    number (buffer m n)=number (plain m n)^8 ∧
    (emit m n).tally=(announce m n).tally ∧
    (emit m n).multiplier=(announce m n).multiplier ∧
    ((announce m n).jump.toNat=1 ↔ 1<(emit m n).multiplier.toNat) ∧
    (∀ i, i+1≤n → Within (buffer m i) (picked m (i+1)) 35001 8 ∧
      Allowed (picked m (i+1)) (plain m i) 0) := by
  obtain ⟨v,pos,_,iffa⟩:=same_clock m cap
  have report:=announce_exact m cap
  have state:=exact_plain m cap
  refine ⟨v,pos,report,state,?_,rfl,rfl,?_,fun i hi =>
    ⟨all_substeps m (Nat.le_trans hi cap),plain_guard m (Nat.le_trans hi cap)⟩⟩
  · rw [pos.2,state.2.2]
  · exact report.2.2.2.2.2.2.2.trans iffa.symm
end
end PrimeReadout

set_option genInjectivity false
set_option autoImplicit false
set_option genCtorIdx false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace PrimeReadout
open ExplicitANT WordRecoveryBasis Firmware
section
theorem real_prefix :
    primeCount 5=3 ∧ quantity false 5=3 ∧ quantity true 5=4 ∧
    thetaProduct 5=30 ∧ psiProduct 5=60 := by decide

theorem signal_five : signal false 5=39 ∧ signal true 5=47 := by
  have t:targetProduct false 5=30:=real_prefix.2.2.2.1
  have p:targetProduct true 5=60:=real_prefix.2.2.2.2
  rw [signal_exact false (by decide : 5≤10000),signal_exact true (by decide : 5≤10000),t,p]
  exact ⟨unique_width (eighth_power_bracket 30 (by decide)) ⟨by decide,by decide⟩,
    unique_width (eighth_power_bracket 60 (by decide)) ⟨by decide,by decide⟩⟩

theorem worst_precision (m : Bool) :
    signal m 5 = 8*(reduced m 5).toNat+7 := by
  rw [match_signal m (by decide : 5≤10000),band]
  cases m with
  | false => rw [signal_five.1]
  | true => rw [signal_five.2]

theorem precision_iff (m : Bool) (loss : Nat) :
    (∀ n, n≤10000 → signal m n ≤ 8*(reduced m n).toNat+loss) ↔ 7≤loss := by
  constructor
  · intro h
    have e:=h 5 (by decide)
    rw [worst_precision] at e
    apply Nat.le_of_not_gt
    intro low
    exact Nat.not_lt_of_ge e (Nat.add_lt_add_left low _)
  · intro h n cap
    exact Nat.le_trans (Nat.le_of_lt_succ (precision_cost m cap).2) (Nat.add_le_add_left h _)

theorem readout_five :
    (announce false 5).events.toNat=3 ∧ (announce true 5).events.toNat=4 ∧
    (announce true 5).tally.toNat=3 := by
  have p:=announce_exact true (by decide : 5≤10000)
  have t:=announce_exact false (by decide : 5≤10000)
  exact ⟨t.2.2.2.2.2.1.trans real_prefix.2.1,p.2.2.2.2.2.1.trans real_prefix.2.2.1,
    p.2.1.trans real_prefix.1⟩
end
end PrimeReadout
