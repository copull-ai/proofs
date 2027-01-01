set_option genInjectivity false

/- SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
   Copyright (c) 2027 Natsuki Yamaguchi, Copull
   https://copull.ai   https://github.com/copull-ai/proofs

   Cyclic generators from prime-degree characters, uniform image counts
   and positive residues at a common abscissa. All finite prefixes of
   certificate streams are checked against the mathematical predicates.
   Analytic estimates and character construction are inputs. -/
namespace Arithmetic

theorem distribute (a b c : Nat) : (a + b) * c = a*c + b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c, Nat.mul_comm c]

theorem times (a b : Nat) : (c : Nat) → a*b*c = a*(b*c)
  | 0 => rfl
  | k+1 => (congrArg (· + a*b) (times a b k)).trans (Nat.mul_add _ _ _).symm

theorem cancel (a : Nat) {b c : Nat} (h : a + b = a + c) : b = c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ a ih => rw [Nat.succ_add, Nat.succ_add] at h; exact ih (Nat.succ.inj h)

end Arithmetic
namespace Arithmetic

theorem restore {x y : Nat} (h : y ≤ x) : x - y + y = x := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  rw [Nat.add_comm y]
  have sub : ∀ t, k+t-t = k := by
    intro t; induction t with
    | zero => rfl
    | succ t ih => exact (Nat.succ_sub_succ_eq_sub _ _).trans ih
  rw [sub]

/-- Recover both parts from the same structural division. -/
theorem core (x : Nat) {m : Nat} (h : 0 < m) : Nat.modCore x m = x % m := by
  have small : ∀ u, u < m → Nat.modCore u m = u := by
    intro u u_lt
    unfold Nat.modCore
    split
    · rw [Nat.modCore.go]
      split
      · exact False.elim (Nat.not_le_of_gt u_lt (by assumption))
      · rfl
    · contradiction
  cases x with
  | zero => exact small 0 h
  | succ x =>
    change Nat.modCore (x+1) m = if m ≤ x+1 then Nat.modCore (x+1) m else x+1
    split
    · rfl
    · exact small _ (Nat.lt_of_not_ge (by assumption))

theorem splitNat (x : Nat) {m : Nat} (h : 0 < m) : m*(x/m) + x%m = x := by
  have step : ∀ t u (e : u < t),
      m * Nat.div.go m h t u e + Nat.modCore.go m h t u e = u := by
    intro t; induction t with
    | zero => exact fun u e => False.elim (Nat.not_succ_le_zero _ e)
    | succ t ih =>
      intro u e
      rw [Nat.div.go, Nat.modCore.go]
      split
      · rename_i hu
        rw [Nat.mul_succ, Nat.add_right_comm, ih, restore hu]
      · exact Nat.zero_add _
  rw [← core x h]
  change m * Nat.div x m + Nat.modCore x m = x
  unfold Nat.div Nat.modCore
  split
  · exact step _ _ _
  · contradiction

theorem parts {x m r : Nat} (q : Nat) (hr : r < m) (e : m*q + r = x) :
    x/m = q ∧ x%m = r := by
  have hm := Nat.lt_of_le_of_lt (Nat.zero_le _) hr
  have gap {a b c d : Nat} (hc : c < m) (hab : a < b) : m*a+c ≠ m*b+d := by
    have low := Nat.add_lt_add_left hc (m*a)
    rw [← Nat.mul_succ] at low
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le low
      (Nat.le_trans (Nat.mul_le_mul_left m hab) (Nat.le_add_right _ _)))
  have he := (splitNat x hm).trans e.symm
  have hq : x/m = q := Nat.le_antisymm
    (Nat.le_of_not_gt fun h => gap hr h he.symm)
    (Nat.le_of_not_gt fun h => gap (Nat.mod_lt x hm) h he)
  rw [hq] at he
  exact ⟨hq, cancel _ he⟩

theorem small {x m : Nat} (h : x < m) : x % m = x :=
  (parts 0 h (Nat.zero_add _)).2

theorem unroll (x q : Nat) {m : Nat} (h : 0 < m) : (m*q+x)%m = x%m :=
  (parts (q+x/m) (Nat.mod_lt x h) (by rw [Nat.mul_add, Nat.add_assoc, splitNat x h])).2

theorem scale {m x y : Nat} (h : 0 < m) (t : Nat) (p : x%m = y%m) :
    (x*t)%m = (y*t)%m := by
  have lift (z : Nat) : (z*t)%m = (z%m*t)%m := by
    calc
      _ = (m*(z/m*t)+z%m*t)%m := by rw [← times, ← distribute, splitNat z h]
      _ = _ := unroll _ _ h
  rw [lift x, p, ← lift y]

end Arithmetic

namespace Divisor

/-- The single recursive branch of the natural greatest common divisor.
    Keeping its argument explicit avoids equality of functions. -/
noncomputable def call (t a b : Nat) (h : a < t) : Nat :=
  WellFounded.Nat.fix.go (motive := fun _ => Nat)
    (fun p : (_ : Nat) ×' Nat => PSigma.casesOn p fun m _ => m)
    (fun p handler => PSigma.casesOn (motive := fun p =>
        ((q : (_ : Nat) ×' Nat) →
          InvImage (fun x y : Nat => x < y)
            (fun r => PSigma.casesOn r fun m _ => m) q p → Nat) → Nat)
      p (fun m n loop => if e : m = 0 then n else
        loop ⟨n % m, m⟩ (Nat.mod_lt n (Nat.pos_of_ne_zero e))) handler)
    t ⟨a,b⟩ h

theorem limit (t a b : Nat) (h : a < t) (u : Nat) (k : a < u) :
    call t a b h = call u a b k := by
  induction t generalizing a b u with
  | zero => contradiction
  | succ t ih =>
    cases u with
    | zero => contradiction
    | succ u =>
      cases a with
      | zero => rfl
      | succ a =>
        have e := Nat.mod_lt b (Nat.zero_lt_succ a)
        exact ih (b%(a+1)) (a+1) (Nat.lt_of_lt_of_le e (Nat.le_of_lt_succ h))
          u (Nat.lt_of_lt_of_le e (Nat.le_of_lt_succ k))

theorem bridge (a b t : Nat) (h : a < t) : Nat.gcd a b = call t a b h := by
  have h0 := limit (WellFounded.Nat.eager (a+1)) a b (by rw [WellFounded.Nat.eager_eq]; exact Nat.lt_succ_self _)
    t h
  exact Eq.trans (by rfl') h0

theorem zero (n : Nat) : Nat.gcd 0 n = n := by
  rw [bridge _ _ 1 (Nat.zero_lt_succ _)]
  rfl

theorem step (a b : Nat) (ha : 0 < a) : Nat.gcd a b = Nat.gcd (b%a) a := by
  cases a with
  | zero => contradiction
  | succ a =>
    rw [bridge _ _ _ (Nat.lt_succ_self _), bridge _ _ _ (Nat.mod_lt b ha)]
    rfl
end Divisor

namespace Divisor
open Arithmetic

theorem self (a : Nat) : a ∣ a := ⟨1, (Nat.mul_one _).symm⟩
theorem empty (a : Nat) : a ∣ 0 := ⟨0,rfl⟩

theorem chain {a b c : Nat} (h : a ∣ b) (g : b ∣ c) : a ∣ c := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := g
  exact ⟨u*v, times _ _ _⟩

theorem extend {a b : Nat} (h : a ∣ b) (c : Nat) : a ∣ b*c :=
  chain h (Nat.dvd_mul_right b c)

theorem join {d a b : Nat} (u : d ∣ a) (v : d ∣ b) : d ∣ a+b := by
  obtain ⟨x,rfl⟩ := u
  obtain ⟨y,rfl⟩ := v
  exact ⟨x+y, (Nat.mul_add _ _ _).symm⟩

theorem remove {d a b : Nat} (u : d ∣ a) (v : d ∣ a+b) : d ∣ b := by
  obtain ⟨x,rfl⟩ := u
  obtain ⟨y,hy⟩ := v
  cases d with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_add] at hy
    exact ⟨0, hy⟩
  | succ d =>
    have e := Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ b) (Nat.le_of_eq hy))
      (Nat.zero_lt_succ d)
    obtain ⟨k,rfl⟩ := Nat.le.dest e
    rw [Nat.mul_add] at hy
    exact ⟨k, cancel _ hy⟩

theorem bound {a b : Nat} (h : a ∣ b) (hb : 0 < b) : a ≤ b := by
  obtain ⟨k,rfl⟩ := h
  cases k with
  | zero => contradiction
  | succ k => rw [Nat.mul_succ]; exact Nat.le_add_left _ _

theorem positive {a b : Nat} (h : a ∣ b) (hb : 0 < b) : 0 < a := by
  obtain ⟨k,rfl⟩ := h
  cases a with
  | zero => rw [Nat.zero_mul] at hb; contradiction
  | succ a => exact Nat.zero_lt_succ _

theorem one {a : Nat} (h : a ∣ 1) : a = 1 :=
  Nat.le_antisymm (bound h (Nat.zero_lt_succ _)) (positive h (Nat.zero_lt_succ _))

theorem common (a b : Nat) : Nat.gcd a b ∣ a ∧ Nat.gcd a b ∣ b ∧
    ∀ c, c ∣ a → c ∣ b → c ∣ Nat.gcd a b := by
  induction a, b using Nat.gcd.induct with
  | case1 b =>
    rw [zero]
    exact ⟨empty _, self _, fun _ _ h => h⟩
  | case2 a b ha ih =>
    have pos := Nat.pos_of_ne_zero ha
    rw [step a b pos]
    have eq := splitNat b pos
    have used := join (extend ih.2.1 (b/a)) ih.1
    rw [eq] at used
    refine ⟨ih.2.1, used, fun c ca cb => ih.2.2 c ?_ ca⟩
    exact remove (extend ca (b/a)) (by rw [eq]; exact cb)

theorem units {a n : Nat} :
    Nat.Coprime a n ↔ ∀ d : Nat, d ∣ a → d ∣ n → d = 1 := by
  have g := common a n
  constructor
  · intro h d da dn
    have e := g.2.2 d da dn
    rw [show Nat.gcd a n = 1 from h] at e
    exact one e
  · intro h
    exact h _ g.1 g.2.1

end Divisor

namespace Divisor
open Arithmetic

theorem same {a n : Nat} (hn : 0 < n) :
    n ∣ a ↔ a%n = 0 := by
  constructor
  · rintro ⟨k,rfl⟩
    exact (parts k hn rfl).2
  · intro h
    have e := splitNat a hn
    rw [h] at e
    exact ⟨a/n, e.symm⟩

theorem adjustment (m x y z : Nat) :
    (x+y*m)+(y+z) = (m+1)*y + (z+x) := by
  rw [Nat.add_comm x, Nat.add_assoc, ← Nat.add_assoc x, Nat.add_comm x y,
    Nat.add_assoc y x, ← Nat.add_assoc, ← Nat.mul_succ, Nat.mul_comm y, Nat.add_comm x z]

/-- A positive-coefficient form of the Euclidean recursion, reduced
    modulo any positive integer. -/
theorem combination (a b m : Nat) :
    ∃ u v, (a*u + b*v)%(m+1) = Nat.gcd a b%(m+1) := by
  induction a, b using Nat.gcd.induct with
  | case1 b =>
    refine ⟨0,1,?_⟩
    rw [zero, Nat.mul_one, Nat.zero_add]
  | case2 a b ha ih =>
    have pos := Nat.pos_of_ne_zero ha
    obtain ⟨u,v,ih⟩ := ih
    refine ⟨v+(b/a*u)*m, u, ?_⟩
    have split : b*u = a*(b/a*u) + b%a*u := by
      rw [← times, ← distribute, splitNat b pos]
    rw [Nat.mul_add, ← times a, split, adjustment, unroll _ _ (Nat.zero_lt_succ _),
        step a b pos]
    exact ih

theorem inverse {a n : Nat} (hn : 0 < n) (ha : Nat.Coprime a n) :
    ∃ u, u < n ∧ (a*u)%n = 1%n := by
  cases n with
  | zero => contradiction
  | succ m =>
    obtain ⟨u,v,e⟩ := combination a (m+1) m
    rw [Nat.add_comm, unroll _ _ hn, show Nat.gcd a (m+1) = 1 from ha] at e
    refine ⟨u%(m+1), Nat.mod_lt _ hn, ?_⟩
    rw [Nat.mul_comm, scale hn a (small (Nat.mod_lt u hn)), Nat.mul_comm]
    exact e

theorem witnesses {a n : Nat} (hn : 1 < n) (ha : Nat.Coprime a n) :
    ∃ u v, u < n ∧ v < a ∧ a*u = n*v + 1 := by
  have pos := Nat.lt_trans (Nat.zero_lt_succ 0) hn
  obtain ⟨u,hu,e⟩ := inverse pos ha
  have r := splitNat (a*u) pos
  rw [e, small hn] at r
  refine ⟨u,a*u/n,hu,?_,r.symm⟩
  apply Nat.lt_of_not_ge
  intro h
  have low := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hu))
    (Nat.mul_le_mul_left n h)
  rw [Nat.mul_comm u] at low
  exact Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_of_eq r) low)

theorem certified {a n u v : Nat} (e : a*u = n*v + 1) : Nat.Coprime a n := by
  apply units.mpr
  intro d da dn
  have p := extend da u
  rw [e] at p
  exact one (remove (extend dn v) p)

theorem euclid {a b n : Nat} (hp : 0 < n) (h : Nat.Coprime a n) (d : n ∣ a*b) :
    n ∣ b := by
  obtain ⟨u,_,e⟩ := inverse hp h
  have g : n ∣ a*u*b := by
    rw [times, Nat.mul_comm u, ← times]
    exact extend d u
  have p := (scale hp b e).symm.trans ((same hp).mp g)
  rw [Nat.one_mul] at p
  exact (same hp).mpr p

end Divisor

namespace Divisor

def Prime (p : Nat) := 1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem divides (n d : Nat) (hd : 0 < d) : d ∣ n ∨ ¬d ∣ n := by
  cases Nat.decEq (n%d) 0 with
  | isTrue e => exact Or.inl ((same hd).mpr e)
  | isFalse e => exact Or.inr (fun h => e ((same hd).mp h))

theorem alternative {p a : Nat} (h : Prime p) : p ∣ a ∨ Nat.Coprime a p := by
  cases divides a p (Nat.lt_trans (Nat.zero_lt_succ _) h.1) with
  | inl yes => exact Or.inl yes
  | inr no =>
    refine Or.inr (units.mpr (fun d da dp => ?_))
    cases h.2 d dp with
    | inl e => exact e
    | inr e => exact False.elim (no (e ▸ da))

theorem prime_product {p a b : Nat} (h : Prime p) :
    p ∣ a*b ↔ p ∣ a ∨ p ∣ b := by
  constructor
  · intro e
    cases alternative (a := a) h with
    | inl v => exact Or.inl v
    | inr g => exact Or.inr (euclid (Nat.lt_trans (Nat.zero_lt_succ _) h.1) g e)
  · intro v
    cases v with
    | inl u => exact extend u _
    | inr u => rw [Nat.mul_comm]; exact extend u _

theorem least (n k : Nat) :
    (∃ p, 1 < p ∧ p ∣ n ∧ ∀ d : Nat, 1 < d → d ∣ n → p ≤ d) ∨
    ∀ d : Nat, 1 < d → d ∣ n → k < d := by
  induction k with
  | zero => exact Or.inr fun _ l _ => Nat.lt_trans (Nat.zero_lt_succ _) l
  | succ k ih =>
    cases ih with
    | inl h => exact Or.inl h
    | inr h =>
      cases Nat.lt_or_ge 1 (k+1) with
      | inr low => exact Or.inr fun d l _ => Nat.lt_of_le_of_lt low l
      | inl high =>
        cases divides n (k+1) (Nat.zero_lt_succ k) with
        | inl u => exact Or.inl ⟨k+1,high,u,h⟩
        | inr v =>
          refine Or.inr fun d l u => ?_
          cases Nat.eq_or_lt_of_le (h d l u) with
          | inl e => exact False.elim (v (by change Nat.succ k ∣ n; rw [e]; exact u))
          | inr lt => exact lt

theorem factor {n : Nat} (h : 1 < n) : ∃ p, Prime p ∧ p ∣ n := by
  cases least n n with
  | inr bad => exact False.elim (Nat.lt_irrefl _ (bad n h (self n)))
  | inl ok =>
    obtain ⟨p,hp,pn,m⟩ := ok
    refine ⟨p,⟨hp,fun d dp => ?_⟩,pn⟩
    have pos := Nat.lt_trans (Nat.zero_lt_succ _) hp
    cases Nat.eq_or_lt_of_le (positive dp pos) with
    | inl e => exact Or.inl e.symm
    | inr e => exact Or.inr (Nat.le_antisymm (bound dp pos) (m d e (chain dp pn)))

theorem criterion {a n : Nat} (hn : 0 < n) :
    Nat.Coprime a n ↔ ∀ p : Nat, Prime p → p ∣ n → ¬p ∣ a := by
  constructor
  · exact fun h p hp pn pa => Nat.ne_of_gt hp.1 (units.mp h p pa pn)
  · intro h
    refine units.mpr (fun d da dn => ?_)
    cases Nat.eq_or_lt_of_le (positive dn hn) with
    | inl e => exact e.symm
    | inr lt =>
      obtain ⟨p,hp,pd⟩ := factor lt
      exact False.elim (h p hp (chain pd dn) (chain pd da))

end Divisor

namespace Divisor
open Arithmetic

theorem together {p d t : Nat} (hp : Prime p) (hd : ¬p ∣ d) :
    p*d ∣ t ↔ p ∣ t ∧ d ∣ t := by
  constructor
  · intro h
    exact ⟨chain (Nat.dvd_mul_right _ _) h,chain (Nat.dvd_mul_left _ _) h⟩
  · rintro ⟨h,k,rfl⟩
    cases (prime_product hp).mp h with
    | inl bad => exact False.elim (hd bad)
    | inr ok =>
      obtain ⟨r,rfl⟩ := ok
      exact ⟨r,by rw [← times, Nat.mul_comm d]⟩

noncomputable def value : List Nat → Nat
  | [] => 1
  | p :: ps => p * value ps

def Fresh : List Nat → Prop
  | [] => True
  | p :: ps => Prime p ∧ ¬p ∣ value ps ∧ Fresh ps

/-- The order d is a product of distinct primes. It divides n and
    includes every prime dividing n. -/
structure Radical (n : Nat) (ps : List Nat) : Prop where
  positive : 0 < n
  fresh : Fresh ps
  part : value ps ∣ n
  cover : ∀ p : Nat, Prime p → p ∣ n → p ∣ value ps

theorem prime_match {p q : Nat} (hp : Prime p) (hq : Prime q) (e : p ∣ q) : p = q := by
  cases hq.2 p e with
  | inl bad => exact False.elim (Nat.ne_of_gt hp.1 bad)
  | inr ok => exact ok

theorem include_prime {n p : Nat} {ps : List Nat} (h : Radical n ps) (hp : Prime p) :
    ∃ qs, Radical (p*n) qs := by
  have pos := Nat.lt_trans (Nat.zero_lt_succ _) hp.1
  have large := Nat.mul_pos pos h.positive
  have old := chain h.part (Nat.dvd_mul_left n p)
  cases divides (value ps) p pos with
  | inl used =>
    refine ⟨ps,large,h.fresh,old,fun q hq qn => ?_⟩
    cases (prime_product hq).mp qn with
    | inl e => exact chain e used
    | inr e => exact h.cover _ hq e
  | inr new =>
    refine ⟨p::ps,large,⟨hp,new,h.fresh⟩,
      (together hp new).mpr ⟨Nat.dvd_mul_right _ _,old⟩,fun q hq qn => ?_⟩
    apply (prime_product hq).mpr
    cases (prime_product hq).mp qn with
    | inl e => exact Or.inl e
    | inr e => exact Or.inr (h.cover _ hq e)

theorem exists_radical (n : Nat) (hn : 0 < n) : ∃ ps, Radical n ps := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases Nat.eq_or_lt_of_le hn with
    | inl e =>
      have u : n = 1 := e.symm
      rw [u]
      exact ⟨[], Nat.zero_lt_succ _, True.intro, self 1, fun _ _ h => h⟩
    | inr high =>
      obtain ⟨p,hp,k,rfl⟩ := factor high
      have pos := positive (Nat.dvd_mul_left k p) hn
      have low := Nat.mul_lt_mul_of_pos_right hp.1 pos
      rw [Nat.one_mul] at low
      obtain ⟨ps,h⟩ := ih k low pos
      exact include_prime h hp

theorem factors {ps : List Nat} {p : Nat} (h : Fresh ps) (hp : Prime p) :
    p ∣ value ps ↔ p ∈ ps := by
  induction ps with
  | nil =>
    exact ⟨fun d => False.elim (Nat.ne_of_gt hp.1 (one d)), fun e => by contradiction⟩
  | cons q qs ih =>
    constructor
    · intro d
      cases (prime_product hp).mp d with
      | inl eq => rw [prime_match hp h.1 eq]; exact .head _
      | inr rest => exact .tail _ ((ih h.2.2).mp rest)
    · intro mem
      apply (prime_product hp).mpr
      cases mem with
      | head => exact Or.inl (self _)
      | tail _ e => exact Or.inr ((ih h.2.2).mpr e)

theorem support {ps : List Nat} {n p : Nat} (h : Radical n ps) (hp : Prime p) :
    p ∈ ps ↔ p ∣ n :=
  ⟨fun e => chain ((factors h.fresh hp).mpr e) h.part,
   fun e => (factors h.fresh hp).mp (h.cover _ hp e)⟩

theorem transfer {ps : List Nat} {n : Nat} (h : Radical n ps) (a : Nat) :
    Nat.Coprime a n ↔ Nat.Coprime a (value ps) := by
  apply Iff.trans (criterion h.positive)
  apply Iff.trans _ (criterion (positive h.part h.positive)).symm
  exact ⟨fun f p hp e => f p hp (chain e h.part), fun f p hp e => f p hp (h.cover _ hp e)⟩

end Divisor

namespace Cyclic
open Divisor Arithmetic

/-- Natural powers in multiplicative notation. -/
structure Cycle (G : Type) [Mul G] [One G] where
  atPower : Nat → G
  start : atPower 0 = 1
  add : ∀ i j, atPower (i+j) = atPower i * atPower j

variable {G : Type} [Mul G] [One G]

def Exact (c : Cycle G) (n : Nat) : Prop :=
  ∀ t, c.atPower t = 1 ↔ n ∣ t

noncomputable def stride (c : Cycle G) (a : Nat) : Cycle G where
  atPower := fun t => c.atPower (a*t)
  start := c.start
  add := by intro i j; rw [Nat.mul_add, c.add]

/-- Every common divisor greater than one shortens the return time. -/
theorem shorter {a n f : Nat} (hn : 0 < n) (hf : 1 < f) (fn : f ∣ n) (fa : f ∣ a) :
    ∃ t, 0 < t ∧ t < n ∧ n ∣ a*t := by
  obtain ⟨t,rfl⟩ := fn
  obtain ⟨b,rfl⟩ := fa
  have pos := positive (Nat.dvd_mul_left t f) hn
  have strict := Nat.mul_lt_mul_of_pos_right hf pos
  rw [Nat.one_mul] at strict
  refine ⟨t,pos,strict,b,?_⟩
  rw [times,times,Nat.mul_comm b]

theorem primitive {c : Cycle G} {n : Nat} (hn : 0 < n) (h : Exact c n) (a : Nat) :
    Exact (stride c a) n ↔ Nat.Coprime a n := by
  constructor
  · intro order
    apply (criterion hn).mpr
    intro p hp dp da
    obtain ⟨t,pos,low,d⟩ := shorter hn hp.1 dp da
    exact Nat.not_le_of_lt low (bound ((order t).mp ((h _).mpr d)) pos)
  · intro unit t
    apply Iff.trans (h (a*t))
    exact ⟨euclid hn unit, fun d => by rw [Nat.mul_comm]; exact extend d a⟩

theorem repeated (c : Cycle G) {a b : Nat} (e : c.atPower a = c.atPower b) (t : Nat) :
    c.atPower (a*t) = c.atPower (b*t) := by
  induction t with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,Nat.mul_succ,c.add,c.add,e,ih]

theorem multiple (c : Cycle G) {a : Nat} (e : c.atPower a = 1) (t : Nat) :
    c.atPower (a*t) = 1 := by
  have f := repeated c (e.trans c.start.symm) t
  rw [Nat.zero_mul,c.start] at f
  exact f

theorem reduce {c : Cycle G} {n : Nat} (hn : 0 < n) (h : Exact c n) (i : Nat) :
    c.atPower i = c.atPower (i%n) := by
  have e := (h _).mpr (Nat.dvd_mul_right n (i/n))
  have g : c.atPower (n*(i/n)+i%n) = c.atPower (0+i%n) := by
    rw [c.add,c.add,e,c.start]
  rw [splitNat i hn, Nat.zero_add] at g
  exact g

theorem collide {c : Cycle G} {n : Nat} (hn : 0 < n) (h : Exact c n) (i j : Nat) :
    c.atPower i = c.atPower j ↔ i%n = j%n := by
  constructor
  · intro e
    have low {x y : Nat} (l : x ≤ y) (f : c.atPower x = c.atPower y) : x%n = y%n := by
      obtain ⟨k,rfl⟩ := Nat.le.dest l
      have g : c.atPower (x*n) = 1 := (h _).mpr (Nat.dvd_mul_left _ _)
      have m : c.atPower (x*n+k) = c.atPower (x*n) := by
        obtain ⟨r,hr⟩ := Nat.le.dest hn
        have z : x*n = x*r+x := by
          have u : n = r+1 := hr.symm.trans (Nat.add_comm _ _)
          rw [u,Nat.mul_succ]
        rw [z,Nat.add_assoc,c.add,← f,c.add (x*r) x]
      have mk : n ∣ k := remove ((h _).mp g) ((h _).mp (m.trans g))
      obtain ⟨t,rfl⟩ := mk
      rw [Nat.add_comm x, unroll _ _ hn]
    cases Nat.le_total i j with
    | inl l => exact low l e
    | inr l => exact (low l e.symm).symm
  · intro e
    exact (reduce hn h i).trans ((congrArg c.atPower e).trans (reduce hn h j).symm)

def Generates (c : Cycle G) (a : Nat) : Prop :=
  ∀ j, ∃ t, c.atPower (a*t) = c.atPower j

theorem generators {c : Cycle G} {n : Nat} (hn : 0 < n) (h : Exact c n) (a : Nat) :
    Generates c a ↔ Nat.Coprime a n := by
  constructor
  · intro gen
    obtain ⟨u,e⟩ := gen 1
    have f := (collide hn h _ _).mp e
    cases Nat.eq_or_lt_of_le hn with
    | inl eq =>
      apply units.mpr
      exact fun _ _ dn => one (by rw [← show 1 = n from eq] at dn; exact dn)
    | inr big =>
      have u1 : 1 < n := big
      rw [small u1] at f
      have r := splitNat (a*u) hn
      rw [f] at r
      exact certified r.symm
  · intro unit j
    obtain ⟨u,_,e⟩ := inverse hn unit
    refine ⟨u*j, (collide hn h _ _).mpr ?_⟩
    have p := scale hn j e
    rw [times,Nat.one_mul] at p
    exact p
end Cyclic

namespace Cyclic
open Divisor

/-- Only the character values need commute. -/
class Values (F : Type) [Mul F] [One F] : Prop where
  assoc : ∀ a b c : F, a*b*c = a*(b*c)
  swap : ∀ a b : F, a*b = b*a
  unit : ∀ a : F, a*1 = a

variable {F : Type} [Mul F] [One F] [Values F]
variable {C : Type} [Mul C] [One C]

structure Character (C F : Type) [Mul C] [One C] [Mul F] [One F] where
  eval : C → F
  trivial : eval 1 = 1
  map : ∀ a b, eval (a*b) = eval a * eval b

omit [Values F] in
noncomputable def along (z : Cycle C) (f : Character C F) : Cycle F where
  atPower i := f.eval (z.atPower i)
  start := by rw [z.start, f.trivial]
  add := by intro i j; rw [z.add, f.map]

/-- A nontrivial character factoring through the prime-degree quotient
    already has exact order p on the chosen generator. -/
theorem prime_order {c : Cycle C} {p : Nat} (hp : Prime p)
    (period : c.atPower p = 1) (nontrivial : c.atPower 1 ≠ 1) : Exact c p := by
  intro t
  constructor
  · intro h
    cases alternative (a := t) hp with
    | inl yes => exact yes
    | inr cop =>
      obtain ⟨u,v,_,_,e⟩ := witnesses hp.1 cop
      have g := multiple c h u
      rw [e,c.add, multiple c period v, ← c.start, ← c.add, c.start] at g
      exact False.elim (nontrivial g)
  · rintro ⟨k,rfl⟩
    exact multiple c period k

open Values

theorem interchange (a b c d : F) : (a*b)*(c*d) = (a*c)*(b*d) := by
  rw [assoc, ← assoc b, swap b c, assoc c, assoc]

noncomputable def multiply (x y : Character C F) : Character C F where
  eval a := x.eval a * y.eval a
  trivial := by rw [x.trivial, y.trivial,unit]
  map := by intro a b; rw [x.map,y.map,interchange]

noncomputable def product (f : Nat → Character C F) : List Nat → Character C F
  | [] => ⟨fun _ => 1, rfl, fun _ _ => (unit _).symm⟩
  | p :: ps => multiply (f p) (product f ps)

/-- Raising the product to the old order isolates the new prime.
    This argument needs no independence hypothesis on the characters. -/
theorem adjoin {p d : Nat} (hp : Prime p) (new : ¬p ∣ d)
    {z : Cycle C} {x y : Character C F}
    (hx : Exact (along z x) p) (hy : Exact (along z y) d) :
    Exact (along z (multiply x y)) (p*d) := by
  intro t
  apply Iff.trans _ (together hp new).symm
  constructor
  · intro first
    have e := multiple _ first d
    change (along z x).atPower (t*d) * (along z y).atPower (t*d) = 1 at e
    rw [(hy _).mpr (Nat.dvd_mul_left d t), unit] at e
    have pt : p ∣ t := by
      cases (prime_product hp).mp ((hx _).mp e) with
      | inl ok => exact ok
      | inr bad => exact False.elim (new bad)
    change (along z x).atPower t * (along z y).atPower t = 1 at first
    rw [(hx _).mpr pt, swap, unit] at first
    exact ⟨pt,(hy t).mp first⟩
  · rintro ⟨pt,dt⟩
    change (along z x).atPower t * (along z y).atPower t = 1
    rw [(hx t).mpr pt, (hy t).mpr dt, unit]

omit [Values F] in
def Quotients (z : Cycle C) (f : Nat → Character C F) (ps : List Nat) : Prop :=
  ∀ p, p ∈ ps → (f p).eval (z.atPower p) = 1 ∧ (f p).eval (z.atPower 1) ≠ 1

theorem product_order {ps : List Nat} (h : Fresh ps) {z : Cycle C}
    {f : Nat → Character C F} (localData : Quotients z f ps) :
    Exact (along z (product f ps)) (value ps) := by
  induction ps with
  | nil => exact fun t => ⟨fun _ => ⟨t,(Nat.one_mul _).symm⟩, fun _ => rfl⟩
  | cons p ps ih =>
    have facts := localData p (.head _)
    exact adjoin h.1 h.2.1 (prime_order h.1 facts.1 facts.2)
      (ih h.2.2 (fun q e => localData q (.tail _ e)))

theorem frobenius {n : Nat} {ps : List Nat} (h : Radical n ps)
    {z : Cycle C} {f : Nat → Character C F} (q : Quotients z f ps) (a : Nat) :
    Exact (stride (along z (product f ps)) a) (value ps) ↔ Nat.Coprime a n :=
  (primitive (positive h.part h.positive) (product_order h.fresh q) a).trans (transfer h a).symm

theorem detects {n : Nat} {ps : List Nat} (h : Radical n ps)
    {z : Cycle C} (hz : Exact z n) {f : Nat → Character C F} (q : Quotients z f ps)
    (a : Nat) : Exact (stride (along z (product f ps)) a) (value ps) ↔ Generates z a :=
  (frobenius h q a).trans (generators h.positive hz a).symm

end Cyclic

namespace Divisor
open Arithmetic

theorem maximal {ps : List Nat} (h : Fresh ps) {t : Nat}
    (all : ∀ p : Nat, Prime p → p ∣ value ps → p ∣ t) : value ps ∣ t := by
  induction ps with
  | nil => exact ⟨t,(Nat.one_mul _).symm⟩
  | cons p ps ih =>
    refine (together h.1 h.2.1).mpr ⟨all p h.1 (Nat.dvd_mul_right _ _),
      ih h.2.2 (fun q hp hq => all q hp ?_)⟩
    exact chain hq (Nat.dvd_mul_left _ _)

theorem unique {ps qs : List Nat} {n : Nat} (h : Radical n ps) (g : Radical n qs) :
    value ps = value qs :=
  Nat.le_antisymm
    (bound (maximal h.fresh (fun p hp d => g.cover p hp (chain d h.part))) (positive g.part g.positive))
    (bound (maximal g.fresh (fun p hp d => h.cover p hp (chain d g.part))) (positive h.part h.positive))

end Divisor

namespace Mask
open Divisor Arithmetic Cyclic

noncomputable def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

noncomputable def unit (n a : Nat) : Nat := if Nat.gcd a n = 1 then 1 else 0
noncomputable def phi (n : Nat) := total (unit n) n

theorem unit_yes {n a : Nat} (h : Nat.Coprime a n) : unit n a = 1 :=
  ite_eq_left h

theorem unit_no {n a : Nat} (h : ¬Nat.Coprime a n) : unit n a = 0 :=
  ite_eq_right h

theorem identical {a b d n : Nat} (e : Nat.Coprime a d ↔ Nat.Coprime b n) :
    unit d a = unit n b := by
  cases Nat.decEq (Nat.gcd a d) 1 with
  | isTrue yes => exact (unit_yes yes).trans (unit_yes (e.mp yes)).symm
  | isFalse no => exact (unit_no no).trans (unit_no (fun p => no (e.mpr p))).symm

theorem period (q d a : Nat) : unit d (d*q+a) = unit d a := by
  apply identical
  constructor
  · intro h
    exact units.mpr (fun k ka kd => units.mp h k (join (extend kd q) ka) kd)
  · intro h
    exact units.mpr (fun k ka kd => units.mp h k (remove (extend kd q) ka) kd)

theorem ext {f g : Nat → Nat} (e : ∀ a, f a = g a) : ∀ n, total f n = total g n
  | 0 => rfl
  | n+1 => by rw [total, total, e, ext e n]

theorem constant (c : Nat) : ∀ n, total (fun _ => c) n = n*c
  | 0 => (Nat.zero_mul _).symm
  | n+1 => by rw [total, constant c n, Nat.succ_mul]

theorem window (q d : Nat) : ∀ n,
    total (unit d) (d*q+n) = total (unit d) (d*q) + total (unit d) n
  | 0 => rfl
  | n+1 => by rw [← Nat.add_assoc, total, window q d n, period, Nat.add_assoc]; rfl

theorem blocks (d : Nat) : ∀ k, total (unit d) (d*k) = k*phi d
  | 0 => (Nat.zero_mul _).symm
  | k+1 => by rw [Nat.mul_succ, window, blocks d k, Nat.succ_mul]; rfl

theorem lift_count {n : Nat} {ps : List Nat} (h : Radical n ps) :
    total (unit (value ps)) n = phi n :=
  ext (fun a => identical (transfer h a).symm) n

theorem mass {n : Nat} {ps : List Nat} (h : Radical n ps) :
    n*phi (value ps) = value ps*phi n := by
  obtain ⟨q,e⟩ := h.part
  rw [← lift_count h,e,blocks,times]

theorem scaled_count {n : Nat} {ps : List Nat} (h : Radical n ps) :
    n*phi (value ps) / value ps = phi n := by
  have pos := positive h.part h.positive
  exact (parts (phi n) pos (mass h).symm).1

theorem indicator {G : Type} [Mul G] [One G] {c : Cycle G} {d : Nat}
    (hd : 0 < d) (order : Exact c d) (j : Nat) :
    unit d j = 1 ↔ Exact (stride c j) d := by
  apply Iff.trans _ (primitive hd order j).symm
  constructor
  · intro u
    cases Nat.decEq (Nat.gcd j d) 1 with
    | isTrue yes => exact yes
    | isFalse no => rw [unit_no no] at u; contradiction
  · exact unit_yes

end Mask

namespace Mask
open Divisor Arithmetic Cyclic
variable {F H : Type} [Mul F] [One F] [Mul H] [One H]

/-- At the global end only membership in the image is queried.
    A table can be any exact decision procedure for those d classes. -/
def Reached (c : Cycle F) (f : Character H F) (a : Nat) :=
  ∃ x, f.eval x = c.atPower a

def Full (c : Cycle F) (f : Character H F) := ∀ j, Reached c f j

structure Image (c : Cycle F) (f : Character H F) where
  inside : ∀ x, ∃ a, f.eval x = c.atPower a
  hit : Nat → Bool
  precise : ∀ i, hit i = true ↔ Reached c f i

variable {c : Cycle F} {f : Character H F} {d : Nat}

theorem indexed (hd : 0 < d) (order : Exact c d) (image : Image c f) (x : H) :
    ∃ a, a < d ∧ image.hit a = true ∧ f.eval x = c.atPower a ∧
      ∀ b, b < d → f.eval x = c.atPower b → a = b := by
  obtain ⟨i,e⟩ := image.inside x
  have t := e.trans (reduce hd order i)
  have bound := Nat.mod_lt i hd
  refine ⟨_,bound,(image.precise _).mpr ⟨x,t⟩,t,fun b hb u => ?_⟩
  have g := (collide hd order _ _).mp (t.symm.trans u)
  rw [small bound,small hb] at g
  exact g

theorem reached_power {a : Nat} (e : Reached c f a) : ∀ k, Reached c f (a*k)
  | 0 => ⟨1, f.trivial.trans c.start.symm⟩
  | k+1 => by
    obtain ⟨x,hx⟩ := reached_power e k
    obtain ⟨y,hy⟩ := e
    exact ⟨x*y,by rw [Nat.mul_succ,c.add,f.map,hx,hy]⟩

theorem full_of_one (e : Reached c f 1) : Full c f := by
  intro j
  have h := reached_power e j
  rw [Nat.one_mul] at h
  exact h

theorem full_of_primitive (hd : 0 < d) (order : Exact c d) {i : Nat}
    (seen : Reached c f i) (e : Exact (stride c i) d) : Full c f := by
  have gen := (generators hd order i).mpr ((primitive hd order i).mp e)
  intro j
  obtain ⟨k,eq⟩ := gen j
  obtain ⟨x,hx⟩ := reached_power seen k
  exact ⟨x,hx.trans eq⟩

noncomputable def index (image : Image c f) (a : Nat) :=
  if image.hit a then 1 else 0
noncomputable def count (image : Image c f) (d : Nat) := total (index image) d
noncomputable def votes (image : Image c f) (d : Nat) :=
  total (fun a => index image a * unit d a) d

theorem present (image : Image c f) {i : Nat} (h : Reached c f i) :
    index image i = 1 := ite_eq_left ((image.precise i).mpr h)

theorem occupied (image : Image c f) (hd : 0 < d) : 0 < count image d := by
  have seen : index image 0 = 1 := present image ⟨1,f.trivial.trans c.start.symm⟩
  unfold count
  induction d with
  | zero => contradiction
  | succ k ih =>
    cases k with
    | zero => rw [total,seen]; exact Nat.zero_lt_succ _
    | succ k => rw [total]; exact Nat.lt_of_lt_of_le (ih (Nat.zero_lt_succ _)) (Nat.le_add_right _ _)

theorem proper (hd : 0 < d) (order : Exact c d) (image : Image c f)
    (miss : ¬Full c f) : votes image d = 0 := by
  have e (i : Nat) : index image i * unit d i = 0 := by
    cases t : image.hit i with
    | false =>
      have u : index image i = 0 := ite_eq_right (by rw [t]; intro h; contradiction)
      rw [u,Nat.zero_mul]
    | true =>
      have no : ¬Nat.Coprime i d := fun yes =>
        miss (full_of_primitive hd order ((image.precise _).mp t) ((primitive hd order i).mpr yes))
      rw [unit_no no,Nat.mul_zero]
  exact (ext e d).trans (constant 0 d)

theorem uniform (image : Image c f) (all : Full c f) (d : Nat) :
    count image d = d ∧ votes image d = phi d := by
  have hit (a : Nat) := present image (all a)
  exact ⟨(ext hit d).trans ((constant 1 d).trans (Nat.mul_one _)),
    ext (fun a => by rw [hit,Nat.one_mul]) d⟩

/-- Equality of averages is expressed by cross multiplication.
    Membership of the first power suffices to decide the two cases. -/
theorem average {n : Nat} {ps : List Nat} (h : Radical n ps)
    (order : Exact c (value ps)) (image : Image c f) :
    0 < count image (value ps) ∧
    n * votes image (value ps) =
      count image (value ps) * (if image.hit 1 then phi n else 0) := by
  have pos := positive h.part h.positive
  refine ⟨occupied image pos, ?_⟩
  cases t : image.hit 1 with
  | true =>
    have u := uniform image (full_of_one ((image.precise _).mp t)) (value ps)
    rw [u.1,u.2]
    exact mass h
  | false =>
    have miss : ¬Full c f := fun all => Bool.noConfusion (t.symm.trans ((image.precise _).mpr (all 1)))
    rw [proper pos order image miss, Nat.mul_zero]
    rfl

end Mask

namespace Mask

theorem agree {f g : Nat → Nat} (n : Nat) (e : ∀ i, i < n → f i = g i) :
    total f n = total g n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [total,total,e _ (Nat.lt_succ_self k),ih (fun i l => e i (Nat.lt_succ_of_lt l))]

theorem vanish {f : Nat → Nat} {n : Nat} (e : ∀ i, i < n → f i = 0) : total f n = 0 :=
  (agree n e).trans (constant 0 n)

theorem one {f : Nat → Nat} {n i : Nat} (l : i < n) (pos : f i = 1)
    (miss : ∀ j, j < n → j ≠ i → f j = 0) : total f n = 1 := by
  induction n with
  | zero => contradiction
  | succ k ih =>
    rw [total]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with
    | inl e =>
      rw [← e,pos,vanish, Nat.zero_add]
      intro j hj
      have s := Nat.lt_succ_of_lt hj
      rw [e] at s
      exact miss j s (Nat.ne_of_lt hj)
    | inr s =>
      rw [miss k (Nat.lt_succ_self _) (Nat.ne_of_gt s),
        ih s (fun j t => miss _ (Nat.lt_succ_of_lt t))]

theorem add (f g : Nat → Nat) : ∀ n,
    total (fun i => f i + g i) n = total f n + total g n
  | 0 => rfl
  | n+1 => by
    rw [total,add f g n,total, total,Nat.add_assoc,← Nat.add_assoc (total g n),
      Nat.add_comm (total g n) (f n),Nat.add_assoc, Nat.add_assoc]

theorem transpose (f : Nat → Nat → Nat) (n m : Nat) :
    total (fun i => total (f i) m) n = total (fun j => total (fun i => f i j) n) m := by
  induction n with
  | zero => exact (constant 0 m).symm
  | succ k ih => rw [total, ih, ← add]; rfl

noncomputable def bit (b : Bool) : Nat := if b then 1 else 0

theorem absent {b : Bool} (h : ¬b = true) : bit b = 0 := ite_eq_right h

theorem unique_hit {f : Nat → Bool} {n i : Nat} (l : i < n) (e : f i = true)
    (uniq : ∀ j, j < n → f j = true → j = i) : total (fun j => bit (f j)) n = 1 :=
  one l (by rw [e]; rfl) (fun j hj ne => absent (fun ok => ne (uniq j hj ok)))

noncomputable def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => if f n then every f n else false

theorem all {f : Nat → Bool} {n : Nat} : every f n = true ↔ ∀ i, i < n → f i = true := by
  induction n with
  | zero => exact ⟨fun _ _ h => False.elim (Nat.not_lt_zero _ h), fun _ => rfl⟩
  | succ k ih =>
    rw [every]
    constructor
    · intro ok i hi
      split at ok
      · cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
        | inl e => rw [e]; assumption
        | inr s => exact ih.mp ok i s
      · contradiction
    · intro h
      rw [ite_eq_left (h _ (Nat.lt_succ_self k))]
      exact ih.mpr (fun i l => h _ (Nat.lt_succ_of_lt l))

end Mask

namespace Subgroups
open Mask
variable {H : Type} [Mul H] [One H] {inv : H → H}

/-- Extensional subgroup membership, without identifying predicates
    by equality of functions. -/
structure Closed (inv : H → H) (S : H → Prop) : Prop where
  identity : S 1
  product : ∀ a b, S a → S b → S (a*b)
  inverse : ∀ a, S a → S (inv a)

def span (inv : H → H) (x y : H) : Prop :=
  ∀ S, Closed inv S → S x → S y

theorem generated (x : H) : Closed inv (span inv x) :=
  ⟨fun _ h _ => h.identity,
   fun a b ha hb S h t => h.product a b (ha S h t) (hb S h t),
   fun a ha S h t => h.inverse a (ha S h t)⟩

structure Roster (H : Type) where
  size : Nat
  row : Nat → H
  covers : ∀ x, ∃ i, i < size ∧ row i = x
  distinct : ∀ i j, i < size → j < size → row i = row j → i = j

structure Catalogue (inv : H → H) where
  size : Nat
  has : Nat → H → Bool
  closed : ∀ j, j < size → Closed inv (fun y => has j y = true)
  covers : ∀ S, Closed inv S → ∃ j, j < size ∧ ∀ y, has j y = true ↔ S y
  distinct : ∀ i j, i < size → j < size →
    (∀ y, has i y = true ↔ has j y = true) → i = j

variable (u : Roster H) (b : Catalogue inv)

noncomputable def subset (u : Roster H) (b : Catalogue inv) (j i : Nat) :=
  every (fun k => if b.has j (u.row k) then b.has i (u.row k) else true) u.size

theorem condition {x y : Bool} : (if x then y else true) = true ↔ (x = true → y = true) := by
  cases x with
  | false => exact ⟨fun _ h => by contradiction,fun _ => rfl⟩
  | true => exact ⟨fun e _ => e,fun f => f rfl⟩

theorem contains (i j : Nat) :
    subset u b j i = true ↔ ∀ y, b.has j y = true → b.has i y = true := by
  constructor
  · intro s y
    obtain ⟨k,l,eq⟩ := u.covers y
    rw [← eq]
    exact condition.mp (all.mp s k l)
  · intro h
    exact all.mpr (fun k _ => condition.mpr (h _))

/-- The entry is one precisely for the least subgroup containing x. -/
noncomputable def test (u : Roster H) (b : Catalogue inv) (x : H) (j : Nat) :=
  if b.has j x then
    every (fun i => if b.has i x then subset u b j i else true) b.size
  else false

theorem specification (x : H) {j : Nat} (l : j < b.size) :
    test u b x j = true ↔ ∀ y, b.has j y = true ↔ span inv x y := by
  unfold test
  constructor
  · intro ok
    split at ok
    · rename_i member
      intro y
      constructor
      · intro jy S closed sx
        obtain ⟨i,hi,e⟩ := b.covers S closed
        have sub := condition.mp (all.mp ok i hi) ((e _).mpr sx)
        exact (e y).mp ((contains u b i j).mp sub y jy)
      · exact fun g => g _ (b.closed j l) member
    · contradiction
  · intro e
    have root : span inv x x := fun _ _ h => h
    rw [ite_eq_left ((e x).mpr root)]
    refine all.mpr fun i hi => condition.mpr fun h => (contains u b i j).mpr ?_
    exact fun y hy => (e y).mp hy _ (b.closed i hi) h

theorem once (x : H) : total (fun j => bit (test u b x j)) b.size = 1 := by
  obtain ⟨j,l,e⟩ := b.covers _ (generated x)
  refine unique_hit l ((specification u b x l).mpr e) (fun i hi t => b.distinct i j hi l ?_)
  exact fun y => ((specification u b x hi).mp t y).trans (e y).symm

noncomputable def generators (u : Roster H) (b : Catalogue inv) (j : Nat) :=
  total (fun i => bit (test u b (u.row i) j)) u.size

/-- All subgroups are counted. A noncyclic subgroup has no generators. -/
theorem partition : total (generators u b) b.size = u.size := by
  have t := transpose (fun k j => bit (test u b (u.row k) j)) u.size b.size
  exact t.symm.trans ((ext (fun k => once u b (u.row k)) _).trans
    ((constant 1 _).trans (Nat.mul_one _)))

end Subgroups

namespace Subgroups
open Mask Cyclic Arithmetic
variable {H : Type} [Mul H] [One H] {inv : H → H}
variable (u : Roster H) (b : Catalogue inv)
variable {n j : Nat} {c : Cycle H}

def RangeOf (c : Cycle H) (x : H) := ∃ i, c.atPower i = x

theorem powers {S : H → Prop} (h : Closed inv S) (a : Nat) (hx : S (c.atPower a)) :
    ∀ k, S (c.atPower (a*k))
  | 0 => by rw [Nat.mul_zero, c.start]; exact h.identity
  | k+1 => by rw [Nat.mul_succ,c.add]; exact h.product _ _ (powers h a hx k) hx

theorem subcycle (right : ∀ x y, x*y = 1 → inv x = y)
    (hn : 0 < n) (order : Exact c n) (a : Nat) : Closed inv (RangeOf (stride c a)) := by
  refine ⟨⟨0,(stride c a).start⟩, ?_, ?_⟩
  · rintro _ _ ⟨k,rfl⟩ ⟨r,rfl⟩
    exact ⟨_,(stride c a).add k r⟩
  · rintro _ ⟨k,rfl⟩
    have le := Nat.mul_le_mul_left k hn
    rw [Nat.mul_one] at le
    obtain ⟨t,e⟩ := Nat.le.dest le
    refine ⟨t,(right _ _ ?_).symm⟩
    rw [← (stride c a).add,e]
    change c.atPower (a*(k*n)) = 1
    rw [← times]
    exact (order _).mpr (Nat.dvd_mul_left _ _)

def Enumerates (b : Catalogue inv) (j : Nat) (c : Cycle H) :=
  ∀ x, b.has j x = true ↔ RangeOf c x

theorem spans (right : ∀ x y, x*y = 1 → inv x = y) (hn : 0 < n)
    (order : Exact c n) (l : j < b.size) (r : Enumerates b j c) (a : Nat) :
    test u b (c.atPower a) j = true ↔ Nat.Coprime a n := by
  apply Iff.trans (specification u b _ l)
  apply Iff.trans _ (Cyclic.generators hn order a)
  constructor
  · intro equality t
    have s := (equality _).mp ((r _).mpr ⟨t,rfl⟩)
    have h : RangeOf (stride c a) (c.atPower a) := ⟨1,by change c.atPower (a*1) = _; rw [Nat.mul_one]⟩
    exact s _ (subcycle right hn order a) h
  · intro g x
    constructor
    · intro mem S sub hs
      obtain ⟨k,rfl⟩ := (r x).mp mem
      obtain ⟨t,eq⟩ := g k
      rw [← eq]
      exact powers sub a hs t
    · exact fun s => s _ (b.closed j l) ((r _).mpr ⟨a,rfl⟩)

/-- A character need only be defined on the indicated subgroup.
    It need not extend to an ambient character. -/
structure Piece (inv : H → H) where
  has : H → Prop
  closed : Closed inv has

structure Member (p : Piece inv) where
  val : H
  mem : p.has val

noncomputable instance (p : Piece inv) : One (Member p) :=
  ⟨⟨1,p.closed.identity⟩⟩

noncomputable instance (p : Piece inv) : Mul (Member p) :=
  ⟨fun x y => ⟨x.val*y.val,p.closed.product _ _ x.mem y.mem⟩⟩

theorem member_eq {p : Piece inv} {x y : Member p} (e : x.val = y.val) : x = y := by
  cases x
  cases y
  cases e
  rfl

noncomputable def piece (b : Catalogue inv) {j : Nat} (l : j < b.size) : Piece inv :=
  ⟨fun y => b.has j y = true, b.closed _ l⟩

noncomputable def restrict (l : j < b.size) (r : Enumerates b j c) :
    Cycle (Member (piece b l)) where
  atPower i := ⟨c.atPower i, (r _).mpr ⟨i,rfl⟩⟩
  start := member_eq c.start
  add i k := member_eq (c.add i k)

theorem local_order (hz : Exact c n) (l : j < b.size) (r : Enumerates b j c) :
    Exact (restrict b l r) n := by
  intro t
  exact ⟨fun e => (hz t).mp (congrArg Member.val e), fun h => member_eq ((hz t).mpr h)⟩

theorem indicator {F : Type} [Mul F] [One F] [Values F] {ps : List Nat}
    (right : ∀ x y, x*y = 1 → inv x = y) (h : Divisor.Radical n ps)
    (order : Exact c n) (l : j < b.size) (r : Enumerates b j c)
    {f : Nat → Character (Member (piece b l)) F} (q : Quotients (restrict b l r) f ps) (a : Nat) :
    test u b (c.atPower a) j = true ↔
      Exact (stride (along (restrict b l r) (product f ps)) a) (Divisor.value ps) := by
  have hz := local_order b order l r
  exact (spans u b right h.positive order l r a).trans
    ((Cyclic.generators h.positive hz a).symm.trans (detects h hz q a).symm)

end Subgroups

namespace Subgroups
open Mask Cyclic
variable {H : Type} [Mul H] [One H] {inv : H → H}
variable (u : Roster H) (b : Catalogue inv)
variable {n j : Nat} {c : Cycle H}

theorem unique_index (hn : 0 < n) (order : Exact c n)
    {i k : Nat} (hi : i < n) (hk : k < n) (e : c.atPower i = c.atPower k) : i = k := by
  have g := (collide hn order i k).mp e
  rw [Arithmetic.small hi,Arithmetic.small hk] at g
  exact g

variable [DecidableEq H]

noncomputable def cross (u : Roster H) (c : Cycle H) (t : H → Bool) (i a : Nat) :=
  if u.row i = c.atPower a then bit (t (u.row i)) else 0

theorem row_sum (hn : 0 < n) (order : Exact c n) (t : H → Bool)
    (support : ∀ x, t x = true → RangeOf c x) (i : Nat) :
    total (cross u c t i) n = bit (t (u.row i)) := by
  cases e : t (u.row i) with
  | false =>
    apply vanish
    intro k _
    unfold cross
    rw [e]
    split <;> rfl
  | true =>
    obtain ⟨k,eq⟩ := support _ e
    have mem := (reduce hn order k).symm.trans eq
    have small := Nat.mod_lt k hn
    refine Mask.one small ?_ (fun a l ne => ite_eq_right ?_)
    · unfold cross
      rw [ite_eq_left mem.symm,e]
      rfl
    · exact fun f => ne (unique_index hn order l small (f.symm.trans mem.symm))

theorem column_sum (z : Cycle H) (t : H → Bool) (a : Nat) :
    total (fun i => cross u z t i a) u.size = bit (t (z.atPower a)) := by
  obtain ⟨i,l,eq⟩ := u.covers (z.atPower a)
  cases v : t (z.atPower a) with
  | true =>
    refine Mask.one l ?_ (fun k lk ne => ite_eq_right ?_)
    · unfold cross
      rw [ite_eq_left eq,eq,v]
      rfl
    · exact fun f => ne (u.distinct k i lk l (f.trans eq.symm))
  | false =>
    apply vanish
    intro k _
    unfold cross
    split
    · rename_i h
      rw [h,v]
      rfl
    · rfl

theorem relocate (hn : 0 < n) (order : Exact c n) (t : H → Bool)
    (support : ∀ x, t x = true → RangeOf c x) :
    total (fun i => bit (t (u.row i))) u.size = total (fun a => bit (t (c.atPower a))) n :=
  (ext (row_sum u hn order t support) _).symm.trans
    ((transpose (cross u c t) u.size n).trans (ext (column_sum u c t) _))

theorem cardinality (right : ∀ x y, x*y = 1 → inv x = y) (hn : 0 < n)
    (order : Exact c n) (l : j < b.size) (r : Enumerates b j c) :
    generators u b j = phi n := by
  have sup (x : H) (ok : test u b x j = true) : RangeOf c x :=
    (r x).mp (((specification u b x l).mp ok x).mpr (fun _ _ h => h))
  refine (relocate u hn order (fun x => test u b x j) sup).trans (ext (fun a => ?_) n)
  have e := spans u b right hn order l r a
  change bit (test u b (c.atPower a) j) = unit n a
  cases f : test u b (c.atPower a) j with
  | true => exact (unit_yes (e.mp f)).symm
  | false => exact (unit_no (fun p => Bool.noConfusion (f.symm.trans (e.mpr p)))).symm

end Subgroups

namespace Subgroups
open Mask Cyclic Divisor
variable {H : Type} [Mul H] [One H] {inv : H → H}
variable (u : Roster H) (b : Catalogue inv)
variable {n j : Nat} {c : Cycle H}
variable {F A : Type} [Mul F] [One F] [Values F] [Mul A] [One A]

/-- At one cyclic subgroup the scaled average pays either its full
    generator count or zero. The character on A need not be onto. -/
theorem contribution [DecidableEq H] (right : ∀ x y, x*y = 1 → inv x = y)
    {ps : List Nat} (h : Radical n ps) (hz : Exact c n)
    (l : j < b.size) (r : Enumerates b j c)
    {f : Nat → Character (Member (piece b l)) F} (q : Quotients (restrict b l r) f ps)
    {g : Character A F} (image : Image (along (restrict b l r) (product f ps)) g) :
    0 < count image (value ps) ∧
    n * votes image (value ps) =
      count image (value ps) * (if image.hit 1 then generators u b j else 0) := by
  rw [cardinality u b right h.positive hz l r]
  exact average h (product_order h.fresh q) image

theorem monotone {a b : Nat → Nat} {n : Nat} (h : ∀ j, j < n → a j ≤ b j) :
    total a n ≤ total b n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    exact Nat.add_le_add (ih (fun _ l => h _ (Nat.lt_succ_of_lt l))) (h _ (Nat.lt_succ_self _))

theorem tight {a b : Nat → Nat} {n : Nat} (h : ∀ j, j < n → a j ≤ b j)
    (eq : total a n = total b n) : ∀ i, i < n → a i = b i := by
  induction n with
  | zero => exact fun _ l => False.elim (Nat.not_lt_zero _ l)
  | succ k ih =>
    have prev : ∀ j, j < k → a j ≤ b j := fun j l => h _ (Nat.lt_succ_of_lt l)
    have last := h k (Nat.lt_succ_self k)
    rw [total,total] at eq
    have e : total a k = total b k := by
      cases Nat.eq_or_lt_of_le (monotone prev) with
      | inl t => exact t
      | inr t =>
        have strict := Nat.lt_of_lt_of_le (Nat.add_lt_add_right t (a k))
          (Nat.add_le_add_left last (total b k))
        exact False.elim (Nat.ne_of_lt strict eq)
    rw [e] at eq
    intro i l
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with
    | inl p => rw [p]; exact Arithmetic.cancel _ eq
    | inr p => exact ih prev e i p

/-- This covers arbitrary omissions, including proper images. Equality
    forces every subgroup with a generator to contribute. -/
theorem accounting (included : Nat → Bool) :
    let part := fun j => if included j then generators u b j else 0
    total part b.size ≤ u.size ∧
      (total part b.size = u.size ↔
        ∀ j, j < b.size → 0 < generators u b j → included j = true) := by
  intro part
  have h (j : Nat) (_ : j < b.size) : part j ≤ generators u b j := by
    unfold part
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  rw [← partition u b]
  refine ⟨monotone h,fun eq j l pos => ?_,fun all => agree _ ?_⟩
  · have e := tight h eq j l
    unfold part at e
    split at e
    · assumption
    · exact False.elim (Nat.ne_of_lt pos e)
  · intro j l
    unfold part
    cases Nat.eq_or_lt_of_le (Nat.zero_le (generators u b j)) with
    | inl e => rw [← e]; split <;> rfl
    | inr p => rw [ite_eq_left (all j l p)]

end Subgroups

namespace Mask
open Cyclic Divisor
variable {F H : Type} [Mul F] [One F] [Mul H] [One H]
variable {c : Cycle F} {f : Character H F} {d : Nat}

theorem count_max (order : Exact c d) (hd : 0 < d) (image : Image c f) :
    count image d = d ↔ Full c f := by
  constructor
  · intro eq
    have low (i : Nat) (_ : i < d) : index image i ≤ 1 := by
      unfold index
      split
      · exact Nat.le_refl _
      · exact Nat.zero_le _
    have same : count image d = total (fun _ => 1) d :=
      eq.trans ((constant 1 d).trans (Nat.mul_one _)).symm
    intro i
    have e := Subgroups.tight low same _ (Nat.mod_lt i hd)
    unfold index at e
    split at e
    · rename_i ok
      obtain ⟨x,hx⟩ := (image.precise _).mp ok
      exact ⟨x,hx.trans (reduce hd order i).symm⟩
    · contradiction
  · exact fun all => (uniform image all d).1

theorem phi_positive (hd : 0 < d) : 0 < phi d := by
  cases Nat.eq_or_lt_of_le hd with
  | inl e =>
    have u : d = 1 := e.symm
    rw [u]
    exact Nat.zero_lt_succ _
  | inr high =>
    have h : Nat.Coprime 1 d := units.mpr (fun _ p _ => Divisor.one p)
    have low : 1 ≤ total (unit d) 2 := by
      rw [total,unit_yes h]
      exact Nat.le_add_left _ _
    have grows (k : Nat) : 1 ≤ total (unit d) (2+k) := by
      induction k with
      | zero => exact low
      | succ k ih => exact Nat.le_trans ih (Nat.le_add_right _ _)
    obtain ⟨t,eq⟩ := Nat.le.dest (show 2 ≤ d from high)
    have v := grows t
    rw [eq] at v
    exact v

/-- A nonzero average detects the full image without a surjectivity
    premise. Equality to the totient is then forced. -/
theorem full_criterion (hd : 0 < d) (order : Exact c d) (image : Image c f) :
    0 < votes image d ↔ count image d = d := by
  constructor
  · intro pos
    cases t : image.hit 1 with
    | true => exact (uniform image (full_of_one ((image.precise _).mp t)) d).1
    | false =>
      have miss : ¬Full c f := fun h => Bool.noConfusion (t.symm.trans ((image.precise _).mpr (h 1)))
      rw [proper hd order image miss] at pos
      contradiction
  · intro eq
    have full := (count_max order hd image).mp eq
    rw [(uniform image full d).2]
    exact phi_positive hd

end Mask

namespace Landau

/-- Order laws used for Mellin weights. In particular, multiplication
    by a strictly positive factor both preserves and reflects order. -/
class Line (R : Type) [Add R] [Mul R] [Zero R] [LE R] [LT R] : Prop where
  refl : ∀ a : R, a ≤ a
  trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  antisymm : ∀ {a b : R}, a ≤ b → b ≤ a → a = b
  both : ∀ {a b c d : R}, a ≤ b → c ≤ d → a+c ≤ b+d
  left : ∀ a : R, 0+a = a
  right : ∀ a : R, a+0 = a
  vanishes : ∀ a : R, a*0 = 0
  scale : ∀ {w a b : R}, 0 < w → (w*a ≤ w*b ↔ a ≤ b)

variable {R : Type} [Add R] [Mul R] [Zero R] [LE R] [LT R]
variable [Line R]
open Line

noncomputable def sum (f : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => sum f n + f n

noncomputable def weighted (w r : Nat → R) (n : Nat) :=
  sum (fun i => w i * r i) n

theorem nonnegative {t : Nat → R} {n : Nat} (h : ∀ i, i < n → 0 ≤ t i) :
    0 ≤ sum t n := by
  induction n with
  | zero => exact refl _
  | succ k ih =>
    have u := both (ih (fun _ l => h _ (Nat.lt_succ_of_lt l))) (h _ (Nat.lt_succ_self _))
    rw [left] at u
    exact u

theorem dominated {t : Nat → R} {n : Nat} (h : ∀ i, i < n → 0 ≤ t i) :
    ∀ i, i < n → t i ≤ sum t n := by
  induction n with
  | zero => exact fun _ l => False.elim (Nat.not_lt_zero _ l)
  | succ k ih =>
    have earlier : ∀ j, j < k → 0 ≤ t j := fun j l => h j (Nat.lt_succ_of_lt l)
    intro i l
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with
    | inl e =>
      have u := both (nonnegative earlier) (refl (t k))
      rw [left] at u
      rw [e]
      exact u
    | inr s =>
      have u := both (ih earlier i s) (h k (Nat.lt_succ_self _))
      rw [right] at u
      exact u

theorem all_zero {t : Nat → R} {n : Nat} (h : ∀ i, i < n → t i = 0) : sum t n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sum,ih (fun _ l => h _ (Nat.lt_succ_of_lt l)),h k (Nat.lt_succ_self _),right]

/-- Every single weighted residue lies between zero and the same sum. -/
theorem squeeze {w r : Nat → R} {n : Nat} (hw : ∀ i, i < n → 0 < w i)
    (hr : ∀ i, i < n → 0 ≤ r i) :
    ∀ i, i < n → 0 ≤ w i * r i ∧ w i * r i ≤ weighted w r n := by
  have pos (j : Nat) (l : j < n) : 0 ≤ w j * r j := by
    have e := (scale (hw j l)).mpr (hr j l)
    rw [vanishes] at e
    exact e
  exact fun i l => ⟨pos i l, dominated pos i l⟩

theorem clearance {w r : Nat → R} {n : Nat} (hw : ∀ i, i < n → 0 < w i)
    (hr : ∀ i, i < n → 0 ≤ r i) :
    weighted w r n ≤ 0 ↔ ∀ i, i < n → r i = 0 := by
  constructor
  · intro low i l
    have e := trans (squeeze hw hr i l).2 low
    have p : w i * r i ≤ w i * 0 := by rw [vanishes]; exact e
    exact antisymm ((scale (hw i l)).mp p) (hr i l)
  · intro zero
    have p : weighted w r n = 0 := all_zero (fun i l => by rw [zero i l,vanishes])
    rw [p]
    exact refl _

/-- The abscissa is fixed before the index is chosen. -/
theorem simultaneous {X : Type} (sigma : X) (w r : X → Nat → R) (m : Nat)
    (weight : ∀ j, j < m → 0 < w sigma j)
    (residue : ∀ j, j < m → 0 ≤ r sigma j)
    (bound : weighted (w sigma) (r sigma) m ≤ 0) : ∀ j, j < m → r sigma j = 0 :=
  (clearance weight residue).mp bound

theorem natural : Line Nat :=
  ⟨Nat.le_refl,Nat.le_trans,Nat.le_antisymm,Nat.add_le_add,Nat.zero_add,
    Nat.add_zero,Nat.mul_zero,fun h => ⟨fun e => Nat.le_of_mul_le_mul_left e h,
      Nat.mul_le_mul_left _⟩⟩

theorem zero_weight :
    ∃ w r : Nat → Nat, weighted w r 1 = 0 ∧ w 0 = 0 ∧ r 0 ≠ 0 :=
  ⟨fun _ => 0,fun _ => 1,rfl,rfl,by intro h; contradiction⟩

theorem opposite_signs :
    ∃ r : Nat → Int, weighted (fun _ => (1 : Int)) r 2 = 0 ∧ r 0 ≠ 0 ∧ r 1 ≠ 0 :=
  ⟨fun j => if j < 1 then 1 else -1, rfl,by intro h; contradiction,by intro h; contradiction⟩

end Landau

namespace Landau
open Subgroups Mask Line
variable {R : Type} [Add R] [Mul R] [Zero R] [LE R] [LT R] [Line R]

noncomputable def paid {H : Type} [Mul H] [One H] {inv : H → H}
    (u : Roster H) (b : Catalogue inv) (included : Nat → Bool) :=
  total (fun j => if included j then generators u b j else 0) b.size

/-- Only one aggregate inequality at the common point is required.
    The subgroup contribution may be missing on any number of rows. -/
theorem balance {H X : Type} [Mul H] [One H] {inv : H → H}
    (u : Roster H) (b : Catalogue inv) (included : Nat → Bool)
    (cast : Nat → R) (embed : ∀ i j, cast i ≤ cast j ↔ i ≤ j)
    (translate : ∀ a b c : R, a+c ≤ b+c → a ≤ b)
    (sigma : X) (w r : X → Nat → R) (m : Nat)
    (hw : ∀ i, i < m → 0 < w sigma i) (hr : ∀ i, i < m → 0 ≤ r sigma i) :
    weighted (w sigma) (r sigma) m + cast u.size ≤ cast (paid u b included) ↔
    (∀ i, i < m → r sigma i = 0) ∧
    ∀ j, j < b.size → 0 < generators u b j → included j = true := by
  have limits := accounting u b included
  constructor
  · intro bound
    have low := trans bound ((embed _ _).mpr limits.1)
    have cut : weighted (w sigma) (r sigma) m ≤ 0 := by
      apply translate _ _ (cast u.size)
      rw [left]
      exact low
    have clear := simultaneous sigma w r m hw hr cut
    have e : weighted (w sigma) (r sigma) m = 0 :=
      all_zero fun i l => by rw [clear i l,vanishes]
    rw [e,left] at bound
    exact ⟨clear,limits.2.mp (Nat.le_antisymm limits.1 ((embed _ _).mp bound))⟩
  · rintro ⟨clear,active⟩
    have e : weighted (w sigma) (r sigma) m = 0 :=
      all_zero fun i l => by rw [clear i l,vanishes]
    have eq : paid u b included = u.size := limits.2.mpr active
    rw [e,left,eq]
    exact refl _

/-- A one-sided limit formulation. Any point strictly below the limit
    is eventually exceeded. The eventual sign and limit refer to the
    same normalized aggregate approaching the same abscissa. -/
theorem boundary {X : Type} (sigma : X) (w r : X → Nat → R) (m : Nat)
    (hw : ∀ i, i < m → 0 < w sigma i) (hr : ∀ i, i < m → 0 ≤ r sigma i)
    (sign : ∀ x : R, x ≤ 0 ∨ 0 < x) (apart : ∀ x : R, 0 < x → ¬x ≤ 0)
    (aggregate : Nat → R)
    (limit : ∀ a, a < weighted (w sigma) (r sigma) m →
      ∃ k, ∀ t, k ≤ t → a < aggregate t)
    (eventual : ∃ k, ∀ t, k ≤ t → aggregate t ≤ 0) :
    ∀ i, i < m → r sigma i = 0 := by
  apply simultaneous sigma w r m hw hr
  cases sign (weighted (w sigma) (r sigma) m) with
  | inl ok => exact ok
  | inr high =>
    obtain ⟨i,up⟩ := limit _ high
    obtain ⟨j,down⟩ := eventual
    exact False.elim (apart (aggregate (i+j)) (up _ (Nat.le_add_right _ _)) (down _ (Nat.le_add_left _ _)))

end Landau

namespace Report
open Arithmetic

/-- Tag zero skips a row. Tag one checks a positive weight and zero
    residue. The next two tags certify a generator and a nongenerator. -/
def update (s tag n a u v p : UInt64) : UInt64 :=
  if s < 2 then
    if tag < 1 then s
    else if tag < 2 then
      if n < 1 then 2 else if a < 1 then 1 else 2
    else if tag < 4 then
      if n < 1 then 2 else if n < 4294967296 then
        if a < 4294967296 then
          if u < 4294967296 then
            if v < 4294967296 then
              if tag < 3 then
                if n < 2 then 1 else
                  let x := a*u
                  let y := n*v+1
                  if x < y then 2 else if y < x then 2 else 1
              else if p < 2 then 2 else if p < 4294967296 then
                let x := p*u
                let y := p*v
                if x < n then 2 else if n < x then 2 else
                  if y < a then 2 else if a < y then 2 else 1
              else 2
            else 2
          else 2
        else 2
      else 2
    else 2
  else 2

theorem scalar (s tag n a u v p : UInt64) : update s tag n a u v p =
  if s < 2 then
    if tag < 1 then s
    else if tag < 2 then
      if n < 1 then 2 else if a < 1 then 1 else 2
    else if tag < 4 then
      if n < 1 then 2 else if n < 4294967296 then
        if a < 4294967296 then
          if u < 4294967296 then
            if v < 4294967296 then
              if tag < 3 then
                if n < 2 then 1 else
                  if a*u < n*v+1 then 2 else if n*v+1 < a*u then 2 else 1
              else if p < 2 then 2 else if p < 4294967296 then
                if p*u < n then 2 else if n < p*u then 2 else
                  if p*v < a then 2 else if a < p*v then 2 else 1
              else 2
            else 2
          else 2
        else 2
      else 2
    else 2
  else 2 := rfl

def limit : Nat := 4294967296

def equal (x y z : Nat) := if x < y then 2 else if y < x then 2 else z

def weight (w r : Nat) := if w < 1 then 2 else if r < 1 then 1 else 2

def inverse (n a u v : Nat) :=
  if n < 2 then 1 else equal (a*u) (n*v+1) 1

def factor (n a u v p : Nat) :=
  if p < 2 then 2 else if p < limit then equal (p*u) n (equal (p*v) a 1) else 2

def decision (tag n a u v p : Nat) :=
  if tag < 2 then weight n a else if tag < 4 then
    if n < 1 then 2 else if n < limit then
      if a < limit then
        if u < limit then
          if v < limit then
            if tag < 3 then inverse n a u v else factor n a u v p
          else 2
        else 2
      else 2
    else 2
  else 2

def observe (tag n a u v p : Nat) :=
  if tag < 1 then 0 else decision tag n a u v p

theorem readBranch (x y a b : UInt64) :
    (if x < y then a else b).toNat = if x.toNat < y.toNat then a.toNat else b.toNat := by
  cases UInt64.decLt x y with
  | isTrue h => rw [ite_eq_left h, ite_eq_left (UInt64.lt_iff_toNat_lt.mp h)]
  | isFalse h => rw [ite_eq_right h, ite_eq_right (fun k => h (UInt64.lt_iff_toNat_lt.mpr k))]

theorem branches {a b x y : UInt64} {u v : Nat}
    (l : a.toNat < b.toNat → x.toNat = u) (r : ¬a.toNat < b.toNat → y.toNat = v) :
    (if a < b then x else y).toNat = if a.toNat < b.toNat then u else v := by
  rw [readBranch]
  split
  · exact l (by assumption)
  · exact r (by assumption)

theorem fits {a b : Nat} (ha : a < limit) (hb : b < limit) : a*b+1 < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.mul_le_mul (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hb)))
    (show 4294967295 * 4294967295 + 1 < 2^64 from of_decide_eq_true rfl)

theorem product {a b : UInt64} (ha : a.toNat < limit) (hb : b.toNat < limit) :
    (a*b).toNat = a.toNat*b.toNat := by
  rw [UInt64.toNat_mul]
  exact small (Nat.lt_trans (Nat.lt_succ_self _) (fits ha hb))

theorem increment {a b : UInt64} (ha : a.toNat < limit) (hb : b.toNat < limit) :
    (a*b+1).toNat = a.toNat*b.toNat+1 := by
  rw [UInt64.toNat_add, product ha hb]
  exact small (fits ha hb)

theorem compare {a b v : UInt64} {x y z : Nat}
    (ha : a.toNat = x) (hb : b.toNat = y) (hv : v.toNat = z) :
    (if a < b then (2 : UInt64) else if b < a then 2 else v).toNat = equal x y z := by
  rw [readBranch, readBranch, ha,hb,hv]
  rfl

end Report

namespace Report

def peak (s e : Nat) : Nat := if s < e then e else s
def decode (s : Nat) : Nat := if s < 2 then s else 2

theorem bounded (tag n a u v p : Nat) :
    1 ≤ decision tag n a u v p ∧ decision tag n a u v p ≤ 2 := by
  let ok (z : Nat) := 1 ≤ z ∧ z ≤ 2
  have one : ok 1 := ⟨Nat.le_refl _, Nat.le_succ _⟩
  have two : ok 2 := ⟨Nat.le_succ _, Nat.le_refl _⟩
  have branch {p : Prop} [Decidable p] {x y : Nat} (hx : ok x) (hy : ok y) :
      ok (if p then x else y) := by
    split
    · exact hx
    · exact hy
  change ok (decision tag n a u v p)
  unfold decision weight inverse factor equal
  repeat' first | exact one | exact two | apply branch

theorem inspect (s tag n a u v p : UInt64) :
    (update s tag n a u v p).toNat =
    if s.toNat < 2 then
      (if tag.toNat < 1 then s.toNat else decision tag.toNat n.toNat a.toNat u.toNat v.toNat p.toNat)
    else 2 := by
  rw [scalar]
  apply branches
  · intro _
    apply branches
    · exact fun _ => rfl
    · intro _
      unfold decision
      apply branches
      · intro _
        unfold weight
        repeat' first | rfl | intro _ | apply branches
      · intro _
        apply branches
        · intro _
          apply branches
          · exact fun _ => rfl
          · intro _
            apply branches
            · intro hn
              apply branches
              · intro ha
                apply branches
                · intro hu
                  apply branches
                  · intro hv
                    apply branches
                    · intro _
                      unfold inverse
                      apply branches
                      · exact fun _ => rfl
                      · exact fun _ => compare (product ha hu) (increment hn hv) rfl
                    · intro _
                      unfold factor
                      apply branches
                      · exact fun _ => rfl
                      · intro _
                        apply branches
                        · intro hp
                          exact compare (product hp hu) rfl (compare (product hp hv) rfl rfl)
                        · exact fun _ => rfl
                  · exact fun _ => rfl
                · exact fun _ => rfl
              · exact fun _ => rfl
            · exact fun _ => rfl
        · exact fun _ => rfl
  · exact fun _ => rfl

theorem clipped (s : Nat) : decode s ≤ 2 := by
  unfold decode; split
  · exact Nat.le_of_lt (by assumption)
  · exact Nat.le_refl _

theorem idle (x : Nat) : peak x 0 = x :=
  ite_eq_right (Nat.not_lt.mpr (Nat.zero_le x))

theorem reading (s tag n a u v p : UInt64) :
    (update s tag n a u v p).toNat =
      peak (decode s.toNat) (observe tag.toNat n.toNat a.toNat u.toNat v.toNat p.toNat) := by
  rw [inspect]
  change _ = peak (decode s.toNat)
    (if tag.toNat < 1 then 0 else decision tag.toNat n.toNat a.toNat u.toNat v.toNat p.toNat)
  have bound := bounded tag.toNat n.toNat a.toNat u.toNat v.toNat p.toNat
  cases Nat.decLt tag.toNat 1 with
  | isTrue h =>
    rw [ite_eq_left h, ite_eq_left h, idle]
    rfl
  | isFalse h =>
    rw [ite_eq_right h, ite_eq_right h, decode]
    cases Nat.decLt s.toNat 2 with
    | isTrue ok =>
      rw [ite_eq_left ok, ite_eq_left ok, peak]
      cases Nat.lt_or_ge s.toNat (decision tag.toNat n.toNat a.toNat u.toNat v.toNat p.toNat) with
      | inl l => rw [ite_eq_left l]
      | inr r =>
        rw [ite_eq_right (Nat.not_lt.mpr r)]
        exact Nat.le_antisymm r (Nat.le_trans (Nat.le_of_lt_succ ok) bound.1)
    | isFalse no =>
      rw [ite_eq_right no, ite_eq_right no, peak, ite_eq_right (Nat.not_lt.mpr bound.2)]

end Report

namespace Report

theorem upper (a b k : Nat) : peak a b ≤ k ↔ a ≤ k ∧ b ≤ k := by
  unfold peak
  cases Nat.lt_or_ge a b with
  | inl h =>
    rw [ite_eq_left h]
    exact ⟨fun p => ⟨Nat.le_trans (Nat.le_of_lt h) p, p⟩, fun p => p.2⟩
  | inr h =>
    rw [ite_eq_right (Nat.not_lt.mpr h)]
    exact ⟨fun p => ⟨p, Nat.le_trans h p⟩, fun p => p.1⟩

noncomputable def history {W : Type} (merge : W → W → W) (s : W) (f : Nat → W) : Nat → W
  | 0 => s
  | n+1 => merge (history merge s f n) (f n)

/-- A bound on the initial state and on every member of a prefix
    is exactly a bound on the accumulated state. -/
theorem envelope {W : Type} [LE W] (merge : W → W → W)
    (join : ∀ a b k, merge a b ≤ k ↔ a ≤ k ∧ b ≤ k)
    (s : W) (f : Nat → W) (n : Nat) (k : W) :
    history merge s f n ≤ k ↔ s ≤ k ∧ ∀ i, i < n → f i ≤ k := by
  induction n with
  | zero =>
    exact ⟨fun e => ⟨e, fun i h => False.elim (Nat.not_succ_le_zero _ h)⟩, fun e => e.1⟩
  | succ n ih =>
    rw [history]
    apply Iff.trans (join _ _ _)
    constructor
    · intro h
      have prev := ih.mp h.1
      refine ⟨prev.1, fun i hi => ?_⟩
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
      | inl he => exact he.symm ▸ h.2
      | inr lt => exact prev.2 _ lt
    · intro h
      exact ⟨ih.mpr ⟨h.1, fun i hi => h.2 i (Nat.lt_succ_of_lt hi)⟩, h.2 n (Nat.lt_succ_self _)⟩

theorem ceiling (s : Nat) (f : Nat → Nat) (n k : Nat) :
    history peak s f n ≤ k ↔ s ≤ k ∧ ∀ i, i < n → f i ≤ k :=
  envelope peak upper s f n k

structure Record where
  tag : UInt64
  n : UInt64
  a : UInt64
  u : UInt64
  v : UInt64
  p : UInt64

noncomputable def score (r : Record) :=
  observe r.tag.toNat r.n.toNat r.a.toNat r.u.toNat r.v.toNat r.p.toNat

theorem admissible (r : Record) : score r ≤ 2 := by
  change (if r.tag.toNat < 1 then 0
    else decision r.tag.toNat r.n.toNat r.a.toNat r.u.toNat r.v.toNat r.p.toNat) ≤ 2
  split
  · exact Nat.zero_le _
  · exact (bounded ..).2

noncomputable def run (s : UInt64) (f : Nat → Record) : Nat → UInt64
  | 0 => if s < 2 then s else 2
  | n+1 => update (run s f n) (f n).tag (f n).n (f n).a (f n).u (f n).v (f n).p

theorem fixed {a : Nat} (h : a ≤ 2) : decode a = a := by
  unfold decode
  cases Nat.eq_or_lt_of_le h with
  | inl e => rw [e]; rfl
  | inr l => rw [ite_eq_left l]

/-- Every input word is allowed. At time zero invalid seeds already
    display rejection. The history bound justifies reuse of each output. -/
theorem faithful (s : UInt64) (f : Nat → Record) (n : Nat) :
    (run s f n).toNat = history peak (decode s.toNat) (fun i => score (f i)) n := by
  induction n with
  | zero => rw [run, readBranch]; rfl
  | succ n ih =>
    have h := (ceiling (decode s.toNat) (fun i => score (f i)) n 2).mpr
      ⟨clipped _, fun i _ => admissible (f i)⟩
    rw [run, reading, ih, fixed h]
    rfl

theorem audit (s : UInt64) (f : Nat → Record) (n k : Nat) :
    (run s f n).toNat ≤ k ↔
      decode s.toNat ≤ k ∧ ∀ i, i < n → score (f i) ≤ k := by
  rw [faithful]
  exact ceiling _ _ _ _

theorem accepted (s : UInt64) (f : Nat → Record) (n : Nat) :
    (run s f n).toNat = 1 ↔
      (decode s.toNat ≤ 1 ∧ ∀ i, i < n → score (f i) ≤ 1) ∧
        ¬(decode s.toNat ≤ 0 ∧ ∀ i, i < n → score (f i) ≤ 0) := by
  constructor
  · intro h
    exact ⟨(audit s f n 1).mp (Nat.le_of_eq h), fun low =>
      Nat.not_succ_le_zero 0 (Nat.le_trans (Nat.le_of_eq h.symm) ((audit s f n 0).mpr low))⟩
  · intro h
    exact Nat.le_antisymm ((audit _ _ _ _).mpr h.1)
      (Nat.lt_of_not_ge fun l => h.2 ((audit _ _ _ _).mp l))

theorem irreversible (s : UInt64) (f : Nat → Record) (i n : Nat)
    (hi : i < n) (h : score (f i) = 2) : (run s f n).toNat = 2 := by
  have a := (audit s f n 2).mpr ⟨clipped _, fun j _ => admissible (f j)⟩
  have b := ((audit s f n _).mp (Nat.le_refl _)).2 i hi
  rw [h] at b
  exact Nat.le_antisymm a b

end Report

namespace Report

theorem good {P Q : Prop} [Decidable P] {x : Nat} (e : x = 1 ↔ Q) :
    (if P then x else 2) = 1 ↔ P ∧ Q := by
  constructor
  · intro h
    split at h
    · exact ⟨by assumption,e.mp h⟩
    · contradiction
  · intro h
    rw [ite_eq_left h.1]
    exact e.mpr h.2

theorem guarded {x a b : Nat} {Q : Prop} (e : x = 1 ↔ Q) :
    (if a < b then 2 else x) = 1 ↔ b ≤ a ∧ Q := by
  constructor
  · intro h
    split at h
    · contradiction
    · exact ⟨Nat.le_of_not_gt (by assumption),e.mp h⟩
  · intro h
    rw [ite_eq_right (Nat.not_lt.mpr h.1)]
    exact e.mpr h.2

theorem matches_pair {x y : Nat} : equal x y 1 = 1 ↔ x = y := by
  apply Iff.trans (guarded (guarded Iff.rfl))
  exact ⟨fun h => Nat.le_antisymm h.2.1 h.1,
    fun h => ⟨Nat.le_of_eq h.symm,Nat.le_of_eq h,rfl⟩⟩

theorem positive_row {n a u v p : Nat} : decision 2 n a u v p = 1 ↔
    0 < n ∧ n < limit ∧ a < limit ∧ u < limit ∧ v < limit ∧
      (n = 1 ∨ a*u = n*v+1) := by
  have inv : inverse n a u v = 1 ↔ n < 2 ∨ a*u = n*v+1 := by
    unfold inverse
    split
    · exact ⟨fun _ => Or.inl (by assumption), fun _ => rfl⟩
    · rename_i high
      exact ⟨fun e => Or.inr (matches_pair.mp e),
        fun h => matches_pair.mpr (h.resolve_left high)⟩
  apply Iff.trans (guarded (good (good (good (good inv)))))
  constructor
  · rintro ⟨hn,x,y,z,t,h⟩
    exact ⟨hn,x,y,z,t, h.imp_left (fun l => Nat.le_antisymm (Nat.le_of_lt_succ l) hn)⟩
  · rintro ⟨hn,x,y,z,t,h⟩
    exact ⟨hn,x,y,z,t,h.imp_left (fun e => by rw [e]; exact Nat.lt_succ_self _)⟩

theorem negative_row {n a u v p : Nat} : decision 3 n a u v p = 1 ↔
    0 < n ∧ n < limit ∧ a < limit ∧ u < limit ∧ v < limit ∧
      2 ≤ p ∧ p < limit ∧ p*u = n ∧ p*v = a := by
  have both : equal (p*u) n (equal (p*v) a 1) = 1 ↔ p*u = n ∧ p*v = a := by
    apply Iff.trans (guarded (guarded matches_pair))
    exact ⟨fun h => ⟨Nat.le_antisymm h.2.1 h.1,h.2.2⟩,
      fun h => ⟨Nat.le_of_eq h.1.symm,Nat.le_of_eq h.1,h.2⟩⟩
  exact guarded (good (good (good (good (guarded (good both))))))

theorem weight_row {w r : Nat} : weight w r = 1 ↔ 0 < w ∧ r = 0 := by
  apply Iff.trans (guarded (good Iff.rfl))
  exact ⟨fun h => ⟨h.1,Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h.2.1)⟩,
    fun h => ⟨h.1,by rw [h.2]; exact Nat.zero_lt_succ _,rfl⟩⟩

end Report

namespace Report

def Domain (n a : UInt64) := 0 < n.toNat ∧ n.toNat < limit ∧ a.toNat < limit

def Generator (n a : UInt64) :=
  ∃ u v : UInt64, score ⟨2,n,a,u,v,0⟩ = 1

def Excluded (n a : UInt64) :=
  ∃ u v p : UInt64, score ⟨3,n,a,u,v,p⟩ = 1

noncomputable def word (x : Nat) (h : x < limit) : UInt64 :=
  UInt64.ofNatLT x (Nat.lt_trans h (of_decide_eq_true rfl))

theorem read (x : Nat) (h : x < limit) : (word x h).toNat = x :=
  UInt64.toNat_ofNatLT

theorem positive (n a : UInt64) :
    Generator n a ↔ Domain n a ∧ Nat.Coprime a.toNat n.toNat := by
  constructor
  · rintro ⟨u,v,e⟩
    change decision 2 n.toNat a.toNat u.toNat v.toNat 0 = 1 at e
    obtain ⟨x,y,z,_,_,cert⟩ := positive_row.mp e
    refine ⟨⟨x,y,z⟩,?_⟩
    cases cert with
    | inl one =>
      apply Divisor.units.mpr
      exact fun _ _ dn => Divisor.one (by rw [one] at dn; exact dn)
    | inr eq => exact Divisor.certified eq
  · rintro ⟨⟨x,y,z⟩,cop⟩
    cases Nat.eq_or_lt_of_le x with
    | inl e =>
      refine ⟨0,0,?_⟩
      change decision 2 n.toNat a.toNat 0 0 0 = 1
      exact positive_row.mpr ⟨x,y,z,Nat.zero_lt_succ _,Nat.zero_lt_succ _,Or.inl e.symm⟩
    | inr large =>
      obtain ⟨u,v,hu,hv,eq⟩ := Divisor.witnesses large cop
      have lo := Nat.lt_trans hu y
      have hi := Nat.lt_trans hv z
      refine ⟨word u lo, word v hi, ?_⟩
      change decision 2 n.toNat a.toNat (word u lo).toNat (word v hi).toNat 0 = 1
      rw [read,read]
      exact positive_row.mpr ⟨x,y,z,lo,hi,Or.inr eq⟩

theorem divisor_payload {p a : Nat} (hp : 0 < p) (h : a < limit) (d : p ∣ a) :
    ∃ k, k < limit ∧ p*k = a := by
  obtain ⟨k,rfl⟩ := d
  have l := Nat.mul_le_mul_right k hp
  rw [Nat.one_mul] at l
  exact ⟨k,Nat.lt_of_le_of_lt l h,rfl⟩

theorem negative (n a : UInt64) :
    Excluded n a ↔ Domain n a ∧ ¬Nat.Coprime a.toNat n.toNat := by
  constructor
  · rintro ⟨u,v,p,e⟩
    change decision 3 n.toNat a.toNat u.toNat v.toNat p.toNat = 1 at e
    obtain ⟨x,y,z,_,_,big,_,pu,pv⟩ := negative_row.mp e
    exact ⟨⟨x,y,z⟩,fun h => Nat.ne_of_gt (show 1 < p.toNat from big)
      (Divisor.units.mp h _ ⟨_,pv.symm⟩ ⟨_,pu.symm⟩)⟩
  · rintro ⟨⟨x,y,z⟩,no⟩
    let p := Nat.gcd a.toNat n.toNat
    have d := Divisor.common a.toNat n.toNat
    have hp : 0 < p := Divisor.positive d.2.1 x
    have big : 1 < p := by
      cases Nat.eq_or_lt_of_le hp with
      | inl e => exact False.elim (no e.symm)
      | inr l => exact l
    have small : p < limit := Nat.lt_of_le_of_lt (Divisor.bound d.2.1 x) y
    obtain ⟨u,hu,pu⟩ := divisor_payload hp y d.2.1
    obtain ⟨v,hv,pv⟩ := divisor_payload hp z d.1
    refine ⟨word u hu,word v hv,word p small,?_⟩
    change decision 3 n.toNat a.toNat (word u hu).toNat (word v hv).toNat (word p small).toNat = 1
    rw [read,read,read]
    exact negative_row.mpr ⟨x,y,z,hu,hv,big,small,pu,pv⟩

open Cyclic
theorem certificates {C F : Type} [Mul C] [One C] [Mul F] [One F] [Values F]
    {ps : List Nat} {z : Cycle C} {f : Nat → Character C F}
    (n a : UInt64) (dom : Domain n a) (rad : Divisor.Radical n.toNat ps) (q : Quotients z f ps) :
    let prim := Exact (stride (along z (Cyclic.product f ps)) a.toNat) (Divisor.value ps)
    (Generator n a ↔ prim) ∧ (Excluded n a ↔ ¬prim) := by
  have eq := frobenius rad q a.toNat
  exact ⟨⟨fun h => eq.mpr ((positive n a).mp h).2,
          fun h => (positive n a).mpr ⟨dom,eq.mp h⟩⟩,
         ⟨fun h p => ((negative n a).mp h).2 (eq.mp p),
          fun h => (negative n a).mpr ⟨dom,fun p => h (eq.mpr p)⟩⟩⟩

end Report

namespace Report

/-- Starting with the neutral verdict for a conjunction makes the empty
    family true. The raw empty history from seed zero remains unobserved. -/
theorem conjunction (rows : Nat → Record) (m : Nat) :
    (run 1 rows m).toNat = 1 ↔ ∀ i, i < m → score (rows i) ≤ 1 := by
  apply Iff.trans (accepted 1 rows m)
  exact ⟨fun h => h.1.2, fun h => ⟨⟨Nat.le_refl _,h⟩,fun p => Nat.not_succ_le_zero _ p.1⟩⟩

theorem finite_choice (p : Nat → Record → Prop) (n : Nat) :
    (∃ f, (∀ i, i < n → p i (f i)) ∧ (run 1 f n).toNat = 1) ↔
      ∀ i, i < n → ∃ r, p i r ∧ score r ≤ 1 := by
  constructor
  · rintro ⟨f,h,e⟩ i l
    exact ⟨f i,h i l,(conjunction f n).mp e i l⟩
  · intro rows
    induction n with
    | zero =>
      exact ⟨fun _ => ⟨0,0,0,0,0,0⟩,fun _ l => False.elim (Nat.not_lt_zero _ l),rfl⟩
    | succ k ih =>
      obtain ⟨f,spec,valid⟩ := ih (fun i l => rows i (Nat.lt_succ_of_lt l))
      obtain ⟨last,h,g⟩ := rows k (Nat.lt_succ_self _)
      let next i := if i < k then f i else last
      have e (i : Nat) (l : i < k+1) : p i (next i) ∧ score (next i) ≤ 1 := by
        unfold next
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with
        | inl eq =>
          rw [eq,ite_eq_right (Nat.lt_irrefl _)]
          exact ⟨h,g⟩
        | inr s =>
          rw [ite_eq_left s]
          exact ⟨spec i s,(conjunction _ _).mp valid _ s⟩
      exact ⟨next,fun i l => (e i l).1,(conjunction _ _).mpr (fun i l => (e i l).2)⟩

def Claim (n a : UInt64) (yes : Bool) (row : Record) :=
  if yes then ∃ u v, row = ⟨2,n,a,u,v,0⟩ else ∃ u v p, row = ⟨3,n,a,u,v,p⟩

theorem exact_score {r : Record} (pos : 1 ≤ r.tag.toNat) :
    score r ≤ 1 ↔ score r = 1 := by
  have large : 1 ≤ score r := by
    unfold score observe
    rw [ite_eq_right (Nat.not_lt.mpr pos)]
    exact (bounded ..).1
  exact ⟨fun e => Nat.le_antisymm e large, Nat.le_of_eq⟩

theorem single (n a : UInt64) (yes : Bool) :
    (∃ row, Claim n a yes row ∧ score row ≤ 1) ↔ if yes then Generator n a else Excluded n a := by
  cases yes with
  | true =>
    change (∃ row, (∃ u v, row = ⟨2,n,a,u,v,0⟩) ∧ score row ≤ 1) ↔ Generator n a
    constructor
    · rintro ⟨_,⟨u,v,rfl⟩,s⟩
      exact ⟨u,v,(exact_score (r:=⟨2,n,a,u,v,0⟩) (Nat.le_succ 1)).mp s⟩
    · rintro ⟨u,v,h⟩
      exact ⟨_,⟨u,v,rfl⟩,Nat.le_of_eq h⟩
  | false =>
    change (∃ row, (∃ u v p, row = ⟨3,n,a,u,v,p⟩) ∧ score row ≤ 1) ↔ Excluded n a
    constructor
    · rintro ⟨_,⟨u,v,p,rfl⟩,s⟩
      exact ⟨u,v,p,(exact_score (r:=⟨3,n,a,u,v,p⟩) (Nat.le_succ_of_le (Nat.le_succ 1))).mp s⟩
    · rintro ⟨u,v,p,h⟩
      exact ⟨_,⟨u,v,p,rfl⟩,Nat.le_of_eq h⟩

theorem truthful {P : Prop} {n a : UInt64} (cert : (Generator n a ↔ P) ∧ (Excluded n a ↔ ¬P))
    (yes : Bool) : (∃ row, Claim n a yes row ∧ score row ≤ 1) ↔ (yes = true ↔ P) := by
  apply Iff.trans (single n a yes)
  cases yes with
  | false =>
    exact ⟨fun e => ⟨fun t => by contradiction,fun p => False.elim (cert.2.mp e p)⟩,
      fun h => cert.2.mpr (fun p => Bool.noConfusion (h.mpr p))⟩
  | true => exact ⟨fun e => ⟨fun _ => cert.1.mp e,fun _ => rfl⟩,fun h => cert.1.mpr (h.mp rfl)⟩

open Cyclic

/-- Soundness and completeness for an arbitrary finite prefix, with one
    fixed cyclic order and the actual prime-quotient characters. -/
theorem frobenius_stream {C F : Type} [Mul C] [One C] [Mul F] [One F] [Values F]
    {ps : List Nat} {z : Cycle C} {f : Nat → Character C F}
    (n : UInt64) (a : Nat → UInt64) (yes : Nat → Bool) (m : Nat)
    (dom : ∀ i, i < m → Domain n (a i))
    (rad : Divisor.Radical n.toNat ps) (q : Quotients z f ps) :
    (∃ rows, (∀ i, i < m → Claim n (a i) (yes i) (rows i)) ∧ (run 1 rows m).toNat = 1) ↔
    ∀ i, i < m → (yes i = true ↔
      Exact (stride (along z (Cyclic.product f ps)) (a i).toNat) (Divisor.value ps)) := by
  apply Iff.trans (finite_choice (fun i => Claim n (a i) (yes i)) m)
  have link (i : Nat) (l : i < m) := truthful (certificates n (a i) (dom i l) rad q) (yes i)
  exact ⟨fun h i l => (link i l).mp (h i l),fun h i l => (link i l).mpr (h i l)⟩

end Report

namespace Report

noncomputable def residueRow (w r : UInt64) : Record := ⟨1,w,r,0,0,0⟩

theorem correct (w r : UInt64) :
    score (residueRow w r) ≤ 1 ↔ 0 < w.toNat ∧ r.toNat = 0 :=
  (exact_score (r:=residueRow w r) (Nat.le_refl 1)).trans weight_row

/-- Only the sign and zero tests cross the word boundary. Their truth
    is required, so rounding a small positive residue to zero is unsafe. -/
theorem landau_stream {X R : Type} [Add R] [Mul R] [Zero R] [LE R] [LT R] [Landau.Line R]
    (sigma : X) (w r : X → Nat → R) (u v : Nat → UInt64) (m : Nat)
    (nonnegative : ∀ i, i < m → 0 ≤ r sigma i)
    (weights : ∀ i, i < m → (0 < (u i).toNat ↔ 0 < w sigma i))
    (residues : ∀ i, i < m → ((v i).toNat = 0 ↔ r sigma i = 0)) :
    (run 1 (fun i => residueRow (u i) (v i)) m).toNat = 1 ↔
      (∀ i, i < m → 0 < w sigma i) ∧ Landau.weighted (w sigma) (r sigma) m ≤ 0 := by
  apply Iff.trans (conjunction _ _)
  constructor
  · intro rows
    have facts (i : Nat) (l : i < m) := (correct _ _).mp (rows i l)
    have hw (i : Nat) (l : i < m) := (weights i l).mp (facts i l).1
    exact ⟨hw,(Landau.clearance hw nonnegative).mpr (fun i l => (residues i l).mp (facts i l).2)⟩
  · rintro ⟨hw,low⟩ i l
    exact (correct _ _).mpr ⟨(weights i l).mpr (hw i l),
      (residues i l).mpr (Landau.simultaneous sigma w r m hw nonnegative low i l)⟩

theorem integer_stream (w r : Nat → UInt64) (m : Nat) :
    (run 1 (fun i => residueRow (w i) (r i)) m).toNat = 1 ↔
      (∀ i, i < m → 0 < (w i).toNat) ∧
        Landau.weighted (fun i => (w i).toNat) (fun i => (r i).toNat) m = 0 := by
  letI : Landau.Line Nat := Landau.natural
  have law := landau_stream () (fun _ i => (w i).toNat) (fun _ i => (r i).toNat)
    w r m (fun _ _ => Nat.zero_le _) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
  exact law.trans ⟨fun h => ⟨h.1,Nat.eq_zero_of_le_zero h.2⟩,
    fun h => ⟨h.1,Nat.le_of_eq h.2⟩⟩

end Report
