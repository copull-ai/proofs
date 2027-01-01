set_option genInjectivity false

/- SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
   Natsuki Yamaguchi · "Copull"
   https://copull.ai · https://github.com/copull-ai/proofs
-/
namespace QldpcCongruentProof

/-- Process n terms of a finite sum in their given order. -/
def scan {S A : Type} (step : S → A → S) (start : S) (xs : Nat → A) : Nat → S
  | 0 => start
  | n+1 => step (scan step start xs n) (xs n)

def toggle (a b : Bool) : Bool :=
  match a with
  | false => b
  | true => !b

def bit (a : Bool) : UInt64 :=
  match a with
  | false => 0
  | true => 1

def flag (x : UInt64) : Bool := if x < 1 then false else true

theorem flag_bit (a : Bool) : flag (bit a) = a := by
  cases a <;> rfl

end QldpcCongruentProof

namespace QldpcCongruentProof

def pulse (b : Bool) : Nat :=
  match b with
  | false => 0
  | true => 1

def stepCount (s a : UInt64) : UInt64 := s + a

theorem small_word (x : Nat) (h : x < UInt64.size) : x % UInt64.size = x := by
  cases x with
  | zero => rfl
  | succ a =>
    change (if UInt64.size ≤ a+1 then Nat.modCore (a+1) UInt64.size else a+1) = a+1
    split
    · exact False.elim (Nat.not_le_of_gt h (by assumption))
    · rfl

theorem bit_value (b : Bool) : (bit b).toNat = pulse b := by
  cases b <;> rfl

end QldpcCongruentProof

namespace QldpcCongruentProof

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

theorem bound_total {f g : Nat → Nat} (n : Nat) (h : ∀ i, i < n → f i ≤ g i) :
    total f n ≤ total g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.le.step hi))) (h n (Nat.le_refl _))

theorem total_add (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total (fun i => f i + g i) n + (f n + g n) =
      (total f n + f n) + (total g n + g n)
    rw [ih, Nat.add_assoc, ← Nat.add_assoc (total g n), Nat.add_comm (total g n) (f n),
      Nat.add_assoc, Nat.add_assoc]

end QldpcCongruentProof

namespace QldpcCongruentProof

theorem restore (x y : Nat) (h : y ≤ x) : x - y + y = x := by
  induction y generalizing x with
  | zero => rfl
  | succ y ih =>
    cases x with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ x =>
      rw [Nat.succ_sub_succ]
      exact congrArg Nat.succ (ih x (Nat.le_of_succ_le_succ h))

end QldpcCongruentProof

namespace QldpcCongruentProof

theorem cancel_prefix {a b c : Nat} (h : a+b ≤ a+c) : b ≤ c := by
  induction a with
  | zero => rw [Nat.zero_add,Nat.zero_add] at h; exact h
  | succ a ih =>
    rw [Nat.succ_add,Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

end QldpcCongruentProof

namespace QldpcCongruentProof

theorem distribute (x y z : Nat) : x * (y+z) = x*y + x*z := by
  induction z with
  | zero => rfl
  | succ z ih =>
    rw [Nat.add_succ, Nat.mul_succ, Nat.mul_succ x z, ih, Nat.add_assoc]

theorem factors (x y z : Nat) : (x+y)*z = x*z + y*z := by
  induction y with
  | zero => rw [Nat.zero_mul,Nat.add_zero,Nat.add_zero]
  | succ y ih =>
    rw [Nat.add_succ, Nat.succ_mul, Nat.succ_mul y z, ih, Nat.add_assoc]

theorem regroup (x y z : Nat) : x*(y*z) = (x*y)*z := by
  induction z with
  | zero => rfl
  | succ z ih =>
    rw [Nat.mul_succ, Nat.mul_succ, distribute, ih]

theorem mono_scale {x y : Nat} (a : Nat) (h : x ≤ y) : a*x ≤ a*y := by
  induction a with
  | zero => rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le_refl _
  | succ a ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact Nat.add_le_add ih h

theorem divide_scale {x y a : Nat} (h : (a+1)*x ≤ (a+1)*y) : x ≤ y := by
  cases Nat.lt_or_ge y x with
  | inl smaller =>
    have t := mono_scale (a+1) smaller
    rw [Nat.mul_succ] at t
    have bad : (a+1)*y + (a+1) ≤ (a+1)*y + 0 := Nat.le_trans t h
    exact False.elim (Nat.not_succ_le_zero _ (cancel_prefix bad))
  | inr bound => exact bound

end QldpcCongruentProof

namespace CopullParity
open QldpcCongruentProof

/-- Two consecutive balance inequalities on an ordered additive structure.
    The middle value is eliminated by monotonicity. -/
theorem compose {S : Type} [Add S] [LE S]
    (assoc : ∀ a b c : S, (a+b)+c = a+(b+c))
    (swap : ∀ a b : S, a+b = b+a)
    (lift : ∀ {a b : S}, a ≤ b → ∀ c : S, c+a ≤ c+b)
    (chain : ∀ {a b c : S}, a ≤ b → b ≤ c → a ≤ c)
    {a b c d x y z : S} (one : a+x ≤ b+y) (two : c+y ≤ d+z) :
    (a+c)+x ≤ (b+d)+z := by
  have p := lift one c
  have q := lift two b
  rw [← assoc c b, swap c b, assoc b c] at p
  rw [swap a c, assoc, assoc b d]
  exact chain p q

/-- A bounded natural-valued potential cannot rise strictly at every second
    step, starting at an arbitrary point. -/
theorem descent (fuel : Nat → Nat) (cap : Nat) (limit : ∀ i, fuel i ≤ cap) :
    ∀ i, ∃ d, d ≤ cap ∧ fuel (i+2*d+2) ≤ fuel (i+2*d) := by
  have go : ∀ a i : Nat, cap ≤ fuel i+a →
      ∃ d, d ≤ a ∧ fuel (i+2*d+2) ≤ fuel (i+2*d) := by
    intro a
    induction a with
    | zero =>
      intro i h
      exact ⟨0,Nat.le_refl _,Nat.le_trans (limit (i+2)) h⟩
    | succ a ih =>
      intro i h
      cases Nat.lt_or_ge (fuel i) (fuel (i+2)) with
      | inr done => exact ⟨0,Nat.zero_le _,done⟩
      | inl up =>
        rw [Nat.add_comm a 1, ← Nat.add_assoc] at h
        have rise : cap ≤ fuel (i+2)+a := Nat.le_trans h (Nat.add_le_add_right up a)
        obtain ⟨d,left,bound⟩ := ih (i+2) rise
        have step : i+2*d.succ = i+2+2*d := by
          rw [Nat.mul_succ,Nat.add_comm (2*d),Nat.add_assoc]
        exact ⟨d.succ,Nat.succ_le_succ left,by rw [step]; exact bound⟩
  intro i
  exact go cap i (Nat.le_add_left _ _)

theorem rate {n k r s : Nat} (dim : (r+s)+k=n)
    (budget : 17*n+17*n ≤ 36*r+36*s) : 18*k ≤ n := by
  have u := Nat.add_le_add_right budget (36*k)
  rw [← factors, ← distribute, ← distribute, dim] at u
  have w : 34*n+36*k ≤ 34*n+2*n := by
    rw [← factors 34 2 n]
    exact u
  have v := cancel_prefix w
  rw [show 36=2*18 from rfl, ← regroup] at v
  exact divide_scale (a:=1) v

/-- It suffices to realize an infinite sequence of the two alternating
    changes with a common upper bound on the potential. -/
theorem orbit_rate {n k cap : Nat} (rank fuel : Nat → Nat)
    (dim : ∀ i, (rank i+rank (i+1))+k=n) (limit : ∀ i, fuel i ≤ cap)
    (step : ∀ i, 17*n+fuel i ≤ 36*rank i+fuel (i+1)) : 18*k ≤ n := by
  obtain ⟨d,_,h⟩ := descent fuel cap limit 0
  let i := 0+2*d
  have join := compose Nat.add_assoc Nat.add_comm
      (fun p a => Nat.add_le_add_left p a) Nat.le_trans (step i) (step (i+1))
  have a := Nat.le_trans join (Nat.add_le_add_left h (36*rank i+36*rank (i+1)))
  rw [Nat.add_comm _ (fuel i), Nat.add_comm _ (fuel i)] at a
  exact rate (dim i) (cancel_prefix a)

end CopullParity

namespace CopullParity
open QldpcCongruentProof

/-- A group of triples through one distinguished position. If the position
    is in the first singleton set, spare counts the remaining slots there. -/
structure Group where
  inside : Bool
  size : Nat
  listed : Nat
  spare : Nat

def creditFor (inside : Bool) (h f : Nat) : Nat :=
  h+f+(if f=0 then 4 else 0)+
    (if inside then 2*((h-f)+(if h=1 then 1 else 0)) else 0)

def credit (g : Group) : Nat := creditFor g.inside g.size g.listed

def allowed (g : Group) (hits : Nat) : Prop :=
  if g.inside then
    1 ≤ g.size ∧ g.listed ≤ g.size ∧ g.size+g.spare ≤ 3 ∧
        hits ≤ 3*g.spare+(g.size-g.listed)
  else hits ≤ (if g.listed=0 then 3 else 0)

/-- At any of the four ports, zero means false and a positive word means true. -/
def rareSite (place one listed space : UInt64) : UInt64 :=
  bit (flag place && flag one && flag listed && flag space)

def rare (g : Group) : Bool :=
  g.inside && (g.size == 1) && (g.listed == 1) && (g.spare == 2)

def signal (g : Group) : UInt64 :=
  rareSite (bit g.inside) (bit (g.size == 1)) (bit (g.listed == 1)) (bit (g.spare == 2))

theorem ports (p h f r : UInt64) :
    rareSite p h f r = bit (flag p && flag h && flag f && flag r) := rfl

theorem signal_exact (g : Group) : signal g = bit (rare g) := by
  unfold signal rare
  rw [ports, flag_bit, flag_bit, flag_bit, flag_bit]

theorem tiny (p : Nat → Prop) (a : p 0) (b : p 1) (c : p 2) (d : p 3) :
    ∀ x, x ≤ 3 → p x := by
  intro x h
  cases x with
  | zero => exact a
  | succ x =>
    cases x with
    | zero => exact b
    | succ x =>
      cases x with
      | zero => exact c
      | succ x =>
        have hx := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))
        rw [Nat.eq_zero_of_le_zero hx]
        exact d

theorem slots :
    ∀ h : Nat, h ≤ 3 → ∀ f : Nat, f ≤ 3 → ∀ r : Nat, r ≤ 3 →
      1 ≤ h → f ≤ h → h+r ≤ 3 →
        3*r+(h-f) ≤ creditFor true h f + 2*pulse (rare ⟨true,h,f,r⟩) := by
  apply tiny <;> apply tiny <;> apply tiny <;> decide

theorem local_cost (g : Group) {v : Nat} (ok : allowed g v) :
    v ≤ credit g + 2*pulse (rare g) := by
  cases g with
  | mk b h f r =>
    cases b with
    | false =>
      change v ≤ (if f=0 then 3 else 0) at ok
      cases f with
      | zero =>
        exact Nat.le_trans ok (Nat.le_add_left _ _)
      | succ f =>
        exact Nat.le_trans ok (Nat.zero_le _)
    | true =>
      change 1 ≤ h ∧ f ≤ h ∧ h+r ≤ 3 ∧ v ≤ 3*r+(h-f) at ok
      obtain ⟨pos,sub,room,bound⟩ := ok
      have hh := Nat.le_trans (Nat.le_add_right h r) room
      have rr := Nat.le_trans (Nat.le_add_left r h) room
      exact Nat.le_trans bound (slots h hh f (Nat.le_trans sub hh) r rr pos sub room)

/-- The uniform extra charge per exceptional group is sharp. -/
theorem sharp (a : Nat) :
    (∀ g v, allowed g v → v ≤ credit g + a*pulse (rare g)) ↔ 2 ≤ a := by
  constructor
  · intro test
    have e := test ⟨true,1,1,2⟩ 6 (by unfold allowed; decide)
    change 4+2 ≤ 4+a*1 at e
    rw [Nat.mul_one] at e
    exact cancel_prefix e
  · intro le g v ok
    apply Nat.le_trans (local_cost g ok)
    cases rare g with
    | false => exact Nat.le_refl _
    | true =>
      change credit g+2*1 ≤ credit g+a*1
      rw [Nat.mul_one,Nat.mul_one]
      exact Nat.add_le_add_left le _

end CopullParity

namespace CopullParity
open QldpcCongruentProof

def countStep (s p h f r : UInt64) : UInt64 :=
  s + rareSite p h f r

def wordTrace (s : UInt64) (p h f r : Nat → UInt64) : Nat → UInt64
  | 0 => s
  | m+1 => countStep (wordTrace s p h f r m) (p m) (h m) (f m) (r m)

def modular (start : Nat) (test : Nat → Bool) : Nat → Nat
  | 0 => start
  | m+1 => (modular start test m + pulse (test m)) % UInt64.size

theorem word_step (s p h f r : UInt64) :
    countStep s p h f r = s + bit (flag p && flag h && flag f && flag r) := rfl

theorem word_trace (s : UInt64) (p h f r : Nat → UInt64) (m : Nat) :
    (wordTrace s p h f r m).toNat = modular s.toNat
      (fun i => flag (p i) && flag (h i) && flag (f i) && flag (r i)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [wordTrace, word_step, UInt64.toNat_add, ih, bit_value]
    rfl

def siteCount (g : Nat → Group) (m : Nat) : Nat :=
  total (fun i => pulse (rare (g i))) m

def meter (g : Nat → Group) (m : Nat) : UInt64 :=
  scan stepCount 0 (fun i => signal (g i)) m

theorem read_meter (g : Nat → Group) (m : Nat)
    (room : siteCount g m < UInt64.size) : (meter g m).toNat = siteCount g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change siteCount g m + pulse (rare (g m)) < UInt64.size at room
    have before := Nat.lt_of_le_of_lt (Nat.le_add_right (siteCount g m) _) room
    change (meter g m + signal (g m)).toNat = siteCount g m + pulse (rare (g m))
    rw [UInt64.toNat_add, ih before, signal_exact, bit_value]
    exact small_word _ room

theorem total_scale (a : Nat) (f : Nat → Nat) (m : Nat) :
    total (fun i => a*f i) m = a*total f m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change total (fun i => a*f i) m + a*f m = a*(total f m+f m)
    rw [ih,distribute]

theorem groups_cost (g : Nat → Group) (v : Nat → Nat) (m : Nat)
    (valid : ∀ i, i < m → allowed (g i) (v i)) :
    total v m ≤ total (fun i => credit (g i)) m + 2*siteCount g m := by
  have all := bound_total (f:=v) (g:=fun i => credit (g i)+2*pulse (rare (g i))) m
      (fun i h => local_cost (g i) (valid i h))
  rw [total_add (fun i => credit (g i)) (fun i => 2*pulse (rare (g i))),
    total_scale 2 (fun i => pulse (rare (g i)))] at all
  exact all

theorem physical_cost (g : Nat → Group) (v : Nat → Nat) (m : Nat)
    (valid : ∀ i, i < m → allowed (g i) (v i))
    (room : siteCount g m < UInt64.size) :
    total v m ≤ total (fun i => credit (g i)) m + 2*(meter g m).toNat := by
  rw [read_meter g m room]
  exact groups_cost g v m valid

end CopullParity

namespace CopullParity
open QldpcCongruentProof

/-- Eliminate a common summand without signed arithmetic. -/
theorem eliminate {a j v z w : Nat} (a₀ : a ≤ j+v) (a₁ : j+z=w) :
    z+a ≤ v+w := by
  have t := Nat.add_le_add_left a₀ z
  rw [← Nat.add_assoc, Nat.add_comm z j, a₁, Nat.add_comm w v] at t
  exact t

theorem edges {E eta r e H h J n l u X L : Nat}
    (inc : E+(4*eta+(16*r+e)) = (H+h)+(2*J+((7*n+3*l)+(u+X))))
    (heavy : H+h ≤ 2*eta+L) :
    16*r+e ≤ 2*J+((7*n+3*l)+(u+(X+L))) := by
  have le : 2*eta ≤ 4*eta := by
    rw [show 4*eta = 2*eta + 2*eta from factors 2 2 eta]
    exact Nat.le_add_right _ _
  have low := Nat.le_add_left (4*eta+(16*r+e)) E
  rw [inc] at low
  have b := Nat.le_trans heavy (Nat.add_le_add_right le L)
  have out := Nat.le_trans low (Nat.add_le_add_right b _)
  rw [Nat.add_assoc (4*eta), Nat.add_comm L, Nat.add_assoc (2*J),
    Nat.add_assoc (7*n+3*l), Nat.add_assoc u] at out
  exact cancel_prefix out

theorem slots_twice {J n l t C r p s : Nat}
    (inc : J+((12*n+(4*l+t))+C) = 26*r+(2*p+s)) :
    2*J+((24*n+(8*l+2*t))+2*C) = 52*r+(4*p+2*s) := by
  have g := congrArg (fun x => 2*x) inc
  change 2*(J+((12*n+(4*l+t))+C)) = 2*(26*r+(2*p+s)) at g
  repeat rw [distribute] at g
  repeat rw [regroup] at g
  exact g

theorem debit (n r l t C e p : Nat) :
    (24*n+(8*l+2*t)+2*C)+(16*r+e)+p =
      (7*n+3*l+16*r)+(17*n+(5*l+2*t)+(2*C+e+p)) := by
  rw [show 24*n = 7*n+17*n from factors 7 17 n,
      show 8*l = 3*l+5*l from factors 3 5 l]
  repeat rw [Nat.add_assoc]
  rw [Nat.add_left_comm (17*n) (3*l), Nat.add_left_comm (2*C) (16*r),
      Nat.add_left_comm (2*t) (16*r), Nat.add_left_comm (5*l) (16*r),
      Nat.add_left_comm (17*n) (16*r)]

theorem income (n l r p s u K : Nat) :
    ((7*n+3*l)+(u+K))+(52*r+(4*p+2*s))+p =
       (7*n+3*l+16*r)+(36*r+(5*p+2*s)+(u+K)) := by
  rw [Nat.add_assoc (7*n+3*l), Nat.add_assoc (7*n+3*l),
      Nat.add_assoc (u+K), Nat.add_comm (u+K),
      show 52*r = 16*r+36*r from factors 16 36 r,
      show 5*p = 4*p+p from Nat.succ_mul 4 p]
  repeat rw [Nat.add_assoc]
  rw [Nat.add_left_comm (2*s) p]

/-- The two incidence equations imply the bound before the group charges
    are distributed. All summands are natural numbers. -/
theorem raw_bound {E eta r e H h J n l u X L t C p s : Nat}
    (inc : E+(4*eta+(16*r+e)) = (H+h)+(2*J+((7*n+3*l)+(u+X))))
    (heavy : H+h ≤ 2*eta+L)
    (col : J+((12*n+(4*l+t))+C) = 26*r+(2*p+s)) :
    17*n+(5*l+2*t)+(2*C+e+p) ≤ 36*r+(5*p+2*s)+(u+(X+L)) := by
  have both := eliminate (edges inc heavy) (slots_twice col)
  have joined := Nat.add_le_add_right both p
  rw [debit, income] at joined
  exact cancel_prefix joined

end CopullParity

namespace CopullParity
open QldpcCongruentProof

def missing (g : Group) : Nat := if g.listed=0 then 1 else 0
def reserved (g : Group) : Nat :=
  if g.inside then g.size-g.listed+(if g.size=1 then 1 else 0) else 0

theorem credit_split (g : Group) :
    credit g = g.size + g.listed + 4*missing g + 2*reserved g := by
  cases g with
  | mk b h f j => cases b <;> cases f <;> rfl

theorem total_map (f g : Nat → Nat) (m : Nat) (eq : ∀ i, f i = g i) :
    total f m = total g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change total f m+f m=total g m+g m
    rw [ih,eq]

theorem credit_sum (g : Nat → Group) (m : Nat) :
    total (fun i => credit (g i)) m =
      total (fun i => (g i).size) m + total (fun i => (g i).listed) m +
      4*total (fun i => missing (g i)) m + 2*total (fun i => reserved (g i)) m := by
  have cmp := total_map (fun i => credit (g i))
    (fun i => (g i).size+(g i).listed+4*missing (g i)+2*reserved (g i))
    m (fun i => credit_split (g i))
  rw [cmp, total_add (fun i => (g i).size+(g i).listed+4*missing (g i))
    (fun i => 2*reserved (g i)), total_add (fun i => (g i).size+(g i).listed)
    (fun i => 4*missing (g i)), total_add (fun i => (g i).size) (fun i => (g i).listed),
    total_scale 4 (fun i => missing (g i)), total_scale 2 (fun i => reserved (g i))]

theorem provisions {u v gain lack used keep I z C extra : Nat}
    (add : lack ≤ gain) (use : used+keep ≤ I+z)
    (eq : 2*(u+v)+(2*gain+(I+z))+extra = C) :
    u+(4*lack+2*(used+keep)) ≤ 2*C := by
  have pay : u ≤ 2*(2*(u+v)) := by
    have inc : u+v ≤ 4*(u+v) := by
      rw [show 4*(u+v) = 3*(u+v)+(u+v) from Nat.succ_mul 3 (u+v)]
      exact Nat.le_add_left _ _
    rw [regroup]
    exact Nat.le_trans (Nat.le_add_right _ v) inc
  have fees := Nat.add_le_add (mono_scale 4 add) (mono_scale 2 use)
  have both := Nat.add_le_add pay fees
  have openC := mono_scale 2 (Nat.le_add_right (2*(u+v)+(2*gain+(I+z))) extra)
  rw [eq,distribute 2 (2*(u+v)),distribute 2 (2*gain),regroup 2 2 gain] at openC
  exact Nat.le_trans both openC

theorem arrange (p e lack used keep u : Nat) :
    u+(p+e+4*lack+2*used+2*keep) =
    u+(4*lack+2*(used+keep))+e+p := by
  rw [distribute, Nat.add_comm p e, Nat.add_comm (e+p) (4*lack),
      Nat.add_assoc (4*lack), Nat.add_comm (e+p) (2*used)]
  repeat rw [Nat.add_assoc]
  rw [Nat.add_comm p (2*keep), Nat.add_left_comm e (2*keep)]

/-- Reserve the unspent common singletons for the next change of basis. -/
theorem allocated (g : Nat → Group) (m : Nat) {u v e p I z C gain keep extra : Nat}
    (sizes : total (fun i => (g i).size) m = p)
    (listed : total (fun i => (g i).listed) m = e)
    (growth : total (fun i => missing (g i)) m ≤ gain)
    (single : total (fun i => reserved (g i)) m + keep ≤ I+z)
    (count : 2*(u+v)+(2*gain+(I+z))+extra = C) :
    u+(total (fun i => credit (g i)) m+2*keep) ≤ 2*C+e+p := by
  rw [credit_sum, sizes, listed, arrange]
  exact Nat.add_le_add_right (Nat.add_le_add_right (provisions growth single count) e) p

end CopullParity

namespace CopullParity
open QldpcCongruentProof

theorem spend {a b C u K price prev keep : Nat}
    (raw : a+C ≤ b+(u+K))
    (res : u+(price+2*keep) ≤ C)
    (pay : K ≤ price+2*prev) : a+2*keep ≤ b+2*prev := by
  have one := Nat.add_le_add_right pay (2*keep)
  rw [Nat.add_right_comm price (2*prev)] at one
  have two := Nat.add_le_add_left one u
  rw [← Nat.add_assoc u (price+2*keep)] at two
  have three := Nat.le_trans two (Nat.add_le_add_right res (2*prev))
  have four := Nat.add_le_add_right raw (2*keep)
  rw [Nat.add_assoc b, Nat.add_assoc u K, Nat.add_comm a C, Nat.add_assoc C] at four
  have five := Nat.le_trans four (Nat.add_le_add_left three b)
  rw [Nat.add_left_comm b C] at five
  exact cancel_prefix five

theorem balance {a b prev keep x y n : Nat}
    (raw : a+2*keep ≤ b+2*prev) (before : prev+x=n) (after : keep+y=n) :
    a+2*x ≤ b+2*y := by
  have move := Nat.add_le_add_right (Nat.add_le_add_right raw (2*y)) (2*x)
  rw [Nat.add_assoc a (2*keep), Nat.add_right_comm (b+2*prev),
      Nat.add_assoc b (2*prev), ← distribute, ← distribute, before, after,
      Nat.add_comm a (2*n), Nat.add_comm b (2*n),
      Nat.add_assoc (2*n), Nat.add_assoc (2*n)] at move
  exact cancel_prefix move

/-- At the start of a change, unused and rest partition the sites.
    The unused sites are the credit from the previous change. -/
structure Basis where
  rows : Nat
  triples : Nat
  excess : Nat
  unused : Nat
  rest : Nat

def fuel (q : Basis) : Nat := 5*q.triples+2*q.excess+2*q.rest

structure Fits (n : Nat) (q : Basis) : Prop where
  triples : q.triples ≤ q.rows
  excess : q.excess ≤ 4*q.rows
  split : q.unused + q.rest = n

theorem bounded {n : Nat} {q : Basis} (h : Fits n q) (size : q.rows ≤ n) :
    fuel q ≤ 15*n := by
  have a := mono_scale 5 (Nat.le_trans h.triples size)
  have b := mono_scale 2 (Nat.le_trans h.excess (mono_scale 4 size))
  have s := Nat.le_add_left q.rest q.unused
  rw [h.split] at s
  have all := Nat.add_le_add (Nat.add_le_add a b) (mono_scale 2 s)
  rw [regroup 2 4, ← factors, ← factors] at all
  exact all

end CopullParity

namespace CopullParity
open QldpcCongruentProof

/-- Finite obligations for one change of basis. The incidence equations,
    heavy-column bound, coverage, sizes, dimension gain and common
    singletons are supplied by the combinatorial construction. -/
def Entry (n : Nat) (a b : Basis) (g : Nat → Group) (v : Nat → Nat) (m : Nat) : Prop :=
  ∃ E eta e H h J u X L C w gain I z extra : Nat,
    E+(4*eta+(16*a.rows+e)) = (H+h)+(2*J+((7*n+3*a.triples)+(u+X))) ∧
    H+h ≤ 2*eta+L ∧
    J+((12*n+(4*a.triples+a.excess))+C) = 26*a.rows+(2*b.triples+b.excess) ∧
    X+L ≤ total v m ∧
    total (fun i => (g i).size) m = b.triples ∧
    total (fun i => (g i).listed) m = e ∧
    total (fun i => missing (g i)) m ≤ gain ∧
    total (fun i => reserved (g i)) m + b.unused ≤ I+z ∧
    2*(u+w)+(2*gain+(I+z))+extra = C

theorem one_change {n m : Nat} {a b : Basis} {g : Nat → Group} {v : Nat → Nat}
    (fa : Fits n a) (fb : Fits n b) (data : Entry n a b g v m)
    (cost : total v m ≤ total (fun i => credit (g i)) m + 2*a.unused) :
    17*n+fuel a ≤ 36*a.rows+fuel b := by
  obtain ⟨E,eta,e,H,h,J,u,X,L,C,w,gain,I,z,extra,inc,heavy,col,hits,sizes,
    listed,growth,single,count⟩ := data
  have raw := raw_bound inc heavy col
  have res := allocated g m sizes listed growth single count
  have paid := spend raw res (Nat.le_trans hits cost)
  have last := balance paid fa.split fb.split
  rw [Nat.add_assoc (17*n), Nat.add_assoc (36*a.rows)] at last
  exact last

theorem audit {n k : Nat} (a : Nat → Basis)
    (dim : ∀ i, ((a i).rows+(a (i+1)).rows)+k=n)
    (fit : ∀ i, Fits n (a i))
    (step : ∀ i, 17*n+fuel (a i) ≤ 36*(a i).rows+fuel (a (i+1))) :
    18*k ≤ n := by
  have limit : ∀ i, fuel (a i) ≤ 15*n := by
    intro i
    have first := Nat.le_add_right (a i).rows (a (i+1)).rows
    have sum := Nat.le_add_right ((a i).rows+(a (i+1)).rows) k
    rw [dim i] at sum
    exact bounded (fit i) (Nat.le_trans first sum)
  exact orbit_rate (fun i => (a i).rows) (fun i => fuel (a i)) dim limit step

/-- No machine size assumption in the natural number statement. -/
theorem natural_rate {n k : Nat} (a : Nat → Basis) (g : Nat → Nat → Group)
    (v : Nat → Nat → Nat) (m : Nat → Nat)
    (dim : ∀ i, ((a i).rows+(a (i+1)).rows)+k=n)
    (fit : ∀ i, Fits n (a i))
    (data : ∀ i, Entry n (a i) (a (i+1)) (g i) (v i) (m i))
    (valid : ∀ i j, j < m i → allowed (g i j) (v i j))
    (prev : ∀ i, siteCount (g i) (m i) ≤ (a i).unused) : 18*k ≤ n := by
  apply audit a dim fit
  intro i
  apply one_change (fit i) (fit (i+1)) (data i)
  have pay := groups_cost (g i) (v i) (m i) (valid i)
  exact Nat.le_trans pay (Nat.add_le_add_left (mono_scale 2 (prev i)) _)

end CopullParity

namespace CopullParity
open QldpcCongruentProof

theorem meter_trace (g : Nat → Group) (m : Nat) :
    meter g m = wordTrace 0 (fun i => bit (g i).inside)
      (fun i => bit ((g i).size == 1)) (fun i => bit ((g i).listed == 1))
      (fun i => bit ((g i).spare == 2)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change meter g m + signal (g m) = _
    rw [ih]
    rfl

theorem site_bound (g : Nat → Group) (m : Nat) : siteCount g m ≤ m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    change siteCount g m + pulse (rare (g m)) ≤ m+1
    cases rare (g m) with
    | false => exact Nat.le.step ih
    | true => exact Nat.succ_le_succ ih

/-- Two consecutive readings suffice to recover the event at the one new site. -/
theorem recover (g : Nat → Group) (i : Nat) (room : i+1 < UInt64.size) :
    (meter g (i+1)).toNat = (meter g i).toNat+1 ↔ rare (g i) = true := by
  have large := Nat.lt_of_le_of_lt (site_bound g (i+1)) room
  have small := Nat.lt_of_le_of_lt (site_bound g i) (Nat.lt_trans (Nat.lt_succ_self i) room)
  rw [read_meter g (i+1) large, read_meter g i small]
  change siteCount g i + pulse (rare (g i)) = siteCount g i+1 ↔ rare (g i) = true
  cases rare (g i) with
  | true => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | false =>
    constructor
    · intro eq
      exact False.elim (Nat.not_succ_le_self (siteCount g i) (Nat.le_of_eq eq.symm))
    · intro bad
      exact Bool.noConfusion bad

/-- The measured counts can be compared with the retained credits instead
    of evaluating the sums of indicators. The only size restriction on the
    measurement is the number of groups at one change. -/
theorem measured_rate {n k : Nat} (a : Nat → Basis) (g : Nat → Nat → Group)
    (v : Nat → Nat → Nat) (m : Nat → Nat)
    (dim : ∀ i, ((a i).rows+(a (i+1)).rows)+k=n)
    (fit : ∀ i, Fits n (a i))
    (data : ∀ i, Entry n (a i) (a (i+1)) (g i) (v i) (m i))
    (valid : ∀ i j, j < m i → allowed (g i j) (v i j))
    (room : ∀ i, m i < UInt64.size)
    (paid : ∀ i, (meter (g i) (m i)).toNat ≤ (a i).unused) : 18*k ≤ n := by
  apply audit a dim fit
  intro i
  apply one_change (fit i) (fit (i+1)) (data i)
  have size := Nat.lt_of_le_of_lt (site_bound (g i) (m i)) (room i)
  have bill := physical_cost (g i) (v i) (m i) (valid i) size
  exact Nat.le_trans bill (Nat.add_le_add_left (mono_scale 2 (paid i)) _)

end CopullParity

namespace CopullParity
open QldpcCongruentProof

/-- Adjacent strict thresholds distinguish one unsigned input value. -/
def one (x : UInt64) : Bool := toggle (decide (x < 1)) (decide (x < 2))
def two (x : UInt64) : Bool := toggle (decide (x < 2)) (decide (x < 3))

theorem one_exact (x : UInt64) : one x = (x.toNat == 1) := by
  change toggle (decide (x.toNat < 1)) (decide (x.toNat < 2)) = (x.toNat == 1)
  cases x.toNat with
  | zero => rfl
  | succ x => cases x <;> rfl

theorem two_exact (x : UInt64) : two x = (x.toNat == 2) := by
  change toggle (decide (x.toNat < 2)) (decide (x.toNat < 3)) = (x.toNat == 2)
  cases x.toNat with
  | zero => rfl
  | succ x =>
    cases x with
    | zero => rfl
    | succ y => cases y <;> rfl

def decoded (p h f r : UInt64) : Group := ⟨flag p,h.toNat,f.toNat,r.toNat⟩

def readEvent (p h f r : UInt64) : UInt64 :=
  rareSite p (bit (one h)) (bit (one f)) (bit (two r))

def rawStep (s p h f r : UInt64) : UInt64 := s+readEvent p h f r

theorem raw_step (s p h f r : UInt64) :
    rawStep s p h f r = s+rareSite p (bit (one h)) (bit (one f)) (bit (two r)) := rfl

theorem event_exact (p h f r : UInt64) :
    readEvent p h f r = signal (decoded p h f r) := by
  unfold readEvent
  rw [ports, flag_bit, flag_bit, flag_bit, one_exact, one_exact, two_exact, signal_exact]
  rfl

def readGroups (p h f r : Nat → UInt64) (i : Nat) : Group :=
  decoded (p i) (h i) (f i) (r i)

def reading (s : UInt64) (p h f r : Nat → UInt64) : Nat → UInt64
  | 0 => s
  | i+1 => rawStep (reading s p h f r i) (p i) (h i) (f i) (r i)

theorem raw_exact (s : UInt64) (p h f r : Nat → UInt64) (m : Nat) :
    (reading s p h f r m).toNat = modular s.toNat
      (fun i => rare (readGroups p h f r i)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [reading, rawStep, UInt64.toNat_add, ih, event_exact, signal_exact, bit_value]
    rfl

theorem raw_meter (p h f r : Nat → UInt64) (m : Nat) :
    reading 0 p h f r m = meter (readGroups p h f r) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [reading,rawStep,ih,event_exact]
    rfl

end CopullParity

namespace CopullParity
open QldpcCongruentProof

/-- Preserve a prior failure. A new failure is a charge greater than
    the reserve read at this change of basis. -/
def mark (prior charge reserve : UInt64) : UInt64 :=
  if reserve < charge then 1 else prior

def status (prior : UInt64) (bill pool : Nat → UInt64) : Nat → UInt64
  | 0 => prior
  | i+1 => mark (status prior bill pool i) (bill i) (pool i)

theorem no_mark (s a b : UInt64) :
    mark s a b = 0 ↔ s=0 ∧ a.toNat ≤ b.toNat := by
  unfold mark
  split
  · rename_i h
    constructor
    · intro bad
      exact False.elim ((by decide : (1:UInt64) ≠ 0) bad)
    · intro bad
      exact False.elim (Nat.not_le_of_gt h bad.2)
  · rename_i h
    exact ⟨fun eq => ⟨eq,Nat.le_of_not_gt h⟩,fun p => p.1⟩

theorem no_marks (s : UInt64) (bill pool : Nat → UInt64) (m : Nat) :
    status s bill pool m = 0 ↔ s=0 ∧ ∀ i, i<m → (bill i).toNat ≤ (pool i).toNat := by
  induction m with
  | zero =>
    exact ⟨fun h => ⟨h,fun i hi => False.elim (Nat.not_succ_le_zero _ hi)⟩,fun h => h.1⟩
  | succ m ih =>
    rw [status]
    constructor
    · intro good
      obtain ⟨before,last⟩ := (no_mark _ _ _).mp good
      obtain ⟨first,lower⟩ := ih.mp before
      refine ⟨first,?_⟩
      intro i hi
      cases Nat.lt_or_ge i m with
      | inl earlier => exact lower i earlier
      | inr later =>
        have eq := Nat.le_antisymm (Nat.le_of_succ_le_succ hi) later
        rw [eq]
        exact last
    · intro good
      apply (no_mark _ _ _).mpr
      exact ⟨ih.mpr ⟨good.1,fun i hi => good.2 i (Nat.le.step hi)⟩,
          good.2 m (Nat.le_refl _)⟩

/-- An entire sequence of word measurements. -/
def bills (p h f r : Nat → Nat → UInt64) (m : Nat → Nat) (i : Nat) : UInt64 :=
  reading 0 (p i) (h i) (f i) (r i) (m i)

theorem agreement (p h f r : Nat → Nat → UInt64) (m : Nat → Nat) (i : Nat) :
    bills p h f r m i = meter (readGroups (p i) (h i) (f i) (r i)) (m i) :=
  raw_meter _ _ _ _ _

end CopullParity

namespace CopullParity
open QldpcCongruentProof

/-- An explicit finite observation horizon suffices for arbitrary bounded
    natural potentials, without assuming periodicity. -/
theorem finite_drop {cap : Nat} (f : Nat → Nat)
    (limit : ∀ i, i ≤ 2*cap+2 → f i ≤ cap) :
    ∃ i, i+1 < 2*cap+2 ∧ f (i+2) ≤ f i := by
  let g := fun i => if i ≤ 2*cap+2 then f i else 0
  have above : ∀ i, g i ≤ cap := by
    intro i
    unfold g
    split
    · exact limit i (by assumption)
    · exact Nat.zero_le _
  obtain ⟨d,left,bound⟩ := descent g cap above 0
  have last : 2*d+2 ≤ 2*cap+2 := Nat.add_le_add_right (mono_scale 2 left) 2
  have early := Nat.le_trans (Nat.le_add_right (2*d) 2) last
  unfold g at bound
  rw [Nat.zero_add, ite_eq_left last, ite_eq_left early] at bound
  exact ⟨2*d,last,bound⟩

def horizon (n : Nat) : Nat := 2*(15*n)+2

theorem finite_audit {n k : Nat} (a : Nat → Basis)
    (dim : ∀ i, i<horizon n → ((a i).rows+(a (i+1)).rows)+k=n)
    (fit : ∀ i, i≤horizon n → Fits n (a i))
    (step : ∀ i, i<horizon n → 17*n+fuel (a i) ≤ 36*(a i).rows+fuel (a (i+1))) :
    18*k ≤ n := by
  have size : ∀ i, i≤horizon n → (a i).rows ≤ n := by
    intro i hi
    cases i with
    | zero =>
      have s := Nat.le_add_right ((a 0).rows+(a 1).rows) k
      rw [dim 0 (Nat.zero_lt_succ _)] at s
      exact Nat.le_trans (Nat.le_add_right _ _) s
    | succ i =>
      have s := Nat.le_add_right ((a i).rows+(a (i+1)).rows) k
      rw [dim i hi] at s
      exact Nat.le_trans (Nat.le_add_left _ _) s
  have lim : ∀ i, i ≤ horizon n → fuel (a i) ≤ 15*n :=
    fun i hi => bounded (fit i hi) (size i hi)
  obtain ⟨i,last,dip⟩ := finite_drop (cap:=15*n) (fun j => fuel (a j)) lim
  have first : i < horizon n := Nat.le_of_succ_le last
  have join := compose Nat.add_assoc Nat.add_comm
      (fun p c => Nat.add_le_add_left p c) Nat.le_trans (step i first) (step (i+1) last)
  have both := Nat.le_trans join (Nat.add_le_add_left dip (36*(a i).rows+36*(a (i+1)).rows))
  rw [Nat.add_comm _ (fuel (a i)), Nat.add_comm _ (fuel (a i))] at both
  exact rate (dim i first) (cancel_prefix both)

end CopullParity

namespace CopullParity
open QldpcCongruentProof

/-- Raw integer ports and the physical reserve are evaluated only for a
    finite window of 30n+2 changes. Longer continuations are unrestricted.
    The supply, incidence, and occupancy obligations remain explicit. -/
theorem finite_rate {n k : Nat} (a : Nat → Basis)
    (p h f r : Nat → Nat → UInt64) (v : Nat → Nat → Nat)
    (m : Nat → Nat) (pool : Nat → UInt64)
    (dim : ∀ i, i<horizon n → ((a i).rows+(a (i+1)).rows)+k=n)
    (fit : ∀ i, i≤horizon n → Fits n (a i))
    (data : ∀ i, i<horizon n → Entry n (a i) (a (i+1))
      (readGroups (p i) (h i) (f i) (r i)) (v i) (m i))
    (valid : ∀ i, i<horizon n → ∀ j, j<m i →
      allowed (decoded (p i j) (h i j) (f i j) (r i j)) (v i j))
    (room : ∀ i, i<horizon n → m i < UInt64.size)
    (cap : ∀ i, i<horizon n → (pool i).toNat = (a i).unused)
    (clean : status 0 (bills p h f r m) pool (horizon n) = 0) : 18*k ≤ n := by
  apply finite_audit a dim fit
  intro i hi
  have within := (no_marks _ _ _ _).mp clean
  have paid := within.2 i hi
  rw [agreement,cap i hi] at paid
  apply one_change (fit i (Nat.le_of_lt hi)) (fit (i+1) hi) (data i hi)
  let g := readGroups (p i) (h i) (f i) (r i)
  have size := Nat.lt_of_le_of_lt (site_bound g (m i)) (room i hi)
  have cost := physical_cost g (v i) (m i) (valid i hi) size
  exact Nat.le_trans cost (Nat.add_le_add_left (mono_scale 2 paid) _)

end CopullParity

namespace CopullParity
open QldpcCongruentProof

def fitsWord (x y : UInt64) : Bool := if y < x then false else true

def shapeWord (h f r : UInt64) : Bool :=
  (fitsWord 1 h && fitsWord f h) &&
    ((fitsWord h 3 && fitsWord r 3) && fitsWord (h+r) 3)

def capacityWord (h f r v : UInt64) : Bool :=
  fitsWord v 12 && fitsWord (v+f) (3*r+h)

def insideWord (h f r v : UInt64) : Bool :=
  shapeWord h f r && capacityWord h f r v

def outsideWord (f v : UInt64) : Bool :=
  if f < 1 then fitsWord v 3 else fitsWord v 0

def groupWord (p h f r v : UInt64) : Bool :=
  if flag p then insideWord h f r v else outsideWord f v

theorem conjunction (a b : Bool) : (a && b) = true ↔ a=true ∧ b=true := by
  cases a <;> cases b <;> decide

theorem fits_truth (x y : UInt64) :
    fitsWord x y = true ↔ x.toNat ≤ y.toNat := by
  unfold fitsWord
  split
  · rename_i h
    constructor
    · intro bad
      exact Bool.noConfusion bad
    · intro le
      exact False.elim (Nat.not_le_of_gt h le)
  · rename_i h
    exact ⟨fun _ => Nat.le_of_not_gt h,fun _ => rfl⟩

theorem safe_add {x y : UInt64} (a : x.toNat ≤ 12) (b : y.toNat ≤ 3) :
    (x+y).toNat = x.toNat+y.toNat := by
  rw [UInt64.toNat_add]
  exact small_word _ (Nat.lt_of_le_of_lt (Nat.add_le_add a b) (by decide))

theorem safe_capacity {h r : UInt64} (rh : h.toNat ≤ 3) (rr : r.toNat ≤ 3) :
    (3*r+h).toNat = 3*r.toNat+h.toNat := by
  have bound : 3*r.toNat ≤ 12 := Nat.le_trans (mono_scale 3 rr) (by decide)
  have exact3 : (3*r).toNat = 3*r.toNat := by
    rw [UInt64.toNat_mul]
    exact small_word _ (Nat.lt_of_le_of_lt bound (by decide))
  rw [safe_add (x:=3*r) (by rw [exact3]; exact bound) rh,exact3]

def shaped (h f r : UInt64) : Prop :=
  1 ≤ h.toNat ∧ f.toNat ≤ h.toNat ∧ h.toNat+r.toNat ≤ 3

theorem shape_truth (h f r : UInt64) : shapeWord h f r = true ↔ shaped h f r := by
  unfold shapeWord
  constructor
  · intro test
    obtain ⟨left,right⟩ := (conjunction _ _).mp test
    obtain ⟨a,b⟩ := (conjunction _ _).mp left
    obtain ⟨pre,post⟩ := (conjunction _ _).mp right
    obtain ⟨h₀,r₀⟩ := (conjunction _ _).mp pre
    have hh : h.toNat ≤ 3 := (fits_truth _ _).mp h₀
    have rr : r.toNat ≤ 3 := (fits_truth _ _).mp r₀
    have slots : (h+r).toNat ≤ 3 := (fits_truth _ _).mp post
    rw [safe_add (Nat.le_trans hh (by decide)) rr] at slots
    exact ⟨(fits_truth _ _).mp a,(fits_truth _ _).mp b,slots⟩
  · intro valid
    obtain ⟨a,b,slots⟩ := valid
    have hh := Nat.le_trans (Nat.le_add_right h.toNat r.toNat) slots
    have rr := Nat.le_trans (Nat.le_add_left r.toNat h.toNat) slots
    have sum : (h+r).toNat ≤ 3 := by
      rw [safe_add (Nat.le_trans hh (by decide)) rr]
      exact slots
    apply (conjunction _ _).mpr
    exact ⟨(conjunction _ _).mpr ⟨(fits_truth _ _).mpr a,(fits_truth _ _).mpr b⟩,
      (conjunction _ _).mpr ⟨(conjunction _ _).mpr
        ⟨(fits_truth _ _).mpr hh,(fits_truth _ _).mpr rr⟩,(fits_truth _ _).mpr sum⟩⟩

end CopullParity

namespace CopullParity
open QldpcCongruentProof

theorem capacity_truth (h f r v : UInt64) (shape : shaped h f r) :
    capacityWord h f r v = true ↔ v.toNat ≤ 3*r.toNat+(h.toNat-f.toNat) := by
  obtain ⟨_,sub,slots⟩ := shape
  have hh := Nat.le_trans (Nat.le_add_right h.toNat r.toNat) slots
  have rr := Nat.le_trans (Nat.le_add_left r.toNat h.toNat) slots
  have ff := Nat.le_trans sub hh
  have cap := safe_capacity hh rr
  have goal : 3*r.toNat+(h.toNat-f.toNat)+f.toNat = 3*r.toNat+h.toNat := by
    rw [Nat.add_assoc,restore _ _ sub]
  constructor
  · intro test
    obtain ⟨a,b⟩ := (conjunction _ _).mp test
    have low : v.toNat ≤ 12 := (fits_truth _ _).mp a
    have ok := (fits_truth _ _).mp b
    change (v+f).toNat ≤ (3*r+h).toNat at ok
    rw [safe_add low ff, cap, ← goal, Nat.add_comm v.toNat f.toNat,
        Nat.add_comm (3*r.toNat+(h.toNat-f.toNat)) f.toNat] at ok
    exact cancel_prefix ok
  · intro ok
    have rest := Nat.le_trans (Nat.sub_le h.toNat f.toNat) hh
    have low : v.toNat ≤ 12 := Nat.le_trans ok (Nat.add_le_add (mono_scale 3 rr) rest)
    have exactSum : (v+f).toNat ≤ (3*r+h).toNat := by
      rw [safe_add low ff, cap, ← goal]
      exact Nat.add_le_add_right ok _
    exact (conjunction _ _).mpr ⟨(fits_truth _ _).mpr low,(fits_truth _ _).mpr exactSum⟩

theorem inner_test (h f r v : UInt64) :
    insideWord h f r v = true ↔
      1 ≤ h.toNat ∧ f.toNat ≤ h.toNat ∧ h.toNat+r.toNat ≤ 3 ∧
        v.toNat ≤ 3*r.toNat+(h.toNat-f.toNat) := by
  constructor
  · intro test
    obtain ⟨a,b⟩ := (conjunction _ _).mp test
    have good := (shape_truth _ _ _).mp a
    exact ⟨good.1,good.2.1,good.2.2,(capacity_truth _ _ _ _ good).mp b⟩
  · intro bound
    obtain ⟨a,b,c,d⟩ := bound
    have good : shaped h f r := ⟨a,b,c⟩
    exact (conjunction _ _).mpr
      ⟨(shape_truth _ _ _).mpr good,(capacity_truth _ _ _ _ good).mpr d⟩

theorem outer_test (f v : UInt64) :
    outsideWord f v = true ↔ v.toNat ≤ (if f.toNat=0 then 3 else 0) := by
  change (if f.toNat < 1 then fitsWord v 3 else fitsWord v 0) = true ↔ _
  cases f.toNat with
  | zero => exact fits_truth v 3
  | succ f => exact fits_truth v 0

theorem word_valid (p h f r v : UInt64) :
    groupWord p h f r v = true ↔ allowed (decoded p h f r) v.toNat := by
  unfold groupWord decoded allowed
  cases flag p with
  | false => exact outer_test f v
  | true => exact inner_test h f r v

end CopullParity

namespace CopullParity
open QldpcCongruentProof

/-- A nonzero result rejects the group. -/
def rejectWord (p h f r v : UInt64) : UInt64 := if groupWord p h f r v then 0 else 1

def nextFailure (s p h f r v : UInt64) : UInt64 :=
  mark s (rejectWord p h f r v) 0

def checkPlaces (s : UInt64) (p h f r v : Nat → UInt64) : Nat → UInt64
  | 0 => s
  | j+1 => nextFailure (checkPlaces s p h f r v j) (p j) (h j) (f j) (r j) (v j)

theorem check_step (s p h f r v : UInt64) :
    nextFailure s p h f r v = mark s (if groupWord p h f r v then 0 else 1) 0 := rfl

theorem single_pass (s p h f r v : UInt64) :
    nextFailure s p h f r v = 0 ↔ s=0 ∧ allowed (decoded p h f r) v.toNat := by
  rw [check_step]
  have yes := word_valid p h f r v
  cases test : groupWord p h f r v with
  | false =>
    constructor
    · intro bad
      exact False.elim ((by decide : (1:UInt64) ≠ 0) bad)
    · intro bad
      exact Bool.noConfusion (test.symm.trans (yes.mpr bad.2))
  | true =>
    exact ⟨fun ok => ⟨ok,yes.mp test⟩,fun ok => ok.1⟩

theorem all_places (s : UInt64) (p h f r v : Nat → UInt64) (m : Nat) :
    checkPlaces s p h f r v m = 0 ↔ s=0 ∧
      ∀ j, j<m → allowed (readGroups p h f r j) (v j).toNat := by
  induction m with
  | zero =>
    exact ⟨fun ok => ⟨ok,fun _ bad => False.elim (Nat.not_succ_le_zero _ bad)⟩,
      fun ok => ok.1⟩
  | succ m ih =>
    rw [checkPlaces]
    constructor
    · intro good
      obtain ⟨before,last⟩ := (single_pass _ _ _ _ _ _).mp good
      obtain ⟨initial,all⟩ := ih.mp before
      refine ⟨initial,?_⟩
      intro j hj
      cases Nat.lt_or_ge j m with
      | inl smaller => exact all j smaller
      | inr higher =>
        rw [Nat.le_antisymm (Nat.le_of_succ_le_succ hj) higher]
        exact last
    · intro good
      exact (single_pass _ _ _ _ _ _).mpr
        ⟨ih.mpr ⟨good.1,fun j hj => good.2 j (Nat.le.step hj)⟩,
          good.2 m (Nat.le_refl _)⟩

end CopullParity

namespace CopullParity
open QldpcCongruentProof

/-- One flag carries all failures. For each basis, reset the charge counter,
    process its groups and compare the final count against the reserve. -/
def review (s : UInt64) (p h f r v : Nat → Nat → UInt64)
    (m : Nat → Nat) (pool : Nat → UInt64) : Nat → UInt64
  | 0 => s
  | i+1 => mark (checkPlaces (review s p h f r v m pool i)
      (p i) (h i) (f i) (r i) (v i) (m i)) (bills p h f r m i) (pool i)

def localBill (p h f r v : Nat → Nat → UInt64) (m : Nat → Nat) (i : Nat) : Prop :=
  ∀ j, j<m i → allowed (decoded (p i j) (h i j) (f i j) (r i j)) (v i j).toNat

theorem review_truth (s : UInt64) (p h f r v : Nat → Nat → UInt64)
    (m : Nat → Nat) (pool : Nat → UInt64) (len : Nat) :
    review s p h f r v m pool len = 0 ↔
      status s (bills p h f r m) pool len = 0 ∧
        ∀ i, i<len → localBill p h f r v m i := by
  induction len with
  | zero =>
    exact ⟨fun ok => ⟨ok,fun _ bad => False.elim (Nat.not_succ_le_zero _ bad)⟩,
      fun ok => ok.1⟩
  | succ n ih =>
    rw [review,status]
    constructor
    · intro ok
      obtain ⟨groups,last⟩ := (no_mark _ _ _).mp ok
      obtain ⟨before,now⟩ := (all_places _ _ _ _ _ _ _).mp groups
      obtain ⟨count,localOk⟩ := ih.mp before
      refine ⟨(no_mark _ _ _).mpr ⟨count,last⟩,?_⟩
      intro i hi
      cases Nat.lt_or_ge i n with
      | inl smaller => exact localOk i smaller
      | inr higher =>
        rw [Nat.le_antisymm (Nat.le_of_succ_le_succ hi) higher]
        exact now
    · intro ok
      obtain ⟨count,last⟩ := (no_mark _ _ _).mp ok.1
      have prior := ih.mpr ⟨count,fun i hi => ok.2 i (Nat.le.step hi)⟩
      apply (no_mark _ _ _).mpr
      exact ⟨(all_places _ _ _ _ _ _ _).mpr ⟨prior,ok.2 n (Nat.le_refl _)⟩,last⟩

/-- The arithmetic conclusion from finite incidence data and a successful
    word-level review. The group inequalities are checked by the review. -/
theorem reviewed_rate {n k : Nat} (a : Nat → Basis)
    (p h f r v : Nat → Nat → UInt64) (m : Nat → Nat) (pool : Nat → UInt64)
    (dim : ∀ i, i<horizon n → ((a i).rows+(a (i+1)).rows)+k=n)
    (fit : ∀ i, i≤horizon n → Fits n (a i))
    (data : ∀ i, i<horizon n → Entry n (a i) (a (i+1))
      (readGroups (p i) (h i) (f i) (r i)) (fun j => (v i j).toNat) (m i))
    (room : ∀ i, i<horizon n → m i < UInt64.size)
    (cap : ∀ i, i<horizon n → (pool i).toNat = (a i).unused)
    (clean : review 0 p h f r v m pool (horizon n) = 0) : 18*k ≤ n := by
  obtain ⟨paid,well⟩ := (review_truth _ _ _ _ _ _ _ _ _).mp clean
  exact finite_rate a p h f r (fun i j => (v i j).toNat) m pool dim fit data well room cap paid

end CopullParity
