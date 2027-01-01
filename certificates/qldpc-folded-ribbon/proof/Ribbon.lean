set_option genInjectivity false
/- SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
   Natsuki Yamaguchi · Copull
   https://copull.ai
   https://github.com/copull-ai/proofs

   A symplectic alphabet for unsigned Pauli supports. -/

namespace QldpcCongruentProof
namespace Grid

/- x is the absolute change of 2u+v, y the absolute change of v.
   In the equilateral grid the squared length is reported in quarters.
   In the rational grid it is reported in millionths. -/

theorem small {x m : Nat} (h : x < m) : x % m = x := by
  cases x with
  | zero => rfl
  | succ x =>
    change (if m ≤ x+1 then _ else _) = _
    split
    · exact False.elim (Nat.not_le_of_gt h (by assumption))
    · rfl

theorem sum (a b : UInt64) {u v : Nat}
    (ha : a.toNat ≤ u) (hb : b.toNat ≤ v) (lt : u+v < 2 ^ 64) :
    (a+b).toNat = a.toNat+b.toNat :=
  (UInt64.toNat_add a b).trans (small (Nat.lt_of_le_of_lt (Nat.add_le_add ha hb) lt))

end Grid
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Cover

/- Absolute values of the two diagonal coordinates of a midpoint
   step are (0,0), (1,1), (2,0), or (0,2). A shared tree edge
   contributes once to each objective, in either orientation. -/

theorem half {a b : Nat} (h : a+a ≤ b+b) : a ≤ b := by
  apply Nat.le_of_not_gt
  intro small
  exact Nat.not_le_of_gt (Nat.add_lt_add small small) h

end Cover
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Ribbon

/- A spanning tree can be ordered in any way. The two projections are
   the absolute displacements in the two diagonal coordinates. -/
class Charges (E : Type) where
  cost : Bool → E → Nat
  joint : ∀ e, cost true e + cost false e ≤ 2

def spent {E : Type} [Charges E] (s : Bool) : List E → Nat
  | [] => 0
  | e::t => spent s t + Charges.cost s e

theorem sharing {E : Type} [Charges E] (t : List E) :
    spent true t + spent false t ≤ t.length + t.length := by
  induction t with
  | nil => exact Nat.le_refl _
  | cons e t ih =>
    rw [spent, spent, List.length_cons, Nat.add_add_add_comm,
        Nat.add_add_add_comm t.length 1 t.length 1]
    exact Nat.add_le_add ih (Charges.joint e)

theorem lowSide {E : Type} [Charges E] (t : List E) :
    ∃ s, spent s t ≤ t.length := by
  by_cases h : spent true t ≤ t.length
  · exact ⟨true,h⟩
  · refine ⟨false,Nat.le_of_not_gt ?_⟩
    intro bad
    exact Nat.not_le_of_gt (Nat.add_lt_add (Nat.lt_of_not_ge h) bad) (sharing t)

/- A chord closed along tree edges winds by (a i, (a+1) j).
   The integer magnitudes i,j have the same parity. The two flags give
   the horizontal sign and whether the two signs agree. -/
structure Turn where
  p : Nat
  q : Nat
  r : Nat
  right : Bool
  rising : Bool

namespace Turn

def i (v : Turn) := v.p + v.p + v.r

def j (v : Turn) := v.q + v.q + v.r

def part (vertical positive : Bool) (v : Turn) : Nat :=
  if vertical then
    if (if v.rising then v.right else !v.right) == positive then v.j else 0
  else
    if v.right == positive then v.i else 0

def fits (a n : Nat) (budget : Bool → Nat) (v : Turn) : Prop :=
  a * v.i ≤ n ∧ (a+1) * v.j ≤ n ∧
  a * v.i + (a+1) * v.j ≤ budget v.rising + 2

theorem small {a p r n : Nat} (cap : a * (p+p+r) ≤ n) (lt : n < a+a) : p = 0 := by
  cases p with
  | zero => rfl
  | succ p =>
    have two : 2 ≤ (p+1)+(p+1)+r :=
      Nat.le_trans (Nat.add_le_add (Nat.succ_pos p) (Nat.succ_pos p))
        (Nat.le_add_right _ _)
    have h := Nat.le_trans (Nat.mul_le_mul_left a two) cap
    change 0+a+a ≤ n at h
    rw [Nat.zero_add] at h
    exact False.elim (Nat.not_le_of_gt lt h)

theorem collapse {a n : Nat} {s : Bool} {budget : Bool → Nat} {v : Turn}
    (cap : v.fits a n budget) (lt : n < a+a) (cheap : budget s + 1 ≤ n) :
    v.p = 0 ∧ v.q = 0 ∧ (v.rising = s → v.r = 0) := by
  have x := small cap.1 lt
  have y := small cap.2.1 (Nat.lt_of_lt_of_le lt
    (Nat.add_le_add (Nat.le_succ _) (Nat.le_succ _)))
  refine ⟨x,y,?_⟩
  intro same
  have z := cap.2.2
  rw [same] at z
  cases h : v.r with
  | zero => rfl
  | succ r =>
    have u : 1 ≤ v.i := by unfold i; rw [h]; exact Nat.succ_pos _
    have w : 1 ≤ v.j := by unfold j; rw [h]; exact Nat.succ_pos _
    have lo := Nat.add_le_add (Nat.mul_le_mul_left a u) (Nat.mul_le_mul_left (a+1) w)
    change (0+a)+(0+(a+1)) ≤ a*v.i + (a+1)*v.j at lo
    rw [Nat.zero_add, Nat.zero_add] at lo
    have hi : budget s + 2 < a+(a+1) :=
      Nat.lt_of_le_of_lt (Nat.succ_le_succ cheap) (Nat.succ_lt_succ lt)
    exact False.elim (Nat.not_le_of_gt hi (Nat.le_trans lo z))

theorem orientation {a n : Nat} {s : Bool} {budget : Bool → Nat} {v : Turn}
    (cap : v.fits a n budget) (lt : n < a+a) (cheap : budget s + 1 ≤ n)
    (b : Bool) : part false b v = part true (if s then !b else b) v := by
  obtain ⟨p,q,r,x,y⟩ := v
  obtain ⟨px,qy,zero⟩ := collapse cap lt cheap
  change p = 0 at px
  change q = 0 at qy
  cases px
  cases qy
  change y = s → r = 0 at zero
  by_cases h : y = s
  · cases zero h
    cases b <;> cases x <;> cases y <;> cases s <;> rfl
  · cases y <;> cases s <;> first | exact False.elim (h rfl) | cases x <;> cases b <;> rfl

end Turn

def tally (y b : Bool) : List Turn → Nat
  | [] => 0
  | v::l => tally y b l + v.part y b

def cancels (y : Bool) (l : List Turn) : Prop := tally y true l = tally y false l

def admissible (a n : Nat) (budget : Bool → Nat) : List Turn → Prop
  | [] => True
  | v::l => v.fits a n budget ∧ admissible a n budget l

theorem comparison {a n : Nat} {s : Bool} {budget : Bool → Nat} {l : List Turn}
    (legal : admissible a n budget l) (lt : n < a+a) (cheap : budget s + 1 ≤ n)
    (b : Bool) : tally false b l = tally true (if s then !b else b) l := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [tally,tally,ih legal.2,Turn.orientation legal.1 lt cheap b]

theorem alignment {a n : Nat} {s : Bool} {budget : Bool → Nat} {l : List Turn}
    (legal : admissible a n budget l) (lt : n < a+a) (cheap : budget s + 1 ≤ n) :
    cancels false l ↔ cancels true l := by
  unfold cancels
  rw [comparison legal lt cheap true,comparison legal lt cheap false]
  cases s
  · exact Iff.rfl
  · exact ⟨Eq.symm,Eq.symm⟩

theorem obstruction {E : Type} [Charges E] (a : Nat) (tree : List E) (l : List Turn)
    (legal : admissible a (tree.length+1) (fun s => spent s tree) l)
    (axis : ¬ (cancels false l ↔ cancels true l)) : a+a ≤ tree.length+1 := by
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨s,h⟩ := lowSide tree
  exact axis (alignment legal lt (Nat.succ_le_succ h))

end Ribbon
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Ribbon

/- For a step joining two distinct qubit centers, the two diagonal
   costs are (0,2), (1,1) or (2,0). Larger inputs share the last code.
   The counter reports 80 for all totals above 79. -/
def reverseCost (x : UInt64) : UInt64 :=
  if x < 1 then 2 else if x < 2 then 1 else 0

def accept (state x : UInt64) : UInt64 :=
  if state < 80 then
    if x < 1 then state
    else if x < 2 then state + 1
    else if state < 79 then state + 2 else 80
  else 80

def select (s : Bool) (x : UInt64) : UInt64 :=
  if s then x else reverseCost x

def reading (x : UInt64) : Nat := if x < 1 then 0 else if x < 2 then 1 else 2

def ceiling (x : Nat) : Nat := if x < 80 then x else 80

theorem unit (x : UInt64) : reading (select true x) + reading (select false x) = 2 := by
  change reading x + reading (reverseCost x) = 2
  unfold reverseCost
  by_cases a : x < 1
  · rw [ite_eq_left a, reading, ite_eq_left a]
    rfl
  · rw [ite_eq_right a, reading, ite_eq_right a]
    by_cases b : x < 2
    · rw [ite_eq_left b,ite_eq_left b]
      rfl
    · rw [ite_eq_right b,ite_eq_right b]
      rfl

theorem precise {n : Nat} (h : n ≤ 80) : ceiling n = n := by
  unfold ceiling
  by_cases k : n < 80
  · exact ite_eq_left k
  · rw [ite_eq_right k]
    exact Nat.le_antisymm (Nat.le_of_not_gt k) h

theorem full {n : Nat} (h : 80 ≤ n) : ceiling n = 80 := ite_eq_right (Nat.not_lt_of_ge h)

theorem shift (x y : Nat) : ceiling (ceiling x + y) = ceiling (x+y) := by
  by_cases k : x ≤ 80
  · rw [precise k]
  · have le := Nat.le_of_lt (Nat.lt_of_not_ge k)
    rw [full le,full (Nat.le_add_right 80 y),full (Nat.le_trans le (Nat.le_add_right x y))]

theorem exactStep (state x : UInt64) :
    (accept state x).toNat = ceiling (state.toNat + reading x) := by
  unfold accept
  by_cases a : state < 80
  · have low : state.toNat < 80 := a
    rw [ite_eq_left a,reading]
    by_cases b : x < 1
    · rw [ite_eq_left b,ite_eq_left b,Nat.add_zero,precise (Nat.le_of_lt low)]
    · rw [ite_eq_right b,ite_eq_right b]
      by_cases c : x < 2
      · rw [ite_eq_left c,ite_eq_left c,precise low,
            Grid.sum state 1 (Nat.le_of_lt low) (show (1:UInt64).toNat ≤ 1 from Nat.le_refl _) (by decide)]
        rfl
      · rw [ite_eq_right c,ite_eq_right c]
        by_cases z : state < 79
        · have e : state.toNat < 79 := z
          have cap : state.toNat+2 ≤ 80 := Nat.succ_le_succ e
          rw [ite_eq_left z,precise cap,
              Grid.sum state 2 (Nat.le_of_lt e) (show (2:UInt64).toNat ≤ 2 from Nat.le_refl _) (by decide)]
          rfl
        · have e : ¬state.toNat < 79 := z
          have cap : 80 ≤ state.toNat+2 :=
            Nat.le_of_lt (Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_of_not_gt e)))
          rw [ite_eq_right z,full cap]
          rfl
  · have large : ¬state.toNat < 80 := a
    rw [ite_eq_right a,full (Nat.le_trans (Nat.le_of_not_gt large) (Nat.le_add_right _ _))]
    rfl

def samples (u : Nat → UInt64) : Nat → List UInt64
  | 0 => []
  | t+1 => u t :: samples u t

def scan (s : Bool) (state : UInt64) : List UInt64 → UInt64
  | [] => accept state 0
  | x::xs => accept (scan s state xs) (select s x)

theorem clock (u : Nat → UInt64) (t : Nat) : (samples u t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg Nat.succ ih

end Ribbon
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Ribbon

instance slopes : Charges UInt64 where
  cost s x := reading (select s x)
  joint x := Nat.le_of_eq (unit x)

theorem word (s : Bool) (start : UInt64) (tree : List UInt64) :
    (scan s start tree).toNat = ceiling (start.toNat + spent s tree) := by
  induction tree with
  | nil => exact exactStep _ _
  | cons x t ih =>
    rw [scan,exactStep,ih,shift,spent,Nat.add_assoc]
    rfl

theorem allTime (s : Bool) (initial : UInt64) (u : Nat → UInt64) (t : Nat) :
    (scan s initial (samples u t)).toNat =
      ceiling (initial.toNat + spent s (samples u t)) :=
  word _ _ _

theorem minor (n : Nat) : ceiling n ≤ n := by
  by_cases small : n ≤ 80
  · rw [precise small]; exact Nat.le_refl _
  · have large := Nat.le_of_lt (Nat.lt_of_not_ge small)
    rw [full large]
    exact large

theorem lowReading (u : Nat → UInt64) (t : Nat) :
    ∃ s, (scan s 0 (samples u t)).toNat ≤ t := by
  obtain ⟨s,h⟩ := lowSide (samples u t)
  rw [clock] at h
  refine ⟨s,?_⟩
  rw [allTime]
  change ceiling (0+spent s (samples u t)) ≤ t
  rw [Nat.zero_add]
  exact Nat.le_trans (minor _) h

theorem projection (a t : Nat) (u : Nat → UInt64) (walk : List Turn)
    (legal : admissible a (t+1) (fun s => (scan s 0 (samples u t)).toNat) walk)
    (short : t+1 < a+a) : cancels false walk ↔ cancels true walk := by
  obtain ⟨s,h⟩ := lowReading u t
  exact alignment legal short (Nat.succ_le_succ h)

/- A physical projected walk induces a list of the windings of its
   successive chord closures. A traversal of a tree edge has zero
   winding. Contributions of the tree paths cancel on summation. -/
def axis (a w : Nat) : Prop :=
  ∃ (t : Nat) (u : Nat → UInt64) (walk : List Turn),
    t+1 ≤ w ∧ admissible a (t+1) (fun s => (scan s 0 (samples u t)).toNat) walk ∧
    ¬ (cancels false walk ↔ cancels true walk)

theorem lower (a w : Nat) (h : axis a w) : a+a ≤ w := by
  obtain ⟨t,u,l,h,fit,nonzero⟩ := h
  apply Nat.le_of_not_gt
  intro small
  exact nonzero (projection a t u l fit (Nat.lt_of_le_of_lt h small))

theorem line (s : Bool) (t : Nat) :
    spent s (samples (fun _ => 1) t) = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [samples,spent,ih]
    cases s <;> rfl

theorem straightRead (t : Nat) (h : t ≤ 80) (s : Bool) :
    (scan s 0 (samples (fun _ => 1) t)).toNat = t := by
  rw [allTime,line]
  change ceiling (0+t) = t
  rw [Nat.zero_add,precise h]

theorem limit (a w : Nat) (small : a < 40) :
    axis (a+1) w ↔ (a+1)+(a+1) ≤ w := by
  refine ⟨lower _ _,?_⟩
  intro h
  let v : Turn := ⟨1,0,0,true,true⟩
  refine ⟨a+(a+1),fun _ => 1,[v],?_,?_,?_⟩
  · rw [Nat.add_right_comm a (a+1) 1]
    exact h
  · refine ⟨⟨?_,?_,?_⟩,True.intro⟩
    · change 0+(a+1)+(a+1) ≤ a+(a+1)+1
      rw [Nat.zero_add,Nat.add_right_comm a (a+1) 1]
      exact Nat.le_refl _
    · exact Nat.zero_le _
    · have le : a+(a+1) ≤ 80 := Nat.add_le_add (Nat.le_of_lt small) small
      change 0+(a+1)+(a+1)+0 ≤ (scan true 0 (samples (fun _ => 1) (a+(a+1)))).toNat + 2
      rw [straightRead _ le]
      change 0+(a+1)+(a+1)+0 ≤ a+(a+1)+2
      rw [Nat.add_zero,Nat.zero_add,← Nat.add_right_comm a (a+1) 1]
      exact Nat.le_succ (a+(a+1)+1)
  · intro together
    have bad : (2:Nat) = 0 := together.mpr rfl
    cases bad

/- This predicate is an abstract necessary test for the existence
   of a charged loop on the rectangular double cover. The second
   alternative accounts for a displacement using both periods. -/
def crossing (a w : Nat) : Prop :=
  axis a w ∨ (a+a)+((a+1)+(a+1)) ≤ w+w

theorem threshold (a w : Nat) (small : a < 40) :
    crossing (a+1) w ↔ (a+1)+(a+1) ≤ w := by
  refine ⟨?_,fun h => Or.inl ((limit a w small).mpr h)⟩
  intro h
  cases h with
  | inl x => exact lower _ _ x
  | inr y =>
    exact Cover.half (Nat.le_trans (Nat.add_le_add (Nat.le_refl _)
      (Nat.add_le_add (Nat.le_succ _) (Nat.le_succ _))) y)

theorem shortPanel (w : Nat) : crossing 19 w ↔ 38 ≤ w := threshold 18 w (by decide)
theorem longPanel (w : Nat) : crossing 20 w ↔ 40 ≤ w := threshold 19 w (by decide)

end Ribbon
end QldpcCongruentProof
