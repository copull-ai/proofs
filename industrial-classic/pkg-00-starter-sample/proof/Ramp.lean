set_option genInjectivity false
namespace Ramp

def steer {α : Type} [LT α] [DecidableLT α]
    (rise fall : α → α) (x target : α) (up down : Bool) : α :=
  if x < target then cond up (rise x) x
  else if target < x then cond down (fall x) x
  else x

theorem preserve {α : Type} [LT α] [LE α] [DecidableLT α]
    (trans : ∀ {i j k : α}, i ≤ j → j ≤ k → i ≤ k)
    (rise fall : α → α)
    (higher : ∀ {i j : α}, i < j → i ≤ rise i ∧ rise i ≤ j)
    (lower : ∀ {i j : α}, i < j → i ≤ fall j ∧ fall j ≤ j)
    (lo hi x target : α) (up down : Bool)
    (hx : lo ≤ x ∧ x ≤ hi) (ht : lo ≤ target ∧ target ≤ hi) :
    lo ≤ steer rise fall x target up down ∧ steer rise fall x target up down ≤ hi := by
  unfold steer
  by_cases hu : x < target
  · rw [ite_eq_left hu]
    cases up
    · exact hx
    · exact ⟨trans hx.left (higher hu).left, trans (higher hu).right ht.right⟩
  · rw [ite_eq_right hu]
    by_cases hd : target < x
    · rw [ite_eq_left hd]
      cases down
      · exact hx
      · exact ⟨trans ht.left (lower hd).left, trans (lower hd).right hx.right⟩
    · rw [ite_eq_right hd]
      exact hx

def tick (x target : Nat) (up down : Bool) : Nat :=
  steer Nat.succ Nat.pred x target up down

end Ramp

namespace Ramp

theorem arrival (x target : Nat) (up down : Bool) :
    tick x target up down = target ↔
      x = target ∨ (up = true ∧ x.succ = target) ∨ (down = true ∧ target.succ = x) := by
  constructor
  · intro step
    unfold tick steer at step
    by_cases u : x < target
    · rw [ite_eq_left u] at step
      cases up
      · exact Or.inl step
      · exact Or.inr (Or.inl ⟨rfl, step⟩)
    · rw [ite_eq_right u] at step
      by_cases d : target < x
      · rw [ite_eq_left d] at step
        cases down
        · exact Or.inl step
        · exact Or.inr (Or.inr ⟨rfl, Eq.trans (congrArg Nat.succ (Eq.symm step))
            (Nat.succ_pred_eq_of_pos (Nat.zero_lt_of_lt d))⟩)
      · rw [ite_eq_right d] at step
        exact Or.inl step
  · intro h
    unfold tick steer
    cases h with
    | inl e =>
      subst target
      rw [ite_eq_right (Nat.lt_irrefl x), ite_eq_right (Nat.lt_irrefl x)]
    | inr e =>
      cases e with
      | inl u =>
        rw [← u.right, u.left, ite_eq_left (Nat.lt_succ_self x)]
        rfl
      | inr d =>
        rw [← d.right, d.left, ite_eq_right (Nat.lt_asymm (Nat.lt_succ_self target)),
          ite_eq_left (Nat.lt_succ_self target)]
        rfl

theorem unitBound (x target : Nat) (up down : Bool) :
    tick x target up down ≤ x.succ ∧ x ≤ (tick x target up down).succ := by
  have hold : x ≤ x.succ ∧ x ≤ x.succ := ⟨Nat.le_succ x, Nat.le_succ x⟩
  unfold tick steer
  by_cases hu : x < target
  · rw [ite_eq_left hu]
    cases up
    · exact hold
    · exact ⟨Nat.le_refl _, Nat.le.step (Nat.le_succ x)⟩
  · rw [ite_eq_right hu]
    by_cases hd : target < x
    · rw [ite_eq_left hd]
      cases down
      · exact hold
      · exact ⟨Nat.le.step (Nat.pred_le x), Nat.pred_le_iff.mp (Nat.le_refl _)⟩
    · rw [ite_eq_right hd]
      exact hold

def run (x : Nat) (target : Nat → Nat) (up down : Nat → Bool) : Nat → Nat
  | 0 => x
  | n + 1 => tick (run x target up down n) (target n) (up n) (down n)

theorem advance (x : Nat) (target : Nat → Nat) (up down : Nat → Bool) (n : Nat) :
    run x target up down (n + 1) =
      tick (run x target up down n) (target n) (up n) (down n) := rfl

theorem bracket (lo hi x target : Nat) (up down : Bool)
    (hx : lo ≤ x ∧ x ≤ hi) (ht : lo ≤ target ∧ target ≤ hi) :
    lo ≤ tick x target up down ∧ tick x target up down ≤ hi :=
  preserve (fun a b => Nat.le_trans a b) Nat.succ Nat.pred
    (fun g => ⟨Nat.le_succ _, g⟩) (fun g => ⟨Nat.le_pred_of_lt g, Nat.pred_le _⟩)
    lo hi x target up down hx ht

theorem envelope (x lo hi : Nat) (target : Nat → Nat) (up down : Nat → Bool)
    (hx : lo ≤ x ∧ x ≤ hi) (n : Nat) (ht : ∀ k, k < n → lo ≤ target k ∧ target k ≤ hi) :
    lo ≤ run x target up down n ∧ run x target up down n ≤ hi := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    exact bracket lo hi (run x target up down n) (target n) (up n) (down n)
      (ih (fun k h => ht k (Nat.lt_trans h (Nat.lt_succ_self n)))) (ht n (Nat.lt_succ_self n))

theorem travel (x : Nat) (target : Nat → Nat) (up down : Nat → Bool) (t n : Nat) :
    run x target up down (t + n) ≤ run x target up down t + n ∧
    run x target up down t ≤ run x target up down (t + n) + n := by
  induction n with
  | zero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ n ih =>
    have h := unitBound (run x target up down (t + n)) (target (t + n))
      (up (t + n)) (down (t + n))
    exact ⟨Nat.le_trans h.left (Nat.succ_le_succ ih.left),
      Nat.le_trans ih.right (Eq.subst (motive := fun v => run x target up down (t + n) + n ≤ v)
        (Nat.succ_add _ n) (Nat.add_le_add_right h.right n))⟩

def tracking (x goal : Nat) (n : Nat) : Nat :=
  run x (fun _ => goal) (fun _ => true) (fun _ => true) n

private theorem restart (x goal n : Nat) :
    tracking x goal (n + 1) = tracking (tick x goal true true) goal n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun z => tick z goal true true) ih

theorem settled (x goal n : Nat) :
    tracking x goal n = goal ↔ x ≤ goal + n ∧ goal ≤ x + n := by
  constructor
  · intro done
    have h := travel x (fun _ => goal) (fun _ => true) (fun _ => true) 0 n
    rw [Nat.zero_add] at h
    unfold tracking at done
    rw [done] at h
    exact ⟨h.right, h.left⟩
  · induction n generalizing x with
    | zero => exact fun h => Nat.le_antisymm h.left h.right
    | succ n ih =>
      intro h
      rw [restart]
      apply ih
      unfold tick steer
      by_cases up : x < goal
      · rw [ite_eq_left up]
        exact ⟨Nat.le_trans up (Nat.le_add_right goal n),
          Eq.subst (motive := fun m => goal ≤ m) (Eq.symm (Nat.succ_add x n)) h.right⟩
      · rw [ite_eq_right up]
        by_cases down : goal < x
        · rw [ite_eq_left down]
          exact ⟨Nat.pred_le_iff.mpr h.left, Nat.le_trans (Nat.le_pred_of_lt down)
            (Nat.le_add_right _ _)⟩
        · rw [ite_eq_right down]
          exact ⟨Nat.le_trans (Nat.le_of_not_lt down) (Nat.le_add_right _ _),
            Nat.le_trans (Nat.le_of_not_lt up) (Nat.le_add_right _ _)⟩

private theorem cancel (k m : Nat) : k + m - k = m := by
  induction k with
  | zero => exact Nat.zero_add m
  | succ k ih =>
    rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub]
    exact ih

private theorem small {x m : Nat} (h : x < m) : x % m = x := by
  cases x with
  | zero => rfl
  | succ x => exact ite_eq_right (Nat.not_le_of_lt h)

private theorem once (k m : Nat) (h : m < k.succ.succ) :
    (k.succ.succ + m) % k.succ.succ = m := by
  have above : k.succ.succ ≤ k.succ.succ + m := Nat.le_add_right _ _
  have below : ¬ k.succ.succ ≤ k.succ.succ + m - k.succ.succ :=
    Eq.subst (motive := fun r => ¬ k.succ.succ ≤ r) (Eq.symm (cancel k.succ.succ m))
      (Nat.not_le_of_lt h)
  rw [Nat.succ_add, Nat.succ_add] at above below
  rw [Nat.succ_add, Nat.succ_add]
  change Nat.mod _ _ = _
  rw [Nat.mod, ite_eq_left above]
  unfold Nat.modCore
  rw [dite_eq_left (Nat.zero_lt_succ _), Nat.modCore.go, dite_eq_left above,
    Nat.modCore.go, dite_eq_right below]
  exact Eq.trans (congrArg (fun z => z - k.succ.succ)
    (Eq.trans (congrArg Nat.succ (Eq.symm (Nat.succ_add k m)))
      (Eq.symm (Nat.succ_add k.succ m)))) (cancel k.succ.succ m)

private theorem downValue {x : Nat} (pos : 0 < x) (h : x < 4294967296) :
    (4294967295 + x) % 4294967296 = x.pred := by
  cases x with
  | zero => exact False.elim (Nat.lt_irrefl 0 pos)
  | succ x =>
    rw [Nat.add_succ, ← Nat.succ_add]
    exact once 4294967294 x (Nat.lt_trans (Nat.lt_succ_self x) h)

def enabled (permission : UInt32) : Bool :=
  if permission = 0 then false else true

def word (previous target up down : UInt32) : UInt32 :=
  if previous < target then
    if up = 0 then previous else previous + 1
  else if target < previous then
    if down = 0 then previous else previous - 1
  else previous

theorem wordBody (a b c d : UInt32) : word a b c d =
    if a < b then (if c = 0 then a else a + 1)
    else if b < a then (if d = 0 then a else a - 1)
    else a := rfl

theorem hold (a b : UInt32) : word a b 0 0 = a := by
  rw [wordBody]
  by_cases u : a < b
  · rw [ite_eq_left u]
    rfl
  · rw [ite_eq_right u]
    by_cases d : b < a
    · rw [ite_eq_left d]
      rfl
    · rw [ite_eq_right d]

theorem distinguish (a b : UInt32) : word a 0 0 0 = word b 0 0 0 ↔ a = b := by
  rw [hold, hold]

theorem wordValue (a b c d : UInt32) :
    (word a b c d).toNat = tick a.toNat b.toNat (enabled c) (enabled d) := by
  rw [wordBody]
  unfold tick steer enabled
  by_cases hu : a < b
  · have u := UInt32.lt_iff_toNat_lt.mp hu
    rw [ite_eq_left hu, ite_eq_left u]
    by_cases hc : c = 0
    · rw [ite_eq_left hc, ite_eq_left hc]
      rfl
    · rw [ite_eq_right hc, ite_eq_right hc, UInt32.toNat_add]
      exact small (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt u) b.toNat_lt)
  · have nu : ¬ a.toNat < b.toNat := fun h => hu (UInt32.lt_iff_toNat_lt.mpr h)
    rw [ite_eq_right hu, ite_eq_right nu]
    by_cases hd : b < a
    · have h := UInt32.lt_iff_toNat_lt.mp hd
      rw [ite_eq_left hd, ite_eq_left h]
      by_cases he : d = 0
      · rw [ite_eq_left he, ite_eq_left he]
        rfl
      · rw [ite_eq_right he, ite_eq_right he, UInt32.toNat_sub]
        exact downValue (Nat.zero_lt_of_lt h) a.toNat_lt
    · have nd : ¬ b.toNat < a.toNat := fun h => hd (UInt32.lt_iff_toNat_lt.mpr h)
      rw [ite_eq_right hd, ite_eq_right nd]

def model (x : UInt32) (target up down : Nat → UInt32) (n : Nat) : Nat :=
  run x.toNat (fun i => (target i).toNat)
    (fun i => enabled (up i)) (fun i => enabled (down i)) n

def feed (x : UInt32) (target up down : Nat → UInt32) : Nat → UInt32
  | 0 => x
  | n + 1 => word (feed x target up down n) (target n) (up n) (down n)

private theorem coded (x : UInt32) (target up down : Nat → UInt32) (n : Nat) :
    (UInt32.ofNat (model x target up down n)).toNat = model x target up down n := by
  have bound : model x target up down n ≤ 4294967295 :=
    (envelope x.toNat 0 4294967295 (fun i => (target i).toNat)
      (fun i => enabled (up i)) (fun i => enabled (down i))
      ⟨Nat.zero_le _, Nat.le_of_lt_succ x.toNat_lt⟩
      n (fun i _ => ⟨Nat.zero_le _, Nat.le_of_lt_succ (target i).toNat_lt⟩)).right
  exact small (Nat.lt_succ_of_le bound)

theorem encodedTrace (x : UInt32) (target up down : Nat → UInt32) (n : Nat) :
    feed x target up down n = UInt32.ofNat (model x target up down n) := by
  induction n with
  | zero => exact UInt32.toNat_inj.mp (Eq.symm (coded x target up down 0))
  | succ n ih =>
    apply UInt32.toNat_inj.mp
    exact Eq.trans (wordValue (feed x target up down n) (target n) (up n) (down n))
      (Eq.trans (congrArg (fun z => tick z (target n).toNat (enabled (up n)) (enabled (down n)))
        (Eq.trans (congrArg UInt32.toNat ih) (coded x target up down n)))
        (Eq.symm (coded x target up down (n + 1))))

theorem exactTrace (x : UInt32) (target up down : Nat → UInt32) (n : Nat) :
    (feed x target up down n).toNat = model x target up down n :=
  Eq.trans (congrArg UInt32.toNat (encodedTrace x target up down n))
    (coded x target up down n)

end Ramp
