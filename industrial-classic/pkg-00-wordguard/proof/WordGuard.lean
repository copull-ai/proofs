set_option genInjectivity false

namespace WordGuard

def Outcome {β : Type} (P : Prop) (x y v : β) : Prop :=
  (P ∧ v = x) ∨ (¬P ∧ v = y)

def retain {α β : Type} (r : α → α → Prop) [DecidableRel r] (a b : α) (v y : β) : β :=
  if r a b then v else y

theorem propagate {α β : Type} (r : α → α → Prop) [DecidableRel r]
    (a b : α) {P : Prop} {x y v : β} (h : Outcome P x y v) :
    Outcome (P ∧ r a b) x y (retain r a b v y) :=
  Decidable.byCases (p := r a b)
    (fun yes =>
      have keep : retain r a b v y = v := ite_eq_left yes
      Or.elim h
        (fun ok => Or.inl ⟨⟨ok.left, yes⟩, Eq.trans keep ok.right⟩)
        (fun bad => Or.inr ⟨fun both => bad.left both.left, Eq.trans keep bad.right⟩))
    (fun no => Or.inr ⟨fun both => no both.right, ite_eq_right no⟩)

theorem readBoundary {β : Type} {P : Prop} {x y v : β} (h : Outcome P x y v) :
    v = x ↔ P ∨ x = y :=
  ⟨fun e => Or.elim h (fun ok => Or.inl ok.left)
      (fun bad => Or.inr (Eq.trans (Eq.symm e) bad.right)),
   fun q => Or.elim h (fun ok => ok.right)
      (fun bad => Or.elim q (fun p => False.elim (bad.left p))
        (fun same => Eq.trans bad.right (Eq.symm same)))⟩

theorem reindex {β : Type} {P Q : Prop} {x y v : β} (e : P ↔ Q) (h : Outcome P x y v) :
    Outcome Q x y v :=
  Or.elim h (fun ok => Or.inl ⟨e.mp ok.left, ok.right⟩)
    (fun bad => Or.inr ⟨fun q => bad.left (e.mpr q), bad.right⟩)

end WordGuard

namespace WordGuard

def run {α β : Type} (r : α → α → Prop) [DecidableRel r] (x y : β)
    (a b : Nat → α) : Nat → β
  | 0 => x
  | t + 1 => retain r (a t) (b t) (run r x y a b t) y

theorem advance {α β : Type} (r : α → α → Prop) [DecidableRel r] (x y : β)
    (a b : Nat → α) (t : Nat) :
    run r x y a b (t + 1) = retain r (a t) (b t) (run r x y a b t) y := rfl

theorem extend (p : Nat → Prop) (t : Nat) :
    ((∀ i, i < t → p i) ∧ p t) ↔ (∀ i, i < t + 1 → p i) :=
  ⟨fun h i hi => Or.elim (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi))
      (fun e => Eq.subst (motive := p) (Eq.symm e) h.right) (h.left i),
   fun h => ⟨fun i hi => h i (Nat.le_succ_of_le hi), h t (Nat.lt_succ_self t)⟩⟩

theorem invariant {α β : Type} (r : α → α → Prop) [DecidableRel r] (x y : β)
    (a b : Nat → α) (n : Nat) :
    Outcome (∀ i, i < n → r (a i) (b i)) x y (run r x y a b n) :=
  Nat.rec (motive := fun t => Outcome (∀ i, i < t → r (a i) (b i)) x y (run r x y a b t))
    (Or.inl ⟨fun i h => False.elim (Nat.not_lt_zero i h), rfl⟩)
    (fun t h => reindex (extend (fun i => r (a i) (b i)) t)
      (propagate r (a t) (b t) h)) n

def equalMaskWord (a b : UInt32) : UInt32 :=
  if a = b then 4294967295 else 0

def chooseWord (a b x y : UInt32) : UInt32 :=
  if equalMaskWord a b = 4294967295 then x else y

def eraseWord (_x : UInt32) : UInt32 := 0

theorem maskEquation (a b : UInt32) :
    equalMaskWord a b = (if a = b then 4294967295 else 0) := rfl

theorem choiceEquation (a b x y : UInt32) :
    chooseWord a b x y = (if equalMaskWord a b = 4294967295 then x else y) := rfl

theorem erased (x : UInt32) : eraseWord x = 0 := rfl

theorem choiceExact (a b x y : UInt32) :
    chooseWord a b x y = (if a = b then x else y) :=
  let f := fun m : UInt32 => if m = 4294967295 then x else y
  Eq.trans (choiceEquation a b x y) <|
  Eq.trans (congrArg f (maskEquation a b)) <|
  Decidable.byCases (p := a = b)
    (fun e => Eq.trans (congrArg f (ite_eq_left e)) (Eq.symm (ite_eq_left e)))
    (fun d => Eq.trans (congrArg f (ite_eq_right d)) (Eq.symm (ite_eq_right d)))

def scan (x y : UInt32) (a b : Nat → UInt32) : Nat → UInt32
  | 0 => x
  | t + 1 => chooseWord (a t) (b t) (scan x y a b t) y

theorem scanModel (x y : UInt32) (a b : Nat → UInt32) (n : Nat) :
    scan x y a b n = run Eq x y a b n :=
  Nat.rec (motive := fun t => scan x y a b t = run Eq x y a b t) rfl
    (fun t h => Eq.trans (choiceExact (a t) (b t) (scan x y a b t) y)
      (congrArg (fun v => retain Eq (a t) (b t) v y) h)) n

theorem scanExact (x y : UInt32) (a b : Nat → UInt32) (n : Nat) :
    Outcome (∀ i, i < n → a i = b i) x y (scan x y a b n) :=
  Eq.subst (motive := fun v => Outcome (∀ i, i < n → a i = b i) x y v)
    (Eq.symm (scanModel x y a b n)) (invariant Eq x y a b n)

theorem scanBoundary (x y : UInt32) (a b : Nat → UInt32) (n : Nat) :
    scan x y a b n = x ↔ (∀ i, i < n → a i = b i) ∨ x = y :=
  readBoundary (scanExact x y a b n)

def wipe (input : Nat → UInt32) : Nat → Nat → UInt32
  | 0 => input
  | t + 1 => fun i => if i ≠ t then wipe input t i else eraseWord (wipe input t i)

theorem wipeModel (input : Nat → UInt32) (n i : Nat) :
    wipe input n i = run Ne (input i) 0 (fun _ => i) (fun j => j) n :=
  Nat.rec (motive := fun t =>
    wipe input t i = run Ne (input i) 0 (fun _ => i) (fun j => j) t) rfl
    (fun t h => Eq.trans
      (congrArg (fun z => if i ≠ t then wipe input t i else z) (erased (wipe input t i)))
      (congrArg (fun v => if i ≠ t then v else (0 : UInt32)) h)) n

theorem unvisited (i n : Nat) : (∀ j, j < n → i ≠ j) ↔ ¬i < n :=
  ⟨fun h hi => h i hi rfl,
   fun h _ hj e => h (Eq.subst (motive := fun k => k < n) (Eq.symm e) hj)⟩

theorem wipeExact (input : Nat → UInt32) (n i : Nat) :
    wipe input n i = (if i < n then 0 else input i) :=
  have result : Outcome (¬i < n) (input i) 0 (wipe input n i) :=
    Eq.subst (motive := fun v => Outcome (¬i < n) (input i) 0 v)
      (Eq.symm (wipeModel input n i))
      (reindex (unvisited i n) (invariant Ne (input i) 0 (fun _ => i) (fun j => j) n))
  Or.elim result
    (fun outside => Eq.trans outside.right (Eq.symm (ite_eq_right outside.left)))
    (fun inside => Eq.trans inside.right (Eq.symm (ite_eq_left (Decidable.byContradiction inside.left))))

end WordGuard
