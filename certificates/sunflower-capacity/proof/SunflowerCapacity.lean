set_option genInjectivity false
set_option autoImplicit false
/-
SPDX-License-Identifier: MIT
SPDX-FileCopyrightText: 2026 Natsuki Yamaguchi <https://copull.ai>
SPDX-FileComment: https://github.com/copull-ai/proofs
-/

namespace Petals

abbrev Word := List Bool

def cell (a b c : Bool) : Bool :=
  ((a && b) == (a && c)) && ((a && c) == (b && c))

theorem intersections (a b c : Bool) :
    cell a b c = true ↔ (a && b) = (a && c) ∧ (a && c) = (b && c) := by
  cases a <;> cases b <;> cases c <;> decide

end Petals

namespace Petals

abbrev Family := List Word

def same : Word → Word → Word → Bool
  | [] => fun y z => match y with
    | [] => match z with
      | [] => true
      | _ :: _ => false
    | _ :: _ => false
  | a :: x => fun y z => match y with
    | [] => false
    | b :: ys => match z with
      | [] => false
      | c :: zs => cell a b c && same x ys zs

def weight : Word → Nat
  | [] => 0
  | b :: bs => weight bs + if b then 1 else 0

def Width (n : Nat) (A : Family) : Prop := ∀ x ∈ A, x.length = n
def Uniform (r : Nat) (A : Family) : Prop := ∀ x ∈ A, weight x = r

def Free (A : Family) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, same x y z = true → x = y ∨ y = z ∨ z = x

def Strong (A : Family) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, same x y z = true → x = y ∧ y = z

def Valid (n : Nat) (A : Family) : Prop := Width n A ∧ A.Nodup ∧ Free A

def Block (n : Nat) (A : Family) : Prop := Width n A ∧ A.Nodup ∧ Strong A

def words : Nat → Family
  | 0 => [[]]
  | n+1 => (words n).map (List.cons false) ++ (words n).map (List.cons true)

def sequences (L : Family) : Nat → List Family
  | 0 => [[]]
  | k+1 => [] :: L.flatMap fun x => (sequences L k).map (List.cons x)

def equal : Word → Word → Bool
  | [] => fun y => match y with
    | [] => true
    | _ :: _ => false
  | a :: x => fun y => match y with
    | [] => false
    | b :: t => (a == b) && equal x t

def unique : Family → Bool
  | [] => true
  | a :: xs => xs.all (fun b => !(equal a b)) && unique xs

def freeTest (A : Family) : Bool :=
  A.all fun x => A.all fun y => A.all fun z =>
    if same x y z then equal x y || equal y z || equal z x else true

def accepted (n : Nat) (A : Family) : Bool :=
  A.all (fun x => x.length == n) && unique A && freeTest A

def best (test : Family → Bool) : List Family → Family
  | [] => []
  | A :: L =>
    let B := best test L
    if test A && decide (B.length < A.length) then A else B

def pool (n : Nat) := sequences (words n) (words n).length

def f (n : Nat) : Nat := (best (accepted n) (pool n)).length

def layerTest (n r : Nat) (A : Family) : Bool :=
  accepted n A && A.all fun x => weight x == r

def fr (n r : Nat) : Nat := (best (layerTest n r) (pool n)).length

def tensor (A B : Family) : Family := A.flatMap fun x => B.map (fun y => x ++ y)

def CapGT (p d : Nat) : Prop :=
  0 < d ∧ ∃ u v : Nat, 0 < v ∧ p*v < u*d ∧
    ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ u^n ≤ v^n * f n

end Petals

namespace Petals

theorem conjunction {p q : Bool} : (p && q) = true ↔ p = true ∧ q = true := by
  cases p <;> cases q <;> decide

theorem disjunction {p q : Bool} : (p || q) = true ↔ p = true ∨ q = true := by
  cases p <;> cases q <;> decide

theorem every {α : Type} (p : α → Bool) (L : List α) :
    L.all p = true ↔ ∀ x ∈ L, p x = true := by
  induction L with
  | nil => exact ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
  | cons a L ih =>
    constructor
    · intro h x hx
      have hh := (conjunction (p := p a) (q := L.all p)).mp h
      cases hx with
      | head => exact hh.1
      | tail _ hm => exact ih.mp hh.2 x hm
    · intro h
      exact conjunction.mpr ⟨h a (.head _), ih.mpr fun x hx => h x (.tail _ hx)⟩

theorem eqTest (x y : Word) : equal x y = true ↔ x = y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | cons _ _ => exact ⟨fun h => (nomatch h), fun h => nomatch h⟩
  | cons a x ih =>
    cases y with
    | nil => exact ⟨fun h => (nomatch h), fun h => nomatch h⟩
    | cons b y =>
      constructor
      · intro h
        have h' := (conjunction (p := a == b) (q := equal x y)).mp h
        have e : a = b := by
          have t := h'.1
          cases a <;> cases b <;> first | rfl | cases t
        rw [e, (ih y).mp h'.2]
      · intro h
        cases h
        exact conjunction.mpr ⟨by cases a <;> rfl, (ih x).mpr rfl⟩

theorem uniqueTest (A : Family) : unique A = true ↔ A.Nodup := by
  induction A with
  | nil => exact ⟨fun _ => .nil, fun _ => rfl⟩
  | cons a L ih =>
    let p := fun b => !(equal a b)
    constructor
    · intro h
      have h' := (conjunction (p := L.all p) (q := unique L)).mp h
      refine .cons ?_ (ih.mp h'.2)
      intro b hb e
      have hne : !(equal a b) = true := (every p L).mp h'.1 b hb
      rw [(eqTest a b).mpr e] at hne
      cases hne
    · intro h
      cases h with
      | cons first ht =>
        apply conjunction.mpr
        refine ⟨(every p L).mpr ?_, ih.mpr ht⟩
        intro b hb
        change !(equal a b) = true
        cases he : equal a b with
        | false => rfl
        | true => exact False.elim (first b hb ((eqTest a b).mp he))

theorem freeCorrect (A : Family) : freeTest A = true ↔ Free A := by
  constructor
  · intro h x hx y hy z hz hxyz
    have t := (every _ _).mp ((every _ _).mp ((every _ A).mp h x hx) y hy) z hz
    rw [hxyz] at t
    have h' : (equal x y || equal y z || equal z x) = true := t
    rcases disjunction.mp h' with xy | zx
    · rcases disjunction.mp xy with a | b
      · exact .inl ((eqTest x y).mp a)
      · exact .inr (.inl ((eqTest y z).mp b))
    · exact .inr (.inr ((eqTest z x).mp zx))
  · intro h
    apply (every _ _).mpr
    intro x hx
    apply (every _ _).mpr
    intro y hy
    apply (every _ _).mpr
    intro z hz
    cases t : same x y z with
    | false => rfl
    | true =>
      apply disjunction.mpr
      rcases h x hx y hy z hz t with e | e | e
      · exact .inl (disjunction.mpr (.inl ((eqTest x y).mpr e)))
      · exact .inl (disjunction.mpr (.inr ((eqTest y z).mpr e)))
      · exact .inr ((eqTest z x).mpr e)

theorem sizesCorrect (g : Word → Nat) (n : Nat) (A : Family) :
    A.all (fun x => g x == n) = true ↔ ∀ x ∈ A, g x = n := by
  constructor
  · intro h x hx
    exact Nat.eq_of_beq_eq_true ((every _ _).mp h x hx)
  · intro h
    apply (every _ _).mpr
    intro x hx
    rw [h x hx]
    have sameNat : ∀ i, Nat.beq i i = true := by
      intro i
      induction i with
      | zero => rfl
      | succ _ ih => exact ih
    exact sameNat n

theorem acceptedCorrect (n : Nat) (A : Family) : accepted n A = true ↔ Valid n A := by
  unfold accepted
  constructor
  · intro h
    have t := conjunction.mp h
    have u := conjunction.mp t.1
    exact ⟨(sizesCorrect List.length n A).mp u.1, (uniqueTest A).mp u.2, (freeCorrect A).mp t.2⟩
  · intro h
    exact conjunction.mpr ⟨conjunction.mpr ⟨(sizesCorrect List.length n A).mpr h.1,
      (uniqueTest A).mpr h.2.1⟩, (freeCorrect A).mpr h.2.2⟩

theorem layerCorrect (n r : Nat) (A : Family) :
    layerTest n r A = true ↔ Valid n A ∧ Uniform r A := by
  unfold layerTest
  constructor
  · intro h
    have t := conjunction.mp h
    exact ⟨(acceptedCorrect n A).mp t.1, (sizesCorrect weight r A).mp t.2⟩
  · intro h
    exact conjunction.mpr ⟨(acceptedCorrect n A).mpr h.1, (sizesCorrect weight r A).mpr h.2⟩

end Petals

namespace Petals

theorem appendLength {α : Type} (L R : List α) : (L ++ R).length = L.length + R.length := by
  induction L with
  | nil => exact (Nat.zero_add _).symm
  | cons _ L ih =>
    change (L ++ R).length + 1 = (L.length + 1) + R.length
    rw [ih, Nat.succ_add]

theorem mapLength {α β : Type} (g : α → β) (L : List α) : (L.map g).length = L.length := by
  induction L with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem appendMem {α : Type} {x : α} {L R : List α} :
    x ∈ L ++ R ↔ x ∈ L ∨ x ∈ R := by
  induction L with
  | nil =>
    constructor
    · exact fun h => .inr h
    · intro h
      exact h.elim (fun h => nomatch h) id
  | cons a L ih =>
    constructor
    · intro h
      cases h with
      | head => exact .inl (.head _)
      | tail _ h' => exact (ih.mp h').elim (fun h => .inl (.tail _ h)) Or.inr
    · intro h
      rcases h with l | r
      · cases l with
        | head => exact .head _
        | tail _ t => exact .tail _ (ih.mpr (.inl t))
      · exact .tail _ (ih.mpr (.inr r))

theorem imageMem {α β : Type} {g : α → β} {L : List α} {z : β} :
    z ∈ L.map g ↔ ∃ x ∈ L, g x = z := by
  induction L with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨_,h,_⟩; cases h
  | cons a L ih =>
    constructor
    · intro h
      cases h with
      | head => exact ⟨a,.head _,rfl⟩
      | tail _ t =>
        obtain ⟨x,hx,e⟩ := ih.mp t
        exact ⟨x,.tail _ hx,e⟩
    · rintro ⟨x,hx,rfl⟩
      cases hx with
      | head => exact .head _
      | tail _ t => exact .tail _ (ih.mpr ⟨_,t,rfl⟩)

theorem bindMem {α β : Type} {g : α → List β} {L : List α} {z : β} :
    z ∈ L.flatMap g ↔ ∃ x ∈ L, z ∈ g x := by
  induction L with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨_,h,_⟩; cases h
  | cons a L ih =>
    change z ∈ (g a ++ L.flatMap g) ↔ _
    constructor
    · intro h
      rcases appendMem.mp h with h | h
      · exact ⟨a,.head _,h⟩
      · obtain ⟨x,hx,hz⟩ := ih.mp h
        exact ⟨x,.tail _ hx,hz⟩
    · rintro ⟨x,hx,hz⟩
      apply appendMem.mpr
      cases hx with
      | head => exact .inl hz
      | tail _ h => exact .inr (ih.mpr ⟨_,h,hz⟩)

theorem eachWord {n : Nat} {w : Word} (h : w.length = n) : w ∈ words n := by
  induction w generalizing n with
  | nil => cases h; exact .head _
  | cons b w ih =>
    cases h
    have hw := ih rfl
    change b :: w ∈ (words w.length).map (List.cons false) ++ (words w.length).map (List.cons true)
    apply appendMem.mpr
    cases b with
    | false => exact .inl (imageMem.mpr ⟨_,hw,rfl⟩)
    | true => exact .inr (imageMem.mpr ⟨_,hw,rfl⟩)

theorem deleteOne {α : Type} {x : α} {L : List α} (h : x ∈ L) :
    ∃ T : List α, T.length + 1 = L.length ∧ ∀ y ∈ L, x ≠ y → y ∈ T := by
  induction h with
  | head L =>
    refine ⟨L, rfl, ?_⟩
    intro y hy ne
    cases hy with
    | head => exact False.elim (ne rfl)
    | tail _ t => exact t
  | tail a _ ih =>
    obtain ⟨T,hl,ht⟩ := ih
    refine ⟨a::T, congrArg Nat.succ hl, ?_⟩
    intro y hy ne
    cases hy with
    | head => exact .head _
    | tail _ t => exact .tail _ (ht _ t ne)

theorem injectionBound {α : Type} {A L : List α} (nd : A.Nodup)
    (sub : ∀ a ∈ A, a ∈ L) : A.length ≤ L.length := by
  induction nd generalizing L with
  | nil => exact Nat.zero_le _
  | @cons a A first _ ih =>
    obtain ⟨T,hl,ht⟩ := deleteOne (sub a (.head _))
    rw [← hl]
    exact Nat.succ_le_succ (ih fun y hy => ht y (sub _ (.tail _ hy)) (first _ hy))

theorem sequencesMem {A L : Family} {k : Nat} (size : A.length ≤ k)
    (sub : ∀ a ∈ A, a ∈ L) : A ∈ sequences L k := by
  induction k generalizing A with
  | zero =>
    cases A with
    | nil => exact .head _
    | cons _ _ => exact False.elim (Nat.not_succ_le_zero _ size)
  | succ k ih =>
    cases A with
    | nil => exact .head _
    | cons x A =>
      have t := ih (A := A) (Nat.le_of_succ_le_succ size) (fun a h => sub a (.tail _ h))
      exact .tail _ (bindMem.mpr ⟨x,sub _ (.head _),imageMem.mpr ⟨A,t,rfl⟩⟩)

theorem inPool {A : Family} {n : Nat} (h : Valid n A) : A ∈ pool n := by
  have sub : ∀ a ∈ A, a ∈ words n := fun a ha => eachWord (h.1 a ha)
  exact sequencesMem (injectionBound h.2.1 sub) sub

theorem bestSpec (test : Family → Bool) (empty : test [] = true) (L : List Family) :
    test (best test L) = true ∧ ∀ A ∈ L, test A = true → A.length ≤ (best test L).length := by
  induction L with
  | nil => exact ⟨empty, fun _ h => nomatch h⟩
  | cons A L ih =>
    have eq : best test (A :: L) =
        if test A && decide ((best test L).length < A.length) then A else best test L := rfl
    cases t : test A && decide ((best test L).length < A.length) with
    | true =>
      rw [t] at eq
      rw [show best test (A :: L) = A from eq]
      have yes := t
      have hh := conjunction.mp yes
      have bigger : (best test L).length < A.length := of_decide_eq_true hh.2
      refine ⟨hh.1, ?_⟩
      intro B hb h
      cases hb with
      | head => exact Nat.le_refl _
      | tail _ t => exact Nat.le_trans (ih.2 _ t h) (Nat.le_of_lt bigger)
    | false =>
      rw [t] at eq
      rw [show best test (A :: L) = best test L from eq]
      refine ⟨ih.1, ?_⟩
      intro B hb h
      cases hb with
      | head =>
        apply Nat.le_of_not_gt
        intro smaller
        have bad : (test A && decide ((best test L).length < A.length)) = true :=
          conjunction.mpr ⟨h,decide_eq_true smaller⟩
        exact Bool.noConfusion (t.symm.trans bad)
      | tail _ t => exact ih.2 _ t h

theorem maximum (n : Nat) :
    (∃ A, Valid n A ∧ A.length = f n) ∧ (∀ A, Valid n A → A.length ≤ f n) := by
  have h := bestSpec (accepted n) rfl (pool n)
  exact ⟨⟨_,(acceptedCorrect n _).mp h.1,rfl⟩,
    fun A v => h.2 A (inPool v) ((acceptedCorrect n A).mpr v)⟩

theorem layerMaximum (n r : Nat) :
    (∃ A, Valid n A ∧ Uniform r A ∧ A.length = fr n r) ∧
    (∀ A, Valid n A → Uniform r A → A.length ≤ fr n r) := by
  have h := bestSpec (layerTest n r) rfl (pool n)
  have w := (layerCorrect n r _).mp h.1
  exact ⟨⟨_,w.1,w.2,rfl⟩,fun A v u => h.2 A (inPool v) ((layerCorrect n r A).mpr ⟨v,u⟩)⟩

end Petals

namespace Petals

def meet : Word → Word → Word
  | [] => fun _ => []
  | a :: x => fun y => match y with
    | [] => []
    | b :: t => (a && b) :: meet x t

theorem equalIntersections {x y z : Word} (h : x.length = y.length) (k : y.length = z.length) :
    same x y z = true ↔ meet x y = meet x z ∧ meet x z = meet y z := by
  induction x generalizing y z with
  | nil =>
    cases y with
    | cons _ _ => cases h
    | nil =>
      cases z with
      | cons _ _ => cases k
      | nil => exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩
  | cons a x ih =>
    cases y with
    | nil => cases h
    | cons b y =>
      cases z with
      | nil => cases k
      | cons c z =>
        have t := ih (y := y) (z := z) (Nat.succ.inj h) (Nat.succ.inj k)
        change (cell a b c && same x y z) = true ↔
          (a && b) :: meet x y = (a && c) :: meet x z ∧
          (a && c) :: meet x z = (b && c) :: meet y z
        constructor
        · intro e
          have s := conjunction.mp e
          have r := (intersections a b c).mp s.1
          have u := t.mp s.2
          exact ⟨by rw [r.1,u.1],by rw [r.2,u.2]⟩
        · rintro ⟨p,q⟩
          have u := List.cons.inj p
          have v := List.cons.inj q
          exact conjunction.mpr ⟨(intersections a b c).mpr ⟨u.1,v.1⟩,t.mpr ⟨u.2,v.2⟩⟩

theorem rotate {x y z : Word} (t : same x y z = true) : same y z x = true := by
  induction x generalizing y z with
  | nil =>
    cases y with
    | nil => cases z <;> first | rfl | cases t
    | cons _ _ => cases t
  | cons a x ih =>
    cases y with
    | nil => cases t
    | cons b y =>
      cases z with
      | nil => cases t
      | cons c z =>
        have p := (conjunction (p := cell a b c) (q := same x y z)).mp t
        have r : cell b c a = true := by
          have e := p.1
          cases a <;> cases b <;> cases c <;> first | rfl | cases e
        exact conjunction.mpr ⟨r,ih p.2⟩

theorem included {x y : Word} (t : same x x y = true) :
    weight x ≤ weight y ∧ (weight x = weight y → x = y) := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact ⟨Nat.le_refl _,fun _ => rfl⟩
    | cons _ _ => cases t
  | cons a x ih =>
    cases y with
    | nil => cases t
    | cons b y =>
      have p := (conjunction (p := cell a a b) (q := same x x y)).mp t
      have u := ih p.2
      have e := p.1
      cases a <;> cases b
      · exact ⟨u.1,fun v => congrArg (List.cons false) (u.2 v)⟩
      · exact ⟨Nat.le.step u.1,fun v => False.elim (Nat.not_succ_le_self (weight y)
          (Nat.le_trans (Nat.le_of_eq v.symm) u.1))⟩
      · cases e
      · exact ⟨Nat.succ_le_succ u.1,fun v => congrArg (List.cons true) (u.2 (Nat.succ.inj v))⟩

theorem uniformStrong {A : Family} {r : Nat} (free : Free A) (unif : Uniform r A) : Strong A := by
  have pair : ∀ a ∈ A, ∀ b ∈ A, same a a b = true → a = b :=
    fun a ha b hb t => (included t).2 ((unif a ha).trans (unif b hb).symm)
  intro x hx y hy z hz t
  rcases free x hx y hy z hz t with e | e | e
  · subst y
    exact ⟨rfl,pair _ hx _ hz t⟩
  · subst z
    exact ⟨(pair _ hy _ hx (rotate t)).symm,rfl⟩
  · subst z
    have d := pair _ hx _ hy (rotate (rotate t))
    exact ⟨d,d.symm⟩

theorem validOfBlock {n : Nat} {A : Family} (b : Block n A) : Valid n A :=
  ⟨b.1,b.2.1,fun x hx y hy z hz t => .inl (b.2.2 x hx y hy z hz t).1⟩

end Petals

namespace Petals

abbrev Rel3 (α : Type) := α → α → α → Prop

def Together {α : Type} (R : Rel3 α) : List α → List α → List α → Prop
  | [] => fun y z => y = [] ∧ z = []
  | a :: x => fun y z => match y with
    | [] => False
    | b :: ys => match z with
      | [] => False
      | c :: zs => R a b c ∧ Together R x ys zs

def Diagonal {α : Type} (R : Rel3 α) (L : List α) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, R a b c → a = b ∧ b = c

def BitFit (a b c : Bool) : Prop := cell a b c = true

structure Edge (α : Type) where
  inp : Bool
  raw : Bool
  payload : List α

def EdgeFit {α : Type} (R : Rel3 α) (a b c : Edge α) : Prop :=
  BitFit a.inp b.inp c.inp ∧ BitFit a.raw b.raw c.raw ∧
  Together R a.payload b.payload c.payload

def Regular {α : Type} (R : Rel3 α) (m : Nat) (E : List (Edge α)) : Prop :=
  E.Nodup ∧ (∀ e ∈ E, e.payload.length = m) ∧ Diagonal (EdgeFit R) E

def total {α : Type} (v : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => v x + total v xs

def price {α : Type} (v : α → Nat) : List α → Nat
  | [] => 1
  | x :: xs => v x * price v xs

def transfer {α : Type} (v : α → Nat) (E : List (Edge α)) (a b : Bool) : Nat :=
  total (fun e => if (e.inp == a) && (e.raw == !b) then price v e.payload else 0) E

end Petals

namespace Petals

theorem appendUnique {α : Type} {L R : List α} (l : L.Nodup) (r : R.Nodup)
    (apart : ∀ a ∈ L, a ∈ R → False) : (L ++ R).Nodup := by
  induction l with
  | nil => exact r
  | @cons a L first _ ih =>
    refine .cons ?_ (ih (fun x hx => apart x (.tail _ hx)))
    intro x hx eq
    subst x
    exact (appendMem.mp hx).elim (fun h => first _ h rfl) (apart _ (.head _))

theorem imageUnique {α β : Type} {g : α → β} {L : List α} (nd : L.Nodup)
    (inj : ∀ x ∈ L, ∀ y ∈ L, g x = g y → x = y) : (L.map g).Nodup := by
  induction nd with
  | nil => exact .nil
  | @cons x L first _ ih =>
    refine .cons ?_ (ih fun a ha b hb => inj a (.tail _ ha) b (.tail _ hb))
    intro z hz h
    obtain ⟨y,hy,rfl⟩ := imageMem.mp hz
    exact first y hy (inj x (.head _) y (.tail _ hy) h)

theorem bindUnique {α β : Type} {g : α → List β} {L : List α} (nd : L.Nodup)
    (each : ∀ x ∈ L, (g x).Nodup)
    (inj : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ g x, z ∈ g y → x = y) : (L.flatMap g).Nodup := by
  induction nd with
  | nil => exact .nil
  | @cons x L first _ ih =>
    refine appendUnique (each x (.head _)) (ih (fun a ha => each a (.tail _ ha))
      (fun a ha b hb => inj a (.tail _ ha) b (.tail _ hb))) ?_
    intro z hz h
    obtain ⟨y,hy,hzy⟩ := bindMem.mp h
    exact first y hy (inj x (.head _) y (.tail _ hy) z hz hzy)

theorem concatInj {α : Type} {x y a b : List α} (h : x.length = y.length)
    (e : x ++ a = y ++ b) : x = y ∧ a = b := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact ⟨rfl,e⟩
    | cons _ _ => cases h
  | cons i x ih =>
    cases y with
    | nil => cases h
    | cons j y =>
      have s := List.cons.inj e
      have t := ih (y := y) (Nat.succ.inj h) s.2
      exact ⟨by rw [s.1,t.1],t.2⟩

theorem unpack {α : Type} {R : Rel3 α} {x y z a b c : List α}
    (h : x.length = y.length) (k : y.length = z.length)
    (t : Together R (x ++ a) (y ++ b) (z ++ c)) :
    Together R x y z ∧ Together R a b c := by
  induction x generalizing y z with
  | nil =>
    cases y with
    | cons _ _ => cases h
    | nil =>
      cases z with
      | cons _ _ => cases k
      | nil => exact ⟨⟨rfl,rfl⟩,t⟩
  | cons r x ih =>
    cases y with
    | nil => cases h
    | cons s y =>
      cases z with
      | nil => cases k
      | cons u z =>
        have p : R r s u ∧ Together R (x++a) (y++b) (z++c) := t
        have q := ih (y := y) (z := z) (Nat.succ.inj h) (Nat.succ.inj k) p.2
        exact ⟨⟨p.1,q.1⟩,q.2⟩

theorem togetherRefl {α : Type} {R : Rel3 α} (refl : ∀ a, R a a a) (L : List α) :
    Together R L L L := by
  induction L with
  | nil => exact ⟨rfl,rfl⟩
  | cons a _ ih => exact ⟨refl a,ih⟩

theorem bits (x y z : Word) : same x y z = true ↔ Together BitFit x y z := by
  induction x generalizing y z with
  | nil =>
    cases y with
    | nil =>
      cases z with
      | nil => exact ⟨fun _ => ⟨rfl,rfl⟩, fun _ => rfl⟩
      | cons _ _ => exact ⟨fun h => (nomatch h), fun h => nomatch h.2⟩
    | cons _ _ => exact ⟨fun h => (nomatch h), fun h => nomatch h.1⟩
  | cons u x ih =>
    cases y with
    | nil => exact ⟨fun h => (nomatch h), fun h => False.elim h⟩
    | cons v y =>
      cases z with
      | nil => exact ⟨fun h => (nomatch h), fun h => False.elim h⟩
      | cons w z =>
        change (cell u v w && same x y z) = true ↔ BitFit u v w ∧ Together BitFit x y z
        constructor
        · intro h
          have t := conjunction.mp h
          exact ⟨t.1,(ih y z).mp t.2⟩
        · intro h
          exact conjunction.mpr ⟨h.1,(ih y z).mpr h.2⟩

theorem tensorMem {A B : Family} {w : Word} (h : w ∈ tensor A B) :
    ∃ x ∈ A, ∃ y ∈ B, x ++ y = w := by
  obtain ⟨x,hx,t⟩ := bindMem.mp h
  exact ⟨x,hx,imageMem.mp t⟩

theorem tensorSize (A B : Family) : (tensor A B).length = A.length * B.length := by
  induction A with
  | nil => exact (Nat.zero_mul _).symm
  | cons x L ih =>
    change (B.map (fun y => x ++ y) ++ tensor L B).length = (L.length+1)*B.length
    rw [appendLength,mapLength,ih,Nat.succ_mul,Nat.add_comm]

theorem tensorBlock {n m : Nat} {A B : Family} (a : Block n A) (b : Block m B) :
    Block (n+m) (tensor A B) := by
  refine ⟨?_,?_,?_⟩
  · intro w hw
    obtain ⟨x,hx,y,hy,rfl⟩ := tensorMem hw
    rw [appendLength,a.1 _ hx,b.1 _ hy]
  · apply bindUnique a.2.1
    · intro x _
      exact imageUnique b.2.1 (fun _ _ _ _ e => (concatInj (x := x) (y := x) rfl e).2)
    · intro x hx y hy w lx ly
      obtain ⟨u,_,rfl⟩ := imageMem.mp lx
      obtain ⟨v,_,e⟩ := imageMem.mp ly
      exact (concatInj ((a.1 _ hx).trans (a.1 _ hy).symm) e.symm).1
  · intro u hu v hv w hw t
    obtain ⟨x,hx,i,hi,rfl⟩ := tensorMem hu
    obtain ⟨y,hy,j,hj,rfl⟩ := tensorMem hv
    obtain ⟨z,hz,k,hk,rfl⟩ := tensorMem hw
    have d := unpack ((a.1 _ hx).trans (a.1 _ hy).symm)
      ((a.1 _ hy).trans (a.1 _ hz).symm) ((bits _ _ _).mp t)
    have l := a.2.2 _ hx _ hy _ hz ((bits _ _ _).mpr d.1)
    have r := b.2.2 _ hi _ hj _ hk ((bits _ _ _).mpr d.2)
    exact ⟨by rw [l.1,r.1], by rw [l.2,r.2]⟩

theorem weightAppend (x y : Word) : weight (x ++ y) = weight x + weight y := by
  induction x with
  | nil => exact (Nat.zero_add _).symm
  | cons a x ih =>
    change weight (x ++ y) + (if a then 1 else 0) = weight x + (if a then 1 else 0) + weight y
    rw [ih,Nat.add_right_comm]

theorem tensorUniform {r s : Nat} {A B : Family} (u : Uniform r A) (v : Uniform s B) :
    Uniform (r+s) (tensor A B) := by
  intro w h
  obtain ⟨x,hx,y,hy,rfl⟩ := tensorMem h
  rw [weightAppend,u x hx,v y hy]

theorem supermultiplicative (n m r s : Nat) :
    fr n r * fr m s ≤ fr (n+m) (r+s) ∧ fr (n+m) (r+s) ≤ f (n+m) := by
  obtain ⟨A,a,u,ea⟩ := (layerMaximum n r).1
  obtain ⟨B,b,v,eb⟩ := (layerMaximum m s).1
  have ha : Block n A := ⟨a.1,a.2.1,uniformStrong a.2.2 u⟩
  have hb : Block m B := ⟨b.1,b.2.1,uniformStrong b.2.2 v⟩
  have lower := (layerMaximum (n+m) (r+s)).2 _ (validOfBlock (tensorBlock ha hb)) (tensorUniform u v)
  rw [tensorSize,ea,eb] at lower
  obtain ⟨C,c,_,ec⟩ := (layerMaximum (n+m) (r+s)).1
  exact ⟨lower,ec ▸ (maximum (n+m)).2 C c⟩

end Petals

namespace Petals.Braid

variable {α β : Type}

theorem dist (x y z : Nat) : (x+y)*z = x*z+y*z := by
  rw [Nat.mul_comm (x+y), Nat.mul_add, Nat.mul_comm z x, Nat.mul_comm z y]

theorem assoc (x y z : Nat) : x*y*z = x*(y*z) := by
  induction z with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, Nat.mul_succ y, Nat.mul_add, ih]

theorem twist (x y z : Nat) : x*(y*z) = y*(x*z) := by
  rw [← assoc, Nat.mul_comm x y, assoc]

theorem permute (x y z w : Nat) : x*y*(z*w) = x*z*(y*w) := by
  rw [assoc, twist y z w, assoc]

theorem tri (a b c d e f : Nat) :
    (a+b)+(c+d)+(e+f) = (a+c+e)+(b+d+f) := by
  have two (i j k l : Nat) : i+j+(k+l) = i+k+(j+l) := by
    rw [Nat.add_assoc i j, ← Nat.add_assoc j, Nat.add_comm j k,
        Nat.add_assoc k, ← Nat.add_assoc i]
  rw [two a b c d,two (a+c) (b+d) e f]

theorem totalAppend (v : α → Nat) (x y : List α) :
    total v (x++y) = total v x + total v y := by
  induction x with
  | nil => exact (Nat.zero_add _).symm
  | cons a t ih =>
    change v a + total v (t ++ y) = v a + total v t + total v y
    rw [ih, Nat.add_assoc]

theorem priceAppend (v : α → Nat) (x y : List α) :
    price v (x++y) = price v x * price v y := by
  induction x with
  | nil => exact (Nat.one_mul _).symm
  | cons a t ih =>
    change v a * price v (t ++ y) = v a * price v t * price v y
    rw [ih, assoc]

theorem totalImage (v : β → Nat) (f : α → β) (L : List α) :
    total v (L.map f) = total (fun x => v (f x)) L := by
  induction L with
  | nil => rfl
  | cons a t ih => exact congrArg (Nat.add (v (f a))) ih

theorem totalBind (v : β → Nat) (f : α → List β) (L : List α) :
    total v (L.flatMap f) = total (fun x => total v (f x)) L := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    change total v (f a ++ t.flatMap f) = total v (f a) + _
    rw [totalAppend, ih]

theorem totalCongr {v w : α → Nat} (L : List α)
    (h : ∀ x ∈ L, v x = w x) : total v L = total w L := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    exact (congrArg (fun z => z + total v t) (h a (.head _))).trans
      (congrArg (Nat.add (w a)) (ih fun b hb => h b (.tail a hb)))

theorem totalMul (v : α → Nat) (L : List α) (m : Nat) :
    total (fun x => v x * m) L = total v L * m := by
  induction L with
  | nil => exact (Nat.zero_mul _).symm
  | cons a t ih =>
    change v a * m + _ = (v a + total v t) * m
    rw [dist, ← ih]

theorem mulTotal (v : α → Nat) (L : List α) (m : Nat) :
    total (fun x => m * v x) L = m * total v L := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    change m * v a + _ = m * (v a + total v t)
    rw [Nat.mul_add, ← ih]

theorem totalAdd (v w : α → Nat) (L : List α) :
    total (fun x => v x + w x) L = total v L + total w L := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    change v a + w a + _ = (v a + total v t) + (w a + total w t)
    rw [ih, Nat.add_assoc (v a) (w a), ← Nat.add_assoc (w a), Nat.add_comm (w a) (total v t),
        Nat.add_assoc (total v t), ← Nat.add_assoc (v a) (total v t)]

abbrev Matrix := Bool → Bool → Nat
abbrev Strand (α : Type) := List (Edge α)

def val (a : Bool) : Nat := if a then 1 else 0

def trail (E : List (Edge α)) : Nat → Bool → List (Strand α)
  | 0 => fun _ => [[]]
  | t+1 => fun a => E.flatMap fun e =>
    if e.inp == a then (trail E t (!e.raw)).map (List.cons e) else []

def finish (a : Bool) : Strand α → Bool
  | [] => a
  | e :: tail => finish (!e.raw) tail

def score (a : Bool) : Strand α → Nat
  | [] => val a
  | e :: tail => val a + score (!e.raw) tail

def showPath : Strand α → List α
  | [] => []
  | e :: tail => e.payload ++ showPath tail

theorem step {E : List (Edge α)} {a : Bool} {t : Nat} {p : Strand α}
    (h : p ∈ trail E (t+1) a) :
    ∃ e ∈ E, e.inp = a ∧ ∃ q ∈ trail E t (!e.raw), p = e :: q := by
  rw [trail] at h
  obtain ⟨e, he, z⟩ := bindMem.mp h
  refine ⟨e, he, ?_⟩
  split at z
  · rename_i hh
    obtain ⟨q,hq,rfl⟩ := imageMem.mp z
    refine ⟨?_,q,hq,rfl⟩
    cases a <;> cases eq : e.inp <;> rw [eq] at hh <;> first | rfl | cases hh
  · cases z

theorem trailUnique {E : List (Edge α)} (n : E.Nodup) (t : Nat) (a : Bool) :
    (trail E t a).Nodup := by
  induction t generalizing a with
  | zero => exact .cons (fun _ q => nomatch q) .nil
  | succ t ih =>
    rw [trail]
    apply bindUnique n
    · intro e _
      split
      · exact imageUnique (ih _) fun _ _ _ _ q => (List.cons.inj q).2
      · exact .nil
    · intro e _ f _ r hr hs
      split at hr
      · split at hs
        · obtain ⟨p,_,rfl⟩ := imageMem.mp hr
          obtain ⟨q,_,h⟩ := imageMem.mp hs
          exact (List.cons.inj h.symm).1
        · cases hs
      · cases hr

theorem extent {E : List (Edge α)} {a : Bool} {t m d : Nat} {p : Strand α}
    {cost : α → Nat} (len : ∀ e ∈ E, e.payload.length = m)
    (pay : ∀ e ∈ E, total cost e.payload = d) (h : p ∈ trail E t a) :
    (showPath p).length = m*t ∧ total cost (showPath p) = d*t := by
  induction t generalizing a p with
  | zero =>
    change p ∈ [[]] at h
    cases h with
    | head => exact ⟨rfl,rfl⟩
    | tail _ q => cases q
  | succ t ih =>
    obtain ⟨e,he,rfl,q,hq,rfl⟩ := step h
    have v := ih hq
    rw [showPath, appendLength, totalAppend, len _ he, pay _ he, v.1, v.2,
        Nat.mul_succ, Nat.mul_succ, Nat.add_comm m, Nat.add_comm d]
    exact ⟨rfl,rfl⟩

end Petals.Braid

namespace Petals.Braid
variable {α : Type}

theorem splitBit (a b c : Bool) : BitFit a b c ∨ ¬BitFit a b c := by
  cases a <;> cases b <;> cases c <;> first | exact .inl rfl | exact .inr (fun h => nomatch h)

theorem constFit (a : Bool) : BitFit a a a := by cases a <;> rfl

theorem two {a b c : Bool} (h : ¬BitFit a b c) :
    BitFit (!a) (!b) (!c) ∧ val a + val b + val c = 2 ∧
    val (!a) + val (!b) + val (!c) = 1 := by
  cases a <;> cases b <;> cases c <;> first | exact False.elim (h rfl) | exact ⟨rfl,rfl,rfl⟩

theorem one {a b c : Bool} (h : ¬BitFit (!a) (!b) (!c)) :
    BitFit a b c ∧ val a + val b + val c = 1 := by
  have g := two h
  rw [Bool.not_not,Bool.not_not,Bool.not_not] at g
  exact ⟨g.1,g.2.2⟩

def Trace {α : Type} (a b c : Bool) (p q r : Strand α) (n : Nat) : Prop :=
  (¬BitFit (!a) (!b) (!c) →
    ¬BitFit (!(finish a p)) (!(finish b q)) (!(finish c r)) ∧
    score a p + score b q + score c r = n) ∧
  (¬BitFit (finish a p) (finish b q) (finish c r) →
    ¬BitFit a b c ∧ score a p + score b q + score c r = n+n) ∧
  (BitFit a b c → BitFit (!(finish a p)) (!(finish b q)) (!(finish c r)) →
    a = b ∧ b = c ∧ p = q ∧ q = r)

theorem leftGate {R : Rel3 α} {E : List (Edge α)} {p q r : Edge α} {m : Nat}
    (reg : Regular R m E) (x : p ∈ E) (y : q ∈ E) (z : r ∈ E)
    (visible : Together R p.payload q.payload r.payload)
    (a : ¬BitFit (!p.inp) (!q.inp) (!r.inp)) : ¬BitFit p.raw q.raw r.raw := by
  intro u
  obtain ⟨rfl,rfl⟩ := reg.2.2 _ x _ y _ z ⟨(one a).1,u,visible⟩
  exact a (constFit _)

theorem rightGate {R : Rel3 α} {E : List (Edge α)} {p q r : Edge α} {m : Nat}
    (reg : Regular R m E) (x : p ∈ E) (y : q ∈ E) (z : r ∈ E)
    (visible : Together R p.payload q.payload r.payload)
    (a : ¬BitFit (!p.raw) (!q.raw) (!r.raw)) : ¬BitFit p.inp q.inp r.inp := by
  intro u
  obtain ⟨rfl,rfl⟩ := reg.2.2 _ x _ y _ z ⟨u,(one a).1,visible⟩
  exact a (constFit _)

theorem nextFit {R : Rel3 α} {E : List (Edge α)} {p q r : Edge α} {m : Nat}
    (reg : Regular R m E) (x : p ∈ E) (y : q ∈ E) (z : r ∈ E)
    (visible : Together R p.payload q.payload r.payload)
    (a : BitFit p.inp q.inp r.inp) : BitFit (!p.raw) (!q.raw) (!r.raw) := by
  rcases splitBit (!p.raw) (!q.raw) (!r.raw) with u | u
  · exact u
  · exact False.elim (rightGate reg x y z visible u a)

theorem weaveStep {R : Rel3 α} {E : List (Edge α)} {x y z : Edge α} {m n : Nat}
    {p q r : Strand α} (reg : Regular R m E) (hx : x ∈ E) (hy : y ∈ E) (hz : z ∈ E)
    (u : Together R x.payload y.payload z.payload)
    (h : Trace (!x.raw) (!y.raw) (!z.raw) p q r n) :
    Trace x.inp y.inp z.inp (x::p) (y::q) (z::r) (n+1) := by
  refine ⟨?_,?_,?_⟩
  · intro a
    have l := leftGate reg hx hy hz u a
    have k : ¬BitFit (!(!x.raw)) (!(!y.raw)) (!(!z.raw)) := by
      rw [Bool.not_not, Bool.not_not, Bool.not_not]
      exact l
    have e := h.1 k
    refine ⟨e.1,?_⟩
    rw [score, score, score, tri, (one a).2, e.2, Nat.add_comm]
  · intro b
    have e := h.2.1 b
    have a := rightGate reg hx hy hz u e.1
    refine ⟨a,?_⟩
    rw [score, score, score, tri, (two a).2.1, e.2, Nat.add_comm 2]
    rw [Nat.succ_add n]; rfl
  · intro a b
    obtain ⟨hxy,hyz,hpq,hqr⟩ := h.2.2 (nextFit reg hx hy hz u a) b
    have eq1 : x.raw = y.raw := by
      have g := congrArg Bool.not hxy
      rw [Bool.not_not, Bool.not_not] at g
      exact g
    have eq2 : y.raw = z.raw := by
      have g := congrArg Bool.not hyz
      rw [Bool.not_not, Bool.not_not] at g
      exact g
    have o : BitFit x.raw y.raw z.raw := by
      rw [eq1,eq2]
      exact constFit _
    obtain ⟨rfl,rfl⟩ := reg.2.2 _ hx _ hy _ hz ⟨a,o,u⟩
    cases hpq
    cases hqr
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem weave {R : Rel3 α} {E : List (Edge α)} {a b c : Bool} {m t : Nat}
    {p q r : Strand α} (reg : Regular R m E)
    (hp : p ∈ trail E t a) (hq : q ∈ trail E t b) (hr : r ∈ trail E t c)
    (v : Together R (showPath p) (showPath q) (showPath r)) :
    Trace a b c p q r (t+1) := by
  induction t generalizing a b c p q r with
  | zero =>
    change p ∈ [[]] at hp
    change q ∈ [[]] at hq
    change r ∈ [[]] at hr
    cases hp with
    | tail _ k => cases k
    | head =>
      cases hq with
      | tail _ k => cases k
      | head =>
        cases hr with
        | tail _ k => cases k
        | head =>
          refine ⟨fun h => ⟨h,(one h).2⟩,fun h => ⟨h,(two h).2.1⟩,?_⟩
          intro h k
          change BitFit (!a) (!b) (!c) at k
          cases a <;> cases b <;> cases c <;> cases h <;> cases k <;> exact ⟨rfl,rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨x,hx,rfl,p,wp,rfl⟩ := step hp
    obtain ⟨y,hy,rfl,q,wq,rfl⟩ := step hq
    obtain ⟨z,hz,rfl,r,wr,rfl⟩ := step hr
    have l := reg.2.1
    have vv := unpack ((l x hx).trans (l y hy).symm) ((l y hy).trans (l z hz).symm)
      (a := showPath p) (b := showPath q) (c := showPath r) v
    exact weaveStep reg hx hy hz vv.1 (ih wp wq wr vv.2)

end Petals.Braid

namespace Petals.Chain

theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => exact (congrArg (· + a*b) ih).trans (Nat.mul_add _ _ _).symm

theorem move (a b c : Nat) : a*(b*c) = b*(a*c) := by
  rw [← assoc, Nat.mul_comm a b, assoc]

theorem across (a b c d : Nat) : (a*b)*(c*d) = (a*c)*(b*d) := by
  rw [assoc,move b c,← assoc]

theorem distribute (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

theorem powPlus (a b c : Nat) : a^(b+c) = a^b * a^c := by
  induction c with
  | zero => exact (Nat.mul_one _).symm
  | succ c ih => rw [Nat.add_succ,Nat.pow_succ,ih,Nat.pow_succ,assoc]

theorem powTimes (a b c : Nat) : a^(b*c) = (a^b)^c := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ,powPlus,ih,Nat.pow_succ]

theorem powProduct (a b k : Nat) : (a*b)^k = a^k*b^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ,ih,Nat.pow_succ,Nat.pow_succ,across (a^k) (b^k)]

theorem totalAppend {α : Type} (v : α → Nat) (A B : List α) :
    total v (A++B) = total v A + total v B := by
  induction A with
  | nil => exact (Nat.zero_add _).symm
  | cons a A ih =>
    change v a + total v (A++B) = (v a + total v A) + total v B
    rw [ih,Nat.add_assoc]

theorem priceAppend {α : Type} (v : α → Nat) (A B : List α) :
    price v (A++B) = price v A * price v B := by
  induction A with
  | nil => exact (Nat.one_mul _).symm
  | cons a A ih =>
    change v a * price v (A++B) = (v a * price v A) * price v B
    rw [ih,assoc]

def product {α : Type} (L M : List (List α)) :=
  L.flatMap fun x => M.map (fun y => x ++ y)

theorem productMem {α : Type} {L M : List (List α)} {w : List α}
    (h : w ∈ product L M) : ∃ x ∈ L, ∃ y ∈ M, x ++ y = w := by
  obtain ⟨x,hx,t⟩ := bindMem.mp h
  exact ⟨x,hx,imageMem.mp t⟩

theorem productUnique {α : Type} {L M : List (List α)} (a : L.Nodup) (b : M.Nodup)
    {n : Nat} (width : ∀ x ∈ L, x.length = n) : (product L M).Nodup := by
  apply bindUnique a
  · intro x _
    exact imageUnique b (fun _ _ _ _ e => (concatInj (x := x) (y := x) rfl e).2)
  · intro x hx y hy w lx ly
    obtain ⟨u,_,rfl⟩ := imageMem.mp lx
    obtain ⟨v,_,e⟩ := imageMem.mp ly
    exact (concatInj ((width _ hx).trans (width _ hy).symm) e.symm).1

theorem productTotal {α : Type} (v : α → Nat) (L M : List (List α)) :
    total (price v) (product L M) = total (price v) L * total (price v) M := by
  have fixed (x : List α) : total (price v) (M.map fun y => x ++ y) =
      price v x * total (price v) M := by
    induction M with
    | nil => rfl
    | cons y ys ih =>
      change price v (x++y) + total (price v) (ys.map fun t => x ++ t) =
        price v x * (price v y + total (price v) ys)
      rw [ih,priceAppend,Nat.mul_add]
  induction L with
  | nil => exact (Nat.zero_mul _).symm
  | cons x L ih =>
    change total (price v) (M.map (fun y => x ++ y) ++ product L M) =
      (price v x + total (price v) L) * total (price v) M
    rw [totalAppend,fixed,ih,distribute]

end Petals.Chain
namespace Petals

def Revenue {α : Type} (R : Rel3 α) (P : α → Prop) (n s t : Nat) : Prop :=
  ∃ L : List (List α), L.Nodup ∧ Diagonal (Together R) L ∧
    (∀ w ∈ L, w.length = n ∧ ∀ a ∈ w, P a) ∧ s ≤ t * L.length

def Pays {α : Type} (R : Rel3 α) (P : α → Prop) (p q : Nat) : Prop :=
  ∃ C : Nat, ∀ n : Nat, Revenue R P n (p^n) (C*q^n)

namespace Chain

theorem remainder {d : Nat} (hd : 0 < d) (n : Nat) : ∃ k r, n = d*k+r ∧ r < d := by
  induction n with
  | zero => exact ⟨0,0,rfl,hd⟩
  | succ n ih =>
    obtain ⟨k,r,e,h⟩ := ih
    cases Nat.lt_or_ge (r+1) d with
    | inl l => exact ⟨k,r+1,congrArg Nat.succ e,l⟩
    | inr l =>
      have t : r+1 = d := Nat.le_antisymm h l
      refine ⟨k+1,0,?_,hd⟩
      rw [e,Nat.mul_succ,Nat.add_zero]
      exact (Nat.add_succ _ _).symm.trans (congrArg (d*k + ·) t)

theorem padRows {α : Type} {R : Rel3 α} {P : α → Prop} {n s t : Nat}
    (a : α) (ha : P a) (h : Revenue R P n s t) (r : Nat) : Revenue R P (n+r) s t := by
  induction r with
  | zero => exact h
  | succ r ih =>
    obtain ⟨L,nd,dg,all,sz⟩ := ih
    refine ⟨L.map (List.cons a),imageUnique nd (fun _ _ _ _ e => (List.cons.inj e).2),?_,?_,?_⟩
    · intro u hu v hv w hw fit
      obtain ⟨x,hx,rfl⟩ := imageMem.mp hu
      obtain ⟨y,hy,rfl⟩ := imageMem.mp hv
      obtain ⟨z,hz,rfl⟩ := imageMem.mp hw
      have f : R a a a ∧ Together R x y z := fit
      have zt := dg _ hx _ hy _ hz f.2
      exact ⟨congrArg (List.cons a) zt.1, congrArg (List.cons a) zt.2⟩
    · intro w hw
      obtain ⟨x,hx,rfl⟩ := imageMem.mp hw
      refine ⟨congrArg Nat.succ (all _ hx).1,?_⟩
      intro b hb
      cases hb with
      | head => exact ha
      | tail _ h' => exact (all _ hx).2 b h'
    · rw [mapLength]
      exact sz

end Chain

theorem padded {α : Type} {R : Rel3 α} {P : α → Prop} {p q d C : Nat}
    (a : α) (ha : P a) (hd : 0 < d) (hq : 0 < q)
    (h : ∀ k : Nat, Revenue R P (d*k) (p^(d*k)) (C*q^(d*k))) :
    Pays R P p q := by
  refine ⟨(p+1)^d*C,?_⟩
  intro n
  obtain ⟨k,r,rfl,hr⟩ := Chain.remainder hd n
  obtain ⟨L,nd,dg,all,sz⟩ := Chain.padRows a ha (h k) r
  refine ⟨L,nd,dg,all,?_⟩
  have t : p^r ≤ (p+1)^d := Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ p) r)
    (Nat.pow_le_pow_right (Nat.succ_pos p) (Nat.le_of_lt hr))
  have b := Nat.mul_le_mul t sz
  rw [← Chain.assoc,← Chain.assoc] at b
  rw [Chain.powPlus,Nat.mul_comm (p^(d*k))]
  exact Nat.le_trans b (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hq (Nat.le_add_right _ _))))

end Petals

namespace Petals.Chain

abbrev Table (α : Type) := Bool → Bool → List (List α)

def Rigid {α : Type} (R : Rel3 α) (T : Table α) : Prop :=
  ∀ {i j k a b c x y z}, x ∈ T i a → y ∈ T j b → z ∈ T k c →
    BitFit i j k → BitFit (!a) (!b) (!c) → Together R x y z →
    i = j ∧ j = k ∧ a = b ∧ b = c ∧ x = y ∧ y = z

def Legal {α : Type} (R : Rel3 α) (cost : α → Nat) (m d : Nat) (T : Table α) : Prop :=
  (∀ a b, (T a b).Nodup) ∧
  (∀ a b w, w ∈ T a b → w.length = m ∧ total cost w = d) ∧ Rigid R T

def row {α : Type} (a b : Bool) (e : Edge α) : List (List α) :=
  if (e.inp == a) && (e.raw == !b) then [e.payload] else []

def cells {α : Type} (E : List (Edge α)) : Table α :=
  fun a b => E.flatMap (row a b)

theorem oneUnique {α : Type} (a : α) : [a].Nodup :=
  .cons (fun _ h => nomatch h) .nil

theorem inOne {α : Type} {x y : α} (h : x ∈ [y]) : x = y := by
  cases h with
  | head => rfl
  | tail _ h' => cases h'

theorem boolEq {x y : Bool} (h : (x == y) = true) : x = y := by
  cases x <;> cases y <;> first | rfl | cases h

theorem notEq {x y : Bool} (h : (!x) = (!y)) : x = y := by
  cases x <;> cases y <;> first | rfl | cases h

theorem rowRead {α : Type} {e : Edge α} {a b : Bool} {x : List α}
    (h : x ∈ row a b e) : e = ⟨a,!b,x⟩ := by
  cases e with
  | mk i j w =>
    change x ∈ (if (i == a) && (j == !b) then [w] else []) at h
    cases t : ((i == a) && (j == !b)) with
    | false =>
      rw [t] at h
      have m : x ∈ ([] : List (List α)) := h
      cases m
    | true =>
      rw [t] at h
      have r := conjunction.mp t
      have e : x = w := inOne h
      rw [boolEq r.1,boolEq r.2,e]

theorem cellsRead {α : Type} {E : List (Edge α)} {a b : Bool} {x : List α}
    (h : x ∈ cells E a b) : Edge.mk a (!b) x ∈ E := by
  obtain ⟨e,he,hx⟩ := bindMem.mp h
  exact rowRead hx ▸ he

theorem cellsLegal {α : Type} {E : List (Edge α)} {R : Rel3 α} {m d : Nat}
    (reg : Regular R m E) (cost : α → Nat) (hc : ∀ e ∈ E, total cost e.payload = d) :
    Legal R cost m d (cells E) := by
  refine ⟨?_,?_,?_⟩
  · intro a b
    apply bindUnique reg.1
    · intro e _
      unfold row
      cases (e.inp == a) && (e.raw == !b) with
      | false => exact .nil
      | true => exact oneUnique _
    · intro x _ y _ w hx hy
      exact (rowRead hx).trans (rowRead hy).symm
  · intro _ _ w hw
    exact ⟨reg.2.1 _ (cellsRead hw),hc _ (cellsRead hw)⟩
  · intro i j k a b c x y z hx hy hz fi fo t
    have e := reg.2.2 _ (cellsRead hx) _ (cellsRead hy) _ (cellsRead hz) ⟨fi,fo,t⟩
    exact ⟨congrArg Edge.inp e.1, congrArg Edge.inp e.2, notEq (congrArg Edge.raw e.1),
      notEq (congrArg Edge.raw e.2), congrArg Edge.payload e.1, congrArg Edge.payload e.2⟩

def mass {α : Type} (v : α → Nat) (T : Table α) (a b : Bool) : Nat :=
  total (price v) (T a b)

theorem cellsMass {α : Type} (v : α → Nat) (E : List (Edge α)) (a b : Bool) :
    mass v (cells E) a b = transfer v E a b := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    change total (price v) (row a b e ++ cells E a b) =
      (if (e.inp == a) && (e.raw == !b) then price v e.payload else 0) + transfer v E a b
    rw [totalAppend,← ih]
    unfold row
    cases (e.inp == a) && (e.raw == !b) <;> rfl

theorem bitRefl (a : Bool) : BitFit a a a := by cases a <;> rfl

theorem pins {a b c : Bool} (l : BitFit a b c) (r : BitFit (!a) (!b) (!c)) :
    a = b ∧ b = c := by
  cases a <;> cases b <;> cases c <;> first | exact ⟨rfl,rfl⟩ | cases l <;> cases r

def unitTable (α : Type) : Table α := fun a b => if a == b then [[]] else []

theorem unitRead {α : Type} {a b : Bool} {x : List α} (h : x ∈ unitTable α a b) :
    a = b ∧ x = [] := by
  unfold unitTable at h
  cases r : a == b with
  | true =>
    rw [r] at h
    exact ⟨boolEq r,inOne h⟩
  | false =>
    rw [r] at h
    have t : x ∈ ([] : List (List α)) := h
    cases t

theorem unitLegal {α : Type} (R : Rel3 α) (cost : α → Nat) :
    Legal R cost 0 0 (unitTable α) := by
  refine ⟨?_,?_,?_⟩
  · intro a b
    unfold unitTable
    cases a == b with
    | false => exact .nil
    | true => exact oneUnique _
  · intro _ _ w hw
    rw [(unitRead hw).2]
    exact ⟨rfl,rfl⟩
  · intro i j k a b c x y z hx hy hz fi fo _
    obtain ⟨rfl,rfl⟩ := unitRead hx
    obtain ⟨rfl,rfl⟩ := unitRead hy
    obtain ⟨rfl,rfl⟩ := unitRead hz
    have p := pins fi fo
    exact ⟨p.1,p.2,p.1,p.2,rfl,rfl⟩

end Petals.Chain
namespace Petals.Chain

def compose {α : Type} (L M : Table α) : Table α :=
  fun i j => product (L i false) (M false j) ++ product (L i true) (M true j)

theorem splitRow {α : Type} {L M : Table α} {i j : Bool} {w : List α}
    (h : w ∈ compose L M i j) :
    ∃ c, ∃ x ∈ L i c, ∃ y ∈ M c j, x ++ y = w := by
  rcases appendMem.mp h with a | b
  · exact ⟨false,productMem a⟩
  · exact ⟨true,productMem b⟩

theorem flipFit (a b c : Bool) : BitFit a b c ∨ BitFit (!a) (!b) (!c) := by
  cases a <;> cases b <;> cases c <;> first | exact .inl rfl | exact .inr rfl

theorem composeRigid {α : Type} {L M : Table α} {R : Rel3 α} {cost : α → Nat} {m d : Nat}
    (l : Legal R cost m d L) (r : Rigid R M) : Rigid R (compose L M) := by
  intro i j k a b c u v w hu hv hw fi fo t
  obtain ⟨p,x,hx,s,hs,rfl⟩ := splitRow hu
  obtain ⟨q,y,hy,g,hg,rfl⟩ := splitRow hv
  obtain ⟨o,z,hz,h,hh,rfl⟩ := splitRow hw
  have tx := (l.2.1 _ _ _ hx).1
  have ty := (l.2.1 _ _ _ hy).1
  have tz := (l.2.1 _ _ _ hz).1
  have tt := unpack (tx.trans ty.symm) (ty.trans tz.symm) t
  have left := fun f => l.2.2 hx hy hz fi f tt.1
  have right := fun f => r hs hg hh f fo tt.2
  have mid : p = q ∧ q = o := by
    rcases flipFit p q o with mid | mid
    · have e := right mid
      exact ⟨e.1,e.2.1⟩
    · have e := left mid
      exact ⟨e.2.2.1,e.2.2.2.1⟩
  have lt := left (by rw [mid.1,mid.2]; exact bitRefl _)
  have rt := right (by rw [mid.1,mid.2]; exact bitRefl _)
  obtain ⟨ij,jk,_,_,xy,yz⟩ := lt
  obtain ⟨_,_,ab,bc,sg,gh⟩ := rt
  exact ⟨ij,jk,ab,bc,by rw [xy,sg],by rw [yz,gh]⟩

theorem composeLegal {α : Type} {L M : Table α} {R : Rel3 α} {cost : α → Nat}
    {m d n e : Nat} (refl : ∀ a, R a a a) (l : Legal R cost m d L) (r : Legal R cost n e M) :
    Legal R cost (m+n) (d+e) (compose L M) := by
  refine ⟨?_,?_,composeRigid l r.2.2⟩
  · intro i j
    have width (a : Bool) : ∀ w ∈ L i a, w.length = m :=
      fun w hw => (l.2.1 i a w hw).1
    refine appendUnique (productUnique (l.1 _ _) (r.1 _ _) (width false))
      (productUnique (l.1 _ _) (r.1 _ _) (width true)) ?_
    intro w hf ht
    obtain ⟨x,hx,s,_,rfl⟩ := productMem hf
    obtain ⟨y,hy,g,_,eq⟩ := productMem ht
    have same := (concatInj ((width true _ hy).trans (width false _ hx).symm) eq).1
    subst y
    have h := l.2.2 hx hy hy (bitRefl i) rfl (togetherRefl refl x)
    exact Bool.false_ne_true h.2.2.1
  · intro i j w hw
    obtain ⟨a,x,hx,y,hy,rfl⟩ := splitRow hw
    have xh := l.2.1 i a _ hx
    have yh := r.2.1 a j _ hy
    exact ⟨by rw [appendLength,xh.1,yh.1],by rw [totalAppend,xh.2,yh.2]⟩

def walk {α : Type} (T : Table α) : Nat → Table α
  | 0 => unitTable α
  | k+1 => compose T (walk T k)

theorem walkLegal {α : Type} {T : Table α} {R : Rel3 α} {cost : α → Nat} {m d : Nat}
    (refl : ∀ a, R a a a) (h : Legal R cost m d T) (k : Nat) :
    Legal R cost (m*k) (d*k) (walk T k) := by
  induction k with
  | zero => exact unitLegal R cost
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,Nat.add_comm (m*k),Nat.add_comm (d*k)]
    exact composeLegal refl h ih

theorem composeMass {α : Type} (v : α → Nat) (L M : Table α) (a b : Bool) :
    mass v (compose L M) a b =
    mass v L a false * mass v M false b + mass v L a true * mass v M true b := by
  unfold mass compose
  rw [totalAppend,productTotal,productTotal]

end Petals.Chain
namespace Petals.Chain

theorem swapFour (a b c d : Nat) : (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [← Nat.add_assoc, Nat.add_right_comm a b, Nat.add_assoc]

def score {α : Type} (v : α → Nat) (T : Table α) (a : Bool) (x y : Nat) : Nat :=
  mass v T a false*x + mass v T a true*y

theorem scoreStep {α : Type} (v : α → Nat) (L M : Table α) (a : Bool) (x y : Nat) :
    score v (compose L M) a x y = mass v L a false * score v M false x y +
      mass v L a true * score v M true x y := by
  unfold score
  rw [composeMass,composeMass,distribute,distribute,swapFour]
  rw [Nat.mul_add,Nat.mul_add,assoc,assoc,assoc,assoc]

theorem liftRow {a b x y u g h n d k : Nat}
    (p : n * u ≤ d * (a*x + b*y)) (sx : n^k * x ≤ d^k * g) (sy : n^k * y ≤ d^k * h) :
    n^(k+1) * u ≤ d^(k+1) * (a*g + b*h) := by
  calc
    _ = n^k * (n * u) := by rw [Nat.pow_succ,assoc]
    _ ≤ n^k * (d * (a*x + b*y)) := Nat.mul_le_mul_left _ p
    _ = d * (a*(n^k*x) + b*(n^k*y)) := by
      rw [move (n^k) d,Nat.mul_add (n^k),move (n^k) a,move (n^k) b]
    _ ≤ d * (a*(d^k*g) + b*(d^k*h)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ sx) (Nat.mul_le_mul_left _ sy))
    _ = _ := by
      rw [move a (d^k),move b (d^k),← Nat.mul_add,← assoc,Nat.mul_comm d,Nat.pow_succ]

theorem iterate {α : Type} (v : α → Nat) (T : Table α) (x y num den : Nat)
    (h0 : num*x ≤ den*score v T false x y)
    (h1 : num*y ≤ den*score v T true x y) (k : Nat) :
    num^k*x ≤ den^k*score v (walk T k) false x y ∧
    num^k*y ≤ den^k*score v (walk T k) true x y := by
  induction k with
  | zero =>
    change 1*x ≤ 1*(1*x+0*y) ∧ 1*y ≤ 1*(0*x+1*y)
    rw [Nat.zero_mul,Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.one_mul,Nat.one_mul,
      Nat.one_mul,Nat.one_mul]
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ k ih =>
    rw [walk,scoreStep,scoreStep]
    exact ⟨liftRow h0 ih.1 ih.2,liftRow h1 ih.1 ih.2⟩

theorem terminal {α : Type} (v : α → Nat) (T : Table α) (x y : Nat) :
    ∃ b, score v T false x y ≤ (x+y)*mass v T false b := by
  have bound (b : Bool) (p : mass v T false false ≤ mass v T false b)
      (q : mass v T false true ≤ mass v T false b) :
      score v T false x y ≤ (x+y)*mass v T false b := by
    rw [Nat.mul_comm,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ p) (Nat.mul_le_mul_right _ q)
  rcases Nat.le_total (mass v T false false) (mass v T false true) with h | h
  · exact ⟨true,bound true h (Nat.le_refl _)⟩
  · exact ⟨false,bound false (Nat.le_refl _) h⟩

end Petals.Chain
namespace Petals
open Chain

theorem chainBound {α : Type} {R : Rel3 α} {m d : Nat} {E : List (Edge α)}
    (refl : ∀ a, R a a a) (reg : Regular R m E)
    (cost v : α → Nat) (hc : ∀ e ∈ E, total cost e.payload = d)
    (x y num den : Nat)
    (h0 : num*x ≤ den*(transfer v E false false*x + transfer v E false true*y))
    (h1 : num*y ≤ den*(transfer v E true false*x + transfer v E true true*y)) (k : Nat) :
    ∃ L : List (List α), L.Nodup ∧ Diagonal (Together R) L ∧
      (∀ w ∈ L, w.length = m*k ∧ total cost w = d*k) ∧
      num^k * x ≤ den^k * ((x+y) * total (price v) L) := by
  have lo : num*x ≤ den * score v (cells E) false x y := by
    unfold score
    rw [cellsMass,cellsMass]
    exact h0
  have hi : num*y ≤ den * score v (cells E) true x y := by
    unfold score
    rw [cellsMass,cellsMass]
    exact h1
  have t := (iterate v (cells E) x y num den lo hi k).1
  have ok := walkLegal refl (cellsLegal reg cost hc) k
  obtain ⟨b,hb⟩ := terminal v (walk (cells E) k) x y
  refine ⟨walk (cells E) k false b, ok.1 _ _,?_,ok.2.1 _ _,Nat.le_trans t (Nat.mul_le_mul_left _ hb)⟩
  intro u hu v' hv w hw fit
  exact (ok.2.2 hu hv hw (bitRefl false) (bitRefl (!b)) fit).2.2.2.2

end Petals

namespace Petals.Braid
variable {α β : Type}

theorem boolEq {a b : Bool} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> cases h <;> rfl

theorem selected {P : α → Bool} {L : List α} {x : α} (h : x ∈ L.filter P) :
    x ∈ L ∧ P x = true := by
  induction L with
  | nil => cases h
  | cons a t ih =>
    rw [List.filter] at h
    split at h
    · rename_i hpa
      cases h with
      | head => exact ⟨.head _,hpa⟩
      | tail _ hm => exact ⟨.tail _ (ih hm).1,(ih hm).2⟩
    · exact ⟨.tail _ (ih h).1,(ih h).2⟩

theorem filterUnique {L : List α} (n : L.Nodup) (P : α → Bool) : (L.filter P).Nodup := by
  induction n with
  | nil => exact .nil
  | @cons a t atail _ ih =>
    rw [List.filter]
    split
    · exact .cons (fun x h => atail x (selected h).1) ih
    · exact ih

def cross (A : List α) (B : List (List α)) : List (List α) :=
  A.flatMap fun a => B.map (List.cons a)

theorem crossMem {A : List α} {B : List (List α)} {p : List α} (h : p ∈ cross A B) :
    ∃ a ∈ A, ∃ t ∈ B, p = a :: t := by
  obtain ⟨a,ha,hs⟩ := bindMem.mp h
  obtain ⟨t,ht,rfl⟩ := imageMem.mp hs
  exact ⟨a,ha,t,ht,rfl⟩

theorem crossUnique {A : List α} {B : List (List α)} (u : A.Nodup) (v : B.Nodup) :
    (cross A B).Nodup := by
  apply bindUnique u
  · intro a _
    exact imageUnique v fun _ _ _ _ e => (List.cons.inj e).2
  · intro x _ y _ z hz hw
    obtain ⟨_,_,rfl⟩ := imageMem.mp hz
    obtain ⟨_,_,e⟩ := imageMem.mp hw
    exact (List.cons.inj e.symm).1

abbrev Load (α : Type) := List (Strand α)

def cargo : Load α → List α
  | [] => []
  | p :: ps => showPath p ++ cargo ps

def Match3 {α : Type} (x y z : α) : Prop := x = y ∧ y = z

theorem tie {a b c : α} {x y z : List α} (e : Match3 a b c) (f : Match3 x y z) :
    Match3 (a::x) (b::y) (c::z) :=
  ⟨by rw [e.1,f.1],by rw [e.2,f.2]⟩

def below : Nat → List Nat
  | 0 => []
  | n+1 => n :: below n

theorem less {n x : Nat} (h : x ∈ below n) : x < n := by
  induction n with
  | zero => cases h
  | succ n ih =>
    rw [below] at h
    cases h with
    | head => exact Nat.lt_succ_self _
    | tail _ g => exact Nat.le.step (ih g)

theorem matchMap {β γ : Type} {a b c : β} (f : β → γ) (h : Match3 a b c) :
    Match3 (f a) (f b) (f c) := ⟨congrArg f h.1,congrArg f h.2⟩

abbrev Polys := Bool → Bool → List Nat

def mix (u v : Nat) : List Nat → List Nat → List Nat
  | [] => fun ys => ys.map (Nat.mul v)
  | x :: xs => fun ys => match ys with
    | [] => (x::xs).map (Nat.mul u)
    | y :: zs => (u*x+v*y) :: mix u v xs zs

def grow (M : Matrix) (P : Polys) (a b : Bool) : List Nat :=
  let q := mix (M a false) (M a true) (P false b) (P true b)
  if a then 0 :: q else q ++ [0]

def paths (M : Matrix) : Nat → Polys
  | 0 => fun a b => if a then [0,val b] else [val (!b),0]
  | t+1 => grow M (paths M t)

def collect (T : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => (if T 0 then x else 0) + collect (fun k => T (k+1)) xs

def mat (i j k l : Nat) (a b : Bool) : Nat :=
  if a then (if b then l else k) else (if b then j else i)

def Scaled (s d : Nat) (M N : Matrix) : Prop :=
  ∀ a b, s*M a b ≤ d*N a b

def scale : Nat := 100000000000
def fee (v : α → Nat) (a b : Bool) (e : Edge α) : Nat :=
  if (e.inp == a) && (e.raw == !b) then price v e.payload else 0

theorem totalFilter (v : α → Nat) (P : α → Bool) (L : List α) :
    total v (L.filter P) = total (fun x => if P x then v x else 0) L := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [List.filter,total]
    cases h : P a
    · exact ih.trans (Nat.zero_add _).symm
    · exact congrArg (Nat.add (v a)) ih

theorem totalZero (L : List α) : total (fun _ => 0) L = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih => exact (Nat.zero_add _).trans ih

theorem scaleProduct {s d t e x y z u : Nat} (h : s*x ≤ d*y) (k : t*z ≤ e*u) :
    (s*t)*(x*z) ≤ (d*e)*(y*u) := by
  rw [permute s,permute d]
  exact Nat.mul_le_mul h k

theorem scaleSum {s d x y z u : Nat} (h : s*x ≤ d*y) (k : s*z ≤ d*u) :
    s*(x+z) ≤ d*(y+u) := by
  rw [Nat.mul_add,Nat.mul_add]
  exact Nat.add_le_add h k

theorem scaleList {s d : Nat} {f g : α → Nat} (L : List α)
    (h : ∀ a ∈ L, s*f a ≤ d*g a) : s*total f L ≤ d*total g L := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons a t ih => exact scaleSum (h _ (.head _)) (ih fun b hb => h b (.tail a hb))

theorem cancelBase {S D b x y z : Nat} (e : 0 < b)
    (p : b*x ≤ scale*y) (h : S*y ≤ b*D*z) : S*x ≤ scale*D*z := by
  apply Nat.le_of_mul_le_mul_left _ e
  calc b*(S*x)
      _ = S*(b*x) := twist b S x
      _ ≤ S*(scale*y) := Nat.mul_le_mul_left S p
      _ = scale*(S*y) := twist S scale y
      _ ≤ scale*(b*D*z) := Nat.mul_le_mul_left scale h
      _ = b*(scale*D*z) := by rw [assoc b D,twist,assoc scale D]

def Panel (R : Rel3 α) (test v : α → Nat) (s d n : Nat) (M : Matrix) : Prop :=
  ∃ E : List (Edge α), Regular R n E ∧
    (∀ e ∈ E, total test e.payload = 0) ∧ Scaled (s^n) (scale*d^n) M (transfer v E)

theorem panelStart {R : Rel3 α} {E : List (Edge α)} {s d : Nat} {test v : α → Nat}
    {M : Matrix} (reg : Regular R 1 E) (ok : ∀ e ∈ E, ∀ a ∈ e.payload, test a = 0)
    (h : Scaled s (scale*d) M (transfer v E)) : Panel R test v s d 1 M := by
  refine ⟨E,reg,?_,?_⟩
  · intro e he
    exact (totalCongr _ (ok e he)).trans (totalZero _)
  · rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_zero,Nat.pow_zero,Nat.one_mul,Nat.one_mul]
    exact h

def Supports (M : Matrix) (x y : Nat) : Prop :=
  0 < x ∧ scale*x ≤ M false false*x + M false true*y ∧
  scale*y ≤ M true false*x + M true true*y

theorem liftIneq {s d x y z : Nat} {M N : Matrix} {a : Bool}
    (h : Scaled s (scale*d) M N) (up : scale*z ≤ M a false*x + M a true*y) :
    s*z ≤ d*(N a false*x + N a true*y) := by
  have t := Nat.add_le_add (Nat.mul_le_mul_right x (h a false)) (Nat.mul_le_mul_right y (h a true))
  rw [assoc,assoc s,assoc (scale*d),assoc (scale*d),← Nat.mul_add,← Nat.mul_add,
    assoc scale] at t
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < scale)
  rw [twist scale s]
  exact Nat.le_trans (Nat.mul_le_mul_left s up) t

def Offered (R : Rel3 α) (test v : α → Nat) (m u d : Nat) : Prop :=
  ∃ L : List (List α), L.Nodup ∧ Diagonal (Together R) L ∧
    (∀ w ∈ L, w.length = m ∧ ∀ a ∈ w, test a = 0) ∧
    u ≤ d * total (price v) L

theorem allZero {test : α → Nat} {w : List α} (g : total test w = 0) :
    ∀ a ∈ w, test a = 0 := by
  induction w with
  | nil => intro a ha; cases ha
  | cons a t ih =>
    rw [total] at g
    intro b hb
    cases hb with
    | head =>
      exact Nat.le_antisymm (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq g)) (Nat.zero_le _)
    | tail _ hm =>
      exact ih (Nat.le_antisymm (Nat.le_trans (Nat.le_add_left _ _)
        (Nat.le_of_eq g)) (Nat.zero_le _)) b hm

theorem offer {R : Rel3 α} {s d n x y : Nat} {test v : α → Nat}
    {M : Matrix} (refl : ∀ a, R a a a) (h : Panel R test v s d n M)
    (p : Supports M x y) (k : Nat) :
    Offered R test v (n*k) (s^(n*k)) ((x+y)*d^(n*k)) := by
  obtain ⟨E,reg,cost,rate⟩ := h
  obtain ⟨L,nd,rigid,len,sz⟩ := chainBound refl reg test v cost x y (s^n) (d^n)
    (liftIneq rate p.2.1) (liftIneq rate p.2.2) k
  refine ⟨L,nd,rigid,?_,?_⟩
  · intro w hw
    have z := (len w hw).2
    rw [Nat.zero_mul] at z
    exact ⟨(len w hw).1,allZero z⟩
  · rw [Chain.powTimes,Chain.powTimes,Nat.mul_comm (x+y),assoc]
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ p.1) sz

end Petals.Braid

namespace Petals

def bit (m i : Nat) : Bool := decide ((m / 2^i) % 2 = 1)

def trit (m i : Nat) : Nat := (m / 3^i) % 3

def zero7 (a b c : Nat) : Prop :=
  ∀ i : Nat, i < 7 → (trit a i + trit b i + trit c i) % 3 = 0

def H : List Nat :=
  [31, 47, 55, 59, 61, 62, 75, 77, 85, 86, 90, 99, 102, 108, 113, 120, 135, 142, 147, 153,
   156, 165, 169, 170, 178, 180, 192]

def capA : List Nat :=
  [14, 16, 23, 25, 32, 34, 46, 47, 48, 51, 59, 61, 64, 65, 66, 69, 86, 88, 93, 96, 102, 105,
   109, 110, 126, 136, 137, 144, 167, 169, 174, 177, 183, 186, 190, 191, 207, 217, 218, 225,
   248, 250, 255, 258, 264, 267, 271, 272, 288, 298, 299, 306, 491, 493, 498, 501, 507, 510,
   514, 515, 531, 541, 542, 549, 1093, 1094, 1096, 1097, 1102, 1106, 1120, 1124, 1129, 1130,
   1132, 1133, 1135, 1136, 1137, 1140, 1143, 1152, 1161, 1174, 1178, 1188, 1210, 1214, 1297,
   1298, 1299, 1302, 1305, 1314, 1323, 1336, 1340, 1350, 1372, 1376, 1417, 1418, 1420, 1421,
   1426, 1430, 1444, 1448, 1453, 1454, 1456, 1457, 1822, 1823, 1825, 1826, 1831, 1835, 1849,
   1853, 1858, 1859, 1861, 1862, 1864, 1865, 1866, 1869, 1872, 1881, 1890, 1903, 1907, 1917,
   1939, 1943, 2026, 2027, 2028, 2031, 2034, 2043, 2052, 2065, 2069, 2079, 2101, 2105, 2146,
   2147, 2149, 2150, 2155, 2159, 2173, 2177, 2182, 2183, 2185, 2186]

def capB : List Nat :=
  [338, 340, 347, 349, 356, 358, 370, 371, 372, 375, 383, 385, 388, 389, 390, 393, 419, 421,
   428, 430, 437, 439, 451, 452, 453, 456, 464, 466, 469, 470, 471, 474, 581, 583, 590, 592,
   599, 601, 613, 614, 615, 618, 626, 628, 631, 632, 633, 636, 662, 664, 671, 673, 680, 682,
   694, 695, 696, 699, 707, 709, 712, 713, 714, 717, 743, 745, 752, 754, 761, 763, 775, 776,
   777, 780, 788, 790, 793, 794, 795, 798, 815, 817, 820, 821, 829, 830, 840, 843, 855, 867,
   870, 873, 896, 898, 901, 902, 910, 911, 921, 924, 936, 948, 951, 954, 977, 979, 982, 983,
   991, 992, 1002, 1005, 1017, 1029, 1032, 1035, 1220, 1222, 1225, 1226, 1234, 1235, 1245,
   1248, 1260, 1272, 1275, 1278, 1472, 1474, 1481, 1483, 1490, 1492, 1504, 1505, 1506, 1509,
   1517, 1519, 1522, 1523, 1524, 1527, 1544, 1546, 1549, 1550, 1558, 1559, 1569, 1572, 1584,
   1596, 1599, 1602, 1625, 1627, 1630, 1631, 1639, 1640, 1650, 1653, 1665, 1677, 1680, 1683,
   1706, 1708, 1711, 1712, 1720, 1721, 1731, 1734, 1746, 1758, 1761, 1764, 1949, 1951, 1954,
   1955, 1963, 1964, 1974, 1977, 1989, 2001, 2004, 2007]

end Petals

namespace Petals

def strictlyAfter (a : Nat) : List Nat → Bool
  | [] => true
  | b :: L => decide (a < b) && strictlyAfter b L

theorem afterSound {a : Nat} {L : List Nat} (h : strictlyAfter a L = true) :
    (∀ x ∈ L, a < x) ∧ L.Nodup := by
  induction L generalizing a with
  | nil => exact ⟨fun _ h => (nomatch h), .nil⟩
  | cons b L ih =>
    have hh := (conjunction (p := decide (a < b)) (q := strictlyAfter b L)).mp h
    have hab : a < b := of_decide_eq_true hh.1
    have tail := ih hh.2
    constructor
    · intro x hx
      cases hx with
      | head => exact hab
      | tail _ hm => exact Nat.lt_trans hab (tail.1 x hm)
    · refine .cons ?_ tail.2
      intro x hx e
      cases e
      exact Nat.lt_irrefl _ (tail.1 b hx)

theorem numbersUnique {L : List Nat} (h : strictlyAfter 0 L = true) : L.Nodup :=
  (afterSound h).2

theorem digitsBound {A : List Nat} {n : Nat}
    (h : A.all (fun a => decide (a < n)) = true) : ∀ a ∈ A, a < n := by
  intro a ha
  exact of_decide_eq_true ((every _ A).mp h a ha)

theorem H_nodup : H.Nodup := numbersUnique (by decide +kernel)

theorem capA_length : capA.length = 160 := by decide +kernel

theorem capA_nodup : capA.Nodup := numbersUnique (by decide +kernel)

theorem capB_length : capB.length = 192 := by decide +kernel

theorem capB_nodup : capB.Nodup := numbersUnique (by decide +kernel)

end Petals

namespace Petals

def partMask (d n t j : Nat) : Nat :=
  let w := 2 ^ (d ^ n)
  t / (w ^ j) % w

def vacant (x y z : Nat) : Bool := x == 0 || y == 0 || z == 0

def separateBits : Nat → Nat → Nat → Nat → Bool
  | 0 => vacant
  | k+1 => fun x y z =>
    vacant x y z ||
      let s := partMask 2 k
      let f := separateBits k
      (f (s x 0) (s y 0) (s z 0) &&
       f (s x 0) (s y 0) (s z 1) &&
       f (s x 0) (s y 1) (s z 0) &&
       f (s x 1) (s y 0) (s z 0) &&
       f (s x 1) (s y 1) (s z 1))

def rigidBits : Nat → Nat → Bool
  | 0 => fun _ => true
  | k+1 => fun x =>
    let s := partMask 2 k x
    x == 0 ||
      (rigidBits k (s 0) && rigidBits k (s 1) &&
       separateBits k (s 0) (s 0) (s 1))

def separateTrits : Nat → Nat → Nat → Nat → Bool
  | 0 => vacant
  | k+1 => fun x y z =>
    vacant x y z ||
      let s := partMask 3 k
      let f := separateTrits k
      (f (s x 0) (s y 0) (s z 0) &&
       f (s x 1) (s y 1) (s z 1) &&
       f (s x 2) (s y 2) (s z 2) &&
       f (s x 0) (s y 1) (s z 2) &&
       f (s x 0) (s y 2) (s z 1) &&
       f (s x 1) (s y 0) (s z 2) &&
       f (s x 1) (s y 2) (s z 0) &&
       f (s x 2) (s y 0) (s z 1) &&
       f (s x 2) (s y 1) (s z 0))

def rigidTrits : Nat → Nat → Bool
  | 0 => fun _ => true
  | k+1 => fun x =>
    let s := partMask 3 k x
    x == 0 ||
      (rigidTrits k (s 0) && rigidTrits k (s 1) && rigidTrits k (s 2) &&
       separateTrits k (s 0) (s 1) (s 2))

end Petals

namespace Petals

def binaryDigit (a i : Nat) : Nat := if bit a i then 1 else 0

def followMask (d : Nat) (digit : Nat → Nat → Nat) (a : Nat) : Nat → Nat → Bool
  | 0 => fun s => !(s == 0)
  | k+1 => fun s => !(s == 0) && followMask d digit a k (partMask d k s (digit a k))

def rebuild (d : Nat) (digit : Nat → Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => rebuild d digit a k + digit a k * d^k

def covered (d : Nat) (digit : Nat → Nat → Nat) (n s : Nat) (L : List Nat) : Bool :=
  L.all fun a => followMask d digit a n s && (rebuild d digit a n == a)

theorem coveredAt {d n s : Nat} {digit : Nat → Nat → Nat} {L : List Nat}
    (h : covered d digit n s L = true) {a : Nat} (ha : a ∈ L) :
    followMask d digit a n s = true ∧ rebuild d digit a n = a := by
  have hh := (every (fun x => followMask d digit x n s && (rebuild d digit x n == x)) L).mp h a ha
  have p := conjunction.mp hh
  exact ⟨p.1, Nat.eq_of_beq_eq_true p.2⟩

theorem nonzeroMask {d n s a : Nat} {digit : Nat → Nat → Nat}
    (h : followMask d digit a n s = true) : (s == 0) = false := by
  have hn : (!(s == 0)) = true := by
    cases n with
    | zero => exact h
    | succ k =>
      exact ((conjunction (p := !(s == 0))
        (q := followMask d digit a k (partMask d k s (digit a k)))).mp h).1
  cases e : s == 0 with
  | false => rfl
  | true => rw [e] at hn; cases hn

theorem descendMask {d n s a : Nat} {digit : Nat → Nat → Nat}
    (h : followMask d digit a (n+1) s = true) :
    followMask d digit a n (partMask d n s (digit a n)) = true :=
  ((conjunction (p := !(s == 0))
    (q := followMask d digit a n (partMask d n s (digit a n)))).mp h).2

theorem occupied {d n x y z a b c : Nat} {digit : Nat → Nat → Nat}
    (ha : followMask d digit a n x = true)
    (hb : followMask d digit b n y = true)
    (hc : followMask d digit c n z = true) : vacant x y z = false := by
  unfold vacant
  rw [nonzeroMask ha, nonzeroMask hb, nonzeroMask hc]
  rfl

theorem uniqueCodes {d n s : Nat} {digit : Nat → Nat → Nat} {L : List Nat}
    {R : Rel3 Nat} (h : covered d digit n s L = true)
    (u : ∀ a b c, followMask d digit a n s = true → followMask d digit b n s = true →
      followMask d digit c n s = true → R a b c →
      rebuild d digit a n = rebuild d digit b n ∧ rebuild d digit b n = rebuild d digit c n) :
    Diagonal R L := by
  intro a ha b hb c hc r
  have p := coveredAt h ha
  have q := coveredAt h hb
  have t := coveredAt h hc
  have v := u a b c p.1 q.1 t.1 r
  rw [p.2, q.2, t.2] at v
  exact v

theorem rebuildStep {d k a b c : Nat} {digit : Nat → Nat → Nat}
    (ha : digit a k = digit b k) (hb : digit b k = digit c k)
    (h : rebuild d digit a k = rebuild d digit b k ∧ rebuild d digit b k = rebuild d digit c k) :
    rebuild d digit a (k+1) = rebuild d digit b (k+1) ∧
    rebuild d digit b (k+1) = rebuild d digit c (k+1) := by
  change rebuild d digit a k + digit a k * d^k = rebuild d digit b k + digit b k * d^k ∧
    rebuild d digit b k + digit b k * d^k = rebuild d digit c k + digit c k * d^k
  rw [ha, hb, h.1, h.2]
  exact ⟨rfl, rfl⟩

end Petals

namespace Petals

def bitRows (n a b c : Nat) : Prop :=
  ∀ i : Nat, i < n → BitFit (bit a i) (bit b i) (bit c i)

def tritRows (n a b c : Nat) : Prop :=
  ∀ i : Nat, i < n → (trit a i + trit b i + trit c i) % 3 = 0

theorem bitAlternatives (a b c k : Nat) (h : BitFit (bit a k) (bit b k) (bit c k)) :
    (binaryDigit a k = 0 ∧ binaryDigit b k = 0 ∧ binaryDigit c k = 0) ∨
    (binaryDigit a k = 0 ∧ binaryDigit b k = 0 ∧ binaryDigit c k = 1) ∨
    (binaryDigit a k = 0 ∧ binaryDigit b k = 1 ∧ binaryDigit c k = 0) ∨
    (binaryDigit a k = 1 ∧ binaryDigit b k = 0 ∧ binaryDigit c k = 0) ∨
    (binaryDigit a k = 1 ∧ binaryDigit b k = 1 ∧ binaryDigit c k = 1) := by
  revert h
  unfold binaryDigit BitFit
  cases bit a k <;> cases bit b k <;> cases bit c k <;> decide

theorem rotateBits {n a b c : Nat} (h : bitRows n a b c) : bitRows n b c a := by
  intro i hi
  have t := h i hi
  revert t
  unfold BitFit
  cases bit a i <;> cases bit b i <;> cases bit c i <;> decide

theorem oneTrit (a i : Nat) : trit a i = 0 ∨ trit a i = 1 ∨ trit a i = 2 := by
  have p : trit a i < 3 := Nat.mod_lt _ (by decide)
  cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ p) with
  | inr h => exact Or.inr (Or.inr h)
  | inl h =>
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inr h' => exact Or.inr (Or.inl h')
    | inl h' => exact Or.inl (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h'))

theorem tritAlternatives (a b c k : Nat)
    (h : (trit a k + trit b k + trit c k) % 3 = 0) :
    (trit a k = 0 ∧ trit b k = 0 ∧ trit c k = 0) ∨
    (trit a k = 1 ∧ trit b k = 1 ∧ trit c k = 1) ∨
    (trit a k = 2 ∧ trit b k = 2 ∧ trit c k = 2) ∨
    (trit a k = 0 ∧ trit b k = 1 ∧ trit c k = 2) ∨
    (trit a k = 0 ∧ trit b k = 2 ∧ trit c k = 1) ∨
    (trit a k = 1 ∧ trit b k = 0 ∧ trit c k = 2) ∨
    (trit a k = 1 ∧ trit b k = 2 ∧ trit c k = 0) ∨
    (trit a k = 2 ∧ trit b k = 0 ∧ trit c k = 1) ∨
    (trit a k = 2 ∧ trit b k = 1 ∧ trit c k = 0) := by
  revert h
  rcases oneTrit a k with ha|ha|ha <;>
    rcases oneTrit b k with hb|hb|hb <;>
      rcases oneTrit c k with hc|hc|hc <;>
        rw [ha, hb, hc] <;> decide

theorem rotateTrits {n a b c : Nat} (h : tritRows n a b c) : tritRows n b c a := by
  intro i hi
  have t := h i hi
  rw [Nat.add_comm (trit a i) (trit b i), Nat.add_assoc,
      Nat.add_comm (trit a i) (trit c i), ← Nat.add_assoc] at t
  exact t

theorem flipTrits {n a b c : Nat} (h : tritRows n a b c) : tritRows n b a c := by
  intro i hi
  rw [Nat.add_comm (trit b i)]
  exact h i hi

end Petals

namespace Petals

theorem separateBitsSound {n x y z a b c : Nat}
    (h : separateBits n x y z = true)
    (ha : followMask 2 binaryDigit a n x = true)
    (hb : followMask 2 binaryDigit b n y = true)
    (hc : followMask 2 binaryDigit c n z = true)
    (r : bitRows n a b c) : False := by
  induction n generalizing x y z with
  | zero =>
    have e : vacant x y z = true := h
    rw [occupied ha hb hc] at e
    cases e
  | succ k ih =>
    rw [separateBits] at h
    rcases disjunction.mp h with e|v
    · rw [occupied ha hb hc] at e
      cases e
    have lower : bitRows k a b c := fun i hi => r i (Nat.lt_succ_of_lt hi)
    have u := descendMask ha
    have w := descendMask hb
    have t := descendMask hc
    obtain ⟨partFour, p111⟩ := conjunction.mp v
    obtain ⟨part3, p100⟩ := conjunction.mp partFour
    obtain ⟨part2, p010⟩ := conjunction.mp part3
    obtain ⟨p000, p001⟩ := conjunction.mp part2
    rcases bitAlternatives a b c k (r k (Nat.lt_succ_self k)) with
      ⟨ea, eb, ec⟩ |
      ⟨ea, eb, ec⟩ |
      ⟨ea, eb, ec⟩ |
      ⟨ea, eb, ec⟩ |
      ⟨ea, eb, ec⟩
    · rw [ea] at u
      rw [eb] at w
      rw [ec] at t
      exact ih p000 u w t lower
    · rw [ea] at u
      rw [eb] at w
      rw [ec] at t
      exact ih p001 u w t lower
    · rw [ea] at u
      rw [eb] at w
      rw [ec] at t
      exact ih p010 u w t lower
    · rw [ea] at u
      rw [eb] at w
      rw [ec] at t
      exact ih p100 u w t lower
    · rw [ea] at u
      rw [eb] at w
      rw [ec] at t
      exact ih p111 u w t lower

theorem rigidBitsSound {n x a b c : Nat}
    (h : rigidBits n x = true)
    (ha : followMask 2 binaryDigit a n x = true)
    (hb : followMask 2 binaryDigit b n x = true)
    (hc : followMask 2 binaryDigit c n x = true)
    (r : bitRows n a b c) :
    rebuild 2 binaryDigit a n = rebuild 2 binaryDigit b n ∧
    rebuild 2 binaryDigit b n = rebuild 2 binaryDigit c n := by
  induction n generalizing x with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [rigidBits] at h
    rcases disjunction.mp h with e|v
    · rw [nonzeroMask ha] at e
      cases e
    have lower : bitRows k a b c := fun i hi => r i (Nat.lt_succ_of_lt hi)
    have u := descendMask ha
    have w := descendMask hb
    have t := descendMask hc
    obtain ⟨part2, pmix⟩ := conjunction.mp v
    obtain ⟨p000, p111⟩ := conjunction.mp part2
    rcases bitAlternatives a b c k (r k (Nat.lt_succ_self k)) with
      ⟨ea, eb, ec⟩ |
      ⟨ea, eb, ec⟩ |
      ⟨ea, eb, ec⟩ |
      ⟨ea, eb, ec⟩ |
      ⟨ea, eb, ec⟩
    · rw [ea] at u
      rw [eb] at w
      rw [ec] at t
      exact rebuildStep (ea.trans eb.symm) (eb.trans ec.symm)
        (ih p000 u w t lower)
    · rw [ea] at u
      rw [eb] at w
      rw [ec] at t
      exact False.elim (separateBitsSound pmix u w t lower)
    · rw [ea] at u
      rw [eb] at w
      rw [ec] at t
      exact False.elim (separateBitsSound pmix t u w (rotateBits (rotateBits lower)))
    · rw [ea] at u
      rw [eb] at w
      rw [ec] at t
      exact False.elim (separateBitsSound pmix w t u (rotateBits lower))
    · rw [ea] at u
      rw [eb] at w
      rw [ec] at t
      exact rebuildStep (ea.trans eb.symm) (eb.trans ec.symm)
        (ih p111 u w t lower)

end Petals

namespace Petals

theorem separateTritsSound {n x y z a b c : Nat}
    (h : separateTrits n x y z = true)
    (ha : followMask 3 trit a n x = true)
    (hb : followMask 3 trit b n y = true)
    (hc : followMask 3 trit c n z = true)
    (r : tritRows n a b c) : False := by
  induction n generalizing x y z with
  | zero =>
    have e : vacant x y z = true := h
    rw [occupied ha hb hc] at e
    cases e
  | succ k ih =>
    rw [separateTrits] at h
    rcases disjunction.mp h with e|v
    · rw [occupied ha hb hc] at e
      cases e
    have lower : tritRows k a b c := fun i hi => r i (Nat.lt_succ_of_lt hi)
    have u := descendMask ha
    have w := descendMask hb
    have t := descendMask hc
    obtain ⟨part8, p210⟩ := conjunction.mp v
    obtain ⟨part7, p201⟩ := conjunction.mp part8
    obtain ⟨part6, p120⟩ := conjunction.mp part7
    obtain ⟨part5, p102⟩ := conjunction.mp part6
    obtain ⟨partFour, p021⟩ := conjunction.mp part5
    obtain ⟨part3, p012⟩ := conjunction.mp partFour
    obtain ⟨part2, p222⟩ := conjunction.mp part3
    obtain ⟨p000, p111⟩ := conjunction.mp part2
    rcases tritAlternatives a b c k (r k (Nat.lt_succ_self k)) with
      ⟨ea, eb, ec⟩ |
      ⟨ea, eb, ec⟩ |
      ⟨ea, eb, ec⟩ |
      ⟨ea, eb, ec⟩ |
      ⟨ea, eb, ec⟩ |
      ⟨ea, eb, ec⟩ |
      ⟨ea, eb, ec⟩ |
      ⟨ea, eb, ec⟩ |
      ⟨ea, eb, ec⟩
    · rw [ea] at u
      rw [eb] at w
      rw [ec] at t
      exact ih p000 u w t lower
    · rw [ea] at u
      rw [eb] at w
      rw [ec] at t
      exact ih p111 u w t lower
    · rw [ea] at u
      rw [eb] at w
      rw [ec] at t
      exact ih p222 u w t lower
    · rw [ea] at u
      rw [eb] at w
      rw [ec] at t
      exact ih p012 u w t lower
    · rw [ea] at u
      rw [eb] at w
      rw [ec] at t
      exact ih p021 u w t lower
    · rw [ea] at u
      rw [eb] at w
      rw [ec] at t
      exact ih p102 u w t lower
    · rw [ea] at u
      rw [eb] at w
      rw [ec] at t
      exact ih p120 u w t lower
    · rw [ea] at u
      rw [eb] at w
      rw [ec] at t
      exact ih p201 u w t lower
    · rw [ea] at u
      rw [eb] at w
      rw [ec] at t
      exact ih p210 u w t lower

theorem rigidTritsSound {n x a b c : Nat}
    (h : rigidTrits n x = true)
    (ha : followMask 3 trit a n x = true)
    (hb : followMask 3 trit b n x = true)
    (hc : followMask 3 trit c n x = true)
    (r : tritRows n a b c) :
    rebuild 3 trit a n = rebuild 3 trit b n ∧
    rebuild 3 trit b n = rebuild 3 trit c n := by
  induction n generalizing x with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [rigidTrits] at h
    rcases disjunction.mp h with e|v
    · rw [nonzeroMask ha] at e
      cases e
    have lower : tritRows k a b c := fun i hi => r i (Nat.lt_succ_of_lt hi)
    have u := descendMask ha
    have w := descendMask hb
    have t := descendMask hc
    obtain ⟨part3, pmix⟩ := conjunction.mp v
    obtain ⟨part2, p222⟩ := conjunction.mp part3
    obtain ⟨p000, p111⟩ := conjunction.mp part2
    rcases tritAlternatives a b c k (r k (Nat.lt_succ_self k)) with
      ⟨ea, eb, ec⟩ |
      ⟨ea, eb, ec⟩ |
      ⟨ea, eb, ec⟩ |
      ⟨ea, eb, ec⟩ |
      ⟨ea, eb, ec⟩ |
      ⟨ea, eb, ec⟩ |
      ⟨ea, eb, ec⟩ |
      ⟨ea, eb, ec⟩ |
      ⟨ea, eb, ec⟩
    · rw [ea] at u
      rw [eb] at w
      rw [ec] at t
      exact rebuildStep (ea.trans eb.symm) (eb.trans ec.symm)
        (ih p000 u w t lower)
    · rw [ea] at u
      rw [eb] at w
      rw [ec] at t
      exact rebuildStep (ea.trans eb.symm) (eb.trans ec.symm)
        (ih p111 u w t lower)
    · rw [ea] at u
      rw [eb] at w
      rw [ec] at t
      exact rebuildStep (ea.trans eb.symm) (eb.trans ec.symm)
        (ih p222 u w t lower)
    · rw [ea] at u
      rw [eb] at w
      rw [ec] at t
      exact False.elim (separateTritsSound pmix u w t lower)
    · rw [ea] at u
      rw [eb] at w
      rw [ec] at t
      exact False.elim (separateTritsSound pmix u t w (rotateTrits (flipTrits lower)))
    · rw [ea] at u
      rw [eb] at w
      rw [ec] at t
      exact False.elim (separateTritsSound pmix w u t (flipTrits lower))
    · rw [ea] at u
      rw [eb] at w
      rw [ec] at t
      exact False.elim (separateTritsSound pmix t u w (rotateTrits (rotateTrits lower)))
    · rw [ea] at u
      rw [eb] at w
      rw [ec] at t
      exact False.elim (separateTritsSound pmix w t u (rotateTrits lower))
    · rw [ea] at u
      rw [eb] at w
      rw [ec] at t
      exact False.elim (separateTritsSound pmix t w u (rotateTrits (rotateTrits (flipTrits lower))))

end Petals

namespace Petals

def packedRows : List Nat → Nat
  | [] => 0
  | a :: L => 2^a + packedRows L

theorem H_strong :
    ∀ a ∈ H, ∀ b ∈ H, ∀ c ∈ H,
      (∀ i : Nat, i < 8 → BitFit (bit a i) (bit b i) (bit c i)) → a = b ∧ b = c := by
  have h : covered 2 binaryDigit 8 (packedRows H) H = true := by decide +kernel
  have p : rigidBits 8 (packedRows H) = true := by decide +kernel
  exact uniqueCodes (R := bitRows 8) h fun _ _ _ => rigidBitsSound p

theorem capACover : covered 3 trit 7 (packedRows capA) capA = true := by decide +kernel

theorem capBCover : covered 3 trit 7 (packedRows capB) capB = true := by decide +kernel

theorem capA_strong :
    ∀ a ∈ capA, ∀ b ∈ capA, ∀ c ∈ capA, zero7 a b c → a = b ∧ b = c := by
  have p : rigidTrits 7 (packedRows capA) = true := by decide +kernel
  exact uniqueCodes (R := tritRows 7) capACover fun _ _ _ => rigidTritsSound p

theorem capB_strong :
    ∀ a ∈ capB, ∀ b ∈ capB, ∀ c ∈ capB, zero7 a b c → a = b ∧ b = c := by
  have p : rigidTrits 7 (packedRows capB) = true := by decide +kernel
  exact uniqueCodes (R := tritRows 7) capBCover fun _ _ _ => rigidTritsSound p

theorem capAAB :
    ∀ a ∈ capA, ∀ b ∈ capA, ∀ c ∈ capB, zero7 a b c → False := by
  have p : separateTrits 7 (packedRows capA) (packedRows capA) (packedRows capB) = true :=
    by decide +kernel
  intro a ha b hb c hc r
  exact separateTritsSound p (coveredAt capACover ha).1 (coveredAt capACover hb).1
    (coveredAt capBCover hc).1 r

end Petals

namespace Petals

def listed (a : Nat) : List Nat → Bool
  | [] => false
  | b :: L => (a == b) || listed a L

def groupTag (A B : List Nat) (a : Nat) : Nat :=
  if listed a A then 0 else if listed a B then 1 else 2

def Y : List Nat :=
  [63, 111, 187, 189, 215, 221, 231, 243, 250, 318, 335, 343, 350, 365, 377, 378, 407, 411,
   429, 437, 438, 459, 473, 476, 486, 490, 492, 497, 543, 567, 605, 606, 619, 622, 627, 633,
   679, 683, 694, 700, 715, 717, 726, 730, 741, 748, 760, 783, 795, 814, 821, 825, 828, 851,
   853, 869, 870, 882, 903, 909, 922, 924, 937, 938, 946, 963, 966, 980, 993, 1008]

def Dleft : List Nat :=
  [116, 142]

def O : List Nat :=
  [14, 52, 84, 100, 112, 134, 138, 140]

def S : List Nat :=
  [291, 657, 840]

def Xfree : List Nat :=
  [259, 289, 529, 641, 776, 832]

def X0 : List Nat :=
  [35, 290]

def X1 : List Nat :=
  [145, 656]

def X2 : List Nat :=
  [328, 584]

def Q : List Nat :=
  [127, 223, 233, 254, 285, 375, 379, 431, 443, 446, 463, 466, 487, 501, 508, 570, 583, 637,
   671, 687, 701, 731, 750, 755, 757, 758, 815, 823, 859, 862, 875, 877, 886, 892, 919, 926,
   932, 947, 953, 973, 974, 981, 985, 995, 1002, 1016]

def Xpaid : List Nat := X0 ++ X1 ++ X2
def Xp : List Nat := Xfree ++ Xpaid
def V : List Nat := Y ++ Dleft ++ O ++ S ++ Xp
def wTag (a : Nat) : Nat :=
  if listed a Y then 0 else if listed a Dleft then 1 else if listed a O then 2
  else if listed a S then 3 else 4

def xColor (a : Nat) : Nat := groupTag X0 X1 a

end Petals

namespace Petals

theorem listedMem {a : Nat} {L : List Nat} (h : listed a L = true) : a ∈ L := by
  induction L with
  | nil => cases h
  | cons b L ih =>
    have p := (disjunction (p := a == b) (q := listed a L)).mp h
    cases p with
    | inl v => rw [Nat.eq_of_beq_eq_true v]; exact .head _
    | inr v => exact .tail _ (ih v)

theorem numberSelf (i : Nat) : (i == i) = true := by
  induction i with
  | zero => rfl
  | succ _ h => exact h

theorem memListed {a : Nat} {L : List Nat} (h : a ∈ L) : listed a L = true := by
  induction h with
  | head as =>
    exact (disjunction (p := a == a) (q := listed a as)).mpr (.inl (numberSelf _))
  | tail b _ ih => exact disjunction.mpr (.inr ih)

def freshRows : List Nat → Bool
  | [] => true
  | a :: L => !(listed a L) && freshRows L

theorem rowsUnique {L : List Nat} (h : freshRows L = true) : L.Nodup := by
  induction L with
  | nil => exact .nil
  | cons a L ih =>
    have p := (conjunction (p := !(listed a L)) (q := freshRows L)).mp h
    refine .cons ?_ (ih p.2)
    intro x hx eq
    cases eq
    have e := p.1
    rw [memListed hx] at e
    cases e

def rowsAt (L : List Nat) (tag : Nat → Nat) (k : Nat) : Bool :=
  L.all fun x => tag x == k

theorem atTag {L : List Nat} {tag : Nat → Nat} {k : Nat} (h : rowsAt L tag k = true) :
    ∀ x ∈ L, tag x = k := by
  intro x hx
  exact Nat.eq_of_beq_eq_true ((every (fun x => tag x == k) L).mp h x hx)

def tripleTest (A B C : List Nat) (p : Nat → Nat → Nat → Bool) : Bool :=
  A.all fun a => B.all fun b => C.all fun c => p a b c

theorem everyTriple {A B C : List Nat} {p : Nat → Nat → Nat → Bool}
    (h : tripleTest A B C p = true) :
    ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, p a b c = true := by
  intro a ha b hb c hc
  have t := (every (fun x => B.all fun y => C.all fun z => p x y z) A).mp h a ha
  have u := (every (fun y => C.all fun z => p a y z) B).mp t b hb
  exact (every (p a b) C).mp u c hc

def Excludes (R : Rel3 Nat) (A B C : List Nat) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, R a b c → False

end Petals

namespace Petals

theorem Y_length : Y.length = 70 := by decide +kernel

theorem Y_nodup : Y.Nodup := rowsUnique (by decide +kernel)

theorem Dleft_length : Dleft.length = 2 := by decide +kernel

theorem Dleft_nodup : Dleft.Nodup := rowsUnique (by decide +kernel)

theorem O_length : O.length = 8 := by decide +kernel

theorem O_nodup : O.Nodup := rowsUnique (by decide +kernel)

theorem S_length : S.length = 3 := by decide +kernel

theorem S_nodup : S.Nodup := rowsUnique (by decide +kernel)

theorem Xfree_length : Xfree.length = 6 := by decide +kernel

theorem Xfree_nodup : Xfree.Nodup := rowsUnique (by decide +kernel)

theorem X0_length : X0.length = 2 := by decide +kernel

theorem X0_nodup : X0.Nodup := rowsUnique (by decide +kernel)

theorem X1_length : X1.length = 2 := by decide +kernel

theorem X1_nodup : X1.Nodup := rowsUnique (by decide +kernel)

theorem X2_length : X2.length = 2 := by decide +kernel

theorem X2_nodup : X2.Nodup := rowsUnique (by decide +kernel)

theorem Q_length : Q.length = 46 := by decide +kernel

theorem Q_nodup : Q.Nodup := rowsUnique (by decide +kernel)

theorem wTag_Y : ∀ a ∈ Y, wTag a = 0 := atTag (by decide +kernel)

theorem wTag_Dleft : ∀ a ∈ Dleft, wTag a = 1 := atTag (by decide +kernel)

theorem wTag_O : ∀ a ∈ O, wTag a = 2 := atTag (by decide +kernel)

theorem wTag_S : ∀ a ∈ S, wTag a = 3 := atTag (by decide +kernel)

theorem wTag_Xp : ∀ a ∈ Xp, wTag a = 4 := atTag (by decide +kernel)

theorem xColor_X0 : ∀ a ∈ X0, xColor a = 0 := atTag (by decide +kernel)

theorem xColor_X1 : ∀ a ∈ X1, xColor a = 1 := atTag (by decide +kernel)

theorem xColor_X2 : ∀ a ∈ X2, xColor a = 2 := atTag (by decide +kernel)

end Petals

namespace Petals

theorem tenRigid {L : List Nat} (h : covered 2 binaryDigit 10 (packedRows L) L = true)
    (p : rigidBits 10 (packedRows L) = true) : Diagonal (bitRows 10) L :=
  uniqueCodes h fun _ _ _ => rigidBitsSound p

theorem tenApart {A B C : List Nat}
    (ha : covered 2 binaryDigit 10 (packedRows A) A = true)
    (hb : covered 2 binaryDigit 10 (packedRows B) B = true)
    (hc : covered 2 binaryDigit 10 (packedRows C) C = true)
    (p : separateBits 10 (packedRows A) (packedRows B) (packedRows C) = true) :
    Excludes (bitRows 10) A B C := by
  intro a ma b mb c mc r
  exact separateBitsSound p (coveredAt ha ma).1 (coveredAt hb mb).1 (coveredAt hc mc).1 r

theorem Y_strong : Diagonal (bitRows 10) Y := tenRigid (by decide +kernel) (by decide +kernel)

theorem Dleft_strong : Diagonal (bitRows 10) Dleft := tenRigid (by decide +kernel) (by decide +kernel)

theorem O_strong : Diagonal (bitRows 10) O := tenRigid (by decide +kernel) (by decide +kernel)

theorem S_strong : Diagonal (bitRows 10) S := tenRigid (by decide +kernel) (by decide +kernel)

theorem Q_strong : Diagonal (bitRows 10) Q := tenRigid (by decide +kernel) (by decide +kernel)

def agreeBits (a b c : Nat) : Nat → Bool
  | 0 => true
  | i+1 => cell (bit a i) (bit b i) (bit c i) && agreeBits a b c i

theorem agreeBitsOf {a b c n : Nat} (r : bitRows n a b c) : agreeBits a b c n = true := by
  induction n with
  | zero => rfl
  | succ k ih =>
    exact conjunction.mpr ⟨r k (Nat.lt_succ_self k), ih fun i hi => r i (Nat.lt_succ_of_lt hi)⟩

def sameNumbers (a b c : Nat) : Bool := (a == b) && (b == c)

theorem sameNumbersOf {a b c : Nat} (h : sameNumbers a b c = true) : a = b ∧ b = c := by
  have t := (conjunction (p := a == b) (q := b == c)).mp h
  exact ⟨Nat.eq_of_beq_eq_true t.1, Nat.eq_of_beq_eq_true t.2⟩

def colorCheck (a b c : Nat) : Bool :=
  if agreeBits a b c 10 then
    sameNumbers a b c ||
      ((listed a Xpaid && listed b Xpaid && listed c Xpaid) &&
      (decide (xColor a ≠ xColor b) && decide (xColor b ≠ xColor c) &&
       decide (xColor c ≠ xColor a) && decide ((xColor a + xColor b + xColor c) % 3 = 0)))
  else true

theorem Xp_cases :
    ∀ a ∈ Xp, ∀ b ∈ Xp, ∀ c ∈ Xp, bitRows 10 a b c →
      (a = b ∧ b = c) ∨
      (a ∈ Xpaid ∧ b ∈ Xpaid ∧ c ∈ Xpaid ∧
        xColor a ≠ xColor b ∧ xColor b ≠ xColor c ∧ xColor c ≠ xColor a ∧
        (xColor a + xColor b + xColor c) % 3 = 0) := by
  have h : tripleTest Xp Xp Xp colorCheck = true := by decide +kernel
  intro a ha b hb c hc r
  have p := everyTriple h a ha b hb c hc
  unfold colorCheck at p
  rw [agreeBitsOf r] at p
  change (sameNumbers a b c ||
      ((listed a Xpaid && listed b Xpaid && listed c Xpaid) &&
      (decide (xColor a ≠ xColor b) && decide (xColor b ≠ xColor c) &&
       decide (xColor c ≠ xColor a) && decide ((xColor a + xColor b + xColor c) % 3 = 0)))) = true at p
  rcases disjunction.mp p with e|v
  · exact Or.inl (sameNumbersOf e)
  · obtain ⟨u,t⟩ := conjunction.mp v
    obtain ⟨xy,z⟩ := conjunction.mp u
    obtain ⟨x,y⟩ := conjunction.mp xy
    obtain ⟨w,zz⟩ := conjunction.mp t
    obtain ⟨uv,ca⟩ := conjunction.mp w
    obtain ⟨ab,bc⟩ := conjunction.mp uv
    exact Or.inr ⟨listedMem x, listedMem y, listedMem z, of_decide_eq_true ab,
      of_decide_eq_true bc, of_decide_eq_true ca, of_decide_eq_true zz⟩

theorem Xp_free {a b c : Nat} (ha : a ∈ Xfree) (hb : b ∈ Xp) (hc : c ∈ Xp)
    (r : bitRows 10 a b c) : a = b ∧ b = c := by
  have h : Xfree.all (fun x => !(listed x Xpaid)) = true := by decide +kernel
  have p := (every _ _).mp h a ha
  have m : a ∈ Xp := appendMem.mpr (.inl ha)
  rcases Xp_cases a m b hb c hc r with e|v
  · exact e
  · change (!(listed a Xpaid)) = true at p
    rw [memListed v.1] at p
    cases p

theorem Xp_same {a b c : Nat} (ha : a ∈ Xp) (hb : b ∈ Xp) (hc : c ∈ Xp)
    (r : bitRows 10 a b c) (e : xColor a = xColor b) : a = b ∧ b = c := by
  rcases Xp_cases a ha b hb c hc r with q|v
  · exact q
  · exact False.elim (v.2.2.2.1 e)

theorem Xp_sum {a b c : Nat} (ha : a ∈ Xp) (hb : b ∈ Xp) (hc : c ∈ Xp)
    (r : bitRows 10 a b c) : (xColor a + xColor b + xColor c) % 3 = 0 := by
  rcases Xp_cases a ha b hb c hc r with ⟨p,q⟩|v
  · have h : Xp.all (fun x => decide ((xColor x + xColor x + xColor x) % 3 = 0)) = true :=
      by decide +kernel
    rw [p, q]
    exact of_decide_eq_true ((every _ _).mp h c hc)
  · exact v.2.2.2.2.2.2

end Petals

namespace Petals

def groupFit (a b c : Nat) : Bool :=
  let v := 4^a + 4^b + 4^c
  ((a == b) && (b == c)) || v == 21 || v == 33 || v == 321 || v == 513 ||
    v == 36 || v == 288 || v == 528 || v == 576

end Petals

namespace Petals

def groupIds : List Nat := [0,1,2,3,4]

def groupPart (i : Nat) : List Nat :=
  if i = 0 then Y else if i = 1 then Dleft else if i = 2 then O else if i = 3 then S else Xp

def groupMask (i : Nat) : Nat := packedRows (groupPart i)

def groupTest (i j k : Nat) : Bool :=
  groupFit i j k || separateBits 10 (groupMask i) (groupMask j) (groupMask k)

theorem groupEntry {a : Nat} (ha : a ∈ V) :
    wTag a ∈ groupIds ∧ a ∈ groupPart (wTag a) := by
  let f := fun x => listed (wTag x) groupIds && listed x (groupPart (wTag x))
  have ok : V.all f = true := by decide +kernel
  have p := (every f V).mp ok a ha
  have u := (conjunction (p := listed (wTag a) groupIds)
    (q := listed a (groupPart (wTag a)))).mp p
  exact ⟨listedMem u.1,listedMem u.2⟩

theorem groupCover {i : Nat} (hi : i ∈ groupIds) :
    covered 2 binaryDigit 10 (groupMask i) (groupPart i) = true := by
  let f := fun j => covered 2 binaryDigit 10 (groupMask j) (groupPart j)
  have ok : groupIds.all f = true := by decide +kernel
  exact (every f groupIds).mp ok i hi

theorem groupTable : tripleTest groupIds groupIds groupIds groupTest = true := by
  decide +kernel

theorem V_fit :
    ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V,
      bitRows 10 a b c → groupFit (wTag a) (wTag b) (wTag c) = true := by
  intro a ha b hb c hc r
  obtain ⟨ia,ma⟩ := groupEntry ha
  obtain ⟨ib,mb⟩ := groupEntry hb
  obtain ⟨ic,mc⟩ := groupEntry hc
  have e := everyTriple groupTable _ ia _ ib _ ic
  unfold groupTest at e
  rcases disjunction.mp e with v|v
  · exact v
  · exact False.elim (tenApart (groupCover ia) (groupCover ib) (groupCover ic) v a ma b mb c mc r)

end Petals

namespace Petals
theorem fitFromTurns (a b c : Bool)
    (p : a = true → b = true → c = true)
    (q : b = true → c = true → a = true)
    (t : c = true → a = true → b = true) : BitFit a b c := by
  revert p q t
  unfold BitFit
  cases a <;> cases b <;> cases c <;> decide

end Petals

namespace Petals

def capRel (a b c : Nat) : Prop :=
  BitFit (decide (a % 2 = 1)) (decide (b % 2 = 1)) (decide (c % 2 = 1))

def capDim (a : Nat) : Nat := if a < 2 then 7 else 1

def capWord (x : Nat) : List Nat :=
  [binaryDigit x 0, binaryDigit x 1, binaryDigit x 2, binaryDigit x 3, binaryDigit x 4,
   2 + binaryDigit x 6]

def capRow (x : Nat) : Edge (List Nat) := ⟨bit x 7, bit x 5, [capWord x]⟩

def capRows : List (Edge (List Nat)) := H.map capRow

def leafDim (a : Nat) : Nat := if a < 2 then 1 else 10

def bucket (a : Nat) : List Nat :=
  if a = 2 then V else if a = 3 then Q else [a-4]

def leafRel (a b c : Nat) : Prop :=
  if a < 2 then BitFit (decide (a = 1)) (decide (b = 1)) (decide (c = 1))
  else ∃ i ∈ bucket a, ∃ j ∈ bucket b, ∃ k ∈ bucket c, bitRows 10 i j k

def leftLiterals : List Nat :=
  [183, 366, 479, 507, 509, 639, 732, 751, 763, 831, 863, 881, 907, 957, 958, 983, 999, 1005, 1014, 1018]

def rightLiterals : List Nat :=
  [239, 479, 507, 509, 638, 763, 831, 861, 935, 957, 958, 979, 1005, 1014, 1018]

def leafCodes : List Nat :=
  H ++ leftLiterals.map (fun x => 256 + x) ++ rightLiterals.map (fun y => 1280 + y)

def leafLow (z : Nat) : Nat := if z < 256 then z % 64 else 0

def leafLeft (z : Nat) : Nat :=
  if z < 256 then 2 + binaryDigit z 6 else if z < 1280 then 4 + (z - 256) else 4

def leafRight (z : Nat) : Nat :=
  if z < 256 then 2 + binaryDigit z 7 else if z < 1280 then 4 else 4 + (z - 1280)

def leafWord (z : Nat) : List Nat :=
  [binaryDigit (leafLow z) 2, binaryDigit (leafLow z) 3,
   binaryDigit (leafLow z) 4, binaryDigit (leafLow z) 5, leafLeft z, leafRight z]

def leafRow (z : Nat) : Edge (List Nat) := ⟨bit (leafLow z) 0, bit (leafLow z) 1, [leafWord z]⟩

def leafRows : List (Edge (List Nat)) := leafCodes.map leafRow

end Petals

namespace Petals

theorem singleBitOK (a : Bool) : BitFit a a a := by cases a <;> rfl

theorem capRelSelf (a : Nat) : capRel a a a := singleBitOK _

theorem leafRelSelf (a : Nat) : leafRel a a a := by
  unfold leafRel
  by_cases e : a < 2
  · rw [ite_eq_left e]
    exact singleBitOK _
  · rw [ite_eq_right e]
    have p : ∃ x ∈ bucket a, True := by
      unfold bucket
      by_cases v : a = 2
      · rw [ite_eq_left v]
        exact ⟨63, .head _, trivial⟩
      · rw [ite_eq_right v]
        by_cases q : a = 3
        · rw [ite_eq_left q]
          exact ⟨127, .head _, trivial⟩
        · rw [ite_eq_right q]
          exact ⟨a-4, .head _, trivial⟩
    obtain ⟨x,hx,_⟩ := p
    exact ⟨x,hx,x,hx,x,hx,fun _ _ => singleBitOK _⟩

theorem rowsRegular {L : List Nat} {f : Nat → Edge (List Nat)} {R : Rel3 Nat}
    (nd : L.Nodup) (valid : ∀ a, R a a a) (unit : ∀ a, (f a).payload.length = 1)
    (diag : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L,
      EdgeFit (Together R) (f a) (f b) (f c) → a = b ∧ b = c) :
    Regular (Together R) 1 (L.map f) := by
  have self : ∀ a, EdgeFit (Together R) (f a) (f a) (f a) :=
    fun a => ⟨singleBitOK _,singleBitOK _,togetherRefl (togetherRefl valid) (f a).payload⟩
  refine ⟨imageUnique nd ?_,?_,?_⟩
  · intro a ha b hb eq
    exact (diag a ha b hb b hb (by rw [eq]; exact self b)).1
  · intro e he
    obtain ⟨a,_,rfl⟩ := imageMem.mp he
    exact unit a
  · intro x hx y hy z hz r
    obtain ⟨a,ha,rfl⟩ := imageMem.mp hx
    obtain ⟨b,hb,rfl⟩ := imageMem.mp hy
    obtain ⟨c,hc,rfl⟩ := imageMem.mp hz
    have d := diag a ha b hb c hc r
    exact ⟨congrArg f d.1, congrArg f d.2⟩

def dimsEqual : List Nat → List Nat → Bool
  | [] => fun ds => match ds with
    | [] => true
    | _ :: _ => false
  | x :: L => fun ds => match ds with
    | [] => false
    | y :: M => (x == y) && dimsEqual L M

theorem dimsEqualOf {L M : List Nat} (h : dimsEqual L M = true) : L = M := by
  induction L generalizing M with
  | nil => cases M with
    | nil => rfl
    | cons _ _ => cases h
  | cons x L ih => cases M with
    | nil => cases h
    | cons y M =>
      have t := (conjunction (p := x == y) (q := dimsEqual L M)).mp h
      rw [Nat.eq_of_beq_eq_true t.1, ih t.2]

theorem rowScope {E : List (Edge (List Nat))} {dim : Nat → Nat} {d : List Nat} {m : Nat}
    (h : E.all (fun e => e.payload.all fun w =>
      dimsEqual (w.map dim) d && w.all (fun a => decide (a < m))) = true) :
    ∀ e ∈ E, ∀ w ∈ e.payload, w.map dim = d ∧ ∀ a ∈ w, a < m := by
  intro e he w hw
  have p := (every _ _).mp h e he
  have t := (every (fun x : List Nat => dimsEqual (x.map dim) d &&
    x.all fun a => decide (a < m)) e.payload).mp p w hw
  have v := conjunction.mp t
  exact ⟨dimsEqualOf v.1, digitsBound v.2⟩

theorem capShape : ∀ e ∈ capRows, ∀ w ∈ e.payload,
    w.map capDim = [7,7,7,7,7,1] ∧ ∀ a ∈ w, a < 4 :=
  rowScope (by decide +kernel)

theorem leafShape : ∀ e ∈ leafRows, ∀ w ∈ e.payload,
    w.map leafDim = [1,1,1,1,10,10] ∧ ∀ a ∈ w, a < 1028 :=
  rowScope (by decide +kernel)

end Petals

namespace Petals

theorem noBits (a b c : Nat) : bitRows 0 a b c := by
  intro i hi
  cases hi

theorem oneMoreBit {a b c k : Nat} (h : bitRows k a b c)
    (r : BitFit (bit a k) (bit b k) (bit c k)) : bitRows (k+1) a b c := by
  intro i hi
  cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
  | inl lt => exact h i lt
  | inr eq => rw [eq]; exact r

theorem recoverCap {a b c i : Nat}
    (h : capRel (binaryDigit a i) (binaryDigit b i) (binaryDigit c i)) :
    BitFit (bit a i) (bit b i) (bit c i) := by
  revert h
  unfold capRel binaryDigit BitFit
  cases bit a i <;> cases bit b i <;> cases bit c i <;> decide

theorem recoverScalar {a b c i : Nat}
    (h : capRel (2 + binaryDigit a i) (2 + binaryDigit b i) (2 + binaryDigit c i)) :
    BitFit (bit a i) (bit b i) (bit c i) := by
  revert h
  unfold capRel binaryDigit BitFit
  cases bit a i <;> cases bit b i <;> cases bit c i <;> decide

theorem capReg : Regular (Together capRel) 1 capRows := by
  refine rowsRegular (f := capRow) H_nodup capRelSelf (fun _ => rfl) ?_
  intro a ha b hb c hc h
  have t : Together capRel (capWord a) (capWord b) (capWord c) := h.2.2.1
  have s0 := oneMoreBit (noBits a b c) (recoverCap t.1)
  have s1 := oneMoreBit s0 (recoverCap t.2.1)
  have s2 := oneMoreBit s1 (recoverCap t.2.2.1)
  have s3 := oneMoreBit s2 (recoverCap t.2.2.2.1)
  have s4 := oneMoreBit s3 (recoverCap t.2.2.2.2.1)
  have s5 := oneMoreBit s4 h.2.1
  have s6 := oneMoreBit s5 (recoverScalar t.2.2.2.2.2.1)
  exact H_strong a ha b hb c hc (oneMoreBit s6 h.1)

end Petals

namespace Petals

def leafKinds : List Nat := [0,1,2,3,4,5]

def leafKind (a : Nat) : Nat := if a < 256 then a/64 else if a < 1280 then 4 else 5

def topMask (t : Nat) : Nat :=
  if t < 4 then packedRows ((H.filter fun a => a / 64 == t).map leafLow) else 1

def labelDeck (d : Nat) : List Nat :=
  if d = 0 then V else if d = 1 then Q else if d = 3 then leftLiterals
  else if d = 4 then rightLiterals else [0]

def leftIndex (t : Nat) : Nat := if t < 4 then t % 2 else if t = 4 then 3 else 2

def rightIndex (t : Nat) : Nat := if t < 4 then t / 2 else if t = 5 then 4 else 2

def sideMaskL (t : Nat) : Nat := packedRows (labelDeck (leftIndex t))

def sideMaskR (t : Nat) : Nat := packedRows (labelDeck (rightIndex t))

def recoverBand (t u x y : Nat) : Nat :=
  if t = 4 then 256 + rebuild 2 binaryDigit x 10
  else if t = 5 then 1280 + rebuild 2 binaryDigit y 10
  else rebuild 2 binaryDigit u 6 + 64*t

def containedBand (a : Nat) : Bool :=
  let t := leafKind a
  let l := bucket (leafLeft a)
  let r := bucket (leafRight a)
  let u := leafLow a
  (listed t leafKinds && decide (¬ leafLeft a < 2) && decide (¬ leafRight a < 2)) &&
    (followMask 2 binaryDigit u 6 (topMask t) &&
      l.all (fun x => followMask 2 binaryDigit x 10 (sideMaskL t)) &&
      r.all (fun y => followMask 2 binaryDigit y 10 (sideMaskR t))) &&
    (if t = 4 then l.all (fun x => 256 + rebuild 2 binaryDigit x 10 == a)
     else if t = 5 then r.all (fun y => 1280 + rebuild 2 binaryDigit y 10 == a)
     else rebuild 2 binaryDigit u 6 + 64*t == a)

theorem leafCodes_unique : leafCodes.Nodup := rowsUnique (by decide +kernel)

theorem bandsRigid : leafKinds.all (fun t => rigidBits 6 (topMask t)) = true := by decide +kernel

end Petals
namespace Petals

def sideRules : List (Nat × Nat × Nat) :=
  [(0,1,1),(0,1,2),(0,2,4),(0,3,3),(0,4,4),(1,1,2),
   (1,2,3),(1,2,4),(1,3,3),(1,4,4),(2,3,3),(2,4,4)]

def labelMask (d : Nat) : Nat := packedRows (labelDeck d)

def orderedRule (i j k : Nat) : Bool :=
  sideRules.any fun r => (i == r.1) && (j == r.2.1) && (k == r.2.2)

def rotatedRule (i j k : Nat) : Bool := orderedRule i j k || orderedRule j k i || orderedRule k i j

def sideRule (i j k : Nat) : Bool := rotatedRule i j k || rotatedRule j i k

def distinctBands (a b c : Nat) : Bool :=
  sameNumbers a b c ||
  sideRule (leftIndex a) (leftIndex b) (leftIndex c) ||
  sideRule (rightIndex a) (rightIndex b) (rightIndex c) ||
  separateBits 6 (topMask a) (topMask b) (topMask c)

theorem bandsApart : tripleTest leafKinds leafKinds leafKinds distinctBands = true :=
  by decide +kernel

theorem sideRulesValid : sideRules.all (fun r =>
    separateBits 10 (labelMask r.1) (labelMask r.2.1) (labelMask r.2.2)) = true :=
  by decide +kernel

end Petals
namespace Petals

theorem bandsCover : leafCodes.all containedBand = true := by decide +kernel

end Petals
namespace Petals

theorem anyRow {α : Type} {L : List α} {p : α → Bool} (h : L.any p = true) :
    ∃ a ∈ L, p a = true := by
  induction L with
  | nil => cases h
  | cons a L ih =>
    rcases (disjunction (p := p a) (q := L.any p)).mp h with yes|tail
    · exact ⟨a,.head _,yes⟩
    · obtain ⟨b,hb,q⟩ := ih tail
      exact ⟨b,.tail _ hb,q⟩

theorem applyRule {i j k x y z : Nat} (h : orderedRule i j k = true)
    (u : followMask 2 binaryDigit x 10 (labelMask i) = true)
    (v : followMask 2 binaryDigit y 10 (labelMask j) = true)
    (w : followMask 2 binaryDigit z 10 (labelMask k) = true)
    (r : bitRows 10 x y z) : False := by
  unfold orderedRule at h
  obtain ⟨t,ht,eq⟩ := anyRow h
  obtain ⟨pq,a⟩ := conjunction.mp eq
  obtain ⟨p,q⟩ := conjunction.mp pq
  rw [Nat.eq_of_beq_eq_true p] at u
  rw [Nat.eq_of_beq_eq_true q] at v
  rw [Nat.eq_of_beq_eq_true a] at w
  have b : separateBits 10 (labelMask t.1) (labelMask t.2.1) (labelMask t.2.2) = true :=
    (every _ _).mp sideRulesValid t ht
  exact separateBitsSound b u v w r

theorem applyTurnedRule {i j k x y z : Nat} (h : rotatedRule i j k = true)
    (u : followMask 2 binaryDigit x 10 (labelMask i) = true)
    (v : followMask 2 binaryDigit y 10 (labelMask j) = true)
    (w : followMask 2 binaryDigit z 10 (labelMask k) = true)
    (r : bitRows 10 x y z) : False := by
  unfold rotatedRule at h
  rcases disjunction.mp h with ab|c
  · rcases disjunction.mp ab with a|b
    · exact applyRule a u v w r
    · exact applyRule b v w u (rotateBits r)
  · exact applyRule c w u v (rotateBits (rotateBits r))

theorem reverseBits {n a b c : Nat} (r : bitRows n a b c) : bitRows n b a c := by
  intro i hi
  have h := r i hi
  revert h
  unfold BitFit
  cases bit a i <;> cases bit b i <;> cases bit c i <;> decide

theorem rejectSide {i j k x y z : Nat} (h : sideRule i j k = true)
    (u : followMask 2 binaryDigit x 10 (labelMask i) = true)
    (v : followMask 2 binaryDigit y 10 (labelMask j) = true)
    (w : followMask 2 binaryDigit z 10 (labelMask k) = true)
    (r : bitRows 10 x y z) : False := by
  unfold sideRule at h
  rcases disjunction.mp h with a|b
  · exact applyTurnedRule a u v w r
  · exact applyTurnedRule b v u w (reverseBits r)

end Petals
namespace Petals

def InBand (t u x y : Nat) : Prop :=
  t ∈ leafKinds ∧ followMask 2 binaryDigit u 6 (topMask t) = true ∧
  followMask 2 binaryDigit x 10 (sideMaskL t) = true ∧
  followMask 2 binaryDigit y 10 (sideMaskR t) = true

theorem leafAdmission {a : Nat} (ha : a ∈ leafCodes) :
    (¬ leafLeft a < 2) ∧ (¬ leafRight a < 2) ∧
    ∀ x ∈ bucket (leafLeft a), ∀ y ∈ bucket (leafRight a),
      InBand (leafKind a) (leafLow a) x y ∧
      recoverBand (leafKind a) (leafLow a) x y = a := by
  have p := (every _ _).mp bandsCover a ha
  unfold containedBand at p
  dsimp only at p
  obtain ⟨pq,code⟩ := conjunction.mp p
  obtain ⟨d,f⟩ := conjunction.mp pq
  obtain ⟨dl,dr⟩ := conjunction.mp d
  obtain ⟨tag,left⟩ := conjunction.mp dl
  obtain ⟨fl,fr⟩ := conjunction.mp f
  obtain ⟨top,lf⟩ := conjunction.mp fl
  refine ⟨of_decide_eq_true left,of_decide_eq_true dr,?_⟩
  intro x hx y hy
  refine ⟨⟨listedMem tag,top,(every _ _).mp lf x hx,(every _ _).mp fr y hy⟩,?_⟩
  unfold recoverBand
  by_cases e : leafKind a = 4
  · rw [ite_eq_left e] at code ⊢
    exact Nat.eq_of_beq_eq_true ((every _ _).mp code x hx)
  · rw [ite_eq_right e] at code ⊢
    by_cases g : leafKind a = 5
    · rw [ite_eq_left g] at code ⊢
      exact Nat.eq_of_beq_eq_true ((every _ _).mp code y hy)
    · rw [ite_eq_right g] at code ⊢
      exact Nat.eq_of_beq_eq_true code

theorem bandMatch {p q r u v w a b c x y z : Nat}
    (sa : InBand p u a x) (sb : InBand q v b y) (sc : InBand r w c z)
    (low : bitRows 6 u v w) (left : bitRows 10 a b c) (right : bitRows 10 x y z) :
    p = q ∧ q = r := by
  have h := everyTriple bandsApart p sa.1 q sb.1 r sc.1
  unfold distinctBands at h
  rcases disjunction.mp h with h'|apart
  · rcases disjunction.mp h' with h''|apart
    · rcases disjunction.mp h'' with same|apart
      · exact sameNumbersOf same
      · exact False.elim (rejectSide apart sa.2.2.1 sb.2.2.1 sc.2.2.1 left)
    · exact False.elim (rejectSide apart sa.2.2.2 sb.2.2.2 sc.2.2.2 right)
  · exact False.elim (separateBitsSound apart sa.2.1 sb.2.1 sc.2.1 low)

theorem bandOrigin {p q r u v w a b c x y z : Nat}
    (sa : InBand p u a x) (sb : InBand q v b y) (sc : InBand r w c z)
    (low : bitRows 6 u v w) (left : bitRows 10 a b c) (right : bitRows 10 x y z) :
    recoverBand p u a x = recoverBand q v b y ∧ recoverBand q v b y = recoverBand r w c z := by
  obtain ⟨h,k⟩ := bandMatch sa sb sc low left right
  subst r
  subst q
  unfold recoverBand
  by_cases l : p = 4
  · subst p
    have d : rigidBits 10 (sideMaskL 4) = true := by decide +kernel
    have f := rigidBitsSound d sa.2.2.1 sb.2.2.1 sc.2.2.1 left
    exact ⟨congrArg (fun t => 256 + t) f.1, congrArg (fun t => 256 + t) f.2⟩
  · rw [ite_eq_right l, ite_eq_right l, ite_eq_right l]
    by_cases m : p = 5
    · subst p
      have d : rigidBits 10 (sideMaskR 5) = true := by decide +kernel
      have f := rigidBitsSound d sa.2.2.2 sb.2.2.2 sc.2.2.2 right
      exact ⟨congrArg (fun t => 1280 + t) f.1, congrArg (fun t => 1280 + t) f.2⟩
    · rw [ite_eq_right m, ite_eq_right m, ite_eq_right m]
      have d : rigidBits 6 (topMask p) = true := (every _ _).mp bandsRigid p sa.1
      have f := rigidBitsSound d sa.2.1 sb.2.1 sc.2.1 low
      exact ⟨congrArg (fun t => t + 64*p) f.1, congrArg (fun t => t + 64*p) f.2⟩

end Petals
namespace Petals

theorem recoverLeaf {a b c i : Nat}
    (h : leafRel (binaryDigit a i) (binaryDigit b i) (binaryDigit c i)) :
    BitFit (bit a i) (bit b i) (bit c i) := by
  revert h
  unfold binaryDigit
  cases bit a i <;> cases bit b i <;> cases bit c i <;> exact fun p => p

theorem leafFirst {a b c : Nat} (h : EdgeFit (Together leafRel) (leafRow a) (leafRow b) (leafRow c)) :
    bitRows 6 (leafLow a) (leafLow b) (leafLow c) := by
  have t : Together leafRel (leafWord a) (leafWord b) (leafWord c) := h.2.2.1
  have s0 := oneMoreBit (noBits (leafLow a) (leafLow b) (leafLow c)) h.1
  have s1 := oneMoreBit s0 h.2.1
  have s2 := oneMoreBit s1 (recoverLeaf t.1)
  have s3 := oneMoreBit s2 (recoverLeaf t.2.1)
  have s4 := oneMoreBit s3 (recoverLeaf t.2.2.1)
  exact oneMoreBit s4 (recoverLeaf t.2.2.2.1)

theorem leafWitness {a b c : Nat} (ha : ¬ a < 2) (r : leafRel a b c) :
    ∃ i ∈ bucket a, ∃ j ∈ bucket b, ∃ k ∈ bucket c, bitRows 10 i j k := by
  unfold leafRel at r
  rw [ite_eq_right ha] at r
  exact r

theorem leafRecovered {a b c : Nat} (ha : a ∈ leafCodes) (hb : b ∈ leafCodes)
    (hc : c ∈ leafCodes) (h : EdgeFit (Together leafRel) (leafRow a) (leafRow b) (leafRow c)) :
    a = b ∧ b = c := by
  have t : Together leafRel (leafWord a) (leafWord b) (leafWord c) := h.2.2.1
  have l : leafRel (leafLeft a) (leafLeft b) (leafLeft c) := t.2.2.2.2.1
  have r : leafRel (leafRight a) (leafRight b) (leafRight c) := t.2.2.2.2.2.1
  have h0 := leafAdmission ha
  obtain ⟨i,hi,j,hj,k,hk,left⟩ := leafWitness h0.1 l
  obtain ⟨x,hx,y,hy,z,hz,right⟩ := leafWitness h0.2.1 r
  have u := h0.2.2 i hi x hx
  have v := (leafAdmission hb).2.2 j hj y hy
  have w := (leafAdmission hc).2.2 k hk z hz
  have p := bandOrigin u.1 v.1 w.1 (leafFirst h) left right
  exact ⟨u.2.symm.trans (p.1.trans v.2),v.2.symm.trans (p.2.trans w.2)⟩

theorem leafReg : Regular (Together leafRel) 1 leafRows :=
  rowsRegular (f := leafRow) leafCodes_unique leafRelSelf (fun _ => rfl)
    (fun _ ha _ hb _ hc => leafRecovered ha hb hc)

end Petals

namespace Petals

def zero3 (a b c : Nat) : Prop := (a+b+c) % 3 = 0

def readColumns {α : Type} (f : Nat → α) : Nat → List α
  | 0 => []
  | n+1 => f n :: readColumns f n

def ternary (x n : Nat) : List Nat := readColumns (trit x) n

def tenBits (x : Nat) : Word := readColumns (bit x) 10

def CapFill (a : Nat) (w : List Nat) : Prop :=
  a < 4 ∧ (if a = 0 then ∃ x ∈ capB, w = ternary x 7
    else if a = 1 then ∃ x ∈ capA, w = ternary x 7
    else if a = 2 then w = [1] ∨ w = [2] else w = [0])

def LeafFill (a : Nat) (w : Word) : Prop :=
  if a < 2 then w = [decide (a = 1)]
  else ∃ x ∈ bucket a, w = tenBits x

theorem tripleResidue (a fuel : Nat) (h : 3*a < fuel) :
    Nat.modCore.go 3 (by decide) fuel (3*a) h = 0 := by
  induction a generalizing fuel with
  | zero => cases fuel with
    | zero => cases h
    | succ k => rfl
  | succ a ih =>
    cases fuel with
    | zero => cases h
    | succ k =>
      have t : 3*a < k := Nat.lt_of_le_of_lt (Nat.le_add_right _ 2) (Nat.lt_of_succ_lt_succ h)
      exact ih k t

theorem zero3Self (a : Nat) : zero3 a a a := by
  have p : a+a+a = 3*a := by
    rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_succ, Nat.mul_one]
  unfold zero3
  rw [p]
  cases a with
  | zero => rfl
  | succ k =>
    change Nat.modCore (3*(k+1)) 3 = 0
    unfold Nat.modCore
    exact tripleResidue (k+1) _ (Nat.lt_succ_self _)

theorem readAt {α : Type} {R : Rel3 α} {x y z : Nat → α} {n : Nat}
    (h : Together R (readColumns x n) (readColumns y n) (readColumns z n)) :
    ∀ i : Nat, i < n → R (x i) (y i) (z i) := by
  induction n with
  | zero => intro i hi; cases hi
  | succ k ih =>
    intro i hi
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl lt => exact ih h.2 i lt
    | inr eq => rw [eq]; exact h.1

theorem ternaryBack {a b c : Nat} :
    Together zero3 (ternary a 7) (ternary b 7) (ternary c 7) → zero7 a b c :=
  fun h => readAt h

theorem tenBack {a b c : Nat} :
    Together BitFit (tenBits a) (tenBits b) (tenBits c) → bitRows 10 a b c :=
  fun h => readAt h

theorem columnsSize {α : Type} (f : Nat → α) (n : Nat) : (readColumns f n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem ternaryClass (x n : Nat) : (ternary x n).length = n ∧ ∀ b ∈ ternary x n, b < 3 := by
  refine ⟨columnsSize _ _,?_⟩
  induction n with
  | zero => intro b hb; cases hb
  | succ k ih =>
    intro b hb
    cases hb with
    | head => exact Nat.mod_lt _ (by decide)
    | tail _ hm => exact ih b hm

end Petals
namespace Petals

theorem capLabel {a : Nat} {x : List Nat} (h : CapFill a x) :
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  have t := h.1
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ t) with u|e
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ u) with v|e
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ v) with w|e
      · exact .inl (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ w))
      · exact .inr (.inl e)
    · exact .inr (.inr (.inl e))
  · exact .inr (.inr (.inr e))

theorem capOdd {a : Nat} {x : List Nat} (h : CapFill a x) (t : decide (a % 2 = 1) = true) :
    (∃ i ∈ capA, x = ternary i 7) ∨ x = [0] := by
  rcases capLabel h with rfl|rfl|rfl|rfl
  · cases t
  · exact .inl h.2
  · cases t
  · exact .inr h.2

theorem capEven {a : Nat} {x : List Nat} (h : CapFill a x) (t : ¬ decide (a % 2 = 1) = true) :
    (∃ i ∈ capB, x = ternary i 7) ∨ x = [1] ∨ x = [2] := by
  rcases capLabel h with rfl|rfl|rfl|rfl
  · exact .inl h.2
  · exact False.elim (t rfl)
  · exact .inr h.2
  · exact False.elim (t rfl)

theorem scalarClass {x : List Nat} {d : Nat} (e : x = [d]) (b : d < 3) :
    x.length = 1 ∧ ∀ c ∈ x, c < 3 := by
  rw [e]
  refine ⟨rfl,?_⟩
  intro c hc
  cases hc with
  | head => exact b
  | tail _ hm => cases hm

theorem capClass : ∀ a x, CapFill a x → x.length = capDim a ∧ ∀ b ∈ x, b < 3 := by
  intro a x h
  rcases capLabel h with rfl|rfl|rfl|rfl
  · have t : ∃ i ∈ capB, x = ternary i 7 := h.2
    obtain ⟨i,_,rfl⟩ := t
    exact ternaryClass i 7
  · have t : ∃ i ∈ capA, x = ternary i 7 := h.2
    obtain ⟨i,_,rfl⟩ := t
    exact ternaryClass i 7
  · have t : x = [1] ∨ x = [2] := h.2
    cases t with
    | inl e => exact scalarClass e (by decide)
    | inr e => exact scalarClass e (by decide)
  · exact scalarClass (d := 0) h.2 (by decide)

theorem leafClass : ∀ a x, LeafFill a x → x.length = leafDim a := by
  intro a x h
  unfold LeafFill at h
  unfold leafDim
  by_cases t : a < 2
  · rw [ite_eq_left t] at h
    rw [ite_eq_left t,h]
    rfl
  · rw [ite_eq_right t] at h
    rw [ite_eq_right t]
    obtain ⟨i,_,rfl⟩ := h
    exact columnsSize (bit i) 10

end Petals
namespace Petals

theorem equalSpans {α : Type} {R : Rel3 α} {x y z : List α} (h : Together R x y z) :
    x.length = y.length ∧ x.length = z.length := by
  induction x generalizing y z with
  | nil => exact ⟨congrArg List.length h.1.symm,congrArg List.length h.2.symm⟩
  | cons a x ih =>
    cases y with
    | nil => cases h
    | cons b y =>
      cases z with
      | nil => cases h
      | cons c z =>
        have t := ih h.2
        exact ⟨congrArg Nat.succ t.1,congrArg Nat.succ t.2⟩

theorem turnZero {x y z : List Nat} (h : Together zero3 x y z) : Together zero3 y z x := by
  induction x generalizing y z with
  | nil =>
    rw [h.1,h.2]
    exact ⟨rfl,rfl⟩
  | cons a x ih =>
    cases y with
    | nil => cases h
    | cons b y =>
      cases z with
      | nil => cases h
      | cons c z =>
        refine ⟨?_,ih h.2⟩
        have t : (a+b+c) % 3 = 0 := h.1
        rw [Nat.add_assoc,Nat.add_comm a] at t
        exact t

theorem capPair {a b c : Nat} {x y z : List Nat}
    (ha : CapFill a x) (hb : CapFill b y) (hc : CapFill c z)
    (r : Together zero3 x y z) (u : decide (a % 2 = 1) = true)
    (v : decide (b % 2 = 1) = true) : decide (c % 2 = 1) = true := by
  by_cases t : decide (c % 2 = 1) = true
  · exact t
  · apply False.elim
    have d := equalSpans r
    rcases capOdd ha u with ⟨i,hi,rfl⟩|rfl
    · rcases capOdd hb v with ⟨j,hj,rfl⟩|rfl
      · rcases capEven hc t with ⟨k,hk,rfl⟩|rfl|rfl
        · exact capAAB i hi j hj k hk (ternaryBack r)
        · exact (by decide : (7 : Nat) ≠ 1) d.2
        · exact (by decide : (7 : Nat) ≠ 1) d.2
      · exact (by decide : (7 : Nat) ≠ 1) d.1
    · rcases capOdd hb v with ⟨j,_,rfl⟩|rfl
      · exact (by decide : (1 : Nat) ≠ 7) d.1
      · rcases capEven hc t with ⟨k,_,rfl⟩|rfl|rfl
        · exact (by decide : (1 : Nat) ≠ 7) d.2
        · exact (by decide : (1 : Nat) ≠ 0) r.1
        · exact (by decide : (2 : Nat) ≠ 0) r.1

theorem capProjection : ∀ a b c x y z, CapFill a x → CapFill b y → CapFill c z →
    Together zero3 x y z → capRel a b c := by
  intro a b c x y z ha hb hc r
  exact fitFromTurns _ _ _ (capPair ha hb hc r) (capPair hb hc ha (turnZero r))
    (capPair hc ha hb (turnZero (turnZero r)))

theorem leafSizeTag {a b : Nat} (e : leafDim a = leafDim b) : a < 2 ↔ b < 2 := by
  unfold leafDim at e
  constructor
  · intro h
    by_cases t : b < 2
    · exact t
    · rw [ite_eq_left h,ite_eq_right t] at e
      exact False.elim ((by decide : (1 : Nat) ≠ 10) e)
  · intro h
    by_cases t : a < 2
    · exact t
    · rw [ite_eq_left h,ite_eq_right t] at e
      exact False.elim ((by decide : (10 : Nat) ≠ 1) e)

theorem leafProjection : ∀ a b c x y z, LeafFill a x → LeafFill b y → LeafFill c z →
    Together BitFit x y z → leafRel a b c := by
  intro a b c x y z ha hb hc r
  have d := equalSpans r
  rw [leafClass _ _ ha,leafClass _ _ hb,leafClass _ _ hc] at d
  have u := leafSizeTag d.1
  have v := leafSizeTag d.2
  unfold LeafFill at ha hb hc
  unfold leafRel
  by_cases t : a < 2
  · rw [ite_eq_left t] at ha
    rw [ite_eq_left (u.mp t)] at hb
    rw [ite_eq_left (v.mp t)] at hc
    rw [ite_eq_left t]
    rw [ha,hb,hc] at r
    exact r.1
  · rw [ite_eq_right t] at ha
    rw [ite_eq_right (fun h => t (u.mpr h))] at hb
    rw [ite_eq_right (fun h => t (v.mpr h))] at hc
    rw [ite_eq_right t]
    obtain ⟨i,hi,rfl⟩ := ha
    obtain ⟨j,hj,rfl⟩ := hb
    obtain ⟨k,hk,rfl⟩ := hc
    exact ⟨i,hi,j,hj,k,hk,tenBack r⟩

end Petals

namespace Petals.Supply
open Braid
variable {α β γ : Type}

def Align (P : α → β → Prop) : List α → List β → Prop
  | [] => fun y => y = []
  | a::x => fun y => match y with
    | [] => False
    | b::t => P a b ∧ Align P x t

theorem headPair {P : α → β → Prop} {a : α} {x : List α} {y : List β}
    (h : Align P (a::x) y) : ∃ b t, y = b :: t ∧ P a b ∧ Align P x t := by
  cases y with
  | nil => exact False.elim h
  | cons b t => exact ⟨b,t,rfl,h⟩

theorem alignedLength {P : α → β → Prop} {x : List α} {y : List β}
    (h : Align P x y) : y.length = x.length := by
  induction x generalizing y with
  | nil => exact congrArg List.length h
  | cons a t ih =>
    obtain ⟨b,r,rfl,_,h'⟩ := headPair h
    exact congrArg Nat.succ (ih h')

theorem allAlong {P : α → β → Prop} {x : List α} {y : List β} (h : Align P x y) :
    ∀ b ∈ y, ∃ a ∈ x, P a b := by
  induction x generalizing y with
  | nil =>
    change y = [] at h
    intro b hb
    rw [h] at hb
    cases hb
  | cons a t ih =>
    obtain ⟨b,r,rfl,g,h'⟩ := headPair h
    intro c hc
    cases hc with
    | head => exact ⟨a,.head _,g⟩
    | tail _ l =>
      obtain ⟨d,hd,z⟩ := ih h' _ l
      exact ⟨d,.tail _ hd,z⟩

def takeOn (f : α → Bool) : List α → List α
  | [] => []
  | a::x => if f a then a::takeOn f x else takeOn f x

theorem takeMem {f : α → Bool} {x : List α} {a : α} (h : a ∈ takeOn f x) :
    a ∈ x ∧ f a = true := by
  induction x with
  | nil => cases h
  | cons b t ih =>
    rw [takeOn] at h
    split at h
    · rename_i e
      cases h with
      | head => exact ⟨.head _,e⟩
      | tail _ hm => exact ⟨.tail _ (ih hm).1,(ih hm).2⟩
    · exact ⟨.tail _ (ih h).1,(ih h).2⟩

def restOn (f : α → Bool) (x : List α) := takeOn (fun a => !(f a)) x

theorem takeSize (f : α → Bool) (x : List α) :
    (takeOn f x).length + (restOn f x).length = x.length := by
  induction x with
  | nil => rfl
  | cons a t ih =>
    rw [takeOn,restOn,takeOn]
    cases h : f a with
    | true => exact (Nat.succ_add _ _).trans (congrArg Nat.succ ih)
    | false => exact congrArg Nat.succ ih

theorem takePrice (f : α → Bool) (v : α → Nat) (x : List α) :
    price v x = price v (takeOn f x) * price v (restOn f x) := by
  induction x with
  | nil => rfl
  | cons a t ih =>
    rw [takeOn,restOn,takeOn,price,ih]
    cases h : f a with
    | true => exact (assoc _ _ _).symm
    | false => exact twist _ _ _

def interlace (f : α → Bool) : List α → List β → List β → List β
  | [] => fun _ _ => []
  | a :: x => fun u v =>
    if f a then match u with
      | [] => []
      | b :: y => b :: interlace f x y v
    else match v with
      | [] => []
      | b :: y => b :: interlace f x u y

def Restrict (f : α → Bool) : List α → List β → List β
  | [] => fun _ => []
  | a :: x => fun y => match y with
    | [] => []
    | b :: t => if f a then b :: Restrict f x t else Restrict f x t

theorem restrictFit {S : Rel3 β} (f : α → Bool) (x : List α) {u v w : List β}
    (h : Together S u v w) :
    Together S (Restrict f x u) (Restrict f x v) (Restrict f x w) := by
  induction x generalizing u v w with
  | nil => exact ⟨rfl,rfl⟩
  | cons a t ih =>
    cases u with
    | nil =>
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨rfl,rfl⟩
    | cons b u =>
      cases v with
      | nil => exact False.elim h
      | cons c v =>
        cases w with
        | nil => exact False.elim h
        | cons d w =>
          rw [Together] at h
          rw [Restrict]
          dsimp only
          cases g : f a with
          | true => exact ⟨h.1,ih h.2⟩
          | false => exact ih h.2

theorem interlaced {P : α → β → Prop} {f : α → Bool} {x : List α} {u v : List β}
    (cost : β → Nat) (h : Align P (takeOn f x) u) (k : Align P (restOn f x) v) :
    let z := interlace f x u v
    Align P x z ∧ Restrict f x z = u ∧ Restrict (fun a => !(f a)) x z = v ∧
      price cost z = price cost u * price cost v := by
  induction x generalizing u v with
  | nil =>
    change u = [] at h
    change v = [] at k
    subst u v
    exact ⟨rfl,rfl,rfl,rfl⟩
  | cons a x ih =>
    rw [takeOn] at h
    rw [restOn,takeOn] at k
    dsimp only
    rw [interlace]
    cases p : f a <;> rw [p] at h k
    · obtain ⟨b,t,rfl,r,s⟩ := headPair (P:=P) (a:=a) (x:=restOn f x) k
      obtain ⟨z,l,m,q⟩ := ih h s
      change Align P (a::x) (b::interlace f x u t) ∧ _
      refine ⟨⟨r,z⟩,?_,?_,?_⟩
      · rw [Restrict]; dsimp only; rw [p]; exact l
      · rw [Restrict]; dsimp only; rw [p]; exact congrArg (List.cons b) m
      · change cost b * price cost (interlace f x u t) = price cost u * (cost b * price cost t)
        rw [q,twist]
    · obtain ⟨b,t,rfl,r,s⟩ := headPair (P:=P) (a:=a) (x:=takeOn f x) h
      obtain ⟨z,l,m,q⟩ := ih s k
      change Align P (a::x) (b::interlace f x t v) ∧ _
      refine ⟨⟨r,z⟩,?_,?_,?_⟩
      · rw [Restrict]; dsimp only; rw [p]; exact congrArg (List.cons b) l
      · rw [Restrict]; dsimp only; rw [p]; exact m
      · change cost b * price cost (interlace f x t v) = (cost b * price cost t) * price cost v
        rw [q,assoc]

end Petals.Supply

namespace Petals.Supply
open Braid
variable {α β : Type}

def Code (S : Rel3 β) (P : List β → Prop) (u : β → Nat) (s d : Nat) : Prop :=
  ∃ L : List (List β), L.Nodup ∧ Diagonal (Together S) L ∧
    (∀ y ∈ L, P y) ∧ s ≤ d * total (price u) L

def One (P : β → Prop) (n : Nat) (y : List β) : Prop :=
  y.length = n ∧ ∀ a ∈ y, P a

def Stock (S : Rel3 β) (P : β → Prop) (u : β → Nat) (p q C : Nat) : Prop :=
  ∀ n : Nat, Code S (One P n) u (p^n) (C*q^n)

def Fills (S : Rel3 β) (P : α → β → Prop) (u : β → Nat) (v : α → Nat)
    (q C : Nat) (x : List α) : Prop :=
  Code S (Align P x) u (price v x) (C*q^x.length)

def interFamily (f : α → Bool) (x : List α) (L K : List (List β)) :=
  L.flatMap fun a => K.map (interlace f x a)

theorem interpolate {P : α → β → Prop} {f : α → Bool} {x : List α}
    {L K : List (List β)} {S : Rel3 β} {u : β → Nat}
    (l : L.Nodup) (r : K.Nodup)
    (sl : Diagonal (Together S) L) (sr : Diagonal (Together S) K)
    (pl : ∀ a ∈ L, Align P (takeOn f x) a) (pr : ∀ b ∈ K, Align P (restOn f x) b) :
    (interFamily f x L K).Nodup ∧ Diagonal (Together S) (interFamily f x L K) ∧
    (∀ z ∈ interFamily f x L K, Align P x z) ∧
    total (price u) (interFamily f x L K) = total (price u) L * total (price u) K := by
  have pair := fun a ha b hb => interlaced u (pl a ha) (pr b hb)
  refine ⟨?_,?_,?_,?_⟩
  · apply bindUnique l
    · intro a ha
      apply imageUnique r
      intro b hb c hc e
      exact ((pair a ha b hb).2.2.1.symm.trans (congrArg (Restrict _ x) e)).trans
        (pair a ha c hc).2.2.1
    · intro a ha c hc z hz hw
      obtain ⟨b,hb,rfl⟩ := imageMem.mp hz
      obtain ⟨d,hd,e⟩ := imageMem.mp hw
      exact ((pair a ha b hb).2.1.symm.trans (congrArg (Restrict f x) e.symm)).trans
        (pair c hc d hd).2.1
  · intro j hj k hk m hm fit
    obtain ⟨a,ha,ga⟩ := bindMem.mp hj
    obtain ⟨b,hb,rfl⟩ := imageMem.mp ga
    obtain ⟨c,hc,gc⟩ := bindMem.mp hk
    obtain ⟨d,hd,rfl⟩ := imageMem.mp gc
    obtain ⟨e,he,ge⟩ := bindMem.mp hm
    obtain ⟨i,hi,rfl⟩ := imageMem.mp ge
    have front := restrictFit f x fit
    have back := restrictFit (fun a => !(f a)) x fit
    rw [(pair a ha b hb).2.1,(pair c hc d hd).2.1,(pair e he i hi).2.1] at front
    rw [(pair a ha b hb).2.2.1,(pair c hc d hd).2.2.1,(pair e he i hi).2.2.1] at back
    obtain ⟨rfl,rfl⟩ := sl _ ha _ hc _ he front
    obtain ⟨rfl,rfl⟩ := sr _ hb _ hd _ hi back
    exact ⟨rfl,rfl⟩
  · intro j hj
    obtain ⟨a,ha,ga⟩ := bindMem.mp hj
    obtain ⟨b,hb,rfl⟩ := imageMem.mp ga
    exact (pair a ha b hb).1
  · rw [interFamily,totalBind,← totalMul]
    apply totalCongr
    intro a ha
    rw [totalImage,← mulTotal]
    exact totalCongr K (fun b hb => (pair a ha b hb).2.2.2)

theorem fillBoth {S : Rel3 β} {P : α → β → Prop} {u : β → Nat} {v : α → Nat}
    {q C D : Nat} {x : List α} (f : α → Bool)
    (h : Fills S P u v q C (takeOn f x)) (k : Fills S P u v q D (restOn f x)) :
    Fills S P u v q (C*D) x := by
  obtain ⟨L,l,sl,pl,tl⟩ := h
  obtain ⟨K,r,sr,pr,tr⟩ := k
  obtain ⟨nd,dg,good,eq⟩ := interpolate (u:=u) l r sl sr pl pr
  refine ⟨_,nd,dg,good,?_⟩
  rw [eq,takePrice f,← takeSize f,Chain.powPlus,permute C D,permute]
  exact Nat.mul_le_mul tl tr

theorem fillOne {S : Rel3 β} {P : α → β → Prop} {u : β → Nat} {v : α → Nat}
    {q C : Nat} {x : List α} (a : α) (H : Stock S (P a) u (v a) q C)
    (all : ∀ b ∈ x, b = a) : Fills S P u v q C x := by
  have eq : price v x = (v a)^x.length := by
    induction x with
    | nil => rfl
    | cons b t ih =>
      rw [price,all b (.head _),ih (fun c hc => all _ (.tail _ hc)),
        List.length_cons,Nat.pow_succ,Nat.mul_comm]
  obtain ⟨L,nd,dg,each,sz⟩ := H x.length
  refine ⟨L,nd,dg,?_,eq ▸ sz⟩
  intro y hy
  obtain ⟨l,h⟩ := each _ hy
  clear eq sz each nd dg hy
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons => cases l
  | cons b t ih =>
    cases y with
    | nil => cases l
    | cons c z =>
      rw [all b (.head _)]
      exact ⟨h c (.head _),ih (fun d hd => all _ (.tail _ hd)) z (Nat.succ.inj l)
        (fun d hd => h _ (.tail _ hd))⟩

theorem fillAll [DecidableEq α] {S : Rel3 β} {P : α → β → Prop}
    {u : β → Nat} {v charge : α → Nat} {q : Nat} {x : List α} (A : List α)
    (stock : ∀ a ∈ A, Stock S (P a) u (v a) q (charge a))
    (ok : ∀ a ∈ x, a ∈ A) : Fills S P u v q (price charge A) x := by
  induction A generalizing x with
  | nil =>
    cases x with
    | cons a t => exact False.elim (nomatch ok a (.head _))
    | nil =>
      refine ⟨[[]],.cons (fun _ z => nomatch z) .nil,?_,?_,Nat.le_refl 1⟩
      · intro a ha b hb c hc _
        cases ha <;> cases hb <;> cases hc <;> first | exact ⟨rfl,rfl⟩ | contradiction
      · intro a ha
        cases ha with
        | head => rfl
        | tail _ z => cases z
  | cons a A ih =>
    let f := fun b => decide (b = a)
    apply fillBoth (C:=charge a) (D:=price charge A) f
    · exact fillOne a (stock _ (.head _)) fun b hb => of_decide_eq_true (takeMem hb).2
    · apply ih (fun b hb => stock b (.tail a hb))
      intro b hb
      have l := takeMem hb
      cases ok b l.1 with
      | tail _ z => exact z
      | head =>
        have w : decide (a = a) = true := decide_eq_true rfl
        have k : (!decide (a = a)) = true := l.2
        rw [w] at k
        cases k

end Petals.Supply

namespace Petals.Supply
open Braid
variable {α β γ : Type}

theorem gather {S : Rel3 β} {P : α → List β → Prop} {u : β → Nat} {v : α → Nat}
    {L : List α} {D : Nat} (refl : ∀ b, S b b b) (nd : L.Nodup)
    (each : ∀ a ∈ L, Code S (P a) u (v a) D)
    (lift : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, ∀ x y z, P a x → P b y → P c z →
      Together S x y z → Match3 a b c) :
    Code S (fun x => ∃ a ∈ L, P a x) u (total v L) D := by
  induction nd with
  | nil => exact ⟨[],.nil,(fun _ h => nomatch h),(fun _ h => nomatch h),Nat.le_refl 0⟩
  | @cons a t head _ ih =>
    obtain ⟨F,uF,dF,gF,sF⟩ := each a (.head _)
    obtain ⟨G,uG,dG,gG,sG⟩ := ih (fun b hb => each b (.tail a hb))
      (fun b hb c hc k hk => lift b (.tail _ hb) c (.tail _ hc) k (.tail _ hk))
    have no : ∀ x ∈ F, ∀ y ∈ G, ∀ z ∈ F ++ G, Together S x y z → False := by
      intro x hx y hy z hz f
      obtain ⟨b,hb,p⟩ := gG _ hy
      rcases appendMem.mp hz with h|h
      · exact head b hb (lift a (.head _) b (.tail _ hb) a (.head _) x y z (gF _ hx) p
          (gF _ h) f).1
      · obtain ⟨c,hc,q⟩ := gG _ h
        exact head b hb (lift a (.head _) b (.tail _ hb) c (.tail _ hc) x y z (gF _ hx) p q f).1
    refine ⟨F ++ G,appendUnique uF uG ?_,?_,?_,?_⟩
    · intro x hx hy
      exact no x hx x hy x (appendMem.mpr (.inl hx)) (togetherRefl refl _)
    · intro x hx y hy z hz fit
      rcases appendMem.mp hx with l|l
      · rcases appendMem.mp hy with m|m
        · rcases appendMem.mp hz with n|n
          · exact dF _ l _ m _ n fit
          · obtain ⟨c,hc,p⟩ := gG _ n
            exact False.elim (head _ hc (lift a (.head _) a (.head _) c (.tail _ hc) x y z
              (gF _ l) (gF _ m) p fit).2)
        · exact False.elim (no _ l _ m _ hz fit)
      · obtain ⟨b,hb,p⟩ := gG _ l
        rcases appendMem.mp hz with n|n
        · rcases appendMem.mp hy with m|m
          · exact False.elim (head _ hb (lift b (.tail _ hb) a (.head _) a (.head _) x y z p
              (gF _ m) (gF _ n) fit).1.symm)
          · obtain ⟨c,hc,q⟩ := gG _ m
            exact False.elim (head _ hc (lift b (.tail _ hb) c (.tail _ hc) a (.head _) x y z p q
              (gF _ n) fit).2.symm)
        · rcases appendMem.mp hy with m|m
          · obtain ⟨c,hc,q⟩ := gG _ n
            exact False.elim (head _ hb (lift b (.tail _ hb) a (.head _) c (.tail _ hc) x y z p
              (gF _ m) q fit).1.symm)
          · exact dG _ l _ m _ n fit
    · intro x hx
      rcases appendMem.mp hx with h|h
      · exact ⟨a,.head _,gF _ h⟩
      · obtain ⟨b,hb,p⟩ := gG _ h
        exact ⟨b,.tail _ hb,p⟩
    · rw [total,Braid.totalAppend,Nat.mul_add]
      exact Nat.add_le_add sF sG

def Projects (P : α → β → Prop) (S : Rel3 β) (R : Rel3 α) : Prop :=
  ∀ a b c x y z, P a x → P b y → P c z → S x y z → R a b c

theorem project {P : α → β → Prop} {R : Rel3 α} {S : Rel3 β}
    (lift : Projects P S R) {x y z : List α} {u v w : List β}
    (xu : Align P x u) (yv : Align P y v) (zw : Align P z w) (h : Together S u v w) :
    Together R x y z := by
  induction x generalizing y z u v w with
  | nil =>
    change u = [] at xu
    subst u
    obtain ⟨rfl,rfl⟩ := h
    cases y with
    | cons => exact False.elim yv
    | nil =>
      cases z with
      | cons => exact False.elim zw
      | nil => exact ⟨rfl,rfl⟩
  | cons a x ih =>
    obtain ⟨i,u,rfl,ai,xu⟩ := headPair xu
    cases y with
    | nil =>
      change v = [] at yv
      subst v
      exact False.elim h
    | cons b y =>
      obtain ⟨j,v,rfl,bj,yv⟩ := headPair yv
      cases z with
      | nil =>
        change w = [] at zw
        subst w
        exact False.elim h
      | cons c z =>
        obtain ⟨k,w,rfl,ck,zw⟩ := headPair zw
        rw [Together] at h
        exact ⟨lift a b c i j k ai bj ck h.1,ih xu yv zw h.2⟩

theorem combine [DecidableEq α] {R : Rel3 α} {S : Rel3 β} {P : α → β → Prop}
    {u : β → Nat} {v charge : α → Nat} {q n s d : Nat} {L : List (List α)}
    (A : List α) (refl : ∀ b, S b b b) (lift : Projects P S R)
    (stock : ∀ a ∈ A, Stock S (P a) u (v a) q (charge a))
    (nd : L.Nodup) (diag : Diagonal (Together R) L)
    (each : ∀ x ∈ L, One (fun a => a ∈ A) n x) (sz : s ≤ d * total (price v) L) :
    Code S (fun y => ∃ x ∈ L, Align P x y) u s (d*(price charge A*q^n)) := by
  have supply : ∀ x ∈ L, Code S (Align P x) u (price v x) (price charge A*q^n) := by
    intro x h
    rw [← (each _ h).1]
    exact fillAll A stock (each _ h).2
  obtain ⟨K,nk,dk,ak,sk⟩ := gather (P:=Align P) (v:=price v) refl nd supply
    (fun a ha b hb c hc _ _ _ l m r h => diag a ha b hb c hc (project lift l m r h))
  refine ⟨K,nk,dk,ak,?_⟩
  rw [assoc]
  exact Nat.le_trans sz (Nat.mul_le_mul_left d sk)

theorem substitute [DecidableEq α] {R : Rel3 α} {S : Rel3 β} {P : α → β → Prop}
    {Q : β → Prop} {u : β → Nat} {v charge : α → Nat} {q n s d : Nat}
    (A : List α) (refl : ∀ b, S b b b) (lift : Projects P S R)
    (stock : ∀ a ∈ A, Stock S (P a) u (v a) q (charge a))
    (good : ∀ a ∈ A, ∀ b, P a b → Q b)
    (h : Code R (One (fun a => a ∈ A) n) v s d) :
    Code S (One Q n) u s (d*(price charge A*q^n)) := by
  obtain ⟨L,nd,dg,each,sz⟩ := h
  obtain ⟨K,nk,dk,ak,sk⟩ := combine A refl lift stock nd dg each sz
  refine ⟨K,nk,dk,?_,sk⟩
  intro y hy
  obtain ⟨x,hx,z⟩ := ak _ hy
  refine ⟨(alignedLength z).trans (each _ hx).1,?_⟩
  intro b hb
  obtain ⟨a,ha,ab⟩ := allAlong z _ hb
  exact good _ ((each _ hx).2 _ ha) b ab

end Petals.Supply

namespace Petals.Supply
open Braid
variable {α β γ : Type}

theorem remap {R : Rel3 α} {S : Rel3 β} {P : List α → Prop} {Q : List β → Prop}
    {u : α → Nat} {v : β → Nat} {s d : Nat} (f : List α → List β)
    (refl : ∀ a, S a a a) (ok : ∀ x, P x → Q (f x))
    (mass : ∀ x, P x → price v (f x) = price u x)
    (back : ∀ x y z, P x → P y → P z → Together S (f x) (f y) (f z) → Together R x y z)
    (h : Code R P u s d) : Code S Q v s d := by
  obtain ⟨L,nd,dg,each,sz⟩ := h
  refine ⟨L.map f,?_,?_,?_,?_⟩
  · apply imageUnique nd
    intro x hx y hy e
    refine (dg x hx y hy y hy (back x y y (each _ hx) (each _ hy) (each _ hy) ?_)).1
    rw [e]
    exact togetherRefl refl _
  · intro a ha b hb c hc fit
    obtain ⟨x,hx,rfl⟩ := imageMem.mp ha
    obtain ⟨y,hy,rfl⟩ := imageMem.mp hb
    obtain ⟨z,hz,rfl⟩ := imageMem.mp hc
    exact matchMap f (dg x hx y hy z hz (back x y z (each _ hx) (each _ hy) (each _ hz) fit))
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := imageMem.mp ha
    exact ok x (each _ hx)
  · rw [totalImage,totalCongr L (fun x hx => mass x (each _ hx))]
    exact sz

theorem replace {R : Rel3 α} {P Q : List α → Prop} {u : α → Nat} {s d : Nat}
    (f : ∀ x, P x → Q x) (h : Code R P u s d) : Code R Q u s d := by
  obtain ⟨L,nd,dg,each,sz⟩ := h
  exact ⟨L,nd,dg,fun x hx => f _ (each _ hx),sz⟩

theorem pointBack {R : Rel3 α} {S : Rel3 β} {P : α → Prop} {f : α → β}
    (pull : ∀ a b c, P a → P b → P c → S (f a) (f b) (f c) → R a b c)
    {x y z : List α} (g : ∀ a ∈ x, P a) (h : ∀ a ∈ y, P a) (k : ∀ a ∈ z, P a)
    (t : Together S (x.map f) (y.map f) (z.map f)) : Together R x y z := by
  induction x generalizing y z with
  | nil =>
    cases y with
    | cons => exact False.elim (nomatch t.1)
    | nil =>
      cases z with
      | cons => exact False.elim (nomatch t.2)
      | nil => exact ⟨rfl,rfl⟩
  | cons a x ih =>
    cases y with
    | nil => exact False.elim t
    | cons b y =>
      cases z with
      | nil => exact False.elim t
      | cons c z =>
        change S (f a) (f b) (f c) ∧ Together S (x.map f) (y.map f) (z.map f) at t
        exact ⟨pull a b c (g _ (.head _)) (h _ (.head _)) (k _ (.head _)) t.1,
          ih (fun d hd => g _ (.tail _ hd)) (fun d hd => h _ (.tail _ hd))
            (fun d hd => k _ (.tail _ hd)) t.2⟩

theorem mapPrice {P : α → Prop} {f : α → β} {u : α → Nat} {v : β → Nat}
    (cost : ∀ a, P a → v (f a) = u a) {x : List α} (h : ∀ a ∈ x, P a) :
    price v (x.map f) = price u x := by
  induction x with
  | nil => rfl
  | cons a t ih =>
    rw [List.map,price,price,cost a (h _ (.head _)),ih (fun b hb => h _ (.tail _ hb))]

theorem translate {R : Rel3 α} {S : Rel3 β} {P : α → Prop} {Q : β → Prop}
    {u : α → Nat} {v : β → Nat} {n s d : Nat} (f : α → β)
    (refl : ∀ a, S a a a) (ok : ∀ x, P x → Q (f x))
    (cost : ∀ a, P a → v (f a) = u a)
    (back : ∀ a b c, P a → P b → P c → S (f a) (f b) (f c) → R a b c)
    (h : Code R (One P n) u s d) : Code S (One Q n) v s d := by
  refine remap (fun x => x.map f) refl ?_ (fun _ hx => mapPrice cost hx.2)
    (fun _ _ _ a b c => pointBack back a.2 b.2 c.2) h
  intro x hx
  refine ⟨(mapLength _ _).trans hx.1,?_⟩
  intro y hy
  obtain ⟨a,ha,rfl⟩ := imageMem.mp hy
  exact ok a (hx.2 _ ha)

def flat : List (List α) → List α
  | [] => []
  | a::x => a ++ flat x

theorem flatPrice (v : α → Nat) (x : List (List α)) :
    price v (flat x) = price (price v) x := by
  induction x with
  | nil => rfl
  | cons a t ih => rw [flat,priceAppend,ih]; rfl

theorem flatLength (x : List (List α)) :
    (flat x).length = total id (x.map List.length) := by
  induction x with
  | nil => rfl
  | cons a t ih => rw [flat,appendLength,ih]; rfl

theorem flatAll {P : α → Prop} {x : List (List α)}
    (h : ∀ a ∈ x, ∀ b ∈ a, P b) : ∀ b ∈ flat x, P b := by
  induction x with
  | nil => intro b hb; cases hb
  | cons a x ih =>
    intro b hb
    exact (appendMem.mp hb).elim (h _ (.head _) _) (ih (fun c hc => h _ (.tail _ hc)) _)

theorem flatBack {S : Rel3 α} {x y z : List (List α)}
    (h : x.map List.length = y.map List.length) (g : y.map List.length = z.map List.length)
    (u : Together S (flat x) (flat y) (flat z)) : Together (Together S) x y z := by
  induction x generalizing y z with
  | nil =>
    cases y with
    | cons => cases h
    | nil =>
      cases z with
      | cons => cases g
      | nil => exact ⟨rfl,rfl⟩
  | cons a x ih =>
    cases y with
    | nil => cases h
    | cons b y =>
      cases z with
      | nil => cases g
      | cons c z =>
        have e := List.cons.inj h
        have f := List.cons.inj g
        have t := unpack (x:=a) (y:=b) (z:=c) e.1 f.1 (a:=flat x) (b:=flat y) (c:=flat z) u
        exact ⟨t.1,ih (y:=y) (z:=z) e.2 f.2 t.2⟩

def Shaped (shape : List Nat) (P : α → Prop) (x : List (List α)) : Prop :=
  x.map List.length = shape ∧ ∀ a ∈ x, ∀ b ∈ a, P b

theorem expandCode {S : Rel3 α} {v : α → Nat} {P : α → Prop} {shape : List Nat} {s d : Nat}
    (refl : ∀ a, S a a a) (h : Code (Together S) (Shaped shape P) (price v) s d) :
    Code S (One P (total id shape)) v s d := by
  apply remap flat refl _ (fun x _ => flatPrice v x) _ h
  · intro x hx
    refine ⟨?_,flatAll hx.2⟩
    rw [flatLength,hx.1]
  · intro x y z l k r
    exact flatBack (l.1.trans k.1.symm) (k.1.trans r.1.symm)

end Petals.Supply

namespace Petals.Supply
open Braid
variable {α β : Type}

def coin (_ : α) : Nat := 1

theorem coinPrice (L : List α) : price coin L = 1 := by
  induction L with
  | nil => rfl
  | cons a t ih => rw [price,ih]; rfl

theorem coinTotal (L : List α) : total coin L = L.length := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    change 1 + total coin t = t.length + 1
    rw [ih,Nat.add_comm]

theorem plainTotal (L : List (List α)) : total (price coin) L = L.length :=
  (totalCongr L (w:=coin) fun x _ => coinPrice x).trans (coinTotal L)

theorem toRevenue {R : Rel3 α} {P : α → Prop} {n s d : Nat}
    (h : Code R (One P n) coin s d) : Revenue R P n s d := by
  obtain ⟨L,nd,dg,each,sz⟩ := h
  rw [plainTotal] at sz
  exact ⟨L,nd,dg,each,sz⟩

theorem toStock {R : Rel3 α} {P : α → Prop} {p q : Nat}
    (h : Pays R P p q) : ∃ C, Stock R P coin p q C := by
  obtain ⟨C,c⟩ := h
  refine ⟨C,?_⟩
  intro n
  obtain ⟨L,nd,dg,each,sz⟩ := c n
  exact ⟨L,nd,dg,each,by rw [plainTotal]; exact sz⟩

theorem onePow (n : Nat) : 1^n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ,ih]

theorem oneExp (n : Nat) : n^1 = n := by
  rw [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]

theorem singleCode {R : Rel3 α} {P : α → Prop} {u : α → Nat} {s d : Nat}
    (L : List α) (nd : L.Nodup) (dg : Diagonal R L) (good : ∀ a ∈ L, P a)
    (h : s ≤ d * total u L) : Code R (One P 1) u s d := by
  refine ⟨L.map (fun x => [x]),imageUnique nd (fun _ _ _ _ e => (List.cons.inj e).1),?_,?_,?_⟩
  · intro x hx y hy z hz g
    obtain ⟨a,ma,rfl⟩ := imageMem.mp hx
    obtain ⟨b,mb,rfl⟩ := imageMem.mp hy
    obtain ⟨c,mc,rfl⟩ := imageMem.mp hz
    change R a b c ∧ _ at g
    exact matchMap (fun x => [x]) (dg a ma b mb c mc g.1)
  · intro x hx
    obtain ⟨a,ma,rfl⟩ := imageMem.mp hx
    refine ⟨rfl,?_⟩
    intro b hb
    cases hb with
    | head => exact good a ma
    | tail _ g => cases g
  · rw [totalImage]
    have z : total (fun a => price u [a]) L = total u L :=
      totalCongr L fun a _ => Nat.mul_one _
    rw [z]
    exact h

theorem productCode {R : Rel3 α} {P : α → Prop} {u : α → Nat} {m n s d t e : Nat}
    (h : Code R (One P m) u s d) (k : Code R (One P n) u t e) :
    Code R (One P (m+n)) u (s*t) (d*e) := by
  obtain ⟨L,l,dl,pl,sl⟩ := h
  obtain ⟨K,r,dr,pr,sr⟩ := k
  refine ⟨Chain.product L K,Chain.productUnique l r (n:=m) (fun _ hx => (pl _ hx).1),?_,?_,?_⟩
  · intro x hx y hy z hz f
    obtain ⟨a,ha,b,hb,rfl⟩ := Chain.productMem hx
    obtain ⟨c,hc,g,hg,rfl⟩ := Chain.productMem hy
    obtain ⟨i,hi,j,hj,rfl⟩ := Chain.productMem hz
    have q := unpack ((pl _ ha).1.trans (pl _ hc).1.symm)
      ((pl _ hc).1.trans (pl _ hi).1.symm) f
    obtain ⟨rfl,rfl⟩ := dl _ ha _ hc _ hi q.1
    obtain ⟨rfl,rfl⟩ := dr _ hb _ hg _ hj q.2
    exact ⟨rfl,rfl⟩
  · intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Chain.productMem hx
    refine ⟨?_,fun c h => (appendMem.mp h).elim ((pl _ ha).2 _) ((pr _ hb).2 _)⟩
    rw [appendLength,(pl _ ha).1,(pr _ hb).1]
  · rw [Chain.productTotal,permute]
    exact Nat.mul_le_mul sl sr

theorem startCode {R : Rel3 α} {P : α → Prop} {u : α → Nat} :
    Code R (One P 0) u 1 1 := by
  refine ⟨[[]],.cons (fun _ h => nomatch h) .nil,?_,?_,Nat.le_refl 1⟩
  · intro x hx y hy z hz _
    cases hx <;> cases hy <;> cases hz <;> first | exact ⟨rfl,rfl⟩ | contradiction
  · intro x hx
    cases hx with
    | head => exact ⟨rfl,fun _ h => nomatch h⟩
    | tail _ h => cases h

theorem powerCode {R : Rel3 α} {P : α → Prop} {u : α → Nat} {m p q : Nat}
    (h : Code R (One P m) u (p^m) (q^m)) (k : Nat) :
    Code R (One P (m*k)) u (p^(m*k)) (q^(m*k)) := by
  induction k with
  | zero => exact startCode
  | succ k ih =>
    rw [Nat.mul_succ,Chain.powPlus p,Chain.powPlus q]
    exact productCode ih h

theorem direct {R : Rel3 α} {P : α → Prop} {u : α → Nat} {p q : Nat}
    (L : List α) (nd : L.Nodup) (dg : Diagonal R L) (good : ∀ a ∈ L, P a)
    (mass : p ≤ q * total u L) : Stock R P u p q 1 := by
  have g : Code R (One P 1) u (p^1) (q^1) := by
    rw [oneExp,oneExp]
    exact singleCode L nd dg good mass
  intro n
  have r := powerCode g n
  rw [Nat.one_mul] at r
  rw [Nat.one_mul]
  exact r

theorem concrete {R : Rel3 α} {P : α → Prop} {p q : Nat}
    (L : List α) (nd : L.Nodup) (dg : Diagonal R L) (good : ∀ a ∈ L, P a)
    (mass : p ≤ q * L.length) : Stock R P coin p q 1 :=
  direct L nd dg good (by rw [coinTotal]; exact mass)

end Petals.Supply

namespace Petals.Supply
open Braid
variable {α β : Type}

def testRow (dim : Nat → Nat) (shape : List Nat) (bound : Nat) (x : List Nat) : Nat :=
  if dimsEqual (x.map dim) shape && x.all (fun a => decide (a < bound)) then 0 else 1

theorem dimsSelf (x : List Nat) : dimsEqual x x = true := by
  induction x with
  | nil => rfl
  | cons a t ih => exact conjunction.mpr ⟨numberSelf a,ih⟩

theorem testOK {dim : Nat → Nat} {shape x : List Nat} {b : Nat} :
    testRow dim shape b x = 0 ↔ (x.map dim = shape ∧ ∀ a ∈ x, a < b) := by
  constructor
  · intro h
    rw [testRow] at h
    split at h
    · rename_i e
      exact ⟨dimsEqualOf (conjunction.mp e).1,digitsBound (conjunction.mp e).2⟩
    · cases h
  · rintro ⟨rfl,z⟩
    have e : x.all (fun a => decide (a < b)) = true :=
      (every _ _).mpr (fun a ha => decide_eq_true (z a ha))
    rw [testRow,dimsSelf,e]; rfl

theorem belowMem {i n : Nat} (h : i < n) : i ∈ below n := by
  induction n with
  | zero => cases h
  | succ n ih =>
    cases Nat.lt_or_ge i n with
    | inl l => exact .tail _ (ih l)
    | inr l =>
      have e := Nat.le_antisymm (Nat.le_of_succ_le_succ h) l
      rw [e]
      exact .head _

def tiles (shape : List Nat) : Nat → List Nat
  | 0 => []
  | n+1 => shape ++ tiles shape n

theorem tilesLen (shape : List Nat) (n : Nat) : (tiles shape n).length = shape.length*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tiles,appendLength,ih,Nat.mul_succ,Nat.add_comm]

theorem tilesCost (shape : List Nat) (n : Nat) : total id (tiles shape n) = total id shape*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tiles,totalAppend,ih,Nat.mul_succ,Nat.add_comm]

theorem mapCount (f : α → β) (L K : List α) : (L++K).map f = L.map f ++ K.map f := by
  induction L with
  | nil => rfl
  | cons a t ih => exact congrArg (List.cons (f a)) ih

theorem rowTiles {dim : Nat → Nat} {shape : List Nat} {b : Nat} {x : List (List Nat)}
    (h : ∀ a ∈ x, testRow dim shape b a = 0) :
    x.map List.length = tiles [shape.length] x.length ∧
    (flat x).map dim = tiles shape x.length ∧
    ∀ a ∈ flat x, a ∈ below b := by
  induction x with
  | nil => exact ⟨rfl,rfl,fun _ e => nomatch e⟩
  | cons a x ih =>
    have t := testOK.mp (h a (.head _))
    have r := ih (fun c hc => h _ (.tail _ hc))
    have e : a.length = shape.length :=
      (mapLength _ _).symm.trans (congrArg List.length t.1)
    refine ⟨?_,?_,?_⟩
    · rw [List.map,e,r.1]
      rfl
    · rw [flat,mapCount,t.1,r.2.1]
      rfl
    · intro c hc
      exact (appendMem.mp hc).elim (fun k => belowMem (t.2 _ k)) (r.2.2 _)

theorem inputCode {R : Rel3 Nat} {dim v : Nat → Nat} {shape : List Nat} {b m s d : Nat}
    (refl : ∀ a, R a a a)
    (h : Offered (Together R) (testRow dim shape b) (price v) m s d) :
    Code R (fun x => x.map dim = tiles shape m ∧ ∀ a ∈ x, a ∈ below b) v s d := by
  refine remap (R:=Together R)
    (P:=fun x => x.length = m ∧ ∀ w ∈ x, testRow dim shape b w = 0)
    (u:=price v) flat refl ?_ (fun x _ => flatPrice v x) ?_ h
  · intro x hx
    rw [← hx.1]
    exact (rowTiles hx.2).2
  · intro x y z l r u
    have a := (rowTiles l.2).1
    have g := (rowTiles r.2).1
    have c := (rowTiles u.2).1
    rw [l.1] at a
    rw [r.1] at g
    rw [u.1] at c
    exact flatBack (a.trans g.symm) (g.trans c.symm)

theorem alignShape {dim : Nat → Nat} {P : Nat → List α → Prop} {Q : α → Prop}
    (good : ∀ a x, P a x → One Q (dim a) x) {x : List Nat} {y : List (List α)}
    (h : Align P x y) : Shaped (x.map dim) Q y := by
  induction x generalizing y with
  | nil =>
    change y = [] at h
    subst y
    exact ⟨rfl,fun _ h => nomatch h⟩
  | cons a t ih =>
    obtain ⟨b,r,rfl,ab,e⟩ := headPair h
    have v := good _ _ ab
    have d := ih e
    refine ⟨?_,?_⟩
    · rw [List.map,List.map,v.1,d.1]
    · intro c hc
      cases hc with
      | head => exact v.2
      | tail _ z => exact d.2 _ z

theorem decode {R : Rel3 Nat} {S : Rel3 α} {dim v charge : Nat → Nat}
    {P : Nat → List α → Prop} {Q : α → Prop} {u : α → Nat}
    {shape : List Nat} {b m s d D : Nat}
    (refl : ∀ a, S a a a) (lift : Projects P (Together S) R)
    (stock : ∀ a < b, Stock (Together S) (P a) (price u) (v a) D (charge a))
    (good : ∀ a x, P a x → One Q (dim a) x)
    (h : Code R (fun x => x.map dim = tiles shape m ∧ ∀ a ∈ x, a ∈ below b) v s d) :
    Code S (One Q (total id shape*m)) u s
      (d*(price charge (below b)*D^(shape.length*m))) := by
  obtain ⟨L,nd,dg,each,sz⟩ := h
  have g : ∀ x ∈ L, One (fun a => a ∈ below b) (shape.length*m) x := by
    intro x hx
    have l := congrArg List.length (each _ hx).1
    rw [mapLength,tilesLen] at l
    exact ⟨l,(each _ hx).2⟩
  have j := combine (below b) (togetherRefl refl) lift
    (charge:=charge) (fun _ ha => stock _ (less ha)) nd dg g sz
  rw [← tilesCost]
  refine expandCode refl (replace ?_ j)
  rintro y ⟨x,hx,p⟩
  rw [← (each _ hx).1]
  exact alignShape good p

end Petals.Supply

namespace Petals.Supply
open Braid
variable {α β : Type}

def Viable (R : Rel3 α) (P : α → Prop) (u : α → Nat) (p q : Nat) : Prop :=
  ∃ n C, 0 < n ∧ ∀ k, Code R (One P (n*k)) u (p^(n*k)) (C*q^(n*k))

theorem revenueOf {R : Rel3 α} {P : α → Prop} {p q : Nat}
    (a : α) (ha : P a) (hq : 0 < q) (h : Viable R P coin p q) : Pays R P p q := by
  obtain ⟨n,C,hn,rate⟩ := h
  exact padded (C:=C) a ha hn hq (fun k => toRevenue (rate k))

theorem factorOut {R : Rel3 α} {P : List α → Prop} {u : α → Nat}
    {s d m C z : Nat} (hz : 0 < z)
    (h : Code R P u (s*z) ((m*d)*(C*z))) : Code R P u s ((m*C)*d) := by
  obtain ⟨L,nd,dg,each,sz⟩ := h
  refine ⟨L,nd,dg,each,Nat.le_of_mul_le_mul_right ?_ hz⟩
  rw [permute m,← assoc (m*C),assoc _ z, Nat.mul_comm z, ← assoc] at sz
  exact sz

theorem panelCode {R : Rel3 Nat} {S : Rel3 α} {dim v charge : Nat → Nat}
    {P : Nat → List α → Prop} {Q : α → Prop} {u : α → Nat}
    {shape : List Nat} {b n p q D x y : Nat} {M : Matrix}
    (r : ∀ a, R a a a) (refl : ∀ a, S a a a) (lift : Projects P (Together S) R)
    (stock : ∀ a < b, Stock (Together S) (P a) (price u) (v a) D (charge a))
    (good : ∀ a z, P a z → One Q (dim a) z)
    (pos : 0 < D) (size : 0 < total id shape) (nz : 0 < n)
    (h : Panel (Together R) (testRow dim shape b) (price v)
      (p^(total id shape)*D^shape.length) (q^(total id shape)) n M)
    (pro : Supports M x y) : Viable S Q u p q := by
  refine ⟨total id shape*n,(x+y)*price charge (below b),Nat.mul_pos size nz,?_⟩
  intro k
  have g := offer (togetherRefl r) h pro k
  have z := decode refl lift stock good (inputCode r g)
  rw [Chain.powProduct,← Chain.powTimes,← Chain.powTimes,← Chain.powTimes] at z
  rw [assoc (total id shape)]
  exact factorOut (Nat.pow_pos pos) z

theorem reprice {R : Rel3 α} {P : List α → Prop} {u : α → Nat} {a b d e g : Nat}
    (nz : 0 < g) (eq : a*g ≤ b*e) (h : Code R P u b (d*g)) :
    Code R P u a (d*e) := by
  obtain ⟨L,nd,dg,each,sz⟩ := h
  refine ⟨L,nd,dg,each,Nat.le_of_mul_le_mul_right ?_ nz⟩
  have f := Nat.le_trans eq (Nat.mul_le_mul_right _ sz)
  rw [assoc d g,assoc,Nat.mul_comm (g*_ ) e,Nat.mul_comm g,← assoc,← assoc] at f
  exact f

theorem consume [DecidableEq α] {R : Rel3 α} {S : Rel3 β} {P : α → β → Prop}
    {Q : β → Prop} {u : β → Nat} {v charge : α → Nat} {p q D : Nat}
    (A : List α) (refl : ∀ b, S b b b) (lift : Projects P S R)
    (stock : ∀ a ∈ A, Stock S (P a) u (v a) D (charge a))
    (good : ∀ a ∈ A, ∀ b, P a b → Q b) (pos : 0 < D)
    (h : Viable R (fun a => a ∈ A) v (p*D) q) :
    Viable S Q u p q := by
  obtain ⟨n,C,nz,earn⟩ := h
  refine ⟨n,C*price charge A,nz,?_⟩
  intro k
  have t := substitute A refl lift stock good (earn k)
  rw [Chain.powProduct] at t
  exact factorOut (Nat.pow_pos pos) t

end Petals.Supply

namespace Petals.Chain

theorem gain {b a : Nat} (h : b < a) (k : Nat) : (b+k)*b^k ≤ b*a^k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have step : (b+k+1)*b ≤ (b+k)*a := by
      rw [Nat.succ_mul]
      have r : (b+k)*b + b ≤ (b+k)*(b+1) := by
        rw [Nat.mul_succ]
        exact Nat.add_le_add_left (Nat.le_add_right b k) _
      exact Nat.le_trans r (Nat.mul_le_mul_left _ h)
    calc
      _ = ((b+k+1)*b)*b^k := by rw [Nat.add_assoc,Nat.pow_succ,Nat.mul_comm (b^k),assoc]
      _ ≤ ((b+k)*a)*b^k := Nat.mul_le_mul_right _ step
      _ = a*((b+k)*b^k) := by rw [Nat.mul_comm (b+k) a,assoc]
      _ ≤ a*(b*a^k) := Nat.mul_le_mul_left a ih
      _ = _ := by rw [move a b,Nat.mul_comm a (a^k),Nat.pow_succ]

theorem absorb {b a : Nat} (hb : 0 < b) (h : b < a) (C N : Nat) :
    ∃ k, N ≤ k ∧ C*b^k ≤ a^k := by
  let k := b*C+N
  have t : b*C ≤ b+k := Nat.le_trans (Nat.le_add_right _ N) (Nat.le_add_left _ _)
  have p := Nat.le_trans (Nat.mul_le_mul_right _ t) (gain h k)
  rw [assoc] at p
  exact ⟨k,Nat.le_add_left _ _,Nat.le_of_mul_le_mul_left p hb⟩

theorem paysBound {p q : Nat} (h : Pays BitFit (fun _ => True) p q) :
    ∃ C : Nat, 0 < C ∧ ∀ n : Nat, p^n ≤ C * q^n * f n := by
  obtain ⟨C,h⟩ := h
  refine ⟨C+1,Nat.succ_pos _,?_⟩
  intro n
  obtain ⟨L,nd,dg,all,sz⟩ := h n
  have valid : Block n L := ⟨fun _ hw => (all _ hw).1,nd,
    fun x hx y hy z hz t => dg _ hx _ hy _ hz ((bits _ _ _).mp t)⟩
  have top := (maximum n).2 L (validOfBlock valid)
  exact Nat.le_trans sz (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ C)) top)

theorem betweenRates {p q u v : Nat} (hq : 0 < q) (hv : 0 < v) (lt : u*q < p*v) :
    ∃ a b, 0 < b ∧ u*b < a*v ∧ 0 < a*q ∧ a*q < p*b := by
  have hvq := Nat.mul_pos hv hq
  have pos : 0 < u*q + p*v :=
    Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) lt) (Nat.le_add_left _ _)
  refine ⟨u*q+p*v,v*q+v*q,Nat.lt_of_lt_of_le hvq (Nat.le_add_right _ _),?_,Nat.mul_pos pos hq,?_⟩
  · rw [Nat.mul_add,distribute,Nat.mul_comm v q,← assoc]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right lt hv) _
  · rw [Nat.mul_add,distribute,← assoc]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right lt hq) _

end Petals.Chain
namespace Petals
open Chain

theorem paysCapGT {p q : Nat} (hq : 0 < q) (h : Pays BitFit (fun _ => True) p q)
    (u v : Nat) (hv : 0 < v) (lt : u*q < p*v) : CapGT u v := by
  obtain ⟨C,hC,large⟩ := paysBound h
  obtain ⟨a,b,hb,old,ha,new⟩ := betweenRates hq hv lt
  refine ⟨hv,a,b,hb,old,?_⟩
  intro N
  obtain ⟨n,hn,above⟩ := absorb ha new C N
  refine ⟨n,hn,?_⟩
  rw [powProduct,powProduct,← assoc] at above
  have z := Nat.le_trans above (Nat.mul_le_mul_right (b^n) (large n))
  have eq : C*q^n*f n*b^n = C*(b^n*f n)*q^n := by
    rw [Nat.mul_comm (C*q^n*f n),assoc C,move (b^n) C,Nat.mul_comm (q^n),assoc C,assoc (b^n)]
  rw [eq] at z
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right z (Nat.pow_pos hq)) hC

end Petals

namespace Petals
def allBefore (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => allBefore p k && p k

theorem atBefore {p : Nat → Bool} {n i : Nat} (h : allBefore p n = true) (hi : i < n) :
    p i = true := by
  induction n with
  | zero => cases hi
  | succ k ih =>
    have t := (conjunction (p := allBefore p k) (q := p k)).mp h
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl lt => exact ih t.1 lt
    | inr eq => rw [eq]; exact t.2

theorem bitCycle {a b c : Bool} (h : BitFit a b c) : BitFit b c a := by
  revert h
  unfold BitFit
  cases a <;> cases b <;> cases c <;> decide

end Petals

namespace Petals

def relaxedPin (x i : Nat) : Bool :=
  if x = 192 then bit x i else if x < 64 then !(bit x i) else false

def SharedAt (a b c i : Nat) : Prop :=
  i < 8 ∧ ¬ BitFit (bit a i) (bit b i) (bit c i) ∧
  ∀ j : Nat, j < 8 → ¬ BitFit (!(bit a j)) (!(bit b j)) (!(bit c j)) →
    (relaxedPin a i && relaxedPin a j) = false ∧
    (relaxedPin b i && relaxedPin b j) = false ∧
    (relaxedPin c i && relaxedPin c j) = false

def HasPivot (a b c : Nat) : Prop := (a = b ∧ b = c) ∨ ∃ i : Nat, SharedAt a b c i

def keepsPair (a b c i x : Nat) : Bool :=
  !(relaxedPin x i) || allBefore (fun j => !(relaxedPin x j) ||
    cell (!(bit a j)) (!(bit b j)) (!(bit c j))) 8

def pivotAt (a b c i : Nat) : Bool :=
  !(cell (bit a i) (bit b i) (bit c i)) &&
    keepsPair a b c i a && keepsPair a b c i b && keepsPair a b c i c

def hasTest (a b c : Nat) : Bool :=
  sameNumbers a b c || ([0,1,2,3,4,5,6,7] : List Nat).any (pivotAt a b c)

def suffixPairs (f : Nat → Nat → Bool) : List Nat → Bool
  | [] => true
  | a :: L => (a :: L).all (f a) && suffixPairs f L

def suffixTriples (f : Nat → Nat → Nat → Bool) : List Nat → Bool
  | [] => true
  | a :: L => suffixPairs (f a) (a :: L) && suffixTriples f L

theorem pivotFinite : suffixTriples hasTest H = true := by decide +kernel

end Petals
namespace Petals

theorem suffixPairsOf {f : Nat → Nat → Bool} {P : Nat → Nat → Prop} {L : List Nat}
    (lift : ∀ a b, f a b = true → P a b) (swap : ∀ {a b}, P a b → P b a)
    (test : suffixPairs f L = true) : ∀ a ∈ L, ∀ b ∈ L, P a b := by
  induction L with
  | nil => exact fun _ ha => nomatch ha
  | cons x L ih =>
    have h := (conjunction (p := (x :: L).all (f x)) (q := suffixPairs f L)).mp test
    have row : ∀ y ∈ x :: L, P x y := fun y hy => lift x y ((every _ _).mp h.1 y hy)
    intro a ha b hb
    cases ha with
    | head => exact row b hb
    | tail _ hm =>
      cases hb with
      | head => exact swap (row a (.tail _ hm))
      | tail _ hn => exact ih h.2 a hm b hn

theorem suffixTriplesOf {f : Nat → Nat → Nat → Bool} {P : Rel3 Nat} {L : List Nat}
    (lift : ∀ a b c, f a b c = true → P a b c)
    (swap : ∀ {a b c}, P a b c → P a c b)
    (turn : ∀ {a b c}, P a b c → P b c a)
    (test : suffixTriples f L = true) : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, P a b c := by
  induction L with
  | nil => exact fun _ ha => nomatch ha
  | cons x L ih =>
    have h := (conjunction (p := suffixPairs (f x) (x :: L)) (q := suffixTriples f L)).mp test
    have rows := suffixPairsOf (P := P x) (lift x) swap h.1
    intro a ha b hb c hc
    cases ha with
    | head => exact rows b hb c hc
    | tail _ ma =>
      cases hb with
      | head => exact turn (turn (rows c hc a (.tail _ ma)))
      | tail _ mb =>
        cases hc with
        | head => exact turn (rows a (.tail _ ma) b (.tail _ mb))
        | tail _ mc => exact ih h.2 a ma b mb c mc

theorem bitSwapTail {a b c : Bool} (h : BitFit a b c) : BitFit a c b := by
  revert h
  unfold BitFit
  cases a <;> cases b <;> cases c <;> decide

theorem pivotSwap {a b c : Nat} (h : HasPivot a b c) : HasPivot a c b := by
  rcases h with ⟨eq,eq'⟩|⟨i,hi,t,g⟩
  · exact Or.inl ⟨eq.trans eq',eq'.symm⟩
  · refine Or.inr ⟨i,hi,fun p => t (bitSwapTail p),?_⟩
    intro j hj sj
    have q := g j hj (fun p => sj (bitSwapTail p))
    exact ⟨q.1,q.2.2,q.2.1⟩

theorem pivotTurn {a b c : Nat} (h : HasPivot a b c) : HasPivot b c a := by
  rcases h with ⟨eq,eq'⟩|⟨i,hi,t,g⟩
  · exact Or.inl ⟨eq',(eq.trans eq').symm⟩
  · refine Or.inr ⟨i,hi,fun p => t (bitCycle (bitCycle p)),?_⟩
    intro j hj sj
    have q := g j hj (fun p => sj (bitCycle p))
    exact ⟨q.2.1,q.2.2,q.1⟩

theorem keepFalse {a b c i j x : Nat} (h : keepsPair a b c i x = true)
    (hj : j < 8) (one : ¬ BitFit (!(bit a j)) (!(bit b j)) (!(bit c j))) :
    (relaxedPin x i && relaxedPin x j) = false := by
  unfold keepsPair at h
  rcases disjunction.mp h with off|l
  · cases p : relaxedPin x i with
    | false => rfl
    | true => rw [p] at off; cases off
  · have u := atBefore l hj
    rcases disjunction.mp u with off|t
    · cases p : relaxedPin x j with
      | false => cases relaxedPin x i <;> rfl
      | true => rw [p] at off; cases off
    · exact False.elim (one t)

theorem pivotSound (a b c : Nat) (test : hasTest a b c = true) : HasPivot a b c := by
  unfold hasTest at test
  rcases disjunction.mp test with e|e
  · exact Or.inl (sameNumbersOf e)
  · obtain ⟨i,hi,d⟩ := anyRow e
    unfold pivotAt at d
    obtain ⟨xy,z⟩ := conjunction.mp d
    obtain ⟨u,y⟩ := conjunction.mp xy
    obtain ⟨p,x⟩ := conjunction.mp u
    have lt : i < 8 := digitsBound (A := [0,1,2,3,4,5,6,7]) (n := 8) (by decide +kernel) i hi
    refine Or.inr ⟨i,lt,?_,?_⟩
    · intro bad
      unfold BitFit at bad
      rw [bad] at p
      cases p
    · intro j hj one
      exact ⟨keepFalse x hj one,keepFalse y hj one,keepFalse z hj one⟩

theorem sharedPin :
    ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, (x = y ∧ y = z) ∨ ∃ i : Nat,
      i < 8 ∧ ¬ BitFit (bit x i) (bit y i) (bit z i) ∧
        ∀ j : Nat, j < 8 → ¬ BitFit (!(bit x j)) (!(bit y j)) (!(bit z j)) →
          (relaxedPin x i && relaxedPin x j) = false ∧
          (relaxedPin y i && relaxedPin y j) = false ∧
          (relaxedPin z i && relaxedPin z j) = false :=
  suffixTriplesOf (P := HasPivot) pivotSound pivotSwap pivotTurn pivotFinite

end Petals

namespace Petals.Braid

structure Wire where
  left : Nat
  right : Nat
  q : Nat

structure Route where
  e : Nat
  f : Nat
  wires : List Wire

structure Lane where
  q : Nat
  i : Bool
  j : Bool
  left : Bool
  right : Bool

abbrev Nice := List Lane

def distance (r : Route) := total (fun w : Wire => 3*w.q) r.wires

def makeLane (x y : Nat) (w : Wire) : Lane :=
  ⟨w.q,!(bit x w.left),bit y w.right,relaxedPin x w.left,relaxedPin y w.right⟩

def lanes (r : Route) (x y : Nat) : Nice := r.wires.map (makeLane x y)

def allowed (q m h s : Nat) : Bool :=
  decide (m+q ≤ s+24) && decide (s+24 ≤ h+2*q)

def mass (M : Matrix) (v : Lane) (m h : Nat) :=
  collect (allowed v.q m h) (paths M (3*v.q) v.i v.j)

def seg (M : Matrix) (m h : Nat) : Nice → Nat
  | [] => 1
  | v::vs => mass M v m h * seg M m h vs

def regular (M : Matrix) (L : Nice) : Nat :=
  total (fun m => seg M m m L - seg M (m+1) m L) (below 50)

def tight (M : Matrix) (V : Nice) (m h : Nat) : Nat :=
  (seg M m h V - seg M (m+1) h V) - (seg M m (h-1) V - seg M (m+1) (h-1) V)

def add (M : Matrix) (U V : Nice) : Nat :=
  if V.length < 2 then 0 else
    total (fun m => total (fun h => if m < h then seg M h m U * tight M V m h else 0)
      (below 38)) (below 38)

def keep (f : Lane → Bool) : Nice → Nice
  | [] => []
  | v::vs => if f v then v :: keep f vs else keep f vs

def shared (v : Lane) : Bool := v.left && v.right

def bonus (M : Matrix) (f : Lane → Bool) (L : Nice) : Nat :=
  add M (keep (fun v => !(f v)) L) (keep f L)

def joint (M : Matrix) (L : Nice) : Nat :=
  regular M L + (bonus M Lane.left L + bonus M Lane.right L - bonus M shared L)

def combined (r : Route) (M : Matrix) (a b : Bool) : Nat :=
  total (fun x => total (fun y =>
    if (bit x r.e == a) && (bit y r.f == !b) then joint M (lanes r x y) else 0) H) H

def RoundedRoute (r : Route) (M N : Matrix) : Prop :=
  Scaled (scale^distance r) scale N (combined r M)

def capRoute : Route := ⟨6,0,
  [⟨0,1,11⟩,⟨1,2,11⟩,⟨2,3,11⟩,⟨3,4,11⟩,⟨4,6,10⟩,⟨5,5,11⟩,⟨7,7,11⟩]⟩

def leafRoute (q : Nat) : Route := ⟨0,6,
  [⟨1,0,q⟩,⟨2,1,q⟩,⟨3,2,q⟩,⟨4,3,q⟩,⟨5,5,q⟩,⟨6,7,q⟩,⟨7,4,q⟩]⟩

end Petals.Braid

namespace Petals.Braid
theorem spread {a b c : Bool} (h : ¬BitFit (!a) (!b) (!c)) : ¬Match3 a b c := by
  rintro ⟨rfl,rfl⟩
  exact h (constFit _)

end Petals.Braid

namespace Petals.Braid
def weighted (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x*f 0 + weighted (fun i => f (i+1)) xs
def measure (M : Matrix) : Nice → (List Nat → Bool) → Nat
  | [] => fun pred => if pred [] then 1 else 0
  | v :: vs => fun pred => weighted (fun i => measure M vs (fun z => pred (i::z)))
      (paths M (3*v.q) v.i v.j)

def Bounded (f : Lane → Bool) (m h : Nat) (v : Lane) (score : Nat) : Prop :=
  if f v then allowed v.q m h score = true else allowed v.q h m score = true

namespace Windows

abbrev Test := List Nat → Bool

def unitCost (b : Bool) : Nat := if b then 1 else 0

theorem shave (x k : Nat) : x+k-k = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, Nat.succ_sub_succ_eq_sub]
    exact ih

theorem interchange (a b c d : Nat) : a+b+(c+d) = a+c+(b+d) := by
  rw [Nat.add_assoc a b, ← Nat.add_assoc b, Nat.add_comm b c, Nat.add_assoc c,
      ← Nat.add_assoc a]

theorem weightedNull (a : List Nat) : weighted (fun _ => 0) a = 0 := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    change 0 + weighted (fun _ => 0) a = 0
    rw [ih]

theorem weightedEq {p q : Nat → Nat} (a : List Nat) (e : ∀ i, p i = q i) :
    weighted p a = weighted q a := by
  induction a generalizing p q with
  | nil => rfl
  | cons x a ih =>
    rw [weighted,weighted,e 0,ih (p:=fun i => p (i+1)) (q:=fun i => q (i+1)) (fun i => e (i+1))]

theorem weightedSum (a : List Nat) (p q : Nat → Nat) :
    weighted (fun i => p i + q i) a = weighted p a + weighted q a := by
  induction a generalizing p q with
  | nil => rfl
  | cons x a ih =>
    rw [weighted,weighted,weighted,Nat.mul_add,ih,interchange]

theorem weightedBlock (a : List Nat) (p : Nat → Bool) (x : Nat) :
    weighted (fun i => if p i then x else 0) a = collect p a * x := by
  induction a generalizing p with
  | nil => exact (Nat.zero_mul _).symm
  | cons y a ih =>
    rw [weighted, collect, dist,ih (fun i => p (i+1))]
    cases p 0 with
    | false => change 0 + _ = 0 * x + _; rw [Nat.zero_mul]
    | true => rfl

theorem emptyMeasure (M : Matrix) (L : Nice) : measure M L (fun _ => false) = 0 := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    change weighted (fun _ => measure M L (fun _ => false)) _ = 0
    rw [ih,weightedNull]

theorem sameMeasure (M : Matrix) (L : Nice) {p q : Test}
    (e : ∀ s, p s = q s) : measure M L p = measure M L q := by
  induction L generalizing p q with
  | nil => exact congrArg unitCost (e [])
  | cons v L ih =>
    rw [measure]
    exact weightedEq _ (fun i => ih (fun s => e (i::s)))

theorem balance (M : Matrix) (L : Nice) {p q r t : Test}
    (e : ∀ s, unitCost (p s) + unitCost (q s) = unitCost (r s) + unitCost (t s)) :
    measure M L p + measure M L q = measure M L r + measure M L t := by
  induction L generalizing p q r t with
  | nil => exact e []
  | cons v L ih =>
    rw [measure,← weightedSum,← weightedSum]
    exact weightedEq _ (fun i => ih (fun s => e (i::s)))

theorem disjointUnion (M : Matrix) (L : Nice) {p q : Test}
    (e : ∀ s, p s = true → q s = true → False) :
    measure M L (fun s => p s || q s) = measure M L p + measure M L q := by
  have a : ∀ s, unitCost (p s || q s) + unitCost false =
      unitCost (p s) + unitCost (q s) := by
    intro s
    cases hp : p s <;> cases hq : q s
    · rfl
    · rfl
    · rfl
    · exact False.elim (e s hp hq)
  have b := balance M L (p:=fun s => p s || q s) (q:=fun _ => false) (r:=p) (t:=q) a
  rw [emptyMeasure] at b
  exact b

theorem difference (M : Matrix) (L : Nice) {p q : Test}
    (e : ∀ s, q s = true → p s = true) :
    measure M L (fun s => p s && !(q s)) = measure M L p - measure M L q := by
  have a : ∀ s, unitCost (p s && !(q s)) + unitCost (q s) =
      unitCost (p s) + unitCost false := by
    intro s
    cases hp : p s <;> cases hq : q s
    · rfl
    · rw [e s hq] at hp; cases hp
    · rfl
    · rfl
  have b := balance M L (p:=fun s => p s && !(q s)) (q:=q) (r:=p) (t:=fun _ => false) a
  rw [emptyMeasure,Nat.add_zero] at b
  rw [← b,shave]

theorem unionMeasure (M : Matrix) (L : Nice) {p q r : Test}
    (e : ∀ s, r s = true ↔ p s = true ∧ q s = true) :
    measure M L (fun s => p s || q s) = measure M L p + measure M L q - measure M L r := by
  have a : ∀ s, unitCost (p s || q s) + unitCost (r s) =
      unitCost (p s) + unitCost (q s) := by
    intro s
    have d := e s
    cases hp : p s <;> cases hq : q s <;> cases hr : r s
    · rfl
    · rw [(d.mp hr).1] at hp; cases hp
    · rfl
    · rw [(d.mp hr).1] at hp; cases hp
    · rfl
    · rw [(d.mp hr).2] at hq; cases hq
    · rw [d.mpr ⟨hp,hq⟩] at hr; cases hr
    · rfl
  have b := balance M L (p:=fun s => p s || q s) (q:=r) (r:=p) (t:=q) a
  rw [← b,shave]

def sweep (p : Nat → Test) : Nat → Test
  | 0 => fun _ => false
  | k+1 => fun s => p k s || sweep p k s

theorem swept {p : Nat → Test} {n : Nat} {s : List Nat} (e : sweep p n s = true) :
    ∃ i, i < n ∧ p i s = true := by
  induction n with
  | zero => cases e
  | succ n ih =>
    rw [sweep] at e
    rcases disjunction.mp e with h|h
    · exact ⟨n,Nat.lt_succ_self n,h⟩
    · obtain ⟨i,u,v⟩ := ih h
      exact ⟨i,Nat.le.step u,v⟩

theorem sweepIn {p : Nat → Test} {n i : Nat} {s : List Nat}
    (u : i < n) (e : p i s = true) : sweep p n s = true := by
  induction n with
  | zero => cases u
  | succ n ih =>
    rw [sweep]
    apply disjunction.mpr
    cases Nat.lt_or_ge i n with
    | inl l => exact .inr (ih l)
    | inr l =>
      have d := Nat.le_antisymm (Nat.le_of_succ_le_succ u) l
      rw [← d]
      exact .inl e

theorem sweepMeasure (M : Matrix) (L : Nice) (p : Nat → Test) (n : Nat)
    (u : ∀ i j s, p i s = true → p j s = true → i = j) :
    measure M L (sweep p n) = total (fun i => measure M L (p i)) (below n) := by
  induction n with
  | zero => exact emptyMeasure M L
  | succ n ih =>
    have d : ∀ s, p n s = true → sweep p n s = true → False := by
      intro s e g
      obtain ⟨j,l,b⟩ := swept g
      exact Nat.not_lt_of_ge (Nat.le_of_eq (u n j s e b)) l
    rw [sweep,disjointUnion M L d,ih]
    rfl

end Windows
end Petals.Braid

namespace Petals.Braid.Windows

abbrev Tile := Lane → Nat → Bool
abbrev Side := Lane → Bool

def inside (p : Tile) : Nice → Test
  | [] => fun s => match s with
    | [] => true
    | _ :: _ => false
  | v::L => fun s => match s with
    | [] => false
    | i :: t => p v i && inside p L t

theorem boolIff {x y : Bool} (h : x = true ↔ y = true) : x = y := by
  cases x <;> cases y
  · rfl
  · cases h.mpr rfl
  · cases h.mp rfl
  · rfl

theorem andSwap (a b c d : Bool) : (a && b && (c && d)) = (a && c && (b && d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem insideAnd (p q : Tile) (L : Nice) (s : List Nat) :
    (inside p L s && inside q L s) = inside (fun v i => p v i && q v i) L s := by
  induction L generalizing s with
  | nil => cases s <;> rfl
  | cons v L ih =>
    cases s with
    | nil => rfl
    | cons i t =>
      change (p v i && inside p L t && (q v i && inside q L t)) =
        (p v i && q v i && inside (fun v i => p v i && q v i) L t)
      rw [andSwap,ih]

theorem insideEq {p q : Tile} (e : ∀ v i, p v i = q v i) (L : Nice) (s : List Nat) :
    inside p L s = inside q L s := by
  induction L generalizing s with
  | nil => rfl
  | cons v L ih =>
    cases s with
    | nil => rfl
    | cons i t =>
      change (p v i && inside p L t) = (q v i && inside q L t)
      rw [e,ih]

theorem insideImp {p q : Tile} (e : ∀ v i, p v i = true → q v i = true)
    {L : Nice} {s : List Nat} (h : inside p L s = true) : inside q L s = true := by
  induction L generalizing s with
  | nil => exact h
  | cons v L ih =>
    cases s with
    | nil => cases h
    | cons i t =>
      change (p v i && inside p L t) = true at h
      change (q v i && inside q L t) = true
      exact conjunction.mpr ⟨e v i (conjunction.mp h).1,ih (conjunction.mp h).2⟩

theorem insideAlign {p : Tile} {P : Lane → Nat → Prop} (e : ∀ v i, p v i = true → P v i)
    {L : Nice} {s : List Nat} (h : inside p L s = true) : Supply.Align P L s := by
  induction L generalizing s with
  | nil =>
    cases s with
    | nil => rfl
    | cons _ _ => cases h
  | cons v L ih =>
    cases s with
    | nil => cases h
    | cons i t =>
      change (p v i && inside p L t) = true at h
      exact ⟨e v i (conjunction.mp h).1,ih (conjunction.mp h).2⟩

theorem insideStep (M : Matrix) (v : Lane) (L : Nice) (p : Tile) :
    measure M (v::L) (inside p (v::L)) =
    collect (p v) (paths M (3*v.q) v.i v.j) * measure M L (inside p L) := by
  rw [← weightedBlock,measure]
  apply weightedEq
  intro i
  change measure M L (fun t => p v i && inside p L t) = _
  cases p v i with
  | false => exact emptyMeasure M L
  | true => rfl

def lowerAt (a : Nat) (v : Lane) (i : Nat) : Bool := decide (a+v.q ≤ i+24)
def upperAt (b : Nat) (v : Lane) (i : Nat) : Bool := decide (i+24 ≤ b+2*v.q)
def outsideAt (f : Side) (m h : Nat) (v : Lane) (i : Nat) : Bool :=
  f v || allowed v.q h m i

def flatBox (L : Nice) (a b : Nat) (s : List Nat) : Bool :=
  inside (lowerAt a) L s && inside (upperAt b) L s

def box (L : Nice) (f : Side) (m h a b : Nat) (s : List Nat) : Bool :=
  flatBox L a b s && inside (outsideAt f m h) L s

def splitAt (f : Side) (m h a b : Nat) (v : Lane) (i : Nat) : Bool :=
  if f v then allowed v.q a b i else allowed v.q h m i

theorem flatInside (L : Nice) (a b : Nat) (s : List Nat) :
    flatBox L a b s = inside (fun v => allowed v.q a b) L s :=
  insideAnd (lowerAt a) (upperAt b) L s

theorem lowerLift {a b : Nat} (u : a ≤ b) {L : Nice} {s : List Nat}
    (d : inside (lowerAt b) L s = true) : inside (lowerAt a) L s = true := by
  apply insideImp (p:=lowerAt b) _ d
  intro v i e
  exact decide_eq_true (Nat.le_trans (Nat.add_le_add_right u v.q) (of_decide_eq_true e))

theorem upperLift {a b : Nat} (u : a ≤ b) {L : Nice} {s : List Nat}
    (d : inside (upperAt a) L s = true) : inside (upperAt b) L s = true := by
  apply insideImp (p:=upperAt a) _ d
  intro v i e
  exact decide_eq_true (Nat.le_trans (of_decide_eq_true e) (Nat.add_le_add_right u (2*v.q)))

theorem splitCell {m h a b : Nat} (u : a ≤ h) (w : m ≤ b) (f : Side) (v : Lane) (i : Nat) :
    (allowed v.q a b i && outsideAt f m h v i) = splitAt f m h a b v i := by
  unfold outsideAt splitAt
  cases f v with
  | true => cases allowed v.q a b i <;> rfl
  | false =>
    change (allowed v.q a b i && allowed v.q h m i) = allowed v.q h m i
    apply boolIff
    refine ⟨fun e => (conjunction.mp e).2,fun e => conjunction.mpr ⟨?_,e⟩⟩
    unfold allowed at e ⊢
    obtain ⟨l,r⟩ := conjunction.mp e
    exact conjunction.mpr ⟨decide_eq_true (Nat.le_trans (Nat.add_le_add_right u v.q)
        (of_decide_eq_true l)),
      decide_eq_true (Nat.le_trans (of_decide_eq_true r) (Nat.add_le_add_right w (2*v.q)))⟩

theorem boxInside {m h a b : Nat} (u : a ≤ h) (w : m ≤ b) (L : Nice) (f : Side) (s : List Nat) :
    box L f m h a b s = inside (splitAt f m h a b) L s := by
  rw [box,flatInside,insideAnd]
  exact insideEq (splitCell u w f) L s

theorem flatMeasure (M : Matrix) (L : Nice) (a b : Nat) :
    measure M L (flatBox L a b) = seg M a b L := by
  rw [sameMeasure M L (flatInside L a b)]
  induction L with
  | nil => rfl
  | cons v L ih => rw [insideStep,ih]; rfl

theorem splitCollect (M : Matrix) (f : Side) (m h a b : Nat) (v : Lane) :
    collect (splitAt f m h a b v) (paths M (3*v.q) v.i v.j) =
    if f v then mass M v a b else mass M v h m := by
  unfold splitAt
  cases f v <;> rfl

theorem boxMeasure (M : Matrix) (L : Nice) (f : Side) {m h a b : Nat} (u : a ≤ h) (w : m ≤ b) :
    measure M L (box L f m h a b) =
    seg M h m (keep (fun v => !(f v)) L) * seg M a b (keep f L) := by
  rw [sameMeasure M L (boxInside u w L f)]
  induction L with
  | nil => rfl
  | cons v L ih =>
    rw [insideStep,ih,splitCollect,keep,keep]
    cases f v with
    | true => exact twist _ _ _
    | false => exact (assoc _ _ _).symm

theorem flatBound {m : Nat} {L : Nice} {s : List Nat} (e : flatBox L m m s = true) :
    Supply.Align (Bounded Lane.left m m) L s := by
  rw [flatInside] at e
  refine insideAlign (p:=fun v => allowed v.q m m) ?_ e
  intro v i h
  unfold Bounded
  cases v.left <;> exact h

theorem boxBound {m h : Nat} (u : m ≤ h) {f : Side} {L : Nice} {s : List Nat}
    (e : box L f m h m h s = true) : Supply.Align (Bounded f m h) L s := by
  rw [boxInside u u] at e
  refine insideAlign (p:=splitAt f m h m h) ?_ e
  intro v i g
  unfold Bounded
  unfold splitAt at g
  revert g
  cases f v <;> intro good <;> exact good

end Petals.Braid.Windows

namespace Petals.Braid.Windows

def leastAt (L : Nice) (a : Nat) (s : List Nat) : Bool :=
  inside (lowerAt a) L s && !(inside (lowerAt (a+1)) L s)

def mostAt (L : Nice) (b : Nat) (s : List Nat) : Bool :=
  inside (upperAt b) L s && !(inside (upperAt (b-1)) L s)

def normalAt (L : Nice) (m : Nat) (s : List Nat) : Bool :=
  leastAt L m s && inside (upperAt m) L s

def edgeAt (L : Nice) (f : Side) (m h b : Nat) (s : List Nat) : Bool :=
  leastAt L m s && inside (upperAt b) L s && inside (outsideAt f m h) L s

def cornerAt (L : Nice) (f : Side) (m h : Nat) (s : List Nat) : Bool :=
  leastAt L m s && mostAt L h s && inside (outsideAt f m h) L s

theorem shavePair (x y k : Nat) : x+k-(y+k) = x-y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ,Nat.add_succ,Nat.succ_sub_succ_eq_sub]
    exact ih

theorem timesDiff (k x y : Nat) : k*x-k*y = k*(x-y) := by
  induction y generalizing x with
  | zero => rfl
  | succ y ih =>
    cases x with
    | zero =>
      have z (n : Nat) : 0-n = 0 := by
        induction n with
        | zero => rfl
        | succ n st => rw [Nat.sub_succ,st]; rfl
      rw [z,Nat.mul_zero,z]
    | succ x => rw [Nat.mul_succ,Nat.mul_succ,shavePair,Nat.succ_sub_succ_eq_sub,ih]

theorem prevBound {m h : Nat} (u : m < h) : m ≤ h-1 := by
  cases h with
  | zero => cases u
  | succ h => exact Nat.le_of_succ_le_succ u

theorem prevLe (h : Nat) : h-1 ≤ h := by
  cases h with
  | zero => exact Nat.le_refl _
  | succ h => exact Nat.le_succ h

theorem noHit {a : Bool} (u : (!a) = true) (e : a = true) : False := by
  rw [e] at u
  cases u

theorem leastLe {L : Nice} {s : List Nat} {a b : Nat}
    (l : leastAt L a s = true) (r : inside (lowerAt b) L s = true) : b ≤ a := by
  unfold leastAt at l
  exact Nat.le_of_not_lt (fun u => noHit (conjunction.mp l).2 (lowerLift u r))

theorem leastEq {L : Nice} {s : List Nat} {a b : Nat}
    (l : leastAt L a s = true) (r : leastAt L b s = true) : a = b :=
  Nat.le_antisymm (leastLe r (conjunction.mp l).1) (leastLe l (conjunction.mp r).1)

theorem mostLe {L : Nice} {s : List Nat} {a b : Nat}
    (l : mostAt L a s = true) (r : inside (upperAt b) L s = true) : a ≤ b := by
  unfold mostAt at l
  exact Nat.le_of_not_lt (fun u => noHit (conjunction.mp l).2 (upperLift (prevBound u) r))

theorem mostEq {L : Nice} {s : List Nat} {a b : Nat}
    (l : mostAt L a s = true) (r : mostAt L b s = true) : a = b :=
  Nat.le_antisymm (mostLe l (conjunction.mp r).1) (mostLe r (conjunction.mp l).1)

theorem lowCut (a b c : Bool) : (a && !b && c) = (a && c && !(b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem lowCutTwo (a b c d : Bool) :
    (a && !b && c && d) = (a && c && d && !(b && c && d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem highCut (a b c d : Bool) :
    (a && (b && !c) && d) = (a && b && d && !(a && c && d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem normalMeasure (M : Matrix) (L : Nice) (m : Nat) :
    measure M L (normalAt L m) = seg M m m L - seg M (m+1) m L := by
  have e : ∀ s, flatBox L (m+1) m s = true → flatBox L m m s = true := by
    intro s w
    unfold flatBox at *
    exact conjunction.mpr ⟨lowerLift (Nat.le_succ m) (conjunction.mp w).1,(conjunction.mp w).2⟩
  rw [← flatMeasure,← flatMeasure M L (m+1),← difference M L e]
  exact sameMeasure M L (fun _ => lowCut _ _ _)

theorem edgeMeasure (M : Matrix) (L : Nice) (f : Side) {m h b : Nat} (u : m < h) (w : m ≤ b) :
    measure M L (edgeAt L f m h b) =
    seg M h m (keep (fun v => !(f v)) L) *
    (seg M m b (keep f L) - seg M (m+1) b (keep f L)) := by
  have e : ∀ s, box L f m h (m+1) b s = true → box L f m h m b s = true := by
    intro s k
    unfold box flatBox at *
    obtain ⟨a,r⟩ := conjunction.mp k
    exact conjunction.mpr ⟨conjunction.mpr ⟨lowerLift (Nat.le_succ m) (conjunction.mp a).1,
      (conjunction.mp a).2⟩,r⟩
  rw [← timesDiff,← boxMeasure M L f (Nat.le_of_lt u) w,← boxMeasure M L f u w,
      ← difference M L e]
  exact sameMeasure M L (fun _ => lowCutTwo _ _ _ _)

theorem cornerMeasure (M : Matrix) (L : Nice) (f : Side) {m h : Nat} (u : m < h) :
    measure M L (cornerAt L f m h) =
    seg M h m (keep (fun v => !(f v)) L) * tight M (keep f L) m h := by
  have e : ∀ s, edgeAt L f m h (h-1) s = true → edgeAt L f m h h s = true := by
    intro s k
    unfold edgeAt at *
    obtain ⟨a,r⟩ := conjunction.mp k
    exact conjunction.mpr ⟨conjunction.mpr ⟨(conjunction.mp a).1,
      upperLift (prevLe h) (conjunction.mp a).2⟩,r⟩
  rw [tight,← timesDiff,← edgeMeasure M L f u (Nat.le_of_lt u),
      ← edgeMeasure M L f u (prevBound u),← difference M L e]
  exact sameMeasure M L (fun _ => highCut _ _ _ _)

end Petals.Braid.Windows

namespace Petals.Braid.Windows

theorem singleLane {m h : Nat} (u : m < h) (v : Lane) (i : Nat) :
    lowerAt (m+1) v i = true ∨ upperAt (h-1) v i = true := by
  cases Nat.lt_or_ge (i+24) (m+1+v.q) with
  | inr e => exact .inl (decide_eq_true e)
  | inl e =>
    rw [Nat.succ_add] at e
    have d : v.q ≤ 2*v.q := by
      rw [Nat.two_mul]
      exact Nat.le_add_right v.q v.q
    exact .inr (decide_eq_true (Nat.le_trans (Nat.le_of_succ_le_succ e)
      (Nat.add_le_add (prevBound u) d)))

theorem safeLane {m h : Nat} (u : m < h) {v : Lane} {i : Nat}
    (e : allowed v.q h m i = true) :
    lowerAt (m+1) v i = true ∧ upperAt (h-1) v i = true := by
  unfold allowed at e
  obtain ⟨l,r⟩ := conjunction.mp e
  exact ⟨decide_eq_true (Nat.le_trans (Nat.add_le_add_right u v.q) (of_decide_eq_true l)),
    decide_eq_true (Nat.le_trans (of_decide_eq_true r)
      (Nat.add_le_add_right (prevBound u) (2*v.q)))⟩

theorem fewLanes {m h : Nat} (u : m < h) {L : Nice} {f : Side} {s : List Nat}
    (g : inside (outsideAt f m h) L s = true) :
    ((keep f L).length = 0 →
      inside (lowerAt (m+1)) L s = true ∧ inside (upperAt (h-1)) L s = true) ∧
    ((keep f L).length < 2 →
      inside (lowerAt (m+1)) L s = true ∨ inside (upperAt (h-1)) L s = true) := by
  induction L generalizing s with
  | nil =>
    cases s with
    | nil => exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ => .inl rfl⟩
    | cons _ _ => cases g
  | cons v L ih =>
    cases s with
    | nil => cases g
    | cons i t =>
      change (outsideAt f m h v i && inside (outsideAt f m h) L t) = true at g
      obtain ⟨e,w⟩ := conjunction.mp g
      obtain ⟨z,o⟩ := ih w
      rw [keep]
      cases y : f v with
      | false =>
        unfold outsideAt at e
        rw [y] at e
        obtain ⟨l,r⟩ := safeLane u (v:=v) (i:=i) e
        constructor
        · intro k
          exact ⟨conjunction.mpr ⟨l,(z k).1⟩,conjunction.mpr ⟨r,(z k).2⟩⟩
        · intro k
          rcases o k with a|a
          · exact .inl (conjunction.mpr ⟨l,a⟩)
          · exact .inr (conjunction.mpr ⟨r,a⟩)
      | true =>
        constructor
        · intro k
          change (keep f L).length.succ = 0 at k
          cases k
        · intro k
          change (keep f L).length.succ.succ ≤ 2 at k
          have a := z (Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ k)))
          rcases singleLane u v i with b|b
          · exact .inl (conjunction.mpr ⟨b,a.1⟩)
          · exact .inr (conjunction.mpr ⟨b,a.2⟩)

def award (L : Nice) (f : Side) (m h : Nat) (s : List Nat) : Bool :=
  if m < h then cornerAt L f m h s else false

def extra (L : Nice) (f : Side) := sweep (fun m => sweep (award L f m) 38) 38

def basic (L : Nice) := sweep (normalAt L) 50

theorem awardFacts {m h : Nat} {L : Nice} {f : Side} {s : List Nat}
    (g : award L f m h s = true) : m < h ∧ leastAt L m s = true ∧ mostAt L h s = true ∧
    inside (outsideAt f m h) L s = true := by
  unfold award at g
  cases Nat.lt_or_ge m h with
  | inl u =>
    rw [ite_eq_left u] at g
    unfold cornerAt at g
    obtain ⟨a,b⟩ := conjunction.mp g
    exact ⟨u,(conjunction.mp a).1,(conjunction.mp a).2,b⟩
  | inr u =>
    rw [ite_eq_right (Nat.not_lt_of_ge u)] at g
    cases g

theorem extraFacts {L : Nice} {f : Side} {s : List Nat} (e : extra L f s = true) :
    ∃ m h, m < 38 ∧ h < 38 ∧ m < h ∧ leastAt L m s = true ∧ mostAt L h s = true ∧
    inside (outsideAt f m h) L s = true := by
  obtain ⟨m,l,r⟩ := swept e
  obtain ⟨h,u,w⟩ := swept r
  exact ⟨m,h,l,u,awardFacts w⟩

theorem admitExtra {L : Nice} {f : Side} {s : List Nat} {m h : Nat}
    (l : m < 38) (r : h < 38) (u : m < h) (a : leastAt L m s = true) (b : mostAt L h s = true)
    (g : inside (outsideAt f m h) L s = true) : extra L f s = true := by
  unfold extra
  refine sweepIn l (sweepIn r ?_)
  rw [award,ite_eq_left u,cornerAt]
  exact conjunction.mpr ⟨conjunction.mpr ⟨a,b⟩,g⟩

theorem fewEmpty {L : Nice} {f : Side} (k : (keep f L).length < 2) (s : List Nat) :
    extra L f s = false := by
  cases e : extra L f s with
  | false => rfl
  | true =>
    obtain ⟨m,h,_,_,u,a,b,g⟩ := extraFacts e
    rcases (fewLanes u g).2 k with p|p
    · exact False.elim (noHit (conjunction.mp a).2 p)
    · exact False.elim (noHit (conjunction.mp b).2 p)

theorem basicMeasure (M : Matrix) (L : Nice) : measure M L (basic L) = regular M L := by
  unfold basic regular
  have u : ∀ i j s, normalAt L i s = true → normalAt L j s = true → i = j :=
    fun _ _ _ a b => leastEq (conjunction.mp a).1 (conjunction.mp b).1
  rw [sweepMeasure M L _ _ u]
  exact totalCongr _ (fun i _ => normalMeasure M L i)

theorem awardMeasure (M : Matrix) (L : Nice) (f : Side) (m h : Nat) :
    measure M L (award L f m h) =
    if m < h then seg M h m (keep (fun v => !(f v)) L) * tight M (keep f L) m h else 0 := by
  unfold award
  cases Nat.lt_or_ge m h with
  | inl u =>
    rw [ite_eq_left u]
    exact (sameMeasure M L (q:=cornerAt L f m h) (fun _ => ite_eq_left u)).trans
      (cornerMeasure M L f u)
  | inr u =>
    have g := Nat.not_lt_of_ge u
    rw [ite_eq_right g]
    exact (sameMeasure M L (q:=fun _ => false) (fun _ => ite_eq_right g)).trans (emptyMeasure M L)

theorem extraMeasure (M : Matrix) (L : Nice) (f : Side) :
    measure M L (extra L f) = bonus M f L := by
  unfold bonus add
  cases Nat.lt_or_ge (keep f L).length 2 with
  | inl k =>
    rw [ite_eq_left k,sameMeasure M L (fewEmpty k),emptyMeasure]
  | inr k =>
    rw [ite_eq_right (Nat.not_lt_of_ge k)]
    have u : ∀ i j s, sweep (award L f i) 38 s = true →
        sweep (award L f j) 38 s = true → i = j := by
      intro i j s a b
      obtain ⟨_,_,p⟩ := swept a
      obtain ⟨_,_,q⟩ := swept b
      exact leastEq (awardFacts p).2.1 (awardFacts q).2.1
    unfold extra
    rw [sweepMeasure M L _ _ u]
    apply totalCongr
    intro m _
    have w : ∀ i j s, award L f m i s = true → award L f m j s = true → i = j :=
      fun _ _ _ a b => mostEq (awardFacts a).2.2.1 (awardFacts b).2.2.1
    rw [sweepMeasure M L _ _ w]
    exact totalCongr _ (fun h _ => awardMeasure M L f m h)

end Petals.Braid.Windows

namespace Petals.Braid
namespace Windows

theorem sharedOutside (L : Nice) (s : List Nat) (m h : Nat) :
    (inside (outsideAt Lane.left m h) L s && inside (outsideAt Lane.right m h) L s) =
      inside (outsideAt shared m h) L s := by
  rw [insideAnd]
  apply insideEq
  intro v i
  unfold outsideAt shared
  cases v.left <;> cases v.right <;> cases allowed v.q h m i <;> rfl

theorem sharedExtra (L : Nice) (s : List Nat) :
    extra L shared s = true ↔ extra L Lane.left s = true ∧ extra L Lane.right s = true := by
  constructor
  · intro p
    obtain ⟨m,h,l,r,u,a,b,g⟩ := extraFacts p
    rw [← sharedOutside] at g
    exact ⟨admitExtra l r u a b (conjunction.mp g).1,admitExtra l r u a b (conjunction.mp g).2⟩
  · rintro ⟨p,q⟩
    obtain ⟨m,h,l,r,u,a,b,g⟩ := extraFacts p
    obtain ⟨n,k,_,_,_,x,y,w⟩ := extraFacts q
    rw [leastEq x a,mostEq y b] at w
    apply admitExtra l r u a b
    rw [← sharedOutside]
    exact conjunction.mpr ⟨g,w⟩

theorem separated {L : Nice} {s : List Nat} {f : Side}
    (p : basic L s = true) (q : extra L f s = true) : False := by
  obtain ⟨n,_,e⟩ := swept p
  obtain ⟨m,h,_,_,u,a,b,_⟩ := extraFacts q
  unfold normalAt at e
  rw [leastEq a (conjunction.mp e).1] at u
  exact Nat.not_lt_of_ge (mostLe b (conjunction.mp e).2) u

theorem basicBound {L : Nice} {s : List Nat} (p : basic L s = true) :
    ∃ m, Supply.Align (Bounded Lane.left m m) L s := by
  obtain ⟨m,_,e⟩ := swept p
  unfold normalAt at e
  obtain ⟨a,b⟩ := conjunction.mp e
  exact ⟨m,flatBound (conjunction.mpr ⟨(conjunction.mp a).1,b⟩)⟩

theorem extraBound {L : Nice} {s : List Nat} {f : Side} (p : extra L f s = true) :
    ∃ m h, m ≤ h ∧ Supply.Align (Bounded f m h) L s := by
  obtain ⟨m,h,_,_,u,a,b,g⟩ := extraFacts p
  have w := Nat.le_of_lt u
  refine ⟨m,h,w,boxBound w ?_⟩
  unfold box flatBox
  exact conjunction.mpr ⟨conjunction.mpr ⟨(conjunction.mp a).1,(conjunction.mp b).1⟩,g⟩

end Windows
open Windows

def legal (L : Nice) (scores : List Nat) : Bool :=
  basic L scores || (extra L Lane.left scores || extra L Lane.right scores)

theorem legalPrice (M : Matrix) (L : Nice) : measure M L (legal L) = joint M L := by
  have d : ∀ s, basic L s = true →
      (extra L Lane.left s || extra L Lane.right s) = true → False := by
    intro s p q
    rcases disjunction.mp q with r|r
    · exact separated p r
    · exact separated p r
  unfold legal joint
  rw [disjointUnion M L d,unionMeasure M L (sharedExtra L),basicMeasure,
      extraMeasure,extraMeasure,extraMeasure]

theorem priceJoint (M : Matrix) (L : Nice) : joint M L ≤ measure M L (legal L) :=
  Nat.le_of_eq (legalPrice M L).symm

theorem legalBounds {L : Nice} {s : List Nat} (h : legal L s = true) :
    ∃ (m k : Nat) (f : Lane → Bool), (f = Lane.left ∨ f = Lane.right) ∧ m ≤ k ∧
      Petals.Supply.Align (Bounded f m k) L s := by
  unfold legal at h
  rcases disjunction.mp h with e|e
  · obtain ⟨m,g⟩ := basicBound e
    exact ⟨m,m,Lane.left,.inl rfl,Nat.le_refl _,g⟩
  · rcases disjunction.mp e with b|b
    · obtain ⟨m,k,u,g⟩ := extraBound b
      exact ⟨m,k,Lane.left,.inl rfl,u,g⟩
    · obtain ⟨m,k,u,g⟩ := extraBound b
      exact ⟨m,k,Lane.right,.inr rfl,u,g⟩

end Petals.Braid

namespace Petals.Braid
variable {α : Type}

def pick (E : List (Edge α)) (v : Lane) : List (Strand α) :=
  (trail E (3*v.q) v.i).filter (fun p => finish v.i p == v.j)

def gatherPaths (E : List (Edge α)) : Nice → List (Load α)
  | [] => [[]]
  | v :: vs => cross (pick E v) (gatherPaths E vs)

def marks : Nice → Load α → List Nat
  | [] => fun _ => []
  | v :: vs => fun p => match p with
    | [] => []
    | u :: us => score v.i u :: marks vs us

def weightSpan (L : Nice) := total (fun v => 3*v.q) L

theorem pickMem {E : List (Edge α)} {p : Strand α} {v : Lane} (h : p ∈ pick E v) :
    p ∈ trail E (3*v.q) v.i ∧ finish v.i p = v.j :=
  ⟨(selected h).1,boolEq (selected h).2⟩

theorem gatherUnique {E : List (Edge α)} (n : E.Nodup) (L : Nice) : (gatherPaths E L).Nodup := by
  induction L with
  | nil => exact .cons (fun _ z => nomatch z) .nil
  | cons a t ih => exact crossUnique (filterUnique (trailUnique n _ _) _) ih

theorem gatherExtent {E : List (Edge α)} {cost : α → Nat} {n : Nat}
    (len : ∀ e ∈ E, e.payload.length = n)
    (ok : ∀ e ∈ E, total cost e.payload = 0)
    {r : Route} {x y : Nat} {p : Load α} (g : p ∈ gatherPaths E (lanes r x y)) :
    (cargo p).length = n*distance r ∧ total cost (cargo p) = 0 := by
  cases r with
  | mk e f wires =>
    change p ∈ gatherPaths E (wires.map (makeLane x y)) at g
    change (cargo p).length = n*total (fun w : Wire => 3*w.q) wires ∧ _
    induction wires generalizing p with
    | nil =>
      change p ∈ [[]] at g
      cases g with
      | head => exact ⟨rfl,rfl⟩
      | tail _ h => cases h
    | cons w t ih =>
      rw [List.map,gatherPaths] at g
      obtain ⟨s,hs,q,hq,rfl⟩ := crossMem g
      have u := extent len ok (pickMem hs).1
      have v := ih hq
      rw [cargo,appendLength,totalAppend,u.1,u.2,v.1,v.2,Nat.zero_mul,total,Nat.mul_add]
      exact ⟨rfl,rfl⟩

structure Plan where
  x : Nat
  y : Nat
  lo : Nat
  hi : Nat
  side : Lane → Bool

def Plan.Valid (a : Plan) : Prop :=
  a.x ∈ H ∧ a.y ∈ H ∧ (a.side = Lane.left ∨ a.side = Lane.right) ∧ a.lo ≤ a.hi

def Plan.scope (a : Plan) (w : Wire) (s : Nat) :=
  Bounded a.side a.lo a.hi (makeLane a.x a.y w) s

def Plan.carries (a : Plan) (E : List (Edge α)) (ws : List Wire) (p : Load α) : Prop :=
  p ∈ gatherPaths E (ws.map (makeLane a.x a.y)) ∧
  Supply.Align (Bounded a.side a.lo a.hi) (ws.map (makeLane a.x a.y))
    (marks (ws.map (makeLane a.x a.y)) p)

theorem carriesNext {a : Plan} {E : List (Edge α)} {w : Wire} {ws : List Wire} {p : Load α}
    (h : a.carries E (w::ws) p) :
    ∃ s t, p = s::t ∧ s ∈ trail E (3*w.q) (!(bit a.x w.left)) ∧
      finish (!(bit a.x w.left)) s = bit a.y w.right ∧
      a.scope w (score (!(bit a.x w.left)) s) ∧ a.carries E ws t := by
  have g := h.1
  rw [List.map,gatherPaths] at g
  obtain ⟨s,hs,t,ht,rfl⟩ := crossMem g
  have v := pickMem hs
  have r := h.2
  rw [List.map,marks,Supply.Align] at r
  exact ⟨s,t,rfl,v.1,v.2,r.1,ht,r.2⟩

def LeftAt (a b c : Plan) (w : Wire) :=
  BitFit (bit a.x w.left) (bit b.x w.left) (bit c.x w.left)

def RightAt (a b c : Plan) (w : Wire) :=
  BitFit (bit a.y w.right) (bit b.y w.right) (bit c.y w.right)

def SingleLeft (a b c : Plan) (w : Wire) :=
  ¬BitFit (!(bit a.x w.left)) (!(bit b.x w.left)) (!(bit c.x w.left))

def SingleRight (a b c : Plan) (w : Wire) :=
  ¬BitFit (!(bit a.y w.right)) (!(bit b.y w.right)) (!(bit c.y w.right))

def Priced (a b c : Plan) (w : Wire) (n : Nat) : Prop :=
  ∃ x y z, a.scope w x ∧ b.scope w y ∧ c.scope w z ∧ x+y+z = n

def Fixed (a b c : Plan) (w : Wire) : Prop :=
  (¬LeftAt a b c w → SingleRight a b c w ∧ Priced a b c w (3*w.q+1)) ∧
  (¬RightAt a b c w → SingleLeft a b c w ∧ Priced a b c w ((3*w.q+1)+(3*w.q+1)))

theorem fixedStep {a b c : Plan} {w : Wire} {p q r : Strand α}
    (pa : finish (!(bit a.x w.left)) p = bit a.y w.right)
    (pb : finish (!(bit b.x w.left)) q = bit b.y w.right)
    (pc : finish (!(bit c.x w.left)) r = bit c.y w.right)
    (s : a.scope w (score (!(bit a.x w.left)) p))
    (u : b.scope w (score (!(bit b.x w.left)) q))
    (v : c.scope w (score (!(bit c.x w.left)) r))
    (tr : Trace (!(bit a.x w.left)) (!(bit b.x w.left)) (!(bit c.x w.left)) p q r (3*w.q+1)) :
    Fixed a b c w ∧ (Match3 a.x b.x c.x → Match3 a.y b.y c.y → Match3 p q r) := by
  rw [Trace,Bool.not_not,Bool.not_not,Bool.not_not,pa,pb,pc] at tr
  refine ⟨⟨fun h => ⟨(tr.1 h).1,_,_,_,s,u,v,(tr.1 h).2⟩,
            fun h => ⟨(tr.2.1 h).1,_,_,_,s,u,v,(tr.2.1 h).2⟩⟩,?_⟩
  intro l g
  apply (tr.2.2 _ _).2.2
  · rw [l.1,l.2]; exact constFit _
  · rw [g.1,g.2]; exact constFit _

theorem evidence {R : Rel3 α} {E : List (Edge α)} {m : Nat} {a b c : Plan}
    {ws : List Wire} {p q r : Load α}
    (reg : Regular R m E) (u : a.carries E ws p) (v : b.carries E ws q) (z : c.carries E ws r)
    (vis : Together R (cargo p) (cargo q) (cargo r)) :
    (∀ w ∈ ws, Fixed a b c w) ∧
      (Match3 a.x b.x c.x → Match3 a.y b.y c.y → Match3 p q r) := by
  have nul : ∀ e ∈ E, total (fun _ => 0) e.payload = 0 := fun _ _ => totalZero _
  induction ws generalizing p q r with
  | nil =>
    have e : ∀ x : Load α, x ∈ [[]] → x = [] := by
      intro x hx
      cases hx with
      | head => rfl
      | tail _ g => cases g
    exact ⟨(fun _ h => nomatch h),fun _ _ =>
      ⟨(e p u.1).trans (e q v.1).symm,(e q v.1).trans (e r z.1).symm⟩⟩
  | cons w ws ih =>
    obtain ⟨i,p,rfl,ip,pa,sa,ha⟩ := carriesNext u
    obtain ⟨j,q,rfl,jp,pb,sb,hb⟩ := carriesNext v
    obtain ⟨k,r,rfl,kp,pc,sc,hc⟩ := carriesNext z
    have l := (extent reg.2.1 nul ip).1
    have h := (extent reg.2.1 nul jp).1
    have g := (extent reg.2.1 nul kp).1
    have split := unpack (l.trans h.symm) (h.trans g.symm)
      (a:=cargo p) (b:=cargo q) (c:=cargo r) vis
    have top := fixedStep pa pb pc sa sb sc (weave reg ip jp kp split.1)
    have rest := ih ha hb hc split.2
    refine ⟨?_,fun x y => tie (top.2 x y) (rest.2 x y)⟩
    intro w' mem
    cases mem with
    | head => exact top.1
    | tail _ h => exact rest.1 _ h

end Petals.Braid

namespace Petals.Braid

theorem strip {a b k : Nat} (h : a+k ≤ b+k) : a ≤ b := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (Nat.le_of_succ_le_succ h)

theorem endpoints {s q m k : Nat} (h : allowed q m k s = true) :
    m+q ≤ s+24 ∧ s+24 ≤ k+2*q :=
  ⟨of_decide_eq_true (conjunction.mp h).1,of_decide_eq_true (conjunction.mp h).2⟩

theorem orderedScores {s t m h p q : Nat} (l : m+p ≤ s+24) (r : t+24 ≤ h+2*q)
    (le : h ≤ m) : t+p ≤ s+2*q := by
  apply strip (k:=24)
  rw [Nat.add_right_comm t,Nat.add_right_comm s]
  calc
    _ ≤ h+2*q+p := Nat.add_le_add_right r _
    _ = h+p+2*q := Nat.add_right_comm _ _ _
    _ ≤ s+24+2*q := Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add_right le _) l) _

theorem pinIneq {m h s t : Nat} {f : Lane → Bool} {v u : Lane}
    (l : Bounded f m h v s) (r : Bounded f m h u t)
    (le : m ≤ h) (mask : (f v && f u) = false) : t+v.q ≤ s+2*u.q := by
  rw [Bounded] at l r
  split at l <;> split at r
  · rename_i e g
    rw [e,g] at mask
    cases mask
  · exact orderedScores (endpoints l).1 (endpoints r).2 (Nat.le_refl _)
  · exact orderedScores (endpoints l).1 (endpoints r).2 (Nat.le_refl _)
  · exact orderedScores (endpoints l).1 (endpoints r).2 le

theorem pairIneq {a : Plan} {i j : Wire} {s t : Nat} (v : a.Valid)
    (l : a.scope i s) (r : a.scope j t)
    (x : (relaxedPin a.x i.left && relaxedPin a.x j.left) = false)
    (y : (relaxedPin a.y j.right && relaxedPin a.y i.right) = false) :
    t+i.q ≤ s+2*j.q := by
  apply pinIneq l r v.2.2.2
  rcases v.2.2.1 with h|h
  · rw [h]; exact x
  · rw [h]
    exact (Bool.and_comm _ _).trans y

theorem three (a : Nat) : a+a+a = 3*a := by
  rw [Nat.mul_comm,Nat.mul_succ,Nat.mul_succ,Nat.mul_one]

theorem tooFar {a b c d e f p q : Nat} (left : a+b+c = 3*p+1)
    (right : d+e+f = (3*q+1)+(3*q+1))
    (l : d+p ≤ a+2*q) (m : e+p ≤ b+2*q) (r : f+p ≤ c+2*q) : False := by
  have g := Nat.add_le_add (Nat.add_le_add l m) r
  rw [tri,tri a,left,right,three p,three (2*q),← assoc 3 2 q,
      Nat.mul_comm 3 2,assoc 2 3 q,Nat.mul_comm 2,Nat.mul_succ,Nat.mul_one] at g
  rw [Nat.succ_add,Nat.add_succ,Nat.succ_add,Nat.succ_add,Nat.succ_add] at g
  rw [Nat.add_comm (3*q+3*q) (3*p)] at g
  exact Nat.not_succ_le_self _ g

def Complete (r : Route) : Prop :=
  (∀ w ∈ r.wires, w.left < 8 ∧ w.right < 8) ∧
  (∀ i < 8, i = r.e ∨ ∃ w ∈ r.wires, w.left = i) ∧
  (∀ i < 8, i = r.f ∨ ∃ w ∈ r.wires, w.right = i)

theorem restoreTips {a b c : Plan} {r : Route} (full : Complete r)
    (pa : a.Valid) (pb : b.Valid) (pc : c.Valid)
    (x : BitFit (bit a.x r.e) (bit b.x r.e) (bit c.x r.e))
    (y : BitFit (bit a.y r.f) (bit b.y r.f) (bit c.y r.f))
    (seen : ∀ w ∈ r.wires, Fixed a b c w) : Match3 a.x b.x c.x ∧ Match3 a.y b.y c.y := by
  have f := sharedPin _ pa.1 _ pb.1 _ pc.1
  have g := sharedPin _ pa.2.1 _ pb.2.1 _ pc.2.1
  rcases f with doneX | ⟨u,hu,nu,pu⟩
  · rcases g with doneY | ⟨v,hv,nv,_⟩
    · exact ⟨doneX,doneY⟩
    · rcases full.2.2 v hv with e | ⟨w,hw,eq⟩
      · exact False.elim (nv (e.symm ▸ y))
      · subst v
        exact False.elim (spread ((seen w hw).2 nv).1
          (matchMap (fun x => bit x w.left) doneX))
  · rcases full.2.1 u hu with e | ⟨i,hi,eq⟩
    · exact False.elim (nu (e.symm ▸ x))
    · subst u
      obtain ⟨sr,pr⟩ := (seen _ hi).1 nu
      rcases g with doneY | ⟨v,hv,nv,pv⟩
      · exact False.elim (spread sr (matchMap (fun y => bit y i.right) doneY))
      · rcases full.2.2 v hv with e | ⟨j,hj,ej⟩
        · exact False.elim (nv (e.symm ▸ y))
        · subst v
          obtain ⟨sl,pl⟩ := (seen _ hj).2 nv
          have low := pu j.left (full.1 _ hj).1 sl
          have high := pv i.right (full.1 _ hi).2 sr
          obtain ⟨_,_,_,la,lb,lc,l⟩ := pr
          obtain ⟨_,_,_,ra,rb,rc,t⟩ := pl
          exact False.elim (tooFar l t (pairIneq pa la ra low.1 high.1)
            (pairIneq pb lb rb low.2.1 high.2.1) (pairIneq pc lc rc low.2.2 high.2.2))

end Petals.Braid

namespace Petals.Braid
variable {α : Type}

abbrev Accept := Nice → List Nat → Bool

def Safe (choose : Accept) : Prop :=
  ∀ {L : Nice} {s : List Nat}, choose L s = true →
    ∃ (m k : Nat) (f : Lane → Bool), (f = Lane.left ∨ f = Lane.right) ∧ m ≤ k ∧
      Supply.Align (Bounded f m k) L s

structure Journey (α : Type) where
  x : Nat
  y : Nat
  bundle : Load α

def itinerary (E : List (Edge α)) (choose : Accept) (r : Route) : List (Journey α) :=
  H.flatMap fun x => H.flatMap fun y =>
    ((gatherPaths E (lanes r x y)).filter (fun p =>
      choose (lanes r x y) (marks (lanes r x y) p))).map (Journey.mk x y)

def packRoute (r : Route) (j : Journey α) : Edge α :=
  ⟨bit j.x r.e,bit j.y r.f,cargo j.bundle⟩

def network (E : List (Edge α)) (choose : Accept) (r : Route) : List (Edge α) :=
  (itinerary E choose r).map (packRoute r)

theorem travelUnique (choose : Accept) (r : Route) {E : List (Edge α)} (n : E.Nodup) :
    (itinerary E choose r).Nodup := by
  apply bindUnique H_nodup
  · intro x _
    apply bindUnique H_nodup
    · intro y _
      exact imageUnique (filterUnique (gatherUnique n _) _) fun _ _ _ _ e =>
        congrArg Journey.bundle e
    · intro y _ y' _ j f g
      obtain ⟨_,_,rfl⟩ := imageMem.mp f
      obtain ⟨_,_,e⟩ := imageMem.mp g
      exact congrArg Journey.y e.symm
  · intro x _ x' _ j f g
    obtain ⟨_,_,a⟩ := bindMem.mp f
    obtain ⟨_,_,rfl⟩ := imageMem.mp a
    obtain ⟨_,_,b⟩ := bindMem.mp g
    obtain ⟨_,_,e⟩ := imageMem.mp b
    exact congrArg Journey.x e.symm

theorem travelMem {E : List (Edge α)} {choose : Accept} {r : Route} {j : Journey α}
    (m : j ∈ itinerary E choose r) :
    j.x ∈ H ∧ j.y ∈ H ∧ j.bundle ∈ gatherPaths E (lanes r j.x j.y) ∧
      choose (lanes r j.x j.y) (marks (lanes r j.x j.y) j.bundle) = true := by
  obtain ⟨x,hx,a⟩ := bindMem.mp m
  obtain ⟨y,hy,b⟩ := bindMem.mp a
  obtain ⟨p,hp,rfl⟩ := imageMem.mp b
  exact ⟨hx,hy,selected hp⟩

theorem travelPlan {E : List (Edge α)} {choose : Accept} {r : Route} {j : Journey α}
    (ok : Safe choose) (m : j ∈ itinerary E choose r) :
    ∃ a : Plan, a.x = j.x ∧ a.y = j.y ∧ a.Valid ∧ a.carries E r.wires j.bundle := by
  obtain ⟨hx,hy,g,t⟩ := travelMem m
  obtain ⟨lo,hi,f,mode,mh,al⟩ := ok t
  exact ⟨⟨j.x,j.y,lo,hi,f⟩,rfl,rfl,⟨hx,hy,mode,mh⟩,g,al⟩

theorem journeyEq {u v : Journey α}
    (x : u.x = v.x) (y : u.y = v.y) (p : u.bundle = v.bundle) : u = v := by
  cases u
  cases v
  dsimp only at x y p
  subst_vars
  rfl

theorem networkRestore {R : Rel3 α} {E : List (Edge α)} {m : Nat}
    {choose : Accept} {r : Route} {u v w : Journey α}
    (reg : Regular R m E) (ok : Safe choose) (full : Complete r)
    (hu : u ∈ itinerary E choose r) (hv : v ∈ itinerary E choose r) (hw : w ∈ itinerary E choose r)
    (fit : EdgeFit R (packRoute r u) (packRoute r v) (packRoute r w)) :
    Match3 u v w := by
  obtain ⟨a,ax,ay,pa,ha⟩ := travelPlan ok hu
  obtain ⟨b,bx,by',pb,hb⟩ := travelPlan ok hv
  obtain ⟨c,cx,cy,pc,hc⟩ := travelPlan ok hw
  have g := evidence reg ha hb hc fit.2.2
  have t := restoreTips full pa pb pc (by rw [ax,bx,cx]; exact fit.1)
    (by rw [ay,by',cy]; exact fit.2.1) g.1
  have bundles := g.2 t.1 t.2
  rw [ax,bx,cx,ay,by',cy] at t
  exact ⟨journeyEq t.1.1 t.2.1 bundles.1,journeyEq t.1.2 t.2.2 bundles.2⟩

theorem networkRegular {R : Rel3 α} {E : List (Edge α)} {m : Nat} {test : α → Nat}
    {choose : Accept} {r : Route} (refl : ∀ a, R a a a) (reg : Regular R m E)
    (cost : ∀ e ∈ E, total test e.payload = 0) (ok : Safe choose) (full : Complete r) :
    Regular R (m*distance r) (network E choose r) ∧
      ∀ e ∈ network E choose r, total test e.payload = 0 := by
  have sizes : ∀ e ∈ network E choose r,
      e.payload.length = m*distance r ∧ total test e.payload = 0 := by
    intro e he
    obtain ⟨j,hj,rfl⟩ := imageMem.mp he
    exact gatherExtent reg.2.1 cost (travelMem hj).2.2.1
  refine ⟨⟨?_,fun e h => (sizes _ h).1,?_⟩,fun e h => (sizes _ h).2⟩
  · apply imageUnique (travelUnique choose r reg.1)
    intro a ha b hb eq
    refine (networkRestore reg ok full ha hb hb ?_).1
    rw [eq]
    exact ⟨constFit _,constFit _,togetherRefl refl _⟩
  · intro a ha b hb c hc fit
    obtain ⟨x,hx,rfl⟩ := imageMem.mp ha
    obtain ⟨y,hy,rfl⟩ := imageMem.mp hb
    obtain ⟨z,hz,rfl⟩ := imageMem.mp hc
    exact matchMap (packRoute r) (networkRestore reg ok full hx hy hz fit)

end Petals.Braid

namespace Petals.Braid
variable {α : Type}

theorem weightChange {g f : Nat → Nat} (h : ∀ i, g i = f i) (L : List Nat) :
    weighted g L = weighted f L := by
  induction L generalizing f g with
  | nil => rfl
  | cons a t ih => rw [weighted,weighted,h,ih (f:=fun i => f (i+1)) (fun i => h (i+1))]

theorem weightMap (g : Nat → Nat) (x : Nat) (L : List Nat) :
    weighted g (L.map (Nat.mul x)) = x * weighted g L := by
  induction L generalizing g with
  | nil => rfl
  | cons a t ih =>
    rw [List.map,weighted,weighted,ih,Nat.mul_add,← assoc x a]
    rfl

theorem weightMix (g : Nat → Nat) (x y : Nat) (L K : List Nat) :
    weighted g (mix x y L K) = x*weighted g L + y*weighted g K := by
  induction L generalizing g K with
  | nil =>
    rw [mix,weightMap,weighted,Nat.mul_zero,Nat.zero_add]
  | cons a t ih =>
    cases K with
    | nil => rw [mix,weightMap]; rfl
    | cons b K =>
      rw [mix,weighted,dist,ih,weighted,weighted,Nat.mul_add x,Nat.mul_add y,
        assoc x a,assoc y b,Chain.swapFour]

theorem weightZero (g : Nat → Nat) (L : List Nat) :
    weighted g (L ++ [0]) = weighted g L := by
  induction L generalizing g with
  | nil => exact Nat.zero_mul _
  | cons a t ih => rw [List.cons_append,weighted,weighted,ih]

theorem weightRec (M : Matrix) (g : Nat → Nat) (t : Nat) (a b : Bool) :
    weighted g (paths M (t+1) a b) =
      M a false * weighted (fun i => g (val a + i)) (paths M t false b) +
      M a true * weighted (fun i => g (val a + i)) (paths M t true b) := by
  rw [← weightMix,paths,grow]
  cases a with
  | false =>
    rw [ite_eq_right (by decide : ¬(false = true)),weightZero]
    exact weightChange (fun i => congrArg g (Nat.zero_add i).symm) _
  | true =>
    rw [ite_eq_left rfl,weighted,Nat.zero_mul,Nat.zero_add]
    exact weightChange (fun i => congrArg g (Nat.add_comm i 1)) _

def payoff (v : α → Nat) (a b : Bool) (g : Nat → Nat) (p : Strand α) : Nat :=
  if finish a p == b then price v (showPath p) * g (score a p) else 0

theorem payFirst (v : α → Nat) (a b : Bool) (g : Nat → Nat) (e : Edge α)
    (p : Strand α) : payoff v a b g (e::p) = price v e.payload *
      payoff v (!e.raw) b (fun i => g (val a + i)) p := by
  rw [payoff,finish,score,showPath,priceAppend,payoff,assoc]
  split <;> rfl

theorem payStep (v : α → Nat) (E : List (Edge α)) (a b : Bool) (g : Nat → Nat)
    (t : Nat) (e : Edge α) :
    total (payoff v a b g)
      (if e.inp == a then (trail E t (!e.raw)).map (List.cons e) else []) =
    fee v a false e * total (payoff v false b (fun i => g (val a+i))) (trail E t false) +
    fee v a true e * total (payoff v true b (fun i => g (val a+i))) (trail E t true) := by
  split
  · rename_i h
    rw [totalImage]
    have z := totalCongr (trail E t (!e.raw)) (fun p _ => payFirst v a b g e p)
    rw [z,mulTotal,fee,fee,h]
    cases e.raw
    · change _ = 0 * _ + _
      rw [Nat.zero_mul,Nat.zero_add]
      rfl
    · change _ = _ + 0 * _
      rw [Nat.zero_mul]
      rfl
  · rename_i h
    have hh : (e.inp == a) = false := Bool.eq_false_iff.mpr h
    rw [fee,fee,hh]
    change 0 = 0 * _ + 0 * _
    rw [Nat.zero_mul,Nat.zero_mul]

theorem pricePaths (v : α → Nat) (E : List (Edge α)) (t : Nat) (a b : Bool)
    (g : Nat → Nat) :
    total (payoff v a b g) (trail E t a) = weighted g (paths (transfer v E) t a b) := by
  induction t generalizing a g with
  | zero =>
    cases a <;> cases b
    · change 1*g 0 = 1*g 0+(0*g 1+0)
      rw [Nat.zero_mul]
      rfl
    · change 0 = 0*g 0 + (0*g 1+0)
      rw [Nat.zero_mul,Nat.zero_mul]
    · change 0 = 0*g 0 + (0*g 1+0)
      rw [Nat.zero_mul,Nat.zero_mul]
    · change 1*g 1 = 0*g 0+(1*g 1+0)
      rw [Nat.zero_mul,Nat.zero_add]
      rfl
  | succ t ih =>
    rw [trail,totalBind,weightRec,← ih,← ih]
    have h := totalCongr E (fun e _ => payStep v E a b g t e)
    rw [h,totalAdd,totalMul,totalMul]
    rfl

theorem pricePick (v : α → Nat) (E : List (Edge α)) (l : Lane) (g : Nat → Nat) :
    total (fun p => price v (showPath p)*g (score l.i p)) (pick E l) =
      weighted g (paths (transfer v E) (3*l.q) l.i l.j) := by
  rw [pick,totalFilter,← pricePaths]
  rfl

def acceptedPrice (v : α → Nat) (L : Nice) (pred : List Nat → Bool) (p : Load α) :=
  if pred (marks L p) then price v (cargo p) else 0

theorem payRest (v : α → Nat) (E : List (Edge α)) (l : Lane) (L : Nice)
    (pred : List Nat → Bool) (p : Strand α) :
    total (acceptedPrice v (l::L) pred) ((gatherPaths E L).map (List.cons p)) =
      price v (showPath p) *
      total (acceptedPrice v L (fun z => pred (score l.i p :: z))) (gatherPaths E L) := by
  rw [totalImage,← mulTotal]
  apply totalCongr
  intro q _
  rw [acceptedPrice,marks,cargo,priceAppend,acceptedPrice]
  dsimp only
  split <;> rfl

theorem payGather (v : α → Nat) (E : List (Edge α)) (L : Nice) (pred : List Nat → Bool) :
    total (acceptedPrice v L pred) (gatherPaths E L) = measure (transfer v E) L pred := by
  induction L generalizing pred with
  | nil => rfl
  | cons l L ih =>
    rw [gatherPaths,cross,totalBind,measure]
    dsimp only
    rw [← pricePick]
    apply totalCongr
    intro p _
    rw [payRest,ih]

end Petals.Braid

namespace Petals.Braid
variable {α : Type}

theorem weightBase (g : Nat → Nat) (M : Matrix) (a b : Bool) :
    weighted g (paths M 0 a b) = if a == b then g (val a) else 0 := by
  cases a <;> cases b
  · change 1*g 0+(0*g 1+0) = g 0
    rw [Nat.zero_mul,Nat.one_mul]; rfl
  · change 0*g 0+(0*g 1+0) = 0
    rw [Nat.zero_mul,Nat.zero_mul]
  · change 0*g 0+(0*g 1+0) = 0
    rw [Nat.zero_mul,Nat.zero_mul]
  · change 0*g 0+(1*g 1+0) = g 1
    rw [Nat.zero_mul,Nat.zero_add,Nat.one_mul]; rfl

theorem weighScale {s d u v : Nat} {M N : Matrix} {f g : Nat → Nat}
    (scaleM : Scaled s d M N) (charge : ∀ i, u*f i ≤ v*g i)
    (k : Nat) (a b : Bool) :
    s^k*u*weighted f (paths M k a b) ≤ d^k*v*weighted g (paths N k a b) := by
  induction k generalizing a f g with
  | zero =>
    rw [Nat.pow_zero,Nat.pow_zero,Nat.one_mul,Nat.one_mul,weightBase,weightBase]
    split
    · exact charge _
    · exact Nat.le_refl 0
  | succ k ih =>
    rw [weightRec,weightRec,Nat.pow_succ,Nat.pow_succ,Nat.mul_comm (s^k),
      Nat.mul_comm (d^k),assoc s,assoc d]
    exact scaleSum (scaleProduct (scaleM a false) (ih (fun i => charge (val a + i)) false))
      (scaleProduct (scaleM a true) (ih (fun i => charge (val a + i)) true))

theorem measureScale {s d : Nat} {M N : Matrix} (h : Scaled s d M N) (L : Nice)
    (pred : List Nat → Bool) :
    s^weightSpan L * measure M L pred ≤ d^weightSpan L * measure N L pred := by
  induction L generalizing pred with
  | nil => exact Nat.le_refl _
  | cons v L ih =>
    change s^(3*v.q+weightSpan L) * _ ≤ d^(3*v.q+weightSpan L) * _
    rw [Chain.powPlus s,Chain.powPlus d,measure,measure]
    exact weighScale h (fun i => ih (fun z => pred (i::z))) (3*v.q) v.i v.j

theorem distanceLanes (r : Route) (x y : Nat) : weightSpan (lanes r x y) = distance r := by
  unfold weightSpan lanes distance
  rw [totalImage]
  rfl

theorem moveCost (v : α → Nat) (E : List (Edge α)) (choose : Accept) (r : Route)
    (a b : Bool) (x y : Nat) :
    total (fun j => fee v a b (packRoute r j))
      (((gatherPaths E (lanes r x y)).filter (fun p =>
      choose (lanes r x y) (marks (lanes r x y) p))).map (Journey.mk x y)) =
    if (bit x r.e == a) && (bit y r.f == !b) then
      measure (transfer v E) (lanes r x y) (choose (lanes r x y)) else 0 := by
  rw [totalImage]
  change total (fun p => if (bit x r.e == a) && (bit y r.f == !b) then price v (cargo p) else 0)
    _ = _
  cases h : ((bit x r.e == a) && (bit y r.f == !b)) with
  | false => exact totalZero _
  | true =>
    rw [totalFilter]
    exact payGather v E _ _

def Lower (choose : Accept) : Prop :=
  ∀ M L, joint M L ≤ measure M L (choose L)

theorem networkScale {s d : Nat} {M : Matrix} {choose : Accept}
    {v : α → Nat} {E : List (Edge α)} (r : Route) (low : Lower choose)
    (h : Scaled s d M (transfer v E)) :
    Scaled (s^distance r) (d^distance r) (combined r M) (transfer v (network E choose r)) := by
  intro a b
  change _ ≤ _ * total (fee v a b) (network E choose r)
  rw [network,totalImage,itinerary,totalBind]
  apply scaleList
  intro x _
  rw [totalBind]
  apply scaleList
  intro y _
  rw [moveCost]
  split
  · have g := measureScale h (lanes r x y) (choose (lanes r x y))
    rw [distanceLanes] at g
    exact Nat.le_trans (Nat.mul_le_mul_left _ (low _ _)) g
  · exact Nat.le_refl 0

theorem expandPanel {R : Rel3 α} {choose : Accept} {r : Route}
    {s d n : Nat} {test v : α → Nat} {M N : Matrix}
    (refl : ∀ a, R a a a) (ok : Safe choose) (low : Lower choose) (full : Complete r)
    (h : Panel R test v s d n M) (p : RoundedRoute r M N) :
    Panel R test v s d (n*distance r) N := by
  obtain ⟨E,reg,cost,rate⟩ := h
  have t := networkRegular refl reg cost ok full
  refine ⟨network E choose r,t.1,t.2,?_⟩
  intro a b
  have z := networkScale r low rate a b
  rw [Chain.powProduct] at z
  rw [Chain.powTimes s n,Chain.powTimes d n]
  exact cancelBase (Nat.pow_pos (by decide : 0 < scale)) (p a b) z

end Petals.Braid

namespace Petals.Braid

def touches (f : Wire → Nat) (i : Nat) : List Wire → Bool
  | [] => false
  | w :: t => (f w == i) || touches f i t

theorem touched {f : Wire → Nat} {i : Nat} {W : List Wire} (h : touches f i W = true) :
    ∃ w ∈ W, f w = i := by
  induction W with
  | nil => cases h
  | cons w t ih =>
    rw [touches] at h
    rcases disjunction.mp h with e|s
    · exact ⟨w,.head _,Nat.eq_of_beq_eq_true e⟩
    · obtain ⟨v,hv,z⟩ := ih s
      exact ⟨v,.tail _ hv,z⟩

def wired (r : Route) : Bool :=
  r.wires.all (fun w => decide (w.left < 8) && decide (w.right < 8)) &&
  (below 8).all fun i => ((i == r.e) || touches Wire.left i r.wires) &&
    ((i == r.f) || touches Wire.right i r.wires)

theorem coveredBy {r : Route} (h : wired r = true) : Complete r := by
  obtain ⟨k,d⟩ := conjunction.mp h
  refine ⟨?_,?_,?_⟩
  · intro w hw
    have s := conjunction.mp ((every _ _).mp k w hw)
    exact ⟨of_decide_eq_true s.1,of_decide_eq_true s.2⟩
  · intro i hi
    have s := (conjunction.mp ((every _ _).mp d i (Supply.belowMem hi))).1
    exact (disjunction.mp s).elim (fun e => .inl (Nat.eq_of_beq_eq_true e)) (fun e => .inr (touched e))
  · intro i hi
    have s := (conjunction.mp ((every _ _).mp d i (Supply.belowMem hi))).2
    exact (disjunction.mp s).elim (fun e => .inl (Nat.eq_of_beq_eq_true e)) (fun e => .inr (touched e))

end Petals.Braid

namespace Petals.Braid.Numeric

def table (ff ft tf tt : List Nat) : Polys :=
  fun i j => if i then (if j then tt else tf) else (if j then ft else ff)

def Matches (P Q : Polys) := ∀ i j, P i j = Q i j

theorem nextMatches {M : Matrix} {P Q : Polys} {t : Nat}
    (h : Matches (paths M t) P) (r : Matches (grow M P) Q) : Matches (paths M (t+1)) Q := by
  intro i j
  have a := r i j
  change grow M (paths M t) i j = _
  unfold grow
  rw [h false j,h true j]
  exact a

end Petals.Braid.Numeric
namespace Petals.Braid.Numeric

def propagate (M : Matrix) (P : Polys) : Nat → Polys
  | 0 => P
  | n+1 => grow M (propagate M P n)

theorem advance {M : Matrix} {P : Polys} {t : Nat} (h : Matches (paths M t) P) (n : Nat) :
    Matches (paths M (t+n)) (propagate M P n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact nextMatches ih (fun _ _ => rfl)

theorem certify {M : Matrix} {P : Polys} {t : Nat} {Q : Polys}
    (h : Matches (paths M t) P) (n : Nat)
    (r : Matches (propagate M P n) Q) : Matches (paths M (t+n)) Q :=
  fun i j => ((advance h n) i j).trans (r i j)

theorem start (M : Matrix) : Matches (paths M 0) (paths M 0) := fun _ _ => rfl

end Petals.Braid.Numeric
namespace Petals.Braid.Numeric

def upto : List Nat → Nat → Nat
  | [] => fun _ => 0
  | x :: xs => fun n => match n with
    | 0 => 0
    | k+1 => x + upto xs k

theorem strip (a b : Nat) : a+b-b = a := by
  induction b with
  | zero => rfl
  | succ b ih => exact (Nat.succ_sub_succ _ _).trans ih

theorem noTail {b a : Nat} (h : b ≤ a) : b-a = 0 := by
  induction b generalizing a with
  | zero => exact Nat.zero_sub a
  | succ b ih =>
    cases a with
    | zero => cases h
    | succ a => exact (Nat.succ_sub_succ _ _).trans (ih (Nat.le_of_succ_le_succ h))

theorem collectEq {T U : Nat → Bool} (xs : List Nat) (e : ∀ k, T k = U k) :
    collect T xs = collect U xs := by
  induction xs generalizing T U with
  | nil => rfl
  | cons x xs ih =>
    rw [collect,collect,e 0]
    exact congrArg ((if U 0 then x else 0) + ·) (ih (fun k => e (k+1)))

theorem before (xs : List Nat) (a b : Nat) :
    collect (fun s => decide (s+a < b)) xs = upto xs (b-a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    have step : collect (fun k => decide (k+1+a < b)) xs = upto xs (b-(a+1)) := by
      refine (collectEq xs (U:=fun k => decide (k+(a+1) < b)) ?_).trans (ih (a+1))
      intro k
      rw [Nat.add_assoc,Nat.add_comm 1 a]
    rw [collect,Nat.zero_add,step]
    rcases Nat.lt_or_ge a b with lt | ge
    · have sub : b-a = b-(a+1)+1 := by
        obtain ⟨k,e⟩ := Nat.le.dest lt
        rw [← e,Nat.add_comm (a+1) k,strip,← Nat.add_assoc,Nat.add_right_comm k a,strip]
      rw [decide_eq_true lt,sub]
      rfl
    · rw [decide_eq_false (Nat.not_lt_of_le ge),noTail ge,
        noTail (Nat.le_trans ge (Nat.le_succ a))]
      cases xs <;> rfl

theorem pieces (T U V : Nat → Bool)
    (h : ∀ i v : Nat, (if T i then v else 0) =
      (if U i then v else 0) + (if V i then v else 0)) (xs : List Nat) :
    collect T xs = collect U xs + collect V xs := by
  induction xs generalizing T U V with
  | nil => rfl
  | cons x xs ih =>
    rw [collect,collect,collect,h 0 x]
    have r := ih (fun i => T (i+1)) (fun i => U (i+1)) (fun i => V (i+1))
      (fun i => h (i+1))
    rw [r,Chain.swapFour]

def spanValue (xs : List Nat) (lo hi : Nat) : Nat :=
  if lo ≤ hi then upto xs (hi+1-24) - upto xs (lo-24) else 0

theorem noScores (xs : List Nat) (T : Nat → Bool) (empty : ∀ s, T s = false) :
    collect T xs = 0 := by
  induction xs generalizing T with
  | nil => rfl
  | cons x xs ih =>
    rw [collect,empty 0,ih _ (fun s => empty (s+1))]
    rfl

theorem spanEval (xs : List Nat) (lo hi : Nat) :
    collect (fun s => decide (lo ≤ s+24) && decide (s+24 ≤ hi)) xs = spanValue xs lo hi := by
  unfold spanValue
  rcases Nat.lt_or_ge hi lo with bad | ok
  · rw [ite_eq_right (Nat.not_le_of_lt bad)]
    apply noScores
    intro s
    rcases Nat.lt_or_ge (s+24) lo with lt | ge
    · rw [decide_eq_false (Nat.not_le_of_lt lt)]
      rfl
    · rw [decide_eq_false (Nat.not_le_of_lt (Nat.lt_of_lt_of_le bad ge))]
      cases decide (lo ≤ s+24) <;> rfl
  · rw [ite_eq_left ok,← before,← before]
    let t := fun s : Nat => decide (s+24 < hi+1)
    let u := fun s : Nat => decide (lo ≤ s+24) && decide (s+24 ≤ hi)
    let v := fun s : Nat => decide (s+24 < lo)
    have one : ∀ i x : Nat, (if t i then x else 0) = (if u i then x else 0)+(if v i then x else 0) := by
      intro i x
      unfold t u v
      rcases Nat.lt_or_ge (i+24) lo with small | large
      · rw [decide_eq_true small,decide_eq_false (Nat.not_le_of_lt small),
          decide_eq_true (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt small) ok))]
        exact (Nat.zero_add _).symm
      · rw [decide_eq_false (Nat.not_lt_of_le large),decide_eq_true large]
        rcases Nat.lt_or_ge hi (i+24) with gt | le
        · rw [decide_eq_false (Nat.not_le_of_lt gt),
            decide_eq_false (Nat.not_lt_of_le (Nat.succ_le_of_lt gt))]
          rfl
        · rw [decide_eq_true le,decide_eq_true (Nat.lt_succ_of_le le)]
          rfl
    change collect u xs = collect t xs - collect v xs
    rw [pieces t u v one,strip]

end Petals.Braid.Numeric

namespace Petals.Braid.Numeric

abbrev Atom := Nat × Bool × Bool
abbrev BandRow := List Atom
abbrev Pairing := BandRow × BandRow
abbrev Values := Nat → Polys

def Correspond (M : Matrix) (P : Values) := ∀ n : Nat, Matches (paths M (3*n)) (P n)

def code (a : Atom) := a.1*4 + (if a.2.1 then 2 else 0) + (if a.2.2 then 1 else 0)

def ordered (a : Atom) : BandRow → BandRow
  | [] => [a]
  | x::xs => if code a ≤ code x then a::x::xs else x::ordered a xs

def arrange : Nice → BandRow
  | [] => []
  | v::vs => ordered (v.q,v.i,v.j) (arrange vs)

def valueAt (P : Values) (m h : Nat) (a : Atom) : Nat :=
  spanValue (P a.1 a.2.1 a.2.2) (m+a.1) (h+2*a.1)

def rowValue (P : Values) (m h : Nat) : BandRow → Nat
  | [] => 1
  | a::as => valueAt P m h a * rowValue P m h as

theorem orderedValue (P : Values) (m h : Nat) (a : Atom) (l : BandRow) :
    rowValue P m h (ordered a l) = valueAt P m h a * rowValue P m h l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [ordered]
    by_cases c : code a ≤ code x
    · rw [ite_eq_left c]
      rfl
    · rw [ite_eq_right c]
      change valueAt P m h x * rowValue P m h (ordered a xs) =
        valueAt P m h a * (valueAt P m h x * rowValue P m h xs)
      rw [ih,Chain.move]

theorem arrangeValue {M : Matrix} {P : Values} (cp : Correspond M P) (m h : Nat) (l : Nice) :
    rowValue P m h (arrange l) = seg M m h l := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    rw [arrange,orderedValue,ih,seg]
    have w : valueAt P m h (v.q,v.i,v.j) = mass M v m h := by
      unfold mass
      rw [cp v.q v.i v.j]
      exact (spanEval _ _ _).symm
    rw [w]

theorem sumBind {α β : Type} (p : β → Nat) (g : α → List β) (L : List α) :
    total p (L.flatMap g) = total (fun x => total p (g x)) L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    change total p (g x ++ L.flatMap g) = total p (g x) + total (fun x => total p (g x)) L
    rw [Chain.totalAppend,ih]

theorem sumLe {α : Type} {g h : α → Nat} (L : List α)
    (e : ∀ a, g a ≤ h a) : total g L ≤ total h L := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons x L ih => exact Nat.add_le_add (e x) ih

theorem sumEq {α : Type} {g h : α → Nat} (L : List α)
    (e : ∀ a, g a = h a) : total g L = total h L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    change g x + total g L = h x + total h L
    rw [e x,ih]

end Petals.Braid.Numeric
namespace Petals.Braid.Numeric

def localSum (lo w : Nat) (f : Nat → Nat) :=
  total (fun i => f (lo+i)) (below w)

theorem partialBound (lo w : Nat) (f : Nat → Nat) :
    localSum lo w f ≤ total f (below (lo+w)) := by
  induction w with
  | zero => exact Nat.zero_le _
  | succ w ih => exact Nat.add_le_add (Nat.le_refl (f (lo+w))) ih

theorem limitBound (f : Nat → Nat) {a b : Nat} (h : a ≤ b) :
    total f (below a) ≤ total f (below b) := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (Nat.le_add_left _ _)

def shortSum (n lo w : Nat) (f : Nat → Nat) :=
  localSum lo (if lo+w ≤ n then w else n-lo) f

theorem shortBound (n lo w : Nat) (f : Nat → Nat) :
    shortSum n lo w f ≤ total f (below n) := by
  unfold shortSum
  by_cases full : lo+w ≤ n
  · rw [ite_eq_left full]
    exact Nat.le_trans (partialBound lo w f) (limitBound _ full)
  rw [ite_eq_right full]
  rcases Nat.lt_or_ge n lo with small | large
  · rw [noTail (Nat.le_of_lt small)]
    exact Nat.zero_le _
  · have eq : lo+(n-lo) = n := by
      have splitAdd (u v : Nat) (e : u ≤ v) : ∃ k, v = u + k := by
        induction e with
        | refl => exact ⟨0,rfl⟩
        | step _ ih =>
          obtain ⟨k,h⟩ := ih
          exact ⟨k+1,congrArg Nat.succ h⟩
      obtain ⟨k,e⟩ := splitAdd _ _ large
      rw [e,Nat.add_comm lo k,strip,Nat.add_comm]
    exact Nat.le_trans (partialBound lo (n-lo) f) (limitBound _ (Nat.le_of_eq eq))

def boundary (P : Values) (v : BandRow) (m h : Nat) :=
  (rowValue P m h v - rowValue P (m+1) h v) -
    (rowValue P m (h-1) v - rowValue P (m+1) (h-1) v)

def plainWeight (P : Values) (u : BandRow) :=
  total (fun m => rowValue P m m u - rowValue P (m+1) m u) (below 50)

def intervalWeight (P : Values) (w : Nat) (u v : BandRow) :=
  shortSum 38 (24-w) (w+8) (fun m =>
    shortSum 38 (m+1) w (fun h =>
      if m < h then rowValue P h m u * boundary P v m h else 0))

def amount (P : Values) (w : Nat) (z : Pairing) :=
  match z.2 with
  | [] => plainWeight P z.1
  | x::xs => intervalWeight P w z.1 (x::xs)

theorem plainExact {M : Matrix} {P : Values} (cp : Correspond M P) (l : Nice) :
    plainWeight P (arrange l) = regular M l := by
  unfold plainWeight regular
  refine sumEq _ (fun m => ?_)
  rw [arrangeValue cp,arrangeValue cp]

theorem intervalBound {M : Matrix} {P : Values} (cp : Correspond M P) (w : Nat)
    (u v : Nice) (hv : ¬ v.length < 2) :
    intervalWeight P w (arrange u) (arrange v) ≤ add M u v := by
  rw [add,ite_eq_right hv]
  refine Nat.le_trans (shortBound _ _ _ _) ?_
  apply sumLe
  intro m
  refine Nat.le_trans (shortBound _ _ _ _) ?_
  apply sumLe
  intro h
  unfold boundary tight
  rw [arrangeValue cp,arrangeValue cp,arrangeValue cp,arrangeValue cp,arrangeValue cp]
  exact Nat.le_refl _

end Petals.Braid.Numeric
namespace Petals.Braid.Numeric

def oneSide (f : Lane → Bool) (l : Nice) : List Pairing :=
  if (keep f l).length < 2 then [] else
    [(arrange (keep (fun v => !(f v)) l),arrange (keep f l))]

theorem orderedCons (z : Atom) (l : BandRow) : ∃ a s, ordered z l = a::s := by
  cases l with
  | nil => exact ⟨z,[],rfl⟩
  | cons x xs =>
    rw [ordered]
    by_cases ok : code z ≤ code x
    · exact ⟨z,x::xs,ite_eq_left ok⟩
    · exact ⟨x,ordered z xs,ite_eq_right ok⟩

theorem sideBound {M : Matrix} {P : Values} (cp : Correspond M P) (w : Nat)
    (f : Lane → Bool) (l : Nice) :
    total (amount P w) (oneSide f l) ≤ bonus M f l := by
  unfold oneSide bonus
  by_cases small : (keep f l).length < 2
  · rw [ite_eq_left small]
    exact Nat.zero_le _
  rw [ite_eq_right small]
  have h := intervalBound cp w (keep (fun v => !(f v)) l) (keep f l) small
  have ne : ∃ a s, arrange (keep f l) = a::s := by
    cases t : keep f l with
    | nil =>
      rw [t] at small
      exact False.elim (small (by decide))
    | cons x xs => exact orderedCons _ _
  obtain ⟨a,s,e⟩ := ne
  rw [e] at h ⊢
  exact h

def agrees (f g : Lane → Bool) (l : Nice) := l.all fun v => f v == g v

theorem agreeKeep {f g : Lane → Bool} {l : Nice} (e : agrees f g l = true) :
    keep f l = keep g l ∧ keep (fun v => !(f v)) l = keep (fun v => !(g v)) l := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons v vs ih =>
    have u := (every _ _).mp e
    have eg : f v = g v := by
      have hh : (f v == g v) = true := u v (.head _)
      cases t : f v <;> cases s : g v <;> first | rfl | rw [t,s] at hh; cases hh
    have k : agrees f g vs = true := (every _ _).mpr (fun x hx => u x (.tail _ hx))
    have r := ih k
    exact ⟨by rw [keep,keep,eg,r.1],by rw [keep,keep,eg,r.2]⟩

theorem agreeBonus (M : Matrix) {f g : Lane → Bool} {l : Nice} (e : agrees f g l = true) :
    bonus M f l = bonus M g l := by
  have h := agreeKeep e
  unfold bonus
  rw [h.1,h.2]

def extra (l : Nice) : List Pairing :=
  if (keep shared l).length < 2 then oneSide Lane.left l ++ oneSide Lane.right l
  else if agrees Lane.left shared l then oneSide Lane.right l
  else if agrees Lane.right shared l then oneSide Lane.left l else []

theorem extraBound {M : Matrix} {P : Values} (cp : Correspond M P) (w : Nat) (l : Nice) :
    total (amount P w) (extra l) ≤ bonus M Lane.left l + bonus M Lane.right l - bonus M shared l := by
  unfold extra
  by_cases small : (keep shared l).length < 2
  · have z : bonus M shared l = 0 := by
      unfold bonus
      rw [add,ite_eq_left small]
    rw [ite_eq_left small,z,Nat.sub_zero,Chain.totalAppend]
    exact Nat.add_le_add (sideBound cp _ _ _) (sideBound cp _ _ _)
  rw [ite_eq_right small]
  by_cases left : agrees Lane.left shared l = true
  · rw [ite_eq_left left,agreeBonus M left,Nat.add_comm,strip]
    exact sideBound cp _ _ _
  rw [ite_eq_right left]
  by_cases right : agrees Lane.right shared l = true
  · rw [ite_eq_left right,agreeBonus M right,strip]
    exact sideBound cp _ _ _
  rw [ite_eq_right right]
  exact Nat.zero_le _

def groupTerms (l : Nice) : List Pairing := (arrange l,[]) :: extra l

theorem groupBound {M : Matrix} {P : Values} (cp : Correspond M P) (w : Nat) (l : Nice) :
    total (amount P w) (groupTerms l) ≤ joint M l := by
  change plainWeight P (arrange l) + total (amount P w) (extra l) ≤ _
  rw [plainExact cp]
  exact Nat.add_le_add (Nat.le_refl _) (extraBound cp _ _)

end Petals.Braid.Numeric
namespace Petals.Braid.Numeric

def equalAtom (x y : Atom) : Bool :=
  x.1 == y.1 && x.2.1 == y.2.1 && x.2.2 == y.2.2

theorem boolRead {a b : Bool} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem readAtom {x y : Atom} (h : equalAtom x y = true) : x = y := by
  have a := conjunction.mp h
  have b := conjunction.mp a.1
  have h0 : x.1 = y.1 := Nat.eq_of_beq_eq_true b.1
  have h1 : x.2.1 = y.2.1 := boolRead b.2
  have h2 : x.2.2 = y.2.2 := boolRead a.2
  change (x.1,x.2.1,x.2.2) = (y.1,y.2.1,y.2.2)
  rw [h0,h1,h2]

def sameList {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], t => match t with | [] => true | _::_ => false
  | a::as, t => match t with | [] => false | b::bs => eq a b && sameList eq as bs

theorem readList {α : Type} {eq : α → α → Bool}
    (ok : ∀ {a b}, eq a b = true → a = b) {l r : List α}
    (h : sameList eq l r = true) : l = r := by
  induction l generalizing r with
  | nil => cases r <;> first | rfl | cases h
  | cons a l ih =>
    cases r with
    | nil => cases h
    | cons b r =>
      have e : (eq a b && sameList eq l r) = true := h
      have u := conjunction.mp e
      rw [ok u.1,ih u.2]

def equalPairing (x y : Pairing) : Bool :=
  sameList equalAtom x.1 y.1 && sameList equalAtom x.2 y.2

theorem readPairing {x y : Pairing} (h : equalPairing x y = true) : x = y := by
  have a := conjunction.mp h
  change (x.1,x.2) = (y.1,y.2)
  rw [readList readAtom a.1, readList readAtom a.2]

abbrev Tally := List (Pairing × Nat)

def insertCount (z : Pairing) : Tally → Tally
  | [] => [(z,1)]
  | p :: ps =>
    if equalPairing z p.1 then (p.1,p.2+1)::ps else p :: insertCount z ps

def compress : List Pairing → Tally
  | [] => []
  | z :: zs => insertCount z (compress zs)

def evaluate (p : Pairing → Nat) (L : Tally) := total (fun z => z.2 * p z.1) L

theorem insertValue (p : Pairing → Nat) (z : Pairing) (L : Tally) :
    evaluate p (insertCount z L) = p z + evaluate p L := by
  induction L with
  | nil => exact congrArg (· + 0) (Nat.one_mul _)
  | cons a L ih =>
    rw [insertCount]
    cases t : equalPairing z a.1 with
    | false =>
      change a.2 * p a.1 + evaluate p (insertCount z L) = p z + (a.2 * p a.1 + evaluate p L)
      rw [ih,← Nat.add_assoc,Nat.add_comm (a.2 * p a.1),Nat.add_assoc]
    | true =>
      change (a.2+1)*p a.1 + evaluate p L = p z + (a.2*p a.1 + evaluate p L)
      rw [Nat.succ_mul,readPairing t,Nat.add_comm (a.2*p a.1),Nat.add_assoc]

theorem compression (p : Pairing → Nat) (L : List Pairing) :
    evaluate p (compress L) = total p L := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    change evaluate p (insertCount z (compress L)) = p z + total p L
    rw [insertValue,ih]

def sameEntry (x y : Pairing × Nat) := x.2 == y.2 && equalPairing x.1 y.1

theorem readEntry {x y : Pairing × Nat} (h : sameEntry x y = true) : x = y := by
  have k := conjunction.mp h
  change (x.1,x.2) = (y.1,y.2)
  rw [readPairing k.2,Nat.eq_of_beq_eq_true k.1]

def select (r : Route) (a b : Bool) (x y : Nat) : List Pairing :=
  if (bit x r.e == a) && (bit y r.f == !b) then groupTerms (lanes r x y) else []

def diagram (r : Route) (a b : Bool) : Tally :=
  compress (H.flatMap fun x => H.flatMap (select r a b x))

theorem reduced {M : Matrix} {P : Values} (cp : Correspond M P) (r : Route) (a b : Bool) (w : Nat) :
    evaluate (amount P w) (diagram r a b) ≤ combined r M a b := by
  unfold diagram combined
  rw [compression,sumBind]
  apply sumLe
  intro x
  rw [sumBind]
  apply sumLe
  intro y
  unfold select
  by_cases e : ((bit x r.e == a) && (bit y r.f == !b)) = true
  · rw [ite_eq_left e,ite_eq_left e]
    exact groupBound cp _ _
  rw [ite_eq_right e]
  exact Nat.zero_le _

end Petals.Braid.Numeric

namespace Petals.Supply
abbrev Ways := Nat → List (Nat × Nat)
def Returns (D : Rel3 Nat) (R : Rel3 Nat) (S : List Nat) (F : Ways) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, D i j k →
  ∀ a ∈ F i, ∀ b ∈ F j, ∀ c ∈ F k, R a.1 b.1 c.1 →
    D a.2 b.2 c.2 ∧
    (a.2 = b.2 → b.2 = c.2 → i = j ∧ j = k ∧ a.1 = b.1 ∧ b.1 = c.1)

end Petals.Supply

namespace Petals.Supply

def vertices := [0,1,2,3]

def ways (i : Nat) : List (Nat × Nat) :=
  if i = 0 then [(0,0),(4,1)]
  else if i = 1 then [(0,1),(2,3),(3,0)]
  else if i = 2 then [(0,2),(1,1),(3,3)]
  else [(0,3),(1,0),(4,2)]

def inRange (i j k : Nat) : Bool :=
  let v := 4^i + 4^j + 4^k
  ((i == j) && (j == k)) || v == 9 || v == 33 || v == 81 || v == 129 ||
  v == 36 || v == 84 || v == 132 || v == 96

def linked (i j k : Nat) := inRange i j k = true
def compatible (i j k : Nat) := groupFit i j k = true

theorem sameLabel (i : Nat) : compatible i i i := by
  unfold compatible groupFit
  rw [numberSelf]
  rfl

theorem sameSite (i : Nat) : linked i i i := by
  unfold linked inRange
  rw [numberSelf]
  rfl

def checkMove (i j k : Nat) (a b c : Nat × Nat) : Bool :=
  if groupFit a.1 b.1 c.1 then
    inRange a.2 b.2 c.2 &&
      (if a.2 == b.2 && b.2 == c.2 then
        (i == j && j == k) && (a.1 == b.1 && b.1 == c.1)
       else true)
  else true

def checkStart (i j k : Nat) : Bool :=
  if inRange i j k then
    (ways i).all fun a => (ways j).all fun b => (ways k).all (checkMove i j k a b)
  else true

theorem tableSound : Returns linked compatible vertices ways := by
  have table : tripleTest vertices vertices vertices checkStart = true := by decide +kernel
  intro i hi j hj k hk start a ha b hb c hc choice
  have t := everyTriple table i hi j hj k hk
  unfold linked at start
  rw [checkStart,start,ite_eq_left rfl] at t
  have l := (every _ _).mp t a ha
  have r := (every _ _).mp l b hb
  have f := (every _ _).mp r c hc
  unfold compatible at choice
  rw [checkMove,choice,ite_eq_left rfl] at f
  refine ⟨(conjunction.mp f).1,?_⟩
  intro u v
  have g := (conjunction.mp f).2
  rw [u,v,numberSelf] at g
  have s : ((i == j && j == k) && (a.1 == b.1 && b.1 == c.1)) = true := g
  have z := conjunction.mp s
  exact ⟨Nat.eq_of_beq_eq_true (conjunction.mp z.1).1,
    Nat.eq_of_beq_eq_true (conjunction.mp z.1).2,
    Nat.eq_of_beq_eq_true (conjunction.mp z.2).1,
    Nat.eq_of_beq_eq_true (conjunction.mp z.2).2⟩

theorem onVertices {P : Nat → Prop} (x : P 0) (y : P 1) (z : P 2) (t : P 3) :
    ∀ i ∈ vertices, P i := by
  intro i hi
  cases hi with
  | head => exact x
  | tail _ h =>
    cases h with
    | head => exact y
    | tail _ h =>
      cases h with
      | head => exact z
      | tail _ h =>
        cases h with
        | head => exact t
        | tail _ h => cases h

theorem uniqueWays : ∀ i ∈ vertices, (ways i).Nodup := by
  have g : ∀ i ∈ vertices, List.Pairwise (fun a b : Nat × Nat => a.1 ≠ b.1) (ways i) := by
    apply onVertices <;> decide
  exact fun i hi => (g i hi).imp (fun h e => h (congrArg Prod.fst e))

theorem closedWays : ∀ i ∈ vertices, ∀ e ∈ ways i, e.1 ∈ groupIds ∧ e.2 ∈ vertices := by
  let f := fun e : Nat × Nat => listed e.1 groupIds && listed e.2 vertices
  have g : ∀ i ∈ vertices, (ways i).all f = true := by
    apply onVertices <;> decide
  intro i hi e he
  have h := (every f (ways i)).mp (g i hi) e he
  exact ⟨listedMem (conjunction.mp h).1,listedMem (conjunction.mp h).2⟩

end Petals.Supply

namespace Petals.Braid

def capIn := mat 65300110801 29106638535 54669860205 53430676707

def capOut := mat 64141331622 40223445867 57213259780 35823445727

def leafIn := mat 51978277464 30880591653 73338395378 51978277464

def leafMid := mat 46389570093 33818966583 72963373388 53095541160

def leafOut := mat 41703268646 36784603362 66182466325 58242070048

end Petals.Braid

namespace Petals.Braid
def capValue (a : Nat) : Nat := if a = 0 then 192 else if a = 1 then 160 else if a = 2 then 2 else 1
def leafValue (a : Nat) : Nat :=
  if a = 2 then 79341755339 else if a = 3 then 46*1000000000 else 1000000000
end Petals.Braid

namespace Petals.Braid
theorem capBase :
  Scaled (2227351553^36 * 1^6) (scale*1000000000^36) capIn (transfer (price capValue) capRows) := by
  intro a b
  cases a <;> cases b <;> decide +kernel

theorem leafBase :
  Scaled (15749384658^24 * 1000000000^6) (scale*10000000000^24) leafIn (transfer (price leafValue) leafRows) := by
  intro a b
  cases a <;> cases b <;> decide +kernel

end Petals.Braid

namespace Petals.Supply
open Braid

def Backed (R : Rel3 Nat) (dim : Nat → Nat) (pattern : List Nat) (b : Nat)
    (v : Nat → Nat) (p q D : Nat) : Prop :=
  ∃ n M x y, 0 < n ∧
    Panel (Together R) (testRow dim pattern b) (price v)
      (p^(total id pattern)*D^pattern.length) (q^(total id pattern)) n M ∧ Supports M x y

theorem spend {α : Type} {R : Rel3 Nat} {S : Rel3 α} {dim v charge : Nat → Nat}
    {P : Nat → List α → Prop} {Q : α → Prop} {u : α → Nat}
    {shape : List Nat} {b p q D : Nat}
    (r : ∀ a, R a a a) (refl : ∀ a, S a a a) (lift : Projects P (Together S) R)
    (stock : ∀ a < b, Stock (Together S) (P a) (price u) (v a) D (charge a))
    (good : ∀ a z, P a z → One Q (dim a) z)
    (pos : 0 < D) (size : 0 < total id shape) (h : Backed R dim shape b v p q D) :
    Viable S Q u p q := by
  obtain ⟨_,_,_,_,nz,pan,pro⟩ := h
  exact panelCode r refl lift stock good pos size nz pan pro

def capShapeList := [7,7,7,7,7,1]
def leafShapeList := [1,1,1,1,10,10]

def capNum : Nat := 2227351553
def capDen : Nat := 1000000000
def slotDen : Nat := 1000000000
def innerNum : Nat := 79341755339
def innerDen : Nat := 1000000000
def betaNum : Nat := 15749384658
def betaDen : Nat := 10000000000
theorem startingCap :
    Panel (Together capRel) (testRow capDim capShapeList 4) (price capValue)
      (capNum^36*1^6) (capDen^36) 1 capIn :=
  panelStart capReg (fun e he x hx => testOK.mpr (capShape e he x hx)) capBase

theorem startingLeaf :
    Panel (Together leafRel) (testRow leafDim leafShapeList 1028) (price leafValue)
      (betaNum^24*innerDen^6) (betaDen^24) 1 leafIn :=
  panelStart leafReg (fun e he x hx => testOK.mpr (leafShape e he x hx)) leafBase

end Petals.Supply

namespace Petals.Supply
open Braid

def slot (a : Nat) : Nat :=
  if a = 0 then 70*slotDen else if a = 1 then 2*slotDen else if a = 2 then 8*slotDen
  else if a = 3 then 3*slotDen else 6*capDen + 2*capNum

def vector (i : Nat) : Nat :=
  if i = 0 then 1000000000000 else if i = 1 then 893545731971
  else if i = 2 then 405954066543 else 668410701579

def WFill (a b : Nat) : Prop := b ∈ V ∧ wTag b = a

end Petals.Supply

namespace Petals.Braid.Numeric

def bandTypes1Cell00 : Tally := [
  (([(10,false,false),(11,false,true),(11,false,true),(11,false,true),(11,true,false),(11,true,false),(11,true,false)],[]),5),
  (([(10,false,false),(11,false,false),(11,false,true),(11,false,true),(11,true,false),(11,true,false),(11,true,true)],[]),10),
  (([(10,false,false),(11,false,false),(11,false,false),(11,false,true),(11,true,false),(11,true,true),(11,true,true)],[]),10),
  (([(10,false,true),(11,false,false),(11,false,false),(11,false,true),(11,true,false),(11,true,false),(11,true,true)],[]),20),
  (([(10,false,true),(11,false,false),(11,false,false),(11,false,false),(11,true,false),(11,true,true),(11,true,true)],[]),5),
  (([(11,false,true),(11,false,true),(11,true,true),(11,true,true)],[(10,false,false),(11,false,false),(11,true,false)]),15),
  (([(10,false,false),(11,false,false),(11,false,true),(11,false,true),(11,true,false),(11,true,true),(11,true,true)],[]),15),
  (([(11,false,true),(11,true,true),(11,true,true),(11,true,true)],[(10,false,false),(11,false,false),(11,false,false)]),10),
  (([(10,false,false),(11,false,false),(11,false,false),(11,false,true),(11,true,true),(11,true,true),(11,true,true)],[]),10),
  (([(10,true,false),(11,false,false),(11,false,false),(11,false,true),(11,false,true),(11,true,false),(11,true,true)],[]),20),
  (([(10,true,false),(11,false,false),(11,false,true),(11,false,true),(11,false,true),(11,true,false),(11,true,false)],[]),5),
  (([(10,true,true),(11,false,false),(11,false,false),(11,false,true),(11,false,true),(11,true,false),(11,true,false)],[]),10),
  (([(10,true,true),(11,false,false),(11,false,false),(11,false,false),(11,false,true),(11,true,false),(11,true,true)],[]),10),
  (([(10,true,true),(11,false,false),(11,false,false),(11,false,false),(11,false,false),(11,true,true),(11,true,true)],[]),5),
  (([(11,false,true),(11,false,true),(11,false,true),(11,true,true)],[(10,true,false),(11,false,false),(11,true,false)]),10),
  (([(10,true,false),(11,false,false),(11,false,true),(11,false,true),(11,false,true),(11,true,false),(11,true,true)],[]),10),
  (([(11,false,true),(11,false,true),(11,true,true),(11,true,true)],[(10,true,false),(11,false,false),(11,false,false)]),15),
  (([(10,true,false),(11,false,false),(11,false,false),(11,false,true),(11,false,true),(11,true,true),(11,true,true)],[]),15),
  (([(10,false,false),(11,false,false),(11,false,false),(11,false,true),(11,false,true)],[(11,true,false),(11,true,true)]),15),
  (([(10,false,false),(11,false,false),(11,false,false),(11,false,true),(11,false,true),(11,true,false),(11,true,true)],[]),15),
  (([(10,false,false),(11,false,false),(11,false,false),(11,false,false),(11,false,true)],[(11,true,true),(11,true,true)]),10),
  (([(10,false,false),(11,false,false),(11,false,false),(11,false,false),(11,false,true),(11,true,true),(11,true,true)],[]),10),
  (([(10,false,true),(11,false,false),(11,false,false),(11,false,true),(11,false,true)],[(11,true,false),(11,true,false)]),15),
  (([(10,false,true),(11,false,false),(11,false,false),(11,false,true),(11,false,true),(11,true,false),(11,true,false)],[]),15),
  (([(10,false,true),(11,false,false),(11,false,false),(11,false,false),(11,false,true)],[(11,true,false),(11,true,true)]),10),
  (([(10,false,true),(11,false,false),(11,false,false),(11,false,false),(11,false,true),(11,true,false),(11,true,true)],[]),10),
  (([(11,false,true),(11,false,true),(11,false,true),(11,false,true)],[(10,false,false),(11,true,false),(11,true,false)]),5),
  (([(10,false,false),(11,false,true),(11,false,true),(11,false,true),(11,false,true),(11,true,false),(11,true,false)],[]),5),
  (([(11,false,true),(11,false,true),(11,false,true),(11,true,true)],[(10,false,false),(11,false,false),(11,true,false)]),20),
  (([(10,false,false),(11,false,false),(11,false,true),(11,false,true),(11,false,true)],[(11,true,false),(11,true,true)]),20),
  (([(10,false,false),(11,false,false),(11,false,true),(11,false,true),(11,false,true),(11,true,false),(11,true,true)],[]),20),
  (([(11,false,false),(11,false,false),(11,false,false),(11,false,true),(11,false,true)],[(10,true,false),(11,true,true)]),5),
  (([(10,true,false),(11,false,false),(11,false,false),(11,false,false),(11,false,true),(11,false,true),(11,true,true)],[]),5),
  (([(11,false,false),(11,false,false),(11,false,false),(11,false,true),(11,false,true)],[(10,true,true),(11,true,false)]),5),
  (([(10,true,true),(11,false,false),(11,false,false),(11,false,false),(11,false,true),(11,false,true),(11,true,false)],[]),5),
  (([(11,false,true),(11,false,true),(11,false,true),(11,false,true)],[(10,true,false),(11,false,false),(11,true,false)]),5),
  (([(10,true,false),(11,false,false),(11,false,true),(11,false,true),(11,false,true),(11,false,true),(11,true,false)],[]),5)]

theorem bandTypes1CellEq00 : diagram capRoute false false = bandTypes1Cell00 :=
  readList (eq := sameEntry) readEntry (by decide +kernel)

def bandTypes1Cell01 : Tally := [
  (([(11,false,false),(11,false,false),(11,true,false),(11,true,false),(11,true,false)],[(10,false,true),(11,false,true)]),5),
  (([(10,false,true),(11,false,false),(11,false,false),(11,false,true),(11,true,false),(11,true,false),(11,true,false)],[]),5),
  (([(10,false,false),(11,false,false),(11,false,true),(11,false,true),(11,true,false),(11,true,true),(11,true,true)],[]),20),
  (([(10,false,false),(11,false,true),(11,false,true),(11,false,true),(11,true,false),(11,true,false),(11,true,true)],[]),5),
  (([(10,false,true),(11,false,false),(11,false,true),(11,false,true),(11,true,false),(11,true,false),(11,true,true)],[]),10),
  (([(10,false,true),(11,false,false),(11,false,false),(11,false,true),(11,true,false),(11,true,true),(11,true,true)],[]),10),
  (([(10,false,true),(11,false,false),(11,false,false),(11,false,false),(11,true,true),(11,true,true),(11,true,true)],[]),5),
  (([(11,false,true),(11,false,true),(11,true,true),(11,true,true),(11,true,true)],[(10,false,false),(11,false,false)]),5),
  (([(10,false,false),(11,false,false),(11,false,true),(11,false,true),(11,true,true),(11,true,true),(11,true,true)],[]),5),
  (([(11,false,false),(11,false,false),(11,false,false),(11,true,false),(11,true,false)],[(10,true,true),(11,false,true)]),5),
  (([(10,true,true),(11,false,false),(11,false,false),(11,false,false),(11,false,true),(11,true,false),(11,true,false)],[]),5),
  (([(10,true,false),(11,false,true),(11,false,true),(11,false,true),(11,false,true),(11,true,false),(11,true,false)],[]),5),
  (([(10,true,false),(11,false,false),(11,false,true),(11,false,true),(11,false,true),(11,true,false),(11,true,true)],[]),10),
  (([(10,true,false),(11,false,false),(11,false,false),(11,false,true),(11,false,true),(11,true,true),(11,true,true)],[]),10),
  (([(10,true,true),(11,false,false),(11,false,false),(11,false,true),(11,false,true),(11,true,false),(11,true,true)],[]),20),
  (([(10,true,true),(11,false,false),(11,false,false),(11,false,false),(11,false,true),(11,true,true),(11,true,true)],[]),5),
  (([(11,false,true),(11,false,true),(11,false,true),(11,true,true),(11,true,true)],[(10,true,false),(11,false,false)]),5),
  (([(10,true,false),(11,false,false),(11,false,true),(11,false,true),(11,false,true),(11,true,true),(11,true,true)],[]),5),
  (([(11,false,false),(11,false,false),(11,false,false),(11,false,false),(11,true,false)],[(10,false,true),(11,true,true)]),5),
  (([(10,false,true),(11,false,false),(11,false,false),(11,false,false),(11,false,false)],[(11,true,false),(11,true,true)]),5),
  (([(10,false,true),(11,false,false),(11,false,false),(11,false,false),(11,false,false),(11,true,false),(11,true,true)],[]),5),
  (([(10,false,false),(11,false,false),(11,false,true),(11,false,true),(11,false,true)],[(11,true,false),(11,true,true)]),10),
  (([(10,false,false),(11,false,false),(11,false,true),(11,false,true),(11,false,true),(11,true,false),(11,true,true)],[]),10),
  (([(10,false,false),(11,false,false),(11,false,false),(11,false,true),(11,false,true)],[(11,true,true),(11,true,true)]),15),
  (([(10,false,false),(11,false,false),(11,false,false),(11,false,true),(11,false,true),(11,true,true),(11,true,true)],[]),15),
  (([(10,false,true),(11,false,false),(11,false,true),(11,false,true),(11,false,true)],[(11,true,false),(11,true,false)]),10),
  (([(10,false,true),(11,false,false),(11,false,true),(11,false,true),(11,false,true),(11,true,false),(11,true,false)],[]),10),
  (([(10,false,true),(11,false,false),(11,false,false),(11,false,true),(11,false,true)],[(11,true,false),(11,true,true)]),15),
  (([(10,false,true),(11,false,false),(11,false,false),(11,false,true),(11,false,true),(11,true,false),(11,true,true)],[]),15),
  (([(11,false,true),(11,false,true),(11,false,true),(11,false,true),(11,true,true)],[(10,false,false),(11,true,false)]),5),
  (([(10,false,false),(11,false,true),(11,false,true),(11,false,true),(11,false,true)],[(11,true,false),(11,true,true)]),5),
  (([(10,false,false),(11,false,true),(11,false,true),(11,false,true),(11,false,true),(11,true,false),(11,true,true)],[]),5),
  (([(11,false,false),(11,false,false),(11,false,false),(11,false,false),(11,false,false)],[(10,true,true),(11,true,true)]),1),
  (([(10,true,true),(11,false,false),(11,false,false),(11,false,false),(11,false,false),(11,false,false),(11,true,true)],[]),1),
  (([(11,false,false),(11,false,false),(11,false,true),(11,false,true),(11,false,true)],[(10,true,false),(11,true,true)]),5),
  (([(10,true,false),(11,false,false),(11,false,false),(11,false,true),(11,false,true),(11,false,true),(11,true,true)],[]),5),
  (([(11,false,false),(11,false,false),(11,false,true),(11,false,true),(11,false,true)],[(10,true,true),(11,true,false)]),5),
  (([(10,true,true),(11,false,false),(11,false,false),(11,false,true),(11,false,true),(11,false,true),(11,true,false)],[]),5),
  (([(11,false,true),(11,false,true),(11,false,true),(11,false,true),(11,false,true)],[(10,true,false),(11,true,false)]),1),
  (([(10,true,false),(11,false,true),(11,false,true),(11,false,true),(11,false,true),(11,false,true),(11,true,false)],[]),1)]

theorem bandTypes1CellEq01 : diagram capRoute false true = bandTypes1Cell01 :=
  readList (eq := sameEntry) readEntry (by decide +kernel)

def bandTypes1Cell10 : Tally := [
  (([(10,true,false),(11,false,true),(11,true,false),(11,true,false),(11,true,false),(11,true,true),(11,true,true)],[]),5),
  (([(10,true,true),(11,false,false),(11,true,false),(11,true,false),(11,true,false),(11,true,true),(11,true,true)],[]),5),
  (([(11,true,true),(11,true,true),(11,true,true),(11,true,true)],[(10,true,false),(11,false,false),(11,true,false)]),5),
  (([(10,true,false),(11,false,false),(11,true,false),(11,true,true),(11,true,true),(11,true,true),(11,true,true)],[]),5),
  (([(10,false,false),(11,false,false),(11,false,true),(11,true,false),(11,true,false),(11,true,true),(11,true,true)],[]),20),
  (([(10,false,false),(11,false,false),(11,false,false),(11,true,false),(11,true,true),(11,true,true),(11,true,true)],[]),5),
  (([(10,false,true),(11,false,true),(11,false,true),(11,true,false),(11,true,false),(11,true,false),(11,true,false)],[]),5),
  (([(10,false,true),(11,false,false),(11,false,true),(11,true,false),(11,true,false),(11,true,false),(11,true,true)],[]),10),
  (([(10,false,true),(11,false,false),(11,false,false),(11,true,false),(11,true,false),(11,true,true),(11,true,true)],[]),10),
  (([(11,false,true),(11,false,true),(11,true,true),(11,true,true)],[(10,false,false),(11,true,false),(11,true,false)]),15),
  (([(10,false,false),(11,false,true),(11,false,true),(11,true,false),(11,true,false),(11,true,true),(11,true,true)],[]),15),
  (([(11,false,true),(11,true,true),(11,true,true),(11,true,true)],[(10,false,false),(11,false,false),(11,true,false)]),10),
  (([(10,false,false),(11,false,false),(11,false,true),(11,true,false),(11,true,true),(11,true,true),(11,true,true)],[]),10),
  (([(10,true,false),(11,false,false),(11,false,true),(11,false,true),(11,true,false),(11,true,false),(11,true,true)],[]),10),
  (([(10,true,false),(11,false,false),(11,false,false),(11,false,true),(11,true,false),(11,true,true),(11,true,true)],[]),10),
  (([(10,true,false),(11,false,false),(11,false,false),(11,false,false),(11,true,true),(11,true,true),(11,true,true)],[]),5),
  (([(10,true,true),(11,false,false),(11,false,true),(11,false,true),(11,true,false),(11,true,false),(11,true,false)],[]),5),
  (([(10,true,true),(11,false,false),(11,false,false),(11,false,true),(11,true,false),(11,true,false),(11,true,true)],[]),20),
  (([(11,false,true),(11,false,true),(11,false,true),(11,true,true)],[(10,true,false),(11,true,false),(11,true,false)]),10),
  (([(10,true,false),(11,false,true),(11,false,true),(11,false,true),(11,true,false),(11,true,false),(11,true,true)],[]),10),
  (([(11,false,true),(11,false,true),(11,true,true),(11,true,true)],[(10,true,false),(11,false,false),(11,true,false)]),15),
  (([(10,true,false),(11,false,false),(11,false,true),(11,false,true),(11,true,false),(11,true,true),(11,true,true)],[]),15)]

theorem bandTypes1CellEq10 : diagram capRoute true false = bandTypes1Cell10 :=
  readList (eq := sameEntry) readEntry (by decide +kernel)

def bandTypes1Cell11 : Tally := [
  (([(11,true,false),(11,true,false),(11,true,false),(11,true,false),(11,true,false)],[(10,true,true),(11,false,true)]),1),
  (([(10,true,true),(11,false,true),(11,true,false),(11,true,false),(11,true,false),(11,true,false),(11,true,false)],[]),1),
  (([(10,true,false),(11,false,true),(11,true,false),(11,true,false),(11,true,true),(11,true,true),(11,true,true)],[]),5),
  (([(10,true,true),(11,false,false),(11,true,false),(11,true,false),(11,true,true),(11,true,true),(11,true,true)],[]),5),
  (([(11,true,true),(11,true,true),(11,true,true),(11,true,true),(11,true,true)],[(10,true,false),(11,false,false)]),1),
  (([(10,true,false),(11,false,false),(11,true,true),(11,true,true),(11,true,true),(11,true,true),(11,true,true)],[]),1),
  (([(11,false,false),(11,false,false),(11,true,false),(11,true,false),(11,true,false)],[(10,false,true),(11,true,true)]),5),
  (([(10,false,true),(11,false,false),(11,false,false),(11,true,false),(11,true,false),(11,true,false),(11,true,true)],[]),5),
  (([(10,false,false),(11,false,true),(11,false,true),(11,true,false),(11,true,false),(11,true,true),(11,true,true)],[]),10),
  (([(10,false,false),(11,false,false),(11,false,true),(11,true,false),(11,true,true),(11,true,true),(11,true,true)],[]),10),
  (([(10,false,false),(11,false,false),(11,false,false),(11,true,true),(11,true,true),(11,true,true),(11,true,true)],[]),5),
  (([(10,false,true),(11,false,true),(11,false,true),(11,true,false),(11,true,false),(11,true,false),(11,true,true)],[]),5),
  (([(10,false,true),(11,false,false),(11,false,true),(11,true,false),(11,true,false),(11,true,true),(11,true,true)],[]),20),
  (([(11,false,true),(11,false,true),(11,true,true),(11,true,true),(11,true,true)],[(10,false,false),(11,true,false)]),5),
  (([(10,false,false),(11,false,true),(11,false,true),(11,true,false),(11,true,true),(11,true,true),(11,true,true)],[]),5),
  (([(11,false,false),(11,false,false),(11,false,false),(11,true,false),(11,true,false)],[(10,true,true),(11,true,true)]),5),
  (([(10,true,true),(11,false,false),(11,false,false),(11,false,false),(11,true,false),(11,true,false),(11,true,true)],[]),5),
  (([(10,true,false),(11,false,false),(11,false,true),(11,false,true),(11,true,false),(11,true,true),(11,true,true)],[]),20),
  (([(10,true,false),(11,false,false),(11,false,false),(11,false,true),(11,true,true),(11,true,true),(11,true,true)],[]),5),
  (([(10,true,true),(11,false,true),(11,false,true),(11,false,true),(11,true,false),(11,true,false),(11,true,false)],[]),5),
  (([(10,true,true),(11,false,false),(11,false,true),(11,false,true),(11,true,false),(11,true,false),(11,true,true)],[]),10),
  (([(10,true,true),(11,false,false),(11,false,false),(11,false,true),(11,true,false),(11,true,true),(11,true,true)],[]),10),
  (([(11,false,true),(11,false,true),(11,false,true),(11,true,true),(11,true,true)],[(10,true,false),(11,true,false)]),5),
  (([(10,true,false),(11,false,true),(11,false,true),(11,false,true),(11,true,false),(11,true,true),(11,true,true)],[]),5)]

theorem bandTypes1CellEq11 : diagram capRoute true true = bandTypes1Cell11 :=
  readList (eq := sameEntry) readEntry (by decide +kernel)

end Petals.Braid.Numeric
namespace Petals.Braid.Numeric

def bandTypes2Cell00 : Tally := [
  (([(8,true,false),(8,true,false),(8,true,false),(8,true,false),(8,true,false)],[(8,false,false),(8,false,true)]),1),
  (([(8,false,false),(8,false,true),(8,true,false),(8,true,false),(8,true,false),(8,true,false),(8,true,false)],[]),1),
  (([(8,true,false),(8,true,false),(8,true,false),(8,true,true),(8,true,true)],[(8,false,false),(8,false,true)]),5),
  (([(8,false,false),(8,false,true),(8,true,false),(8,true,false),(8,true,false),(8,true,true),(8,true,true)],[]),5),
  (([(8,true,false),(8,true,false),(8,true,true),(8,true,true),(8,true,true)],[(8,false,false),(8,false,false)]),5),
  (([(8,false,false),(8,false,false),(8,true,false),(8,true,false),(8,true,true),(8,true,true),(8,true,true)],[]),5),
  (([(8,false,false),(8,false,false),(8,false,false),(8,false,false),(8,true,false),(8,true,false),(8,true,true)],[]),5),
  (([(8,false,false),(8,false,true),(8,false,true),(8,false,true),(8,true,false),(8,true,false),(8,true,false)],[]),15),
  (([(8,false,false),(8,false,false),(8,false,true),(8,false,true),(8,true,false),(8,true,false),(8,true,true)],[]),45),
  (([(8,false,false),(8,false,false),(8,false,false),(8,false,true),(8,true,false),(8,true,true),(8,true,true)],[]),40),
  (([(8,false,false),(8,false,false),(8,false,false),(8,false,true),(8,true,false),(8,true,false),(8,true,false)],[]),5),
  (([(8,false,false),(8,false,false),(8,false,false),(8,false,false),(8,false,false)],[(8,true,false),(8,true,true)]),1),
  (([(8,false,false),(8,false,false),(8,false,false),(8,false,false),(8,false,false),(8,true,false),(8,true,true)],[]),1),
  (([(8,false,false),(8,false,false),(8,false,false),(8,false,true),(8,false,true)],[(8,true,false),(8,true,true)]),5),
  (([(8,false,false),(8,false,false),(8,false,false),(8,false,true),(8,false,true),(8,true,false),(8,true,true)],[]),5),
  (([(8,false,false),(8,false,false),(8,false,true),(8,false,true),(8,false,true)],[(8,true,false),(8,true,false)]),5),
  (([(8,false,false),(8,false,false),(8,false,true),(8,false,true),(8,false,true),(8,true,false),(8,true,false)],[]),5)]

theorem bandTypes2CellEq00 : diagram (leafRoute 8) false false = bandTypes2Cell00 :=
  readList (eq := sameEntry) readEntry (by decide +kernel)

def bandTypes2Cell01 : Tally := [
  (([(8,true,false),(8,true,false),(8,true,false),(8,true,true),(8,true,true)],[(8,false,true),(8,false,true)]),5),
  (([(8,false,true),(8,false,true),(8,true,false),(8,true,false),(8,true,false),(8,true,true),(8,true,true)],[]),5),
  (([(8,true,false),(8,true,false),(8,true,true),(8,true,true),(8,true,true)],[(8,false,false),(8,false,true)]),5),
  (([(8,false,false),(8,false,true),(8,true,false),(8,true,false),(8,true,true),(8,true,true),(8,true,true)],[]),5),
  (([(8,false,true),(8,true,true),(8,true,true),(8,true,true),(8,true,true)],[(8,false,false),(8,true,false)]),5),
  (([(8,true,false),(8,true,true),(8,true,true),(8,true,true),(8,true,true)],[(8,false,false),(8,false,true)]),5),
  (([(8,false,false),(8,false,true),(8,true,false),(8,true,true),(8,true,true),(8,true,true),(8,true,true)],[]),5),
  (([(8,true,true),(8,true,true),(8,true,true),(8,true,true),(8,true,true)],[(8,false,false),(8,false,false)]),1),
  (([(8,false,false),(8,false,false),(8,true,true),(8,true,true),(8,true,true),(8,true,true),(8,true,true)],[]),1),
  (([(8,false,false),(8,false,false),(8,false,true),(8,false,true),(8,true,false),(8,true,true),(8,true,true)],[]),45),
  (([(8,false,false),(8,false,true),(8,false,true),(8,false,true),(8,true,false),(8,true,false),(8,true,true)],[]),40),
  (([(8,false,false),(8,false,false),(8,false,false),(8,false,true),(8,true,true),(8,true,true),(8,true,true)],[]),15),
  (([(8,false,true),(8,false,true),(8,false,true),(8,false,true),(8,true,true)],[(8,true,false),(8,true,false)]),10),
  (([(8,false,true),(8,false,true),(8,false,true),(8,false,true),(8,true,false),(8,true,false),(8,true,true)],[]),10),
  (([(8,false,true),(8,false,true),(8,false,true),(8,true,true),(8,true,true)],[(8,false,false),(8,true,false)]),35),
  (([(8,false,false),(8,false,true),(8,false,true),(8,false,true),(8,true,false),(8,true,true),(8,true,true)],[]),35),
  (([(8,false,true),(8,false,true),(8,true,true),(8,true,true),(8,true,true)],[(8,false,false),(8,false,false)]),15),
  (([(8,false,false),(8,false,false),(8,false,true),(8,false,true),(8,true,true),(8,true,true),(8,true,true)],[]),15),
  (([(8,false,false),(8,false,false),(8,false,false),(8,false,true),(8,false,true)],[(8,true,true),(8,true,true)]),5),
  (([(8,false,false),(8,false,false),(8,false,false),(8,false,true),(8,false,true),(8,true,true),(8,true,true)],[]),5),
  (([(8,false,false),(8,false,false),(8,false,true),(8,false,true),(8,false,true)],[(8,true,false),(8,true,true)]),5),
  (([(8,false,false),(8,false,false),(8,false,true),(8,false,true),(8,false,true),(8,true,false),(8,true,true)],[]),5),
  (([(8,false,true),(8,false,true),(8,false,true),(8,false,true),(8,true,true)],[(8,false,false),(8,true,false)]),5),
  (([(8,false,false),(8,false,true),(8,false,true),(8,false,true),(8,false,true)],[(8,true,false),(8,true,true)]),5),
  (([(8,false,false),(8,false,true),(8,false,true),(8,false,true),(8,false,true),(8,true,false),(8,true,true)],[]),5),
  (([(8,false,true),(8,false,true),(8,false,true),(8,false,true),(8,false,true)],[(8,true,false),(8,true,false)]),1),
  (([(8,false,true),(8,false,true),(8,false,true),(8,false,true),(8,false,true),(8,true,false),(8,true,false)],[]),1)]

theorem bandTypes2CellEq01 : diagram (leafRoute 8) false true = bandTypes2Cell01 :=
  readList (eq := sameEntry) readEntry (by decide +kernel)

def bandTypes2Cell10 : Tally := [
  (([(8,false,false),(8,false,false),(8,false,false),(8,true,false),(8,true,false),(8,true,false),(8,true,true)],[]),5),
  (([(8,false,false),(8,false,true),(8,false,true),(8,true,false),(8,true,false),(8,true,false),(8,true,true)],[]),40),
  (([(8,false,false),(8,false,false),(8,false,true),(8,true,false),(8,true,false),(8,true,true),(8,true,true)],[]),45),
  (([(8,false,false),(8,false,false),(8,false,false),(8,true,false),(8,true,true),(8,true,true),(8,true,true)],[]),15),
  (([(8,false,false),(8,false,false),(8,false,true),(8,true,false),(8,true,false),(8,true,false),(8,true,false)],[]),5),
  (([(8,false,false),(8,false,false),(8,false,false),(8,false,false)],[(8,true,false),(8,true,false),(8,true,true)]),5),
  (([(8,false,false),(8,false,false),(8,false,false),(8,false,false),(8,true,false),(8,true,false),(8,true,true)],[]),5),
  (([(8,false,false),(8,false,false),(8,false,true),(8,false,true)],[(8,true,false),(8,true,false),(8,true,true)]),30),
  (([(8,false,false),(8,false,false),(8,false,true),(8,false,true),(8,true,false),(8,true,false),(8,true,true)],[]),30),
  (([(8,false,false),(8,false,false),(8,false,false),(8,false,true)],[(8,true,false),(8,true,true),(8,true,true)]),10),
  (([(8,false,false),(8,false,false),(8,false,false),(8,false,true),(8,true,false),(8,true,true),(8,true,true)],[]),10),
  (([(8,false,false),(8,false,true),(8,false,true),(8,false,true)],[(8,true,false),(8,true,false),(8,true,false)]),10),
  (([(8,false,false),(8,false,true),(8,false,true),(8,false,true),(8,true,false),(8,true,false),(8,true,false)],[]),10)]

theorem bandTypes2CellEq10 : diagram (leafRoute 8) true false = bandTypes2Cell10 :=
  readList (eq := sameEntry) readEntry (by decide +kernel)

def bandTypes2Cell11 : Tally := [
  (([(8,false,true),(8,false,true),(8,false,true),(8,true,false),(8,true,false),(8,true,false),(8,true,true)],[]),15),
  (([(8,false,false),(8,false,true),(8,false,true),(8,true,false),(8,true,false),(8,true,true),(8,true,true)],[]),45),
  (([(8,false,false),(8,false,false),(8,false,true),(8,true,false),(8,true,true),(8,true,true),(8,true,true)],[]),40),
  (([(8,false,true),(8,false,true),(8,false,true),(8,true,true),(8,true,true)],[(8,true,false),(8,true,false)]),15),
  (([(8,false,true),(8,false,true),(8,false,true),(8,true,false),(8,true,false),(8,true,true),(8,true,true)],[]),15),
  (([(8,false,true),(8,false,true),(8,true,true),(8,true,true),(8,true,true)],[(8,false,false),(8,true,false)]),35),
  (([(8,false,false),(8,false,true),(8,false,true),(8,true,false),(8,true,true),(8,true,true),(8,true,true)],[]),35),
  (([(8,false,true),(8,true,true),(8,true,true),(8,true,true),(8,true,true)],[(8,false,false),(8,false,false)]),10),
  (([(8,false,false),(8,false,false),(8,false,true),(8,true,true),(8,true,true),(8,true,true),(8,true,true)],[]),10),
  (([(8,false,false),(8,false,false),(8,false,true),(8,false,true)],[(8,true,false),(8,true,true),(8,true,true)]),30),
  (([(8,false,false),(8,false,false),(8,false,true),(8,false,true),(8,true,false),(8,true,true),(8,true,true)],[]),30),
  (([(8,false,false),(8,false,true),(8,false,true),(8,false,true)],[(8,true,false),(8,true,false),(8,true,true)]),10),
  (([(8,false,false),(8,false,true),(8,false,true),(8,false,true),(8,true,false),(8,true,false),(8,true,true)],[]),10),
  (([(8,false,false),(8,false,false),(8,false,false),(8,false,true)],[(8,true,true),(8,true,true),(8,true,true)]),10),
  (([(8,false,false),(8,false,false),(8,false,false),(8,false,true),(8,true,true),(8,true,true),(8,true,true)],[]),10),
  (([(8,false,true),(8,false,true),(8,false,true),(8,false,true)],[(8,true,false),(8,true,false),(8,true,true)]),10),
  (([(8,false,true),(8,false,true),(8,false,true),(8,false,true),(8,true,false),(8,true,false),(8,true,true)],[]),10),
  (([(8,false,true),(8,false,true),(8,false,true),(8,true,true),(8,true,true)],[(8,false,false),(8,true,false)]),20),
  (([(8,false,false),(8,false,true),(8,false,true),(8,false,true)],[(8,true,false),(8,true,true),(8,true,true)]),20),
  (([(8,false,false),(8,false,true),(8,false,true),(8,false,true),(8,true,false),(8,true,true),(8,true,true)],[]),20)]

theorem bandTypes2CellEq11 : diagram (leafRoute 8) true true = bandTypes2Cell11 :=
  readList (eq := sameEntry) readEntry (by decide +kernel)

end Petals.Braid.Numeric
namespace Petals.Braid.Numeric

def bandTypes3Cell00 : Tally := [
  (([(7,true,false),(7,true,false),(7,true,false),(7,true,false),(7,true,false)],[(7,false,false),(7,false,true)]),1),
  (([(7,false,false),(7,false,true),(7,true,false),(7,true,false),(7,true,false),(7,true,false),(7,true,false)],[]),1),
  (([(7,true,false),(7,true,false),(7,true,false),(7,true,true),(7,true,true)],[(7,false,false),(7,false,true)]),5),
  (([(7,false,false),(7,false,true),(7,true,false),(7,true,false),(7,true,false),(7,true,true),(7,true,true)],[]),5),
  (([(7,true,false),(7,true,false),(7,true,true),(7,true,true),(7,true,true)],[(7,false,false),(7,false,false)]),5),
  (([(7,false,false),(7,false,false),(7,true,false),(7,true,false),(7,true,true),(7,true,true),(7,true,true)],[]),5),
  (([(7,false,false),(7,false,false),(7,false,false),(7,false,false),(7,true,false),(7,true,false),(7,true,true)],[]),5),
  (([(7,false,false),(7,false,true),(7,false,true),(7,false,true),(7,true,false),(7,true,false),(7,true,false)],[]),15),
  (([(7,false,false),(7,false,false),(7,false,true),(7,false,true),(7,true,false),(7,true,false),(7,true,true)],[]),45),
  (([(7,false,false),(7,false,false),(7,false,false),(7,false,true),(7,true,false),(7,true,true),(7,true,true)],[]),40),
  (([(7,false,false),(7,false,false),(7,false,false),(7,false,true),(7,true,false),(7,true,false),(7,true,false)],[]),5),
  (([(7,false,false),(7,false,false),(7,false,false),(7,false,false),(7,false,false)],[(7,true,false),(7,true,true)]),1),
  (([(7,false,false),(7,false,false),(7,false,false),(7,false,false),(7,false,false),(7,true,false),(7,true,true)],[]),1),
  (([(7,false,false),(7,false,false),(7,false,false),(7,false,true),(7,false,true)],[(7,true,false),(7,true,true)]),5),
  (([(7,false,false),(7,false,false),(7,false,false),(7,false,true),(7,false,true),(7,true,false),(7,true,true)],[]),5),
  (([(7,false,false),(7,false,false),(7,false,true),(7,false,true),(7,false,true)],[(7,true,false),(7,true,false)]),5),
  (([(7,false,false),(7,false,false),(7,false,true),(7,false,true),(7,false,true),(7,true,false),(7,true,false)],[]),5)]

theorem bandTypes3CellEq00 : diagram (leafRoute 7) false false = bandTypes3Cell00 :=
  readList (eq := sameEntry) readEntry (by decide +kernel)

def bandTypes3Cell01 : Tally := [
  (([(7,true,false),(7,true,false),(7,true,false),(7,true,true),(7,true,true)],[(7,false,true),(7,false,true)]),5),
  (([(7,false,true),(7,false,true),(7,true,false),(7,true,false),(7,true,false),(7,true,true),(7,true,true)],[]),5),
  (([(7,true,false),(7,true,false),(7,true,true),(7,true,true),(7,true,true)],[(7,false,false),(7,false,true)]),5),
  (([(7,false,false),(7,false,true),(7,true,false),(7,true,false),(7,true,true),(7,true,true),(7,true,true)],[]),5),
  (([(7,false,true),(7,true,true),(7,true,true),(7,true,true),(7,true,true)],[(7,false,false),(7,true,false)]),5),
  (([(7,true,false),(7,true,true),(7,true,true),(7,true,true),(7,true,true)],[(7,false,false),(7,false,true)]),5),
  (([(7,false,false),(7,false,true),(7,true,false),(7,true,true),(7,true,true),(7,true,true),(7,true,true)],[]),5),
  (([(7,true,true),(7,true,true),(7,true,true),(7,true,true),(7,true,true)],[(7,false,false),(7,false,false)]),1),
  (([(7,false,false),(7,false,false),(7,true,true),(7,true,true),(7,true,true),(7,true,true),(7,true,true)],[]),1),
  (([(7,false,false),(7,false,false),(7,false,true),(7,false,true),(7,true,false),(7,true,true),(7,true,true)],[]),45),
  (([(7,false,false),(7,false,true),(7,false,true),(7,false,true),(7,true,false),(7,true,false),(7,true,true)],[]),40),
  (([(7,false,false),(7,false,false),(7,false,false),(7,false,true),(7,true,true),(7,true,true),(7,true,true)],[]),15),
  (([(7,false,true),(7,false,true),(7,false,true),(7,false,true),(7,true,true)],[(7,true,false),(7,true,false)]),10),
  (([(7,false,true),(7,false,true),(7,false,true),(7,false,true),(7,true,false),(7,true,false),(7,true,true)],[]),10),
  (([(7,false,true),(7,false,true),(7,false,true),(7,true,true),(7,true,true)],[(7,false,false),(7,true,false)]),35),
  (([(7,false,false),(7,false,true),(7,false,true),(7,false,true),(7,true,false),(7,true,true),(7,true,true)],[]),35),
  (([(7,false,true),(7,false,true),(7,true,true),(7,true,true),(7,true,true)],[(7,false,false),(7,false,false)]),15),
  (([(7,false,false),(7,false,false),(7,false,true),(7,false,true),(7,true,true),(7,true,true),(7,true,true)],[]),15),
  (([(7,false,false),(7,false,false),(7,false,false),(7,false,true),(7,false,true)],[(7,true,true),(7,true,true)]),5),
  (([(7,false,false),(7,false,false),(7,false,false),(7,false,true),(7,false,true),(7,true,true),(7,true,true)],[]),5),
  (([(7,false,false),(7,false,false),(7,false,true),(7,false,true),(7,false,true)],[(7,true,false),(7,true,true)]),5),
  (([(7,false,false),(7,false,false),(7,false,true),(7,false,true),(7,false,true),(7,true,false),(7,true,true)],[]),5),
  (([(7,false,true),(7,false,true),(7,false,true),(7,false,true),(7,true,true)],[(7,false,false),(7,true,false)]),5),
  (([(7,false,false),(7,false,true),(7,false,true),(7,false,true),(7,false,true)],[(7,true,false),(7,true,true)]),5),
  (([(7,false,false),(7,false,true),(7,false,true),(7,false,true),(7,false,true),(7,true,false),(7,true,true)],[]),5),
  (([(7,false,true),(7,false,true),(7,false,true),(7,false,true),(7,false,true)],[(7,true,false),(7,true,false)]),1),
  (([(7,false,true),(7,false,true),(7,false,true),(7,false,true),(7,false,true),(7,true,false),(7,true,false)],[]),1)]

theorem bandTypes3CellEq01 : diagram (leafRoute 7) false true = bandTypes3Cell01 :=
  readList (eq := sameEntry) readEntry (by decide +kernel)

def bandTypes3Cell10 : Tally := [
  (([(7,false,false),(7,false,false),(7,false,false),(7,true,false),(7,true,false),(7,true,false),(7,true,true)],[]),5),
  (([(7,false,false),(7,false,true),(7,false,true),(7,true,false),(7,true,false),(7,true,false),(7,true,true)],[]),40),
  (([(7,false,false),(7,false,false),(7,false,true),(7,true,false),(7,true,false),(7,true,true),(7,true,true)],[]),45),
  (([(7,false,false),(7,false,false),(7,false,false),(7,true,false),(7,true,true),(7,true,true),(7,true,true)],[]),15),
  (([(7,false,false),(7,false,false),(7,false,true),(7,true,false),(7,true,false),(7,true,false),(7,true,false)],[]),5),
  (([(7,false,false),(7,false,false),(7,false,false),(7,false,false)],[(7,true,false),(7,true,false),(7,true,true)]),5),
  (([(7,false,false),(7,false,false),(7,false,false),(7,false,false),(7,true,false),(7,true,false),(7,true,true)],[]),5),
  (([(7,false,false),(7,false,false),(7,false,true),(7,false,true)],[(7,true,false),(7,true,false),(7,true,true)]),30),
  (([(7,false,false),(7,false,false),(7,false,true),(7,false,true),(7,true,false),(7,true,false),(7,true,true)],[]),30),
  (([(7,false,false),(7,false,false),(7,false,false),(7,false,true)],[(7,true,false),(7,true,true),(7,true,true)]),10),
  (([(7,false,false),(7,false,false),(7,false,false),(7,false,true),(7,true,false),(7,true,true),(7,true,true)],[]),10),
  (([(7,false,false),(7,false,true),(7,false,true),(7,false,true)],[(7,true,false),(7,true,false),(7,true,false)]),10),
  (([(7,false,false),(7,false,true),(7,false,true),(7,false,true),(7,true,false),(7,true,false),(7,true,false)],[]),10)]

theorem bandTypes3CellEq10 : diagram (leafRoute 7) true false = bandTypes3Cell10 :=
  readList (eq := sameEntry) readEntry (by decide +kernel)

def bandTypes3Cell11 : Tally := [
  (([(7,false,true),(7,false,true),(7,false,true),(7,true,false),(7,true,false),(7,true,false),(7,true,true)],[]),15),
  (([(7,false,false),(7,false,true),(7,false,true),(7,true,false),(7,true,false),(7,true,true),(7,true,true)],[]),45),
  (([(7,false,false),(7,false,false),(7,false,true),(7,true,false),(7,true,true),(7,true,true),(7,true,true)],[]),40),
  (([(7,false,true),(7,false,true),(7,false,true),(7,true,true),(7,true,true)],[(7,true,false),(7,true,false)]),15),
  (([(7,false,true),(7,false,true),(7,false,true),(7,true,false),(7,true,false),(7,true,true),(7,true,true)],[]),15),
  (([(7,false,true),(7,false,true),(7,true,true),(7,true,true),(7,true,true)],[(7,false,false),(7,true,false)]),35),
  (([(7,false,false),(7,false,true),(7,false,true),(7,true,false),(7,true,true),(7,true,true),(7,true,true)],[]),35),
  (([(7,false,true),(7,true,true),(7,true,true),(7,true,true),(7,true,true)],[(7,false,false),(7,false,false)]),10),
  (([(7,false,false),(7,false,false),(7,false,true),(7,true,true),(7,true,true),(7,true,true),(7,true,true)],[]),10),
  (([(7,false,false),(7,false,false),(7,false,true),(7,false,true)],[(7,true,false),(7,true,true),(7,true,true)]),30),
  (([(7,false,false),(7,false,false),(7,false,true),(7,false,true),(7,true,false),(7,true,true),(7,true,true)],[]),30),
  (([(7,false,false),(7,false,true),(7,false,true),(7,false,true)],[(7,true,false),(7,true,false),(7,true,true)]),10),
  (([(7,false,false),(7,false,true),(7,false,true),(7,false,true),(7,true,false),(7,true,false),(7,true,true)],[]),10),
  (([(7,false,false),(7,false,false),(7,false,false),(7,false,true)],[(7,true,true),(7,true,true),(7,true,true)]),10),
  (([(7,false,false),(7,false,false),(7,false,false),(7,false,true),(7,true,true),(7,true,true),(7,true,true)],[]),10),
  (([(7,false,true),(7,false,true),(7,false,true),(7,false,true)],[(7,true,false),(7,true,false),(7,true,true)]),10),
  (([(7,false,true),(7,false,true),(7,false,true),(7,false,true),(7,true,false),(7,true,false),(7,true,true)],[]),10),
  (([(7,false,true),(7,false,true),(7,false,true),(7,true,true),(7,true,true)],[(7,false,false),(7,true,false)]),20),
  (([(7,false,false),(7,false,true),(7,false,true),(7,false,true)],[(7,true,false),(7,true,true),(7,true,true)]),20),
  (([(7,false,false),(7,false,true),(7,false,true),(7,false,true),(7,true,false),(7,true,true),(7,true,true)],[]),20)]

theorem bandTypes3CellEq11 : diagram (leafRoute 7) true true = bandTypes3Cell11 :=
  readList (eq := sameEntry) readEntry (by decide +kernel)

end Petals.Braid.Numeric
namespace Petals.Braid.Numeric

def capInCoefficients6 : Polys := table
  [77532450242932681911591886257405441173428741722620718234190264801,
   144665740039318865629525517678939261414354241411076049909619798375,
   159478885897238117176588933300016358811249793891150688945107074650,
   115149154772369362559704075260420240752666178860321876815021540350,
   53385917411562761090802438232740013776817159101809181242112383925,
   12968887245462934112603342319669656239530392219599462846035189675,
   0,
   0]
  [0,
   34559037898590448836424446172558557082948136051512585526779028535,
   79863562867995441249647788366992507791034249580211146443180992745,
   100889742304324756398374943100071395948179820358404652649008337590,
   82551271934937758101371606353354970098642324762680395654261512130,
   43750089953994863432777095474171411866046961277034841642783128035,
   12674925801227696501700815307762882719670084808228147331465530245,
   0]
  [0,
   64910888574898668024274806018864233059445838450939959410435430205,
   150004605039375414832509620661728729480654739471007874335822470435,
   189497255111183830806446555146864627183449310086950422121043073170,
   155052823808600854319782136192120958293088273137891119638785399190,
   82174082000742930006568352929830661221157242745157245603773948705,
   23806817157145342792575106873636133179546277008326033700729582935,
   0]
  [0,
   0,
   28933148007863773125905103535787852282870848282215209981923959675,
   79739442948619058588294466650008179405624896945575344472553537325,
   115149154772369362559704075260420240752666178860321876815021540350,
   106771834823125522181604876465480027553634318203618362484224767850,
   64844436227314670563016711598348281197651961097997314230175948375,
   23267195968241339053571722872511883963211116679630358200863249049]

theorem capInCheck6 : Matches (paths capIn 6) capInCoefficients6 :=
  certify (start capIn) 6 (by intro a b; cases a <;> cases b <;> rfl)

def capInCoefficients12 : Polys := table
  [6011280840672832086369092624074632638730497439176089027331989498644342000424009068674466439939788461085089735062574363562499569601,
   24675836441202153222300555608122418960489091883878606454987456275270306680695281585202907170806462167765693354169509087081654896425,
   56025783573413424996711335896724072678874285206102922790948648280155528949551122481426257386002167585285514370278721678885719155375,
   89075442170932567588514685252277143524090031393861843335153001768521996409742723463798322298742154077710379355722385634237717634175,
   108012877120227669886968277375325597721665918824895495731052005141989309212743938055157870612273074374933640367010874300446078009450,
   103749149088417861513886732505731429573072700901932389620527914379865725535792515597263006261817233665361169667716136019692790565850,
   80096878645234532844624605084936533968181666960946415894825356628386479689154552306218023618520276108039353434871664550836419176350,
   49614660126080308469603899764766344772391787570169015655500008776568676669630475856414541444040085314864427442207416408947691654750,
   24207646261816186207639511047618139923130395188429166814168091040274535003016361802545734324924903201227894149667513858717906814725,
   8910401440321455209557568686615519992154792741221709069271219202999240592284111855616849965304331504554660244430776498505816396525,
   2251292820672365202062918898202179137535388715633951486579079480114893034440499830776633762078566356655158504519105299653738771075,
   301749641030211705851912556938137481810461505339737600498084607222662563715571917741770207262306768997080944087942295907478369075,
   0,
   0]
  [0,
   2679446886316088805876558953694737254944245714632038967672010670030665927434073860255006066407175282078701243404728899225185096535,
   12191428265461927949782019303396242488164753071344749365568785843144024928184489819928857444028042440582995111608726478743695825495,
   29953609927224083582580914320365153261899111540344217873820659365123087429500984838254815074330457597258077118770675796990075223465,
   50978465515679808434594311113126833374539708058812118367454112170751984451455329846866666123150993145187417914490701142508396531505,
   65784877590948440907671429696361189920584369283128552461182223446846021674780926302305068131592671815605428269576267294361894003910,
   67040121750763163652557662473571381150965315401208593224051268319316010174314813434402646707577910142665062124014999586778548736870,
   54854410317602263813107335087215672272297057969156880567734002279747295324852499584575523695943832305893872226422352586781229115090,
   36037639805447547317202892782631620447003264700238300411312776132525354218186599837086937423915137620544350732185408861601814088130,
   18696940284267597801828992338325165184703300680555102848986817056157248574812943953575624658735527065139041618408169110344696282035,
   7355064149157181679641222035713381652104477632115811718390164607089791954076611028023515757917683311633899641661685010773152630995,
   2004220017952170801437456990520198139610771563076440102621968154828103883841087640361212236516856192671403653513589269307604310965,
   294909982500083184091261018570138002593304084017203203170785953562640184651968634725147482277464450328948166921203265760276987005,
   0]
  [0,
   5032700238657878480423327265019486867105087313309155827490037492982694551330040499085267776075304852449325914058052432421303714205,
   22898682655183123871654087435462222760937186916515979579653235363073742191057213501921693463267062636316872152061012608132825558685,
   56260693428659465543087459755525682635527468707211215887724211803498223584505431932977253921904067127131046683412630879906736445795,
   95750856968809653809804007120223851057640320052051329379269701853512232778596825747482856636473982630378977422860254557847994432315,
   123561161388511002024064554989072078025371421359039254241965005557112686118726118125664408468841828497376236130074633077806843691330,
   125918837375646888966626066568965343926549909099209806076756334129187741240768067006176831033549228828719865519762617299164395787810,
   103030892422872678294800841243146055574279486389567309145542283014404292430827626469288012365180328360963747137990907929023413305670,
   67688088678219496406427096204294624221205627870715546152752038211121505196730835125885093669990271087086765532303872979832549687190,
   35117731316621187175407244409655869060362536728359753705702399631219607409827585230170564935990541262896998221373334545123685650705,
   13814729184536883898117667102427432277464936615440771818225045570915414469103417708080145502036220224235754180284079081607771555185,
   3764448033727841396401516370514106929710492399378618941556826977183410957379720651198198853597434973589408449315948548808775208295,
   553917880175390856934641898090804513759144799929610763362066152145148787296695366697332074939195534326951525124754080074805378815,
   0]
  [0,
   0,
   2243257858291104838390959600738401723680826534898055132271586934115482425517752871382082470073314742524153941288137189734695899675,
   11205156714682684999342267179344814535774857041220584558189729656031105789910224496285251477200433517057102874055744335777143831075,
   29691814056977522529504895084092381174696677131287281111717667256173998803247574487932774099580718025903459785240795211412572544725,
   54006438560113834943484138687662798860832959412447747865526002570994654606371969027578935306136537187466820183505437150223039004725,
   74106535063155615367061951789808163980766214929951706871805653128475518239851796855187861615583738332400835476940097156923421832750,
   80096878645234532844624605084936533968181666960946415894825356628386479689154552306218023618520276108039353434871664550836419176350,
   69460524176512431857445459670672882681348502598236621917700012287196147337482666198980358021656119440810198419090382972526768316650,
   48415292523632372415279022095236279846260790376858333628336182080549070006032723605091468649849806402455788299335027717435813629450,
   26731204320964365628672706059846559976464378223665127207813657608997721776852335566850549895912994513663980733292329495517449189575,
   11256464103361826010314594491010895687676943578169757432895397400574465172202499153883168810392831783275792522595526498268693855375,
   3319246051332328764371038126319512299915076558737113605478930679449288200871291095159472279885374458967890384967365254982262059825,
   541362408224546023132428097375022664084406891338953791523528863993642973912243948959444104645806881980145128776103902520599404401]

theorem capInCheck12 : Matches (paths capIn 12) capInCoefficients12 :=
  certify capInCheck6 6 (by intro a b; cases a <;> cases b <;> rfl)

def capInCoefficients18 : Polys := table
  [466069332675760896443227138397851385419801996733809030874940657612198646813496293917333303613942754629553574756306070434936707763737751607467919234098643995764884583021003708221413436306719914401,
   2956729730760387924040688913979888004390826812116713372258040107122648582943010042079477087809801513851732400516884837618016907706943814138058422007887049820035503564320718634410931645652057274475,
   10065522601982708143311372088559530923033641853392783847072343383310383346912410109879738134056983294990787943597865619333819966299775102216295852112187857437408732747605111754779915744745088998600,
   23919551190445449898853073214262107013312967077481827105296791834816800364570391889549237862390675850831269361268637454614332907983065472729572989423678172662274700669249288511971112802668703683000,
   43885851699321629267785501630683096097212529540719904630217994099098269869848477306099723100804865333023774024323616283426032577820907050019029745199251726272609108840464744967239311753535832033100,
   65425747006980377146244042120162040160068056827223190641012482185961355910645055527203404939636539415536871991117705993885036920882326109527387722823313094446328175948274163198633249396553703548900,
   81602743936591632271276740428756610701652384624650538686318962897142604790218146566033371783497033314381245489903151754838844951216730193989719124011303915250761595364078813614690366240675890450200,
   86638410640975503612678981928575982935702878484103142324748373376995566377078894831516490249107082115256887516713935615893040010304741100694287601705133039505565911969378306232592750169195927884200,
   79070291537517736588690832464392932681908316104396468382577064598445216021215058107260681016712046260405610171459556812279484445970366309508795286592635104525266194669747576550562854767806434797750,
   62296405481516225301800837154871937656594542094827596127056241416239203460734746607330823294660445319244157741407755448536939489037502963818113727400541529745702397085671685128360732796438038366450,
   42350334014247998350603150917729828891120599381172478985362063591506446653056768865126327726579975110473459357677254310032104408412226782658972375285866006216230137202308608365808844843450270351800,
   24712851372741279596322673049965386607376265007480179301065944103720501423412266652540497383689588649331538357953460608654771554905608719749771723547568449005217492131201427181004620410783389475400,
   12244337878977096200959110458506208501436799967830054205931819705765256744084475356036117306199659715277529171467511145940470401553736030514495205863533374795223622663222387640491373478116924409900,
   5055794271075228670492993479063172100436787605870909331652452432119077539955111832168946354940195340020548047478653726055825898435010623453316343651463773670280420535728600825038413906877894626500,
   1686646429067545633272514504311546515748505447889761714932620721041046939976921511997840025474509909417200767082379787040671529925522270222185992402000010004022716417707856440908773693731154983400,
   430828177199602617074018100029320159689030466373684099426664355199041240852715627987936598148200817659211203770002531608933173402556494273868820718715675399556011422346061332360719377660726416600,
   75861413665757116280943287518774320433840783198546990039731152690650945914013901558681190943920366727582496175847800134535024773711586752126065821563958328851569014695321851462254376388598261425,
   7020868031196413141365860258908640454326053163463848246722473584167296409923397117483661584274013242008424115588413807447425119960373197983627559723439714807078524880494092503059959092064759675,
   0,
   0]
  [0,
   207744082391883057669615721518485747723182426858593441292246001355961194143342938898514038976330908556563778759964029421156647701444424943774207299074124542209849387602826301184353615770397564535,
   1410380305428168828242363768666275945839130902992662375854379037478724192543453457534952021313895420851305791577310428458466685114355115052845529417200097976450575072132417003613970328738270258245,
   5079767968245669165409464053607776628188074952958550986208671762656371660811296215752295512226330123063724871520385444124626661238715796312917796246386590648832259487365947493098556841544452246840,
   12685883901762115109630172886536034201988562540759411882080963142457839375142874702384958220327862456762401309303317023690038016846418520021653921995021009265772999103090952133889673472378334375880,
   24352519697138957209517719505165224960321494516274531569435548947112672362122707641744141055033586313618550449764041999689057373902291075077821552963420644309623473739652549049105363033816455776660,
   37872263977639027134202657111966213522333323377920909533919881539170894000560976092341707334192435386722331627279325940004744902665226913300491474327036426691453581024188016091943258432554553446620,
   49174977484348855939185949922416898862117412671858855813277858734161639836338490536550818275699682538065796112633733927987627053127631628808293518309869565233123435714427352470053099883637269236840,
   54279438974189778111609717199597999635330950701421790195265010972516630513593350639279852344134370913052804302863614584805088219718499959314901990425454628096231550997463057947796372988394891089880,
   51462106164507875159511207043369558444793344234357205391487258246421144725718536754947536925426884697308765117410705507991621331236769822454777507014447676349210610996250847057643263203426605456410,
   42107970773841689478871721458070611477906164161261976282393859107999462452684320149392677723588731896982959637624188277803968686930204108744403569927173462058733118240526554818208866419574088445870,
   29734840927374001868574681288803370659589946218026716029389295013988274444275168653127957481606667848207184951346045999127969121585814955874995316377647864340951219471473922654709161701291495424840,
   18035490244842328334409324845370325145743993442648039652802026768868468355893688309285128760939066396039002587541123521489844693104332657360827287022908117818145236339539307471048057656512290189880,
   9299477816067171618699071174769694425607089649607749929653410940332097420853772226694700677988690882628560914068078328731354554551153669143334300663717822778490796819595809117879916129855774500660,
   4003452786811859826745822270813517066073990249220824334998316429762447901177638423021687401557144715648732979847888113827969944179077181543008712055208899696194839876940348777960586209006841146620,
   1396256002898581605701603310911439070334456600673024205421356319100157098783401862619239161137703139280095285591188812938451102529945903582921569259576538576460083314627235363380106487114771410840,
   374318859393739376939184586031776575939728072556006223348435106571889958986159057977010923967629126574984517676804439050479462414021175032047050002065112165564863085689217518210016426457413075880,
   69580505784795488102215117188659945473567389546432157771667048782716431589285648155819191287036704581932371527519373128005281757636230897236605880874071661901649010063816254339722520784947562535,
   6861728355820059316618213545707874647820254951104305644396283460864034749745685361579117274860795244193528851745249075320153738157768771864210191694570873868604463135413566528148562008651608245,
   0]
  [0,
   390197580841337396623764564556434999934329596884587165481730659235695178403101820117326687826198068206709879354118338395173979139271339023853751861115521791234285783332601994971173613313775198205,
   2649062138897489576054498630263842154007064831449258530077185686122525218905430156411557982973826183255294605844062562194216884476507227792312853576911487174754112199144641929925307936529783446935,
   9541129401249411996712880517266154113247839531955280578241906841447460128328324018197160552372329659951723622578084076860240507595133905700680058156589487710083313221334897548486984871765149730920,
   23827399328583952066747985296231539452750944299731953301332403394617123510631644702259557778236923770478545796793820926457973469045560311882535064035960251519226816557900843033920436584966868940440,
   45740384822561432516989568641639937966411165900762189758746069909102430004159721627925091964127329804878392178904352871153330523175876186890079981420506897534746330525841101622987392397440933999580,
   71133991471213453861619580471103065009054074010198804558241703860037749515947041479507221669330551541842788862427837671523467141768120605986751195941679628899974517199569145073138840396842302627060,
   92363435970823435027310338079843903091971472859973769719374162002261423545938997132426809725070878677434905815712692644336269384470291913414379349271297672473706227857171816187741873833846725100920,
   101950946247417085069513408406423758897350942546979204609000302164066960582667153792892522672297912932192017583688191101257075824839926580963529988394651048343437442572467555730335450743301944922440,
   96659260274436711679597932836040049182183219750035322201010756646982816001466707071611908682472779962687090438010404958372684463269994222620917164691696040993846384235783398330307838005085288948830,
   79089753801491348839844185505855394665758453264963161426792284181049167294487728435411458164769269661776931970137300895097767513766655199134047350549595685269563577023110969055834599337035202954810,
   55849788176766157786292329364693830169646589262630186309212206319043515183354975924199540051649608670874812894867595584129709046893660870780598966248706181290288512020020979617251166552213000944920,
   33875355590393369081252730805757021339709998643029666937662526614899847659415547406167037585948556336605684143406238840987040233609545316660269991039410055795289371193934739724650564047632538222440,
   17466845289350448014007392320406411276392599190978963443493718441141639108637000819521492548743071513333770409308752563746818402491341400565440056057194310667831177744289168535495381304646411611580,
   7519528712638477281459448460943709920113823789973264824797813023223010527415310393850407704811894759164799855637370505706053159230322746743853514624180864328132862715494888761295012696190577727060,
   2622533014146201584953687746474552668936695027172217646291897824837537873523702499359410142991274804012075645970839111982156514747135309319246706923117899003134147334245719659555417567169035062920,
   703068466341222689371231513974206197164309555416374268845777394466121260759886618404995330288426529743231101400361347291976295826085142638469523928333782202551266875606405636643834449747477040440,
   130690341300449421651597158831509563401490590886957067915968533765832287824599267504919088552471717710089249925596275637992778756016850861511788252812285146458434068678878199892392857167946072205,
   12888115868353643296251748635689266643239225774249355447006009223008697671342376397139162791473482557376633195975714452959187115702895198390208353294426265216313943483413505308587125122133496935,
   0]
  [0,
   0,
   173925278280022819061216994939993412022989812477453727779884712183685210761353531887028063988811853755984258853934402212824523982761400831650495412228649989413853150842395213788878332097179839675,
   1258190325247838517913921511069941365379205231674097980884042922913797918364051263734967266757122911873848492949733202416727495787471887777036981514023482179676091593450638969347489468093136124825,
   4783910238089089979770614642852421402662593415496365421059358366963360072914078377909847572478135170166253872253727490922866581596613094545914597884735634532454940133849857702394222560533740736600,
   12538814771234751219367286180195170313489294154491401322919426885456648534242422087457063743087104380863935435521033223836009307948830585719722784342643350363602602525847069990639803358153094866600,
   25163748848838606594709246969293092369256944933547381015774031609985136888709636741232078822937130544437258458122194613032706508031663888279764508778197344017818529210874678153320480537136039826500,
   40801371968295816135638370214378305350826192312325269343159481448571302395109073283016685891748516657190622744951575877419422475608365096994859562005651957625380797682039406807345183120337945225100,
   55133534044257138662613897590911989140901831762611090570294419421724451330868387620055948340340870436981655692454322664659207279284835245896364837448721025139905580344149831238922659198579226835400,
   63256233230014189270952665971514346145526652883517174706061651678756172816972046485808544813369637008324488137167645449823587556776293047607036229274108083620212955735798061240450283814245147838200,
   62296405481516225301800837154871937656594542094827596127056241416239203460734746607330823294660445319244157741407755448536939489037502963818113727400541529745702397085671685128360732796438038366450,
   52937917517809997938253938647162286113900749226465598731702579489383058316320961081407909658224968888091824197096567887540130510515283478323715469107332507770287671502885760457261056054312837939750,
   38834480728593439365649914792802750383019845011754567473103626448703645093933561882563638745797925020378131705355438099314641014851670845321069851289036134151056059063316528427292974931231040604200,
   24488675757954192401918220917012417002873599935660108411863639411530513488168950712072234612399319430555058342935022291880940803107472061028990411727066749590447245326444775280982746956233848819800,
   13145065104795594543281783045564247461135647775264364262296376323509601603883290763639260522844507884053424923444499687745147335931027620978622493493805811542729093392894362145099876157882526028900,
   5903262501736409716453800765090412805119769067614166002264172523643664289919225291992440089160784682960202684788329254642350354739327945777650973407000035014079507461977497543180707928059042441900,
   2154140885998013085370090500146600798445152331868420497133321775995206204263578139939682990741004088296056018850012658044665867012782471369344103593578376997780057111730306661803596888303632083000,
   606891309326056930247546300150194563470726265588375920317849221525207567312111212469449527551362933820659969406782401076280198189692694017008526572511666630812552117562574811698035011108786091400,
   119354756530339023403219624401446887723542903778885420194282050930844038968697750997222246932658225114143209965003034726606227039326344365721668515298475151720334922968399572552019304565100914475,
   12595985241999579159297486376971823612601355463899508913919081236488008889112875535377455915334058657606082062786620442930574459928623049770424218322643654212400774813331835534382576959129664649]

theorem capInCheck18 : Matches (paths capIn 18) capInCoefficients18 :=
  certify capInCheck12 6 (by intro a b; cases a <;> cases b <;> rfl)

def capInCoefficients24 : Polys := table
  [36135497345440270859108206335018109938981489520724326768842798475792308241638850877801800535143547861652423859353675591508421338594528623710095966261272916372226890218927354317602374987681901892249458173172423705569234365541387727178165297519244127310243299201,
   310151618637384059017700980214250185167811781590992537221341855773746870879164518943584246895213601357259359541871046479777930002882206004989695450884219820982016784431071611718969124659666429206430560723064961022712261171872919217029467369712472282560442932525,
   1405181950712387046595959759945727335599036646315586771227040999848201264883830183932797558595880227193987922852676137925086969928028924418504402244755276555413271137821561266807803976109213261961021227317491717539460784899652000479691172398942535337369034604325,
   4416543868311709109767922554759237995465868165437907248639788385970281141936401183409719398906604713154046987048179907080376645417603069985567715646304124702935743547954874141281658899570255558347517689877558503614150699662115696601547669870199220274954532811825,
   10718417073783537052973859221998990338640429310150256300861319141625205098572203569836489524362853893472310378605138498173419793245442530447059960105683803949161862360215001072194782257409053998457287960065121642539007474984272982329266975240857375508127633642375,
   21241031024261774593817463053055323194766937071330845241819779060815434792005064195897027046088554825775324663625377459218795294979548087406372505468283114737027358526220608684158921753212289046970543896395180871888550576544699367951514447409019834705468537170075,
   35544337667023414528291378011830700381288248084449658391652871768228287117841395150080047065995555176646109369779855964079540507443010912378502404523921032750290138357354972168302481231147870029675476897209059282203073772727685080330867459303001321160561270899675,
   51323084565169357676758385759377325998626382325354890543974849011268894468956570917102179471776435814283027181989758520700085642092031489232783298094247133992068670957033146071595291745930671240667180120934357990153273318391788212216351375421784451215680713241775,
   64880654485853193398817821032079759416269008726273145858961702062231377728901630854663588128136628531674473536935682280546378423568436191505440391723400100204789606415724432966955376583019592961094300662470761486275435682276517045023101474118682697043108513312650,
   72520701624103467521288269254586664723785332600590315047821126794607016230094553063595433394754224324813415552807841835768234334168944079881632593203644214664503596177307613792885195151096007201401557086302911481472681204842022720713777996147009476976210876973250,
   72142216040218539381505145343877128090773796398580565609104691308767812093038179641275717267386103808428763364346394398305730419386626356133637343997825029192620804145762910233544800254519091266793990832125032554223745226459011866686353487159453263221368047005650,
   64123236045733085834668663775436385881610804499270903680246139092052390526592913265275554753120311685848028000719354132605287153059671817818527406416075086250479679117963050922196882520503164851563624974187986770165261387239239904848475519549569203777472899179850,
   51017458098341323404858774058610909521237169375531631275664649991936495508957324884780787650161034530486148686550924222335059763664539143327505278994692866796815063178919074747570633586540173055022976702952793413285199017905391275624528919576175046215447165813550,
   36326058422516706502588223322352892892844914300380885973467171037314336371634003051515220997557669737558431158538903796502310136420810568926067685493980573503771390008275642235158485788394843991852164986128404366313213458288753810332002680440295882415552589694550,
   23097685770786720631995986968624752271055362568168244480123986640543048749145256981142415028252060380835678771654711715391133425879267428106692401482526238485172424452965802444754844021537216308253428049400154684017862791820903093516432359466299659968407110389750,
   13057913463243197646625645928807145309329950996581585879661125144235724392617860931548110527994097746874775444825793558885369141483873578270670690794796076414435483754594195746493878020604501129340729231715065830486770745174045915474014463772570510550615300523550,
   6517773707400662399958529029069491451919556119067913996974356734254129374508199497768544781665546689102035233832999222007198230318764308054568977057663123458579766984427762389413052864060237040146094860819538373918882745626527874872805334240705444053056377396325,
   2842689549724397452367294302448532780797520718612302967121659724211163861431807249538065720175769904264132020743162918155015922434270211066385376094898413378751778617219029151216494625885134556969446299620532795818821103872609346300791414989509078777968056780225,
   1067014321250292981573994132008934268394143001314129396685365665016314573744189629593613560013709097742376918417926749959434536136666235331046140999857636218098828461710389689228908307972850964004732652734187611407997747432593164704390299933149125903390906863225,
   337028468353481845981588761494613973731453932086952344229191206357193982492610406058479840439670732536025354377891458650475203384780605834016446565182562844784502004323098870118157540657563196770369482256205966253203411716463043636318929866576173907100047139125,
   86534392841043632923513573907470421524058510598921912346157055394040354837579584568502541724643857632341691199272283751584316240300968242886282575172389901646225883387505113017017984409427057133530051499896353247011361440049509337629553236005912827569555968475,
   17051638790831908041152848785707228129876068713125389809815919744294152163275069612231419979551870819641068135860434748787085262624055489203186056234795980679837291557431410784372472628895544653092209942987841019565925259550046059698956636732530887419167207775,
   2311399453360162140119200642555138732079360624436375772471064954632207536479962322547553417330484992720417093613294158545342570445715399173127295892446681065275487336190589824375291006279180653521230012014027530272686062837839974806171270835805472749682768575,
   163355912349007691704750865471787015770943459990094898431760453225037724698176623860020910067469605115585094800944391143557994407038900117074106186945149838534902922314509992791305175182546612256343874184251973779774819868745893649251234793369392235857299075,
   0,
   0]
  [0,
   16106907731312380661339461212433804591038937669682704933055781745161753722131842306013554593273052414994006972892044575103475792813636600846734816249066629908116863052877525201587351539721963908203897460889565191472529720470867906043264860024251385497136432535,
   145414382555834891410774600413304649211789472232542613693917931314938649008984306675032130723040680596885950329282663967248761041519383466263599317804838813773757950973172514703008462578294961258654130621904251746053292400676221737470382432269742104200504290995,
   688383502207028853857216577468880479680771927726276973353269885525420152649721451835144957245508603850897871185487694465825402055164041524238644571803831469988867428388982252979321791235779766633140159511084924673700642064667265771338713284622359514987969407715,
   2250641663920545998441979798455972823268407956748863463982022655425762163511034336182352612579330721775235012755862882094946924225074394324028514934882874794189090761889972644349377048103113732638005884625382005142962624237305018851958913612626225444114556920255,
   5663619490669707870614480705914397415153073991762541111819466477613283696289253510301551360342506821472587572411040291949742263348377939025997340484193754292933459947097823080456647637987409634014895112254324707502110681777432558883034198586365694807839178758785,
   11610506282878694140229433365756530636446630024319832961417761901951921014904771339423610018388902976324746355060988447373619892074629820742278563841100444623518487289645749740131535150453107746866796028660282307374089133670208467174688763993524104449691493878245,
   20062365139892614722322002699381068073469520796595513013124510564218747294604820853222076318528620320524681711780825523524007484474935487298053164802635990602662161919382252922518145801513356944830474929647952980247060930591405210652650378947212239920853087667965,
   29872485468985113914919415830497769951679375747821189998866187146109045820951961913833846346589230356760032845789379025763025179677009048077809104856989991705018812117807165013582013292050574311989530680549346370328119900542107664826617171502806065069133304413505,
   38902475989458413088352481090381317919476037658440403931321747683666350625686255792679222660708533920922465001455341631366870977458139086063871494385763437792842209031299077487110582538077374628133330163484657306328647906942013099109818843765429917752276978983910,
   44761320022764309287437756742759775910578276817058046501069128292534927826748967681736004873329582338872251277912692524508722479873203119216500656236611761648758288713692328963040764981271141003990853823349469490785498857685176284274237114732859571052688653663870,
   45812716280756516205674274652112334789292424747150137859996345213751879052138017001261996180478680348705661394789300758173972549109545162596768274740790302685903294359050765721501856412639764724308082048665289003539330225667274576012952440390360339333270075310590,
   41882696434021524225127501225015121069427828552024054287839126413796529568513401905896661652059577627459726479308244060679272730484680040265422812851123240573952457374789455600677322119361380047489770160439061882927904951822611121644625333748112653728831930964630,
   34269785844672043510644152847254973450976249115051194155491360833730397208148004959014160826243891336391527835541966424511260487078634821561113093280537246739870794039153491610203623066071341789403439642291565560387931325060943295185276822783769410541601830445410,
   25096682220812250083673311759406057017518873011438306506474317312001145823452756361332017239692307673750329521984624350645072204218499692187781273045235172024824435460177550888343091062820768188389312709659325521960773589712526112088268759974478128228913390435370,
   16416730457553781282450979532363412148226930948774190769287921506482288446295917787633428288161541334370540276240039294636370109240680613062963379610263919287824748743579167975933078582902321965471171137964657734535994618360051187307103957721185223410721111948090,
   9552444835821176796537299864717181104180718049961976782207343461161900042511458463090409390658632795904583399179172963560136145023723631434916426112903673676678159172430983678232018568968543206268696863034487200008343484395491989657058081309162870568205362936130,
   4910912163797800833457668219845205473352874845381239175799067618286105995459618443921010403059495292168583129645801852821223516313951953321913227924237875183192163452907778818672192485021924496151564978066373239322137316955725526113414782320309842848820693862035,
   2208139218034882830894110179196814218756785170085518072103577122018769751122087531098471745657205097050506129975283615120913319574796524110343615616198322462499806018099111966621647998634749017783012727314682979409509404068682278122730302358059385200175161086495,
   855557083701192696098513127267374530060080676842135684419893478473959311075957498066735244411410720547047563794462921891582754530775866418228381861694197466942353473807206581673907491061783641701938192775989590663815220576574442194889354396350103410528676999215,
   279412231734041745986401965064881300439223470639569906425458052860515137880910486114656131098946595025976022909056754657903405650707595350821214208765981964040872023040841854606334790853821893074394813566552088920962512532891969157852527906231719085037400021755,
   74338058375986975127667496191147613870317035529837160748169285269490127825061771767313338013877516211308166809188521022028511216690371262549124556486571696083103242797077800786604975566635300332633838850234806604026414759350263306023678087521473360115742646285,
   15222599650067638241281654241749258972147237026413048035932337958468134149109252775934560955216757700287101329076410231282591873208280762300621086635856256446717785154108697047824147380926616031543395794274959609483870540237395265272465416154377314065874179745,
   2152877151797943451372156576949730120619440399895023943925683676355893697380314819738626610385609728381263878120040320905313807773810865353748329155352179247733939062226473385580589061735327781880394574462320622180244527222952464802790392499398129187420001465,
   159653178335703756492400000805919402464248360429967006540974455325750291741159288407028398181997693082994057154041085250592899789687867875319931384405756136219328907241644548118762238853517985658928087455837505953135795395731468143177908440109389589816809005,
   0]
  [0,
   30252974521493694426063473032846247383007393990481008507031417376791359913096410514408645726818327320165073370290620592184285529099248718380470898132958695458895624681723276354871081397884658597852152384349077290695026591322943200813221786186403958615209882205,
   273126144627263263620571932710130122021151278396628975155265622077801632667052112239482103786393813501893301428957225926517675930568081138209637933531437433009279498966732370016762560592514651890444145632954834571448071752575460698250912535341129926463496135185,
   1292963795452808594435496373632766816575342622788506953172762679560691246934125988520543377769426689884624675414883317483518777627673516181003476284768365855121958871583022121472381389250322582329113877548018066930454267301536817245484405469320223270558572928545,
   4227292168765198222917883340698933412420687629512627672054513017137356711078784114705885624787023694418303174162272447318147378239654395509525448673518611208700185216649983936657789892694415466225376257878381386780373459109004945994238059740482061404297329548565,
   10637754869457179353901709063877300917023667013621346163418643819318037981301339119130657121226122680097564719468279457214718058923945651701387319440000032258235170153247814168053583310550949274763600889809233141865377059941885141425208913529073760291305388310955,
   21807559627024185794366095759544985326157208258776386326867895801272623270169234968780614809725873590609809931913786095568998308053066964268211001726418668390939275302269200432952231492962917743844179897605163535589847306871770841319776125838716686958109861506935,
   37682355393279511710584026070216068377068172199989047493689752615223611208262373357732005660261336124590954639935299315749496531053768106203546519852981574182634624626388594660576105840060479577950273323364057755304788150025697594381761302543497856748917728199295,
   56108320533184167669969820075397348140481900450242142348945020826299598828524883038328514954551868940595729028952043301011972388890529495522659388576071770137076327126473441892416574546877909872199939962225228447183259560931484586223455374666160066173221929998315,
   73068998380374482401609707384097715796277758861248469523727239523446466250238946954224254438421488979655949345906447473507386221639769646266997842427225150076399824208161831826788728035193712910602269247537347431429152588649677446156274470377648829218939907431330,
   84073435869044855557299596078742903690937699491321757384920183013297411307139473595987002837190625776161373377123965596738407232836752602120292899213905272493411130884907898684986752395602686584468670099596070100513094450012751270182147226966550112803905522688810,
   86048232318843625362217720033803839962613360285514003925925280490199899042943651130372847768146216292255857402298151976520279768861544742109098252312426927215350775535999916126787206577958031885869682098355757681085963080846738660128784815908821859457163795872170,
   78666629824088985456208794062743972502380529056714814413504924936588156067702259383019168609546257218622130248381102792341299727370462557450536473424095622363304440884862241925562961734125955849478583420309202481426721706793250970586182005012169896792474584656690,
   64367597760581062673322997160725970329086575846849288050191733686751301940699134671098526664207287328919153594575174286398726402328243794126300083722192557422513382989756796485653420528405024018465229330551244124865437372300201379238763184641143674314180828755830,
   47138116171377213058379003461112371661848997620242703944751236622656399473096414728123666173278653310413237762757130670128926963594375410988747237915975359672232198429503448380422550655143739697042787697954454961598476099783668429896135848250173717220855963543310,
   30834902424696322253645655162894405848310544307437080881348570887263389402155314033829650617835726704858624052458451683640189204721182957969004263319940797506481356808821294024925926080063901306225149199289309365031245313686179831027459584041569798220460035284670,
   17941983343846060918737551212464448974105054513741412230333013902807307535634155333348486703345343475903095072118368122145239062357929451612019497374455417736713008269525355127016598886020226867437962539346093106601944240124331004502532507803978111261493223111190,
   9223974151155267832152065043130497994749036052914082600730811111543001695698548140567729450370669947260952955337801203737189794800270301264305082481706332408382806119249399225545740501188388725241408844219960565264025122500573585625505591370131901108261943190705,
   4147461487797153460563138801990050292174342767808464863560503605271517131578903129183585761811561195682558331198388771411846419629047556536483351778148476690126173989300759049325519176173043427581025712079174089630435319111222073776668607082507559094948646501685,
   1606959391999117657214303313437040256141765456324320919075775130182429094757736666819467670031252944171191681654939248135637156164187304608388359200207431990820357133580492754817812129484707558306192064600553909415082900464258788809343159360849990907096565443045,
   524809061345191401804403356226801558757563079024240499628849463876295152274809950465028657381702128346812807806080455918870391995184451730131870163810928005316839669405622870797823590844491706068648649010353340864056937525670358836816787323309830999549504193065,
   139626266167404317172223200678587394592439539890902612760828997437432568158414028898051726798296743312507650228843485164234284663017239056564591767218079433389060718147899195447666043954786499752822864723662079464764098532171077156308101843980957780261219473455,
   28592013255847432794093345737410046916282682208084844679999759134957354149826751010372233478171078986399111443298687637598445050342045418999318637433220018527869190287532694265454186248531532183271032553261375126446032756805121284534293803049660762168279751435,
   4043664911212741416380495670013413694483240150204114103811777916643137790752187451590259405008764781236587997434268565319126257966238981536158312266457304497381614649783539356405583877108552018002854667879137540348837489557092481965256715682753651556788459795,
   299870317570385113786650086936997139893797440017810354147698356921749782063150369275354718252245957211828911986631309621834393143804836044364303933032464992764292373750609728384876420624249448337294691709361641050584792843586327139131017447977867080183164815,
   0]
  [0,
   0,
   13484852984234089522508738270184790659470077460477936400927906772771603081702805171460184647617982667706928675733523759990344782734008956738682410908009557434000729757872678770389961941724627356801328727089780914030967877037953009436063798683150968806975779675,
   127743813701126095145087250904157030509003331483235161020640090895291024080348198539345232599625475199453447532061467084098815448002629492591309294977752414128479194347414660618891270555383023814638293392499247049041889536332000043608288399903866848851730418575,
   630934838330244158538274650679891142209409737919701035519969769424325877419485883344245628415229244736292426721168558154339520773943295712223959378043446386133677649707839163040236985652893651192502527125365500516307242808873670943078238552885602896422076115975,
   2143683414756707410594771844399798067728085862030051260172263828325041019714440713967297904872570778694462075721027699634683958649088506089411992021136760789832372472043000214438956451481810799691457592013024328507801494996854596465853395048171475101625526728475,
   5589745006384677524688806066593506103886036071402854011005205016004061787369753735762375538444356533098769648322467752425998761836723180896413817228495556509744041717426475969515505724529549749202774709577679176812776467511762991566188012476057851238281193992125,
   11848112555674471509430459337276900127096082694816552797217623922742762372613798383360015688665185058882036456593285321359846835814336970792834134841307010916763379452451657389434160410382623343225158965736353094067691257575895026776955819767667107053520423633225,
   21133034820952088455135805900920075411199098604557896106342584886993074193099764495277368017790297099998893545525194684994152911449660024978204887450572349290851805688190118970656884836559688157921780049796500348886641954631912793265556448703087715206456764276025,
   32440327242926596699408910516039879708134504363136572929480851031115688864450815427331794064068314265837236768467841140273189211784218095752720195861700050102394803207862216483477688291509796480547150331235380743137717841138258522511550737059341348521554256656325,
   43512420974462080512772961552751998834271199560354189028692676076764209738056731838157260036852534594888049331684705101460940600501366447928979555922186528798702157706384568275731117090657604320840934251781746888883608722905213632428266797688205686185726526183950,
   51530154314441813843932246674197948636266997427557546863646208077691294352170128315196940905275788434591973831675995998789807442419018825809740959998446449423300574389830650166817714467513636619138564880089308967302675161756437047633109633685323759443834319289750,
   54258122807927995706258100117676941899824526883998456960208271539428945830194003532156238637255648349563716000608684266050627591050491538154138574659755842211944343869045658472628131363502677951323067285851373420909067327663972227179479285772712403196323222382950,
   51017458098341323404858774058610909521237169375531631275664649991936495508957324884780787650161034530486148686550924222335059763664539143327505278994692866796815063178919074747570633586540173055022976702952793413285199017905391275624528919576175046215447165813550,
   42930796317519744048513354835507964327907625991359228877733929407735124802840185424517988451659064235296327732818704486775457433951867036003534537401977041413548006373416668096096392295375724717643467710879023342006524996159436321301457713247622406491107606002650,
   32336760079101408884794381756074653179477507595435542272173581296760268248803359773599381039552884533169950280316596401547586796230974399349369362075536733879241394234152123422656781630152102831554799269160216557625007908549264330923005303252819523955769954545650,
   21763189105405329411042743214678575515549918327635976466101875240392873987696434885913517546656829578124625741376322598142281902473122630451117817991326794024059139590990326244156463367674168548901215386191776384144617908623409859123357439620950850917692167539250,
   13035547414801324799917058058138982903839112238135827993948713468508258749016398995537089563331093378204070467665998444014396460637528616109137954115326246917159533968855524778826105728120474080292189721639076747837765491253055749745610668481410888106112754792650,
   6903674620759250955749143305946436753365407459487021491581173615941397949191531891735302463284012624641463478947681372662181525911799084018364484801896146776968605213246213652954344091435326781211512441935579646988565537976336983873350579260236334175065280751975,
   3201042963750878944721982396026802805182429003942388190056096995048943721232568888780840680041127293227130755253780249878303608409998705993138422999572908654296485385131169067686724923918552892014197958202562834223993242297779494113170899799447377710172720589675,
   1280708179743231014730037293679533100179524941930418908070926584157337133471919543022223393670748783636896346635987542871805772862166302169262496947693738810181107616427775706448998654498740147727404032573582671762172964522559565818011933492989460846980179128675,
   432671964205218164617567869537352107620292552994609561730785276970201774187897922842512708623219288161708455996361418757921581201504841214431412875861949508231129416937525565085089922047135285667650257499481766235056807200247546688147766180029564137847779842375,
   119361471535823356288069941499950596909132480991877728668711438210059065142925487285619939856863095737487476951023043241509596838368388424422302393643571864758861040902019875490607308402268812571645469600914887136961476816850322417892696457127716211934170454425,
   25425393986961783541311207068106526052872966868800133497181714500954282901279585548023087590635334919924588029746235743998768274902869390904400254816913491718030360698096488068128201069070987188733530132154302832999546691216239722867883979193860200246510454325,
   3757185984027176909209269905851101362731699579772182663930490424175867668058062348780480931551800917658457180421720996301833871361894702692704442299738446286302767213233729834200019029198572081895909106237795396934820856981155553932778400247496021424717878725,
   293073257038680015630010871868190431182192618378506229701504089237337904441489779344116466516266004350449311937348031680562295089925290848648326679527608921268943641256096046047341695384194725299702115155795193940184978377085796387879196007885266675938168801]

theorem capInCheck24 : Matches (paths capIn 24) capInCoefficients24 :=
  certify capInCheck18 6 (by intro a b; cases a <;> cases b <;> rfl)

def capInCoefficients30 : Polys := table
  [2801673649938973810707278363408168341035325205025913200753591731493983699448804136791557734537834327387930851953752732955638406459336321984523472524238803930944431070276408405932732183705840259225485859103383722723782135873223670037756374556363393581576710668182509868571527568948878374093450050707888132465480437618061724001,
   30319897097968363210445645456255083269187917061307539253190245108288497401072205726179589137466832173470289278939076153575676353344728095164634532703683552435881352718638038308765825283273877280496524166524461076121302882103700392014455722263216561702815318799773394525394030671694248920429069642786668255386010894368827870575,
   171433449084349082335407005556424368415743509581943134202459418026711285563485275832179798245742770601247224844082520381058684575932699604522233948516142753997775896710394598787468919303228346264698129975090939127127549857118208668086973066650079721578270586871693010314874162187536483640113445474636725620345383968937773972550,
   668879387715734322244020726952287006682698709359910309479217884803618961320522103748861442936563554922633313789059824027266984024800980545664889758073316401989927039452250254736000596395325898757927210540229263532903901060893946534030677274942272009570133583309225689951495651088068405745084791623420987992019136500530158145650,
   2011092294485898699500076376679680998834304413256517790024454356437174584888110597739166310371290940121948202395162775060947636469925734624322474683007711156959761289583623400439263746690894483932824474517754788252557673190822787371775827380654109247436529888657797992604801765891722661435207503464207892671635979613669548274775,
   4940188747172414435789802550979584211457255650116055009998637571519771900111839811649268091538439248619969678044116331798244073349595594131545092252959941993198502853843451461440054771798332375066951787383642293746825865095025184253557457281438133968760109573516839466526159983999213114563016116564296461172101261915600085710625,
   10274427075262765158605454785659062342981020783631897204534403716505533490589959323293197119150943391937915588938995477993584047619429040103119592478895057327785354200985029218330546154137849251013545717674451661908150531615001335670600840707877174365565528215419885442730574781145487830037724302993206505779115154131781451977900,
   18523103121487455540052565159967722108678463737768085960788833496177804843617762663731556465080615301184391014596378128480347058282752747817935259556464828465770503954257044475110677187420213222655575528780217594564728151797878801367038509649622396182560201725161240262430598185695790460810122729490012062276781890677142720368100,
   29427145087106770192216171339240476414077342977720233590792643959988729935247653901584666418488186395343749420018551579301664451857313810844248819203719099084375070451821022777855621202616478384988797051107366922613641390013750768768156284549613038202170303626792978982752073220075596794048772133760308689469802022989658561109425,
   41686735168367786809683880623663092890419058566267233081220698152148815901932539514481608982670795831423050639751634690219044465373560507028770494314857102599703460236018214005731425690627366816489640407615637357822217330282260499287711113556703643307256919770148748240249718588299468113121854245172714280752341133893412735748175,
   53116011075601699379277621036023700457180459940782901178302425283210763992244305807474397354180348351942413260416028515784219023464518707156831517610523164756072962842243260960695402387763362583579195489634227657708314044026652653329961651910847841004837103293817131641390435233168697627205137073009585340024730667803008580498250,
   61262401899970395302634947222857720162526162852193889215088253705111149092559585789781319259973573978022009982556594184026647759097623896203716104608794946020569003210968484203400700593745280319461948037132890422302125083403026189105380773157637513874988358690540940010390613497648910751143056862013968539473693251025753603435550,
   64254330839193561698983954931483448563442144936434022933524484731557153658299227133286212281045526453765841807051208315043419165461894345965376785499276292873729787600648097685001671116400494339743653047255337506881491787677445596361218349733404344703961368095127252415487186163577718445730983493238058566179028651336127369726575,
   61480134862913713837566318175995461694914190532001519038650402697357917914518180870456011340966763998652919561762239505032702423796732608802979927283871678582672506485066814060490446082406837494222041634974084807368687644777023942127834532928942444099852079864349964902626935463868848974886786225408183376649001730909691201523225,
   53771876482736009327353752395584015162387475865194057943099052278792275112755704578101349852998138435105173664478515693660642381172569477947433018456845835893846591164329613500281660461349286660308367917926035192256594148693250258605467227226233624520720094938386619283483993574060915586342290087293371759639085992017289289938600,
   43029140018453784018253440915026141355979865548566174645455510701361308093346925101778930456702237760528570203769594645489255157463112819964704231037258350794322750524394292508476938216794207593612206631202251886531035933921754302577858659262513073954324112187095923311368611243624311479030046389086536019642241553841744327683000,
   31500450021567230510865705552931439499541147947731986249993396470020717110243721942235896342032982438343040350405035941564411345336880373403254167648861587869095611566979220993594847171140653701235450572361150275667991400889614762510943546559655803236552457522795847362225754212256428129867704377643113088462689750252580978502475,
   21073480425678869477474286241143855447284048501383493279347728290690740277651855788407885584736716368399452173482730709715690632021630968254026671757888183246541020113804794625157207543646497392482431343279128146197754377596843092637024644874542941767305238450048106381416840526811097256454258345789266251308553464471125072419525,
   12854988268433706665512719678474701625017876619493247552378210402109610099373084816223925654814359614702192859942162260098526415292663732890339678538879374053662938090990359711975984501407859546720691140252103088358384384283783173580152174725823890479517941450760807116244725956916304524393702425368155125944065121134444749891450,
   7126021949913936566536706512343002236772889627509813486223354459436701021018327995351430347513097658952246621843085720669713262825487536280106986102857094934979691298649716792924245814418070619230559508019372526320247649672409582615347347504081059655128150957075220754559329411074107555765604023075112685805185061361985574007950,
   3572424190063767073251241391345600166718118561157163547884704209638571717237973115233167443641539130945930944003086237789462935333660051204247226972261738027779693979773358824554130550449313995184971989147220321891174408102701039082293524498615238019535070568791530845068555553155822354326804560545317412274867256876546770282125,
   1608948618433146663119734408762873534918677004964693001257686587165232319283856497858322503272274366091948381169991708556708320399703297685604935597612206050186767867289047496256359499825110935149453028361742445862384886483757323723902297400566965333577106108632786800790076169666961681125462459154188092021915516020211857102075,
   645193564311727834879968726898851548373110435774105155449765632686714248140268340805111245603445455012430166474534568086203867383877491425309599963569147054268070565739770089271076891851825059244761749769965292053082180875611564655054308334462156243929384055775476877029976279527230599998636012669595547788884130384805708824300,
   227568449986841128683386619118541203844669287444117529292076940146963592066046448189734588048331553513210542955445920614860745975531954549991809500260174425300679122059486712153323789891576293985232515709488703036912906515193780249486735957062917190944698185048742035323017257612384999161631899341960810573810345574182492932900,
   69419141497153756170688363693726830074450430791286304103308589245338422085325314742275273245275978419364211030721089645403220698821488304167883407191241614860439597206376109065927036511801786995861666778610252325777952909685234834708192269058785482566510972955734448426582455930292381185013575648129491592555733275845755754275,
   17877577377525380252358158078767069466703290926774412365078113660672168565408215507913753952484816331090829480000904414060317328306462813879299271435763859532848245038422637345369671382217399258344197272426472968368780464844158556463506558275705356224381891734397371860373445309963823768596546755496567010884218625260885392125,
   3748066492632074016819818927838811196750260926914274075283777679371945648914789066676783466934237726230159144794045471595398940421932659529385900213668503709274565995080672932660288331410650925487058904523610720920612230621316267994827926265876004057541618168885103403340668664804990169803878196945546197288422455268111892150,
   602764210401131251423834641758241894882291495229770423137786057304986407983660119707166047390195348771997045837622579649614972411328439534183662808599375363755565171914115194236865431514978181813507853158311621046751547406027320395232427614275084114448614992403150191234844196885355434009907889594107577422078866539123042850,
   66491050491020840748978453663954313506638344501291088072235890692451172053021906768054904674913067385660770311302371620671930341226830770276468868477650072991314944309966357624504113951212810606825832171357268323981367355072688485855279793948286836323754398409512118943312062765476955302920364723612621971712684929018138925,
   3800834025195217334515421216805388016253048155453797038680488471560780159012038055099904845770628125685546598802648763545294494851775352430369402988153304246247588129398883645822660432332558844072089182169577635463802598538945496941139519994751671070096411832674280298218080995114042889566781945964593780090462126202329675,
   0,
   0]
  [0,
   1248808022245484880476539392592751728935091893901180470106009432092022570273286552789911637730120320274636252364794503266652263991390643031014702902387849993301218201615323810567014556819405804697463241608751848719911213814238531662351269164183240741464547592338879960388105953746623455571072866869635508765772292596121700535,
   14070474652151445341763284506580773595219299531515651009278832632551137777013753389051186868865463755664543285207748944777155520324176791121877324006185885167265073595077820394206537355843102417197140900087069030803350175407157528093924948196602792413183629013129382775905604998596824993465901923239288044577862856679997923745,
   82468902301041738408995490704952461715380786972833852581010482981348504965544755964040219904735336369952441992792177980125945897061112087179254018844067921666189734291509723622275349686490134840364362125638530754000944909310023263332454081877501492405348411345749209383970620474135172732058676006654542670319047973532456706090,
   332495552563429769270310209425056690081387469978193636582756350651695070320649208944316170344932213697175811102950820646902605757718965988506394616815093448144288613336800805033493244473929937702861669410708319701130950279853154620657817291764536498435514929429568249145093120157310254508735198452859146119058620654113546039630,
   1030565470231343692118066817838497074824347698955200622958304698846966246252952566534652082730928959713582603608563926090029588059213180728046718332099191973422474053254489935665329857034890835673505655984591236402974332736678777554380620436812661112227815213708629375894006979436002317281967452896775793931783474953951117012785,
   2604859913800040192926654759935465181932783522656954784522634366337485354568643876624914420492384265753169888121961298507480413489633636827399589205220608142170593992029731451675458243460424595511362721829494523562507609546623922217012711064557956778568312561342724432075121045669783149059215110166976707849601529924751353000495,
   5566146056081815998203158799035445886924959439006762889588142172390053952885000310000426785977104180244850283299806627617366912784513083359661992412559040944600561803058346325603990535036375964470205878508228451318416966011627087636697840719847155065731961593866482650553633574220698991192535346895837826986623286170385535580340,
   10297999793466599063573963712538354462370642061686876944856625884878716880249908389793193056439366490300511286885597112713211952090929912026498155354248369085034448308730758275809424773435941825438467800234451926729179351249135025542666168602027685326153856764337159594214269109727133487974573875784533302449773851567885513668380,
   16773181898178275540923782577743251834795135368888224831561965261912551377229620863268125947332459604926767197539877302491811998799584387107369450015018165810910443167808582038113257661733833627133166779686172203906563272577704906351748915566456999530936608601609766953588237252828235993562811661208402258139653442811213743114535,
   24342247351623821317605571526765268796209040797303462272702900802119160872245065453026103609026123723747916017063982092976463112379447501038073140940526078732884919186273326490566775521914220947731450182929732603777747041828218941049643335441162107157103965605553830433499015972973716333389782710608797426707280562945292377503745,
   31755490006518970087667644232481438021447458775070792927999541919724440636125996544796759100575796726528180351869550350848485362043750135270525284101589332641335220852398412954359838772601012882042413498168138502617147048424394905676789729608351110409421144662336003700221576088404599965627567710061193024615151097285663354827590,
   37481011430138056011533339064352229136978393982743655158255762344076356334288840684131910643690954338239053953911068950506765040729293041182304067585226294729645822193124129397643838995473864434347606410064221456781528108494998864485684212352048816155751266411850249372279630319479341184740782240213988129407981414313601241108130,
   40215015965176074018571217797477097315313073962461931802027822361806171124188995963750092785999839597060292107475296291577234484200949949771505262258784517220143866667252376441347909777331987979255481771379642644459994453258043102481430273622567330318267068728395608319156237349165257114970077873478401491957339636126830461205785,
   39353220348971713713996657219156236439200260058544013518481829368298258333529318345227844636222562841626133167480347934567055269085463720642268861609922385293555951216061481279262154494561332041519877660101109117292011923833439002261067587801815745214799314741709981056124520145883142895159563191867044558832741651581933320133495,
   35196096716676678020867864203016573361575243022546599039402354420500681158210683897736932820955395212763924954802000458611988422996378343730034680505336542808357806752804852224440688231451128135183644751391881345438781256670105312027835256815447167826815024985883224322563157059450720805335225753139458146770329439912463774322840,
   28798592252744801874470611923103905874569681745747897925020305717634156331630714684816767444220454049158892087565590801622304392505317940795749546556403739830561330232201324142819048519109492358507906581179171503817180948510954185549278884323320276869576231846780841385446015032601295790073664502645550090285563166204637912183880,
   21558103200237403712742233924147944531845231468275020193560353017960924245207787678513078903722923047157023195593246840880199085094592668815165595751366100573196577596358587688195973515024757001671595589274947868984388604450195180098151664445867388044112337179516319882618312383708945072130642934954242512908279171415919080180285,
   14749321001050896706703972049521303159929655649750285467181072140098038796313970706025757035899369800517947233698786469852605693317753516003389484445402988995357570545922237322934796656443228814819618812747610301704437254357819443083513619988561634308726461647139744550477210071200877235927520450507272205581668511587840393445995,
   9203406337791848549036606543072329006427664362229642924671877529652833810732576173875876960985134651857422047744675720912750275031069293481001736031129385450258489827609732012632246541868809165095030180675439674036736059044395000536098368008965644780449271227830979030445785895070262383579486282109550667277593170735225672653590,
   5220470265264194587207586510434267956312966290891802709457051796589962129893723187680591624671677828718192910443804723322496580778057793527581515882065028850150240146376029408580786308589798916121670236811928023266336662874222677865944153500170756868551876024506950410355635010089862005724392225957091260579763991751889792958130,
   2679199120214698119777990088786232227095722710149785164853324438689247939189032799147753305986309079647288009063621512355065117359239283848245940289853714544810609629355186619770630739162759398100554266588681155754114985838765713356294570043451607258498661047658508342467021924211828108013375111390806174264799620284527886313035,
   1235985256763240608405500754908847271439440530400957686051062682543280925198246853012287673467919766241788724436535862104659508618297180135182842500092867594201867489806403175059178308990844724121323229140772053485542746550180777814526371127957407896649588747600503794084368549035817178073291733518540674939853061971752500416245,
   508047390794779555474537449944017065824239261466671439672211297506770883554116497745943923358155201256716782621101983369397255532229858624560439815859433510479220930701920801720171151022342168249877813885885805365774537231610973591048823639559484521605869743896449444592191391924691722371493061745156377922364317285121154932340,
   183848231852908232158645768584700452390914959319810129698205730487037630422148431974631663416771350717710802059547013148313614922264982858965890556045734746369285516848820844560258193151732824671534644156624941209692206801916154902958291777130696201503236132240589162393066929128119361473978904919460614638577389258601492668380,
   57602687288636228568016620809820698302714276460203248849236185378783207879272128295664618070995241302929593768812119971103667309101198130505587559316966152459261536989712593126980089233063479513495562561993981964135748458838048700528911252812012264671890694151088009294471035549247390591323700399055339599833590487121433885285,
   15257643812784850229647769942746221098177558936670145512961148205332033628964782794512655896685731194745479999073190800584468939743877736355050496354019007447104451988774443689508425456646778854100286417613425013770088323891885277290327944391040287672309501133432312960304797814343134263075436899563651273075484949985837562995,
   3295727065353491460694448349565976487279380219274127102335101112309018138500646929318223433084586300441431949956589327189224313439318110798680960006981100348169607086508256631413479399998580685282313660363709732104991746458520918677376717555179133427970426406885996719521070565708864854757119980575411400760001406719107484090,
   547279429593581424032907062711899669003587102965562387576892377359489396445557946425693058784514595141921476875367747639625780338436142910483248305317134634018404703535451836808781772146297492505468242195617080201251519091359016676077149180419037320746387276580744073667058012265755492476453145429815354412354539709715289630,
   62514558995725173225389434515500962303760629250807109173369152904222064077657079045617797068090664857341670273258108461425905725230427332233004973490795846463861383481252081124911610728219813018301858013566766317371877035417273579016399840190108030826076590214472138662779446684541154646348461511953810139232812318777997035,
   3714681787289401940461679355798843722909583348135333108253576398418094480233951383728877936332984037485445826616189705332024404534181755928966972555012754310280848818943904858054503243897618111856472790747915019132687658633110408110938082487835746491540276217765917549559789181317136902457071674182060468515451457780886245,
   0]
  [0,
   2345587241788420024713566340209520505427664196552205144054836051952995286425484325922379204377207944299095653850239981246267780703591362960890642983111190095530823052443257955534527257821561591532501839167688103289006411514028353412030653329794579260566866548911017918087932514191855658980669788072851718723170769780967766205,
   26428021955408377057474500711059635763309016600806274878448135367520302865610048369048925756009034468695471374103800447450169881792115416887267103328449428498685432815196130206361852191155221252060162739553117422262446525935514766143992210321037730135173906887642787224268330219576750020942632927012178534988618554758763623435,
   154898112148413178646359363644570301568507183241031438235621787929344428121613052842514328121446857307768884423819982955340766232720329419101902142283556859068112361423631885866891279322300013192997851913326587187881360846737342932124441799470219398334905210743221441459074621003743492275968367473361743093311470755917296038670,
   624513385685845048109512450997018665898290170117250899869323010566054364914231988892550441743355052559860560906429940236181694933901922325459429094114240737557559226421203728777213676220260192308730517415495453332714307272321289746611156604353622868326516028557432888540485379024116129279630134066965070821930385351539296881690,
   1935670796265229005682681567202821462734343659660053651566722609514766813006788242678995795321645542169702757089607646792040317049648682583459794696106208726808058802749779297776373301476810942700160935466621876892000020053754511810316824846696926171847087661166194077734705288704014079991432999641181511291217533995518331312955,
   4892606446801313797628519096321327107101828957047690503463295867875080346700798399546735518918527535006108764295447838453882436694569929733030755676845378576710700846516638224599748175602795284671984211709892918040986335874138523475255662551808998414277445445019068114640496930375627978771405982963408207440703073476371140083685,
   10454674331448180423294600230712746420480112986561158434483083210839387995877711661323759105104980473304492756643740497647745339416321492318495680292969064239289144122999380047760144926009808936097684021540141869074868884503288771325292262230630698159749690461365726784047033666075659247055696933445861226025964095751694022991420,
   19342330046905151603153768434367051659218364440671216418029744529354113381922898749257804436334813647813434822457771109293879361990238689681848636352920943391516819365606940771463704356790533700123594415201382616787876292880304048946635386539863588419024601036016065827797542305413186507039707612996798097836278382844208468117940,
   31504411217523056651731424337250014988388620720924837561703767269593620035932589451110241884652543896380094031771529403097383815829728077366955632810890585219478845318291665665298913855637155673843885276544630307620940433471131407307756631378339015453749130944323471577247786567343404247378447523122998539133820905356428769848205,
   45721090677941652982478125954347193082287572866432411048978561630728578827886405839753287695174387479998043934652115800002892732151888792365079989054937530026383105604684526452467207546632844912057138493017333881786225496430414826372087528783345795619958001182727646134959835280324139638261550100509018664021786940156978087163435,
   59645094273256196651131659257108190727387420142214673239396023820356708933817441378080859180379426869664536988408236611823351448333799600304462197793662119761540506880913247139368215985729461648487225453004621769291417621038252777582866816292371447716526029743440837732225484287715266451320808000792984549675050080926824226943170,
   70399117121122920008838716089995991898854169597156087741018483053297638742306838775362835510271541526001479426135686283786150322749785088156895658328798271042254703578411091378248001260035704647091259960038971642604610059197949251032126960553607020102799625518061049730795249721371340448924760876199387629501951120160937741947190,
   75534290856510927389576044385528042285744026378572651252773898648359200048921764071975026509751865852952906039589132642914525691785494765041921539776651233616718990896241144099621313736003780716227512955619656316850069903638655373315312367704869870563351839324187183085317636780576606006843234743906091066320076858396296738971955,
   73915613873027571311180904868737893720677463980477687094588842579225345845626831611132597422615657937517595078103871250330260740959552367118163735365841620876089659397279519354930091784464469954241624947792348760406428706116036492635381674079041159057049328010252845467973781447454170212184286874686160628403594667063298922962685,
   66107451224524353326691773161013689174033831956937937511729023260659942263808910719573844228079556587736695474997979134613364085681782466022246022406537146760596187161062233693481214969415974830294232757268689265601088266915150365754513210361368516910918894824960864281718872272504750109721380441990980898866007878632225642518920,
   54091268927023638733545371669861799238927566033051639459385263753179100314936686367283164263733739258089248410693930648111003806376955838414272394386290873147574143620473094259484843571642898348452074016875641602542232770826662833504649070755854135524675337184351974425431952869326459938641013704116591699764854582377653286844440,
   40491741663151209493926053107959025997299793487350642514704130217844600124935206419968395911873265616930748777274605916047885642068021112543182448383427751806264263527308716274780508614657378964680954773294160376532094805590961429134013522532090595268049899081896204868605420615272994336561780879336410333868995851341839877115455,
   27703072488996475629795738563994812770391214534854103503904743472335836185872064246833966747576326179910589660259410693402744736035822948201274779076690222939388688695721085857971567843839056072746065480498121943025649970471109779149447349433961637875007453856554510329133052554705457160463010729504398705552270611559221635400185,
   17286397991024193291111806055805424801355095988852395345791821784514464085464253286206825341978211037008248844901741148288103153785355527186247882271443992109657489172163473202252353889654076349890949903802836346883541919191930507413002366306356990212811930091866526454005643002185035488948143580216564759542766162741900576981170,
   9805405019997881575181915311502500266753696240654957475887630978580719346798110027014320852165502591205403195631669280025282424895682297088849847326228954179610679734218792542203823226184242626196210898786885625798101554697441715317330600236946829615506290309255944212213028409589809761269756076684069473030370481459259583497190,
   5032234869284830516226392674025037635078082152619568701883222338668152848315459530221136075894107262573302374742290419950140432446248139492619015688239444241436216971169904171641126668311919346003835763352928896376776255221423363133668210824059699152913024542604383349535362394582014809515373590011900584771784739975375582103705,
   2321502743143451581819971030326626751689583344064138229232037128684996123432678529508627446722640284871867214194979282094241749763987287690283916929626644394393334373321179669308502674704266591208229067896561571458887289282445790355101275793933916625800297165852737367982865031703559191611215379929502789442192579220722124400935,
   954245534016819168279989938916407341324254485055237962178715827376004799960246679995229201610710111475892103497859956979507762147624761539013382477708059116088219592093958807085700470257528113762911014673525398282159717692070470932056257375184266587383660619134357320650493199630730301016884386259312596258886600731884846167420,
   345314939828894988364785750091782435845320770499522117961527986009197671844908899295988908853280690118903693123210776645720359522045665685331137382139137358498136532132400966417517306015877311553749778919879854843231780867639318236919698374277975598273819364785604671160183914265348471176054664845752810538154521072785645117940,
   108192873516305310482390817026353382284337021129569397748889500052519305722063579097413956238764505179622348592800075040679242466546507583265585698772813816429405326545414633170042398789489969144376974211530766173050724350424215662280958330940571583744983777883040681282177203252884668311585880857184944251814924776718008030455,
   28657835335386005397297786216519446024356543833923875105098734067258684706920366276647965353072257377897279820840530138917497957307915712952060985265198069600655599107965940381719521872110358002809229221129852301375031614507667147327629047991789560373160599201361319319715563668091867279028613142752364915037312556790136271185,
   6190235183635239968971110991617119313770344912374429748215571704954147031415000046410882844520455545808742922713019301114906252712517971560008895475049145179880155716139405158474756533769889112439111436233935438514830862847561811560469108799595452778043909168939624172520597881511565909127726025353276224341324739680626052670,
   1027933537326048922164342136673211106492063308356477539155131949989476596008391555212595728343807535286417754521494248233844022951389619173539546408703525978388971756246727347481610273812068237979236100026741478146875053250407435450958765736719556016772540672548670481582983771512797538590748253674307020581755151508334631690,
   117418649940076991883784677702097952503726598634673240941742594740787369914753530481927214532352233164404993761339020918613331759776725576655101454085224883917497875349141463939378834955980787776729151046003949284438495210271871416809299400109430969339841628525870680331432094963181417715886600389093598806014424414076195705,
   6977141443968914494340654838556308145395693577205943353682807996323805255132401287547856937744911176835274601495914697532142122557612087399980291116245139783712410032868216066114006888861850549918522925532140343089739566980914767997804563419358066855325590964959872163678203792002368789789721743325265558103256772359010935,
   0]
  [0,
   0,
   1045513693033391834842953291595002871351307484872673767351387762354775772450765714695847901291959730119665147549623315640540563908438899833263259748402881118478667335125449596853993975285306113120569798845671071590389754555300013517739852491835053851821217889647358431910138988679112031738933435958160974323655548081683719675,
   12245246363167791595386214682601740601124536398710223871604244144765091825963233988012842731838769328660516060291608598647048898280907114608730996322581625285555421193599614199104922807373453304621294998220781366223396418365586333434783790475005694398447899062263786451062440156252605974293817533902623258596098854924126712325,
   74319931968414924693780080772476334075855412151101145497690876089290995702280233749873493659618172769181479309895536003029664891644553393962765528674812933554436337716916694970666732932813988750880801171136584836989322340099327392670075252771363556618903731478802854439055072343118711749453865735935665332446570722281128682850,
   309398814536292107615396365643027845974508371270233506157608362528796089982786245806025586210967836941838184983871196163222713303065497634511149951231955562609194044551326676990655961029368382143511457618116121269624257413972736518734742673946786038067158444408891998862277194752572717143878077456031983487943996863641468965350,
   988037749434482887157960510195916842291451130023211001999727514303954380022367962329853618307687849723993935608823266359648814669919118826309018450591988398639700570768690292288010954359666475013390357476728458749365173019005036850711491456287626793752021914703367893305231996799842622912603223312859292234420252383120017142125,
   2568606768815691289651363696414765585745255195907974301133600929126383372647489830823299279787735847984478897234748869498396011904857260025779898119723764331946338550246257304582636538534462312753386429418612915477037632903750333917650210176969293591391382053854971360682643695286371957509431075748301626444778788532945362994475,
   5637466167409225599146432874772784989597793311494634857631384107532375387188014723744386750241926396012640743572810734754888235129533444988067252908489295620017109899121709188077162622258325763416914291367892311389265089677615287372576937719450294490344409220701247036391921186950892748942211265496960192866846662379999958372900,
   10700780031675189160805880486996536877846306537352812214833688712723174521908237782394424152177522325579545243643109665200605255220841385761545025164988763303409116527934917373765680437315083049086835291311769790041324141823182097733875012563495650255334655864288355993728026625482035197835917139549203159807200735632603113130700,
   17865743643586194347007377410141325524465310814114528463380299208063778243685374077634975278287483927752735988464986295808161913731525931583758783277795901114158625815436377431027753867411728635638417317549558867638093141549540213980447620095730132845967251330063749245821307966414057762766508962216877548893860485954319743892075,
   26558005537800849689638810518011850228590229970391450589151212641605381996122152903737198677090174175971206630208014257892109511732259353578415758805261582378036481421121630480347701193881681291789597744817113828854157022013326326664980825955423920502418551646908565820695217616584348813602568536504792670012365333901504290249125,
   35467706363140755175209706286917627462515146914428041124524778460853823158850286509873395361037332303065374200427501896015427650003887518854783007931407600327697843964244911907231984554273583342846390968866410244490703995654383583166273079196526981717098523452418438953384039393375685171714401341165981786011085566383331033567950,
   42836220559462374465989303287655632375628096624289348622349656487704769105532818088857474854030350969177227871367472210028946110307929563976917856999517528582486525067098731790001114077600329559829102031503558337920994525118297064240812233155602896469307578730084834943658124109051812297153988995492039044119352434224084913151050,
   47014220777522251758138949193408294237287322171530573382497366768567819581690373606819302790151054822499291429582889033260301853491619053790514062040607754210278975547404034281551517592428758083816855367921358970340761140123606543980108760475073633723416296366855855513773538884135002157266365937076846111555118970695646212929525,
   47050391922394008161434533346136013267089041382044800700211670743943240723661241505838681121373371130717026956418701231953062083525998293204003891149740106407115767268788411812746452903680625827769821928185280793224519880106593976279783823822954421455630083071088291873048494377303301138049503826381700289684200243015128128696275,
   43029140018453784018253440915026141355979865548566174645455510701361308093346925101778930456702237760528570203769594645489255157463112819964704231037258350794322750524394292508476938216794207593612206631202251886531035933921754302577858659262513073954324112187095923311368611243624311479030046389086536019642241553841744327683000,
   36000514310362549155275092060493073713761311940265127142849595965737962411707110791126738676609122786677760400462898218930755823242148998175147620170127528993252127505119109706965539624160747087126229225555600315049133029588131157155364053211035203698917094311766682699686576242578775005563090717306414958243074000288663975431400,
   27557628248964675470543297392265041738756063424886106596070106226287891132313965261764158072348013712522360534554340158858980057259055881562957955375699931937784410918052423740590194480153111974784717910441936806566294186088179428833032227912863846926476081050062908344929714535060665643055568606032117405557339145846855863933225,
   19282482402650559998269079517712052437526814929239871328567315603164415149059627224335888482221539422053289289913243390147789622938995599335509517808319061080494407136485539567963976752111789320081036710378154632537576576425674760370228262088735835719276912176141210674367088935374456786590553638052232688916097681701667124837175,
   12308583368033163160381583975865185681698627538426041476203975884481574490849839264697925145704441410917516892274420790247686544880387562665639339632207709433146739515849510824141879133994849251398239150215279818189518667615980188153781782052503648495221351653129926757875205346400731232686043312584285548208956015079793264195550,
   7144848380127534146502482782691200333436237122314327095769408419277143434475946230466334887283078261891861888006172475578925870667320102408494453944523476055559387959546717649108261100898627990369943978294440643782348816205402078164587048997230476039070141137583061690137111106311644708653609121090634824549734513753093540564250,
   3754213443010675547279380287113371581476913011584283669601268703385542078328998495002752507635306854214546222729980653298986080932641027933078183061095147450435791690341110824598172166258592182015390399510732373678898068462100422022438693934656252445013247586809835868510177729222910589292745738026438881384469537380494333238175,
   1774282301857251545919913998971841758026053698378789177486855489888464182385737937214055925409475001284182957804970062237060635305663101419601399899815154399237194055784367745495461452592518912923094811867404553145975997407931802801399347919770929670805806153382561411832434768699884149996249034841387756419431358558215699266825,
   747724907099620851388270319960921098346770515887814739102538517625737516788438329766270789301660818686263212567893739163113879633890707807115945500854858825987945686766884911360921023929464965951478265902605738549856692835636706534027846716063870770246865465160152401775628132154979282959647669266442663313948278315171048208100,
   277676565988615024682753454774907320297801723165145216413234356981353688341301258969101092981103913677456844122884358581612882795285953216671533628764966459441758388825504436263708146047207147983446667114441009303111811638740939338832769076235141930266043891822937793706329823721169524740054302592517966370222933103383023017100,
   89387886887626901261790790393835347333516454633872061825390568303360842827041077539568769762424081655454147400004522070301586641532314069396496357178819297664241225192113186726848356911086996291720986362132364841843902324220792782317532791378526781121909458671986859301867226549819118842982733777482835054421093126304426960625,
   24362432202108481109328823030952272778876696024942781489344554915917646717946128933399092535072545220496034441161295565370093112742562286941008351388845274110284678968024374062291874154169231015665882879403469685983979499038555741966381520728194026374020518097753172121714346321232436103725208280146050282374745959242727298975,
   5424877893610181262814511775824177053940623457067933808240074515744877671852941077364494426511758138947973412538603216846534751701955955807652965277394378273800086547227036748131788883634803636321570678424804589420763926654245883557091848528475757030037534931628351721113597771968198906089171006346968196798709798852107385650,
   930874706874291770485698351295360389092936823018075233011302469694316408742306694752768665448782943399250784358233202689407024777175630783870564158687101021878409220339529006743057595316979348495561650399001756535739142971017638801973917115276015708532561577733169665206368878716677374240885106130576707603977589006253944950,
   110224186730661302700947215287356252471338396508160114121734165675262624611349103597897240527348215644880851365276814142813540350701485220480712686656445823141180055752567625728857152537644206478090586282917751428450275357629419411293046079847798461032795943147554128648324348858307243797436676432973219622623401659867560575,
   6818992904569733302189663241440464904004011511880673258611663791715226740536476659453350962365706212508074669698096345902108137493316705725126247975629668423139910326939254637597638610664678869347527054373883168216159448878609566366141128014047742078351886505843518917144059208829287310694367358664452234809533600264720249]

theorem capInCheck30 : Matches (paths capIn 30) capInCoefficients30 :=
  certify capInCheck24 6 (by intro a b; cases a <;> cases b <;> rfl)

def capInCoefficients33 : Polys := table
  [780116206274755141987969038781587931677025638369784989956247216233237998487174514045678285503283863567966854407505373369716038639518069689368563771819242849556561961574978314952517624445270830102444490947577717996234783031168707974008790153134118353354127184562392063106559073681849663384028228049447479061017148258141095443951258584833712488042329641576401,
   9315827925472012960696003350508191838017256800645880843806162060765161172084566651894077871125840776632994456806369614043594805054862120163646645543678375340054251977522013530512510136051569671091613184028640655711448310254862135851890848647906884179352173998152109046001410607934795946565979593796875665867787801329204766730394278223668525272763164150069600,
   57901200876029758941484211384830358916774705532663908670302164367609519281009660215290688253077462753487908844277826267061645971063402737622519449687014397250205183186496050765556149095068081713584229479684597475584810951965036526002718513633191335922836607193331234615601074876636182510561387068768379187405673858276391184437766113482816044842086641384442600,
   247779798023867792351542452609990675339410703176748283499410448979604787184534904389819971606983572576894298217720478445982065426768466122702294403847040245500215021407242052031081441074957960834534629206060751095950548527247306688530784411957463209036125624939573549717360767578822716837626194395970483762304398979328735350245352330043916141678269476582866000,
   816174127965051665391160669115846081200500627152104446066573455248614618653529737943470217676339316062323764082931615447313742419887326115164912277645351260219053557782688916842451818192259772676848073729370142328864982914946962402885664985144209722115431988076548808705947925770786177160364352885400674808928692028536519982069135575348802008992663623738101600,
   2195850914617689996007415480429454950306146327695319859008661983104722347564204808757944874673372466503530149054709420050438164254764437659401848689517967302959639056971240459672093195818133511971396789235991322324443033620688302177585833865077229304320843983959488913762728990262390137455357822868879740933535582190101839927441626733575571749777496589580878400,
   5003888164984501396692202661209525183740189615740402834525785660670632140708128283996775094059957487818653160635885580194528012633539744875826728791085154410128945954912075051398264006009334684991547165459551959406943453474759435789830849055482276186249278638306540413370913302564984049758615271709261583275616230731566950666594041155623588874395253826361444200,
   9894814545122720079115507913830423926004958786467335712655599342488006735786138194898459503266536971113248835958051495360423080904493167993129464748035486021602123179586574324266699044836212276150106940322670671889128926783375024924264766845410697213727320107502081922178506342883065235487947202943496299270316087971808077426637891206245193717275318612802817200,
   17270009217339413360850024257540235017308386139116946905806968268265793138243792571194616390160047934563197869684492848261749883524881993346244719161764980181973214530762259971916144358184034864923411050102916201695908100702139169196096725820294681724131663627710556431427583310386956982336442255947669298813125573212214922140411820242508412441682518327590822500,
   26936904955773943069512379283372203416426480027523612617935335117547139906654930309788188779433943245968083502027572819712035262367248501071223833901022647783246540517998148215916478444728687619577517723327009493131127326013553434221623900512960797539094553556597894245685699935290908069608549332650775708767136601785524075278122723594794996869148437385751927200,
   37895606633513941324218043546930883160419736344153643446930900165912117348748893608224468613462388442475682092937012734505337392512171245695612961798946706264494743887177186621710634454105070937408816432058919303599539084739311727803211440257017971449357784898153340266580958631357397973182663559931127013728479739821677291002748816107697219219919286517974945800,
   48422473015273124770256745028808174093467871627023328300311010802298780153582583409788305903555855201893476002862210676572432606874021336101815324003167660798746450572434822062312321609034845944563648814327383889193812999705567367278321874712521033654037588608902345471333865357544379666605943708780987671039549511700272468715446914582604274273913149836074008400,
   56495268948168841559225158751970782199974303586998424765558616017598055393136750483473585648292123394838420789203761746108332074719527358717800299600411027228592963790089061277292769152229592832028065805486503779280330906415682369336358294013098851686948863482792467478778584778330568851514031644003274350601743428178101643597643655595954774595971559831344528400,
   60421757354117681020396722320914624070749456116582406075106184262699444673341919735252039458733875851465893646300901107790183293186341467080247000491507964176750022471399002692895865241508050709785585497255972142290023235660087395965085143656271817356906400037827864996147880156701151395211611298514663821204361972543057278062574651379146914000116460656360256000,
   59405310995162034639888699551983081134747951129286513255611536604355727658768646734767617079175189393312205122546235919661252884651856978411180604148819867373361546511870841458963377632054351873576807369144740866852574180016260323098755138376585929801565460057367466606225510322283220059200322255011422972675952540121328024987700700168308209186902258628351227400,
   53794500335006438553621794230005972151492691467417563652768996501342044806834109929671310368387324121987582344985422083379717876209632935750453321390796396248429736252646286189182523379401210618901533341338704549455990372565182046818034137540151531861636805013813173231273251492611400283082924922994544064760765280113356776620131382599846451799140111204829399600,
   44915998391253087510489272512415653151310515168637138659989131281471450823766092029620459006917074405937466861177290093232889820862423738891175402674177161922225980355231287870308678133530485234689336035538695352074265178978889540072656354866218519070116971922610154089415175935688702968991991962495570727739171767955442057192730571431899176320172842462179345550,
   34589865660916878143364787753975879410286135541465956630110564611452955229490269182959189092645381990860330142804211137438353953180490658046944753730561087682428299643237047328455129022360361065039310619380685124885978553075824179146980916586165795482362451997493672376284352200978568810922391467722226537280755775958696610245869522520239976853310008635337904800,
   24557655416408997674430222920758000226430673147609379040206674091804367367538101561367721296171612905766289020914266235424270333212385361907878289708407786397314400277448522827861939435346613367426528854430483890862244669727694643973495781330340499953382744728182044597698382013776492513229256932883664593640283857161071701838744060294867681084494626447882819000,
   16054008578485698116291827918773572931932746735183250778688021916700019438937035209279601244899541140919343480780697881390466427672357534827425251354342243779502403716390743880028694410771677509051118602776498815389904548390660298381961159619044114370503318723206246981886611022252457867414938321175554046110780758030012726376044547423546462101489035009714450800,
   9643706938016954227065197169751734872292757562008469589262177610904901203822265617620008100165798160780385967290045173878585082676016996361616694653362056172668046256676234041994405317735170818888024259631935484958070208165015145578225915210933417895191800902858897448020033442563663818650148952199506731053669352785772016707225149252708185697774564920282275200,
   5307192490611832687841408233586866230996571594901367787343988128050756466094992385616104351297710513378149356631074471484831507845561641130597648703904473415684715972892462210589587617209403626712180438098840993747173327108685135099779513699156003038357690471601442702576374087237897535459573031142999316814988114554818781576794703151893832373468031232706913600,
   2664779574932826910792811413570484000258097968614221420882963060675698827523305301206592432323163107053065818266219945373226273339753683971752012395349385967402512883734498326251327683310554260034204806531472678630435708443226507192960533260478202206551684193712809673068248423327209588831749556417652100273549692279838172017577629975736596731828119190963500600,
   1214112306580811246632310234259207230261541386011579959710336815296105592511578241115015409337438709031182532891118147982806565639306936792630005522276549084910067900802604673359010891432323005247558675883462877481169154623564876426961191942624103658261326632693209264265372382636263485110182968730342333256160792952042152986241286903192441153156779795232122000,
   498345232812235893432965509409108893088409797901367411893424178046764992616993618582853766587079392626183895183707002784755681106503956413402577067672391707942231499500007209566926109822642979916228839591359073981303175604178301294756025613583746393277123827211822571978662217961740529838101088220598727972513553987882084418581914992101133908625685716932506100,
   182535528271138643436488676482209431125267358453075542173260919787378468853431230583604424993629906253421962691310965261401707584162692582538509363082554939136239491818605727935445484297112697043680598055679305974665853866533627729886647914643566174427155796491761648524069988469776209567102001605854856328415684032695892155120766230680121711244948068684322400,
   58910230642571385379673475059131179771222797171829790094990575653684018273886835948049426654758569399291306181990285017268279634027483916593100538949999650573518038806512312234683720019254244400884150549946642122215605746608021692633243599764206422360456262404207384448555750899311145027594784319269311527178378112619964954876681454088707785780391072535802200,
   16462923728272195732603469355808908391652454307358349913276598985572177967866517584030331471352169063324789237745839748145511043656951566326270499093655083910032629180512500438295882265177054577295317086307096789562642576218027601083532906004427555439639573503950645295739635578108100131392841370705919312064356834287537795058461447473161419735246508512873200,
   3886692852512537539926942700193270656020138123019953658262266166127655653547437325542044360387766594648491848379296784252032557745954613676169736650461496880300965309213870087379744013546376692595112724014275574393871165886896510912469851376011921321482487005283991967317981879588099774317071779658048267635272995476448726599067561730779599204730391508602000,
   747074182302867465179429520972689073644050982428268350054746438103764475146327450650662015176214930130399039843949417729877147057221694080085004146256224012740521063978495805293536889008611757668865768240650495490994440507550604342448057555085205121047419266846055005338631256642691645200952112288243844753922165915159544454558385708795196158525140287171200,
   110087578311677472251539349511968895575779322952548795392810423352835355127962795652436033771749235211397636767788782267673611699825639675498652672632572086059518712704810461467318945296182037438326859825934871026345116784781566311612620479157575115514749438499177043980700908505854718862646461584659491486280574500530876315584594857706110011758483326003800,
   11111733311466022100294985248869207934547205676586178988432306569623065935911933428206205392889034179628604544026527164934818916903667782227342591032755091957626532607384916228990551090765492649121393964616499205436803522239189846355872939238962311590862109282502175738996774707630584008524410095024878377344103616777751995544804506727437362899339709664400,
   579763578725184563219402995327841357008188764717179213557290286493878643766066522318218044702479939461907722245875792417793579435127862028537752356372942147959771210250721927195863600293442193865134523160657663444402713924173743814338738150446420177601822716126911569127552398014379555759711622029004331738360604379451080880269497302773355000026837486025,
   0,
   0]
  [0,
   347726215971245650589388746948308210124708600185594934214713434357390542746761692647006605728387330188767142274304737496222363450818574378262340463290248820161817937263463803747831502595207639975031117067234641728499726817521410618876386642839596738389429931458636177449439916843641708269301938424927051441864939260475999021667029648675626333284689806734535,
   4307162208938293633734389818843854601399522673654081835097496822086388939986835939375675496271987882265695205575973120164420290065723639973073357707548984882976689171795364747238233288553068977979083747030466969329583885130978618773917275872893168310576272403264452151796414191482966153217032268358945275238419076512883348112716264010361826792234930467090120,
   27667859367184070116728991968167256913850721985710508192079884859540307838607751796941304618915906191258030980508380721285007902281946651559897846907454666207408235678294637822234926930887052246141236413933108795388037131782800301181751191481420642101733517845844459463017600328859104902909383280602711211899457941763425958724853122542708683256487538136031840,
   122038778600681015964079971243552525386613971121142889696776637594884144823339206312217729572297669466795003378206438410206448589138744944149146998461825664923067459597070844276771627686661675301590248960335356727601372067990496338781279931769229568785401447087164247287794190496697587097808597127876020510541629707662511489492571061885913514005649286338025880,
   413475537701127578696890388683117838522465789037237315389501500091107312121284089350271798874019693114802314918312724000362541733119328497088153460904196410069669686462485094568666676658881450238599393538903083947025653856107762282509168688209169652041543696887471483730350554742499996641357037278961727550096854219429993002592309606746007100650514187586349160,
   1142309411209765922838133657251600039012810167604395213599482768523476218806297448780456813889849920224030608915245181315542561444076627761195002872767163890424689603684105644492896739951350401058047990047009244322237103359597791202131380549682550883132362393646198062125873499665104401671795539749725737660128719712345324009632421875741537879550692803458174120,
   2669442181844516403412435644146317568548916661321893091247170601192772341849715246982207404260520343788935166099549754260793670720015604199329120226325212455392712008078456718211918958463305164254204535353463942516137576853403659052148949604825049996296740222781095170035052234277581855323434262421300147963885961944579189269492720999282554263481441244231431840,
   5407267108224624228698673650254049506997496690493836041463981021281907135507055311331214032340256586620257556215003690998503897170994087731125251568948197244056950769034583196341408973270812859434654401049649936089819667910293171012094346245592530363119917447790837012381679041415223037494027190633515870883892682714684141210261378981645246276161194013015109880,
   9658955179785590546204036035711585996578596393971619596949135306628219856579608352720836272201367954326103564488161073011300761641600134953415025726894724064999763321730208465122861566330871976462425998312455904229389411959499424698306230896155296828627472310040832501921057993545013372599828911083712521528081176425184793596439635870742083314615328312473462660,
   15407496581119444360577749627496674498639345949941304184549547865410166994896002223125562659368778930045708350088358355628376036828986459629941738938459407216270004447492308743957361517094181552761753722964279137050643193907906989266513242498539140258086926611351672428747420719255810606953427179432301465339773262930645493646176544235762273206396817700017022120,
   22154258098375546897637673671374537274426762171460644638500479511029159256149388664088569241859870057012101947680844476987244882584577204854215046430459358231059242157331721427608915163040135258579160004042915968645158448537986039649896803465161059475727915134625844836011407813637855407925334869005242929791612809723070712728831319726194303526641278497747279840,
   28919165503498570957285508791986337567218817840147483566571203768971257485174793152288650806180769633230376306112383336837238470109064935960795530115120845184945782475623651701156329340893779287273637431960107250687245486026688162994925303912122396968389461255801015608043569480123696596942037398359422830902050594203264948531561995612468686664202815448224829880,
   34454888365256821720150917209028153338074664402350968079380114253106650884073597534256880162483860383546407564850411670190534501219330380991652907793035839175143359468560806234645411831516732542458851007966251409145773504669436293738045925117646170829264291590135509369227951739620798642581135065737825953129570661831297719104598981920548795522289884566650003160,
   37618373980105376264311101046302738942971865042734157210099982845503665328255714117226174916556404831565780598682956845815304181505676771727126851349194851830336751168377364664836000008426220748992075628392693637065638275094038850020735099361799652884560949180388779674097870507871161447165312700091920272927030560967006651135823800010207958413161748342450634120,
   37748765608660610503473137310137257657271239794765757107661628725728093941359531518307396774308934594665929942926083975946396781203723011564070672885025442699244161696300850802343295646992968032339277396718959757187807880461237952814016513987461395149214589553766946880458489155294614964431977273666626901790791662640608039393872778317193162878809756592777175840,
   34883630509247308417023400953939812004802024743544546429701641020803305328832902406816834735449378164753698173851295334709148385378405827165371833907205600126734777849729807514085148679715351110801161591574944680182165348488478585866601925652503927727570693767526344302956804689763561014092913541916747307998079013129579186820083843733044070295085605407794585880,
   29720610284810965091499103809879886537458585320081871976442935307787100241317873757084232808734448256864675754469741569532233016231623406851208209084443228544722823255198614574258180261621367696999435403055282113049968142003093433208873005287867845226503708194533499760977026707355982783235165388427180177962499103134980103821281798879592184463170433869860514410,
   23354748271594231997704121943627650570497453854403054565915745894441531385893467926726679383871194077799701768064517988446101145360980751751229180834517669440379824042110056744804180154434383620986197559039165299606877371566054139456056954713826905612330747740970858768912923239140539281984406933294926367746409863981937694712311216373440968341346949303678460120,
   16920367071743127175172899653170352118376651600322317161590205819806020613882408933443256656479711532270065936766884801577286404846962491395760904132714977877282391733354400849005111510454352807053101750205145736826669584778318484261422446629693592767657222447987836963753870488305572382773011258945980190784441318321832591370442326097440790448124043637668119840,
   11289132184771712328248458011500547661199982173455911421315676143476324034729622837823175090158002673330034810691229574944074332947121768232373760700994281752275583771800154880748251855882420857638068743965981825182992791747348939829498285918812963751249334507560499678372693012913564508788645954324068997774592980636177774515209719489297768530667457182314327880,
   6922530830124771802200648048129826388692189910141823952405565183344485739111598401550835653242337284525871248960561164284221336764048379691486913487386312352224932886221402215418615032240702647586823850787272426227158667941517550709621857412364018214431576068835609965433014877800455690425543733246861779456542010831467968785645280315212119715421703852230515160,
   3890033317980499338423466480883866154567146412748293664994160423117103519073522939748644075857900338114294498633165280492988282183717516207982196738458516027668114073865533556338872627064285927190863558030900252660345338490701043827078625052106863048431715711763602119096744867082981799424923298509821389219343469432203502396521450865553035739787956575082400120,
   1995162567587231228954933676501257068309935090580382435300925397944631409426040732800141212613032144505285148635814535106364216854067216158035265311309968645667545577424930984491031620838740648253020035689932742384340406085086594959206557645479557719808044295368848081443384113283316986669541317592765723424374416039271070179127208317127027380381052310170511840,
   928980654388519062383132014940614211485849182732363350587951801196823168412897207310515638865677016872093104866964079073266091896051794699372717096563598823146936910621202840062487643454704333312321659779541260847540107197740043888273603447713832165955485508154024623265011454183638255324371779088038518856945516504039009257010490121910447693225289595836555880,
   389904505585056457468338470932119612182151272347280872994919038171929468432393031209235750267690964868048918161484627216140089587350646699588696398853661479266784920790626796835300181593867290833558576675908375816915751805292641276126828235860900909451221862625071574540171500497282514458078020430517791874101264614962754852726007236014975734615039358833686660,
   146136748160880081393343369464182867400140736548861202976076652666726623574333165247661875352517761551301753717128693961336250960449075903774251576973085861476062083933454778662215033445328928841565818544943302441579875433146572488450899224058830943598999501454799145708098645426120487841146206774952384100049103323227859977301615235701799901089340220319304120,
   48300947193637622648311066328117570906538468400591210735736937384825451957234802555059383343246191423174014179325781970009843242038637382407807979627473730304022463996479410405012825234311181090101460698194395782909107173632539531779600977755536927725346434831274232052975670434214821496264886035989092174426938575860270772671922236615101854100654094638151840,
   13837970370993091916532723755177358664260976458589284450172964390154573548444622974412129825670493530993547810634864293926385599979434824305749356348242506886999660296585465306176036753784601467417438740372682431478235488844972840003168205258887707415968201899516493453207162582605288202541714616807836674137093879929145988286347727079504779040198842363819880,
   3353451078353009604464444261349047623723822583234090026082507227688738170300918549153044409366395582056650368930759020852894639204787427901714798311726544787195087471596121483847919091674711879926800502607642281347857275055786918747038214320808653907583314928122007351899607830554514767264795891619430764762204984979806921018051170666311861541166355724685160,
   662664216720684499377626144890218358729955777482479179247624829341771758791777027557717268229077812019028232404576847970906782765612937913657178443927113238767886368040013889225373063262111214849763407939978202682160368873793430968820834841542921336793198470166960508152218900049614083187427199593751002132161973531940820819810047374237512731063313220972120,
   100583035868235898631452450245205081405541628800817181069834748279090311506873999088332649471408051356883768665495720294676324673944068846022385303897598692008668442436132261417423234089918545365344958993519708765989800573271718524449129262749580388126874815049213429233934819381316569237558451153217476676852580100913931568060232191767353338314461278239840,
   10483201190196036298122982865942293813216432433593713138381324987287985458732895452320601940124122428389347104700920738040540827037937043840322306881745225782761274536942678060007219327919960691835269483240364956832205806493114376727427659817378090492151511080095037020423055838651830326345793681822566562273950543511252743861684696663234753542956998719880,
   566622270940534950217053048213649132057236484005991813904988358669351354152714012615619208401666693937033143887589010321168254340127235290685189600034209983765088268101461257529443486802637969039248277076542845295535971572106832641603133016513807349234002163648035749215106927938209144008317506766566092158803330943757606351380434912123471113971470782535,
   0]
  [0,
   653120544782332695342147267026007687657278449399196900710560011441526804275289305696564783580306606556519561678529147353761863228187193141195098293551294048043970464927307223488406278749120295157536330761002713267464556758532098324571253756409423109851530342732047521237974301500312943443440796026853184324591053772848144804580171935360407121347127767908205,
   8089974235938183523654376652572423398937774382966771894616858538896705331361220868850771068904318469110351205176609274377224950574618514926758801351970074779437043683883087037432760481985135139544162819766958468848088629720957889485607204013243807593075633571318096721766342692126054577230203169393829934354857612834423153109547101340548314958483309730417560,
   51967457594139284135803489572220770547269198744564458530680502487078578416109481278790981835596337443126547790069371329538464341948249089906371095645003796173811445585331353431832800818474342693144405911920209032304181143874395349824899797051794918251734451231270953735261397385312645556701557524368882265316162115574350995572832480243930643077668531235685920,
   229220662415739058153443527803972042230911614936602259198410511900159673339033645658478194285240847389970850307226956859480200692908170869473588255281617978509220185221101440530615680535165629419496280725454116483628956294496828268312326912977748251204931822164464648617582414941189862163449842932133920145341978252274486510015856296451970058087958320273890440,
   776614922988318609640820676701826718705460724496566658302837309571812137712517999972135515551608269182198904604445510065237374408068592435944857184767294552736358982974199397600249615570490862805909811315475967188227980028478769487702643393381410838901589663116931947410195738819507574875511427707150424222255253096559681869696526562815019104180488123023817080,
   2145555068016505428882002086025161773130284900730633478870556146667893443257145718990381578646893290492369653191128302023990137405789313520684532416025836059458994436367569662570727798012989098564561113997811453751898953643062688690076917282705421617613307972872616301453767627248454162868423804729810816162311643898646665771432220707391065850083004226786709560,
   5013908793737315047204135749715431989786957327144449172802362760677842395355613456845174887634566510601689634665703597671715583786908589408362402558651808461167065640940528464799196607880577266805018404755850107301488748952267902921427676283656280228021135030618644031703093075767579672386812982665150752817134296681919963071249344743197263430744601763545885920,
   10156258220689612598083973063236652768041883863462358718607917256572856704628145946832545278694312015111570973421207558567952131353389267529931316770648688107582594322470356886727555467663621797610950798096767145983923064797673041903440680960014891405047084889078396133895790907321570887082648138379514804005561295236464924227481533206770586462038849816548182440,
   18142037555118828393913823119497326527396182994291118271952239767937001642749549406080136020486781836924849379654412513184790234801199989905063547518844847378236986587055815633496149437129638842678982675005055515746713395062711203935124071632109611093273699913779505446483005717953259127690892732483783483531285447938682566499571712868511531966241289366845217580,
   28939297926345566774327662332675957661663437625670986047606314656764949741959936358952819515256304660985764007926576970498218091971526977284008481265189178279691353053013504977202208300972588530768824752064260952322184716898982259867567165470225939116005856516907141980027145514418836943724737290252378927670015712819759238063787890652043033584425249242090133560,
   41611476080526393443401212195506967805530993770749270860315233433170158829966342757619083621568804774945372903498696350345803244744231159237487812962280887047337802720082043519264888530526734608064702939334229473104389710718149179087314535481680784522366203597962078865139031931734752882458926182089567024740327063983568332316699185011427203284531295968640309920,
   54317736945831258375919216805919340732617256242922692521319089560344099122456972567939021041680834746657006754033553124078168444507075442411404824627321884008906331046608569109157934644259074810040557436259592541501927883050763380432408990621110588753575822384118711789566840718921478820043188991222051554222884777131811730550183723935282190595009417782700542440,
   64715268581854171239951404279192142271259562564558343227665612307170824966169293795754911862838727238731615481626981277452315291752400702719038790609938235530431029657210204173449982776366408097650140127060134458631455841758231286421968397047385614152281145378612695724747311511681423417943456259508959131622187863679613857450330415290661631466359842598167019080,
   70657119823670850129613327567679569224460475100148926408985580795325718168191946706401078583189138853236794648355241886978359002473773480838594588660984935987566060054796394334406461880090143167879456721917067294276324475216094793182978909503483540629212410511489657056459406783694019185287317439768259793347043979904530849147767850069600854354582254887481689560,
   70902029317305613542736465762688374467941097869097402174367792446224748591197394884958905814402981858202910089359538597543520653813949892711282886289659452433775042209599597069606102470536987789820787507482675913832665485266185506693470510171914003041774700984065122554844220812579144350678873223691940849355617435018988965153002602612486985439053027691615757920,
   65520558174046919737555643244447676523375889081536337892407216595353586374869458294356229206101475438591526021478251143806215772048749654659779131261039968836845301763955790088166347127335106558706950656918842017913128062146398326530879703790783106211399314803272593418261126612189272344754722746541985153922723768635911762592394533382162148121668119178157170440,
   55823059317691172764048311261612205775245916950950348554457091533623204700135941797706223380740753379840526304852937752978642479948890723143801600997719688925214542567398234888079985100228287101166693739234979749862027978869553329239589973307989921792854472877702893324573144987101239786975397962263128958445247263961573071473396172048151981903605296919748602830,
   43866309797185999094237978023881641860698783008013653365129158356019045790954156313632825521330634546244884325347551915412418296078420790404593803883569828614287478129245089601792517300815240409026405109310689457441840848424650343345606413383211814101495726126864357264581253827760467184239851351597045026500331607410247396159586172274892161951990532040161727560,
   31780863369610741906863034149515751883517082833268867959499980359582686080115557345996566508351753126546010857284931125612352036453751007613039159162387097258831437965996396365961974166075782615113387936102190905363017609465636202484948261707418840510640209405070104580139066602227989962177515864542541984636792280200709647821754946487574925390251381364833229920,
   21203935234056588486912965746752014039079855841255313102894204472893941399473597630815130081395236508129786513950438910817157831425543991501534735805364966301880403842349124377438364156990543916961774463414525089828445367346512939400600139636448221959634594803532679147162212453859534331270890886958811349223753788309245270883854984827679380778417947928109916440,
   13002318776613201828592239401019645100035664945009598209920286215471024322281713645051305487814841355142032064490425720325125113873571247398264726790868457360550439171667516975127508634768936970774974463140972342964162898679319432887203561555012931497726725633419704469358017733085373284272354841256826163346130707871036873356579479903541699710183621594363275080,
   7306497362485152796353503676800453574262824667009128559184130895146518496188933080208020299498759241712990666803417925539277078519810214089368338006205772892914640668732988183679406046841389793198712256271822419951602254035757267786950466732839201199048457639095706104636957273224265197998409338558112552866812916421104557518400851543180807701179511772239947560,
   3747435779129305610486448855038506336103516909073180272458385707326646246942639821009460936634181144589367745057704138990572603447702092852932223423078345906341461893696031389008958323104709421514918428907913524271351191320403549366415361099602887232788261960056757667925334137019296420101905538171345872967403558490147690865726717542763063488624159307367925920,
   1744868011725207515360498889943814335370062689229455685268423577814162534905656430267714320356259142484271635210360141495879651110108342425054492636902684288381552853802110782806173084328941358181206744564435216035311838479570498823404670397062778907307399692613934945477755659631455474659932320219408950500593000907905525475597981523611812116029059271616280440,
   732342375709331571112204778664333498665101866782389254640963077193497802659227186840973375630060758490736540387996754471768720765358416932800882193094393863640586744223488020077987247968132259460607112993464894358313328518401689687972981298596465376590270783604671486955352506455672829477215916850617583605567701344793127245265945951692396783937708705187329580,
   274482935676742683661567779392170993452086921463944861493097885844696870825398167888603936608108948668372598508540375250187938440571559586338621001177022418894662962239000755576343394958971755754165306370320335382287282363141386406010474668020240365495216135317927512862322309448911075562709782741068788769398486375797775863656382815505889734286249384672899560,
   90721779076961897469473895588495521963736551686803411573490843314354772737688457161646381879211213284941883192710913343973597826390717051755972842252410127476466435455638401461423638309936109551658551410137588166055892424399930737021706045815520981576647673424680643162936439609881455524105928820810852457332040315194122458477197116309966596955888068609245920,
   25991318262101210448056967152748847752037166411592713737664734815115386673930752931413432610098440614477988313822712721165193502884882433907067911761083995917738192377521694712711745724448223952403895763545126875633377761161127570239880932324366627457550325557433255635770834204841575008987593619487313783812276329582263336567428800464059467894755466561912440,
   6298655938486767507352546014670426740807046001735414017512739690661961251555381637795446619072037721849789071151711782322803006387066504659441757261024790326363494180620842678910977935845214487913759674910654930629028619418766022895823649761466285089241302749112514964357556353964549275218272868577835278745834969582487004968343857638243975031687063210985080,
   1244656267930516116978508760180379679961254711778390646314142867353323670914355201756066869815139644367303174244970135667677906966606118155752275219720239397704298806762666219031654357524120790370727898600435049219635468762024125611135355190150432669665057334620436752898218864223486653885980441520091185553452369054478134245740334666371055735314544963983560,
   188921180413832949609069526688650300098853574430754069171321367456189892683212394409474992751482469055655801010077388365648183071708127418807053765637735196731289410509678436578730933795713118576382511831580691292938250514354481133550888459834108897429432688774610103613185122397319159516182309303643554038672453438997896002242339900063693799140096010789920,
   19690186583371707129474240993066823007000273745399581678014570397993488776631766792002989736789183427029174446894639841084685825152743025890652778512890580340239229820850294131668793953645678324349633372641645807389951533706633302606620478013448351528640810134288639250483212580219188117550313649607837258072587086767281948909562538818496168172897110612440,
   1064264439334326573629637598854708250235557564676827112305364282787862585093126807232689211764792325117666599310937621768647515073098442738293408847521874206352859948229416788109303364286547979168794850533972985864061182164810726668879977868005286108690960597017138421423431959506034480700209494396784346029084487092716735681803404970820400697300098932205,
   0]
  [0,
   0,
   291119622671000405021750104703380994938039275020183776368942564398911286627642707871689933472682524269781076775199050438862337657964441255113957673239949229376695374297562922828515941751611552221612912000895020490982759695464441745371589020247090130604755437442253407687544081497962373330186862306152364558368368791537648960324821194489641414773848879689675,
   3735561346840629609128013637730990897856432615010574752922720281781259308452236142921979887295320177644381215759859759165267482004090499201452867721742864338722915044290067791326203167423747207328014805140941772618374900126776550064691517008592989414376555302795563523587166121073302097455573359275379302413269281179122011899210716998891357731747525250609200,
   24777979802386779235154245260999067533941070317674828349941044897960478718453490438981997160698357257689429821772047844598206542676846612270229440384704024550021502140724205203108144107495796083453462920606075109595054852724730668853078441195746320903612562493957354971736076757882271683762619439597048376230439897932873535024535233004391614167826947658286600,
   112575741788282988329815264705633942234551810641669578767803235206705464641866170750823478300184733249975691597645740061698447230329286360712401693468324311754352214866577781633441630095484106576116975686809674803981376953785787917639402066916442720291783722493317077062889369071832576160050255570400093077093612693591244135457811803496386483998988086032841600,
   392116234753158927858467050076688383983240415659878546251546782697271847779322287278204441905959369018487526616912396437578243616922221010607472980271065589814221260173435796370016642110380984280606569506427021843650541717980053960283184618763790947200150711421337306029058748261141095974171039798014239452417068248232471415614576202424209241031695819568014000,
   1111975147774333643709378369157672263053375470164533963227952369037918253490695174221505576457768330626367369030196795598784002807453276639072606398018923202250876878869350011421836445779852152220343814546567102090431878549946541286629077567884950263610950808512564536304647400569996455501914504824280351839025829051459322370354231367916353083198945294746987600,
   2663988531379193867454175207569729518539796596356590384176507515285232582711652590934200635494836876838182378911783094904729291012748160613534855893701861621200571625273308471917957435148210997425028791625334411662457787980139429787302052612225956942157355413558252825201905553853132948015985785407864388265085100607794482384094816863219859846958739626523835400,
   5526402949548612275472007762412875205538683564517423009858229845845053804238013622782277244851215339060223318299037711443759962727962237870798310131764793658231428649843923191013166194618891156775491536032933184542690592224684534142750952262494298151722132360867378058056826659323826234347661521903254175620200183427908775084931782477602691981338405864829063200,
   10101339358415228651067142231264576281159930010321354731725750669080177464995598866170570792287728717238031313260339807392013223387718187901708937712883492918717452694249305580968679416773257857341569146247628559924172747255082537833108962692360299077160457583724210342132137475734090526103205999744040890787676225669571528229296021348048123825930664019656972700,
   16476350710223452749660018933448210069747711453979844976926478333005268412499518960097595049331473235858992214320440319350146692396596193780701287738672480984562932124859646357265493240915248233656007144373443175478060471625787707740526713155225204977981645607892756637643895057111912162253331982578750875534121626009424909131629920046824877921704037616510846000,
   24211236507636562385128372514404087046733935813511664150155505401149390076791291704894152951777927600946738001431105338286216303437010668050907662001583830399373225286217411031156160804517422972281824407163691944596906499852783683639160937356260516827018794304451172735666932678772189833302971854390493835519774755850136234357723457291302137136956574918037004200,
   32283010827525052319557233572554732685699602049713385580319209152913174510363857419127763227595499082764811879545006712061904042696872776410171599771663444130624550737193749301310153801274053046873180460278002159588760517951818496763633310864627915249685064847309981416444905587617467915150875225144728200343853387530343796341510660340545585483412319903625444800,
   39274142280176492663257869508594505645987146475778563948819019770754639037672247827913825648177019303452830870095585720063619140571121953602160550319480176714887514606409351750382312406980232961360630573216381892488515103179056807377305343376576681281989160024588112247496122101855748406887547344034531483782835282152987230740673523396445494100075699426634166400,
   43772334417487814997812725985671743994024806095263746609397974340051588801197950225618244163602771131914256406086700151329344230796105141987185708320183060169845350061378514759236172992040048748951331745685598533470317816854086553862240628277484369327469286358060238551955639184840267412042342714218943243024386082194662755254095252755595522558770085305100904400,
   44828750279172032128018161858338310126243909556181303043974163751118370672361758274726091973656103434989651954154518402816431563508027446458711101158996996873691446877205238490985436149501008849084611117782253791213325310470985039015028447950126276551364004178177644359394376243842833569235770769162120053967304400094463980516776152166538709832616759337357833000,
   42273880838826435303989903541097085318880484864599659915283888264914306657662204263172196712392540617352909986990390675983896301988163518956400378987460858279742099157864741524996402949205162573825257445212889743128720168450719567127205981050558606183639502985986027378273106763001132206110110082348772449636867546311004289122569949582963930654280322317345266400,
   36751732264724183027325086988599371873429019012807578919492474899668764931333411006894138410935718365289100776729474333528251075254271324174878800838721155662580068370939362786483574586257883631604267533091977945191352212643063190343667223872801157700010105247337026899802124213539729361605040934454865695860803011956115148386236367677754975406641884175046523850,
   29469186499690797209316267504909600271716807777131254848248008910165240841045721873641265555405935486919546825097119482509124399854862434289453947650089343676777280332938227393434327322415936040911834625316580669034693603673233572768194937596408599944059293673818453517238058416531791015875108319460397512368340628593286042206492872353841217301393551737459382800,
   21787583070802018872110337889764134693337299140605840342505172601235740667128833498308030260935091548390537581059518553315633008983913797265791412552321616557896119329387438122896085271761562333712232389482391249457727601387324690661233002340131298074254503981494192332560400673056907105777416293023966205436059600183588700081774742931955912852020833227469611800,
   14836472212333775733946457184233438265065780864628414752711042478315232621265024027107704769485843324277516872753915652120900127193872302094794914851326240265643148087194206218452931258054108952135421937895285361473954166407715608581886023401436027531064309081321380689261589911636405874846383003383856509313337465824264641088038691158012593381191638338895808000,
   9287586858570707203722464408777015904244000291077393627851979224088823815666236674828182614770993398411761374104380325098455138729732871978545885231832828477448252952561808868531778330116456346746315766672971739057553322440198986424614148973523005317125958325302524729508654652666320687054252804500248804426229200470932867759390730515814206653569054657237098800,
   5329559149865653821585622827140968000516195937228442841765926121351397655046610602413184864646326214106131636532439890746452546679507367943504024790698771934805025767468996652502655366621108520068409613062945357260871416886453014385921066520956404413103368387425619346136496846654419177663499112835304200547099384559676344035155259951473193463656238381927001200,
   2792458305135865867254313538796176629601545187826633907333774675181042862776629954564535441476109030771719825649571740360455100970405954623049012701236062895293156171845990748725725050294342912069384954531964618206689055634199215782010741468035438414001051255194381307810356480063406015753420828079787366489169823789696951868354959877342614652260593529033880600,
   1328920620832629049154574691757623714902426127736979765049131141458039980311982982887610044232211713669823720489885340759348482950677217102406872180459711221179283998666685892178469626193714613109943572243624197283475134944475470119349401636223323715405663539231526858609765914564641412901602901921596607926702810634352225116218439978936357089668495245153349600,
   570423525847308260739027114006904472266460495165861069291440374335557715166972595573763828105093457041943633410346766441880336200508414320432841759632984184800748411933142899798267138428477178261501868923997831170830793332917586655895774733261144295084861864036755151637718713968050654897193755018296426026299012602174662984752394470875380347640462714638507500,
   218809428100979431410215764505344382007398960923939220352822138142254925017293962092755013289103257768796280104535344349853610069244940261631516287528570130701638429852760016871682388642944336346141130614087527882515107058829794858352047656267052425910266117501341713666064217626012824388209198900143157100948261561159869832399102543758057490041452555132979600,
   74083156777224880796715612101140087762436044383112574609744695435074800855399329128136491621084760784961551569856278866654799696456282048468217245921447877595146831312306251972331470193296745597828926888381935553031891592981124204875898077019923999478378080767777903830828360101486450591267786168176636904289605754293920077763076513629226388808609288307929400,
   21765479974070210223590879121082315673712773488911740486268690530314871659865649023035448418171492930031554350924061991811382323377345836586550525242584382529685405731597672489326566475859709478532631254479943216605678528966620461109831167705666759400301927229590355016980698525693358736175601966085070298757528774668112868954778345692365755546490192448171200,
   5416287821695789122550864027051995783919369622604945537896911676252292444810874017217299610027558243445393038868633278541609316164857282080616280060357624092368777713844094588378142445312435243099276819744716092309709693679741881482748417274367737127593789684633898788705076610659514427706902814089767874465935702884906697295548296388765172149307267081991200,
   1100875783116774722515393495119688955757793229525487953928104233528353551279627956524360337717492352113976367677887822676736116998256396754986526726325720860595187127048104614673189452961820374383268598259348710263451167847815663116126204791575751155147494384991770439807009085058547188626464615846594914862805745005308763155845948577061100117584833260038000,
   172231866327723342554572271357472722985481687987085774320700751829157522006634968137196183589780029784243370432411171056489693212006850624523810161007703925343211255414466201549353541906865136061381606451555737684270454594707442618516030558203915829658362693878783723954450007968274052132128356472885614848833606060055155930944469854275279124939765499798200,
   18552434519205906023020895850490923424262040470949734833833289167804116600514128714182977430479358062781047111868025357369394541924091584913208075403934148734712678728023101670267635209390150203684304741141045230220886845573559802058839620814285445683258326916061170212081676736460145784310771904928138615627539340142434588168623913688747360000858799552800,
   1040141112042359162333332659341810548226583540687431182944256816313971960112718124793034242513868883750822823271838235309862009670189760580071103495167876821359102018554260275570545696371275269918390460638038079797100773916570806575938804071992332270140744155072756355026858729879176645571368065331721335669700976676200780831003570950647569855399065105507]

theorem capInCheck33 : Matches (paths capIn 33) capInCoefficients33 :=
  certify capInCheck30 3 (by intro a b; cases a <;> cases b <;> rfl)

end Petals.Braid.Numeric
namespace Petals.Braid.Numeric

def leafInCoefficients6 : Polys := table
  [19721107412375911230356695914748767546919321443205207493225742336,
   82656032019620344060300833775185884749159478507219242184825118720,
   149268468451182405936396858562029621366801888879098228315128530432,
   144353113464278858755073740005391620501355732453301128017946372392,
   74634234225591202968198429281014810683400944439549114157564265216,
   16531206403924068812060166755037176949831895701443848436965023744,
   0,
   0]
  [0,
   11716422603044573898164028317628551852955534171555913415127171072,
   51001559348455498799413488563065448789803424953069748930308583424,
   95342184373036221434073385758596275166231850848169494587736612256,
   95342184373036221434073385758596275166231850848169494587736612256,
   51001559348455498799413488563065448789803424953069748930308583424,
   11716422603044573898164028317628551852955534171555913415127171072,
   0]
  [0,
   27825361733130615776323714630851632638362114574695038776837865472,
   121123732550901117431695561002934614694430938793994496717493428224,
   226428395295095269457440797364344724215352265741764771025964603456,
   226428395295095269457440797364344724215352265741764771025964603456,
   121123732550901117431695561002934614694430938793994496717493428224,
   27825361733130615776323714630851632638362114574695038776837865472,
   0]
  [0,
   0,
   16531206403924068812060166755037176949831895701443848436965023744,
   74634234225591202968198429281014810683400944439549114157564265216,
   144353113464278858755073740005391620501355732453301128017946372392,
   149268468451182405936396858562029621366801888879098228315128530432,
   82656032019620344060300833775185884749159478507219242184825118720,
   19721107412375911230356695914748767546919321443205207493225742336]

theorem leafInCheck6 : Matches (paths leafIn 6) leafInCoefficients6 :=
  certify (start leafIn) 6 (by intro a b; cases a <;> cases b <;> rfl)

def leafInCoefficients12 : Polys := table
  [388922077570468109246624259669472364475056976433901018777870046657958339193962311595919837180525569365431414782720006898262736896,
   3586150668627373940206271145972756360357740202685241085637878546363001879670504571729729863051019447492209162184003617024926285824,
   15557772304090737286823146317080793184875799602539623143892237108966747815014853614597971655084795225752892434096682451774430248960,
   41852845898935471911815140975184350858790515764197881318289438448043854810038490809321709986625249633537843574660964625362026758144,
   77490390329488712539687447678630162406072781926871298516513830069619770757771865967586368176253585203763680760698731279722995908608,
   103607556996863228519340056148323396876196351910096946709042656289835102539488828324177988390435954112555805670254958617305599461376,
   102035086378013761129011944281752922627657299680834332249452500773190990875839239430528913272132330603886437405107249402011119167040,
   74005397854902306085242897248802426340140251364354961935030468778453644671063448802984277421739967223254146907324970440932571043840,
   38745195164744356269843723839315081203036390963435649258256915034809885378885932983793184088126792601881840380349365639861497954304,
   13950948632978490637271713658394783619596838588065960439429812816014618270012830269773903328875083211179281191553654875120675586048,
   3111554460818147457364629263416158636975159920507924628778447421793349563002970722919594331016959045150578486819336490354886049792,
   326013697147943085473297376906614214577976382062294644148898049669363807242773142884520896641001767953837196562182147002266025984,
   0,
   0]
  [0,
   231060828643431014905553839643423179317280235932909281195107401297942881659761792745382371928885529939677068596811787830864904192,
   2167926832308742695266815249467888207146623461423532845220927847591240885314722093015080502015460292126665078222986710391164239872,
   9562295972543920529694587067734741165842737024466646990678854909437599634913376189760174631712564753381176199680228000171617681408,
   26138972573855594135095676258874314956550810763946118224403942160842766579902367471415769332967892543472690766398178630190759936000,
   49157714417059906445382402423994206660923255087406500964708060749698055600818885709086031518670950647170809733015093717466611294208,
   66744526314455723990063651226671188508399141539428705663138346711515997431925425417243291578504006853820910095286500493969820295680,
   66744526314455723990063651226671188508399141539428705663138346711515997431925425417243291578504006853820910095286500493969820295680,
   49157714417059906445382402423994206660923255087406500964708060749698055600818885709086031518670950647170809733015093717466611294208,
   26138972573855594135095676258874314956550810763946118224403942160842766579902367471415769332967892543472690766398178630190759936000,
   9562295972543920529694587067734741165842737024466646990678854909437599634913376189760174631712564753381176199680228000171617681408,
   2167926832308742695266815249467888207146623461423532845220927847591240885314722093015080502015460292126665078222986710391164239872,
   231060828643431014905553839643423179317280235932909281195107401297942881659761792745382371928885529939677068596811787830864904192,
   0]
  [0,
   548746947527283218714802997101610605664534223180248584277102773797772657371704122046632876289860750279682905478074344140903022592,
   5148614928269608835902541377009143713067272319970856696862189625698780291981662920819934394322032025888294400137822936248480694272,
   22709520939109160930199513621345320745596250719283918396638232376053467502666362717745524606411646822014850288944754961614800683008,
   62077512210161534645540382559185560287503933561785460323080022905082209343388601371786540904888621550032781963280198858176987136000,
   116744780550437279771219453046351667389156899846752036462910258852384012506882482064805187122729379645067444242606317757045668855808,
   158511744696165619248102422263778066403686022539122819058703471902757274721007739011296304602006408338899832236705656858832690631680,
   158511744696165619248102422263778066403686022539122819058703471902757274721007739011296304602006408338899832236705656858832690631680,
   116744780550437279771219453046351667389156899846752036462910258852384012506882482064805187122729379645067444242606317757045668855808,
   62077512210161534645540382559185560287503933561785460323080022905082209343388601371786540904888621550032781963280198858176987136000,
   22709520939109160930199513621345320745596250719283918396638232376053467502666362717745524606411646822014850288944754961614800683008,
   5148614928269608835902541377009143713067272319970856696862189625698780291981662920819934394322032025888294400137822936248480694272,
   548746947527283218714802997101610605664534223180248584277102773797772657371704122046632876289860750279682905478074344140903022592,
   0]
  [0,
   0,
   326013697147943085473297376906614214577976382062294644148898049669363807242773142884520896641001767953837196562182147002266025984,
   3111554460818147457364629263416158636975159920507924628778447421793349563002970722919594331016959045150578486819336490354886049792,
   13950948632978490637271713658394783619596838588065960439429812816014618270012830269773903328875083211179281191553654875120675586048,
   38745195164744356269843723839315081203036390963435649258256915034809885378885932983793184088126792601881840380349365639861497954304,
   74005397854902306085242897248802426340140251364354961935030468778453644671063448802984277421739967223254146907324970440932571043840,
   102035086378013761129011944281752922627657299680834332249452500773190990875839239430528913272132330603886437405107249402011119167040,
   103607556996863228519340056148323396876196351910096946709042656289835102539488828324177988390435954112555805670254958617305599461376,
   77490390329488712539687447678630162406072781926871298516513830069619770757771865967586368176253585203763680760698731279722995908608,
   41852845898935471911815140975184350858790515764197881318289438448043854810038490809321709986625249633537843574660964625362026758144,
   15557772304090737286823146317080793184875799602539623143892237108966747815014853614597971655084795225752892434096682451774430248960,
   3586150668627373940206271145972756360357740202685241085637878546363001879670504571729729863051019447492209162184003617024926285824,
   388922077570468109246624259669472364475056976433901018777870046657958339193962311595919837180525569365431414782720006898262736896]

theorem leafInCheck12 : Matches (paths leafIn 12) leafInCoefficients12 :=
  certify leafInCheck6 6 (by intro a b; cases a <;> cases b <;> rfl)

def leafInCoefficients18 : Polys := table
  [7669974066811597758265624418194306267579184322649422621443373803385889628610127083862393461532304125695728902087604329142597311934622951446400931980906469546830068249731410012896706296656429056,
   109298969369126389509323420302120467539062977774635004809650238044574599917972186933778889753382773037295770934103207906406530665779010639958335252694277704286892143697889315265619277888102596608,
   749597584396850653179184922239217919197535452886123734106656733283140551505690670997284811088349236715366236017140382860902055196002846678560045888031735316680652180535796678682850598146753429504,
   3283749992847960441798438222350102761231675926997482356571978407890418457289565742543475524390138797623121813246529485263105750918662243543511783001435672479261454471804827737011232431992461066240,
   10285316515547556775076211198371662656720652754446619706408056204244868825970069808089346906037687896223958165172862958868154112271332826707880869340153737735625655560780355111774154931776476151808,
   24433429567975289697365212453382852512780194645691012009516005890969959365262531946724366185876255155776615702010050514425972911128687923597702893790795325596606356584701255116827499730251437572096,
   45569074893186983231718491157932260131088814201184364475002660914980338129471231569852459870610763812343447653734532551227398753889529734962963826642751952712216779016165604043226144650564554719232,
   68134837154081074583351779583758276374807076556714007920051169037780939227035893890777540883654171225452791898884010152309595019319423229983845987585022217359023195646565918642125375941934507360256,
   82670959157109140598472632930972438109967997282315371026472025881732847438047343184218239782427323167492595783407765806787285604151164889352384210805057201487640555634156506985585835621155180462080,
   81855783776484100820534627100866771593336440909719870665289544278472443334459184305976796421983151615770023711122108845449094543432201028444364635614219234999934124753751922875685453118704293460480,
   66136767325687312478778106344777950487974397825852296821177620705386277950437874547374591825941858533994076626726212645429828483320931911481907368644045761190112444507325205588468668496924144369664,
   43358532734415229280314768826027994056695412354272550494578016660406052235386477930494798744143563507106322117471642824197015012294178419080629264826832320137560215411451039135897966508503777411072,
   22784537446593491615859245578966130065544407100592182237501330457490169064735615784926229935305381906171723826867266275613699376944764867481481913321375976356108389508082802021613072325282277359616,
   9397472910759726806678927866685712504915459479111927695967694573449984371254819979509371609952405829144852193080788659394604965818726124460654959150305894460233214071038944275702884511635168296960,
   2938661861585016221450346056677617901920186501270462773259444629784248235991448516596956258867910827492559475763675131105186889220380807630823105525758210781607330160222958603364044266221850329088,
   656749998569592088359687644470020552246335185399496471314395681578083691457913148508695104878027759524624362649305897052621150183732448708702356600287134495852290894360965547402246486398492213248,
   93699698049606331647398115279902239899691931610765466763332091660392568938211333874660601386043654589420779502142547857612756899500355834820005736003966914585081522566974584835356324768344178688,
   6429351139360375853489612958948262796415469280860882635861778708504388230468952172575228809022516061017398290241365170965090039163471214115196191334957512016876008452817018545036428111064858624,
   0,
   0]
  [0,
   4556775420469687653547190144825844232188374004300886715683211119290991639684729057168939555314776857796970198411216217468755847604679960968434005761053264726970931816142419204201327028718272512,
   65672203423130306900485640128793818002389872498385106906595194295994203769412788484446716503068642289865897238653073710918370611170961046796454599081784589898609085743103008016744244045760430080,
   455344885600473952299864545663726303519528854693648499082996105844382480797982461656617349548515024461530724288188341336878395297517345390744317196158353920937447817675724665883019131601249370112,
   2016060593271421590182134690260078468194766367761682415373245352360230208057762451093518513389544122699552807673371653826100440374946167665669762516395089414762554796856179444497372536356152016896,
   6380750103072088908328583722411498758956630116050896336839165318015131852916428791420398079257688756653435648241227858679543509268173123756522468520674768883765029437490042450593326292018539790336,
   15313697870825008640286391320018466979088414034109009298882497437237680710037271898404039909426558861394667802176981350118733326916928419034161780125700593388348361418157923296109376959365416747008,
   28850121762094821699454074812006735235637327530658443051015166011696340961534548669718940506667137447292682469648542871537387825485169133768369108081383932228150551608847743654360180859914567024640,
   43569865793320767896657089726353319696703579464271242013125479527113071110800259150005591093032606278407454359002345968999018059727870706566673059965813275723911717717986210305262410174887436484608,
   53392923639209096362467048653456715935066222996961106801037490448620046018318280323010564287446264587418036211816955234090897760014652509538049435301388370096172472653496920292551411602492246947840,
   53392923639209096362467048653456715935066222996961106801037490448620046018318280323010564287446264587418036211816955234090897760014652509538049435301388370096172472653496920292551411602492246947840,
   43569865793320767896657089726353319696703579464271242013125479527113071110800259150005591093032606278407454359002345968999018059727870706566673059965813275723911717717986210305262410174887436484608,
   28850121762094821699454074812006735235637327530658443051015166011696340961534548669718940506667137447292682469648542871537387825485169133768369108081383932228150551608847743654360180859914567024640,
   15313697870825008640286391320018466979088414034109009298882497437237680710037271898404039909426558861394667802176981350118733326916928419034161780125700593388348361418157923296109376959365416747008,
   6380750103072088908328583722411498758956630116050896336839165318015131852916428791420398079257688756653435648241227858679543509268173123756522468520674768883765029437490042450593326292018539790336,
   2016060593271421590182134690260078468194766367761682415373245352360230208057762451093518513389544122699552807673371653826100440374946167665669762516395089414762554796856179444497372536356152016896,
   455344885600473952299864545663726303519528854693648499082996105844382480797982461656617349548515024461530724288188341336878395297517345390744317196158353920937447817675724665883019131601249370112,
   65672203423130306900485640128793818002389872498385106906595194295994203769412788484446716503068642289865897238653073710918370611170961046796454599081784589898609085743103008016744244045760430080,
   4556775420469687653547190144825844232188374004300886715683211119290991639684729057168939555314776857796970198411216217468755847604679960968434005761053264726970931816142419204201327028718272512,
   0]
  [0,
   10821897494398960297019180787979666279772615951904459530491211682200235074132411243521741939102173278006225072684001090649998716635066060036172354615360391206047836335000687506262043325378854912,
   155965082343947909134391660807888986300486754413855777714061690975799947301530836532960215769604433444170204360529048701200062443168612589477031924278409939045858541552691258551551075559753646080,
   1081399722802057728371004358027501782214432887757155586357866044583250748152980367953014493081591627389959898218853734223626756321057169547987631499752785599627873180987513009525944932506913472512,
   4787947412302280834441073101752568948740160130417149487026154326719871168707992374044260646994190341580886695485222756222050307882995683668573147613285052843787198460294635064810385793207916036096,
   15153659590646286403759081182037917724021453618534484868485319913961003602536345390563875818067771098799901989455412297829547381414055447268835053583026146683211395468416146190462285256145068097536,
   36368539883227776015162786485499648712764362476654731273044082910149699782127980059451360475849632939380640038963755646457915097446174767966704200622879583179724021853193169036121331874508316868608,
   68516227288229544185442709701444882815443067257825162536216218565600085263137021668988020506603542022136410607886947334143177566104873055733432022877497353731302929696444499243825984784605789552640,
   103474184692524618565915113713191315908615637106574635854620912858105817459665854528696333669673439021775695638191456587245152331670094279726684153431816281864085265256779651032005203124114668126208,
   126802989665493354083720411859168828589390486985571673206794185094617932105071143501189132316383374646000795128306773660438092135246212758752073564781801393500784318795255238522436830867140542115840,
   126802989665493354083720411859168828589390486985571673206794185094617932105071143501189132316383374646000795128306773660438092135246212758752073564781801393500784318795255238522436830867140542115840,
   103474184692524618565915113713191315908615637106574635854620912858105817459665854528696333669673439021775695638191456587245152331670094279726684153431816281864085265256779651032005203124114668126208,
   68516227288229544185442709701444882815443067257825162536216218565600085263137021668988020506603542022136410607886947334143177566104873055733432022877497353731302929696444499243825984784605789552640,
   36368539883227776015162786485499648712764362476654731273044082910149699782127980059451360475849632939380640038963755646457915097446174767966704200622879583179724021853193169036121331874508316868608,
   15153659590646286403759081182037917724021453618534484868485319913961003602536345390563875818067771098799901989455412297829547381414055447268835053583026146683211395468416146190462285256145068097536,
   4787947412302280834441073101752568948740160130417149487026154326719871168707992374044260646994190341580886695485222756222050307882995683668573147613285052843787198460294635064810385793207916036096,
   1081399722802057728371004358027501782214432887757155586357866044583250748152980367953014493081591627389959898218853734223626756321057169547987631499752785599627873180987513009525944932506913472512,
   155965082343947909134391660807888986300486754413855777714061690975799947301530836532960215769604433444170204360529048701200062443168612589477031924278409939045858541552691258551551075559753646080,
   10821897494398960297019180787979666279772615951904459530491211682200235074132411243521741939102173278006225072684001090649998716635066060036172354615360391206047836335000687506262043325378854912,
   0]
  [0,
   0,
   6429351139360375853489612958948262796415469280860882635861778708504388230468952172575228809022516061017398290241365170965090039163471214115196191334957512016876008452817018545036428111064858624,
   93699698049606331647398115279902239899691931610765466763332091660392568938211333874660601386043654589420779502142547857612756899500355834820005736003966914585081522566974584835356324768344178688,
   656749998569592088359687644470020552246335185399496471314395681578083691457913148508695104878027759524624362649305897052621150183732448708702356600287134495852290894360965547402246486398492213248,
   2938661861585016221450346056677617901920186501270462773259444629784248235991448516596956258867910827492559475763675131105186889220380807630823105525758210781607330160222958603364044266221850329088,
   9397472910759726806678927866685712504915459479111927695967694573449984371254819979509371609952405829144852193080788659394604965818726124460654959150305894460233214071038944275702884511635168296960,
   22784537446593491615859245578966130065544407100592182237501330457490169064735615784926229935305381906171723826867266275613699376944764867481481913321375976356108389508082802021613072325282277359616,
   43358532734415229280314768826027994056695412354272550494578016660406052235386477930494798744143563507106322117471642824197015012294178419080629264826832320137560215411451039135897966508503777411072,
   66136767325687312478778106344777950487974397825852296821177620705386277950437874547374591825941858533994076626726212645429828483320931911481907368644045761190112444507325205588468668496924144369664,
   81855783776484100820534627100866771593336440909719870665289544278472443334459184305976796421983151615770023711122108845449094543432201028444364635614219234999934124753751922875685453118704293460480,
   82670959157109140598472632930972438109967997282315371026472025881732847438047343184218239782427323167492595783407765806787285604151164889352384210805057201487640555634156506985585835621155180462080,
   68134837154081074583351779583758276374807076556714007920051169037780939227035893890777540883654171225452791898884010152309595019319423229983845987585022217359023195646565918642125375941934507360256,
   45569074893186983231718491157932260131088814201184364475002660914980338129471231569852459870610763812343447653734532551227398753889529734962963826642751952712216779016165604043226144650564554719232,
   24433429567975289697365212453382852512780194645691012009516005890969959365262531946724366185876255155776615702010050514425972911128687923597702893790795325596606356584701255116827499730251437572096,
   10285316515547556775076211198371662656720652754446619706408056204244868825970069808089346906037687896223958165172862958868154112271332826707880869340153737735625655560780355111774154931776476151808,
   3283749992847960441798438222350102761231675926997482356571978407890418457289565742543475524390138797623121813246529485263105750918662243543511783001435672479261454471804827737011232431992461066240,
   749597584396850653179184922239217919197535452886123734106656733283140551505690670997284811088349236715366236017140382860902055196002846678560045888031735316680652180535796678682850598146753429504,
   109298969369126389509323420302120467539062977774635004809650238044574599917972186933778889753382773037295770934103207906406530665779010639958335252694277704286892143697889315265619277888102596608,
   7669974066811597758265624418194306267579184322649422621443373803385889628610127083862393461532304125695728902087604329142597311934622951446400931980906469546830068249731410012896706296656429056]

theorem leafInCheck18 : Matches (paths leafIn 18) leafInCoefficients18 :=
  certify leafInCheck12 6 (by intro a b; cases a <;> cases b <;> rfl)

def leafInCoefficients24 : Polys := table
  [151260382421729213146353888285895482126641602973230069965491544102776297639332895428340077501378956561370947860130662012135740288976776215408308232651339593590318101694659455825894696715335405927299311760664956562377669789809021646968320503027247892519714816,
   2916260261457770625052696362847277742037262076091629202815487435061490431959056876784131487717898008786904168232856732286036211316909375086119153879530672504778342309322240689392182102797357280526850642894131790176763082605954645143491874702921320101704630272,
   27341285335230907265848420260749532805395598303985919562168060510009391437939577265099790805667124797753706913765520768091502207476852909172572541310058439232245248706956079211308996048380208835886315413488536888751556989057046064145646193194892216434104991744,
   165796404564628992913870678105164578218626342625876940695131100529091886800031430170460711251584903093541058023239721612439878755694155079077776057544425689941283326653052898572893423692303094436777564578534859753620536055430616625596160351860660283698141200384,
   729653471280516341641041486742618454146396348619764772450747726442529403040135560891210840032994003005075940115613934588893701815423060102128104879429970630553765949540329103308630936527261944048373748837976967958652723647978841217430201588172903635713680998400,
   2478913517259467551348888157372056012892444766673423917731459021101633064600864479172347714972746568378477411618790613048979345748044125406813163816543451969997061008445009457362703112920429704348048730111582309139428350793924438233680530411883477199425521057792,
   6751935506717927364556255913135261065768153216659133878711655436390242599881606508028607950954010034539822755796179910919524075131874880023809191089717031848799605755983624625244430215395116116215688761427381743945828725167572702138167997346189309938913243037696,
   15115457462488494361126438605114725742158818038831384291729447491223162229344864881000833460376389865743266682406510327754152139244056762993873457097454185039553045790107970168535067571487600850625902164476832519296902972165068373924178935492120686100136268398592,
   28288990537027301730103488947306529458502076176899968382887157185853288316280647728495339067814088498969887148482296488233072106299086825562827199282894805935529072095506958815781635162352344721996645724146451770910778200114169957305491750177985322380318748966912,
   44781482655306441732289703138573648220160234920953001853446268114692225164763849320745017717830940693276184527096793276344890854308136206833160687362608689410646280977491642441536328250625910467012142890828022617960254508535682099841768777823043427901695999344640,
   60433903102586098323188258068613756824516312619483645635528139657981129474034453026120909371112287318939725739906422617413276173842205479153037173812614318721656028380557574906829443573379505537183779738409426369452257482797370194022670545926665452984170671243264,
   69867651951407619085301468254929477089077224475822907801059881787617342037990822561795082863434402398213378513510795563103828749297787019943142219557299117313577976901062524846036348640835456599751827602039221434914631678154156691490020180766061283252418091155456,
   69357454307122155264876751136043202244490171554669652810640962738347471487239970980858523631964226038646038610091051389830038196484385025112754326480525751025813548270473756442286738724867221934945061426308775497688159003920166326988399283128290163319965267464192,
   59118782420421831533716626984940326767680728402619383523973746127983904801376849859980454730598340490795935665278365476472470480175050555336504955010022330034565980454745213331261525773014617122866931047879341214158534496899671046645401691417436470444353769439232,
   43167073644704355945134470049009826303225937585345461168234385469986521052881752161514935265080205227814089814218873298152340124173003913680740838437581656229754305986112553504878173980985361097988414098863875978180183916283835852873336104233332466417264765173760,
   26868889593183865039373821883144188932096140952571801112067760868815335098858309592447010630698564415965710716258075965806934512584881724099896412417565213646387768586494985464921796950375546280207285734496813570776152705121409259905061266693826056741017599606784,
   14144495268513650865051744473653264729251038088449984191443578592926644158140323864247669533907044249484943574241148244116536053149543412781413599641447402967764536047753479407890817581176172360998322862073225885455389100057084978652745875088992661190159374483456,
   6224011896318791795757945307988416482065395663048217061300360731680125623847885539235637307213807591776639222167386605545827351453435137703359658804834076192757136501809164187043851352965482703198900891255166331475195341479734036321720738143814400158879639928832,
   2250645168905975788185418637711753688589384405553044626237218478796747533293868836009535983651336678179940918598726636973174691710624960007936397029905677282933201918661208208414810071798372038738562920475793914648609575055857567379389332448729769979637747679232,
   652345662436701987197075830887383161287485464914058925718805005553061332789701178729565188150722781152230897794418582381310354144222138264950832583300908413157121318011844594042816608663270974828433876345153239247217987051032746903600139582074599263006716067840,
   145930694256103268328208297348523690829279269723952954490149545288505880608027112178242168006598800601015188023122786917778740363084612020425620975885994126110753189908065820661726187305452388809674749767595393591730544729595768243486040317634580727142736199680,
   23685200652089856130552954015023511174089477517982420099304442932727412400004490024351530178797843299077294003319960230348554107956307868439682293934917955705897618093293271224699060527471870633825366368362122821945790865061516660799451478837237183385448742912,
   2485571394111900660531674569159048436854145300362356323833460046364490130721779751372708255060647708886700628524138251644682018861532082652052049210005312657476840791541461746482636004398200803262392310317139717159232453550640551285967835744990201494009544704,
   126793924411207418480552015775968597479880959830070834905021192828760453563437255512353542944256435164648007314472031838523313535517798916787789299110029239338188796057488725625747047947711186109863071430179643051163612287215419354064864117518318265291505664,
   0,
   0]
  [0,
   89864657521157116760462290297368183347276830676038358242293524859203770381555309307598959815627184939737565034870604822883268878899454164266353056998721236290439866524294521709174544581144241616993147758711094469480387156847601884883159099241134338743468032,
   1747102547787627537578112713898204502227434818944352741660011911049823098948357805539090607652170253819401364158494741142768841527084333725037167669718176776338727680496207799797122164767724927750237578599099392738352295877283143430721063681333204379079016448,
   16514024229466758005036270773355763749470291266215665604876773485623472369036811203761627333081589275903411329939833547448845601419039685640595331568482365753490896315909911860948403318130485585901802050149062284471738610428166741531477233928787377079114006528,
   100943102518542109295649147020496327410224512829036527711695767344176511380595313027281574547755868620069898247373552625445899089937208751394537205604093244827930904368617008395120718878216929641042578017419807156734710061109288227070204740732997010804569014272,
   447736139827841554089739017712573151627732334830333713337354531399134588822871410161097108605154240643929776775115070142022274642690932786630788574835249995912124879020884928644806401019064227901942306190687384543419149219914285203983297795575819749618417139712,
   1532910539659469073271398749407315241430891531481832714364857593614235246538648691654145881443465248594615953390912975264434298848278453658826254924319949162160747539638374814007756508885512259226020567165403650245369940751801110359331292743474999319642469564416,
   4207152850398566291710870304883261899125054069169798323155989031646538846624836633334371266957276044873689460431861508769787690862715041623650525957288909238765826878978325786557340737437512828786821000513912059340657818855917739073969041973120636246315650514944,
   9489611468307412664435119399103402649573404575474162132457839815948195293952147667868190665964441030008826626415974994936942242511288435249019821239336391764673434784905165381718422200291130444761962022064201679349896894403978155947362540800735687266795167678464,
   17892936931089059426008017100894505721020676415289851364630632372904330373295439872604328917255535625727697909400805618919328193364108613913085415766487197558541959353171987806963779186994805064507997239033344170923734685464833542959493933347171215781543884619776,
   28534910824527125211275350655708401379540634611975354238730464673776937644019543643957795975107918607404126455783717641712116129948538787316333717652365302297574163413430963952378949066450020731815248208723901637256310367542596995525108084544109667606478494629888,
   38793232870696066504162673888902425048692355658481929355297620275907802778901374766847604078823966968321874050134892075898346590068842616896474480912744404689403792526786802832444048056503757943423064836020077981473750574596546336973892490276230983421222894698496,
   45179197679699990673278193854555684596952612025749683812586208580421955829301906820131705642027632669458628911752884348831633209255529239826046763592600245576084285382047536998595333296920353251036751227344814928754296030655642060011742181111238004796443559788544,
   45179197679699990673278193854555684596952612025749683812586208580421955829301906820131705642027632669458628911752884348831633209255529239826046763592600245576084285382047536998595333296920353251036751227344814928754296030655642060011742181111238004796443559788544,
   38793232870696066504162673888902425048692355658481929355297620275907802778901374766847604078823966968321874050134892075898346590068842616896474480912744404689403792526786802832444048056503757943423064836020077981473750574596546336973892490276230983421222894698496,
   28534910824527125211275350655708401379540634611975354238730464673776937644019543643957795975107918607404126455783717641712116129948538787316333717652365302297574163413430963952378949066450020731815248208723901637256310367542596995525108084544109667606478494629888,
   17892936931089059426008017100894505721020676415289851364630632372904330373295439872604328917255535625727697909400805618919328193364108613913085415766487197558541959353171987806963779186994805064507997239033344170923734685464833542959493933347171215781543884619776,
   9489611468307412664435119399103402649573404575474162132457839815948195293952147667868190665964441030008826626415974994936942242511288435249019821239336391764673434784905165381718422200291130444761962022064201679349896894403978155947362540800735687266795167678464,
   4207152850398566291710870304883261899125054069169798323155989031646538846624836633334371266957276044873689460431861508769787690862715041623650525957288909238765826878978325786557340737437512828786821000513912059340657818855917739073969041973120636246315650514944,
   1532910539659469073271398749407315241430891531481832714364857593614235246538648691654145881443465248594615953390912975264434298848278453658826254924319949162160747539638374814007756508885512259226020567165403650245369940751801110359331292743474999319642469564416,
   447736139827841554089739017712573151627732334830333713337354531399134588822871410161097108605154240643929776775115070142022274642690932786630788574835249995912124879020884928644806401019064227901942306190687384543419149219914285203983297795575819749618417139712,
   100943102518542109295649147020496327410224512829036527711695767344176511380595313027281574547755868620069898247373552625445899089937208751394537205604093244827930904368617008395120718878216929641042578017419807156734710061109288227070204740732997010804569014272,
   16514024229466758005036270773355763749470291266215665604876773485623472369036811203761627333081589275903411329939833547448845601419039685640595331568482365753490896315909911860948403318130485585901802050149062284471738610428166741531477233928787377079114006528,
   1747102547787627537578112713898204502227434818944352741660011911049823098948357805539090607652170253819401364158494741142768841527084333725037167669718176776338727680496207799797122164767724927750237578599099392738352295877283143430721063681333204379079016448,
   89864657521157116760462290297368183347276830676038358242293524859203770381555309307598959815627184939737565034870604822883268878899454164266353056998721236290439866524294521709174544581144241616993147758711094469480387156847601884883159099241134338743468032,
   0]
  [0,
   213419802892763637200552245646049475422600436525971121990773589394011404128288292695030377008172035496965115355729702397182462266401025519475475569066202180756295011932628345215949320869219674835710166496696584192154622625209282842515464396106486408839954432,
   4149198268457158032531825169007720158808295888140468911117473322484379068565506047897943926695047715975115674443462243701271769981405808082445140459597869941641272797983452122660948341587873277037092899793026598957209519087390995117631813072513955596282626048,
   39219197994376746427980640776456396274533255910689294394261401907913808047584430298797628617385522391590983039967738847853601451414708434458984348199604899035394859108329944532082044062993674394351033046138862255772864679272769449037648288295093597775622832128,
   239730029993374129465109644392525147627163700366531775534326669992196797417067147143123107011077364330397386368435032668816634962369818834620185198105286694856893720094254102688286615747707086772246701512184436535320425841383328668862642462768312566348536348672,
   1063329693183639105134189864475458175439323349720345282544377114376839235818096295450759523863757617397418175198998050282655061739421243289012189477987418579064499315852666911867154230142474999212701912980338339155525362351659412992658909605518473256240899162112,
   3640513125522578936746937508008775985272222646777880432540586541887861558963723385445012655055659524278189309206924720456664001418809061736776128699479354480857774511307542765850324351212606872107843957193502986303012056112046293284536571340440043535917819887616,
   9991577966681703965532343632522695995521454965511908018886665738959869412415508613251845147643081578390207526466635019258071727904643901388109500298028696151386047940291133295244415842813852139328215953835786560648361198996565053385591011751221594041885858463744,
   22536902325792110898729198824268495702437153294709199148693806386048243906469220972939173933578820603549428048192865149637391190033454469852788721664630674282681092039913365095101856479682378813019880188406466036568794767105016958301314324029380038577034325131264,
   42493981264065108562209764807293039141438153605881847896281761110797202998300833824425113409858187679807876194171191566840207008487119203761500869368338362410181717778557757227609060659240485357579048861469032856057645102755649332912083837094195377877911628414976,
   67767632033754748106614052056029572117378229857780119739975340135660542666713300517982912429528300302493138383101435950411675798963590679153427479914281436931119857475218501437668453026755083438496824476000908929602134033967353556609502744441480202358481630527488,
   92130147059068527729275513324116520115690896123775225205432741086770520629387117886734556814898133479916897894505211515663317681672621548745228271208672864159411726521889259931735929115059468009007219900255620758190596924451880031286036173522767973819928539037696,
   107296191068048061417749566208129497572770330712104631459339928909779865566534750101024360007864770890505661657955893420605971725028108302060918466401489983303292531070767566021739913324815245129071716297003838444662958650868031863339750998939063500682774246457344,
   107296191068048061417749566208129497572770330712104631459339928909779865566534750101024360007864770890505661657955893420605971725028108302060918466401489983303292531070767566021739913324815245129071716297003838444662958650868031863339750998939063500682774246457344,
   92130147059068527729275513324116520115690896123775225205432741086770520629387117886734556814898133479916897894505211515663317681672621548745228271208672864159411726521889259931735929115059468009007219900255620758190596924451880031286036173522767973819928539037696,
   67767632033754748106614052056029572117378229857780119739975340135660542666713300517982912429528300302493138383101435950411675798963590679153427479914281436931119857475218501437668453026755083438496824476000908929602134033967353556609502744441480202358481630527488,
   42493981264065108562209764807293039141438153605881847896281761110797202998300833824425113409858187679807876194171191566840207008487119203761500869368338362410181717778557757227609060659240485357579048861469032856057645102755649332912083837094195377877911628414976,
   22536902325792110898729198824268495702437153294709199148693806386048243906469220972939173933578820603549428048192865149637391190033454469852788721664630674282681092039913365095101856479682378813019880188406466036568794767105016958301314324029380038577034325131264,
   9991577966681703965532343632522695995521454965511908018886665738959869412415508613251845147643081578390207526466635019258071727904643901388109500298028696151386047940291133295244415842813852139328215953835786560648361198996565053385591011751221594041885858463744,
   3640513125522578936746937508008775985272222646777880432540586541887861558963723385445012655055659524278189309206924720456664001418809061736776128699479354480857774511307542765850324351212606872107843957193502986303012056112046293284536571340440043535917819887616,
   1063329693183639105134189864475458175439323349720345282544377114376839235818096295450759523863757617397418175198998050282655061739421243289012189477987418579064499315852666911867154230142474999212701912980338339155525362351659412992658909605518473256240899162112,
   239730029993374129465109644392525147627163700366531775534326669992196797417067147143123107011077364330397386368435032668816634962369818834620185198105286694856893720094254102688286615747707086772246701512184436535320425841383328668862642462768312566348536348672,
   39219197994376746427980640776456396274533255910689294394261401907913808047584430298797628617385522391590983039967738847853601451414708434458984348199604899035394859108329944532082044062993674394351033046138862255772864679272769449037648288295093597775622832128,
   4149198268457158032531825169007720158808295888140468911117473322484379068565506047897943926695047715975115674443462243701271769981405808082445140459597869941641272797983452122660948341587873277037092899793026598957209519087390995117631813072513955596282626048,
   213419802892763637200552245646049475422600436525971121990773589394011404128288292695030377008172035496965115355729702397182462266401025519475475569066202180756295011932628345215949320869219674835710166496696584192154622625209282842515464396106486408839954432,
   0]
  [0,
   0,
   126793924411207418480552015775968597479880959830070834905021192828760453563437255512353542944256435164648007314472031838523313535517798916787789299110029239338188796057488725625747047947711186109863071430179643051163612287215419354064864117518318265291505664,
   2485571394111900660531674569159048436854145300362356323833460046364490130721779751372708255060647708886700628524138251644682018861532082652052049210005312657476840791541461746482636004398200803262392310317139717159232453550640551285967835744990201494009544704,
   23685200652089856130552954015023511174089477517982420099304442932727412400004490024351530178797843299077294003319960230348554107956307868439682293934917955705897618093293271224699060527471870633825366368362122821945790865061516660799451478837237183385448742912,
   145930694256103268328208297348523690829279269723952954490149545288505880608027112178242168006598800601015188023122786917778740363084612020425620975885994126110753189908065820661726187305452388809674749767595393591730544729595768243486040317634580727142736199680,
   652345662436701987197075830887383161287485464914058925718805005553061332789701178729565188150722781152230897794418582381310354144222138264950832583300908413157121318011844594042816608663270974828433876345153239247217987051032746903600139582074599263006716067840,
   2250645168905975788185418637711753688589384405553044626237218478796747533293868836009535983651336678179940918598726636973174691710624960007936397029905677282933201918661208208414810071798372038738562920475793914648609575055857567379389332448729769979637747679232,
   6224011896318791795757945307988416482065395663048217061300360731680125623847885539235637307213807591776639222167386605545827351453435137703359658804834076192757136501809164187043851352965482703198900891255166331475195341479734036321720738143814400158879639928832,
   14144495268513650865051744473653264729251038088449984191443578592926644158140323864247669533907044249484943574241148244116536053149543412781413599641447402967764536047753479407890817581176172360998322862073225885455389100057084978652745875088992661190159374483456,
   26868889593183865039373821883144188932096140952571801112067760868815335098858309592447010630698564415965710716258075965806934512584881724099896412417565213646387768586494985464921796950375546280207285734496813570776152705121409259905061266693826056741017599606784,
   43167073644704355945134470049009826303225937585345461168234385469986521052881752161514935265080205227814089814218873298152340124173003913680740838437581656229754305986112553504878173980985361097988414098863875978180183916283835852873336104233332466417264765173760,
   59118782420421831533716626984940326767680728402619383523973746127983904801376849859980454730598340490795935665278365476472470480175050555336504955010022330034565980454745213331261525773014617122866931047879341214158534496899671046645401691417436470444353769439232,
   69357454307122155264876751136043202244490171554669652810640962738347471487239970980858523631964226038646038610091051389830038196484385025112754326480525751025813548270473756442286738724867221934945061426308775497688159003920166326988399283128290163319965267464192,
   69867651951407619085301468254929477089077224475822907801059881787617342037990822561795082863434402398213378513510795563103828749297787019943142219557299117313577976901062524846036348640835456599751827602039221434914631678154156691490020180766061283252418091155456,
   60433903102586098323188258068613756824516312619483645635528139657981129474034453026120909371112287318939725739906422617413276173842205479153037173812614318721656028380557574906829443573379505537183779738409426369452257482797370194022670545926665452984170671243264,
   44781482655306441732289703138573648220160234920953001853446268114692225164763849320745017717830940693276184527096793276344890854308136206833160687362608689410646280977491642441536328250625910467012142890828022617960254508535682099841768777823043427901695999344640,
   28288990537027301730103488947306529458502076176899968382887157185853288316280647728495339067814088498969887148482296488233072106299086825562827199282894805935529072095506958815781635162352344721996645724146451770910778200114169957305491750177985322380318748966912,
   15115457462488494361126438605114725742158818038831384291729447491223162229344864881000833460376389865743266682406510327754152139244056762993873457097454185039553045790107970168535067571487600850625902164476832519296902972165068373924178935492120686100136268398592,
   6751935506717927364556255913135261065768153216659133878711655436390242599881606508028607950954010034539822755796179910919524075131874880023809191089717031848799605755983624625244430215395116116215688761427381743945828725167572702138167997346189309938913243037696,
   2478913517259467551348888157372056012892444766673423917731459021101633064600864479172347714972746568378477411618790613048979345748044125406813163816543451969997061008445009457362703112920429704348048730111582309139428350793924438233680530411883477199425521057792,
   729653471280516341641041486742618454146396348619764772450747726442529403040135560891210840032994003005075940115613934588893701815423060102128104879429970630553765949540329103308630936527261944048373748837976967958652723647978841217430201588172903635713680998400,
   165796404564628992913870678105164578218626342625876940695131100529091886800031430170460711251584903093541058023239721612439878755694155079077776057544425689941283326653052898572893423692303094436777564578534859753620536055430616625596160351860660283698141200384,
   27341285335230907265848420260749532805395598303985919562168060510009391437939577265099790805667124797753706913765520768091502207476852909172572541310058439232245248706956079211308996048380208835886315413488536888751556989057046064145646193194892216434104991744,
   2916260261457770625052696362847277742037262076091629202815487435061490431959056876784131487717898008786904168232856732286036211316909375086119153879530672504778342309322240689392182102797357280526850642894131790176763082605954645143491874702921320101704630272,
   151260382421729213146353888285895482126641602973230069965491544102776297639332895428340077501378956561370947860130662012135740288976776215408308232651339593590318101694659455825894696715335405927299311760664956562377669789809021646968320503027247892519714816]

theorem leafInCheck24 : Matches (paths leafIn 24) leafInCoefficients24 :=
  certify leafInCheck18 6 (by intro a b; cases a <;> cases b <;> rfl)

end Petals.Braid.Numeric
namespace Petals.Braid.Numeric

def leafMidCoefficients6 : Polys := table
  [9966027626913828668016988121965313258883880879605172970182243449,
   57136894643897733937276895340531970084804826788290218685615970020,
   130935257439336828813804351972332806765784812406056723751969958624,
   149917303942502129525863027854179262059627699191730356873526170944,
   85763405628178937965992316796208123993332874910612012092642892800,
   19610896328705068193889340213574207070438839675052902508349440000,
   0,
   0]
  [0,
   7265442525209166808396831636769806557114644208451556665141181019,
   41638911144576986519905960211832065164455555692765866648484503176,
   95385407961365978167441874421571574817881090673564317106654920592,
   109174106255412738291380729637280468138888578120626868445329191040,
   62432751532307305284731245839125884052171099408949044892400128000,
   14270874616338714037381979000489254382921931674618481803980800000,
   0]
  [0,
   15674967314417126068734620163062437537738009163342347369223161884,
   89834661678831853108837535338315531110778599740701158335414975136,
   205791064601906015714368981793547944356601102408084120193771054912,
   235539754281523254551232581008661763155247172525458168196496509440,
   134696728550594193673855570673945665716800190914858365799467008000,
   30788970167073802031239859302092042941324326605293905183948800000,
   0]
  [0,
   0,
   11427378928779546787455379068106394016960965357658043737123194004,
   65467628719668414406902175986166403382892406203028361875984979312,
   149917303942502129525863027854179262059627699191730356873526170944,
   171526811256357875931984633592416247986665749821224024185285785600,
   98054481643525340969446701067871035352194198375264512541747200000,
   22405173402368224566434400224757833672156765331885638946816000000]

theorem leafMidCheck6 : Matches (paths leafMid 6) leafMidCoefficients6 :=
  certify (start leafMid) 6 (by intro a b; cases a <;> cases b <;> rfl)

def leafMidCoefficients12 : Polys := table
  [99321706660409679378611255356130041393296749655901768007271429171727187293721958507858069488036372267627421860621959734703415601,
   1252741315181729078342470546333064885769993169107622493603872724580991763293920635667251930832532760852246037945863573025035877756,
   7179810657901206584929336383794082927376441704697012070425972325829259232964625856673666909400732144651863242150200527468709195920,
   24681571804134382520745471023884995555837605065567773564977836719541972280985826733798519507287200260922120940488413519304960459264,
   56545533782644511894088751491890444249561269616389177852467443942816960041411117973846154793837104001324167314466584735913322145280,
   90652281515385131285494671600662035272735515155520711941271249172539841998652663763939952542722187087337166626963553845422308688896,
   103773868961810859141600147239792193960513403601721603607861347646568422394343606466866800620714425221929217239768343767660068458496,
   84825437971301947967494173811203020977156049501829573714753572481483753784005742615504888076420876896562069060922937319255433216000,
   48519814026205744785365053911128635569816149527077136151955838877920476007040212116457287929848477409858956935922703317411430400000,
   18495998499985382940556964850269841802303202253562887144965510609376501519166275722573971273242102185688553436959391814254592000000,
   4229067503568299568027024201643414841536817907044415734422619445415484981156836314710697761992504848371038400014858479206400000000,
   439385532820503456798353019135089186592435335188462805827055865524864446322243688782276382175330738471843162688103383040000000000,
   0,
   0]
  [0,
   72407600927989127506290948412576004298223526044338645925043859926707967810331592082222933544675261537294706323650123330835894531,
   913124327746468922202215729766722599935512929717729189935383056914384646738569513402655095153442536698807382851175383109962154480,
   5232509187106048549953575574019428316292458951191352694256460424248716204148240336501525773130434858232747667792822019426606378816,
   17984496801360009919244585755519621053526356155505755876354670234131752258348306984519794164455212723639463811756804652360651787776,
   41195733114876290888642229005697435955791748173020402196371381655635244348784483454729503659586127939667984818731117059599730120960,
   66033011663171484132612577782484256833144670531603259890713298457744999192884711615208821283960392655258240946924688353566895681536,
   75578594103197601105249329088314609954845138263725706183330743634243752797133234357780407475301564141120087069193981933049679544320,
   61768257119453654096419546892904338192069617167255430708329360498885841225197679934229354280526049708478506356795187824188538880000,
   35325377359965347041009048374245722119535547806601666241082614684297857398989930272572402220721268734420217380377838136275763200000,
   13463994513766201042583815706171391655240730099824409759675215426844666071426409324459254689037160963605157193318246415073280000000,
   3078004479794119067185441888411293641896332847606790023346147797045264154911138899418347674639786726133486507316960296960000000000,
   319741420382523996991475760242125875033830069383049990620583510973491630594004305842822196025273550653131215468285132800000000000,
   0]
  [0,
   156217157306452340990677627176016328616399935246330742859982080018047007068711195845819446968429309877714797258454380952425497916,
   1970037467334165601436769057169279713236143937565227769772568912871121663636220986989210689751764286154650533700531126975214745280,
   11288976575850534040060756420448661472570663684860755523809138770977683537188114858232289782815842234987633592835554765527817810176,
   38800995059752623723429238097288911262670603002359004932745166981750183363152583137852591594018228240486346867783753595010486900736,
   88878518800277295555838164130554917346767289394714927596455126088841079823630019707634925340506673825916010340752581310000928322560,
   142464178321049908027047084790236976637318468892956151914599692457123384969761417573981279063998527051287095083692395943275425284096,
   163058476909927096402080746132040628290387747205418642767176048375381874049489538609147341890887914489796118835375801109931561451520,
   133263102427208968107872569106904294056412041189445378800047896536385586436551159566592474503115962404757133222522834421580103680000,
   76213408001733004902746059312271475325859839380539175162147953341728410968662293867874833119486225944404178496557208903562035200000,
   29048151326295269038508628093615634691107993437270043933438369334048706500821589025686327580011737391620372532496591570862080000000,
   6640699371992250649948893346464945945441649746340018809601903644521166818525245457781712649523519513498780453365675458560000000000,
   689832215473630700632081302521017234448756440410165659848765123622194662645327834063982283461430852236308977980067020800000000000,
   0]
  [0,
   0,
   113885574107429916212951867848460444160908469918874772145806611325544705753992785060659266439321160077476912540533052093185079796,
   1435962131580241316985867276758816585475288340939402414085194465165851846592925171334733381880146428930372648430040105493741839184,
   8227190601378127506915157007961665185279201688522591188325945573180657426995275577932839835762400086974040313496137839768320153088,
   28272766891322255947044375745945222124780634808194588926233721971408480020705558986923077396918552000662083657233292367956661072640,
   64751629653846522346781908286187168051953939396800508529479463694671315713323331259957108959087276490955119019259681318158791920640,
   103773868961810859141600147239792193960513403601721603607861347646568422394343606466866800620714425221929217239768343767660068458496,
   118755613159822727154491843335684229368018469302561403200655001474077255297608039661706843306989227655186896685292112246957606502400,
   97039628052411489570730107822257271139632299054154272303911677755840952014080424232914575859696954819717913871845406634822860800000,
   55487995499956148821670894550809525406909606760688661434896531828129504557498827167721913819726306557065660310878175442763776000000,
   21145337517841497840135121008217074207684089535222078672113097227077424905784181573553488809962524241855192000074292396032000000000,
   4833240861025538024781883210485981052516788687073090864097614520773508909544680576605040203928638123190274789569137213440000000000,
   501991795190188524127813601118459875789745708249969519281002737022939756843706949237112778503776559616309353676537856000000000000]

theorem leafMidCheck12 : Matches (paths leafMid 12) leafMidCoefficients12 :=
  certify leafMidCheck6 6 (by intro a b; cases a <;> cases b <;> rfl)

def leafMidCoefficients18 : Polys := table
  [989842872529874088067698479301145958023143097128488602560237104956095562136388816854045899291753858829351292839857720464280274223912385113289972787071933215877489670442814594592980421206647849,
   19294775223647008568611466849170408021590108705114977173431301972796860334805561962860738674810876439762800065151276478170672373365026999768637631274329923456594460052297214228447551775175358868,
   176954559468911938880499877160724241504391590038742538159582621306433144874909719970278610161978703257438380697455676966084714239424303191972546001354377495260526756635311214188524397114143717760,
   1014077823507336019164255946847182699477902436285077378664722865898355189316893792924441866008453423733721589386814398302970613700126059140266833696322182585089086070148758490112675285848794889920,
   4067113632992612809663228761172752578773379025946099128599083369968948327965362795152970816827864467094647048581072680272142138474695722812534201070309674695989341412614457060934925324811794971904,
   12114739051022874099449109663526708593558615845044905466230338320348081861184693514403728594582013015598481475528905027503024441635531683341081481571671900490538107196622692205343969591379861695488,
   27752741154798432533609041371254048620590161507303717270595980706320571653165641333342210618446062485893404063767229564888340754104152159798931089755104639300166217224559679720040583496745555869696,
   49942440259130539140247043780617757356314080019806362376204514585959143349302837255187892454692281723838265875839374800956860541351420104525495259716185716171669309019068236091163206257551723233280,
   71475367024914162696503685455201966420736303278011273202981238434033459605032293833608477313118617658958596373015747200567185555441287999884715411793989218213590136500588925312673737793438181294080,
   81816407254228707372250644591048305275413613455852636048689796780066426661457944502836664545631807621896869823651865034932924757833382030900852773372085198294591397580725338048278911352212485832704,
   74906893858387802411306408753182739659759237889198604589012470554957985308589539084824310567592788144590511918679279296251625458036626845254247476731586750282812033334124261501972525941188565401600,
   54541355705288212445184162439229361040551182253498898654460808952184579671924667209656221269450129909232884309817649556475416360961617027928286014992676853952332572090802711282032126532884889600000,
   31196229894300105762594668620839875781364586308266041034813916387784900964521591778086328978140082904471530225642590316335085625501000881509428703001553092465745740539568543228827136983826432000000,
   13722787752206056447166677907924800722161270513952902912468847494921103008077423815043698784337412759072617028867363965554986371297967020172322288369152420642163194756599437580825366888448000000000,
   4483274185338398224642468926136012091414180077869515908285222308182326082868030241504381365075239643507991090869946045295291659730154435519989835992272469015332443942118999088511382978560000000000,
   1025070478954871026473700858427497323424056341654824992569275855870606948831892578406234769709164561860350249499609483835212013041153244434213054151719919031365213888467933785598459904000000000000,
   146453455542622641048360334585566816697689184810827730350775063371400216609181655605163389861288568920040024874552753536180773413112166320197528366677095704417966960569032594423808000000000000000,
   9844509053335334637827892957225537783580353042249696824049617238492155655291461913103588639173026102470318757490152226440589901650641236843556136300387811357907813888072236400640000000000000000,
   0,
   0]
  [0,
   721616151246891022865662018136809732473633448690461424390614408125354892110168913383680351247354404302673451639460430790503765730264777163305371933552423400876386047663932370018928542329677419,
   14064796835896314673391746644874861319517526692788378623885370283066117997145270412169684448123926547240826209746249792263560606399503474862244359048731914784706163800794360212935812059079554264,
   128976099132361757702150144494056583244210567925180640649222581151318246974770295175827147258572085632955794183959346697485148971806398857147706330759108020682667539040053419320287643729121631920,
   739047741378328986362116308674437566922055670034334916605996116053276435097186480694530992162556217068708687157989459188243072024576316903717756737602267657092611511932132985437829781186182962816,
   2963747721397323458211806075674705498346806503516649187067272479153051590552606027621500011208248480738739067359696183933326199418392246801336474369520634703459267608401522963481407950219873614080,
   8827194576173687403589672220543408534836082342368622403691141481729917022256744954377703074771310825402678745156378676831934238691118783068434894265659640288876222227113810527668745815067237787648,
   20219398108595170438621660420769352029952696779767957853721079502894678228346274987774449606539626329977098832047109558562826231654602388551453207084076439418817802898074371739724646829345858101248,
   36381935079427375806541536493413831814227590482807610734285414953115377796219272914139684194225170212518949228218240891594128549126290388931707276289480676996254769612440259964888707904004217569280,
   52062632536430187104866538087166400186052966616146974292532171333785409996759204115457400805782854120305389230862272613304915021766202594606827579812657231530874886531318132687759369149967329591296,
   59588688646914298941117857048252237806044523175049842860775997656908817068101381439571035964117674561415564995869135954807130899713589328064084238569279537162690242494244697487226377536279630315520,
   54550521390717312557181775186731872364098963046480932826745895307458088076320530431442525168365149016206443536692757642419558710525632513585617998929512963461995170381375424147080296199975075840000,
   39715198933087798639469112304634620846929516569454940268434575364394944971178030946136899549696811961650035839121097441807728231090156928527998203061748603602137342467843928916898944241998233600000,
   22713634146771837375241644782647792353088324795774437990067770277008334596337557287207093187640861455296900619967729775878034871718409425974082499174941323009911499924883909433853831114915840000000,
   9990346863229601442274839905884919886511274253821008184381822958264002540693234315126986766335012288219323427488843508697826126399276705210588713122671416986183898182595278925100912476160000000000,
   3263527192315246072739104547672296737024897002493285996247740326164672911240600159169362619486375746201958042849351992478876766417297476312669484941382018857813199663652868912348712140800000000000,
   746104031681849100275762902929255002433046507812737532018181191125294794156669970914679588024879989613308601494928494389368274218329406330088957441194965004611200221363536451233382400000000000000,
   106585719185740942107696045702120713846509806643493264985752325445273829653833822952365803601960635423100025249701445486780093830379989431197050126487462366418379828558964721713152000000000000000,
   7163861967589963968911614921759936607486202747472397290343986445296862114056488144398786688605946994889610616678446548275731724831143216154998418830889639045756970062582697164800000000000000000,
   0]
  [0,
   1556864505514047495148221087590696371740345977970662124469645549097495617672248304576873769747493261192956211112759659413595815598591244164359429464296856863848084829213986235484458175754152284,
   30344363735813203490276067104374321235618096417578971070644967474404048407033404328828108520402885805797125764271092964687223371005590444069702726580483672680197623094308498114317050447277844704,
   278261940855776082645356741566700250287385904680660819204614958487324638616316718528065120480386373364756576457400279436006136137430612057733454654419184917377730930023979814088699485941078685120,
   1594472621551100564078482563598837319511957535004661537932634004261022201287928847627044546072985214804455894988329290727693748815025372555387486726250655726607131383886007618512910755226722034176,
   6394193953071540801827327719717050506741519365292428507279324945278755894062591996790079647196108379253616433548264462370843166014168977009813021489948404330260406933168709054410264286219166970880,
   19044399013470859443644564713281256835188229776351455841754596211382273622124061002025248508355191997679207285381767924839544254499895585070320052099671942258976860744005599737925617207568629833728,
   43622725438915000002046394444823873712044773959016118197490168677521645558821172323812881712150229677292063208270740882666886042641906209205953157509749562723614021745283821330864365368889964003328,
   78492898571082131584413463923974853216623527458442413298558466616841265530465170936777132290519612048190402405233126698048650183923694461487262188475898462739515905237038352517004897407297177518080,
   112323517869623285831290770117523000825835591534551372462097505039820833399952671753164096303406742534412361675329496270516275563178038436076252228632662257616140452256488663952026912483152337043456,
   128560750925831579177116904451392164523521048826886354363607113904260222841394932112377091425091179847623820180188101528765409152088253222578720376241604619942954401354240821977738891592381990174720,
   117691061049208296953168758626174577533870557269476169471171894215252092981825502726348570499163023854238733852420890648693091378435321091893472798332533206905175490530126274528519678322792202240000,
   85684312139514564182167849749519386246064558251716985720262003209939258912800220562127089583078451494240216580581684960912954713541723075533385883714583053166333610476642930507981811319675289600000,
   49003962471236709144849921300257638234772508601981995804947537540371663719817320877901276582953691527612129529210403435114172657476054378252310389292224035660826413308811383456798064498442240000000,
   21553864062300226130097846229951555472637213317098989425251619565844590008121039092839769286318532505080442684578421085381499261300834593139956486140742996859951727411719709528243841269760000000000,
   7040958880585218247925783848029258188615940543009690377069658325378934764055705436831219708578704276399698157421576611310318855314128827532287137740648198170044058564014468793891605708800000000000,
   1609696349422450284624427208003490391313392688712076241832577331439432291585635281223840424865218067862372364110229580887490610795910088251280950770072479022119862376108607203075686400000000000000,
   229955389313609993712051750986377745634617304318263121240054286065433195585868325578485068228157371642812463131088292207123927066204236616662205363374847672576569211046112968835072000000000000000,
   15455810406226536574627792005776874474024663816324869063159679871540496590716140624058522371996862734102994552955658415472936848425519310647835454461255297131327776142406765772800000000000000000,
   0]
  [0,
   0,
   1134986777861588739330086285245318118917065217947939833731253057223344725576797762521219922047698614103694121479486851657098374903825117633449272427901760203329085885429247895791032457363256404,
   22119319933613992360062484645090530188048948754842817269947827663304143109363714996284826270247337907179797587181959620760589279928037898996568250169297186907565844579413901773565549639267964720,
   202815564701467203832851189369436539895580487257015475732944573179671037863378758584888373201690684746744317877362879660594122740025211828053366739264436517017817214029751698022535057169758977984,
   1162032466569317945618065360335072165363822578841742608171166677133985236561532227186563090522246990598470585308877908649183468135627349375009771734374192770282668975032702017409978664231941420544,
   4659515019624182345941965255202580228291775325017271333165514738595416100455651351693741767146928082922492875203425010578086323705973724361954415989104577111745425844854881617439988304376869882880,
   13876370577399216266804520685627024310295080753651858635297990353160285826582820666671105309223031242946702031883614782444170377052076079899465544877552319650083108612279839860020291748372777934848,
   31781552892173979452884482405847663772199869103513139693948327463792182131374532798755931562076906551533441920988693055154365799041812793788951528910300001200153196648497968421649313072987460239360,
   57180293619931330157202948364161573136589042622409018562384990747226767684025835066886781850494894127166877098412597760453748444353030399907772329435191374570872109200471140250138990234750545035264,
   81816407254228707372250644591048305275413613455852636048689796780066426661457944502836664545631807621896869823651865034932924757833382030900852773372085198294591397580725338048278911352212485832704,
   93633617322984753014133010941478424574699047361498255736265588193697481635736923856030388209490985180738139898349099120314531822545783556567809345914483437853515041667655326877465657426485706752000,
   85707844679738619556717969547360424492294714969783983599866985496290053770167334186602633423421632714508818201142020731604225710082541043887306594988492199067951184714118546300336198837390540800000,
   62392459788600211525189337241679751562729172616532082069627832775569801929043183556172657956280165808943060451285180632670171251002001763018857406003106184931491481079137086457654273967652864000000,
   35679248155735746762633362560604481877619303336277547572419003486794867821001301919113616839277273173588804275055146310442964565374714252448037949759796293669624306367158537710145953909964800000000,
   15691459648684393786248641241476042319949630272543305678998278078638141290038105845265334777763338752277968818044811158533520809055540524319964425972953641553663553797416496809789840424960000000000,
   5125352394774355132368504292137486617120281708274124962846379279353034744159462892031173848545822809301751247498047419176060065205766222171065270758599595156826069442339668927992299520000000000000,
   1171627644340981128386882676684534533581513478486621842806200506971201732873453244841307118890308551360320198996422028289446187304897330561580226933416765635343735684552260755390464000000000000000,
   167356653906700688843074180272834142320866001718244846008843493054366646139954852522761006865941443741995418877332587849490028328060901026340454317106592793084432836097228018810880000000000000000,
   11247213217802289163291657949605505655074275340121966857361189724817962241271921033140038632709664713528057072098720231578935494786279545708509253024161808976808980316994666496000000000000000000]

theorem leafMidCheck18 : Matches (paths leafMid 18) leafMidCoefficients18 :=
  certify leafMidCheck12 6 (by intro a b; cases a <;> cases b <;> rfl)

def leafMidCoefficients21 : Polys := table
  [98816007653151204532237018280993856869311191539365704866438285920135752415544281551343245472152857200039272412575816462261591808037578401815140646925666168993943013653438461314265802909790699138652425905283054777775372588093,
   2266114455938788887805265079286455430527242038197943083761324842786677647445443948953283489197690056037537966958420044226410278392244984521745693030777602259343730551580419470218889469285974672518741058058759712229585570244560,
   24680353097999282982204207479610491443025578031544515425788066176178342941133322820859157787982675208962581325061811698091267660902994356809120054600611592745183672549296027853297258997162782711387336819620810504218040408769488,
   169734412500825789096752360019544652346171867292647837631040253333039261971681319328958853293167528673777856030902426376724954663687131072193781134360276495576773028675058902061020835530669435187349830098666467516035284530524928,
   826699083136109724659106457082166105617469070104384186615116434427379834368152079718182293297531430681265888089105526651830017503211130511114109654686801587172429509096415237316990581116882444042521360677947743845314852547671040,
   3031149696792174366730906592521426882179428050286872327511914641431155333690961293067913531277678481102874288167188702004147381824702101856766540566083657633684520041935353517820190721813585403804085410739078335403522813301735424,
   8681177922392379266044253388820180722927189728745961652867735070059645994489272020916929105405992244815430118773929363505451214381307385624786940187453791594097544744182399484121860481414155610626298845430580755880025455806935040,
   19886631121235328588989236681059044526128242356450133412792499251648895779702339328010368967733345453960492277179386906543139748880825503522039631978330941280773974652489798715773724935820427028817793708244545363042928398674231296,
   37007388646133531008082137791660027482780307746380833858434657472081897405018111827480560696291800845883546317763778265541438332540704254883152624047275564738099170079794515087511819954856170065439127811986728356460296273134288896,
   56496601120545292148971206021402965235066395391697842727691710481504637233445414611646828882062676129555913510105838653485074227683683894566995870832045339694075163278700480699403566767583091123171151338190109547809880868844994560,
   71142878155908396791248581446133654979153458145041346446674578419849604149694040015234363380350419749820508445832580169040451209733707767175253589832517650263705414543625813757808836519051281690487632738998218959103482451169640448,
   74024664827091245789005756324291174010017852909443255289833955180927695661896794254388748389382736578228443804483354764201597324836840127888791084041420018033555776500920574759527323861599085940820004324611545802645061135604121600,
   63532609821347291195288524411859117272716504917225216013255564834035052086250986757429767346390544618895491220990800150491730238270739531528795514974840824875710740612477366491027733150279394508696730266536021942321857439989760000,
   44732543674726109476650293119040127580411762855064235717302806631784230112560389829774503153632078138589670005758748157971302888744360704478323711103593349980890007499158239752266814387759278726398987568857127788460045972275200000,
   25585573072036159384810269818948880346055269630154276751554267147000792991431059168667579651604375960443682326738392958108405790166488171808309490725052385732924079582777919607954244620865243138745736538316324237819605155840000000,
   11705176928516841354555878304905161441407251610431446417048245266710594614565425040080105575063296334776162007106836525386207278887920347557262240637403778283213315574906889026466584233974935902515170232459817987061317632000000000,
   4182848628040879937662137096631064628388177655275450456429848470824802936658849076577183697354620031597390872122859073669632939725099349322441212404745365532843049158988932331026141203844474374749686014016500443119616000000000000,
   1125249102129324760927988670623178739809684942298987440004206355258522668753062626477708307128028112010072363153886522272112424140878328568499754840477650217334665227291725070406982545488311805755878688902700702105600000000000000,
   214379971001986902956416169500648993486931476990326989049363380681912224055454738316559086152741253969280624869334568771832636299989432955328275156323410475214567348055158220047490924182942178518655586282539843584000000000000000,
   25791032444099180981317226665396132527657183525973010595785962186935879334293008714118492680312897841261741301986445612064648265765602888118263271028893225954177562429759795922240043941160241452818734049447116800000000000000000,
   1473561334793599859147755309879949916411823914690491659778483733164412852210967239721121709875130522901575950751301841061834913245498754147826658394166014235225661450893406199684742156183804067837069691453440000000000000000000,
   0,
   0]
  [0,
   72038935777757194416557488822178021676617484683998903768291424544650186132623912599482960191991178984002642285675197966339688923411412196792672442967364617914218218494580866911205963475059613928599665398555801888658468724583,
   1651895301719740269081254718251553353015073146186388991053317035112351438240981936840606401897092798689469598449817246442287933582637562575358951982827830942432407672798403257266953384077415523577194567920880647255347905821052,
   17989236324188141034846076687963177602335128914682589719858643447738741280885303200952796582749469289075648209564231492256279932981746439800813091783237235911991825621683121203636931379575629794724317826180662982801816935309744,
   123706332690919107250124098999585374179239376236687402638574846379016667799752135179549266359473192283119994862993992990431959022278709308276111892163554819003320989050312349247856134574541364287635145061144189835543697473265920,
   602462682453433173954583714946252481519456631851845789307398961270543462892556490788434163072873239932973686831673170605661589565260176157039254049144465923059335569914580354881530093764189970090454134981785855128332994498933760,
   2208771234182070906134609046355617895340050663059807008210773191521374089405268229214822637055679864319350031541616918876526551931720890017061644749092963397092528027056250346694462068271902231822659279380384716532029464738561024,
   6325322330523053200954272406619682888684826575379437878310660571652266810034661270374446952707025020305643053158129257741577775790026787780910598253544264225849514721359240361959270376082760472944646820781006967261419580658356224,
   14488581538304160010814418184292149422438342513767880385648207393083230369974509481563412357625478716633092579310986063494479063730573285713008586186073318278772684883744698514236254743682073745960787629795723797781728996103815168,
   26959618083855785157514891593044310471423377430946237831153417802881342378678644820829693156264204488578198755049313243446360283169323377265479218142457321779192480695670310736490546580477721209250769706268912187367313777514577920,
   41153640228593561625097088576681174986605501146081609651389625060619380428939930339566335361354425481552205301754324811328009198242804772097321626855962053789886619672981940897960352931495479434111846786949138513487834861229834240,
   51817684941240708167301839338485939087961033753292821857513893304138909891977559613053656741728386563272835312918806131206060193587756225502312042790514654692499926314080124600804772007748562582559263838710491688967202169508855808,
   53911779134603862700243637339709004973154251659219428560829653520313871529418087791435919581238574386911463138111094429160545809710191088620093531807521406857940656171260099214108005995630079897311403762750907750686174851629056000,
   46266276685063423242075007712070671347795592188359620534530001287029250031064909489846068950126852646697300654547969264712066182563621542465690243103540087409858021212079244625397804778516545628368287536670135549489946243891200000,
   32572574938825471498368123272733444666823855080555670055903835962663465833348358538552439676827394572754030955174329887327185401942441719377242217752563488525572572444860987945362773348577015340931489503194864869442492301312000000,
   18628774763142247816119488979053144863284513568908198084630050408559877113218020871920302984436343692296110511293833314779195890633965068964571152043735373844360942664517728933453341189062801242307844664206188523039385190400000000,
   8521730106872021310672590883537574698153336709085735927993513008994452402767551457254517786991216914504687841606721789085196147263326641378957650269610468270574225457237131334241669879597989172202955861224813611460853760000000000,
   3044967043648743833592690280657107002446526423802001715003680617557939127536214406552983489334404025864267219336535601956871476643092830902590153010478618201852062029157236281179677386331772581586566335076793644482560000000000000,
   819067672490159738410016622393875070516908771411097728786013012260922034715076075139527954946127955603124703838891111574906663625868112417747174632103900957928397137600534745195756325013589424806313510209205567488000000000000000,
   156032830787439985627339079847885560804712646740445865485747543921906641507450711225077880225180942165392887040819561700631705576407145036164560056401123042390308449002546499600994071717055916335072198710567895040000000000000000,
   18769866599576924908215937624816771142327545409728889972591406856096514843158616241228058744150104653379771652818672203112522387926164927668291936268133065004865925091441321514293145081103323090696552220459008000000000000000000,
   1072312488723086798651594227976835377259360388896624854370627246643575098208429453708969521309882382642296211508354332254362100648210345676851273620456210926029422874333401395883941173808879997521127853260800000000000000000000,
   0]
  [0,
   155421773658477799662060503668827062662768039432495251791074737461020170423412083808958205866174576107156717842761683801296566027676204196181930846275438342397414043127157817417305053031905786801124234649612350904872221061388,
   3563912971777406359411676636781779388620715783902207600984865441322690120919937247198544829111840322092129593662233452892928957509207904351419906355907646250233609451454894200844603736945318319479956437577717142495307886039472,
   38811220433521546387432941285589125436173195313603855345601307088187125884844302270757842524757787552223663099166695644230513220055562147675764476856222132753975946043728074297267222555761163238668208422801533455111099113025984,
   266892582907156469074844011316305954357598196695602359617324115457491325702608074071075867886986224872062478030370530029094406097123079494497430976949276978572248152958748835823313368613249269059418548129673569968929204424709120,
   1299794585511741466028528886811478362447089556494005960626526939853832539821819243295578153123287932231458723916571317062787632792040209288281256224473160717869602575929997502920760041370636201354986778578839519082931018951823360,
   4765355555521648397833037346617480145642533744233117725343648658619760447223156968530444173794060456034896778230764086776356488441263734037811609390934991559185427402418394013440528536658909488165989261758099870659640442660696064,
   13646687099936446926853606853692821058288735518617051932900312714159018315416591317563063798139045694423515967996038326496312291743638913053679098548574678222786335342975995435776161123337469935404966713037179653282383346873483264,
   31258666111139161037289538279043903296861935641952267496327346083719740551413156093287640889498116355377202983572299061377618677648831067381177147743611357975664755147610827554650731312973466581596781745735016022067361787515240448,
   58164541362391716320283027421613930531008567551952583477565279625741364902374079504380497933146243686298884119901547274743647340220583747419658716071372077881380644614482272076839380780779742609852141791120966266086958386801541120,
   88787704701292696828492766294534708443319291793878834210455913456120936514364683725513001934809323378570466392738089795130100568812176175150547524789786916376599618149985733676101939526877737983339182427507533006409847848058224640,
   111795051016431900591419241834765690429279462922256356152772331758493471180223302205457067195491475828189057064006818054768338060460096017666854247869001308537552436388020978488279404125681317272070032374301773132781498865694015488,
   116312994406718804074255246434726551298955242234207854733483754980690435586181748405422683494215234888421849594498533227406265103844715800191785003981055530628098257433065606143831819605760548259027346224573507046989667883810816000,
   99818059571983149987696840192320905259786926574989928049952106101397596667485361120387234496357487341564968974424095926797004138586137756923920828923812871148358726114530673015742404717891475714776262142421770472051549877043200000,
   70274322003227550103658506312474299257061547280934080244347909238575945772410678700521889603438544000262631918178116797062905622760768545845617412892000905392278325306805910368289356635999602412658630123955539685254031736832000000,
   40191004815840415698404010561200107719905433386145917655201486610281034948652144836837943281737199306617254192153135524687247908468155848551854477281452754439119180044368734078101476252129896988335113169237895509908547174400000000,
   18385368877948379018358882715387817059758892526272841688947280844152151220206391294335810800494311745702782998120420235303869203270064217442171930214379474249928289868386125321784188394570054367454155836522510293516943360000000000,
   6569422126327714768054360049900138967098944395425608198089212165953496287713569613581298837457301748846431879495971432414084213137261700232587216144847736740555421925889910145450211087436321575970887287328995446620160000000000000,
   1767113145556036718869673341224901767849209647625271531567207597705330406549542846604105010324832356794072606914699856241739248930601571184587090564802148543661799664846909464838079020347018903947541779478602579968000000000000000,
   336636001741502585166941164064534727811142430560202691839817062912705743844378233380908518113172133739861842569023838876587691781944249209489381481256289044201946169120881454972509662823306534139531408237333053440000000000000000,
   40495406084830012468479959343766087659999979932786417719171969188068469036662709490992843972905452234700077537575852502626885095697252949745214772464098392631210121129350038860693010769677938318748618418290688000000000000000000,
   2313480996271698566997866818801706713451485838771802916104652621478996765292744133997313062368939836244580156335697805839794538270365583441005142475577255952710967243162971478310366861089142624710891982028800000000000000000000,
   0]
  [0,
   0,
   113305722796939444390263253964322771526362101909897154188066242139333882372272197447664174459884502801876898347921002211320513919612249226087284651538880112967186527579020973510944473464298733625937052902937985611479278512228,
   2597931905052556103389916576801104362423745055952054255346112229071404520119297139037806082945544758838166455269664389272765016937157300716749479431643325552124597110452213458241816736543450811724982823117980053075583200923104,
   28289068750137631516125393336590775391028644548774639605173375555506543661946886554826475548861254778962976005150404396120825777281188512032296855726712749262795504779176483676836805921778239197891638349777744586005880755087488,
   194517431326143464625672107548744966027639781201031573321203866924089372792506371698395833717066218983827267785671888623960004118402618943791555212867482726393512825669744761721644842615737045657063849571281822081250553540628480,
   947234280247554489603408310162945900681071265714647602347473325447236041778425404083722978524274525344648215052246469376296056820219406830239543926901143010526412513104797974318809600566745438688776690855961979813600879156792320,
   3472471168956951706417701355528072289170875891498384661147094028023858397795708808366771642162396897926172047509571745402180485752522954249914776074981516637639017897672959793648744192565662244250519538172232302352010182322774016,
   9943315560617664294494618340529522263064121178225066706396249625824447889851169664005184483866672726980246138589693453271569874440412751761019815989165470640386987326244899357886862467910213514408896854122272681521464199337115648,
   22773777628389865235742854025636939989403266305465128528267481521281167633857299586141883505410338982082182349393094317256269743101971849158863153259861885992676412356796624669238043049142258501808694038145678988590951552698023936,
   42372450840408969111728404516052223926299796543773382045768782861128477925084060958735121661547007097166935132579378990113805670762762920925246903124034004770556372459025360524552675075687318342378363503642582160857410651633745920,
   64675343778098542537498710405576049981048598313673951315158707654408731045176400013849421254864017954382280405302345608218592008848825242886594172575016045694277649585114376143462578653682983354988757035452926326457711319245127680,
   81427131309800370367906331956720291411019638200387580818817350699020465228086473679827623228321010236051288184931690240621757057320524140677670192445562019836911354151012632235480056247758994534902004757072700382909567249164533760,
   84710146428463054927051365882478823030288673222966954684340753112046736115001315676573023128520726158527321627987733533988973651027652708705060686633121099834280987483303155321370310867039192678262307022048029256429143253319680000,
   72690383471429927899556726318440207318169114639479383040617060776649373932910633473383567624652126975208213759357965756703367194209586144777276030543339193718946262186132139597433573380108827930398354799392832656247574704947200000,
   51171146144072318769620539637897760692110539260308553503108534294001585982862118337335159303208751920887364653476785916216811580332976343616618981450104771465848159165555839215908489241730486277491473076632648475639210311680000000,
   29262942321292103386389695762262903603518129026078616042620613166776486536413562600200263937658240836940405017767091313465518197219800868893155601593509445708033288937267222566166460584937339756287925581149544967653294080000000000,
   13385115609730815800518838709219406810842168496881441460575515106639369397308317045046987831534784101111650790793149035742825407120317917831811879695185169705097757308764583459283651852302317999198995244852801417982771200000000000,
   4782308684049630233943951850148509644191161004770696620017877009848721342200516162530260305294119476042807543404017719656477802598732896416123958072030013423672327215989831549229675818325325174462484427836477983948800000000000000,
   1286279826011921417738497017003893960921588861941961934296180284091473344332728429899354516916447523815683749216007412630995817799936597731969650937940462851287404088330949320284945545097653071111933517695239061504000000000000000,
   245014808218942219322513653321263259012743243496743600659966640775890853675783582784125680462972529491986542368871233314614158524773227437123501074774485646564686843082718061261280417441022293801777973469747609600000000000000000,
   29471226695871997182955106197598998328236478293809833195569674663288257044219344794422434197502610458031519015026036821236698264909975082956533167883320284704513229017868123993694843123676081356741393829068800000000000000000000,
   1683523112441838594546812969100549239565700821755779666850107099536070217136377609175063475649502437735174601596249288090666744443115235364880837574626813226436456590150048624209235293089798369664267452416000000000000000000000]

theorem leafMidCheck21 : Matches (paths leafMid 21) leafMidCoefficients21 :=
  certify leafMidCheck18 3 (by intro a b; cases a <;> cases b <;> rfl)

end Petals.Braid.Numeric
namespace Petals.Braid.Numeric

def capInValues (n : Nat) : Polys :=
  if n = 10 then capInCoefficients30 else
  if n = 11 then capInCoefficients33 else
  paths capIn (3*n)

theorem capInExact : Correspond capIn capInValues := by
  intro n
  unfold capInValues
  by_cases e10 : n = 10
  · rw [ite_eq_left e10,e10]
    exact capInCheck30
  rw [ite_eq_right e10]
  by_cases e11 : n = 11
  · rw [ite_eq_left e11,e11]
    exact capInCheck33
  rw [ite_eq_right e11]
  exact fun _ _ => rfl

end Petals.Braid.Numeric

namespace Petals.Braid
open Numeric

theorem capRounded : RoundedRoute capRoute capIn capOut := by
  intro a b
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left scale (reduced capInExact capRoute a b 11))
  cases a <;> cases b
  · rw [bandTypes1CellEq00]
    decide +kernel
  · rw [bandTypes1CellEq01]
    decide +kernel
  · rw [bandTypes1CellEq10]
    decide +kernel
  · rw [bandTypes1CellEq11]
    decide +kernel

end Petals.Braid
namespace Petals.Braid.Numeric

def leafInValues (n : Nat) : Polys :=
  if n = 8 then leafInCoefficients24 else
  paths leafIn (3*n)

theorem leafInExact : Correspond leafIn leafInValues := by
  intro n
  unfold leafInValues
  by_cases e8 : n = 8
  · rw [ite_eq_left e8,e8]
    exact leafInCheck24
  rw [ite_eq_right e8]
  exact fun _ _ => rfl

end Petals.Braid.Numeric

namespace Petals.Braid
open Numeric

theorem leafFirst : RoundedRoute (leafRoute 8) leafIn leafMid := by
  intro a b
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left scale (reduced leafInExact (leafRoute 8) a b 8))
  cases a <;> cases b
  · rw [bandTypes2CellEq00]
    decide +kernel
  · rw [bandTypes2CellEq01]
    decide +kernel
  · rw [bandTypes2CellEq10]
    decide +kernel
  · rw [bandTypes2CellEq11]
    decide +kernel

end Petals.Braid
namespace Petals.Braid.Numeric

def leafMidValues (n : Nat) : Polys :=
  if n = 7 then leafMidCoefficients21 else
  paths leafMid (3*n)

theorem leafMidExact : Correspond leafMid leafMidValues := by
  intro n
  unfold leafMidValues
  by_cases e7 : n = 7
  · rw [ite_eq_left e7,e7]
    exact leafMidCheck21
  rw [ite_eq_right e7]
  exact fun _ _ => rfl

end Petals.Braid.Numeric

namespace Petals.Braid
open Numeric

theorem leafSecond : RoundedRoute (leafRoute 7) leafMid leafOut := by
  intro a b
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left scale (reduced leafMidExact (leafRoute 7) a b 7))
  cases a <;> cases b
  · rw [bandTypes3CellEq00]
    decide +kernel
  · rw [bandTypes3CellEq01]
    decide +kernel
  · rw [bandTypes3CellEq10]
    decide +kernel
  · rw [bandTypes3CellEq11]
    decide +kernel

end Petals.Braid

namespace Petals.Supply.Corridor
open Braid
variable {D R : Rel3 Nat} {S : List Nat} {F : Ways} {P : Nat → Prop}
variable {i j k t n : Nat} {x y z : List Nat}

def routes (F : Ways) (t : Nat) : Nat → Nat → List (List Nat)
  | 0 => fun i => if i = t then [[]] else []
  | n+1 => fun i => (F i).flatMap (fun a =>
      (routes F t n a.2).map (List.cons a.1))

theorem beginAt (h : x ∈ routes F t 0 i) : i = t ∧ x = [] := by
  change x ∈ (if i = t then [[]] else []) at h
  cases Nat.decEq i t with
  | isFalse e =>
    rw [ite_eq_right e] at h
    cases h
  | isTrue e =>
    rw [ite_eq_left e] at h
    exact ⟨e, Chain.inOne h⟩

theorem takeStep (h : x ∈ routes F t (n+1) i) :
    ∃ a ∈ F i, ∃ u ∈ routes F t n a.2, a.1 :: u = x := by
  rw [routes] at h
  obtain ⟨a,ha,hu⟩ := bindMem.mp h
  exact ⟨a,ha,imageMem.mp hu⟩

theorem legalRoute (incl : ∀ i ∈ S, ∀ a ∈ F i, P a.1 ∧ a.2 ∈ S)
    (hi : i ∈ S) (hx : x ∈ routes F t n i) : One P n x := by
  induction n generalizing i x with
  | zero =>
    rw [(beginAt hx).2]
    exact ⟨rfl, fun _ h => nomatch h⟩
  | succ n ih =>
    obtain ⟨a,ha,u,hu,rfl⟩ := takeStep hx
    obtain ⟨p,h⟩ := incl i hi a ha
    obtain ⟨lu,ok⟩ := ih h hu
    refine ⟨congrArg Nat.succ lu,?_⟩
    intro b hb
    cases hb with
    | head => exact p
    | tail _ h => exact ok _ h

theorem recover (incl : ∀ i ∈ S, ∀ a ∈ F i, P a.1 ∧ a.2 ∈ S)
    (move : Returns D R S F) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (d : D i j k) (hx : x ∈ routes F t n i) (hy : y ∈ routes F t n j)
    (hz : z ∈ routes F t n k) (f : Together R x y z) :
    i = j ∧ j = k ∧ x = y ∧ y = z := by
  induction n generalizing i j k x y z with
  | zero =>
    obtain ⟨rfl,rfl⟩ := beginAt hx
    obtain ⟨rfl,rfl⟩ := beginAt hy
    obtain ⟨rfl,rfl⟩ := beginAt hz
    exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,ha,u,hu,rfl⟩ := takeStep hx
    obtain ⟨b,hb,v,hv,rfl⟩ := takeStep hy
    obtain ⟨c,hc,w,hw,rfl⟩ := takeStep hz
    obtain ⟨h,g⟩ := move i hi j hj k hk d a ha b hb c hc f.1
    obtain ⟨e,l,rfl,rfl⟩ := ih (incl _ hi _ ha).2 (incl _ hj _ hb).2
      (incl _ hk _ hc).2 h hu hv hw f.2
    obtain ⟨ij,jk,ab,bc⟩ := g e l
    exact ⟨ij,jk,congrArg (fun r => r :: u) ab,congrArg (fun r => r :: u) bc⟩

theorem uniqueRoutes (diag : ∀ i ∈ S, D i i i) (self : ∀ x, R x x x)
    (nd : ∀ i ∈ S, (F i).Nodup)
    (incl : ∀ i ∈ S, ∀ a ∈ F i, P a.1 ∧ a.2 ∈ S)
    (move : Returns D R S F) (hi : i ∈ S) : (routes F t n i).Nodup := by
  induction n generalizing i with
  | zero =>
    change (if i = t then [[]] else ([] : List (List Nat))).Nodup
    cases Nat.decEq i t with
    | isTrue h => rw [ite_eq_left h]; exact Chain.oneUnique _
    | isFalse h => rw [ite_eq_right h]; exact .nil
  | succ n ih =>
    rw [routes]
    refine bindUnique (nd i hi) ?_ ?_
    · intro a ha
      exact imageUnique (ih (incl _ hi _ ha).2) (fun _ _ _ _ e => (List.cons.inj e).2)
    · intro a ha b hb w hu hv
      obtain ⟨u,ht,rfl⟩ := imageMem.mp hu
      obtain ⟨v,hs,e⟩ := imageMem.mp hv
      obtain ⟨g,rfl⟩ := List.cons.inj e
      have q := (move i hi i hi i hi (diag i hi) b hb a ha a ha
        (show R b.1 a.1 a.1 from g.symm ▸ self a.1)).1
      have na := (incl _ hi _ ha).2
      have eq := (recover incl move (incl _ hi _ hb).2 na na q hs ht ht
        (togetherRefl self _)).1
      exact (Prod.ext g eq).symm

end Corridor
end Petals.Supply

namespace Petals.Supply.Corridor
open Braid

variable {F : Ways} {S : List Nat} {v w : Nat → Nat} {P : Nat → Prop}
variable {i p q : Nat}

theorem pointTotal {α : Type} {L : List α} {g h : α → Nat}
    (b : ∀ a ∈ L, g a ≤ h a) : total g L ≤ total h L := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a t ih => exact Nat.add_le_add (b a (.head _)) (ih fun x hx => b x (.tail a hx))

theorem exchange {α β : Type} (f : α → β → Nat) (L : List α) (M : List β) :
    total (fun a => total (f a) M) L = total (fun b => total (fun a => f a b) L) M := by
  induction L with
  | nil => exact (totalZero M).symm
  | cons a t ih =>
    change total (f a) M + total _ t =
      total (fun b => f a b + total (fun x => f x b) t) M
    rw [ih,totalAdd]

def amount (F : Ways) (w : Nat → Nat) (n i t : Nat) : Nat :=
  total (price w) (routes F t n i)

def balance (F : Ways) (S : List Nat) (v w : Nat → Nat) (n i : Nat) : Nat :=
  total (fun t => v t * amount F w n i t) S

theorem starting (hi : i ∈ S) : v i ≤ balance F S v w 0 i := by
  induction hi with
  | head L =>
    apply Nat.le_trans _ (Nat.le_add_right (v i * amount F w 0 i i)
      (total (fun t => v t * amount F w 0 i t) L))
    have same : amount F w 0 i i = 1 := by
      change total (price w) (if i = i then [[]] else []) = 1
      rw [ite_eq_left rfl]
      rfl
    rw [same,Nat.mul_one]
    exact Nat.le_refl _
  | tail j _ ih =>
    exact Nat.le_trans ih (Nat.le_add_left _ (v j * amount F w 0 i j))

theorem nextAmount (F : Ways) (w : Nat → Nat) (n i t : Nat) :
    amount F w (n+1) i t =
    total (fun a : Nat × Nat => w a.1 * amount F w n a.2 t) (F i) := by
  unfold amount
  rw [routes]
  dsimp only
  rw [totalBind]
  apply totalCongr
  intro a _
  rw [totalImage]
  exact mulTotal (price w) _ _

theorem nextBalance (F : Ways) (S : List Nat) (v w : Nat → Nat) (n i : Nat) :
    balance F S v w (n+1) i =
    total (fun a : Nat × Nat => w a.1 * balance F S v w n a.2) (F i) := by
  let f := fun t (a : Nat × Nat) => v t * (w a.1 * amount F w n a.2 t)
  calc
    _ = total (fun t => total (f t) (F i)) S := by
      apply totalCongr
      intro t _
      rw [nextAmount]
      exact (mulTotal _ _ _).symm
    _ = _ := by
      rw [exchange]
      apply totalCongr
      intro a _
      unfold balance
      rw [← mulTotal]
      exact totalCongr S (fun t _ => twist (v t) _ _)

theorem raiseBalance (incl : ∀ i ∈ S, ∀ a ∈ F i, P a.1 ∧ a.2 ∈ S)
    (gain : ∀ i ∈ S, p * v i ≤ q * total (fun a : Nat × Nat => w a.1 * v a.2) (F i))
    (hi : i ∈ S) (n : Nat) : p^n * v i ≤ q^n * balance F S v w n i := by
  induction n generalizing i with
  | zero =>
    rw [Nat.pow_zero,Nat.pow_zero,Nat.one_mul,Nat.one_mul]
    exact starting hi
  | succ n ih =>
    rw [nextBalance,Nat.pow_succ,Nat.pow_succ,assoc,assoc,twist (q^n)]
    refine Nat.le_trans (Nat.mul_le_mul_left (p^n) (gain i hi)) ?_
    rw [twist (p^n) q]
    apply Nat.mul_le_mul_left
    rw [← mulTotal,← mulTotal]
    apply pointTotal
    intro a ha
    rw [twist,twist (q^n)]
    exact Nat.mul_le_mul_left _ (ih (incl _ hi _ ha).2)

theorem upperEnd (f : Nat → Nat) (S : List Nat) : ∃ t, ∀ j ∈ S, f j ≤ f t := by
  induction S with
  | nil => exact ⟨0,fun _ h => nomatch h⟩
  | cons a t ih =>
    obtain ⟨b,hb⟩ := ih
    rcases Nat.le_total (f a) (f b) with h | h
    · refine ⟨b,?_⟩
      intro j hj
      cases hj with
      | head => exact h
      | tail _ g => exact hb _ g
    · refine ⟨a,?_⟩
      intro j hj
      cases hj with
      | head => exact Nat.le_refl _
      | tail _ g => exact Nat.le_trans (hb _ g) h

end Petals.Supply.Corridor
namespace Petals.Supply
open Braid Corridor
theorem relay {D R : Rel3 Nat} {S : List Nat} {F : Ways} {P : Nat → Prop}
    {v w : Nat → Nat} {p q start : Nat}
    (init : start ∈ S) (pos : 0 < v start)
    (diag : ∀ i ∈ S, D i i i) (self : ∀ x, R x x x)
    (nd : ∀ i ∈ S, (F i).Nodup)
    (incl : ∀ i ∈ S, ∀ a ∈ F i, P a.1 ∧ a.2 ∈ S)
    (move : Returns D R S F)
    (gain : ∀ i ∈ S, p * v i ≤ q * total (fun a : Nat × Nat => w a.1 * v a.2) (F i)) :
    Viable R P w p q := by
  refine ⟨1,total v S,Nat.succ_pos 0,?_⟩
  intro n
  rw [Nat.one_mul]
  obtain ⟨t,mt⟩ := upperEnd (amount F w n start) S
  refine ⟨routes F t n start,uniqueRoutes diag self nd incl move init,?_,?_,?_⟩
  · intro x hx y hy z hz f
    exact (recover incl move init init init (diag start init) hx hy hz f).2.2
  · exact fun _ hx => legalRoute incl init hx
  · refine Nat.le_trans (Nat.le_mul_of_pos_right _ pos) ?_
    refine Nat.le_trans (raiseBalance incl gain init n) ?_
    rw [Nat.mul_comm (total v S),assoc]
    apply Nat.mul_le_mul_left
    rw [← totalMul]
    exact pointTotal fun j hj => Nat.mul_le_mul_left _ (mt j hj)
end Petals.Supply

namespace Petals.Supply
open Braid

theorem fundedCap : Backed capRel capDim capShapeList 4 capValue capNum capDen 1 := by
  refine ⟨1*distance capRoute,capOut,1000000000,891493861,by decide,?_,?_⟩
  · exact expandPanel (togetherRefl capRelSelf) (choose:=legal) legalBounds priceJoint
      (coveredBy (by decide +kernel)) startingCap capRounded
  · exact ⟨by decide,by decide,by decide⟩

theorem fundedLeaf :
    Backed leafRel leafDim leafShapeList 1028 leafValue betaNum betaDen innerDen := by
  refine ⟨1*distance (leafRoute 8)*distance (leafRoute 7),leafOut,1000000000,1584852756,by decide,?_,?_⟩
  · have p0 := expandPanel (togetherRefl leafRelSelf) (choose:=legal) legalBounds priceJoint
      (coveredBy (by decide +kernel)) startingLeaf Braid.leafFirst
    exact expandPanel (togetherRefl leafRelSelf) (choose:=legal) legalBounds priceJoint
      (coveredBy (by decide +kernel)) p0 Braid.leafSecond
  · exact ⟨by decide,by decide,by decide⟩

end Petals.Supply

namespace Petals.Supply
open Braid
variable {α β : Type}

theorem firstThree {P : Nat → Prop} (x : P 0) (y : P 1) (z : P 2) :
    ∀ a < 3, P a := by
  intro a ha
  cases a with
  | zero => exact x
  | succ a =>
    cases a with
    | zero => exact y
    | succ a =>
      cases a with
      | zero => exact z
      | succ a => exact False.elim (Nat.not_succ_le_self 3
          (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left 3 a)) ha))

theorem relaxStock {R : Rel3 α} {P Q : α → Prop} {u : α → Nat} {s d C : Nat}
    (h : Stock R P u s d C) (good : ∀ a, P a → Q a) : Stock R Q u s d C := by
  intro n
  exact replace (fun _ hx => ⟨hx.1,fun a ha => good _ (hx.2 a ha)⟩) (h n)

theorem scaleStock {R : Rel3 α} {P : α → Prop} {u : α → Nat} {s d C p q : Nat}
    (h : Stock R P u s d C) (pos : 0 < d) (r : p*d ≤ s*q) : Stock R P u p q C := by
  intro n
  refine reprice (Nat.pow_pos pos) ?_ (h n)
  rw [← Chain.powProduct,← Chain.powProduct]
  exact Nat.pow_le_pow_left r n

theorem translateStock {R : Rel3 α} {S : Rel3 β} {P : α → Prop} {Q : β → Prop}
    {u : α → Nat} {v : β → Nat} {s d C : Nat} (f : α → β)
    (refl : ∀ a, S a a a) (ok : ∀ x, P x → Q (f x))
    (cost : ∀ a, P a → v (f a) = u a)
    (back : ∀ a b c, P a → P b → P c → S (f a) (f b) (f c) → R a b c)
    (h : Stock R P u s d C) : Stock S Q v s d C :=
  fun n => translate f refl ok cost back (h n)

theorem singletonStock {R : Rel3 α} {P : α → Prop} {u : α → Nat} {s d : Nat} (a : α)
    (ha : P a) (mass : s ≤ d * u a) : Stock R P u s d 1 := by
  apply direct [a] (.cons (fun _ e => nomatch e) .nil)
  · intro x hx y hy z hz _
    cases hx <;> cases hy <;> cases hz <;> first | exact ⟨rfl,rfl⟩ | contradiction
  · intro b hb
    cases hb with
    | head => exact ha
    | tail _ e => cases e
  · exact mass

theorem capPool {a : Nat} {L : List Nat} (nd : L.Nodup) (diag : Diagonal zero7 L)
    (good : ∀ x ∈ L, CapFill a (ternary x 7)) (p : capValue a ≤ 1*L.length) :
    Stock (Together zero3) (CapFill a) (price coin) (capValue a) 1 1 := by
  exact translateStock (fun i => ternary i 7) (togetherRefl zero3Self) good
    (fun _ _ => coinPrice _) (fun _ _ _ _ _ _ => ternaryBack) (concrete L nd diag (fun _ hx => hx) p)

theorem twoScalars : Diagonal (Together zero3) [[1],[2]] := by
  have two : ∀ a ∈ ([[1],[2]] : List (List Nat)), a = [1] ∨ a = [2] := by
    intro a ha
    cases ha with
    | head => exact .inl rfl
    | tail _ m =>
      cases m with
      | head => exact .inr rfl
      | tail _ g => cases g
  intro a ha b hb c hc fit
  rcases two _ ha with rfl|rfl <;> rcases two _ hb with rfl|rfl <;>
    rcases two _ hc with rfl|rfl <;> first | exact ⟨rfl,rfl⟩ | cases fit.1

theorem capStock : ∀ a < 4, Stock (Together zero3) (CapFill a) (price coin) (capValue a) 1 1 := by
  intro a ha
  cases Nat.lt_or_ge a 3 with
  | inl t =>
    refine firstThree (P:=fun i => Stock (Together zero3) (CapFill i) (price coin) (capValue i) 1 1)
      ?_ ?_ ?_ a t
    · exact capPool capB_nodup capB_strong (fun x hx => ⟨by decide,x,hx,rfl⟩)
        (by rw [capB_length]; decide)
    · exact capPool capA_nodup capA_strong (fun x hx => ⟨by decide,x,hx,rfl⟩)
        (by rw [capA_length]; decide)
    · apply direct [[1],[2]] _ twoScalars _ (by decide)
      · refine .cons ?_ (.cons (fun _ h => nomatch h) .nil)
        intro b hb h
        cases hb with
        | head => exact (by decide : (1:Nat) ≠ 2) (List.cons.inj h).1
        | tail _ g => cases g
      · intro w hw
        refine ⟨by decide,?_⟩
        cases hw with
        | head => exact Or.inl rfl
        | tail _ k =>
          cases k with
          | head => exact Or.inr rfl
          | tail _ g => cases g
  | inr t =>
    have e := Nat.le_antisymm (Nat.le_of_succ_le_succ ha) t
    subst a
    exact singletonStock [0] ⟨by decide,rfl⟩ (by decide)

theorem capPays : Pays zero3 (fun b => b < 3) capNum capDen := by
  have g : Viable zero3 (fun b => b < 3) coin capNum capDen :=
    spend (charge:=coin) capRelSelf zero3Self capProjection capStock capClass (by decide)
      (by decide) fundedCap
  exact revenueOf 0 (by decide) (by decide) g

end Petals.Supply

namespace Petals.Supply
theorem sumScale {α : Type} (c : Nat) (f : α → Nat) (A : List α) :
    total (fun x => c*f x) A = c*total f A := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    change c*f a + total _ A = c*(f a + total f A)
    rw [ih,Nat.mul_add]

end Petals.Supply

namespace Petals.Supply
open Braid

theorem arcSelf (a : Nat) : bitRows 10 a a a := fun _ _ => singleBitOK _

theorem fixedPrice {α : Type} (k : Nat) (x : List α) :
    price (fun _ => k) x = k^x.length := by
  induction x with
  | nil => rfl
  | cons a t ih => rw [price,ih,List.length_cons,Nat.pow_succ,Nat.mul_comm]

theorem fixedStock {α : Type} {R : Rel3 α} {P : α → Prop} {p q C : Nat}
    (k : Nat) (h : Stock R P coin p q C) :
    Stock R P (fun _ => k) (k*p) q C := by
  intro n
  obtain ⟨L,nd,dg,good,sz⟩ := h n
  refine ⟨L,nd,dg,good,?_⟩
  have t : total (price (fun _ => k)) L = k^n * total (price coin) L := by
    rw [← sumScale]
    apply totalCongr
    intro x hx
    rw [fixedPrice,(good x hx).1,coinPrice,Nat.mul_one]
  rw [Chain.powProduct,t,twist _ (k^n)]
  exact Nat.mul_le_mul_left _ sz

def arcColour (a b : Nat) := b ∈ Xpaid ∧ xColor b = a

theorem arcIn {x : Nat} (h : x ∈ Xpaid) : x ∈ Xp := appendMem.mpr (.inr h)

theorem arcProjection : Projects arcColour (bitRows 10) zero3 := by
  intro a b c x y z u v w fit
  rw [← u.2,← v.2,← w.2]
  exact Xp_sum (arcIn u.1) (arcIn v.1) (arcIn w.1) fit

theorem eachColour {a : Nat} (L : List Nat) (l : L.Nodup) (e : L.length = 2)
    (sub : ∀ b ∈ L, b ∈ Xpaid) (all : ∀ b ∈ L, xColor b = a) :
    Stock (bitRows 10) (arcColour a) coin 2 1 1 := by
  refine concrete L l ?_ (fun b hb => ⟨sub _ hb,all b hb⟩) (by rw [e]; decide)
  intro x hx y hy z hz r
  exact Xp_same (arcIn (sub _ hx)) (arcIn (sub _ hy)) (arcIn (sub _ hz)) r
    ((all x hx).trans (all y hy).symm)

theorem colourStock : ∀ a ∈ below 3, Stock (bitRows 10) (arcColour a) coin 2 1 1 := by
  have h : ∀ a ∈ below 3, a < 3 := digitsBound (by decide)
  intro a ha
  refine firstThree (P := fun i => Stock (bitRows 10) (arcColour i) coin 2 1 1)
    ?_ ?_ ?_ a (h _ ha)
  · exact eachColour X0 X0_nodup X0_length
      (fun _ g => appendMem.mpr (.inl (appendMem.mpr (.inl g)))) xColor_X0
  · exact eachColour X1 X1_nodup X1_length
      (fun _ g => appendMem.mpr (.inl (appendMem.mpr (.inr g)))) xColor_X1
  · exact eachColour X2 X2_nodup X2_length
      (fun _ g => appendMem.mpr (.inr g)) xColor_X2

theorem colourArcs : ∃ C : Nat,
    Stock (bitRows 10) (fun b => b ∈ Xpaid) coin (2*capNum) capDen C := by
  obtain ⟨C,h⟩ := toStock capPays
  have t := fixedStock 2 (relaxStock (Q := fun a => a ∈ below 3) h (fun _ u => belowMem u))
  refine ⟨C,?_⟩
  intro n
  have g := substitute (Q := fun b => b ∈ Xpaid) (v := fun _ => 2) (charge := coin)
    (q := 1) (below 3) arcSelf arcProjection colourStock (fun _ _ _ l => l.1) (t n)
  rw [coinPrice,onePow,Nat.mul_one] at g
  exact g

def byArc (a : Bool) (x : Nat) := x ∈ Xp ∧ listed x Xpaid = a

theorem groupProjection : Projects byArc (bitRows 10) Match3 := by
  intro a b c x y z l m r h
  rw [← l.2,← m.2,← r.2]
  rcases Xp_cases _ l.1 _ m.1 _ r.1 h with p | p
  · exact matchMap (fun x => listed x Xpaid) p
  · rw [memListed p.1,memListed p.2.1,memListed p.2.2.1]
    exact ⟨rfl,rfl⟩

theorem noCharge : Stock (bitRows 10) (byArc false) coin (6*capDen) capDen 1 := by
  have t : Xfree.all (fun a => !(listed a Xpaid)) = true := by decide
  refine concrete Xfree Xfree_nodup ?_ ?_ (by rw [Xfree_length,Nat.mul_comm]; exact Nat.le_refl _)
  · intro x hx y hy z hz h
    exact Xp_free hx (appendMem.mpr (.inl hy)) (appendMem.mpr (.inl hz)) h
  · intro x hx
    refine ⟨appendMem.mpr (.inl hx),?_⟩
    have e : !(listed x Xpaid) = true := (every _ _).mp t x hx
    cases u : listed x Xpaid with
    | false => rfl
    | true => rw [u] at e; cases e

def arcValue (a : Bool) := if a then 2*capNum else 6*capDen

theorem paidArcs : ∃ C : Nat, Stock (bitRows 10) (fun b => b ∈ Xp) coin (slot 4) slotDen C := by
  obtain ⟨C,c⟩ := colourArcs
  let charge := fun a : Bool => if a then C else 1
  have stock : ∀ a ∈ [false,true],
      Stock (bitRows 10) (byArc a) coin (arcValue a) capDen (charge a) := by
    intro a _
    cases a with
    | false => exact noCharge
    | true => exact relaxStock c (fun _ h => ⟨arcIn h,memListed h⟩)
  have everyGroup : Stock Match3 (fun b => b ∈ [false,true]) arcValue
      (6*capDen+2*capNum) 1 1 := by
    refine direct [false,true] ?_ (fun _ _ _ _ _ _ e => e) (fun _ h => h) ?_
    · refine .cons ?_ (.cons (fun _ h => nomatch h) .nil)
      intro x hx e
      cases hx with
      | head => cases e
      | tail _ g => cases g
    · rw [Nat.one_mul]
      exact Nat.le_refl _
  have g : Stock (bitRows 10) (fun b => b ∈ Xp) coin (6*capDen+2*capNum) capDen
      (price charge [false,true]) := by
    intro n
    have t := substitute (Q := fun b => b ∈ Xp) [false,true] arcSelf groupProjection stock
      (fun _ _ _ l => l.1) (everyGroup n)
    rw [onePow,Nat.one_mul] at t
    exact t
  exact ⟨_,scaleStock g (by decide) (by decide)⟩

end Petals.Supply

namespace Petals.Supply
open Braid

theorem innerTags :
    Viable compatible (fun a => a ∈ groupIds) slot (innerNum*slotDen) innerDen := by
  refine relay (S:=vertices) (start:=0) (v:=vector) (.head _) (by decide)
    (fun i _ => sameSite i) sameLabel uniqueWays closedWays tableSound ?_
  apply onVertices <;> decide +kernel

theorem wProject : Projects WFill (bitRows 10) compatible := by
  rintro a b c x y z ⟨hx,rfl⟩ ⟨hy,rfl⟩ ⟨hz,rfl⟩ g
  exact V_fit _ hx _ hy _ hz g

def groupFee (c a : Nat) : Nat := if a = 4 then c else 1

theorem slotStock : ∃ c, ∀ a ∈ groupIds,
    Stock (bitRows 10) (WFill a) coin (slot a) slotDen (groupFee c a) := by
  obtain ⟨c,paid⟩ := paidArcs
  have y : Stock (bitRows 10) (WFill 0) coin (slot 0) slotDen 1 :=
    concrete Y Y_nodup Y_strong
      (fun x hx => ⟨appendMem.mpr (.inl (appendMem.mpr (.inl
        (appendMem.mpr (.inl (appendMem.mpr (.inl hx))))))),wTag_Y _ hx⟩)
      (by rw [Y_length]; decide)
  have d : Stock (bitRows 10) (WFill 1) coin (slot 1) slotDen 1 :=
    concrete Dleft Dleft_nodup Dleft_strong
      (fun x hx => ⟨appendMem.mpr (.inl (appendMem.mpr (.inl
        (appendMem.mpr (.inl (appendMem.mpr (.inr hx))))))),wTag_Dleft _ hx⟩)
      (by rw [Dleft_length]; decide)
  have o : Stock (bitRows 10) (WFill 2) coin (slot 2) slotDen 1 :=
    concrete O O_nodup O_strong
      (fun x hx => ⟨appendMem.mpr (.inl (appendMem.mpr (.inl
        (appendMem.mpr (.inr hx))))),wTag_O _ hx⟩)
      (by rw [O_length]; decide)
  have s : Stock (bitRows 10) (WFill 3) coin (slot 3) slotDen 1 :=
    concrete S S_nodup S_strong
      (fun x hx => ⟨appendMem.mpr (.inl (appendMem.mpr (.inr hx))),wTag_S x hx⟩)
      (by rw [S_length]; decide)
  refine ⟨c,?_⟩
  intro a ha
  cases ha with
  | head => exact y
  | tail _ h =>
    cases h with
    | head => exact d
    | tail _ h =>
      cases h with
      | head => exact o
      | tail _ h =>
        cases h with
        | head => exact s
        | tail _ h =>
          cases h with
          | head => exact relaxStock paid fun x hx => ⟨appendMem.mpr (.inr hx),wTag_Xp _ hx⟩
          | tail _ h => cases h

theorem innerPays : Pays (bitRows 10) (fun x => x ∈ V) innerNum innerDen := by
  obtain ⟨c,w⟩ := slotStock
  have g : Viable (bitRows 10) (fun x => x ∈ V) coin innerNum innerDen :=
    consume groupIds (charge:=groupFee c) arcSelf wProject w
      (fun _ _ _ h => h.1) (by decide) innerTags
  exact revenueOf 63 (.head _) (by decide) g

end Petals.Supply

namespace Petals.Supply
open Braid

def leafFee (c a : Nat) : Nat := if a = 2 then c else 1

theorem leafStore : ∃ c, ∀ a,
    Stock (Together BitFit) (LeafFill a) (price coin) (leafValue a) innerDen (leafFee c a) := by
  obtain ⟨c,paid⟩ := toStock innerPays
  refine ⟨c,?_⟩
  intro a
  by_cases two : a = 2
  · subst a
    refine translateStock tenBits (togetherRefl singleBitOK) ?_ (fun _ _ => coinPrice _)
      (fun _ _ _ _ _ _ => tenBack) paid
    exact fun x hx => ⟨x,hx,rfl⟩
  · rw [leafFee,ite_eq_right two,leafValue,ite_eq_right two]
    by_cases three : a = 3
    · subst a
      have g : Stock (bitRows 10) (fun x => x ∈ Q) coin (46*innerDen) innerDen 1 :=
        concrete Q Q_nodup Q_strong (fun _ h => h) (by rw [Q_length]; decide)
      exact translateStock tenBits (togetherRefl singleBitOK) (fun x hx => ⟨x,hx,rfl⟩)
        (fun _ _ => coinPrice _) (fun _ _ _ _ _ _ => tenBack) g
    · rw [ite_eq_right three]
      by_cases small : a < 2
      · apply singletonStock [decide (a = 1)]
        · rw [LeafFill,ite_eq_left small]
        · rw [coinPrice]; decide
      · apply singletonStock (tenBits (a-4))
        · rw [LeafFill,ite_eq_right small]
          refine ⟨a-4,?_,rfl⟩
          rw [bucket,ite_eq_right two,ite_eq_right three]
          exact .head _
        · rw [coinPrice]; decide

theorem allLengths : Pays BitFit (fun _ => True) betaNum betaDen := by
  obtain ⟨c,fee⟩ := leafStore
  have g : Viable BitFit (fun _ => True) coin betaNum betaDen :=
    spend leafRelSelf singleBitOK leafProjection (charge:=leafFee c) (fun i _ => fee i)
      (fun a z h => ⟨leafClass a z h,fun _ _ => trivial⟩) (by decide) (by decide) fundedLeaf
  exact revenueOf false trivial (by decide) g

end Petals.Supply

namespace Petals

theorem sunflowerCapacity (p d : Nat) (positive : 0 < d)
    (cut : p*10000000000 < 15749384658*d) : CapGT p d :=
  paysCapGT (by decide : 0 < Supply.betaDen) Supply.allLengths p d positive cut

theorem lengthBound : ∃ C : Nat, 0 < C ∧ ∀ n : Nat, 15749384658^n ≤ C * 10000000000^n * f n :=
  Chain.paysBound Supply.allLengths

end Petals
