set_option genInjectivity false
/- Copyright (c) 2026 Natsuki Yamaguchi. Licensed under CC BY-NC 4.0 (https://creativecommons.org/licenses/by-nc/4.0/). No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. -/
/-!
EXACT DECLARATION-LEVEL EXTRACT of a larger zero-import source (2369 lines; source sha256 prefixes: b6d0503899af7c32).
Kept: 190 target theorems and every declaration that their statements and proofs use.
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

theorem period (x m : Nat) (h : 0<m) : (x+m)%m=x%m := by
  rw [dropChunk h (Nat.le_add_left _ _), subTail]

end WordRecoveryBasis

set_option autoImplicit false
set_option genCtorIdx false
noncomputable section

/- Erdős 231. The four-letter de Bruijn–Erdős obstruction. -/
namespace Erdos231

def ContainsAbelianSquare {α : Type} (w : List α) : Prop :=
  ∃ u v : List α, u ≠ [] ∧ u.Perm v ∧ (u ++ v).IsInfix w

private def word : List (Fin 4) := [⟨0,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩,⟨3,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩]

end Erdos231

end

-- Main results below
namespace Erdos231
namespace Cube
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
noncomputable section
variable {A : Type} {k : Nat}
theorem when_true {P : Prop} [d : Decidable P] (h : P) {a b : A} :
    (if P then a else b) = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse e => exact False.elim (e h)

theorem when_false {P : Prop} [d : Decidable P] (h : ¬ P) {a b : A} :
    (if P then a else b) = b := by
  cases d with
  | isFalse _ => rfl
  | isTrue e => exact False.elim (h e)

abbrev Script (k : Nat) := List (Fin k)

theorem join (a b c : List A) : (a ++ b) ++ c = a ++ (b ++ c) := by
  induction a with
  | nil => rfl
  | cons x a ih => exact congrArg (x :: ·) ih

theorem done (a : List A) : a ++ [] = a := by
  induction a with
  | nil => rfl
  | cons x a ih => exact congrArg (x :: ·) ih

theorem length_sum (a b : List A) : (a ++ b).length = a.length + b.length := by
  induction a with
  | nil => exact (Nat.zero_add _).symm
  | cons x a ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem cut {a b d e : List A} (h : a ++ b = d ++ e) :
    (∃ i, d = a ++ i ∧ b = i ++ e) ∨ ∃ i j, a = d ++ (i::j) ∧ e = i::(j++b) := by
  induction a generalizing d with
  | nil => exact Or.inl ⟨d,rfl,h⟩
  | cons x a ih =>
    cases d with
    | nil => exact Or.inr ⟨x,a,rfl,h.symm⟩
    | cons y d =>
      have g := List.cons.inj h
      cases g.1
      cases ih g.2 with
      | inl p =>
        obtain ⟨i,u,v⟩ := p
        exact Or.inl ⟨i,congrArg (x::·) u,v⟩
      | inr p =>
        obtain ⟨i,j,u,v⟩ := p
        exact Or.inr ⟨i,j,congrArg (x::·) u,v⟩

theorem sections {x : A} {a b v : List A} (h : v.IsInfix (a ++ (x::b))) :
    v.IsInfix a ∨ v.IsInfix b ∨
      ∃ s t l r, a = l ++ s ∧ b = t ++ r ∧ v = s ++ (x::t) := by
  obtain ⟨l,r,g⟩ := h
  cases cut ((join l v r).symm.trans g) with
  | inr p =>
    obtain ⟨i,j,_,u⟩ := p
    have e := (List.cons.inj u).2
    exact Or.inr (Or.inl ⟨j,r,(join j v r).trans e.symm⟩)
  | inl p =>
    obtain ⟨s,e,f⟩ := p
    cases cut f with
    | inl m =>
      obtain ⟨u,i,_⟩ := m
      exact Or.inl ⟨l,u,(join l v u).trans ((congrArg (l ++ ·) i.symm).trans e.symm)⟩
    | inr m =>
      obtain ⟨i,j,c,d⟩ := m
      have u := List.cons.inj d
      exact Or.inr (Or.inr ⟨s,j,l,r,e,u.2,c.trans (congrArg (fun z => s ++ (z::j)) u.1.symm)⟩)

/-- Each symbol orders one exchange on the corresponding pair of rails. -/
def flip (j : Fin k) (v : Script k) (s : Bool) : Bool :=
  match v with
  | [] => s
  | i::t => flip j t (if i.val = j.val then !s else s)

theorem flip_join (j : Fin k) (a b : Script k) (s : Bool) :
    flip j (a++b) s = flip j b (flip j a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons x a ih => exact ih _

theorem flip_not (j : Fin k) (a : Script k) (s : Bool) :
    flip j a (!s) = !(flip j a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i a ih =>
    rw [flip,flip]
    by_cases h : i.val = j.val
    · rw [when_true h,when_true h]
      exact ih _
    · rw [when_false h,when_false h]
      exact ih _

theorem flip_decoded (j : Fin k) (a : Script k) (s : Bool) :
    flip j a s = (if flip j a false then !s else s) := by
  cases s with
  | false => cases e : flip j a false <;> rfl
  | true =>
    have h : flip j a true = !(flip j a false) := flip_not j a false
    rw [h]
    cases flip j a false <;> rfl

theorem flip_perm {u v : Script k} (h : u.Perm v) (j : Fin k) (s : Bool) :
    flip j u s = flip j v s := by
  induction h generalizing s with
  | nil => rfl
  | cons x _ ih => exact ih _
  | swap x y v =>
    rw [flip,flip,flip,flip]
    by_cases a : x.val = j.val
    · by_cases b : y.val = j.val
      · rw [when_true a,when_true b,when_true b,when_true a]
      · rw [when_true a,when_false b,when_false b,when_true a]
    · by_cases b : y.val = j.val
      · rw [when_false a,when_true b,when_true b,when_false a]
      · rw [when_false a,when_false b,when_false b,when_false a]
  | trans _ _ ih ik => exact (ih s).trans (ik s)

theorem perm_returns {u v : Script k} (h : u.Perm v) (j : Fin k) (s : Bool) :
    flip j (u++v) s = s := by
  rw [flip_join,flip_perm h,flip_decoded j v (flip j v s),flip_decoded j v s]
  cases flip j v false <;> cases s <;> rfl

def Clear (w : Script k) : Prop :=
  ∀ v : Script k, v.IsInfix w → v ≠ [] → ∃ j, flip j v false = true

theorem excludes {w : Script k} (h : Clear w) : ¬ ContainsAbelianSquare w := by
  rintro ⟨u,v,p,m,d⟩
  have n : u++v ≠ [] := by
    cases u with
    | nil => exact False.elim (p rfl)
    | cons a t => intro z; cases z
  obtain ⟨j,g⟩ := h _ d n
  exact Bool.noConfusion ((perm_returns m j false).symm.trans g)

/-- Only indices strictly below n are addressed. -/
def Below (n : Nat) (w : Script k) : Prop :=
  match w with
  | [] => True
  | i::z => i.val < n ∧ Below n z

theorem below_join (m : Nat) (a b : Script k) :
    Below m (a++b) ↔ Below m a ∧ Below m b := by
  induction a with
  | nil => exact ⟨fun h => ⟨True.intro,h⟩,fun h => h.2⟩
  | cons i a ih =>
    change (i.val < m ∧ Below m (a++b)) ↔ (i.val < m ∧ Below m a) ∧ Below m b
    exact ⟨fun h => ⟨⟨h.1,(ih.mp h.2).1⟩,(ih.mp h.2).2⟩,
      fun h => ⟨h.1.1,ih.mpr ⟨h.1.2,h.2⟩⟩⟩

theorem below_next {n : Nat} {a : Script k} (h : Below n a) : Below (n+1) a := by
  induction a with
  | nil => exact True.intro
  | cons i t ih =>
    change i.val < n ∧ Below n t at h
    exact And.intro (Nat.lt_succ_of_le (Nat.le_of_lt h.1)) (ih h.2)

theorem stays {a : Script k} {j : Fin k} (h : Below j.val a) (s : Bool) :
    flip j a s = s := by
  induction a with
  | nil => rfl
  | cons i t ih =>
    change i.val < j.val ∧ Below j.val t at h
    rw [flip,when_false (Nat.ne_of_lt h.1)]
    exact ih h.2

theorem steps_once {a b : Script k} {j : Fin k}
    (l : Below j.val a) (r : Below j.val b) (s : Bool) :
    flip j (a++(j::b)) s = !s := by
  rw [flip_join,stays l,flip,when_true (Eq.refl j.val),stays r]

theorem through_middle {a b v : Script k} {j : Fin k}
    (l : Below j.val a) (r : Below j.val b) (h : v.IsInfix (a++(j::b))) :
    v.IsInfix a ∨ v.IsInfix b ∨ flip j v false = true := by
  cases sections h with
  | inl g => exact Or.inl g
  | inr g =>
    right
    cases g with
    | inl p => exact Or.inl p
    | inr p =>
      obtain ⟨s,t,u,w,e,f,z⟩ := p
      rw [e] at l
      rw [f] at r
      rw [z]
      exact Or.inr (steps_once ((below_join _ _ _).mp l).2 ((below_join _ _ _).mp r).1 false)

theorem clear_join {a b : Script k} {i : Fin k}
    (l : Below i.val a) (r : Below i.val b) (u : Clear a) (v : Clear b) :
    Clear (a++(i::b)) := by
  intro t h n
  cases through_middle l r h with
  | inl e => exact u t e n
  | inr z =>
    cases z with
    | inl e => exact v t e n
    | inr e => exact ⟨i,e⟩

theorem prefix_in {v a b : List A} (h : v.IsInfix a) : v.IsInfix (a++b) := by
  obtain ⟨l,r,g⟩ := h
  exact ⟨l,r++b,(join (l++v) r b).symm.trans (congrArg (· ++ b) g)⟩

theorem tail_in {v a b : List A} (h : v.IsInfix b) : v.IsInfix (a++b) := by
  obtain ⟨l,r,g⟩ := h
  exact ⟨a++l,r,(congrArg (· ++ r) (join a l v)).trans
    ((join a (l++v) r).trans (congrArg (a ++ ·) g))⟩

theorem joined_free {a b : Script k} {i : Fin k}
    (l : Below i.val a) (r : Below i.val b) :
    (¬ ContainsAbelianSquare (a++(i::b))) ↔
       (¬ ContainsAbelianSquare a) ∧ (¬ ContainsAbelianSquare b) := by
  constructor
  · intro h
    constructor
    · rintro ⟨x,y,n,p,t⟩
      exact h ⟨x,y,n,p,prefix_in t⟩
    · rintro ⟨x,y,n,p,t⟩
      have e : (x++y).IsInfix ([i]++b) := tail_in t
      exact h ⟨x,y,n,p,tail_in e⟩
  · rintro ⟨u,v⟩ ⟨x,y,n,p,t⟩
    cases through_middle l r t with
    | inl e => exact u ⟨x,y,n,p,e⟩
    | inr z =>
      cases z with
      | inl e => exact v ⟨x,y,n,p,e⟩
      | inr e => exact Bool.noConfusion ((perm_returns p i false).symm.trans e)

theorem nothing : Clear ([] : Script k) := by
  rintro v ⟨a,b,h⟩ n
  rw [join] at h
  cases a with
  | cons _ _ => cases h
  | nil =>
    cases v with
    | cons _ _ => cases h
    | nil => exact False.elim (n rfl)

def reflect (k : Nat) : (n : Nat) → n ≤ k → Script k
  | 0,_ => []
  | n+1,h =>
    let w := reflect k n (Nat.le_of_lt h)
    w++(⟨n,h⟩::w)

theorem join_size (a b : Script k) (i : Fin k) :
    (a++(i::b)).length + 1 = (a.length + 1) + (b.length + 1) := by
  rw [length_sum,List.length_cons,Nat.add_assoc a.length 1 (b.length+1),Nat.add_comm 1 (b.length+1),Nat.add_assoc]

theorem reflected (k n : Nat) (h : n ≤ k) :
    Below n (reflect k n h) ∧ Clear (reflect k n h) ∧ (reflect k n h).length + 1 = 2^n := by
  induction n with
  | zero => exact ⟨True.intro,nothing,rfl⟩
  | succ n ih =>
    obtain ⟨l,a,b⟩ := ih (Nat.le_of_lt h)
    let i : Fin k := ⟨n,h⟩
    let w := reflect k n (Nat.le_of_lt h)
    change Below (n+1) (w++(i::w)) ∧ Clear (w++(i::w)) ∧ (w++(i::w)).length+1 = 2^(n+1)
    refine ⟨(below_join _ _ _).mpr ⟨below_next l,And.intro (Nat.lt_succ_self n) (below_next l)⟩,
      clear_join (i:=i) l l a a,?_⟩
    change w.length + 1 = 2^n at b
    rw [join_size,b,Nat.pow_succ,Nat.mul_two]

def itinerary (k : Nat) : Script k := reflect k k (Nat.le_refl k)

theorem itineraries (k : Nat) : Clear (itinerary k) ∧ (itinerary k).length+1 = 2^k :=
  (reflected k k (Nat.le_refl k)).2

theorem all_sizes (k : Nat) :
    ∃ w : List (Fin k), w.length = 2^k - 1 ∧ ¬ ContainsAbelianSquare w := by
  have h := itineraries k
  refine ⟨itinerary k,?_,excludes h.1⟩
  rw [← h.2]
  rfl

theorem original_shape :
    ¬ ∀ k : Nat, 2 ≤ k → ∀ w : List (Fin k), w.length = 2^k-1 → ContainsAbelianSquare w := by
  intro p
  obtain ⟨w,h,n⟩ := all_sizes 4
  exact n (p 4 (by decide) w h)

/- A list of observations is separated by the listed binary readings.
The same reading may occur several times in the list of tests. -/
variable {I : Type}

def In (x : A) (l : List A) : Prop :=
  match l with
  | [] => False
  | y::ys => x = y ∨ In x ys

def Apart (bit : I → A → Bool) (qs : List I) (x y : A) : Prop :=
  ∃ q, In q qs ∧ bit q x ≠ bit q y

def Separate (bit : I → A → Bool) (qs : List I) (l : List A) : Prop :=
  match l with
  | [] => True
  | x::xs => (∀ y, In y xs → Apart bit qs x y) ∧ Separate bit qs xs

def side (f : A → Bool) (v : Bool) (xs : List A) : List A :=
  match xs with
  | [] => []
  | x::t => if f x = v then x::side f v t else side f v t

theorem on_side {f : A → Bool} {v : Bool} {xs : List A} {x : A}
    (h : In x (side f v xs)) : In x xs ∧ f x = v := by
  induction xs with
  | nil => exact False.elim h
  | cons y ys ih =>
    rw [side] at h
    by_cases g : f y = v
    · rw [when_true g] at h
      cases (show x=y ∨ In x (side f v ys) from h) with
      | inl e => exact ⟨Or.inl e,(congrArg f e).trans g⟩
      | inr e => exact ⟨Or.inr (ih e).1,(ih e).2⟩
    · rw [when_false g] at h
      exact ⟨Or.inr (ih h).1,(ih h).2⟩

theorem sides_sum (f : A → Bool) (xs : List A) :
    (side f false xs).length + (side f true xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    rw [side,side]
    cases f x with
    | false =>
      change ((side f false t).length+1) + (side f true t).length = t.length+1
      rw [Nat.succ_add,ih]
    | true => exact congrArg Nat.succ ih

theorem separated_side {bit : I → A → Bool} {q : I} {qs : List I} {xs : List A}
    (h : Separate bit (q::qs) xs) (v : Bool) : Separate bit qs (side (bit q) v xs) := by
  induction xs with
  | nil => exact True.intro
  | cons x t ih =>
    change (∀ y, In y t → Apart bit (q::qs) x y) ∧ Separate bit (q::qs) t at h
    rw [side]
    by_cases e : bit q x = v
    · rw [when_true e]
      refine And.intro ?_ (ih h.2)
      intro y p
      obtain ⟨u,z⟩ := on_side p
      obtain ⟨i,f,g⟩ := h.1 y u
      cases (show i=q ∨ In i qs from f) with
      | inl a =>
        cases a
        exact False.elim (g (e.trans z.symm))
      | inr a => exact ⟨i,a,g⟩
    · rw [when_false e]
      exact ih h.2

theorem binary_capacity {bit : I → A → Bool} {qs : List I} {xs : List A}
    (h : Separate bit qs xs) : xs.length ≤ 2^qs.length := by
  induction qs generalizing xs with
  | nil =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons x t =>
      cases t with
      | nil => exact Nat.le_refl 1
      | cons y b =>
        rw [Separate] at h
        obtain ⟨i,f,_⟩ := h.1 y (Or.inl rfl)
        exact False.elim f
  | cons q qs ih =>
    rw [← sides_sum (bit q) xs,List.length_cons,Nat.pow_succ,Nat.mul_two]
    exact Nat.add_le_add (ih (separated_side h false)) (ih (separated_side h true))

def trace (a w : Script k) : List (Script k) :=
  match w with
  | [] => [a]
  | i::t => a :: trace (a++[i]) t

theorem record_count (a w : Script k) : (trace a w).length = w.length + 1 := by
  induction w generalizing a with
  | nil => rfl
  | cons i t ih => exact congrArg Nat.succ (ih _)

theorem is_record {a w u : Script k} (h : In u (trace a w)) :
    ∃ v t, a++v=u ∧ v++t=w := by
  induction w generalizing a with
  | nil =>
    cases (show u=a ∨ False from h) with
    | inl g => exact ⟨[],[],(done _).trans g.symm,rfl⟩
    | inr g => exact False.elim g
  | cons i r ih =>
    cases (show u=a ∨ In u (trace (a++[i]) r) from h) with
    | inl g => exact ⟨[],_,(done _).trans g.symm,rfl⟩
    | inr g =>
      obtain ⟨v,t,e,f⟩ := ih g
      exact ⟨i::v,t,(join _ [i] _).symm.trans e,congrArg (i::·) f⟩

def axes (k : Nat) : (m : Nat) → m ≤ k → List (Fin k)
  | 0,_ => []
  | m+1,h => ⟨m,h⟩::axes k m (Nat.le_of_lt h)

theorem axes_count (k m : Nat) (h : m ≤ k) : (axes k m h).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg Nat.succ (ih _)

theorem listed (i : Fin k) (m : Nat) (h : m ≤ k) (p : i.val < m) : In i (axes k m h) := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero _ p)
  | succ m ih =>
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ p) with
    | inl a => exact Or.inr (ih _ a)
    | inr a => exact Or.inl (Fin.ext a)

theorem change_iff (i : Fin k) (w : Script k) (s : Bool) :
    s ≠ flip i w s ↔ flip i w false = true := by
  rw [flip_decoded i w s]
  cases flip i w false with
  | false => exact ⟨fun h => False.elim (h rfl),fun h => Bool.noConfusion h⟩
  | true =>
    refine ⟨fun _ => rfl,?_⟩
    intro _ e
    change s = !s at e
    cases s <;> cases e

def bit (i : Fin k) (w : Script k) := flip i w false

theorem separate_prefixes {w : Script k} (g : Clear w) (a : Script k) :
    Separate bit (axes k k (Nat.le_refl k)) (trace a w) := by
  induction w generalizing a with
  | nil => exact And.intro (fun _ f => False.elim f) True.intro
  | cons i t ih =>
    rw [trace,Separate]
    constructor
    · intro u h
      obtain ⟨v,r,p,q⟩ := is_record h
      have f : (i::v).IsInfix (i::t) := ⟨[],r,congrArg (i::·) q⟩
      obtain ⟨j,d⟩ := g (i::v) f (by intro e; cases e)
      refine ⟨j,listed j _ _ j.isLt,?_⟩
      change flip j a false ≠ flip j u false
      rw [← p,join,flip_join]
      exact (change_iff _ (i::v) _).mpr d
    · apply ih
      exact fun v h => g v (tail_in (a:=[i]) h)

theorem length_bound {w : Script k} (h : Clear w) : w.length + 1 ≤ 2^k := by
  have p := binary_capacity (separate_prefixes h [])
  rw [record_count,axes_count] at p
  exact p

theorem optimum (k : Nat) :
    (∀ w : Script k, Clear w → w.length+1 ≤ 2^k) ∧
    ∃ w : Script k, Clear w ∧ w.length+1 = 2^k :=
  ⟨fun _ p => length_bound p,itinerary k,itineraries k⟩

/-- Check each cut without enumerating permutations. -/
def splits (xs : List A) (p : List A → List A → Bool) : Bool :=
  match xs with
  | [] => p [] []
  | a::r => p [] (a::r) && splits r (fun x y => p (a::x) y)

theorem take_both {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | cases h

theorem on_cut (l r : List A) (p : List A → List A → Bool) :
    splits (l++r) p = true → p l r = true := by
  induction l generalizing p with
  | nil =>
    intro h
    cases r with
    | nil => exact h
    | cons x r => exact (take_both h).1
  | cons x l ih =>
    intro h
    exact ih (fun i j => p (x::i) j) (take_both h).2

def some_on (v qs : Script k) : Bool :=
  match qs with
  | [] => false
  | j::t => flip j v false || some_on v t

theorem set_bit (v qs : Script k) (p : some_on v qs = true) :
    ∃ j, flip j v false = true := by
  induction qs with
  | nil => cases p
  | cons i u ih =>
    rw [some_on] at p
    cases h : flip i v false with
    | true => exact ⟨i,h⟩
    | false =>
      rw [h] at p
      exact ih p

def light (n : Nat) (h : n ≤ k) (w : Script k) :=
  splits w (fun _ s => splits s (fun v _ => v.isEmpty || some_on v (axes k n h)))

theorem light_sound (n : Nat) (h : n ≤ k) (w : Script k) (c : light n h w = true) : Clear w := by
  rintro v ⟨a,b,e⟩ z
  have p := (join _ _ _).symm.trans e
  unfold light at c
  rw [← p] at c
  have q := on_cut a (v++b) _ c
  have g : (v.isEmpty || some_on v (axes k n h)) = true := on_cut v b _ q
  cases v with
  | nil => exact False.elim (z rfl)
  | cons i t => exact set_bit _ (axes k n h) g

def tally (f : Fin k → Nat) (u : Script k) : Nat :=
  match u with
  | [] => 0
  | i::z => f i + tally f z

theorem tally_perm {u v : Script k} (h : u.Perm v) (f : Fin k → Nat) :
    tally f u = tally f v := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (f a + ·) ih
  | swap a b z => exact Nat.add_left_comm _ _ _
  | trans _ _ p q => exact p.trans q

def screen (f : Fin k → Nat) (w : Script k) :=
  splits w (fun _ s => splits s (fun u t =>
    splits t (fun v _ => u.isEmpty || !(decide (tally f u = tally f v)))))

theorem screen_sound (f : Fin k → Nat) (w : Script k) (c : screen f w = true) :
    ¬ ContainsAbelianSquare w := by
  rintro ⟨u,v,n,g,a,b,t⟩
  have p : w = a ++ (u ++ (v ++ b)) :=
    t.symm.trans ((join a (u++v) b).trans (congrArg (a++·) (join u v b)))
  unfold screen at c
  rw [p] at c
  have x := on_cut a _ _ c
  have y := on_cut u _ _ x
  have z : (u.isEmpty || !(decide (tally f u = tally f v))) = true := on_cut v b _ y
  have d := decide_eq_true (tally_perm g f)
  rw [d] at z
  cases u with
  | nil => exact n rfl
  | cons i t => cases z

def initial (h : 4 ≤ k) : Script k :=
  let a : Fin k := ⟨0,Nat.lt_of_lt_of_le (by decide : 0 < 4) h⟩
  let b : Fin k := ⟨1,Nat.lt_of_lt_of_le (by decide : 1 < 4) h⟩
  let c : Fin k := ⟨2,Nat.lt_of_lt_of_le (by decide : 2 < 4) h⟩
  let d : Fin k := ⟨3,h⟩
  [a,b,a,c,a,b,a,d,a,b,a,c,b,a,b]

def further (h : 4 ≤ k) : Script k := initial h ++ [⟨3,h⟩]

def recode {m : Nat} (f : Fin k → Fin m) (w : Script k) : Script m :=
  match w with
  | [] => []
  | i::t => f i :: recode f t

theorem recode_join {m : Nat} (f : Fin k → Fin m) (a b : Script k) :
    recode f (a++b) = recode f a ++ recode f b := by
  induction a with
  | nil => rfl
  | cons i t ih => exact congrArg (f i::·) ih

theorem recode_perm {m : Nat} (f : Fin k → Fin m) {a b : Script k} (h : a.Perm b) :
    (recode f a).Perm (recode f b) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons i _ ih => exact List.Perm.cons (f i) ih
  | swap x y t => exact List.Perm.swap (f x) (f y) (recode f t)
  | trans _ _ ih ik => exact List.Perm.trans ih ik

theorem recode_square {m : Nat} (f : Fin k → Fin m) {w : Script k} (h : ContainsAbelianSquare w) :
    ContainsAbelianSquare (recode f w) := by
  obtain ⟨u,v,n,p,a,b,t⟩ := h
  refine ⟨recode f u,recode f v,?_,recode_perm f p,recode f a,recode f b,?_⟩
  · cases u with
    | nil => exact False.elim (n rfl)
    | cons i t => intro h;cases h
  · rw [← recode_join,← recode_join,← recode_join,t]

def first_four (i : Fin k) : Fin 4 :=
  if h : i.val < 4 then ⟨i.val,h⟩ else ⟨0,by decide⟩

theorem initial_clear : Clear (initial (Nat.le_refl 4)) := by
  apply light_sound 4 (Nat.le_refl 4)
  decide +kernel

theorem four_safe : ¬ ContainsAbelianSquare (further (Nat.le_refl 4)) := by
  apply screen_sound (fun i => 16^i.val)
  decide +kernel

theorem extra_safe (h : 4 ≤ k) : ¬ ContainsAbelianSquare (further h) := by
  intro b
  have e : recode first_four (further h) = further (Nat.le_refl 4) := rfl
  exact four_safe (e ▸ recode_square first_four b)

theorem limits_of_test :
    Clear (initial (Nat.le_refl 4)) ∧ ¬ Clear (further (Nat.le_refl 4)) ∧
    ¬ ContainsAbelianSquare (further (Nat.le_refl 4)) := by
  refine ⟨initial_clear,?_,extra_safe _⟩
  intro h
  exact (by decide : ¬ 17 ≤ 2^4) (length_bound h)

theorem further_below (h : 4 ≤ k) : Below 4 (further h) :=
  ⟨(by decide : 0 < 4),(by decide : 1 < 4),(by decide : 0 < 4),(by decide : 2 < 4),(by decide : 0 < 4),(by decide : 1 < 4),(by decide : 0 < 4),(by decide : 3 < 4),(by decide : 0 < 4),(by decide : 1 < 4),(by decide : 0 < 4),(by decide : 2 < 4),(by decide : 1 < 4),(by decide : 0 < 4),(by decide : 1 < 4),(by decide : 3 < 4),True.intro⟩

def expandFromFour (k : Nat) : (m : Nat) → 4+m ≤ k → Script k
  | 0,h => further h
  | m+1,h =>
    let w := expandFromFour k m (Nat.le_of_lt h)
    w++(⟨4+m,h⟩::w)

theorem twice_on_right (a b : Nat) : a*(b*2) = a*b+a*b := by
  rw [Nat.mul_two]
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.succ_add]
    change a * (b+b+1+1) = a * (b+1) + a * (b+1)
    rw [Nat.mul_succ a (b+b+1),Nat.mul_succ a (b+b),ih,Nat.mul_succ a b,
        ← Nat.add_assoc (a*b+a) (a*b) a,Nat.add_right_comm (a*b) (a*b) a]

theorem extend_and_count (k m : Nat) (h : 4+m ≤ k) :
    Below (4+m) (expandFromFour k m h) ∧ ¬ ContainsAbelianSquare (expandFromFour k m h) ∧
    (expandFromFour k m h).length + 1 = 17 * 2^m := by
  induction m with
  | zero => exact ⟨further_below _,extra_safe _,rfl⟩
  | succ m ih =>
    obtain ⟨l,a,b⟩ := ih (Nat.le_of_lt h)
    let i : Fin k := ⟨4+m,h⟩
    let w := expandFromFour k m (Nat.le_of_lt h)
    change Below (4+m+1) (w++(i::w)) ∧ ¬ ContainsAbelianSquare (w++(i::w)) ∧
      (w++(i::w)).length+1 = 17*2^(m+1)
    refine ⟨(below_join _ _ _).mpr ⟨below_next l,And.intro (Nat.lt_succ_self _) (below_next l)⟩,
      (joined_free (i:=i) l l).mpr ⟨a,a⟩,?_⟩
    change w.length + 1 = 17*2^m at b
    rw [join_size,b,Nat.pow_succ,twice_on_right]

/- The two rails are observed in their original units.
   No order, subtraction or division by two is part of the balance law. -/
abbrev Pairing (A : Type) := A × A

def turn (p : Pairing A) : Pairing A := (p.2,p.1)

theorem twice_turn (p : Pairing A) : turn (turn p) = p := rfl

def Balance (add : A → A → A) (p q : Pairing A) : Prop :=
  add p.1 p.2 = add q.1 q.2 ∧ add p.1 q.1 = add p.2 q.2

structure Commuting (add : A → A → A) : Prop where
  commute : ∀ a b, add a b = add b a
  group : ∀ a b c, add (add a b) c = add a (add b c)

def Cancel (add : A → A → A) : Prop :=
  ∀ c a b, add c a = add c b → a = b

def Halves (add : A → A → A) : Prop :=
  ∀ a b, add a a = add b b → a = b

structure Faithful (add : A → A → A) : Prop extends Commuting add where
  cancel : Cancel add
  halves : Halves add

variable {add : A → A → A}

theorem follows (h : Commuting add) (p : Pairing A) : Balance add p (turn p) :=
  ⟨h.commute _ _,h.commute _ _⟩

theorem solve (h : Faithful add) {p q : Pairing A} (e : Balance add p q) :
    q = turn p := by
  have g : add q.1 q.1 = add p.2 p.2 := by
    apply h.cancel p.1
    calc
      add p.1 (add q.1 q.1) = add (add p.1 q.1) q.1 := (h.group _ _ _).symm
      _ = add (add p.2 q.2) q.1 := congrArg (fun x => add x q.1) e.2
      _ = add p.2 (add q.2 q.1) := h.group _ _ _
      _ = add (add q.1 q.2) p.2 := by rw [h.commute q.2 q.1,h.commute p.2]
      _ = add (add p.1 p.2) p.2 := congrArg (fun x => add x p.2) e.1.symm
      _ = add p.1 (add p.2 p.2) := h.group _ _ _
  have f := h.halves _ _ g
  have s : q.2 = p.1 := by
    apply h.cancel p.2
    exact (congrArg (fun x => add x q.2) f.symm).trans (e.1.symm.trans (h.commute _ _))
  exact Prod.ext f s

theorem unique_exchange (h : Faithful add) (p q : Pairing A) :
    Balance add p q ↔ q = turn p :=
  ⟨solve h,fun e => e.symm ▸ follows h.toCommuting p⟩

theorem governing (h : Commuting add) :
    (∀ p q, Balance add p q ↔ q = turn p) ↔ Cancel add ∧ Halves add := by
  constructor
  · intro j
    constructor
    · intro c a b e
      have m := (j (c,a) (b,c)).mp ⟨e.trans (h.commute _ _),e.symm.trans (h.commute _ _)⟩
      exact (congrArg Prod.fst m).symm
    · intro a b e
      have m := (j (a,a) (b,b)).mp ⟨e,rfl⟩
      exact (congrArg Prod.fst m).symm
  · intro g
    exact unique_exchange ⟨h,g.1,g.2⟩

theorem erase_left (c a b : Nat) (e : c+a=c+b) : a=b := by
  induction c with
  | zero =>
    rw [Nat.zero_add,Nat.zero_add] at e
    exact e
  | succ c ih =>
    rw [Nat.succ_add,Nat.succ_add] at e
    exact ih (Nat.succ.inj e)

theorem twice_injective (a b : Nat) (h : a+a=b+b) : a=b := by
  cases Nat.lt_or_ge a b with
  | inl p => exact False.elim (Nat.ne_of_lt (Nat.add_lt_add p p) h)
  | inr p =>
    cases Nat.lt_or_eq_of_le p with
    | inl z => exact False.elim (Nat.ne_of_lt (Nat.add_lt_add z z) h.symm)
    | inr z => exact z.symm

theorem natural_amounts : Faithful (fun a b : Nat => a+b) :=
  ⟨⟨Nat.add_comm,Nat.add_assoc⟩,erase_left,twice_injective⟩

theorem conservation_alone : ∃ p q : Pairing Nat, p.1+p.2=q.1+q.2 ∧ q≠turn p :=
  ⟨(0,1),(0,1),rfl,fun e => Nat.noConfusion (show 0=1 from congrArg Prod.fst e)⟩

theorem ambiguous_word :
    let n : UInt64 := 9223372036854775808
    Balance (fun x y : UInt64 => x+y) (0,0) (n,n) ∧ (n,n) ≠ turn ((0,0) : Pairing UInt64) := by
  intro n
  exact ⟨⟨by decide,rfl⟩,fun e => (by decide : (9223372036854775808:UInt64) ≠ 0) (congrArg Prod.fst e)⟩

def orient (b : Bool) (x : Pairing A) := if b then turn x else x

theorem parallel (p : Pairing A) (b : Bool) : orient (!b) p = turn (orient b p) := by
  cases b <;> rfl

theorem compose_direction (p : Pairing A) (j : Fin k) (v : Script k) (b : Bool) :
    orient (flip j v b) p = orient (flip j v false) (orient b p) := by
  rw [flip_decoded j v b]
  cases flip j v false <;> cases b <;> rfl

abbrev Rails (k : Nat) (A : Type) := Script k → Fin k → Pairing A

def Route (add : A → A → A) (s : Rails k A) : Prop :=
  ∀ w i j, (i.val = j.val → Balance add (s w j) (s (w++[i]) j)) ∧
    (i.val ≠ j.val → s (w++[i]) j = s w j)

theorem field_step (h : Faithful add) {s : Rails k A} (g : Route add s)
    (w : Script k) (i j : Fin k) :
    s (w++[i]) j = if i.val = j.val then turn (s w j) else s w j := by
  by_cases e : i.val = j.val
  · rw [when_true e]
    exact solve h ((g w i j).1 e)
  · rw [when_false e]
    exact (g w i j).2 e

theorem all_steps (h : Faithful add) {s : Rails k A} (g : Route add s)
    (w v : Script k) (j : Fin k) :
    s (w++v) j = orient (flip j v false) (s w j) := by
  induction v generalizing w with
  | nil => rw [done]; rfl
  | cons i t ih =>
    change s (w++([i]++t)) j = _
    rw [← join,ih,field_step h g,flip,compose_direction (s w j) j t]
    by_cases e : i.val = j.val
    · rw [when_true e,when_true e]
      rfl
    · rw [when_false e,when_false e]
      rfl

theorem global_iff (h : Faithful add) (s : Rails k A) :
    Route add s ↔ ∀ w v j, s (w++v) j = orient (flip j v false) (s w j) := by
  refine ⟨fun g => all_steps h g,?_⟩
  intro t w i j
  have m := t w [i] j
  rw [flip] at m
  constructor
  · intro e
    rw [when_true e] at m
    exact (unique_exchange h _ _).mpr m
  · intro e
    rw [when_false e] at m
    exact m

theorem conserved (h : Faithful add) {s : Rails k A} (g : Route add s)
    (w v : Script k) (j : Fin k) :
    add (s w j).1 (s w j).2 = add (s (w++v) j).1 (s (w++v) j).2 := by
  rw [all_steps h g]
  cases flip j v false with
  | false => rfl
  | true => exact h.commute _ _

theorem repeat_returns (h : Faithful add) {s : Rails k A} (g : Route add s)
    (w u v : Script k) (e : u.Perm v) (j : Fin k) :
    s (w++(u++v)) j = s w j := by
  rw [all_steps h g,perm_returns e]
  rfl

theorem swap_back (h : Faithful add) {s : Rails k A} (g : Route add s) (w v : Script k) (j : Fin k) :
    s (w++(v++v)) j = s w j := by
  apply repeat_returns h g
  induction v with
  | nil => exact List.Perm.nil
  | cons x v ih => exact List.Perm.cons _ ih

/- Reading a clock by looking only at the two ends of the run. -/
def backward (a : List A) : List A :=
  match a with
  | [] => []
  | i::t => backward t ++ [i]

theorem backward_join (u v : List A) : backward (u++v) = backward v ++ backward u := by
  induction u with
  | nil => exact (done _).symm
  | cons i t ih =>
    change backward (t++v) ++ [i] = backward v ++ (backward t ++ [i])
    rw [ih,join]

theorem same_length (u : List A) : (backward u).length = u.length := by
  induction u with
  | nil => rfl
  | cons i t ih =>
    rw [backward,length_sum,ih]
    rfl

theorem same_parity (j : Fin k) (v : Script k) (s : Bool) :
    flip j (backward v) s = flip j v s := by
  induction v generalizing s with
  | nil => rfl
  | cons i t ih =>
    rw [backward,flip_join,ih,flip,flip,flip]
    by_cases h : i.val = j.val
    · rw [when_true h,when_true h,flip_not]
    · rw [when_false h,when_false h]

theorem palindrome (k n : Nat) (h : n ≤ k) :
    backward (reflect k n h) = reflect k n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let w := reflect k n (Nat.le_of_lt h)
    let i : Fin k := ⟨n,h⟩
    change backward (w++(i::w)) = w++(i::w)
    have g : backward w = w := ih _
    rw [backward_join,backward,g,join]
    rfl

def last : Nat → Nat
  | 0 => 0
  | n+1 => last n + 1 + last n

theorem count_last (n : Nat) : last n + 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [last,Nat.add_assoc (last n+1),ih,Nat.pow_succ,Nat.mul_two]

theorem full_length (k n : Nat) (h : n ≤ k) : (reflect k n h).length = last n :=
  Nat.succ.inj ((reflected k n h).2.2.trans (count_last n).symm)

theorem take_away (x y : Nat) : (x+y)-y=x := by
  induction y with
  | zero => rfl
  | succ y ih => exact (Nat.succ_sub_succ_eq_sub ..).trans ih

theorem missing {r s : Nat} (h : r ≤ s) : (s-r)+r=s := by
  obtain ⟨a,e⟩ := Nat.le.dest h
  rw [← e,Nat.add_comm r a,take_away]

def stamp (b : Fin k → Bool) : (n : Nat) → n ≤ k → Nat
  | 0,_ => 0
  | n+1,h =>
    let z := stamp b n (Nat.le_of_lt h)
    if b ⟨n,h⟩ then last (n+1)-z else z

theorem last_grows (n : Nat) : last n < last (n+1) :=
  Nat.le_add_right (last n+1) (last n)

theorem last_mono {m n : Nat} (h : m≤n) : last m ≤ last n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (Nat.le_of_lt (last_grows _))

theorem stamp_bound (b : Fin k → Bool) (n : Nat) (h : n≤k) : stamp b n h ≤ last n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [stamp]
    split
    · exact Nat.sub_le _ _
    · exact Nat.le_trans (ih _) (Nat.le_of_lt (last_grows _))

theorem stamp_respects {a b : Fin k → Bool} (n : Nat) (h : n ≤ k)
    (e : ∀ i, i.val < n → a i = b i) : stamp a n h = stamp b n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have g := ih (Nat.le_of_lt h) (fun i t => e i (Nat.lt_succ_of_le (Nat.le_of_lt t)))
    rw [stamp,stamp,g,e ⟨n,h⟩ (Nat.lt_succ_self n)]

def switches (a : Script k) (i : Fin k) := flip i a false

theorem middle_bit {n : Nat} (h : n+1 ≤ k) {u v : Script k}
    (p : u++v = reflect k n (Nat.le_of_lt h)) :
    switches (reflect k n (Nat.le_of_lt h) ++ (⟨n,h⟩::u)) ⟨n,h⟩ = true := by
  have b := (reflected k n (Nat.le_of_lt h)).1
  have e := b
  rw [← p] at e
  exact steps_once (j:=⟨n,h⟩) b ((below_join _ _ _).mp e).1 false

theorem lower_bits {n : Nat} (h : n+1 ≤ k) {u v : Script k}
    (p : u++v = reflect k n (Nat.le_of_lt h)) (j : Fin k) (lt : j.val<n) :
    switches (reflect k n (Nat.le_of_lt h) ++ (⟨n,h⟩::u)) j = switches (backward v) j := by
  have f : (⟨n,h⟩ : Fin k).val ≠ j.val := (Nat.ne_of_lt lt).symm
  unfold switches
  rw [← p,flip_join,flip,when_false f,same_parity]
  have z : flip j (u++v) false = flip j (v++u) false := by
    rw [flip_join,flip_join,flip_decoded j v (flip j u false),flip_decoded j u (flip j v false)]
    cases flip j u false <;> cases flip j v false <;> rfl
  rw [z,flip_join]
  exact ((flip_join j u u (flip j v false)).symm.trans
    (perm_returns (List.Perm.refl u) j _))

theorem decode_prefix {n : Nat} (h : n ≤ k) (a b : Script k) (p : a++b = reflect k n h) :
    stamp (switches a) n h = a.length := by
  induction n generalizing a b with
  | zero =>
    cases a with
    | nil => rfl
    | cons x t => cases p
  | succ n ih =>
    let l := Nat.le_of_lt h
    let i : Fin k := ⟨n,h⟩
    let w := reflect k n l
    change a++b=w++(i::w) at p
    rw [stamp]
    cases cut p with
    | inl c =>
      obtain ⟨t,g,_⟩ := c
      have low : Below n w := (reflected k n l).1
      rw [g] at low
      have e : switches a i = false := stays ((below_join _ _ _).mp low).1 false
      rw [show (⟨n,h⟩ : Fin k) = i from rfl, e]
      exact ih l a t g.symm
    | inr c =>
      obtain ⟨x,u,g,e⟩ := c
      have eq := List.cons.inj e
      have split : u++b=w := eq.2.symm
      have left : a = w++(i::u) := g.trans (congrArg (fun y => w++(y::u)) eq.1.symm)
      have top : switches a i = true := left.symm ▸ middle_bit h split
      have lower : stamp (switches a) n l = stamp (switches (backward b)) n l := by
        apply stamp_respects
        intro j lt
        rw [left]
        exact lower_bits h split j lt
      have right : backward b ++ backward u = w :=
        (backward_join u b).symm.trans ((congrArg backward split).trans (palindrome k n l))
      have span : a.length + b.length = last (n+1) :=
        (length_sum _ _).symm.trans ((congrArg List.length p).trans (full_length k _ h))
      have t := ih l _ _ right
      rw [same_length] at t
      have ok : switches a ⟨n,h⟩ = true := top
      rw [when_true ok,lower,t,← span,take_away]

theorem decode_itinerary (a b : Script k) (p : a++b=itinerary k) :
    stamp (switches a) k (Nat.le_refl k) = a.length := decode_prefix _ _ _ p

/- Only the first rail of each enabled pair is read. -/
def Used (i : Fin k) (w : Script k) : Prop := ∃ a b, a++(i::b)=w

def Readable (s : Rails k A) (enabled : Fin k → Prop) (w : Script k) : Prop :=
  ∀ a v b : Script k, (a++v)++b=w → v≠[] →
    ∃ j, enabled j ∧ (s a j).1 ≠ (s (a++v) j).1

def Prepared (s : Rails k A) (enabled : Fin k → Prop) (w : Script k) : Prop :=
  ∀ i, Used i w → enabled i ∧ (s [] i).1 ≠ (s [] i).2

theorem used_by_flip {i : Fin k} {v : Script k} (h : flip i v false = true) : Used i v := by
  induction v with
  | nil => cases h
  | cons j a ih =>
    by_cases g : j.val = i.val
    · exact ⟨[],a,congrArg (· :: a) (Fin.ext g.symm)⟩
    · rw [flip,when_false g] at h
      obtain ⟨x,y,p⟩ := ih h
      exact ⟨j::x,y,congrArg (j::·) p⟩

theorem used_in {i : Fin k} {a v b : Script k} (h : Used i v) : Used i ((a++v)++b) := by
  obtain ⟨x,y,g⟩ := h
  refine ⟨a++x,y++b,?_⟩
  rw [← g,join,join a,join x]
  rfl

theorem in_itinerary (i : Fin k) : Used i (itinerary k) := by
  have p : ∀ n (h : n≤k), i.val<n → Used i (reflect k n h) := by
    intro n h lt
    induction n with
    | zero => exact False.elim (Nat.not_lt_zero _ lt)
    | succ n ih =>
      let w := reflect k n (Nat.le_of_lt h)
      let j : Fin k := ⟨n,h⟩
      change Used i (w++(j::w))
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with
      | inl t => exact used_in (a:=[]) (v:=w) (b:=j::w) (ih (Nat.le_of_lt h) t)
      | inr e => exact ⟨w,w,congrArg (fun y => w++(y::w)) (Fin.ext e)⟩
  exact p k _ i.isLt

theorem separated_start (h : Faithful add) {s : Rails k A} (g : Route add s)
    (w : Script k) (i : Fin k) :
    (s w i).1 ≠ (s w i).2 ↔ (s [] i).1 ≠ (s [] i).2 := by
  have t : s w i = orient (flip i w false) (s [] i) := all_steps h g [] w i
  rw [t]
  cases flip i w false with
  | false => exact Iff.rfl
  | true => exact ⟨fun m e => m e.symm,fun m e => m e.symm⟩

theorem shown (h : Faithful add) {s : Rails k A} (g : Route add s)
    (a v : Script k) (i : Fin k) :
    (s a i).1 ≠ (s (a++v) i).1 ↔ flip i v false = true ∧ (s [] i).1 ≠ (s [] i).2 := by
  rw [all_steps h g]
  cases flip i v false with
  | true => exact ⟨fun e => ⟨rfl,(separated_start h g a i).mp e⟩,fun e => (separated_start h g a i).mpr e.2⟩
  | false => exact ⟨fun e => False.elim (e rfl),fun e => Bool.noConfusion e.1⟩

theorem readable_iff (h : Faithful add) {s : Rails k A} (g : Route add s)
    (enabled : Fin k → Prop) (w : Script k) :
    Readable s enabled w ↔ Clear w ∧ Prepared s enabled w := by
  constructor
  · intro r
    constructor
    · rintro v ⟨a,b,e⟩ n
      obtain ⟨j,_,f⟩ := r a v b e n
      exact ⟨j,((shown h g a v j).mp f).1⟩
    · rintro i ⟨a,b,e⟩
      have u : (a++[i])++b=w := (join _ _ _).trans e
      obtain ⟨j,z,f⟩ := r a [i] b u (by intro v; cases v)
      obtain ⟨q,d⟩ := (shown h g a [i] j).mp f
      by_cases t : i.val = j.val
      · have u := Fin.ext t
        cases u
        exact ⟨z,d⟩
      · rw [flip,when_false t] at q
        cases q
  · rintro ⟨c,p⟩ a v b e n
    obtain ⟨j,f⟩ := c v ⟨a,b,e⟩ n
    have u : Used j w := e ▸ used_in (a:=a) (b:=b) (used_by_flip f)
    have r := p j u
    exact ⟨j,r.1,(shown h g a v j).mpr ⟨f,r.2⟩⟩

theorem every_pair (h : Faithful add) {s : Rails k A} (g : Route add s)
    (enabled : Fin k → Prop) :
    Readable s enabled (itinerary k) ↔ ∀ i, enabled i ∧ (s [] i).1 ≠ (s [] i).2 :=
  (readable_iff h g enabled _).trans
    ⟨fun v i => v.2 i (in_itinerary i),fun v => ⟨(itineraries _).1,fun i _ => v i⟩⟩

theorem readable_word (h : Faithful add) {s : Rails k A} (g : Route add s)
    {enabled : Fin k → Prop} {w : Script k} (d : Readable s enabled w) :
    w.length+1 ≤ 2^k ∧ ¬ ContainsAbelianSquare w := by
  have r := ((readable_iff h g enabled w).mp d).1
  exact ⟨length_bound r,excludes r⟩

theorem no_shortcut (h : Faithful add) {s : Rails k A} (g : Route add s) (j : Fin k) :
    ¬ Readable s (fun i => i ≠ j) (itinerary k) :=
  fun p => (((every_pair h g _).mp p) j).1 rfl

theorem at_each_date (w : Script k) (t : Nat) (p : t ≤ w.length) :
    ∃ a b : Script k, a ++ b = w ∧ a.length=t := by
  induction w generalizing t with
  | nil => exact ⟨[],[],rfl,(Nat.eq_zero_of_le_zero p).symm⟩
  | cons i w ih =>
    cases t with
    | zero => exact ⟨[],i::w,rfl,rfl⟩
    | succ t =>
      obtain ⟨a,b,e,f⟩ := ih t (Nat.le_of_succ_le_succ p)
      exact ⟨i::a,b,congrArg (i::·) e,congrArg Nat.succ f⟩

theorem equal_cuts {a b c d : List A} (p : a++b=c++d) (e : a.length=c.length) : a=c := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => rfl
    | cons j c => cases e
  | cons i a ih =>
    cases c with
    | nil => cases e
    | cons j c =>
      have q := List.cons.inj p
      cases q.1
      exact congrArg (i::·) (ih q.2 (Nat.succ.inj e))

theorem unique_read (h : Faithful add) {s : Rails k A} (g : Route add s)
    (diff : ∀ i, (s [] i).1 ≠ (s [] i).2)
    {a b c d : Script k} (p : a++b=itinerary k) (r : c++d=itinerary k) :
    (∀ i, (s a i).1 = (s c i).1) ↔ a=c := by
  constructor
  · intro z
    have same : ∀ i, switches a i = switches c i := by
      intro i
      have e : (orient (switches a i) (s [] i)).1 = (orient (switches c i) (s [] i)).1 :=
        (congrArg Prod.fst (all_steps h g [] a i).symm).trans
          ((z i).trans (congrArg Prod.fst (all_steps h g [] c i)))
      generalize switches a i = u at *
      generalize switches c i = v at *
      cases u <;> cases v <;> first | rfl | exact False.elim (diff i e) |
        exact False.elim (diff i e.symm)
    exact equal_cuts (p.trans r.symm) ((decode_itinerary a b p).symm.trans
      ((stamp_respects k _ (fun i _ => same i)).trans (decode_itinerary c d r)))
  · intro e i
    rw [e]

/- The word device reads and returns only unsigned quantities. -/
abbrev U := UInt64

def gap (x y : U) : U :=
  if x < y then y-x else x-y

def spend (x y : U) : U :=
  if x < y then x + (y-x) else x - (x-y)

def switch (tag lane x y : U) : U :=
  if tag < lane then x else if lane < tag then x else spend x y

def changes (x y : U) : U :=
  if x < y then 1 else if y < x then 1 else 0

def accepts (x y current : U) : U :=
  if changes x y < 1 then 0 else
    if changes x current < 1 then 1 else if changes y current < 1 then 1 else 0

def ready (edge : U) : U :=
  if edge < 9223372036854775808 then 1 else 0

def extend (edge : U) : U :=
  if edge < 9223372036854775808 then edge+edge+1 else edge

def reflectAt (edge code : U) : U :=
  if edge < code then code else edge-code

def advance (edge code x current : U) : U :=
  if ready edge < 1 then code else
    if changes x current < 1 then code else reflectAt (extend edge) code

def valid (latch edge code x y current : U) : U :=
  if latch < 1 then 0 else if edge < code then 0 else
    if ready edge < 1 then 0 else accepts x y current

abbrev limit : Nat := 18446744073709551616
abbrev half : Nat := 9223372036854775808

theorem positive_range : 0 < limit := by decide
theorem range (w : U) : w.toNat < limit := UInt64.toNat_lt w

theorem exact_add {a b : U} (p : a.toNat+b.toNat < limit) :
    (a+b).toNat = a.toNat+b.toNat := WordRecoveryBasis.modSmall p

theorem exact_sub {a b : U} (h : b.toNat ≤ a.toNat) :
    (a-b).toNat = a.toNat-b.toNat := by
  change (limit-b.toNat+a.toNat)%limit=_
  have e : limit-b.toNat+a.toNat = (a.toNat-b.toNat)+limit :=
    calc
      _ = limit-b.toNat+((a.toNat-b.toNat)+b.toNat) :=
        congrArg (fun x => limit-b.toNat+x) (missing h).symm
      _ = _ := by
        rw [← Nat.add_assoc,Nat.add_right_comm,missing (Nat.le_of_lt (range b)),Nat.add_comm]
  rw [e,WordRecoveryBasis.period _ _ positive_range]
  exact WordRecoveryBasis.modSmall (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (range a))

theorem close_gap {a b : U} (h : a.toNat ≤ b.toNat) :
    a.toNat + (b-a).toNat = b.toNat ∧ (a+(b-a)).toNat = b.toNat := by
  have g : a.toNat + (b-a).toNat = b.toNat := by
    rw [exact_sub h,Nat.add_comm,missing h]
  exact ⟨g,(exact_add (g.symm ▸ range b)).trans g⟩

theorem spend_gap {a b : U} (h : b.toNat ≤ a.toNat) :
    (a-b).toNat + b.toNat = a.toNat ∧ (a-(a-b)).toNat = b.toNat := by
  have g : (a-b).toNat + b.toNat = a.toNat := (congrArg (· + b.toNat) (exact_sub h)).trans (missing h)
  refine ⟨g,?_⟩
  have z : (a-b).toNat ≤ a.toNat := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq g)
  rw [exact_sub z,← g,Nat.add_comm,take_away]

theorem paid (a b : U) :
    (spend a b).toNat=b.toNat ∧
     ((a.toNat ≤ b.toNat ∧ a.toNat+(gap a b).toNat=b.toNat) ∨
      (b.toNat ≤ a.toNat ∧ b.toNat+(gap a b).toNat=a.toNat)) := by
  unfold spend gap
  by_cases e : a < b
  · have l : a.toNat ≤ b.toNat := Nat.le_of_lt e
    rw [when_true e,when_true e]
    exact ⟨(close_gap l).2,Or.inl ⟨l,(close_gap l).1⟩⟩
  · have l : b.toNat ≤ a.toNat := Nat.le_of_not_gt e
    rw [when_false e,when_false e]
    exact ⟨(spend_gap l).2,Or.inr ⟨l,(Nat.add_comm _ _).trans (spend_gap l).1⟩⟩

theorem moves (tag lane x y : U) :
    switch tag lane x y = if tag = lane then y else x := by
  unfold switch
  by_cases e : tag < lane
  · rw [when_true e,when_false (show tag≠lane from fun r =>
      Nat.ne_of_lt (show tag.toNat<lane.toNat from e) (congrArg UInt64.toNat r))]
  · rw [when_false e]
    by_cases f : lane < tag
    · rw [when_true f,when_false (show tag≠lane from fun r =>
        Nat.ne_of_lt (show lane.toNat<tag.toNat from f) (congrArg UInt64.toNat r.symm))]
    · have a : tag = lane := UInt64.toNat_inj.mp (Nat.le_antisymm (Nat.le_of_not_gt f) (Nat.le_of_not_gt e))
      rw [when_false f,when_true a]
      exact UInt64.toNat_inj.mp (paid _ _).1

theorem changed (a b : U) : changes a b = if a=b then (0 : U) else 1 := by
  have e := moves a b 1 0
  unfold switch at e
  have k : spend 1 0 = 0 := UInt64.toNat_inj.mp (paid _ _).1
  rw [k] at e
  exact e

theorem change_bit (a b : U) : (changes a b < 1) ↔ a=b := by
  rw [changed]
  by_cases e : a=b
  · rw [when_true e]
    exact ⟨fun _ => e,fun _ => by decide⟩
  · rw [when_false e]
    exact ⟨fun h => False.elim ((by decide : ¬ (1:U)<1) h),fun h => False.elim (e h)⟩

theorem data_check (x y r : U) :
    accepts x y r = 1 ↔ x≠y ∧ (r=x ∨ r=y) := by
  unfold accepts
  by_cases e : changes x y < 1
  · rw [when_true e]
    exact ⟨fun g => False.elim ((by decide : (0:U)≠1) g),fun g => False.elim (g.1 ((change_bit _ _).mp e))⟩
  · rw [when_false e]
    have a : x≠y := fun t => e ((change_bit _ _).mpr t)
    by_cases f : changes x r < 1
    · rw [when_true f]
      exact ⟨fun _ => ⟨a,Or.inl ((change_bit _ _).mp f).symm⟩,fun _ => rfl⟩
    · rw [when_false f]
      by_cases g : changes y r < 1
      · rw [when_true g]
        exact ⟨fun _ => ⟨a,Or.inr ((change_bit _ _).mp g).symm⟩,fun _ => rfl⟩
      · rw [when_false g]
        constructor
        · intro z;exact False.elim ((by decide : (0:U)≠1) z)
        · intro z
          cases z.2 with
          | inl t => exact False.elim (f ((change_bit _ _).mpr t.symm))
          | inr t => exact False.elim (g ((change_bit _ _).mpr t.symm))

theorem valid_iff (p e z x y r : U) :
    valid p e z x y r = 1 ↔ ¬ p<1 ∧ z.toNat≤e.toNat ∧ e.toNat<half ∧ x≠y ∧ (r=x ∨ r=y) := by
  unfold valid
  refine ⟨fun h => ?_,fun h => ?_⟩
  · by_cases s : p<1
    · rw [when_true s] at h; exact False.elim ((by decide : (0:U)≠1) h)
    rw [when_false s] at h
    by_cases t : e<z
    · rw [when_true t] at h; exact False.elim ((by decide : (0:U)≠1) h)
    rw [when_false t] at h
    by_cases f : e < 9223372036854775808
    · rw [ready,when_true f,when_false (by decide : ¬(1:U)<1)] at h
      exact ⟨s,Nat.le_of_not_gt t,f,(data_check _ _ _).mp h⟩
    rw [ready,when_false f,when_true (by decide : (0:U)<1)] at h
    exact False.elim ((by decide : (0:U)≠1) h)
  · have a : ¬ e<z := Nat.not_lt_of_ge h.2.1
    have b : e < 9223372036854775808 := h.2.2.1
    rw [when_false h.1,when_false a,ready,when_true b,when_false (by decide : ¬(1:U)<1)]
    exact (data_check _ _ _).mpr h.2.2.2

theorem first_edge {e : U} (h : e.toNat < half) :
    (extend e).toNat = e.toNat+1+e.toNat := by
  have t : e < 9223372036854775808 := h
  have a : e.toNat + e.toNat + 1 < limit := by
    have m : e.toNat + 1 + (e.toNat+1) ≤ half+half := Nat.add_le_add h h
    rw [← Nat.add_assoc (e.toNat+1) e.toNat 1, Nat.add_right_comm e.toNat 1 e.toNat] at m
    exact m
  rw [extend,when_true t]
  have low : (e+e).toNat=e.toNat+e.toNat := exact_add (Nat.lt_of_succ_lt a)
  have both : (e+e).toNat+(1:U).toNat < limit := by rw [low];exact a
  rw [exact_add both,low]
  exact Nat.add_right_comm _ _ _

theorem frozen {e : U} (p : half≤e.toNat) :
    ready e=0 ∧ extend e=e ∧ ∀ z x r, advance e z x r=z ∧ ∀ b y, valid b e z x y r=0 := by
  have h : ¬ e<9223372036854775808 := Nat.not_lt_of_ge p
  have k : ready e=0 := when_false h
  refine ⟨k,when_false h,?_⟩
  intro z x r
  constructor
  · rw [advance,k,when_true (by decide : (0:U)<1)]
  · intro l y
    rw [valid,k,when_true (by decide : (0:U)<1)]
    split
    · rfl
    · split <;> rfl

theorem reflect_read (e z : U) :
    (reflectAt e z).toNat = if e.toNat < z.toNat then z.toNat else e.toNat-z.toNat := by
  rw [reflectAt]
  by_cases a : e<z
  · rw [when_true a,when_true (show e.toNat<z.toNat from a)]
  · rw [when_false a,when_false (show ¬e.toNat<z.toNat from a)]
    exact exact_sub (Nat.le_of_not_gt a)

theorem advance_read (e z x r : U) :
    (advance e z x r).toNat =
      if e.toNat<half then
        if x=r then z.toNat else
          if e.toNat+1+e.toNat < z.toNat then z.toNat else e.toNat+1+e.toNat-z.toNat
      else z.toNat := by
  by_cases p : e.toNat<half
  · have g : e<9223372036854775808 := p
    rw [advance,ready,when_true g,when_false (by decide : ¬ (1:U)<1),when_true p]
    by_cases t : x=r
    · rw [when_true t,when_true ((change_bit _ _).mpr t)]
    · rw [when_false t,when_false (show ¬ changes x r < 1 from fun f => t ((change_bit _ _).mp f)),
        reflect_read,first_edge p]
  · rw [when_false p,((frozen (Nat.le_of_not_gt p)).2.2 z x r).1]

def span : Nat → U
  | 0 => 0
  | i+1 => extend (span i)

theorem span_accurate {i : Nat} (h : i≤64) : (span i).toNat = last i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e := ih (Nat.le_of_lt h)
    have m := last_mono (Nat.le_of_succ_le_succ (show i+1 ≤ 63+1 from h))
    have cap : last 63 < half := by change last 63+1≤half; rw [count_last];decide
    have p : (span i).toNat < half := by rw [e];exact Nat.lt_of_le_of_lt m cap
    rw [span,first_edge p,e,last]

theorem high_end : last 64 + 1 = limit := (count_last 64).trans (by decide)

theorem span_full {i : Nat} (h : 64≤i) : (span i).toNat+1=limit := by
  induction h with
  | refl => rw [span_accurate (Nat.le_refl 64),high_end]
  | step h ih =>
    rename_i j
    have a : half≤(span j).toNat := Nat.le_of_succ_le_succ (show half+1≤(span j).toNat+1 by rw [ih];decide)
    rw [span,(frozen a).2.1]
    exact ih

theorem permits_iff (i : Nat) : (span i).toNat < half ↔ i<64 := by
  constructor
  · intro h
    cases Nat.lt_or_ge i 64 with
    | inl a => exact a
    | inr a =>
      have u : half ≤ (span i).toNat := Nat.le_of_succ_le_succ (show half+1≤(span i).toNat+1 by rw [span_full a]; decide)
      exact False.elim (Nat.not_lt_of_ge u h)
  · intro lt
    rw [span_accurate (Nat.le_of_lt lt)]
    have cap : last 63<half := by change last 63+1≤half;rw [count_last];decide
    exact Nat.lt_of_le_of_lt (last_mono (Nat.le_of_succ_le_succ lt)) cap

theorem all_dates_fit (k : Nat) : (∀ t, t<2^k → ∃ w : U, w.toNat=t) ↔ k≤64 := by
  constructor
  · intro h
    cases Nat.lt_or_ge 64 k with
    | inl p =>
      have m := last_mono p
      have g : limit ≤ last (64+1) := by
        rw [last,high_end]
        exact Nat.le_add_right _ _
      obtain ⟨v,e⟩ := h limit ((count_last k) ▸ Nat.lt_succ_of_le (Nat.le_trans g m))
      have c := range v
      rw [e] at c
      exact False.elim (Nat.lt_irrefl _ c)
    | inr p => exact p
  · intro h t ht
    rw [← count_last] at ht
    have x : t<limit := by rw [← high_end]; exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ ht) (last_mono h))
    exact ⟨UInt64.ofNatLT t x,rfl⟩

/- The transfer is also defined for an unrecognised address.
   In that case the two rails are held. -/

def latch (tag lane : U) (x : Pairing U) : Pairing U :=
  (switch tag lane x.1 x.2, switch tag lane x.2 x.1)

theorem latch_rule (tag lane : U) (x : Pairing U) :
    latch tag lane x = if tag=lane then turn x else x := by
  unfold latch
  rw [moves,moves]
  by_cases e : tag=lane
  · rw [when_true e,when_true e,when_true e]
    rfl
  · rw [when_false e,when_false e,when_false e]

theorem undo (tag lane : U) (x : Pairing U) : latch tag lane (latch tag lane x) = x := by
  rw [latch_rule,latch_rule]
  by_cases p : tag=lane
  · rw [when_true p,when_true p];exact twice_turn _
  · rw [when_false p,when_false p]

def amount (p : Pairing U) : Pairing Nat := (p.1.toNat,p.2.toNat)

def chain (tag : I → U) (lane : U) (w : List I) (x : Pairing U) : Pairing U :=
  match w with
  | [] => x
  | i::t => chain tag lane t (latch (tag i) lane x)

theorem chain_join (tag : I → U) (lane : U) (a b : List I) (p : Pairing U) :
    chain tag lane (a++b) p = chain tag lane b (chain tag lane a p) := by
  induction a generalizing p with
  | nil => rfl
  | cons i t ih => exact ih _

theorem hardware_inverse (tag : I → U) (lane : U) (w : List I) (x : Pairing U) :
    chain tag lane (backward w) (chain tag lane w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons i t ih =>
    rw [backward,chain_join]
    change chain tag lane [i] (chain tag lane (backward t) (chain tag lane t (latch (tag i) lane x))) = _
    rw [ih]
    exact undo _ _ _

theorem circuit_conserves (tag : I → U) (lane : U) (w : List I) (x : Pairing U) :
    (chain tag lane w x).1.toNat+(chain tag lane w x).2.toNat=x.1.toNat+x.2.toNat := by
  induction w generalizing x with
  | nil => rfl
  | cons i t ih =>
    rw [chain,ih,latch_rule]
    by_cases h : tag i = lane
    · rw [when_true h]; exact Nat.add_comm _ _
    · rw [when_false h]

theorem arbitrary_input (w : List U) (lane : U) (p : Pairing U) :
    let q := chain id lane w p
    q.1.toNat+q.2.toNat=p.1.toNat+p.2.toNat ∧ chain id lane (backward w) q=p :=
  ⟨circuit_conserves _ _ _ _,hardware_inverse _ _ _ _⟩

abbrev Panel (k : Nat) := Fin k → Pairing U

def board (tag : Fin k → U) (p : Panel k) : Rails k U :=
  fun w i => chain tag (tag i) w (p i)

def reports (tag : Fin k → U) (p : Panel k) : Rails k Nat :=
  fun w i => amount (board tag p w i)

def Addresses (tag : Fin k → U) : Prop := ∀ i j, tag i=tag j → i=j

theorem board_next {tag : Fin k → U} (a : Addresses tag) (p : Panel k) (w : Script k)
    (i j : Fin k) :
    board tag p (w++[i]) j = if i.val=j.val then turn (board tag p w j) else board tag p w j := by
  unfold board
  rw [chain_join,chain,chain,latch_rule]
  by_cases e : i.val=j.val
  · rw [when_true e,when_true (congrArg tag (Fin.ext e))]
  · have f : tag i≠tag j := fun u => e (congrArg Fin.val (a _ _ u))
    rw [when_false e,when_false f]

theorem reports_law {tag : Fin k → U} (a : Addresses tag) (p : Panel k) :
    Route (fun x y : Nat => x+y) (reports tag p) := by
  intro w i j
  unfold reports
  rw [board_next a]
  constructor
  · intro e;rw [when_true e];exact follows natural_amounts.toCommuting _
  · intro e;rw [when_false e]

theorem panel_start {tag : Fin k → U} (p : Panel k) (i : Fin k) :
    reports tag p [] i = amount (p i) := rfl

theorem physical_equivalence {tag : Fin k → U} (a : Addresses tag) (p : Panel k)
    (s : Rails k Nat) :
    (Route (fun x y : Nat => x+y) s ∧ (∀ j, s [] j = amount (p j))) ↔
      (∀ w j, s w j = reports tag p w j) := by
  constructor
  · rintro ⟨g,f⟩ w j
    have e : s w j = orient (flip j w false) (s [] j) := all_steps natural_amounts g [] w j
    rw [e,f]
    exact (all_steps natural_amounts (reports_law a p) [] w j).symm
  · intro e
    refine ⟨?_,fun j => e [] j⟩
    intro w i j
    rw [e,e]
    exact reports_law a p w i j

theorem rail_bounded {tag : Fin k → U} (a : Addresses tag) {p : Panel k}
    {s : Rails k Nat} (g : Route (fun x y : Nat => x+y) s) (f : ∀ j, s [] j = amount (p j))
    (w : Script k) (j : Fin k) : (s w j).1 < limit ∧ (s w j).2 < limit := by
  rw [(physical_equivalence a p s).mp ⟨g,f⟩ w j]
  exact ⟨range _,range _⟩

def separated (p : Panel k) := ∀ i, (p i).1 ≠ (p i).2

theorem separated_pair {p : Panel k} (a : separated p) (j : Fin k) :
    (amount (p j)).1 ≠ (amount (p j)).2 := fun e => a j (UInt64.toNat_inj.mp e)

def observe (p : Panel k) (v : Fin k → U) (i : Fin k) : Bool :=
  if (p i).1 = v i then false else true

def agree (p : Panel k) (v : Fin k → U) := ∀ i, (p i).1≠(p i).2 ∧ (v i=(p i).1 ∨ v i=(p i).2)

def view (p : Panel k) (b : Fin k → Bool) (i : Fin k) : U :=
  if b i then (p i).2 else (p i).1

theorem valid_view {p : Panel k} (dif : separated p) (b : Fin k → Bool) : agree p (view p b) := by
  intro i
  refine ⟨dif i,?_⟩
  unfold view
  cases b i with
  | true => exact Or.inr rfl
  | false => exact Or.inl rfl

theorem bits_view {p : Panel k} (dif : separated p) (b : Fin k → Bool) (i : Fin k) :
    observe p (view p b) i=b i := by
  unfold observe view
  cases h : b i with
  | false =>
    change (if (p i).1=(p i).1 then false else true)=false
    exact when_true rfl
  | true =>
    change (if (p i).1=(p i).2 then false else true)=true
    exact when_false (dif i)

theorem readings_view {v : Fin k → U} {p : Panel k} (a : agree p v) (i : Fin k) :
    view p (observe p v) i=v i := by
  unfold view observe
  cases (a i).2 with
  | inl e =>
    rw [when_true e.symm]
    exact e.symm
  | inr e =>
    have t : (p i).1 ≠ v i := fun z => (a i).1 (z.trans e)
    rw [when_false t]
    exact e.symm

def sample (tag : Fin k → U) (p : Panel k) (w : Script k) (i : Fin k) :=
  (board tag p w i).1

theorem recorded {tag : Fin k → U} (a : Addresses tag) (p : Panel k) (w : Script k) (i : Fin k) :
    sample tag p w i = view p (switches w) i := by
  have t := all_steps natural_amounts (reports_law a p) [] w i
  have e : amount (board tag p w i) = orient (switches w i) (amount (p i)) := t
  apply UInt64.toNat_inj.mp
  unfold sample view
  have z := congrArg Prod.fst e
  generalize switches w i = m at *
  cases m <;> exact z

theorem readings_clear {tag : Fin k → U} (a : Addresses tag) (p : Panel k)
    (enabled : Fin k → Prop) :
    Readable (reports tag p) enabled (itinerary k) ↔
       (∀ i, enabled i ∧ (p i).1≠(p i).2) := by
  apply (every_pair natural_amounts (reports_law a p) enabled).trans
  exact ⟨fun h i => ⟨(h i).1,fun t => (h i).2 (congrArg UInt64.toNat t)⟩,
    fun h i => ⟨(h i).1,fun t => (h i).2 (UInt64.toNat_inj.mp t)⟩⟩

/- The decoder scans the panel from the lowest address upward. No earlier panel is needed. -/
variable {p : Panel k} {v : Fin k → U}

def readTime (p : Panel k) (v : Fin k → U) : (m : Nat) → m ≤ k → U
  | 0,_ => 0
  | n+1,h =>
    let i : Fin k := ⟨n,h⟩
    advance (span n) (readTime p v n (Nat.le_of_lt h)) (p i).1 (v i)

def status (p : Panel k) (v : Fin k → U) : (m : Nat) → m ≤ k → U
  | 0,_ => 1
  | n+1,h =>
    let i : Fin k := ⟨n,h⟩
    valid (status p v n (Nat.le_of_lt h)) (span n)
      (readTime p v n (Nat.le_of_lt h)) (p i).1 (p i).2 (v i)

def decode (p : Panel k) (v : Fin k → U) := readTime p v k (Nat.le_refl k)
def admitted (p : Panel k) (v : Fin k → U) := status p v k (Nat.le_refl k)

theorem read_all (p : Panel k) (v : Fin k → U) (n : Nat) (h : n≤k) (fit : n≤64) :
    (readTime p v n h).toNat = stamp (observe p v) n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have short := Nat.le_of_lt (show n<64 from fit)
    have a := (permits_iff n).mpr fit
    rw [readTime,advance_read,when_true a,ih _ short,span_accurate short,stamp]
    have room := Nat.le_trans (stamp_bound (observe p v) n (Nat.le_of_lt h))
      (Nat.le_of_lt (last_grows n))
    have cap : ¬last n+1+last n<stamp (observe p v) n (Nat.le_of_lt h) := Nat.not_lt_of_ge room
    rw [when_false cap]
    let i : Fin k := ⟨n,h⟩
    by_cases b : (p i).1=v i
    · have t : observe p v i=false := when_true b
      rw [when_true b]
      change _ = if observe p v i then _ else _
      rw [t]
      rfl
    · have t : observe p v i=true := when_false b
      rw [when_false b]
      change _ = if observe p v i then _ else _
      rw [t]
      rfl

theorem read_range (p : Panel k) (v : Fin k → U) (n : Nat) (h : n≤k) (fit : n≤64) :
    (readTime p v n h).toNat ≤ (span n).toNat := by
  rw [read_all p v _ _ fit,span_accurate fit]
  exact stamp_bound _ _ _

theorem next_holds {n : Nat} (h : n+1 ≤ k) (past : 64 ≤ n) :
    readTime p v (n+1) h=readTime p v n (Nat.le_of_lt h) ∧ status p v (n+1) h=0 := by
  have full : half≤(span n).toNat :=
    Nat.le_of_not_gt (fun z => Nat.not_lt_of_ge past ((permits_iff n).mp z))
  have g := (frozen full).2.2 (readTime p v n (Nat.le_of_lt h)) (p ⟨n,h⟩).1 (v ⟨n,h⟩)
  exact ⟨g.1,g.2 _ _⟩

theorem no_extra {n : Nat} (h : n≤k) (past : 64 ≤ n) :
    readTime p v n h = readTime p v 64 (Nat.le_trans past h) := by
  induction past with
  | refl => rfl
  | step t ih => exact (next_holds (p:=p) (v:=v) h t).1.trans (ih _)

theorem signal (l e z x y r : U) : valid l e z x y r=0 ∨ valid l e z x y r=1 := by
  unfold valid accepts
  repeat' first | left; rfl | right; rfl | split

theorem ready_bit (p : Panel k) (v : Fin k → U) (n : Nat) (h : n≤k) :
    (¬ status p v n h < 1) ↔ status p v n h=1 := by
  have t : status p v n h=0 ∨ status p v n h=1 := by
    cases n with
    | zero => exact Or.inr rfl
    | succ n => exact signal _ _ _ _ _ _
  cases t with
  | inl t =>
    rw [t]
    exact ⟨fun h => False.elim (h (by decide)),fun e => False.elim ((by decide : (0:U)≠1) e)⟩
  | inr t => exact ⟨fun _ => t,fun r => r.symm ▸ (by decide : ¬ (1:U)<1)⟩

def goodAt (p : Panel k) (v : Fin k → U) (j : Fin k) :=
  (p j).1 ≠ (p j).2 ∧ (v j=(p j).1 ∨ v j=(p j).2)

theorem status_iff (p : Panel k) (v : Fin k → U) (n : Nat) (h : n≤k) :
    status p v n h = 1 ↔ n≤64 ∧ ∀ j, j.val<n → goodAt p v j := by
  induction n with
  | zero =>
    exact ⟨fun _ => ⟨Nat.zero_le _,fun j e => False.elim (Nat.not_lt_zero _ e)⟩,fun _ => rfl⟩
  | succ n ih =>
    let i : Fin k := ⟨n,h⟩
    have old := ih (Nat.le_of_lt h)
    rw [status]
    apply (valid_iff _ _ _ _ _ _).trans
    constructor
    · intro s
      have g := old.mp ((ready_bit _ _ _ _).mp s.1)
      refine ⟨(permits_iff n).mp s.2.2.1,?_⟩
      intro j t
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ t) with
      | inl a => exact g.2 j a
      | inr a =>
        have e : j=i := Fin.ext a
        rw [e]
        exact s.2.2.2
    · intro s
      have fit := Nat.le_of_lt (show n<64 from s.1)
      have good := old.mpr ⟨fit,fun j g => s.2 _ (Nat.lt_succ_of_le (Nat.le_of_lt g))⟩
      exact ⟨(ready_bit _ _ _ _).mpr good,read_range _ _ n _ fit,(permits_iff _).mpr s.1,
        s.2 i (Nat.lt_succ_self n)⟩

theorem accept_iff (p : Panel k) (v : Fin k → U) :
    admitted p v = 1 ↔ k≤64 ∧ agree p v :=
  (status_iff p v k (Nat.le_refl k)).trans
    ⟨fun g => ⟨g.1,fun j => g.2 j j.isLt⟩,fun g => ⟨g.1,fun j _ => g.2 j⟩⟩

theorem time_for_view (fit : k≤64) (d : separated p) (b : Fin k → Bool) :
    (decode p (view p b)).toNat = stamp b k (Nat.le_refl k) := by
  refine (read_all _ _ _ _ fit).trans ?_
  exact stamp_respects _ _ (fun j _ => bits_view d b j)

theorem sample_agrees {tag : Fin k → U} (a : Addresses tag) (d : separated p) (w : Script k) :
    agree p (sample tag p w) := by
  intro i
  rw [recorded a]
  exact valid_view d (switches w) i

theorem clock_exact {tag : Fin k → U} (a : Addresses tag) (fit : k≤64) (d : separated p)
    {w z : Script k} (seq : w++z = itinerary k) :
    admitted p (sample tag p w)=1 ∧ (decode p (sample tag p w)).toNat=w.length := by
  refine ⟨(accept_iff _ _).mpr ⟨fit,sample_agrees a d w⟩,
    (read_all _ _ _ _ fit).trans (Eq.trans ?_ (decode_itinerary _ _ seq))⟩
  apply stamp_respects
  intro i _
  unfold observe
  rw [recorded a]
  exact bits_view d (switches w) i

/- The map onto the cube has no unused valid observation, even at its endpoints. -/
theorem backward_twice (x : List A) : backward (backward x)=x := by
  induction x with
  | nil => rfl
  | cons i t ih =>
    rw [backward,backward_join,ih]
    rfl

theorem cube_onto (b : Fin k → Bool) (n : Nat) (h : n≤k) :
    ∃ a r : Script k, a++r=reflect k n h ∧ ∀ j, j.val<n → switches a j=b j := by
  induction n with
  | zero => exact ⟨[],[],rfl,fun _ m => False.elim (Nat.not_lt_zero _ m)⟩
  | succ n ih =>
    let l := Nat.le_of_lt h
    let i : Fin k := ⟨n,h⟩
    let w := reflect k n l
    obtain ⟨a,r,e,f⟩ := ih l
    change a++r=w at e
    change ∃ x y, x++y=w++(i::w) ∧ _
    cases g : b i with
    | false =>
      refine ⟨a,r++(i::w),(join a r _).symm.trans (congrArg (·++(i::w)) e),?_⟩
      intro j m
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ m) with
      | inl t => exact f j t
      | inr t =>
        have a0 : j=i := Fin.ext t
        have low : Below n w := (reflected k n l).1
        rw [← e] at low
        rw [a0,g]
        exact stays ((below_join _ _ _).mp low).1 false
    | true =>
      have s : backward r ++ backward a=w :=
        (backward_join _ _).symm.trans ((congrArg backward e).trans (palindrome k n l))
      refine ⟨w++(i::backward r),backward a,?_,?_⟩
      · rw [join]
        exact congrArg (fun z => w++(i::z)) s
      intro j m
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ m) with
      | inl t =>
        have d := lower_bits h s j t
        rw [backward_twice] at d
        exact d.trans (f j t)
      | inr t =>
        have a0 : j=i := Fin.ext t
        rw [a0,g]
        exact middle_bit h s

theorem attained (b : Fin k → Bool) :
    ∃ a r : Script k, a++r=itinerary k ∧ (∀ j, switches a j=b j) ∧
       stamp b k (Nat.le_refl k)=a.length := by
  obtain ⟨a,r,u,t⟩ := cube_onto b k (Nat.le_refl _)
  have f : ∀ j, switches a j=b j := fun j => t j j.isLt
  exact ⟨a,r,u,f,(stamp_respects _ _ (fun j _ => (f j).symm)).trans (decode_itinerary _ _ u)⟩

theorem first_only {a b : Script k} (h : a++b=itinerary k)
    {c d : Script k} (g : c++d=itinerary k) :
    a.length=c.length ↔ (∀ j, switches a j=switches c j) := by
  constructor
  · intro l i
    exact congrArg (fun w => switches w i) (equal_cuts (h.trans g.symm) l)
  · intro z
    exact (decode_itinerary _ _ h).symm.trans
      ((stamp_respects _ _ (fun i _ => z i)).trans (decode_itinerary _ _ g))

theorem stamp_injective (b c : Fin k → Bool) :
    stamp b k (Nat.le_refl k) = stamp c k (Nat.le_refl k) ↔ ∀ i, b i=c i := by
  obtain ⟨a,r,u,t,d⟩ := attained b
  obtain ⟨p,q,v,e,g⟩ := attained c
  rw [d,g]
  exact ⟨fun h i => (t i).symm.trans (((first_only u v).mp h i).trans (e i)),
    fun h => (first_only u v).mpr fun i => (t i).trans ((h i).trans (e i).symm)⟩

theorem matches_sample {tag : Fin k → U} (a : Addresses tag) (t : agree p v) :
    ∃ x y : Script k, x++y=itinerary k ∧ ∀ i, sample tag p x i=v i := by
  obtain ⟨x,y,h,r,_⟩ := attained (observe p v)
  refine ⟨x,y,h,?_⟩
  intro i
  rw [recorded a]
  have z := readings_view t i
  unfold view at *
  rw [r]
  exact z

theorem exact_rejection {tag : Fin k → U} (a : Addresses tag) (p : Panel k) (v : Fin k → U) :
    admitted p v = 1 ↔ k≤64 ∧ separated p ∧
      ∃ x y : Script k, x++y=itinerary k ∧ ∀ i, sample tag p x i=v i := by
  apply (accept_iff p v).trans
  constructor
  · rintro ⟨e,g⟩
    exact ⟨e,fun i => (g i).1,matches_sample a g⟩
  · rintro ⟨e,d,x,_,_,f⟩
    refine ⟨e,?_⟩
    intro i
    rw [← f]
    exact sample_agrees a d x i

theorem all_words (tag : Fin k → U) (a : Addresses tag) (p : Panel k) (v : Fin k → U) :
    admitted p v=1 ↔ k≤64 ∧ separated p ∧
      ∃ x y : Script k, x++y=itinerary k ∧ (decode p v).toNat=x.length ∧
        (∀ i, sample tag p x i=v i) ∧
        (∀ r s : Script k, r++s=itinerary k → (∀ i, sample tag p r i=v i) → r=x) := by
  refine ⟨fun g => ?_,?_⟩
  · obtain ⟨e,z,x,y,h,m⟩ := (exact_rejection a p v).mp g
    have read : ∀ r s : Script k, r++s=itinerary k → (∀ i, sample tag p r i=v i) →
        (decode p v).toNat=r.length := by
      intro r s u t
      have step := (clock_exact a e z u).2
      have swap : (decode p v).toNat=(decode p (sample tag p r)).toNat := by
        unfold decode
        rw [read_all p _ _ _ e,read_all p _ _ _ e]
        apply stamp_respects
        intro j _; unfold observe; rw [t]
      exact swap.trans step
    refine ⟨e,z,x,y,h,read _ _ h m,m,?_⟩
    intro r s u t
    exact equal_cuts (u.trans h.symm) ((read _ _ u t).symm.trans (read _ _ h m))
  · rintro ⟨e,z,x,y,h,_,t,_⟩
    exact (exact_rejection a p v).mpr ⟨e,z,x,y,h,t⟩

theorem no_spare_labels {p : Panel k} (b : Fin k → Bool)
    (test : (Fin k → U) → Prop) (safe : ∀ a r : Script k, a++r=itinerary k →
      ∀ v, (∀ j, view p (switches a) j=v j) → test v) :
    test (view p b) := by
  obtain ⟨a,r,h,q,_⟩ := attained b
  exact safe a r h _ (fun j => by unfold view;rw [q])

/- The spare wire changes on every tick. A corruption of one channel
   can be detected, but the wrong reading cannot be corrected from this wire. -/
def odd : Nat → Bool
  | 0 => false
  | n+1 => !(odd n)

def parity (b : Fin k → Bool) : (n : Nat) → n≤k → Bool
  | 0,_ => false
  | n+1,h =>
    let r := parity b n (Nat.le_of_lt h)
    if b ⟨n,h⟩ then !r else r

def mismatch (b c : Fin k → Bool) (i : Fin k) : Prop :=
  b i≠c i ∧ ∀ j, j≠i → b j=c j

theorem parity_respects (b c : Fin k → Bool) (n : Nat) (h : n≤k)
    (e : ∀ i, i.val < n → b i=c i) : parity b n h = parity c n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have g := ih (Nat.le_of_lt h) (fun i t => e i (Nat.lt_succ_of_le (Nat.le_of_lt t)))
    rw [parity,parity,g,e ⟨n,h⟩ (Nat.lt_succ_self n)]

theorem only_one {b c : Fin k → Bool} {i : Fin k} (t : mismatch b c i)
    (n : Nat) (h : n≤k) (inRange : i.val<n) :
    parity b n h = !(parity c n h) := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ inRange)
  | succ n ih =>
    let j : Fin k := ⟨n,h⟩
    let l := Nat.le_of_lt h
    change (if b j then !(parity b n l) else parity b n l) =
      !(if c j then !(parity c n l) else parity c n l)
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ inRange) with
    | inl p =>
      have ne : j≠i := fun g => Nat.ne_of_lt p (congrArg Fin.val g.symm)
      rw [ih _ p,t.2 j ne]
      cases c j <;> rfl
    | inr p =>
      have y : i=j := Fin.ext p
      have u : parity b n l=parity c n l := parity_respects _ _ _ l
        (fun a z => t.2 a (fun g => Nat.ne_of_lt z ((congrArg Fin.val g).trans p)))
      have m : b j ≠ c j := y ▸ t.1
      rw [u]
      generalize b j=x at *
      generalize c j=z at *
      cases x <;> cases z <;> first | exact False.elim (m rfl) | rfl |
        (cases parity c n l <;> rfl)

theorem one_toggle (i : Fin k) (t : Script k) : mismatch (switches (i::t)) (switches t) i := by
  constructor
  · unfold switches
    rw [flip,when_true (Eq.refl i.val),flip_not]
    cases flip i t false <;> intro e <;> cases e
  · intro j h
    unfold switches
    rw [flip,when_false (show i.val≠j.val from fun e => h (Fin.ext e.symm))]

theorem parity_time (w : Script k) : parity (switches w) k (Nat.le_refl k) = odd w.length := by
  induction w with
  | nil =>
    have init : ∀ n (h : n≤k), parity (switches ([] : Script k)) n h=false := by
      intro n h
      induction n with
      | zero => rfl
      | succ n ih => exact ih _
    exact init _ _
  | cons i t ih =>
    rw [only_one (one_toggle i t) _ _ i.isLt,ih]
    rfl

theorem parity_stamp (b : Fin k → Bool) :
    parity b k (Nat.le_refl k) = odd (stamp b k (Nat.le_refl k)) := by
  obtain ⟨a,_,_,e,f⟩ := attained b
  rw [f,← parity_time]
  exact parity_respects _ _ _ _ (fun j _ => (e j).symm)

def encode (b : Bool) : U := if b then 1 else 0

def checkWire (p : Panel k) (v : Fin k → U) : (n : Nat) → n≤k → U
  | 0,_ => 0
  | n+1,h =>
    let i : Fin k := ⟨n,h⟩
    changes (checkWire p v n (Nat.le_of_lt h)) (changes (p i).1 (v i))

def approved (p : Panel k) (v : Fin k → U) (control : U) : Prop :=
  admitted p v=1 ∧ changes (checkWire p v k (Nat.le_refl k)) control < 1

theorem xor_words (a b : Bool) :
    changes (encode a) (encode b) = encode (if b then !a else a) := by
  cases a <;> cases b <;> decide

theorem observed_bit (p : Panel k) (v : Fin k → U) (i : Fin k) :
    changes (p i).1 (v i) = encode (observe p v i) := by
  rw [changed,observe]
  by_cases h : (p i).1 = v i
  · rw [when_true h,when_true h];rfl
  · rw [when_false h,when_false h];rfl

theorem exact_wire (p : Panel k) (v : Fin k → U) (n : Nat) (h : n≤k) :
    checkWire p v n h = encode (parity (observe p v) n h) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [checkWire,ih,observed_bit,xor_words,parity]

theorem opposite_code (b : Bool) : encode (!b) ≠ encode b := by
  cases b <;> decide

theorem sample_wire {tag : Fin k → U} (a : Addresses tag) (d : separated p) (w : Script k) :
    checkWire p (sample tag p w) k (Nat.le_refl k)=encode (odd w.length) := by
  rw [exact_wire,← parity_time w]
  apply congrArg encode
  apply parity_respects
  intro i _
  unfold observe
  rw [recorded a]
  exact bits_view d _ _

theorem code_and_wire (p : Panel k) (v : Fin k → U) (z : U) :
    approved p v z ↔ admitted p v=1 ∧ encode (odd (decode p v).toNat)=z := by
  have g : admitted p v=1 → checkWire p v k (Nat.le_refl k) = encode (odd (decode p v).toNat) := by
    intro e
    unfold decode
    rw [read_all p v k _ ((accept_iff _ _).mp e).1,exact_wire,parity_stamp]
  exact ⟨fun h => ⟨h.1,(g h.1).symm.trans ((change_bit _ _).mp h.2)⟩,
    fun h => ⟨h.1,(change_bit _ _).mpr ((g h.1).trans h.2)⟩⟩

theorem detect {v w : Fin k → U} {p : Panel k} {i : Fin k} {z : U}
    (good : approved p v z) (one : w i≠v i) (rest : ∀ j, j≠i → w j=v j) : ¬ approved p w z := by
  intro alt
  have a := ((accept_iff _ _).mp good.1).2
  have b := ((accept_iff _ _).mp alt.1).2
  have diff : mismatch (observe p w) (observe p v) i := by
    constructor
    · intro e
      apply one
      have h := (readings_view b i).symm
      have t := readings_view a i
      unfold view at h t
      rw [e] at h
      exact h.trans t
    · intro j h
      unfold observe; rw [rest j h]
  have equal := ((change_bit _ _).mp alt.2).trans ((change_bit _ _).mp good.2).symm
  rw [exact_wire,exact_wire,only_one diff _ _ i.isLt] at equal
  exact opposite_code _ equal

theorem detect_wire {v : Fin k → U} {p : Panel k} {z : U} (good : approved p v z) :
    ∀ x, approved p v x ↔ x=z :=
  fun _ => ⟨fun h => ((change_bit _ _).mp h.2).symm.trans ((change_bit _ _).mp good.2),
    fun e => e.symm ▸ good⟩

/- The complete certificate accepts physical observations, including a possible
   observation at maximal time. The same word test certifies the old example. -/
def Seen (s : Rails k Nat) (x : Script k) (v : Fin k → U) : Prop :=
  ∀ j, (v j).toNat=(s x j).1

def Measured (s : Rails k Nat) (p : Panel k) (v : Fin k → U) : Prop :=
  ∃ x y : Script k, x++y=itinerary k ∧ (decode p v).toNat=x.length ∧ Seen s x v ∧
    ∀ a b, a++b=itinerary k → Seen s a v → a=x

def Physical (p : Panel k) (s : Rails k Nat) : Prop :=
  Route (fun x y : Nat => x+y) s ∧ ∀ j, s [] j = amount (p j)

theorem read_sensor {tag : Fin k → U} (a : Addresses tag) {s : Rails k Nat}
    (law : Physical p s) (x : Script k) :
    Seen s x v ↔ ∀ i, sample tag p x i=v i := by
  have act := (physical_equivalence a p s).mp law
  constructor
  · intro h i
    have e := (h i).trans (congrArg Prod.fst (act x i))
    exact UInt64.toNat_inj.mp e.symm
  · intro h i
    rw [act]
    exact congrArg UInt64.toNat (h i).symm

theorem physical_guard {tag : Fin k → U} (a : Addresses tag) {s : Rails k Nat}
    (law : Physical p s) (v : Fin k → U) :
    admitted p v=1 ↔ k≤64 ∧ separated p ∧ Measured s p v := by
  apply (all_words tag a _ _).trans
  constructor
  · rintro ⟨e,z,x,y,t,h,g,u⟩
    exact ⟨e,z,x,y,t,h,(read_sensor a law x).mpr g,
      fun i j h m => u _ j h ((read_sensor a law i).mp m)⟩
  · rintro ⟨e,z,x,y,t,h,g,u⟩
    exact ⟨e,z,x,y,t,h,(read_sensor a law x).mp g,
      fun i j h m => u _ j h ((read_sensor a law i).mpr m)⟩

theorem every_observation {tag : Fin k → U} (a : Addresses tag) {s : Rails k Nat}
    (law : Physical p s) (fit : k≤64) (d : separated p)
    {x y : Script k} (seq : x++y = itinerary k) (h : Seen s x v) :
    (decode p v).toNat=x.length ∧ approved p v (encode (odd x.length)) ∧
    ∀ r t, r++t=itinerary k → Seen s r v → r=x := by
  have good := (read_sensor a law x).mp h
  have val := (exact_rejection a p v).mpr ⟨fit,d,x,y,seq,good⟩
  obtain ⟨u,_,_,time,_,unique⟩ := ((physical_guard a law v).mp val).2.2
  have e := unique _ _ seq h
  have correct := time.trans (congrArg List.length e.symm)
  exact ⟨correct,(code_and_wire _ _ _).mpr ⟨val,congrArg (fun z => encode (odd z)) correct⟩,
    fun r t q g => (unique _ _ q g).trans e.symm⟩

theorem running_clock {tag : Fin k → U} (a : Addresses tag) {s : Rails k Nat}
    (law : Physical p s) (fit : k≤64) (d : separated p) (t : Nat) (time : t<2^k) :
    ∃ x y : Script k, x++y=itinerary k ∧ x.length=t ∧
      (∀ j, (s x j).1+(s x j).2=(p j).1.toNat+(p j).2.toNat) ∧
      (∀ j, amount (board tag p x j)=s x j) ∧
      (∀ j, chain tag (tag j) (backward x) (board tag p x j)=p j) ∧
      Seen s x (sample tag p x) ∧
      ∀ v, Seen s x v → (decode p v).toNat=t ∧ approved p v (encode (odd t)) ∧
        ∀ w i, w i≠v i → (∀ j, j≠i → w j=v j) → ¬approved p w (encode (odd t)) := by
  rw [← (itineraries k).2] at time
  obtain ⟨x,y,h,r⟩ := at_each_date (itinerary k) t (Nat.le_of_lt_succ time)
  refine ⟨x,y,h,r,?_,?_,fun j => hardware_inverse tag (tag j) x (p j),
    (read_sensor a law x).mpr (fun _ => rfl),?_⟩
  · intro j
    rw [(physical_equivalence a p s).mp law x j]
    exact circuit_conserves tag (tag j) x (p j)
  · intro j
    exact ((physical_equivalence a p s).mp law x j).symm
  · intro v g
    have q := every_observation a law fit d h g
    rw [← r]
    exact ⟨q.1,q.2.1,fun _ _ b e => detect q.2.1 b e⟩

def tagAt (h : k≤64) (i : Fin k) : U :=
  UInt64.ofNatLT i.val (Nat.lt_of_lt_of_le i.isLt (Nat.le_trans h (by decide : 64 ≤ UInt64.size)))

theorem faithful_tags (h : k≤64) : Addresses (tagAt h) :=
  fun _ _ e => Fin.ext (congrArg UInt64.toNat e)

def simple (k : Nat) : Panel k := fun _ => (0,1)

theorem unequal (k : Nat) : separated (simple k) :=
  fun _ => (by decide : (0:U)≠1)

theorem combined (k : Nat) (fit : k≤64) (p : Panel k) (d : separated p) :
    let a := tagAt fit
    let s := reports a p
    Physical p s ∧
    (itinerary k).length+1=2^k ∧ ¬ContainsAbelianSquare (itinerary k) ∧
    Readable s (fun _ => True) (itinerary k) ∧
    (∀ v, admitted p v=1 ↔ Measured s p v) ∧
    (∀ t, t<2^k → ∃ x y, x++y=itinerary k ∧ x.length=t ∧
      (decode p (sample a p x)).toNat=t ∧ approved p (sample a p x) (encode (odd t))) := by
  intro a s
  have f := faithful_tags fit
  have g : Physical p s := ⟨reports_law f p,fun i => rfl⟩
  have r : Readable s (fun _ => True) (itinerary k) :=
    (readings_clear f p _).mpr (fun i => ⟨True.intro,d i⟩)
  refine ⟨g,(itineraries k).2,(readable_word natural_amounts g.1 r).2,r,
    fun v => (physical_guard f g v).trans ⟨fun h => h.2.2,fun h => ⟨fit,d,h⟩⟩,?_⟩
  intro t u
  obtain ⟨x,y,h,l,_,_,_,v,z⟩ := running_clock f g fit d t u
  exact ⟨x,y,h,l,(z _ v).1,(z _ v).2.1⟩

theorem full_word (t : U) :
    ∃ x y : Script 64, x++y=itinerary 64 ∧ x.length=t.toNat ∧
      decode (simple 64) (sample (tagAt (Nat.le_refl 64)) (simple 64) x) = t ∧
      approved (simple 64) (sample (tagAt (Nat.le_refl 64)) (simple 64) x) (encode (odd t.toNat)) := by
  have w : t.toNat<2^64 := range t
  obtain ⟨x,y,g,h,e,q⟩ := (combined 64 (Nat.le_refl _) (simple 64) (unequal _)).2.2.2.2.2 t.toNat w
  exact ⟨x,y,g,h,UInt64.toNat_inj.mp e,q⟩

theorem old_instrument :
    let p:=simple 4
    let a:=tagAt (by decide : 4≤64)
    let w:=initial (Nat.le_refl 4)
    Readable (reports a p) (fun _ => True) w ∧
      w.length=2^4-1 ∧ ¬ContainsAbelianSquare w := by
  intro p a w
  have g := reports_law (tag:=a) (faithful_tags _) p
  have m : Readable (reports a p) (fun _ => True) w :=
    (readable_iff natural_amounts g _ w).mpr
      ⟨initial_clear,fun i _ => ⟨True.intro,separated_pair (unequal 4) i⟩⟩
  exact ⟨m,rfl,(readable_word natural_amounts g m).2⟩

theorem wired_statement :
    ¬ ∀ k : Nat, 2 ≤ k → ∀ w : List (Fin k), w.length = 2^k-1 → ContainsAbelianSquare w := by
  intro h
  exact old_instrument.2.2 (h 4 (by decide) _ old_instrument.2.1)

/- The endpoints differ in one rail. A range check cannot detect that change. -/
def topLamp (n : Nat) (i : Fin (n+1)) : Bool :=
  if i.val=n then true else false

theorem stamp_dark (n : Nat) (h : n≤k) : stamp (fun _ => false) n h = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih _

theorem top_time (n : Nat) :
    stamp (topLamp n) (n+1) (Nat.le_refl _) = last (n+1) := by
  have a : ∀ i : Fin (n+1), i.val<n → topLamp n i=false :=
    fun i p => when_false (Nat.ne_of_lt p)
  have f := (stamp_respects n (Nat.le_succ n) a).trans (stamp_dark _ _)
  have t : topLamp n ⟨n,Nat.le_refl _⟩=true := when_true rfl
  rw [stamp,when_true t,f]
  rfl

theorem ends_one (n : Nat) (fit : n+1≤64) {p : Panel (n+1)} (d : separated p) :
    let a := view p (fun _ => false)
    let b := view p (topLamp n)
    let i : Fin (n+1) := ⟨n,Nat.le_refl _⟩
    admitted p a=1 ∧ admitted p b=1 ∧ (decode p a).toNat=0 ∧
    (decode p b).toNat+1=2^(n+1) ∧ a i≠b i ∧ (∀ j, j≠i → a j=b j) ∧
      approved p a 0 ∧ ¬ approved p b 0 := by
  intro a b i
  have v := (accept_iff _ _).mpr ⟨fit,valid_view d (fun _ => false)⟩
  have w := (accept_iff _ _).mpr ⟨fit,valid_view d (topLamp n)⟩
  have first : (decode p a).toNat=0 := (time_for_view fit d (fun _ => false)).trans (stamp_dark _ _)
  have endtime : (decode p b).toNat=last (n+1) := (time_for_view fit d (topLamp n)).trans (top_time n)
  have good : approved p a 0 := (code_and_wire _ _ _).mpr
    ⟨v,(congrArg (fun t => encode (odd t)) first).trans rfl⟩
  have diff : a i≠b i := by
    have q : topLamp n i = true := when_true rfl
    unfold a b view
    rw [q]
    exact d i
  have same : ∀ j, j≠i → a j=b j := by
    intro j e
    have q : topLamp n j=false := when_false (show j.val≠n from fun z => e (Fin.ext z))
    unfold a b view
    rw [q]
  exact ⟨v,w,first,(congrArg (· + 1) endtime).trans (count_last _),diff,same,good,
    detect good (Ne.symm diff) (fun j e => (same j e).symm)⟩

theorem two_errors :
    let p:=simple 2
    let a:=fun _ : Fin 2 => (0:U)
    let b:=fun _ : Fin 2 => (1:U)
    (∀ i, a i ≠ b i) ∧ approved p a 0 ∧ approved p b 0 ∧ decode p a=0 ∧ decode p b=2 := by
  refine ⟨fun _ => (by decide : (0:U)≠1),?_,?_,?_,?_⟩
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · decide +kernel

theorem cannot_correct :
    let p:=simple 2
    let a:=fun _ : Fin 2 => (0:U)
    let b:=fun _ : Fin 2 => (1:U)
    let w:=fun i : Fin 2 => if i.val=0 then (1:U) else 0
    approved p a 0 ∧ approved p b 0 ∧ decode p a≠decode p b ∧
      ∀ i, (w i=a i ↔ i.val=1) ∧ (w i=b i ↔ i.val=0) := by
  intro p a b w
  refine ⟨two_errors.2.1,two_errors.2.2.1,?_,?_⟩
  · intro e
    exact (by decide : (0:U)≠2) (two_errors.2.2.2.1.symm.trans (e.trans two_errors.2.2.2.2))
  · intro i
    have l := Nat.le_of_lt_succ i.isLt
    cases Nat.lt_or_eq_of_le l with
    | inl t =>
      have u : i.val=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ t)
      unfold w a b
      rw [u]
      decide
    | inr t =>
      unfold w a b
      rw [t]
      decide

theorem sharp_horizon (k : Nat) :
    (∃ p : Panel k, ∃ v, admitted p v=1) ↔ k≤64 := by
  refine ⟨fun ⟨p,v,h⟩ => ((accept_iff p v).mp h).1,?_⟩
  intro h
  exact ⟨simple k,_,(accept_iff _ _).mpr ⟨h,valid_view (unequal k) (fun _ => false)⟩⟩

theorem no_more (k : Nat) (h : 64 < k) (p : Panel k) (v : Fin k → U) :
    admitted p v=0 ∧ decode p v=readTime p v 64 (Nat.le_of_lt h) := by
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n => exact ⟨(next_holds (Nat.le_refl _) (Nat.le_of_succ_le_succ h)).2,no_extra _ (Nat.le_of_lt h)⟩

end
end Cube
end Erdos231
