set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option autoImplicit false

/-
Copyright (c) 2026 Natsuki Yamaguchi
Canonical website: https://copull.ai
Canonical repository: https://github.com/copull-ai/proofs
SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application.

 Erdős 18. Exact worst-case minimum number of distinct divisors needed for 56. -/
namespace Erdos18

def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | d :: ds => let ss := subsets ds; ss ++ ss.map (d :: ·)

def divisors (n : Nat) : List Nat := (List.range' 1 n).filter (fun d => n % d == 0)

/-- Minimize over the summands themselves. Allowing a larger set containing them
    gives the same minimum, since the summands are an admissible set. -/
def practicalH (n : Nat) : Nat :=
  let candidates := (subsets (divisors n)).map fun s => (s.sum, s.length)
  let needed := fun m => ((candidates.filter fun v => v.1 == m).map Prod.snd).min?.getD 0
  ((List.range' 1 n).map needed).max?.getD 0

/-- A bound for actual distinct positive divisors, in any order.
    A target with no representation fails for every k. -/
def Representable (n m k : Nat) : Prop :=
  ∃ xs : List Nat, xs.Nodup ∧
    (∀ d, d ∈ xs → 0 < d ∧ d ∣ n) ∧ xs.sum = m ∧ xs.length ≤ k

/-- The upper-bound witnesses are indexed by target, including the empty sum at zero. -/
def choices56 : List (List Nat) := [
    [], [1], [2], [1, 2], [4], [1, 4],
    [2, 4], [7], [8], [1, 8], [2, 8], [4, 7],
    [4, 8], [1, 4, 8], [14], [1, 14], [2, 14], [1, 2, 14],
    [4, 14], [1, 4, 14], [2, 4, 14], [7, 14], [8, 14], [1, 8, 14],
    [2, 8, 14], [4, 7, 14], [4, 8, 14], [1, 4, 8, 14], [28], [1, 28],
    [2, 28], [1, 2, 28], [4, 28], [1, 4, 28], [2, 4, 28], [7, 28],
    [8, 28], [1, 8, 28], [2, 8, 28], [4, 7, 28], [4, 8, 28], [1, 4, 8, 28],
    [14, 28], [1, 14, 28], [2, 14, 28], [1, 2, 14, 28], [4, 14, 28], [1, 4, 14, 28],
    [2, 4, 14, 28], [7, 14, 28], [8, 14, 28], [1, 8, 14, 28], [2, 8, 14, 28], [4, 7, 14, 28],
    [4, 8, 14, 28], [1, 4, 8, 14, 28], [56]]

private def selectRow : List (List Nat) → Nat → List Nat
  | [], _ => []
  | xs :: _, 0 => xs
  | _ :: rows, k + 1 => selectRow rows k

def witness56 (m : Nat) := selectRow choices56 m
def cost56 (m : Nat) := (witness56 m).length

end Erdos18

namespace Erdos18

private def hasDigit (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => Nat.beq x y || hasDigit x ys

private def listedPairs (n : Nat) : Prop :=
  ∀ i j : Fin (n + 1), n = i.val * j.val → hasDigit i.val (divisors n) = true

private theorem splitBoth {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by
  cases x with
  | false => exact False.elim (Bool.noConfusion h)
  | true => exact ⟨rfl,h⟩

private theorem atEach {A : Type} {p : A → Bool} {xs : List A} (h : xs.all p = true)
    (x : A) (hx : x ∈ xs) : p x = true := by
  induction hx with
  | head => exact (splitBoth h).1
  | tail y _ ih => exact ih (splitBoth h).2

private theorem hasDigit_mem {x : Nat} {xs : List Nat}
    (h : hasDigit x xs = true) : x ∈ xs := by
  induction xs with
  | nil => exact False.elim (Bool.noConfusion h)
  | cons y ys ih =>
    change (Nat.beq x y || hasDigit x ys) = true at h
    cases t : Nat.beq x y with
    | false =>
      rw [t] at h
      exact List.Mem.tail y (ih h)
    | true =>
      rw [Nat.eq_of_beq_eq_true t]
      exact List.Mem.head _

private theorem divisor_listed {n d : Nat} (hn : 0 < n) (hp : listedPairs n)
    (h : 0 < d ∧ d ∣ n) : d ∈ divisors n := by
  obtain ⟨q,hq⟩ := h.2
  have pq : 0 < q := by
    cases q with
    | zero => exact False.elim ((Nat.ne_of_gt hn) (hq.trans (Nat.mul_zero d)))
    | succ q => exact Nat.succ_pos _
  have smallD : d ≤ n := by
    calc
      d = d * 1 := (Nat.mul_one d).symm
      _ ≤ d * q := Nat.mul_le_mul_left d pq
      _ = n := hq.symm
  have smallQ : q ≤ n := by
    calc
      q = 1 * q := (Nat.one_mul q).symm
      _ ≤ d * q := Nat.mul_le_mul_right q h.1
      _ = n := hq.symm
  exact hasDigit_mem (hp ⟨d,Nat.lt_succ_of_le smallD⟩ ⟨q,Nat.lt_succ_of_le smallQ⟩ hq)

private theorem separate (x : Nat) (xs : List Nat) : x ∈ xs ∨ x ∉ xs := by
  induction xs with
  | nil => exact Or.inr (fun h => by cases h)
  | cons y ys ih =>
    by_cases h : x = y
    · subst y
      exact Or.inl (List.Mem.head _)
    · rcases ih with yes | no
      · exact Or.inl (List.Mem.tail _ yes)
      · right
        intro hx
        cases hx with
        | head => exact h rfl
        | tail _ t => exact no t

private theorem pull {a : Nat} {xs : List Nat} (ha : a ∈ xs) (hd : xs.Nodup) :
    ∃ ys : List Nat, ys.Nodup ∧ (∀ x, x ∈ ys → x ∈ xs ∧ x ≠ a) ∧
      a + ys.sum = xs.sum ∧ ys.length + 1 = xs.length := by
  induction ha with
  | head tail =>
    cases hd with
    | cons hne ht =>
      exact ⟨tail,ht,fun x hx => ⟨List.Mem.tail _ hx, (hne x hx).symm⟩,rfl,rfl⟩
  | @tail y xs ha ih =>
    cases hd with
    | cons hne ht =>
      obtain ⟨ys,hy,sub,hs,hl⟩ := ih ht
      refine ⟨y :: ys,List.Pairwise.cons (fun x hx => hne x (sub x hx).1) hy,?_,?_,?_⟩
      · intro x hx
        cases hx with
        | head => exact ⟨List.Mem.head _,hne a ha⟩
        | tail _ h => exact ⟨List.Mem.tail _ (sub x h).1,(sub x h).2⟩
      · change a + (y + ys.sum) = y + xs.sum
        rw [← Nat.add_assoc, Nat.add_comm a, Nat.add_assoc, hs]
      · exact congrArg Nat.succ hl

private theorem mapped {x : Nat} {xs : List Nat} {xss : List (List Nat)} (h : xs ∈ xss) :
    x :: xs ∈ xss.map (x :: ·) := by
  induction h with
  | head => exact List.Mem.head _
  | tail t _ ih => exact List.Mem.tail _ ih

/-- Every distinct list drawn from ds has a representative in the executable
    enumeration. Both the sum and the number of summands are preserved. -/
theorem subsets_complete (ds xs : List Nat) (hd : xs.Nodup)
    (hin : ∀ x, x ∈ xs → x ∈ ds) :
    ∃ ys, ys ∈ subsets ds ∧ ys.sum = xs.sum ∧ ys.length = xs.length := by
  induction ds generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨[],List.Mem.head _,rfl,rfl⟩
    | cons x t => exact False.elim (by cases hin x (List.Mem.head _))
  | cons d ds ih =>
    rcases separate d xs with ha | ha
    · obtain ⟨zs,hz,hsub,hs,hl⟩ := pull ha hd
      have inside : ∀ x, x ∈ zs → x ∈ ds := by
        intro x hx
        have h := hin x (hsub x hx).1
        cases h with
        | head => exact False.elim ((hsub d hx).2 rfl)
        | tail _ h => exact h
      obtain ⟨ys,hy,sy,ly⟩ := ih zs hz inside
      exact ⟨d :: ys,List.mem_append_right (subsets ds) (mapped hy),
        (congrArg (d + ·) sy).trans hs, (congrArg Nat.succ ly).trans hl⟩
    · have inside : ∀ x, x ∈ xs → x ∈ ds := by
        intro x hx
        cases hin x hx with
        | head => exact False.elim (ha hx)
        | tail _ h => exact h
      obtain ⟨ys,hy,sy,ly⟩ := ih xs hd inside
      exact ⟨ys,List.mem_append_left _ hy,sy,ly⟩

private theorem pairs56 : listedPairs 56 := by
  unfold listedPairs
  decide +kernel

private theorem certificate :
    ∀ i : Fin 57, (witness56 i.val).Nodup ∧
      (witness56 i.val).all (fun d => Nat.ble 1 d && Nat.beq (d * (56 / d)) 56) = true ∧
      (witness56 i.val).sum = i.val ∧ cost56 i.val ≤ 5 ∧
      (cost56 i.val ≤ 4 ↔ i.val ≠ 55) := by decide +kernel

private theorem lower_certificate :
    (subsets (divisors 56)).all (fun xs => Nat.ble (cost56 xs.sum) xs.length) = true := by
  decide +kernel

/-- A witness using the claimed cost exists for every target in the interval. -/
theorem witness56_valid (m : Nat) (hm : m ≤ 56) :
    (witness56 m).Nodup ∧
      (∀ d, d ∈ witness56 m → 0 < d ∧ d ∣ 56) ∧ (witness56 m).sum = m := by
  have hc := certificate ⟨m,Nat.lt_succ_of_le hm⟩
  refine ⟨hc.1,?_,hc.2.2.1⟩
  intro d hd
  have ht := splitBoth (atEach hc.2.1 d hd)
  exact ⟨Nat.le_of_ble_eq_true ht.1, ⟨56 / d,(Nat.eq_of_beq_eq_true ht.2).symm⟩⟩

/-- Exact optimum for each target, even when the summands are presented in an arbitrary order. -/
theorem representable56_iff (m k : Nat) (hm : m ≤ 56) :
    Representable 56 m k ↔ cost56 m ≤ k := by
  constructor
  · rintro ⟨xs,hd,hdv,hs,hk⟩
    have incl : ∀ x, x ∈ xs → x ∈ divisors 56 :=
      fun x hx => divisor_listed (by decide) pairs56 (hdv x hx)
    obtain ⟨ys,hy,sy,ly⟩ := subsets_complete (divisors 56) xs hd incl
    have bound := Nat.le_of_ble_eq_true (atEach lower_certificate ys hy)
    rw [sy,hs,ly] at bound
    exact Nat.le_trans bound hk
  · intro hk
    have hw := witness56_valid m hm
    exact ⟨witness56 m,hw.1,hw.2.1,hw.2.2,hk⟩

/-- The target 55 is the unique one in the interval which defeats a four-term bound. -/
theorem four_terms_iff (m : Nat) (hm : m ≤ 56) :
    Representable 56 m 4 ↔ m ≠ 55 :=
  (representable56_iff m 4 hm).trans (certificate ⟨m,Nat.lt_succ_of_le hm⟩).2.2.2.2

theorem at_55 (k : Nat) : Representable 56 55 k ↔ 5 ≤ k :=
  representable56_iff 55 k (by decide)

/-- Every positive target through 56 admits at most k distinct summands exactly when k ≥ 5. -/
theorem covers56_iff (k : Nat) :
    (∀ m : Nat, 1 ≤ m → m ≤ 56 → Representable 56 m k) ↔ 5 ≤ k := by
  constructor
  · intro h
    exact (at_55 k).mp (h 55 (by decide) (by decide))
  · intro hk m _ hm
    exact (representable56_iff m k hm).mpr
      (Nat.le_trans (certificate ⟨m,Nat.lt_succ_of_le hm⟩).2.2.2.1 hk)

theorem practicalH_fiftysix : practicalH 56 = 5 := by decide +kernel

theorem practicalH_fiftysix_spec (k : Nat) :
    practicalH 56 ≤ k ↔ (∀ m : Nat, 1 ≤ m → m ≤ 56 → Representable 56 m k) := by
  rw [practicalH_fiftysix]
  exact (covers56_iff k).symm

/-- The numerical fallback in practicalH alone is not a coverage proof for arbitrary n. -/
theorem uncovered_example : practicalH 3 = 1 ∧ ∀ k, ¬ Representable 3 2 k := by
  refine ⟨by decide,?_⟩
  rintro k ⟨xs,hd,hdv,hs,_⟩
  have hp : listedPairs 3 := by unfold listedPairs; decide
  obtain ⟨ys,hy,sy,_⟩ := subsets_complete (divisors 3) xs hd
    (fun x hx => divisor_listed (by decide) hp (hdv x hx))
  have small : (subsets (divisors 3)).all (fun zs => !Nat.beq zs.sum 2) = true := by decide
  have no : (!Nat.beq ys.sum 2) = true := atEach small ys hy
  rw [sy,hs] at no
  exact Bool.noConfusion no

end Erdos18
