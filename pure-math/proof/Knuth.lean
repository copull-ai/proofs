set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.match.sparseCases false

/-
Copyright (c) 2026 Pure Mathematics Formalization Authors. All rights reserved.
Released under Apache 2.0 license.

# Impossibility of a partition into three directed Hamiltonian cycles on the binary cube.
The m = 2 case of Knuth's directed torus question, with vertex set {0,1}³.
Only this finite case is under consideration.
-/

namespace FormalConjectures.KnuthCycles

inductive Coord3 : Type where
  | c0 | c1 | c2

def beqC3 : Coord3 → Coord3 → Bool
  | .c0, .c0 | .c1, .c1 | .c2, .c2 => true
  | _, _ => false

/-- The 8 vertices `000 .. 111` of the 3-dimensional binary cube `(ZMod 2)³`. -/
inductive Vertex2 : Type where
  | v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7

def toBits3 : Vertex2 → Bool × Bool × Bool
  | .v0 => (false, false, false) | .v1 => (false, false, true)
  | .v2 => (false, true,  false) | .v3 => (false, true,  true)
  | .v4 => (true,  false, false) | .v5 => (true,  false, true)
  | .v6 => (true,  true,  false) | .v7 => (true,  true,  true)

def ofBits3 : Bool × Bool × Bool → Vertex2
  | (false, false, false) => .v0 | (false, false, true)  => .v1
  | (false, true,  false) => .v2 | (false, true,  true)  => .v3
  | (true,  false, false) => .v4 | (true,  false, true)  => .v5
  | (true,  true,  false) => .v6 | (true,  true,  true)  => .v7

end FormalConjectures.KnuthCycles

set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.match.sparseCases false

namespace FormalConjectures.KnuthCycles

theorem ofBits3_toBits3 (v : Vertex2) : ofBits3 (toBits3 v) = v := by cases v <;> rfl

def beqV : Vertex2 → Vertex2 → Bool
  | .v0, .v0 | .v1, .v1 | .v2, .v2 | .v3, .v3
  | .v4, .v4 | .v5, .v5 | .v6, .v6 | .v7, .v7 => true
  | _, _ => false

theorem beqV_self (v : Vertex2) : beqV v v = true := by cases v <;> rfl

theorem of_beqV {u v : Vertex2} (h : beqV u v = true) : u = v := by
  cases u <;> cases v <;> first | rfl | cases h

theorem beqV_eq_false_of_ne {u v : Vertex2} (hne : u ≠ v) : beqV u v = false := by
  cases h : beqV u v
  · rfl
  · exact absurd (of_beqV h) hne

/-- Coordinate flip `bumpAt b v` toggling coordinate `b ∈ {c0, c1, c2}` in `(ZMod 2)³`. -/
def bumpAt : Coord3 → Vertex2 → Vertex2
  | .c0, .v0 => .v4 | .c0, .v1 => .v5 | .c0, .v2 => .v6 | .c0, .v3 => .v7
  | .c0, .v4 => .v0 | .c0, .v5 => .v1 | .c0, .v6 => .v2 | .c0, .v7 => .v3
  | .c1, .v0 => .v2 | .c1, .v1 => .v3 | .c1, .v2 => .v0 | .c1, .v3 => .v1
  | .c1, .v4 => .v6 | .c1, .v5 => .v7 | .c1, .v6 => .v4 | .c1, .v7 => .v5
  | .c2, .v0 => .v1 | .c2, .v1 => .v0 | .c2, .v2 => .v3 | .c2, .v3 => .v2
  | .c2, .v4 => .v5 | .c2, .v5 => .v4 | .c2, .v6 => .v7 | .c2, .v7 => .v6

theorem bumpAt_involutive (b : Coord3) (v : Vertex2) : bumpAt b (bumpAt b v) = v := by
  cases b <;> cases v <;> rfl

def iterPerm (σ : Vertex2 → Vertex2) : Nat → Vertex2 → Vertex2
  | 0, v => v
  | k + 1, v => iterPerm σ k (σ v)

theorem iterPerm_step (σ : Vertex2 → Vertex2) : ∀ k : Nat, ∀ v : Vertex2,
    iterPerm σ (k + 1) v = σ (iterPerm σ k v)
  | 0, _ => rfl
  | k + 1, v => iterPerm_step σ k (σ v)

def IsDirectedHamiltonianCycle2 (σ : Vertex2 → Vertex2) : Prop :=
  (∀ v : Vertex2, ∃ b : Coord3, σ v = bumpAt b v) ∧
  iterPerm σ 8 .v0 = .v0 ∧
  (∀ w : Vertex2, ∃ k : Nat, k < 8 ∧ iterPerm σ k .v0 = w)

def HasHamiltonianArcDecomposition2 : Prop :=
  ∃ σ0 σ1 σ2 : Vertex2 → Vertex2,
    IsDirectedHamiltonianCycle2 σ0 ∧
    IsDirectedHamiltonianCycle2 σ1 ∧
    IsDirectedHamiltonianCycle2 σ2 ∧
    (∀ v : Vertex2, ∀ b : Coord3,
      σ0 v = bumpAt b v ∨ σ1 v = bumpAt b v ∨ σ2 v = bumpAt b v) ∧
    (∀ v : Vertex2, σ0 v ≠ σ1 v ∧ σ0 v ≠ σ2 v ∧ σ1 v ≠ σ2 v)

def nextDir : Coord3 → Bool → Coord3
  | .c0, false => .c1 | .c0, true => .c2
  | .c1, false => .c0 | .c1, true => .c2
  | .c2, false => .c0 | .c2, true => .c1

theorem mem_nextDir {prev cur : Coord3} (hne : cur ≠ prev) :
    cur = nextDir prev false ∨ cur = nextDir prev true := by
  cases prev <;> cases cur <;> first | exact absurd rfl hne | exact Or.inl rfl | exact Or.inr rfl

def allVerts2 : List Vertex2 := [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7]

def memVert (w : Vertex2) : List Vertex2 → Bool
  | [] => false
  | x :: xs => beqV w x || memVert w xs

theorem memVert_true_of_mem {w : Vertex2} : ∀ {xs : List Vertex2},
    w ∈ xs → memVert w xs = true
  | _, .head _ => by dsimp [memVert]; rw [beqV_self, Bool.true_or]
  | _ :: _, .tail _ h => by dsimp [memVert]; rw [memVert_true_of_mem h, Bool.or_true]

def eraseFirst (w : Vertex2) : List Vertex2 → List Vertex2
  | [] => []
  | x :: xs => cond (beqV w x) xs (x :: eraseFirst w xs)

theorem eraseFirst_len_lt {w : Vertex2} : ∀ {xs : List Vertex2},
    memVert w xs = true → (eraseFirst w xs).length + 1 ≤ xs.length := by
  intro xs; induction xs with
  | nil => intro h; nomatch h
  | cons x xs' ih =>
    intro h; unfold eraseFirst
    cases hwx : beqV w x
    · dsimp [cond]; unfold memVert at h; rw [hwx, Bool.false_or] at h
      exact Nat.succ_le_succ (ih h)
    · dsimp [cond]; exact Nat.le_refl _

theorem memVert_eraseFirst {v w : Vertex2} (hvw : v ≠ w) : ∀ {xs : List Vertex2},
    memVert v xs = true → memVert v (eraseFirst w xs) = true := by
  intro xs; induction xs with
  | nil => intro h; nomatch h
  | cons x xs' ih =>
    intro h; unfold eraseFirst
    cases hwx : beqV w x
    · dsimp [cond]; unfold memVert at h ⊢
      cases hvx : beqV v x
      · rw [hvx] at h; rw [Bool.false_or] at h ⊢; exact ih h
      · rfl
    · dsimp [cond]; unfold memVert at h
      have hvx_ne : v ≠ x := fun hv => hvw (hv.trans (of_beqV hwx).symm)
      rw [beqV_eq_false_of_ne hvx_ne, Bool.false_or] at h; exact h

private def pwNeBool : List Vertex2 → Bool
  | [] => true
  | x :: xs => !(memVert x xs) && pwNeBool xs


private theorem splitBoth {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => exact False.elim (Bool.noConfusion h)
  | true => exact ⟨rfl, h⟩

private theorem joinBoth {a b : Bool} (h : a = true ∧ b = true) : (a && b) = true := by
  rw [h.1,h.2]
  rfl

private theorem splitEither {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | false => exact Or.inr h
  | true => exact Or.inl rfl

private theorem allEach {A : Type} {p : A → Bool} {xs : List A} (h : xs.all p = true)
    (x : A) (hx : x ∈ xs) : p x = true := by
  induction hx with
  | head => exact (splitBoth h).1
  | tail y _ ih => exact ih (splitBoth h).2

private theorem eachAll {A : Type} {p : A → Bool} {xs : List A}
    (h : ∀ x : A, x ∈ xs → p x = true) : xs.all p = true := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    exact joinBoth ⟨h y (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail y hx))⟩

private theorem pairwise_of_pwNeBool : ∀ {xs : List Vertex2},
    pwNeBool xs = true → xs.Pairwise (· ≠ ·)
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    have ⟨hnot, hrest⟩ := splitBoth h
    refine List.Pairwise.cons (fun y hy heq => ?_) (pairwise_of_pwNeBool hrest)
    rw [heq, memVert_true_of_mem hy] at hnot; nomatch hnot

theorem no_list_len_lt_8_covers_allVerts2 (orb : List Vertex2)
    (hcov : ∀ w : Vertex2, memVert w orb = true) : 8 ≤ orb.length := by
  have hstep : ∀ (vs : List Vertex2), vs.Pairwise (· ≠ ·) →
      ∀ (cur : List Vertex2), (∀ w : Vertex2, w ∈ vs → memVert w cur = true) → vs.length ≤ cur.length := by
    intro vs hpw; induction hpw with
    | nil => intro _ _; exact Nat.zero_le _
    | @cons v rest hnot _ ih =>
      intro cur hmem
      have hv : memVert v cur = true := hmem v (List.Mem.head _)
      have hrest : ∀ w : Vertex2, w ∈ rest → memVert w (eraseFirst v cur) = true :=
        fun w hw => memVert_eraseFirst (hnot w hw).symm (hmem w (List.Mem.tail v hw))
      exact Nat.le_trans (Nat.succ_le_succ (ih (eraseFirst v cur) hrest)) (eraseFirst_len_lt hv)
  exact hstep allVerts2 (pairwise_of_pwNeBool rfl) orb (fun w _ => hcov w)

def dropAt : Nat → List Vertex2 → List Vertex2
  | _, [] => []
  | 0, _ :: xs => xs
  | k + 1, x :: xs => x :: dropAt k xs

theorem dropAt_len : ∀ (k : Nat) (xs : List Vertex2), k < xs.length →
    (dropAt k xs).length + 1 = xs.length := by
  intro k; induction k with
  | zero => intro xs h; cases xs with | nil => nomatch h | cons _ _ => rfl
  | succ k' ih =>
    intro xs h; cases xs with
    | nil => nomatch h
    | cons _ xs' => exact congrArg Nat.succ (ih xs' (Nat.lt_of_succ_lt_succ h))

def getVert : List Vertex2 → Nat → Vertex2
  | [], _ => .v0
  | x :: _, 0 => x
  | _ :: xs, m + 1 => getVert xs m

theorem memVert_getVert : ∀ (xs : List Vertex2) (m : Nat),
    m < xs.length → memVert (getVert xs m) xs = true := by
  intro xs; induction xs with
  | nil => intro _ hm; nomatch hm
  | cons x xs' ih =>
    intro m hm; cases m with
    | zero => dsimp [getVert, memVert]; rw [beqV_self]; rfl
    | succ m' =>
      dsimp [getVert, memVert]
      cases beqV (getVert xs' m') x
      · rw [Bool.false_or]; exact ih m' (Nat.lt_of_succ_lt_succ hm)
      · rfl

theorem memVert_dropAt_of_ne : ∀ (xs : List Vertex2) (m k : Nat),
    m < xs.length → m ≠ k → memVert (getVert xs m) (dropAt k xs) = true := by
  intro xs; induction xs with
  | nil => intro _ _ hm _; nomatch hm
  | cons x xs' ih =>
    intro m k hm hne
    cases m with
    | zero =>
      cases k with
      | zero => exact absurd rfl hne
      | succ _ => dsimp [getVert, dropAt, memVert]; rw [beqV_self]; rfl
    | succ m' =>
      cases k with
      | zero => exact memVert_getVert xs' m' (Nat.lt_of_succ_lt_succ hm)
      | succ k' =>
        dsimp [getVert, dropAt, memVert]
        cases beqV (getVert xs' m') x
        · rw [Bool.false_or]
          exact ih m' k' (Nat.lt_of_succ_lt_succ hm) (fun h => hne (congrArg Nat.succ h))
        · rfl

theorem getVert_8 (g : Nat → Vertex2) : ∀ m : Nat, m < 8 →
    getVert [g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7] m = g m := by
  intro m hm
  cases m with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => rfl
        | succ m =>
          cases m with
          | zero => rfl
          | succ m =>
            cases m with
            | zero => rfl
            | succ m =>
              cases m with
              | zero => rfl
              | succ m =>
                cases m with
                | zero => rfl
                | succ m =>
                  exact False.elim (Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hm)))))))))

theorem ham_orbit_inj {σ : Vertex2 → Vertex2} (hσ : IsDirectedHamiltonianCycle2 σ)
    {i j : Nat} (hi : i < 8) (hj : j < 8)
    (heq : iterPerm σ i .v0 = iterPerm σ j .v0) : i = j := by
  by_cases hij : i = j
  · exact hij
  · let orb8 : List Vertex2 :=
      [iterPerm σ 0 .v0, iterPerm σ 1 .v0, iterPerm σ 2 .v0, iterPerm σ 3 .v0,
       iterPerm σ 4 .v0, iterPerm σ 5 .v0, iterPerm σ 6 .v0, iterPerm σ 7 .v0]
    have hget : ∀ m : Nat, m < 8 → getVert orb8 m = iterPerm σ m .v0 :=
      getVert_8 (fun m => iterPerm σ m .v0)
    let orb7 := dropAt j orb8
    have hlen7 : orb7.length = 7 := Nat.succ.inj (dropAt_len j orb8 hj)
    have hcov : ∀ w : Vertex2, memVert w orb7 = true := by
      intro w
      rcases hσ.2.2 w with ⟨m, hm8, hmw⟩
      rw [← hmw]
      by_cases hmj : m = j
      · rw [hmj, ← heq, ← hget i hi]; exact memVert_dropAt_of_ne orb8 i j hi hij
      · rw [← hget m hm8]; exact memVert_dropAt_of_ne orb8 m j hm8 hmj
    have h8le7 := no_list_len_lt_8_covers_allVerts2 orb7 hcov
    rw [hlen7] at h8le7; nomatch h8le7

inductive Walk6 : Type where
  | mk : Bool → Bool → Bool → Bool → Bool → Bool → Walk6

def beqB : Bool → Bool → Bool
  | false, false | true, true => true
  | _, _ => false

theorem of_beqB {a b : Bool} (h : beqB a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

def beqWB : Walk6 → Walk6 → Bool
  | .mk a1 a2 a3 a4 a5 a6, .mk b1 b2 b3 b4 b5 b6 =>
    beqB a1 b1 && beqB a2 b2 && beqB a3 b3 && beqB a4 b4 && beqB a5 b5 && beqB a6 b6

theorem of_beqWB {a b : Walk6} (h : beqWB a b = true) : a = b := by
  rcases a with ⟨a1, a2, a3, a4, a5, a6⟩
  rcases b with ⟨b1, b2, b3, b4, b5, b6⟩
  dsimp [beqWB] at h
  have ⟨h15, h6⟩ := splitBoth h
  have ⟨h14, h5⟩ := splitBoth h15
  have ⟨h13, h4⟩ := splitBoth h14
  have ⟨h12, h3⟩ := splitBoth h13
  have ⟨h1, h2⟩ := splitBoth h12
  rw [of_beqB h1, of_beqB h2, of_beqB h3, of_beqB h4, of_beqB h5, of_beqB h6]

def memWB (x : Walk6) : List Walk6 → Bool
  | [] => false
  | y :: ys => beqWB x y || memWB x ys

theorem mem_of_memWB {x : Walk6} : ∀ {ys : List Walk6}, memWB x ys = true → x ∈ ys
  | [], h => nomatch h
  | y :: ys, h => by
    dsimp [memWB] at h
    rcases splitEither h with heq | hrest
    · rw [of_beqWB heq]; exact List.Mem.head _
    · exact List.Mem.tail y (mem_of_memWB hrest)

private def withV (v : Vertex2) (k : Vertex2 → List Vertex2) : List Vertex2 :=
  match v with
  | .v0 => k .v0 | .v1 => k .v1 | .v2 => k .v2 | .v3 => k .v3
  | .v4 => k .v4 | .v5 => k .v5 | .v6 => k .v6 | .v7 => k .v7

private theorem withV_eq (v : Vertex2) (k : Vertex2 → List Vertex2) : withV v k = k v := by
  cases v <;> rfl

private def withC3 (b : Coord3) (k : Coord3 → List Vertex2) : List Vertex2 :=
  match b with
  | .c0 => k .c0 | .c1 => k .c1 | .c2 => k .c2

private theorem withC3_eq (b : Coord3) (k : Coord3 → List Vertex2) : withC3 b k = k b := by
  cases b <;> rfl

def traceList : Coord3 → Vertex2 → List Bool → List Vertex2
  | b, v, [] => withV (bumpAt b v) (fun u => [v, u])
  | b, v, t :: ts =>
    withV (bumpAt b v) (fun u => withC3 (nextDir b t) (fun b1 => v :: traceList b1 u ts))

def traceWalk6 (b0 : Coord3) : Walk6 → List Vertex2
  | .mk t1 t2 t3 t4 t5 t6 => traceList b0 .v0 [t1, t2, t3, t4, t5, t6]

def isCubeArcBool (u v : Vertex2) : Bool :=
  beqV v (bumpAt .c0 u) || beqV v (bumpAt .c1 u) || beqV v (bumpAt .c2 u)

def isValidHamWalk (vs : List Vertex2) : Bool :=
  match vs with
  | [x0, x1, x2, x3, x4, x5, x6, x7] =>
    let l := [x0, x1, x2, x3, x4, x5, x6, x7]
    isCubeArcBool x7 x0 && allVerts2.all (fun w => memVert w l)
  | _ => false

def nextInWalk (v : Vertex2) : List Vertex2 → Vertex2
  | [x0, x1, x2, x3, x4, x5, x6, x7] =>
    cond (beqV v x0) x1
      (cond (beqV v x1) x2
        (cond (beqV v x2) x3
          (cond (beqV v x3) x4
            (cond (beqV v x4) x5
              (cond (beqV v x5) x6
                (cond (beqV v x6) x7 x0))))))
  | _ => v

def remArc (u a b : Vertex2) : Vertex2 :=
  let n0 := bumpAt .c0 u
  let n1 := bumpAt .c1 u
  let n2 := bumpAt .c2 u
  cond (!(beqV n0 a) && !(beqV n0 b)) n0
    (cond (!(beqV n1 a) && !(beqV n1 b)) n1 n2)

private def withV1 (v : Vertex2) (k : Vertex2 → Vertex2) : Vertex2 :=
  match v with
  | .v0 => k .v0 | .v1 => k .v1 | .v2 => k .v2 | .v3 => k .v3
  | .v4 => k .v4 | .v5 => k .v5 | .v6 => k .v6 | .v7 => k .v7

private theorem withV1_eq (v : Vertex2) (k : Vertex2 → Vertex2) : withV1 v k = k v := by
  cases v <;> rfl

def strictIter (f : Vertex2 → Vertex2) : Nat → Vertex2 → Vertex2
  | 0, v => v
  | k + 1, v => withV1 (f v) (strictIter f k)

def thirdIsHamCycle (w0 w1 : List Vertex2) : Bool :=
  let f2 := fun v => remArc v (nextInWalk v w0) (nextInWalk v w1)
  let c2 := [
    strictIter f2 0 .v0, strictIter f2 1 .v0, strictIter f2 2 .v0, strictIter f2 3 .v0,
    strictIter f2 4 .v0, strictIter f2 5 .v0, strictIter f2 6 .v0, strictIter f2 7 .v0
  ]
  allVerts2.all (fun v => !(beqV (nextInWalk v w0) (nextInWalk v w1))) &&
  beqV (strictIter f2 8 .v0) .v0 &&
  allVerts2.all (fun w => memVert w c2)

def allBool (p : Bool → Bool) : Bool := p false && p true

theorem of_allBool {p : Bool → Bool} (h : allBool p = true) (b : Bool) : p b = true := by
  have ⟨hf, ht⟩ := splitBoth h
  cases b
  · exact hf
  · exact ht

def validBits0 : List Walk6 :=
  [.mk false false true  false false false,
   .mk false true  true  false false true,
   .mk true  false false false true  false,
   .mk true  true  true  false true  true]

def validBits1 : List Walk6 :=
  [.mk false false true  true  false false,
   .mk false true  false false false true,
   .mk true  false true  true  true  false,
   .mk true  true  false false true  true]

private theorem all_walk_certs :
    ((allBool fun a1 => allBool fun a2 => allBool fun a3 =>
      allBool fun a4 => allBool fun a5 => allBool fun a6 =>
        !(isValidHamWalk (traceWalk6 .c0 (.mk a1 a2 a3 a4 a5 a6))) ||
        memWB (.mk a1 a2 a3 a4 a5 a6) validBits0) &&
     (allBool fun b1 => allBool fun b2 => allBool fun b3 =>
      allBool fun b4 => allBool fun b5 => allBool fun b6 =>
        !(isValidHamWalk (traceWalk6 .c1 (.mk b1 b2 b3 b4 b5 b6))) ||
        memWB (.mk b1 b2 b3 b4 b5 b6) validBits1) &&
     (validBits0.all fun tb0 => validBits1.all fun tb1 =>
        !(thirdIsHamCycle (traceWalk6 .c0 tb0) (traceWalk6 .c1 tb1)))) = true := by decide

theorem no_valid_walk_pair (tb0 tb1 : Walk6)
    (h0 : isValidHamWalk (traceWalk6 .c0 tb0) = true)
    (h1 : isValidHamWalk (traceWalk6 .c1 tb1) = true) :
    thirdIsHamCycle (traceWalk6 .c0 tb0) (traceWalk6 .c1 tb1) = false := by
  have ⟨c01, cdisj⟩ := splitBoth all_walk_certs
  have ⟨c0, c1⟩ := splitBoth c01
  have hm0 : tb0 ∈ validBits0 := by
    rcases tb0 with ⟨a1, a2, a3, a4, a5, a6⟩
    have c := of_allBool (of_allBool (of_allBool (of_allBool (of_allBool (of_allBool c0 a1) a2) a3) a4) a5) a6
    rw [h0] at c; exact mem_of_memWB c
  have hm1 : tb1 ∈ validBits1 := by
    rcases tb1 with ⟨b1, b2, b3, b4, b5, b6⟩
    have c := of_allBool (of_allBool (of_allBool (of_allBool (of_allBool (of_allBool c1 b1) b2) b3) b4) b5) b6
    rw [h1] at c; exact mem_of_memWB c
  have hall := allEach (allEach cdisj tb0 hm0) tb1 hm1
  cases h3 : thirdIsHamCycle (traceWalk6 .c0 tb0) (traceWalk6 .c1 tb1)
  · rfl
  · rw [h3] at hall; nomatch hall

private theorem cond_true_v (a b : Vertex2) : cond true a b = a := rfl
private theorem cond_false_v (a b : Vertex2) : cond false a b = b := rfl

private theorem nextInWalk_orbit {f : Nat → Vertex2}
    (gne : ∀ {i j : Nat}, i < 8 → j < 8 → i ≠ j → beqV (f i) (f j) = false) :
    ∀ {m : Nat}, m < 8 →
      nextInWalk (f m) [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7] =
        cond (Nat.beq m 7) (f 0) (f (m + 1)) := by
  have c0 : 0 < 8 := Nat.le_of_ble_eq_true rfl
  have c1 : 1 < 8 := Nat.le_of_ble_eq_true rfl
  have c2 : 2 < 8 := Nat.le_of_ble_eq_true rfl
  have c3 : 3 < 8 := Nat.le_of_ble_eq_true rfl
  have c4 : 4 < 8 := Nat.le_of_ble_eq_true rfl
  have c5 : 5 < 8 := Nat.le_of_ble_eq_true rfl
  have c6 : 6 < 8 := Nat.le_of_ble_eq_true rfl
  have c7 : 7 < 8 := Nat.le_of_ble_eq_true rfl
  intro m hm
  cases m with
  | zero => dsimp only [nextInWalk]; rw [beqV_self, cond_true_v]; rfl
  | succ m =>
    cases m with
    | zero => dsimp only [nextInWalk]; rw [gne c1 c0 (by decide), cond_false_v, beqV_self, cond_true_v]; rfl
    | succ m =>
      cases m with
      | zero => dsimp only [nextInWalk]; rw [gne c2 c0 (by decide), cond_false_v, gne c2 c1 (by decide), cond_false_v, beqV_self, cond_true_v]; rfl
      | succ m =>
        cases m with
        | zero => dsimp only [nextInWalk]; rw [gne c3 c0 (by decide), cond_false_v, gne c3 c1 (by decide), cond_false_v, gne c3 c2 (by decide), cond_false_v, beqV_self, cond_true_v]; rfl
        | succ m =>
          cases m with
          | zero => dsimp only [nextInWalk]; rw [gne c4 c0 (by decide), cond_false_v, gne c4 c1 (by decide), cond_false_v, gne c4 c2 (by decide), cond_false_v, gne c4 c3 (by decide), cond_false_v, beqV_self, cond_true_v]; rfl
          | succ m =>
            cases m with
            | zero => dsimp only [nextInWalk]; rw [gne c5 c0 (by decide), cond_false_v, gne c5 c1 (by decide), cond_false_v, gne c5 c2 (by decide), cond_false_v, gne c5 c3 (by decide), cond_false_v, gne c5 c4 (by decide), cond_false_v, beqV_self, cond_true_v]; rfl
            | succ m =>
              cases m with
              | zero => dsimp only [nextInWalk]; rw [gne c6 c0 (by decide), cond_false_v, gne c6 c1 (by decide), cond_false_v, gne c6 c2 (by decide), cond_false_v, gne c6 c3 (by decide), cond_false_v, gne c6 c4 (by decide), cond_false_v, gne c6 c5 (by decide), cond_false_v, beqV_self, cond_true_v]; rfl
              | succ m =>
                cases m with
                | zero => dsimp only [nextInWalk]; rw [gne c7 c0 (by decide), cond_false_v, gne c7 c1 (by decide), cond_false_v, gne c7 c2 (by decide), cond_false_v, gne c7 c3 (by decide), cond_false_v, gne c7 c4 (by decide), cond_false_v, gne c7 c5 (by decide), cond_false_v, gne c7 c6 (by decide), cond_false_v]; rfl
                | succ m =>
                  exact False.elim (Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hm)))))))))

theorem extract_walk_code {σ : Vertex2 → Vertex2} (hσ : IsDirectedHamiltonianCycle2 σ)
    {b0 : Coord3} (hb0 : σ .v0 = bumpAt b0 .v0) :
    ∃ tb : Walk6,
      isValidHamWalk (traceWalk6 b0 tb) = true ∧
      ∀ v : Vertex2, σ v = nextInWalk v (traceWalk6 b0 tb) := by
  let f : Nat → Vertex2 := fun k => iterPerm σ k .v0
  have step_eq : ∀ k : Nat, f (k + 1) = σ (f k) := fun k => iterPerm_step σ k .v0
  rcases hσ.1 (f 1) with ⟨b1, hb1⟩; rcases hσ.1 (f 2) with ⟨b2, hb2⟩
  rcases hσ.1 (f 3) with ⟨b3, hb3⟩; rcases hσ.1 (f 4) with ⟨b4, hb4⟩
  rcases hσ.1 (f 5) with ⟨b5, hb5⟩; rcases hσ.1 (f 6) with ⟨b6, hb6⟩
  rcases hσ.1 (f 7) with ⟨b7, hb7⟩
  have no_backtrack : ∀ (k : Nat), k + 2 < 8 →
      ∀ {bk bk1 : Coord3}, σ (f k) = bumpAt bk (f k) →
        σ (f (k + 1)) = bumpAt bk1 (f (k + 1)) → bk1 ≠ bk := by
    intro k hk2 bk bk1 hbk hbk1 heq
    have hback : f (k + 2) = f k := by
      rw [step_eq (k + 1), hbk1, heq, step_eq k, hbk, bumpAt_involutive]
    have hinj := ham_orbit_inj hσ hk2 (Nat.lt_trans (Nat.lt_succ_self k) (Nat.lt_trans (Nat.lt_succ_self _) hk2)) hback
    exact absurd hinj (fun h => Nat.ne_of_gt (Nat.lt_succ_of_lt (Nat.lt_succ_self k)) h)
  have hne1 : b1 ≠ b0 := no_backtrack 0 (Nat.le_of_ble_eq_true rfl) hb0 hb1
  have hne2 : b2 ≠ b1 := no_backtrack 1 (Nat.le_of_ble_eq_true rfl) hb1 hb2
  have hne3 : b3 ≠ b2 := no_backtrack 2 (Nat.le_of_ble_eq_true rfl) hb2 hb3
  have hne4 : b4 ≠ b3 := no_backtrack 3 (Nat.le_of_ble_eq_true rfl) hb3 hb4
  have hne5 : b5 ≠ b4 := no_backtrack 4 (Nat.le_of_ble_eq_true rfl) hb4 hb5
  have hne6 : b6 ≠ b5 := no_backtrack 5 (Nat.le_of_ble_eq_true rfl) hb5 hb6
  let tb : Walk6 := .mk (beqC3 b1 (nextDir b0 true)) (beqC3 b2 (nextDir b1 true))
                        (beqC3 b3 (nextDir b2 true)) (beqC3 b4 (nextDir b3 true))
                        (beqC3 b5 (nextDir b4 true)) (beqC3 b6 (nextDir b5 true))
  have pick_t : ∀ {prev cur : Coord3}, cur ≠ prev →
      nextDir prev (beqC3 cur (nextDir prev true)) = cur := by
    intro prev cur hne
    rcases mem_nextDir hne with h | h <;> (rw [h]; cases prev <;> rfl)
  let orb8 : List Vertex2 := [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7]
  have hw_eq : traceWalk6 b0 tb = orb8 := by
    have e1 : bumpAt b0 (f 0) = f 1 := hb0.symm
    have e2 : bumpAt b1 (f 1) = f 2 := by rw [← hb1, ← step_eq 1]
    have e3 : bumpAt b2 (f 2) = f 3 := by rw [← hb2, ← step_eq 2]
    have e4 : bumpAt b3 (f 3) = f 4 := by rw [← hb3, ← step_eq 3]
    have e5 : bumpAt b4 (f 4) = f 5 := by rw [← hb4, ← step_eq 4]
    have e6 : bumpAt b5 (f 5) = f 6 := by rw [← hb5, ← step_eq 5]
    have e7 : bumpAt b6 (f 6) = f 7 := by rw [← hb6, ← step_eq 6]
    change traceList b0 (f 0) _ = orb8
    unfold traceList; rw [withV_eq, withC3_eq, e1, pick_t hne1]
    unfold traceList; rw [withV_eq, withC3_eq, e2, pick_t hne2]
    unfold traceList; rw [withV_eq, withC3_eq, e3, pick_t hne3]
    unfold traceList; rw [withV_eq, withC3_eq, e4, pick_t hne4]
    unfold traceList; rw [withV_eq, withC3_eq, e5, pick_t hne5]
    unfold traceList; rw [withV_eq, withC3_eq, e6, pick_t hne6]
    unfold traceList; rw [withV_eq, e7]
  have hget : ∀ m : Nat, m < 8 → getVert orb8 m = f m := getVert_8 f
  have hv8 : σ (f 7) = f 0 := by have h8 := hσ.2.1; rw [iterPerm_step σ 7 .v0] at h8; exact h8
  refine ⟨tb, ?_, ?_⟩
  · rw [hw_eq]; unfold isValidHamWalk
    refine joinBoth ⟨?_, ?_⟩
    · rw [hb7] at hv8; unfold isCubeArcBool
      cases b7
      · rw [hv8, beqV_self]; rfl
      · rw [hv8, beqV_self, Bool.or_true, Bool.true_or]
      · rw [hv8, beqV_self, Bool.or_true]
    · apply eachAll
      intro w _
      rcases hσ.2.2 w with ⟨m, hm8, hmw⟩
      have hmw' : f m = w := hmw
      rw [← hmw', ← hget m hm8]; exact memVert_getVert orb8 m hm8
  · intro v; rw [hw_eq]
    rcases hσ.2.2 v with ⟨m, hm8, hmv⟩
    have hmv' : f m = v := hmv
    rw [← hmv']
    have gne : ∀ {i j : Nat}, i < 8 → j < 8 → i ≠ j → beqV (f i) (f j) = false :=
      fun hi hj hij => beqV_eq_false_of_ne (fun heq => hij (ham_orbit_inj hσ hi hj heq))
    rw [nextInWalk_orbit (f := f) gne hm8]
    cases hm7 : Nat.beq m 7
    · dsimp [cond]; exact (step_eq m).symm
    · dsimp [cond]; rw [Nat.eq_of_beq_eq_true hm7]; exact hv8

private theorem apart {x y : Vertex2} (hx : beqV x y = false) : x ≠ y := by
  intro he
  rw [he, beqV_self] at hx
  exact Bool.noConfusion hx

private theorem c0_ne_c1 (v : Vertex2) : bumpAt .c0 v ≠ bumpAt .c1 v := by cases v <;> exact apart rfl
private theorem c0_ne_c2 (v : Vertex2) : bumpAt .c0 v ≠ bumpAt .c2 v := by cases v <;> exact apart rfl
private theorem c1_ne_c2 (v : Vertex2) : bumpAt .c1 v ≠ bumpAt .c2 v := by cases v <;> exact apart rfl

theorem third_cycle_true_of_decomp
    (τ0 τ1 τ2 : Vertex2 → Vertex2)
    (ht2 : IsDirectedHamiltonianCycle2 τ2)
    (htcov : ∀ v : Vertex2, ∀ b : Coord3, τ0 v = bumpAt b v ∨ τ1 v = bumpAt b v ∨ τ2 v = bumpAt b v)
    (htdisj : ∀ v : Vertex2, τ0 v ≠ τ1 v ∧ τ0 v ≠ τ2 v ∧ τ1 v ≠ τ2 v)
    (w0 w1 : List Vertex2)
    (hw0_eq : ∀ v : Vertex2, τ0 v = nextInWalk v w0)
    (hw1_eq : ∀ v : Vertex2, τ1 v = nextInWalk v w1) :
    thirdIsHamCycle w0 w1 = true := by
  have hτ2_eq : ∀ v : Vertex2, τ2 v = remArc v (nextInWalk v w0) (nextInWalk v w1) := by
    intro v
    rw [← hw0_eq v, ← hw1_eq v]
    rcases ht2.1 v with ⟨b, hb⟩
    have ⟨_, hd02, hd12⟩ := htdisj v
    unfold remArc; dsimp only
    cases b
    · rw [hb] at hd02 hd12 ⊢
      rw [beqV_eq_false_of_ne hd02.symm, beqV_eq_false_of_ne hd12.symm]; rfl
    · rw [hb] at hd02 hd12 ⊢
      have hf0 : (!(beqV (bumpAt .c0 v) (τ0 v)) && !(beqV (bumpAt .c0 v) (τ1 v))) = false := by
        rcases htcov v .c0 with h | h | h
        · rw [← h, beqV_self]; rfl
        · rw [← h, beqV_self]; cases beqV (τ1 v) (τ0 v) <;> rfl
        · exact absurd (h.symm.trans hb) (c0_ne_c1 v)
      rw [hf0, beqV_eq_false_of_ne hd02.symm, beqV_eq_false_of_ne hd12.symm]; rfl
    · rw [hb] at hd02 hd12 ⊢
      have hf0 : (!(beqV (bumpAt .c0 v) (τ0 v)) && !(beqV (bumpAt .c0 v) (τ1 v))) = false := by
        rcases htcov v .c0 with h | h | h
        · rw [← h, beqV_self]; rfl
        · rw [← h, beqV_self]; cases beqV (τ1 v) (τ0 v) <;> rfl
        · exact absurd (h.symm.trans hb) (c0_ne_c2 v)
      have hf1 : (!(beqV (bumpAt .c1 v) (τ0 v)) && !(beqV (bumpAt .c1 v) (τ1 v))) = false := by
        rcases htcov v .c1 with h | h | h
        · rw [← h, beqV_self]; rfl
        · rw [← h, beqV_self]; cases beqV (τ1 v) (τ0 v) <;> rfl
        · exact absurd (h.symm.trans hb) (c1_ne_c2 v)
      rw [hf0, hf1]; rfl
  let f2 := fun v => remArc v (nextInWalk v w0) (nextInWalk v w1)
  have iter_f2 : ∀ k : Nat, ∀ u : Vertex2, iterPerm τ2 k u = strictIter f2 k u := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k' ih => intro u; unfold iterPerm strictIter; rw [withV1_eq, hτ2_eq u]; exact ih (f2 u)
  let c2 := [strictIter f2 0 .v0, strictIter f2 1 .v0, strictIter f2 2 .v0, strictIter f2 3 .v0,
             strictIter f2 4 .v0, strictIter f2 5 .v0, strictIter f2 6 .v0, strictIter f2 7 .v0]
  have hget_c2 : ∀ m : Nat, m < 8 → getVert c2 m = strictIter f2 m .v0 :=
    getVert_8 (fun m => strictIter f2 m .v0)
  unfold thirdIsHamCycle
  refine joinBoth ⟨joinBoth ⟨?_, ?_⟩, ?_⟩
  · apply eachAll
    intro u _; rw [← hw0_eq u, ← hw1_eq u, beqV_eq_false_of_ne (htdisj u).1]; rfl
  · rw [← iter_f2 8 .v0, ht2.2.1, beqV_self]
  · apply eachAll
    intro w _; rcases ht2.2.2 w with ⟨m, hm8, hmw⟩
    rw [← hmw, iter_f2 m .v0, ← hget_c2 m hm8]; exact memVert_getVert c2 m hm8

theorem cube_hamiltonian_arc_decomposition_impossible_m2 :
    ¬ HasHamiltonianArcDecomposition2 := by
  rintro ⟨σ0, σ1, σ2, h0, h1, h2, hcov, hdisj⟩
  have refute_ord : ∀ (τ0 τ1 τ2 : Vertex2 → Vertex2),
      IsDirectedHamiltonianCycle2 τ0 → IsDirectedHamiltonianCycle2 τ1 → IsDirectedHamiltonianCycle2 τ2 →
      τ0 .v0 = bumpAt .c0 .v0 → τ1 .v0 = bumpAt .c1 .v0 →
      (∀ v b, τ0 v = bumpAt b v ∨ τ1 v = bumpAt b v ∨ τ2 v = bumpAt b v) →
      (∀ v, τ0 v ≠ τ1 v ∧ τ0 v ≠ τ2 v ∧ τ1 v ≠ τ2 v) → False := by
    intro τ0 τ1 τ2 ht0 ht1 ht2 hb0 hb1 htcov htdisj
    rcases extract_walk_code ht0 hb0 with ⟨tb0, hw0_val, hw0_eq⟩
    rcases extract_walk_code ht1 hb1 with ⟨tb1, hw1_val, hw1_eq⟩
    have htrue := third_cycle_true_of_decomp τ0 τ1 τ2 ht2 htcov htdisj _ _ hw0_eq hw1_eq
    have hfalse := no_valid_walk_pair tb0 tb1 hw0_val hw1_val
    exact Bool.noConfusion (htrue.symm.trans hfalse)
  rcases hcov .v0 .c0 with hc0_0 | hc0_1 | hc0_2 <;> rcases hcov .v0 .c1 with hc1_0 | hc1_1 | hc1_2
  · exact c0_ne_c1 .v0 (hc0_0.symm.trans hc1_0)
  · exact refute_ord σ0 σ1 σ2 h0 h1 h2 hc0_0 hc1_1 hcov hdisj
  · exact refute_ord σ0 σ2 σ1 h0 h2 h1 hc0_0 hc1_2
      (fun v b => by rcases hcov v b with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
      (fun v => ⟨(hdisj v).2.1, (hdisj v).1, (hdisj v).2.2.symm⟩)
  · exact refute_ord σ1 σ0 σ2 h1 h0 h2 hc0_1 hc1_0
      (fun v b => by rcases hcov v b with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h))
      (fun v => ⟨(hdisj v).1.symm, (hdisj v).2.2, (hdisj v).2.1⟩)
  · exact c0_ne_c1 .v0 (hc0_1.symm.trans hc1_1)
  · exact refute_ord σ1 σ2 σ0 h1 h2 h0 hc0_1 hc1_2
      (fun v b => by rcases hcov v b with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h))
      (fun v => ⟨(hdisj v).2.2, (hdisj v).1.symm, (hdisj v).2.1.symm⟩)
  · exact refute_ord σ2 σ0 σ1 h2 h0 h1 hc0_2 hc1_0
      (fun v b => by rcases hcov v b with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h)
      (fun v => ⟨(hdisj v).2.1.symm, (hdisj v).2.2.symm, (hdisj v).1⟩)
  · exact refute_ord σ2 σ1 σ0 h2 h1 h0 hc0_2 hc1_1
      (fun v b => by rcases hcov v b with h | h | h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h); exact Or.inl h)
      (fun v => ⟨(hdisj v).2.2.symm, (hdisj v).2.1.symm, (hdisj v).1.symm⟩)
  · exact c0_ne_c1 .v0 (hc0_2.symm.trans hc1_2)

end FormalConjectures.KnuthCycles
