set_option genInjectivity false
/- SPDX-License-Identifier: MIT
   Natsuki Yamaguchi, Copull
   https://copull.ai
   https://github.com/copull-ai/proofs

   Lower bounds for single-output lookup tables. Inputs are numbered from
   zero. Width and depth minima are separate objectives.
-/
namespace Limits

/- The size relaxation imposes no restrictions on internal wiring.
   Any paid output may draw, in either phase, on any of the listed
   signals. Even this larger class needs the indicated number of cells. -/
abbrev Pattern := Nat → Bool
abbrev Signal := Pattern → Bool

def pin (i : Nat) : Signal := fun x => x i

def Essential (s : Signal) (i : Nat) : Prop :=
  ∃ x y, s x ≠ s y ∧ ∀ j, j ≠ i → x j = y j

def Same (f g : Signal) : Prop :=
  ∀ x y, f x = f y ↔ g x = g y

def Free (n : Nat) (s : Signal) : Prop :=
  (∀ x y, s x = s y) ∨ ∃ i, i < n ∧ Same s (pin i)

def Driven (n : Nat) (gates : List Signal) (s : Signal) : Prop :=
  Free n s ∨ ∃ g, g ∈ gates ∧ Same s g

def Implements (n m : Nat) (gates : List Signal) (port : Nat → Signal) : Prop :=
  ∀ i, i < m → Driven n gates (port i)

/- Remove one occurrence. No decidable equality on signals is needed. -/
theorem removeOne {α : Type} {z : α} {xs : List α} (atSlot : z ∈ xs) :
    ∃ ys : List α, xs.length = ys.length + 1 ∧
      ∀ a, a ≠ z → a ∈ xs → a ∈ ys := by
  induction atSlot with
  | head tail =>
    refine ⟨tail, rfl, ?_⟩
    intro a ne h
    cases h with
    | head => exact False.elim (ne rfl)
    | tail _ p => exact p
  | tail x _ ih =>
    obtain ⟨ys, eq, keep⟩ := ih
    refine ⟨x :: ys, congrArg Nat.succ eq, ?_⟩
    intro a ne h
    cases h with
    | head => exact List.Mem.head _
    | tail _ p => exact List.Mem.tail _ (keep a ne p)

/- A physical position can serve at most one distinguished requirement. -/
theorem slots {α : Type} (R : Nat → α → Prop) (n : Nat) (xs : List α)
    (hit : ∀ i, i < n → ∃ a, a ∈ xs ∧ R i a)
    (apart : ∀ i j, i < n → j < n → ∀ a, R i a → R j a → i = j) :
    n ≤ xs.length := by
  induction n generalizing xs with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨z, hz, rz⟩ := hit n (Nat.lt_succ_self _)
    obtain ⟨ys, eq, keep⟩ := removeOne hz
    rw [eq]
    apply Nat.succ_le_succ
    apply ih
    · intro i hi
      have hi' := Nat.lt_succ_of_lt hi
      obtain ⟨a, ha, ra⟩ := hit i hi'
      refine ⟨a, keep a ?_ ha, ra⟩
      intro ez
      cases ez
      exact Nat.ne_of_lt hi (apart i n hi' (Nat.lt_succ_self _) z ra rz)
    · intro i j hi hj
      exact apart i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj)

/- A fixed polarity is free. A shared physical gate has a single
   pattern of equalities across all pairs of input words. -/
theorem phase (f : Signal) (neg : Bool) :
    Same (fun x => bif neg then !(f x) else f x) f := by
  intro x y
  cases neg
  · exact Iff.rfl
  · change (Bool.not (f x) = Bool.not (f y)) ↔ f x = f y
    cases f x <;> cases f y <;> constructor <;> intro h <;> first | rfl | cases h

theorem size_bound {n m : Nat} {gates : List Signal} {port : Nat → Signal}
    (real : Implements n m gates port)
    (paid : ∀ i, i < m → ¬Free n (port i))
    (distinct : ∀ i j, i < m → j < m → Same (port i) (port j) → i = j) :
    m ≤ gates.length := by
  apply slots (fun i a => Same (port i) a) m gates
  · intro i hi
    cases real i hi with
    | inl h => exact False.elim (paid i hi h)
    | inr h => exact h
  · intro i j hi hj a p q
    apply distinct i j hi hj
    intro x y
    exact (p x y).trans (q x y).symm

/- Any finite DAG can be unfolded at the selected output. A tap may be
   constant or an input in either phase. The law for a node is the full
   functional-dependence property of an arbitrary table. Repeated inputs
   and shared subexpressions, including other outputs, are unrestricted. -/
inductive Cone (k : Nat) : Nat → Signal → Prop where
  | tap (i : Nat) (s : Signal) (law : ∀ x y, x i = y i → s x = s y) : Cone k 0 s
  | node {d : Nat} (s : Signal) (ps : List Signal) (width : ps.length ≤ k)
      (below : ∀ p, p ∈ ps → Cone k d p)
      (law : ∀ x y, (∀ p, p ∈ ps → p x = p y) → s x = s y) : Cone k (d+1) s

def Agrees (xs : List Nat) (x y : Pattern) : Prop :=
  ∀ i, i ∈ xs → x i = y i

def Determines (xs : List Nat) (s : Signal) : Prop :=
  ∀ x y, Agrees xs x y → s x = s y

theorem joined (xs ys : List Nat) :
    (xs ++ ys).length = ys.length + xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem gather (cap : Nat) (ps : List Signal)
    (each : ∀ p, p ∈ ps → ∃ xs, List.length xs ≤ cap ∧ Determines xs p) :
    ∃ ys : List Nat, ys.length ≤ cap * ps.length ∧
      ∀ x y, Agrees ys x y → ∀ p, p ∈ ps → p x = p y := by
  induction ps with
  | nil =>
    refine ⟨[], Nat.le_refl _, ?_⟩
    intro x y _ p h
    cases h
  | cons p ps ih =>
    obtain ⟨xs, capX, first⟩ := each p (List.Mem.head _)
    obtain ⟨ys, capY, rest⟩ := ih (fun q h => each q (List.Mem.tail p h))
    refine ⟨xs ++ ys, ?_, ?_⟩
    · rw [joined]
      exact Nat.add_le_add capY capX
    · intro x y h q atPin
      cases atPin with
      | head => exact first x y (fun i a => h i (List.mem_append_left ys a))
      | tail _ mem => exact rest x y (fun i a => h i (List.mem_append_right xs a)) q mem

theorem cover {k d : Nat} {s : Signal} (h : Cone k d s) :
    ∃ xs : List Nat, xs.length ≤ k ^ d ∧ Determines xs s := by
  induction h with
  | tap i s law =>
    exact ⟨[i], Nat.le_refl _, fun x y a => law x y (a i (List.Mem.head _))⟩
  | @node e s ps width _ law ih =>
    obtain ⟨xs, bound, all⟩ := gather (k ^ e) ps ih
    refine ⟨xs, ?_, fun x y a => law x y (all x y a)⟩
    rw [Nat.pow_succ]
    exact Nat.le_trans bound (Nat.mul_le_mul_left _ width)

theorem locate (i : Nat) (xs : List Nat) :
    i ∈ xs ∨ ∀ j, j ∈ xs → j ≠ i := by
  induction xs with
  | nil =>
    right
    intro j h
    cases h
  | cons a xs ih =>
    cases Nat.decEq a i with
    | isTrue eq =>
      cases eq
      exact Or.inl (List.Mem.head _)
    | isFalse ne =>
      cases ih with
      | inl h => exact Or.inl (List.Mem.tail _ h)
      | inr h =>
        right
        intro j mem
        cases mem with
        | head => exact ne
        | tail _ p => exact h j p

theorem needed {s : Signal} {xs : List Nat} (h : Determines xs s)
    {i : Nat} (w : Essential s i) : i ∈ xs := by
  obtain ⟨x, y, ne, fixed⟩ := w
  cases locate i xs with
  | inl mem => exact mem
  | inr away => exact False.elim (ne (h x y (fun j p => fixed j (away j p))))

/- Any injection of essential inputs fits within the leaf budget. -/
theorem support_bound {k d : Nat} {s : Signal} (h : Cone k d s)
    (m : Nat) (idx : Nat → Nat)
    (w : ∀ i, i < m → Essential s (idx i))
    (inj : ∀ i j, i < m → j < m → idx i = idx j → i = j) :
    m ≤ k ^ d := by
  obtain ⟨xs, bound, det⟩ := cover h
  apply Nat.le_trans _ bound
  apply slots (fun i a => idx i = a) m xs
  · intro i hi
    exact ⟨idx i, needed det (w i hi), rfl⟩
  · intro i j hi hj _ p q
    exact inj i j hi hj (p.trans q.symm)

theorem depth_bound {d m t : Nat} (width : m ≤ 6 ^ d)
    (gap : 6 ^ t < m) : t+1 ≤ d := by
  apply Nat.le_of_not_lt
  intro small
  have up : 6 ^ d ≤ 6 ^ t :=
    Nat.pow_le_pow_right (Nat.succ_pos 5) (Nat.le_of_lt_succ small)
  exact Nat.not_le_of_lt gap (Nat.le_trans width up)

/- An output may have either polarity, with no added cell or level.
   Identity padding reconciles unequal heights in an unfolded DAG. -/
theorem gate_wire {n : Nat} {gates : List Signal} {s : Signal}
    (mem : s ∈ gates) (neg : Bool) :
    Driven n gates (fun x => bif neg then !(s x) else s x) :=
  Or.inr ⟨s, mem, phase s neg⟩

theorem polarity {k d : Nat} {s : Signal} (h : Cone k d s) (neg : Bool) :
    Cone k d (fun x => bif neg then !(s x) else s x) := by
  cases h with
  | tap i s law =>
    exact Cone.tap i _ (fun x y eq => (phase s neg x y).mpr (law x y eq))
  | node s ps width below law =>
    exact Cone.node _ ps width below (fun x y eq => (phase s neg x y).mpr (law x y eq))

theorem pad {k d D : Nat} {s : Signal} (pos : 0 < k)
    (h : Cone k d s) (le : d ≤ D) : Cone k D s := by
  induction le with
  | refl => exact h
  | step _ ih =>
    apply Cone.node s [s] pos
    · intro p mem
      cases mem with
      | head => exact ih
      | tail _ empty => cases empty
    · intro x y agree
      exact agree s (List.Mem.head _)

theorem compose {k d : Nat} {s : Signal} (pos : 0 < k) (ps : List Signal)
    (width : ps.length ≤ k)
    (below : ∀ p, p ∈ ps → ∃ j, j ≤ d ∧ Cone k j p)
    (law : ∀ x y, (∀ p, p ∈ ps → p x = p y) → s x = s y)
    (neg : Bool) :
    Cone k (d+1) (fun x => bif neg then !(s x) else s x) := by
  apply polarity _ neg
  apply Cone.node s ps width _ law
  intro p mem
  obtain ⟨j, le, fit⟩ := below p mem
  exact pad pos fit le

def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => every p n && p n

theorem split {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by
  cases x
  · cases h
  · exact ⟨rfl, h⟩

theorem entry {p : Nat → Bool} {m : Nat} (h : every p m = true) :
    ∀ i, i < m → p i = true := by
  induction m with
  | zero =>
    intro i hi
    exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    have t : (every p n && p n) = true := h
    intro i hi
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl eq =>
      cases eq
      exact (split t).2
    | inr lt => exact ih (split t).1 i lt

def word (w : Nat) : Pattern := fun j => Nat.beq (Nat.mod (Nat.shiftRight w j) 2) 1

def toggle (x : Pattern) (i : Nat) : Pattern :=
  fun j => bif Nat.beq j i then !(x j) else x j

def differs (a b : Bool) : Bool := bif a then !b else b

theorem change {a b : Bool} (h : differs a b = true) : a ≠ b := by
  intro eq
  cases eq
  cases a <;> cases h

theorem touched (f : Signal) (x : Pattern) (i : Nat)
    (test : differs (f x) (f (toggle x i)) = true) : Essential f i := by
  refine ⟨x, toggle x i, change test, ?_⟩
  intro j ne
  unfold toggle
  cases eq : Nat.beq j i
  · rfl
  · exact False.elim (ne (Nat.eq_of_beq_eq_true eq))

/- An edge (i,w) tests a word w and the result of flipping just bit i.
   The bit numbering is the declared input order, starting at zero. -/
def edge (rows : List (Nat × Nat)) (j : Nat) : Nat × Nat :=
  (rows.drop j).headD (0,0)

def nextPin (idx : Nat → Nat) : Nat → Bool
  | 0 => true
  | j+1 => Nat.blt (idx j) (idx (j+1))

theorem increasing {idx : Nat → Nat} {n : Nat}
    (ordered : every (nextPin idx) n = true) :
    ∀ i j, i < j → j < n → idx i < idx j := by
  intro i j
  induction j with
  | zero =>
    intro lt
    exact False.elim (Nat.not_lt_zero i lt)
  | succ j ih =>
    intro lt hi
    have e : idx j < idx (j+1) := Nat.le_of_ble_eq_true (entry ordered (j+1) hi)
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with
    | inl eq =>
      cases eq
      exact e
    | inr prev => exact Nat.lt_trans (ih prev (Nat.lt_trans (Nat.lt_succ_self j) hi)) e

def flips (s : Signal) (rows : List (Nat × Nat)) (j : Nat) : Bool :=
  let pair := edge rows j
  let x := word pair.2
  differs (s x) (s (toggle x pair.1))

theorem witnesses {k d : Nat} {s : Signal} (h : Cone k d s)
    (rows : List (Nat × Nat)) (m : Nat)
    (ordered : every (nextPin (fun j => (edge rows j).1)) m = true)
    (tested : every (flips s rows) m = true) :
    m ≤ k ^ d := by
  apply support_bound h m (fun j => (edge rows j).1)
  · intro i hi
    exact touched s (word (edge rows i).2) (edge rows i).1 (entry tested i hi)
  · intro i j hi hj eq
    cases Nat.lt_trichotomy i j with
    | inl lt => exact False.elim (Nat.ne_of_lt (increasing ordered i j lt hj) eq)
    | inr other =>
      cases other with
      | inl e => exact e
      | inr gt => exact False.elim (Nat.ne_of_lt (increasing ordered j i gt hi) eq.symm)

/- The primitive truth tables occurring in the selected original cones. -/
@[noinline] def neither (a b : Bool) : Bool := !a && !b
@[noinline] def leftOnly (a b : Bool) : Bool := a && !b
@[noinline] def rightOnly (a b : Bool) : Bool := !a && b
@[noinline] def together (a b : Bool) : Bool := a && b
@[noinline] def either (a b : Bool) : Bool := a || b
@[noinline] def notBoth (a b : Bool) : Bool := !a || !b

/- ctrl.blif, all outputs in order except sign, which is tied high.
   SHA-256 659c64bb6f9d5643b817c41f4f6d34f1aa25c4fc5924e81e2001618e5f7ffe62 -/
/- sel_reg_dst[0] -/
@[noinline] def controlCell0 (x0 x1 x2 x3 x4 : Bool) : Bool :=
  let v7 := leftOnly x0 x1
  let v8 := together x3 x4
  let v9 := together v7 v8
  let v10 := together x1 x3
  let v11 := together x4 v10
  let v12 := neither v9 v11
  let v13 := neither x2 v12
  let v14 := rightOnly x1 x3
  let v15 := together x4 v14
  let v16 := neither x3 x4
  let v17 := neither v8 v16
  let v18 := leftOnly x1 v17
  let v19 := neither v15 v18
  let v20 := leftOnly x2 v19
  let v21 := either v13 v20
  v21

/- sel_reg_dst[1] -/
@[noinline] def controlCell1 (x0 x1 x2 x3 x4 : Bool) : Bool :=
  let v8 := together x3 x4
  let v16 := neither x3 x4
  let v22 := neither x0 v8
  let v23 := neither x0 v22
  let v24 := neither x1 v23
  let v25 := neither x3 v16
  let v26 := leftOnly x1 v25
  let v27 := neither v24 v26
  let v28 := neither x2 v27
  let v29 := rightOnly x3 x4
  let v30 := neither x3 v29
  let v31 := leftOnly x1 v30
  let v32 := leftOnly x1 v31
  let v33 := leftOnly x2 v32
  let v34 := neither v28 v33
  v34

/- sel_alu_opB[0] -/
@[noinline] def controlCell2 (x0 x1 x2 x3 x4 : Bool) : Bool :=
  let v8 := together x3 x4
  let v16 := neither x3 x4
  let v17 := neither v8 v16
  let v22 := neither x0 v8
  let v23 := neither x0 v22
  let v24 := neither x1 v23
  let v35 := neither x0 v17
  let v36 := leftOnly x3 v8
  let v37 := leftOnly x0 v36
  let v38 := neither v35 v37
  let v39 := leftOnly x1 v38
  let v40 := neither v24 v39
  let v41 := neither x2 v40
  let v42 := neither x2 v41
  v42

/- sel_alu_opB[1] -/
@[noinline] def controlCell3 (x0 x1 x2 x3 x4 : Bool) : Bool :=
  let v8 := together x3 x4
  let v16 := neither x3 x4
  let v17 := neither v8 v16
  let v25 := neither x3 v16
  let v26 := leftOnly x1 v25
  let v29 := rightOnly x3 x4
  let v43 := neither x0 x3
  let v44 := rightOnly v29 v43
  let v45 := leftOnly x0 v17
  let v46 := neither v44 v45
  let v47 := neither x1 v46
  let v48 := neither v26 v47
  let v49 := neither x2 v48
  let v50 := leftOnly x2 v25
  let v51 := neither v49 v50
  v51

/- alu_op[0] -/
@[noinline] def controlCell4 (x0 x1 x2 x3 x4 x5 x6 : Bool) : Bool :=
  let v8 := together x3 x4
  let v16 := neither x3 x4
  let v25 := neither x3 v16
  let v52 := rightOnly x0 x3
  let v53 := together x4 x5
  let v54 := together v52 v53
  let v55 := leftOnly x3 x6
  let v56 := rightOnly v8 v55
  let v57 := leftOnly x3 x5
  let v58 := rightOnly v8 v57
  let v59 := together x3 x5
  let v60 := neither v58 v59
  let v61 := leftOnly x6 v60
  let v62 := neither v56 v61
  let v63 := leftOnly x0 v62
  let v64 := neither v54 v63
  let v65 := leftOnly x1 v64
  let v66 := neither x2 v65
  let v67 := leftOnly x0 v25
  let v68 := leftOnly x0 v67
  let v69 := leftOnly x2 v68
  let v70 := neither v66 v69
  v70

/- alu_op[1] -/
@[noinline] def controlCell5 (x1 x2 x3 x4 x6 : Bool) : Bool :=
  let v8 := together x3 x4
  let v16 := neither x3 x4
  let v25 := neither x3 v16
  let v26 := leftOnly x1 v25
  let v55 := leftOnly x3 x6
  let v56 := rightOnly v8 v55
  let v71 := together x3 x6
  let v72 := neither v56 v71
  let v73 := leftOnly x1 v72
  let v74 := neither x2 v73
  let v75 := leftOnly x1 v26
  let v76 := leftOnly x2 v75
  let v77 := neither v74 v76
  v77

/- alu_op[2] -/
@[noinline] def controlCell6 (x0 x1 x2 x3 x4 : Bool) : Bool :=
  let v8 := together x3 x4
  let v16 := neither x3 x4
  let v22 := neither x0 v8
  let v29 := rightOnly x3 x4
  let v30 := neither x3 v29
  let v78 := neither x1 v8
  let v79 := rightOnly v16 v78
  let v80 := rightOnly v16 v22
  let v81 := leftOnly x0 v30
  let v82 := neither v80 v81
  let v83 := leftOnly x1 v82
  let v84 := neither v79 v83
  let v85 := neither x2 v84
  let v86 := together x2 x3
  let v87 := together x4 v86
  let v88 := either v85 v87
  v88

/- alu_op_ext[0] -/
@[noinline] def controlCell7 (x0 x1 x2 x3 x4 : Bool) : Bool :=
  let v7 := leftOnly x0 x1
  let v8 := together x3 x4
  let v9 := together v7 v8
  let v16 := neither x3 x4
  let v17 := neither v8 v16
  let v22 := neither x0 v8
  let v23 := neither x0 v22
  let v24 := neither x1 v23
  let v29 := rightOnly x3 x4
  let v43 := neither x0 x3
  let v44 := rightOnly v29 v43
  let v45 := leftOnly x0 v17
  let v46 := neither v44 v45
  let v89 := neither x1 x2
  let v90 := rightOnly v24 v89
  let v91 := leftOnly x1 v46
  let v92 := neither v9 v91
  let v93 := leftOnly x2 v92
  let v94 := either v90 v93
  v94

/- alu_op_ext[1] -/
@[noinline] def controlCell8 (x0 x1 x2 x3 x4 : Bool) : Bool :=
  let v8 := together x3 x4
  let v16 := neither x3 x4
  let v17 := neither v8 v16
  let v25 := neither x3 v16
  let v95 := neither x0 v25
  let v96 := neither x0 v95
  let v97 := leftOnly x1 v96
  let v98 := leftOnly x1 x2
  let v99 := rightOnly v97 v98
  let v100 := together x1 x2
  let v101 := rightOnly v17 v100
  let v102 := either v99 v101
  v102

/- alu_op_ext[2] -/
@[noinline] def controlCell9 (x0 x1 x2 x3 x4 : Bool) : Bool :=
  let v8 := together x3 x4
  let v16 := neither x3 x4
  let v25 := neither x3 v16
  let v29 := rightOnly x3 x4
  let v30 := neither x3 v29
  let v31 := leftOnly x1 v30
  let v32 := leftOnly x1 v31
  let v33 := leftOnly x2 v32
  let v78 := neither x1 v8
  let v95 := neither x0 v25
  let v96 := neither x0 v95
  let v97 := leftOnly x1 v96
  let v103 := neither v78 v97
  let v104 := neither x2 v103
  let v105 := neither v33 v104
  v105

/- alu_op_ext[3] -/
@[noinline] def controlCell10 (x0 x1 x2 x3 x4 : Bool) : Bool :=
  let v8 := together x3 x4
  let v16 := neither x3 x4
  let v25 := neither x3 v16
  let v29 := rightOnly x3 x4
  let v30 := neither x3 v29
  let v50 := leftOnly x2 v25
  let v52 := rightOnly x0 x3
  let v78 := neither x1 v8
  let v79 := rightOnly v16 v78
  let v81 := leftOnly x0 v30
  let v106 := neither v52 v81
  let v107 := leftOnly x1 v106
  let v108 := neither x2 v79
  let v109 := rightOnly v107 v108
  let v110 := neither v50 v109
  v110

/- halt -/
@[noinline] def controlCell11 (x0 x1 x2 x3 x4 : Bool) : Bool :=
  let v29 := rightOnly x3 x4
  let v30 := neither x3 v29
  let v111 := neither x0 v30
  let v112 := neither x0 v111
  let v113 := neither x1 v112
  let v114 := neither x1 v113
  let v115 := neither x2 v114
  let v116 := neither x2 v115
  v116

/- reg_write -/
@[noinline] def controlCell12 (x0 x1 x2 x3 x4 : Bool) : Bool :=
  let v8 := together x3 x4
  let v29 := rightOnly x3 x4
  let v30 := neither x3 v29
  let v31 := leftOnly x1 v30
  let v36 := leftOnly x3 v8
  let v52 := rightOnly x0 x3
  let v81 := leftOnly x0 v30
  let v106 := neither v52 v81
  let v117 := neither x1 v106
  let v118 := neither v31 v117
  let v119 := neither x2 v118
  let v120 := rightOnly x1 x4
  let v121 := leftOnly x1 v36
  let v122 := neither v120 v121
  let v123 := leftOnly x2 v122
  let v124 := either v119 v123
  v124

/- sel_pc_opA -/
@[noinline] def controlCell13 (x0 x2 x3 x4 : Bool) : Bool :=
  let v29 := rightOnly x3 x4
  let v30 := neither x3 v29
  let v81 := leftOnly x0 v30
  let v125 := leftOnly x0 v81
  let v126 := leftOnly x2 v125
  let v127 := leftOnly x2 v126
  v127

/- sel_pc_opB -/
@[noinline] def controlCell14 (x0 x2 x3 x4 : Bool) : Bool :=
  let v29 := rightOnly x3 x4
  let v30 := neither x3 v29
  let v111 := neither x0 v30
  let v112 := neither x0 v111
  let v128 := leftOnly x2 v112
  let v129 := leftOnly x2 v128
  v129

/- beqz -/
@[noinline] def controlCell15 (x0 x1 x2 x3 x4 : Bool) : Bool :=
  let v8 := together x3 x4
  let v36 := leftOnly x3 v8
  let v130 := neither x0 v36
  let v131 := neither x0 v130
  let v132 := neither x1 v131
  let v133 := neither x1 v132
  let v134 := leftOnly x2 v133
  let v135 := leftOnly x2 v134
  v135

/- bnez -/
@[noinline] def controlCell16 (x0 x1 x2 x3 x4 : Bool) : Bool :=
  let v8 := together x3 x4
  let v36 := leftOnly x3 v8
  let v37 := leftOnly x0 v36
  let v136 := leftOnly x0 v37
  let v137 := neither x1 v136
  let v138 := neither x1 v137
  let v139 := leftOnly x2 v138
  let v140 := leftOnly x2 v139
  v140

/- bgez -/
@[noinline] def controlCell17 (x0 x1 x2 x3 x4 : Bool) : Bool :=
  let v8 := together x3 x4
  let v36 := leftOnly x3 v8
  let v37 := leftOnly x0 v36
  let v136 := leftOnly x0 v37
  let v141 := leftOnly x1 v136
  let v142 := leftOnly x1 v141
  let v143 := leftOnly x2 v142
  let v144 := leftOnly x2 v143
  v144

/- bltz -/
@[noinline] def controlCell18 (x0 x1 x2 x3 x4 : Bool) : Bool :=
  let v8 := together x3 x4
  let v36 := leftOnly x3 v8
  let v130 := neither x0 v36
  let v131 := neither x0 v130
  let v145 := leftOnly x1 v131
  let v146 := leftOnly x1 v145
  let v147 := leftOnly x2 v146
  let v148 := leftOnly x2 v147
  v148

/- jump -/
@[noinline] def controlCell19 (x2 x3 x4 : Bool) : Bool :=
  let v29 := rightOnly x3 x4
  let v30 := neither x3 v29
  let v149 := leftOnly x2 v30
  let v150 := leftOnly x2 v149
  v150

/- Cin -/
@[noinline] def controlCell20 (x0 x1 x2 x3 x4 x5 : Bool) : Bool :=
  let v7 := leftOnly x0 x1
  let v8 := together x3 x4
  let v22 := neither x0 v8
  let v23 := neither x0 v22
  let v36 := leftOnly x3 v8
  let v37 := leftOnly x0 v36
  let v57 := leftOnly x3 x5
  let v58 := rightOnly v8 v57
  let v59 := together x3 x5
  let v60 := neither v58 v59
  let v78 := neither x1 v8
  let v151 := together x0 x1
  let v152 := rightOnly v60 v151
  let v153 := leftOnly v7 v37
  let v154 := neither x2 v153
  let v155 := rightOnly v152 v154
  let v156 := leftOnly x1 v23
  let v157 := neither v78 v156
  let v158 := leftOnly x2 v157
  let v159 := neither v155 v158
  v159

/- invA -/
@[noinline] def controlCell21 (x0 x1 x2 x3 x4 x5 x6 : Bool) : Bool :=
  let v8 := together x3 x4
  let v36 := leftOnly x3 v8
  let v37 := leftOnly x0 v36
  let v136 := leftOnly x0 v37
  let v137 := neither x1 v136
  let v160 := together x5 v8
  let v161 := neither x6 v160
  let v162 := neither x6 v161
  let v163 := leftOnly x0 v162
  let v164 := leftOnly x0 v163
  let v165 := leftOnly x1 v164
  let v166 := neither v137 v165
  let v167 := neither x2 v166
  let v168 := neither x2 v167
  v168

/- invB -/
@[noinline] def controlCell22 (x0 x1 x2 x3 x4 x5 x6 : Bool) : Bool :=
  let v8 := together x3 x4
  let v22 := neither x0 v8
  let v23 := neither x0 v22
  let v55 := leftOnly x3 x6
  let v56 := rightOnly v8 v55
  let v57 := leftOnly x3 x5
  let v58 := rightOnly v8 v57
  let v59 := together x3 x5
  let v60 := neither v58 v59
  let v61 := leftOnly x6 v60
  let v62 := neither v56 v61
  let v78 := neither x1 v8
  let v151 := together x0 x1
  let v156 := leftOnly x1 v23
  let v157 := neither v78 v156
  let v158 := leftOnly x2 v157
  let v169 := rightOnly v62 v151
  let v170 := neither x2 v169
  let v171 := neither v158 v170
  v171

/- mem_write -/
@[noinline] def controlCell23 (x0 x1 x2 x3 x4 : Bool) : Bool :=
  let v16 := neither x3 x4
  let v25 := neither x3 v16
  let v67 := leftOnly x0 v25
  let v68 := leftOnly x0 v67
  let v95 := neither x0 v25
  let v96 := neither x0 v95
  let v172 := neither x1 v96
  let v173 := leftOnly x1 v68
  let v174 := neither v172 v173
  let v175 := neither x2 v174
  let v176 := neither x2 v175
  v176

/- sel_wb -/
@[noinline] def controlCell24 (x0 x1 x2 x3 x4 : Bool) : Bool :=
  let v16 := neither x3 x4
  let v25 := neither x3 v16
  let v67 := leftOnly x0 v25
  let v68 := leftOnly x0 v67
  let v177 := neither x1 v68
  let v178 := neither x1 v177
  let v179 := neither x2 v178
  let v180 := neither x2 v179
  v180

def control (i : Nat) (x : Pattern) : Bool :=
  let outputs :=
    [controlCell0 (x 0) (x 1) (x 2) (x 3) (x 4),
     controlCell1 (x 0) (x 1) (x 2) (x 3) (x 4),
     controlCell2 (x 0) (x 1) (x 2) (x 3) (x 4),
     controlCell3 (x 0) (x 1) (x 2) (x 3) (x 4),
     controlCell4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6),
     controlCell5 (x 1) (x 2) (x 3) (x 4) (x 6),
     controlCell6 (x 0) (x 1) (x 2) (x 3) (x 4),
     controlCell7 (x 0) (x 1) (x 2) (x 3) (x 4),
     controlCell8 (x 0) (x 1) (x 2) (x 3) (x 4),
     controlCell9 (x 0) (x 1) (x 2) (x 3) (x 4),
     controlCell10 (x 0) (x 1) (x 2) (x 3) (x 4),
     controlCell11 (x 0) (x 1) (x 2) (x 3) (x 4),
     controlCell12 (x 0) (x 1) (x 2) (x 3) (x 4),
     controlCell13 (x 0) (x 2) (x 3) (x 4),
     controlCell14 (x 0) (x 2) (x 3) (x 4),
     controlCell15 (x 0) (x 1) (x 2) (x 3) (x 4),
     controlCell16 (x 0) (x 1) (x 2) (x 3) (x 4),
     controlCell17 (x 0) (x 1) (x 2) (x 3) (x 4),
     controlCell18 (x 0) (x 1) (x 2) (x 3) (x 4),
     controlCell19 (x 2) (x 3) (x 4),
     controlCell20 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5),
     controlCell21 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6),
     controlCell22 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6),
     controlCell23 (x 0) (x 1) (x 2) (x 3) (x 4),
     controlCell24 (x 0) (x 1) (x 2) (x 3) (x 4)]
  (outputs.drop i).headD false

def controlEdges : List (Nat × Nat) :=
  let row0 := 59
  [(0, row0), (1, row0), (2, row0), (3, row0), (4, row0), (5, row0), (6, row0)]

theorem ctrl_depth {d : Nat} (h : Cone 6 d (control 21)) : 2 ≤ d :=
  depth_bound (t := 1) (witnesses h controlEdges 7 rfl rfl) (by decide)

/- dec.blif, output 0 (selectp1[0]).
   SHA-256 47cd7abc0e02c47e56c148040027eb8d6c054d3c89265310e5001f79393468bf -/
/- selectp1[0] -/
@[noinline] def decoderCell (x0 x1 x2 x3 x4 x5 x6 x7 : Bool) : Bool :=
  let v8 := neither x4 x5
  let v9 := rightOnly x6 x7
  let v10 := together v8 v9
  let v11 := neither x0 x2
  let v12 := neither x1 x3
  let v13 := together v11 v12
  let v14 := together v10 v13
  v14

def decoder (x : Pattern) : Bool :=
  decoderCell (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)

def decoderEdges : List (Nat × Nat) :=
  let row0 := 128
  [(0, row0), (1, row0), (2, row0), (3, row0), (4, row0), (5, row0), (6, row0),
   (7, row0)]

theorem dec_depth {d : Nat} (h : Cone 6 d (decoder)) : 2 ≤ d :=
  depth_bound (t := 1) (witnesses h decoderEdges 8 rfl rfl) (by decide)

/- cavlc.blif, output 5 (coeff_token[5]).
   SHA-256 4fa57f4dd3064e2e5acb444577dcc99b8db1eb8d41dbbe11d3ecd7d22fa4107f -/
/- coeff_token[5] -/
@[noinline] def tokenCell (x0 x1 x2 x3 x4 x5 x6 x7 : Bool) : Bool :=
  let v51 := neither x0 x1
  let v122 := together x5 x6
  let v215 := neither x1 x2
  let v281 := rightOnly x3 x4
  let v347 := rightOnly x2 v281
  let v411 := leftOnly x3 x4
  let v413 := rightOnly x0 v215
  let v418 := together v51 v347
  let v419 := leftOnly v411 v413
  let v420 := neither v418 v419
  let v421 := neither x7 v420
  let v422 := together v122 v421
  v422

def token (x : Pattern) : Bool :=
  tokenCell (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)

def tokenEdges : List (Nat × Nat) :=
  let row0 := 112
  [(0, row0), (1, row0), (2, row0), (3, row0), (4, row0), (5, row0), (6, row0),
   (7, row0)]

theorem cavlc_depth {d : Nat} (h : Cone 6 d (token)) : 2 ≤ d :=
  depth_bound (t := 1) (witnesses h tokenEdges 8 rfl rfl) (by decide)

/- int2float.blif, output 6 (E[2]).
   SHA-256 efcdc03a007ff142c97dd083b1db5cba3378669862d02c8cc3cbb272225d5f85 -/
/- E[2] -/
@[noinline] def exponentCell (x2 x3 x4 x5 x6 x7 x8 x9 x10 : Bool) : Bool :=
  let v45 := neither x7 x8
  let v85 := together x3 x4
  let v212 := together x5 x6
  let v266 := together x2 v85
  let v267 := together v212 v266
  let v268 := neither x9 v267
  let v269 := rightOnly x10 v268
  let v270 := notBoth v45 v269
  v270

def exponent (x : Pattern) : Bool :=
  exponentCell (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10)

def exponentEdges : List (Nat × Nat) :=
  let row0 := 124
  let row1 := 60
  [(2, row0), (3, row0), (4, row0), (5, row0), (6, row1), (7, row1), (8, row1),
   (9, row1), (10, row1)]

theorem int2float_depth {d : Nat} (h : Cone 6 d (exponent)) : 2 ≤ d :=
  depth_bound (t := 1) (witnesses h exponentEdges 9 rfl rfl) (by decide)

/- i2c.blif, output 131 (po131).
   SHA-256 9a600ae50bbfd998251310c0432374b8bfad5adc1c8c89ea75e1e640e70cd999 -/
/- po131 -/
@[noinline] def controllerCell (x3 x4 x7 x9 x12 x54 x129 : Bool) : Bool :=
  let v1462 := neither x4 x12
  let v1463 := neither x7 x9
  let v1464 := together v1462 v1463
  let v1465 := neither x129 v1464
  let v1466 := rightOnly x3 v1465
  let v1467 := together x54 v1466
  v1467

def controller (x : Pattern) : Bool :=
  controllerCell (x 3) (x 4) (x 7) (x 9) (x 12) (x 54) (x 129)

def controllerEdges : List (Nat × Nat) :=
  let row0 := 18014398509482000
  let row1 := 18014398509481984
  [(3, row0), (4, row1), (7, row1), (9, row1), (12, row1), (54, row0), (129, row0)]

theorem i2c_depth {d : Nat} (h : Cone 6 d (controller)) : 2 ≤ d :=
  depth_bound (t := 1) (witnesses h controllerEdges 7 rfl rfl) (by decide)

/- router.blif, output 2 (outport[2]).
   SHA-256 eabb05688bbb01fc623ce1c1d231d3356b47e82948a6b9537b39eab2d8f7aa0c -/
/- outport[2] -/
@[noinline] def routeCell (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
    x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
    x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44
    x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 : Bool) : Bool :=
  let v60 := neither x9 x10
  let v61 := together x9 x10
  let v62 := neither v60 v61
  let v63 := leftOnly x11 v60
  let v64 := rightOnly x11 v60
  let v65 := neither v63 v64
  let v66 := neither x12 v63
  let v67 := together x12 v63
  let v68 := neither v66 v67
  let v69 := rightOnly x13 v66
  let v70 := leftOnly x13 v66
  let v71 := neither v69 v70
  let v72 := leftOnly x14 v69
  let v73 := rightOnly x14 v69
  let v74 := neither v72 v73
  let v75 := leftOnly x15 v72
  let v76 := rightOnly x15 v72
  let v77 := neither v75 v76
  let v78 := together x15 v72
  let v79 := neither x16 v78
  let v80 := together x16 v78
  let v81 := neither v79 v80
  let v82 := leftOnly x17 v79
  let v83 := rightOnly x17 v79
  let v84 := neither v82 v83
  let v85 := neither x18 v82
  let v86 := together x18 v82
  let v87 := neither v85 v86
  let v88 := leftOnly x19 v85
  let v89 := rightOnly x19 v85
  let v90 := neither v88 v89
  let v91 := leftOnly x20 v88
  let v92 := rightOnly x20 v88
  let v93 := neither v91 v92
  let v94 := together x20 v88
  let v95 := neither x21 v94
  let v96 := together x21 v94
  let v97 := neither v95 v96
  let v98 := rightOnly x22 v95
  let v99 := leftOnly x22 v95
  let v100 := neither v98 v99
  let v101 := leftOnly x23 v98
  let v102 := rightOnly x23 v98
  let v103 := neither v101 v102
  let v104 := leftOnly x24 v101
  let v105 := rightOnly x24 v101
  let v106 := neither v104 v105
  let v107 := together x24 v101
  let v108 := leftOnly x25 v107
  let v109 := rightOnly x25 v107
  let v110 := neither v108 v109
  let v111 := together x25 v107
  let v112 := neither x26 v111
  let v113 := together x26 v111
  let v114 := neither v112 v113
  let v115 := leftOnly x27 v112
  let v116 := rightOnly x27 v112
  let v117 := neither v115 v116
  let v118 := leftOnly x28 v115
  let v119 := rightOnly x28 v115
  let v120 := neither v118 v119
  let v121 := together x28 v115
  let v122 := rightOnly x29 v121
  let v123 := leftOnly x29 v121
  let v124 := neither v122 v123
  let v125 := neither x9 v124
  let v126 := rightOnly v120 v125
  let v127 := together v117 v126
  let v128 := rightOnly v114 v127
  let v129 := rightOnly v110 v128
  let v130 := rightOnly v106 v129
  let v131 := together v103 v130
  let v132 := rightOnly v100 v131
  let v133 := rightOnly v97 v132
  let v134 := rightOnly v93 v133
  let v135 := together v90 v134
  let v136 := rightOnly v87 v135
  let v137 := together v84 v136
  let v138 := rightOnly v81 v137
  let v139 := rightOnly v77 v138
  let v140 := together v74 v139
  let v141 := rightOnly v71 v140
  let v142 := rightOnly v68 v141
  let v143 := together v65 v142
  let v144 := rightOnly v62 v143
  let v145 := together x8 v144
  let v146 := together x7 v145
  let v147 := together x6 v146
  let v148 := together x5 v147
  let v149 := together x4 v148
  let v150 := together x3 v149
  let v151 := together x2 v150
  let v152 := together x1 v151
  let v153 := together x0 v152
  let v154 := together x29 v121
  let v155 := neither v153 v154
  let v156 := neither x1 x2
  let v157 := rightOnly x3 v156
  let v158 := rightOnly x4 v157
  let v159 := rightOnly x5 v158
  let v160 := rightOnly x6 v159
  let v161 := rightOnly x7 v160
  let v162 := rightOnly x8 v161
  let v163 := together v62 v162
  let v164 := rightOnly v65 v163
  let v165 := together v68 v164
  let v166 := together v71 v165
  let v167 := rightOnly v74 v166
  let v168 := together v77 v167
  let v169 := together v81 v168
  let v170 := rightOnly v84 v169
  let v171 := together v87 v170
  let v172 := rightOnly v90 v171
  let v173 := together v93 v172
  let v174 := together v97 v173
  let v175 := together v100 v174
  let v176 := rightOnly v103 v175
  let v177 := together v106 v176
  let v178 := together v110 v177
  let v179 := together v114 v178
  let v180 := rightOnly v117 v179
  let v181 := together v120 v180
  let v182 := together x9 v181
  let v183 := leftOnly v154 v182
  let v184 := either v155 v183
  let v185 := neither x39 x40
  let v186 := leftOnly x41 v185
  let v187 := neither x42 v186
  let v188 := rightOnly x43 v187
  let v189 := leftOnly x44 v188
  let v190 := together x45 v189
  let v191 := neither x46 v190
  let v192 := leftOnly x47 v191
  let v193 := neither x48 v192
  let v194 := leftOnly x49 v193
  let v195 := together x50 v194
  let v196 := neither x51 v195
  let v197 := rightOnly x52 v196
  let v198 := leftOnly x53 v197
  let v199 := together x54 v198
  let v200 := together x55 v199
  let v201 := neither x56 v200
  let v202 := leftOnly x57 v201
  let v203 := together x58 v202
  let v204 := together x59 v203
  let v208 := together x39 x40
  let v209 := neither v185 v208
  let v210 := rightOnly x41 v185
  let v211 := neither v186 v210
  let v212 := together x42 v186
  let v213 := neither v187 v212
  let v214 := leftOnly x43 v187
  let v215 := neither v188 v214
  let v216 := rightOnly x44 v188
  let v217 := neither v189 v216
  let v218 := leftOnly x45 v189
  let v219 := rightOnly x45 v189
  let v220 := neither v218 v219
  let v221 := together x46 v190
  let v222 := neither v191 v221
  let v223 := rightOnly x47 v191
  let v224 := neither v192 v223
  let v225 := together x48 v192
  let v226 := neither v193 v225
  let v227 := rightOnly x49 v193
  let v228 := neither v194 v227
  let v229 := leftOnly x50 v194
  let v230 := rightOnly x50 v194
  let v231 := neither v229 v230
  let v232 := together x51 v195
  let v233 := neither v196 v232
  let v234 := leftOnly x52 v196
  let v235 := neither v197 v234
  let v236 := rightOnly x53 v197
  let v237 := neither v198 v236
  let v238 := leftOnly x54 v198
  let v239 := rightOnly x54 v198
  let v240 := neither v238 v239
  let v241 := leftOnly x55 v199
  let v242 := rightOnly x55 v199
  let v243 := neither v241 v242
  let v244 := together x56 v200
  let v245 := neither v201 v244
  let v246 := rightOnly x57 v201
  let v247 := neither v202 v246
  let v248 := leftOnly x58 v202
  let v249 := rightOnly x58 v202
  let v250 := neither v248 v249
  let v280 := neither x31 x32
  let v281 := rightOnly x33 v280
  let v282 := rightOnly x34 v281
  let v283 := rightOnly x35 v282
  let v284 := rightOnly x36 v283
  let v285 := rightOnly x37 v284
  let v286 := rightOnly x38 v285
  let v287 := together v209 v286
  let v288 := rightOnly v211 v287
  let v289 := together v213 v288
  let v290 := together v215 v289
  let v291 := rightOnly v217 v290
  let v292 := together v220 v291
  let v293 := together v222 v292
  let v294 := rightOnly v224 v293
  let v295 := together v226 v294
  let v296 := rightOnly v228 v295
  let v297 := together v231 v296
  let v298 := together v233 v297
  let v299 := together v235 v298
  let v300 := rightOnly v237 v299
  let v301 := together v240 v300
  let v302 := together v243 v301
  let v303 := together v245 v302
  let v304 := rightOnly v247 v303
  let v305 := together v250 v304
  let v306 := together x39 v305
  let v307 := leftOnly v204 v306
  let v313 := together x0 v204
  let v314 := together x30 v313
  let v315 := neither v307 v314
  let v316 := neither v184 v315
  v316

def route (x : Pattern) : Bool :=
  routeCell (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11)
    (x 12) (x 13) (x 14) (x 15) (x 16) (x 17) (x 18) (x 19) (x 20) (x 21) (x 22) (x 23)
    (x 24) (x 25) (x 26) (x 27) (x 28) (x 29) (x 30) (x 31) (x 32) (x 33) (x 34) (x 35)
    (x 36) (x 37) (x 38) (x 39) (x 40) (x 41) (x 42) (x 43) (x 44) (x 45) (x 46) (x 47)
    (x 48) (x 49) (x 50) (x 51) (x 52) (x 53) (x 54) (x 55) (x 56) (x 57) (x 58) (x 59)

def routeEdges : List (Nat × Nat) :=
  let row0 := 1073741826073741823
  let row1 := 1073741824999999999
  [(0, row0), (1, row0), (2, row0), (3, row0), (4, row0), (5, row0), (6, row0),
   (7, row0), (8, row0), (9, row0), (10, row0), (11, row0), (12, row0), (13, row0),
   (14, row0), (15, row0), (16, row0), (17, row0), (18, row0), (19, row0), (20, row0),
   (21, row0), (22, row0), (23, row0), (24, row0), (25, row0), (26, row0), (27, row0),
   (28, row0), (29, row0), (30, row0), (31, row1), (32, row1), (33, row1), (34, row1),
   (35, row1), (36, row1), (37, row1), (38, row1), (39, row0), (40, row1), (41, row0),
   (42, row1), (43, row1), (44, row0), (45, row0), (46, row1), (47, row0), (48, row1),
   (49, row0), (50, row0), (51, row1), (52, row1), (53, row0), (54, row0), (55, row0),
   (56, row1), (57, row0), (58, row0), (59, row0)]

theorem router_depth {d : Nat} (h : Cone 6 d (route)) : 3 ≤ d :=
  depth_bound (t := 2) (witnesses h routeEdges 60 rfl rfl) (by decide)

/- Counting only transitions from the zero word makes a code invariant
   under output inversion. Any collisions make this test less selective. -/
def signature (s : Signal) : List Nat → Nat
  | [] => 0
  | v :: vs =>
    let delta := differs (s (word 0)) (s (word v))
    2 * signature s vs + (bif delta then 1 else 0)

theorem respects {a b c d : Bool} (h : a = b ↔ c = d) : differs a b = differs c d := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | rfl | cases h.mp rfl | cases h.mpr rfl

theorem shared {f g : Signal} (h : Same f g) (xs : List Nat) :
    signature f xs = signature g xs := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    change 2 * signature f vs + (bif differs (f (word 0)) (f (word v)) then 1 else 0) =
      2 * signature g vs + (bif differs (g (word 0)) (g (word v)) then 1 else 0)
    rw [ih, respects (h (word 0) (word v))]

def isolated (xs : List Nat) (n : Nat) (s : Signal) : Bool :=
  let mark := signature s xs
  decide (mark ≠ signature (fun _ => false) xs) &&
    every (fun i => decide (mark ≠ signature (pin i) xs)) n

theorem charged {xs : List Nat} {n : Nat} {s : Signal}
    (pass : isolated xs n s = true) : ¬Free n s := by
  have pair := split pass
  intro free
  cases free with
  | inl c =>
    have eq : Same s (fun _ => false) := fun x y => ⟨fun _ => rfl, fun _ => c x y⟩
    exact of_decide_eq_true pair.1 (shared eq xs)
  | inr h =>
    obtain ⟨i, hi, eq⟩ := h
    exact of_decide_eq_true (entry pair.2 i hi) (shared eq xs)

def separates (xs : List Nat) (port : Nat → Signal) (j : Nat) : Bool :=
  every (fun i => decide (signature (port i) xs ≠ signature (port j) xs)) j

theorem exclusive {xs : List Nat} {port : Nat → Signal} {m : Nat}
    (good : every (separates xs port) m = true)
    (i j : Nat) (hi : i < m) (hj : j < m) (eq : Same (port i) (port j)) : i = j := by
  have equal := shared eq xs
  cases Nat.lt_trichotomy i j with
  | inl lt => exact False.elim (of_decide_eq_true (entry (entry good j hj) i lt) equal)
  | inr rest =>
    cases rest with
    | inl e => exact e
    | inr gt => exact False.elim (of_decide_eq_true (entry (entry good i hi) j gt) equal.symm)

def controlRows : List Nat := [123, 103, 18, 41, 77, 19, 4, 12, 14, 29, 15, 10, 17, 24]

theorem paid_control : every (fun i => isolated controlRows 7 (control i)) 25 = true := rfl

theorem separate_control : every (separates controlRows control) 25 = true := rfl

theorem ctrl_size {gates : List Signal} (h : Implements 7 25 gates control) :
    25 ≤ gates.length :=
  size_bound h (fun i hi => charged (entry paid_control i hi)) (exclusive separate_control)

/- BLIF model adder_ripple.blif, SHA-256
   58c0c94ada26d62283f163aec3bf2ad61711d2b819244122cf6c5d9cf9f6822f
   Width n. Wires 0..n-1 are the low operand bank and n..2n-1 the
   second bank. Carry k enters bit k, with carry 0 fixed to false. -/
def majority (a b c : Bool) : Bool := (a && b) || ((a || b) && c)

def carry (n : Nat) (x : Pattern) : Nat → Bool
  | 0 => false
  | k+1 => majority (x k) (x (n+k)) (carry n x k)

def carryOut (n : Nat) : Signal := fun x => carry n x n

def adder (n i : Nat) : Signal :=
  if i < n then fun x => differs (differs (x i) (x (n+i))) (carry n x i) else carryOut n

theorem quiet {n k : Nat} {x : Pattern}
    (clear : ∀ i, i < k → x i = false ∨ x (n+i) = false) : carry n x k = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change majority (x k) (x (n+k)) (carry n x k) = false
    rw [ih (fun i h => clear i (Nat.lt_succ_of_lt h))]
    cases clear k (Nat.lt_succ_self k) with
    | inl a =>
      rw [a]
      cases x (n+k) <;> rfl
    | inr b =>
      rw [b]
      cases x k <;> rfl

theorem propagated {n k : Nat} {x : Pattern}
    (live : ∀ i, i < k → x i = true ∨ x (n+i) = true)
    (start : ∃ j, j < k ∧ x j = true ∧ x (n+j) = true) : carry n x k = true := by
  induction k with
  | zero =>
    obtain ⟨j, h, _⟩ := start
    exact False.elim (Nat.not_lt_zero j h)
  | succ k ih =>
    change majority (x k) (x (n+k)) (carry n x k) = true
    obtain ⟨j, hj, on⟩ := start
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with
    | inl eq =>
      cases eq
      rw [on.1, on.2]
      rfl
    | inr lt =>
      rw [ih (fun i h => live i (Nat.lt_succ_of_lt h)) ⟨j, lt, on⟩]
      cases live k (Nat.lt_succ_self k) with
      | inl a =>
        rw [a]
        cases x (n+k) <;> rfl
      | inr b =>
        rw [b]
        cases x k <;> rfl

def stripe (n : Nat) (b : Bool) : Pattern := fun j => if j < n then b else !b

def raisePin (x : Pattern) (i : Nat) : Pattern := fun j => if j = i then true else x j

theorem stripeLeft {n i : Nat} (b : Bool) (lt : i < n) :
    stripe n b i = b := ite_eq_left lt

theorem stripeRight (n i : Nat) (b : Bool) :
    stripe n b (n+i) = !b := ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right n i))

theorem raised {x : Pattern} {i : Nat} (j : Nat) (h : x i = true) :
    raisePin x j i = true := by
  unfold raisePin
  cases Nat.decEq i j with
  | isTrue e => exact ite_eq_left e
  | isFalse e => exact (ite_eq_right e).trans h

/- Complementary banks propagate a carry at every position. Setting
   one bit in the all-zero bank generates the missing carry. -/
theorem carry_pin {n j : Nat} (hj : j < n) (b : Bool) :
    Essential (carryOut n) (bif b then n+j else j) := by
  let k := bif b then n+j else j
  let x := stripe n b
  let y := raisePin x k
  have cold : carryOut n x = false := by
    apply quiet
    intro i hi
    change stripe n b i = false ∨ stripe n b (n+i) = false
    rw [stripeLeft b hi, stripeRight]
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hot : carryOut n y = true := by
    apply propagated
    · intro i hi
      cases b
      · exact Or.inr (raised _ (stripeRight n i false))
      · exact Or.inl (raised _ (stripeLeft true hi))
    · refine ⟨j, hj, ?_⟩
      cases b
      · exact ⟨ite_eq_left rfl, raised _ (stripeRight n j false)⟩
      · exact ⟨raised _ (stripeLeft true hj), ite_eq_left rfl⟩
  refine ⟨x, y, ?_, ?_⟩
  · intro eq
    have contra := cold.symm.trans (eq.trans hot)
    cases contra
  · intro i ne
    exact (ite_eq_right ne).symm

theorem offset {n i : Nat} (h : n ≤ i) : ∃ j, i = n+j := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨j, e⟩ := ih
    exact ⟨j+1, congrArg Nat.succ e⟩

theorem all_pins {n i : Nat} (h : i < n+n) : Essential (carryOut n) i := by
  cases Nat.lt_or_ge i n with
  | inl a => exact carry_pin a false
  | inr b =>
    obtain ⟨j, eq⟩ := offset b
    cases eq
    exact carry_pin (Nat.lt_of_add_lt_add_left h) true

theorem carry_support {n k d : Nat} (h : Cone k d (carryOut n)) : n+n ≤ k ^ d :=
  support_bound h (n+n) (fun i => i) (fun _ hi => all_pins hi) (fun _ _ _ _ eq => eq)

theorem adder_depth {d : Nat} (h : Cone 6 d (carryOut 128)) : 4 ≤ d :=
  depth_bound (t := 3) (carry_support h) (by decide)

/- Two different essential inputs exclude both constant and wire sources. -/
theorem two_pins {s : Signal} {n i j : Nat} (a : Essential s i)
    (b : Essential s j) (ne : i ≠ j) : ¬Free n s := by
  obtain ⟨x, y, changed, fixed⟩ := a
  intro free
  cases free with
  | inl c => exact changed (c x y)
  | inr h =>
    obtain ⟨p, _, eq⟩ := h
    cases Nat.decEq p i with
    | isFalse other => exact changed ((eq x y).mpr (fixed p other))
    | isTrue here =>
      obtain ⟨u, v, moved, still⟩ := b
      exact moved ((eq u v).mpr (still p (fun e => ne (here.symm.trans e))))

def blank : Pattern := fun _ => false

def one (j : Nat) : Pattern := raisePin blank j

theorem lit (j : Nat) : one j j = true := ite_eq_left rfl

theorem dark {j i : Nat} (h : i ≠ j) : one j i = false := ite_eq_right h

theorem across {n i : Nat} (hi : i < n) (j : Nat) : i < n+j :=
  Nat.lt_of_lt_of_le hi (Nat.le_add_right n j)

theorem one_carry (j : Nat) {k n : Nat} (bound : k ≤ n) : carry n (one j) k = false := by
  apply quiet
  intro i hi
  cases Nat.decEq i j with
  | isFalse ne => exact Or.inl (dark ne)
  | isTrue atBit =>
    cases atBit
    exact Or.inr (dark (Nat.ne_of_gt (across (Nat.lt_of_lt_of_le hi bound) j)))

theorem low_bit {n i : Nat} (hi : i < n) (j : Nat) :
    adder n i (one j) = differs (one j i) (one j (n+i)) := by
  unfold adder
  rw [ite_eq_left hi, one_carry j (Nat.le_of_lt hi)]
  cases differs (one j i) (one j (n+i)) <;> rfl

theorem zero_bit (n i : Nat) : adder n i blank = false := by
  have cold (k : Nat) : carry n blank k = false := quiet (fun _ _ => Or.inl rfl)
  unfold adder
  cases Nat.lt_or_ge i n with
  | inl hi =>
    rw [ite_eq_left hi, cold]
    rfl
  | inr ge =>
    rw [ite_eq_right (Nat.not_lt_of_ge ge)]
    exact cold n

theorem sensed {n i j : Nat} (test : adder n i (one j) = true) : Essential (adder n i) j := by
  refine ⟨blank, one j, ?_, ?_⟩
  · rw [test, zero_bit]
    intro e
    cases e
  · intro l ne
    exact (dark ne).symm

theorem left_bit {n i : Nat} (hi : i < n) : adder n i (one i) = true := by
  rw [low_bit hi, lit, dark (Nat.ne_of_gt (across hi i))]
  rfl

theorem adder_port_cost {n : Nat} (pos : 0 < n) (i : Nat) (hi : i < n+1) :
    ¬Free (n+n) (adder n i) := by
  cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
  | inl eq =>
    cases eq
    rw [adder, ite_eq_right (Nat.lt_irrefl n)]
    exact two_pins (carry_pin pos false) (carry_pin pos true) (Nat.ne_of_lt (across pos 0))
  | inr lt =>
    have right : adder n i (one (n+i)) = true := by
      rw [low_bit lt, lit, dark (Nat.ne_of_lt (across lt i))]
      rfl
    exact two_pins (sensed (left_bit lt)) (sensed right) (Nat.ne_of_lt (across lt i))

theorem different_columns {n i j : Nat} (lt : i < j) (hi : j < n+1) :
    ¬Same (adder n i) (adder n j) := by
  have hi' := Nat.le_of_lt_succ hi
  have small := Nat.lt_of_lt_of_le lt hi'
  have off : adder n j (one i) = false := by
    unfold adder
    cases Nat.eq_or_lt_of_le hi' with
    | inl eq =>
      cases eq
      rw [ite_eq_right (Nat.lt_irrefl _)]
      exact one_carry i (Nat.le_refl _)
    | inr inside =>
      rw [ite_eq_left inside, one_carry i hi', dark (Nat.ne_of_gt lt),
          dark (Nat.ne_of_gt (across small j))]
      rfl
  intro eq
  have contradiction := (eq blank (one i)).mpr ((zero_bit n j).trans off.symm)
  rw [zero_bit, left_bit small] at contradiction
  cases contradiction

theorem adder_count {n : Nat} (pos : 0 < n) {gates : List Signal}
    (h : Implements (n+n) (n+1) gates (adder n)) : n+1 ≤ gates.length := by
  apply size_bound h (adder_port_cost pos)
  intro i j hi hj eq
  cases Nat.lt_trichotomy i j with
  | inl lt => exact False.elim (different_columns lt hj eq)
  | inr rest =>
    cases rest with
    | inl same => exact same
    | inr gt => exact False.elim (different_columns gt hi (fun x y => (eq x y).symm))

theorem adder_size {gates : List Signal} (h : Implements 256 129 gates (adder 128)) :
    129 ≤ gates.length :=
  adder_count (Nat.succ_pos 127) h

end Limits
