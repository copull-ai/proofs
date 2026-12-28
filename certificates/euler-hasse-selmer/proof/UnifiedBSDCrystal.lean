set_option genInjectivity false
set_option autoImplicit false
/-
SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 AND CC-BY-NC-4.0
SPDX-FileCopyrightText: 2026 Natsuki Yamaguchi <https://copull.ai>
SPDX-FileComment: https://github.com/copull-ai/proofs
Adapted residue lemmas © 2026 Natsuki Yamaguchi, CC BY-NC 4.0.
https://creativecommons.org/licenses/by-nc/4.0/
-/

namespace Core.Word

theorem ite_f {α : Type} {p : Prop} [inst : Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by
  cases inst with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

theorem cancelL (a : Nat) {b c : Nat} (h : a + b = a + c) : b = c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ a ih => rw [Nat.succ_add, Nat.succ_add] at h; exact ih (Nat.succ.inj h)

theorem cancelR {a b : Nat} (c : Nat) (h : a + c = b + c) : a = b :=
  cancelL c ((Nat.add_comm c a).trans (h.trans (Nat.add_comm b c)))

theorem rdistrib (a b c : Nat) : (a + b) * c = a * c + b * c :=
  (Nat.mul_comm _ _).trans
    ((Nat.mul_add _ _ _).trans
      (congr (congrArg Nat.add (Nat.mul_comm c a)) (Nat.mul_comm c b)))

theorem mulA (a b : Nat) : (c : Nat) → (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 => (congrArg (· + a * b) (mulA a b c)).trans (Nat.mul_add _ _ _).symm

theorem subTail (x : Nat) : (m : Nat) → (x + m) - m = x
  | 0 => rfl
  | m + 1 => (Nat.succ_sub_succ_eq_sub ..).trans (subTail x m)

theorem putBack {m x : Nat} (h : m ≤ x) : (x - m) + m = x := by
  obtain ⟨k, hk⟩ := Nat.le.dest h
  rw [← hk, Nat.add_comm m k, subTail]

theorem le_trans_w {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih

theorem pow2_pos : (k : Nat) → 0 < 2 ^ k
  | 0 => Nat.zero_lt_succ 0
  | _ + 1 => Nat.mul_pos (pow2_pos _) (Nat.zero_lt_succ 1)

theorem modCoreEq (x y : Nat) (hy : 0 < y) : Nat.modCore x y = x % y := by
  have sm : ∀ u, u < y → Nat.modCore u y = u := fun u hu => by
    unfold Nat.modCore; split
    · rw [Nat.modCore.go]; split
      · exact False.elim (Nat.not_le_of_gt hu (by assumption))
      · rfl
    · contradiction
  cases x with
  | zero => exact sm 0 hy
  | succ n =>
    change Nat.modCore (n + 1) y = (if y ≤ n + 1 then Nat.modCore (n + 1) y else n + 1)
    split
    · rfl
    · exact sm (n + 1) (Nat.lt_of_not_ge (by assumption))

theorem division (x y : Nat) (hy : 0 < y) : y * (x / y) + x % y = x := by
  have go : ∀ f u (hf : u < f),
      y * Nat.div.go y hy f u hf + Nat.modCore.go y hy f u hf = u := by
    intro f; induction f with
    | zero => intro u hf; exact False.elim (Nat.not_succ_le_zero u hf)
    | succ _ ih =>
      intro u hf; rw [Nat.div.go, Nat.modCore.go]; split
      · rename_i hx; rw [Nat.mul_succ, Nat.add_right_comm, ih, putBack hx]
      · exact Nat.zero_add u
  rw [← modCoreEq x y hy]; change y * Nat.div x y + Nat.modCore x y = x
  unfold Nat.div Nat.modCore; split
  · apply go
  · contradiction

theorem rem_lt (x y : Nat) (hy : 0 < y) : x % y < y :=
  modCoreEq x y hy ▸ Nat.modCore_lt hy

theorem components (x y q r : Nat) (hy : 0 < y) (hr : r < y) (e : y * q + r = x) :
    x / y = q ∧ x % y = r := by
  have fb : ∀ a b c d, c < y → a < b → y * a + c ≠ y * b + d := fun a b c d hc hab eq =>
    Nat.lt_irrefl _ (eq ▸ Nat.lt_of_lt_of_le (by rw [Nat.mul_succ]; exact Nat.add_lt_add_left hc _)
      (le_trans_w (Nat.mul_le_mul_left y hab) (Nat.le_add_right (y * b) d)))
  have t := (division x y hy).trans e.symm
  have l : x / y = q := Nat.le_antisymm
    (Nat.le_of_not_gt (fun h => fb _ _ _ _ hr h t.symm))
    (Nat.le_of_not_gt (fun h => fb _ _ _ _ (rem_lt _ _ hy) h t))
  rw [l] at t
  exact ⟨l, cancelL _ t⟩

theorem modSmall {x m : Nat} (h : x < m) : x % m = x := by
  cases x with
  | zero => rfl
  | succ n =>
    change (if m ≤ n + 1 then Nat.modCore (n + 1) m else n + 1) = n + 1
    exact ite_f (Nat.not_le_of_gt h) _ _

theorem add_mul_mod (m q u : Nat) (hm : 0 < m) : (m * q + u) % m = u % m :=
  (components (m * q + u) m (q + u / m) (u % m) hm (rem_lt u m hm)
    (by rw [Nat.mul_add, Nat.add_assoc, division u m hm])).2

theorem mod_mul (a c m : Nat) (hm : 0 < m) : ((a % m) * c) % m = (a * c) % m := by
  have e : a * c = m * ((a / m) * c) + (a % m) * c := by
    calc a * c = (m * (a / m) + a % m) * c := congrArg (· * c) (division a m hm).symm
         _ = m * ((a / m) * c) + (a % m) * c := by rw [rdistrib, mulA]
  rw [e, add_mul_mod m _ _ hm]

theorem mod_add_l (a b m : Nat) (hm : 0 < m) : ((a % m) + b) % m = (a + b) % m := by
  have e : a + b = m * (a / m) + (a % m + b) := by
    rw [← Nat.add_assoc, division a m hm]
  rw [e, add_mul_mod m _ _ hm]

theorem u64_eq_of_toNat {a b : UInt64} (h : a.toNat = b.toNat) : a = b := by
  cases a with | ofBitVec av => cases av with | ofFin af => cases af with | mk an alt =>
  cases b with | ofBitVec bv => cases bv with | ofFin bf => cases bf with | mk bn blt =>
  dsimp [UInt64.toNat, BitVec.toNat] at h
  cases h
  rfl

private theorem zero_sub_w : (k : Nat) → 0 - k = 0
  | 0 => rfl
  | k + 1 => congrArg Nat.pred (zero_sub_w k)

private theorem sub_add_zero_w (a k : Nat) : a - (a + k) = 0 := by
  induction a with
  | zero => rw [Nat.zero_add]; exact zero_sub_w k
  | succ n ih => rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub]; exact ih

theorem sub_eq_zero_of_le_w {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  obtain ⟨k, hk⟩ := Nat.le.dest h
  rw [← hk]
  exact sub_add_zero_w a k

end Core.Word

namespace Core.Algebra

open Core.Word

structure Semi (α : Type) where
  zero : α
  one : α
  add : α → α → α
  mul : α → α → α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  zero_mul : ∀ a, mul zero a = zero
  mul_zero : ∀ a, mul a zero = zero

theorem Semi.add_zero {α : Type} (S : Semi α) (a : α) : S.add a S.zero = a :=
  (S.add_comm a S.zero).trans (S.zero_add a)

theorem Semi.add_left_comm {α : Type} (S : Semi α) (a b c : α) :
    S.add a (S.add b c) = S.add b (S.add a c) := by
  rw [← S.add_assoc, S.add_comm a b, S.add_assoc]

noncomputable def natSemi : Semi Nat where
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  zero_add := Nat.zero_add
  mul_assoc := mulA
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  left_distrib := Nat.mul_add
  right_distrib := rdistrib
  zero_mul := Nat.zero_mul
  mul_zero := Nat.mul_zero

abbrev Rep := Nat × Nat

noncomputable def repEq (x y : Rep) : Prop := x.1 + y.2 = y.1 + x.2
noncomputable def repZero : Rep := (0, 0)
noncomputable def repNeg (x : Rep) : Rep := (x.2, x.1)
noncomputable def repAdd (x y : Rep) : Rep := (x.1 + y.1, x.2 + y.2)
noncomputable def repSub (x y : Rep) : Rep := repAdd x (repNeg y)
noncomputable def repMul (x y : Rep) : Rep := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)

theorem repEq_refl (x : Rep) : repEq x x := rfl
theorem repEq_symm {x y : Rep} (h : repEq x y) : repEq y x := h.symm

theorem add4_mid_a (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, Nat.add_left_comm b c d, ← Nat.add_assoc]

theorem repEq_trans {x y z : Rep} (h1 : repEq x y) (h2 : repEq y z) : repEq x z := by
  unfold repEq at h1 h2 ⊢
  apply cancelR y.2
  apply cancelR y.1
  have eq1 : x.1 + z.2 + y.2 + y.1 = (x.1 + y.2) + (y.1 + z.2) := by
    rw [Nat.add_assoc (x.1 + z.2), add4_mid_a, Nat.add_comm z.2 y.1]
  have eq2 : z.1 + x.2 + y.2 + y.1 = (y.1 + x.2) + (z.1 + y.2) := by
    rw [Nat.add_assoc (z.1 + x.2), add4_mid_a,
        Nat.add_comm (z.1 + y.2), Nat.add_comm x.2 y.1]
  rw [eq1, eq2, h1, h2]

theorem repAdd_comm (x y : Rep) : repEq (repAdd x y) (repAdd y x) := by
  unfold repEq repAdd
  rw [Nat.add_comm x.1 y.1, Nat.add_comm x.2 y.2]

theorem repAdd_assoc (x y z : Rep) :
    repEq (repAdd (repAdd x y) z) (repAdd x (repAdd y z)) := by
  unfold repEq repAdd
  rw [Nat.add_assoc x.1 y.1 z.1, Nat.add_assoc x.2 y.2 z.2]

theorem repZero_add (x : Rep) : repEq (repAdd repZero x) x := by
  unfold repEq repAdd repZero
  rw [Nat.zero_add, Nat.zero_add]

theorem repAdd_neg (x : Rep) : repEq (repAdd x (repNeg x)) repZero := by
  unfold repEq repAdd repNeg repZero
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm]

theorem repMul_comm (x y : Rep) : repEq (repMul x y) (repMul y x) := by
  unfold repEq repMul
  rw [Nat.mul_comm x.1 y.1, Nat.mul_comm x.2 y.2,
      Nat.mul_comm x.1 y.2, Nat.mul_comm x.2 y.1, Nat.add_comm (y.2 * x.1)]

theorem repLeft_distrib (x y z : Rep) :
    repEq (repMul x (repAdd y z)) (repAdd (repMul x y) (repMul x z)) := by
  unfold repEq repMul repAdd
  have p1 : x.1 * (y.1 + z.1) + x.2 * (y.2 + z.2) =
            (x.1 * y.1 + x.2 * y.2) + (x.1 * z.1 + x.2 * z.2) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.add_assoc, ← Nat.add_assoc (x.1 * z.1),
        Nat.add_comm (x.1 * z.1) (x.2 * y.2), Nat.add_assoc (x.2 * y.2), ← Nat.add_assoc]
  have p2 : x.1 * (y.2 + z.2) + x.2 * (y.1 + z.1) =
            (x.1 * y.2 + x.2 * y.1) + (x.1 * z.2 + x.2 * z.1) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.add_assoc, ← Nat.add_assoc (x.1 * z.2),
        Nat.add_comm (x.1 * z.2) (x.2 * y.1), Nat.add_assoc (x.2 * y.1), ← Nat.add_assoc]
  rw [p1, p2]

end Core.Algebra

namespace Core.RingNF

open Core.Word
open Core.Algebra

structure CSemi (α : Type) extends Semi α where
  mul_comm : ∀ a b, mul a b = mul b a

noncomputable def natCSemi : CSemi Nat where
  toSemi := natSemi
  mul_comm := Nat.mul_comm

theorem mul_left_comm {α : Type} (C : CSemi α) (a b c : α) :
    C.mul a (C.mul b c) = C.mul b (C.mul a c) := by
  rw [← C.mul_assoc, C.mul_comm a b, C.mul_assoc]

theorem mul4S {α : Type} (C : CSemi α) (a b c d : α) :
    C.mul (C.mul a b) (C.mul c d) = C.mul (C.mul a c) (C.mul b d) := by
  rw [C.mul_assoc, ← C.mul_assoc b c d, C.mul_comm b c, C.mul_assoc c b d, ← C.mul_assoc]

noncomputable def nth {α : Type} (d : α) : List α → Nat → α
  | [] => fun _ => d
  | x :: xs => fun i =>
    match i with
    | 0 => x
    | i + 1 => nth d xs i

noncomputable def ncS {α : Type} (C : CSemi α) : Nat → α
  | 0 => C.zero
  | k + 1 => C.add (ncS C k) C.one

inductive SE where
  | v : Nat → SE
  | n : Nat → SE
  | a : SE → SE → SE
  | m : SE → SE → SE

noncomputable def denS {α : Type} (C : CSemi α) (env : List α) : SE → α
  | SE.v i => nth C.zero env i
  | SE.n k => ncS C k
  | SE.a x y => C.add (denS C env x) (denS C env y)
  | SE.m x y => C.mul (denS C env x) (denS C env y)

theorem nc_add {α : Type} (C : CSemi α) (a : Nat) :
    ∀ b, ncS C (a + b) = C.add (ncS C a) (ncS C b)
  | 0 => (C.toSemi.add_zero _).symm
  | b + 1 => by
    show C.add (ncS C (a + b)) C.one = C.add (ncS C a) (C.add (ncS C b) C.one)
    rw [nc_add C a b, C.add_assoc]

theorem nc_mul {α : Type} (C : CSemi α) (a : Nat) :
    ∀ b, ncS C (a * b) = C.mul (ncS C a) (ncS C b)
  | 0 => (C.mul_zero _).symm
  | b + 1 => by
    show ncS C (a * b + a) = C.mul (ncS C a) (C.add (ncS C b) C.one)
    rw [nc_add, nc_mul C a b, C.left_distrib, C.mul_one]

noncomputable def insV (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    match Nat.ble x y with
    | true => x :: y :: ys
    | false => y :: insV x ys

noncomputable def mulM : List Nat → List Nat → List Nat
  | [] => fun b => b
  | x :: xs => fun b => insV x (mulM xs b)

noncomputable def eqM : List Nat → List Nat → Bool
  | [] => fun b =>
    match b with
    | [] => true
    | _ :: _ => false
  | x :: xs => fun b =>
    match b with
    | [] => false
    | y :: ys => Nat.beq x y && eqM xs ys

noncomputable def ltM : List Nat → List Nat → Bool
  | [] => fun b =>
    match b with
    | [] => false
    | _ :: _ => true
  | x :: xs => fun b =>
    match b with
    | [] => false
    | y :: ys => Nat.blt x y || (Nat.beq x y && ltM xs ys)

noncomputable def addT (m : List Nat) (c : Nat) : List (List Nat × Nat) → List (List Nat × Nat)
  | [] => [(m, c)]
  | t :: p =>
    match eqM m t.1 with
    | true => (t.1, c + t.2) :: p
    | false =>
      match ltM m t.1 with
      | true => (m, c) :: t :: p
      | false => t :: addT m c p

noncomputable def addQ : List (List Nat × Nat) → List (List Nat × Nat) → List (List Nat × Nat)
  | [] => fun q => q
  | t :: p => fun q => addT t.1 t.2 (addQ p q)

noncomputable def mulT (m : List Nat) (c : Nat) : List (List Nat × Nat) → List (List Nat × Nat)
  | [] => []
  | t :: q => addT (mulM m t.1) (c * t.2) (mulT m c q)

noncomputable def mulQ : List (List Nat × Nat) → List (List Nat × Nat) → List (List Nat × Nat)
  | [] => fun _ => []
  | t :: p => fun q => addQ (mulT t.1 t.2 q) (mulQ p q)

noncomputable def norm : SE → List (List Nat × Nat)
  | SE.v i => [([i], 1)]
  | SE.n k =>
    match k with
    | 0 => []
    | k + 1 => [([], k + 1)]
  | SE.a x y => addQ (norm x) (norm y)
  | SE.m x y => mulQ (norm x) (norm y)

noncomputable def eqQ : List (List Nat × Nat) → List (List Nat × Nat) → Bool
  | [] => fun q =>
    match q with
    | [] => true
    | _ :: _ => false
  | t :: p => fun q =>
    match q with
    | [] => false
    | u :: q' => eqM t.1 u.1 && Nat.beq t.2 u.2 && eqQ p q'

noncomputable def denM {α : Type} (C : CSemi α) (env : List α) : List Nat → α
  | [] => C.one
  | i :: m => C.mul (nth C.zero env i) (denM C env m)

noncomputable def denQ {α : Type} (C : CSemi α) (env : List α) : List (List Nat × Nat) → α
  | [] => C.zero
  | t :: p => C.add (C.mul (ncS C t.2) (denM C env t.1)) (denQ C env p)

theorem andb {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact ⟨rfl, h⟩

theorem eqM_sound : ∀ (a b : List Nat), eqM a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | x :: xs, y :: ys, h => by
    have s := andb h
    rw [Nat.eq_of_beq_eq_true s.1, eqM_sound xs ys s.2]

theorem eqQ_sound : ∀ (p q : List (List Nat × Nat)), eqQ p q = true → p = q
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | (m1, c1) :: p, (m2, c2) :: q, h => by
    have s := andb h
    have s1 := andb s.1
    have e1 : m1 = m2 := eqM_sound m1 m2 s1.1
    have e2 : c1 = c2 := Nat.eq_of_beq_eq_true s1.2
    rw [e1, e2, eqQ_sound p q s.2]

theorem den_insV {α : Type} (C : CSemi α) (env : List α) (x : Nat) :
    ∀ l, denM C env (insV x l) = C.mul (nth C.zero env x) (denM C env l)
  | [] => rfl
  | y :: ys => by
    show denM C env (match Nat.ble x y with
      | true => x :: y :: ys
      | false => y :: insV x ys) = _
    cases Nat.ble x y with
    | true => rfl
    | false =>
      show C.mul (nth C.zero env y) (denM C env (insV x ys)) =
        C.mul (nth C.zero env x) (C.mul (nth C.zero env y) (denM C env ys))
      rw [den_insV C env x ys, mul_left_comm]

theorem den_mulM {α : Type} (C : CSemi α) (env : List α) :
    ∀ a b, denM C env (mulM a b) = C.mul (denM C env a) (denM C env b)
  | [], b => (C.one_mul _).symm
  | x :: xs, b => by
    show denM C env (insV x (mulM xs b)) = C.mul (C.mul (nth C.zero env x) (denM C env xs)) (denM C env b)
    rw [den_insV, den_mulM C env xs b, C.mul_assoc]

theorem den_addT {α : Type} (C : CSemi α) (env : List α) (m : List Nat) (c : Nat) :
    ∀ p, denQ C env (addT m c p) = C.add (C.mul (ncS C c) (denM C env m)) (denQ C env p)
  | [] => rfl
  | t :: p => by
    show denQ C env (match eqM m t.1 with
      | true => (t.1, c + t.2) :: p
      | false =>
        match ltM m t.1 with
        | true => (m, c) :: t :: p
        | false => t :: addT m c p) = _
    cases h : eqM m t.1 with
    | true =>
      show C.add (C.mul (ncS C (c + t.2)) (denM C env t.1)) (denQ C env p) =
        C.add (C.mul (ncS C c) (denM C env m))
          (C.add (C.mul (ncS C t.2) (denM C env t.1)) (denQ C env p))
      rw [eqM_sound m t.1 h, nc_add, C.right_distrib, C.add_assoc]
    | false =>
      show denQ C env (match ltM m t.1 with
        | true => (m, c) :: t :: p
        | false => t :: addT m c p) = _
      cases ltM m t.1 with
      | true => rfl
      | false =>
        show C.add (C.mul (ncS C t.2) (denM C env t.1)) (denQ C env (addT m c p)) =
          C.add (C.mul (ncS C c) (denM C env m))
            (C.add (C.mul (ncS C t.2) (denM C env t.1)) (denQ C env p))
        rw [den_addT C env m c p, C.toSemi.add_left_comm]

theorem den_addQ {α : Type} (C : CSemi α) (env : List α) :
    ∀ p q, denQ C env (addQ p q) = C.add (denQ C env p) (denQ C env q)
  | [], q => (C.zero_add _).symm
  | t :: p, q => by
    show denQ C env (addT t.1 t.2 (addQ p q)) =
      C.add (C.add (C.mul (ncS C t.2) (denM C env t.1)) (denQ C env p)) (denQ C env q)
    rw [den_addT, den_addQ C env p q, C.add_assoc]

theorem den_mulT {α : Type} (C : CSemi α) (env : List α) (m : List Nat) (c : Nat) :
    ∀ q, denQ C env (mulT m c q) = C.mul (C.mul (ncS C c) (denM C env m)) (denQ C env q)
  | [] => (C.mul_zero _).symm
  | t :: q => by
    show denQ C env (addT (mulM m t.1) (c * t.2) (mulT m c q)) =
      C.mul (C.mul (ncS C c) (denM C env m))
        (C.add (C.mul (ncS C t.2) (denM C env t.1)) (denQ C env q))
    rw [den_addT, den_mulT C env m c q, nc_mul, den_mulM, C.left_distrib, mul4S]

theorem den_mulQ {α : Type} (C : CSemi α) (env : List α) :
    ∀ p q, denQ C env (mulQ p q) = C.mul (denQ C env p) (denQ C env q)
  | [], q => (C.zero_mul _).symm
  | t :: p, q => by
    show denQ C env (addQ (mulT t.1 t.2 q) (mulQ p q)) =
      C.mul (C.add (C.mul (ncS C t.2) (denM C env t.1)) (denQ C env p)) (denQ C env q)
    rw [den_addQ, den_mulT, den_mulQ C env p q, C.right_distrib]

theorem den_norm {α : Type} (C : CSemi α) (env : List α) :
    ∀ e, denQ C env (norm e) = denS C env e
  | SE.v i => by
    show C.add (C.mul (C.add C.zero C.one) (C.mul (nth C.zero env i) C.one)) C.zero = nth C.zero env i
    rw [C.zero_add, C.one_mul, C.mul_one, C.toSemi.add_zero]
  | SE.n 0 => rfl
  | SE.n (k + 1) => by
    show C.add (C.mul (ncS C (k + 1)) C.one) C.zero = ncS C (k + 1)
    rw [C.mul_one, C.toSemi.add_zero]
  | SE.a x y => by
    show denQ C env (addQ (norm x) (norm y)) = C.add (denS C env x) (denS C env y)
    rw [den_addQ, den_norm C env x, den_norm C env y]
  | SE.m x y => by
    show denQ C env (mulQ (norm x) (norm y)) = C.mul (denS C env x) (denS C env y)
    rw [den_mulQ, den_norm C env x, den_norm C env y]

theorem semi_eq {α : Type} (C : CSemi α) (env : List α) (x y : SE)
    (h : eqQ (norm x) (norm y) = true) : denS C env x = denS C env y := by
  rw [← den_norm C env x, ← den_norm C env y, eqQ_sound _ _ h]

end Core.RingNF

namespace Core.IntRing

open Core.Word
open Core.Algebra
open Core.RingNF

theorem subNatNat_add_left (q k : Nat) : Int.subNatNat (q + k) q = Int.ofNat k := by
  unfold Int.subNatNat
  rw [sub_eq_zero_of_le_w (Nat.le_add_right q k), Nat.add_comm q k, subTail]

theorem subNatNat_add_right (p k : Nat) : Int.subNatNat p (p + k + 1) = Int.negSucc k := by
  unfold Int.subNatNat
  rw [Nat.add_assoc, Nat.add_comm p (k + 1), subTail]

theorem subNatNat_zero (k : Nat) : Int.subNatNat k 0 = Int.ofNat k := by
  have t := subNatNat_add_left 0 k
  rw [Nat.zero_add] at t
  exact t

theorem subNatNat_zero_left (k : Nat) : Int.subNatNat 0 (k + 1) = Int.negSucc k := by
  have t := subNatNat_add_right 0 k
  rw [Nat.zero_add] at t
  exact t

theorem subNatNat_zero_neg : ∀ k : Nat, Int.subNatNat 0 k = Int.negOfNat k
  | 0 => rfl
  | k + 1 => subNatNat_zero_left k

theorem subNatNat_cases (p q : Nat) :
    (∃ k, p = q + k ∧ Int.subNatNat p q = Int.ofNat k) ∨
      (∃ k, q = p + k + 1 ∧ Int.subNatNat p q = Int.negSucc k) :=
  Or.elim (Nat.lt_or_ge p q)
    (fun hlt => Or.inr ⟨q - (p + 1), by
      have e : q = p + (q - (p + 1)) + 1 := by
        have t := putBack (m := p + 1) (x := q) hlt
        rw [← Nat.add_assoc, Nat.add_comm (q - (p + 1)) p] at t
        exact t.symm
      exact ⟨e, by
        have t := subNatNat_add_right p (q - (p + 1))
        rw [← e] at t
        exact t⟩⟩)
    (fun hge => Or.inl ⟨p - q, by
      have e : p = q + (p - q) := by
        have t := putBack hge
        rw [Nat.add_comm] at t
        exact t.symm
      exact ⟨e, by
        have t := subNatNat_add_left q (p - q)
        rw [← e] at t
        exact t⟩⟩)

theorem subNatNat_congr {p q p' q' : Nat} (h : p + q' = p' + q) :
    Int.subNatNat p q = Int.subNatNat p' q' :=
  Or.elim (subNatNat_cases p q)
    (fun ⟨k, hp, hv⟩ => by
      have e : p' = q' + k := by
        rw [hp] at h
        have h2 : (q' + k) + q = p' + q :=
          ((Core.RingNF.semi_eq natCSemi [q, k, q'] (SE.a (SE.a (SE.v 2) (SE.v 1)) (SE.v 0)) (SE.a (SE.a (SE.v 0) (SE.v 1)) (SE.v 2)) (by decide +kernel))).trans h
        exact (cancelR q h2).symm
      rw [hv, e, subNatNat_add_left])
    (fun ⟨k, hq, hv⟩ => by
      have e : q' = p' + k + 1 := by
        rw [hq] at h
        have h2 : p + q' = p + (p' + k + 1) :=
          h.trans ((Core.RingNF.semi_eq natCSemi [p, k, p'] (SE.a (SE.v 2) (SE.a (SE.a (SE.v 0) (SE.v 1)) (SE.n 1))) (SE.a (SE.v 0) (SE.a (SE.a (SE.v 2) (SE.v 1)) (SE.n 1))) (by decide +kernel)))
        exact cancelL p h2
      rw [hv, e, subNatNat_add_right])

noncomputable def toRep : Int → Rep
  | Int.ofNat n => (n, 0)
  | Int.negSucc n => (0, n + 1)

noncomputable def ofRep (x : Rep) : Int := Int.subNatNat x.1 x.2

theorem of_to : ∀ z : Int, ofRep (toRep z) = z
  | Int.ofNat n => subNatNat_zero n
  | Int.negSucc n => subNatNat_zero_left n

theorem ofRep_congr {x y : Rep} (h : repEq x y) : ofRep x = ofRep y :=
  subNatNat_congr h

theorem to_of (x : Rep) : repEq (toRep (ofRep x)) x :=
  Or.elim (subNatNat_cases x.1 x.2)
    (fun ⟨k, hp, hv⟩ => by
      show (toRep (Int.subNatNat x.1 x.2)).1 + x.2 = x.1 + (toRep (Int.subNatNat x.1 x.2)).2
      rw [hv]
      show k + x.2 = x.1 + 0
      rw [hp, Nat.add_zero, Nat.add_comm])
    (fun ⟨k, hq, hv⟩ => by
      show (toRep (Int.subNatNat x.1 x.2)).1 + x.2 = x.1 + (toRep (Int.subNatNat x.1 x.2)).2
      rw [hv]
      show 0 + x.2 = x.1 + (k + 1)
      rw [hq, Nat.zero_add, Nat.add_assoc])

theorem eq_of_rep {a b : Int} (h : repEq (toRep a) (toRep b)) : a = b := by
  rw [← of_to a, ← of_to b]
  exact ofRep_congr h

theorem add_ofRep : ∀ a b : Int, Int.add a b = ofRep (repAdd (toRep a) (toRep b))
  | Int.ofNat m, Int.ofNat n => (subNatNat_zero (m + n)).symm
  | Int.ofNat m, Int.negSucc n => by
    show Int.subNatNat m (n + 1) = Int.subNatNat m (0 + (n + 1))
    rw [Nat.zero_add]
  | Int.negSucc m, Int.ofNat n => by
    show Int.subNatNat n (m + 1) = Int.subNatNat (0 + n) (m + 1)
    rw [Nat.zero_add]
  | Int.negSucc m, Int.negSucc n => by
    show Int.negSucc (m + n + 1) = Int.subNatNat 0 ((m + 1 + n) + 1)
    rw [subNatNat_zero_left]
    exact congrArg Int.negSucc ((Core.RingNF.semi_eq natCSemi [m, n] (SE.a (SE.a (SE.v 0) (SE.v 1)) (SE.n 1)) (SE.a (SE.a (SE.v 0) (SE.n 1)) (SE.v 1)) (by decide +kernel)))

theorem mul_ofRep : ∀ a b : Int, Int.mul a b = ofRep (repMul (toRep a) (toRep b))
  | Int.ofNat m, Int.ofNat n => by
    show Int.ofNat (m * n) = Int.subNatNat (m * n + 0 * 0) (m * 0 + 0 * n)
    rw [Nat.zero_mul n]
    exact (subNatNat_zero (m * n)).symm
  | Int.ofNat m, Int.negSucc n => by
    show Int.negOfNat (m * (n + 1)) = Int.subNatNat (m * 0 + 0 * (n + 1)) (m * (n + 1) + 0 * 0)
    rw [Nat.zero_mul (n + 1)]
    exact (subNatNat_zero_neg (m * (n + 1))).symm
  | Int.negSucc m, Int.ofNat n => by
    show Int.negOfNat ((m + 1) * n) = Int.subNatNat (0 * n + (m + 1) * 0) (0 * 0 + (m + 1) * n)
    rw [Nat.zero_mul n, Nat.zero_add ((m + 1) * n)]
    exact (subNatNat_zero_neg ((m + 1) * n)).symm
  | Int.negSucc m, Int.negSucc n => by
    show Int.ofNat ((m + 1) * (n + 1)) =
      Int.subNatNat (0 * 0 + (m + 1) * (n + 1)) (0 * (n + 1) + (m + 1) * 0)
    rw [Nat.zero_mul (n + 1), Nat.zero_add ((m + 1) * (n + 1))]
    exact (subNatNat_zero ((m + 1) * (n + 1))).symm

theorem neg_ofRep : ∀ a : Int, Int.neg a = ofRep (repNeg (toRep a))
  | Int.ofNat n => (subNatNat_zero_neg n).symm
  | Int.negSucc n => (subNatNat_zero (n + 1)).symm

theorem repAdd_congr {x x' y y' : Rep} (h1 : repEq x x') (h2 : repEq y y') :
    repEq (repAdd x y) (repAdd x' y') := by
  have a1 : x.1 + x'.2 = x'.1 + x.2 := h1
  have a2 : y.1 + y'.2 = y'.1 + y.2 := h2
  show (x.1 + y.1) + (x'.2 + y'.2) = (x'.1 + y'.1) + (x.2 + y.2)
  have e1 : (x.1 + y.1) + (x'.2 + y'.2) = (x.1 + x'.2) + (y.1 + y'.2) :=
    (Core.RingNF.semi_eq natCSemi [x.1, y.1, x'.2, y'.2] (SE.a (SE.a (SE.v 0) (SE.v 1)) (SE.a (SE.v 2) (SE.v 3))) (SE.a (SE.a (SE.v 0) (SE.v 2)) (SE.a (SE.v 1) (SE.v 3))) (by decide +kernel))
  have e2 : (x'.1 + x.2) + (y'.1 + y.2) = (x'.1 + y'.1) + (x.2 + y.2) :=
    (Core.RingNF.semi_eq natCSemi [x'.1, x.2, y'.1, y.2] (SE.a (SE.a (SE.v 0) (SE.v 1)) (SE.a (SE.v 2) (SE.v 3))) (SE.a (SE.a (SE.v 0) (SE.v 2)) (SE.a (SE.v 1) (SE.v 3))) (by decide +kernel))
  rw [e1, a1, a2, e2]

theorem repMul_congr_left {x x' : Rep} (y : Rep) (h : repEq x x') :
    repEq (repMul x y) (repMul x' y) := by
  have a : x.1 + x'.2 = x'.1 + x.2 := h
  show (x.1 * y.1 + x.2 * y.2) + (x'.1 * y.2 + x'.2 * y.1) =
    (x'.1 * y.1 + x'.2 * y.2) + (x.1 * y.2 + x.2 * y.1)
  have e1 : (x.1 * y.1 + x.2 * y.2) + (x'.1 * y.2 + x'.2 * y.1) =
      (x.1 + x'.2) * y.1 + (x'.1 + x.2) * y.2 :=
    (Core.RingNF.semi_eq natCSemi [x.1, x.2, x'.1, x'.2, y.1, y.2] (SE.a (SE.a (SE.m (SE.v 0) (SE.v 4)) (SE.m (SE.v 1) (SE.v 5))) (SE.a (SE.m (SE.v 2) (SE.v 5)) (SE.m (SE.v 3) (SE.v 4)))) (SE.a (SE.m (SE.a (SE.v 0) (SE.v 3)) (SE.v 4)) (SE.m (SE.a (SE.v 2) (SE.v 1)) (SE.v 5))) (by decide +kernel))
  have e2 : (x'.1 + x.2) * y.1 + (x.1 + x'.2) * y.2 =
      (x'.1 * y.1 + x'.2 * y.2) + (x.1 * y.2 + x.2 * y.1) :=
    (Core.RingNF.semi_eq natCSemi [x.1, x.2, x'.1, x'.2, y.1, y.2] (SE.a (SE.m (SE.a (SE.v 2) (SE.v 1)) (SE.v 4)) (SE.m (SE.a (SE.v 0) (SE.v 3)) (SE.v 5))) (SE.a (SE.a (SE.m (SE.v 2) (SE.v 4)) (SE.m (SE.v 3) (SE.v 5))) (SE.a (SE.m (SE.v 0) (SE.v 5)) (SE.m (SE.v 1) (SE.v 4)))) (by decide +kernel))
  rw [e1, ← e2, a]

theorem repMul_congr {x x' y y' : Rep} (h1 : repEq x x') (h2 : repEq y y') :
    repEq (repMul x y) (repMul x' y') :=
  repEq_trans (repMul_congr_left y h1)
    (repEq_trans (repMul_comm x' y)
      (repEq_trans (repMul_congr_left x' h2) (repMul_comm y' x')))

theorem add_rep (a b : Int) : repEq (toRep (Int.add a b)) (repAdd (toRep a) (toRep b)) := by
  rw [add_ofRep]
  exact to_of _

theorem mul_rep (a b : Int) : repEq (toRep (Int.mul a b)) (repMul (toRep a) (toRep b)) := by
  rw [mul_ofRep]
  exact to_of _

theorem neg_rep (a : Int) : repEq (toRep (Int.neg a)) (repNeg (toRep a)) := by
  rw [neg_ofRep]
  exact to_of _

theorem repMul_assoc (x y z : Rep) : repMul (repMul x y) z = repMul x (repMul y z) := by
  show ((x.1 * y.1 + x.2 * y.2) * z.1 + (x.1 * y.2 + x.2 * y.1) * z.2,
      (x.1 * y.1 + x.2 * y.2) * z.2 + (x.1 * y.2 + x.2 * y.1) * z.1) =
    (x.1 * (y.1 * z.1 + y.2 * z.2) + x.2 * (y.1 * z.2 + y.2 * z.1),
      x.1 * (y.1 * z.2 + y.2 * z.1) + x.2 * (y.1 * z.1 + y.2 * z.2))
  have e1 : (x.1 * y.1 + x.2 * y.2) * z.1 + (x.1 * y.2 + x.2 * y.1) * z.2 =
      x.1 * (y.1 * z.1 + y.2 * z.2) + x.2 * (y.1 * z.2 + y.2 * z.1) :=
    (Core.RingNF.semi_eq natCSemi [x.1, x.2, y.1, y.2, z.1, z.2] (SE.a (SE.m (SE.a (SE.m (SE.v 0) (SE.v 2)) (SE.m (SE.v 1) (SE.v 3))) (SE.v 4)) (SE.m (SE.a (SE.m (SE.v 0) (SE.v 3)) (SE.m (SE.v 1) (SE.v 2))) (SE.v 5))) (SE.a (SE.m (SE.v 0) (SE.a (SE.m (SE.v 2) (SE.v 4)) (SE.m (SE.v 3) (SE.v 5)))) (SE.m (SE.v 1) (SE.a (SE.m (SE.v 2) (SE.v 5)) (SE.m (SE.v 3) (SE.v 4))))) (by decide +kernel))
  have e2 : (x.1 * y.1 + x.2 * y.2) * z.2 + (x.1 * y.2 + x.2 * y.1) * z.1 =
      x.1 * (y.1 * z.2 + y.2 * z.1) + x.2 * (y.1 * z.1 + y.2 * z.2) :=
    (Core.RingNF.semi_eq natCSemi [x.1, x.2, y.1, y.2, z.1, z.2] (SE.a (SE.m (SE.a (SE.m (SE.v 0) (SE.v 2)) (SE.m (SE.v 1) (SE.v 3))) (SE.v 5)) (SE.m (SE.a (SE.m (SE.v 0) (SE.v 3)) (SE.m (SE.v 1) (SE.v 2))) (SE.v 4))) (SE.a (SE.m (SE.v 0) (SE.a (SE.m (SE.v 2) (SE.v 5)) (SE.m (SE.v 3) (SE.v 4)))) (SE.m (SE.v 1) (SE.a (SE.m (SE.v 2) (SE.v 4)) (SE.m (SE.v 3) (SE.v 5))))) (by decide +kernel))
  rw [e1, e2]

theorem add_assoc (a b c : Int) : Int.add (Int.add a b) c = Int.add a (Int.add b c) :=
  eq_of_rep (repEq_trans (add_rep _ c)
    (repEq_trans (repAdd_congr (add_rep a b) (repEq_refl _))
      (repEq_trans (repAdd_assoc _ _ _)
        (repEq_trans (repAdd_congr (repEq_refl _) (repEq_symm (add_rep b c)))
          (repEq_symm (add_rep a _))))))

theorem add_comm (a b : Int) : Int.add a b = Int.add b a :=
  eq_of_rep (repEq_trans (add_rep a b) (repEq_trans (repAdd_comm _ _) (repEq_symm (add_rep b a))))

theorem zero_add (a : Int) : Int.add (Int.ofNat 0) a = a :=
  eq_of_rep (repEq_trans (add_rep _ a) (repZero_add _))

theorem add_neg (a : Int) : Int.add a (Int.neg a) = Int.ofNat 0 :=
  eq_of_rep (repEq_trans (add_rep a _)
    (repEq_trans (repAdd_congr (repEq_refl _) (neg_rep a)) (repAdd_neg _)))

theorem mul_assoc (a b c : Int) : Int.mul (Int.mul a b) c = Int.mul a (Int.mul b c) :=
  eq_of_rep (repEq_trans (mul_rep _ c)
    (repEq_trans (repMul_congr (mul_rep a b) (repEq_refl _))
      (repEq_trans (by rw [repMul_assoc]; exact repEq_refl _)
        (repEq_trans (repMul_congr (repEq_refl _) (repEq_symm (mul_rep b c)))
          (repEq_symm (mul_rep a _))))))

theorem mul_comm (a b : Int) : Int.mul a b = Int.mul b a :=
  eq_of_rep (repEq_trans (mul_rep a b) (repEq_trans (repMul_comm _ _) (repEq_symm (mul_rep b a))))

theorem left_distrib (a b c : Int) :
    Int.mul a (Int.add b c) = Int.add (Int.mul a b) (Int.mul a c) :=
  eq_of_rep (repEq_trans (mul_rep a _)
    (repEq_trans (repMul_congr (repEq_refl _) (add_rep b c))
      (repEq_trans (repLeft_distrib _ _ _)
        (repEq_trans (repAdd_congr (repEq_symm (mul_rep a b)) (repEq_symm (mul_rep a c)))
          (repEq_symm (add_rep _ _))))))

end Core.IntRing

namespace LocalSeries

theorem iassoc (a b c : Int) : a + b + c = a + (b + c) := Core.IntRing.add_assoc a b c
theorem icomm (a b : Int) : a + b = b + a := Core.IntRing.add_comm a b
theorem ihead (a : Int) : 0 + a = a := Core.IntRing.zero_add a
theorem iundo (a : Int) : a + -a = 0 := Core.IntRing.add_neg a
theorem itimes (a b c : Int) : a * b * c = a * (b * c) := Core.IntRing.mul_assoc a b c
theorem iswap (a b : Int) : a * b = b * a := Core.IntRing.mul_comm a b
theorem isplit (a b c : Int) : a * (b + c) = a * b + a * c := Core.IntRing.left_distrib a b c

end LocalSeries

namespace LocalSeries

structure Factor where
  trace : Int
  det : Int

noncomputable def localFactor (p points : Nat) (good : Bool) : Factor :=
  ⟨Int.ofNat (p + 1) - Int.ofNat points, if good then Int.ofNat p else 0⟩

noncomputable def advance (q : Factor) (a b : Int) : Int := q.trace * b - q.det * a

noncomputable def iterate (q : Factor) : Nat → Int × Int
  | 0 => (1, q.trace)
  | n+1 => let z := iterate q n
           (z.2, advance q z.1 z.2)

noncomputable def pp (q : Factor) (n : Nat) : Int := (iterate q n).1

noncomputable def Recurrence (q : Factor) (u : Nat → Int) : Prop :=
  u 0 = 1 ∧ u 1 = q.trace ∧ ∀ n : Nat, u (n+2) = advance q (u n) (u (n+1))

end LocalSeries

namespace LocalSeries

theorem divide (p k : Nat) (hp : 0 < p) : (p*k)/p=k ∧ (p*k)%p=0 :=
  Core.Word.components _ _ _ _ hp hp rfl

end LocalSeries

namespace LocalSeries

theorem itail (x : Int) : x + 0 = x := (icomm x 0).trans (ihead x)
theorem iother (x : Int) : -x + x = 0 := (icomm _ _).trans (iundo x)
theorem selfOne (x : Int) : x * 1 = x := (iswap x 1).trans (Int.one_mul x)

theorem oppEq {x y : Int} (h : x + y = 0) : x = -y :=
  calc x = x + 0 := (itail _).symm
       _ = x + (y + -y) := congrArg (x + ·) (iundo y).symm
       _ = x + y + -y := (iassoc _ _ _).symm
       _ = 0 + -y := congrArg (· + -y) h
       _ = -y := ihead _

theorem mulNull (x : Int) : x * 0 = 0 := by
  have h : x*0 = x*0 + x*0 := (congrArg (x * ·) (ihead 0).symm).trans (isplit _ _ _)
  have h' := congrArg (- (x*0) + ·) h
  rw [← iassoc, iother, ihead] at h'
  exact h'.symm

theorem mulOpp (x y : Int) : x * -y = -(x*y) := by
  apply oppEq
  rw [← isplit, iother, mulNull]

theorem oppMul (x y : Int) : -x*y = -(x*y) := by
  rw [iswap, mulOpp, iswap y x]

theorem minusTimes (x y z : Int) : (x-y)*z = x*z-y*z := by
  rw [Int.sub_eq_add_neg, iswap, isplit, mulOpp, iswap z x, iswap z y]
  rfl

theorem oppDiff (x y : Int) : -x + y = -(x-y) := by
  apply oppEq
  rw [Int.sub_eq_add_neg, icomm x, ← iassoc, iassoc (-x) y, iundo, itail, iother]

theorem cancelStep (x y : Int) : x + -y = 0 ↔ x = y :=
  ⟨fun h => (oppEq h).trans (Int.neg_neg _), fun h => h.symm ▸ iundo x⟩

noncomputable def poly (q : Factor) : List Int := [1,-q.trace,q.det]

noncomputable def convolve : List Int → (Nat → Int) → Nat → Int
  | [], _, _ => 0
  | c :: cs, u, n => c * u n + match n with
    | 0 => 0
    | k+1 => convolve cs u k

noncomputable def unit : Nat → Int
  | 0 => 1
  | _+1 => 0

noncomputable def Inverse (q : Factor) (u : Nat → Int) : Prop :=
  ∀ n : Nat, convolve (poly q) u n = unit n

theorem atZero (q : Factor) (u : Nat → Int) :
    convolve (poly q) u 0 = u 0 :=
  (itail (1 * u 0)).trans (Int.one_mul _)

theorem atOne (q : Factor) (u : Nat → Int) (h : u 0 = 1) :
    convolve (poly q) u 1 = u 1 + -q.trace := by
  change 1 * u 1 + (-q.trace * u 0 + 0) = _
  rw [Int.one_mul, h, selfOne, itail]

theorem single (c : Int) (u : Nat → Int) (n : Nat) : convolve [c] u n = c * u n + 0 := by
  cases n <;> rfl

theorem atHigher (q : Factor) (u : Nat → Int) (n : Nat) :
    convolve (poly q) u (n+2) = u (n+2) + -(advance q (u n) (u (n+1))) := by
  change 1 * u (n+2) + (-q.trace * u (n+1) + convolve [q.det] u n) = _
  rw [Int.one_mul, single, itail, oppMul, oppDiff]
  rfl

theorem inverseIff (q : Factor) (u : Nat → Int) : Inverse q u ↔ Recurrence q u := by
  constructor
  · intro h
    have e : u 0 = 1 := (atZero q u).symm.trans (h 0)
    exact ⟨e, (cancelStep _ _).mp ((atOne q u e).symm.trans (h 1)),
      fun n => (cancelStep _ _).mp ((atHigher _ _ n).symm.trans (h (n+2)))⟩
  · intro h n
    cases n with
    | zero => exact (atZero q u).trans h.1
    | succ k =>
      cases k with
      | zero => exact (atOne _ _ h.1).trans ((cancelStep _ _).mpr h.2.1)
      | succ j => exact (atHigher _ _ j).trans ((cancelStep _ _).mpr (h.2.2 j))

theorem ppRec (q : Factor) : Recurrence q (pp q) := ⟨rfl,rfl,fun _ => rfl⟩

theorem ppUnique (q : Factor) (u : Nat → Int) :
    Inverse q u ↔ ∀ n : Nat, u n = pp q n := by
  constructor
  · intro h n
    have g := (inverseIff _ _).mp h
    have both : ∀ j, u j = pp q j ∧ u (j+1) = pp q (j+1) := by
      intro j
      induction j with
      | zero => exact ⟨g.1,g.2.1⟩
      | succ j ih =>
        refine ⟨ih.2,?_⟩
        rw [g.2.2 j, ih.1, ih.2]
        rfl
    exact (both n).1
  · intro e
    apply (inverseIff _ _).mpr
    refine ⟨e 0,e 1,fun j => ?_⟩
    rw [e (j+2), e j, e (j+1)]
    rfl

end LocalSeries

namespace LocalSeries

noncomputable def AtPrime (p : Nat) (q : Factor) (a : Nat → Int) : Prop :=
  ∀ n : Nat, a (p*n) =
    q.trace * a n - (if n % p = 0 then q.det * a (n/p) else 0)

noncomputable def ByPowers (p : Nat) (q : Factor) (a : Nat → Int) : Prop :=
  ∀ m : Nat, m % p ≠ 0 → ∀ k : Nat, a (p^k * m) = pp q k * a m

theorem positive {p : Nat} (h : 1 < p) : 0 < p :=
  Nat.lt_trans (Nat.zero_lt_succ 0) h

theorem branch {α : Type} {P : Prop} [s : Decidable P] (h : P) (x y : α) :
    (if P then x else y) = x := by
  cases s with
  | isTrue _ => rfl
  | isFalse e => exact False.elim (e h)

theorem subNull (x : Int) : x - 0 = x := itail x

theorem powerUp (p j m : Nat) : p^(j+1)*m = p*(p^j*m) := by
  change p^j * p * m = _
  rw [Nat.mul_comm (p^j) p, Core.Word.mulA]

theorem coeffFirst {p : Nat} {q : Factor} {a : Nat → Int} (h : AtPrime p q a)
    (m : Nat) (hm : m%p ≠ 0) : a (p*m) = q.trace * a m :=
  (h m).trans (by rw [Core.Word.ite_f hm, subNull])

theorem coeffNext {p : Nat} {q : Factor} {a : Nat → Int} (h : AtPrime p q a)
    (hp : 0 < p) (m : Nat) : a (p*(p*m)) = advance q (a m) (a (p*m)) := by
  have v := divide p m hp
  rw [h (p*m), branch v.2, v.1]
  rfl

theorem advanceScale (q : Factor) (x y z : Int) :
    advance q (x*z) (y*z) = advance q x y * z := by
  unfold advance
  rw [minusTimes, itimes, itimes]

theorem powersOfRec {p : Nat} {q : Factor} {a : Nat → Int}
    (hp : 0 < p) (h : AtPrime p q a) : ByPowers p q a := by
  intro m hm k
  have b : ∀ i, a (p^i*m) = pp q i * a m ∧ a (p^(i+1)*m) = pp q (i+1)*a m := by
    intro i
    induction i with
    | zero =>
      constructor
      · change a (1*m) = 1*a m
        rw [Nat.one_mul, Int.one_mul]
      · rw [powerUp]
        change a (p*(1*m)) = q.trace*a m
        rw [Nat.one_mul]
        exact coeffFirst h m hm
    | succ i ih =>
      refine ⟨ih.2,?_⟩
      have e := coeffNext h hp (p^i*m)
      rw [← powerUp p i, ← powerUp p (i+1), ih.1, ih.2, advanceScale] at e
      exact e
  exact (b k).1

theorem factorOut {x p : Nat} (hp : 0 < p) (hx : x%p=0) : p*(x/p)=x := by
  have e := Core.Word.division x p hp
  rw [hx, Nat.add_zero] at e
  exact e

theorem strictFactor {p k : Nat} (hp : 1 < p) (hk : 0 < k) : k < p*k :=
  Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.one_mul k).symm) (Nat.mul_lt_mul_of_pos_right hp hk)

theorem strip {p : Nat} (hp : 1 < p) (n : Nat) (hn : 0 < n) :
    ∃ k m : Nat, n = p^k*m ∧ m%p ≠ 0 := by
  have aux : ∀ b x : Nat, x ≤ b → 0 < x → ∃ k m : Nat, x = p^k*m ∧ m%p ≠ 0 := by
    intro b
    induction b with
    | zero => intro x le lt; exact False.elim (Nat.not_lt_of_ge le lt)
    | succ b ih =>
      intro x le lt
      cases Nat.decEq (x%p) 0 with
      | isFalse e => exact ⟨0,x,(Nat.one_mul x).symm,e⟩
      | isTrue e =>
        have ex := factorOut (positive hp) e
        have hq : 0 < x/p := Nat.pos_of_ne_zero (fun ez => by
          rw [ez,Nat.mul_zero] at ex
          exact Nat.ne_of_gt lt ex.symm)
        have hlt : x/p < x := Nat.lt_of_lt_of_eq (strictFactor hp hq) ex
        obtain ⟨k,m,g,h⟩ := ih (x/p) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt le)) hq
        exact ⟨k+1,m,ex.symm.trans ((congrArg (p * ·) g).trans (powerUp p k m).symm),h⟩
  exact aux n n (Nat.le_refl _) hn

theorem recurrenceIff {p : Nat} (hp : 1 < p) (q : Factor)
    (a : Nat → Int) (az : a 0 = 0) : AtPrime p q a ↔ ByPowers p q a := by
  refine ⟨powersOfRec (positive hp),?_⟩
  intro h n
  cases Nat.eq_zero_or_pos n with
  | inl en =>
    rw [en,Nat.mul_zero,az,mulNull]
    have z := divide p 0 (positive hp)
    rw [Nat.mul_zero] at z
    rw [branch z.2,z.1,az,mulNull,subNull]
  | inr hn =>
    obtain ⟨k,m,e,b⟩ := strip hp n hn
    rw [e]
    have r := h m b
    cases k with
    | zero =>
      change a (p*(1*m)) = q.trace*a (1*m) - (if (1*m)%p=0 then q.det*a ((1*m)/p) else 0)
      rw [Nat.one_mul,Core.Word.ite_f b,subNull]
      have v := r 1
      rw [powerUp] at v
      change a (p*(1*m)) = q.trace * a m at v
      rw [Nat.one_mul] at v
      exact v
    | succ j =>
      have div := divide p (p^j*m) (positive hp)
      rw [powerUp,branch div.2,div.1,← powerUp p j,← powerUp p (j+1),r (j+2),r (j+1),r j]
      exact (advanceScale q (pp q j) (pp q (j+1)) (a m)).symm

end LocalSeries

namespace LocalSeries

noncomputable def Prime (p : Nat) : Prop :=
  1 < p ∧ ∀ x y : Nat, (x * y) % p = 0 → x % p = 0 ∨ y % p = 0

noncomputable def Coprime (x y : Nat) : Prop :=
  ∀ p : Nat, Prime p → x%p = 0 → y%p ≠ 0

abbrev Factors := List (Nat × Nat)

noncomputable def number : Factors → Nat
  | [] => 1
  | (p,k)::tail => p^k * number tail

noncomputable def value (F : Nat → Factor) : Factors → Int
  | [] => 1
  | (p,k)::tail => pp (F p) k * value F tail

noncomputable def Valid : Factors → Prop
  | [] => True
  | (p,k)::tail => Prime p ∧ 0 < k ∧ number tail % p ≠ 0 ∧ Valid tail

noncomputable def Series (F : Nat → Factor) (a : Nat → Int) : Prop :=
  a 0 = 0 ∧ a 1 = 1 ∧ ∀ p : Nat, Prime p → AtPrime p (F p) a

theorem factorProduct (F : Nat → Factor) (a : Nat → Int)
    (h : Series F a) (l : Factors) (ok : Valid l) : a (number l) = value F l := by
  induction l with
  | nil => exact h.2.1
  | cons z zs ih =>
    obtain ⟨p,k⟩ := z
    change Prime p ∧ 0 < k ∧ number zs % p ≠ 0 ∧ Valid zs at ok
    change a (p^k * number zs) = pp (F p) k * value F zs
    rw [powersOfRec (positive ok.1.1) (h.2.2 p ok.1) _ ok.2.2.1, ih ok.2.2.2]

theorem numberAppend (x y : Factors) : number (x ++ y) = number x * number y := by
  induction x with
  | nil => exact (Nat.one_mul _).symm
  | cons z zs ih =>
    obtain ⟨p,k⟩ := z
    change p^k * number (zs ++ y) = p^k * number zs * number y
    rw [ih, Core.Word.mulA]

theorem valueAppend (F : Nat → Factor) (x y : Factors) :
    value F (x ++ y) = value F x * value F y := by
  induction x with
  | nil => exact (Int.one_mul _).symm
  | cons z zs ih =>
    obtain ⟨p,k⟩ := z
    change pp (F p) k * value F (zs ++ y) = pp (F p) k * value F zs * value F y
    rw [ih, itimes]

theorem retainMultiple {p x : Nat} (hp : 0 < p) (e : x%p=0) (k : Nat) :
    (k*x)%p=0 := by
  have v := factorOut hp e
  have e' : k*x = p*(k*(x/p)) := by
    rw [← Core.Word.mulA, Nat.mul_comm p k, Core.Word.mulA, v]
  exact (congrArg (· % p) e').trans (divide p _ hp).2

theorem validAppend (x y : Factors) (hx : Valid x) (hy : Valid y)
    (h : Coprime (number x) (number y)) : Valid (x ++ y) := by
  induction x with
  | nil => exact hy
  | cons z zs ih =>
    obtain ⟨p,k⟩ := z
    change Prime p ∧ 0 < k ∧ number zs % p ≠ 0 ∧ Valid zs at hx
    have hq := positive hx.1.1
    change Coprime (p^k * number zs) (number y) at h
    have smallPart : Coprime (number zs) (number y) :=
      fun q hq' e => h q hq' (retainMultiple (positive hq'.1) e _)
    have whole : (p^k * number zs) % p = 0 := by
      cases k with
      | zero => exact False.elim (Nat.lt_irrefl 0 hx.2.1)
      | succ k => rw [powerUp]; exact (divide p _ hq).2
    refine ⟨hx.1,hx.2.1,?_, ih hx.2.2.2 smallPart⟩
    change number (zs ++ y) % p ≠ 0
    rw [numberAppend]
    exact fun e => (hx.1.2 _ _ e).elim hx.2.2.1 (h p hx.1 whole)

theorem productMul (F : Nat → Factor) (a : Nat → Int) (h : Series F a)
    (x y : Factors) (hx : Valid x) (hy : Valid y) (c : Coprime (number x) (number y)) :
    a (number x * number y) = a (number x) * a (number y) := by
  rw [← numberAppend, factorProduct F a h _ (validAppend x y hx hy c),
      valueAppend, factorProduct F a h x hx, factorProduct F a h y hy]

theorem transfer (F G : Nat → Factor) (a b : Nat → Int) (ha : Series F a) (hb : Series G b)
    (localEq : ∀ p, Prime p → poly (F p) = poly (G p)) (l : Factors) (v : Valid l) :
    a (number l) = b (number l) := by
  rw [factorProduct F a ha l v, factorProduct G b hb l v]
  induction l with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨p,k⟩ := z
    change Prime p ∧ 0 < k ∧ number zs % p ≠ 0 ∧ Valid zs at v
    have inv : Inverse (F p) (pp (G p)) := by
      intro n
      rw [localEq p v.1]
      exact ((inverseIff _ _).mpr (ppRec (G p))) n
    change pp (F p) k * value F zs = pp (G p) k * value G zs
    rw [((ppUnique _ _).mp inv k), ih v.2.2.2]

end LocalSeries

namespace LocalSeries

structure Model where
  a₁ : Int
  a₂ : Int
  a₃ : Int
  a₄ : Int
  a₆ : Int

noncomputable def b₂ (e : Model) : Int := e.a₁*e.a₁ + 4*e.a₂

noncomputable def b₄ (e : Model) : Int := 2*e.a₄ + e.a₁*e.a₃

noncomputable def b₆ (e : Model) : Int := e.a₃*e.a₃ + 4*e.a₆

noncomputable def b₈ (e : Model) : Int :=
  b₂ e*e.a₆ - e.a₁*e.a₃*e.a₄ + e.a₂*e.a₃*e.a₃ - e.a₄*e.a₄

noncomputable def disc (e : Model) : Int :=
  -(b₂ e*b₂ e*b₈ e) - 8*b₄ e*b₄ e*b₄ e - 27*b₆ e*b₆ e + 9*b₂ e*b₄ e*b₆ e

noncomputable def c₄ (e : Model) : Int := b₂ e*b₂ e - 24*b₄ e

noncomputable def good (e : Model) (p : Nat) : Bool := !(decide ((disc e).natAbs % p = 0))

noncomputable def reduction (e : Model) (p : Nat) : Nat :=
  if good e p then 2 else if (c₄ e).natAbs % p = 0 then 0 else 1

noncomputable def zeroMod (p : Nat) (z : Int) : Bool := decide (z.natAbs % p = 0)

noncomputable def onCurve (e : Model) (p x y : Nat) : Bool :=
  let X := Int.ofNat x
  let Y := Int.ofNat y
  zeroMod p (Y*Y + e.a₁*X*Y + e.a₃*Y - (((X+e.a₂)*X+e.a₄)*X+e.a₆))

noncomputable def countIf (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => countIf f n + (if f n then 1 else 0)

noncomputable def countColumns (e : Model) (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => countColumns e p n + countIf (onCurve e p n) p

noncomputable def points (e : Model) (p : Nat) : Nat := countColumns e p p + 1

noncomputable def euler (e : Model) (p : Nat) : Factor := localFactor p (points e p) (good e p)

noncomputable def Hasse (p : Nat) (a : Int) : Prop := a.natAbs * a.natAbs ≤ 4*p

noncomputable def bounded (e : Model) (p : Nat) : Bool :=
  let a := (euler e p).trace.natAbs
  decide (a*a ≤ 4*p)

theorem goodPoly (e : Model) (p : Nat) (h : good e p = true) :
    poly (euler e p) = [1,-(euler e p).trace,Int.ofNat p] := by
  unfold euler localFactor
  rw [h]
  rfl

theorem badPoly (e : Model) (p : Nat) (h : good e p = false) :
    poly (euler e p) = [1,-(euler e p).trace,0] := by
  unfold euler localFactor
  rw [h]
  rfl

theorem eulerInverse (e : Model) (p : Nat) :
    Inverse (euler e p) (pp (euler e p)) :=
  (inverseIff _ _).mpr (ppRec _)

noncomputable def model37 : Model := ⟨0,0,1,-1,0⟩
noncomputable def model234446 : Model := ⟨1,-1,0,-79,289⟩
noncomputable def model11 : Model := ⟨0,-1,1,-10,-20⟩
noncomputable def congruent (d : Nat) : Model := ⟨0,0,0,-(Int.ofNat d*Int.ofNat d),0⟩

noncomputable def rowOK (e : Model) (p c t : Nat) (a d u : Int) : Bool :=
  let q := euler e p
  decide (points e p = c) && decide (reduction e p = t) && bounded e p &&
  decide (q.trace = a) && decide (q.det = d) && decide (pp q 2 = u)

theorem curveWitness :
    rowOK model37 3 7 2 (-3) 3 6 = true ∧
    rowOK model234446 5 10 2 (-4) 5 11 = true ∧
    rowOK model234446 2 4 1 (-1) 0 1 = true ∧
    rowOK model11 11 11 1 1 0 1 = true ∧
    rowOK (congruent 1) 2 3 0 0 0 0 = true := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem concreteProduct :
    value (euler model37) [(3,2),(2,1)] = -12 ∧
    value (euler model234446) [(2,1),(5,2)] = -11 := ⟨rfl,rfl⟩

end LocalSeries

namespace LocalSeries

noncomputable def entry (p a : Nat) : Nat :=
  if countIf (fun x => decide ((x*x)%p = a%p)) p = 0 then 1 else 0

noncomputable def digit (v i : Nat) : Nat := v / 2^i % 2

noncomputable def offDiag (p v u j : Nat) : List Nat → Nat
  | [] => 0
  | q::qs => entry p q * (u + digit v j) + offDiag p v u (j+1) qs

noncomputable def pairCheck (ps : List Nat) (v i p : Nat) : Bool :=
  let u := digit v i
  let w := digit v (i+ps.length)
  let t := entry p 2
  decide ((offDiag p v u 0 ps + entry p (p-2)*u + t*w)%2 = 0) &&
  decide ((offDiag p v w ps.length ps + t*(u+w))%2 = 0)

noncomputable def allRows (ps : List Nat) (v i : Nat) : List Nat → Bool
  | [] => true
  | p::qs => pairCheck ps v i p && allRows ps v (i+1) qs

noncomputable def kernelSize (ps : List Nat) : Nat :=
  countIf (fun v => allRows ps v 0 ps) (2^(ps.length+ps.length))

theorem monskyWitness :
    kernelSize [] = 1 ∧ kernelSize [3] = 1 ∧ kernelSize [5] = 2 ∧
    kernelSize [17] = 4 ∧ kernelSize [3,5] = 2 := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem powerStrict (n m : Nat) (h : n < m) : 2^n < 2^m := by
  have step (i : Nat) : 2^i < 2^(i+1) := by
    change 2^i < 2^i * 2
    rw [Nat.mul_comm]
    exact strictFactor (Nat.le_refl 2) (Core.Word.pow2_pos i)
  induction h with
  | refl => exact step n
  | step _ ih => exact Nat.lt_trans ih (step _)

theorem rankBudget (r t d : Nat) (h : 2^(r+t) ≤ 2^d) : r+t ≤ d :=
  Nat.le_of_not_gt (fun e => Nat.not_lt_of_ge h (powerStrict d (r+t) e))

theorem kernelBudget (ps : List Nat) (r t k : Nat) (size : kernelSize ps = 2^k)
    (bound : 2^(r+t) ≤ 4 * kernelSize ps) : r+t ≤ k+2 := by
  apply rankBudget
  rw [size,Nat.mul_comm 4] at bound
  change 2^(r+t) ≤ 2^k*2*2
  rw [Core.Word.mulA]
  exact bound

end LocalSeries

namespace LocalSeries

noncomputable def Common (x y : Nat) : Prop :=
  ∃ d a b i j : Nat, x = d*a ∧ y = d*b ∧ (x*i = y*j+d ∨ y*j = x*i+d)

theorem liftCommon (x y q r : Nat) (e : y*q+r = x) (h : Common y r) : Common x y := by
  obtain ⟨d,a,b,i,j,f,g,s⟩ := h
  have v : x*j = y*(q*j) + r*j := by rw [← e, Core.Word.rdistrib, Core.Word.mulA]
  refine ⟨d,a*q+b,a,j,q*j+i,?_,f,?_⟩
  · rw [← e, f, g, Nat.mul_add, Core.Word.mulA]
  · rw [v,Nat.mul_add,Nat.add_assoc,Nat.add_assoc]
    exact s.elim (fun h => Or.inr (congrArg (y*(q*j) + ·) h))
      (fun h => Or.inl (congrArg (y*(q*j) + ·) h))

theorem common (x y : Nat) : Common x y := by
  have f : ∀ b u v : Nat, v ≤ b → Common u v := by
    intro b
    induction b with
    | zero =>
      intro u v e
      have z := Nat.eq_zero_of_le_zero e
      subst v
      exact ⟨u,1,0,1,0,(Nat.mul_one u).symm,rfl,Or.inl
        ((Nat.mul_one u).trans (Nat.zero_add u).symm)⟩
    | succ k ih =>
      intro u v hv
      cases Nat.eq_zero_or_pos v with
      | inl z => rw [z]; exact ih u 0 (Nat.zero_le k)
      | inr h =>
        exact liftCommon u v (u/v) (u%v) (Core.Word.division _ _ h)
          (ih v _ (Nat.le_of_succ_le_succ (Nat.lt_of_lt_of_le (Core.Word.rem_lt _ _ h) hv)))
  exact f y x y (Nat.le_refl _)

theorem modDrop {p x y : Nat} (hp : 0 < p) (e : x%p=0) (f : (x+y)%p=0) : y%p=0 := by
  rw [← factorOut hp e, Core.Word.add_mul_mod _ _ _ hp] at f
  exact f

theorem unitCase {p x y i j : Nat} (hp : 0 < p) (h : (x*y)%p=0)
    (e : p*i = x*j+1 ∨ x*j = p*i+1) : y%p=0 := by
  have u : (p*i*y)%p=0 := by rw [Core.Word.mulA]; exact (divide p _ hp).2
  have v : (x*j*y)%p=0 := by
    rw [Nat.mul_comm x j, Core.Word.mulA]
    exact retainMultiple hp h _
  cases e with
  | inl s =>
    rw [s, Core.Word.rdistrib, Nat.one_mul] at u
    exact modDrop hp v u
  | inr s =>
    rw [s, Core.Word.rdistrib, Nat.one_mul] at v
    exact modDrop hp u v

noncomputable def pick (n : Nat) : Nat → Nat
  | 0 => n
  | k+1 =>
      let a := pick n k
      if 1 < k+1 ∧ n%(k+1)=0 ∧ k+1<a then k+1 else a

theorem pickSpec (n : Nat) (h : 1 < n) (k : Nat) :
    1 < pick n k ∧ n % pick n k = 0 ∧
    ∀ a : Nat, 1 < a → n%a=0 → a ≤ k → pick n k ≤ a := by
  induction k with
  | zero =>
    have e := (divide n 1 (positive h)).2
    rw [Nat.mul_one] at e
    exact ⟨h,e,fun a ha _ z => False.elim (Nat.not_lt_of_ge z (positive ha))⟩
  | succ k ih =>
    cases (inferInstance : Decidable (1 < k+1 ∧ n%(k+1)=0 ∧ k+1 < pick n k)) with
    | isTrue f =>
      have ex : pick n (k+1) = k+1 := branch f _ (pick n k)
      rw [ex]
      refine ⟨f.1,f.2.1,fun a ha e le => ?_⟩
      cases Nat.eq_or_lt_of_le le with
      | inl z => exact Nat.le_of_eq z.symm
      | inr u => exact Nat.le_of_lt (Nat.lt_of_lt_of_le f.2.2 (ih.2.2 a ha e (Nat.le_of_lt_succ u)))
    | isFalse f =>
      have ex : pick n (k+1) = pick n k := Core.Word.ite_f f _ _
      rw [ex]
      refine ⟨ih.1,ih.2.1,fun a ha e le => ?_⟩
      cases Nat.eq_or_lt_of_le le with
      | inl z =>
        subst a
        exact Nat.le_of_not_gt (fun b => f ⟨ha,e,b⟩)
      | inr u => exact ih.2.2 a ha e (Nat.le_of_lt_succ u)

theorem smallerDivisor {p n : Nat} (hn : 0 < n) (e : n%p=0) : p ≤ n :=
  Nat.le_of_not_gt (fun h => Nat.ne_of_gt hn ((Core.Word.modSmall h).symm.trans e))

theorem pickPrime (n : Nat) (h : 1 < n) :
    Prime (pick n n) ∧ n % pick n n = 0 := by
  have w := pickSpec n h n
  let p := pick n n
  have hp := positive w.1
  refine ⟨⟨w.1,?_⟩,w.2.1⟩
  intro x y he
  obtain ⟨d,a,b,i,j,ea,eb,f⟩ := common p x
  cases Nat.eq_zero_or_pos d with
  | inl z =>
    rw [z, Nat.zero_mul] at ea
    exact False.elim (Nat.ne_of_gt hp ea)
  | inr hd =>
    cases Nat.eq_or_lt_of_le hd with
    | inl z =>
      rw [← z] at f
      exact Or.inr (unitCase hp he f)
    | inr h1 =>
      have dp : p%d=0 := by rw [ea]; exact (divide _ _ hd).2
      have dn : n%d=0 := by
        have v := retainMultiple hd dp (n/p)
        rw [Nat.mul_comm, factorOut hp w.2.1] at v
        exact v
      have eq : p = d := Nat.le_antisymm (w.2.2 d h1 dn (smallerDivisor (positive h) dn))
        (smallerDivisor hp dp)
      change x%p=0 ∨ _
      exact Or.inl (by rw [eq, eb]; exact (divide _ _ hd).2)

end LocalSeries

namespace LocalSeries

noncomputable def peel (p : Nat) : Nat → Nat → Nat × Nat
  | 0,n => (0,n)
  | b+1,n =>
    if n%p=0 then
      let z := peel p b (n/p)
      (z.1+1,z.2)
    else (0,n)

theorem peelSpec {p : Nat} (hp : 1<p) (b n : Nat) (le : n ≤ b) (hn : 0<n) :
    n = p^(peel p b n).1 * (peel p b n).2 ∧ (peel p b n).2%p ≠ 0 ∧
    0 < (peel p b n).2 ∧ (peel p b n).2 ≤ n := by
  induction b generalizing n with
  | zero => exact False.elim (Nat.not_lt_of_ge le hn)
  | succ b ih =>
    cases Nat.decEq (n%p) 0 with
    | isFalse e =>
      have f : peel p (b+1) n = (0,n) := Core.Word.ite_f e _ _
      rw [f]
      exact ⟨(Nat.one_mul n).symm,e,hn,Nat.le_refl _⟩
    | isTrue e =>
      have ex := factorOut (positive hp) e
      have hq : 0 < n/p := Nat.pos_of_ne_zero (fun ez => by
        rw [ez,Nat.mul_zero] at ex
        exact Nat.ne_of_gt hn ex.symm)
      have hlt : n/p < n := Nat.lt_of_lt_of_eq (strictFactor hp hq) ex
      obtain ⟨g,h,w,u⟩ := ih (n/p) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt le)) hq
      have f : peel p (b+1) n = ((peel p b (n/p)).1+1,(peel p b (n/p)).2) :=
        branch e _ _
      rw [f]
      exact ⟨ex.symm.trans ((congrArg (p * ·) g).trans (powerUp p _ _).symm),h,w,
        Nat.le_of_lt (Nat.lt_of_le_of_lt u hlt)⟩

noncomputable def factorsUpTo : Nat → Nat → Factors
  | 0,_ => []
  | b+1,n =>
    if 1<n then
      let p := pick n n
      let z := peel p n n
      (p,z.1)::factorsUpTo b z.2
    else []

noncomputable def factors (n : Nat) : Factors := factorsUpTo n n

theorem decomposePositive (n : Nat) (hn : 0<n) :
    Valid (factors n) ∧ number (factors n) = n := by
  have aux : ∀ b x : Nat, x ≤ b → 0<x →
      Valid (factorsUpTo b x) ∧ number (factorsUpTo b x) = x := by
    intro b
    induction b with
    | zero => intro x le lt; exact False.elim (Nat.not_lt_of_ge le lt)
    | succ b ih =>
      intro x le lt
      cases Nat.eq_or_lt_of_le lt with
      | inl z =>
        have e : x = 1 := z.symm
        rw [e]
        exact ⟨True.intro,rfl⟩
      | inr h =>
        obtain ⟨pr,div⟩ := pickPrime x h
        let p := pick x x
        let z := peel p x x
        have u : x = p^z.1*z.2 ∧ z.2%p ≠ 0 ∧ 0 < z.2 ∧ z.2 ≤ x :=
          peelSpec pr.1 x x (Nat.le_refl _) lt
        have strict : z.2 < x := by
          cases Nat.lt_or_eq_of_le u.2.2.2 with
          | inl l => exact l
          | inr g => exact False.elim (u.2.1 (g.symm ▸ div : z.2%p=0))
        have kpos : 0 < z.1 := by
          apply Nat.pos_of_ne_zero
          intro h0
          have eq := u.1
          rw [h0] at eq
          have eq' : x = z.2 := eq.trans (Nat.one_mul z.2)
          exact Nat.ne_of_lt strict eq'.symm
        obtain ⟨v,e⟩ := ih z.2 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le strict le)) u.2.2.1
        have f : factorsUpTo (b+1) x = (p,z.1)::factorsUpTo b z.2 := branch h _ _
        rw [f]
        change (Prime p ∧ 0 < z.1 ∧ number (factorsUpTo b z.2)%p ≠ 0 ∧
          Valid (factorsUpTo b z.2)) ∧ p^z.1*number (factorsUpTo b z.2) = x
        rw [e]
        exact ⟨⟨pr,kpos,u.2.1,v⟩,u.1.symm⟩
  exact aux n n (Nat.le_refl _) hn

theorem allProducts (F : Nat → Factor) (a : Nat → Int) (h : Series F a)
    (n : Nat) (hn : 0<n) : a n = value F (factors n) := by
  obtain ⟨v,e⟩ := decomposePositive n hn
  exact (congrArg a e).symm.trans (factorProduct _ _ h _ v)

theorem allTransfer (F G : Nat → Factor) (a b : Nat → Int)
    (ha : Series F a) (hb : Series G b)
    (localEq : ∀ p, Prime p → poly (F p) = poly (G p)) (n : Nat) : a n = b n := by
  cases Nat.eq_zero_or_pos n with
  | inl e => rw [e,ha.1,hb.1]
  | inr hn =>
    obtain ⟨v,e⟩ := decomposePositive n hn
    exact (congrArg a e).symm.trans ((transfer _ _ _ _ ha hb localEq _ v).trans (congrArg b e))

theorem allMultiplicative (F : Nat → Factor) (a : Nat → Int) (h : Series F a)
    (x y : Nat) (c : Coprime x y) : a (x*y) = a x * a y := by
  cases Nat.eq_zero_or_pos x with
  | inl e => rw [e,Nat.zero_mul,h.1,iswap,mulNull]
  | inr hx =>
    cases Nat.eq_zero_or_pos y with
    | inl e => rw [e,Nat.mul_zero,h.1,mulNull]
    | inr hy =>
      obtain ⟨vx,ex⟩ := decomposePositive x hx
      obtain ⟨vy,ey⟩ := decomposePositive y hy
      rw [← ex, ← ey] at c ⊢
      exact productMul _ _ h _ _ vx vy c

noncomputable def ProductLaw (F : Nat → Factor) (a : Nat → Int) : Prop :=
  a 0 = 0 ∧ ∀ l : Factors, Valid l → a (number l) = value F l

theorem seriesIffProducts (F : Nat → Factor) (a : Nat → Int) :
    Series F a ↔ ProductLaw F a := by
  constructor
  · intro h
    exact ⟨h.1,factorProduct _ _ h⟩
  · intro h
    refine ⟨h.1,h.2 [] True.intro,?_⟩
    intro p hp
    apply (recurrenceIff hp.1 _ _ h.1).mpr
    intro m hm k
    have pos : 0 < m := Nat.pos_of_ne_zero (fun e => hm (by rw [e]; rfl))
    obtain ⟨v,e⟩ := decomposePositive m pos
    cases k with
    | zero => change a (1*m) = 1*a m; rw [Nat.one_mul,Int.one_mul]
    | succ k =>
      have u : Valid ((p,k+1)::factors m) :=
        ⟨hp,Nat.zero_lt_succ _,fun g => hm (by rw [← e]; exact g),v⟩
      have f : a (p^(k+1)*number (factors m)) = pp (F p) (k+1) * value F (factors m) := h.2 _ u
      rw [← h.2 _ v,e] at f
      exact f

end LocalSeries

namespace LocalSeries

noncomputable def model389 : Model := ⟨0,1,1,-2,0⟩
noncomputable def model5077 : Model := ⟨0,0,1,-7,6⟩

theorem factor37 (a : Nat → Int) (s : Series (euler model37) a) :
    a 9 = 6 ∧ a 18 = -12 := by
  constructor
  · rw [allProducts _ _ s 9 (Nat.zero_lt_succ _)]
    rfl
  · rw [allProducts _ _ s 18 (Nat.zero_lt_succ _)]
    rfl

theorem factor234446 (a : Nat → Int) (s : Series (euler model234446) a) :
    a 2 = -1 ∧ a 25 = 11 ∧ a 50 = -11 := by
  refine ⟨?_,?_,?_⟩
  · rw [allProducts _ _ s 2 (Nat.zero_lt_succ _)]
    rfl
  · rw [allProducts _ _ s 25 (Nat.zero_lt_succ _)]
    rfl
  · rw [allProducts _ _ s 50 (Nat.zero_lt_succ _)]
    rfl

end LocalSeries

namespace LocalSeries

theorem primeEqual {p q : Nat} (h : Prime p) (g : Prime q) (e : q%p=0) :
    p=q := by
  have hp := positive h.1
  have hq := positive g.1
  have v := factorOut hp e
  have u : 0 < q/p := Nat.pos_of_ne_zero (fun ez => by
    rw [ez,Nat.mul_zero] at v
    exact Nat.ne_of_gt hq v.symm)
  have f : p*(q/p)%q=0 := by
    rw [v]
    have w := (divide q 1 hq).2
    rw [Nat.mul_one] at w
    exact w
  cases g.2 _ _ f with
  | inl t => exact Nat.le_antisymm (smallerDivisor hq e) (smallerDivisor hp t)
  | inr t => exact False.elim (Nat.not_lt_of_ge (smallerDivisor u t)
      (Nat.lt_of_lt_of_eq (strictFactor h.1 u) v))

theorem primePower {p q : Nat} (h : Prime p) (g : Prime q) (k : Nat)
    (e : q^k%p=0) : p=q := by
  induction k with
  | zero =>
    change 1%p=0 at e
    rw [Core.Word.modSmall h.1] at e
    contradiction
  | succ k ih =>
    exact (h.2 (q^k) q e).elim ih (primeEqual h g)

theorem powerDivides {p j : Nat} (hp : 0<p) (hj : 0<j) (m : Nat) :
    (p^j*m)%p=0 := by
  cases j with
  | zero => exact False.elim (Nat.lt_irrefl _ hj)
  | succ i => rw [powerUp]; exact (divide p _ hp).2

theorem naturalSwap (x y z : Nat) : x*(y*z)=y*(x*z) := by
  rw [← Core.Word.mulA,Nat.mul_comm x y, Core.Word.mulA]

theorem integerSwap (x y z : Int) : x*(y*z)=y*(x*z) := by
  rw [← itimes,iswap x y,itimes]

theorem extractPower (F : Nat → Factor) {p : Nat} (hp : Prime p)
    (l : Factors) (ok : Valid l) (d : number l%p=0) :
    ∃ j r, Valid r ∧ number r%p ≠ 0 ∧ number l = p^j * number r ∧
      value F l = pp (F p) j * value F r := by
  induction l with
  | nil =>
    change 1%p=0 at d
    rw [Core.Word.modSmall hp.1] at d
    contradiction
  | cons z zs ih =>
    obtain ⟨q,k⟩ := z
    change Prime q ∧ 0 < k ∧ number zs % q ≠ 0 ∧ Valid zs at ok
    change (q^k * number zs)%p=0 at d
    cases Nat.decEq (q^k%p) 0 with
    | isTrue t =>
      have e := primePower hp ok.1 _ t
      subst q
      exact ⟨k,zs,ok.2.2.2,ok.2.2.1,rfl,rfl⟩
    | isFalse e =>
      have b : number zs%p=0 := (hp.2 _ _ d).elim (fun t => False.elim (e t)) id
      obtain ⟨j,r,w,u,g,f⟩ := ih ok.2.2.2 b
      have nd : number r % q ≠ 0 := by
        intro h
        have v := retainMultiple (positive ok.1.1) h (p^j)
        rw [← g] at v
        exact ok.2.2.1 v
      refine ⟨j,(q,k)::r,⟨ok.1,ok.2.1,nd,w⟩,?_,?_,?_⟩
      · intro t
        exact (hp.2 (q^k) (number r) t).elim e u
      · change q^k * number zs = p^j * (q^k * number r)
        rw [g, naturalSwap]
      · change pp (F q) k * value F zs = pp (F p) j * (pp (F q) k * value F r)
        rw [f,integerSwap]

theorem uniquePower {p a b : Nat} (hp : 0<p) (ha : a%p ≠ 0) (hb : b%p ≠ 0)
    (k j : Nat) (e : p^k*a=p^j*b) : k=j ∧ a=b := by
  induction k generalizing j with
  | zero =>
    change 1*a = p^j*b at e
    rw [Nat.one_mul] at e
    cases j with
    | zero => exact ⟨rfl,e.trans (Nat.one_mul b)⟩
    | succ j => exact False.elim (ha (by rw [e]; exact powerDivides hp (Nat.zero_lt_succ _) b))
  | succ k ih =>
    cases j with
    | zero =>
      change p^(k+1)*a=1*b at e
      rw [Nat.one_mul] at e
      exact False.elim (hb (by rw [← e]; exact powerDivides hp (Nat.zero_lt_succ _) a))
    | succ j =>
      rw [powerUp, powerUp] at e
      have g := congrArg (· / p) e
      rw [(divide p _ hp).1,(divide p _ hp).1] at g
      have v := ih j g
      exact ⟨congrArg Nat.succ v.1,v.2⟩

theorem valueIndependent (F : Nat → Factor) (l r : Factors)
    (h : Valid l) (g : Valid r) (e : number l = number r) : value F l = value F r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons z zs =>
      obtain ⟨p,k⟩ := z
      change Prime p ∧ 0 < k ∧ number zs % p ≠ 0 ∧ Valid zs at g
      change 1=p^k * number zs at e
      have d := powerDivides (positive g.1.1) g.2.1 (number zs)
      rw [← e,Core.Word.modSmall g.1.1] at d
      contradiction
  | cons z zs ih =>
    obtain ⟨p,k⟩ := z
    change Prime p ∧ 0 < k ∧ number zs % p ≠ 0 ∧ Valid zs at h
    change p^k * number zs = number r at e
    have d := powerDivides (positive h.1.1) h.2.1 (number zs)
    rw [e] at d
    obtain ⟨j,u,v,w,f,b⟩ := extractPower F h.1 r g d
    have s := uniquePower (positive h.1.1) h.2.2.1 w k j (e.trans f)
    change pp (F p) k * value F zs = value F r
    rw [b, s.1, ih u h.2.2.2 v s.2]

end LocalSeries

namespace LocalSeries

theorem positivePower (p : Nat) (hp : 0 < p) (j : Nat) : 0 < p^j := by
  induction j with
  | zero => exact Nat.zero_lt_succ _
  | succ j ih => exact Nat.mul_pos ih hp

theorem positiveValue (l : Factors) (ok : Valid l) : 0 < number l := by
  induction l with
  | nil => exact Nat.zero_lt_succ _
  | cons z zs ih =>
    obtain ⟨p,j⟩ := z
    change Prime p ∧ 0 < j ∧ number zs % p ≠ 0 ∧ Valid zs at ok
    exact Nat.mul_pos (positivePower p (positive ok.1.1) j) (ih ok.2.2.2)

noncomputable def coefficient (F : Nat → Factor) (n : Nat) : Int :=
  if n=0 then 0 else value F (factors n)

theorem coefficientSeries (F : Nat → Factor) : Series F (coefficient F) := by
  apply (seriesIffProducts _ _).mpr
  refine ⟨rfl,?_⟩
  intro l ok
  have pos := positiveValue l ok
  obtain ⟨v,e⟩ := decomposePositive _ pos
  unfold coefficient
  rw [Core.Word.ite_f (Nat.ne_of_gt pos)]
  exact valueIndependent F _ l v ok e

theorem eulerUnique (F : Nat → Factor) :
    ∃ a : Nat → Int, Series F a ∧ ∀ b : Nat → Int, Series F b → ∀ n : Nat, b n = a n :=
  ⟨coefficient F,coefficientSeries F,
    fun b hb => allTransfer F F b _ hb (coefficientSeries F) (fun _ _ => rfl)⟩

theorem eulerMultiplicative (F : Nat → Factor) (x y : Nat) (c : Coprime x y) :
    coefficient F (x*y) = coefficient F x * coefficient F y :=
  allMultiplicative F _ (coefficientSeries F) x y c

theorem globalRecurrence (F : Nat → Factor) (p : Nat) (hp : Prime p) (n : Nat) :
    coefficient F (p*n) = (F p).trace * coefficient F n -
      (if n%p=0 then (F p).det * coefficient F (n/p) else 0) :=
  (coefficientSeries F).2.2 p hp n

theorem sixModels :
    coefficient (euler (congruent 1)) 2 = 0 ∧
    coefficient (euler model11) 11 = 1 ∧
    coefficient (euler model37) 9 = 6 ∧
    coefficient (euler model37) 18 = -12 ∧
    coefficient (euler model389) 25 = 4 ∧
    coefficient (euler model5077) 25 = 11 ∧
    coefficient (euler model234446) 2 = -1 ∧
    coefficient (euler model234446) 25 = 11 ∧
    coefficient (euler model234446) 50 = -11 := by
  have x := factor37 _ (coefficientSeries _)
  exact ⟨rfl,rfl,x.1,x.2,rfl,rfl,factor234446 _ (coefficientSeries _)⟩

end LocalSeries

namespace LocalSeries

noncomputable def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumBelow f n + f n

theorem sumBelowEq (f g : Nat → Nat) (n : Nat)
    (eq : ∀ i, i < n → f i = g i) : sumBelow f n = sumBelow g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumBelow, sumBelow, ih (fun i hi => eq i (Nat.lt_succ_of_lt hi)),
      eq n (Nat.lt_succ_self n)]

theorem sumBelowDrop (f g : Nat → Nat) (n a : Nat) (ha : a < n)
    (here : f a = g a + 1) (elsewhere : ∀ i, i ≠ a → f i = g i) :
    sumBelow f n = sumBelow g n + 1 := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero a ha)
  | succ n ih =>
    rw [sumBelow, sumBelow]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with
    | inl h =>
      rw [ih h, elsewhere n (Nat.ne_of_gt h)]
      exact Nat.succ_add _ _
    | inr h =>
      subst a
      rw [sumBelowEq f g n (fun i hi => elsewhere i (Nat.ne_of_lt hi)), here]
      rfl

theorem boolSum (p : Nat → Bool) (n : Nat) :
    countIf p n = sumBelow (fun i => if p i then 1 else 0) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [countIf, sumBelow, ih]

noncomputable def dropCell (p : Nat → Nat → Bool) (a b i : Nat) : Nat → Bool :=
  if i = a then fun j => if j = b then false else p i j else p i

theorem cellCost (p : Nat → Nat → Bool) (m n a b : Nat)
    (ha : a < m) (hb : b < n) (hp : p a b = true) :
    sumBelow (fun i => countIf (p i) n) m =
    sumBelow (fun i => countIf (dropCell p a b i) n) m + 1 := by
  apply sumBelowDrop _ _ m a ha
  · rw [boolSum, boolSum]
    apply sumBelowDrop _ _ n b hb
    · rw [hp, dropCell, ite_eq_left (Eq.refl a), ite_eq_left (Eq.refl b)]
      rfl
    · intro j h
      rw [dropCell, ite_eq_left rfl, ite_eq_right h]
  · intro i h
    rw [dropCell, ite_eq_right h]

theorem injectCells (m n z : Nat) (p : Nat → Nat → Bool) (f : Nat → Nat × Nat)
    (ok : ∀ i, i < z → (f i).1 < m ∧ (f i).2 < n ∧ p (f i).1 (f i).2 = true)
    (inj : ∀ i, i < z → ∀ j, j < z → f i = f j → i = j) :
    z ≤ sumBelow (fun i => countIf (p i) n) m := by
  induction z generalizing p with
  | zero => exact Nat.zero_le _
  | succ z ih =>
    obtain ⟨ha,hb,hp⟩ := ok z (Nat.lt_succ_self z)
    rw [cellCost p m n _ _ ha hb hp]
    apply Nat.succ_le_succ
    apply ih
    · intro i hi
      obtain ⟨hx,hy,hv⟩ := ok i (Nat.lt_succ_of_lt hi)
      refine ⟨hx,hy,?_⟩
      unfold dropCell
      by_cases h : (f i).1 = (f z).1
      · have d : (f i).2 ≠ (f z).2 := fun e =>
          Nat.ne_of_lt hi (inj i (Nat.lt_succ_of_lt hi) z (Nat.lt_succ_self z) (Prod.ext h e))
        rw [ite_eq_left h, ite_eq_right d]
        exact hv
      · rw [ite_eq_right h]
        exact hv
    · exact fun i hi j hj => inj i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj)

theorem sumFour (c : Nat) : sumBelow (fun _ => c) 4 = 4 * c := by
  rw [Nat.mul_comm]
  rfl

theorem injectBudget (ps : List Nat) (r t k : Nat) (size : kernelSize ps = 2^k)
    (f : Nat → Nat × Nat)
    (ok : ∀ i, i < 2^(r+t) → (f i).1 < 4 ∧ (f i).2 < 2^(ps.length+ps.length) ∧
      allRows ps (f i).2 0 ps = true)
    (inj : ∀ i, i < 2^(r+t) → ∀ j, j < 2^(r+t) → f i = f j → i = j) :
    r+t ≤ k+2 := by
  apply kernelBudget ps r t k size
  rw [← sumFour]
  exact injectCells 4 _ _ (fun _ v => allRows ps v 0 ps) f ok inj

end LocalSeries

namespace LocalSeries

theorem positiveSummand (g : Nat → Nat) (m : Nat) (h : 0 < sumBelow g m) :
    ∃ a, a < m ∧ 0 < g a := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ m ih =>
    rw [sumBelow] at h
    cases Nat.eq_zero_or_pos (g m) with
    | inl he =>
      rw [he] at h
      obtain ⟨a,ha,pa⟩ := ih h
      exact ⟨a,Nat.lt_succ_of_lt ha,pa⟩
    | inr hp => exact ⟨m,Nat.lt_succ_self m,hp⟩

theorem positiveCell (p : Nat → Bool) (n : Nat) (h : 0 < countIf p n) :
    ∃ b, b < n ∧ p b = true := by
  rw [boolSum] at h
  obtain ⟨b,hb,hp⟩ := positiveSummand _ _ h
  refine ⟨b,hb,?_⟩
  cases e : p b with
  | false =>
    rw [e] at hp
    exact False.elim (Nat.not_lt_zero _ hp)
  | true => rfl

theorem restoreCell (p : Nat → Nat → Bool) (a b : Nat) (x : Nat × Nat)
    (h : dropCell p a b x.1 x.2 = true) :
    p x.1 x.2 = true ∧ x ≠ (a,b) := by
  have ne : x ≠ (a,b) := by
    intro eq
    subst x
    unfold dropCell at h
    rw [ite_eq_left (Eq.refl a), ite_eq_left (Eq.refl b)] at h
    cases h
  refine ⟨?_,ne⟩
  unfold dropCell at h
  by_cases ha : x.1 = a
  · have hb : x.2 ≠ b := fun he => ne (Prod.ext ha he)
    rw [ite_eq_left ha, ite_eq_right hb] at h
    exact h
  · rw [ite_eq_right ha] at h
    exact h

noncomputable def addPair (a b : Nat) (f : Nat → Nat × Nat) : Nat → Nat × Nat
  | 0 => (a,b)
  | i+1 => f i

theorem occupyCells (m n z : Nat) (p : Nat → Nat → Bool)
    (h : z ≤ sumBelow (fun i => countIf (p i) n) m) :
    ∃ f : Nat → Nat × Nat,
    (∀ i, i < z → (f i).1 < m ∧ (f i).2 < n ∧ p (f i).1 (f i).2 = true) ∧
    (∀ i, i < z → ∀ j, j < z → f i = f j → i = j) := by
  induction z generalizing p with
  | zero =>
    exact ⟨fun _ => (0,0), fun i hi => False.elim (Nat.not_lt_zero i hi),
      fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ z ih =>
    obtain ⟨a,ha,pa⟩ := positiveSummand _ _ (Nat.lt_of_lt_of_le (Nat.succ_pos z) h)
    obtain ⟨b,hb,pb⟩ := positiveCell _ _ pa
    rw [cellCost p m n a b ha hb pb] at h
    obtain ⟨f,ok,inj⟩ := ih _ (Nat.le_of_succ_le_succ h)
    have rest := fun i hi => restoreCell p a b (f i) (ok i hi).2.2
    refine ⟨addPair a b f,?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact ⟨ha,hb,pb⟩
      | succ i =>
        have hi' := Nat.lt_of_succ_lt_succ hi
        exact ⟨(ok i hi').1, (ok i hi').2.1, (rest i hi').1⟩
    · intro i hi j hj eq
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j => exact False.elim ((rest j (Nat.lt_of_succ_lt_succ hj)).2 eq.symm)
      | succ i =>
        cases j with
        | zero => exact False.elim ((rest i (Nat.lt_of_succ_lt_succ hi)).2 eq)
        | succ j =>
          exact congrArg Nat.succ (inj i (Nat.lt_of_succ_lt_succ hi) j
            (Nat.lt_of_succ_lt_succ hj) eq)

theorem injectBudgetIff (ps : List Nat) (r t k : Nat) (size : kernelSize ps = 2^k) :
    (∃ f : Nat → Nat × Nat,
      (∀ i, i < 2^(r+t) → (f i).1 < 4 ∧ (f i).2 < 2^(ps.length+ps.length) ∧
        allRows ps (f i).2 0 ps = true) ∧
      (∀ i, i < 2^(r+t) → ∀ j, j < 2^(r+t) → f i = f j → i = j)) ↔ r+t ≤ k+2 := by
  constructor
  · intro h
    obtain ⟨f,ok,inj⟩ := h
    exact injectBudget ps r t k size f ok inj
  · intro h
    apply occupyCells 4 _ _ (fun _ v => allRows ps v 0 ps)
    rw [sumFour]
    change 2^(r+t) ≤ 4 * kernelSize ps
    rw [size,Nat.mul_comm 4]
    have le : 2^(r+t) ≤ 2^(k+2) := by
      cases Nat.lt_or_eq_of_le h with
      | inl l => exact Nat.le_of_lt (powerStrict _ _ l)
      | inr e => rw [e]; exact Nat.le_refl _
    change 2^(r+t) ≤ 2^k*2*2 at le
    rw [Core.Word.mulA] at le
    exact le

end LocalSeries

namespace LocalSeries

noncomputable def testBefore (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => testBefore p n && p n

theorem testedBefore (p : Nat → Bool) (n : Nat) (h : testBefore p n = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    rw [testBefore] at h
    have both : ∀ a b : Bool, (a && b) = true → a = true ∧ b = true := by
      intro a b
      cases a <;> cases b <;> exact of_decide_eq_true rfl
    obtain ⟨hl,hr⟩ := both _ _ h
    intro i hi
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl l => exact ih hl i l
    | inr e => exact e.symm ▸ hr

noncomputable def slotPair (i : Nat) : Nat × Nat :=
  if i < 4 then (i,0) else (i-4,6)

noncomputable def readPair (w : Nat × Nat) : Nat :=
  if w.2 = 0 then w.1 else w.1+4

theorem slotPairValid (i : Nat) (h : i < 8) :
    (slotPair i).1 < 4 ∧ (slotPair i).2 < 16 ∧
    allRows [3,5] (slotPair i).2 0 [3,5] = true ∧ readPair (slotPair i) = i := by
  exact of_decide_eq_true (testedBefore (fun j => decide ((slotPair j).1 < 4 ∧
    (slotPair j).2 < 16 ∧ allRows [3,5] (slotPair j).2 0 [3,5] = true ∧
    readPair (slotPair j) = j)) 8 (by decide) i h)

theorem slotPairBack (a v : Nat) (ha : a < 4) (hv : v < 16)
    (ok : allRows [3,5] v 0 [3,5] = true) :
    readPair (a,v) < 8 ∧ slotPair (readPair (a,v)) = (a,v) := by
  have c : v = 0 ∨ v = 6 := by
    exact (of_decide_eq_true (testedBefore (fun j => decide
      (allRows [3,5] j 0 [3,5] = true → j = 0 ∨ j = 6)) 16 (by decide) v hv)) ok
  cases c with
  | inl h =>
    subst v
    exact of_decide_eq_true (testedBefore (fun i => decide
      (readPair (i,0) < 8 ∧ slotPair (readPair (i,0)) = (i,0))) 4 (by decide) a ha)
  | inr h =>
    subst v
    exact of_decide_eq_true (testedBefore (fun i => decide
      (readPair (i,6) < 8 ∧ slotPair (readPair (i,6)) = (i,6))) 4 (by decide) a ha)

theorem slotBoundIff (r t : Nat) :
    (∃ f : Nat → Nat × Nat,
      (∀ i, i < 2^(r+t) → (f i).1 < 4 ∧ (f i).2 < 16 ∧
        allRows [3,5] (f i).2 0 [3,5] = true) ∧
      (∀ i, i < 2^(r+t) → ∀ j, j < 2^(r+t) → f i = f j → i = j)) ↔ r+t ≤ 3 := by
  constructor
  · intro h
    obtain ⟨f,ok,inj⟩ := h
    exact injectBudget [3,5] r t 1 monskyWitness.2.2.2.2 f ok inj
  · intro h
    have le : 2^(r+t) ≤ 8 := by
      cases Nat.lt_or_eq_of_le h with
      | inl l => exact Nat.le_of_lt (powerStrict _ _ l)
      | inr e => rw [e]; exact Nat.le_refl _
    refine ⟨slotPair, ?_, ?_⟩
    · intro i hi
      obtain ⟨a,b,c,_⟩ := slotPairValid i (Nat.lt_of_lt_of_le hi le)
      exact ⟨a,b,c⟩
    · intro i hi j hj h
      exact ((slotPairValid i (Nat.lt_of_lt_of_le hi le)).2.2.2).symm.trans
        ((congrArg readPair h).trans (slotPairValid j (Nat.lt_of_lt_of_le hj le)).2.2.2)

end LocalSeries

namespace LocalSeries

noncomputable def bitSum : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, x, y => 2 * bitSum n (x/2) (y/2) + (x%2 + y%2)%2

theorem bitLow (x : Nat) : x%2 < 2 := Core.Word.rem_lt x 2 (by decide)

theorem oneBit {x : Nat} (h : x < 2) : x = 0 ∨ x = 1 := by
  cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
  | inl l => exact Or.inl (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ l))
  | inr e => exact Or.inr e

theorem bitParts (x i : Nat) (hi : i < 2) :
    (2*x+i)/2 = x ∧ (2*x+i)%2 = i :=
  Core.Word.components _ _ _ _ (by decide) hi rfl

theorem bitHalf {x n : Nat} (h : x < 2^(n+1)) : x/2 < 2^n := by
  apply Nat.lt_of_not_ge
  intro l
  have le : 2^(n+1) ≤ 2*(x/2) := by
    change 2^n*2 ≤ 2*(x/2)
    rw [Nat.mul_comm _ 2]
    exact Nat.mul_le_mul_left 2 l
  have t := Nat.le_trans le (Nat.le_add_right (2*(x/2)) (x%2))
  rw [Core.Word.division _ _ (by decide)] at t
  exact Nat.not_le_of_lt h t

theorem bitJoin {x n i : Nat} (h : x < 2^n) (hi : i < 2) :
    2*x+i < 2^(n+1) := by
  change 2*x+i < 2^n*2
  rw [Nat.mul_comm _ 2]
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left 2 h)
  rw [Nat.mul_succ]
  exact Nat.add_lt_add_left hi _

theorem bitSumBound (n x y : Nat) : bitSum n x y < 2^n := by
  induction n generalizing x y with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    rw [bitSum]
    exact bitJoin (ih _ _) (bitLow _)

theorem lowCancel (x y : Nat) : (x%2 + (x%2 + y%2)%2)%2 = y%2 := by
  cases oneBit (bitLow x) with
  | inl hx =>
    cases oneBit (bitLow y) with
    | inl hy => rw [hx,hy]
    | inr hy => rw [hx,hy]
  | inr hx =>
    cases oneBit (bitLow y) with
    | inl hy => rw [hx,hy]
    | inr hy => rw [hx,hy]

theorem bitSumTwice (n x y : Nat) (hy : y < 2^n) :
    bitSum n x (bitSum n x y) = y := by
  induction n generalizing x y with
  | zero => exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hy)).symm
  | succ n ih =>
    rw [bitSum,bitSum]
    obtain ⟨hl,hr⟩ := bitParts (bitSum n (x/2) (y/2)) _ (bitLow (x%2+y%2))
    rw [hl,hr,ih _ _ (bitHalf hy),lowCancel]
    exact Core.Word.division y 2 (by decide)

theorem sumPair (p : Nat → Bool) (m : Nat) :
    countIf p (2*m) =
    countIf (fun i => p (2*i)) m + countIf (fun i => p (2*i+1)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, countIf, countIf, ih, countIf, countIf]
    rw [Nat.add_right_comm _ _ (if p (2*m) then 1 else 0), Nat.add_assoc]

theorem sameCount (f g : Nat → Bool) (m : Nat) (h : ∀ i, i < m → f i = g i) :
    countIf f m = countIf g m := by
  rw [boolSum,boolSum]
  apply sumBelowEq
  intro i hi
  rw [h i hi]

theorem sumBit (n x y i : Nat) (hi : i < 2) :
    bitSum (n+1) x (2*y+i) = 2*bitSum n (x/2) y + (x%2+i)%2 := by
  obtain ⟨hd,hm⟩ := bitParts y i hi
  rw [bitSum,hd,hm]

theorem countTranslate (n x : Nat) (p : Nat → Bool) :
    countIf (fun i => p (bitSum n x i)) (2^n) = countIf p (2^n) := by
  induction n generalizing x p with
  | zero => rfl
  | succ n ih =>
    change countIf _ (2^n*2) = countIf _ (2^n*2)
    rw [Nat.mul_comm _ 2, sumPair, sumPair]
    have step : ∀ i, i < 2 →
        countIf (fun v => p (bitSum (n+1) x (2*v+i))) (2^n) =
        countIf (fun v => p (2*v+(x%2+i)%2)) (2^n) := by
      intro i hi
      apply Eq.trans _ (ih (x/2) (fun v => p (2*v+(x%2+i)%2)))
      apply sameCount
      intro v _
      rw [sumBit n x v i hi]
    have e0 := step 0 (by decide)
    have e1 := step 1 (by decide)
    change countIf (fun v => p (bitSum (n+1) x (2*v+0))) (2^n) +
      countIf (fun v => p (bitSum (n+1) x (2*v+1))) (2^n) = _
    rw [e0,e1]
    cases oneBit (bitLow x) with
    | inl hx => rw [hx]; rfl
    | inr hx => rw [hx]; exact Nat.add_comm _ _

end LocalSeries

namespace LocalSeries

noncomputable def sumClosed (n : Nat) (p : Nat → Bool) : Prop :=
  ∀ x, x < 2^n → ∀ y, y < 2^n → p x = true → p y = true → p (bitSum n x y) = true

theorem translateMember (n : Nat) (p : Nat → Bool) (closed : sumClosed n p)
    (x y : Nat) (hx : x < 2^n) (hy : y < 2^n) (px : p x = true) :
    p (bitSum n x y) = p y := by
  cases py : p y with
  | false =>
    cases h : p (bitSum n x y) with
    | false => rfl
    | true =>
      have t := closed x hx _ (bitSumBound n x y) px h
      rw [bitSumTwice n x y hy, py] at t
      cases t
  | true => exact closed x hx y hy px py

theorem sumTwoBits (n x y a b : Nat) (ha : a < 2) (hb : b < 2) :
    bitSum (n+1) (2*x+a) (2*y+b) = 2*bitSum n x y + (a+b)%2 := by
  obtain ⟨hl,hr⟩ := bitParts x a ha
  rw [sumBit n _ y b hb,hl,hr]

theorem evenClosed (n : Nat) (p : Nat → Bool) (closed : sumClosed (n+1) p) :
    sumClosed n (fun x => p (2*x)) := by
  intro x hx y hy px py
  have t := closed _ (bitJoin hx (Nat.zero_lt_succ 1)) _
    (bitJoin hy (Nat.zero_lt_succ 1)) px py
  rw [sumTwoBits n x y 0 0 (by decide) (by decide)] at t
  exact t

theorem oddMatches (n : Nat) (p : Nat → Bool) (closed : sumClosed (n+1) p)
    (positive : 0 < countIf (fun x => p (2*x+1)) (2^n)) :
    countIf (fun x => p (2*x+1)) (2^n) = countIf (fun x => p (2*x)) (2^n) := by
  obtain ⟨a,ha,pa⟩ := positiveCell _ _ positive
  apply Eq.trans _ (countTranslate n a (fun x => p (2*x)))
  apply sameCount
  intro i hi
  have t := translateMember _ _ closed _ _ (bitJoin ha (by decide : 1 < 2))
    (bitJoin hi (by decide : 1 < 2)) pa
  rw [sumTwoBits n a i 1 1 (by decide) (by decide)] at t
  exact t.symm

theorem powerCount (n : Nat) (p : Nat → Bool) (zero : p 0 = true)
    (closed : sumClosed n p) : ∃ k, k ≤ n ∧ countIf p (2^n) = 2^k := by
  induction n generalizing p with
  | zero =>
    refine ⟨0,Nat.le_refl _,?_⟩
    change countIf p (0+1) = 1
    rw [countIf,zero]
    rfl
  | succ n ih =>
    obtain ⟨k,hk,hc⟩ := ih (fun x => p (2*x)) zero (evenClosed n p closed)
    change ∃ j, j ≤ n+1 ∧ countIf p (2^n*2) = 2^j
    rw [Nat.mul_comm _ 2, sumPair]
    cases Nat.eq_zero_or_pos (countIf (fun x => p (2*x+1)) (2^n)) with
    | inl e =>
      refine ⟨k,Nat.le.step hk,?_⟩
      rw [e,hc]; rfl
    | inr e =>
      refine ⟨k+1,Nat.succ_le_succ hk,?_⟩
      rw [oddMatches n p closed e,hc]
      change 2^k + 2^k = 2^k*2
      rw [Nat.mul_succ,Nat.mul_one]

end LocalSeries

namespace LocalSeries

theorem digitNext (v i : Nat) : digit v (i+1) = digit (v/2) i := by
  let q := v/2
  let t := q / 2^i
  let b := v%2
  let a := q % 2^i
  have rem : a < 2^i := Core.Word.rem_lt q _ (Core.Word.pow2_pos i)
  have he : 2^(i+1)*t + (2*a+b) = v := by
    change 2^i*2*t + (2*a+b) = v
    rw [Nat.mul_comm (2^i) 2,Core.Word.mulA,← Nat.add_assoc,← Nat.mul_add]
    have eq : 2^i*t+a = q := Core.Word.division q _ (Core.Word.pow2_pos i)
    rw [eq]
    exact Core.Word.division v 2 (by decide)
  have h := (Core.Word.components v _ t _ (Core.Word.pow2_pos (i+1)) (bitJoin rem (bitLow v)) he).1
  unfold digit
  rw [h]

theorem digitFirst (v : Nat) : digit v 0 = v % 2 := by
  have e : v/1 = v := (Core.Word.components v 1 v 0 (by decide)
    (by decide) (Nat.one_mul v)).1
  exact congrArg (fun t => t%2) e

theorem digitZero (i : Nat) : digit 0 i = 0 := by
  have e := (Core.Word.components 0 _ 0 0 (Core.Word.pow2_pos i) (Core.Word.pow2_pos i) rfl).1
  unfold digit
  rw [e]

theorem digitSum (n x y : Nat) (hx : x < 2^n) (hy : y < 2^n) (i : Nat) :
    digit (bitSum n x y) i = (digit x i + digit y i)%2 := by
  induction n generalizing x y i with
  | zero =>
    have ex : x = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hx)
    have ey : y = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hy)
    rw [bitSum,ex,ey,digitZero]
  | succ n ih =>
    cases i with
    | zero =>
      rw [digitFirst,digitFirst,digitFirst,bitSum]
      exact (bitParts _ _ (bitLow _)).2
    | succ i =>
      rw [digitNext,digitNext x,digitNext y,bitSum,(bitParts _ _ (bitLow _)).1]
      exact ih _ _ (bitHalf hx) (bitHalf hy) i

theorem parityShift (x y : Nat) : (2*x+y)%2 = y%2 :=
  (Core.Word.components _ 2 (x+y/2) (y%2) (by decide) (bitLow y)
    (by rw [Nat.mul_add,Nat.add_assoc,Core.Word.division _ 2 (by decide)])).2

theorem parityAdd (x y : Nat) : (x+y)%2 = (x%2+y%2)%2 := by
  have e : x+y = 2*(x/2+y/2)+(x%2+y%2) := by
    rw [Nat.mul_add,Core.Algebra.add4_mid_a,Core.Word.division _ 2 (by decide),Core.Word.division _ 2 (by decide)]
  exact (congrArg (fun z => z%2) e).trans (parityShift _ _)

noncomputable def merged (x y z : Nat) : Prop := z%2 = (x+y)%2

theorem mergeAdd {x y z u v w : Nat} (a : merged x y z) (b : merged u v w) :
    merged (x+u) (y+v) (z+w) := by
  unfold merged at *
  rw [parityAdd z w,a,b,← parityAdd,Core.Algebra.add4_mid_a x y u v]

theorem mergeScale {x y z : Nat} (a : merged x y z) (c : Nat) :
    merged (c*x) (c*y) (c*z) := by
  induction c with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_mul,Nat.zero_mul]
    rfl
  | succ c ih =>
    rw [Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
    exact mergeAdd ih a

theorem mergeDigit {n x y : Nat} (hx : x < 2^n) (hy : y < 2^n) (i : Nat) :
    merged (digit x i) (digit y i) (digit (bitSum n x y) i) := by
  unfold merged
  rw [digitSum n x y hx hy,Core.Word.modSmall (bitLow _)]

theorem mergeZero {x y z : Nat} (a : merged x y z) (hx : x%2 = 0) (hy : y%2 = 0) :
    z%2 = 0 := by
  unfold merged at a
  rw [a,parityAdd x y,hx,hy]

theorem mergeOff {n x y a b c : Nat} (hx : x < 2^n) (hy : y < 2^n)
    (h : merged a b c) (p j : Nat) (qs : List Nat) :
    merged (offDiag p x a j qs) (offDiag p y b j qs)
      (offDiag p (bitSum n x y) c j qs) := by
  induction qs generalizing j with
  | nil => rfl
  | cons q qs ih =>
    exact mergeAdd (mergeScale (mergeAdd h (mergeDigit hx hy j)) (entry p q)) (ih (j+1))

end LocalSeries

namespace LocalSeries

theorem offZero (p j : Nat) (qs : List Nat) : offDiag p 0 0 j qs = 0 := by
  induction qs generalizing j with
  | nil => rfl
  | cons q qs ih =>
    rw [offDiag,digitZero,ih]
    rfl

theorem rowsZero (ps qs : List Nat) (i : Nat) : allRows ps 0 i qs = true := by
  induction qs generalizing i with
  | nil => rfl
  | cons p qs ih =>
    rw [allRows,ih]
    unfold pairCheck
    rw [digitZero,digitZero]
    dsimp only
    rw [offZero,offZero]
    rfl

theorem pairClosed (ps : List Nat) (i p n x y : Nat)
    (hx : x < 2^n) (hy : y < 2^n)
    (px : pairCheck ps x i p = true) (py : pairCheck ps y i p = true) :
    pairCheck ps (bitSum n x y) i p = true := by
  have a := mergeDigit hx hy i
  have b := mergeDigit hx hy (i+ps.length)
  have f := mergeAdd (mergeAdd (mergeOff hx hy a p 0 ps) (mergeScale a (entry p (p-2))))
    (mergeScale b (entry p 2))
  have g := mergeAdd (mergeOff hx hy b p ps.length ps) (mergeScale (mergeAdd a b) (entry p 2))
  unfold pairCheck at *
  obtain ⟨x₁,x₂⟩ := Core.RingNF.andb px
  obtain ⟨y₁,y₂⟩ := Core.RingNF.andb py
  have f' := mergeZero f (of_decide_eq_true x₁) (of_decide_eq_true y₁)
  have g' := mergeZero g (of_decide_eq_true x₂) (of_decide_eq_true y₂)
  dsimp only
  rw [decide_eq_true f',decide_eq_true g']
  rfl

theorem rowsClosed (ps qs : List Nat) (i n : Nat) :
    sumClosed n (fun v => allRows ps v i qs) := by
  induction qs generalizing i with
  | nil => exact fun _ _ _ _ _ _ => rfl
  | cons p qs ih =>
    intro x hx y hy px py
    change allRows ps x i (p::qs) = true at px
    change allRows ps y i (p::qs) = true at py
    change allRows ps (bitSum n x y) i (p::qs) = true
    rw [allRows] at px py
    obtain ⟨xa,xb⟩ := Core.RingNF.andb px
    obtain ⟨ya,yb⟩ := Core.RingNF.andb py
    have e := pairClosed ps i p n x y hx hy xa ya
    rw [allRows,e]
    exact ih (i+1) x hx y hy xb yb

theorem kernelPower (ps : List Nat) :
    ∃ k, k ≤ ps.length+ps.length ∧ kernelSize ps = 2^k :=
  powerCount _ _ (rowsZero ps ps 0) (rowsClosed ps ps 0 _)

theorem exactProfile (ps : List Nat) :
    ∃ k, k ≤ ps.length+ps.length ∧ kernelSize ps = 2^k ∧
      ∀ r t, (∃ f : Nat → Nat × Nat,
        (∀ i, i < 2^(r+t) → (f i).1 < 4 ∧ (f i).2 < 2^(ps.length+ps.length) ∧
          allRows ps (f i).2 0 ps = true) ∧
        (∀ i, i < 2^(r+t) → ∀ j, j < 2^(r+t) → f i = f j → i = j)) ↔ r+t ≤ k+2 := by
  obtain ⟨k,le,hk⟩ := kernelPower ps
  exact ⟨k,le,hk,fun r t => injectBudgetIff ps r t k hk⟩

end LocalSeries

namespace LocalSeries

def violates (p a : UInt64) : UInt64 := if 4*p < a*a then 1 else 0

end LocalSeries

namespace LocalSeries

def highFour (p : UInt64) : UInt64 :=
  if p < 4611686018427387904 then 0
  else if p < 9223372036854775808 then 1
  else if p < 13835058055282163712 then 2
  else 3

def highSquare (a : UInt64) : UInt64 :=
  if a < 4294967296 then 0
  else if a < 6074001000 then 1
  else if a < 7439101574 then 2
  else if a < 8589934592 then 3
  else 4

def fullCheck (p a : UInt64) : UInt64 :=
  if highSquare a < highFour p then 0
  else if highFour p < highSquare a then 1
  else violates p a

theorem upperWitness :
    fullCheck 18446744073709551615 8589934591 = 0 ∧
    fullCheck 18446744073709551615 8589934592 = 1 ∧
    fullCheck 4611686018427387904 4294967296 = 0 ∧
    fullCheck 4611686018427387903 4294967296 = 1 := ⟨rfl,rfl,rfl,rfl⟩

end LocalSeries

namespace LocalSeries

noncomputable def radix : Nat := 18446744073709551616

noncomputable def rangeOf (n k : Nat) : Prop :=
  radix*k ≤ n ∧ (k < 4 → n < radix*(k+1))

theorem squareOrder {x y : Nat} (h : x ≤ y) : x*x ≤ y*y :=
  Core.Word.le_trans_w (Nat.mul_le_mul_right x h) (Nat.mul_le_mul_left y h)

theorem upperSquare {x m k : Nat} (h : x < m+1) (stop : m*m < radix*k) :
    x*x < radix*k := Nat.lt_of_le_of_lt (squareOrder (Nat.le_of_lt_succ h)) stop

theorem lowerSquare {x m k : Nat} (h : m ≤ x) (start : radix*k ≤ m*m) :
    radix*k ≤ x*x := Core.Word.le_trans_w start (squareOrder h)

theorem squareRange (a : UInt64) :
    rangeOf (a.toNat*a.toNat) (highSquare a).toNat := by
  unfold highSquare
  cases Nat.lt_or_ge a.toNat 4294967296 with
  | inl h =>
    rw [branch (show a < 4294967296 from h)]
    exact ⟨Nat.zero_le _,fun _ => upperSquare (m:=4294967295) h (by decide)⟩
  | inr h =>
    rw [Core.Word.ite_f (show ¬ a < 4294967296 from Nat.not_lt_of_ge h)]
    cases Nat.lt_or_ge a.toNat 6074001000 with
    | inl u =>
      rw [branch (show a < 6074001000 from u)]
      exact ⟨lowerSquare h (by decide),fun _ => upperSquare (m:=6074000999) u (by decide)⟩
    | inr u =>
      rw [Core.Word.ite_f (show ¬ a < 6074001000 from Nat.not_lt_of_ge u)]
      cases Nat.lt_or_ge a.toNat 7439101574 with
      | inl v =>
        rw [branch (show a < 7439101574 from v)]
        exact ⟨lowerSquare u (by decide),fun _ => upperSquare (m:=7439101573) v (by decide)⟩
      | inr v =>
        rw [Core.Word.ite_f (show ¬ a < 7439101574 from Nat.not_lt_of_ge v)]
        cases Nat.lt_or_ge a.toNat 8589934592 with
        | inl w =>
          rw [branch (show a < 8589934592 from w)]
          exact ⟨lowerSquare v (by decide),fun _ => upperSquare (m:=8589934591) w (by decide)⟩
        | inr w =>
          rw [Core.Word.ite_f (show ¬ a < 8589934592 from Nat.not_lt_of_ge w)]
          exact ⟨lowerSquare w (by decide),fun z => False.elim (Nat.lt_irrefl 4 z)⟩

theorem fourRange (p : UInt64) : (highFour p).toNat < 4 ∧
    rangeOf (4*p.toNat) (highFour p).toNat := by
  unfold highFour
  have pos := Nat.zero_lt_succ 3
  cases Nat.lt_or_ge p.toNat 4611686018427387904 with
  | inl h =>
    rw [branch (show p < 4611686018427387904 from h)]
    exact ⟨by decide,Nat.zero_le _,fun _ => Nat.mul_lt_mul_of_pos_left h pos⟩
  | inr h =>
    rw [Core.Word.ite_f (show ¬ p < 4611686018427387904 from Nat.not_lt_of_ge h)]
    cases Nat.lt_or_ge p.toNat 9223372036854775808 with
    | inl u =>
      rw [branch (show p < 9223372036854775808 from u)]
      exact ⟨by decide,Nat.mul_le_mul_left 4 h,fun _ => Nat.mul_lt_mul_of_pos_left u pos⟩
    | inr u =>
      rw [Core.Word.ite_f (show ¬ p < 9223372036854775808 from Nat.not_lt_of_ge u)]
      cases Nat.lt_or_ge p.toNat 13835058055282163712 with
      | inl v =>
        rw [branch (show p < 13835058055282163712 from v)]
        exact ⟨by decide,Nat.mul_le_mul_left 4 u,fun _ => Nat.mul_lt_mul_of_pos_left v pos⟩
      | inr v =>
        rw [Core.Word.ite_f (show ¬ p < 13835058055282163712 from Nat.not_lt_of_ge v)]
        exact ⟨by decide,Nat.mul_le_mul_left 4 v,fun _ => Nat.mul_lt_mul_of_pos_left p.toNat_lt pos⟩

end LocalSeries

namespace LocalSeries

theorem rangeLt {x y i j : Nat} (h : rangeOf x i) (g : rangeOf y j)
    (lo : i < 4) (lt : i < j) : x < y :=
  Nat.lt_of_lt_of_le (h.2 lo) (Core.Word.le_trans_w (Nat.mul_le_mul_left radix lt) g.1)

theorem lowPart {x i : Nat} (h : rangeOf x i) (hi : i < 4) :
    radix*i + x%radix = x := by
  obtain ⟨r,e⟩ := Nat.le.dest h.1
  have b : r < radix := by
    apply Nat.lt_of_not_ge
    intro l
    have v := h.2 hi
    rw [← e,Nat.mul_succ] at v
    exact Nat.not_lt_of_ge (Nat.add_le_add_left l _) v
  have f := (Core.Word.components x radix i r (by decide) b e).2
  rw [f]
  exact e

theorem equalRange {x y i : Nat} (h : rangeOf x i) (g : rangeOf y i) (hi : i < 4) :
    x < y ↔ x%radix < y%radix := by
  constructor
  · intro l
    apply Nat.lt_of_not_ge
    intro e
    have u := Nat.add_le_add_left e (radix*i)
    rw [lowPart h hi, lowPart g hi] at u
    exact Nat.not_lt_of_ge u l
  · intro e
    have u := Nat.add_lt_add_left e (radix*i)
    rw [lowPart h hi, lowPart g hi] at u
    exact u

theorem fullExact (p a : UInt64) :
    (fullCheck p a).toNat = if 4*p.toNat < a.toNat*a.toNat then 1 else 0 := by
  have s := squareRange a
  obtain ⟨u,v⟩ := fourRange p
  unfold fullCheck
  cases Nat.lt_or_ge (highSquare a).toNat (highFour p).toNat with
  | inl l =>
    have h := rangeLt s v (Nat.lt_trans l u) l
    rw [branch (show highSquare a < highFour p from l), Core.Word.ite_f (Nat.not_lt_of_ge (Nat.le_of_lt h))]
    rfl
  | inr e =>
    rw [Core.Word.ite_f (show ¬ highSquare a < highFour p from Nat.not_lt_of_ge e)]
    cases Nat.lt_or_eq_of_le e with
    | inl l =>
      have h := rangeLt v s u l
      rw [branch (show highFour p < highSquare a from l),branch h]
      rfl
    | inr t =>
      have h : ¬ highFour p < highSquare a :=
        Nat.not_lt_of_ge (Nat.le_of_eq t.symm)
      rw [Core.Word.ite_f h]
      rw [← t] at s
      have l := equalRange v s u
      unfold violates
      cases Nat.lt_or_ge (4*p.toNat) (a.toNat*a.toNat) with
      | inl b =>
        have w : 4*p < a*a := l.mp b
        rw [branch w, branch b]; rfl
      | inr b =>
        have w : ¬ 4*p < a*a := fun z => Nat.not_lt_of_ge b (l.mpr z)
        rw [Core.Word.ite_f w, Core.Word.ite_f (Nat.not_lt_of_ge b)]; rfl

theorem fullHasse (p a : UInt64) (z : Int) (e : a.toNat=z.natAbs) :
    (fullCheck p a).toNat = 0 ↔ Hasse p.toNat z := by
  rw [fullExact,e]
  unfold Hasse
  constructor
  · intro h
    exact Nat.le_of_not_gt (fun b => by rw [branch b] at h; contradiction)
  · intro h
    rw [Core.Word.ite_f (Nat.not_lt_of_ge h)]

end LocalSeries

namespace LocalSeries

def pairWord (a b : UInt64) : UInt64 :=
  if a < 2 then
    if b < 2 then
      if a < b then 1 else if b < a then 1 else 0
    else 2
  else 2

def tripleWord (a b c : UInt64) : UInt64 :=
  pairWord (pairWord a b) c

theorem wordBit {x : UInt64} (h : x.toNat < 2) : x = 0 ∨ x = 1 := by
  cases oneBit h with
  | inl e => exact Or.inl (Core.Word.u64_eq_of_toNat e)
  | inr e => exact Or.inr (Core.Word.u64_eq_of_toNat e)

theorem pairBits (x y : UInt64) (hx : x.toNat < 2) (hy : y.toNat < 2) :
    (pairWord x y).toNat = (x.toNat + y.toNat)%2 := by
  cases wordBit hx with
  | inl a =>
    cases wordBit hy with
    | inl b => rw [a,b]; rfl
    | inr b => rw [a,b]; rfl
  | inr a =>
    cases wordBit hy with
    | inl b => rw [a,b]; rfl
    | inr b => rw [a,b]; rfl

theorem pairWordLaw (x y : UInt64) :
    (pairWord x y).toNat =
    if x.toNat < 2 then (if y.toNat < 2 then (x.toNat + y.toNat)%2 else 2) else 2 := by
  by_cases hx : x.toNat < 2
  · rw [ite_eq_left hx]
    by_cases hy : y.toNat < 2
    · rw [ite_eq_left hy]
      exact pairBits x y hx hy
    · have a : x < 2 := hx
      have b : ¬ y < 2 := hy
      rw [ite_eq_right hy,pairWord,ite_eq_left a,ite_eq_right b]
      rfl
  · have a : ¬ x < 2 := hx
    rw [ite_eq_right hx,pairWord,ite_eq_right a]
    rfl

theorem tripleWordLaw (x y z : UInt64) :
    (tripleWord x y z).toNat =
    if x.toNat < 2 then (if y.toNat < 2 then
      (if z.toNat < 2 then (x.toNat+y.toNat+z.toNat)%2 else 2) else 2) else 2 := by
  rw [tripleWord,pairWordLaw,pairWordLaw]
  by_cases hx : x.toNat < 2
  · rw [ite_eq_left hx,ite_eq_left hx]
    by_cases hy : y.toNat < 2
    · rw [ite_eq_left hy,ite_eq_left hy,ite_eq_left (bitLow _)]
      by_cases hz : z.toNat < 2
      · rw [ite_eq_left hz,ite_eq_left hz,parityAdd (x.toNat+y.toNat),Core.Word.modSmall hz]
      · rw [ite_eq_right hz,ite_eq_right hz]
    · rw [ite_eq_right hy,ite_eq_right hy]
      rfl
  · rw [ite_eq_right hx,ite_eq_right hx]
    rfl

noncomputable def readDigit (x i : Nat) : UInt64 :=
  if digit x i = 0 then 0 else 1

theorem readDigitEq (x i : Nat) : (readDigit x i).toNat = digit x i := by
  cases oneBit (bitLow (x / 2^i)) with
  | inl h =>
    change digit x i = 0 at h
    rw [readDigit,h]; rfl
  | inr h =>
    change digit x i = 1 at h
    rw [readDigit,h]; rfl

theorem bitSumWord {n x y : Nat} (hx : x < 2^n) (hy : y < 2^n) (i : Nat) :
    (pairWord (readDigit x i) (readDigit y i)).toNat = digit (bitSum n x y) i := by
  rw [pairWordLaw,readDigitEq,readDigitEq,digitSum n x y hx hy]
  have h : digit x i < 2 := bitLow _
  have g : digit y i < 2 := bitLow _
  rw [ite_eq_left h,ite_eq_left g]

end LocalSeries

namespace LocalSeries
namespace Residue
open Core.Word Core.Algebra Core.IntRing

theorem addMod (a b m : Nat) (h : 0 < m) : (a%m+b%m)%m = (a+b)%m := by
  rw [mod_add_l a _ m h, Nat.add_comm a, mod_add_l b _ m h, Nat.add_comm b]

theorem mulMod (a b m : Nat) (h : 0 < m) : (a%m*(b%m))%m = (a*b)%m := by
  rw [mod_mul a _ m h, Nat.mul_comm a, mod_mul b _ m h, Nat.mul_comm b]

theorem congAdd {m a b c d : Nat} (hm : 0 < m) (h1 : a % m = b % m) (h2 : c % m = d % m) :
    (a + c) % m = (b + d) % m :=
  (addMod a c m hm).symm.trans ((congr (congrArg (fun x y => (x + y) % m) h1) h2).trans (addMod b d m hm))

theorem congMul {m a b c d : Nat} (hm : 0 < m) (h1 : a % m = b % m) (h2 : c % m = d % m) :
    (a * c) % m = (b * d) % m :=
  (mulMod a c m hm).symm.trans ((congr (congrArg (fun x y => (x * y) % m) h1) h2).trans (mulMod b d m hm))

theorem congCancel {m a b : Nat} (hm : 0<m) (d : Nat) (h : (a+d)%m = (b+d)%m) : a%m=b%m := by
  let k := (a+d)/m
  let l := (b+d)/m
  have E : m*l+a+d=m*k+b+d := by
    rw [Nat.add_assoc, Nat.add_assoc, ← division (a+d) m hm, ← division (b+d) m hm]
    change m*l+(m*k+(a+d)%m)=m*k+(m*l+(b+d)%m)
    rw [h, Nat.add_left_comm]
  exact (add_mul_mod m l a hm).symm.trans
    ((congrArg (fun u => u%m) (cancelR d E)).trans (add_mul_mod m k b hm))

theorem pow64_pos : 0 < 2 ^ 64 := pow2_pos 64

noncomputable def Bal (d : Rep) (w : UInt64) := (w.toNat+d.2)%2^64=d.1%2^64

theorem move {a b : Rep} {w : UInt64} (e : repEq a b) (h : Bal b w) : Bal a w := by
  apply congCancel pow64_pos b.2
  rw [Nat.add_assoc, Nat.add_comm a.2, ← Nat.add_assoc, e]
  exact congAdd pow64_pos h rfl

theorem bal_mul {d d' : Rep} {w w' : UInt64} (h1 : Bal d w) (h2 : Bal d' w') :
    Bal (repMul d d') (w * w') := by
  show ((w.toNat * w'.toNat) % 2 ^ 64 + (d.1 * d'.2 + d.2 * d'.1)) % 2 ^ 64
      = (d.1 * d'.1 + d.2 * d'.2) % 2 ^ 64
  rw [mod_add_l _ _ _ pow64_pos]
  have a1 : (d.1 * d'.2) % 2 ^ 64 = ((w.toNat + d.2) * d'.2) % 2 ^ 64 :=
    congMul pow64_pos h1.symm rfl
  have a2 : (d.2 * d'.1) % 2 ^ 64 = (d.2 * (w'.toNat + d'.2)) % 2 ^ 64 :=
    congMul pow64_pos rfl h2.symm
  have a3 : (d.1 * d'.1) % 2 ^ 64 = ((w.toNat + d.2) * (w'.toNat + d'.2)) % 2 ^ 64 :=
    congMul pow64_pos h1.symm h2.symm
  have lhs := congAdd pow64_pos (rfl : (w.toNat * w'.toNat) % 2 ^ 64 = _) (congAdd pow64_pos a1 a2)
  have rhs := congAdd pow64_pos a3 (rfl : (d.2 * d'.2) % 2 ^ 64 = _)
  have poly : w.toNat * w'.toNat + ((w.toNat + d.2) * d'.2 + d.2 * (w'.toNat + d'.2))
      = (w.toNat + d.2) * (w'.toNat + d'.2) + d.2 * d'.2 := by
    rw [rdistrib, Nat.left_distrib, rdistrib, Nat.left_distrib]
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.left_distrib, Nat.add_comm (d.2*d'.2)]
  exact lhs.trans ((congrArg (fun z => z % 2 ^ 64) poly).trans rhs.symm)

theorem bal_sub {a b : Rep} {u v : UInt64} (h : Bal a u) (k : Bal b v) :
    Bal (repSub a b) (u-v) := by
  let m := 2^64
  change ((m-v.toNat+u.toNat)%m+(a.2+b.1))%m=(a.1+b.2)%m
  rw [mod_add_l _ _ _ pow64_pos]
  have s : m-v.toNat+u.toNat+(a.2+(v.toNat+b.2))=m+(u.toNat+a.2+b.2) := by
    rw [Nat.add_assoc, Nat.add_left_comm a.2, Nat.add_left_comm u.toNat, ← Nat.add_assoc,
      putBack (Nat.le_of_lt (UInt64.toNat_lt v)), Nat.add_assoc u.toNat]
  have t := congAdd pow64_pos (rfl : (m-v.toNat+u.toNat)%m=_) (congAdd pow64_pos (rfl : a.2%m=_) k.symm)
  rw [s] at t
  have drop : (m+(u.toNat+a.2+b.2))%m=(u.toNat+a.2+b.2)%m := by
    have e := add_mul_mod m 1 (u.toNat+a.2+b.2) pow64_pos
    rw [Nat.mul_one] at e
    exact e
  exact t.trans (drop.trans (congAdd pow64_pos h rfl))

noncomputable def Enc (z : Int) (w : UInt64) := Bal (toRep z) w
theorem literal (n : Nat) : Enc (Int.ofNat n) (UInt64.ofNat n) := modSmall (rem_lt n _ pow64_pos)
theorem mul {a b : Int} {u v : UInt64} (h : Enc a u) (k : Enc b v) : Enc (a*b) (u*v) :=
  move (mul_rep a b) (bal_mul h k)
theorem sub {a b : Int} {u v : UInt64} (h : Enc a u) (k : Enc b v) : Enc (a-b) (u-v) :=
  move (repEq_trans (add_rep a (-b)) (repAdd_congr (repEq_refl _) (neg_rep b))) (bal_sub h k)

noncomputable def code : Int → UInt64
  | .ofNat n => UInt64.ofNat n
  | .negSucc n => 0 - UInt64.ofNat (n+1)

theorem represents (x : Int) : Enc x (code x) := by
  cases x with
  | ofNat n => exact literal n
  | negSucc n =>
    have e := sub (literal 0) (literal (n+1))
    have z : (Int.ofNat 0 - Int.ofNat (n+1)) = Int.negSucc n :=
      Core.IntRing.subNatNat_zero_left n
    rw [z] at e
    exact e

theorem eqCode {x : Int} {w : UInt64} (h : Enc x w) : w = code x := by
  have e := congCancel pow64_pos (toRep x).2 (Eq.trans h (Eq.symm (represents x)))
  rw [modSmall (UInt64.toNat_lt w), modSmall (UInt64.toNat_lt (code x))] at e
  exact u64_eq_of_toNat e

end Residue
end LocalSeries

namespace LocalSeries
namespace Residue

def tick (t d a b : UInt64) : UInt64 := t * b - d * a

def combine (x y : UInt64) : UInt64 := x*y

theorem encodedProduct {a b : Int} {u v : UInt64} (h : Enc a u) (k : Enc b v) :
    combine u v = code (a*b) := eqCode (mul h k)

theorem tickLaw {q : Factor} {x y : Int} {t d a b : UInt64}
    (ht : Enc q.trace t) (hd : Enc q.det d) (ha : Enc x a) (hb : Enc y b) :
    Enc (advance q x y) (tick t d a b) := (sub (mul ht hb) (mul hd ha))

theorem everyInput (t d a b : UInt64) :
    Enc (advance ⟨Int.ofNat t.toNat,Int.ofNat d.toNat⟩ (Int.ofNat a.toNat) (Int.ofNat b.toNat))
      (tick t d a b) := tickLaw rfl rfl rfl rfl

noncomputable def walk (t d : UInt64) : Nat → UInt64 × UInt64
  | 0 => (1,t)
  | n+1 => let z := walk t d n
           (z.2,tick t d z.1 z.2)

theorem walkLaw (q : Factor) (n : Nat) :
    Enc (iterate q n).1 (walk (code q.trace) (code q.det) n).1 ∧
    Enc (iterate q n).2 (walk (code q.trace) (code q.det) n).2 := by
  induction n with
  | zero => exact ⟨literal 1, represents q.trace⟩
  | succ n ih =>
    exact ⟨ih.2, tickLaw (q:=q) (represents _) (represents _) ih.1 ih.2⟩

noncomputable def fold (F : Nat → Factor) : Factors → UInt64
  | [] => 1
  | (p,k)::tail =>
    combine (walk (code (F p).trace) (code (F p).det) k).1 (fold F tail)

theorem foldLaw (F : Nat → Factor) (l : Factors) :
    Enc (value F l) (fold F l) := by
  induction l with
  | nil => exact literal 1
  | cons z zs ih =>
    obtain ⟨p,k⟩ := z
    change Enc (pp (F p) k * value F zs) (combine _ _)
    rw [encodedProduct (walkLaw (F p) k).1 ih]
    exact represents _

noncomputable def wordAt (F : Nat → Factor) (n : Nat) : UInt64 :=
  if n=0 then 0 else fold F (factors n)

theorem everyIndex (F : Nat → Factor) (a : Nat → Int) (h : Series F a) (n : Nat) :
    wordAt F n = code (a n) := by
  apply eqCode
  cases n with
  | zero =>
    rw [h.1]
    exact literal 0
  | succ n =>
    rw [allProducts F a h _ (Nat.zero_lt_succ n)]
    exact foldLaw F (factors (n+1))

theorem coefficientWord (F : Nat → Factor) (n : Nat) :
    wordAt F n = code (coefficient F n) := everyIndex F _ (coefficientSeries F) n

end Residue
end LocalSeries

namespace LocalSeries
open Core.Word
theorem cancelResidue {p a u v : Nat} (hp : Prime p) (h : a%p ≠ 0)
    (e : (a*u)%p=(a*v)%p) : u%p=v%p := by
  have pos : 0 < p := Nat.lt_trans (Nat.zero_lt_succ 0) hp.1
  have aux {x y : Nat} (le : x ≤ y) (eq : (a*x)%p=(a*y)%p) : x%p=y%p := by
    obtain ⟨k,hk⟩ := Nat.le.dest le
    rw [← hk,Nat.mul_add,Nat.add_comm] at eq
    have d : (a*k)%p=0%p :=
      Residue.congCancel pos (a*x) (eq.symm.trans (congrArg (fun z => z%p) (Nat.zero_add _).symm))
    rw [modSmall pos] at d
    have z := (hp.2 a k d).resolve_left h
    rw [← hk,Nat.add_comm,← factorOut pos z,add_mul_mod p _ _ pos]
  exact (Nat.le_total u v).elim (fun l => aux l e) (fun l => (aux l e.symm).symm)

theorem nzPrime {a p : Nat} (ha : 0<a) (hlt : a<p) : a%p ≠ 0 :=
  fun h => Nat.ne_of_gt ha ((modSmall hlt).symm.trans h)

theorem cancelPrime {p a u v : Nat} (hp : Prime p) (ha : 0<a) (hlt : a<p)
    (eq : (a*u)%p=(a*v)%p) : u%p=v%p :=
  cancelResidue hp (nzPrime ha hlt) eq

namespace Ranges

noncomputable def acc (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => acc f n * f (n+1)

theorem agree (n : Nat) (f g : Nat → Nat) (eq : ∀ i, 0<i → i≤n → f i = g i) :
    acc f n = acc g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [acc,acc]
    exact congr (congrArg Nat.mul (ih (fun i h k => eq i h (Nat.le.step k))))
      (eq _ (Nat.zero_lt_succ n) (Nat.le_refl _))

theorem replaceAt (g : Nat → Nat) (x k n : Nat) (hk : 0 < k) (le : k ≤ n) :
    acc (fun i => if i = k then x else g i) n * g k = acc g n * x := by
  induction le with
  | refl =>
    cases k with
    | zero => exact False.elim (Nat.lt_irrefl 0 hk)
    | succ k =>
      have q := agree k (fun i => if i=k+1 then x else g i) g
        (fun i _ h => ite_f (Nat.ne_of_lt (Nat.lt_succ_of_le h)) _ _)
      rw [acc,q,acc,ite_eq_left rfl,mulA,Nat.mul_comm x,mulA]
  | step h ih =>
    rw [acc,ite_f (Nat.ne_of_gt (Nat.lt_succ_of_le h)),mulA,Nat.mul_comm _ (g k),
      ← mulA,ih,acc,mulA,Nat.mul_comm x,mulA]

theorem permute (n : Nat) (f g : Nat → Nat)
    (rng : ∀ i, 0<i → i≤n → 0<f i ∧ f i≤n)
    (inj : ∀ i j, 0<i → i≤n → 0<j → j≤n → f i = f j → i=j) :
    acc (fun i => g (f i)) n = acc g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have l := Nat.zero_lt_succ n
    have rr := Nat.le_refl (n+1)
    have h := rng _ l rr
    let k := f (n+1)
    let e := fun i => if f i = n+1 then k else f i
    let b := fun i => if i = k then g (n+1) else g i
    have diff (i : Nat) (a : 0<i) (u : i≤n) : f i ≠ k :=
      fun t => Nat.ne_of_lt (Nat.lt_succ_of_le u) (inj _ _ a (Nat.le.step u) l rr t)
    have rd : ∀ i, 0<i → i≤n → 0<e i ∧ e i≤n := by
      intro i a u
      have q := rng i a (Nat.le.step u)
      unfold e
      by_cases t : f i = n+1
      · rw [ite_eq_left t]
        exact ⟨h.1,Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h.2 (fun z => diff i a u (t.trans z.symm)))⟩
      · rw [ite_f t]
        exact ⟨q.1,Nat.le_of_lt_succ (Nat.lt_of_le_of_ne q.2 t)⟩
    have ie : ∀ i j, 0<i → i≤n → 0<j → j≤n → e i = e j → i=j := by
      intro i j a u c v t
      apply inj i j a (Nat.le.step u) c (Nat.le.step v)
      unfold e at t
      by_cases y : f i = n+1
      · rw [ite_eq_left y] at t
        by_cases z : f j = n+1
        · exact y.trans z.symm
        · rw [ite_f z] at t; exact False.elim (diff j c v t.symm)
      · rw [ite_f y] at t
        by_cases z : f j = n+1
        · rw [ite_eq_left z] at t; exact False.elim (diff i a u t)
        · rw [ite_f z] at t; exact t
    have ab : acc (fun i => g (f i)) n = acc (fun i => b (e i)) n := by
      apply agree
      intro i a u
      unfold b e
      by_cases y : f i = n+1
      · rw [ite_eq_left y,ite_eq_left rfl,y]
      · rw [ite_f y,ite_f (diff i a u)]
    rw [acc,ab,ih e b rd ie,acc]
    cases Nat.eq_or_lt_of_le h.2 with
    | inl z =>
      have bg : acc b n = acc g n :=
        agree n _ _ (fun i _ u => ite_f (fun t => Nat.ne_of_lt (Nat.lt_succ_of_le u) (t.trans z)) _ _)
      rw [bg,z]
    | inr z => exact replaceAt g (g (n+1)) k n h.1 (Nat.le_of_lt_succ z)

theorem nonzero {p : Nat} (hp : Prime p) (n : Nat) (lt : n<p) :
    acc (fun i => i) n % p ≠ 0 := by
  induction n with
  | zero => exact nzPrime (Nat.zero_lt_succ 0) hp.1
  | succ n ih =>
    intro h
    exact (hp.2 _ _ h).elim (ih (Nat.lt_trans (Nat.lt_succ_self _) lt))
      (nzPrime (Nat.zero_lt_succ n) lt)

theorem weighted (x p n : Nat) (h : 0 < p) :
    acc (fun i => (x*i)%p) n % p = (acc (fun i => i) n * x^n)%p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let z := acc (fun i => i) n
    rw [acc,← mod_mul _ _ p h,ih,Residue.mulMod _ _ p h,acc]
    change (z*x^n*(x*(n+1)))%p=(z*(n+1)*(x^n*x))%p
    rw [← mulA _ x, mulA z, mulA z, Nat.mul_comm (x^n*x) (n+1), mulA z (n+1)]

end Ranges

theorem fermat (p x : Nat) (h : 2<p) (hp : Prime p) (hx : 0<x) (lt : x<p) :
    x^(p-1)%p=1 := by
  let f := fun i : Nat => (x*i)%p
  have pos := Nat.lt_trans (Nat.zero_lt_succ 1) h
  have d : p-1+1=p := putBack pos
  have lift (i : Nat) (a : i≤p-1) : i<p :=
    Nat.lt_of_le_of_lt a (Nat.le_of_eq d)
  have dn (i : Nat) (a : i<p) : i≤p-1 := Nat.le_of_succ_le_succ (Nat.le_trans a (Nat.le_of_eq d.symm))
  have smalls (i : Nat) (hi : 0<i) (le : i≤p-1) : 0<f i ∧ f i≤p-1 := by
    refine ⟨?_,dn _ (rem_lt _ _ pos)⟩
    exact Nat.pos_of_ne_zero (fun e => (hp.2 x i e).elim (nzPrime hx lt) (nzPrime hi (lift i le)))
  have inj (i j : Nat) (_ : 0<i) (u : i≤p-1) (_ : 0<j) (v : j≤p-1) (e : f i = f j) : i=j :=
    (modSmall (lift i u)).symm.trans ((cancelPrime hp hx lt e).trans (modSmall (lift j v)))
  have t := Ranges.weighted x p (p-1) pos
  have perm : Ranges.acc f (p-1) = Ranges.acc (fun i => i) (p-1) :=
    Ranges.permute (p-1) f (fun i => i) smalls inj
  rw [perm] at t
  refine Eq.trans ?_ (modSmall hp.1)
  apply cancelResidue hp (Ranges.nonzero hp (p-1) (Nat.le_of_eq d))
  rw [Nat.mul_one]
  exact t.symm

end LocalSeries

namespace LocalSeries

theorem entryBit (p a : Nat) : entry p a = 0 ∨ entry p a = 1 := by
  unfold entry
  by_cases h : countIf (fun x => decide ((x*x)%p = a%p)) p = 0
  · rw [ite_eq_left h]; exact Or.inr rfl
  · rw [ite_eq_right h]; exact Or.inl rfl

theorem oneKernel (p : Nat) :
    kernelSize [p] = if entry p 2 = 0 then
      (if entry p (p-2) = 0 then 4 else 2) else
      (if entry p (p-2) = 0 then 1 else 2) := by
  change countIf (fun v => allRows [p] v 0 [p]) 4 = _
  rw [countIf,countIf,countIf,countIf,countIf]
  unfold allRows pairCheck offDiag
  have l : [p].length = 1 := rfl
  rw [l]
  unfold allRows offDiag
  cases entryBit p p with
  | inl a =>
    cases entryBit p 2 with
    | inl b =>
      cases entryBit p (p-2) with
      | inl c => rw [a,b,c]; rfl
      | inr c => rw [a,b,c]; rfl
    | inr b =>
      cases entryBit p (p-2) with
      | inl c => rw [a,b,c]; rfl
      | inr c => rw [a,b,c]; rfl
  | inr a =>
    cases entryBit p 2 with
    | inl b =>
      cases entryBit p (p-2) with
      | inl c => rw [a,b,c]; rfl
      | inr c => rw [a,b,c]; rfl
    | inr b =>
      cases entryBit p (p-2) with
      | inl c => rw [a,b,c]; rfl
      | inr c => rw [a,b,c]; rfl

theorem oneKernelIff (p : Nat) :
    kernelSize [p] = 1 ↔ entry p 2 = 1 ∧ entry p (p-2) = 0 := by
  rw [oneKernel]
  cases entryBit p 2 with
  | inl a =>
    cases entryBit p (p-2) with
    | inl b => rw [a,b]; decide
    | inr b => rw [a,b]; decide
  | inr a =>
    cases entryBit p (p-2) with
    | inl b => rw [a,b]; decide
    | inr b => rw [a,b]; decide

theorem stripTwo {r s : Nat} (h : r+s+2 ≤ 2) : r = 0 ∧ s = 0 := by
  have a : r+s = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))
  exact ⟨Nat.eq_zero_of_le_zero (a ▸ Nat.le_add_right r s),
    Nat.eq_zero_of_le_zero (a ▸ Nat.le_add_left s r)⟩

theorem oneInject (p r s : Nat) (size : kernelSize [p] = 1)
    (f : Nat → Nat × Nat)
    (ok : ∀ i, i < 2^(r+s+2) → (f i).1 < 4 ∧ (f i).2 < 4 ∧
      allRows [p] (f i).2 0 [p] = true)
    (inj : ∀ i, i < 2^(r+s+2) → ∀ j, j < 2^(r+s+2) → f i = f j → i = j) :
    r = 0 ∧ s = 0 :=
  stripTwo (injectBudget [p] (r+s) 2 0 size f ok inj)

end LocalSeries

namespace LocalSeries.Half
open Core.Word

noncomputable def rise (b : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => (b+1)*rise (b+1) n

noncomputable def odds : Nat → Nat
  | 0 => 1
  | n+1 => odds n * (2*n+1)

noncomputable def fac (n : Nat) : Nat := Ranges.acc (fun i => i) n

theorem facStep (n : Nat) : fac (n+1) = fac n * (n+1) := by
  unfold fac
  rw [Ranges.acc]

theorem swap (a b c d : Nat) : a*b*(c*d) = a*c*(b*d) := by
  rw [mulA,← mulA b c d,Nat.mul_comm b c,mulA c b d,← mulA]

theorem powPlus (a i j : Nat) : a^(i+j) = a^i * a^j := by
  induction j with
  | zero => exact (Nat.mul_one _).symm
  | succ j ih =>
    change a^(i+j)*a=a^i*(a^j*a)
    rw [ih,mulA]

theorem facRise (b n : Nat) : fac (b+n) = fac b * rise b n := by
  induction n generalizing b with
  | zero => rw [rise,Nat.mul_one]; rfl
  | succ n ih =>
    rw [rise,← mulA,← facStep,← ih,Nat.add_right_comm b 1 n]
    rfl

theorem facEven (n : Nat) : fac (2*n) = fac n * 2^n * odds n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change fac (2*n+1+1) = fac (n+1) * (2^n * 2) * odds (n+1)
    rw [facStep,facStep,ih,facStep n,odds,swap (fac n) _ _ _,← mulA _ _ (2*n+1)]
    rw [Nat.mul_comm (n+1) 2]
    change fac n * 2^n * odds n * (2*n+1) * (2*n+2) =
      fac n * 2^n * (2*n+2) * odds n * (2*n+1)
    rw [mulA _ (odds n),mulA _ (odds n),mulA _ (2*n+2),Nat.mul_comm (2*n+2),mulA]

theorem facOdd (n : Nat) : fac (2*n+1) = fac n * 2^n * odds (n+1) := by
  rw [facStep,facEven,odds,mulA]

end LocalSeries.Half

namespace LocalSeries.Half
open Core.Word Residue

theorem flipSign {p a b : Nat} (hp : 0 < p) (e : a+b=p) :
    a%p=((p-1)*b)%p := by
  apply congCancel hp b
  rw [e]
  have z : (p-1)*b + b = p*b := by
    have r : p-1+1 = p := putBack hp
    exact (Nat.succ_mul (p-1) b).symm.trans (congrArg (fun t => t*b) r)
  rw [z,(divide _ _ hp).2]
  exact ((congrArg (fun v => v%p) (Nat.mul_one p)).symm.trans (divide p 1 hp).2)

theorem tailEq (b n p : Nat) (hp : 0 < p) (ep : 2*(b+n)+1=p) :
    (2^n * rise b n)%p = ((p-1)^n * odds n)%p := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    have e : 2*(b+1)+(2*n+1)=p := by
      rw [← Nat.add_assoc,← Nat.mul_add,Nat.add_right_comm b 1 n]
      exact ep
    have eq : 2*(b+1+n)+1=p := by
      rw [Nat.add_right_comm b 1 n]; exact ep
    have h := congMul hp (ih (b+1) eq) (flipSign hp e)
    rw [swap _ (rise (b+1) n),swap _ (odds n),Nat.mul_comm (rise (b+1) n)] at h
    rw [rise,odds]
    exact h

theorem minusSquare (p : Nat) (hp : 0<p) :
    ((p-1)*(p-1))%p=1%p :=
  (flipSign hp (show 1+(p-1)=p by rw [Nat.add_comm]; exact putBack hp)).symm

theorem minusEven (p m : Nat) (hp : 0<p) :
    ((p-1)^(2*m))%p=1%p := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h := congMul hp ih (minusSquare p hp)
    rw [← mulA,Nat.one_mul] at h
    exact h

theorem minusOdd (p m : Nat) (hp : 0<p) :
    ((p-1)^(2*m+1))%p=(p-1)%p := by
  have h := congMul hp (minusEven p m hp) (Eq.refl ((p-1)%p))
  rw [Nat.one_mul] at h
  exact h

theorem pairEq (t p : Nat) (hp : 0 < p) (ep : 2*(2*t+1)+1=p) :
    (fac (2*t+1) * 2^(2*t+1))%p = (fac (2*t+1) * (p-1)^(t+1))%p := by
  have e : t+(t+1)=2*t+1 := by rw [Nat.two_mul];rfl
  have he := tailEq t (t+1) p hp (by rw [e];exact ep)
  have h := congMul hp (Eq.refl ((fac t * 2^t)%p)) he
  rw [Nat.mul_comm (2^(t+1)),← swap (fac t) (rise t (t+1)),← facRise,← powPlus,e] at h
  rw [Nat.mul_comm ((p-1)^(t+1)),← mulA,← facOdd] at h
  exact h

theorem gauss (m p : Nat) (hp : Prime p) (ep : 8*m+3=p) :
    (2^(4*m+1))%p=(p-1)%p := by
  have pos : 0 < p := Nat.lt_trans (by decide : 0 < 1) hp.1
  have d : 2*(2*m) = 4*m := (mulA 2 2 m).symm
  have eq : 2*(2*(2*m)+1)+1=p := by
    rw [d,Nat.mul_add,← mulA,← ep]
  have he := pairEq (2*m) p pos eq
  have lt : 2*(2*m)+1 < p := by
    rw [← eq,Nat.two_mul (2*(2*m)+1)]
    exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
  have h := cancelResidue hp (Ranges.nonzero hp _ lt) he
  rw [d] at h
  exact h.trans (minusOdd p m pos)

end LocalSeries.Half

namespace LocalSeries
namespace Half
open Core.Word Residue

theorem memberPositive (f : Nat → Bool) (x n : Nat) (h : x<n) (e : f x = true) :
    0 < countIf f n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    rw [countIf]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl l => exact Nat.lt_of_lt_of_le (ih l) (Nat.le_add_right _ _)
    | inr v =>
      rw [← v,e]
      exact Nat.zero_lt_succ _

theorem minusRoot (m p : Nat) (hp : Prime p) (e : 8*m+3=p) :
    entry p (p-2) = 0 := by
  have pos : 0 < p := Nat.lt_trans (by decide : 0 < 1) hp.1
  let a := 2^(2*m+1)
  have he : (2*m+1)+(2*m+1)=4*m+1+1 := by
    rw [← Nat.two_mul,Nat.mul_add,← mulA]
  have z : a*a=2^(4*m+1)*2 := by
    unfold a
    rw [← powPlus,he]
    rfl
  have g : (a%p * (a%p))%p=(p-2)%p := by
    rw [mulMod _ _ _ pos,z]
    exact (congMul pos (gauss m p hp e) (Eq.refl (2%p))).trans
      (flipSign pos (show p-2+2=p from putBack hp.1)).symm
  have h := memberPositive (fun x => decide ((x*x)%p=(p-2)%p)) (a%p) p
    (rem_lt a p pos) (decide_eq_true g)
  unfold entry
  rw [ite_eq_right (Nat.ne_of_lt h).symm]

theorem squarePower (x p : Nat) (pos : 0<p) (e : (x*x)%p=2%p) (n : Nat) :
    x^(2*n)%p=2^n%p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq := congMul pos ih e
    rw [← mulA] at eq
    exact eq

theorem plusNot (m p : Nat) (hp : Prime p) (e : 8*m+3=p) : entry p 2 = 1 := by
  have h : 2<p := by rw [← e];exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))
  have pos : 0<p := Nat.lt_trans (by decide : 0 < 1) hp.1
  unfold entry
  apply ite_eq_left
  apply Nat.eq_zero_of_le_zero
  apply Nat.le_of_not_lt
  intro hn
  obtain ⟨x,lt,hx⟩ := positiveCell _ _ hn
  have sq : (x*x)%p=2%p := of_decide_eq_true hx
  have x0 : 0<x := by
    apply Nat.lt_of_not_ge
    intro l
    rw [Nat.eq_zero_of_le_zero l,Core.Word.modSmall h,Core.Word.modSmall (show 0*0 < p from pos)] at sq
    exact Nat.ne_of_lt (by decide : 0<2) sq
  have u : 2*(4*m+1)=p-1 := by
    rw [Nat.mul_add,← mulA,← e]
    rfl
  have g := (squarePower x p pos sq (4*m+1)).trans (gauss m p hp e)
  have v : p-1<p := Nat.le_of_eq (putBack pos)
  rw [u,fermat p x h hp x0 lt,Core.Word.modSmall v] at g
  exact Nat.ne_of_lt h ((congrArg (fun t => t+1) g).trans (putBack pos))

end Half

theorem threeKernel (m : Nat) (hp : Prime (8*m+3)) :
    kernelSize [8*m+3] = 1 :=
  (oneKernelIff _).mpr ⟨Half.plusNot m _ hp rfl,Half.minusRoot m _ hp rfl⟩

theorem threeInject (m r s : Nat) (hp : Prime (8*m+3))
    (f : Nat → Nat × Nat)
    (ok : ∀ i, i < 2^(r+s+2) → (f i).1 < 4 ∧ (f i).2 < 4 ∧
      allRows [8*m+3] (f i).2 0 [8*m+3] = true)
    (inj : ∀ i, i < 2^(r+s+2) → ∀ j, j < 2^(r+s+2) → f i = f j → i = j) :
    r = 0 ∧ s = 0 :=
  oneInject _ r s (threeKernel m hp) f ok inj

theorem checkThree : kernelSize [3] = 1 := by decide
end LocalSeries

namespace LocalSeries

theorem threeBound (m r s : Nat) (hp : Prime (8*m+3)) :
    2^(r+s+2) ≤ 4 * kernelSize [8*m+3] ↔ r=0 ∧ s=0 := by
  constructor
  · intro b
    exact stripTwo (kernelBudget _ (r+s) 2 0 (threeKernel m hp) b)
  · intro h
    rw [h.1,h.2,threeKernel m hp]
    exact Nat.le_refl 4

namespace Residue

noncomputable def follow {T X : Type} (f : T → X → X → X) : List T → X → X → X × X
  | [], a, b => (a,b)
  | t::ts, a, b => follow f ts b (f t a b)

theorem along {T X Y : Type} (f : T → X → X → X) (g : T → Y → Y → Y)
    (R : X → Y → Prop)
    (step : ∀ t a b x y, R a x → R b y → R (f t a b) (g t x y))
    (ts : List T) (a b : X) (x y : Y) (u : R a x) (v : R b y) :
    R (follow f ts a b).1 (follow g ts x y).1 ∧ R (follow f ts a b).2 (follow g ts x y).2 := by
  induction ts generalizing a b x y with
  | nil => exact ⟨u,v⟩
  | cons t ts ih => exact ih _ _ _ _ v (step t a b x y u v)

theorem everyHistory (qs : List Factor) (a b : Int) (u v : UInt64)
    (ha : Enc a u) (hb : Enc b v) :
    follow (fun q => tick (code q.trace) (code q.det)) qs u v =
      (code (follow advance qs a b).1, code (follow advance qs a b).2) := by
  have h := along advance (fun q => tick (code q.trace) (code q.det)) Enc
    (fun q _ _ _ _ x y => tickLaw (q:=q) (represents _) (represents _) x y) qs a b u v ha hb
  rw [← eqCode h.1, ← eqCode h.2]

theorem productWords (F : Nat → Factor) (m n : Nat) (h : Coprime m n) :
    wordAt F (m*n) = combine (wordAt F m) (wordAt F n) := by
  rw [coefficientWord,coefficientWord,coefficientWord,eulerMultiplicative F m n h]
  exact (eqCode (mul (represents _) (represents _))).symm

theorem circuit (t d a b : UInt64) :
    (tick t d a b, combine a b) = (t*b-d*a, a*b) := rfl

end Residue
end LocalSeries
