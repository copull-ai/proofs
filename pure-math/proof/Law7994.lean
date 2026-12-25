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
-/

/-!
# Law 7994 has a nontrivial model of minimum size seven

The lower bound uses the commuting left and right translations by a point a.
Every b ≠ a has three distinct iterates under the left translation. The right
translation carries that triple to a disjoint triple. Thus there are at least
seven points. This argument uses no enumeration of binary operations.
-/

namespace Crystal.Order5.Law7994

def Holds {M : Type} (op : M → M → M) : Prop :=
  ∀ x y z, x = op y (op z (op (op z (op x z)) y))

end Crystal.Order5.Law7994

namespace Crystal.Order5.Law7994

/-- In a carrier of this size any list of seven distinct elements is impossible. -/
def AtMostSix (M : Type) : Prop :=
  ∀ a b c d e f g : M,
    b ≠ a →
    c ≠ a → c ≠ b →
    d ≠ a → d ≠ b → d ≠ c →
    e ≠ a → e ≠ b → e ≠ c → e ≠ d →
    f ≠ a → f ≠ b → f ≠ c → f ≠ d → f ≠ e →
    g ≠ a → g ≠ b → g ≠ c → g ≠ d → g ≠ e → g ≠ f → False

/- When removing a from 0,...,k, replace k by a. -/
private def shrink (k a x : Nat) : Nat := if x = k then a else x

private theorem smaller {k a x : Nat} (ha : a ≤ k) (hx : x ≤ k) (h : x ≠ a) :
    shrink k a x < k := by
  unfold shrink
  split
  next hxk => exact Nat.lt_of_le_of_ne ha (fun e => h (hxk.trans e.symm))
  next hxk => exact Nat.lt_of_le_of_ne hx hxk

private theorem stillApart {k a x y : Nat} (hx : x ≠ a) (hy : y ≠ a) (h : x ≠ y) :
    shrink k a x ≠ shrink k a y := by
  unfold shrink
  split
  next hxk =>
    split
    next hyk => exact False.elim (h (hxk.trans hyk.symm))
    next => exact Ne.symm hy
  next =>
    split
    next => exact hx
    next => exact h

private theorem bound1 {a : Nat}
    (ha : a < 0) : False := Nat.not_lt_zero a ha

private theorem bound2 {a b : Nat}
    (ha : a < 1) (hb : b < 1)
    (ba : b ≠ a) : False :=
  bound1
    (smaller (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hb) ba)

private theorem bound3 {a b c : Nat}
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b) : False :=
  bound2
    (smaller (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hb) ba)
    (smaller (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hc) ca)
    (stillApart ca ba cb)

private theorem bound4 {a b c d : Nat}
    (ha : a < 3) (hb : b < 3) (hc : c < 3) (hd : d < 3)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c) : False :=
  bound3
    (smaller (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hb) ba)
    (smaller (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hc) ca)
    (smaller (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hd) da)
    (stillApart ca ba cb)
    (stillApart da ba db)
    (stillApart da ca dc)

private theorem bound5 {a b c d e : Nat}
    (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4) (he : e < 4)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d) : False :=
  bound4
    (smaller (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hb) ba)
    (smaller (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hc) ca)
    (smaller (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hd) da)
    (smaller (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ he) ea)
    (stillApart ca ba cb)
    (stillApart da ba db)
    (stillApart da ca dc)
    (stillApart ea ba eb)
    (stillApart ea ca ec)
    (stillApart ea da ed)

private theorem bound6 {a b c d e f : Nat}
    (ha : a < 5) (hb : b < 5) (hc : c < 5) (hd : d < 5) (he : e < 5) (hf : f < 5)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e) : False :=
  bound5
    (smaller (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hb) ba)
    (smaller (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hc) ca)
    (smaller (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hd) da)
    (smaller (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ he) ea)
    (smaller (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hf) fa)
    (stillApart ca ba cb)
    (stillApart da ba db)
    (stillApart da ca dc)
    (stillApart ea ba eb)
    (stillApart ea ca ec)
    (stillApart ea da ed)
    (stillApart fa ba fb)
    (stillApart fa ca fc)
    (stillApart fa da fd)
    (stillApart fa ea fe)

private theorem bound7 {a b c d e f g : Nat}
    (ha : a < 6) (hb : b < 6) (hc : c < 6) (hd : d < 6) (he : e < 6) (hf : f < 6) (hg : g < 6)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (ga : g ≠ a) (gb : g ≠ b) (gc : g ≠ c) (gd : g ≠ d) (ge : g ≠ e) (gf : g ≠ f) : False :=
  bound6
    (smaller (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hb) ba)
    (smaller (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hc) ca)
    (smaller (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hd) da)
    (smaller (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ he) ea)
    (smaller (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hf) fa)
    (smaller (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hg) ga)
    (stillApart ca ba cb)
    (stillApart da ba db)
    (stillApart da ca dc)
    (stillApart ea ba eb)
    (stillApart ea ca ec)
    (stillApart ea da ed)
    (stillApart fa ba fb)
    (stillApart fa ca fc)
    (stillApart fa da fd)
    (stillApart fa ea fe)
    (stillApart ga ba gb)
    (stillApart ga ca gc)
    (stillApart ga da gd)
    (stillApart ga ea ge)
    (stillApart ga fa gf)

theorem finAtMostSix {n : Nat} (hn : n ≤ 6) : AtMostSix (Fin n) :=
  fun a b c d e f g
    ba ca cb da db dc ea eb ec ed fa fb fc fd fe ga gb gc gd ge gf =>
  bound7
    (Nat.lt_of_lt_of_le a.isLt hn)
    (Nat.lt_of_lt_of_le b.isLt hn)
    (Nat.lt_of_lt_of_le c.isLt hn)
    (Nat.lt_of_lt_of_le d.isLt hn)
    (Nat.lt_of_lt_of_le e.isLt hn)
    (Nat.lt_of_lt_of_le f.isLt hn)
    (Nat.lt_of_lt_of_le g.isLt hn)
    (fun e => ba (Fin.ext e))
    (fun e => ca (Fin.ext e))
    (fun e => cb (Fin.ext e))
    (fun e => da (Fin.ext e))
    (fun e => db (Fin.ext e))
    (fun e => dc (Fin.ext e))
    (fun e => ea (Fin.ext e))
    (fun e => eb (Fin.ext e))
    (fun e => ec (Fin.ext e))
    (fun e => ed (Fin.ext e))
    (fun e => fa (Fin.ext e))
    (fun e => fb (Fin.ext e))
    (fun e => fc (Fin.ext e))
    (fun e => fd (Fin.ext e))
    (fun e => fe (Fin.ext e))
    (fun e => ga (Fin.ext e))
    (fun e => gb (Fin.ext e))
    (fun e => gc (Fin.ext e))
    (fun e => gd (Fin.ext e))
    (fun e => ge (Fin.ext e))
    (fun e => gf (Fin.ext e))

/-! ## Equational consequences of the law (in every magma)

Each lemma `lᵢ` is obtained by rewriting with earlier lemmas; every step is an explicit instance
(`congrArg` of a previously proved identity), so these proofs are plain terms. -/

section
variable {M : Type} (op : M → M → M)

private theorem consequences
    (h : ∀ x y z : M, x = (op y (op z (op (op z (op x z)) y)))) :
    (∀ x y z : M, z = (op (op x (op y (op (op y z) x))) y)) ∧
    (∀ x : M, x = (op x x)) ∧
    (∀ x y : M, x = (op (op x y) y)) ∧
    (∀ x y : M, (op (op x y) x) = (op x (op y x))) ∧
    (∀ x y : M, (op x (op x (op x y))) = y) :=
  have l1 : ∀ x y z : M, (op (op (op (op x (op y x)) (op z (op x (op y x)))) x) z) = y := fun x y z =>
    calc (op (op (op (op x (op y x)) (op z (op x (op y x)))) x) z)
      _ = (op (op (op (op x (op y x)) (op z (op x (op y x)))) x) (op x (op (op x (op y x)) (op (op (op x (op y x)) (op z (op x (op y x)))) x)))) := congrArg (fun t => (op (op (op (op x (op y x)) (op z (op x (op y x)))) x) t)) (h z x (op x (op y x)))
      _ = y := (h y (op (op (op x (op y x)) (op z (op x (op y x)))) x) x).symm
  have l4 : ∀ x y z w : M, (op x (op y (op (op y z) x))) = (op (op (op w (op z w)) (op y (op w (op z w)))) w) := fun x y z w =>
    calc (op x (op y (op (op y z) x)))
      _ = (op x (op y (op (op y (op (op (op (op w (op z w)) (op y (op w (op z w)))) w) y)) x))) := congrArg (fun t => (op x (op y (op (op y t) x)))) ((l1 w z y).symm)
      _ = (op (op (op w (op z w)) (op y (op w (op z w)))) w) := (h (op (op (op w (op z w)) (op y (op w (op z w)))) w) x y).symm
  have l6 : ∀ x y z : M, (op (op x (op y (op (op y z) x))) y) = z := fun x y z =>
    calc (op (op x (op y (op (op y z) x))) y)
      _ = (op (op (op (op x (op z x)) (op y (op x (op z x)))) x) y) := congrArg (fun t => (op t y)) (l4 x y z x)
      _ = z := l1 x z y
  have l7 : ∀ x y z : M, (op (op x (op y z)) y) = (op x (op (op x z) y)) := fun x y z =>
    calc (op (op x (op y z)) y)
      _ = (op (op x (op y (op (op y (op x (op (op x z) y))) x))) y) := congrArg (fun t => (op (op x (op y t)) y)) ((l6 y x z).symm)
      _ = (op x (op (op x z) y)) := l6 x y (op x (op (op x z) y))
  have l8 : ∀ x y : M, (op x (op y (op y (op (op y y) x)))) = x := fun x y =>
    calc (op x (op y (op y (op (op y y) x))))
      _ = (op x (op y (op (op y (op x y)) x))) := congrArg (fun t => (op x (op y t))) ((l7 y x y).symm)
      _ = x := (h x x y).symm
  have l9 : ∀ x y z : M, (op x (op (op y (op x (op z y))) x)) = z := fun x y z =>
    calc (op x (op (op y (op x (op z y))) x))
      _ = (op x (op y (op (op y (op z y)) x))) := congrArg (fun t => (op x t)) (l7 y x (op z y))
      _ = z := (h z x y).symm
  have l10 : ∀ x y : M, (op (op x y) x) = (op x (op y x)) := fun x y =>
    calc (op (op x y) x)
      _ = (op (op x (op x (op (op x (op x (op y x))) x))) x) := congrArg (fun t => (op (op x t) x)) ((l9 x x y).symm)
      _ = (op x (op y x)) := l6 x x (op x (op y x))
  have l14 : ∀ x y : M, (op x (op x (op x (op (op y x) x)))) = y := fun x y =>
    calc (op x (op x (op x (op (op y x) x))))
      _ = (op x (op x (op (op x (op y x)) x))) := congrArg (fun t => (op x (op x t))) ((l10 x (op y x)).symm)
      _ = y := (h y x x).symm
  have l15 : ∀ x : M, (op x (op x (op x (op x (op x x))))) = x := fun x =>
    calc (op x (op x (op x (op x (op x x)))))
      _ = (op x (op x (op x (op (op x x) x)))) := congrArg (fun t => (op x (op x (op x t)))) ((l10 x x).symm)
      _ = x := l8 x x
  have l17 : ∀ x y z : M, (op x (op (op (op (op y (op z y)) x) z) x)) = y := fun x y z =>
    calc (op x (op (op (op (op y (op z y)) x) z) x))
      _ = (op x (op (op (op (op y (op z y)) x) (op x (op y (op (op y (op z y)) x)))) x)) := congrArg (fun t => (op x (op (op (op (op y (op z y)) x) t) x))) (h z x y)
      _ = y := l9 x (op (op y (op z y)) x) y
  have l18 : ∀ x y : M, (op x (op x y)) = (op (op y (op x y)) x) := fun x y =>
    calc (op x (op x y))
      _ = (op x (op x (op x (op (op (op (op y (op x y)) x) x) x)))) := congrArg (fun t => (op x (op x t))) ((l17 x y x).symm)
      _ = (op (op y (op x y)) x) := l14 x (op (op y (op x y)) x)
  have l20 : ∀ x y : M, (op x (op y (op x (op x y)))) = x := fun x y =>
    calc (op x (op y (op x (op x y))))
      _ = (op x (op y (op (op y (op x y)) x))) := congrArg (fun t => (op x (op y t))) (l18 x y)
      _ = x := (h x x y).symm
  have l21 : ∀ x : M, (op x x) = x := fun x =>
    calc (op x x)
      _ = (op x (op x (op x (op x (op x x))))) := congrArg (fun t => (op x t)) ((l20 x x).symm)
      _ = x := l15 x
  have l27 : ∀ x y : M, (op x (op x (op x y))) = y := fun x y =>
    calc (op x (op x (op x y)))
      _ = (op x (op (op y (op x y)) x)) := congrArg (fun t => (op x t)) (l18 x y)
      _ = (op x (op (op y (op x (op y y))) x)) := congrArg (fun t => (op x (op (op y (op x t)) x))) ((l21 y).symm)
      _ = y := l9 x y y
  have l29 : ∀ x y : M, x = (op (op x y) y) := fun x y =>
    calc x
      _ = (op y (op y (op y (op (op x y) y)))) := (l14 y x).symm
      _ = (op (op x y) y) := l27 y (op (op x y) y)

  ⟨fun x y z => (l6 x y z).symm, fun x => (l21 x).symm, l29, l10, l27⟩

theorem law7994_rot (h : Holds op) :
    ∀ x y z : M, z = (op (op x (op y (op (op y z) x))) y) := (consequences op h).1

theorem law7994_idempotent (h : Holds op) : ∀ x : M, x = (op x x) :=
  (consequences op h).2.1

theorem law7994_law26 (h : Holds op) : ∀ x y : M, x = (op (op x y) y) :=
  (consequences op h).2.2.1

theorem commute (h : Holds op) : ∀ x y : M, (op (op x y) x) = (op x (op y x)) :=
  (consequences op h).2.2.2.1

theorem period (h : Holds op) : ∀ x y : M, (op x (op x (op x y))) = y :=
  (consequences op h).2.2.2.2

/-- Right cancellation, directly from the law. -/
theorem right_cancel (h : ∀ x y z : M, x = (op y (op z (op (op z (op x z)) y)))) :
    ∀ a b c : M, (op b a) = (op c a) → b = c := fun a b c e =>
  (h b a a).trans ((congrArg (fun t => (op a (op a (op (op a t) a)))) e).trans (h c a a).symm)

/-- Left cancellation, from the rotated law. -/
theorem left_cancel (hrot : ∀ x y z : M, z = (op (op x (op y (op (op y z) x))) y)) :
    ∀ a b c : M, (op a b) = (op a c) → b = c := fun a b c e =>
  (hrot a a b).trans ((congrArg (fun t => (op (op a (op a (op t a))) a)) e).trans (hrot a a c).symm)

end

/-- A point, a left orbit of length three and its disjoint reflected copy. -/
theorem seven_distinct {M : Type} {op : M → M → M} (H : Holds op)
    (a b : M) (ba : b ≠ a) (limit : AtMostSix M) : False := by
  let L : M → M := op a
  let R : M → M := fun t => op t a
  have LR (t : M) : R (L t) = L (R t) := commute op H a t
  have L3 (t : M) : L (L (L t)) = t := period op H a t
  have R2 (t : M) : R (R t) = t := (law7994_law26 op H t a).symm
  have idp (t : M) : op t t = t := (law7994_idempotent op H t).symm
  have lc := left_cancel op (law7994_rot op H)
  have rc := right_cancel op H
  have naL {x : M} (h : x ≠ a) : L x ≠ a :=
    fun e => h (lc a x a (e.trans (idp a).symm))
  have naR {x : M} (h : x ≠ a) : R x ≠ a :=
    fun e => h (rc a x a (e.trans (idp a).symm))
  have moveL {x : M} (h : x ≠ a) : L x ≠ x :=
    fun e => h (rc x x a ((idp x).trans e.symm))
  have moveR {x : M} (h : x ≠ a) : R x ≠ x :=
    fun e => h (lc x x a ((idp x).trans e.symm))
  have far {x : M} (h : x ≠ a) : R x ≠ L x := by
    intro e
    have e2 : x = L (L x) :=
      (R2 x).symm.trans ((congrArg R e).trans ((LR x).trans (congrArg L e)))
    exact moveL h ((congrArg L e2).trans (L3 x))
  have away {x : M} (h : x ≠ a) : R (L x) ≠ x :=
    fun e => far h ((congrArg R e).symm.trans (R2 (L x)))
  have separate {x y : M} (h : x ≠ y) : R x ≠ R y :=
    fun e => h (rc a x y e)
  let c := L b
  let d := L c
  have ca : c ≠ a := naL ba
  have da : d ≠ a := naL ca
  have cb : c ≠ b := moveL ba
  have dc : d ≠ c := moveL ca
  have db : d ≠ b := fun e => moveL da ((L3 b).trans e.symm)
  exact limit a b c d (R b) (R c) (R d)
    ba ca cb da db dc
    (naR ba) (moveR ba) (far ba) (fun e => away da ((congrArg R (L3 b)).trans e))
    (naR ca) (away ba) (moveR ca) (far ca) (separate cb)
    (naR da) (fun e => far da (e.trans (L3 b).symm)) (away ca) (moveR da)
    (separate db) (separate dc)

theorem no_model {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 6) :
    ¬ ∃ op : Fin n → Fin n → Fin n, Holds op :=
  fun ⟨_, h⟩ => seven_distinct h
    ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) lo⟩ ⟨1, lo⟩
    (fun e => (by decide : (1 : Nat) ≠ 0) (congrArg Fin.val e)) (finAtMostSix hi)

theorem no_model_2 : ¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G y (G z (G (G z (G x z)) y)) :=
  no_model (by decide) (by decide)

theorem no_model_3 : ¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G y (G z (G (G z (G x z)) y)) :=
  no_model (by decide) (by decide)

theorem no_model_4 : ¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G y (G z (G (G z (G x z)) y)) :=
  no_model (by decide) (by decide)

theorem no_model_5 : ¬ ∃ G : Fin 5 → Fin 5 → Fin 5, ∀ x y z : Fin 5, x = G y (G z (G (G z (G x z)) y)) :=
  no_model (by decide) (by decide)

theorem no_model_6 : ¬ ∃ G : Fin 6 → Fin 6 → Fin 6, ∀ x y z : Fin 6, x = G y (G z (G (G z (G x z)) y)) :=
  no_model (by decide) (by decide)

/-- The operation `x ◇ y = 6 x + 2 y (mod 7)` on `Fin 7`. -/
def mul (x y : Fin 7) : Fin 7 := ⟨(6 * x.val + 2 * y.val) % 7, Nat.mod_lt _ (by decide)⟩

/-- The model satisfies law 7994. -/
theorem model_law7994 : ∀ x y z : Fin 7, x = (mul y (mul z (mul (mul z (mul x z)) y))) := by decide +kernel

/-- The model violates the trivial law `x = y` (at `(0, 1)`). -/
theorem model_not_trivial : (⟨0, by decide⟩ : Fin 7) ≠ (⟨1, by decide⟩ : Fin 7) := by decide

/-- **Law 7994 does not imply the trivial law `x = y`.** -/
theorem law7994_not_implies_trivial :
    ¬ ∀ (M : Type) (op : M → M → M), (∀ x y z : M, x = (op y (op z (op (op z (op x z)) y)))) → ∀ x y : M, x = y :=
  fun H => model_not_trivial (H (Fin 7) mul model_law7994 (⟨0, by decide⟩ : Fin 7) (⟨1, by decide⟩ : Fin 7))

/-- The model violates commutativity (at `(0, 1)`). -/
theorem model_not_commutative : (mul (⟨0, by decide⟩ : Fin 7) (⟨1, by decide⟩ : Fin 7)) ≠ (mul (⟨1, by decide⟩ : Fin 7) (⟨0, by decide⟩ : Fin 7)) := by decide

/-- **Law 7994 does not imply commutativity.** -/
theorem law7994_not_implies_commutative :
    ¬ ∀ (M : Type) (op : M → M → M), (∀ x y z : M, x = (op y (op z (op (op z (op x z)) y)))) → ∀ x y : M, (op x y) = (op y x) :=
  fun H => model_not_commutative (H (Fin 7) mul model_law7994 (⟨0, by decide⟩ : Fin 7) (⟨1, by decide⟩ : Fin 7))

/-- The model violates associativity (at `(0, 0, 1)`). -/
theorem model_not_associative : (mul (⟨0, by decide⟩ : Fin 7) (mul (⟨0, by decide⟩ : Fin 7) (⟨1, by decide⟩ : Fin 7))) ≠ (mul (mul (⟨0, by decide⟩ : Fin 7) (⟨0, by decide⟩ : Fin 7)) (⟨1, by decide⟩ : Fin 7)) := by decide

/-- **Law 7994 does not imply associativity.** -/
theorem law7994_not_implies_associative :
    ¬ ∀ (M : Type) (op : M → M → M), (∀ x y z : M, x = (op y (op z (op (op z (op x z)) y)))) → ∀ x y z : M, (op x (op y z)) = (op (op x y) z) :=
  fun H => model_not_associative (H (Fin 7) mul model_law7994 (⟨0, by decide⟩ : Fin 7) (⟨0, by decide⟩ : Fin 7) (⟨1, by decide⟩ : Fin 7))

theorem model_law : ∀ x y z : Fin 7, x = mul y (mul z (mul (mul z (mul x z)) y)) :=
  model_law7994

theorem summary :
    (∃ G : Fin 7 → Fin 7 → Fin 7, ∀ x y z : Fin 7, x = G y (G z (G (G z (G x z)) y))) ∧
    (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G y (G z (G (G z (G x z)) y))) ∧
    (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G y (G z (G (G z (G x z)) y))) ∧
    (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G y (G z (G (G z (G x z)) y))) ∧
    (¬ ∃ G : Fin 5 → Fin 5 → Fin 5, ∀ x y z : Fin 5, x = G y (G z (G (G z (G x z)) y))) ∧
    (¬ ∃ G : Fin 6 → Fin 6 → Fin 6, ∀ x y z : Fin 6, x = G y (G z (G (G z (G x z)) y))) :=
  ⟨⟨mul, model_law⟩, no_model_2, no_model_3, no_model_4, no_model_5, no_model_6⟩

end Crystal.Order5.Law7994

namespace Crystal.Order5

/-- Standalone implication: every magma obeying law 7994 is idempotent. -/
theorem law7994_idempotent {M : Type} (op : M → M → M)
    (h : ∀ x y z : M, x = op y (op z (op (op z (op x z)) y))) :
    ∀ x : M, x = op x x := Law7994.law7994_idempotent op h

end Crystal.Order5
