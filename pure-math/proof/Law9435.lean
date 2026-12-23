set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

/-!
# A smallest nontrivial model of an order-five identity

Law 9435 denotes x = y · ((y · x) · (x · (x · y))).  The labels identify this
formula in the accompanying enumeration.  No other magma laws are assumed.

The lower bound deals with *arbitrary* binary operations.  Each left translation
has a right inverse given by the law.  On at most six elements this yields
cancellation.  We propagate equations in both directions.  When a product
has no known value, we try each named element and then the product itself
as a fresh element distinct from all the others.  The last case is impossible
as soon as six names have been introduced.  The resulting case tree below
consists entirely of direct proofs.  The upper bound uses a seven-element table.
-/

namespace Crystal.Order5.Law9435

def Holds {M : Type} (op : M → M → M) : Prop :=
  ∀ x y, x = op y (op (op y x) (op x (op x y)))

end Crystal.Order5.Law9435

set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
namespace Crystal.Order5.Law9435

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

/-- If reversing once and then going forward fixes every point, the other
order fixes every point too. Otherwise the backward orbit has seven distinct points. -/
private theorem twoSided {M : Type} [DecidableEq M] (h : AtMostSix M)
    (L R : M → M) (H : ∀ x, L (R x) = x) (v : M) : R (L v) = v := by
  apply Decidable.byContradiction
  intro hn
  have off : ∀ t, R t ≠ v := fun t e => hn
    (calc R (L v) = R (L (R t)) := congrArg (fun z => R (L z)) e.symm
          _ = R t := congrArg R (H t)
          _ = v := e)
  have step : ∀ {x y}, x ≠ y → R x ≠ R y :=
    fun {x y} d e => d ((H x).symm.trans ((congrArg L e).trans (H y)))
  let v1 := R v
  let v2 := R v1
  let v3 := R v2
  let v4 := R v3
  let v5 := R v4
  let v6 := R v5
  exact h v v1 v2 v3 v4 v5 v6
    (off _)
    (off _) (step (off _))
    (off _) (step (off _)) (step (step (off _)))
    (off _) (step (off _)) (step (step (off _))) (step (step (step (off _))))
    (off _) (step (off _)) (step (step (off _))) (step (step (step (off _)))) (step (step (step (step (off _)))))
    (off _) (step (off _)) (step (step (off _))) (step (step (step (off _)))) (step (step (step (step (off _))))) (step (step (step (step (step (off _))))))

private structure Facts {M : Type} (op : M → M → M) : Prop where
  law : Holds op
  inj : ∀ {y x z}, op y x = op y z → x = z
  six : AtMostSix M

private theorem factsOf {M : Type} [DecidableEq M] {op : M → M → M}
    (h : AtMostSix M) (H : Holds op) : Facts op := by
  let R (y x : M) := op (op y x) (op x (op x y))
  have inv (y : M) := twoSided h (op y) (R y) (fun x => (H x y).symm)
  exact ⟨H, fun {y x z} e => (inv y x).symm.trans ((congrArg (R y) e).trans (inv y z)), h⟩

/- Given y·x = u, the law says y·(u·(x·(x·y))) = x. Run the chain
   y ↦ a ↦ b ↦ d ↦ x either forwards or backwards. -/
section Consequences

variable {M : Type} {op : M → M → M} {x y z a b u d : M}

private theorem nextD (w : Facts op) (yu : op y x = u) (xa : op x y = a)
    (xb : op x a = b) (ud : op u b = d) : op y d = x := by
  have h := (w.law x y).symm
  rw [yu, xa, xb, ud] at h
  exact h

private theorem nextB (w : Facts op) (yu : op y x = u) (xa : op x y = a)
    (xb : op x a = b) (yd : op y d = x) : op u b = d :=
  w.inj ((nextD w yu xa xb rfl).trans yd.symm)

private theorem nextA (w : Facts op) (yu : op y x = u) (yd : op y d = x)
    (ud : op u b = d) (xa : op x y = a) : op x a = b :=
  w.inj ((nextB w yu xa rfl yd).trans ud.symm)

private theorem nextX (w : Facts op) (yu : op y x = u) (yd : op y d = x)
    (ud : op u b = d) (xb : op x a = b) : op x y = a :=
  w.inj ((nextA w yu yd ud rfl).trans xb.symm)

private theorem clash (e : y ≠ z) (h : x = y) (h' : x = z) : False := e (h.symm.trans h')

private theorem repeatRow (w : Facts op) (e : y ≠ z)
    (h : op x y = a) (h' : op x z = a) : False := e (w.inj (h.trans h'.symm))

private theorem fixed (w : Facts op) (diag : ∀ t, op t t = t)
    (e : y ≠ x) (h : op y x = x) : False :=
  have h₃ : op x (op x (op x y)) = x := nextB w h rfl rfl h
  have h₂ : op x (op x y) = x := w.inj (h₃.trans (diag x).symm)
  have h₁ : op x y = x := w.inj (h₂.trans (diag x).symm)
  e (w.inj (h₁.trans (diag x).symm))

end Consequences

/- The final argument of each case rule covers every unnamed value.
   A branch refuting z = a is exactly a proof of z ≠ a. -/
private theorem split2 {M : Type} (a b z : M)
    (pa : z ≠ a) (pb : z ≠ b)
    (fresh : ∀ t, t ≠ a → t ≠ b → z = t → False) : False :=
  fresh z pa pb rfl

private theorem split3 {M : Type} (a b c z : M)
    (pa : z ≠ a) (pb : z ≠ b) (pc : z ≠ c)
    (fresh : ∀ t, t ≠ a → t ≠ b → t ≠ c → z = t → False) : False :=
  fresh z pa pb pc rfl

private theorem split4 {M : Type} (a b c d z : M)
    (pa : z ≠ a) (pb : z ≠ b) (pc : z ≠ c) (pd : z ≠ d)
    (fresh : ∀ t, t ≠ a → t ≠ b → t ≠ c → t ≠ d → z = t → False) : False :=
  fresh z pa pb pc pd rfl

private theorem split5 {M : Type} (a b c d e z : M)
    (pa : z ≠ a) (pb : z ≠ b) (pc : z ≠ c) (pd : z ≠ d) (pe : z ≠ e)
    (fresh : ∀ t, t ≠ a → t ≠ b → t ≠ c → t ≠ d → t ≠ e → z = t → False) : False :=
  fresh z pa pb pc pd pe rfl

/- If a·a differs from a, assign it the name b. -/

private theorem nonDiagonal7 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hbc : op b c = c) (hca : op c a = d) (hcb : op c b = e) (hcd : op c d = a)
    (hcf : op c f = c) : False :=
  have hce := nextA w hbc hbc hcf hcb
  w.six a b c d e f (op c c) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hcc => repeatRow w (Ne.symm dc) hcc hcd)
    (fun hcc =>
      have hec := nextB w hcb hbc hbc hcc
      repeatRow w (Ne.symm cb) (nextD w hec hce hcf hcc) hec)
    (fun hcc => repeatRow w (Ne.symm fc) hcc hcf)
    (fun hcc => repeatRow w ca hcc hca)
    (fun hcc => repeatRow w cb hcc hcb)
    (fun hcc => repeatRow w (Ne.symm ec) hcc hce)

private theorem nonDiagonal6 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hbc : op b c = c) (hca : op c a = d) (hcd : op c d = a) (hdc : op d c = e)
    (hde : op d e = c) (hed : op e d = e) (hee : op e e = f) : False :=
  have hcf := nextB w hde hed hee hdc
  w.six a b c d e f (op c b) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hcb => repeatRow w (Ne.symm db) hcb hcd)
    (fun hcb => repeatRow w cb (nextD w hcb hbc hbc hbc) hcb)
    (fun hcb => repeatRow w (Ne.symm fb) hcb hcf)
    (fun hcb => repeatRow w ba hcb hca)
    (fun hcb =>
      nonDiagonal7 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hbc hca hcb hcd hcf)
    (fun hcb => repeatRow w (Ne.symm fc) (nextB w hbc hcb hcf hbc) hcf)

private theorem nonDiagonal5 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = a) (hbc : op b c = c)
    (hca : op c a = d) (hcd : op c d = a) (hdc : op d c = e) : False :=
  have hde := nextA w hcd hca hac hdc
  have hed := nextB w hdc hcd hca hde
  split5 a b c d e (op e e)
    (fun hee => repeatRow w dc (nextD w hde hed hee hca) hdc)
    (fun hee =>
      have heb := nextD w hed hde hdc hee
      have hbd := nextB w hee hee heb hed
      repeatRow w (Ne.symm da) (nextX w hab haa hcd hbd) hbd)
    (fun hee =>
      have hec := nextD w hed hde hdc hee
      repeatRow w (Ne.symm da) (nextD w hee hee hec hcd) hed)
    (fun hee => clash (Ne.symm ed) (nextD w hed hde hdc hee) hed)
    (fun hee => repeatRow w ed hee hed)
    (fun f fa fb fc fd fe hee =>
      nonDiagonal6 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hbc hca hcd hdc hde hed hee)

private theorem nonDiagonal4 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = a) (hbc : op b c = c)
    (hca : op c a = d) : False :=
  have hcd := nextA w hac hab haa hca
  have hdb := nextB w hca hac haa hcd
  split4 a b c d (op d c)
    (fun hdc =>
      have hda := nextA w hcd hca hac hdc
      repeatRow w dc (nextB w hdc hcd hca hda) hac)
    (fun hdc => repeatRow w dc (nextB w hcd hdc hdb hca) hac)
    (fun hdc => repeatRow w (Ne.symm ca) (nextD w hdc hcd hca hcd) hdc)
    (fun hdc => repeatRow w cb hdc hdb)
    (fun e ea eb ec ed hdc => nonDiagonal5 w a b c d e ba ca cb da db dc ea eb ec ed haa hab hac hbc hca hcd hdc)

private theorem nonDiagonal3 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) (hbc : op b c = c) : False :=
  have hac := nextD w haa haa hab hbc
  split3 a b c (op c a)
    (fun hca => repeatRow w ca (nextD w hca hac haa hab) hca)
    (fun hca =>
      have hcb := nextA w hac hab haa hca
      repeatRow w (Ne.symm ca) (nextD w hbc hcb hca hcb) hbc)
    (fun hca =>
      have hcc := nextA w hac hab haa hca
      repeatRow w ba (nextX w hbc hbc hca hcc) hca)
    (fun d da db dc hca => nonDiagonal4 w a b c d ba ca cb da db dc haa hab hac hbc hca)

private theorem nonDiagonal14 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = d) (had : op a d = a) (hbc : op b c = d)
    (hbd : op b d = f) (hbe : op b e = c) (hbf : op b f = a) (hca : op c a = f)
    (hce : op c e = a) : False :=
  have hfa := nextB w hca hac had hce
  w.six a b c d e f (op c f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hcf => repeatRow w fe hcf hce)
    (fun hcf =>
      have hdb := nextB w hac hca hcf hab
      repeatRow w (Ne.symm ba) (nextX w had hac hab hdb) hdb)
    (fun hcf =>
      have hdc := nextB w hac hca hcf hab
      have hda := nextX w had hac hab hdc
      repeatRow w (Ne.symm ed) (nextX w hdc hda hbf hca) hce)
    (fun hcf =>
      have hdd := nextB w hac hca hcf hab
      have hda := nextX w had hac hab hdd
      have hdb := nextA w hdd hda hbf hdd
      repeatRow w ed (nextD w hdb hbd hbf hfa) hdd)
    (fun hcf =>
      have hde := nextB w hac hca hcf hab
      have hda := nextX w had hac hab hde
      repeatRow w (Ne.symm fb) (nextX w hbc hbe hda hce) hcf)
    (fun hcf => repeatRow w fa hcf hca)

private theorem nonDiagonal13 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = d) (had : op a d = a) (hba : op b a = b)
    (hbb : op b b = e) (hbc : op b c = d) (hbd : op b d = f) (hbe : op b e = c)
    (hbf : op b f = a) (hce : op c e = a) : False :=
  have hec := nextB w hbb hbb hbe hba
  w.six a b c d e f (op c a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hca => repeatRow w (Ne.symm ea) hca hce)
    (fun hca => repeatRow w (Ne.symm eb) (nextD w hca hac had hba) hce)
    (fun hca => repeatRow w (Ne.symm ec) (nextD w hca hac had hca) hce)
    (fun hca =>
      have hda := nextB w hca hac had hce
      have hcb := nextX w hbc hbe hda hce
      have hea := nextD w hec hce hca had
      repeatRow w db (nextD w hce hec hea hac) hcb)
    (fun hca =>
      have hda := nextB w hac hca hce hab
      repeatRow w ba (nextA w had hac hab hda) hda)
    (fun hca =>
      nonDiagonal14 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had hbc hbd hbe hbf hca hce)

private theorem nonDiagonal12 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = d) (had : op a d = a) (hba : op b a = b)
    (hbb : op b b = e) (hbc : op b c = d) (hbd : op b d = f) (hce : op c e = a) : False :=
  have hbf := nextD w hba hab hac hbd
  w.six a b c d e f (op b e) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbe => repeatRow w (Ne.symm fe) hbe hbf)
    (fun hbe => repeatRow w ea hbe hba)
    (fun hbe =>
      nonDiagonal13 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had hba hbb hbc hbd hbe hbf hce)
    (fun hbe => repeatRow w ec hbe hbc)
    (fun hbe => repeatRow w eb hbe hbb)
    (fun hbe => repeatRow w ed hbe hbd)

private theorem nonDiagonal11 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (had : op a d = a)
    (hba : op b a = b) (hbb : op b b = e) (hbc : op b c = d) : False :=
  have hce := nextB w hab hba hbb haa
  split5 a b c d e (op b d)
    (fun hbd => clash (Ne.symm ba) (nextD w hba hab hac hbd) hba)
    (fun hbd => repeatRow w da hbd hba)
    (fun hbd => clash (Ne.symm da) (nextD w hba hab hac hbd) hbc)
    (fun hbd => repeatRow w dc hbd hbc)
    (fun hbd => repeatRow w db hbd hbb)
    (fun f fa fb fc fd fe hbd =>
      nonDiagonal12 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had hba hbb hbc hbd hce)

private theorem nonDiagonal10 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (had : op a d = a)
    (hba : op b a = b) (hbc : op b c = d) : False :=
  split4 a b c d (op b b)
    (fun hbb => repeatRow w da (nextB w hba hab hac hbb) hba)
    (fun hbb => repeatRow w ba hbb hba)
    (fun hbb =>
      have hcc := nextB w hab hba hbb haa
      repeatRow w dc (nextB w hbb hbb hbc hba) hcc)
    (fun hbb => repeatRow w (Ne.symm cb) hbb hbc)
    (fun e ea eb ec ed hbb => nonDiagonal11 w a b c d e ba ca cb da db dc ea eb ec ed haa hab hac had hba hbb hbc)

private theorem nonDiagonal17 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (had : op a d = a)
    (hba : op b a = e) (hbc : op b c = d) (hed : op e d = d) : False :=
  have hbd := nextD w hba hab hac hed
  split5 a b c d e (op d a)
    (fun hda => repeatRow w ca (nextD w hda had haa hab) hda)
    (fun hda => repeatRow w ba (nextA w had hac hab hda) hda)
    (fun hda =>
      have hdc := nextA w had hac hab hda
      repeatRow w ba (nextX w hbd hbc hab hdc) hda)
    (fun hda =>
      have hdd := nextA w had hac hab hda
      repeatRow w ba (nextX w hbd hbc hab hdd) hda)
    (fun hda =>
      have hde := nextA w had hac hab hda
      repeatRow w ba (nextX w hbd hbc hab hde) hda)
    (fun _ _ _ _ _ _ hda =>
      have hdf := nextA w had hac hab hda
      repeatRow w ba (nextX w hbd hbc hab hdf) hda)

private theorem nonDiagonal21 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (had : op a d = a)
    (hae : op a e = e) (hba : op b a = e) (hbc : op b c = d) (hbf : op b f = a)
    (hca : op c a = e) (hda : op d a = c) (hdc : op d c = b) (hed : op e d = f) : False :=
  have hce := nextA w hac hab hdc hca
  w.six a b c d e f (op b e) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbe => repeatRow w (Ne.symm fe) hbe hbf)
    (fun hbe =>
      have hcb := nextB w hab hba hbe haa
      clash (Ne.symm ca) (nextD w hda had haa hcb) hda)
    (fun hbe =>
      have hcc := nextB w hab hba hbe haa
      have hea := nextB w hca hac had hcc
      have hec := nextD w hea hae hae hce
      repeatRow w ba (nextD w hec hce hcc haa) hea)
    (fun hbe => repeatRow w ec hbe hbc)
    (fun hbe => repeatRow w ea hbe hba)
    (fun hbe =>
      have hcf := nextB w hab hba hbe haa
      repeatRow w (Ne.symm da) (nextB w hca hac had hcf) hed)

private theorem nonDiagonal20 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (had : op a d = a)
    (hae : op a e = e) (hba : op b a = e) (hbc : op b c = d) (hbf : op b f = a)
    (hda : op d a = c) (hed : op e d = f) : False :=
  have hdc := nextA w had hac hab hda
  w.six a b c d e f (op c a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hca => repeatRow w ba (nextD w hca hac had haa) hca)
    (fun hca =>
      have hce := nextD w hca hac had hba
      repeatRow w ea (nextA w hab haa hce hba) hba)
    (fun hca =>
      have hcc := nextD w hca hac had hca
      clash (Ne.symm dc) (nextD w hac hca hcc hda) hac)
    (fun hca =>
      have hcc := nextD w hca hac had hda
      clash (Ne.symm dc) (nextD w hcc hcc hca had) hca)
    (fun hca =>
      nonDiagonal21 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae hba hbc hbf hca hda hdc hed)
    (fun hca =>
      have hcd := nextX w hdc hda hbf hca
      repeatRow w ec (nextA w hab haa hcd hba) hbc)

private theorem nonDiagonal22 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (had : op a d = a)
    (hba : op b a = e) (hbc : op b c = d) (hbf : op b f = a) (hda : op d a = d) : False :=
  have hdd := nextA w had hac hab hda
  have hdb := nextA w hdd hda hbf hdd
  have hdf := nextD w hda had haa hdb
  w.six a b c d e f (op b d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbd => repeatRow w (Ne.symm fd) hbd hbf)
    (fun hbd => repeatRow w ec (nextD w hbd hdb hdf hba) hbc)
    (fun hbd =>
      have hfd := nextB w hdb hbd hbc hdd
      repeatRow w (Ne.symm db) (nextD w hfd hdf hda hdd) hfd)
    (fun hbd => repeatRow w dc hbd hbc)
    (fun hbd => repeatRow w da hbd hba)
    (fun hbd =>
      have hfa := nextB w hdb hbd hbf hdd
      clash (Ne.symm fd) (nextD w hbd hdb hdf hfa) hbd)

private theorem nonDiagonal23 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (had : op a d = a)
    (hae : op a e = e) (haf : op a f = f) (hba : op b a = e) (hbf : op b f = a)
    (hda : op d a = f) : False :=
  have hdf := nextA w had hac hab hda
  w.six a b c d e f (op f d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hfd =>
      have hfa := nextA w hdf hda hbf hfd
      have hff := nextB w hfa haf haf hfd
      repeatRow w ba (nextA w hfd hff haf hdf) hda)
    (fun hfd =>
      have hfb := nextA w hdf hda hbf hfd
      clash (Ne.symm ba) (nextD w hda had haa hfb) hdf)
    (fun hfd =>
      have hfc := nextA w hdf hda hbf hfd
      have hfa := nextX w haf haf hfc hfd
      have hfb := nextD w hfa haf haf hdf
      clash fe (nextD w hbf hfb hfa had) hba)
    (fun hfd => repeatRow w (Ne.symm fd) (nextB w hdf hfd hfd hda) hbf)
    (fun hfd =>
      have hfe := nextA w hdf hda hbf hfd
      have hfa := nextX w haf haf hfe hfd
      have hfb := nextD w hfa haf haf hdf
      clash (Ne.symm fb) (nextD w hfb hbf hba hae) hfe)
    (fun hfd => repeatRow w fd (nextA w hdf hda hbf hfd) hfd)

private theorem nonDiagonal19 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (had : op a d = a)
    (hae : op a e = e) (haf : op a f = f) (hba : op b a = e) (hbc : op b c = d)
    (hbf : op b f = a) (hed : op e d = f) : False :=
  w.six a b c d e f (op d a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hda => repeatRow w ca (nextD w hda had haa hab) hda)
    (fun hda => repeatRow w ba (nextA w had hac hab hda) hda)
    (fun hda =>
      nonDiagonal20 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae hba hbc hbf hda hed)
    (fun hda =>
      nonDiagonal22 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hba hbc hbf hda)
    (fun hda =>
      have hde := nextA w had hac hab hda
      repeatRow w fd (nextA w hde hda hbf hed) hed)
    (fun hda =>
      nonDiagonal23 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hba hbf hda)

private theorem nonDiagonal18 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (had : op a d = a)
    (hae : op a e = e) (hba : op b a = e) (hbc : op b c = d) (hed : op e d = f) : False :=
  have hbf := nextD w hba hab hac hed
  w.six a b c d e f (op a f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun haf => repeatRow w fd haf had)
    (fun haf => repeatRow w fa haf haa)
    (fun haf => repeatRow w fb haf hab)
    (fun haf => repeatRow w fc haf hac)
    (fun haf => repeatRow w fe haf hae)
    (fun haf =>
      nonDiagonal19 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hba hbc hbf hed)

private theorem nonDiagonal16 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (had : op a d = a)
    (hae : op a e = e) (hba : op b a = e) (hbc : op b c = d) : False :=
  split5 a b c d e (op e d)
    (fun hed => clash (Ne.symm ea) (nextD w hba hab hac hed) hba)
    (fun hed =>
      have hbb := nextD w hba hab hac hed
      have hbe := nextD w hbb hbb hba hae
      have heb := nextX w hbe hba hbb hed
      have hda := nextB w heb hbe hbb hed
      have hdd := nextA w had hac hab hda
      repeatRow w (Ne.symm db) (nextA w hdd hda hbb hdd) hdd)
    (fun hed => clash (Ne.symm da) (nextD w hba hab hac hed) hbc)
    (fun hed => nonDiagonal17 w a b c d e ba ca haa hab hac had hba hbc hed)
    (fun hed =>
      have hbe := nextD w hba hab hac hed
      have hca := nextB w hab hba hbe haa
      have hda := nextB w hac hca hca hab
      repeatRow w ba (nextA w had hac hab hda) hda)
    (fun f fa fb fc fd fe hed =>
      nonDiagonal18 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae hba hbc hed)

private theorem nonDiagonal28 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hac : op a c = d) (had : op a d = a) (hba : op b a = e)
    (hbb : op b b = a) (hbc : op b c = d) (hbe : op b e = c) (hbf : op b f = b)
    (hca : op c a = f) (hcc : op c c = a) : False :=
  have hfa := nextB w hca hac had hcc
  w.six a b c d e f (op b d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbd => repeatRow w db hbd hbb)
    (fun hbd => repeatRow w (Ne.symm fd) hbd hbf)
    (fun hbd => repeatRow w (Ne.symm ed) hbd hbe)
    (fun hbd => repeatRow w dc hbd hbc)
    (fun hbd => repeatRow w da hbd hba)
    (fun hbd =>
      have hfb := nextX w hbf hbd hbc hfa
      clash ba (nextD w hfb hbf hbb haa) hfb)

private theorem nonDiagonal27 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (had : op a d = a)
    (hba : op b a = e) (hbb : op b b = a) (hbc : op b c = d) (hbe : op b e = c)
    (hbf : op b f = b) : False :=
  have hcc := nextB w hab hba hbe haa
  w.six a b c d e f (op c a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hca => repeatRow w (Ne.symm ca) hca hcc)
    (fun hca => repeatRow w ec (nextD w hca hac had hba) hcc)
    (fun hca => repeatRow w da (nextD w hcc hcc hca hac) hca)
    (fun hca => clash (Ne.symm dc) (nextD w hcc hcc hca had) hca)
    (fun hca =>
      have hea := nextB w hca hac had hcc
      have heb := nextX w hbe hba hcc hea
      clash (Ne.symm cb) (nextD w heb hbe hbc had) hea)
    (fun hca =>
      nonDiagonal28 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hac had hba hbb hbc hbe hbf hca hcc)

private theorem nonDiagonal31 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = d) (had : op a d = a) (hba : op b a = e)
    (hbb : op b b = a) (hbe : op b e = f) (hbf : op b f = b) (hca : op c a = d)
    (hcf : op c f = a) (hed : op e d = b) : False :=
  have hda := nextB w hca hac had hcf
  have hdf := nextA w had hac hab hda
  w.six a b c d e f (op e b) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun heb => repeatRow w (Ne.symm dc) (nextD w heb hbe hbf hab) hed)
    (fun heb => repeatRow w (Ne.symm db) heb hed)
    (fun heb => repeatRow w ba (nextB w heb hbe hbf hed) hca)
    (fun heb =>
      have hde := nextX w hed heb hbf hda
      clash (Ne.symm fe) (nextD w hde hed heb had) hda)
    (fun heb => repeatRow w ed (nextD w heb hbe hbf heb) hed)
    (fun heb =>
      have hfb := nextB w heb hbe hbf hed
      have hff := nextD w hfb hbf hbb hda
      have hfd := nextA w hbf hbe hba hfb
      repeatRow w (Ne.symm fa) (nextA w hdf hda hbb hfd) hff)

private theorem nonDiagonal33 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = d) (had : op a d = a) (hbc : op b c = d)
    (hbd : op b d = c) (hbe : op b e = f) (hbf : op b f = b) (hca : op c a = e)
    (hcf : op c f = a) (heb : op e b = c) (hed : op e d = b) : False :=
  have hcb := nextB w heb hbe hbf hed
  w.six a b c d e f (op d c) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hdc => clash (Ne.symm eb) (nextD w hcb hbc hbd hdc) hca)
    (fun hdc => clash (Ne.symm db) (nextD w hcb hbc hbd hdc) hcb)
    (fun hdc =>
      have hcc := nextD w hcb hbc hbd hdc
      clash cb (nextD w hcc hcc hcb hbd) hcc)
    (fun hdc =>
      have hcd := nextD w hcb hbc hbd hdc
      repeatRow w (Ne.symm cb) (nextB w hbc hcb hcd hbd) hdc)
    (fun hdc =>
      have hce := nextD w hcb hbc hbd hdc
      have hdb := nextB w hac hca hce hab
      repeatRow w (Ne.symm ba) (nextX w had hac hab hdb) hdb)
    (fun hdc => clash ba (nextD w hcb hbc hbd hdc) hcf)

private theorem nonDiagonal32 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = d) (had : op a d = a) (hba : op b a = e)
    (hbc : op b c = d) (hbd : op b d = c) (hbe : op b e = f) (hbf : op b f = b)
    (hca : op c a = e) (hcf : op c f = a) (hed : op e d = b) : False :=
  have hea := nextB w hca hac had hcf
  w.six a b c d e f (op e b) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun heb => repeatRow w (Ne.symm dc) (nextD w heb hbe hbf hab) hed)
    (fun heb => repeatRow w (Ne.symm db) heb hed)
    (fun heb =>
      nonDiagonal33 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had hbc hbd hbe hbf hca hcf heb hed)
    (fun heb =>
      have hfb := nextB w hbe heb hed hba
      repeatRow w (Ne.symm ba) (nextA w hbf hbe hba hfb) hfb)
    (fun heb => repeatRow w ed (nextD w heb hbe hbf heb) hed)
    (fun heb => repeatRow w ba heb hea)

private theorem nonDiagonal30 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = d) (had : op a d = a) (hba : op b a = e)
    (hbb : op b b = a) (hbc : op b c = d) (hbd : op b d = c) (hbe : op b e = f)
    (hbf : op b f = b) (hcf : op c f = a) (hed : op e d = b) : False :=
  w.six a b c d e f (op c a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hca => repeatRow w (Ne.symm fa) hca hcf)
    (fun hca => repeatRow w (Ne.symm fe) (nextD w hca hac had hba) hcf)
    (fun hca => repeatRow w (Ne.symm fc) (nextD w hca hac had hca) hcf)
    (fun hca =>
      nonDiagonal31 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had hba hbb hbe hbf hca hcf hed)
    (fun hca =>
      nonDiagonal32 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had hba hbc hbd hbe hbf hca hcf hed)
    (fun hca =>
      have hda := nextB w hac hca hcf hab
      repeatRow w ba (nextA w had hac hab hda) hda)

private theorem nonDiagonal29 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (had : op a d = a)
    (hba : op b a = e) (hbb : op b b = a) (hbc : op b c = d) (hbe : op b e = f)
    (hbf : op b f = b) (hed : op e d = b) : False :=
  have hcf := nextB w hab hba hbe haa
  w.six a b c d e f (op b d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbd => repeatRow w db hbd hbb)
    (fun hbd => repeatRow w (Ne.symm fd) hbd hbf)
    (fun hbd =>
      nonDiagonal30 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had hba hbb hbc hbd hbe hbf hcf hed)
    (fun hbd => repeatRow w dc hbd hbc)
    (fun hbd => repeatRow w da hbd hba)
    (fun hbd => repeatRow w (Ne.symm ed) hbd hbe)

private theorem nonDiagonal26 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (had : op a d = a)
    (hae : op a e = f) (hba : op b a = e) (hbc : op b c = d) (hed : op e d = b) : False :=
  have hbb := nextD w hba hab hac hed
  have hbf := nextD w hbb hbb hba hae
  w.six a b c d e f (op b e) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbe => repeatRow w eb hbe hbb)
    (fun hbe => repeatRow w (Ne.symm fe) hbe hbf)
    (fun hbe =>
      nonDiagonal27 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hba hbb hbc hbe hbf)
    (fun hbe => repeatRow w ec hbe hbc)
    (fun hbe => repeatRow w ea hbe hba)
    (fun hbe =>
      nonDiagonal29 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hba hbb hbc hbe hbf hed)

private theorem nonDiagonal34 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (had : op a d = a)
    (hba : op b a = e) (hbc : op b c = d) (hed : op e d = d) : False :=
  have hbd := nextD w hba hab hac hed
  w.six a b c d e f (op d a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hda => repeatRow w ca (nextD w hda had haa hab) hda)
    (fun hda => repeatRow w ba (nextA w had hac hab hda) hda)
    (fun hda =>
      have hdc := nextA w had hac hab hda
      repeatRow w ba (nextX w hbd hbc hab hdc) hda)
    (fun hda =>
      have hdd := nextA w had hac hab hda
      repeatRow w ba (nextX w hbd hbc hab hdd) hda)
    (fun hda =>
      have hde := nextA w had hac hab hda
      repeatRow w ba (nextX w hbd hbc hab hde) hda)
    (fun hda =>
      have hdf := nextA w had hac hab hda
      repeatRow w ba (nextX w hbd hbc hab hdf) hda)

private theorem nonDiagonal37 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (had : op a d = a)
    (hae : op a e = f) (hba : op b a = e) (hbc : op b c = d) (hbf : op b f = a)
    (hca : op c a = e) (hda : op d a = c) (hdc : op d c = b) (hed : op e d = f) : False :=
  have hce := nextA w hac hab hdc hca
  w.six a b c d e f (op b e) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbe => repeatRow w (Ne.symm fe) hbe hbf)
    (fun hbe =>
      have hcb := nextB w hab hba hbe haa
      clash (Ne.symm ca) (nextD w hda had haa hcb) hda)
    (fun hbe =>
      have hcc := nextB w hab hba hbe haa
      repeatRow w fe (nextD w hcc hcc hca hae) hce)
    (fun hbe => repeatRow w ec hbe hbc)
    (fun hbe => repeatRow w ea hbe hba)
    (fun hbe =>
      have hcf := nextB w hab hba hbe haa
      repeatRow w (Ne.symm da) (nextB w hca hac had hcf) hed)

private theorem nonDiagonal36 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (had : op a d = a)
    (hae : op a e = f) (hba : op b a = e) (hbc : op b c = d) (hbf : op b f = a)
    (hda : op d a = c) (hed : op e d = f) : False :=
  have hdc := nextA w had hac hab hda
  w.six a b c d e f (op c a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hca => repeatRow w ba (nextD w hca hac had haa) hca)
    (fun hca =>
      have hce := nextD w hca hac had hba
      repeatRow w ea (nextA w hab haa hce hba) hba)
    (fun hca =>
      have hcc := nextD w hca hac had hca
      clash (Ne.symm dc) (nextD w hac hca hcc hda) hac)
    (fun hca =>
      have hcc := nextD w hca hac had hda
      clash (Ne.symm dc) (nextD w hcc hcc hca had) hca)
    (fun hca =>
      nonDiagonal37 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae hba hbc hbf hca hda hdc hed)
    (fun hca =>
      have hcd := nextX w hdc hda hbf hca
      repeatRow w ec (nextA w hab haa hcd hba) hbc)

private theorem nonDiagonal38 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (had : op a d = a)
    (hba : op b a = e) (hbc : op b c = d) (hbf : op b f = a) (hda : op d a = d) : False :=
  have hdd := nextA w had hac hab hda
  have hdb := nextA w hdd hda hbf hdd
  have hdf := nextD w hda had haa hdb
  w.six a b c d e f (op b d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbd => repeatRow w (Ne.symm fd) hbd hbf)
    (fun hbd => repeatRow w ec (nextD w hbd hdb hdf hba) hbc)
    (fun hbd =>
      have hfd := nextB w hdb hbd hbc hdd
      repeatRow w (Ne.symm db) (nextD w hfd hdf hda hdd) hfd)
    (fun hbd => repeatRow w dc hbd hbc)
    (fun hbd => repeatRow w da hbd hba)
    (fun hbd =>
      have hfa := nextB w hdb hbd hbf hdd
      clash (Ne.symm fd) (nextD w hbd hdb hdf hfa) hbd)

private theorem nonDiagonal40 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (had : op a d = a)
    (hae : op a e = f) (haf : op a f = e) (hba : op b a = e) (hbf : op b f = a)
    (hca : op c a = d) (hda : op d a = f) (hdf : op d f = b) : False :=
  have hcf := nextD w hca hac had hda
  have hbe := nextA w hab haa hcf hba
  have hcd := nextA w hac hab hdf hca
  w.six a b c d e f (op f b) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hfb => clash (Ne.symm fa) (nextD w hda had haa hfb) hda)
    (fun hfb =>
      have hdb := nextD w hda had haa hfb
      repeatRow w (Ne.symm fd) (nextX w hdb hdf hae hba) hbf)
    (fun hfb =>
      have hdc := nextD w hda had haa hfb
      have hff := nextB w hcd hdc hda hca
      have hfc := nextA w hbf hbe haf hfb
      repeatRow w (Ne.symm db) (nextD w hcf hfc hff haa) hcd)
    (fun hfb =>
      have hfd := nextA w hbf hbe haf hfb
      repeatRow w fd (nextA w hdf hda hbf hfd) hfd)
    (fun hfb =>
      have hfe := nextA w hbf hbe haf hfb
      repeatRow w db (nextX w hdf hda hbf hfe) hfb)
    (fun hfb => clash (Ne.symm ba) (nextD w hda had haa hfb) hdf)

private theorem nonDiagonal41 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (had : op a d = a)
    (hae : op a e = f) (haf : op a f = e) (hba : op b a = e) (hbc : op b c = d)
    (hbf : op b f = a) (hca : op c a = e) (hdf : op d f = b) (hed : op e d = f) : False :=
  have hce := nextA w hac hab hdf hca
  w.six a b c d e f (op b e) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbe => repeatRow w (Ne.symm fe) hbe hbf)
    (fun hbe =>
      have hcb := nextB w hab hba hbe haa
      have heb := nextX w hbe hba hbf hed
      have hea := nextB w hca hac had hcb
      clash (Ne.symm da) (nextD w hea hae haf hbe) heb)
    (fun hbe =>
      have hcc := nextB w hab hba hbe haa
      have hea := nextB w hca hac had hcc
      have hef := nextD w hea hae haf hce
      repeatRow w (Ne.symm fb) (nextX w hbe hba hcc hea) hef)
    (fun hbe => repeatRow w ec hbe hbc)
    (fun hbe => repeatRow w ea hbe hba)
    (fun hbe =>
      have hcf := nextB w hab hba hbe haa
      repeatRow w (Ne.symm da) (nextB w hca hac had hcf) hed)

private theorem nonDiagonal39 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (had : op a d = a)
    (hae : op a e = f) (haf : op a f = e) (hba : op b a = e) (hbc : op b c = d)
    (hbf : op b f = a) (hda : op d a = f) (hed : op e d = f) : False :=
  have hdf := nextA w had hac hab hda
  w.six a b c d e f (op c a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hca => repeatRow w ba (nextD w hca hac had haa) hca)
    (fun hca =>
      have hce := nextD w hca hac had hba
      repeatRow w ea (nextA w hab haa hce hba) hba)
    (fun hca =>
      have hcc := nextD w hca hac had hca
      clash (Ne.symm ec) (nextD w hac hca hcc hda) haf)
    (fun hca =>
      nonDiagonal40 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hba hbf hca hda hdf)
    (fun hca =>
      nonDiagonal41 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hba hbc hbf hca hdf hed)
    (fun hca => repeatRow w fa (nextA w hac hab hdf hca) hca)

private theorem nonDiagonal35 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (had : op a d = a)
    (hae : op a e = f) (haf : op a f = e) (hba : op b a = e) (hbc : op b c = d)
    (hed : op e d = f) : False :=
  have hbf := nextD w hba hab hac hed
  w.six a b c d e f (op d a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hda => repeatRow w ca (nextD w hda had haa hab) hda)
    (fun hda => repeatRow w ba (nextA w had hac hab hda) hda)
    (fun hda =>
      nonDiagonal36 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae hba hbc hbf hda hed)
    (fun hda =>
      nonDiagonal38 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hba hbc hbf hda)
    (fun hda =>
      have hde := nextA w had hac hab hda
      repeatRow w fd (nextA w hde hda hbf hed) hed)
    (fun hda =>
      nonDiagonal39 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hba hbc hbf hda hed)

private theorem nonDiagonal25 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (had : op a d = a)
    (hae : op a e = f) (haf : op a f = e) (hba : op b a = e) (hbc : op b c = d) : False :=
  w.six a b c d e f (op e d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hed => clash (Ne.symm ea) (nextD w hba hab hac hed) hba)
    (fun hed =>
      nonDiagonal26 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae hba hbc hed)
    (fun hed => clash (Ne.symm da) (nextD w hba hab hac hed) hbc)
    (fun hed =>
      nonDiagonal34 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hba hbc hed)
    (fun hed =>
      have hbe := nextD w hba hab hac hed
      have hca := nextB w hab hba hbe haa
      have hda := nextB w hac hca hca hab
      repeatRow w ba (nextA w had hac hab hda) hda)
    (fun hed =>
      nonDiagonal35 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hba hbc hed)

private theorem nonDiagonal24 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (had : op a d = a)
    (hae : op a e = f) (hba : op b a = e) (hbc : op b c = d) : False :=
  w.six a b c d e f (op a f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun haf => repeatRow w fd haf had)
    (fun haf => repeatRow w fa haf haa)
    (fun haf => repeatRow w fb haf hab)
    (fun haf => repeatRow w fc haf hac)
    (fun haf =>
      nonDiagonal25 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hba hbc)
    (fun haf => repeatRow w fe haf hae)

private theorem nonDiagonal15 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (had : op a d = a)
    (hba : op b a = e) (hbc : op b c = d) : False :=
  split5 a b c d e (op a e)
    (fun hae => repeatRow w ed hae had)
    (fun hae => repeatRow w ea hae haa)
    (fun hae => repeatRow w eb hae hab)
    (fun hae => repeatRow w ec hae hac)
    (fun hae => nonDiagonal16 w a b c d e ba ca cb da db dc ea eb ec ed haa hab hac had hae hba hbc)
    (fun f fa fb fc fd fe hae =>
      nonDiagonal24 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae hba hbc)

private theorem nonDiagonal9 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (had : op a d = a)
    (hbc : op b c = d) : False :=
  split4 a b c d (op b a)
    (fun hba =>
      have hca := nextB w hab hba hba haa
      have hda := nextB w hac hca hca hab
      repeatRow w ba (nextA w had hac hab hda) hda)
    (fun hba => nonDiagonal10 w a b c d ba ca cb da db dc haa hab hac had hba hbc)
    (fun hba =>
      have hcd := nextB w hab hba hbc haa
      clash (Ne.symm ca) (nextD w hba hab hac hcd) hba)
    (fun hba => repeatRow w (Ne.symm ca) hba hbc)
    (fun e ea eb ec ed hba => nonDiagonal15 w a b c d e ba ca cb da db dc ea eb ec ed haa hab hac had hba hbc)

private theorem nonDiagonal46 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a)
    (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (hae : op a e = d)
    (hbc : op b c = d) (hca : op c a = b) (hec : op e c = b) : False :=
  have hcb := nextA w hac hab hec hca
  split5 a b c d e (op b d)
    (fun hbd => clash (Ne.symm ba) (nextD w hca hac hae hbd) hca)
    (fun hbd => clash (Ne.symm ca) (nextD w hca hac hae hbd) hcb)
    (fun hbd =>
      have hcc := nextD w hca hac hae hbd
      repeatRow w (Ne.symm ca) (nextX w hab haa hcc hbd) hbc)
    (fun hbd => repeatRow w dc hbd hbc)
    (fun hbd =>
      have hce := nextD w hca hac hae hbd
      repeatRow w (Ne.symm ca) (nextX w hab haa hce hbd) hbc)
    (fun _ _ _ _ _ _ hbd =>
      have hcf := nextD w hca hac hae hbd
      repeatRow w (Ne.symm ca) (nextX w hab haa hcf hbd) hbc)

private theorem nonDiagonal47 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e : M)
    (ca : c ≠ a)
    (da : d ≠ a) (db : d ≠ b)
    (hab : op a b = c) (hac : op a c = e) (hae : op a e = d) (hbc : op b c = d)
    (hca : op c a = d) (hda : op d a = b) (hdb : op d b = c) (hea : op e a = c)
    (hec : op e c = b) : False :=
  have hcd := nextA w hac hab hec hca
  split5 a b c d e (op d d)
    (fun hdd => clash (Ne.symm da) (nextD w hca hac hae hdd) hca)
    (fun hdd => repeatRow w da hdd hda)
    (fun hdd => repeatRow w db hdd hdb)
    (fun hdd => clash (Ne.symm ca) (nextD w hca hac hae hdd) hcd)
    (fun hdd =>
      have hce := nextD w hca hac hae hdd
      have hbd := nextB w hec hce hca hea
      repeatRow w ca (nextA w hbd hbc hab hdb) hda)
    (fun _ _ _ fc _ _ hdd =>
      have hcf := nextD w hca hac hae hdd
      have hdc := nextX w hcd hca hcf hdd
      repeatRow w (Ne.symm fc) (nextA w hdc hdb hda hcd) hcf)

private theorem nonDiagonal50 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hac : op a c = e) (hae : op a e = d) (haf : op a f = f) (hca : op c a = f)
    (hcf : op c f = c) (hef : op e f = a) (hfd : op f d = b) : False :=
  have hcb := nextD w hca hac hae hfd
  have hfc := nextX w hcf hca hcb hfd
  w.six a b c d e f (op f a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hfa => repeatRow w fa (nextD w hfa haf haf haf) hfa)
    (fun hfa => repeatRow w (Ne.symm da) hfa hfd)
    (fun hfa => clash (Ne.symm da) (nextD w hfa haf haf hcf) hfc)
    (fun hfa => repeatRow w (Ne.symm ca) hfa hfc)
    (fun hfa => clash (Ne.symm ea) (nextD w hfa haf haf hef) hfa)
    (fun hfa =>
      have hff := nextA w haf haf hfa hfa
      clash fa (nextD w hff hff hfa haf) hff)

private theorem nonDiagonal51 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = d) (hbc : op b c = d) (hca : op c a = f) (hcf : op c f = c)
    (hda : op d a = b) (hdb : op d b = c) (hea : op e a = c) (hec : op e c = b)
    (hfd : op f d = e) : False :=
  have hce := nextD w hca hac hae hfd
  have hbf := nextB w hec hce hca hea
  have hfc := nextX w hcf hca hce hfd
  w.six a b c d e f (op b b) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbb => repeatRow w (Ne.symm fb) hbb hbf)
    (fun hbb => clash (Ne.symm ca) (nextD w hda had haa hbb) hdb)
    (fun hbb =>
      have hdc := nextD w hda had haa hbb
      have hcb := nextX w hbc hbb hda hce
      repeatRow w db (nextX w hdc hdb haa hce) hcb)
    (fun hbb => repeatRow w (Ne.symm cb) hbb hbc)
    (fun hbb =>
      have hba := nextX w hab haa hce hbb
      repeatRow w da (nextX w hdb hda hce hbb) hba)
    (fun hbb =>
      have hdf := nextD w hda had haa hbb
      repeatRow w ba (nextB w hfd hdf hda hfc) hea)

private theorem nonDiagonal49 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = d) (haf : op a f = f) (hbc : op b c = d) (hca : op c a = f)
    (hcf : op c f = c) (hda : op d a = b) (hdb : op d b = c) (hea : op e a = c)
    (hec : op e c = b) (hef : op e f = a) : False :=
  w.six a b c d e f (op f d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hfd => clash (Ne.symm fa) (nextD w hca hac hae hfd) hca)
    (fun hfd =>
      nonDiagonal50 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hac hae haf hca hcf hef hfd)
    (fun hfd =>
      have hcc := nextD w hca hac hae hfd
      have hfc := nextX w hcf hca hcc hfd
      repeatRow w (Ne.symm db) (nextD w hfc hcf hcc hda) hfd)
    (fun hfd =>
      have hcd := nextD w hca hac hae hfd
      have hba := nextX w hab haa hcd hbc
      repeatRow w da (nextX w hdb hda hcd hbc) hba)
    (fun hfd =>
      nonDiagonal51 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae hbc hca hcf hda hdb hea hec hfd)
    (fun hfd => clash (Ne.symm ca) (nextD w hca hac hae hfd) hcf)

private theorem nonDiagonal48 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = d) (hbc : op b c = d) (hca : op c a = f) (hda : op d a = b)
    (hdb : op d b = c) (hea : op e a = c) (hec : op e c = b) : False :=
  have hef := nextD w hea hae had hca
  have hcf := nextA w hac hab hec hca
  w.six a b c d e f (op a f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun haf => repeatRow w fd haf had)
    (fun haf => repeatRow w fa haf haa)
    (fun haf => repeatRow w fb haf hab)
    (fun haf => repeatRow w fe haf hae)
    (fun haf => repeatRow w fc haf hac)
    (fun haf =>
      nonDiagonal49 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hbc hca hcf hda hdb hea hec hef)

private theorem nonDiagonal45 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = d) (hbc : op b c = d) (hda : op d a = b) (hdb : op d b = c)
    (hea : op e a = c) : False :=
  have hec := nextA w hae hac hdb hea
  split5 a b c d e (op c a)
    (fun hca => clash (Ne.symm ca) (nextD w hea hae had hca) hea)
    (fun hca => nonDiagonal46 w a b c d e ba ca dc haa hab hac hae hbc hca hec)
    (fun hca => clash (Ne.symm ba) (nextD w hea hae had hca) hec)
    (fun hca => nonDiagonal47 w a b c d e ca da db hab hac hae hbc hca hda hdb hea hec)
    (fun hca =>
      have hee := nextD w hea hae had hca
      clash ea (nextD w hee hee hea hac) hee)
    (fun f fa fb fc fd fe hca =>
      nonDiagonal48 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae hbc hca hda hdb hea hec)

private theorem nonDiagonal53 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (hae : op a e = d)
    (hbc : op b c = d) (hbe : op b e = f) (hda : op d a = b) (hdb : op d b = c)
    (heb : op e b = a) (hed : op e d = b) : False :=
  have hbf := nextA w heb hed hae hbe
  w.six a b c d e f (op b a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hba => repeatRow w da (nextD w hba hab hac hae) hba)
    (fun hba => clash (Ne.symm ea) (nextD w hba hab hac hbe) hbf)
    (fun hba =>
      have hcd := nextB w hab hba hbc haa
      repeatRow w da (nextX w hdb hda hcd hbc) hba)
    (fun hba => repeatRow w (Ne.symm ca) hba hbc)
    (fun hba => repeatRow w (Ne.symm fa) hba hbf)
    (fun hba => repeatRow w (Ne.symm ea) hba hbe)

private theorem nonDiagonal52 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = d) (hbc : op b c = d) (hda : op d a = b) (hdb : op d b = c)
    (hea : op e a = d) : False :=
  have heb := nextD w hea hae had hda
  have hed := nextA w hae hac hdb hea
  split5 a b c d e (op b e)
    (fun hbe =>
      have hba := nextA w heb hed hae hbe
      have hca := nextB w hab hba hbe haa
      repeatRow w da (nextX w hdb hda hca hbe) hba)
    (fun hbe =>
      have hbb := nextA w heb hed hae hbe
      repeatRow w (Ne.symm ed) (nextB w hbe heb hea hbb) hbe)
    (fun hbe => clash (Ne.symm db) (nextD w heb hbe hbc had) hea)
    (fun hbe => repeatRow w ec hbe hbc)
    (fun hbe => repeatRow w (Ne.symm eb) (nextD w hbe heb hea hed) hbe)
    (fun f fa fb fc fd fe hbe =>
      nonDiagonal53 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac hae hbc hbe hda hdb heb hed)

private theorem nonDiagonal56 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (had : op a d = a) (hbb : op b b = c) (hbc : op b c = d)
    (hda : op d a = b) (hdb : op d b = c) : False :=
  have hdc := nextD w hda had haa hbb
  w.six a b c d e f (op c b) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hcb => repeatRow w (Ne.symm ba) (nextA w hbc hbb hda hcb) hcb)
    (fun hcb => clash (Ne.symm dc) (nextD w hbc hcb hcb hdb) hbc)
    (fun hcb =>
      have hcc := nextA w hbc hbb hda hcb
      repeatRow w (Ne.symm ca) (nextA w hcc hcb haa hcc) hcc)
    (fun hcb =>
      have hcd := nextA w hbc hbb hda hcb
      repeatRow w (Ne.symm da) (nextA w hdc hdb haa hcd) hcd)
    (fun hcb =>
      have hce := nextA w hbc hbb hda hcb
      repeatRow w db (nextX w hdc hdb haa hce) hcb)
    (fun hcb =>
      have hcf := nextA w hbc hbb hda hcb
      repeatRow w db (nextX w hdc hdb haa hcf) hcb)

private theorem nonDiagonal58 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (hae : op a e = d)
    (hbb : op b b = e) (hbc : op b c = d) (hbd : op b d = f) (hda : op d a = b)
    (hdb : op d b = c) : False :=
  w.six a b c d e f (op b a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hba => clash (Ne.symm fa) (nextD w hba hab hac hae) hbd)
    (fun hba =>
      have hce := nextB w hab hba hbb haa
      repeatRow w fb (nextA w hdb hda hce hbd) hbb)
    (fun hba =>
      have hcd := nextB w hab hba hbc haa
      repeatRow w fc (nextA w hdb hda hcd hbd) hbc)
    (fun hba => repeatRow w (Ne.symm ca) hba hbc)
    (fun hba => repeatRow w (Ne.symm ba) hba hbb)
    (fun hba => repeatRow w (Ne.symm da) hba hbd)

private theorem nonDiagonal57 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (hae : op a e = d)
    (hbb : op b b = e) (hbc : op b c = d) (hda : op d a = b) (hdb : op d b = c) : False :=
  w.six a b c d e f (op b d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbd => repeatRow w ca (nextA w hbd hbc hab hdb) hda)
    (fun hbd =>
      have hce := nextB w hdb hbd hbb hda
      repeatRow w (Ne.symm da) (nextX w hab haa hce hbb) hbd)
    (fun hbd =>
      have hcd := nextB w hdb hbd hbc hda
      repeatRow w (Ne.symm da) (nextX w hab haa hcd hbc) hbd)
    (fun hbd => repeatRow w dc hbd hbc)
    (fun hbd => repeatRow w db hbd hbb)
    (fun hbd =>
      nonDiagonal58 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac hae hbb hbc hbd hda hdb)

private theorem nonDiagonal60 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (hae : op a e = d)
    (hbb : op b b = f) (hbc : op b c = d) (hbd : op b d = e) (hda : op d a = b)
    (hdb : op d b = c) : False :=
  w.six a b c d e f (op b a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hba => clash (Ne.symm ea) (nextD w hba hab hac hae) hbd)
    (fun hba =>
      have hcf := nextB w hab hba hbb haa
      repeatRow w eb (nextA w hdb hda hcf hbd) hbb)
    (fun hba =>
      have hcd := nextB w hab hba hbc haa
      repeatRow w ec (nextA w hdb hda hcd hbd) hbc)
    (fun hba => repeatRow w (Ne.symm ca) hba hbc)
    (fun hba => repeatRow w (Ne.symm da) hba hbd)
    (fun hba => repeatRow w (Ne.symm ba) hba hbb)

private theorem nonDiagonal59 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (hae : op a e = d)
    (hbb : op b b = f) (hbc : op b c = d) (hda : op d a = b) (hdb : op d b = c) : False :=
  w.six a b c d e f (op b d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbd => repeatRow w ca (nextA w hbd hbc hab hdb) hda)
    (fun hbd =>
      have hcf := nextB w hdb hbd hbb hda
      repeatRow w (Ne.symm da) (nextX w hab haa hcf hbb) hbd)
    (fun hbd =>
      have hcd := nextB w hdb hbd hbc hda
      repeatRow w (Ne.symm da) (nextX w hab haa hcd hbc) hbd)
    (fun hbd => repeatRow w dc hbd hbc)
    (fun hbd =>
      nonDiagonal60 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac hae hbb hbc hbd hda hdb)
    (fun hbd => repeatRow w db hbd hbb)

private theorem nonDiagonal55 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = d) (hbc : op b c = d) (hda : op d a = b) (hdb : op d b = c) : False :=
  w.six a b c d e f (op b b) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbb => clash (Ne.symm ba) (nextD w hda had haa hbb) hda)
    (fun hbb => clash (Ne.symm ca) (nextD w hda had haa hbb) hdb)
    (fun hbb =>
      nonDiagonal56 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa had hbb hbc hda hdb)
    (fun hbb => repeatRow w (Ne.symm cb) hbb hbc)
    (fun hbb =>
      nonDiagonal57 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac hae hbb hbc hda hdb)
    (fun hbb =>
      nonDiagonal59 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac hae hbb hbc hda hdb)

private theorem nonDiagonal54 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = d) (hbc : op b c = d) (hda : op d a = b) (hdb : op d b = c) : False :=
  w.six a b c d e f (op a f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun haf => repeatRow w fd haf had)
    (fun haf => repeatRow w fa haf haa)
    (fun haf => repeatRow w fb haf hab)
    (fun haf => repeatRow w fe haf hae)
    (fun haf => repeatRow w fc haf hac)
    (fun _ =>
      nonDiagonal55 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae hbc hda hdb)

private theorem nonDiagonal44 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = d) (hbc : op b c = d) (hda : op d a = b) : False :=
  have hdb := nextA w had hae hac hda
  split5 a b c d e (op e a)
    (fun hea => repeatRow w ba (nextD w hea hae had haa) hea)
    (fun hea => repeatRow w ba (nextA w hae hac hdb hea) hea)
    (fun hea =>
      nonDiagonal45 w a b c d e ba ca cb da db dc ea eb ec ed haa hab hac had hae hbc hda hdb hea)
    (fun hea =>
      nonDiagonal52 w a b c d e ba ca cb da db dc ea eb ec ed haa hab hac had hae hbc hda hdb hea)
    (fun hea =>
      have hee := nextD w hea hae had hea
      clash ec (nextD w hae hea hee hda) hab)
    (fun f fa fb fc fd fe _ =>
      nonDiagonal54 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae hbc hda hdb)

private theorem nonDiagonal65 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = d) (haf : op a f = f) (hbc : op b c = d) (hbd : op b d = f)
    (hcb : op c b = a) (hdb : op d b = e) (hdc : op d c = b) (hdd : op d d = c)
    (hfa : op f a = c) : False :=
  have hcf := nextD w hcb hbc hbd haf
  have hfb := nextD w hfa haf haf hcf
  w.six a b c d e f (op b f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbf => repeatRow w ed (nextD w hbf hfb hfa hac) hbd)
    (fun hbf => repeatRow w (Ne.symm da) (nextX w hab haa hcb hbf) hbd)
    (fun hbf => clash (Ne.symm cb) (nextD w hfb hbf hbc had) hfa)
    (fun hbf => repeatRow w fc hbf hbc)
    (fun hbf =>
      have hee := nextB w hdb hbd hbf hdc
      have hec := nextB w hbf hfb hfa hbd
      repeatRow w (Ne.symm ea) (nextX w hae hac hdd hec) hee)
    (fun hbf => repeatRow w fd hbf hbd)

private theorem nonDiagonal64 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = d) (hbc : op b c = d) (hbd : op b d = f) (hcb : op c b = a)
    (hdb : op d b = e) (hdc : op d c = b) (hdd : op d d = c) (hde : op d e = a) : False :=
  have hfa := nextB w hbd hdb hde hbc
  w.six a b c d e f (op a f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun haf => repeatRow w fd haf had)
    (fun haf => repeatRow w fa haf haa)
    (fun haf => repeatRow w fb haf hab)
    (fun haf => repeatRow w fe haf hae)
    (fun haf => repeatRow w fc haf hac)
    (fun haf =>
      nonDiagonal65 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hbc hbd hcb hdb hdc hdd hfa)

private theorem nonDiagonal63 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = d) (hbc : op b c = d) (hda : op d a = d) (hdb : op d b = e)
    (hdc : op d c = b) (hdd : op d d = c) (hde : op d e = a) : False :=
  have hcb := nextB w hdd hdd hdc hda
  split5 a b c d e (op b d)
    (fun hbd => clash ba (nextD w hcb hbc hbd haa) hcb)
    (fun hbd => repeatRow w (Ne.symm ca) (nextX w hab haa hcb hbd) hbc)
    (fun hbd => repeatRow w (Ne.symm ba) (nextA w hbc hbd hda hcb) hcb)
    (fun hbd => repeatRow w dc hbd hbc)
    (fun hbd =>
      have hcd := nextD w hcb hbc hbd hae
      repeatRow w (Ne.symm ca) (nextB w hdc hcd hcb hdd) hbc)
    (fun f fa fb fc fd fe hbd =>
      nonDiagonal64 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae hbc hbd hcb hdb hdc hdd hde)

private theorem nonDiagonal67 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hac : op a c = e) (had : op a d = a) (hae : op a e = d)
    (hbc : op b c = d) (hbd : op b d = e) (hcf : op c f = a) (hda : op d a = d)
    (hdb : op d b = e) (hdd : op d d = c) (hde : op d e = a) : False :=
  have hea := nextB w hbd hdb hde hbc
  have hec := nextA w hae hac hdd hea
  w.six a b c d e f (op e d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hed => clash dc (nextD w hed hde hda had) hea)
    (fun hed => repeatRow w ec (nextD w hed hde hda hbd) hec)
    (fun hed => repeatRow w da hed hea)
    (fun hed => repeatRow w dc hed hec)
    (fun hed => repeatRow w ec (nextD w hed hde hda hed) hec)
    (fun hed =>
      have hef := nextA w hde hdb haa hed
      have hca := nextB w hea hae had hef
      clash (Ne.symm ec) (nextD w hac hca hcf hea) hac)

private theorem nonDiagonal66 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = d) (hbc : op b c = d) (hda : op d a = d) (hdb : op d b = e)
    (hdc : op d c = f) (hdd : op d d = c) (hde : op d e = a) : False :=
  have hcf := nextB w hdd hdd hdc hda
  w.six a b c d e f (op b d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbd => repeatRow w (Ne.symm cb) (nextD w hbd hdb hde haa) hbc)
    (fun hbd =>
      have hba := nextB w hbd hdb hde hbc
      repeatRow w (Ne.symm fd) (nextB w hab hba hbc haa) hcf)
    (fun hbd =>
      have hcb := nextX w hbc hbd hda hcf
      have hca := nextB w hbd hdb hde hbc
      repeatRow w db (nextB w hca hac hae hcf) hcb)
    (fun hbd => repeatRow w dc hbd hbc)
    (fun hbd =>
      nonDiagonal67 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hac had hae hbc hbd hcf hda hdb hdd hde)
    (fun hbd => repeatRow w (Ne.symm ca) (nextX w hab haa hcf hbd) hbc)

private theorem nonDiagonal62 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = d) (hbc : op b c = d) (hda : op d a = d) (hdb : op d b = e)
    (hdd : op d d = c) : False :=
  have hde := nextD w hda had haa hdb
  split5 a b c d e (op d c)
    (fun hdc => repeatRow w (Ne.symm ec) hdc hde)
    (fun hdc =>
      nonDiagonal63 w a b c d e ba ca cb da db dc ea eb ec ed haa hab hac had hae hbc hda hdb hdc hdd hde)
    (fun hdc => repeatRow w (Ne.symm dc) hdc hdd)
    (fun hdc => repeatRow w ca hdc hda)
    (fun hdc => repeatRow w cb hdc hdb)
    (fun f fa fb fc fd fe hdc =>
      nonDiagonal66 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae hbc hda hdb hdc hdd hde)

private theorem nonDiagonal70 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (hae : op a e = d)
    (haf : op a f = f) (hbc : op b c = d) (hda : op d a = d) (hdb : op d b = f)
    (hdc : op d c = b) (hdd : op d d = c) (hdf : op d f = a) : False :=
  have hcb := nextB w hdd hdd hdc hda
  w.six a b c d e f (op b d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbd => clash ba (nextD w hcb hbc hbd haa) hcb)
    (fun hbd => repeatRow w (Ne.symm ca) (nextX w hab haa hcb hbd) hbc)
    (fun hbd => repeatRow w (Ne.symm ba) (nextA w hbc hbd hda hcb) hcb)
    (fun hbd => repeatRow w dc hbd hbc)
    (fun hbd =>
      have hcd := nextD w hcb hbc hbd hae
      repeatRow w (Ne.symm ca) (nextB w hdc hcd hcb hdd) hbc)
    (fun hbd =>
      have hcf := nextD w hcb hbc hbd haf
      have hfa := nextB w hbd hdb hdf hbc
      have hfb := nextD w hfa haf haf hcf
      have hbf := nextA w hdb hdc hfa hbd
      repeatRow w ed (nextD w hbf hfb hfa hac) hbd)

private theorem nonDiagonal72 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hac : op a c = e) (hae : op a e = d) (hbc : op b c = d) (hca : op c a = f)
    (hce : op c e = a) (hda : op d a = d) (hdb : op d b = f) (hdc : op d c = e)
    (hdd : op d d = c) (hdf : op d f = a) : False :=
  have hfd := nextB w hca hac hae hce
  w.six a b c d e f (op d e) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hde => repeatRow w (Ne.symm fe) hde hdf)
    (fun hde =>
      have hbd := nextX w hdb hde hfd hbc
      repeatRow w fc (nextD w hbd hdb hdf hca) hbc)
    (fun hde => repeatRow w ed hde hdd)
    (fun hde => repeatRow w ea hde hda)
    (fun hde => repeatRow w ec hde hdc)
    (fun hde => repeatRow w eb hde hdb)

private theorem nonDiagonal71 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = d) (hbc : op b c = d) (hda : op d a = d) (hdb : op d b = f)
    (hdc : op d c = e) (hdd : op d d = c) (hdf : op d f = a) : False :=
  have hce := nextB w hdd hdd hdc hda
  w.six a b c d e f (op c a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hca => repeatRow w (Ne.symm ea) hca hce)
    (fun hca =>
      have hbd := nextB w hca hac hae hce
      repeatRow w (Ne.symm ca) (nextX w hab haa hce hbd) hbc)
    (fun hca =>
      have hcd := nextB w hca hac hae hce
      have hea := nextB w hdc hcd hce hdd
      repeatRow w da (nextA w hae hac hdd hea) hea)
    (fun hca => repeatRow w (Ne.symm ec) (nextD w hca hac hae hdd) hce)
    (fun hca =>
      have hea := nextB w hac hca hce hab
      have heb := nextA w hae hac hdd hea
      repeatRow w ca (nextX w hce hca had heb) hea)
    (fun hca =>
      nonDiagonal72 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hac hae hbc hca hce hda hdb hdc hdd hdf)

private theorem nonDiagonal69 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = d) (haf : op a f = f) (hbc : op b c = d) (hda : op d a = d)
    (hdb : op d b = f) (hdd : op d d = c) (hdf : op d f = a) : False :=
  w.six a b c d e f (op d c) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hdc => repeatRow w (Ne.symm fc) hdc hdf)
    (fun hdc =>
      nonDiagonal70 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac hae haf hbc hda hdb hdc hdd hdf)
    (fun hdc => repeatRow w (Ne.symm dc) hdc hdd)
    (fun hdc => repeatRow w ca hdc hda)
    (fun hdc =>
      nonDiagonal71 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae hbc hda hdb hdc hdd hdf)
    (fun hdc => repeatRow w cb hdc hdb)

private theorem nonDiagonal68 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = d) (hbc : op b c = d) (hda : op d a = d) (hdb : op d b = f)
    (hdd : op d d = c) : False :=
  have hdf := nextD w hda had haa hdb
  w.six a b c d e f (op a f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun haf => repeatRow w fd haf had)
    (fun haf => repeatRow w fa haf haa)
    (fun haf => repeatRow w fb haf hab)
    (fun haf => repeatRow w fe haf hae)
    (fun haf => repeatRow w fc haf hac)
    (fun haf =>
      nonDiagonal69 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hbc hda hdb hdd hdf)

private theorem nonDiagonal61 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = d) (hbc : op b c = d) (hda : op d a = d) : False :=
  have hdd := nextA w had hae hac hda
  split5 a b c d e (op d b)
    (fun hdb => clash (Ne.symm da) (nextD w hda had haa hdb) hda)
    (fun hdb => clash (Ne.symm ba) (nextD w hda had haa hdb) hdb)
    (fun hdb => repeatRow w (Ne.symm db) hdb hdd)
    (fun hdb => repeatRow w ba hdb hda)
    (fun hdb =>
      nonDiagonal62 w a b c d e ba ca cb da db dc ea eb ec ed haa hab hac had hae hbc hda hdb hdd)
    (fun f fa fb fc fd fe hdb =>
      nonDiagonal68 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae hbc hda hdb hdd)

private theorem nonDiagonal74 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a)
    (da : d ≠ a)
    (ea : e ≠ a) (ec : e ≠ c)
    (haa : op a a = b) (hac : op a c = e) (had : op a d = a) (hae : op a e = d)
    (hda : op d a = e) (hde : op d e = c) (hea : op e a = c) : False :=
  have hec := nextA w hae hac hde hea
  split5 a b c d e (op c a)
    (fun hca => clash (Ne.symm ca) (nextD w hea hae had hca) hea)
    (fun hca =>
      have heb := nextD w hea hae had hca
      have hce := nextX w hec hea heb hca
      repeatRow w da (nextX w hde hda hce hec) hea)
    (fun hca => clash (Ne.symm ea) (nextD w hea hae had hca) hec)
    (fun hca =>
      have hed := nextD w hea hae had hca
      have hce := nextX w hec hea hed hca
      repeatRow w (Ne.symm ec) (nextB w hde hed hea hda) hce)
    (fun hca =>
      have hee := nextD w hea hae had hca
      have hce := nextX w hec hea hee hca
      repeatRow w ba (nextD w hce hec hee haa) hca)
    (fun _ _ _ _ _ _ hca =>
      have hef := nextD w hea hae had hca
      have hce := nextX w hec hea hef hca
      repeatRow w da (nextX w hde hda hce hec) hea)

private theorem nonDiagonal77 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (haf : op a f = f) (hea : op e a = f) (hec : op e c = a) (hef : op e f = e)
    (hfa : op f a = c) (hfe : op f e = a) : False :=
  w.six a b c d e f (op e e) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hee => repeatRow w ec hee hec)
    (fun hee =>
      have hfc := nextD w hfe hef hee hab
      clash fb (nextD w haf hfa hfc hfe) haa)
    (fun hee => clash ea (nextD w hfe hef hee hac) hfe)
    (fun hee => clash ec (nextD w hfe hef hee had) hfa)
    (fun hee => repeatRow w (Ne.symm fe) hee hef)
    (fun hee => repeatRow w ea hee hea)

private theorem nonDiagonal76 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = d) (hea : op e a = f) (hef : op e f = e) (hfa : op f a = c) : False :=
  have hec := nextD w hea hae had hfa
  have hfe := nextX w hef hea hec hfa
  w.six a b c d e f (op a f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun haf => repeatRow w fd haf had)
    (fun haf => repeatRow w fa haf haa)
    (fun haf => repeatRow w fb haf hab)
    (fun haf => repeatRow w fe haf hae)
    (fun haf => repeatRow w fc haf hac)
    (fun haf =>
      nonDiagonal77 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had haf hea hec hef hfa hfe)

private theorem nonDiagonal75 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = d) (hda : op d a = e) (hde : op d e = c) (hea : op e a = f) : False :=
  have hef := nextA w hae hac hde hea
  w.six a b c d e f (op f a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hfa => clash (Ne.symm fa) (nextD w hea hae had hfa) hea)
    (fun hfa =>
      have heb := nextD w hea hae had hfa
      clash (Ne.symm ea) (nextD w hda had haa heb) hda)
    (fun hfa =>
      nonDiagonal76 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae hea hef hfa)
    (fun hfa =>
      have hed := nextD w hea hae had hfa
      have hfe := nextX w hef hea hed hfa
      repeatRow w fe (nextX w hfa hfe hda had) hae)
    (fun hfa =>
      have hee := nextD w hea hae had hfa
      have hfe := nextX w hef hea hee hfa
      repeatRow w ba (nextD w hfe hef hee haa) hfa)
    (fun hfa => clash (Ne.symm ea) (nextD w hea hae had hfa) hef)

private theorem nonDiagonal73 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = d) (hda : op d a = e) : False :=
  have hde := nextA w had hae hac hda
  split5 a b c d e (op e a)
    (fun hea => repeatRow w ba (nextD w hea hae had haa) hea)
    (fun hea =>
      have heb := nextA w hae hac hde hea
      clash (Ne.symm ca) (nextD w hda had haa heb) hde)
    (fun hea => nonDiagonal74 w a b c d e ba ca da ea ec haa hac had hae hda hde hea)
    (fun hea =>
      have hee := nextD w hea hae had hda
      clash ed (nextD w hee hee hea had) hea)
    (fun hea =>
      have hee := nextD w hea hae had hea
      clash ed (nextD w hae hea hee hda) hae)
    (fun f fa fb fc fd fe hea =>
      nonDiagonal75 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae hda hde hea)

private theorem nonDiagonal81 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = d) (haf : op a f = f) (hba : op b a = f) (hbc : op b c = d)
    (hdf : op d f = c) (hea : op e a = b) (heb : op e b = f) : False :=
  have hef := nextD w hea hae had hba
  w.six a b c d e f (op f e) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hfe => clash (Ne.symm fa) (nextD w hba hab hac hfe) hba)
    (fun hfe =>
      have hbb := nextD w hba hab hac hfe
      have hbf := nextD w hbb hbb hba haf
      have hfa := nextD w hfe hef hea hbb
      have hfb := nextB w haf hfa hfe haf
      repeatRow w fe (nextA w hbf hba hbb hfb) hfe)
    (fun hfe => clash (Ne.symm da) (nextD w hba hab hac hfe) hbc)
    (fun hfe =>
      have hfd := nextA w hef heb haa hfe
      repeatRow w (Ne.symm fc) (nextA w hfd hfe hac hdf) hdf)
    (fun hfe =>
      have hbe := nextD w hba hab hac hfe
      have hff := nextB w heb hbe hba hea
      clash ea (nextD w hfe hef hea heb) hff)
    (fun hfe =>
      have hbf := nextD w hba hab hac hfe
      have hff := nextA w hef heb haa hfe
      repeatRow w (Ne.symm fe) (nextX w heb hea hff hba) hbf)

private theorem nonDiagonal80 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = d) (haf : op a f = f) (hbc : op b c = d) (hdf : op d f = c)
    (hea : op e a = b) : False :=
  have heb := nextA w hae hac hdf hea
  w.six a b c d e f (op b a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hba => repeatRow w da (nextD w hba hab hac hae) hba)
    (fun hba => clash (Ne.symm fa) (nextD w hea hae had hba) heb)
    (fun hba =>
      have hcd := nextB w hab hba hbc haa
      have hca := nextX w hac hab hea hcd
      have hdd := nextB w hca hac hae hcd
      repeatRow w (Ne.symm dc) (nextX w hcd hca had hdd) hdd)
    (fun hba => repeatRow w (Ne.symm ca) hba hbc)
    (fun hba =>
      have hee := nextD w hea hae had hba
      clash (Ne.symm ea) (nextD w hba hab hac hee) hba)
    (fun hba =>
      nonDiagonal81 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hba hbc hdf hea heb)

private theorem nonDiagonal83 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (hae : op a e = d)
    (hbc : op b c = d) (hca : op c a = b) : False :=
  w.six a b c d e f (op b d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbd => clash (Ne.symm ba) (nextD w hca hac hae hbd) hca)
    (fun hbd =>
      have hcb := nextD w hca hac hae hbd
      repeatRow w (Ne.symm ca) (nextX w hab haa hcb hbd) hbc)
    (fun hbd =>
      have hcc := nextD w hca hac hae hbd
      repeatRow w (Ne.symm ca) (nextX w hab haa hcc hbd) hbc)
    (fun hbd => repeatRow w dc hbd hbc)
    (fun hbd =>
      have hce := nextD w hca hac hae hbd
      repeatRow w (Ne.symm ca) (nextX w hab haa hce hbd) hbc)
    (fun hbd =>
      have hcf := nextD w hca hac hae hbd
      repeatRow w (Ne.symm ca) (nextX w hab haa hcf hbd) hbc)

private theorem nonDiagonal85 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = e) (hae : op a e = d) (hda : op d a = f)
    (hdd : op d d = b) (hdf : op d f = c) (hea : op e a = c) (hec : op e c = f)
    (hed : op e d = a) : False :=
  w.six a b c d e f (op d e) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hde => clash ea (nextD w hde hed hea hac) hde)
    (fun hde => repeatRow w ed hde hdd)
    (fun hde => repeatRow w (Ne.symm fe) hde hdf)
    (fun hde => clash (Ne.symm fd) (nextD w hed hde hdd hab) hec)
    (fun hde => clash da (nextD w hed hde hde hae) hed)
    (fun hde => repeatRow w ea hde hda)

private theorem nonDiagonal84 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = e) (had : op a d = a) (hae : op a e = d)
    (haf : op a f = f) (hca : op c a = d) (hda : op d a = f) (hdf : op d f = c)
    (hea : op e a = c) (hec : op e c = f) : False :=
  have hed := nextD w hea hae had hca
  w.six a b c d e f (op d d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hdd => clash (Ne.symm da) (nextD w hca hac hae hdd) hca)
    (fun hdd =>
      nonDiagonal85 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac hae hda hdd hdf hea hec hed)
    (fun hdd => repeatRow w (Ne.symm fd) hdd hdf)
    (fun hdd =>
      have hcd := nextD w hca hac hae hdd
      clash (Ne.symm ec) (nextD w hac hca hcd hea) hac)
    (fun hdd =>
      have hce := nextD w hca hac hae hdd
      have hfd := nextB w hec hce hca hea
      have hfa := nextA w hdf hda hce hfd
      have hef := nextB w hfa haf haf hfd
      clash ed (nextD w hce hec hef had) hca)
    (fun hdd => repeatRow w da hdd hda)

private theorem nonDiagonal87 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hac : op a c = e) (hae : op a e = d) (hca : op c a = f) (hda : op d a = f)
    (hdf : op d f = c) (hef : op e f = a) (hfd : op f d = d) : False :=
  have hcd := nextD w hca hac hae hfd
  w.six a b c d e f (op d c) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hdc => repeatRow w fd (nextD w hfd hdf hdc hda) hfd)
    (fun hdc =>
      have hbf := nextB w hdc hcd hca hdf
      have hdb := nextB w hfd hdf hdc hfd
      repeatRow w (Ne.symm fd) (nextX w hdb hdc hdf hbf) hbf)
    (fun hdc => repeatRow w (Ne.symm fc) hdc hdf)
    (fun hdc => clash (Ne.symm dc) (nextD w hdc hcd hca hdf) hdc)
    (fun hdc => clash (Ne.symm fc) (nextD w hdc hcd hca hef) hda)
    (fun hdc => repeatRow w ca hdc hda)

private theorem nonDiagonal86 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hac : op a c = e) (had : op a d = a) (hae : op a e = d) (haf : op a f = f)
    (hbc : op b c = d) (hca : op c a = f) (hda : op d a = f) (hdf : op d f = c)
    (hea : op e a = c) : False :=
  have hef := nextD w hea hae had hca
  w.six a b c d e f (op f d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hfd => clash (Ne.symm fa) (nextD w hca hac hae hfd) hca)
    (fun hfd =>
      have hcb := nextD w hca hac hae hfd
      clash (Ne.symm dc) (nextD w hbc hcb hca hdf) hbc)
    (fun hfd =>
      have hcc := nextD w hca hac hae hfd
      have hcf := nextD w hcc hcc hca haf
      have hfc := nextX w hcf hca hcc hfd
      repeatRow w dc (nextB w hdf hfd hfc hda) hcc)
    (fun hfd =>
      nonDiagonal87 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hac hae hca hda hdf hef hfd)
    (fun hfd =>
      have hce := nextD w hca hac hae hfd
      repeatRow w ed (nextA w hdf hda hce hfd) hfd)
    (fun hfd =>
      have hcf := nextD w hca hac hae hfd
      clash (Ne.symm ec) (nextD w hac hca hcf hea) hac)

private theorem nonDiagonal82 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = d) (haf : op a f = f) (hbc : op b c = d) (hda : op d a = f)
    (hdf : op d f = c) (hea : op e a = c) : False :=
  have hec := nextA w hae hac hdf hea
  w.six a b c d e f (op c a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hca => clash (Ne.symm ca) (nextD w hea hae had hca) hea)
    (fun hca =>
      nonDiagonal83 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac hae hbc hca)
    (fun hca => clash (Ne.symm fa) (nextD w hea hae had hca) hec)
    (fun hca =>
      nonDiagonal84 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had hae haf hca hda hdf hea hec)
    (fun hca =>
      have hee := nextD w hea hae had hca
      clash ea (nextD w hee hee hea hac) hee)
    (fun hca =>
      nonDiagonal86 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hac had hae haf hbc hca hda hdf hea)

private theorem nonDiagonal89 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (had : op a d = a) (hae : op a e = d)
    (hbc : op b c = d) (hda : op d a = f) (hde : op d e = a) (hdf : op d f = c)
    (hea : op e a = d) (hed : op e d = f) (hef : op e f = a) : False :=
  have hfb := nextB w hda had haa hde
  have hdb := nextD w hde hed hef haa
  have hfe := nextX w hef hed hae hfb
  have hbd := nextB w hfe hef hea hfb
  have hba := nextB w hbd hdb hde hbc
  have hcd := nextB w hab hba hbc haa
  w.six a b c d e f (op d c) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hdc => repeatRow w (Ne.symm ec) hdc hde)
    (fun hdc => clash da (nextD w hcd hdc hdb hae) hcd)
    (fun hdc => repeatRow w (Ne.symm fc) hdc hdf)
    (fun hdc => repeatRow w (Ne.symm da) (nextA w hdc hdf hda hcd) hcd)
    (fun hdc => repeatRow w cb hdc hdb)
    (fun hdc => repeatRow w ca hdc hda)

private theorem nonDiagonal90 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = d) (haf : op a f = f) (hbc : op b c = d) (hde : op d e = b)
    (hdf : op d f = c) (hea : op e a = d) (hed : op e d = f) (hef : op e f = a) : False :=
  w.six a b c d e f (op b a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hba => repeatRow w da (nextD w hba hab hac hae) hba)
    (fun hba =>
      have hdb := nextD w hde hed hef hba
      have hfe := nextB w hed hde hdb hea
      have hfa := nextD w hfe hef hea had
      clash fd (nextD w haf hfa hfe hfa) hae)
    (fun hba =>
      have hcd := nextB w hab hba hbc haa
      have hdc := nextD w hde hed hef hba
      have hca := nextA w hdc hdf hed hcd
      repeatRow w ca (nextD w hcd hdc hde hab) hca)
    (fun hba => repeatRow w (Ne.symm ca) hba hbc)
    (fun hba => clash eb (nextD w hde hed hef hba) hde)
    (fun hba => clash ec (nextD w hde hed hef hba) hdf)

private theorem nonDiagonal88 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = d) (haf : op a f = f) (hbc : op b c = d) (hda : op d a = f)
    (hdf : op d f = c) (hea : op e a = d) : False :=
  have hef := nextD w hea hae had hda
  have hed := nextA w hae hac hdf hea
  w.six a b c d e f (op d e) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hde =>
      nonDiagonal89 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab had hae hbc hda hde hdf hea hed hef)
    (fun hde =>
      nonDiagonal90 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hbc hde hdf hea hed hef)
    (fun hde => repeatRow w (Ne.symm fe) hde hdf)
    (fun hde => clash ec (nextD w hde hed hef hda) hdf)
    (fun hde => repeatRow w (Ne.symm ed) (nextD w hde hed hef hea) hde)
    (fun hde => repeatRow w ea hde hda)

private theorem nonDiagonal79 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = d) (haf : op a f = f) (hbc : op b c = d) (hda : op d a = f)
    (hdf : op d f = c) : False :=
  w.six a b c d e f (op e a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hea => repeatRow w ba (nextD w hea hae had haa) hea)
    (fun hea =>
      nonDiagonal80 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hbc hdf hea)
    (fun hea =>
      nonDiagonal82 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hbc hda hdf hea)
    (fun hea =>
      nonDiagonal88 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hbc hda hdf hea)
    (fun hea =>
      have hee := nextD w hea hae had hea
      clash (Ne.symm fe) (nextD w hae hea hee hda) haf)
    (fun hea => repeatRow w fa (nextA w hae hac hdf hea) hea)

private theorem nonDiagonal78 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = d) (hbc : op b c = d) (hda : op d a = f) : False :=
  have hdf := nextA w had hae hac hda
  w.six a b c d e f (op a f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun haf => repeatRow w fd haf had)
    (fun haf => repeatRow w fa haf haa)
    (fun haf => repeatRow w fb haf hab)
    (fun haf => repeatRow w fe haf hae)
    (fun haf => repeatRow w fc haf hac)
    (fun haf =>
      nonDiagonal79 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hbc hda hdf)

private theorem nonDiagonal43 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = d) (hbc : op b c = d) : False :=
  split5 a b c d e (op d a)
    (fun hda => repeatRow w ca (nextD w hda had haa hab) hda)
    (fun hda => nonDiagonal44 w a b c d e ba ca cb da db dc ea eb ec ed haa hab hac had hae hbc hda)
    (fun hda => repeatRow w ca (nextA w had hae hac hda) hda)
    (fun hda => nonDiagonal61 w a b c d e ba ca cb da db dc ea eb ec ed haa hab hac had hae hbc hda)
    (fun hda => nonDiagonal73 w a b c d e ba ca cb da db dc ea eb ec ed haa hab hac had hae hda)
    (fun f fa fb fc fd fe hda =>
      nonDiagonal78 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae hbc hda)

private theorem nonDiagonal97 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (had : op a d = a) (hae : op a e = f)
    (hba : op b a = f) (hbc : op b c = d) (hbd : op b d = e) (hbe : op b e = a)
    (hfa : op f a = c) (hfc : op f c = b) : False :=
  w.six a b c d e f (op b f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbf => repeatRow w fe hbf hbe)
    (fun hbf =>
      have hcb := nextB w hab hba hbf haa
      have hcf := nextD w hcb hbc hbd hae
      repeatRow w fa (nextD w hfc hcf hcb hba) hfa)
    (fun hbf =>
      have hcc := nextB w hab hba hbf haa
      have hfb := nextX w hbf hba hcc hfa
      clash (Ne.symm cb) (nextD w hfb hbf hbc had) hfa)
    (fun hbf => repeatRow w fc hbf hbc)
    (fun hbf => repeatRow w fd hbf hbd)
    (fun hbf => repeatRow w fa hbf hba)

private theorem nonDiagonal96 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = f) (hbc : op b c = d) (hbd : op b d = e) (hda : op d a = b)
    (hdb : op d b = e) (hea : op e a = a) (hfa : op f a = c) (hfc : op f c = b) : False :=
  have hbe := nextA w hdb hda hea hbd
  w.six a b c d e f (op b a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hba => repeatRow w (Ne.symm ea) hba hbe)
    (fun hba => clash (Ne.symm ba) (nextD w hba hab hac hbe) hba)
    (fun hba =>
      have hce := nextB w hba hab hac hbe
      repeatRow w fe (nextX w hfc hfa hbe hce) hce)
    (fun hba => repeatRow w (Ne.symm ca) hba hbc)
    (fun hba => repeatRow w (Ne.symm da) hba hbd)
    (fun hba =>
      nonDiagonal97 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab had hae hba hbc hbd hbe hfa hfc)

private theorem nonDiagonal95 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = f) (hbc : op b c = d) (hda : op d a = b) (hdb : op d b = e)
    (hea : op e a = a) (hfa : op f a = c) (hfc : op f c = b) : False :=
  w.six a b c d e f (op b d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbd => repeatRow w (Ne.symm da) (nextA w hdb hda hea hbd) hbd)
    (fun hbd =>
      have hbb := nextA w hdb hda hea hbd
      clash (Ne.symm ba) (nextD w hda had haa hbb) hda)
    (fun hbd => repeatRow w da (nextB w hdb hbd hbc hda) hea)
    (fun hbd => repeatRow w dc hbd hbc)
    (fun hbd =>
      nonDiagonal96 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae hbc hbd hda hdb hea hfa hfc)
    (fun hbd =>
      have hde := nextA w hbd hbc hfa hdb
      repeatRow w da (nextX w hde hdb haa hea) hea)

private theorem nonDiagonal98 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (hae : op a e = f)
    (hbc : op b c = d) (hda : op d a = b) (hdb : op d b = e) (hea : op e a = c)
    (hfa : op f a = c) : False :=
  have hec := nextA w hae hac hfa hea
  w.six a b c d e f (op b d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbd => repeatRow w ea (nextA w hbd hbc hab hdb) hda)
    (fun hbd =>
      have hbb := nextA w hdb hda hec hbd
      repeatRow w ea (nextA w hbd hbc hbb hdb) hda)
    (fun hbd => repeatRow w dc (nextB w hdb hbd hbc hda) hec)
    (fun hbd => repeatRow w dc hbd hbc)
    (fun hbd =>
      have hde := nextA w hbd hbc hea hdb
      repeatRow w da (nextX w hde hdb haa hec) hea)
    (fun hbd =>
      have hde := nextA w hbd hbc hfa hdb
      repeatRow w da (nextX w hde hdb haa hec) hea)

private theorem nonDiagonal99 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hac : op a c = e) (hae : op a e = f) (haf : op a f = d) (hea : op e a = f)
    (hfa : op f a = c) (hfc : op f c = b) : False :=
  have hef := nextA w hae hac hfa hea
  have hfd := nextB w hea hae haf hef
  w.six a b c d e f (op f e) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hfe => clash (Ne.symm fe) (nextD w hfe hef hea haf) hfd)
    (fun hfe => repeatRow w ec hfe hfc)
    (fun hfe => repeatRow w ea hfe hfa)
    (fun hfe => repeatRow w da (nextD w hef hfe hfd haf) hea)
    (fun hfe => clash ec (nextD w hfe hef hea hef) hfa)
    (fun hfe => repeatRow w ed hfe hfd)

private theorem nonDiagonal94 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = f) (haf : op a f = d) (hbc : op b c = d) (hda : op d a = b)
    (hdb : op d b = e) (hfa : op f a = c) : False :=
  have hfc := nextA w haf hae hdb hfa
  w.six a b c d e f (op e a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hea =>
      nonDiagonal95 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae hbc hda hdb hea hfa hfc)
    (fun hea =>
      have heb := nextA w hae hac hfa hea
      have hbd := nextB w hea hae haf heb
      repeatRow w (Ne.symm db) (nextA w hdb hda heb hbd) hbd)
    (fun hea =>
      nonDiagonal98 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac hae hbc hda hdb hea hfa)
    (fun hea =>
      have hed := nextA w hae hac hfa hea
      have hdd := nextB w hea hae haf hed
      repeatRow w ed (nextX w hed hea had hdd) hdd)
    (fun hea =>
      have hee := nextA w hae hac hfa hea
      repeatRow w fa (nextD w hee hee hea hae) hea)
    (fun hea =>
      nonDiagonal99 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hac hae haf hea hfa hfc)

private theorem nonDiagonal102 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (had : op a d = a) (hbb : op b b = c)
    (hbc : op b c = d) (hbe : op b e = f) (hbf : op b f = e) (hda : op d a = b)
    (hdb : op d b = e) : False :=
  have hdc := nextD w hda had haa hbb
  w.six a b c d e f (op b d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbd => repeatRow w ea (nextA w hbd hbc hab hdb) hda)
    (fun hbd =>
      have hcd := nextB w hbb hbb hbc hbd
      clash cb (nextD w hdc hcd hcd had) hda)
    (fun hbd => repeatRow w db hbd hbb)
    (fun hbd => repeatRow w dc hbd hbc)
    (fun hbd => repeatRow w (Ne.symm fd) hbd hbf)
    (fun hbd => repeatRow w (Ne.symm ed) hbd hbe)

private theorem nonDiagonal101 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (had : op a d = a) (haf : op a f = d)
    (hbc : op b c = d) (hbf : op b f = e) (hda : op d a = b) (hdb : op d b = e)
    (hfb : op f b = a) (hfd : op f d = b) : False :=
  have hbe := nextA w hfb hfd haf hbf
  w.six a b c d e f (op b b) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbb => clash (Ne.symm ba) (nextD w hda had haa hbb) hda)
    (fun hbb => clash (Ne.symm ea) (nextD w hda had haa hbb) hdb)
    (fun hbb =>
      nonDiagonal102 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab had hbb hbc hbe hbf hda hdb)
    (fun hbb => repeatRow w (Ne.symm cb) hbb hbc)
    (fun hbb => repeatRow w (Ne.symm fb) hbb hbf)
    (fun hbb => repeatRow w (Ne.symm eb) hbb hbe)

private theorem nonDiagonal100 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = f) (haf : op a f = d) (hbc : op b c = d) (hda : op d a = b)
    (hdb : op d b = e) (hfa : op f a = d) : False :=
  have hfb := nextD w hfa haf had hda
  have hfd := nextA w haf hae hdb hfa
  w.six a b c d e f (op b f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbf =>
      have hba := nextA w hfb hfd haf hbf
      have hca := nextB w hab hba hbf haa
      repeatRow w da (nextD w hca hac hae haf) hca)
    (fun hbf =>
      have hbb := nextA w hfb hfd haf hbf
      repeatRow w (Ne.symm fd) (nextB w hbf hfb hfa hbb) hbf)
    (fun hbf => clash (Ne.symm db) (nextD w hfb hbf hbc had) hfa)
    (fun hbf => repeatRow w fc hbf hbc)
    (fun hbf =>
      nonDiagonal101 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab had haf hbc hbf hda hdb hfb hfd)
    (fun hbf => repeatRow w (Ne.symm fb) (nextD w hbf hfb hfa hfd) hbf)

private theorem nonDiagonal105 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (hba : op b a = e)
    (hbb : op b b = c) (hbc : op b c = d) (hda : op d a = b) (hdb : op d b = e)
    (hfa : op f a = e) (hfe : op f e = b) : False :=
  w.six a b c d e f (op e e) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hee => clash (Ne.symm ea) (nextD w hba hab hac hee) hba)
    (fun hee => clash (Ne.symm ca) (nextD w hba hab hac hee) hbb)
    (fun hee => clash (Ne.symm da) (nextD w hba hab hac hee) hbc)
    (fun hee =>
      have hbd := nextD w hba hab hac hee
      repeatRow w da (nextD w hdb hbd hba hee) hda)
    (fun hee =>
      have hbe := nextD w hba hab hac hee
      have hca := nextB w hab hba hbe haa
      repeatRow w ba (nextX w hbc hbb hda hca) hca)
    (fun hee =>
      have hbf := nextD w hba hab hac hee
      have hef := nextX w hfe hfa hbf hee
      have hfb := nextA w hef hee hef hfe
      clash (Ne.symm fb) (nextD w hfb hbf hba hfe) hfb)

private theorem nonDiagonal104 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (hae : op a e = f)
    (hbb : op b b = c) (hbc : op b c = d) (hda : op d a = b) (hdb : op d b = e)
    (hfa : op f a = e) (hfe : op f e = b) : False :=
  w.six a b c d e f (op b a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hba => repeatRow w fa (nextD w hba hab hac hae) hba)
    (fun hba =>
      have hcc := nextB w hab hba hbb haa
      repeatRow w dc (nextB w hbb hbb hbc hba) hcc)
    (fun hba => repeatRow w (Ne.symm ba) hba hbb)
    (fun hba => repeatRow w (Ne.symm ca) hba hbc)
    (fun hba =>
      nonDiagonal105 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac hba hbb hbc hda hdb hfa hfe)
    (fun hba => clash (Ne.symm ca) (nextD w hba hab hac hfe) hbb)

private theorem nonDiagonal106 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (had : op a d = a) (hae : op a e = f) (haf : op a f = d)
    (hbb : op b b = e) (hbc : op b c = d) (hda : op d a = b) (hdb : op d b = e)
    (hfa : op f a = e) : False :=
  have hde := nextD w hda had haa hbb
  w.six a b c d e f (op b d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbd => clash (Ne.symm ed) (nextD w hbd hdb hde haa) hbb)
    (fun hbd =>
      have hee := nextB w hdb hbd hbb hda
      have hed := nextX w hde hdb haa hee
      have hea := nextA w hee hed haf hee
      repeatRow w da (nextB w hea hae haf hee) hfa)
    (fun hbd =>
      have hed := nextB w hdb hbd hbc hda
      repeatRow w (Ne.symm da) (nextA w hde hdb haa hed) hed)
    (fun hbd => repeatRow w dc hbd hbc)
    (fun hbd => repeatRow w db hbd hbb)
    (fun hbd => repeatRow w ec (nextD w hbd hdb hde hfa) hbc)

private theorem nonDiagonal108 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hac : op a c = e) (had : op a d = a) (hae : op a e = f) (haf : op a f = d)
    (hbb : op b b = f) (hda : op d a = b) (hdb : op d b = e) (hdf : op d f = a)
    (hea : op e a = b) (hfa : op f a = e) (hfe : op f e = b) : False :=
  have hfb := nextD w hfa haf had hea
  w.six a b c d e f (op f d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hfd => repeatRow w db hfd hfb)
    (fun hfd => repeatRow w (Ne.symm ed) hfd hfe)
    (fun hfd =>
      have heb := nextA w hae hac hfd hea
      have hbe := nextX w heb hea hdf hbb
      have hbf := nextA w hbb hbe hfa hbb
      clash fa (nextD w hbf hfb hfa hae) hbf)
    (fun hfd => clash db (nextD w hfd hdf hda hdb) hfe)
    (fun hfd => repeatRow w da hfd hfa)
    (fun hfd => clash (Ne.symm ed) (nextD w hfd hdf hda hfb) hfa)

private theorem nonDiagonal110 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (hae : op a e = f)
    (hbb : op b b = f) (hbc : op b c = d) (hbf : op b f = a) (hdf : op d f = a)
    (hea : op e a = c) (hfa : op f a = e) (hfc : op f c = a) (hfe : op f e = b) : False :=
  have hbe := nextD w hbb hbb hbf hfa
  have hfb := nextX w hbf hbb haa hfc
  have hec := nextA w hae hac hfb hea
  w.six a b c d e f (op b a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hba => repeatRow w (Ne.symm fa) hba hbf)
    (fun hba => repeatRow w (Ne.symm ea) hba hbe)
    (fun hba =>
      have hce := nextB w hba hab hac hbf
      have hcc := nextB w hfb hbf hba hfe
      repeatRow w (Ne.symm cb) (nextX w hbc hba hdf hce) hcc)
    (fun hba => repeatRow w (Ne.symm ca) hba hbc)
    (fun hba =>
      have hce := nextB w hfb hbf hba hfe
      repeatRow w ba (nextD w hec hce hce hbe) hea)
    (fun hba => repeatRow w (Ne.symm ba) hba hbb)

private theorem nonDiagonal109 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = f) (haf : op a f = d) (hbb : op b b = f) (hbc : op b c = d)
    (hdf : op d f = a) (hea : op e a = c) (hfa : op f a = e) (hfe : op f e = b) : False :=
  have hfc := nextD w hfa haf had hea
  w.six a b c d e f (op b f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbf =>
      nonDiagonal110 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac hae hbb hbc hbf hdf hea hfa hfc hfe)
    (fun hbf =>
      have hfb := nextB w hbb hbb hbf hbf
      repeatRow w fa (nextB w hfb hbf hbb hfe) hfa)
    (fun hbf =>
      have hba := nextD w hbb hbb hbf hfc
      have hcf := nextB w hab hba hbb haa
      clash fa (nextD w hcf hfc hfa hae) hcf)
    (fun hbf => repeatRow w fc hbf hbc)
    (fun hbf => clash (Ne.symm fb) (nextD w hbb hbb hbf hfe) hbb)
    (fun hbf => repeatRow w fb hbf hbb)

private theorem nonDiagonal107 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = f) (haf : op a f = d) (hbb : op b b = f) (hbc : op b c = d)
    (hda : op d a = b) (hdb : op d b = e) (hfa : op f a = e) (hfe : op f e = b) : False :=
  have hdf := nextD w hda had haa hbb
  w.six a b c d e f (op e a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hea => clash (Ne.symm ea) (nextD w hfa haf had hea) hfa)
    (fun hea =>
      nonDiagonal108 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hac had hae haf hbb hda hdb hdf hea hfa hfe)
    (fun hea =>
      nonDiagonal109 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hbb hbc hdf hea hfa hfe)
    (fun hea =>
      have hfd := nextD w hfa haf had hea
      clash fa (nextD w hdf hfd hfa hae) hdf)
    (fun hea => clash (Ne.symm ba) (nextD w hfa haf had hea) hfe)
    (fun hea =>
      have hff := nextD w hfa haf had hea
      clash fa (nextD w hff hff hfa hae) hff)

private theorem nonDiagonal103 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = f) (haf : op a f = d) (hbc : op b c = d) (hda : op d a = b)
    (hdb : op d b = e) (hfa : op f a = e) : False :=
  have hfe := nextA w haf hae hdb hfa
  w.six a b c d e f (op b b) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbb => clash (Ne.symm ba) (nextD w hda had haa hbb) hda)
    (fun hbb => clash (Ne.symm ea) (nextD w hda had haa hbb) hdb)
    (fun hbb =>
      nonDiagonal104 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac hae hbb hbc hda hdb hfa hfe)
    (fun hbb => repeatRow w (Ne.symm cb) hbb hbc)
    (fun hbb =>
      nonDiagonal106 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa had hae haf hbb hbc hda hdb hfa)
    (fun hbb =>
      nonDiagonal107 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hbb hbc hda hdb hfa hfe)

private theorem nonDiagonal93 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = f) (haf : op a f = d) (hbc : op b c = d) (hda : op d a = b) : False :=
  have hdb := nextA w had haf hae hda
  w.six a b c d e f (op f a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hfa => repeatRow w ba (nextD w hfa haf had haa) hfa)
    (fun hfa => repeatRow w ba (nextA w haf hae hdb hfa) hfa)
    (fun hfa =>
      nonDiagonal94 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hbc hda hdb hfa)
    (fun hfa =>
      nonDiagonal100 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hbc hda hdb hfa)
    (fun hfa =>
      nonDiagonal103 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hbc hda hdb hfa)
    (fun hfa =>
      have hff := nextD w hfa haf had hfa
      clash fc (nextD w haf hfa hff hda) hab)

private theorem nonDiagonal113 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hba : op b a = e) (hbc : op b c = d)
    (hfa : op f a = b) (hfb : op f b = c) : False :=
  w.six a b c d e f (op b e) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbe =>
      have hca := nextB w hab hba hbe haa
      repeatRow w fa (nextX w hfb hfa hca hbe) hba)
    (fun hbe =>
      have hcb := nextB w hab hba hbe haa
      repeatRow w fa (nextX w hfb hfa hcb hbe) hba)
    (fun hbe =>
      have hcc := nextB w hab hba hbe haa
      repeatRow w fa (nextX w hfb hfa hcc hbe) hba)
    (fun hbe => repeatRow w ec hbe hbc)
    (fun hbe => repeatRow w ea hbe hba)
    (fun hbe =>
      have hcf := nextB w hab hba hbe haa
      repeatRow w fa (nextX w hfb hfa hcf hbe) hba)

private theorem nonDiagonal114 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (haf : op a f = d) (hba : op b a = f) (hbc : op b c = d) (hfa : op f a = b)
    (hfb : op f b = c) : False :=
  have hff := nextD w hfa haf had hba
  have hfc := nextD w hff hff hfa hab
  w.six a b c d e f (op b f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbf => repeatRow w ec (nextB w hba hab hac hbf) hfc)
    (fun hbf =>
      have hcb := nextB w hab hba hbf haa
      repeatRow w (Ne.symm fb) (nextA w hfb hfa hcb hbf) hbf)
    (fun hbf =>
      have hcc := nextB w hab hba hbf haa
      repeatRow w dc (nextB w hfb hbf hbc hfa) hcc)
    (fun hbf => repeatRow w fc hbf hbc)
    (fun hbf =>
      have hce := nextB w hab hba hbf haa
      repeatRow w (Ne.symm fe) (nextA w hfb hfa hce hbf) hbf)
    (fun hbf => repeatRow w fa hbf hba)

private theorem nonDiagonal112 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = f) (haf : op a f = d) (hbc : op b c = d) (hdc : op d c = e)
    (hfa : op f a = b) : False :=
  have hfb := nextA w haf hae hdc hfa
  w.six a b c d e f (op b a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hba => repeatRow w fa (nextD w hba hab hac hae) hba)
    (fun hba => clash (Ne.symm ca) (nextD w hfa haf had hba) hfb)
    (fun hba =>
      have hcd := nextB w hab hba hbc haa
      repeatRow w fa (nextX w hfb hfa hcd hbc) hba)
    (fun hba => repeatRow w (Ne.symm ca) hba hbc)
    (fun hba =>
      nonDiagonal113 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hba hbc hfa hfb)
    (fun hba =>
      nonDiagonal114 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had haf hba hbc hfa hfb)

private theorem nonDiagonal116 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = f) (hbc : op b c = d) (hda : op d a = c) (hdc : op d c = e)
    (hdf : op d f = b) (hfa : op f a = d) (hfc : op f c = a) (hfd : op f d = c) : False :=
  w.six a b c d e f (op d b) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hdb =>
      have hcb := nextB w hda had haa hdb
      have hba := nextD w hbc hcb hcb hdb
      clash fe (nextD w hdf hfd hfc hba) hdc)
    (fun hdb => repeatRow w (Ne.symm fb) hdb hdf)
    (fun hdb => repeatRow w ba hdb hda)
    (fun hdb =>
      have hcd := nextB w hfd hdf hdb hfa
      have hba := nextX w hab haa hcd hbc
      clash fe (nextD w hdf hfd hfc hba) hdc)
    (fun hdb => repeatRow w (Ne.symm cb) hdb hdc)
    (fun hdb =>
      have hcf := nextB w hfd hdf hdb hfa
      have hca := nextD w hcf hfc hfa had
      have hba := nextB w hdf hfd hfc hdb
      have hff := nextB w hca hac hae hcf
      have hbb := nextA w hab haa hcf hba
      repeatRow w da (nextX w hdb hdf hff hbb) hba)

private theorem nonDiagonal115 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = f) (haf : op a f = d) (hbc : op b c = d) (hda : op d a = c)
    (hdc : op d c = e) (hfa : op f a = d) : False :=
  have hfc := nextD w hfa haf had hda
  have hfd := nextA w haf hae hdc hfa
  w.six a b c d e f (op d f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hdf =>
      have hcb := nextB w hda had haa hdf
      have hcf := nextX w hfc hfd haf hcb
      have hbd := nextB w hcf hfc hfa hcb
      have hdb := nextD w hdf hfd hfc haa
      have hbf := nextD w hbc hcb hcf hdb
      repeatRow w (Ne.symm fa) (nextB w hbd hdb hdf hbc) hbf)
    (fun hdf =>
      nonDiagonal116 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae hbc hda hdc hdf hfa hfc hfd)
    (fun hdf => repeatRow w fa hdf hda)
    (fun hdf => clash fe (nextD w hdf hfd hfc hda) hdc)
    (fun hdf => repeatRow w fc hdf hdc)
    (fun hdf => repeatRow w (Ne.symm fd) (nextD w hdf hfd hfc hfa) hdf)

private theorem nonDiagonal118 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hac : op a c = e) (hae : op a e = f) (haf : op a f = d) (hbc : op b c = d)
    (hea : op e a = b) (hfe : op f e = c) : False :=
  have heb := nextA w hae hac hfe hea
  w.six a b c d e f (op b d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbd => clash (Ne.symm ba) (nextD w hea hae haf hbd) hea)
    (fun hbd => clash (Ne.symm ea) (nextD w hea hae haf hbd) heb)
    (fun hbd =>
      have hec := nextD w hea hae haf hbd
      repeatRow w ec (nextX w heb hea hec hbd) hbc)
    (fun hbd => repeatRow w dc hbd hbc)
    (fun hbd =>
      have hee := nextD w hea hae haf hbd
      repeatRow w ec (nextX w heb hea hee hbd) hbc)
    (fun hbd =>
      have hef := nextD w hea hae haf hbd
      repeatRow w ec (nextX w heb hea hef hbd) hbc)

private theorem nonDiagonal119 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hac : op a c = e) (hae : op a e = f) (haf : op a f = d) (hda : op d a = c)
    (hdc : op d c = e) (hea : op e a = c) (hfe : op f e = c) : False :=
  have hec := nextA w hae hac hfe hea
  w.six a b c d e f (op c d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hcd => clash (Ne.symm ca) (nextD w hea hae haf hcd) hea)
    (fun hcd =>
      have heb := nextD w hea hae haf hcd
      repeatRow w (Ne.symm db) (nextA w hdc hda heb hcd) hcd)
    (fun hcd => clash (Ne.symm ea) (nextD w hea hae haf hcd) hec)
    (fun hcd =>
      have hed := nextD w hea hae haf hcd
      repeatRow w ed (nextX w hec hea hed hcd) hcd)
    (fun hcd =>
      have hee := nextD w hea hae haf hcd
      repeatRow w ed (nextA w hdc hda hee hcd) hcd)
    (fun hcd =>
      have hef := nextD w hea hae haf hcd
      repeatRow w fd (nextA w hdc hda hef hcd) hcd)

private theorem nonDiagonal120 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hac : op a c = e) (hae : op a e = f) (haf : op a f = d) (hda : op d a = c)
    (hdc : op d c = e) (hea : op e a = d) (hfe : op f e = c) : False :=
  have hed := nextA w hae hac hfe hea
  w.six a b c d e f (op d d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hdd => clash (Ne.symm da) (nextD w hea hae haf hdd) hea)
    (fun hdd =>
      have heb := nextD w hea hae haf hdd
      have hde := nextX w hed hea heb hdd
      repeatRow w eb (nextA w hde hdc hda hed) heb)
    (fun hdd => repeatRow w da hdd hda)
    (fun hdd => clash (Ne.symm ea) (nextD w hea hae haf hdd) hed)
    (fun hdd => repeatRow w dc hdd hdc)
    (fun hdd =>
      have hef := nextD w hea hae haf hdd
      have hde := nextX w hed hea hef hdd
      repeatRow w (Ne.symm fe) (nextA w hde hdc hda hed) hef)

private theorem nonDiagonal117 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hac : op a c = e) (had : op a d = a) (hae : op a e = f) (haf : op a f = d)
    (hbc : op b c = d) (hda : op d a = c) (hdc : op d c = e) (hfa : op f a = e) : False :=
  have hfe := nextA w haf hae hdc hfa
  w.six a b c d e f (op e a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hea => clash (Ne.symm ea) (nextD w hfa haf had hea) hfa)
    (fun hea =>
      nonDiagonal118 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hac hae haf hbc hea hfe)
    (fun hea =>
      nonDiagonal119 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hac hae haf hda hdc hea hfe)
    (fun hea =>
      nonDiagonal120 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hac hae haf hda hdc hea hfe)
    (fun hea => clash (Ne.symm ca) (nextD w hfa haf had hea) hfe)
    (fun hea =>
      have hff := nextD w hfa haf had hea
      clash fa (nextD w hff hff hfa hae) hff)

private theorem nonDiagonal111 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = f) (haf : op a f = d) (hbc : op b c = d) (hda : op d a = c) : False :=
  have hdc := nextA w had haf hae hda
  w.six a b c d e f (op f a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hfa => repeatRow w ba (nextD w hfa haf had haa) hfa)
    (fun hfa =>
      nonDiagonal112 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hbc hdc hfa)
    (fun hfa => repeatRow w ca (nextA w haf hae hdc hfa) hfa)
    (fun hfa =>
      nonDiagonal115 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hbc hda hdc hfa)
    (fun hfa =>
      nonDiagonal117 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hac had hae haf hbc hda hdc hfa)
    (fun hfa =>
      have hff := nextD w hfa haf had hfa
      clash fe (nextD w haf hfa hff hda) hac)

private theorem nonDiagonal123 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (hae : op a e = f)
    (haf : op a f = d) (hbc : op b c = d) (hda : op d a = d) (hdb : op d b = c)
    (hdc : op d c = a) (hdd : op d d = e) (hde : op d e = b) : False :=
  have heb := nextB w hdd hdd hde hda
  w.six a b c d e f (op b d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbd => repeatRow w (Ne.symm cb) (nextD w hbd hdb hdc haa) hbc)
    (fun hbd =>
      have hba := nextB w hbd hdb hdc hbc
      have hcd := nextB w hab hba hbc haa
      repeatRow w (Ne.symm da) (nextA w hdc hdb haa hcd) hcd)
    (fun hbd =>
      have hcd := nextB w hdb hbd hbc hde
      have hce := nextA w hdc hdb haa hcd
      have hca := nextB w hbd hdb hdc hbc
      repeatRow w fd (nextB w hca hac hae hce) hcd)
    (fun hbd => repeatRow w dc hbd hbc)
    (fun hbd =>
      have hea := nextB w hbd hdb hdc hbc
      repeatRow w db (nextX w hde hdd hbc hea) heb)
    (fun hbd =>
      have hfa := nextB w hbd hdb hdc hbc
      have hea := nextX w hae hac hfa heb
      repeatRow w fb (nextD w hea hae haf hbd) heb)

private theorem nonDiagonal125 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hae : op a e = f) (haf : op a f = d) (hbc : op b c = d)
    (hda : op d a = d) (hdb : op d b = c) (hdc : op d c = a) (hdd : op d d = e)
    (hde : op d e = f) (hea : op e a = c) (hef : op e f = a) : False :=
  have hcd := nextB w hea hae haf hef
  have hcf := nextA w hdc hdb haa hcd
  w.six a b c d e f (op d f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hdf => repeatRow w fc hdf hdc)
    (fun hdf =>
      have hbd := nextX w hdb hdf hcd hbc
      repeatRow w (Ne.symm db) (nextX w hbc hbd hda hcf) hcd)
    (fun hdf => repeatRow w fb hdf hdb)
    (fun hdf => repeatRow w fa hdf hda)
    (fun hdf => repeatRow w fd hdf hdd)
    (fun hdf => repeatRow w fe hdf hde)

private theorem nonDiagonal124 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hac : op a c = e) (had : op a d = a) (hae : op a e = f)
    (haf : op a f = d) (hbc : op b c = d) (hda : op d a = d) (hdb : op d b = c)
    (hdc : op d c = a) (hdd : op d d = e) (hde : op d e = f) : False :=
  have hef := nextB w hdd hdd hde hda
  w.six a b c d e f (op e a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hea => repeatRow w (Ne.symm fa) hea hef)
    (fun hea =>
      have hbd := nextB w hea hae haf hef
      have hfa := nextB w hbd hdb hdc hbc
      repeatRow w (Ne.symm fb) (nextA w hae hac hfa hea) hef)
    (fun hea =>
      nonDiagonal125 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hae haf hbc hda hdb hdc hdd hde hea hef)
    (fun hea => repeatRow w (Ne.symm fe) (nextD w hea hae haf hdd) hef)
    (fun hea =>
      have hed := nextB w hea hae haf hef
      have hfa := nextB w hde hed hef hdd
      repeatRow w da (nextA w haf hae hdd hfa) hfa)
    (fun hea =>
      have hfa := nextB w hae hea hef hac
      have hfc := nextA w haf hae hdd hfa
      repeatRow w ea (nextX w hef hea had hfc) hfa)

private theorem nonDiagonal122 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = f) (haf : op a f = d) (hbc : op b c = d) (hda : op d a = d)
    (hdb : op d b = c) (hdd : op d d = e) : False :=
  have hdc := nextD w hda had haa hdb
  w.six a b c d e f (op d e) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hde => repeatRow w ec hde hdc)
    (fun hde =>
      nonDiagonal123 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac hae haf hbc hda hdb hdc hdd hde)
    (fun hde => repeatRow w eb hde hdb)
    (fun hde => repeatRow w ea hde hda)
    (fun hde => repeatRow w ed hde hdd)
    (fun hde =>
      nonDiagonal124 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hac had hae haf hbc hda hdb hdc hdd hde)

private theorem nonDiagonal128 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hac : op a c = e) (had : op a d = a) (hae : op a e = f)
    (haf : op a f = d) (hda : op d a = d) (hdb : op d b = f) (hdf : op d f = a)
    (hea : op e a = f) (heb : op e b = a) : False :=
  have hfd := nextB w hea hae haf heb
  have hfb := nextA w hdf hdb haa hfd
  w.six a b c d e f (op f a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hfa => repeatRow w (Ne.symm ba) hfa hfb)
    (fun hfa => repeatRow w (Ne.symm da) hfa hfd)
    (fun hfa => repeatRow w fb (nextA w hae hac hfa hea) heb)
    (fun hfa => clash (Ne.symm ba) (nextD w hfa haf had hda) hfd)
    (fun hfa => repeatRow w fb (nextD w hfa haf had hea) hfb)
    (fun hfa => repeatRow w fb (nextD w hfa haf had hfa) hfb)

private theorem nonDiagonal127 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hac : op a c = e) (had : op a d = a) (hae : op a e = f)
    (haf : op a f = d) (hbc : op b c = d) (hda : op d a = d) (hdb : op d b = f)
    (hdd : op d d = e) (hde : op d e = b) (hdf : op d f = a) : False :=
  have heb := nextB w hdd hdd hde hda
  w.six a b c d e f (op e a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hea => repeatRow w (Ne.symm ba) hea heb)
    (fun hea =>
      have hbd := nextB w hea hae haf heb
      have hbe := nextX w heb hea had hbc
      repeatRow w (Ne.symm ea) (nextB w hbd hdb hdf hbc) hbe)
    (fun hea => repeatRow w db (nextX w hde hdd hbc hea) heb)
    (fun hea => repeatRow w eb (nextD w hea hae haf hdd) heb)
    (fun hea =>
      have hed := nextB w hea hae haf heb
      repeatRow w (Ne.symm ca) (nextB w hde hed heb hdd) hbc)
    (fun hea =>
      nonDiagonal128 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hac had hae haf hda hdb hdf hea heb)

private theorem nonDiagonal131 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (had : op a d = a) (hae : op a e = f) (haf : op a f = d)
    (hbc : op b c = d) (hbd : op b d = c) (hda : op d a = d) (hdb : op d b = f)
    (hdc : op d c = b) (hdf : op d f = a) (hec : op e c = a) : False :=
  have hfd := nextB w hdb hbd hbc hdc
  have hfc := nextA w hdf hdb haa hfd
  w.six a b c d e f (op f a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hfa => repeatRow w (Ne.symm ca) hfa hfc)
    (fun hfa => repeatRow w (Ne.symm da) (nextB w hfa haf had hfc) hbd)
    (fun hfa => repeatRow w (Ne.symm da) hfa hfd)
    (fun hfa => clash (Ne.symm ca) (nextD w hfa haf had hda) hfd)
    (fun hfa =>
      have hea := nextB w hfa haf had hfc
      clash (Ne.symm fe) (nextD w hae hea hec hfa) hae)
    (fun hfa => repeatRow w fc (nextD w hfa haf had hfa) hfc)

private theorem nonDiagonal132 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = e) (hae : op a e = f) (haf : op a f = d)
    (hbc : op b c = d) (hbd : op b d = f) (hdb : op d b = f) (hdc : op d c = b)
    (hdd : op d d = e) (hde : op d e = c) (hdf : op d f = a) (hec : op e c = a) : False :=
  have hfa := nextB w hbd hdb hdf hbc
  have hea := nextX w hae hac hfa hec
  have hfc := nextA w haf hae hdd hfa
  have hcd := nextB w hea hae haf hec
  have hbf := nextA w hdb hdc hfa hbd
  w.six a b c d e f (op b a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hba => repeatRow w (Ne.symm fa) hba hbf)
    (fun hba => repeatRow w ed (nextB w hba hab hac hbf) hbd)
    (fun hba => clash (Ne.symm eb) (nextD w hab hba hbc hcd) hac)
    (fun hba => repeatRow w (Ne.symm ca) hba hbc)
    (fun hba =>
      have hcc := nextA w hdc hde hba hcd
      have hca := nextA w hcc hcd haf hcc
      repeatRow w fc (nextX w hfc hfa hdf hca) hcc)
    (fun hba => repeatRow w (Ne.symm da) hba hbd)

private theorem nonDiagonal130 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = f) (haf : op a f = d) (hbc : op b c = d) (hda : op d a = d)
    (hdb : op d b = f) (hdc : op d c = b) (hdd : op d d = e) (hde : op d e = c)
    (hdf : op d f = a) (hec : op e c = a) : False :=
  w.six a b c d e f (op b d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbd => repeatRow w (Ne.symm cb) (nextD w hbd hdb hdf haa) hbc)
    (fun hbd =>
      have hba := nextB w hbd hdb hdf hbc
      have hcd := nextB w hab hba hbc haa
      clash da (nextD w hcd hdc hdb haf) hcd)
    (fun hbd =>
      nonDiagonal131 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa had hae haf hbc hbd hda hdb hdc hdf hec)
    (fun hbd => repeatRow w dc hbd hbc)
    (fun hbd =>
      have hea := nextB w hbd hdb hdf hbc
      have hcd := nextB w hea hae haf hec
      have hcc := nextA w hdc hde hbd hcd
      repeatRow w ed (nextX w hec hea had hcc) hcd)
    (fun hbd =>
      nonDiagonal132 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac hae haf hbc hbd hdb hdc hdd hde hdf hec)

private theorem nonDiagonal129 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = f) (haf : op a f = d) (hbc : op b c = d) (hda : op d a = d)
    (hdb : op d b = f) (hdd : op d d = e) (hde : op d e = c) (hdf : op d f = a) : False :=
  have hec := nextB w hdd hdd hde hda
  w.six a b c d e f (op d c) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hdc => repeatRow w (Ne.symm fc) hdc hdf)
    (fun hdc =>
      nonDiagonal130 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hbc hda hdb hdc hdd hde hdf hec)
    (fun hdc => repeatRow w (Ne.symm ec) hdc hde)
    (fun hdc => repeatRow w ca hdc hda)
    (fun hdc => repeatRow w (Ne.symm dc) hdc hdd)
    (fun hdc => repeatRow w cb hdc hdb)

private theorem nonDiagonal126 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = f) (haf : op a f = d) (hbc : op b c = d) (hda : op d a = d)
    (hdb : op d b = f) (hdd : op d d = e) : False :=
  have hdf := nextD w hda had haa hdb
  w.six a b c d e f (op d e) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hde => repeatRow w (Ne.symm fe) hde hdf)
    (fun hde =>
      nonDiagonal127 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hac had hae haf hbc hda hdb hdd hde hdf)
    (fun hde =>
      nonDiagonal129 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hbc hda hdb hdd hde hdf)
    (fun hde => repeatRow w ea hde hda)
    (fun hde => repeatRow w ed hde hdd)
    (fun hde => repeatRow w eb hde hdb)

private theorem nonDiagonal121 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = f) (haf : op a f = d) (hbc : op b c = d) (hda : op d a = d) : False :=
  have hdd := nextA w had haf hae hda
  w.six a b c d e f (op d b) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hdb => clash (Ne.symm da) (nextD w hda had haa hdb) hda)
    (fun hdb => clash (Ne.symm ba) (nextD w hda had haa hdb) hdb)
    (fun hdb =>
      nonDiagonal122 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hbc hda hdb hdd)
    (fun hdb => repeatRow w ba hdb hda)
    (fun hdb => repeatRow w (Ne.symm db) hdb hdd)
    (fun hdb =>
      nonDiagonal126 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hbc hda hdb hdd)

private theorem nonDiagonal135 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = e) (had : op a d = a) (hae : op a e = f)
    (haf : op a f = d) (hca : op c a = e) (hda : op d a = f) (hdf : op d f = e)
    (hfa : op f a = c) (hfc : op f c = f) : False :=
  have hfe := nextD w hfa haf had hca
  have hcf := nextX w hfc hfa hfe hca
  have hef := nextB w hca hac hae hcf
  have hfd := nextD w hfe hef hef haf
  w.six a b c d e f (op f f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hff => repeatRow w fe hff hfe)
    (fun hff =>
      have hcc := nextD w hcf hfc hff hab
      clash (Ne.symm fc) (nextD w hcc hcc hcf hfa) hcc)
    (fun hff => repeatRow w fa hff hfa)
    (fun hff => repeatRow w ea (nextA w hfd hff hef hdf) hda)
    (fun hff => repeatRow w fd hff hfd)
    (fun hff => repeatRow w fc hff hfc)

private theorem nonDiagonal134 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = f) (haf : op a f = d) (hda : op d a = f) (hdf : op d f = e)
    (hfa : op f a = c) : False :=
  have hfc := nextA w haf hae hdf hfa
  w.six a b c d e f (op c a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hca => repeatRow w da (nextD w hca hac hae haf) hca)
    (fun hca =>
      have hfb := nextD w hfa haf had hca
      clash (Ne.symm fa) (nextD w hda had haa hfb) hda)
    (fun hca => clash (Ne.symm fa) (nextD w hfa haf had hca) hfc)
    (fun hca =>
      have hce := nextD w hca hac hae hdf
      have hfd := nextD w hfa haf had hca
      repeatRow w fe (nextX w hfc hfa hfd hca) hce)
    (fun hca =>
      nonDiagonal135 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had hae haf hca hda hdf hfa hfc)
    (fun hca =>
      have hff := nextD w hfa haf had hca
      have hcf := nextX w hfc hfa hff hca
      repeatRow w ba (nextD w hcf hfc hff haa) hca)

private theorem nonDiagonal136 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (had : op a d = a) (hae : op a e = f) (haf : op a f = d) (hda : op d a = f)
    (hdf : op d f = e) (hfa : op f a = e) : False :=
  have hfe := nextA w haf hae hdf hfa
  w.six a b c d e f (op e a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hea => clash (Ne.symm ea) (nextD w hfa haf had hea) hfa)
    (fun hea =>
      have hfb := nextD w hfa haf had hea
      have hef := nextX w hfe hfa hfb hea
      repeatRow w da (nextX w hdf hda hef hfe) hfa)
    (fun hea =>
      have hfc := nextD w hfa haf had hea
      have hef := nextX w hfe hfa hfc hea
      repeatRow w da (nextX w hdf hda hef hfe) hfa)
    (fun hea =>
      have hfd := nextD w hfa haf had hea
      have hef := nextX w hfe hfa hfd hea
      repeatRow w (Ne.symm fe) (nextB w hdf hfd hfa hda) hef)
    (fun hea => clash (Ne.symm fa) (nextD w hfa haf had hea) hfe)
    (fun hea =>
      have hff := nextD w hfa haf had hea
      have hef := nextX w hfe hfa hff hea
      repeatRow w da (nextX w hdf hda hef hfe) hfa)

private theorem nonDiagonal133 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = f) (haf : op a f = d) (hda : op d a = f) : False :=
  have hdf := nextA w had haf hae hda
  w.six a b c d e f (op f a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hfa => repeatRow w ba (nextD w hfa haf had haa) hfa)
    (fun hfa =>
      have hfb := nextA w haf hae hdf hfa
      clash (Ne.symm ea) (nextD w hda had haa hfb) hdf)
    (fun hfa =>
      nonDiagonal134 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hda hdf hfa)
    (fun hfa =>
      have hff := nextD w hfa haf had hda
      clash fd (nextD w hff hff hfa had) hfa)
    (fun hfa =>
      nonDiagonal136 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe had hae haf hda hdf hfa)
    (fun hfa =>
      have hff := nextD w hfa haf had hfa
      clash fd (nextD w haf hfa hff hda) haf)

private theorem nonDiagonal92 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = f) (haf : op a f = d) (hbc : op b c = d) : False :=
  w.six a b c d e f (op d a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hda => repeatRow w ca (nextD w hda had haa hab) hda)
    (fun hda =>
      nonDiagonal93 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hbc hda)
    (fun hda =>
      nonDiagonal111 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hbc hda)
    (fun hda =>
      nonDiagonal121 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hbc hda)
    (fun hda => repeatRow w ea (nextA w had haf hae hda) hda)
    (fun hda =>
      nonDiagonal133 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hda)

private theorem nonDiagonal91 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hae : op a e = f) (hbc : op b c = d) : False :=
  w.six a b c d e f (op a f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun haf => repeatRow w fd haf had)
    (fun haf => repeatRow w fa haf haa)
    (fun haf => repeatRow w fb haf hab)
    (fun haf =>
      nonDiagonal92 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae haf hbc)
    (fun haf => repeatRow w fc haf hac)
    (fun haf => repeatRow w fe haf hae)

private theorem nonDiagonal42 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = e) (had : op a d = a)
    (hbc : op b c = d) : False :=
  split5 a b c d e (op a e)
    (fun hae => repeatRow w ed hae had)
    (fun hae => repeatRow w ea hae haa)
    (fun hae => repeatRow w eb hae hab)
    (fun hae => nonDiagonal43 w a b c d e ba ca cb da db dc ea eb ec ed haa hab hac had hae hbc)
    (fun hae => repeatRow w ec hae hac)
    (fun f fa fb fc fd fe hae =>
      nonDiagonal91 w a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe haa hab hac had hae hbc)

private theorem nonDiagonal8 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hbc : op b c = d) : False :=
  have had := nextD w haa haa hab hbc
  split4 a b c d (op a c)
    (fun hac => repeatRow w (Ne.symm dc) hac had)
    (fun hac => repeatRow w ca hac haa)
    (fun hac => repeatRow w cb hac hab)
    (fun hac => nonDiagonal9 w a b c d ba ca cb da db dc haa hab hac had hbc)
    (fun e ea eb ec ed hac => nonDiagonal42 w a b c d e ba ca cb da db dc ea eb ec ed haa hab hac had hbc)

private theorem nonDiagonal2 {M : Type} {op : M → M → M} (w : Facts op)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) : False :=
  split3 a b c (op b c)
    (fun hbc => clash (Ne.symm ba) (nextD w haa haa hab hbc) haa)
    (fun hbc => clash (Ne.symm ca) (nextD w haa haa hab hbc) hab)
    (fun hbc => nonDiagonal3 w a b c ba ca cb haa hab hbc)
    (fun d da db dc hbc => nonDiagonal8 w a b c d ba ca cb da db dc haa hab hbc)

private theorem nonDiagonal1 {M : Type} {op : M → M → M} (w : Facts op)
    (a b : M)
    (ba : b ≠ a)
    (haa : op a a = b) : False :=
  split2 a b (op a b)
    (fun hab =>
      have hba := nextB w haa haa hab hab
      repeatRow w ba (nextA w hab haa hab hba) hba)
    (fun hab => repeatRow w ba hab haa)
    (fun c ca cb hab => nonDiagonal2 w a b c ba ca cb haa hab)

/- Once every diagonal entry is fixed, consider an arbitrary distinct pair a,b. -/

private theorem diagonal8 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = d) (had : op a d = e) (hae : op a e = b) : False :=
  w.six a b c d e f (op a f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun haf => repeatRow w fa haf (diag a))
    (fun haf => repeatRow w fe haf hae)
    (fun haf => repeatRow w fb haf hab)
    (fun haf => repeatRow w fc haf hac)
    (fun haf => repeatRow w fd haf had)
    (fun haf => fixed w diag (Ne.symm fa) haf)

private theorem diagonal7 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (hab : op a b = c) (hac : op a c = d) (had : op a d = e) (hae : op a e = b)
    (hba : op b a = c) (hbc : op b c = d) (hbe : op b e = a) : False :=
  split5 a b c d e (op e a)
    (fun hea => fixed w diag ea hea)
    (fun hea =>
      have heb := nextA w hae had hbc hea
      repeatRow w ca (nextD w heb hbe hba (diag c)) hea)
    (fun hea =>
      have hec := nextD w hea hae hab (diag c)
      clash ed (nextD w hae hea hec hba) hac)
    (fun hea =>
      have hed := nextA w hae had hbc hea
      repeatRow w (Ne.symm da) (nextX w had hac hed (diag d)) (diag d))
    (fun hea => repeatRow w (Ne.symm ea) hea (diag e))
    (fun f fa fb fc fd fe _ =>
      diagonal8 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had hae)

private theorem diagonal11 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = d) (had : op a d = f) (hae : op a e = b)
    (haf : op a f = e) (hba : op b a = c) (hbc : op b c = d) (hbe : op b e = a)
    (hbf : op b f = e) : False :=
  w.six a b c d e f (op e b) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun heb =>
      have hea := nextA w hbe hbf had heb
      have hdc := nextB w hea hae hab heb
      repeatRow w (Ne.symm ca) (nextX w hac hab hdc (diag c)) (diag c))
    (fun heb => fixed w diag eb heb)
    (fun heb =>
      have hec := nextD w heb hbe hba (diag c)
      clash ed (nextD w hbe heb hec hab) hbc)
    (fun heb => repeatRow w db (nextA w hbe hbf had heb) heb)
    (fun heb => repeatRow w (Ne.symm eb) heb (diag e))
    (fun heb =>
      have hef := nextA w hbe hbf had heb
      repeatRow w (Ne.symm fa) (nextX w haf had hef (diag f)) (diag f))

private theorem diagonal10 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = d) (had : op a d = f) (hae : op a e = b)
    (haf : op a f = e) (hba : op b a = c) (hbc : op b c = d) (hbe : op b e = a) : False :=
  w.six a b c d e f (op b f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbf => repeatRow w fe hbf hbe)
    (fun hbf => repeatRow w fb hbf (diag b))
    (fun hbf => repeatRow w fa hbf hba)
    (fun hbf => repeatRow w fc hbf hbc)
    (fun hbf =>
      diagonal11 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had hae haf hba hbc hbe hbf)
    (fun hbf => fixed w diag (Ne.symm fb) hbf)

private theorem diagonal9 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = d) (had : op a d = f) (hae : op a e = b)
    (hba : op b a = c) (hbc : op b c = d) (hbe : op b e = a) : False :=
  w.six a b c d e f (op a f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun haf => repeatRow w fa haf (diag a))
    (fun haf => repeatRow w fe haf hae)
    (fun haf => repeatRow w fb haf hab)
    (fun haf => repeatRow w fc haf hac)
    (fun haf =>
      diagonal10 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had hae haf hba hbc hbe)
    (fun haf => repeatRow w fd haf had)

private theorem diagonal6 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (hab : op a b = c) (hac : op a c = d) (hae : op a e = b) (hba : op b a = c)
    (hbe : op b e = a) (hcd : op c d = e) : False :=
  have hbc := nextA w hab hae hcd hba
  split5 a b c d e (op a d)
    (fun had => repeatRow w da had (diag a))
    (fun had => repeatRow w (Ne.symm ed) had hae)
    (fun had => repeatRow w db had hab)
    (fun had => repeatRow w dc had hac)
    (fun had => diagonal7 w diag a b c d e ba ca cb da db dc ea eb ec ed hab hac had hae hba hbc hbe)
    (fun f fa fb fc fd fe had =>
      diagonal9 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had hae hba hbc hbe)

private theorem diagonal15 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = d) (had : op a d = b) (hba : op b a = c)
    (hbe : op b e = a) (hbf : op b f = d) (hcd : op c d = e) (hda : op d a = c) : False :=
  have hdc := nextD w hda had hab (diag c)
  have hce := nextA w hdc hda (diag a) hcd
  w.six a b c d e f (op b c) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbc => repeatRow w (Ne.symm ec) hbc hbe)
    (fun hbc => repeatRow w cb hbc (diag b))
    (fun hbc => repeatRow w ca hbc hba)
    (fun hbc => repeatRow w (Ne.symm fc) hbc hbf)
    (fun hbc => clash ba (nextD w hab hba hbc hce) (diag a))
    (fun hbc =>
      have hcf := nextB w hab hba hbc had
      have hec := nextB w hcd hdc hda hcf
      have hef := nextA w hce hcd hac hec
      have hca := nextA w hec hef (diag f) hce
      clash cb (nextD w hac hca hcf (diag d)) had)

private theorem diagonal14 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = d) (had : op a d = b) (hba : op b a = c)
    (hbe : op b e = a) (hbf : op b f = d) (hcd : op c d = e) : False :=
  w.six a b c d e f (op d a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hda => fixed w diag da hda)
    (fun hda =>
      have hdb := nextA w had hac hba hda
      repeatRow w cb (nextB w hda had hab hdb) (diag b))
    (fun hda =>
      diagonal15 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had hba hbe hbf hcd hda)
    (fun hda => repeatRow w (Ne.symm da) hda (diag d))
    (fun hda =>
      have hde := nextA w had hac hba hda
      repeatRow w (Ne.symm ec) (nextB w hda had hab hde) (diag e))
    (fun hda =>
      have hdf := nextA w had hac hba hda
      repeatRow w (Ne.symm fc) (nextB w hda had hab hdf) (diag f))

private theorem diagonal18 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = d) (had : op a d = e) (haf : op a f = b)
    (hba : op b a = c) (hbe : op b e = a) (hbf : op b f = d) (hca : op c a = d)
    (hcd : op c d = e) : False :=
  have hde := nextB w hac hca hcd hab
  have hcb := nextD w hca hac had hde
  w.six a b c d e f (op b c) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbc => repeatRow w (Ne.symm ec) hbc hbe)
    (fun hbc => repeatRow w cb hbc (diag b))
    (fun hbc => repeatRow w ca hbc hba)
    (fun hbc => repeatRow w (Ne.symm fc) hbc hbf)
    (fun hbc => clash (Ne.symm db) (nextD w hcb hbc hbe (diag a)) hca)
    (fun hbc => fixed w diag (Ne.symm fc) (nextB w hab hba hbc haf))

private theorem diagonal17 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = d) (had : op a d = e) (haf : op a f = b)
    (hba : op b a = c) (hbe : op b e = a) (hbf : op b f = d) (hcd : op c d = e) : False :=
  w.six a b c d e f (op c a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hca => fixed w diag ca hca)
    (fun hca => clash (Ne.symm ba) (nextD w hca hac had hbe) hca)
    (fun hca => repeatRow w (Ne.symm ca) hca (diag c))
    (fun hca =>
      diagonal18 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had haf hba hbe hbf hca hcd)
    (fun hca => repeatRow w (Ne.symm da) hca hcd)
    (fun hca => repeatRow w (Ne.symm ec) (nextA w hab haf hca hba) hbe)

private theorem diagonal16 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = d) (had : op a d = e) (hae : op a e = f)
    (hba : op b a = c) (hbe : op b e = a) (hbf : op b f = d) (hcd : op c d = e) : False :=
  w.six a b c d e f (op a f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun haf => repeatRow w fa haf (diag a))
    (fun haf =>
      diagonal17 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had haf hba hbe hbf hcd)
    (fun haf => repeatRow w fb haf hab)
    (fun haf => repeatRow w fc haf hac)
    (fun haf => repeatRow w fd haf had)
    (fun haf => repeatRow w fe haf hae)

private theorem diagonal13 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = d) (hae : op a e = f) (hba : op b a = c)
    (hbe : op b e = a) (hbf : op b f = d) (hcd : op c d = e) : False :=
  w.six a b c d e f (op a d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun had => repeatRow w da had (diag a))
    (fun had =>
      diagonal14 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had hba hbe hbf hcd)
    (fun had => repeatRow w db had hab)
    (fun had => repeatRow w dc had hac)
    (fun had =>
      diagonal16 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had hae hba hbe hbf hcd)
    (fun had => repeatRow w (Ne.symm ed) had hae)

private theorem diagonal12 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = d) (hae : op a e = f) (hba : op b a = c)
    (hbe : op b e = a) (hcd : op c d = e) : False :=
  w.six a b c d e f (op b f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbf => repeatRow w fe hbf hbe)
    (fun hbf => repeatRow w fb hbf (diag b))
    (fun hbf => repeatRow w fa hbf hba)
    (fun hbf =>
      diagonal13 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac hae hba hbe hbf hcd)
    (fun hbf => repeatRow w (Ne.symm eb) (nextX w hbe hbf hae (diag e)) (diag e))
    (fun hbf => fixed w diag (Ne.symm fb) hbf)

private theorem diagonal5 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (hab : op a b = c) (hac : op a c = d) (hba : op b a = c) (hcd : op c d = e) : False :=
  have hbe := nextD w hba hab hac hcd
  split5 a b c d e (op a e)
    (fun hae => repeatRow w ea hae (diag a))
    (fun hae => diagonal6 w diag a b c d e ba ca cb da db dc ea eb ec ed hab hac hae hba hbe hcd)
    (fun hae => repeatRow w eb hae hab)
    (fun hae => repeatRow w ec hae hac)
    (fun hae => fixed w diag (Ne.symm ea) hae)
    (fun f fa fb fc fd fe hae =>
      diagonal12 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac hae hba hbe hcd)

private theorem diagonal4 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hab : op a b = c) (hac : op a c = d) (hba : op b a = c) : False :=
  split4 a b c d (op c d)
    (fun hcd => clash (Ne.symm ca) (nextD w hba hab hac hcd) hba)
    (fun hcd => clash (Ne.symm ba) (nextD w hba hab hac hcd) (diag b))
    (fun hcd => repeatRow w dc hcd (diag c))
    (fun hcd => fixed w diag (Ne.symm dc) hcd)
    (fun e ea eb ec ed hcd => diagonal5 w diag a b c d e ba ca cb da db dc ea eb ec ed hab hac hba hcd)

private theorem diagonal3 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (hab : op a b = c) (hba : op b a = c) : False :=
  split3 a b c (op a c)
    (fun hac => repeatRow w ca hac (diag a))
    (fun hac => repeatRow w ca (nextA w hab hac (diag c) hba) hba)
    (fun hac => repeatRow w cb hac hab)
    (fun d da db dc hac => diagonal4 w diag a b c d ba ca cb da db dc hab hac hba)

private theorem diagonal22 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e : M)
    (ca : c ≠ a)
    (da : d ≠ a) (dc : d ≠ c)
    (eb : e ≠ b) (ed : e ≠ d)
    (hab : op a b = c) (hac : op a c = d) (had : op a d = b) (hba : op b a = d)
    (hbd : op b d = a) (hca : op c a = d) (hdb : op d b = e) : False :=
  have hce := nextD w hca hac had hdb
  have hde := nextA w hbd hba (diag a) hdb
  split5 a b c d e (op c d)
    (fun hcd => repeatRow w (Ne.symm ed) hcd hce)
    (fun hcd => repeatRow w eb (nextD w hac hca hcd hdb) hab)
    (fun hcd => repeatRow w dc hcd (diag c))
    (fun hcd => repeatRow w da hcd hca)
    (fun hcd => clash ca (nextD w hac hca hcd hde) (diag a))
    (fun f _ _ _ _ _ hcd =>
      have hdf := nextB w hac hca hcd hab
      have hed := nextB w hdb hbd hba hdf
      have hef := nextA w hde hdb had hed
      have hda := nextA w hed hef (diag f) hde
      clash dc (nextD w had hda hdf (diag b)) hab)

private theorem diagonal21 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d : M)
    (ca : c ≠ a)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hab : op a b = c) (had : op a d = b) (hba : op b a = d) (hbd : op b d = a) : False :=
  have hac := nextA w hba hbd (diag d) hab
  have hca := nextB w hab hba hbd had
  split4 a b c d (op d b)
    (fun hdb => clash (Ne.symm da) (nextD w hca hac had hdb) hca)
    (fun hdb => fixed w diag db hdb)
    (fun hdb => clash (Ne.symm ca) (nextD w hca hac had hdb) (diag c))
    (fun hdb => repeatRow w (Ne.symm db) hdb (diag d))
    (fun e _ eb _ ed hdb => diagonal22 w diag a b c d e ca da dc eb ed hab hac had hba hbd hca hdb)

private theorem diagonal28 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = e) (had : op a d = b) (haf : op a f = d)
    (hba : op b a = d) (hbd : op b d = e) (hbe : op b e = f) (hda : op d a = b) : False :=
  have hdb := nextA w had haf hbe hda
  have hef := nextB w hdb hbd hbe hda
  have hde := nextA w hbd hba hef hdb
  have hbf := nextD w hba hab hac hde
  w.six a b c d e f (op b c) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbc => repeatRow w (Ne.symm fc) hbc hbf)
    (fun hbc => repeatRow w cb hbc (diag b))
    (fun hbc => fixed w diag (Ne.symm cb) hbc)
    (fun hbc => repeatRow w ca hbc hba)
    (fun hbc => repeatRow w (Ne.symm dc) hbc hbd)
    (fun hbc => repeatRow w (Ne.symm ec) hbc hbe)

private theorem diagonal27 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = e) (had : op a d = b) (hae : op a e = f)
    (haf : op a f = d) (hba : op b a = d) (hbd : op b d = e) (hbe : op b e = f) : False :=
  w.six a b c d e f (op d a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hda => fixed w diag da hda)
    (fun hda =>
      diagonal28 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had haf hba hbd hbe hda)
    (fun hda =>
      have hdc := nextD w hda had hab (diag c)
      clash db (nextD w had hda hdc hba) had)
    (fun hda => repeatRow w (Ne.symm da) hda (diag d))
    (fun hda => repeatRow w ea (nextA w had haf hbe hda) hda)
    (fun hda =>
      have hdf := nextA w had haf hbe hda
      repeatRow w (Ne.symm fa) (nextX w haf hae hdf (diag f)) (diag f))

private theorem diagonal26 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = e) (had : op a d = b) (hae : op a e = f)
    (haf : op a f = d) (hba : op b a = d) (hbd : op b d = e) (hce : op c e = d) : False :=
  w.six a b c d e f (op b e) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbe => fixed w diag (Ne.symm ed) (nextB w hba hab hac hbe))
    (fun hbe => repeatRow w eb hbe (diag b))
    (fun hbe => repeatRow w (Ne.symm eb) (nextX w hbe hbd hce (diag e)) (diag e))
    (fun hbe => repeatRow w ea hbe hba)
    (fun hbe => repeatRow w ed hbe hbd)
    (fun hbe =>
      diagonal27 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had hae haf hba hbd hbe)

private theorem diagonal25 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = e) (had : op a d = b) (hae : op a e = f)
    (hba : op b a = d) (hbd : op b d = e) (hce : op c e = d) : False :=
  w.six a b c d e f (op a f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun haf => repeatRow w fa haf (diag a))
    (fun haf => repeatRow w fd haf had)
    (fun haf => repeatRow w fb haf hab)
    (fun haf =>
      diagonal26 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had hae haf hba hbd hce)
    (fun haf => repeatRow w fc haf hac)
    (fun haf => repeatRow w fe haf hae)

private theorem diagonal24 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (had : op a d = b) (hae : op a e = f) (hba : op b a = d)
    (hbd : op b d = e) (hce : op c e = d) : False :=
  w.six a b c d e f (op a c) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hac => repeatRow w ca hac (diag a))
    (fun hac => repeatRow w (Ne.symm dc) hac had)
    (fun hac => repeatRow w cb hac hab)
    (fun hac => clash (Ne.symm ea) (nextD w hba hab hac (diag d)) hbd)
    (fun hac =>
      diagonal25 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had hae hba hbd hce)
    (fun hac => repeatRow w (Ne.symm ec) hac hae)

private theorem diagonal23 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (hab : op a b = c) (had : op a d = b) (hba : op b a = d) (hbd : op b d = e) : False :=
  have hce := nextB w hab hba hbd had
  split5 a b c d e (op a e)
    (fun hae => repeatRow w ea hae (diag a))
    (fun hae => repeatRow w ed hae had)
    (fun hae => repeatRow w eb hae hab)
    (fun hae => repeatRow w (Ne.symm da) (nextX w had hae hbd (diag d)) (diag d))
    (fun hae => fixed w diag (Ne.symm ea) hae)
    (fun f fa fb fc fd fe hae =>
      diagonal24 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab had hae hba hbd hce)

private theorem diagonal20 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hab : op a b = c) (had : op a d = b) (hba : op b a = d) : False :=
  split4 a b c d (op b d)
    (fun hbd => diagonal21 w diag a b c d ca da db dc hab had hba hbd)
    (fun hbd => repeatRow w db hbd (diag b))
    (fun hbd => repeatRow w (Ne.symm dc) (nextD w hab hba hbd (diag c)) had)
    (fun hbd => repeatRow w da hbd hba)
    (fun e ea eb ec ed hbd => diagonal23 w diag a b c d e ba ca cb da db dc ea eb ec ed hab had hba hbd)

private theorem diagonal32 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = b) (hba : op b a = d) (hbd : op b d = c)
    (hbe : op b e = a) (hca : op c a = f) (hdb : op d b = e) : False :=
  w.six a b c d e f (op f c) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hfc => clash (Ne.symm fa) (nextD w hca hac hab hfc) hca)
    (fun hfc =>
      have hcb := nextD w hca hac hab hfc
      have hde := nextA w hbd hba hcb hdb
      have hbc := nextA w hdb hde (diag e) hbd
      clash (Ne.symm fb) (nextD w hcb hbc hbe (diag a)) hca)
    (fun hfc => fixed w diag fc hfc)
    (fun hfc =>
      have hcd := nextD w hca hac hab hfc
      repeatRow w ed (nextA w hbd hba hcd hdb) (diag d))
    (fun hfc =>
      have hce := nextD w hca hac hab hfc
      repeatRow w eb (nextA w hbd hba hce hdb) hdb)
    (fun hfc => repeatRow w (Ne.symm fc) hfc (diag f))

private theorem diagonal31 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (hab : op a b = c) (hac : op a c = b) (hba : op b a = d) (hbd : op b d = c)
    (hbe : op b e = a) : False :=
  have hdb := nextB w hba hab hac hbe
  split5 a b c d e (op c a)
    (fun hca => fixed w diag ca hca)
    (fun hca => repeatRow w ba (nextA w hac hab (diag b) hca) hca)
    (fun hca => repeatRow w (Ne.symm ca) hca (diag c))
    (fun hca =>
      have hcd := nextA w hac hab (diag b) hca
      have hdc := nextX w hcd hca hbe hdb
      have hcb := nextD w hca hac hab hdc
      clash (Ne.symm dc) (nextD w hdc hcd hcb hba) (diag d))
    (fun hca =>
      have hce := nextA w hac hab (diag b) hca
      repeatRow w (Ne.symm ec) (nextX w hce hca hbe (diag e)) (diag e))
    (fun f fa fb fc fd fe hca =>
      diagonal32 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac hba hbd hbe hca hdb)

private theorem diagonal37 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = b) (haf : op a f = d) (hba : op b a = d)
    (hbc : op b c = a) (hbd : op b d = c) (hca : op c a = e) (hdb : op d b = c) : False :=
  have hce := nextA w hac hab (diag b) hca
  w.six a b c d e f (op c d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hcd => repeatRow w (Ne.symm dc) (nextA w hbd hba hcd hdb) (diag d))
    (fun hcd => repeatRow w (Ne.symm ed) hcd hce)
    (fun hcd => repeatRow w dc hcd (diag c))
    (fun hcd => fixed w diag (Ne.symm dc) hcd)
    (fun hcd => repeatRow w da hcd hca)
    (fun hcd =>
      have hcb := nextX w hbc hbd haf hcd
      clash (Ne.symm fb) (nextD w hcb hbc hba (diag d)) hcd)

private theorem diagonal36 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = b) (haf : op a f = d) (hba : op b a = d)
    (hbd : op b d = c) (hdb : op d b = c) : False :=
  have hbc := nextD w hba hab hac hdb
  w.six a b c d e f (op c a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hca => fixed w diag ca hca)
    (fun hca => clash (Ne.symm ba) (nextD w hca hac hab hbc) hca)
    (fun hca => repeatRow w (Ne.symm ca) hca (diag c))
    (fun hca => clash (Ne.symm db) (nextD w hdb hbd hbc hca) (diag d))
    (fun hca =>
      diagonal37 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac haf hba hbc hbd hca hdb)
    (fun hca =>
      have hdf := nextD w hdb hbd hbc hca
      have hcb := nextX w hbc hbd haf hca
      repeatRow w (Ne.symm fc) (nextA w hbd hba hcb hdb) hdf)

private theorem diagonal38 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hae : op a e = f) (haf : op a f = d) (hba : op b a = d) (hbd : op b d = c)
    (hbe : op b e = f) (hdb : op d b = f) : False :=
  w.six a b c d e f (op d f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hdf => fixed w diag ca (nextB w hbd hdb hdf hba))
    (fun hdf => repeatRow w (Ne.symm ec) (nextA w hdb hdf (diag f) hbd) hbe)
    (fun hdf => repeatRow w ca (nextD w hbd hdb hdf (diag c)) hba)
    (fun hdf => repeatRow w fd hdf (diag d))
    (fun hdf => repeatRow w (Ne.symm fa) (nextX w haf hae hdf (diag f)) (diag f))
    (fun hdf => repeatRow w fb hdf hdb)

private theorem diagonal35 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = b) (hae : op a e = f) (haf : op a f = d)
    (hba : op b a = d) (hbd : op b d = c) (hbe : op b e = f) : False :=
  w.six a b c d e f (op d b) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hdb => clash (Ne.symm da) (nextD w hba hab hac hdb) hba)
    (fun hdb => fixed w diag db hdb)
    (fun hdb =>
      diagonal36 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac haf hba hbd hdb)
    (fun hdb => repeatRow w (Ne.symm db) hdb (diag d))
    (fun hdb => clash (Ne.symm fa) (nextD w hba hab hac hdb) hbe)
    (fun hdb =>
      diagonal38 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hae haf hba hbd hbe hdb)

private theorem diagonal34 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = b) (had : op a d = e) (haf : op a f = d)
    (hba : op b a = d) (hbd : op b d = c) (hbe : op b e = f) : False :=
  w.six a b c d e f (op a e) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hae => repeatRow w ea hae (diag a))
    (fun hae => repeatRow w ec hae hac)
    (fun hae => repeatRow w eb hae hab)
    (fun hae => repeatRow w (Ne.symm fe) hae haf)
    (fun hae => repeatRow w ed hae had)
    (fun hae =>
      diagonal35 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac hae haf hba hbd hbe)

private theorem diagonal33 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = b) (had : op a d = e) (hba : op b a = d)
    (hbd : op b d = c) (hbe : op b e = f) : False :=
  w.six a b c d e f (op a f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun haf => repeatRow w fa haf (diag a))
    (fun haf => repeatRow w fc haf hac)
    (fun haf => repeatRow w fb haf hab)
    (fun haf =>
      diagonal34 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had haf hba hbd hbe)
    (fun haf => repeatRow w fd haf had)
    (fun haf => fixed w diag (Ne.symm fa) haf)

private theorem diagonal30 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (hab : op a b = c) (hac : op a c = b) (had : op a d = e) (hba : op b a = d) : False :=
  have hbd := nextA w hab hac (diag c) hba
  split5 a b c d e (op b e)
    (fun hbe => diagonal31 w diag a b c d e ba ca cb da db dc ea eb ec ed hab hac hba hbd hbe)
    (fun hbe => repeatRow w eb hbe (diag b))
    (fun hbe => repeatRow w ed hbe hbd)
    (fun hbe => repeatRow w ea hbe hba)
    (fun hbe => fixed w diag (Ne.symm eb) hbe)
    (fun f fa fb fc fd fe hbe =>
      diagonal33 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had hba hbd hbe)

private theorem diagonal41 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = d) (had : op a d = e) (hba : op b a = d)
    (hbd : op b d = a) (hca : op c a = f) (hdb : op d b = e) : False :=
  w.six a b c d e f (op e d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hed =>
      have hda := nextD w hdb hbd hba hed
      repeatRow w ec (nextD w had hda hdb (diag e)) hac)
    (fun hed => clash (Ne.symm eb) (nextD w hdb hbd hba hed) hdb)
    (fun hed =>
      have hdc := nextD w hdb hbd hba hed
      repeatRow w fc (nextA w hac hab hdc hca) (diag c))
    (fun hed => fixed w diag ed hed)
    (fun hed => repeatRow w (Ne.symm ed) hed (diag e))
    (fun hed =>
      have hdf := nextD w hdb hbd hba hed
      repeatRow w fa (nextA w hac hab hdf hca) hca)

private theorem diagonal40 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = d) (had : op a d = e) (hba : op b a = d)
    (hbd : op b d = a) (hca : op c a = f) : False :=
  have haf := nextD w hab hba hbd hca
  w.six a b c d e f (op d b) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hdb => repeatRow w (Ne.symm ba) (nextA w hbd hba (diag a) hdb) hdb)
    (fun hdb => fixed w diag db hdb)
    (fun hdb =>
      have hdc := nextA w hbd hba (diag a) hdb
      have hcd := nextX w hdc hdb haf hca
      have hda := nextD w hdb hbd hba hcd
      repeatRow w fd (nextA w hac hab hda hca) hcd)
    (fun hdb => repeatRow w (Ne.symm db) hdb (diag d))
    (fun hdb =>
      diagonal41 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had hba hbd hca hdb)
    (fun hdb =>
      have hdf := nextA w hbd hba (diag a) hdb
      repeatRow w (Ne.symm fd) (nextX w hdf hdb haf (diag f)) (diag f))

private theorem diagonal39 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (hab : op a b = c) (hac : op a c = d) (had : op a d = e) (hba : op b a = d) : False :=
  have hbd := nextD w hba hab hac (diag d)
  split5 a b c d e (op c a)
    (fun hca => fixed w diag ca hca)
    (fun hca => clash (Ne.symm cb) (nextD w hab hba hbd hca) hab)
    (fun hca => repeatRow w (Ne.symm ca) hca (diag c))
    (fun hca => clash (Ne.symm eb) (nextD w hab hba hbd hca) had)
    (fun hca =>
      have hce := nextD w hca hac had (diag e)
      have hae := nextD w hab hba hbd hca
      have hda := nextB w hac hca hce hab
      have hdb := nextD w hda had hae (diag b)
      repeatRow w ea (nextD w hdb hbd hba had) hda)
    (fun f fa fb fc fd fe hca =>
      diagonal40 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had hba hbd hca)

private theorem diagonal45 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hac : op a c = f) (hba : op b a = d) (hbc : op b c = a) (hbd : op b d = e) : False :=
  w.six a b c d e f (op b f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbf => repeatRow w fc hbf hbc)
    (fun hbf => repeatRow w fb hbf (diag b))
    (fun hbf => repeatRow w (Ne.symm cb) (nextX w hbc hbf hac (diag c)) (diag c))
    (fun hbf => repeatRow w fa hbf hba)
    (fun hbf => repeatRow w fd hbf hbd)
    (fun hbf => fixed w diag (Ne.symm fb) hbf)

private theorem diagonal44 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = f) (haf : op a f = b) (hba : op b a = d)
    (hbc : op b c = a) : False :=
  w.six a b c d e f (op b d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbd => repeatRow w dc hbd hbc)
    (fun hbd => repeatRow w db hbd (diag b))
    (fun hbd => clash (Ne.symm fb) (nextD w hab hba hbd (diag c)) hac)
    (fun hbd => repeatRow w da hbd hba)
    (fun hbd =>
      diagonal45 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hac hba hbc hbd)
    (fun hbd => fixed w diag (Ne.symm fc) (nextB w hab hba hbd haf))

private theorem diagonal43 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = f) (had : op a d = e) (hba : op b a = d)
    (hdf : op d f = c) : False :=
  have hbc := nextD w hba hab hac hdf
  w.six a b c d e f (op a f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun haf => repeatRow w fa haf (diag a))
    (fun haf =>
      diagonal44 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac haf hba hbc)
    (fun haf => repeatRow w fb haf hab)
    (fun haf => repeatRow w (Ne.symm fa) (nextX w haf hac hdf (diag f)) (diag f))
    (fun haf => repeatRow w fd haf had)
    (fun haf => repeatRow w fc haf hac)

private theorem diagonal49 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (had : op a d = e) (hae : op a e = b) (hbd : op b d = f)
    (hcf : op c f = e) (hea : op e a = c) : False :=
  have hec := nextD w hea hae hab (diag c)
  w.six a b c d e f (op c e) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hce => repeatRow w (Ne.symm ea) (nextA w hec hea (diag a) hce) hce)
    (fun hce => repeatRow w (Ne.symm dc) (nextB w hce hec hea hcf) hbd)
    (fun hce => repeatRow w ec hce (diag c))
    (fun hce =>
      have hcd := nextA w hec hea (diag a) hce
      repeatRow w (Ne.symm dc) (nextX w hcd hce had (diag d)) (diag d))
    (fun hce => repeatRow w (Ne.symm fe) hce hcf)
    (fun hce => repeatRow w ba (nextD w hec hce hcf hae) hea)

private theorem diagonal48 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (had : op a d = e) (hae : op a e = b) (hba : op b a = d)
    (hbd : op b d = f) (hbe : op b e = a) : False :=
  have hcf := nextB w hab hba hbd hae
  w.six a b c d e f (op e a) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hea => fixed w diag ea hea)
    (fun hea =>
      have heb := nextA w hae had hba hea
      have hbc := nextD w hbe heb hea hab
      clash (Ne.symm ea) (nextD w hea hae hab hbc) (diag e))
    (fun hea =>
      diagonal49 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab had hae hbd hcf hea)
    (fun hea =>
      have hed := nextA w hae had hba hea
      repeatRow w (Ne.symm dc) (nextB w hea hae hab hed) (diag d))
    (fun hea => repeatRow w (Ne.symm ea) hea (diag e))
    (fun hea =>
      have hef := nextA w hae had hba hea
      repeatRow w (Ne.symm fc) (nextB w hea hae hab hef) (diag f))

private theorem diagonal47 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = f) (had : op a d = e) (hae : op a e = b)
    (hba : op b a = d) (hbe : op b e = a) : False :=
  w.six a b c d e f (op b d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbd => repeatRow w (Ne.symm ed) hbd hbe)
    (fun hbd => repeatRow w db hbd (diag b))
    (fun hbd => clash (Ne.symm fb) (nextD w hab hba hbd (diag c)) hac)
    (fun hbd => repeatRow w da hbd hba)
    (fun hbd => fixed w diag (Ne.symm ec) (nextB w hab hba hbd hae))
    (fun hbd =>
      diagonal48 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab had hae hba hbd hbe)

private theorem diagonal51 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = f) (hae : op a e = d) (haf : op a f = b)
    (hba : op b a = d) (hbe : op b e = a) : False :=
  w.six a b c d e f (op b d) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hbd => repeatRow w (Ne.symm ed) hbd hbe)
    (fun hbd => repeatRow w db hbd (diag b))
    (fun hbd => clash (Ne.symm fb) (nextD w hab hba hbd (diag c)) hac)
    (fun hbd => repeatRow w da hbd hba)
    (fun hbd => repeatRow w (Ne.symm eb) (nextX w hbe hbd hae (diag e)) (diag e))
    (fun hbd => fixed w diag (Ne.symm fc) (nextB w hab hba hbd haf))

private theorem diagonal50 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = f) (had : op a d = e) (hae : op a e = d)
    (hba : op b a = d) (hbe : op b e = a) : False :=
  w.six a b c d e f (op a f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun haf => repeatRow w fa haf (diag a))
    (fun haf =>
      diagonal51 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac hae haf hba hbe)
    (fun haf => repeatRow w fb haf hab)
    (fun haf => repeatRow w fe haf hae)
    (fun haf => repeatRow w fd haf had)
    (fun haf => repeatRow w fc haf hac)

private theorem diagonal46 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = f) (had : op a d = e) (hba : op b a = d)
    (hdf : op d f = e) : False :=
  have hbe := nextD w hba hab hac hdf
  w.six a b c d e f (op a e) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hae => repeatRow w ea hae (diag a))
    (fun hae =>
      diagonal47 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had hae hba hbe)
    (fun hae => repeatRow w eb hae hab)
    (fun hae =>
      diagonal50 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had hae hba hbe)
    (fun hae => repeatRow w ed hae had)
    (fun hae => repeatRow w ec hae hac)

private theorem diagonal42 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e f : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) (fd : f ≠ d) (fe : f ≠ e)
    (hab : op a b = c) (hac : op a c = f) (had : op a d = e) (hba : op b a = d) : False :=
  w.six a b c d e f (op d f) ba ca cb da db dc ea eb ec ed fa fb fc fd fe
    (fun hdf => clash (Ne.symm da) (nextD w hba hab hac hdf) hba)
    (fun hdf => clash (Ne.symm ba) (nextD w hba hab hac hdf) (diag b))
    (fun hdf =>
      diagonal43 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had hba hdf)
    (fun hdf => repeatRow w fd hdf (diag d))
    (fun hdf =>
      diagonal46 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had hba hdf)
    (fun hdf => fixed w diag (Ne.symm fd) hdf)

private theorem diagonal29 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (hab : op a b = c) (had : op a d = e) (hba : op b a = d) : False :=
  split5 a b c d e (op a c)
    (fun hac => repeatRow w ca hac (diag a))
    (fun hac => diagonal30 w diag a b c d e ba ca cb da db dc ea eb ec ed hab hac had hba)
    (fun hac => repeatRow w cb hac hab)
    (fun hac => diagonal39 w diag a b c d e ba ca cb da db dc ea eb ec ed hab hac had hba)
    (fun hac => repeatRow w (Ne.symm dc) hac had)
    (fun f fa fb fc fd fe hac =>
      diagonal42 w diag a b c d e f ba ca cb da db dc ea eb ec ed fa fb fc fd fe hab hac had hba)

private theorem diagonal19 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hab : op a b = c) (hba : op b a = d) : False :=
  split4 a b c d (op a d)
    (fun had => repeatRow w da had (diag a))
    (fun had => diagonal20 w diag a b c d ba ca cb da db dc hab had hba)
    (fun had => repeatRow w db had hab)
    (fun had => fixed w diag (Ne.symm da) had)
    (fun e ea eb ec ed had => diagonal29 w diag a b c d e ba ca cb da db dc ea eb ec ed hab had hba)

private theorem diagonal2 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (hab : op a b = c) : False :=
  split3 a b c (op b a)
    (fun hba => fixed w diag ba hba)
    (fun hba => repeatRow w (Ne.symm ba) hba (diag b))
    (fun hba => diagonal3 w diag a b c ba ca cb hab hba)
    (fun d da db dc hba => diagonal19 w diag a b c d ba ca cb da db dc hab hba)

private theorem diagonal1 {M : Type} {op : M → M → M} (w : Facts op) (diag : ∀ t, op t t = t)
    (a b : M)
    (ba : b ≠ a) : False :=
  split2 a b (op a b)
    (fun hab => repeatRow w ba hab (diag a))
    (fun hab => fixed w diag (Ne.symm ba) hab)
    (fun c ca cb hab => diagonal2 w diag a b c ba ca cb hab)

/-- Constructive version with any carrier admitting equality tests and no seven
pairwise distinct elements. The operation has no hypotheses besides the law. -/
theorem trivial_of_card_le_six {M : Type} [DecidableEq M] {op : M → M → M}
    (h : AtMostSix M) (H : Holds op) : ∀ a b : M, a = b :=
  have w := factsOf h H
  have diag : ∀ a, op a a = a :=
    fun a => Decidable.byContradiction (fun ha => nonDiagonal1 w a (op a a) ha rfl)
  fun a b => Decidable.byContradiction (fun e => diagonal1 w diag a b (Ne.symm e))

theorem no_model {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 6) :
    ¬ ∃ G : Fin n → Fin n → Fin n, ∀ x y, x = G y (G (G y x) (G x (G x y))) :=
  fun ⟨G, h⟩ =>
    have e := trivial_of_card_le_six (op := G) (finAtMostSix hi) h
      ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) lo⟩ ⟨1, lo⟩
    (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val e)

theorem no_model_2 : ¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y : Fin 2, x = G y (G (G y x) (G x (G x y))) :=
  no_model (by decide) (by decide)

theorem no_model_3 : ¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y : Fin 3, x = G y (G (G y x) (G x (G x y))) :=
  no_model (by decide) (by decide)

theorem no_model_4 : ¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y : Fin 4, x = G y (G (G y x) (G x (G x y))) :=
  no_model (by decide) (by decide)

theorem no_model_5 : ¬ ∃ G : Fin 5 → Fin 5 → Fin 5, ∀ x y : Fin 5, x = G y (G (G y x) (G x (G x y))) :=
  no_model (by decide) (by decide)

theorem no_model_6 : ¬ ∃ G : Fin 6 → Fin 6 → Fin 6, ∀ x y : Fin 6, x = G y (G (G y x) (G x (G x y))) :=
  no_model (by decide) (by decide)

/-- The operation `x ◇ y = 5 x + 3 y (mod 7)` on `Fin 7`. -/
def mul (x y : Fin 7) : Fin 7 := ⟨(5 * x.val + 3 * y.val) % 7, Nat.mod_lt _ (by decide)⟩

/-- The model satisfies law 9435. -/
theorem model_law9435 : ∀ x y : Fin 7, x = (mul y (mul (mul y x) (mul x (mul x y)))) := by decide +kernel

theorem model_law : ∀ x y : Fin 7, x = mul y (mul (mul y x) (mul x (mul x y))) :=
  model_law9435

/-- The model violates the trivial law `x = y` (at `(0, 1)`). -/
theorem model_not_trivial : (⟨0, by decide⟩ : Fin 7) ≠ (⟨1, by decide⟩ : Fin 7) := by decide

/-- **Law 9435 does not imply the trivial law `x = y`.** -/
theorem law9435_not_implies_trivial :
    ¬ ∀ (M : Type) (op : M → M → M), (∀ x y : M, x = (op y (op (op y x) (op x (op x y))))) → ∀ x y : M, x = y :=
  fun H => model_not_trivial (H (Fin 7) mul model_law9435 (⟨0, by decide⟩ : Fin 7) (⟨1, by decide⟩ : Fin 7))

/-- The model violates commutativity (at `(0, 1)`). -/
theorem model_not_commutative : (mul (⟨0, by decide⟩ : Fin 7) (⟨1, by decide⟩ : Fin 7)) ≠ (mul (⟨1, by decide⟩ : Fin 7) (⟨0, by decide⟩ : Fin 7)) := by decide

/-- **Law 9435 does not imply commutativity.** -/
theorem law9435_not_implies_commutative :
    ¬ ∀ (M : Type) (op : M → M → M), (∀ x y : M, x = (op y (op (op y x) (op x (op x y))))) → ∀ x y : M, (op x y) = (op y x) :=
  fun H => model_not_commutative (H (Fin 7) mul model_law9435 (⟨0, by decide⟩ : Fin 7) (⟨1, by decide⟩ : Fin 7))

/-- The model violates associativity (at `(0, 0, 1)`). -/
theorem model_not_associative : (mul (⟨0, by decide⟩ : Fin 7) (mul (⟨0, by decide⟩ : Fin 7) (⟨1, by decide⟩ : Fin 7))) ≠ (mul (mul (⟨0, by decide⟩ : Fin 7) (⟨0, by decide⟩ : Fin 7)) (⟨1, by decide⟩ : Fin 7)) := by decide

/-- **Law 9435 does not imply associativity.** -/
theorem law9435_not_implies_associative :
    ¬ ∀ (M : Type) (op : M → M → M), (∀ x y : M, x = (op y (op (op y x) (op x (op x y))))) → ∀ x y z : M, (op x (op y z)) = (op (op x y) z) :=
  fun H => model_not_associative (H (Fin 7) mul model_law9435 (⟨0, by decide⟩ : Fin 7) (⟨0, by decide⟩ : Fin 7) (⟨1, by decide⟩ : Fin 7))

theorem summary :
    (∃ G : Fin 7 → Fin 7 → Fin 7, ∀ x y : Fin 7, x = G y (G (G y x) (G x (G x y)))) ∧
    (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y : Fin 2, x = G y (G (G y x) (G x (G x y)))) ∧
    (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y : Fin 3, x = G y (G (G y x) (G x (G x y)))) ∧
    (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y : Fin 4, x = G y (G (G y x) (G x (G x y)))) :=
  ⟨⟨mul, model_law⟩, no_model_2, no_model_3, no_model_4⟩

theorem minimal_model_7 :
    (∃ G : Fin 7 → Fin 7 → Fin 7, ∀ x y : Fin 7, x = G y (G (G y x) (G x (G x y)))) ∧
    (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y : Fin 2, x = G y (G (G y x) (G x (G x y)))) ∧
    (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y : Fin 3, x = G y (G (G y x) (G x (G x y)))) ∧
    (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y : Fin 4, x = G y (G (G y x) (G x (G x y)))) ∧
    (¬ ∃ G : Fin 5 → Fin 5 → Fin 5, ∀ x y : Fin 5, x = G y (G (G y x) (G x (G x y)))) ∧
    (¬ ∃ G : Fin 6 → Fin 6 → Fin 6, ∀ x y : Fin 6, x = G y (G (G y x) (G x (G x y)))) :=
  ⟨⟨mul, model_law⟩, no_model_2, no_model_3, no_model_4, no_model_5, no_model_6⟩

end Crystal.Order5.Law9435
