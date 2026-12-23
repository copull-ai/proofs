set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

/-!
# Finite lower bounds for identities with five products

Every proof is a direct argument in an arbitrary carrier. The only size
assumption rules out a tuple of 5 pairwise distinct points. For a queried
product z, the refutations of z = a,... supply precisely the inequalities
needed to treat z itself as the next distinct point. No ordering of the
elements or choice of representatives is assumed.
-/

namespace Crystal.Order5.OpenLaws

/-- In a carrier of this size any list of 5 distinct elements is impossible. -/
def AtMostFour (M : Type) : Prop :=
  ∀ a b c d e : M,
    b ≠ a →
    c ≠ a → c ≠ b →
    d ≠ a → d ≠ b → d ≠ c →
    e ≠ a → e ≠ b → e ≠ c → e ≠ d → False

end Crystal.Order5.OpenLaws

namespace Crystal.Order5.OpenLaws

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

theorem finAtMostFour {n : Nat} (hn : n ≤ 4) : AtMostFour (Fin n) :=
  fun a b c d e
    ba ca cb da db dc ea eb ec ed =>
  bound5
    (Nat.lt_of_lt_of_le a.isLt hn)
    (Nat.lt_of_lt_of_le b.isLt hn)
    (Nat.lt_of_lt_of_le c.isLt hn)
    (Nat.lt_of_lt_of_le d.isLt hn)
    (Nat.lt_of_lt_of_le e.isLt hn)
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

private theorem clash {M : Type} {x y z : M} (e : y ≠ z) (h : x = y) (h' : x = z) : False :=
  e (h.symm.trans h')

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

namespace Law12294

def Holds {M : Type} (op : M → M → M) : Prop :=
  ∀ x y z, x = op y (op (op (op z y) x) (op x y))

private theorem forward {M : Type} {op : M → M → M} (w : Holds op)
    {x y z t1 t2 t3 t4 : M}
    (h1 : op z y = t1)
    (h2 : op t1 x = t2)
    (h3 : op x y = t3)
    (h4 : op t2 t3 = t4)
    : op y t4 = x := by
  have e := (w x y z).symm
  rw [h1, h2, h3, h4] at e
  exact e

private theorem nonDiagonal5 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hbb : op b b = a) (hbc : op b c = b)
    (hca : op c a = c) (hcb : op c b = d) (hcc : op c c = b) : False :=
  have had := forward w hca hca haa hcb
  lim a b c d (op b d) ba ca cb da db dc
    (fun hbd =>
      have hdc := forward w had hab hbd hca
      clash db (forward w hbc hbd hdc hab) hcc)
    (fun hbd => clash ca (forward w hab hcc hcb hbd) hbb)
    (fun hbd => clash cb (forward w hab hcc hcb hbd) hbc)
    (fun hbd => clash (Ne.symm dc) (forward w hab hcc hcb hbd) hbd)

private theorem nonDiagonal4 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) (hbb : op b b = a) (hca : op c a = c) : False :=
  have hbc := forward w hbb hab hbb hca
  have hcc := forward w hbc hbb hbc hab
  split3 a b c (op c b)
    (fun hcb => clash (Ne.symm ba) (forward w hca hca haa hcb) haa)
    (fun hcb => clash (Ne.symm ca) (forward w hca hca haa hcb) hab)
    (fun hcb => clash ca (forward w hab hcc hcb hbc) hbb)
    (fun d da db dc hcb => nonDiagonal5 w lim a b c d ba ca cb da db dc haa hab hbb hbc hca hcb hcc)

private theorem nonDiagonal6 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hbb : op b b = a) (hca : op c a = d) : False :=
  have hbd := forward w hbb hab hbb hca
  lim a b c d (op b c) ba ca cb da db dc
    (fun hbc =>
      have hba := forward w hbb haa hab hbc
      clash (Ne.symm cb) (forward w haa hbb hba haa) hab)
    (fun hbc =>
      have hcc := forward w hbc hbb hbc hab
      clash (Ne.symm dc) (forward w hbc hbc hcc hbb) hca)
    (fun hbc => clash (Ne.symm ca) (forward w hbb haa hab hbc) hbc)
    (fun hbc => clash (Ne.symm ba) (forward w hbb haa hab hbc) hbd)

private theorem nonDiagonal3 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) (hbb : op b b = a) : False :=
  split3 a b c (op c a)
    (fun hca => clash (Ne.symm ba) (forward w hca haa haa hbb) haa)
    (fun hca => clash ba (forward w hbb hab hbb hca) hbb)
    (fun hca => nonDiagonal4 w lim a b c ba ca cb haa hab hbb hca)
    (fun d da db dc hca => nonDiagonal6 w lim a b c d ba ca cb da db dc haa hab hbb hca)

private theorem nonDiagonal2 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b : M)
    (ba : b ≠ a)
    (haa : op a a = b) (hbb : op b b = a) : False :=
  split2 a b (op a b)
    (fun hab => clash ba (forward w hab hab hbb haa) hbb)
    (fun hab => clash ba (forward w hab hbb hbb haa) hbb)
    (fun c ca cb hab => nonDiagonal3 w lim a b c ba ca cb haa hab hbb)

private theorem nonDiagonal11 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hac : op a c = d) (had : op a d = a) (hba : op b a = c)
    (hbb : op b b = b) (hbc : op b c = a) (hcb : op c b = d) (hdc : op d c = a) : False :=
  lim a b c d (op d d) ba ca cb da db dc
    (fun hdd =>
      have hdb := forward w had had hdd haa
      have hbd := forward w hcb hdb hbb hdb
      clash (Ne.symm db) (forward w hbd hbb hbd hbb) hdb)
    (fun hdd =>
      have hcc := forward w hac hdd hdc hba
      clash (Ne.symm dc) (forward w hbc hac hcc hdd) hcb)
    (fun hdd => clash dc (forward w had had hdd hac) hdd)
    (fun hdd =>
      have hda := forward w had had hdd had
      clash (Ne.symm da) (forward w hdd hda had hda) hdd)

private theorem nonDiagonal10 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (had : op a d = a) (hba : op b a = c) (hbb : op b b = b)
    (hbc : op b c = a) (hcb : op c b = d) (hdc : op d c = a) : False :=
  lim a b c d (op a c) ba ca cb da db dc
    (fun hac =>
      have hcc := forward w hac haa hac hba
      clash (Ne.symm dc) (forward w hac hac hcc haa) hcb)
    (fun hac => clash (Ne.symm da) (forward w hbc haa hac hbb) hcb)
    (fun hac =>
      have hca := forward w hbc haa hac hbc
      clash cb (forward w hca hac hca hca) haa)
    (fun hac => nonDiagonal11 w lim a b c d ba ca cb da db dc haa hac had hba hbb hbc hcb hdc)

private theorem nonDiagonal9 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hba : op b a = c) (hbb : op b b = b) (hcb : op c b = d) : False :=
  have had := forward w haa hba haa hcb
  have hdc := forward w had haa had hba
  lim a b c d (op b c) ba ca cb da db dc
    (fun hbc => nonDiagonal10 w lim a b c d ba ca cb da db dc haa had hba hbb hbc hcb hdc)
    (fun hbc => clash (Ne.symm db) (forward w hbc hbb hbc hbb) hcb)
    (fun hbc =>
      have hca := forward w hbc hcb hbc hdc
      clash ca (forward w haa hbc hca hcb) had)
    (fun hbc => clash ba (forward w haa hbb hba hbc) had)

private theorem nonDiagonal8 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hba : op b a = c) (hbb : op b b = b) : False :=
  split3 a b c (op c b)
    (fun hcb => clash (Ne.symm ba) (forward w haa hba haa hcb) haa)
    (fun hcb =>
      have hab := forward w haa hba haa hcb
      clash (Ne.symm cb) (forward w hab hab hbb hab) hba)
    (fun hcb =>
      have hbc := forward w hcb hcb hbb hcb
      clash (Ne.symm cb) (forward w hbc hbb hbc hbb) hcb)
    (fun d da db dc hcb => nonDiagonal9 w lim a b c d ba ca cb da db dc haa hba hbb hcb)

private theorem nonDiagonal7 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b : M)
    (ba : b ≠ a)
    (haa : op a a = b) (hbb : op b b = b) : False :=
  split2 a b (op b a)
    (fun hba =>
      have hab := forward w hba haa haa hbb
      clash (Ne.symm ba) (forward w hbb hba hab haa) hbb)
    (fun hba =>
      have hab := forward w haa hba haa hbb
      clash (Ne.symm ba) (forward w hab haa hab hba) hbb)
    (fun c ca cb hba => nonDiagonal8 w lim a b c ba ca cb haa hba hbb)

private theorem nonDiagonal14 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hab : op a b = c) (hac : op a c = a) (hba : op b a = a) (hca : op c a = a)
    (hcc : op c c = d) : False :=
  lim a b c d (op a d) ba ca cb da db dc
    (fun had => clash ca (forward w hac hac hcc had) hca)
    (fun had =>
      have hdc := forward w had hba had hab
      clash da (forward w hac had hdc hba) hca)
    (fun had => clash (Ne.symm dc) (forward w hac hac hcc had) hcc)
    (fun had =>
      have hcd := forward w hac hac hcc had
      have hdd := forward w hcd hca had had
      have hda := forward w hdd hac hcd hac
      clash dc (forward w hcd hcd hdd hca) hda)

private theorem nonDiagonal13 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hba : op b a = a) (hbb : op b b = c) : False :=
  have hac := forward w hba haa haa hbb
  have hca := forward w hac haa hac hba
  have hab := forward w hba hac hca haa
  split3 a b c (op c c)
    (fun hcc =>
      have hcb := forward w hac hac hcc haa
      clash ba (forward w hab hcb hbb hcc) hba)
    (fun hcc =>
      have hcb := forward w hcc hba hac haa
      clash ba (forward w hab hcb hbb hac) hba)
    (fun hcc =>
      have hcb := forward w hcc hca hac haa
      clash ba (forward w hab hcb hbb hac) hba)
    (fun d da db dc hcc => nonDiagonal14 w lim a b c d ba ca cb da db dc hab hac hba hca hcc)

private theorem nonDiagonal17 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hac : op a c = a) (hba : op b a = b)
    (hbb : op b b = c) (hcb : op c b = a) (hcc : op c c = b) : False :=
  have hcd := forward w hac hac hcc hab
  lim a b c d (op b d) ba ca cb da db dc
    (fun hbd => clash (Ne.symm ba) (forward w hcb haa hab hbd) hba)
    (fun hbd => clash (Ne.symm ca) (forward w hcb haa hab hbd) hbb)
    (fun hbd =>
      have hbc := forward w hcb haa hab hbd
      have hda := forward w hbd hcb hbd hac
      clash cb (forward w hbd hcc hcd hbc) hda)
    (fun hbd => clash (Ne.symm da) (forward w hcb haa hab hbd) hbd)

private theorem nonDiagonal16 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hac : op a c = a) (hba : op b a = b) (hbb : op b b = c)
    (hcb : op c b = a) (hcc : op c c = b) : False :=
  split3 a b c (op a b)
    (fun hab => clash (Ne.symm ca) (forward w hab haa hab hba) hbb)
    (fun hab => clash (Ne.symm cb) (forward w hab hbb hbb hcc) hbb)
    (fun hab => clash (Ne.symm cb) (forward w hcb hab hbb hcc) hbb)
    (fun d da db dc hab => nonDiagonal17 w lim a b c d ba ca cb da db dc haa hab hac hba hbb hcb hcc)

private theorem nonDiagonal19 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hac : op a c = a) (had : op a d = d) (hcb : op c b = a) (hcc : op c c = d) : False :=
  have hcd := forward w hac hac hcc had
  lim a b c d (op d d) ba ca cb da db dc
    (fun hdd =>
      have hda := forward w hdd hac hcd hac
      have hdc := forward w hdd had hdd hda
      clash (Ne.symm da) (forward w had hda had hcd) hdc)
    (fun hdd =>
      have hda := forward w hcd hcd hdd hcb
      clash (Ne.symm ca) (forward w hcc hda hac hda) hcd)
    (fun hdd => clash dc (forward w had hdd hdd hcc) hdd)
    (fun hdd =>
      have hdc := forward w hcd hcd hdd hcd
      clash (Ne.symm dc) (forward w had hdc hcd hdc) hdd)

private theorem nonDiagonal18 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hac : op a c = a) (hba : op b a = b) (hbb : op b b = c)
    (hcb : op c b = a) (hcc : op c c = d) : False :=
  lim a b c d (op a d) ba ca cb da db dc
    (fun had =>
      have hdb := forward w had haa had hba
      clash dc (forward w hcb had hdb haa) hbb)
    (fun had => clash ca (forward w hac hac hcc had) hcb)
    (fun had => clash (Ne.symm dc) (forward w hac hac hcc had) hcc)
    (fun had => nonDiagonal19 w lim a b c d ba ca cb da db dc hac had hcb hcc)

private theorem nonDiagonal15 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hba : op b a = b) (hbb : op b b = c) : False :=
  have hac := forward w haa hba haa hbb
  have hcb := forward w hac haa hac hba
  split3 a b c (op c c)
    (fun hcc => clash ca (forward w hac hac hcc haa) hcb)
    (fun hcc => nonDiagonal16 w lim a b c ba ca cb haa hac hba hbb hcb hcc)
    (fun hcc =>
      have hca := forward w hac hac hcc hac
      clash (Ne.symm ba) (forward w hca hca haa hcb) haa)
    (fun d da db dc hcc => nonDiagonal18 w lim a b c d ba ca cb da db dc haa hac hba hbb hcb hcc)

private theorem nonDiagonal20 {M : Type} {op : M → M → M} (w : Holds op)
    (a b c : M)
    (ba : b ≠ a)
    (cb : c ≠ b)
    (haa : op a a = b) (hba : op b a = c) (hbb : op b b = c) : False :=
  split3 a b c (op c b)
    (fun hcb => clash (Ne.symm ba) (forward w haa hba haa hcb) haa)
    (fun hcb =>
      have hab := forward w haa hba haa hcb
      have hbc := forward w hab haa hab hba
      clash (Ne.symm cb) (forward w hbb hcb hbb hbc) hba)
    (fun hcb =>
      have hac := forward w haa hba haa hcb
      have hcc := forward w hac haa hac hba
      clash (Ne.symm cb) (forward w hbb hcb hbb hcc) hba)
    (fun _ _ _ _ hcb =>
      have had := forward w haa hba haa hcb
      have hdc := forward w had haa had hba
      clash (Ne.symm cb) (forward w hbb hcb hbb hdc) hba)

private theorem nonDiagonal22 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hba : op b a = d) (hbb : op b b = c) (hdb : op d b = b) : False :=
  have hab := forward w haa hba haa hdb
  have hbd := forward w hab haa hab hba
  lim a b c d (op c c) ba ca cb da db dc
    (fun hcc => clash (Ne.symm db) (forward w hdb hbb hbb hcc) hba)
    (fun hcc => clash (Ne.symm cb) (forward w hdb hbb hbb hcc) hbb)
    (fun hcc =>
      have hbc := forward w hdb hbb hbb hcc
      have hcb := forward w hbc hbc hcc hbc
      clash (Ne.symm cb) (forward w hbc hbb hbc hcb) hcc)
    (fun hcc => clash ba (forward w hdb hbb hbb hcc) hbd)

private theorem nonDiagonal24 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hac : op a c = a) (hba : op b a = d) (hbb : op b b = c) (hcc : op c c = b)
    (hdb : op d b = c) : False :=
  lim a b c d (op a b) ba ca cb da db dc
    (fun hab => clash (Ne.symm db) (forward w hab hab hbb hac) hba)
    (fun hab => clash (Ne.symm cb) (forward w hab hbb hbb hcc) hbb)
    (fun hab => clash cb (forward w hac hac hcc hab) hcc)
    (fun hab => clash (Ne.symm cb) (forward w hab hdb hbb hcc) hbb)

private theorem nonDiagonal25 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hac : op a c = a) (hba : op b a = d) (hcc : op c c = d)
    (hcd : op c d = a) (hdb : op d b = c) : False :=
  lim a b c d (op a d) ba ca cb da db dc
    (fun had =>
      have hdd := forward w had haa had hba
      clash dc (forward w had had hdd haa) hdb)
    (fun had =>
      have hdc := forward w had hba had hdb
      clash da (forward w hac had hdc hba) hcd)
    (fun had => clash (Ne.symm dc) (forward w hac hac hcc had) hcc)
    (fun had => clash ca (forward w hac hac hcc had) hcd)

private theorem nonDiagonal23 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hba : op b a = d) (hbb : op b b = c) (hdb : op d b = c) : False :=
  have hac := forward w haa hba haa hdb
  have hcd := forward w hac haa hac hba
  lim a b c d (op c c) ba ca cb da db dc
    (fun hcc =>
      have hcb := forward w hac hac hcc haa
      clash (Ne.symm db) (forward w hbb hcb hbb hcc) hba)
    (fun hcc => nonDiagonal24 w lim a b c d ba ca cb da db dc hac hba hbb hcc hdb)
    (fun hcc =>
      have hca := forward w hac hac hcc hac
      clash (Ne.symm ca) (forward w hcc hca hac hca) hcc)
    (fun hcc => nonDiagonal25 w lim a b c d ba ca cb da db dc haa hac hba hcc hcd hdb)

private theorem nonDiagonal27 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hba : op b a = d) (hbb : op b b = c) (hdb : op d b = d) (hdc : op d c = c) : False :=
  have hbc := forward w hdb hdb hbb hdc
  lim a b c d (op c c) ba ca cb da db dc
    (fun hcc =>
      have hcd := forward w hbc hbc hcc hba
      clash db (forward w hbb hcd hdb hcd) hbc)
    (fun hcc => clash cb (forward w hbc hbc hcc hbb) hcc)
    (fun hcc =>
      have hcb := forward w hbc hbc hcc hbc
      clash (Ne.symm cb) (forward w hbc hbb hbc hcb) hcc)
    (fun hcc =>
      have hcd := forward w hcc hdb hbc hdb
      have hcb := forward w hcc hdc hcc hcd
      clash dc (forward w hdc hcd hdc hbc) hcb)

private theorem nonDiagonal26 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hba : op b a = d) (hbb : op b b = c) (hdb : op d b = d) : False :=
  have had := forward w haa hba haa hdb
  have hdd := forward w had haa had hba
  lim a b c d (op d c) ba ca cb da db dc
    (fun hdc => clash (Ne.symm db) (forward w hdb hdb hbb hdc) hba)
    (fun hdc => clash (Ne.symm cb) (forward w hdb hdb hbb hdc) hbb)
    (fun hdc => nonDiagonal27 w lim a b c d ba ca cb da db dc hba hbb hdb hdc)
    (fun hdc =>
      have hbd := forward w hdb hdb hbb hdc
      clash da (forward w hbd hbd hdd hba) hdd)

private theorem nonDiagonal21 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hba : op b a = d) (hbb : op b b = c) : False :=
  lim a b c d (op d b) ba ca cb da db dc
    (fun hdb => clash (Ne.symm ba) (forward w haa hba haa hdb) haa)
    (fun hdb => nonDiagonal22 w lim a b c d ba ca cb da db dc haa hba hbb hdb)
    (fun hdb => nonDiagonal23 w lim a b c d ba ca cb da db dc haa hba hbb hdb)
    (fun hdb => nonDiagonal26 w lim a b c d ba ca cb da db dc haa hba hbb hdb)

private theorem nonDiagonal12 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hbb : op b b = c) : False :=
  split3 a b c (op b a)
    (fun hba => nonDiagonal13 w lim a b c ba ca cb haa hba hbb)
    (fun hba => nonDiagonal15 w lim a b c ba ca cb haa hba hbb)
    (fun hba => nonDiagonal20 w a b c ba cb haa hba hbb)
    (fun d da db dc hba => nonDiagonal21 w lim a b c d ba ca cb da db dc haa hba hbb)

private theorem nonDiagonal1 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b : M)
    (ba : b ≠ a)
    (haa : op a a = b) : False :=
  split2 a b (op b b)
    (fun hbb => nonDiagonal2 w lim a b ba haa hbb)
    (fun hbb => nonDiagonal7 w lim a b ba haa hbb)
    (fun c ca cb hbb => nonDiagonal12 w lim a b c ba ca cb haa hbb)

private theorem diagonal4 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hab : op a b = b) (hba : op b a = c) (hcb : op c b = d) : False :=
  have hbd := forward w hab hba hab hcb
  have hdc := forward w hbd hab hbd hba
  lim a b c d (op b c) ba ca cb da db dc
    (fun hbc => clash ba (forward w (diag a) hab hba hbc) (diag a))
    (fun hbc => clash (Ne.symm db) (forward w hbc (diag b) hbc (diag b)) hcb)
    (fun hbc =>
      have hac := forward w (diag a) hab hba hbc
      clash (Ne.symm cb) (forward w hac (diag b) hbc hbc) (diag c))
    (fun hbc =>
      have had := forward w (diag a) hab hba hbc
      have hca := forward w hdc (diag b) hbc hbd
      clash cb (forward w hba (diag c) hca hcb) had)

private theorem diagonal3 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (hab : op a b = b) (hba : op b a = c) : False :=
  split3 a b c (op c b)
    (fun hcb => clash (Ne.symm ca) (forward w hab hba hab hcb) hba)
    (fun hcb => clash (Ne.symm ba) (forward w hab hba hab hcb) (diag b))
    (fun hcb =>
      have hbc := forward w hab hba hab hcb
      clash ba (forward w (diag a) hab hba hbc) (diag a))
    (fun d da db dc hcb => diagonal4 w diag lim a b c d ba ca cb da db dc hab hba hcb)

private theorem diagonal2 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t) (lim : AtMostFour M)
    (a b : M)
    (ba : b ≠ a)
    (hab : op a b = b) : False :=
  split2 a b (op b a)
    (fun hba => clash (Ne.symm ba) (forward w hab hba hab hab) (diag b))
    (fun hba => clash (Ne.symm ba) (forward w hba hba (diag a) hba) hab)
    (fun c ca cb hba => diagonal3 w diag lim a b c ba ca cb hab hba)

private theorem diagonal6 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hab : op a b = c) (hcb : op c b = d) : False :=
  lim a b c d (op c d) ba ca cb da db dc
    (fun hcd =>
      have hba := forward w hab (diag c) hcb hcd
      have hbc := forward w (diag b) hba hab (diag c)
      have hac := forward w (diag a) hab hba (diag c)
      clash (Ne.symm cb) (forward w hac (diag b) hbc hba) (diag c))
    (fun hcd => clash cb (forward w hab (diag c) hcb hcd) (diag b))
    (fun hcd =>
      have hbc := forward w hab (diag c) hcb hcd
      have hdc := forward w hcd (diag c) hcd (diag c)
      clash dc (forward w hbc hcd hdc (diag c)) (diag c))
    (fun hcd =>
      have hbd := forward w hab (diag c) hcb hcd
      clash (Ne.symm dc) (forward w hbd (diag c) hcd hcd) (diag d))

private theorem diagonal5 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (hab : op a b = c) : False :=
  split3 a b c (op c b)
    (fun hcb =>
      have hbc := forward w hab hcb (diag b) hab
      clash ba (forward w hbc (diag b) hbc (diag b)) hcb)
    (fun hcb => clash cb (forward w hab (diag c) hcb hcb) (diag b))
    (fun hcb =>
      have hbc := forward w hab hcb (diag b) hcb
      clash (Ne.symm cb) (forward w hbc (diag b) hbc (diag b)) hcb)
    (fun d da db dc hcb => diagonal6 w diag lim a b c d ba ca cb da db dc hab hcb)

private theorem diagonal1 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t) (lim : AtMostFour M)
    (a b : M)
    (ba : b ≠ a) : False :=
  split2 a b (op a b)
    (fun hab =>
      have hba := forward w hab (diag a) hab (diag a)
      clash ba (forward w (diag a) hab hba (diag a)) (diag a))
    (fun hab => diagonal2 w diag lim a b ba hab)
    (fun c ca cb hab => diagonal5 w diag lim a b c ba ca cb hab)

theorem trivial_of_small {M : Type} [DecidableEq M] {op : M → M → M}
    (lim : AtMostFour M) (w : Holds op) : ∀ a b : M, a = b :=
  have diag : ∀ a, op a a = a :=
    fun a => Decidable.byContradiction (fun ha => nonDiagonal1 w lim a (op a a) ha rfl)
  fun a b => Decidable.byContradiction (fun e =>
    diagonal1 w diag lim a b (Ne.symm e))

theorem no_model {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 4) :
    ¬ ∃ op : Fin n → Fin n → Fin n, Holds op :=
  fun ⟨G, h⟩ =>
    have e := trivial_of_small (op := G) (finAtMostFour hi) h
      ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) lo⟩ ⟨1, lo⟩
    (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val e)

theorem no_model_2 : ¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G y (G (G (G z y) x) (G x y)) :=
  no_model (by decide) (by decide)

theorem no_model_3 : ¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G y (G (G (G z y) x) (G x y)) :=
  no_model (by decide) (by decide)

theorem no_model_4 : ¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G y (G (G (G z y) x) (G x y)) :=
  no_model (by decide) (by decide)

theorem no_model_up_to_4 :
    (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G y (G (G (G z y) x) (G x y))) ∧
    (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G y (G (G (G z y) x) (G x y))) ∧
    (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G y (G (G (G z y) x) (G x y))) :=
  ⟨no_model_2, no_model_3, no_model_4⟩

end Law12294

namespace Law13102

def Holds {M : Type} (op : M → M → M) : Prop :=
  ∀ x y z, x = op y (op (op z (op x (op x z))) y)

private theorem forward {M : Type} {op : M → M → M} (w : Holds op)
    {x y z t1 t2 t3 t4 : M}
    (h1 : op x z = t1)
    (h2 : op x t1 = t2)
    (h3 : op z t2 = t3)
    (h4 : op t3 y = t4)
    : op y t4 = x := by
  have e := (w x y z).symm
  rw [h1, h2, h3, h4] at e
  exact e

private theorem nonDiagonal5 {M : Type} {op : M → M → M} (w : Holds op)
    (a b c : M)
    (ca : c ≠ a)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = c) (hba : op b a = c) : False :=
  split3 a b c (op c c)
    (fun hcc => clash (Ne.symm ca) (forward w hac hac hcc haa) hab)
    (fun hcc => clash (Ne.symm ca) (forward w hac hac hcc hba) hac)
    (fun hcc => clash (Ne.symm ca) (forward w haa hab hac hcc) hcc)
    (fun _ _ _ dc hcc =>
      have hcd := forward w haa hab hac hcc
      have hda := forward w haa hab hac hcd
      clash dc (forward w hda hda haa hba) hac)

private theorem nonDiagonal6 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (hba : op b a = c) : False :=
  lim a b c d (op d d) ba ca cb da db dc
    (fun hdd =>
      have hda := forward w haa hab hac hdd
      clash dc (forward w hdd hda hda haa) hab)
    (fun hdd =>
      have hdb := forward w haa hab hac hdd
      clash (Ne.symm ca) (forward w haa hab hac hdb) hba)
    (fun hdd =>
      have hdc := forward w haa hab hac hdd
      have hca := forward w haa hab hac hdc
      clash (Ne.symm dc) (forward w hca hca haa hba) hac)
    (fun hdd => clash (Ne.symm da) (forward w haa hab hac hdd) hdd)

private theorem nonDiagonal4 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) (hba : op b a = c) : False :=
  split3 a b c (op a c)
    (fun hac => clash (Ne.symm ca) (forward w haa hab hac haa) hab)
    (fun hac => clash (Ne.symm ba) (forward w haa hab hac hba) hac)
    (fun hac => nonDiagonal5 w a b c ca haa hab hac hba)
    (fun d da db dc hac => nonDiagonal6 w lim a b c d ba ca cb da db dc haa hab hac hba)

private theorem nonDiagonal8 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = c) (hba : op b a = d)
    (hbb : op b b = a) : False :=
  lim a b c d (op c c) ba ca cb da db dc
    (fun hcc => clash (Ne.symm ca) (forward w hac hac hcc haa) hab)
    (fun hcc => clash (Ne.symm da) (forward w hac hac hcc hbb) hba)
    (fun hcc => clash (Ne.symm ca) (forward w haa hab hac hcc) hcc)
    (fun hcc =>
      have hcd := forward w haa hab hac hcc
      have hda := forward w haa hab hac hcd
      clash (Ne.symm ba) (forward w hac hac hcc hda) haa)

private theorem nonDiagonal9 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (hba : op b a = d)
    (hbb : op b b = a) : False :=
  lim a b c d (op d d) ba ca cb da db dc
    (fun hdd =>
      have hda := forward w haa hab hac hdd
      clash dc (forward w hdd hda hda haa) hab)
    (fun hdd =>
      have hdb := forward w haa hab hac hdd
      clash (Ne.symm da) (forward w haa hab hac hdb) hba)
    (fun hdd =>
      have hdc := forward w haa hab hac hdd
      have hca := forward w haa hab hac hdc
      clash (Ne.symm dc) (forward w hca hca haa hbb) hba)
    (fun hdd => clash (Ne.symm da) (forward w haa hab hac hdd) hdd)

private theorem nonDiagonal7 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hba : op b a = d) (hbb : op b b = a) : False :=
  lim a b c d (op a c) ba ca cb da db dc
    (fun hac => clash (Ne.symm ca) (forward w haa hab hac haa) hab)
    (fun hac => clash (Ne.symm ca) (forward w hab hac hbb haa) hab)
    (fun hac => nonDiagonal8 w lim a b c d ba ca cb da db dc haa hab hac hba hbb)
    (fun hac => nonDiagonal9 w lim a b c d ba ca cb da db dc haa hab hac hba hbb)

private theorem nonDiagonal3 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) (hbb : op b b = a) : False :=
  split3 a b c (op b a)
    (fun hba => clash (Ne.symm cb) (forward w hbb hba hba haa) hab)
    (fun hba => clash (Ne.symm cb) (forward w hba hbb haa hba) hab)
    (fun hba => nonDiagonal4 w lim a b c ba ca cb haa hab hba)
    (fun d da db dc hba => nonDiagonal7 w lim a b c d ba ca cb da db dc haa hab hba hbb)

private theorem nonDiagonal2 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b : M)
    (ba : b ≠ a)
    (haa : op a a = b) (hbb : op b b = a) : False :=
  split2 a b (op a b)
    (fun hab =>
      have hba := forward w haa hab haa hbb
      clash ba (forward w hbb hba hba haa) hab)
    (fun hab => clash (Ne.symm ba) (forward w hab hab hbb haa) hab)
    (fun c ca cb hab => nonDiagonal3 w lim a b c ba ca cb haa hab hbb)

private theorem nonDiagonal13 {M : Type} {op : M → M → M} (w : Holds op)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = c) (hba : op b a = a) : False :=
  split3 a b c (op c c)
    (fun hcc => clash (Ne.symm ca) (forward w hac hac hcc haa) hab)
    (fun hcc => clash (Ne.symm ba) (forward w hac hac hcc hba) haa)
    (fun hcc => clash (Ne.symm ca) (forward w haa hab hac hcc) hcc)
    (fun _ _ db _ hcc =>
      have hcd := forward w haa hab hac hcc
      have hda := forward w haa hab hac hcd
      clash db (forward w hda hda haa hba) haa)

private theorem nonDiagonal15 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (hdd : op d d = b) : False :=
  have hdb := forward w haa hab hac hdd
  lim a b c d (op d a) ba ca cb da db dc
    (fun hda => clash (Ne.symm ba) (forward w haa hab hac hda) haa)
    (fun hda => clash (Ne.symm ca) (forward w haa hab hac hda) hab)
    (fun hda => clash (Ne.symm da) (forward w haa hab hac hda) hac)
    (fun hda =>
      have had := forward w haa hab hac hda
      clash (Ne.symm ca) (forward w had haa hdb haa) hab)

private theorem nonDiagonal14 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (hba : op b a = a) : False :=
  lim a b c d (op d d) ba ca cb da db dc
    (fun hdd =>
      have hda := forward w haa hab hac hdd
      clash db (forward w hda hda haa hba) haa)
    (fun hdd => nonDiagonal15 w lim a b c d ba ca cb da db dc haa hab hac hdd)
    (fun hdd =>
      have hdc := forward w haa hab hac hdd
      have hca := forward w haa hab hac hdc
      clash cb (forward w hca hca haa hba) haa)
    (fun hdd => clash (Ne.symm da) (forward w haa hab hac hdd) hdd)

private theorem nonDiagonal12 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) (hba : op b a = a) : False :=
  split3 a b c (op a c)
    (fun hac => clash (Ne.symm ca) (forward w haa hab hac haa) hab)
    (fun hac => clash (Ne.symm ba) (forward w haa hab hac hba) haa)
    (fun hac => nonDiagonal13 w a b c ba ca haa hab hac hba)
    (fun d da db dc hac => nonDiagonal14 w lim a b c d ba ca cb da db dc haa hab hac hba)

private theorem nonDiagonal19 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = c) (had : op a d = b)
    (hba : op b a = d) (hda : op d a = b) : False :=
  lim a b c d (op c c) ba ca cb da db dc
    (fun hcc => clash (Ne.symm ca) (forward w hac hac hcc haa) hab)
    (fun hcc => clash (Ne.symm ba) (forward w hac hac hcc hba) had)
    (fun hcc => clash (Ne.symm ca) (forward w haa hab hac hcc) hcc)
    (fun hcc => clash (Ne.symm ca) (forward w hac hac hcc hda) hab)

private theorem nonDiagonal18 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (had : op a d = b) (hba : op b a = d)
    (hda : op d a = b) : False :=
  lim a b c d (op a c) ba ca cb da db dc
    (fun hac => clash (Ne.symm ca) (forward w haa hab hac haa) hab)
    (fun hac => clash (Ne.symm ba) (forward w haa hab hac hba) had)
    (fun hac => nonDiagonal19 w lim a b c d ba ca cb da db dc haa hab hac had hba hda)
    (fun hac => clash (Ne.symm ca) (forward w haa hab hac hda) hab)

private theorem nonDiagonal17 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (had : op a d = b) (hba : op b a = d)
    (hbb : op b b = b) (hbd : op b d = a) : False :=
  have hda := forward w hba hbd haa hbd
  lim a b c d (op d b) ba ca cb da db dc
    (fun hdb => clash db (forward w hda hdb haa hba) had)
    (fun hdb => clash db (forward w hdb hdb hbb hba) had)
    (fun _ => nonDiagonal18 w lim a b c d ba ca cb da db dc haa hab had hba hda)
    (fun hdb => clash db (forward w hda hdb had hba) had)

private theorem nonDiagonal21 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = c) (had : op a d = b)
    (hba : op b a = d) : False :=
  lim a b c d (op c c) ba ca cb da db dc
    (fun hcc => clash (Ne.symm ca) (forward w hac hac hcc haa) hab)
    (fun hcc => clash (Ne.symm ba) (forward w hac hac hcc hba) had)
    (fun hcc => clash (Ne.symm ca) (forward w haa hab hac hcc) hcc)
    (fun hcc =>
      have hcd := forward w haa hab hac hcc
      have hda := forward w haa hab hac hcd
      clash db (forward w hda hda haa hba) had)

private theorem nonDiagonal20 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (had : op a d = b) (hba : op b a = d)
    (hbd : op b d = d) : False :=
  have hdd := forward w hba hbd had hbd
  lim a b c d (op a c) ba ca cb da db dc
    (fun hac => clash (Ne.symm ca) (forward w haa hab hac haa) hab)
    (fun hac => clash (Ne.symm ba) (forward w haa hab hac hba) had)
    (fun hac => nonDiagonal21 w lim a b c d ba ca cb da db dc haa hab hac had hba)
    (fun hac =>
      have hdb := forward w haa hab hac hdd
      clash (Ne.symm da) (forward w haa hab hac hdb) hba)

private theorem nonDiagonal16 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hba : op b a = d) (hbb : op b b = b) : False :=
  have had := forward w hbb hbb hbb hba
  lim a b c d (op b d) ba ca cb da db dc
    (fun hbd => nonDiagonal17 w lim a b c d ba ca cb da db dc haa hab had hba hbb hbd)
    (fun hbd =>
      have hdb := forward w hbb hbb hbb hbd
      clash db (forward w hdb hdb hbb hba) had)
    (fun hbd =>
      have hdc := forward w hbb hbb hbb hbd
      clash (Ne.symm ba) (forward w had hab hdc hba) had)
    (fun hbd => nonDiagonal20 w lim a b c d ba ca cb da db dc haa hab had hba hbd)

private theorem nonDiagonal11 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) (hbb : op b b = b) : False :=
  split3 a b c (op b a)
    (fun hba => nonDiagonal12 w lim a b c ba ca cb haa hab hba)
    (fun hba => clash (Ne.symm cb) (forward w hbb hbb hbb hba) hab)
    (fun hba =>
      have hac := forward w hbb hbb hbb hba
      clash (Ne.symm ba) (forward w haa hab hac hba) hac)
    (fun d da db dc hba => nonDiagonal16 w lim a b c d ba ca cb da db dc haa hab hba hbb)

private theorem nonDiagonal10 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b : M)
    (ba : b ≠ a)
    (haa : op a a = b) (hbb : op b b = b) : False :=
  split2 a b (op a b)
    (fun hab => clash (Ne.symm ba) (forward w haa hab haa hbb) hbb)
    (fun hab => clash (Ne.symm ba) (forward w haa hab hab hbb) hbb)
    (fun c ca cb hab => nonDiagonal11 w lim a b c ba ca cb haa hab hbb)

private theorem nonDiagonal24 {M : Type} {op : M → M → M} (w : Holds op)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = c) (hbb : op b b = c) : False :=
  split3 a b c (op c c)
    (fun hcc => clash (Ne.symm ca) (forward w hac hac hcc haa) hab)
    (fun hcc =>
      have hbc := forward w hac hac hcc hbb
      clash (Ne.symm ba) (forward w hab hac hbc hac) hcc)
    (fun hcc => clash (Ne.symm ca) (forward w haa hab hac hcc) hcc)
    (fun _ da _ _ hcc =>
      have hcd := forward w haa hab hac hcc
      have hda := forward w haa hab hac hcd
      have hbc := forward w hda hda haa hbb
      clash da (forward w hda hda haa hbc) hcd)

private theorem nonDiagonal25 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (hbb : op b b = c) : False :=
  lim a b c d (op d d) ba ca cb da db dc
    (fun hdd =>
      have hda := forward w haa hab hac hdd
      clash dc (forward w hdd hda hda haa) hab)
    (fun hdd =>
      have hdb := forward w haa hab hac hdd
      have hba := forward w haa hab hac hdb
      have hbc := forward w hba hba haa hbb
      have hcb := forward w hba hba haa hbc
      clash (Ne.symm cb) (forward w hbb hbc hbb hcb) hbb)
    (fun hdd =>
      have hdc := forward w haa hab hac hdd
      have hca := forward w haa hab hac hdc
      have hbc := forward w hca hca haa hbb
      have hcc := forward w hca hca haa hbc
      clash (Ne.symm cb) (forward w hbb hbc hbc hcc) hcc)
    (fun hdd => clash (Ne.symm da) (forward w haa hab hac hdd) hdd)

private theorem nonDiagonal23 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) (hbb : op b b = c) : False :=
  split3 a b c (op a c)
    (fun hac => clash (Ne.symm ca) (forward w haa hab hac haa) hab)
    (fun hac =>
      have hbc := forward w haa hab hac hbb
      have hca := forward w haa hab hac hbc
      clash ca (forward w hca hca haa hbb) hbc)
    (fun hac => nonDiagonal24 w a b c ba ca haa hab hac hbb)
    (fun d da db dc hac => nonDiagonal25 w lim a b c d ba ca cb da db dc haa hab hac hbb)

private theorem nonDiagonal27 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (had : op a d = c) (hbb : op b b = c) : False :=
  lim a b c d (op c c) ba ca cb da db dc
    (fun hcc =>
      have hca := forward w haa hab had hcc
      clash (Ne.symm dc) (forward w hcc hca hca haa) hab)
    (fun hcc =>
      have hcb := forward w haa hab had hcc
      have hba := forward w haa hab had hcb
      have hbc := forward w hba hba haa hbb
      clash ba (forward w hbb hbc hbb hcb) hba)
    (fun hcc => clash (Ne.symm ca) (forward w haa hab had hcc) hcc)
    (fun hcc =>
      have hcd := forward w haa hab had hcc
      have hda := forward w haa hab had hcd
      have hbc := forward w hda hda haa hbb
      clash da (forward w hda hda haa hbc) hcd)

private theorem nonDiagonal28 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (had : op a d = d) (hbb : op b b = c) : False :=
  lim a b c d (op d d) ba ca cb da db dc
    (fun hdd => clash (Ne.symm da) (forward w had had hdd haa) hab)
    (fun hdd =>
      have hbc := forward w had had hdd hbb
      have hca := forward w had had hdd hbc
      clash ca (forward w hca hca haa hbb) hbc)
    (fun hdd =>
      have hdc := forward w haa hab had hdd
      have hca := forward w haa hab had hdc
      clash (Ne.symm ba) (forward w had had hdd hca) haa)
    (fun hdd => clash (Ne.symm da) (forward w haa hab had hdd) hdd)

private theorem nonDiagonal26 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hbb : op b b = c) : False :=
  lim a b c d (op a d) ba ca cb da db dc
    (fun had => clash (Ne.symm da) (forward w haa hab had haa) hab)
    (fun had =>
      have hbc := forward w haa hab had hbb
      have hca := forward w haa hab had hbc
      clash ca (forward w hca hca haa hbb) hbc)
    (fun had => nonDiagonal27 w lim a b c d ba ca cb da db dc haa hab had hbb)
    (fun had => nonDiagonal28 w lim a b c d ba ca cb da db dc haa hab had hbb)

private theorem nonDiagonal22 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hbb : op b b = c) : False :=
  split3 a b c (op a b)
    (fun hab =>
      have hbc := forward w haa hab haa hbb
      have hca := forward w haa hab haa hbc
      clash ca (forward w hca hca haa hbb) hbc)
    (fun hab =>
      have hbc := forward w haa hab hab hbb
      have hca := forward w haa hab hab hbc
      clash ca (forward w hca hca haa hbb) hbc)
    (fun hab => nonDiagonal23 w lim a b c ba ca cb haa hab hbb)
    (fun d da db dc hab => nonDiagonal26 w lim a b c d ba ca cb da db dc haa hab hbb)

private theorem nonDiagonal1 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b : M)
    (ba : b ≠ a)
    (haa : op a a = b) : False :=
  split2 a b (op b b)
    (fun hbb => nonDiagonal2 w lim a b ba haa hbb)
    (fun hbb => nonDiagonal10 w lim a b ba haa hbb)
    (fun c ca cb hbb => nonDiagonal22 w lim a b c ba ca cb haa hbb)

private theorem diagonal3 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hab : op a b = c) (hac : op a c = d) (hca : op c a = b) : False :=
  have hcd := forward w (diag a) (diag a) (diag a) hac
  have hda := forward w (diag c) (diag c) (diag c) hcd
  lim a b c d (op a d) ba ca cb da db dc
    (fun had => clash (Ne.symm ca) (forward w had (diag a) hda hca) hab)
    (fun had =>
      have hdb := forward w (diag a) (diag a) (diag a) had
      clash ca (forward w hcd hca hdb (diag a)) (diag a))
    (fun had => clash (Ne.symm ca) (forward w hac had (diag c) hca) hab)
    (fun had => clash (Ne.symm da) (forward w had had (diag d) hda) hac)

private theorem diagonal2 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (hab : op a b = c) : False :=
  have hbc := forward w (diag a) (diag a) (diag a) hab
  have hca := forward w (diag b) (diag b) (diag b) hbc
  split3 a b c (op a c)
    (fun hac => clash (Ne.symm ba) (forward w hac (diag a) hca (diag b)) (diag b))
    (fun hac => clash (Ne.symm ca) (forward w hac hab (diag c) hca) hab)
    (fun hac => clash (Ne.symm ca) (forward w hac hac (diag c) hca) hab)
    (fun d da db dc hac => diagonal3 w diag lim a b c d ba ca cb da db dc hab hac hca)

private theorem diagonal1 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t) (lim : AtMostFour M)
    (a b : M)
    (ba : b ≠ a) : False :=
  split2 a b (op a b)
    (fun hab =>
      have hba := forward w (diag a) (diag a) (diag a) hab
      clash ba (forward w hba hba (diag a) (diag a)) (diag a))
    (fun hab => clash (Ne.symm ba) (forward w (diag a) (diag a) (diag a) hab) (diag b))
    (fun c ca cb hab => diagonal2 w diag lim a b c ba ca cb hab)

theorem trivial_of_small {M : Type} [DecidableEq M] {op : M → M → M}
    (lim : AtMostFour M) (w : Holds op) : ∀ a b : M, a = b :=
  have diag : ∀ a, op a a = a :=
    fun a => Decidable.byContradiction (fun ha => nonDiagonal1 w lim a (op a a) ha rfl)
  fun a b => Decidable.byContradiction (fun e =>
    diagonal1 w diag lim a b (Ne.symm e))

theorem no_model {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 4) :
    ¬ ∃ op : Fin n → Fin n → Fin n, Holds op :=
  fun ⟨G, h⟩ =>
    have e := trivial_of_small (op := G) (finAtMostFour hi) h
      ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) lo⟩ ⟨1, lo⟩
    (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val e)

theorem no_model_2 : ¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G y (G (G z (G x (G x z))) y) :=
  no_model (by decide) (by decide)

theorem no_model_3 : ¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G y (G (G z (G x (G x z))) y) :=
  no_model (by decide) (by decide)

theorem no_model_4 : ¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G y (G (G z (G x (G x z))) y) :=
  no_model (by decide) (by decide)

theorem no_model_up_to_4 :
    (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G y (G (G z (G x (G x z))) y)) ∧
    (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G y (G (G z (G x (G x z))) y)) ∧
    (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G y (G (G z (G x (G x z))) y)) :=
  ⟨no_model_2, no_model_3, no_model_4⟩

end Law13102

namespace Law17260

def Holds {M : Type} (op : M → M → M) : Prop :=
  ∀ x y z, x = op (op y x) (op z (op x (op z z)))

private theorem forward {M : Type} {op : M → M → M} (w : Holds op)
    {x y z t1 t2 t3 t4 : M}
    (h1 : op y x = t1)
    (h2 : op z z = t2)
    (h3 : op x t2 = t3)
    (h4 : op z t3 = t4)
    : op t1 t4 = x := by
  have e := (w x y z).symm
  rw [h1, h2, h3, h4] at e
  exact e

private theorem nonDiagonal5 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = c) (had : op a d = a)
    (hbb : op b b = d) (hbc : op b c = a) : False :=
  have hca := forward w hab haa hbb had
  lim a b c d (op c b) ba ca cb da db dc
    (fun hcb => clash ca (forward w hac haa hcb haa) hcb)
    (fun hcb =>
      have hba := forward w hcb haa hbb had
      clash (Ne.symm da) (forward w haa hbb had hba) hbb)
    (fun hcb =>
      have hcc := forward w hac haa hcb hac
      clash (Ne.symm cb) (forward w hab hcc hbc hca) hcb)
    (fun hcb => clash cb (forward w hac haa hcb had) hca)

private theorem nonDiagonal4 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = c) (hbb : op b b = d)
    (hbc : op b c = a) : False :=
  lim a b c d (op a d) ba ca cb da db dc
    (fun had => nonDiagonal5 w lim a b c d ba ca cb da db dc haa hab hac had hbb hbc)
    (fun had =>
      have hcb := forward w hab haa hbb had
      clash (Ne.symm db) (forward w hcb haa hbb had) hbb)
    (fun had =>
      have hba := forward w haa hbb had hbc
      clash (Ne.symm ca) (forward w hba haa hab hac) hac)
    (fun had =>
      have hdd := forward w hbb haa hbb had
      have hdb := forward w hbb hdd hbb hdd
      clash (Ne.symm db) (forward w hdb hdd hbb hdd) hbb)

private theorem nonDiagonal3 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = c) : False :=
  have hbc := forward w haa haa hab hac
  split3 a b c (op b b)
    (fun hbb =>
      have hba := forward w haa hbb haa hbb
      clash (Ne.symm ca) (forward w hba haa hab hac) hac)
    (fun hbb =>
      have hba := forward w haa hbb hab hbc
      clash (Ne.symm ca) (forward w hba haa hab hac) hac)
    (fun hbb =>
      have hba := forward w haa hbb hac hbc
      clash (Ne.symm ca) (forward w hba haa hab hac) hac)
    (fun d da db dc hbb => nonDiagonal4 w lim a b c d ba ca cb da db dc haa hab hac hbb hbc)

private theorem nonDiagonal7 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (hbb : op b b = d)
    (hbd : op b d = a) : False :=
  lim a b c d (op b a) ba ca cb da db dc
    (fun hba =>
      have had := forward w hba haa hab hac
      clash (Ne.symm ba) (forward w hba hbb had hba) haa)
    (fun hba =>
      have hcb := forward w hab hbb hbd hba
      clash (Ne.symm db) (forward w hcb hbb hbd hba) hbb)
    (fun hba =>
      have hcd := forward w hba haa hab hac
      have hdc := forward w hbb hbb hbd hba
      clash cb (forward w hac hbb hcd hba) hdc)
    (fun hba =>
      have hdd := forward w hba haa hab hac
      clash ba (forward w hbb hbb hbd hba) hdd)

private theorem nonDiagonal6 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) : False :=
  have hbd := forward w haa haa hab hac
  lim a b c d (op b b) ba ca cb da db dc
    (fun hbb =>
      have hba := forward w haa hbb haa hbb
      clash (Ne.symm ba) (forward w hba hbb haa hbb) haa)
    (fun hbb =>
      have hcb := forward w hab hbb hbb hbb
      have hbc := forward w hbb haa hbb hab
      clash cb (forward w hbc haa hcb hab) hbc)
    (fun hbb =>
      have hba := forward w haa hbb hac hbd
      clash (Ne.symm ba) (forward w hba hbb hac hbd) haa)
    (fun hbb => nonDiagonal7 w lim a b c d ba ca cb da db dc haa hab hac hbb hbd)

private theorem nonDiagonal2 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) : False :=
  split3 a b c (op a c)
    (fun hac =>
      have hba := forward w haa haa hab hac
      clash (Ne.symm ba) (forward w hba haa hab hac) haa)
    (fun hac =>
      have hbb := forward w haa haa hab hac
      have hba := forward w haa hbb haa hbb
      clash (Ne.symm ca) (forward w hba haa hab hac) hab)
    (fun hac => nonDiagonal3 w lim a b c ba ca cb haa hab hac)
    (fun d da db dc hac => nonDiagonal6 w lim a b c d ba ca cb da db dc haa hab hac)

private theorem nonDiagonal1 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b : M)
    (ba : b ≠ a)
    (haa : op a a = b) : False :=
  split2 a b (op a b)
    (fun hab =>
      have hbb := forward w haa haa hab haa
      have hba := forward w haa hbb haa hbb
      clash (Ne.symm ba) (forward w hba hbb haa hbb) haa)
    (fun hab =>
      have hbb := forward w haa haa hab hab
      have hba := forward w haa hbb haa hbb
      clash (Ne.symm ba) (forward w hba haa hab hab) hab)
    (fun c ca cb hab => nonDiagonal2 w lim a b c ba ca cb haa hab)

private theorem diagonal1 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t)
    (a b : M)
    (ba : b ≠ a) : False :=
  split2 a b (op a b)
    (fun hab => clash ba (forward w hab (diag b) (diag b) (diag b)) hab)
    (fun hab => clash (Ne.symm ba) (forward w (diag a) (diag b) hab (diag b)) hab)
    (fun c _ cb hab =>
      have hcb := forward w hab (diag b) (diag b) (diag b)
      clash cb (forward w (diag c) (diag b) hcb (diag b)) hcb)

theorem trivial_of_small {M : Type} [DecidableEq M] {op : M → M → M}
    (lim : AtMostFour M) (w : Holds op) : ∀ a b : M, a = b :=
  have diag : ∀ a, op a a = a :=
    fun a => Decidable.byContradiction (fun ha => nonDiagonal1 w lim a (op a a) ha rfl)
  fun a b => Decidable.byContradiction (fun e =>
    diagonal1 w diag a b (Ne.symm e))

theorem no_model {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 4) :
    ¬ ∃ op : Fin n → Fin n → Fin n, Holds op :=
  fun ⟨G, h⟩ =>
    have e := trivial_of_small (op := G) (finAtMostFour hi) h
      ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) lo⟩ ⟨1, lo⟩
    (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val e)

theorem no_model_2 : ¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y x) (G z (G x (G z z))) :=
  no_model (by decide) (by decide)

theorem no_model_3 : ¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y x) (G z (G x (G z z))) :=
  no_model (by decide) (by decide)

theorem no_model_4 : ¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y x) (G z (G x (G z z))) :=
  no_model (by decide) (by decide)

theorem no_model_up_to_4 :
    (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y x) (G z (G x (G z z)))) ∧
    (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y x) (G z (G x (G z z)))) ∧
    (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y x) (G z (G x (G z z)))) :=
  ⟨no_model_2, no_model_3, no_model_4⟩

end Law17260

namespace Law17286

def Holds {M : Type} (op : M → M → M) : Prop :=
  ∀ x y z, x = op (op y x) (op z (op z (op x z)))

private theorem forward {M : Type} {op : M → M → M} (w : Holds op)
    {x y z t1 t2 t3 t4 : M}
    (h1 : op y x = t1)
    (h2 : op x z = t2)
    (h3 : op z t2 = t3)
    (h4 : op z t3 = t4)
    : op t1 t4 = x := by
  have e := (w x y z).symm
  rw [h1, h2, h3, h4] at e
  exact e

private theorem nonDiagonal4 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = a) (hba : op b a = c) (hbb : op b b = a)
    (hbc : op b c = d) (hcb : op c b = a) : False :=
  have hbd := forward w haa hab hba hbc
  have hcd := forward w hba hab hba hbc
  have had := forward w hab hbb hba hbc
  have hdd := forward w hbc hcb hba hbc
  lim a b c d (op d b) ba ca cb da db dc
    (fun hdb => clash da (forward w had hdb hba hbc) hbd)
    (fun hdb => clash ba (forward w hdb hbb hba hbc) hbd)
    (fun hdb => clash ba (forward w hdb hbb hba hbc) hcd)
    (fun hdb => clash (Ne.symm da) (forward w haa had hdb hdd) hbc)

private theorem nonDiagonal3 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = a) (hba : op b a = c) (hbb : op b b = a) : False :=
  have hcb := forward w hba haa hab haa
  split3 a b c (op b c)
    (fun hbc => clash (Ne.symm ca) (forward w haa hab hba hbc) hba)
    (fun hbc => clash ba (forward w hab hbb hba hbc) hab)
    (fun hbc => clash (Ne.symm ca) (forward w haa hab hba hbc) hbc)
    (fun d da db dc hbc => nonDiagonal4 w lim a b c d ba ca cb da db dc haa hab hba hbb hbc hcb)

private theorem nonDiagonal2 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b : M)
    (ba : b ≠ a)
    (haa : op a a = b) (hab : op a b = a) : False :=
  have hbb := forward w haa haa hab haa
  split2 a b (op b a)
    (fun hba => clash (Ne.symm ba) (forward w hba hab hba hba) haa)
    (fun hba => clash (Ne.symm ba) (forward w haa hab hba hbb) hba)
    (fun c ca cb hba => nonDiagonal3 w lim a b c ba ca cb haa hab hba hbb)

private theorem nonDiagonal5 {M : Type} {op : M → M → M} (w : Holds op)
    (a b : M)
    (ba : b ≠ a)
    (haa : op a a = b) (hab : op a b = b) : False :=
  have hbb := forward w haa haa hab hab
  split2 a b (op b a)
    (fun hba => clash (Ne.symm ba) (forward w hba haa hab hab) hab)
    (fun hba => clash ba (forward w hab hba hab hab) hbb)
    (fun _ _ cb hba =>
      have hbc := forward w haa hab hbb hba
      clash (Ne.symm cb) (forward w hab hbb hba hbc) hba)

private theorem nonDiagonal9 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = b) (had : op a d = d)
    (hbb : op b b = a) (hca : op c a = d) : False :=
  have hbd := forward w hac hca had had
  lim a b c d (op b a) ba ca cb da db dc
    (fun hba => clash (Ne.symm ca) (forward w hba haa hab hac) hab)
    (fun hba => clash (Ne.symm db) (forward w hab hbb hba hbb) hca)
    (fun hba =>
      have hcb := forward w hba haa hab hac
      clash (Ne.symm ca) (forward w haa hac hcb hca) hbd)
    (fun hba => clash (Ne.symm db) (forward w hbb hba had had) had)

private theorem nonDiagonal8 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = b) (hbb : op b b = a)
    (hca : op c a = d) : False :=
  lim a b c d (op a d) ba ca cb da db dc
    (fun had => clash ca (forward w hac hca had haa) hbb)
    (fun had =>
      have hbc := forward w hac hca had hab
      clash (Ne.symm ca) (forward w haa hab hbc hbc) hbc)
    (fun had => clash ca (forward w hac hca had hac) hbb)
    (fun had => nonDiagonal9 w lim a b c d ba ca cb da db dc haa hab hac had hbb hca)

private theorem nonDiagonal7 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = b) : False :=
  have hbb := forward w haa haa hab hac
  split3 a b c (op c a)
    (fun hca => clash (Ne.symm ca) (forward w hca haa hab hac) hab)
    (fun hca => clash ca (forward w hac hca hab hac) hbb)
    (fun hca =>
      have hcb := forward w hca haa hab hac
      have hcc := forward w hca hac hcb hca
      have hbc := forward w hac hca hac hab
      clash ca (forward w hbc hca hac hab) hcc)
    (fun d da db dc hca => nonDiagonal8 w lim a b c d ba ca cb da db dc haa hab hac hbb hca)

private theorem nonDiagonal11 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = c) (hba : op b a = d)
    (hbc : op b c = a) : False :=
  have hbd := forward w haa hab hbc hba
  have hdc := forward w hba haa hab hac
  have hdd := forward w hba hab hbc hba
  lim a b c d (op d a) ba ca cb da db dc
    (fun hda => clash (Ne.symm ca) (forward w hda haa hab hac) hac)
    (fun hda => clash dc (forward w hbd hda hab hac) hac)
    (fun hda =>
      have hcc := forward w hda haa hab hac
      have hca := forward w hab hbd hda hdc
      clash ca (forward w hac hca hab hac) hcc)
    (fun hda => clash db (forward w hbd hdd hda hdd) haa)

private theorem nonDiagonal10 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = c) : False :=
  have hbc := forward w haa haa hab hac
  split3 a b c (op b a)
    (fun hba => clash (Ne.symm ca) (forward w hba haa hab hac) hac)
    (fun hba =>
      have hbb := forward w haa hab hbc hba
      clash (Ne.symm cb) (forward w hbb hba hab hac) hac)
    (fun hba =>
      have hcc := forward w hba haa hab hac
      clash ba (forward w hab hba hac hac) hcc)
    (fun d da db dc hba => nonDiagonal11 w lim a b c d ba ca cb da db dc haa hab hac hba hbc)

private theorem nonDiagonal13 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (hbd : op b d = a)
    (hda : op d a = b) : False :=
  have had := forward w hbd hda hab hac
  have hdd := forward w had hda hab hac
  lim a b c d (op b a) ba ca cb da db dc
    (fun hba => clash (Ne.symm da) (forward w hba haa hab hac) had)
    (fun hba =>
      have hcd := forward w hab hba hab hac
      clash da (forward w hcd hda hab hac) hbd)
    (fun hba =>
      have hcd := forward w hba haa hab hac
      clash ba (forward w hab hba hac had) hcd)
    (fun hba => clash (Ne.symm da) (forward w hba haa hab hac) hdd)

private theorem nonDiagonal14 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (hbd : op b d = a)
    (hda : op d a = c) : False :=
  have hcd := forward w hda haa hab hac
  lim a b c d (op d c) ba ca cb da db dc
    (fun hdc => clash cb (forward w hdc hcd hda hdc) haa)
    (fun hdc =>
      have hcb := forward w hab hbd hda hdc
      have hbb := forward w hcb hbd hda hdc
      clash cb (forward w hdc hcb hbb hbb) hbb)
    (fun hdc =>
      have hcc := forward w hab hbd hda hdc
      clash cb (forward w hdc hcd hda hdc) hcc)
    (fun hdc => clash ba (forward w hab hbd hda hdc) hcd)

private theorem nonDiagonal12 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) : False :=
  have hbd := forward w haa haa hab hac
  lim a b c d (op d a) ba ca cb da db dc
    (fun hda =>
      have had := forward w hda haa hab hac
      clash (Ne.symm ba) (forward w hda had hda hda) haa)
    (fun hda => nonDiagonal13 w lim a b c d ba ca cb da db dc haa hab hac hbd hda)
    (fun hda => nonDiagonal14 w lim a b c d ba ca cb da db dc haa hab hac hbd hda)
    (fun hda =>
      have hdd := forward w hda haa hab hac
      have hca := forward w hab hbd hda hdd
      clash ca (forward w hac hca hab hac) hdd)

private theorem nonDiagonal6 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) : False :=
  split3 a b c (op a c)
    (fun hac =>
      have hba := forward w haa haa hab hac
      clash (Ne.symm ba) (forward w hba haa hab hac) haa)
    (fun hac => nonDiagonal7 w lim a b c ba ca cb haa hab hac)
    (fun hac => nonDiagonal10 w lim a b c ba ca cb haa hab hac)
    (fun d da db dc hac => nonDiagonal12 w lim a b c d ba ca cb da db dc haa hab hac)

private theorem nonDiagonal1 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b : M)
    (ba : b ≠ a)
    (haa : op a a = b) : False :=
  split2 a b (op a b)
    (fun hab => nonDiagonal2 w lim a b ba haa hab)
    (fun hab => nonDiagonal5 w a b ba haa hab)
    (fun c ca cb hab => nonDiagonal6 w lim a b c ba ca cb haa hab)

private theorem diagonal1 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t)
    (a b : M)
    (ba : b ≠ a) : False :=
  split2 a b (op a b)
    (fun hab => clash ba (forward w hab (diag b) (diag b) (diag b)) hab)
    (fun hab => clash (Ne.symm ba) (forward w (diag a) hab (diag b) (diag b)) hab)
    (fun c _ cb hab =>
      have hcb := forward w hab (diag b) (diag b) (diag b)
      clash cb (forward w (diag c) hcb (diag b) (diag b)) hcb)

theorem trivial_of_small {M : Type} [DecidableEq M] {op : M → M → M}
    (lim : AtMostFour M) (w : Holds op) : ∀ a b : M, a = b :=
  have diag : ∀ a, op a a = a :=
    fun a => Decidable.byContradiction (fun ha => nonDiagonal1 w lim a (op a a) ha rfl)
  fun a b => Decidable.byContradiction (fun e =>
    diagonal1 w diag a b (Ne.symm e))

theorem no_model {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 4) :
    ¬ ∃ op : Fin n → Fin n → Fin n, Holds op :=
  fun ⟨G, h⟩ =>
    have e := trivial_of_small (op := G) (finAtMostFour hi) h
      ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) lo⟩ ⟨1, lo⟩
    (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val e)

theorem no_model_2 : ¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y x) (G z (G z (G x z))) :=
  no_model (by decide) (by decide)

theorem no_model_3 : ¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y x) (G z (G z (G x z))) :=
  no_model (by decide) (by decide)

theorem no_model_4 : ¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y x) (G z (G z (G x z))) :=
  no_model (by decide) (by decide)

theorem no_model_up_to_4 :
    (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y x) (G z (G z (G x z)))) ∧
    (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y x) (G z (G z (G x z)))) ∧
    (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y x) (G z (G z (G x z)))) :=
  ⟨no_model_2, no_model_3, no_model_4⟩

end Law17286

namespace Law20911

def Holds {M : Type} (op : M → M → M) : Prop :=
  ∀ x y z, x = op (op y y) (op (op (op z x) x) z)

private theorem forward {M : Type} {op : M → M → M} (w : Holds op)
    {x y z t1 t2 t3 t4 : M}
    (h1 : op y y = t1)
    (h2 : op z x = t2)
    (h3 : op t2 x = t3)
    (h4 : op t3 z = t4)
    : op t1 t4 = x := by
  have e := (w x y z).symm
  rw [h1, h2, h3, h4] at e
  exact e

private theorem nonDiagonal3 {M : Type} {op : M → M → M} (w : Holds op)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a)
    (haa : op a a = b) (hba : op b a = c) (hca : op c a = c) : False :=
  have hbc := forward w haa haa hba hca
  split3 a b c (op c c)
    (fun hcc => clash (Ne.symm ca) (forward w haa hca hca hcc) hba)
    (fun hcc =>
      have hbb := forward w haa hca hca hcc
      have hab := forward w hbb hca hca hcc
      clash ba (forward w haa hab hab haa) hbb)
    (fun hcc => clash (Ne.symm ca) (forward w hcc haa hba hca) hcc)
    (fun _ _ _ _ hcc =>
      have hdd := forward w hcc hca hca hcc
      have hac := forward w hdd haa hba hca
      have hab := forward w hdd hac hac haa
      clash ca (forward w hdd hbc hac hab) hac)

private theorem nonDiagonal10 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (had : op a d = c) (hba : op b a = c) (hbb : op b b = b)
    (hbc : op b c = d) (hda : op d a = b) : False :=
  lim a b c d (op c d) ba ca cb da db dc
    (fun hcd => clash (Ne.symm ca) (forward w haa hda hba hcd) hba)
    (fun hcd => clash (Ne.symm ba) (forward w haa hda hba hcd) hbb)
    (fun hcd => clash (Ne.symm da) (forward w haa hda hba hcd) hbc)
    (fun hcd => clash db (forward w haa had hcd hda) hbb)

private theorem nonDiagonal9 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (had : op a d = c) (hba : op b a = c) (hbb : op b b = b)
    (hbc : op b c = d) (hbd : op b d = a) (hca : op c a = d) (hcc : op c c = b)
    (hdd : op d d = b) : False :=
  lim a b c d (op d a) ba ca cb da db dc
    (fun hda => clash (Ne.symm ca) (forward w haa hda haa hbd) hba)
    (fun hda => nonDiagonal10 w lim a b c d ba ca cb da db dc haa had hba hbb hbc hda)
    (fun hda => clash (Ne.symm ba) (forward w haa hca hda hcc) hbb)
    (fun hda => clash (Ne.symm ba) (forward w haa hda hda hdd) hbb)

private theorem nonDiagonal8 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (had : op a d = c) (hba : op b a = c) (hbb : op b b = b)
    (hbd : op b d = a) (hca : op c a = d) (hcc : op c c = b) (hdd : op d d = b) : False :=
  have hbc := forward w haa hdd hbd had
  lim a b c d (op c b) ba ca cb da db dc
    (fun hcb => clash dc (forward w haa hbd had hcb) hba)
    (fun hcb => clash ba (forward w haa hcb hbb hbc) hbd)
    (fun _ => nonDiagonal9 w lim a b c d ba ca cb da db dc haa had hba hbb hbc hbd hca hcc hdd)
    (fun hcb => clash da (forward w haa hbd had hcb) hbd)

private theorem nonDiagonal7 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hba : op b a = c) (hbb : op b b = b) (hbd : op b d = a)
    (hca : op c a = d) (hcc : op c c = b) (hdd : op d d = b) : False :=
  lim a b c d (op a d) ba ca cb da db dc
    (fun had => clash db (forward w haa had had haa) hbb)
    (fun had => clash db (forward w haa had hbd haa) hbb)
    (fun had => nonDiagonal8 w lim a b c d ba ca cb da db dc haa had hba hbb hbd hca hcc hdd)
    (fun had => clash da (forward w haa hdd hbd had) hbd)

private theorem nonDiagonal11 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hba : op b a = c) (hbb : op b b = b) (hbd : op b d = a)
    (hdd : op d d = c) : False :=
  have hcb := forward w hdd hbb hbb hbb
  lim a b c d (op b c) ba ca cb da db dc
    (fun hbc => clash (Ne.symm cb) (forward w haa hcb hbb hbc) hba)
    (fun hbc => clash cb (forward w haa hbc hbc hbb) hbb)
    (fun hbc => clash (Ne.symm cb) (forward w haa hcb hbb hbc) hbc)
    (fun hbc => clash ba (forward w haa hcb hbb hbc) hbd)

private theorem nonDiagonal6 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hba : op b a = c) (hbb : op b b = b) (hbd : op b d = a)
    (hca : op c a = d) (hcc : op c c = b) : False :=
  lim a b c d (op d d) ba ca cb da db dc
    (fun hdd =>
      have had := forward w hdd haa hba hca
      clash db (forward w haa had had haa) hbb)
    (fun hdd => nonDiagonal7 w lim a b c d ba ca cb da db dc haa hba hbb hbd hca hcc hdd)
    (fun hdd => nonDiagonal11 w lim a b c d ba ca cb da db dc haa hba hbb hbd hdd)
    (fun hdd => clash (Ne.symm da) (forward w hdd haa hba hca) hdd)

private theorem nonDiagonal13 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hba : op b a = c) (hbb : op b b = c) (hca : op c a = d)
    (hdb : op d b = d) : False :=
  lim a b c d (op d d) ba ca cb da db dc
    (fun hdd => clash (Ne.symm cb) (forward w haa hdb hdb hdd) hba)
    (fun hdd => clash (Ne.symm cb) (forward w haa hdb hdb hdd) hbb)
    (fun hdd =>
      have hbc := forward w haa hdb hdb hdd
      clash cb (forward w haa hbc hbc hbb) hbc)
    (fun hdd => clash (Ne.symm da) (forward w hdd haa hba hca) hdd)

private theorem nonDiagonal12 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hba : op b a = c) (hbb : op b b = c) (hca : op c a = d)
    (hcc : op c c = b) : False :=
  lim a b c d (op d b) ba ca cb da db dc
    (fun hdb => clash (Ne.symm ca) (forward w haa hba hca hdb) hba)
    (fun hdb => clash (Ne.symm ca) (forward w haa hba hca hdb) hbb)
    (fun hdb => clash (Ne.symm ba) (forward w hbb hba hca hdb) hcc)
    (fun hdb => nonDiagonal13 w lim a b c d ba ca cb da db dc haa hba hbb hca hdb)

private theorem nonDiagonal5 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hba : op b a = c) (hbd : op b d = a) (hca : op c a = d)
    (hcc : op c c = b) : False :=
  lim a b c d (op b b) ba ca cb da db dc
    (fun hbb =>
      have had := forward w hbb haa hba hca
      clash da (forward w haa had had haa) hbb)
    (fun hbb => nonDiagonal6 w lim a b c d ba ca cb da db dc haa hba hbb hbd hca hcc)
    (fun hbb => nonDiagonal12 w lim a b c d ba ca cb da db dc haa hba hbb hca hcc)
    (fun hbb =>
      have hdd := forward w hbb haa hba hca
      have had := forward w hdd haa hba hca
      clash dc (forward w haa hdd had had) hba)

private theorem nonDiagonal14 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hbd : op b d = a) (hca : op c a = d) (hcc : op c c = c) : False :=
  have hbc := forward w haa hcc hcc hcc
  lim a b c d (op c b) ba ca cb da db dc
    (fun hcb => clash (Ne.symm dc) (forward w hcc hbc hcc hcb) hca)
    (fun hcb =>
      have hbb := forward w haa hbc hcc hcb
      clash cb (forward w hbb hbc hcc hcb) hcb)
    (fun hcb => clash (Ne.symm cb) (forward w haa hcb hcb hcc) hbc)
    (fun hcb => clash ca (forward w haa hbc hcc hcb) hbd)

private theorem nonDiagonal4 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hba : op b a = c) (hca : op c a = d) : False :=
  have hbd := forward w haa haa hba hca
  lim a b c d (op c c) ba ca cb da db dc
    (fun hcc =>
      have had := forward w hcc haa hba hca
      have hab := forward w hcc had had haa
      clash da (forward w hcc hbd had hab) had)
    (fun hcc => nonDiagonal5 w lim a b c d ba ca cb da db dc haa hba hbd hca hcc)
    (fun hcc => nonDiagonal14 w lim a b c d ba ca cb da db dc haa hbd hca hcc)
    (fun hcc =>
      have hdd := forward w hcc haa hba hca
      have had := forward w hdd haa hba hca
      clash dc (forward w haa hdd had had) hba)

private theorem nonDiagonal2 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hba : op b a = c) : False :=
  split3 a b c (op c a)
    (fun hca => clash (Ne.symm ca) (forward w haa haa hba hca) hba)
    (fun hca =>
      have hbb := forward w haa haa hba hca
      clash (Ne.symm ca) (forward w haa hba hca hbb) hba)
    (fun hca => nonDiagonal3 w a b c ba ca haa hba hca)
    (fun d da db dc hca => nonDiagonal4 w lim a b c d ba ca cb da db dc haa hba hca)

private theorem nonDiagonal1 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b : M)
    (ba : b ≠ a)
    (haa : op a a = b) : False :=
  split2 a b (op b a)
    (fun hba =>
      have hbb := forward w haa haa hba haa
      clash (Ne.symm ba) (forward w hbb hba haa hbb) haa)
    (fun hba =>
      have hbb := forward w haa haa hba hba
      clash (Ne.symm ba) (forward w haa hba hba hbb) hba)
    (fun c ca cb hba => nonDiagonal2 w lim a b c ba ca cb haa hba)


theorem trivial_of_small {M : Type} [DecidableEq M] {op : M → M → M}
    (lim : AtMostFour M) (w : Holds op) : ∀ a b : M, a = b :=
  have diag : ∀ a, op a a = a :=
    fun a => Decidable.byContradiction (fun ha => nonDiagonal1 w lim a (op a a) ha rfl)
  fun a b => Decidable.byContradiction (fun e =>
    have hba := forward w (diag b) (diag a) (diag a) (diag a)
    have hab := forward w (diag a) (diag b) (diag b) (diag b)
    clash (Ne.symm e) (forward w (diag b) hab (diag b) hba) hba)

theorem no_model {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 4) :
    ¬ ∃ op : Fin n → Fin n → Fin n, Holds op :=
  fun ⟨G, h⟩ =>
    have e := trivial_of_small (op := G) (finAtMostFour hi) h
      ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) lo⟩ ⟨1, lo⟩
    (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val e)

theorem no_model_2 : ¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y y) (G (G (G z x) x) z) :=
  no_model (by decide) (by decide)

theorem no_model_3 : ¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y y) (G (G (G z x) x) z) :=
  no_model (by decide) (by decide)

theorem no_model_4 : ¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y y) (G (G (G z x) x) z) :=
  no_model (by decide) (by decide)

theorem no_model_up_to_4 :
    (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y y) (G (G (G z x) x) z)) ∧
    (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y y) (G (G (G z x) x) z)) ∧
    (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y y) (G (G (G z x) x) z)) :=
  ⟨no_model_2, no_model_3, no_model_4⟩

end Law20911

namespace Law21714

def Holds {M : Type} (op : M → M → M) : Prop :=
  ∀ x y z, x = op (op y (op y x)) (op x (op x z))

private theorem forward {M : Type} {op : M → M → M} (w : Holds op)
    {x y z t1 t2 t3 t4 : M}
    (h1 : op y x = t1)
    (h2 : op y t1 = t2)
    (h3 : op x z = t3)
    (h4 : op x t3 = t4)
    : op t2 t4 = x := by
  have e := (w x y z).symm
  rw [h1, h2, h3, h4] at e
  exact e

private theorem nonDiagonal2 {M : Type} {op : M → M → M} (w : Holds op)
    (a b : M)
    (ba : b ≠ a)
    (haa : op a a = b) (hab : op a b = b) : False :=
  have hbb := forward w haa hab haa hab
  split2 a b (op b a)
    (fun hba => clash (Ne.symm ba) (forward w hba hba haa hab) hab)
    (fun hba => clash (Ne.symm ba) (forward w hba hbb haa hab) hab)
    (fun _ _ cb hba =>
      have hbc := forward w hab hab hbb hba
      clash (Ne.symm cb) (forward w hab hab hbc hbb) hba)

private theorem nonDiagonal6 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (hca : op c a = b)
    (hcb : op c b = d) (hcc : op c c = a) (hdc : op d c = a) : False :=
  have hcd := forward w haa hab hab hac
  have hdd := forward w hca hcb hab hac
  have hba := forward w hcc hca hcb hcd
  lim a b c d (op b c) ba ca cb da db dc
    (fun hbc => clash (Ne.symm da) (forward w hba hbc haa hab) hac)
    (fun hbc => clash (Ne.symm ba) (forward w hba hbc haa hab) hbc)
    (fun hbc => clash ba (forward w hab hac hba hbc) hdc)
    (fun hbc => clash ba (forward w hab hac hba hbc) hdd)

private theorem nonDiagonal5 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hca : op c a = b) (hcb : op c b = d)
    (hcc : op c c = a) : False :=
  have hdc := forward w hca hcb haa hab
  lim a b c d (op a c) ba ca cb da db dc
    (fun hac => clash (Ne.symm ba) (forward w haa hab hab hac) hca)
    (fun hac => clash (Ne.symm da) (forward w haa hab hab hac) hcb)
    (fun hac =>
      have hcd := forward w hac hac hca hcb
      clash ca (forward w hac hac hcb hcd) hcc)
    (fun hac => nonDiagonal6 w lim a b c d ba ca cb da db dc haa hab hac hca hcb hcc hdc)

private theorem nonDiagonal4 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) (hca : op c a = b) (hcc : op c c = a) : False :=
  have hbb := forward w hcc hca hcc hca
  split3 a b c (op c b)
    (fun hcb =>
      have hac := forward w hca hcb haa hab
      clash (Ne.symm ba) (forward w hca hcb hab hac) haa)
    (fun hcb =>
      have hbc := forward w hca hcb haa hab
      have hba := forward w hcb hcb hbb hbc
      clash (Ne.symm cb) (forward w hcb hcb hbc hba) hbb)
    (fun hcb =>
      have hbc := forward w hcc hca hca hcb
      have hba := forward w hcc hca hcb hcc
      clash ba (forward w hbb hbc hba hbc) hcc)
    (fun d da db dc hcb => nonDiagonal5 w lim a b c d ba ca cb da db dc haa hab hca hcb hcc)

private theorem nonDiagonal7 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hca : op c a = d) (hcc : op c c = a) : False :=
  lim a b c d (op a c) ba ca cb da db dc
    (fun hac => clash (Ne.symm da) (forward w haa hab hab hac) hca)
    (fun hac =>
      have hcb := forward w haa hab hab hac
      have hcd := forward w hac hab hcb hca
      clash (Ne.symm dc) (forward w hac hab hcd hcc) hca)
    (fun hac =>
      have hcd := forward w hac hac hcc hca
      clash (Ne.symm dc) (forward w hac hac hcd hcc) hca)
    (fun hac =>
      have hcd := forward w haa hab hab hac
      clash (Ne.symm da) (forward w hca hcd haa hab) hac)

private theorem nonDiagonal3 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) : False :=
  have hcc := forward w haa hab haa hab
  split3 a b c (op c a)
    (fun hca =>
      have hac := forward w hca hca haa hab
      clash (Ne.symm ba) (forward w hca hca hab hac) haa)
    (fun hca => nonDiagonal4 w lim a b c ba ca cb haa hab hca hcc)
    (fun hca =>
      have hac := forward w hca hcc haa hab
      clash (Ne.symm ba) (forward w hca hcc hab hac) haa)
    (fun d da db dc hca => nonDiagonal7 w lim a b c d ba ca cb da db dc haa hab hca hcc)

private theorem nonDiagonal1 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b : M)
    (ba : b ≠ a)
    (haa : op a a = b) : False :=
  split2 a b (op a b)
    (fun hab => clash (Ne.symm ba) (forward w haa hab haa hab) haa)
    (fun hab => nonDiagonal2 w a b ba haa hab)
    (fun c ca cb hab => nonDiagonal3 w lim a b c ba ca cb haa hab)

private theorem diagonal2 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t)
    (a b c : M)
    (ca : c ≠ a) (cb : c ≠ b)
    (hab : op a b = c) : False :=
  split3 a b c (op a c)
    (fun hac => clash (Ne.symm cb) (forward w hab hac (diag b) (diag b)) hab)
    (fun hac => clash (Ne.symm ca) (forward w (diag a) (diag a) hab hac) hab)
    (fun hac => clash (Ne.symm ca) (forward w (diag a) (diag a) hab hac) hac)
    (fun _ _ _ dc hac =>
      have had := forward w (diag a) (diag a) hab hac
      clash (Ne.symm dc) (forward w hac had (diag c) (diag c)) hac)

private theorem diagonal1 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t)
    (a b : M)
    (ba : b ≠ a) : False :=
  split2 a b (op a b)
    (fun hab => clash ba (forward w hab (diag a) (diag b) (diag b)) hab)
    (fun hab => clash (Ne.symm ba) (forward w (diag a) (diag a) hab hab) hab)
    (fun c ca cb hab => diagonal2 w diag a b c ca cb hab)

theorem trivial_of_small {M : Type} [DecidableEq M] {op : M → M → M}
    (lim : AtMostFour M) (w : Holds op) : ∀ a b : M, a = b :=
  have diag : ∀ a, op a a = a :=
    fun a => Decidable.byContradiction (fun ha => nonDiagonal1 w lim a (op a a) ha rfl)
  fun a b => Decidable.byContradiction (fun e =>
    diagonal1 w diag a b (Ne.symm e))

theorem no_model {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 4) :
    ¬ ∃ op : Fin n → Fin n → Fin n, Holds op :=
  fun ⟨G, h⟩ =>
    have e := trivial_of_small (op := G) (finAtMostFour hi) h
      ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) lo⟩ ⟨1, lo⟩
    (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val e)

theorem no_model_2 : ¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y (G y x)) (G x (G x z)) :=
  no_model (by decide) (by decide)

theorem no_model_3 : ¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y (G y x)) (G x (G x z)) :=
  no_model (by decide) (by decide)

theorem no_model_4 : ¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y (G y x)) (G x (G x z)) :=
  no_model (by decide) (by decide)

theorem no_model_up_to_4 :
    (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y (G y x)) (G x (G x z))) ∧
    (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y (G y x)) (G x (G x z))) ∧
    (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y (G y x)) (G x (G x z))) :=
  ⟨no_model_2, no_model_3, no_model_4⟩

end Law21714

namespace Law21864

def Holds {M : Type} (op : M → M → M) : Prop :=
  ∀ x y z, x = op (op y (op z x)) (op x (op x y))

private theorem forward {M : Type} {op : M → M → M} (w : Holds op)
    {x y z t1 t2 t3 t4 : M}
    (h1 : op z x = t1)
    (h2 : op y t1 = t2)
    (h3 : op x y = t3)
    (h4 : op x t3 = t4)
    : op t2 t4 = x := by
  have e := (w x y z).symm
  rw [h1, h2, h3, h4] at e
  exact e

private theorem nonDiagonal4 {M : Type} {op : M → M → M} (w : Holds op)
    (a b c : M)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hac : op a c = c) (hca : op c a = b) (hcc : op c c = a) : False :=
  split3 a b c (op c b)
    (fun hcb => clash (Ne.symm ca) (forward w haa hcb hac hac) hac)
    (fun hcb => clash cb (forward w hac hac hca hcb) hcb)
    (fun hcb => clash ca (forward w hac hac hca hcb) hcc)
    (fun _ _ _ _ hcb =>
      have hdc := forward w haa hcb hac hac
      have hcd := forward w hac hac hca hcb
      clash cb (forward w hac hdc hcd hcc) haa)

private theorem nonDiagonal7 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (had : op a d = d)
    (hbb : op b b = c) (hcb : op c b = b) (hcc : op c c = a) : False :=
  have hbd := forward w haa hcb hac had
  lim a b c d (op b a) ba ca cb da db dc
    (fun hba => clash (Ne.symm da) (forward w hba hba hab hac) had)
    (fun hba => clash ba (forward w hcb hab hba hbb) hcc)
    (fun hba => clash (Ne.symm da) (forward w hba hcc hac had) had)
    (fun hba => clash (Ne.symm da) (forward w hba hbd hab hac) had)

private theorem nonDiagonal6 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (hbb : op b b = c)
    (hca : op c a = b) (hcb : op c b = b) (hcc : op c c = a) : False :=
  lim a b c d (op a d) ba ca cb da db dc
    (fun had =>
      have hba := forward w haa hcb hac had
      have hda := forward w hab hac hba hba
      clash (Ne.symm ca) (forward w hba hda had haa) hbb)
    (fun had => clash (Ne.symm ca) (forward w haa hcb hac had) hbb)
    (fun had => clash cb (forward w hac had hca hcb) hcb)
    (fun had => nonDiagonal7 w lim a b c d ba ca cb da db dc haa hab hac had hbb hcb hcc)

private theorem nonDiagonal5 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (hbb : op b b = c)
    (hca : op c a = b) (hcc : op c c = a) : False :=
  have hcd := forward w haa hbb hab hac
  lim a b c d (op c b) ba ca cb da db dc
    (fun hcb =>
      have hba := forward w hcc haa hca hcb
      clash ca (forward w hcc hba hcb hca) hcb)
    (fun hcb => nonDiagonal6 w lim a b c d ba ca cb da db dc haa hab hac hbb hca hcb hcc)
    (fun hcb =>
      have hbc := forward w hcc haa hca hcb
      clash cb (forward w hbc hbc hcb hcc) hca)
    (fun hcb =>
      have hbd := forward w hcc haa hca hcb
      clash cb (forward w hac hbd hcb hcd) hca)

private theorem nonDiagonal3 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) (hca : op c a = b) (hcc : op c c = a) : False :=
  have hbb := forward w hcc hca hcc hca
  split3 a b c (op a c)
    (fun hac => clash (Ne.symm ba) (forward w haa hbb hab hac) hca)
    (fun hac =>
      have hcb := forward w haa hbb hab hac
      clash (Ne.symm ba) (forward w haa hcb hac hab) hac)
    (fun hac => nonDiagonal4 w a b c ca cb haa hac hca hcc)
    (fun d da db dc hac => nonDiagonal5 w lim a b c d ba ca cb da db dc haa hab hac hbb hca hcc)

private theorem nonDiagonal9 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hcc : op c c = a) (hdc : op d c = b)
    (hdd : op d d = c) : False :=
  have hbb := forward w hdd hdc hdd hdc
  lim a b c d (op a c) ba ca cb da db dc
    (fun hac =>
      have hda := forward w haa hbb hab hac
      clash db (forward w hdd hac hda hda) haa)
    (fun hac =>
      have hdb := forward w haa hbb hab hac
      clash db (forward w hdd hcc hdc hdb) haa)
    (fun hac => clash (Ne.symm ba) (forward w haa hbb hab hac) hdc)
    (fun hac => clash (Ne.symm ca) (forward w haa hbb hab hac) hdd)

private theorem nonDiagonal8 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hca : op c a = d) (hcc : op c c = a) : False :=
  have hdd := forward w hcc hca hcc hca
  lim a b c d (op d c) ba ca cb da db dc
    (fun hdc => clash db (forward w hdd hdc hdd hdc) haa)
    (fun hdc => nonDiagonal9 w lim a b c d ba ca cb da db dc haa hab hcc hdc hdd)
    (fun hdc =>
      have had := forward w hdc hcc hcc hca
      clash da (forward w had hdc hdd hdc) hcc)
    (fun hdc => clash dc (forward w hdd hdc hdd hdc) hdd)

private theorem nonDiagonal2 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) : False :=
  have hcc := forward w haa hab haa hab
  split3 a b c (op c a)
    (fun hca =>
      have hbc := forward w hca haa haa hab
      clash cb (forward w hbc hca hcc hca) haa)
    (fun hca => nonDiagonal3 w lim a b c ba ca cb haa hab hca hcc)
    (fun hca => clash ca (forward w hcc hca hcc hca) hcc)
    (fun d da db dc hca => nonDiagonal8 w lim a b c d ba ca cb da db dc haa hab hca hcc)

private theorem nonDiagonal1 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b : M)
    (ba : b ≠ a)
    (haa : op a a = b) : False :=
  split2 a b (op a b)
    (fun hab => clash (Ne.symm ba) (forward w haa hab haa hab) haa)
    (fun hab =>
      have hbb := forward w haa hab haa hab
      clash (Ne.symm ba) (forward w haa hbb hab hab) hab)
    (fun c ca cb hab => nonDiagonal2 w lim a b c ba ca cb haa hab)

private theorem diagonal3 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t)
    (a b c : M)
    (ca : c ≠ a)
    (hab : op a b = a) (hba : op b a = c) : False :=
  have hca := forward w (diag a) hba hab (diag a)
  split3 a b c (op a c)
    (fun hac => clash ca (forward w hac (diag a) hca hca) (diag a))
    (fun hac => clash (Ne.symm ca) (forward w hba hac (diag a) (diag a)) hba)
    (fun hac => clash (Ne.symm ca) (forward w (diag a) hca hac hac) hac)
    (fun _ _ _ _ hac =>
      have hda := forward w hba hac (diag a) (diag a)
      clash ca (forward w (diag c) hac hca hca) hda)

private theorem diagonal2 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t)
    (a b : M)
    (ba : b ≠ a)
    (hab : op a b = a) : False :=
  split2 a b (op b a)
    (fun hba => clash ba (forward w hab (diag a) hba hba) (diag a))
    (fun hba => clash (Ne.symm ba) (forward w (diag a) hba hab (diag a)) hba)
    (fun c ca _ hba => diagonal3 w diag a b c ca hab hba)

private theorem diagonal4 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t)
    (a b : M)
    (ba : b ≠ a)
    (hab : op a b = b) : False :=
  split2 a b (op b a)
    (fun hba => clash (Ne.symm ba) (forward w (diag a) hba hab hab) hab)
    (fun hba => clash (Ne.symm ba) (forward w hba hab (diag a) (diag a)) hba)
    (fun _ _ _ hba =>
      have hcb := forward w (diag a) hba hab hab
      clash ba (forward w hcb hba (diag b) (diag b)) hcb)

private theorem diagonal6 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hab : op a b = c) (hbc : op b c = d) : False :=
  have hdb := forward w hab hbc (diag b) (diag b)
  lim a b c d (op b d) ba ca cb da db dc
    (fun hbd => clash dc (forward w (diag d) hbd hdb hdb) hab)
    (fun hbd =>
      have hcb := forward w hab (diag c) hbc hbd
      clash cb (forward w hbc hbd hcb hcb) (diag b))
    (fun hbd => clash (Ne.symm cb) (forward w hab (diag c) hbc hbd) (diag c))
    (fun hbd => clash (Ne.symm db) (forward w (diag b) hdb hbd hbd) hbd)

private theorem diagonal5 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (hab : op a b = c) : False :=
  split3 a b c (op b c)
    (fun hbc => clash (Ne.symm cb) (forward w hab hbc (diag b) (diag b)) hab)
    (fun hbc =>
      have hcb := forward w hab (diag c) hbc (diag b)
      clash cb (forward w hbc (diag b) hcb hcb) (diag b))
    (fun hbc => clash (Ne.symm cb) (forward w hab (diag c) hbc hbc) (diag c))
    (fun d da db dc hbc => diagonal6 w diag lim a b c d ba ca cb da db dc hab hbc)

private theorem diagonal1 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t) (lim : AtMostFour M)
    (a b : M)
    (ba : b ≠ a) : False :=
  split2 a b (op a b)
    (fun hab => diagonal2 w diag a b ba hab)
    (fun hab => diagonal4 w diag a b ba hab)
    (fun c ca cb hab => diagonal5 w diag lim a b c ba ca cb hab)

theorem trivial_of_small {M : Type} [DecidableEq M] {op : M → M → M}
    (lim : AtMostFour M) (w : Holds op) : ∀ a b : M, a = b :=
  have diag : ∀ a, op a a = a :=
    fun a => Decidable.byContradiction (fun ha => nonDiagonal1 w lim a (op a a) ha rfl)
  fun a b => Decidable.byContradiction (fun e =>
    diagonal1 w diag lim a b (Ne.symm e))

theorem no_model {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 4) :
    ¬ ∃ op : Fin n → Fin n → Fin n, Holds op :=
  fun ⟨G, h⟩ =>
    have e := trivial_of_small (op := G) (finAtMostFour hi) h
      ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) lo⟩ ⟨1, lo⟩
    (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val e)

theorem no_model_2 : ¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y (G z x)) (G x (G x y)) :=
  no_model (by decide) (by decide)

theorem no_model_3 : ¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y (G z x)) (G x (G x y)) :=
  no_model (by decide) (by decide)

theorem no_model_4 : ¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y (G z x)) (G x (G x y)) :=
  no_model (by decide) (by decide)

theorem no_model_up_to_4 :
    (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y (G z x)) (G x (G x y))) ∧
    (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y (G z x)) (G x (G x y))) ∧
    (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y (G z x)) (G x (G x y))) :=
  ⟨no_model_2, no_model_3, no_model_4⟩

end Law21864

namespace Law21865

def Holds {M : Type} (op : M → M → M) : Prop :=
  ∀ x y z, x = op (op y (op z x)) (op x (op x z))

private theorem forward {M : Type} {op : M → M → M} (w : Holds op)
    {x y z t1 t2 t3 t4 : M}
    (h1 : op z x = t1)
    (h2 : op y t1 = t2)
    (h3 : op x z = t3)
    (h4 : op x t3 = t4)
    : op t2 t4 = x := by
  have e := (w x y z).symm
  rw [h1, h2, h3, h4] at e
  exact e

private theorem nonDiagonal5 {M : Type} {op : M → M → M} (w : Holds op)
    (a b c : M)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = c) (hbc : op b c = a)
    (hca : op c a = b) (hcc : op c c = a) : False :=
  split3 a b c (op c b)
    (fun hcb => clash (Ne.symm ca) (forward w haa hcb haa hab) hac)
    (fun hcb => clash cb (forward w hac hac hca hcb) hcb)
    (fun hcb => clash ca (forward w hac hac hca hcb) hcc)
    (fun _ _ _ _ hcb =>
      have hcd := forward w hac hac hca hcb
      clash ca (forward w hbc haa hcb hcd) hbc)

private theorem nonDiagonal7 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hab : op a b = c) (hac : op a c = d) (hba : op b a = d) (hbc : op b c = a)
    (hca : op c a = b) (hcc : op c c = a) (hda : op d a = b) : False :=
  have hdb := forward w hcc hba hcc hca
  lim a b c d (op d d) ba ca cb da db dc
    (fun hdd =>
      have had := forward w hba hdd hab hac
      clash (Ne.symm ba) (forward w hca hdb hac had) hca)
    (fun hdd =>
      have hbd := forward w hba hdd hab hac
      have had := forward w hdb hbc hbd hba
      clash da (forward w had hab hda hdb) hcc)
    (fun hdd =>
      have hcd := forward w hba hdd hab hac
      have had := forward w hba hcd hab hac
      clash (Ne.symm ba) (forward w hca hdb hac had) hca)
    (fun hdd => clash (Ne.symm da) (forward w hba hdd hab hac) hdd)

private theorem nonDiagonal6 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hab : op a b = c) (hac : op a c = d) (hbb : op b b = c) (hbc : op b c = a)
    (hca : op c a = b) (hcc : op c c = a) : False :=
  have hda := forward w hbb hac hbb hbc
  lim a b c d (op b a) ba ca cb da db dc
    (fun hba =>
      have had := forward w hba hba hab hac
      clash (Ne.symm ba) (forward w hca hbb hac had) hca)
    (fun hba => clash (Ne.symm db) (forward w hab hbc hba hbb) hac)
    (fun hba =>
      have had := forward w hba hbc hab hac
      clash (Ne.symm ba) (forward w hca hbb hac had) hca)
    (fun hba => nonDiagonal7 w lim a b c d ba ca cb da db dc hab hac hba hbc hca hcc hda)

private theorem nonDiagonal4 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) (hbb : op b b = c) (hbc : op b c = a)
    (hca : op c a = b) (hcc : op c c = a) : False :=
  split3 a b c (op a c)
    (fun hac =>
      have hcb := forward w hca hab hac haa
      clash (Ne.symm ca) (forward w hca hcb hac haa) hab)
    (fun hac =>
      have hba := forward w hbb hac hbb hbc
      have hcb := forward w hba hab hab hac
      clash (Ne.symm ba) (forward w haa hcb haa hab) hac)
    (fun hac => nonDiagonal5 w a b c ca cb haa hab hac hbc hca hcc)
    (fun d da db dc hac => nonDiagonal6 w lim a b c d ba ca cb da db dc hab hac hbb hbc hca hcc)

private theorem nonDiagonal8 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hbb : op b b = c) (hbc : op b c = d)
    (hca : op c a = b) (hcc : op c c = a) : False :=
  have hdd := forward w hbb hbc hbb hbc
  lim a b c d (op d b) ba ca cb da db dc
    (fun hdb =>
      have hac := forward w haa hdb haa hab
      clash (Ne.symm ca) (forward w hca hdb hac haa) hab)
    (fun hdb => clash (Ne.symm da) (forward w haa hdb haa hab) hbc)
    (fun hdb => clash da (forward w hdd hab hdd hdb) hcc)
    (fun hdb => clash db (forward w hdd hdb hdd hdb) hdd)

private theorem nonDiagonal3 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) (hca : op c a = b) (hcc : op c c = a) : False :=
  have hbb := forward w hcc haa hcc hca
  split3 a b c (op b c)
    (fun hbc => nonDiagonal4 w lim a b c ba ca cb haa hab hbb hbc hca hcc)
    (fun hbc => clash (Ne.symm cb) (forward w hbb hbc hbb hbc) hbb)
    (fun hbc => clash ba (forward w hbb hbc hbb hbc) hcc)
    (fun d da db dc hbc => nonDiagonal8 w lim a b c d ba ca cb da db dc haa hab hbb hbc hca hcc)

private theorem nonDiagonal9 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hca : op c a = d) (hcc : op c c = a) : False :=
  have hdd := forward w hcc hca hcc hca
  lim a b c d (op d c) ba ca cb da db dc
    (fun hdc => clash db (forward w hdd hcc hdd hdc) haa)
    (fun hdc => clash dc (forward w hdd hcc hdd hdc) hab)
    (fun hdc => clash da (forward w hdd hdc hdd hdc) hcc)
    (fun hdc => clash dc (forward w hdd hdc hdd hdc) hdd)

private theorem nonDiagonal2 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) : False :=
  have hcc := forward w haa hab haa hab
  split3 a b c (op c a)
    (fun hca =>
      have hba := forward w hcc haa hcc hca
      clash ca (forward w hcc hba hcc hca) hca)
    (fun hca => nonDiagonal3 w lim a b c ba ca cb haa hab hca hcc)
    (fun hca => clash ca (forward w hcc hca hcc hca) hcc)
    (fun d da db dc hca => nonDiagonal9 w lim a b c d ba ca cb da db dc haa hab hca hcc)

private theorem nonDiagonal1 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b : M)
    (ba : b ≠ a)
    (haa : op a a = b) : False :=
  split2 a b (op a b)
    (fun hab => clash (Ne.symm ba) (forward w haa hab haa hab) haa)
    (fun hab =>
      have hbb := forward w haa hab haa hab
      clash (Ne.symm ba) (forward w haa hbb haa hab) hab)
    (fun c ca cb hab => nonDiagonal2 w lim a b c ba ca cb haa hab)

private theorem diagonal3 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t)
    (a b c : M)
    (ba : b ≠ a)
    (cb : c ≠ b)
    (hab : op a b = b) (hba : op b a = c) : False :=
  have hcb := forward w hba (diag c) hab hab
  split3 a b c (op b c)
    (fun hbc => clash (Ne.symm ba) (forward w hba hbc hab hab) hab)
    (fun hbc => clash (Ne.symm ba) (forward w hba hbc hab hab) (diag b))
    (fun hbc => clash (Ne.symm cb) (forward w hab hab hba hbc) hbc)
    (fun _ _ _ _ hbc =>
      have hbd := forward w hab hab hba hbc
      clash ba (forward w hcb hba hbc hbd) hcb)

private theorem diagonal2 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t)
    (a b : M)
    (ba : b ≠ a)
    (hab : op a b = b) : False :=
  split2 a b (op b a)
    (fun hba => clash (Ne.symm ba) (forward w hba (diag a) hab hab) hab)
    (fun hba => clash (Ne.symm ba) (forward w hba hab hab hab) (diag b))
    (fun c _ cb hba => diagonal3 w diag a b c ba cb hab hba)

private theorem diagonal5 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t)
    (a b c : M)
    (ca : c ≠ a) (cb : c ≠ b)
    (hab : op a b = c) (hbc : op b c = a) (hcb : op c b = b) : False :=
  have hac := forward w (diag c) hbc (diag c) (diag c)
  split3 a b c (op b a)
    (fun hba => clash (Ne.symm ca) (forward w hba (diag a) hab hac) hac)
    (fun hba => clash (Ne.symm ca) (forward w hba hab hab hac) (diag c))
    (fun hba => clash (Ne.symm ca) (forward w hba hac hab hac) (diag c))
    (fun d _ _ _ hba =>
      have hdc := forward w hba (diag d) hab hac
      have hbd := forward w hcb (diag b) hbc hba
      clash (Ne.symm cb) (forward w hab hdc hba hbd) hab)

private theorem diagonal6 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hab : op a b = c) (hbc : op b c = d) (hcb : op c b = b) : False :=
  have hdb := forward w hbc (diag d) hcb hcb
  lim a b c d (op b d) ba ca cb da db dc
    (fun hbd =>
      have hba := forward w hcb (diag b) hbc hbd
      clash (Ne.symm cb) (forward w hdb hbc hbd hba) hdb)
    (fun hbd => clash (Ne.symm cb) (forward w hdb hbc hbd (diag b)) hdb)
    (fun hbd => clash (Ne.symm cb) (forward w hcb hab hbc hbd) (diag c))
    (fun hbd => clash (Ne.symm db) (forward w hcb (diag b) hbc hbd) hbd)

private theorem diagonal4 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (hab : op a b = c) : False :=
  have hcb := forward w (diag b) hab (diag b) (diag b)
  split3 a b c (op b c)
    (fun hbc => diagonal5 w diag a b c ca cb hab hbc hcb)
    (fun hbc => clash cb (forward w hbc hab hcb hcb) hcb)
    (fun hbc => clash (Ne.symm cb) (forward w hcb hab hbc hbc) (diag c))
    (fun d da db dc hbc => diagonal6 w diag lim a b c d ba ca cb da db dc hab hbc hcb)

private theorem diagonal1 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t) (lim : AtMostFour M)
    (a b : M)
    (ba : b ≠ a) : False :=
  split2 a b (op a b)
    (fun hab => clash ba (forward w (diag b) hab (diag b) (diag b)) hab)
    (fun hab => diagonal2 w diag a b ba hab)
    (fun c ca cb hab => diagonal4 w diag lim a b c ba ca cb hab)

theorem trivial_of_small {M : Type} [DecidableEq M] {op : M → M → M}
    (lim : AtMostFour M) (w : Holds op) : ∀ a b : M, a = b :=
  have diag : ∀ a, op a a = a :=
    fun a => Decidable.byContradiction (fun ha => nonDiagonal1 w lim a (op a a) ha rfl)
  fun a b => Decidable.byContradiction (fun e =>
    diagonal1 w diag lim a b (Ne.symm e))

theorem no_model {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 4) :
    ¬ ∃ op : Fin n → Fin n → Fin n, Holds op :=
  fun ⟨G, h⟩ =>
    have e := trivial_of_small (op := G) (finAtMostFour hi) h
      ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) lo⟩ ⟨1, lo⟩
    (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val e)

theorem no_model_2 : ¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y (G z x)) (G x (G x z)) :=
  no_model (by decide) (by decide)

theorem no_model_3 : ¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y (G z x)) (G x (G x z)) :=
  no_model (by decide) (by decide)

theorem no_model_4 : ¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y (G z x)) (G x (G x z)) :=
  no_model (by decide) (by decide)

theorem no_model_up_to_4 :
    (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y (G z x)) (G x (G x z))) ∧
    (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y (G z x)) (G x (G x z))) ∧
    (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y (G z x)) (G x (G x z))) :=
  ⟨no_model_2, no_model_3, no_model_4⟩

end Law21865

namespace Law21866


def Holds {M : Type} (op : M → M → M) : Prop :=
  ∀ x y z w, x = op (op y (op z x)) (op x (op x w))

/-- The diagonal specialization w = z is enough. -/
theorem law21865_of_law21866 {M : Type} {op : M → M → M} (h : Holds op) :
    Law21865.Holds op := fun x y z => h x y z z

theorem no_model {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 4) :
    ¬ ∃ op : Fin n → Fin n → Fin n, Holds op :=
  fun ⟨op, h⟩ => Law21865.no_model lo hi ⟨op, law21865_of_law21866 h⟩

theorem no_model_2 : ¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z w : Fin 2, x = G (G y (G z x)) (G x (G x w)) :=
  no_model (by decide) (by decide)

theorem no_model_3 : ¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z w : Fin 3, x = G (G y (G z x)) (G x (G x w)) :=
  no_model (by decide) (by decide)

theorem no_model_4 : ¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z w : Fin 4, x = G (G y (G z x)) (G x (G x w)) :=
  no_model (by decide) (by decide)

theorem no_model_up_to_4 :
    (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z w : Fin 2, x = G (G y (G z x)) (G x (G x w))) ∧
    (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z w : Fin 3, x = G (G y (G z x)) (G x (G x w))) ∧
    (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z w : Fin 4, x = G (G y (G z x)) (G x (G x w))) :=
  ⟨no_model_2, no_model_3, no_model_4⟩

end Law21866

namespace Law22446

def Holds {M : Type} (op : M → M → M) : Prop :=
  ∀ x y z, x = op (op y (op x x)) (op (op x z) z)

private theorem forward {M : Type} {op : M → M → M} (w : Holds op)
    {x y z t1 t2 t3 t4 : M}
    (h1 : op x x = t1)
    (h2 : op y t1 = t2)
    (h3 : op x z = t3)
    (h4 : op t3 z = t4)
    : op t2 t4 = x := by
  have e := (w x y z).symm
  rw [h1, h2, h3, h4] at e
  exact e

private theorem nonDiagonal3 {M : Type} {op : M → M → M} (w : Holds op)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = b) (hbb : op b b = c) : False :=
  have hbc := forward w haa hab hab hbb
  have hcc := forward w haa hbb hab hbb
  split3 a b c (op a c)
    (fun hac =>
      have hba := forward w haa hab hac hac
      clash ca (forward w hcc haa hcc hac) hba)
    (fun hac =>
      have hba := forward w haa hab hac hbc
      clash (Ne.symm cb) (forward w hbb hac hba haa) hbb)
    (fun hac => clash ba (forward w hbb hac hbc hac) hcc)
    (fun _ da _ _ hac =>
      have hdd := forward w hbb hac hbc hac
      have hbd := forward w hcc haa hcc hac
      clash da (forward w hdd hab hdd hbd) hbc)

private theorem nonDiagonal2 {M : Type} {op : M → M → M} (w : Holds op)
    (a b : M)
    (ba : b ≠ a)
    (haa : op a a = b) (hab : op a b = b) : False :=
  split2 a b (op b b)
    (fun hbb =>
      have hba := forward w haa hab hab hbb
      clash (Ne.symm ba) (forward w haa hbb haa hba) haa)
    (fun hbb => clash (Ne.symm ba) (forward w haa hab hab hbb) hbb)
    (fun c ca cb hbb => nonDiagonal3 w a b c ba ca cb haa hab hbb)

private theorem nonDiagonal6 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hba : op b a = d) (hbc : op b c = c)
    (hcb : op c b = c) (hcc : op c c = a) : False :=
  have hdc := forward w hcc hba hcb hcb
  lim a b c d (op b b) ba ca cb da db dc
    (fun hbb =>
      have hac := forward w haa hbb hab hcb
      clash (Ne.symm ba) (forward w haa hbb hac hac) haa)
    (fun hbb => clash (Ne.symm ca) (forward w haa hbb hab hcb) hbc)
    (fun hbb => clash ba (forward w hbb hbc hbb hcb) hcc)
    (fun hbb => clash (Ne.symm ca) (forward w haa hbb hab hcb) hdc)

private theorem nonDiagonal5 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) (hcb : op c b = c) : False :=
  have hcc := forward w haa hab hab hcb
  have hbc := forward w hcc haa hcb hcb
  split3 a b c (op b a)
    (fun hba =>
      have hca := forward w haa hab haa hba
      have hbb := forward w hcc haa hca haa
      have hac := forward w hcc hba hcb hcb
      clash (Ne.symm cb) (forward w hbb hac hba haa) hcb)
    (fun hba => clash (Ne.symm ca) (forward w haa hab haa hba) hcb)
    (fun hba => clash ca (forward w hcc hba hcb hcb) hcc)
    (fun d da db dc hba => nonDiagonal6 w lim a b c d ba ca cb da db dc haa hab hba hbc hcb hcc)

private theorem nonDiagonal8 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (had : op a d = b) (hcb : op c b = d)
    (hcd : op c d = a) (hdd : op d d = a) : False :=
  have hbb := forward w hdd haa hdd had
  lim a b c d (op c c) ba ca cb da db dc
    (fun hcc => clash (Ne.symm dc) (forward w hcc haa hcd had) hbb)
    (fun hcc => clash (Ne.symm dc) (forward w hcc hab hcd had) hcb)
    (fun hcc => clash (Ne.symm dc) (forward w hcc hcc hcd had) hcb)
    (fun hcc => clash (Ne.symm dc) (forward w hcc had hcd had) hbb)

private theorem nonDiagonal7 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hcb : op c b = d) : False :=
  have hcd := forward w haa hab hab hcb
  have hdd := forward w haa hcb hab hcb
  lim a b c d (op a d) ba ca cb da db dc
    (fun had =>
      have hda := forward w haa hcb had had
      have hba := forward w hdd haa hdd had
      have hdb := forward w hdd hba hda haa
      clash da (forward w hdd hba hdb hdb) hdd)
    (fun had => nonDiagonal8 w lim a b c d ba ca cb da db dc haa hab had hcb hcd hdd)
    (fun had =>
      have hca := forward w haa hab had hcd
      have hda := forward w haa hcb had hcd
      clash dc (forward w hdd hca hda haa) hab)
    (fun had =>
      have hca := forward w haa hab had hdd
      have hda := forward w haa hcb had hdd
      clash dc (forward w hdd hca hda haa) hab)

private theorem nonDiagonal4 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) : False :=
  split3 a b c (op c b)
    (fun hcb => clash (Ne.symm ba) (forward w haa hcb hab hcb) haa)
    (fun hcb => clash (Ne.symm ba) (forward w haa hab hab hcb) hcb)
    (fun hcb => nonDiagonal5 w lim a b c ba ca cb haa hab hcb)
    (fun d da db dc hcb => nonDiagonal7 w lim a b c d ba ca cb da db dc haa hab hcb)

private theorem nonDiagonal1 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b : M)
    (ba : b ≠ a)
    (haa : op a a = b) : False :=
  split2 a b (op a b)
    (fun hab => clash (Ne.symm ba) (forward w haa hab hab hab) haa)
    (fun hab => nonDiagonal2 w a b ba haa hab)
    (fun c ca cb hab => nonDiagonal4 w lim a b c ba ca cb haa hab)

private theorem diagonal1 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t)
    (a b : M)
    (ba : b ≠ a) : False :=
  split2 a b (op a b)
    (fun hab => clash ba (forward w (diag b) hab (diag b) (diag b)) hab)
    (fun hab => clash (Ne.symm ba) (forward w (diag a) (diag a) hab (diag b)) hab)
    (fun c _ cb hab =>
      have hcb := forward w (diag b) hab (diag b) (diag b)
      clash cb (forward w (diag c) (diag c) hcb (diag b)) hcb)

theorem trivial_of_small {M : Type} [DecidableEq M] {op : M → M → M}
    (lim : AtMostFour M) (w : Holds op) : ∀ a b : M, a = b :=
  have diag : ∀ a, op a a = a :=
    fun a => Decidable.byContradiction (fun ha => nonDiagonal1 w lim a (op a a) ha rfl)
  fun a b => Decidable.byContradiction (fun e =>
    diagonal1 w diag a b (Ne.symm e))

theorem no_model {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 4) :
    ¬ ∃ op : Fin n → Fin n → Fin n, Holds op :=
  fun ⟨G, h⟩ =>
    have e := trivial_of_small (op := G) (finAtMostFour hi) h
      ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) lo⟩ ⟨1, lo⟩
    (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val e)

theorem no_model_2 : ¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y (G x x)) (G (G x z) z) :=
  no_model (by decide) (by decide)

theorem no_model_3 : ¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y (G x x)) (G (G x z) z) :=
  no_model (by decide) (by decide)

theorem no_model_4 : ¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y (G x x)) (G (G x z) z) :=
  no_model (by decide) (by decide)

theorem no_model_up_to_4 :
    (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y (G x x)) (G (G x z) z)) ∧
    (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y (G x x)) (G (G x z) z)) ∧
    (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y (G x x)) (G (G x z) z)) :=
  ⟨no_model_2, no_model_3, no_model_4⟩

end Law22446

namespace Law23337

def Holds {M : Type} (op : M → M → M) : Prop :=
  ∀ x y z, x = op (op (op y x) x) (op z (op x z))

private theorem forward {M : Type} {op : M → M → M} (w : Holds op)
    {x y z t1 t2 t3 t4 : M}
    (h1 : op y x = t1)
    (h2 : op t1 x = t2)
    (h3 : op x z = t3)
    (h4 : op z t3 = t4)
    : op t2 t4 = x := by
  have e := (w x y z).symm
  rw [h1, h2, h3, h4] at e
  exact e

private theorem nonDiagonal3 {M : Type} {op : M → M → M} (w : Holds op)
    (a b : M)
    (ba : b ≠ a)
    (haa : op a a = b) (hab : op a b = a) : False :=
  split2 a b (op b a)
    (fun hba => clash (Ne.symm ba) (forward w haa hba haa hab) haa)
    (fun hba => clash (Ne.symm ba) (forward w haa hba haa hab) hba)
    (fun _ _ _ hba =>
      have hca := forward w haa hba haa hab
      clash (Ne.symm ba) (forward w hba hca haa hab) haa)

private theorem nonDiagonal4 {M : Type} {op : M → M → M} (w : Holds op)
    (a b : M)
    (ba : b ≠ a)
    (haa : op a a = b) (hab : op a b = b) (hbb : op b b = a) : False :=
  split2 a b (op b a)
    (fun hba => clash (Ne.symm ba) (forward w haa hba haa hab) hab)
    (fun hba => clash (Ne.symm ba) (forward w haa hba hab hbb) hba)
    (fun _ _ _ hba =>
      have hca := forward w haa hba hab hbb
      clash (Ne.symm ba) (forward w hba hca haa hab) hab)

private theorem nonDiagonal7 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (had : op a d = d) (hba : op b a = d) (hcd : op c d = b)
    (hdc : op d c = a) : False :=
  lim a b c d (op d d) ba ca cb da db dc
    (fun hdd =>
      have hda := forward w haa hba had hdd
      clash (Ne.symm ba) (forward w hba hda had hdd) haa)
    (fun hdd =>
      have hdb := forward w haa hba had hdd
      have hbd := forward w had hdd hdb hba
      clash db (forward w hcd hbd hdb hba) hdd)
    (fun hdd =>
      have hca := forward w had hdd hdd hdc
      clash db (forward w had hdd hdc hca) hcd)
    (fun hdd => clash (Ne.symm da) (forward w haa hba had hdd) hdd)

private theorem nonDiagonal6 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hba : op b a = d) (hbb : op b b = a) : False :=
  have hdc := forward w haa hba haa hab
  have hcd := forward w hbb hab hbb hba
  lim a b c d (op a d) ba ca cb da db dc
    (fun had =>
      have hca := forward w hbb hab hba had
      clash dc (forward w had had hdc hca) hab)
    (fun had =>
      have hcb := forward w hbb hab hba had
      clash (Ne.symm cb) (forward w hcb hbb hba had) hab)
    (fun had =>
      have hda := forward w haa hba had hdc
      clash (Ne.symm ba) (forward w hba hda had hdc) haa)
    (fun had => nonDiagonal7 w lim a b c d ba ca cb da db dc haa had hba hcd hdc)

private theorem nonDiagonal5 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) (hbb : op b b = a) : False :=
  split3 a b c (op b a)
    (fun hba =>
      have hcb := forward w hbb hab hba haa
      clash (Ne.symm cb) (forward w hcb hbb hba haa) hab)
    (fun hba =>
      have hbc := forward w haa hba haa hab
      clash (Ne.symm ba) (forward w haa hba hab hbc) hba)
    (fun hba =>
      have hcc := forward w haa hba haa hab
      clash ba (forward w hbb hab hbb hba) hcc)
    (fun d da db dc hba => nonDiagonal6 w lim a b c d ba ca cb da db dc haa hab hba hbb)

private theorem nonDiagonal2 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b : M)
    (ba : b ≠ a)
    (haa : op a a = b) (hbb : op b b = a) : False :=
  split2 a b (op a b)
    (fun hab => nonDiagonal3 w a b ba haa hab)
    (fun hab => nonDiagonal4 w a b ba haa hab hbb)
    (fun c ca cb hab => nonDiagonal5 w lim a b c ba ca cb haa hab hbb)

private theorem nonDiagonal11 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hab : op a b = b) (hac : op a c = d) (hba : op b a = c) (hbb : op b b = b)
    (hcb : op c b = a) : False :=
  have hbd := forward w hab hbb hba hac
  lim a b c d (op d b) ba ca cb da db dc
    (fun hdb => clash (Ne.symm cb) (forward w hab hbb hbd hdb) hba)
    (fun hdb => clash db (forward w hbd hbd hdb hbb) hbb)
    (fun hdb =>
      have hbc := forward w hab hbb hbd hdb
      clash (Ne.symm cb) (forward w hbb hbb hbc hcb) hba)
    (fun hdb => clash (Ne.symm db) (forward w hdb hdb hbb hbb) hdb)

private theorem nonDiagonal10 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = b) (hba : op b a = c) (hbb : op b b = b) : False :=
  have hcb := forward w haa hba haa hab
  split3 a b c (op a c)
    (fun hac => clash (Ne.symm cb) (forward w hab hbb hba hac) hba)
    (fun hac =>
      have hca := forward w haa hba hac hcb
      clash (Ne.symm ba) (forward w hba hca haa hab) hab)
    (fun hac =>
      have hbc := forward w hab hbb hba hac
      clash (Ne.symm cb) (forward w hab hbb hbc hcb) hba)
    (fun d da db dc hac => nonDiagonal11 w lim a b c d ba ca cb da db dc hab hac hba hbb hcb)

private theorem nonDiagonal9 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b : M)
    (ba : b ≠ a)
    (haa : op a a = b) (hab : op a b = b) (hbb : op b b = b) : False :=
  split2 a b (op b a)
    (fun hba => clash (Ne.symm ba) (forward w haa hba haa hab) hab)
    (fun hba => clash (Ne.symm ba) (forward w haa hba haa hab) hbb)
    (fun c ca cb hba => nonDiagonal10 w lim a b c ba ca cb haa hab hba hbb)

private theorem nonDiagonal13 {M : Type} {op : M → M → M} (w : Holds op)
    (a b c : M)
    (ba : b ≠ a)
    (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) (hba : op b a = c) (hbb : op b b = b) : False :=
  have hcc := forward w haa hba haa hab
  split3 a b c (op b c)
    (fun hbc =>
      have hca := forward w haa hba hab hbc
      clash (Ne.symm ba) (forward w hba hca hab hbc) haa)
    (fun hbc =>
      have hcb := forward w haa hba hab hbc
      clash (Ne.symm cb) (forward w hab hcb hbb hbb) hab)
    (fun hbc => clash (Ne.symm cb) (forward w hbb hbb hbc hcc) hba)
    (fun _ _ _ _ hbc =>
      have hcd := forward w haa hba hab hbc
      clash (Ne.symm cb) (forward w hbb hbb hbc hcd) hba)

private theorem nonDiagonal18 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hab : op a b = c) (hba : op b a = d) (hbb : op b b = b) (hbc : op b c = c)
    (hcb : op c b = b) (hdb : op d b = c) : False :=
  lim a b c d (op c c) ba ca cb da db dc
    (fun hcc => clash (Ne.symm db) (forward w hab hcb hbc hcc) hba)
    (fun hcc => clash cb (forward w hbc hcc hcb hbb) hbb)
    (fun hcc => clash (Ne.symm cb) (forward w hab hcb hbc hcc) hbc)
    (fun hcc =>
      have hbd := forward w hab hcb hbc hcc
      clash (Ne.symm cb) (forward w hab hcb hbd hdb) hbc)

private theorem nonDiagonal17 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (had : op a d = b) (hba : op b a = d)
    (hbb : op b b = b) (hcb : op c b = b) (hdb : op d b = c) : False :=
  lim a b c d (op b c) ba ca cb da db dc
    (fun hbc =>
      have hda := forward w haa hba hab hbc
      clash (Ne.symm ba) (forward w hba hda hab hbc) haa)
    (fun hbc => clash (Ne.symm ca) (forward w haa hba hab hbc) hdb)
    (fun hbc => nonDiagonal18 w lim a b c d ba ca cb da db dc hab hba hbb hbc hcb hdb)
    (fun hbc =>
      have hdd := forward w haa hba hab hbc
      have hbd := forward w hdd had hdb hbc
      clash (Ne.symm db) (forward w hab hcb hbd hdd) hba)

private theorem nonDiagonal16 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (had : op a d = b) (hba : op b a = d)
    (hbb : op b b = b) (hcb : op c b = b) : False :=
  lim a b c d (op d b) ba ca cb da db dc
    (fun hdb =>
      have hda := forward w haa hba had hdb
      clash (Ne.symm ba) (forward w hba hda had hdb) haa)
    (fun hdb => clash (Ne.symm ba) (forward w haa hba had hdb) hdb)
    (fun hdb => nonDiagonal17 w lim a b c d ba ca cb da db dc haa hab had hba hbb hcb hdb)
    (fun hdb => clash (Ne.symm db) (forward w hdb hdb hba had) hdb)

private theorem nonDiagonal15 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (had : op a d = b) (hba : op b a = d)
    (hbb : op b b = b) : False :=
  lim a b c d (op c b) ba ca cb da db dc
    (fun hcb => clash (Ne.symm cb) (forward w hab hcb hba had) hab)
    (fun hcb => nonDiagonal16 w lim a b c d ba ca cb da db dc haa hab had hba hbb hcb)
    (fun hcb => clash (Ne.symm cb) (forward w hab hcb hba had) hcb)
    (fun hcb =>
      have hdb := forward w hab hcb hba had
      clash (Ne.symm ba) (forward w haa hba had hdb) hdb)

private theorem nonDiagonal19 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (had : op a d = d) (hba : op b a = d) (hbb : op b b = b)
    (hdc : op d c = a) : False :=
  have hbd := forward w hbb hbb hba had
  lim a b c d (op d d) ba ca cb da db dc
    (fun hdd =>
      have hda := forward w haa hba had hdd
      clash (Ne.symm ba) (forward w hba hda had hdd) haa)
    (fun hdd =>
      have hdb := forward w haa hba had hdd
      clash (Ne.symm db) (forward w hbb hbb hbd hdb) hba)
    (fun hdd =>
      have hca := forward w had hdd hdd hdc
      clash db (forward w hbd hbd hdc hca) hbd)
    (fun hdd => clash (Ne.symm da) (forward w haa hba had hdd) hdd)

private theorem nonDiagonal14 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hba : op b a = d) (hbb : op b b = b) : False :=
  have hdc := forward w haa hba haa hab
  lim a b c d (op a d) ba ca cb da db dc
    (fun had => clash (Ne.symm db) (forward w hbb hbb hba had) hba)
    (fun had => nonDiagonal15 w lim a b c d ba ca cb da db dc haa hab had hba hbb)
    (fun had =>
      have hda := forward w haa hba had hdc
      clash (Ne.symm ba) (forward w hba hda had hdc) haa)
    (fun had => nonDiagonal19 w lim a b c d ba ca cb da db dc haa had hba hbb hdc)

private theorem nonDiagonal12 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) (hbb : op b b = b) : False :=
  split3 a b c (op b a)
    (fun hba =>
      have hbc := forward w hba haa haa hab
      clash (Ne.symm ba) (forward w haa hba hab hbc) haa)
    (fun hba =>
      have hbc := forward w haa hba haa hab
      clash (Ne.symm ba) (forward w haa hba hab hbc) hba)
    (fun hba => nonDiagonal13 w a b c ba cb haa hab hba hbb)
    (fun d da db dc hba => nonDiagonal14 w lim a b c d ba ca cb da db dc haa hab hba hbb)

private theorem nonDiagonal8 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b : M)
    (ba : b ≠ a)
    (haa : op a a = b) (hbb : op b b = b) : False :=
  split2 a b (op a b)
    (fun hab => clash ba (forward w hab hab hbb hbb) hab)
    (fun hab => nonDiagonal9 w lim a b ba haa hab hbb)
    (fun c ca cb hab => nonDiagonal12 w lim a b c ba ca cb haa hab hbb)

private theorem nonDiagonal22 {M : Type} {op : M → M → M} (w : Holds op)
    (a b c : M)
    (ba : b ≠ a)
    (haa : op a a = b) (hab : op a b = a) : False :=
  split3 a b c (op b a)
    (fun hba => clash (Ne.symm ba) (forward w haa hba haa hab) haa)
    (fun hba => clash (Ne.symm ba) (forward w haa hba haa hab) hba)
    (fun hba =>
      have hca := forward w haa hba haa hab
      clash (Ne.symm ba) (forward w hba hca haa hab) haa)
    (fun _ _ _ _ hba =>
      have hda := forward w haa hba haa hab
      clash (Ne.symm ba) (forward w hba hda haa hab) haa)

private theorem nonDiagonal23 {M : Type} {op : M → M → M} (w : Holds op)
    (a b c : M)
    (ba : b ≠ a)
    (cb : c ≠ b)
    (hab : op a b = b) (hbb : op b b = c) (hcc : op c c = a) : False :=
  split3 a b c (op b c)
    (fun hbc =>
      have hca := forward w hab hbb hbb hbc
      have hcb := forward w hab hbb hbc hca
      clash (Ne.symm cb) (forward w hbb hcb hbc hca) hbb)
    (fun hbc =>
      have hcb := forward w hab hbb hbb hbc
      clash (Ne.symm cb) (forward w hbb hcb hbb hbc) hbb)
    (fun hbc => clash ba (forward w hab hbb hbb hbc) hcc)
    (fun _ _ _ _ hbc =>
      have hcd := forward w hab hbb hbb hbc
      have hcb := forward w hab hbb hbc hcd
      clash (Ne.symm cb) (forward w hbb hcb hbc hcd) hbb)

private theorem nonDiagonal26 {M : Type} {op : M → M → M} (w : Holds op)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a)
    (haa : op a a = b) (hab : op a b = c) (hba : op b a = c) (hbc : op b c = c)
    (hcc : op c c = a) : False :=
  split3 a b c (op c a)
    (fun hca =>
      have hac := forward w hba hca haa hab
      clash (Ne.symm ba) (forward w hba hca hac hca) haa)
    (fun hca => clash (Ne.symm ca) (forward w hba hca haa hab) hbc)
    (fun hca =>
      have hac := forward w hbc hcc hcc hca
      clash ca (forward w hcc hac hca hac) hcc)
    (fun _ da _ _ hca =>
      have hdc := forward w hba hca haa hab
      have had := forward w hbc hcc hcc hca
      clash (Ne.symm da) (forward w haa hba had hdc) hca)

private theorem nonDiagonal29 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (had : op a d = b) (hba : op b a = c)
    (hbb : op b b = c) (hbc : op b c = d) (hcb : op c b = d) (hcd : op c d = a)
    (hdd : op d d = b) : False :=
  lim a b c d (op d b) ba ca cb da db dc
    (fun hdb =>
      have hca := forward w haa hba had hdb
      clash (Ne.symm ba) (forward w hba hca hab hbc) had)
    (fun hdb => clash (Ne.symm da) (forward w haa hba had hdb) hcb)
    (fun hdb => clash ba (forward w hcb hdb hbb hbc) hcd)
    (fun hdb =>
      have hbd := forward w hcd had hdd hdb
      clash db (forward w hdd hbd hdb hbd) hdd)

private theorem nonDiagonal28 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hba : op b a = c) (hbb : op b b = c)
    (hbc : op b c = d) (hcb : op c b = d) (hcc : op c c = a) (hcd : op c d = a) : False :=
  have hdd := forward w hab hcb hbb hbc
  have hda := forward w hab hcb hbc hcd
  lim a b c d (op a d) ba ca cb da db dc
    (fun had => clash (Ne.symm da) (forward w haa hba had hda) hcb)
    (fun had => nonDiagonal29 w lim a b c d ba ca cb da db dc haa hab had hba hbb hbc hcb hcd hdd)
    (fun had => clash da (forward w hcd had hda hab) hcc)
    (fun had => clash (Ne.symm da) (forward w haa hba had hdd) hcb)

private theorem nonDiagonal27 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hba : op b a = c) (hbb : op b b = c)
    (hbc : op b c = d) (hcc : op c c = a) : False :=
  have hcd := forward w haa hba hab hbc
  lim a b c d (op c b) ba ca cb da db dc
    (fun hcb => clash ba (forward w hcb hab hbb hbc) hcd)
    (fun hcb => clash (Ne.symm cb) (forward w hab hcb hbc hcd) hba)
    (fun hcb => clash ba (forward w hab hcb hbb hbc) hcd)
    (fun hcb => nonDiagonal28 w lim a b c d ba ca cb da db dc haa hab hba hbb hbc hcb hcc hcd)

private theorem nonDiagonal25 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) (hba : op b a = c) (hbb : op b b = c)
    (hcc : op c c = a) : False :=
  split3 a b c (op b c)
    (fun hbc =>
      have hca := forward w haa hba hab hbc
      clash (Ne.symm ba) (forward w hba hca hab hbc) haa)
    (fun hbc =>
      have hcb := forward w haa hba hab hbc
      clash (Ne.symm cb) (forward w hab hcb hbb hbc) hab)
    (fun hbc => nonDiagonal26 w a b c ba ca haa hab hba hbc hcc)
    (fun d da db dc hbc => nonDiagonal27 w lim a b c d ba ca cb da db dc haa hab hba hbb hbc hcc)

private theorem nonDiagonal31 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hab : op a b = c) (hbb : op b b = c) (hbc : op b c = c) (hcc : op c c = a)
    (hdc : op d c = a) : False :=
  lim a b c d (op c b) ba ca cb da db dc
    (fun hcb => clash ba (forward w hcb hab hbb hbc) hcc)
    (fun hcb => clash (Ne.symm cb) (forward w hab hcb hbb hbc) hbc)
    (fun hcb => clash ba (forward w hab hcb hbb hbc) hcc)
    (fun hcb => clash ba (forward w hab hcb hbb hbc) hdc)

private theorem nonDiagonal32 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hba : op b a = d) (hbb : op b b = c)
    (hbc : op b c = d) (hcc : op c c = a) (hdc : op d c = a) : False :=
  have hdd := forward w haa hba hab hbc
  lim a b c d (op c b) ba ca cb da db dc
    (fun hcb =>
      have had := forward w hab hcb hbb hbc
      clash (Ne.symm cb) (forward w hbb hcb hba had) hab)
    (fun hcb =>
      have hac := forward w hbc hdc hcb hbb
      clash ca (forward w hcc hac hcb hbb) hcc)
    (fun hcb =>
      have hcd := forward w hab hcb hbb hbc
      clash (Ne.symm cb) (forward w hab hcb hbc hcd) hcb)
    (fun hcb => clash ba (forward w hab hcb hbb hbc) hdd)

private theorem nonDiagonal30 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hba : op b a = d) (hbb : op b b = c)
    (hcc : op c c = a) : False :=
  have hdc := forward w haa hba haa hab
  lim a b c d (op b c) ba ca cb da db dc
    (fun hbc =>
      have hda := forward w haa hba hab hbc
      clash (Ne.symm ba) (forward w hba hda hab hbc) haa)
    (fun hbc =>
      have hdb := forward w haa hba hab hbc
      have hcb := forward w hdb hab hbb hbc
      clash cb (forward w hbc hbc hcb hbb) hbc)
    (fun hbc => nonDiagonal31 w lim a b c d ba ca cb da db dc hab hbb hbc hcc hdc)
    (fun hbc => nonDiagonal32 w lim a b c d ba ca cb da db dc haa hab hba hbb hbc hcc hdc)

private theorem nonDiagonal24 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) (hbb : op b b = c) (hcc : op c c = a) : False :=
  split3 a b c (op b a)
    (fun hba =>
      have hbc := forward w hba haa haa hab
      clash (Ne.symm ba) (forward w haa hba hab hbc) haa)
    (fun hba =>
      have hbc := forward w haa hba haa hab
      clash (Ne.symm ba) (forward w haa hba hab hbc) hba)
    (fun hba => nonDiagonal25 w lim a b c ba ca cb haa hab hba hbb hcc)
    (fun d da db dc hba => nonDiagonal30 w lim a b c d ba ca cb da db dc haa hab hba hbb hcc)

private theorem nonDiagonal35 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hba : op b a = c) (hca : op c a = c) (hcc : op c c = a)
    (hcd : op c d = a) : False :=
  lim a b c d (op a c) ba ca cb da db dc
    (fun hac => clash cb (forward w hac hac hca hac) haa)
    (fun hac =>
      have hbc := forward w hcc hac hcc hca
      have hcb := forward w hac hbc hca hac
      clash ca (forward w hac hbc hcb hbc) hcc)
    (fun hac => clash (Ne.symm ca) (forward w haa hba hac hcc) hca)
    (fun hac => clash (Ne.symm ca) (forward w haa hba hac hcd) hca)

private theorem nonDiagonal36 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hba : op b a = c) (hca : op c a = d)
    (hcc : op c c = a) (hcd : op c d = a) : False :=
  have hdd := forward w hba hca haa hab
  lim a b c d (op a c) ba ca cb da db dc
    (fun hac =>
      have had := forward w hac hac hcc hca
      clash ca (forward w hcc hac hca had) hac)
    (fun hac =>
      have hbd := forward w hcc hac hcc hca
      have hdc := forward w hba hca hab hbd
      have had := forward w hbd hcd hdc hca
      clash da (forward w hcd had hdc hca) hdd)
    (fun hac => clash (Ne.symm da) (forward w haa hba hac hcc) hca)
    (fun hac => clash (Ne.symm da) (forward w haa hba hac hcd) hca)

private theorem nonDiagonal34 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hba : op b a = c) (hcc : op c c = a) : False :=
  have hcd := forward w haa hba haa hab
  lim a b c d (op c a) ba ca cb da db dc
    (fun hca =>
      have hbd := forward w hca haa haa hab
      clash (Ne.symm ca) (forward w hca haa hab hbd) hba)
    (fun hca =>
      have hbd := forward w hba hca haa hab
      clash (Ne.symm ca) (forward w hba hca hab hbd) hba)
    (fun hca => nonDiagonal35 w lim a b c d ba ca cb da db dc haa hba hca hcc hcd)
    (fun hca => nonDiagonal36 w lim a b c d ba ca cb da db dc haa hab hba hca hcc hcd)

private theorem nonDiagonal39 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hab : op a b = d) (hba : op b a = d) (hbb : op b b = c) (hbd : op b d = c)
    (hcc : op c c = a) (hdb : op d b = c) (hdc : op d c = a) : False :=
  have hca := forward w hab hdb hbd hdc
  lim a b c d (op b c) ba ca cb da db dc
    (fun hbc =>
      have hcb := forward w hab hdb hbc hca
      clash (Ne.symm db) (forward w hbb hcb hbb hbc) hba)
    (fun hbc =>
      have hcb := forward w hab hdb hbb hbc
      clash (Ne.symm cb) (forward w hbb hcb hbb hbc) hbb)
    (fun hbc => clash ba (forward w hab hdb hbb hbc) hcc)
    (fun hbc =>
      have hcd := forward w hab hdb hbb hbc
      have hcb := forward w hab hdb hbc hcd
      clash (Ne.symm cb) (forward w hbb hcb hbb hbc) hbd)

private theorem nonDiagonal38 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hba : op b a = d) (hbb : op b b = c)
    (hbd : op b d = c) (hcc : op c c = a) : False :=
  have hdc := forward w haa hba hab hbd
  lim a b c d (op d b) ba ca cb da db dc
    (fun hdb =>
      have hda := forward w hdb hab hbd hdc
      clash (Ne.symm ca) (forward w hba hda haa hab) hbd)
    (fun hdb => clash (Ne.symm db) (forward w hab hdb hbd hdc) hba)
    (fun hdb => nonDiagonal39 w lim a b c d ba ca cb da db dc hab hba hbb hbd hcc hdb hdc)
    (fun hdb =>
      have hda := forward w hab hdb hbd hdc
      clash (Ne.symm ca) (forward w hba hda haa hab) hbd)

private theorem nonDiagonal40 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hba : op b a = d) (hbd : op b d = d)
    (hdd : op d d = a) : False :=
  lim a b c d (op d a) ba ca cb da db dc
    (fun hda =>
      have had := forward w hba hda haa hab
      clash (Ne.symm ba) (forward w hba hda had hda) haa)
    (fun hda => clash (Ne.symm da) (forward w hba hda haa hab) hbd)
    (fun hda =>
      have hcd := forward w hba hda haa hab
      have hac := forward w hbd hdd hdd hda
      clash (Ne.symm ca) (forward w haa hba hac hcd) hda)
    (fun hda =>
      have had := forward w hbd hdd hdd hda
      clash da (forward w hdd had hda had) hdd)

private theorem nonDiagonal37 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hba : op b a = d) (hbb : op b b = c)
    (hcc : op c c = a) : False :=
  have hdd := forward w haa hba haa hab
  lim a b c d (op b d) ba ca cb da db dc
    (fun hbd =>
      have hda := forward w haa hba hab hbd
      clash (Ne.symm ba) (forward w hba hda hab hbd) haa)
    (fun hbd =>
      have hdb := forward w haa hba hab hbd
      have hda := forward w hdb hab hbd hdb
      clash db (forward w hbd hbd hda hab) hbd)
    (fun hbd => nonDiagonal38 w lim a b c d ba ca cb da db dc haa hab hba hbb hbd hcc)
    (fun hbd => nonDiagonal40 w lim a b c d ba ca cb da db dc haa hab hba hbd hdd)

private theorem nonDiagonal33 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hbb : op b b = c) (hcc : op c c = a) : False :=
  lim a b c d (op b a) ba ca cb da db dc
    (fun hba =>
      have hbd := forward w hba haa haa hab
      clash (Ne.symm ba) (forward w haa hba hab hbd) haa)
    (fun hba =>
      have hbd := forward w haa hba haa hab
      clash (Ne.symm ba) (forward w haa hba hab hbd) hba)
    (fun hba => nonDiagonal34 w lim a b c d ba ca cb da db dc haa hab hba hcc)
    (fun hba => nonDiagonal37 w lim a b c d ba ca cb da db dc haa hab hba hbb hcc)

private theorem nonDiagonal21 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hbb : op b b = c) (hcc : op c c = a) : False :=
  split3 a b c (op a b)
    (fun hab => nonDiagonal22 w a b c ba haa hab)
    (fun hab => nonDiagonal23 w a b c ba cb hab hbb hcc)
    (fun hab => nonDiagonal24 w lim a b c ba ca cb haa hab hbb hcc)
    (fun d da db dc hab => nonDiagonal33 w lim a b c d ba ca cb da db dc haa hab hbb hcc)

private theorem nonDiagonal42 {M : Type} {op : M → M → M} (w : Holds op)
    (a b c : M)
    (ba : b ≠ a)
    (haa : op a a = b) (hab : op a b = a) (hcc : op c c = b) : False :=
  split3 a b c (op b a)
    (fun hba => clash (Ne.symm ba) (forward w haa hba haa hab) haa)
    (fun hba => clash (Ne.symm ba) (forward w haa hba haa hab) hba)
    (fun hba => clash (Ne.symm ba) (forward w haa hba hab hba) hcc)
    (fun _ _ _ _ hba =>
      have hda := forward w haa hba haa hab
      clash (Ne.symm ba) (forward w hba hda haa hab) haa)

private theorem nonDiagonal43 {M : Type} {op : M → M → M} (w : Holds op)
    (a b c : M)
    (cb : c ≠ b)
    (hab : op a b = b) (hbb : op b b = c) (hcc : op c c = b) : False :=
  split3 a b c (op b c)
    (fun hbc =>
      have hca := forward w hab hbb hbb hbc
      have hcb := forward w hab hbb hbc hca
      clash (Ne.symm cb) (forward w hbb hcb hbc hca) hbb)
    (fun hbc =>
      have hcb := forward w hab hbb hbb hbc
      clash (Ne.symm cb) (forward w hbb hcb hbb hbc) hbb)
    (fun hbc =>
      have hcb := forward w hab hbb hbc hcc
      clash (Ne.symm cb) (forward w hbb hcb hbb hbc) hbc)
    (fun _ _ _ _ hbc =>
      have hcd := forward w hab hbb hbb hbc
      have hcb := forward w hab hbb hbc hcd
      clash (Ne.symm cb) (forward w hbb hcb hbc hcd) hbb)

private theorem nonDiagonal47 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hab : op a b = c) (hbb : op b b = c) (hbc : op b c = c) (hcc : op c c = b)
    (hdc : op d c = a) : False :=
  lim a b c d (op c b) ba ca cb da db dc
    (fun hcb => clash (Ne.symm cb) (forward w hab hcb hbc hcc) hab)
    (fun hcb => clash (Ne.symm cb) (forward w hab hcb hbb hbc) hbc)
    (fun hcb => clash (Ne.symm cb) (forward w hab hcb hbc hcc) hcb)
    (fun hcb => clash ba (forward w hab hcb hbb hbc) hdc)

private theorem nonDiagonal48 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hba : op b a = d) (hbb : op b b = c)
    (hbc : op b c = d) (hda : op d a = d) (hdc : op d c = a) : False :=
  have hdd := forward w haa hba hab hbc
  lim a b c d (op a d) ba ca cb da db dc
    (fun had => clash db (forward w had had hda had) haa)
    (fun had => clash dc (forward w hdd had hda had) hbb)
    (fun had => clash (Ne.symm da) (forward w haa hba had hdc) hda)
    (fun had => clash (Ne.symm da) (forward w haa hba had hdd) hda)

private theorem nonDiagonal46 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hba : op b a = d) (hbb : op b b = c)
    (hcc : op c c = b) (hda : op d a = d) (hdc : op d c = a) : False :=
  lim a b c d (op b c) ba ca cb da db dc
    (fun hbc => clash (Ne.symm da) (forward w haa hba hab hbc) hda)
    (fun hbc =>
      have hdb := forward w haa hba hab hbc
      have hcb := forward w hdb hab hbb hbc
      clash cb (forward w hbc hbc hcb hbb) hbc)
    (fun hbc => nonDiagonal47 w lim a b c d ba ca cb da db dc hab hbb hbc hcc hdc)
    (fun hbc => nonDiagonal48 w lim a b c d ba ca cb da db dc haa hab hba hbb hbc hda hdc)

private theorem nonDiagonal45 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hba : op b a = d) (hbb : op b b = c)
    (hcc : op c c = b) : False :=
  have hdc := forward w haa hba haa hab
  lim a b c d (op d a) ba ca cb da db dc
    (fun hda =>
      have hbc := forward w hda haa haa hab
      clash (Ne.symm da) (forward w hda haa hab hbc) hba)
    (fun hda =>
      have hbc := forward w hba hda haa hab
      clash (Ne.symm da) (forward w hba hda hab hbc) hba)
    (fun hda => clash (Ne.symm ba) (forward w hba hda haa hab) hcc)
    (fun hda => nonDiagonal46 w lim a b c d ba ca cb da db dc haa hab hba hbb hcc hda hdc)

private theorem nonDiagonal44 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) (hbb : op b b = c) (hcc : op c c = b) : False :=
  split3 a b c (op b a)
    (fun hba =>
      have hbc := forward w hba haa haa hab
      clash (Ne.symm ba) (forward w haa hba hab hbc) haa)
    (fun hba =>
      have hbc := forward w haa hba haa hab
      clash (Ne.symm ba) (forward w haa hba hab hbc) hba)
    (fun hba => clash (Ne.symm ba) (forward w haa hba haa hab) hcc)
    (fun d da db dc hba => nonDiagonal45 w lim a b c d ba ca cb da db dc haa hab hba hbb hcc)

private theorem nonDiagonal51 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hba : op b a = c) (hbb : op b b = c)
    (hbd : op b d = b) (hcc : op c c = b) (hcd : op c d = a) : False :=
  have hcb := forward w haa hba hab hbd
  lim a b c d (op b c) ba ca cb da db dc
    (fun hbc => clash cb (forward w hcc hbc hcc hcb) haa)
    (fun hbc => clash (Ne.symm db) (forward w hbb hcb hbb hbc) hab)
    (fun hbc => clash (Ne.symm db) (forward w hbb hcb hbc hcc) hab)
    (fun hbc =>
      have hda := forward w hcb hab hbc hcd
      clash cb (forward w hcc hbc hcc hcb) hda)

private theorem nonDiagonal54 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hab : op a b = d) (hac : op a c = b) (hba : op b a = c) (hbb : op b b = c) : False :=
  lim a b c d (op d b) ba ca cb da db dc
    (fun hdb => clash (Ne.symm db) (forward w hab hdb hba hac) hab)
    (fun hdb => clash (Ne.symm cb) (forward w hab hdb hba hac) hbb)
    (fun hdb =>
      have hcb := forward w hab hdb hba hac
      clash (Ne.symm cb) (forward w hbb hcb hba hac) hbb)
    (fun hdb => clash (Ne.symm db) (forward w hab hdb hba hac) hdb)

private theorem nonDiagonal53 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hba : op b a = c) (hbb : op b b = c)
    (hca : op c a = c) (hcc : op c c = b) (hcd : op c d = a) : False :=
  lim a b c d (op a c) ba ca cb da db dc
    (fun hac => clash (Ne.symm ba) (forward w haa hba hac hca) hcc)
    (fun hac => nonDiagonal54 w lim a b c d ba ca cb da db dc hab hac hba hbb)
    (fun hac =>
      have hcb := forward w haa hba hac hcc
      clash (Ne.symm cb) (forward w hbb hcb hba hac) hac)
    (fun hac => clash (Ne.symm ca) (forward w haa hba hac hcd) hca)

private theorem nonDiagonal55 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hba : op b a = c) (hbd : op b d = d)
    (hca : op c a = d) (hcd : op c d = a) : False :=
  have hdd := forward w hba hca haa hab
  lim a b c d (op d b) ba ca cb da db dc
    (fun hdb =>
      have hda := forward w hdb hab hbd hdd
      have had := forward w hbd hdd hda hab
      clash da (forward w hcd had hda hab) hdd)
    (fun hdb => clash (Ne.symm cb) (forward w hab hdb hbd hdd) hba)
    (fun hdb => clash (Ne.symm db) (forward w hab hdb hbd hdd) hca)
    (fun hdb =>
      have hda := forward w hab hdb hbd hdd
      have had := forward w hbd hdd hda hab
      clash da (forward w hcd had hda hab) hdd)

private theorem nonDiagonal52 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hba : op b a = c) (hbb : op b b = c)
    (hbd : op b d = d) (hcc : op c c = b) (hcd : op c d = a) : False :=
  lim a b c d (op c a) ba ca cb da db dc
    (fun hca => clash (Ne.symm da) (forward w hca haa haa hab) hbd)
    (fun hca => clash (Ne.symm da) (forward w hba hca haa hab) hbd)
    (fun hca => nonDiagonal53 w lim a b c d ba ca cb da db dc haa hab hba hbb hca hcc hcd)
    (fun hca => nonDiagonal55 w lim a b c d ba ca cb da db dc haa hab hba hbd hca hcd)

private theorem nonDiagonal50 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hba : op b a = c) (hbb : op b b = c)
    (hcc : op c c = b) : False :=
  have hcd := forward w haa hba haa hab
  lim a b c d (op b d) ba ca cb da db dc
    (fun hbd =>
      have hca := forward w haa hba hab hbd
      clash (Ne.symm ba) (forward w hba hca hab hbd) haa)
    (fun hbd => nonDiagonal51 w lim a b c d ba ca cb da db dc haa hab hba hbb hbd hcc hcd)
    (fun hbd => clash (Ne.symm ba) (forward w haa hba hab hbd) hcc)
    (fun hbd => nonDiagonal52 w lim a b c d ba ca cb da db dc haa hab hba hbb hbd hcc hcd)

private theorem nonDiagonal58 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hab : op a b = d) (hba : op b a = d) (hbb : op b b = c) (hbd : op b d = c)
    (hcc : op c c = b) (hdb : op d b = c) (hdc : op d c = a) : False :=
  have hca := forward w hab hdb hbd hdc
  lim a b c d (op b c) ba ca cb da db dc
    (fun hbc =>
      have hcb := forward w hab hdb hbc hca
      clash (Ne.symm db) (forward w hbb hcb hbb hbc) hba)
    (fun hbc =>
      have hcb := forward w hab hdb hbb hbc
      clash (Ne.symm cb) (forward w hbb hcb hbb hbc) hbb)
    (fun hbc =>
      have hcb := forward w hab hdb hbc hcc
      clash (Ne.symm cb) (forward w hbb hcb hbb hbc) hbc)
    (fun hbc =>
      have hcd := forward w hab hdb hbb hbc
      have hcb := forward w hab hdb hbc hcd
      clash (Ne.symm cb) (forward w hbb hcb hbb hbc) hbd)

private theorem nonDiagonal57 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hba : op b a = d) (hbb : op b b = c)
    (hbd : op b d = c) (hcc : op c c = b) : False :=
  have hdc := forward w haa hba hab hbd
  lim a b c d (op d b) ba ca cb da db dc
    (fun hdb =>
      have hda := forward w hdb hab hbd hdc
      clash (Ne.symm ca) (forward w hba hda haa hab) hbd)
    (fun hdb => clash (Ne.symm db) (forward w hab hdb hbd hdc) hba)
    (fun hdb => nonDiagonal58 w lim a b c d ba ca cb da db dc hab hba hbb hbd hcc hdb hdc)
    (fun hdb =>
      have hda := forward w hab hdb hbd hdc
      clash (Ne.symm ca) (forward w hba hda haa hab) hbd)

private theorem nonDiagonal59 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hba : op b a = d) (hbd : op b d = d)
    (hdd : op d d = a) : False :=
  lim a b c d (op d a) ba ca cb da db dc
    (fun hda =>
      have had := forward w hba hda haa hab
      clash (Ne.symm ba) (forward w hba hda had hda) haa)
    (fun hda => clash (Ne.symm da) (forward w hba hda haa hab) hbd)
    (fun hda =>
      have hcd := forward w hba hda haa hab
      have hac := forward w hbd hdd hdd hda
      clash (Ne.symm ca) (forward w haa hba hac hcd) hda)
    (fun hda =>
      have had := forward w hbd hdd hdd hda
      clash da (forward w hdd had hda had) hdd)

private theorem nonDiagonal56 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hba : op b a = d) (hbb : op b b = c)
    (hcc : op c c = b) : False :=
  have hdd := forward w haa hba haa hab
  lim a b c d (op b d) ba ca cb da db dc
    (fun hbd =>
      have hda := forward w haa hba hab hbd
      clash (Ne.symm ba) (forward w hba hda hab hbd) haa)
    (fun hbd =>
      have hdb := forward w haa hba hab hbd
      have hda := forward w hdb hab hbd hdb
      clash db (forward w hbd hbd hda hab) hbd)
    (fun hbd => nonDiagonal57 w lim a b c d ba ca cb da db dc haa hab hba hbb hbd hcc)
    (fun hbd => nonDiagonal59 w lim a b c d ba ca cb da db dc haa hab hba hbd hdd)

private theorem nonDiagonal49 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hbb : op b b = c) (hcc : op c c = b) : False :=
  lim a b c d (op b a) ba ca cb da db dc
    (fun hba =>
      have hbd := forward w hba haa haa hab
      clash (Ne.symm ba) (forward w haa hba hab hbd) haa)
    (fun hba =>
      have hbd := forward w haa hba haa hab
      clash (Ne.symm ba) (forward w haa hba hab hbd) hba)
    (fun hba => nonDiagonal50 w lim a b c d ba ca cb da db dc haa hab hba hbb hcc)
    (fun hba => nonDiagonal56 w lim a b c d ba ca cb da db dc haa hab hba hbb hcc)

private theorem nonDiagonal41 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hbb : op b b = c) (hcc : op c c = b) : False :=
  split3 a b c (op a b)
    (fun hab => nonDiagonal42 w a b c ba haa hab hcc)
    (fun hab => nonDiagonal43 w a b c cb hab hbb hcc)
    (fun hab => nonDiagonal44 w lim a b c ba ca cb haa hab hbb hcc)
    (fun d da db dc hab => nonDiagonal49 w lim a b c d ba ca cb da db dc haa hab hbb hcc)

private theorem nonDiagonal63 {M : Type} {op : M → M → M} (w : Holds op)
    (a b c : M)
    (ba : b ≠ a)
    (haa : op a a = b) (hac : op a c = b) (hcb : op c b = a) : False :=
  split3 a b c (op b a)
    (fun hba => clash (Ne.symm ba) (forward w haa hba hac hcb) haa)
    (fun hba => clash (Ne.symm ba) (forward w haa hba hac hcb) hba)
    (fun hba =>
      have hca := forward w haa hba hac hcb
      clash (Ne.symm ba) (forward w hba hca hac hcb) haa)
    (fun _ _ _ _ hba =>
      have hda := forward w haa hba hac hcb
      clash (Ne.symm ba) (forward w hba hda hac hcb) haa)

private theorem nonDiagonal64 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hac : op a c = b) (hbb : op b b = c) (hbc : op b c = c) (hcb : op c b = d)
    (hcc : op c c = c) : False :=
  have hdc := forward w hbb hcb hbb hbc
  lim a b c d (op b d) ba ca cb da db dc
    (fun hbd =>
      have hca := forward w hac hbc hcb hbd
      clash (Ne.symm dc) (forward w hbc hcc hca hac) hcb)
    (fun hbd => clash (Ne.symm dc) (forward w hac hbc hcb hbd) hcb)
    (fun hbd =>
      have hdb := forward w hbb hcb hbd hdc
      clash (Ne.symm cb) (forward w hcb hdb hbb hbc) hbc)
    (fun hbd =>
      have hcd := forward w hac hbc hcb hbd
      clash (Ne.symm dc) (forward w hac hbc hcd hdc) hcb)

private theorem nonDiagonal62 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hac : op a c = b) (hbb : op b b = c) (hbc : op b c = c)
    (hcc : op c c = c) : False :=
  split3 a b c (op c b)
    (fun hcb => nonDiagonal63 w a b c ba haa hac hcb)
    (fun hcb => clash (Ne.symm cb) (forward w hbb hcb hbb hbc) hbc)
    (fun hcb => clash (Ne.symm cb) (forward w hbb hcb hbb hbc) hcc)
    (fun d da db dc hcb => nonDiagonal64 w lim a b c d ba ca cb da db dc hac hbb hbc hcb hcc)

private theorem nonDiagonal66 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hac : op a c = b) (hcb : op c b = a) : False :=
  lim a b c d (op b a) ba ca cb da db dc
    (fun hba => clash (Ne.symm ba) (forward w haa hba hac hcb) haa)
    (fun hba => clash (Ne.symm ba) (forward w haa hba hac hcb) hba)
    (fun hba =>
      have hca := forward w haa hba hac hcb
      clash (Ne.symm ba) (forward w hba hca hac hcb) haa)
    (fun hba =>
      have hda := forward w haa hba hac hcb
      clash (Ne.symm ba) (forward w hba hda hac hcb) haa)

private theorem nonDiagonal67 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hbb : op b b = c) (hbc : op b c = d) (hcb : op c b = d) (hdc : op d c = c) : False :=
  have hdd := forward w hbb hcb hbb hbc
  lim a b c d (op c d) ba ca cb da db dc
    (fun hcd =>
      have hda := forward w hbb hcb hbc hcd
      clash (Ne.symm dc) (forward w hbc hdc hcd hda) hcb)
    (fun hcd =>
      have hdb := forward w hbb hcb hbc hcd
      clash (Ne.symm cb) (forward w hcb hdb hbc hcd) hbb)
    (fun hcd => clash (Ne.symm cb) (forward w hbb hcb hbc hcd) hdc)
    (fun hcd => clash (Ne.symm dc) (forward w hbc hdc hcd hdd) hcb)

private theorem nonDiagonal65 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hac : op a c = b) (hbb : op b b = c) (hbc : op b c = d)
    (hcc : op c c = c) : False :=
  have hdc := forward w hac hbc hcc hcc
  lim a b c d (op c b) ba ca cb da db dc
    (fun hcb => nonDiagonal66 w lim a b c d ba ca cb da db dc haa hac hcb)
    (fun hcb =>
      have hcd := forward w hcb hbb hbb hbc
      clash (Ne.symm cb) (forward w hbb hcb hbc hcd) hbb)
    (fun hcb =>
      have hcd := forward w hbb hcb hbb hbc
      clash (Ne.symm cb) (forward w hbb hcb hbc hcd) hcb)
    (fun hcb => nonDiagonal67 w lim a b c d ba ca cb da db dc hbb hbc hcb hdc)

private theorem nonDiagonal61 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hac : op a c = b) (hbb : op b b = c) (hcc : op c c = c) : False :=
  split3 a b c (op b c)
    (fun hbc => clash cb (forward w hac hbc hcc hcc) hac)
    (fun hbc => clash cb (forward w hac hbc hcc hcc) hbc)
    (fun hbc => nonDiagonal62 w lim a b c ba ca cb haa hac hbb hbc hcc)
    (fun d da db dc hbc => nonDiagonal65 w lim a b c d ba ca cb da db dc haa hac hbb hbc hcc)

private theorem nonDiagonal69 {M : Type} {op : M → M → M} (w : Holds op)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a)
    (haa : op a a = b) (hac : op a c = c) (hba : op b a = b) (hbb : op b b = c)
    (hcc : op c c = c) : False :=
  have hbc := forward w haa hba hac hcc
  split3 a b c (op a b)
    (fun hab => clash (Ne.symm ba) (forward w haa hba haa hab) hba)
    (fun hab => clash (Ne.symm ca) (forward w haa hba haa hab) hbb)
    (fun hab => clash (Ne.symm ba) (forward w haa hba hab hbc) hba)
    (fun _ _ _ _ hab =>
      have hbd := forward w haa hba haa hab
      clash (Ne.symm ba) (forward w haa hba hab hbd) hba)

private theorem nonDiagonal71 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hac : op a c = c) (hba : op b a = d) (hbb : op b b = c)
    (hcc : op c c = c) (hda : op d a = b) : False :=
  have hbc := forward w hba hda hac hcc
  lim a b c d (op a b) ba ca cb da db dc
    (fun hab => clash (Ne.symm ba) (forward w haa hba haa hab) hda)
    (fun hab => clash (Ne.symm ca) (forward w hba hda haa hab) hbb)
    (fun hab => clash (Ne.symm ba) (forward w haa hba hab hbc) hda)
    (fun hab =>
      have hbd := forward w hba hda haa hab
      clash (Ne.symm da) (forward w hba hda hab hbd) hba)

private theorem nonDiagonal73 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (had : op a d = b) (hba : op b a = d) (hbb : op b b = c)
    (hda : op d a = d) (hdc : op d c = a) : False :=
  lim a b c d (op b d) ba ca cb da db dc
    (fun hbd => clash dc (forward w hbd had hda had) hbb)
    (fun hbd => clash dc (forward w had hbd hda had) hbb)
    (fun hbd =>
      have hcb := forward w had hbd hda had
      clash (Ne.symm db) (forward w hbb hcb hbd hdc) hda)
    (fun hbd =>
      have hdb := forward w had hbd hda had
      have hdd := forward w had hbd hdb hbd
      clash (Ne.symm da) (forward w haa hba had hdb) hdd)

private theorem nonDiagonal74 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (had : op a d = d) (hba : op b a = d) (hda : op d a = d) : False :=
  lim a b c d (op d d) ba ca cb da db dc
    (fun hdd => clash (Ne.symm da) (forward w haa hba had hdd) hda)
    (fun hdd =>
      have hbd := forward w had hdd hda had
      clash db (forward w hdd hbd hda had) hdd)
    (fun hdd =>
      have hcd := forward w had hdd hda had
      clash dc (forward w hdd hcd hda had) hdd)
    (fun hdd => clash (Ne.symm da) (forward w haa hba had hdd) hdd)

private theorem nonDiagonal72 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hba : op b a = d) (hbb : op b b = c) (hda : op d a = d)
    (hdc : op d c = a) : False :=
  lim a b c d (op a d) ba ca cb da db dc
    (fun had => clash db (forward w had had hda had) haa)
    (fun had => nonDiagonal73 w lim a b c d ba ca cb da db dc haa had hba hbb hda hdc)
    (fun had => clash (Ne.symm da) (forward w haa hba had hdc) hda)
    (fun had => nonDiagonal74 w lim a b c d ba ca cb da db dc haa had hba hda)

private theorem nonDiagonal70 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hac : op a c = c) (hba : op b a = d) (hbb : op b b = c)
    (hcc : op c c = c) : False :=
  have hdc := forward w haa hba hac hcc
  lim a b c d (op d a) ba ca cb da db dc
    (fun hda => clash (Ne.symm ca) (forward w hba hda hac hcc) hac)
    (fun hda => nonDiagonal71 w lim a b c d ba ca cb da db dc haa hac hba hbb hcc hda)
    (fun hda => clash (Ne.symm ca) (forward w hba hda hac hcc) hcc)
    (fun hda => nonDiagonal72 w lim a b c d ba ca cb da db dc haa hba hbb hda hdc)

private theorem nonDiagonal68 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hac : op a c = c) (hbb : op b b = c) (hcc : op c c = c) : False :=
  split3 a b c (op b a)
    (fun hba => clash (Ne.symm ca) (forward w haa hba hac hcc) hac)
    (fun hba => nonDiagonal69 w a b c ba ca haa hac hba hbb hcc)
    (fun hba => clash (Ne.symm ca) (forward w haa hba hac hcc) hcc)
    (fun d da db dc hba => nonDiagonal70 w lim a b c d ba ca cb da db dc haa hac hba hbb hcc)

private theorem nonDiagonal77 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hac : op a c = d) (hbb : op b b = c) (hbc : op b c = c) (hcb : op c b = d)
    (hcc : op c c = c) (hdc : op d c = b) : False :=
  lim a b c d (op b d) ba ca cb da db dc
    (fun hbd =>
      have hca := forward w hbc hcc hcb hbd
      have hcd := forward w hcc hcc hca hac
      clash (Ne.symm dc) (forward w hcc hcc hcd hdc) hcb)
    (fun hbd => clash (Ne.symm dc) (forward w hbc hcc hcb hbd) hcb)
    (fun hbd =>
      have hdb := forward w hbb hcb hbd hdc
      clash (Ne.symm cb) (forward w hcb hdb hbb hbc) hbc)
    (fun hbd => clash (Ne.symm dc) (forward w hac hdc hcb hbd) hbd)

private theorem nonDiagonal76 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hac : op a c = d) (hbb : op b b = c) (hcc : op c c = c) (hdc : op d c = b) : False :=
  have hbc := forward w hac hdc hcc hcc
  lim a b c d (op c b) ba ca cb da db dc
    (fun hcb => clash (Ne.symm db) (forward w hbb hcb hbb hbc) hac)
    (fun hcb => clash (Ne.symm cb) (forward w hbb hcb hbb hbc) hbc)
    (fun hcb => clash (Ne.symm cb) (forward w hbb hcb hbb hbc) hcc)
    (fun hcb => nonDiagonal77 w lim a b c d ba ca cb da db dc hac hbb hbc hcb hcc hdc)

private theorem nonDiagonal79 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hac : op a c = d) (hbb : op b b = c) (hca : op c a = a)
    (hcc : op c c = c) (hdc : op d c = c) : False :=
  have hcb := forward w hac hdc hca haa
  lim a b c d (op b c) ba ca cb da db dc
    (fun hbc => clash ba (forward w hbb hcb hbb hbc) hca)
    (fun hbc => clash (Ne.symm cb) (forward w hbb hcb hbb hbc) hcb)
    (fun hbc => clash (Ne.symm cb) (forward w hbb hcb hbb hbc) hcc)
    (fun hbc =>
      have hcd := forward w hbb hcb hbb hbc
      clash (Ne.symm cb) (forward w hbb hcb hbc hcd) hcb)

private theorem nonDiagonal81 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = b) (hac : op a c = d) (hbb : op b b = c)
    (hca : op c a = b) (hdc : op d c = c) : False :=
  have hcb := forward w hac hdc hca hab
  lim a b c d (op b a) ba ca cb da db dc
    (fun hba => clash (Ne.symm ba) (forward w haa hba haa hab) hab)
    (fun hba => clash (Ne.symm ca) (forward w haa hba haa hab) hbb)
    (fun hba => clash (Ne.symm ca) (forward w haa hba haa hab) hcb)
    (fun hba => clash (Ne.symm ca) (forward w haa hba hab hbb) hdc)

private theorem nonDiagonal82 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (hcc : op c c = c)
    (hdc : op d c = c) : False :=
  lim a b c d (op b a) ba ca cb da db dc
    (fun hba => clash (Ne.symm da) (forward w haa hba haa hab) hac)
    (fun hba =>
      have hbc := forward w haa hba haa hab
      clash (Ne.symm ba) (forward w haa hba hab hbc) hba)
    (fun hba => clash (Ne.symm ca) (forward w haa hba haa hab) hcc)
    (fun hba => clash (Ne.symm ca) (forward w haa hba haa hab) hdc)

private theorem nonDiagonal80 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hac : op a c = d) (hbb : op b b = c) (hca : op c a = b)
    (hcc : op c c = c) (hdc : op d c = c) : False :=
  lim a b c d (op a b) ba ca cb da db dc
    (fun hab => clash cb (forward w hac hdc hca hab) hca)
    (fun hab => nonDiagonal81 w lim a b c d ba ca cb da db dc haa hab hac hbb hca hdc)
    (fun hab => nonDiagonal82 w lim a b c d ba ca cb da db dc haa hab hac hcc hdc)
    (fun hab =>
      have hcd := forward w hac hdc hca hab
      clash dc (forward w hcd hcd hdc hcc) hcc)

private theorem nonDiagonal84 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hac : op a c = d) (had : op a d = b) (hbb : op b b = c) (hca : op c a = d)
    (hcc : op c c = c) (hdc : op d c = c) : False :=
  have hcb := forward w hac hdc hca had
  lim a b c d (op b c) ba ca cb da db dc
    (fun hbc => clash (Ne.symm db) (forward w hbb hcb hbb hbc) hca)
    (fun hbc => clash (Ne.symm cb) (forward w hbb hcb hbb hbc) hcb)
    (fun hbc => clash (Ne.symm cb) (forward w hbb hcb hbb hbc) hcc)
    (fun hbc =>
      have hcd := forward w hbb hcb hbb hbc
      clash (Ne.symm cb) (forward w hbb hcb hbc hcd) hcb)

private theorem nonDiagonal86 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (had : op a d = c) (hbb : op b b = c) (hcc : op c c = c) (hcd : op c d = b)
    (hdc : op d c = c) : False :=
  have hbc := forward w had hcd hdc hcc
  lim a b c d (op c b) ba ca cb da db dc
    (fun hcb => clash (Ne.symm cb) (forward w hbb hcb hbb hbc) had)
    (fun hcb => clash (Ne.symm cb) (forward w hbb hcb hbc hcd) hbb)
    (fun hcb => clash (Ne.symm cb) (forward w hbb hcb hbc hcd) hcb)
    (fun hcb =>
      have hdb := forward w hbb hcb hbc hcd
      clash (Ne.symm cb) (forward w hcb hdb hbc hcd) hbb)

private theorem nonDiagonal85 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (had : op a d = c) (hbb : op b b = c) (hcc : op c c = c) (hdc : op d c = c) : False :=
  lim a b c d (op c d) ba ca cb da db dc
    (fun hcd => clash dc (forward w hcd had hdc hcc) hcc)
    (fun hcd => nonDiagonal86 w lim a b c d ba ca cb da db dc had hbb hcc hcd hdc)
    (fun hcd => clash dc (forward w had hcd hdc hcc) hcc)
    (fun hcd => clash dc (forward w had hcd hdc hcc) hdc)

private theorem nonDiagonal83 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hac : op a c = d) (hbb : op b b = c) (hca : op c a = d) (hcc : op c c = c)
    (hdc : op d c = c) : False :=
  lim a b c d (op a d) ba ca cb da db dc
    (fun had => clash (Ne.symm dc) (forward w hac hdc hca had) hca)
    (fun had => nonDiagonal84 w lim a b c d ba ca cb da db dc hac had hbb hca hcc hdc)
    (fun had => nonDiagonal85 w lim a b c d ba ca cb da db dc had hbb hcc hdc)
    (fun had =>
      have hcd := forward w hac hdc hca had
      clash dc (forward w hcd hcd hdc hcc) hcc)

private theorem nonDiagonal78 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hac : op a c = d) (hbb : op b b = c) (hcc : op c c = c)
    (hdc : op d c = c) : False :=
  lim a b c d (op c a) ba ca cb da db dc
    (fun hca => nonDiagonal79 w lim a b c d ba ca cb da db dc haa hac hbb hca hcc hdc)
    (fun hca => nonDiagonal80 w lim a b c d ba ca cb da db dc haa hac hbb hca hcc hdc)
    (fun hca =>
      have hcd := forward w hac hdc hca hac
      clash dc (forward w hcd hcd hdc hcc) hcc)
    (fun hca => nonDiagonal83 w lim a b c d ba ca cb da db dc hac hbb hca hcc hdc)

private theorem nonDiagonal75 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hac : op a c = d) (hbb : op b b = c) (hcc : op c c = c) : False :=
  lim a b c d (op d c) ba ca cb da db dc
    (fun hdc => clash (Ne.symm dc) (forward w hac hdc hcc hcc) hac)
    (fun hdc => nonDiagonal76 w lim a b c d ba ca cb da db dc hac hbb hcc hdc)
    (fun hdc => nonDiagonal78 w lim a b c d ba ca cb da db dc haa hac hbb hcc hdc)
    (fun hdc => clash (Ne.symm dc) (forward w hac hdc hcc hcc) hdc)

private theorem nonDiagonal60 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hbb : op b b = c) (hcc : op c c = c) : False :=
  split3 a b c (op a c)
    (fun hac => clash ca (forward w hac hac hcc hcc) hac)
    (fun hac => nonDiagonal61 w lim a b c ba ca cb haa hac hbb hcc)
    (fun hac => nonDiagonal68 w lim a b c ba ca cb haa hac hbb hcc)
    (fun d da db dc hac => nonDiagonal75 w lim a b c d ba ca cb da db dc haa hac hbb hcc)

private theorem nonDiagonal89 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = a) (hcc : op c c = d) : False :=
  lim a b c d (op b a) ba ca cb da db dc
    (fun hba => clash (Ne.symm ba) (forward w haa hba haa hab) haa)
    (fun hba => clash (Ne.symm ba) (forward w haa hba haa hab) hba)
    (fun hba => clash (Ne.symm da) (forward w haa hba hab hba) hcc)
    (fun hba =>
      have hda := forward w haa hba haa hab
      clash (Ne.symm ba) (forward w hba hda haa hab) haa)

private theorem nonDiagonal90 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hab : op a b = b) (hbb : op b b = c) (hcc : op c c = d) : False :=
  lim a b c d (op b c) ba ca cb da db dc
    (fun hbc =>
      have hca := forward w hab hbb hbb hbc
      have hcb := forward w hab hbb hbc hca
      clash (Ne.symm cb) (forward w hbb hcb hbc hca) hbb)
    (fun hbc =>
      have hcb := forward w hab hbb hbb hbc
      clash (Ne.symm cb) (forward w hbb hcb hbb hbc) hbb)
    (fun hbc => clash (Ne.symm db) (forward w hab hbb hbb hbc) hcc)
    (fun hbc =>
      have hcd := forward w hab hbb hbb hbc
      have hcb := forward w hab hbb hbc hcd
      clash (Ne.symm cb) (forward w hbb hcb hbc hcd) hbb)

private theorem nonDiagonal94 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hab : op a b = c) (hbb : op b b = c) (hbc : op b c = d) (hcd : op c d = b)
    (hdd : op d d = a) : False :=
  lim a b c d (op c b) ba ca cb da db dc
    (fun hcb => clash (Ne.symm cb) (forward w hab hcb hbc hcd) hab)
    (fun hcb => clash (Ne.symm cb) (forward w hab hcb hbc hcd) hbb)
    (fun hcb => clash (Ne.symm cb) (forward w hab hcb hbc hcd) hcb)
    (fun hcb => clash ba (forward w hab hcb hbb hbc) hdd)

private theorem nonDiagonal93 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hba : op b a = d) (hbb : op b b = c)
    (hcc : op c c = d) (hcd : op c d = b) (hdc : op d c = a) (hdd : op d d = a) : False :=
  lim a b c d (op b c) ba ca cb da db dc
    (fun hbc =>
      have hda := forward w haa hba hab hbc
      clash (Ne.symm ba) (forward w hba hda hab hbc) haa)
    (fun hbc =>
      have hdb := forward w haa hba hab hbc
      have hcb := forward w hdb hab hbb hbc
      clash cb (forward w hbc hbc hcb hbb) hbc)
    (fun hbc =>
      have hdb := forward w hbc hcc hcc hcd
      clash ca (forward w hbc hcc hcd hdb) hdc)
    (fun hbc => nonDiagonal94 w lim a b c d ba ca cb da db dc hab hbb hbc hcd hdd)

private theorem nonDiagonal92 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hba : op b a = d) (hbb : op b b = c)
    (hcc : op c c = d) (hdd : op d d = a) : False :=
  have hdc := forward w haa hba haa hab
  lim a b c d (op c d) ba ca cb da db dc
    (fun hcd => clash cb (forward w hcc hdc hcc hcd) haa)
    (fun hcd => nonDiagonal93 w lim a b c d ba ca cb da db dc haa hab hba hbb hcc hcd hdc hdd)
    (fun hcd => clash cb (forward w hcc hdc hcd hdc) haa)
    (fun hcd => clash cb (forward w hcc hdc hcd hdd) haa)

private theorem nonDiagonal91 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hbb : op b b = c) (hcc : op c c = d)
    (hdd : op d d = a) : False :=
  lim a b c d (op b a) ba ca cb da db dc
    (fun hba =>
      have hbc := forward w hba haa haa hab
      clash (Ne.symm ba) (forward w haa hba hab hbc) haa)
    (fun hba =>
      have hbc := forward w haa hba haa hab
      clash (Ne.symm ba) (forward w haa hba hab hbc) hba)
    (fun hba => clash (Ne.symm da) (forward w haa hba haa hab) hcc)
    (fun hba => nonDiagonal92 w lim a b c d ba ca cb da db dc haa hab hba hbb hcc hdd)

private theorem nonDiagonal98 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hac : op a c = b) (hba : op b a = c) (hbb : op b b = c)
    (hcc : op c c = d) : False :=
  lim a b c d (op c b) ba ca cb da db dc
    (fun hcb =>
      have hca := forward w haa hba hac hcb
      clash (Ne.symm ba) (forward w hba hca hac hcb) haa)
    (fun hcb => clash (Ne.symm ba) (forward w haa hba hac hcb) hcb)
    (fun hcb => clash (Ne.symm da) (forward w haa hba hac hcb) hcc)
    (fun hcb =>
      have hdb := forward w hbb hcb hba hac
      clash (Ne.symm cb) (forward w hcb hdb hba hac) hbb)

private theorem nonDiagonal97 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hba : op b a = c) (hbb : op b b = c) (hcc : op c c = d)
    (hcd : op c d = a) (hdc : op d c = b) : False :=
  lim a b c d (op a c) ba ca cb da db dc
    (fun hac => clash cb (forward w hac hac hcc hcd) haa)
    (fun hac => nonDiagonal98 w lim a b c d ba ca cb da db dc haa hac hba hbb hcc)
    (fun hac =>
      have hda := forward w hac hcc hcc hcd
      clash cb (forward w hac hcc hcd hda) hdc)
    (fun hac =>
      have hca := forward w haa hba hac hcd
      clash (Ne.symm ba) (forward w hba hca hac hcd) haa)

private theorem nonDiagonal96 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hba : op b a = c) (hbb : op b b = c)
    (hcc : op c c = d) : False :=
  have hcd := forward w haa hba haa hab
  lim a b c d (op d c) ba ca cb da db dc
    (fun hdc => clash cb (forward w hcc hdc hcc hcd) haa)
    (fun hdc => nonDiagonal97 w lim a b c d ba ca cb da db dc haa hba hbb hcc hcd hdc)
    (fun hdc =>
      have hda := forward w hdc hcc hcc hcd
      clash (Ne.symm dc) (forward w hcc hdc hcd hda) hcc)
    (fun hdc =>
      have hda := forward w hcc hdc hcc hcd
      clash (Ne.symm dc) (forward w hcc hdc hcd hda) hdc)

private theorem nonDiagonal100 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hba : op b a = d) (hbd : op b d = c)
    (hcc : op c c = d) (hdd : op d d = a) : False :=
  have hdc := forward w haa hba hab hbd
  lim a b c d (op c d) ba ca cb da db dc
    (fun hcd => clash cb (forward w hcc hdc hcc hcd) haa)
    (fun hcd => clash (Ne.symm dc) (forward w hcc hdc hcc hcd) hab)
    (fun hcd => clash cb (forward w hcc hdc hcd hdc) haa)
    (fun hcd => clash cb (forward w hcc hdc hcd hdd) haa)

private theorem nonDiagonal101 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hba : op b a = d) (hbd : op b d = d)
    (hdd : op d d = a) : False :=
  lim a b c d (op d a) ba ca cb da db dc
    (fun hda =>
      have had := forward w hba hda haa hab
      clash (Ne.symm ba) (forward w hba hda had hda) haa)
    (fun hda => clash (Ne.symm da) (forward w hba hda haa hab) hbd)
    (fun hda =>
      have hcd := forward w hba hda haa hab
      have hac := forward w hbd hdd hdd hda
      clash (Ne.symm ca) (forward w haa hba hac hcd) hda)
    (fun hda =>
      have had := forward w hbd hdd hdd hda
      clash da (forward w hdd had hda had) hdd)

private theorem nonDiagonal99 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hba : op b a = d) (hcc : op c c = d)
    (hdd : op d d = a) : False :=
  lim a b c d (op b d) ba ca cb da db dc
    (fun hbd =>
      have hda := forward w haa hba hab hbd
      clash (Ne.symm ba) (forward w hba hda hab hbd) haa)
    (fun hbd =>
      have hdb := forward w haa hba hab hbd
      have hda := forward w hdb hab hbd hdb
      clash db (forward w hbd hbd hda hab) hbd)
    (fun hbd => nonDiagonal100 w lim a b c d ba ca cb da db dc haa hab hba hbd hcc hdd)
    (fun hbd => nonDiagonal101 w lim a b c d ba ca cb da db dc haa hab hba hbd hdd)

private theorem nonDiagonal95 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hbb : op b b = c) (hcc : op c c = d)
    (hdd : op d d = a) : False :=
  lim a b c d (op b a) ba ca cb da db dc
    (fun hba =>
      have hbd := forward w hba haa haa hab
      clash (Ne.symm ba) (forward w haa hba hab hbd) haa)
    (fun hba =>
      have hbd := forward w haa hba haa hab
      clash (Ne.symm ba) (forward w haa hba hab hbd) hba)
    (fun hba => nonDiagonal96 w lim a b c d ba ca cb da db dc haa hab hba hbb hcc)
    (fun hba => nonDiagonal99 w lim a b c d ba ca cb da db dc haa hab hba hcc hdd)

private theorem nonDiagonal88 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hbb : op b b = c) (hcc : op c c = d) (hdd : op d d = a) : False :=
  lim a b c d (op a b) ba ca cb da db dc
    (fun hab => nonDiagonal89 w lim a b c d ba ca cb da db dc haa hab hcc)
    (fun hab => nonDiagonal90 w lim a b c d ba ca cb da db dc hab hbb hcc)
    (fun hab => nonDiagonal91 w lim a b c d ba ca cb da db dc haa hab hbb hcc hdd)
    (fun hab => nonDiagonal95 w lim a b c d ba ca cb da db dc haa hab hbb hcc hdd)

private theorem nonDiagonal103 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = a) (hcc : op c c = d) (hdd : op d d = b) : False :=
  lim a b c d (op b a) ba ca cb da db dc
    (fun hba => clash (Ne.symm ba) (forward w haa hba haa hab) haa)
    (fun hba => clash (Ne.symm ba) (forward w haa hba haa hab) hba)
    (fun hba => clash (Ne.symm da) (forward w haa hba hab hba) hcc)
    (fun hba => clash (Ne.symm ba) (forward w haa hba hab hba) hdd)

private theorem nonDiagonal104 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hab : op a b = b) (hbb : op b b = c) (hcc : op c c = d) : False :=
  lim a b c d (op b c) ba ca cb da db dc
    (fun hbc =>
      have hca := forward w hab hbb hbb hbc
      have hcb := forward w hab hbb hbc hca
      clash (Ne.symm cb) (forward w hbb hcb hbc hca) hbb)
    (fun hbc =>
      have hcb := forward w hab hbb hbb hbc
      clash (Ne.symm cb) (forward w hbb hcb hbb hbc) hbb)
    (fun hbc => clash (Ne.symm db) (forward w hab hbb hbb hbc) hcc)
    (fun hbc =>
      have hcd := forward w hab hbb hbb hbc
      have hcb := forward w hab hbb hbc hcd
      clash (Ne.symm cb) (forward w hbb hcb hbc hcd) hbb)

private theorem nonDiagonal107 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hba : op b a = d) (hbb : op b b = c)
    (hcc : op c c = d) (hcd : op c d = b) (hdc : op d c = a) (hdd : op d d = b) : False :=
  lim a b c d (op b c) ba ca cb da db dc
    (fun hbc =>
      have hda := forward w haa hba hab hbc
      clash (Ne.symm ba) (forward w hba hda hab hbc) haa)
    (fun hbc =>
      have hdb := forward w haa hba hab hbc
      have hcb := forward w hdb hab hbb hbc
      clash cb (forward w hbc hbc hcb hbb) hbc)
    (fun hbc =>
      have hdb := forward w hbc hcc hcc hcd
      clash ca (forward w hbc hcc hcd hdb) hdc)
    (fun hbc => clash (Ne.symm ba) (forward w haa hba hab hbc) hdd)

private theorem nonDiagonal106 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hba : op b a = d) (hbb : op b b = c)
    (hcc : op c c = d) (hdd : op d d = b) : False :=
  have hdc := forward w haa hba haa hab
  lim a b c d (op c d) ba ca cb da db dc
    (fun hcd => clash cb (forward w hcc hdc hcc hcd) haa)
    (fun hcd => nonDiagonal107 w lim a b c d ba ca cb da db dc haa hab hba hbb hcc hcd hdc hdd)
    (fun hcd => clash cb (forward w hcc hdc hcd hdc) haa)
    (fun hcd =>
      have had := forward w hcc hdc hcc hcd
      have hda := forward w haa hba had hdc
      clash (Ne.symm ba) (forward w hba hda had hdc) haa)

private theorem nonDiagonal105 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hbb : op b b = c) (hcc : op c c = d)
    (hdd : op d d = b) : False :=
  lim a b c d (op b a) ba ca cb da db dc
    (fun hba =>
      have hbc := forward w hba haa haa hab
      clash (Ne.symm ba) (forward w haa hba hab hbc) haa)
    (fun hba =>
      have hbc := forward w haa hba haa hab
      clash (Ne.symm ba) (forward w haa hba hab hbc) hba)
    (fun hba => clash (Ne.symm da) (forward w haa hba haa hab) hcc)
    (fun hba => nonDiagonal106 w lim a b c d ba ca cb da db dc haa hab hba hbb hcc hdd)

private theorem nonDiagonal111 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hac : op a c = b) (hba : op b a = c) (hbb : op b b = c)
    (hcc : op c c = d) : False :=
  lim a b c d (op c b) ba ca cb da db dc
    (fun hcb =>
      have hca := forward w haa hba hac hcb
      clash (Ne.symm ba) (forward w hba hca hac hcb) haa)
    (fun hcb => clash (Ne.symm ba) (forward w haa hba hac hcb) hcb)
    (fun hcb => clash (Ne.symm da) (forward w haa hba hac hcb) hcc)
    (fun hcb =>
      have hdb := forward w hbb hcb hba hac
      clash (Ne.symm cb) (forward w hcb hdb hba hac) hbb)

private theorem nonDiagonal110 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hba : op b a = c) (hbb : op b b = c) (hcc : op c c = d)
    (hcd : op c d = a) (hdc : op d c = b) : False :=
  lim a b c d (op a c) ba ca cb da db dc
    (fun hac => clash cb (forward w hac hac hcc hcd) haa)
    (fun hac => nonDiagonal111 w lim a b c d ba ca cb da db dc haa hac hba hbb hcc)
    (fun hac =>
      have hda := forward w hac hcc hcc hcd
      clash cb (forward w hac hcc hcd hda) hdc)
    (fun hac =>
      have hca := forward w haa hba hac hcd
      clash (Ne.symm ba) (forward w hba hca hac hcd) haa)

private theorem nonDiagonal109 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hba : op b a = c) (hbb : op b b = c)
    (hcc : op c c = d) : False :=
  have hcd := forward w haa hba haa hab
  lim a b c d (op d c) ba ca cb da db dc
    (fun hdc => clash cb (forward w hcc hdc hcc hcd) haa)
    (fun hdc => nonDiagonal110 w lim a b c d ba ca cb da db dc haa hba hbb hcc hcd hdc)
    (fun hdc =>
      have hda := forward w hdc hcc hcc hcd
      clash (Ne.symm dc) (forward w hcc hdc hcd hda) hcc)
    (fun hdc =>
      have hda := forward w hcc hdc hcc hcd
      clash (Ne.symm dc) (forward w hcc hdc hcd hda) hdc)

private theorem nonDiagonal108 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hbb : op b b = c) (hcc : op c c = d)
    (hdd : op d d = b) : False :=
  lim a b c d (op b a) ba ca cb da db dc
    (fun hba =>
      have hbd := forward w hba haa haa hab
      clash (Ne.symm ba) (forward w haa hba hab hbd) haa)
    (fun hba =>
      have hbd := forward w haa hba haa hab
      clash (Ne.symm ba) (forward w haa hba hab hbd) hba)
    (fun hba => nonDiagonal109 w lim a b c d ba ca cb da db dc haa hab hba hbb hcc)
    (fun hba => clash (Ne.symm ba) (forward w haa hba haa hab) hdd)

private theorem nonDiagonal102 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hbb : op b b = c) (hcc : op c c = d) (hdd : op d d = b) : False :=
  lim a b c d (op a b) ba ca cb da db dc
    (fun hab => nonDiagonal103 w lim a b c d ba ca cb da db dc haa hab hcc hdd)
    (fun hab => nonDiagonal104 w lim a b c d ba ca cb da db dc hab hbb hcc)
    (fun hab => nonDiagonal105 w lim a b c d ba ca cb da db dc haa hab hbb hcc hdd)
    (fun hab => nonDiagonal108 w lim a b c d ba ca cb da db dc haa hab hbb hcc hdd)

private theorem nonDiagonal113 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = a) (hcc : op c c = d) (hdd : op d d = c) : False :=
  lim a b c d (op b a) ba ca cb da db dc
    (fun hba => clash (Ne.symm ba) (forward w haa hba haa hab) haa)
    (fun hba => clash (Ne.symm ba) (forward w haa hba haa hab) hba)
    (fun hba => clash (Ne.symm da) (forward w haa hba hab hba) hcc)
    (fun hba => clash (Ne.symm ca) (forward w haa hba hab hba) hdd)

private theorem nonDiagonal114 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hab : op a b = b) (hbb : op b b = c) (hcc : op c c = d) : False :=
  lim a b c d (op b c) ba ca cb da db dc
    (fun hbc =>
      have hca := forward w hab hbb hbb hbc
      have hcb := forward w hab hbb hbc hca
      clash (Ne.symm cb) (forward w hbb hcb hbc hca) hbb)
    (fun hbc =>
      have hcb := forward w hab hbb hbb hbc
      clash (Ne.symm cb) (forward w hbb hcb hbb hbc) hbb)
    (fun hbc => clash (Ne.symm db) (forward w hab hbb hbb hbc) hcc)
    (fun hbc =>
      have hcd := forward w hab hbb hbb hbc
      have hcb := forward w hab hbb hbc hcd
      clash (Ne.symm cb) (forward w hbb hcb hbc hcd) hbb)

private theorem nonDiagonal117 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hba : op b a = d) (hbb : op b b = c)
    (hcc : op c c = d) (hcd : op c d = b) (hdc : op d c = a) (hdd : op d d = c) : False :=
  lim a b c d (op b c) ba ca cb da db dc
    (fun hbc =>
      have hda := forward w haa hba hab hbc
      clash (Ne.symm ba) (forward w hba hda hab hbc) haa)
    (fun hbc =>
      have hdb := forward w haa hba hab hbc
      have hcb := forward w hdb hab hbb hbc
      clash cb (forward w hbc hbc hcb hbb) hbc)
    (fun hbc =>
      have hdb := forward w hbc hcc hcc hcd
      clash ca (forward w hbc hcc hcd hdb) hdc)
    (fun hbc => clash (Ne.symm ca) (forward w haa hba hab hbc) hdd)

private theorem nonDiagonal116 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hba : op b a = d) (hbb : op b b = c)
    (hcc : op c c = d) (hdd : op d d = c) : False :=
  have hdc := forward w haa hba haa hab
  lim a b c d (op c d) ba ca cb da db dc
    (fun hcd => clash cb (forward w hcc hdc hcc hcd) haa)
    (fun hcd => nonDiagonal117 w lim a b c d ba ca cb da db dc haa hab hba hbb hcc hcd hdc hdd)
    (fun hcd => clash cb (forward w hcc hdc hcd hdc) haa)
    (fun hcd =>
      have hac := forward w hcc hdc hcd hdd
      clash (Ne.symm dc) (forward w hdc hac hcc hcd) hcd)

private theorem nonDiagonal115 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hbb : op b b = c) (hcc : op c c = d)
    (hdd : op d d = c) : False :=
  lim a b c d (op b a) ba ca cb da db dc
    (fun hba =>
      have hbc := forward w hba haa haa hab
      clash (Ne.symm ba) (forward w haa hba hab hbc) haa)
    (fun hba =>
      have hbc := forward w haa hba haa hab
      clash (Ne.symm ba) (forward w haa hba hab hbc) hba)
    (fun hba => clash (Ne.symm da) (forward w haa hba haa hab) hcc)
    (fun hba => nonDiagonal116 w lim a b c d ba ca cb da db dc haa hab hba hbb hcc hdd)

private theorem nonDiagonal120 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hba : op b a = c) (hcc : op c c = d)
    (hcd : op c d = a) (hdc : op d c = b) (hdd : op d d = c) : False :=
  lim a b c d (op b d) ba ca cb da db dc
    (fun hbd =>
      have hca := forward w haa hba hab hbd
      clash (Ne.symm ba) (forward w hba hca hab hbd) haa)
    (fun hbd =>
      have hcb := forward w haa hba hab hbd
      have hbc := forward w hcc hdc hcb hba
      clash (Ne.symm dc) (forward w hdc hbc hcb hba) hcc)
    (fun hbd => clash (Ne.symm da) (forward w haa hba hab hbd) hcc)
    (fun hbd =>
      have hcb := forward w hbd hdd hdd hdc
      have had := forward w hdd hcd hdc hcb
      clash (Ne.symm da) (forward w haa hba had hdd) hcc)

private theorem nonDiagonal119 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hba : op b a = c) (hcc : op c c = d)
    (hdd : op d d = c) : False :=
  have hcd := forward w haa hba haa hab
  lim a b c d (op d c) ba ca cb da db dc
    (fun hdc => clash cb (forward w hcc hdc hcc hcd) haa)
    (fun hdc => nonDiagonal120 w lim a b c d ba ca cb da db dc haa hab hba hcc hcd hdc hdd)
    (fun hdc =>
      have hca := forward w hcc hdc hcc hcd
      have hac := forward w hdd hcd hdd hdc
      clash (Ne.symm ca) (forward w haa hba hac hcd) hca)
    (fun hdc =>
      have hda := forward w hcc hdc hcc hcd
      clash (Ne.symm dc) (forward w hcc hdc hcd hda) hdc)

private theorem nonDiagonal118 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hcc : op c c = d) (hdd : op d d = c) : False :=
  lim a b c d (op b a) ba ca cb da db dc
    (fun hba =>
      have hbd := forward w hba haa haa hab
      clash (Ne.symm ba) (forward w haa hba hab hbd) haa)
    (fun hba =>
      have hbd := forward w haa hba haa hab
      clash (Ne.symm ba) (forward w haa hba hab hbd) hba)
    (fun hba => nonDiagonal119 w lim a b c d ba ca cb da db dc haa hab hba hcc hdd)
    (fun hba => clash (Ne.symm ca) (forward w haa hba haa hab) hdd)

private theorem nonDiagonal112 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hbb : op b b = c) (hcc : op c c = d) (hdd : op d d = c) : False :=
  lim a b c d (op a b) ba ca cb da db dc
    (fun hab => nonDiagonal113 w lim a b c d ba ca cb da db dc haa hab hcc hdd)
    (fun hab => nonDiagonal114 w lim a b c d ba ca cb da db dc hab hbb hcc)
    (fun hab => nonDiagonal115 w lim a b c d ba ca cb da db dc haa hab hbb hcc hdd)
    (fun hab => nonDiagonal118 w lim a b c d ba ca cb da db dc haa hab hcc hdd)

private theorem nonDiagonal124 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hbb : op b b = c) (hbd : op b d = c) (hdc : op d c = b) : False :=
  lim a b c d (op c b) ba ca cb da db dc
    (fun hcb =>
      have hab := forward w hbb hcb hbd hdc
      clash (Ne.symm cb) (forward w hcb hab hbd hdc) hbb)
    (fun hcb => clash (Ne.symm cb) (forward w hbb hcb hbd hdc) hbb)
    (fun hcb => clash (Ne.symm cb) (forward w hbb hcb hbd hdc) hcb)
    (fun hcb =>
      have hdb := forward w hbb hcb hbd hdc
      clash (Ne.symm cb) (forward w hcb hdb hbd hdc) hbb)

private theorem nonDiagonal123 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (had : op a d = b) (hbb : op b b = c) (hbd : op b d = c) (hcc : op c c = d)
    (hdd : op d d = d) : False :=
  have hcd := forward w had hbd hdd hdd
  lim a b c d (op d c) ba ca cb da db dc
    (fun hdc => clash cb (forward w hcc hdc hcc hcd) had)
    (fun hdc => nonDiagonal124 w lim a b c d ba ca cb da db dc hbb hbd hdc)
    (fun hdc => clash (Ne.symm dc) (forward w hcc hdc hcc hcd) hcd)
    (fun hdc => clash (Ne.symm dc) (forward w hcc hdc hcc hcd) hdd)

private theorem nonDiagonal127 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = a) (hcc : op c c = d) (hdd : op d d = d) : False :=
  lim a b c d (op b a) ba ca cb da db dc
    (fun hba => clash (Ne.symm ba) (forward w haa hba haa hab) haa)
    (fun hba => clash (Ne.symm ba) (forward w haa hba haa hab) hba)
    (fun hba => clash (Ne.symm da) (forward w haa hba hab hba) hcc)
    (fun hba => clash (Ne.symm da) (forward w haa hba hab hba) hdd)

private theorem nonDiagonal128 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (had : op a d = b) (hcb : op c b = a)
    (hcc : op c c = d) : False :=
  lim a b c d (op b a) ba ca cb da db dc
    (fun hba => clash (Ne.symm cb) (forward w hab hcb hba haa) hab)
    (fun hba =>
      have hbc := forward w haa hba haa hab
      clash (Ne.symm ba) (forward w haa hba hab hbc) hba)
    (fun hba => clash (Ne.symm da) (forward w haa hba haa hab) hcc)
    (fun hba => clash (Ne.symm cb) (forward w hab hcb hba had) hab)

private theorem nonDiagonal126 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (had : op a d = b) (hbd : op b d = d) (hcb : op c b = a)
    (hcc : op c c = d) (hdd : op d d = d) : False :=
  lim a b c d (op a b) ba ca cb da db dc
    (fun hab => nonDiagonal127 w lim a b c d ba ca cb da db dc haa hab hcc hdd)
    (fun hab => clash (Ne.symm db) (forward w hcb hab hbd hdd) hbd)
    (fun hab => nonDiagonal128 w lim a b c d ba ca cb da db dc haa hab had hcb hcc)
    (fun hab => clash (Ne.symm db) (forward w hcb hab hbd hdd) hdd)

private theorem nonDiagonal129 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hbb : op b b = c) (hbd : op b d = d) (hcb : op c b = c) (hcc : op c c = d)
    (hdd : op d d = d) : False :=
  have hcd := forward w hbb hcb hbd hdd
  lim a b c d (op b c) ba ca cb da db dc
    (fun hbc =>
      have hca := forward w hbb hcb hbb hbc
      clash (Ne.symm cb) (forward w hbb hcb hbc hca) hcb)
    (fun hbc => clash (Ne.symm cb) (forward w hbb hcb hbb hbc) hcb)
    (fun hbc => clash (Ne.symm db) (forward w hbb hcb hbb hbc) hcc)
    (fun hbc => clash (Ne.symm cb) (forward w hbb hcb hbc hcd) hcb)

private theorem nonDiagonal125 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (had : op a d = b) (hbb : op b b = c) (hbd : op b d = d)
    (hcc : op c c = d) (hdd : op d d = d) : False :=
  lim a b c d (op c b) ba ca cb da db dc
    (fun hcb => nonDiagonal126 w lim a b c d ba ca cb da db dc haa had hbd hcb hcc hdd)
    (fun hcb => clash (Ne.symm db) (forward w hbb hcb hbd hdd) hbd)
    (fun hcb => nonDiagonal129 w lim a b c d ba ca cb da db dc hbb hbd hcb hcc hdd)
    (fun hcb => clash (Ne.symm db) (forward w hbb hcb hbd hdd) hdd)

private theorem nonDiagonal122 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (had : op a d = b) (hbb : op b b = c) (hcc : op c c = d)
    (hdd : op d d = d) : False :=
  lim a b c d (op b d) ba ca cb da db dc
    (fun hbd => clash db (forward w had hbd hdd hdd) had)
    (fun hbd => clash db (forward w had hbd hdd hdd) hbd)
    (fun hbd => nonDiagonal123 w lim a b c d ba ca cb da db dc had hbb hbd hcc hdd)
    (fun hbd => nonDiagonal125 w lim a b c d ba ca cb da db dc haa had hbb hbd hcc hdd)

private theorem nonDiagonal132 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hbb : op b b = c) (hcb : op c b = c) (hcc : op c c = d) (hcd : op c d = b) : False :=
  lim a b c d (op b c) ba ca cb da db dc
    (fun hbc =>
      have hca := forward w hbb hcb hbb hbc
      clash (Ne.symm cb) (forward w hbb hcb hbc hca) hcb)
    (fun hbc => clash (Ne.symm cb) (forward w hbb hcb hbb hbc) hcb)
    (fun hbc => clash (Ne.symm db) (forward w hbb hcb hbb hbc) hcc)
    (fun hbc => clash (Ne.symm cb) (forward w hbb hcb hbc hcd) hcb)

private theorem nonDiagonal131 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (had : op a d = c) (hbb : op b b = c) (hcc : op c c = d) (hcd : op c d = b)
    (hdd : op d d = d) : False :=
  have hbd := forward w had hcd hdd hdd
  lim a b c d (op c b) ba ca cb da db dc
    (fun hcb => clash (Ne.symm cb) (forward w hbb hcb hbd hdd) had)
    (fun hcb => clash (Ne.symm db) (forward w hbb hcb hbd hdd) hbd)
    (fun hcb => nonDiagonal132 w lim a b c d ba ca cb da db dc hbb hcb hcc hcd)
    (fun hcb => clash (Ne.symm db) (forward w hbb hcb hbd hdd) hdd)

private theorem nonDiagonal134 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (had : op a d = c) (hdc : op d c = a) : False :=
  lim a b c d (op b a) ba ca cb da db dc
    (fun hba => clash (Ne.symm ba) (forward w haa hba had hdc) haa)
    (fun hba => clash (Ne.symm ba) (forward w haa hba had hdc) hba)
    (fun hba =>
      have hca := forward w haa hba had hdc
      clash (Ne.symm ba) (forward w hba hca had hdc) haa)
    (fun hba =>
      have hda := forward w haa hba had hdc
      clash (Ne.symm ba) (forward w hba hda had hdc) haa)

private theorem nonDiagonal135 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (hbb : op b b = c) (hcc : op c c = d) (hcd : op c d = d) (hdc : op d c = b) : False :=
  have hbd := forward w hcc hdc hcc hcd
  lim a b c d (op c b) ba ca cb da db dc
    (fun hcb =>
      have hab := forward w hbb hcb hbd hdc
      clash (Ne.symm cb) (forward w hcb hab hbd hdc) hbb)
    (fun hcb => clash (Ne.symm cb) (forward w hbb hcb hbd hdc) hbb)
    (fun hcb => clash (Ne.symm cb) (forward w hbb hcb hbd hdc) hcb)
    (fun hcb =>
      have hdb := forward w hbb hcb hbd hdc
      clash (Ne.symm cb) (forward w hcb hdb hbd hdc) hbb)

private theorem nonDiagonal133 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (had : op a d = c) (hbb : op b b = c) (hcc : op c c = d)
    (hcd : op c d = d) (hdd : op d d = d) : False :=
  lim a b c d (op d c) ba ca cb da db dc
    (fun hdc => nonDiagonal134 w lim a b c d ba ca cb da db dc haa had hdc)
    (fun hdc => nonDiagonal135 w lim a b c d ba ca cb da db dc hbb hcc hcd hdc)
    (fun hdc => clash (Ne.symm dc) (forward w hcc hdc hcc hcd) hcd)
    (fun hdc => clash (Ne.symm dc) (forward w hcc hdc hcc hcd) hdd)

private theorem nonDiagonal130 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (had : op a d = c) (hbb : op b b = c) (hcc : op c c = d)
    (hdd : op d d = d) : False :=
  lim a b c d (op c d) ba ca cb da db dc
    (fun hcd => clash dc (forward w had hcd hdd hdd) had)
    (fun hcd => nonDiagonal131 w lim a b c d ba ca cb da db dc had hbb hcc hcd hdd)
    (fun hcd => clash dc (forward w had hcd hdd hdd) hcd)
    (fun hcd => nonDiagonal133 w lim a b c d ba ca cb da db dc haa had hbb hcc hcd hdd)

private theorem nonDiagonal137 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (had : op a d = d) (hba : op b a = b) (hbb : op b b = c)
    (hdd : op d d = d) : False :=
  have hbd := forward w haa hba had hdd
  lim a b c d (op a b) ba ca cb da db dc
    (fun hab => clash (Ne.symm ba) (forward w haa hba haa hab) hba)
    (fun hab => clash (Ne.symm ca) (forward w haa hba haa hab) hbb)
    (fun hab =>
      have hbc := forward w haa hba haa hab
      clash (Ne.symm ba) (forward w haa hba hab hbc) hba)
    (fun hab => clash (Ne.symm ba) (forward w haa hba hab hbd) hba)

private theorem nonDiagonal142 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hac : op a c = b) (had : op a d = d)
    (hba : op b a = c) (hbb : op b b = c) (hcc : op c c = d) : False :=
  lim a b c d (op c b) ba ca cb da db dc
    (fun hcb =>
      have hca := forward w haa hba hac hcb
      clash (Ne.symm da) (forward w hba hca haa hab) had)
    (fun hcb => clash (Ne.symm ba) (forward w haa hba hac hcb) hcb)
    (fun hcb => clash (Ne.symm da) (forward w haa hba hac hcb) hcc)
    (fun hcb =>
      have hdb := forward w hbb hcb hba hac
      clash (Ne.symm cb) (forward w hcb hdb hba hac) hbb)

private theorem nonDiagonal141 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (had : op a d = d) (hba : op b a = c)
    (hbb : op b b = c) (hcc : op c c = d) (hcd : op c d = a) (hda : op d a = b) : False :=
  lim a b c d (op a c) ba ca cb da db dc
    (fun hac => clash cb (forward w hac hac hcc hcd) haa)
    (fun hac => nonDiagonal142 w lim a b c d ba ca cb da db dc haa hab hac had hba hbb hcc)
    (fun hac => clash cb (forward w hac hcc hcc hcd) hda)
    (fun hac =>
      have hca := forward w haa hba hac hcd
      clash (Ne.symm da) (forward w hba hca haa hab) had)

private theorem nonDiagonal140 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (had : op a d = d) (hba : op b a = c)
    (hbb : op b b = c) (hcc : op c c = d) (hcd : op c d = a) (hdc : op d c = b)
    (hdd : op d d = d) : False :=
  lim a b c d (op d a) ba ca cb da db dc
    (fun hda =>
      have hbd := forward w hda haa haa hab
      clash (Ne.symm ca) (forward w hda haa hab hbd) hba)
    (fun hda => nonDiagonal141 w lim a b c d ba ca cb da db dc haa hab had hba hbb hcc hcd hda)
    (fun hda =>
      have hbc := forward w hcc hdc hcd hda
      clash (Ne.symm dc) (forward w hdc hbc hcd hda) hcc)
    (fun hda => clash (Ne.symm da) (forward w hda hda haa hab) hdd)

private theorem nonDiagonal139 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (had : op a d = d) (hba : op b a = c)
    (hbb : op b b = c) (hcc : op c c = d) (hcd : op c d = a) (hdd : op d d = d) : False :=
  lim a b c d (op d c) ba ca cb da db dc
    (fun hdc => clash cb (forward w hcc hdc hcc hcd) haa)
    (fun hdc => nonDiagonal140 w lim a b c d ba ca cb da db dc haa hab had hba hbb hcc hcd hdc hdd)
    (fun hdc =>
      have hda := forward w hdc hcc hcc hcd
      clash (Ne.symm dc) (forward w hcc hdc hcd hda) hcc)
    (fun hdc =>
      have hda := forward w hcc hdc hcc hcd
      clash (Ne.symm dc) (forward w hcc hdc hcd hda) hdc)

private theorem nonDiagonal138 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (had : op a d = d) (hba : op b a = c) (hbb : op b b = c)
    (hcc : op c c = d) (hdd : op d d = d) : False :=
  have hcd := forward w haa hba had hdd
  lim a b c d (op a b) ba ca cb da db dc
    (fun hab => clash (Ne.symm da) (forward w haa hba hab hba) hcc)
    (fun hab => clash (Ne.symm da) (forward w haa hba hab hbb) hcc)
    (fun hab => clash (Ne.symm da) (forward w haa hba haa hab) hcc)
    (fun hab => nonDiagonal139 w lim a b c d ba ca cb da db dc haa hab had hba hbb hcc hcd hdd)

private theorem nonDiagonal136 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (had : op a d = d) (hbb : op b b = c) (hcc : op c c = d)
    (hdd : op d d = d) : False :=
  lim a b c d (op b a) ba ca cb da db dc
    (fun hba => clash (Ne.symm da) (forward w haa hba had hdd) had)
    (fun hba => nonDiagonal137 w lim a b c d ba ca cb da db dc haa had hba hbb hdd)
    (fun hba => nonDiagonal138 w lim a b c d ba ca cb da db dc haa had hba hbb hcc hdd)
    (fun hba => clash (Ne.symm da) (forward w haa hba had hdd) hdd)

private theorem nonDiagonal121 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hbb : op b b = c) (hcc : op c c = d) (hdd : op d d = d) : False :=
  lim a b c d (op a d) ba ca cb da db dc
    (fun had => clash da (forward w had had hdd hdd) had)
    (fun had => nonDiagonal122 w lim a b c d ba ca cb da db dc haa had hbb hcc hdd)
    (fun had => nonDiagonal130 w lim a b c d ba ca cb da db dc haa had hbb hcc hdd)
    (fun had => nonDiagonal136 w lim a b c d ba ca cb da db dc haa had hbb hcc hdd)

private theorem nonDiagonal87 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hbb : op b b = c) (hcc : op c c = d) : False :=
  lim a b c d (op d d) ba ca cb da db dc
    (fun hdd => nonDiagonal88 w lim a b c d ba ca cb da db dc haa hbb hcc hdd)
    (fun hdd => nonDiagonal102 w lim a b c d ba ca cb da db dc haa hbb hcc hdd)
    (fun hdd => nonDiagonal112 w lim a b c d ba ca cb da db dc haa hbb hcc hdd)
    (fun hdd => nonDiagonal121 w lim a b c d ba ca cb da db dc haa hbb hcc hdd)

private theorem nonDiagonal20 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hbb : op b b = c) : False :=
  split3 a b c (op c c)
    (fun hcc => nonDiagonal21 w lim a b c ba ca cb haa hbb hcc)
    (fun hcc => nonDiagonal41 w lim a b c ba ca cb haa hbb hcc)
    (fun hcc => nonDiagonal60 w lim a b c ba ca cb haa hbb hcc)
    (fun d da db dc hcc => nonDiagonal87 w lim a b c d ba ca cb da db dc haa hbb hcc)

private theorem nonDiagonal1 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b : M)
    (ba : b ≠ a)
    (haa : op a a = b) : False :=
  split2 a b (op b b)
    (fun hbb => nonDiagonal2 w lim a b ba haa hbb)
    (fun hbb => nonDiagonal8 w lim a b ba haa hbb)
    (fun c ca cb hbb => nonDiagonal20 w lim a b c ba ca cb haa hbb)

private theorem diagonal2 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t)
    (a b c : M)
    (cb : c ≠ b)
    (hab : op a b = c) : False :=
  split3 a b c (op c b)
    (fun hcb => clash (Ne.symm cb) (forward w hab hcb (diag b) (diag b)) hab)
    (fun hcb => clash cb (forward w (diag c) (diag c) hcb (diag b)) hcb)
    (fun hcb => clash (Ne.symm cb) (forward w hab hcb (diag b) (diag b)) hcb)
    (fun d _ db _ hcb =>
      have hdb := forward w hab hcb (diag b) (diag b)
      clash db (forward w (diag d) (diag d) hdb (diag b)) hdb)

private theorem diagonal1 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t)
    (a b : M)
    (ba : b ≠ a) : False :=
  split2 a b (op a b)
    (fun hab => clash ba (forward w hab hab (diag b) (diag b)) hab)
    (fun hab => clash (Ne.symm ba) (forward w (diag a) (diag a) hab (diag b)) hab)
    (fun c _ cb hab => diagonal2 w diag a b c cb hab)

theorem trivial_of_small {M : Type} [DecidableEq M] {op : M → M → M}
    (lim : AtMostFour M) (w : Holds op) : ∀ a b : M, a = b :=
  have diag : ∀ a, op a a = a :=
    fun a => Decidable.byContradiction (fun ha => nonDiagonal1 w lim a (op a a) ha rfl)
  fun a b => Decidable.byContradiction (fun e =>
    diagonal1 w diag a b (Ne.symm e))

theorem no_model {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 4) :
    ¬ ∃ op : Fin n → Fin n → Fin n, Holds op :=
  fun ⟨G, h⟩ =>
    have e := trivial_of_small (op := G) (finAtMostFour hi) h
      ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) lo⟩ ⟨1, lo⟩
    (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val e)

theorem no_model_2 : ¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G (G y x) x) (G z (G x z)) :=
  no_model (by decide) (by decide)

theorem no_model_3 : ¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G (G y x) x) (G z (G x z)) :=
  no_model (by decide) (by decide)

theorem no_model_4 : ¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G (G y x) x) (G z (G x z)) :=
  no_model (by decide) (by decide)

theorem no_model_up_to_4 :
    (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G (G y x) x) (G z (G x z))) ∧
    (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G (G y x) x) (G z (G x z))) ∧
    (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G (G y x) x) (G z (G x z))) :=
  ⟨no_model_2, no_model_3, no_model_4⟩

end Law23337

namespace Law23357

def Holds {M : Type} (op : M → M → M) : Prop :=
  ∀ x y z, x = op (op (op y x) y) (op x (op y z))

private theorem forward {M : Type} {op : M → M → M} (w : Holds op)
    {x y z t1 t2 t3 t4 : M}
    (h1 : op y x = t1)
    (h2 : op t1 y = t2)
    (h3 : op y z = t3)
    (h4 : op x t3 = t4)
    : op t2 t4 = x := by
  have e := (w x y z).symm
  rw [h1, h2, h3, h4] at e
  exact e

private theorem nonDiagonal3 {M : Type} {op : M → M → M} (w : Holds op)
    (a b : M)
    (ba : b ≠ a)
    (haa : op a a = b) (hab : op a b = b) (hbb : op b b = a) : False :=
  split2 a b (op b a)
    (fun hba => clash (Ne.symm ba) (forward w haa hba haa hab) hab)
    (fun hba => clash (Ne.symm ba) (forward w hba hbb hba hab) hab)
    (fun _ _ _ hba =>
      have hcb := forward w haa hba haa hab
      clash (Ne.symm ba) (forward w hba hcb hbb haa) hab)

private theorem nonDiagonal6 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hba : op b a = d) (hbb : op b b = a)
    (hca : op c a = a) (hcd : op c d = b) : False :=
  lim a b c d (op a c) ba ca cb da db dc
    (fun hac =>
      have hdb := forward w haa hba hac haa
      clash (Ne.symm ca) (forward w hba hdb hbb haa) hab)
    (fun hac =>
      have hdb := forward w haa hba hab hac
      clash (Ne.symm ca) (forward w hba hdb hbb haa) hab)
    (fun hac =>
      have hcb := forward w hca hac hca haa
      clash ba (forward w hcb hac hcd hbb) hca)
    (fun hac =>
      have hdb := forward w hca hac hca haa
      clash (Ne.symm ca) (forward w hba hdb hbb haa) hab)

private theorem nonDiagonal5 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hba : op b a = d) (hbb : op b b = a) : False :=
  have hdc := forward w haa hba haa hab
  have hcd := forward w hbb hab hbb hba
  lim a b c d (op c a) ba ca cb da db dc
    (fun hca => nonDiagonal6 w lim a b c d ba ca cb da db dc haa hab hba hbb hca hcd)
    (fun hca => clash (Ne.symm db) (forward w hab hca haa hbb) hba)
    (fun hca => clash (Ne.symm cb) (forward w hab hca haa hbb) hca)
    (fun hca =>
      have hac := forward w hca hdc hcd hab
      have hda := forward w hab hca haa hbb
      clash (Ne.symm ba) (forward w haa hba hab hac) hda)

private theorem nonDiagonal4 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) (hbb : op b b = a) : False :=
  split3 a b c (op b a)
    (fun hba =>
      have hac := forward w haa hba haa hab
      clash (Ne.symm ba) (forward w haa hba hab hac) haa)
    (fun hba => clash (Ne.symm ca) (forward w hba hbb hbb haa) hab)
    (fun hba =>
      have hcc := forward w haa hba haa hab
      clash ba (forward w hbb hab hbb hba) hcc)
    (fun d da db dc hba => nonDiagonal5 w lim a b c d ba ca cb da db dc haa hab hba hbb)

private theorem nonDiagonal2 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b : M)
    (ba : b ≠ a)
    (haa : op a a = b) (hbb : op b b = a) : False :=
  split2 a b (op a b)
    (fun hab =>
      have hba := forward w hab haa haa hbb
      clash ba (forward w hab haa hab hba) hbb)
    (fun hab => nonDiagonal3 w a b ba haa hab hbb)
    (fun c ca cb hab => nonDiagonal4 w lim a b c ba ca cb haa hab hbb)

private theorem nonDiagonal8 {M : Type} {op : M → M → M} (w : Holds op)
    (a b : M)
    (ba : b ≠ a)
    (haa : op a a = b) (hba : op b a = b) (hbb : op b b = b) : False :=
  split2 a b (op a b)
    (fun hab => clash (Ne.symm ba) (forward w haa hba haa hab) hba)
    (fun hab => clash (Ne.symm ba) (forward w haa hba haa hab) hbb)
    (fun _ _ _ hab =>
      have hbc := forward w haa hba haa hab
      clash (Ne.symm ba) (forward w hba hbb hbc haa) hbb)

private theorem nonDiagonal10 {M : Type} {op : M → M → M} (w : Holds op)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a)
    (haa : op a a = b) (hab : op a b = c) (hba : op b a = c) (hbb : op b b = b) : False :=
  have hcc := forward w haa hba haa hab
  split3 a b c (op c b)
    (fun hcb =>
      have hac := forward w hba hcb hbb hab
      clash ba (forward w hcb hac hcb hba) hac)
    (fun hcb =>
      have hbc := forward w hba hcb hbb hab
      clash (Ne.symm ba) (forward w hba hcb hbc haa) hbb)
    (fun hcb =>
      have hac := forward w hcb hcc hcc hba
      clash ca (forward w hac hba haa hcb) hcc)
    (fun _ _ db _ hcb =>
      have hdc := forward w hba hcb hbb hab
      have hac := forward w hcb hdc hcc hba
      have hcd := forward w hac hba haa hcb
      have hca := forward w hac hba hab hcc
      clash db (forward w hcd hcc hca hdc) haa)

private theorem nonDiagonal13 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hba : op b a = c) (hbb : op b b = b)
    (hbc : op b c = b) (hcb : op c b = a) : False :=
  have had := forward w hba hcb hbb hab
  lim a b c d (op d d) ba ca cb da db dc
    (fun hdd => clash dc (forward w had haa hab hdd) hba)
    (fun hdd => clash db (forward w had haa hab hdd) hbb)
    (fun hdd => clash db (forward w had haa hab hdd) hbc)
    (fun hdd =>
      have hbd := forward w had haa hab hdd
      clash (Ne.symm ba) (forward w hba hcb hbd had) haa)

private theorem nonDiagonal14 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hba : op b a = c) (hbb : op b b = b)
    (hbc : op b c = b) (hcb : op c b = d) (hcd : op c d = a) : False :=
  have hdd := forward w hba hcb hbb hab
  have hbd := forward w hbc hbb hbb hcb
  lim a b c d (op d b) ba ca cb da db dc
    (fun hdb =>
      have hda := forward w hbd hcb hbb hdb
      clash (Ne.symm da) (forward w hda hdd hdb haa) hab)
    (fun hdb => clash (Ne.symm db) (forward w hdb hbd hdb hbb) hcb)
    (fun hdb => clash (Ne.symm db) (forward w hdb hcd hdb hbc) hab)
    (fun hdb =>
      have hac := forward w hdb hdd hdb hbd
      clash ca (forward w hac hba haa hcb) hcd)

private theorem nonDiagonal12 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hba : op b a = c) (hbb : op b b = b)
    (hbc : op b c = b) (hcd : op c d = a) : False :=
  lim a b c d (op c b) ba ca cb da db dc
    (fun hcb => nonDiagonal13 w lim a b c d ba ca cb da db dc haa hab hba hbb hbc hcb)
    (fun hcb =>
      have hbd := forward w hba hcb hbb hab
      clash (Ne.symm ba) (forward w hba hcb hbd haa) hbb)
    (fun hcb => clash cb (forward w hbc hbb hbb hcb) hbc)
    (fun hcb => nonDiagonal14 w lim a b c d ba ca cb da db dc haa hab hba hbb hbc hcb hcd)

private theorem nonDiagonal15 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hba : op b a = c) (hbb : op b b = b)
    (hbc : op b c = d) (hcd : op c d = a) : False :=
  have hbd := forward w hbb hbb hba hbc
  lim a b c d (op d b) ba ca cb da db dc
    (fun hdb => clash cb (forward w hbc hdb hbc hcd) haa)
    (fun hdb => clash db (forward w hbd hbb hbb hdb) hbb)
    (fun hdb =>
      have had := forward w hdb hcd hdb hbc
      have hcb := forward w haa hba hab had
      clash (Ne.symm ba) (forward w hba hcb hbb hab) had)
    (fun hdb => clash db (forward w hbd hbb hbb hdb) hbd)

private theorem nonDiagonal11 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hba : op b a = c) (hbb : op b b = b) : False :=
  have hcd := forward w haa hba haa hab
  lim a b c d (op b c) ba ca cb da db dc
    (fun hbc => clash (Ne.symm cb) (forward w hbb hbb hba hbc) hba)
    (fun hbc => nonDiagonal12 w lim a b c d ba ca cb da db dc haa hab hba hbb hbc hcd)
    (fun hbc => clash (Ne.symm cb) (forward w hbb hbb hba hbc) hbc)
    (fun hbc => nonDiagonal15 w lim a b c d ba ca cb da db dc haa hab hba hbb hbc hcd)

private theorem nonDiagonal9 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hba : op b a = c) (hbb : op b b = b) : False :=
  split3 a b c (op a b)
    (fun hab =>
      have hcb := forward w haa hba hab haa
      clash (Ne.symm ba) (forward w hba hcb hbb hab) haa)
    (fun hab =>
      have hcb := forward w haa hba haa hab
      clash (Ne.symm ba) (forward w hba hcb hbb hab) hab)
    (fun hab => nonDiagonal10 w a b c ba ca haa hab hba hbb)
    (fun d da db dc hab => nonDiagonal11 w lim a b c d ba ca cb da db dc haa hab hba hbb)

private theorem nonDiagonal7 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b : M)
    (ba : b ≠ a)
    (haa : op a a = b) (hbb : op b b = b) : False :=
  split2 a b (op b a)
    (fun hba => clash ba (forward w hbb hbb hba hba) hba)
    (fun hba => nonDiagonal8 w a b ba haa hba hbb)
    (fun c ca cb hba => nonDiagonal9 w lim a b c ba ca cb haa hba hbb)

private theorem nonDiagonal17 {M : Type} {op : M → M → M} (w : Holds op)
    (a b c : M)
    (ba : b ≠ a)
    (haa : op a a = b) (hab : op a b = a) (hbb : op b b = c) : False :=
  have hbc := forward w hab haa haa hbb
  split3 a b c (op b a)
    (fun hba => clash (Ne.symm ba) (forward w haa hba haa hab) haa)
    (fun hba => clash (Ne.symm ba) (forward w haa hba haa hab) hba)
    (fun hba =>
      have hcb := forward w haa hba hab haa
      clash (Ne.symm ba) (forward w hba hcb hbc hab) haa)
    (fun _ _ _ _ hba =>
      have hdb := forward w haa hba hab haa
      clash (Ne.symm ba) (forward w hba hdb hbc hab) haa)

private theorem nonDiagonal19 {M : Type} {op : M → M → M} (w : Holds op)
    (a b c : M)
    (ba : b ≠ a)
    (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = b) (hba : op b a = c) (hbb : op b b = c) : False :=
  have hcb := forward w haa hba haa hab
  split3 a b c (op b c)
    (fun hbc => clash (Ne.symm ba) (forward w hba hcb hbc haa) hab)
    (fun hbc => clash (Ne.symm ba) (forward w hba hcb hbc hab) hab)
    (fun hbc =>
      have hac := forward w hbb hcb hba hbc
      clash (Ne.symm cb) (forward w hcb hac hcb hba) hbc)
    (fun _ _ _ _ hbc =>
      have had := forward w hbb hcb hba hbc
      clash (Ne.symm ba) (forward w hba hcb hbc had) hab)

private theorem nonDiagonal20 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = b) (hba : op b a = d) (hbb : op b b = c) : False :=
  have hdb := forward w haa hba haa hab
  have hdc := forward w hab hba haa hbb
  lim a b c d (op a c) ba ca cb da db dc
    (fun hac => clash (Ne.symm ba) (forward w hba hdb hbb hac) haa)
    (fun hac => clash (Ne.symm ba) (forward w hba hdb hbb hac) hab)
    (fun hac => clash (Ne.symm ba) (forward w haa hba hac hac) hdc)
    (fun hac =>
      have had := forward w hba hdb hbb hac
      clash ba (forward w hdb had hdb hba) had)

private theorem nonDiagonal18 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = b) (hbb : op b b = c) : False :=
  split3 a b c (op b a)
    (fun hba => clash (Ne.symm ba) (forward w haa hba haa hab) hab)
    (fun hba => clash (Ne.symm ca) (forward w haa hba haa hab) hbb)
    (fun hba => nonDiagonal19 w a b c ba cb haa hab hba hbb)
    (fun d da db dc hba => nonDiagonal20 w lim a b c d ba ca cb da db dc haa hab hba hbb)

private theorem nonDiagonal22 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hbb : op b b = c) (hca : op c a = d) : False :=
  have hdc := forward w hab hca haa hbb
  lim a b c d (op b a) ba ca cb da db dc
    (fun hba =>
      have hac := forward w haa hba haa hab
      clash (Ne.symm ba) (forward w haa hba hab hac) haa)
    (fun hba =>
      have hbc := forward w haa hba haa hab
      have hcb := forward w hba hbb hbc haa
      clash (Ne.symm ca) (forward w hca hdc hcb haa) hbb)
    (fun hba =>
      have hcc := forward w haa hba haa hab
      clash (Ne.symm ca) (forward w hca hdc hcc haa) hbb)
    (fun hba => clash (Ne.symm ba) (forward w haa hba haa hab) hdc)

private theorem nonDiagonal21 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hab : op a b = c) (hbb : op b b = c) : False :=
  split3 a b c (op c a)
    (fun hca =>
      have hac := forward w hab hca haa hbb
      clash (Ne.symm ca) (forward w hca hac hca haa) hbb)
    (fun hca =>
      have hbc := forward w hab hca haa hbb
      clash (Ne.symm cb) (forward w hab hca hab hbc) hbb)
    (fun hca =>
      have hcc := forward w hab hca haa hbb
      have hbc := forward w hca hcc hcc hab
      clash (Ne.symm cb) (forward w hab hca hab hbc) hca)
    (fun d da db dc hca => nonDiagonal22 w lim a b c d ba ca cb da db dc haa hab hbb hca)

private theorem nonDiagonal25 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hba : op b a = c) (hbb : op b b = c)
    (hcd : op c d = a) (hda : op d a = b) : False :=
  have hbc := forward w hab hda haa hbb
  lim a b c d (op c b) ba ca cb da db dc
    (fun hcb => clash (Ne.symm db) (forward w hbb hcb hba hbc) hab)
    (fun hcb =>
      have hbd := forward w hba hcb hbc hab
      clash (Ne.symm ca) (forward w hba hcb hbd haa) hbb)
    (fun hcb => clash (Ne.symm cb) (forward w hbb hcb hba hbc) hcb)
    (fun hcb => clash ca (forward w hbc hbb hbc hcb) hcd)

private theorem nonDiagonal26 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hba : op b a = c) (hbb : op b b = c)
    (hcd : op c d = a) (hda : op d a = c) : False :=
  have hcc := forward w hab hda haa hbb
  lim a b c d (op a c) ba ca cb da db dc
    (fun hac =>
      have hcb := forward w haa hba hac haa
      clash (Ne.symm ba) (forward w hba hcb hba hac) haa)
    (fun hac => clash (Ne.symm da) (forward w hda hcd hda hac) hab)
    (fun hac => clash (Ne.symm ba) (forward w haa hba hac hac) hcc)
    (fun hac =>
      have had := forward w hda hcd hda hac
      have hca := forward w hac hda hab hcd
      clash cb (forward w hac hda had hca) hcc)

private theorem nonDiagonal27 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hbb : op b b = c) (hcd : op c d = a)
    (hda : op d a = d) : False :=
  have hdc := forward w hab hda haa hbb
  lim a b c d (op d d) ba ca cb da db dc
    (fun hdd => clash (Ne.symm da) (forward w hda hdd hdd haa) hab)
    (fun hdd =>
      have hbd := forward w hda hdd hdc hab
      clash (Ne.symm db) (forward w hab hda hab hbd) hda)
    (fun hdd =>
      have hac := forward w hdd hcd hda hdd
      clash (Ne.symm dc) (forward w hac hda hab hcd) hda)
    (fun hdd => clash (Ne.symm da) (forward w hda hdd hdc hab) hdd)

private theorem nonDiagonal24 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hba : op b a = c) (hbb : op b b = c) : False :=
  have hcd := forward w haa hba haa hab
  lim a b c d (op d a) ba ca cb da db dc
    (fun hda =>
      have hac := forward w hab hda haa hbb
      clash dc (forward w hcd hac hcd hda) hba)
    (fun hda => nonDiagonal25 w lim a b c d ba ca cb da db dc haa hab hba hbb hcd hda)
    (fun hda => nonDiagonal26 w lim a b c d ba ca cb da db dc haa hab hba hbb hcd hda)
    (fun hda => nonDiagonal27 w lim a b c d ba ca cb da db dc haa hab hbb hcd hda)

private theorem nonDiagonal29 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (had : op a d = c) (hba : op b a = d)
    (hbb : op b b = c) (hdd : op d d = a) : False :=
  have hdc := forward w haa hba hab had
  lim a b c d (op d a) ba ca cb da db dc
    (fun hda =>
      have hcb := forward w hda had hda haa
      have hac := forward w hab hda haa hbb
      clash ca (forward w hac hba haa hcb) hda)
    (fun hda =>
      have hbc := forward w hab hda haa hbb
      clash (Ne.symm cb) (forward w hab hda had hbc) hbb)
    (fun hda =>
      have hcc := forward w hab hda haa hbb
      clash db (forward w hdd had hdc hda) hcc)
    (fun hda => clash (Ne.symm da) (forward w hda hdd hdc haa) hab)

private theorem nonDiagonal30 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (had : op a d = d) (hba : op b a = d)
    (hbb : op b b = c) (hdd : op d d = a) : False :=
  lim a b c d (op d a) ba ca cb da db dc
    (fun hda =>
      have hdb := forward w hda had hda haa
      clash ba (forward w hdb had hda hba) hdd)
    (fun hda =>
      have hdb := forward w hdd had hdd hda
      clash (Ne.symm db) (forward w hdb hdd hdd hba) had)
    (fun hda =>
      have hcc := forward w hab hda haa hbb
      have hdc := forward w hdd had hdd hda
      clash (Ne.symm dc) (forward w hdc hdd hda hcc) hab)
    (fun hda => clash (Ne.symm da) (forward w hda hdd hda had) had)

private theorem nonDiagonal28 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hba : op b a = d) (hbb : op b b = c) : False :=
  have hdd := forward w haa hba haa hab
  lim a b c d (op a d) ba ca cb da db dc
    (fun had =>
      have hdb := forward w haa hba had haa
      clash (Ne.symm ba) (forward w hba hdb hba had) haa)
    (fun had =>
      have hdb := forward w haa hba hab had
      clash (Ne.symm da) (forward w hba hdb hba had) hab)
    (fun had => nonDiagonal29 w lim a b c d ba ca cb da db dc haa hab had hba hbb hdd)
    (fun had => nonDiagonal30 w lim a b c d ba ca cb da db dc haa hab had hba hbb hdd)

private theorem nonDiagonal23 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = d) (hbb : op b b = c) : False :=
  lim a b c d (op b a) ba ca cb da db dc
    (fun hba =>
      have had := forward w haa hba haa hab
      clash (Ne.symm ba) (forward w haa hba hab had) haa)
    (fun hba =>
      have hbd := forward w haa hba haa hab
      have hcb := forward w hba hbb hbd haa
      clash (Ne.symm db) (forward w hbb hcb hbd hba) hab)
    (fun hba => nonDiagonal24 w lim a b c d ba ca cb da db dc haa hab hba hbb)
    (fun hba => nonDiagonal28 w lim a b c d ba ca cb da db dc haa hab hba hbb)

private theorem nonDiagonal16 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b c : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (haa : op a a = b) (hbb : op b b = c) : False :=
  split3 a b c (op a b)
    (fun hab => nonDiagonal17 w a b c ba haa hab hbb)
    (fun hab => nonDiagonal18 w lim a b c ba ca cb haa hab hbb)
    (fun hab => nonDiagonal21 w lim a b c ba ca cb haa hab hbb)
    (fun d da db dc hab => nonDiagonal23 w lim a b c d ba ca cb da db dc haa hab hbb)

private theorem nonDiagonal1 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFour M)
    (a b : M)
    (ba : b ≠ a)
    (haa : op a a = b) : False :=
  split2 a b (op b b)
    (fun hbb => nonDiagonal2 w lim a b ba haa hbb)
    (fun hbb => nonDiagonal7 w lim a b ba haa hbb)
    (fun c ca cb hbb => nonDiagonal16 w lim a b c ba ca cb haa hbb)

private theorem diagonal2 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t)
    (a b : M)
    (ba : b ≠ a)
    (hab : op a b = a) : False :=
  split2 a b (op b a)
    (fun hba => clash ba (forward w hab (diag a) (diag a) hba) (diag a))
    (fun hba => clash (Ne.symm ba) (forward w hba (diag b) hba hab) hba)
    (fun _ _ _ hba =>
      have hac := forward w hab (diag a) (diag a) hba
      clash ba (forward w hab (diag a) hac (diag b)) hab)

private theorem diagonal3 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t)
    (a b c : M)
    (ca : c ≠ a)
    (hab : op a b = c) : False :=
  split3 a b c (op a c)
    (fun hac => clash ca (forward w hac (diag a) hab (diag c)) hac)
    (fun hac => clash (Ne.symm ca) (forward w (diag a) (diag a) hab hac) hab)
    (fun hac => clash (Ne.symm ca) (forward w (diag a) (diag a) hab hac) hac)
    (fun d da _ _ hac =>
      have had := forward w (diag a) (diag a) hab hac
      clash da (forward w had (diag a) hac (diag d)) had)

private theorem diagonal1 {M : Type} {op : M → M → M} (w : Holds op) (diag : ∀ t, op t t = t)
    (a b : M)
    (ba : b ≠ a) : False :=
  split2 a b (op a b)
    (fun hab => diagonal2 w diag a b ba hab)
    (fun hab => clash (Ne.symm ba) (forward w (diag a) (diag a) hab hab) hab)
    (fun c ca _ hab => diagonal3 w diag a b c ca hab)

theorem trivial_of_small {M : Type} [DecidableEq M] {op : M → M → M}
    (lim : AtMostFour M) (w : Holds op) : ∀ a b : M, a = b :=
  have diag : ∀ a, op a a = a :=
    fun a => Decidable.byContradiction (fun ha => nonDiagonal1 w lim a (op a a) ha rfl)
  fun a b => Decidable.byContradiction (fun e =>
    diagonal1 w diag a b (Ne.symm e))

theorem no_model {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 4) :
    ¬ ∃ op : Fin n → Fin n → Fin n, Holds op :=
  fun ⟨G, h⟩ =>
    have e := trivial_of_small (op := G) (finAtMostFour hi) h
      ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) lo⟩ ⟨1, lo⟩
    (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val e)

theorem no_model_2 : ¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G (G y x) y) (G x (G y z)) :=
  no_model (by decide) (by decide)

theorem no_model_3 : ¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G (G y x) y) (G x (G y z)) :=
  no_model (by decide) (by decide)

theorem no_model_4 : ¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G (G y x) y) (G x (G y z)) :=
  no_model (by decide) (by decide)

theorem no_model_up_to_4 :
    (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G (G y x) y) (G x (G y z))) ∧
    (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G (G y x) y) (G x (G y z))) ∧
    (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G (G y x) y) (G x (G y z))) :=
  ⟨no_model_2, no_model_3, no_model_4⟩

end Law23357

section
variable {M : Type} (op : M → M → M)
local infixl:65 " ◇ " => op

/-- **Law 20911 implies `x ◇ x = y ◇ y`** (all squares are equal).
Law 20911 is `x = (y ◇ y) ◇ (((z ◇ x) ◇ x) ◇ z)`.  Derivation: 6 intermediate lemmas, 16 rewrite steps. -/
theorem law20911_squares_constant
    (h : ∀ x y z : M, x = ((y ◇ y) ◇ (((z ◇ x) ◇ x) ◇ z))) :
    ∀ x y : M, (x ◇ x) = (y ◇ y) :=
  have l1 : ∀ x y z : M, ((x ◇ x) ◇ (y ◇ (((z ◇ y) ◇ y) ◇ z))) = (((z ◇ y) ◇ y) ◇ z) := fun x y z =>
    calc ((x ◇ x) ◇ (y ◇ (((z ◇ y) ◇ y) ◇ z)))
      _ = ((x ◇ x) ◇ ((((((z ◇ y) ◇ y) ◇ z) ◇ (((z ◇ y) ◇ y) ◇ z)) ◇ (((z ◇ y) ◇ y) ◇ z)) ◇ (((z ◇ y) ◇ y) ◇ z))) := congrArg (fun t => ((x ◇ x) ◇ (t ◇ (((z ◇ y) ◇ y) ◇ z)))) (h y (((z ◇ y) ◇ y) ◇ z) z)
      _ = (((z ◇ y) ◇ y) ◇ z) := (h (((z ◇ y) ◇ y) ◇ z) x (((z ◇ y) ◇ y) ◇ z)).symm
  have l2 : ∀ x y z : M, ((x ◇ x) ◇ (y ◇ y)) = (((z ◇ (y ◇ y)) ◇ (y ◇ y)) ◇ z) := fun x y z =>
    calc ((x ◇ x) ◇ (y ◇ y))
      _ = ((x ◇ x) ◇ ((y ◇ y) ◇ (((z ◇ (y ◇ y)) ◇ (y ◇ y)) ◇ z))) := congrArg (fun t => ((x ◇ x) ◇ t)) (h (y ◇ y) y z)
      _ = (((z ◇ (y ◇ y)) ◇ (y ◇ y)) ◇ z) := l1 x (y ◇ y) z
  have l3 : ∀ x y z : M, ((x ◇ x) ◇ ((y ◇ y) ◇ (z ◇ z))) = (z ◇ z) := fun x y z =>
    calc ((x ◇ x) ◇ ((y ◇ y) ◇ (z ◇ z)))
      _ = ((x ◇ x) ◇ (((x ◇ (z ◇ z)) ◇ (z ◇ z)) ◇ x)) := congrArg (fun t => ((x ◇ x) ◇ t)) (l2 y z x)
      _ = (z ◇ z) := (h (z ◇ z) x x).symm
  have l5 : ∀ x y : M, ((x ◇ x) ◇ (y ◇ y)) = ((y ◇ y) ◇ (y ◇ y)) := fun x y =>
    calc ((x ◇ x) ◇ (y ◇ y))
      _ = ((x ◇ x) ◇ ((x ◇ x) ◇ ((y ◇ y) ◇ (y ◇ y)))) := congrArg (fun t => ((x ◇ x) ◇ t)) ((l3 x y y).symm)
      _ = ((y ◇ y) ◇ (y ◇ y)) := l3 x x (y ◇ y)
  have l10 : ∀ x y : M, (((x ◇ (y ◇ y)) ◇ (y ◇ y)) ◇ x) = ((y ◇ y) ◇ (y ◇ y)) := fun x y =>
    calc (((x ◇ (y ◇ y)) ◇ (y ◇ y)) ◇ x)
      _ = ((x ◇ x) ◇ (y ◇ y)) := (l2 x y x).symm
      _ = ((y ◇ y) ◇ (y ◇ y)) := l5 x y
  have l16 : ∀ x y : M, (x ◇ x) = (y ◇ y) := fun x y =>
    calc (x ◇ x)
      _ = ((x ◇ x) ◇ (((y ◇ y) ◇ (y ◇ y)) ◇ (x ◇ x))) := (l3 x (y ◇ y) x).symm
      _ = ((x ◇ x) ◇ ((((y ◇ y) ◇ (y ◇ y)) ◇ (y ◇ y)) ◇ (x ◇ x))) := congrArg (fun t => ((x ◇ x) ◇ (t ◇ (x ◇ x)))) ((l5 (y ◇ y) y).symm)
      _ = ((x ◇ x) ◇ (((((x ◇ (y ◇ y)) ◇ (y ◇ y)) ◇ x) ◇ (y ◇ y)) ◇ (x ◇ x))) := congrArg (fun t => ((x ◇ x) ◇ ((t ◇ (y ◇ y)) ◇ (x ◇ x)))) ((l10 x y).symm)
      _ = ((x ◇ x) ◇ ((((x ◇ x) ◇ (y ◇ y)) ◇ (y ◇ y)) ◇ (x ◇ x))) := congrArg (fun t => ((x ◇ x) ◇ ((t ◇ (y ◇ y)) ◇ (x ◇ x)))) ((l2 x y x).symm)
      _ = (y ◇ y) := (h (y ◇ y) x (x ◇ x)).symm
  fun x y =>
    calc (x ◇ x)
      _ = (y ◇ y) := (l16 y x).symm

/-- **Law 13102 implies `x = (x ◇ x) ◇ x`** (every element is the product of its square with itself).
Law 13102 is `x = y ◇ ((z ◇ (x ◇ (x ◇ z))) ◇ y)`.  Derivation: 11 intermediate lemmas, 24 rewrite steps. -/
theorem law13102_cube_left
    (h : ∀ x y z : M, x = (y ◇ ((z ◇ (x ◇ (x ◇ z))) ◇ y))) :
    ∀ x : M, x = ((x ◇ x) ◇ x) :=
  have l1 : ∀ x y z w : M, (((x ◇ (y ◇ (y ◇ x))) ◇ (z ◇ (w ◇ (w ◇ z)))) ◇ y) = w := fun x y z w =>
    calc (((x ◇ (y ◇ (y ◇ x))) ◇ (z ◇ (w ◇ (w ◇ z)))) ◇ y)
      _ = (((x ◇ (y ◇ (y ◇ x))) ◇ (z ◇ (w ◇ (w ◇ z)))) ◇ ((z ◇ (w ◇ (w ◇ z))) ◇ ((x ◇ (y ◇ (y ◇ x))) ◇ (z ◇ (w ◇ (w ◇ z)))))) := congrArg (fun t => (((x ◇ (y ◇ (y ◇ x))) ◇ (z ◇ (w ◇ (w ◇ z)))) ◇ t)) (h y (z ◇ (w ◇ (w ◇ z))) x)
      _ = w := (h w ((x ◇ (y ◇ (y ◇ x))) ◇ (z ◇ (w ◇ (w ◇ z)))) z).symm
  have l14 : ∀ x y z w u : M, (x ◇ ((y ◇ (((z ◇ (y ◇ (y ◇ z))) ◇ (w ◇ (u ◇ (u ◇ w)))) ◇ u)) ◇ x)) = ((z ◇ (y ◇ (y ◇ z))) ◇ (w ◇ (u ◇ (u ◇ w)))) := fun x y z w u =>
    calc (x ◇ ((y ◇ (((z ◇ (y ◇ (y ◇ z))) ◇ (w ◇ (u ◇ (u ◇ w)))) ◇ u)) ◇ x))
      _ = (x ◇ ((y ◇ (((z ◇ (y ◇ (y ◇ z))) ◇ (w ◇ (u ◇ (u ◇ w)))) ◇ (((z ◇ (y ◇ (y ◇ z))) ◇ (w ◇ (u ◇ (u ◇ w)))) ◇ y))) ◇ x)) := congrArg (fun t => (x ◇ ((y ◇ (((z ◇ (y ◇ (y ◇ z))) ◇ (w ◇ (u ◇ (u ◇ w)))) ◇ t)) ◇ x))) ((l1 z y w u).symm)
      _ = ((z ◇ (y ◇ (y ◇ z))) ◇ (w ◇ (u ◇ (u ◇ w)))) := (h ((z ◇ (y ◇ (y ◇ z))) ◇ (w ◇ (u ◇ (u ◇ w)))) x y).symm
  have l15 : ∀ x y z w : M, (x ◇ ((y ◇ y) ◇ x)) = ((z ◇ (y ◇ (y ◇ z))) ◇ (w ◇ (y ◇ (y ◇ w)))) := fun x y z w =>
    calc (x ◇ ((y ◇ y) ◇ x))
      _ = (x ◇ ((y ◇ (((z ◇ (y ◇ (y ◇ z))) ◇ (w ◇ (y ◇ (y ◇ w)))) ◇ y)) ◇ x)) := congrArg (fun t => (x ◇ ((y ◇ t) ◇ x))) ((l1 z y w y).symm)
      _ = ((z ◇ (y ◇ (y ◇ z))) ◇ (w ◇ (y ◇ (y ◇ w)))) := l14 x y z w y
  have l16 : ∀ x y : M, ((x ◇ ((y ◇ y) ◇ x)) ◇ y) = y := fun x y =>
    calc ((x ◇ ((y ◇ y) ◇ x)) ◇ y)
      _ = (((x ◇ (y ◇ (y ◇ x))) ◇ (x ◇ (y ◇ (y ◇ x)))) ◇ y) := congrArg (fun t => (t ◇ y)) (l15 x y x x)
      _ = y := l1 x y x y
  have l26 : ∀ x y z w : M, ((x ◇ (y ◇ (y ◇ x))) ◇ (z ◇ (y ◇ (y ◇ z)))) = (w ◇ ((y ◇ y) ◇ w)) := fun x y z w =>
    calc ((x ◇ (y ◇ (y ◇ x))) ◇ (z ◇ (y ◇ (y ◇ z))))
      _ = ((y ◇ (y ◇ (y ◇ y))) ◇ ((y ◇ y) ◇ (y ◇ (y ◇ (y ◇ y))))) := (l15 (y ◇ (y ◇ (y ◇ y))) y x z).symm
      _ = (w ◇ ((y ◇ y) ◇ w)) := (l15 w y y (y ◇ y)).symm
  have l27 : ∀ x y z : M, (x ◇ ((y ◇ y) ◇ x)) = (z ◇ ((y ◇ y) ◇ z)) := fun x y z =>
    calc (x ◇ ((y ◇ y) ◇ x))
      _ = ((x ◇ (y ◇ (y ◇ x))) ◇ (x ◇ (y ◇ (y ◇ x)))) := l15 x y x x
      _ = (z ◇ ((y ◇ y) ◇ z)) := l26 x y x z
  have l50 : ∀ x y z : M, (x ◇ x) = (y ◇ (((z ◇ (x ◇ (x ◇ z))) ◇ (z ◇ (x ◇ (x ◇ z)))) ◇ y)) := fun x y z =>
    calc (x ◇ x)
      _ = (x ◇ (((z ◇ (x ◇ (x ◇ z))) ◇ (z ◇ (x ◇ (x ◇ z)))) ◇ x)) := congrArg (fun t => (x ◇ t)) ((l1 z x z x).symm)
      _ = (y ◇ (((z ◇ (x ◇ (x ◇ z))) ◇ (z ◇ (x ◇ (x ◇ z)))) ◇ y)) := l27 x (z ◇ (x ◇ (x ◇ z))) y
  have l51 : ∀ x y z : M, (x ◇ ((y ◇ ((z ◇ z) ◇ y)) ◇ x)) = (z ◇ z) := fun x y z =>
    calc (x ◇ ((y ◇ ((z ◇ z) ◇ y)) ◇ x))
      _ = (x ◇ (((x ◇ (z ◇ (z ◇ x))) ◇ (x ◇ (z ◇ (z ◇ x)))) ◇ x)) := congrArg (fun t => (x ◇ (t ◇ x))) (l15 y z x x)
      _ = (z ◇ z) := (l50 z x x).symm
  have l53 : ∀ x y z w : M, (((x ◇ (y ◇ (y ◇ x))) ◇ (z ◇ ((w ◇ w) ◇ z))) ◇ y) = (w ◇ w) := fun x y z w =>
    calc (((x ◇ (y ◇ (y ◇ x))) ◇ (z ◇ ((w ◇ w) ◇ z))) ◇ y)
      _ = (((x ◇ (y ◇ (y ◇ x))) ◇ (z ◇ ((w ◇ w) ◇ z))) ◇ ((z ◇ ((w ◇ w) ◇ z)) ◇ ((x ◇ (y ◇ (y ◇ x))) ◇ (z ◇ ((w ◇ w) ◇ z))))) := congrArg (fun t => (((x ◇ (y ◇ (y ◇ x))) ◇ (z ◇ ((w ◇ w) ◇ z))) ◇ t)) (h y (z ◇ ((w ◇ w) ◇ z)) x)
      _ = (w ◇ w) := l51 ((x ◇ (y ◇ (y ◇ x))) ◇ (z ◇ ((w ◇ w) ◇ z))) z w
  have l54 : ∀ x : M, ((x ◇ x) ◇ (x ◇ x)) = (x ◇ x) := fun x =>
    calc ((x ◇ x) ◇ (x ◇ x))
      _ = ((((x ◇ x) ◇ ((x ◇ x) ◇ ((x ◇ x) ◇ (x ◇ x)))) ◇ (((x ◇ x) ◇ ((x ◇ x) ◇ (x ◇ x))) ◇ ((x ◇ x) ◇ ((x ◇ x) ◇ ((x ◇ x) ◇ (x ◇ x)))))) ◇ (x ◇ x)) := congrArg (fun t => (t ◇ (x ◇ x))) ((l51 ((x ◇ x) ◇ ((x ◇ x) ◇ ((x ◇ x) ◇ (x ◇ x)))) (x ◇ x) x).symm)
      _ = (x ◇ x) := l53 (x ◇ x) (x ◇ x) ((x ◇ x) ◇ ((x ◇ x) ◇ (x ◇ x))) x
  have l55 : ∀ x : M, ((x ◇ x) ◇ x) = x := fun x =>
    calc ((x ◇ x) ◇ x)
      _ = (((x ◇ x) ◇ (x ◇ x)) ◇ x) := congrArg (fun t => (t ◇ x)) ((l54 x).symm)
      _ = (((x ◇ x) ◇ ((x ◇ x) ◇ (x ◇ x))) ◇ x) := congrArg (fun t => (((x ◇ x) ◇ t) ◇ x)) ((l54 x).symm)
      _ = x := l16 (x ◇ x) x
  fun x =>
    calc x
      _ = ((x ◇ x) ◇ x) := (l55 x).symm

end

end Crystal.Order5.OpenLaws
