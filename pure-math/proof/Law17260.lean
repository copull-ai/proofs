set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

/-!
# Finite lower bounds for identities with five products

Every proof is a direct argument in an arbitrary carrier. The only size
assumption rules out a tuple of 6 pairwise distinct points. For a queried
product z, the refutations of z = a,... supply precisely the inequalities
needed to treat z itself as the next distinct point. No ordering of the
elements or choice of representatives is assumed.
-/

namespace Crystal.Order5.Law17260Small

/-- In a carrier of this size any list of 6 distinct elements is impossible. -/
def AtMostFive (M : Type) : Prop :=
  ∀ a b c d e f : M,
    b ≠ a →
    c ≠ a → c ≠ b →
    d ≠ a → d ≠ b → d ≠ c →
    e ≠ a → e ≠ b → e ≠ c → e ≠ d →
    f ≠ a → f ≠ b → f ≠ c → f ≠ d → f ≠ e → False

end Crystal.Order5.Law17260Small

set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

namespace Crystal.Order5.Law17260Small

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

theorem finAtMostFive {n : Nat} (hn : n ≤ 5) : AtMostFive (Fin n) :=
  fun a b c d e f
    ba ca cb da db dc ea eb ec ed fa fb fc fd fe =>
  bound6
    (Nat.lt_of_lt_of_le a.isLt hn)
    (Nat.lt_of_lt_of_le b.isLt hn)
    (Nat.lt_of_lt_of_le c.isLt hn)
    (Nat.lt_of_lt_of_le d.isLt hn)
    (Nat.lt_of_lt_of_le e.isLt hn)
    (Nat.lt_of_lt_of_le f.isLt hn)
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

private theorem split4 {M : Type} (a b c d z : M)
    (pa : z ≠ a) (pb : z ≠ b) (pc : z ≠ c) (pd : z ≠ d)
    (fresh : ∀ t, t ≠ a → t ≠ b → t ≠ c → t ≠ d → z = t → False) : False :=
  fresh z pa pb pc pd rfl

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

private theorem nonDiagonal6 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFive M)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = c) (hbb : op b b = d)
    (hbc : op b c = a) (hca : op c a = b) (hcb : op c b = e) : False :=
  lim a b c d e (op a e) ba ca cb da db dc ea eb ec ed
    (fun hae => clash cb (forward w hac haa hcb hae) hca)
    (fun hae => clash (Ne.symm ec) (forward w hac haa hcb hae) hcb)
    (fun hae =>
      have hcc := forward w hac haa hcb hae
      clash (Ne.symm eb) (forward w hab hcc hbc hca) hcb)
    (fun hae =>
      have hcd := forward w hac haa hcb hae
      clash cb (forward w hac hbb hcd hbc) hca)
    (fun hae => clash (Ne.symm ec) (forward w hbc haa hcb hae) hae)

private theorem nonDiagonal5 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFive M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = c) (had : op a d = a)
    (hbb : op b b = d) (hbc : op b c = a) : False :=
  have hca := forward w hab haa hbb had
  split4 a b c d (op c b)
    (fun hcb => clash ca (forward w hac haa hcb haa) hcb)
    (fun hcb =>
      have hba := forward w hcb haa hbb had
      clash (Ne.symm da) (forward w haa hbb had hba) hbb)
    (fun hcb =>
      have hcc := forward w hac haa hcb hac
      clash (Ne.symm cb) (forward w hab hcc hbc hca) hcb)
    (fun hcb => clash cb (forward w hac haa hcb had) hca)
    (fun e ea eb ec ed hcb => nonDiagonal6 w lim a b c d e ba ca cb da db dc ea eb ec ed haa hab hac hbb hbc hca hcb)

private theorem nonDiagonal7 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFive M)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = c) (had : op a d = e)
    (hbb : op b b = d) (hbc : op b c = a) : False :=
  have hce := forward w hab haa hbb had
  lim a b c d e (op e b) ba ca cb da db dc ea eb ec ed
    (fun heb =>
      have hae := forward w heb haa hbb had
      clash ed (forward w hae haa heb haa) hbb)
    (fun heb =>
      have hbe := forward w heb haa hbb had
      clash ea (forward w hbe haa heb hab) hbc)
    (fun heb => clash ea (forward w hce haa heb hac) hbc)
    (fun heb =>
      have hbe := forward w hce haa heb had
      clash (Ne.symm ea) (forward w haa hbb had hbe) hbe)
    (fun heb =>
      have hee := forward w heb haa hbb had
      clash ed (forward w hce hee heb hee) hbb)

private theorem nonDiagonal4 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFive M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = c) (hbb : op b b = d)
    (hbc : op b c = a) : False :=
  split4 a b c d (op a d)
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
    (fun e ea eb ec ed had => nonDiagonal7 w lim a b c d e ba ca cb da db dc ea eb ec ed haa hab hac had hbb hbc)

private theorem nonDiagonal3 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFive M)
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

private theorem nonDiagonal10 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFive M)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (hba : op b a = e)
    (hbb : op b b = d) (hbd : op b d = a) : False :=
  have hed := forward w hba haa hab hac
  have hce := forward w hab hbb hbd hba
  have hde := forward w hbb hbb hbd hba
  have hbe := forward w hce hbb hed hba
  lim a b c d e (op d d) ba ca cb da db dc ea eb ec ed
    (fun hdd =>
      have hcb := forward w hab hdd hba hde
      clash (Ne.symm eb) (forward w hcb hbb hbd hba) hbe)
    (fun hdd =>
      have hcb := forward w hab hdd hbb hdd
      clash (Ne.symm eb) (forward w hcb hbb hbd hba) hbe)
    (fun hdd =>
      have hbc := forward w haa hdd hac hdd
      clash db (forward w hbd hbb hdd hbc) haa)
    (fun hdd => clash db (forward w hbd hbb hdd hbd) haa)
    (fun hdd =>
      have hcb := forward w hab hdd hbe hde
      clash (Ne.symm eb) (forward w hcb hbb hbd hba) hbe)

private theorem nonDiagonal9 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFive M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (hbb : op b b = d)
    (hbd : op b d = a) : False :=
  split4 a b c d (op b a)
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
    (fun e ea eb ec ed hba => nonDiagonal10 w lim a b c d e ba ca cb da db dc ea eb ec ed haa hab hac hba hbb hbd)

private theorem nonDiagonal13 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFive M)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (hae : op a e = a)
    (hba : op b a = c) (hbb : op b b = e) (hbd : op b d = a) (hea : op e a = b) : False :=
  have hbc := forward w haa hbb hae hba
  lim a b c d e (op e e) ba ca cb da db dc ea eb ec ed
    (fun hee => clash ed (forward w hae hbb hee hba) hac)
    (fun hee =>
      have hcb := forward w hab hee hbb hee
      clash (Ne.symm cb) (forward w hcb haa hbb hae) hba)
    (fun hee =>
      have hcb := forward w hab hee hbc hea
      clash (Ne.symm cb) (forward w hcb haa hbb hae) hba)
    (fun hee =>
      have hcb := forward w hab hee hbd hea
      clash (Ne.symm cb) (forward w hcb haa hbb hae) hba)
    (fun hee => clash (Ne.symm ea) (forward w haa hee hae hea) hbb)

private theorem nonDiagonal14 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFive M)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (hba : op b a = d)
    (hbb : op b b = e) (hca : op c a = b) : False :=
  have hdd := forward w hba haa hab hac
  lim a b c d e (op d b) ba ca cb da db dc ea eb ec ed
    (fun hdb => clash (Ne.symm da) (forward w haa hdd haa hdb) hba)
    (fun hdb => clash (Ne.symm ea) (forward w haa hdd haa hdb) hbb)
    (fun hdb =>
      have hdc := forward w hba hdd haa hdb
      clash ca (forward w hac hdd hca hdb) hdc)
    (fun hdb => clash ca (forward w hac hdd hca hdb) hdd)
    (fun hdb =>
      have hde := forward w hba hdd haa hdb
      clash ca (forward w hac hdd hca hdb) hde)

private theorem nonDiagonal12 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFive M)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (hae : op a e = a)
    (hbb : op b b = e) (hbd : op b d = a) : False :=
  have hca := forward w hab haa hbb hae
  have hea := forward w hbb haa hbb hae
  lim a b c d e (op b a) ba ca cb da db dc ea eb ec ed
    (fun hba => clash (Ne.symm ba) (forward w hba hbb hae hba) haa)
    (fun hba => clash (Ne.symm ea) (forward w haa hbb hae hba) hbb)
    (fun hba =>
      nonDiagonal13 w lim a b c d e ba ca cb da db dc ea eb ec ed haa hab hac hae hba hbb hbd hea)
    (fun hba => nonDiagonal14 w lim a b c d e ba ca cb da db dc ea eb ec ed haa hab hac hba hbb hca)
    (fun hba =>
      have hbe := forward w haa hbb hae hba
      have hee := forward w hba hbb hae hba
      clash ba (forward w hbb hbb hbe hba) hee)

private theorem nonDiagonal11 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFive M)
    (a b c d e : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) (hbb : op b b = e)
    (hbd : op b d = a) : False :=
  lim a b c d e (op a e) ba ca cb da db dc ea eb ec ed
    (fun hae => nonDiagonal12 w lim a b c d e ba ca cb da db dc ea eb ec ed haa hab hac hae hbb hbd)
    (fun hae =>
      have hcb := forward w hab haa hbb hae
      clash (Ne.symm eb) (forward w hcb haa hbb hae) hbb)
    (fun hae =>
      have hcc := forward w hab haa hbb hae
      clash (Ne.symm ea) (forward w haa hcc hab hcc) hbb)
    (fun hae =>
      have hba := forward w haa hbb hae hbd
      clash (Ne.symm ba) (forward w hba hbb hae hbd) haa)
    (fun hae =>
      have hee := forward w hbb haa hbb hae
      have heb := forward w hbb hee hbb hee
      clash (Ne.symm eb) (forward w heb hee hbb hee) hbb)

private theorem nonDiagonal8 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFive M)
    (a b c d : M)
    (ba : b ≠ a)
    (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (haa : op a a = b) (hab : op a b = c) (hac : op a c = d) : False :=
  have hbd := forward w haa haa hab hac
  split4 a b c d (op b b)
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
    (fun hbb => nonDiagonal9 w lim a b c d ba ca cb da db dc haa hab hac hbb hbd)
    (fun e ea eb ec ed hbb => nonDiagonal11 w lim a b c d e ba ca cb da db dc ea eb ec ed haa hab hac hbb hbd)

private theorem nonDiagonal2 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFive M)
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
    (fun d da db dc hac => nonDiagonal8 w lim a b c d ba ca cb da db dc haa hab hac)

private theorem nonDiagonal1 {M : Type} {op : M → M → M} (w : Holds op) (lim : AtMostFive M)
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
    (lim : AtMostFive M) (w : Holds op) : ∀ a b : M, a = b :=
  have diag : ∀ a, op a a = a :=
    fun a => Decidable.byContradiction (fun ha => nonDiagonal1 w lim a (op a a) ha rfl)
  fun a b => Decidable.byContradiction (fun e =>
    diagonal1 w diag a b (Ne.symm e))

theorem no_model {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 5) :
    ¬ ∃ op : Fin n → Fin n → Fin n, Holds op :=
  fun ⟨G, h⟩ =>
    have e := trivial_of_small (op := G) (finAtMostFive hi) h
      ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) lo⟩ ⟨1, lo⟩
    (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val e)

theorem no_model_2 : ¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y x) (G z (G x (G z z))) :=
  no_model (by decide) (by decide)

theorem no_model_3 : ¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y x) (G z (G x (G z z))) :=
  no_model (by decide) (by decide)

theorem no_model_4 : ¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y x) (G z (G x (G z z))) :=
  no_model (by decide) (by decide)

theorem no_model_5 : ¬ ∃ G : Fin 5 → Fin 5 → Fin 5, ∀ x y z : Fin 5, x = G (G y x) (G z (G x (G z z))) :=
  no_model (by decide) (by decide)

theorem no_model_up_to_5 :
    (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y x) (G z (G x (G z z)))) ∧
    (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y x) (G z (G x (G z z)))) ∧
    (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y x) (G z (G x (G z z)))) ∧
    (¬ ∃ G : Fin 5 → Fin 5 → Fin 5, ∀ x y z : Fin 5, x = G (G y x) (G z (G x (G z z)))) :=
  ⟨no_model_2, no_model_3, no_model_4, no_model_5⟩

end Crystal.Order5.Law17260Small

/-!
# Order-5 magma law 17260 does not imply `x = y`: an infinite model

    x = (y ◇ x) ◇ (z ◇ (x ◇ (z ◇ z)))

(equation 17260 in the enumeration of magma laws of the Equational Theories Project, continued to the
57882 laws with exactly five operations).  For this law an earlier exhaustive search had found neither
a derivation of `x = y` nor a non-trivial finite model.

**Theorem `law17260_not_implies_trivial`, checked by the Lean kernel.**  There is a magma satisfying
law 17260 in which `x = y` fails.  So law 17260 does not imply the trivial law (nor any law that
forces a one-element magma).

**The model.**  A completion-based rewriting search reported that the law, oriented from right to
left, together with one further rule

    R1:  (y ◇ x) ◇ (z ◇ (x ◇ (z ◇ z)))                   ⟶  x
    R2:  x ◇ (z ◇ ((w ◇ (x ◇ (w ◇ w))) ◇ (z ◇ z)))       ⟶  w ◇ (x ◇ (w ◇ w))

is a convergent system.  The carrier below is the set of all binary trees over one atom, and
`op a b` is the tree with children `a`, `b`, rewritten at the root by R1 or else R2 when it applies.
The file does not use the convergence claim: it proves directly, by a case analysis on whether
`y ◇ x` is rewritten (three cases) and a size argument (no tree is a proper subtree of itself), that
this operation satisfies the law for all trees `x`, `y`, `z`.  The carrier has trees of every size
(`sz_onto`), so the model is infinite.

**Not proved here.**  That law 17260 has no non-trivial *finite* model is not decided in this file
(sizes 2, 3, 4 and 5 are excluded above).

-/

namespace Crystal.Order5.Law17260

/-- Binary trees over one atom. -/
inductive T where
  | a : T
  | n : T → T → T

private def left : T → T
  | .a => .a
  | .n l _ => l

private def right : T → T
  | .a => .a
  | .n _ r => r

private def numberTag : T → Nat
  | .a => 0
  | .n _ _ => 1

private def nodeChoice : ∀ x y : T, Decidable (x = y)
  | .a, .a => isTrue rfl
  | .a, .n _ _ => isFalse (fun e => Nat.noConfusion (show 0 = 1 from congrArg numberTag e))
  | .n _ _, .a => isFalse (fun e => Nat.noConfusion (show 1 = 0 from congrArg numberTag e))
  | .n l r, .n u v =>
    match nodeChoice l u with
    | isFalse e => isFalse (fun h => e (congrArg left h))
    | isTrue e =>
      match nodeChoice r v with
      | isFalse f => isFalse (fun h => f (congrArg right h))
      | isTrue f => isTrue (by rw [e, f])

instance : DecidableEq T := nodeChoice

/-- Number of inner nodes. -/
def sz : T → Nat
  | .a => 0
  | .n l r => sz l + sz r + 1

theorem sz_n (l r : T) : sz (.n l r) = sz l + sz r + 1 := rfl

theorem ite_true_of {c : Prop} [inst : Decidable c] {α : Type} (hc : c) (t e : α) :
    (if c then t else e) = t :=
  match inst with
  | isTrue _ => rfl
  | isFalse hn => absurd hc hn

theorem ite_false_of {c : Prop} [inst : Decidable c] {α : Type} (hc : ¬ c) (t e : α) :
    (if c then t else e) = e :=
  match inst with
  | isTrue h => absurd h hc
  | isFalse _ => rfl

/-- Rule R1 at the root: `(y ◇ x) ◇ (z ◇ (x ◇ (z ◇ z))) ⟶ x`. -/
def r1 : T → T → Option T
  | .n _ x, .n z (.n x' (.n z' z'')) => if x' = x ∧ z' = z ∧ z'' = z then some x else none
  | _, _ => none

/-- Rule R2 at the root: `x ◇ (z ◇ ((w ◇ (x ◇ (w ◇ w))) ◇ (z ◇ z))) ⟶ w ◇ (x ◇ (w ◇ w))`. -/
def r2 : T → T → Option T
  | A, .n z (.n (.n w (.n A' (.n w' w''))) (.n z' z'')) =>
    if A' = A ∧ w' = w ∧ w'' = w ∧ z' = z ∧ z'' = z then some (.n w (.n A (.n w w))) else none
  | _, _ => none

/-- The operation of the model. -/
def op (A B : T) : T :=
  match r1 A B with
  | some t => t
  | none =>
    match r2 A B with
    | some t => t
    | none => .n A B

theorem op_r1 (A B t : T) (h : r1 A B = some t) : op A B = t := by
  unfold op
  rw [h]

theorem op_r2 (A B t : T) (h1 : r1 A B = none) (h2 : r2 A B = some t) : op A B = t := by
  unfold op
  rw [h1, h2]

theorem op_free (A B : T) (h1 : r1 A B = none) (h2 : r2 A B = none) : op A B = .n A B := by
  unfold op
  rw [h1, h2]

theorem r1_intro (y x z : T) : r1 (.n y x) (.n z (.n x (.n z z))) = some x := by
  show (if x = x ∧ z = z ∧ z = z then some x else none) = some x
  exact ite_true_of ⟨rfl, rfl, rfl⟩ _ _

theorem r2_intro (A z w : T) :
    r2 A (.n z (.n (.n w (.n A (.n w w))) (.n z z))) = some (.n w (.n A (.n w w))) := by
  show (if A = A ∧ w = w ∧ w = w ∧ z = z ∧ z = z then some (T.n w (.n A (.n w w))) else none)
    = some (T.n w (.n A (.n w w)))
  exact ite_true_of ⟨rfl, rfl, rfl, rfl, rfl⟩ _ _

theorem r1_spec : ∀ (A B t : T), r1 A B = some t → ∃ y z, A = .n y t ∧ B = .n z (.n t (.n z z))
  | .n y x, .n z (.n x' (.n z' z'')), t, h => by
    have h' : (if x' = x ∧ z' = z ∧ z'' = z then some x else none) = some t := h
    by_cases c : x' = x ∧ z' = z ∧ z'' = z
    · rw [ite_true_of c] at h'
      have hx : x = t := Option.some.inj h'
      exact ⟨y, z, by rw [hx], by rw [c.1, c.2.1, c.2.2, hx]⟩
    · rw [ite_false_of c] at h'
      exact nomatch h'
  | .a, _, _, h => nomatch h
  | .n _ _, .a, _, h => nomatch h
  | .n _ _, .n _ .a, _, h => nomatch h
  | .n _ _, .n _ (.n _ .a), _, h => nomatch h

theorem r2_spec : ∀ (A B t : T), r2 A B = some t →
    ∃ z w, B = .n z (.n (.n w (.n A (.n w w))) (.n z z)) ∧ t = .n w (.n A (.n w w))
  | A, .n z (.n (.n w (.n A' (.n w' w''))) (.n z' z'')), t, h => by
    have h' : (if A' = A ∧ w' = w ∧ w'' = w ∧ z' = z ∧ z'' = z then some (T.n w (.n A (.n w w)))
      else none) = some t := h
    by_cases c : A' = A ∧ w' = w ∧ w'' = w ∧ z' = z ∧ z'' = z
    · rw [ite_true_of c] at h'
      exact ⟨z, w, by rw [c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2], (Option.some.inj h').symm⟩
    · rw [ite_false_of c] at h'
      exact nomatch h'
  | _, .a, _, h => nomatch h
  | _, .n _ .a, _, h => nomatch h
  | _, .n _ (.n .a _), _, h => nomatch h
  | _, .n _ (.n (.n _ .a) _), _, h => nomatch h
  | _, .n _ (.n (.n _ (.n _ .a)) _), _, h => nomatch h
  | _, .n _ (.n (.n _ (.n _ (.n _ _))) .a), _, h => nomatch h

theorem none_of : ∀ o : Option T, (∀ t, o = some t → False) → o = none
  | none, _ => rfl
  | some t, h => (h t rfl).elim

/-! ## The inner products of the law are never rewritten -/


private theorem lowLeft (x y : T) : sz x < sz (.n x y) :=
  Nat.lt_succ_of_le (Nat.le_add_right _ _)
private theorem lowRight (x y : T) : sz y < sz (.n x y) :=
  Nat.lt_succ_of_le (Nat.le_add_left _ _)
private theorem cl {x t : T} (h : sz t < sz x) (y : T) : sz t < sz (.n x y) :=
  Nat.lt_trans h (lowLeft x y)
private theorem cr (x : T) {y t : T} (h : sz t < sz y) : sz t < sz (.n x y) :=
  Nat.lt_trans h (lowRight x y)
private theorem sizeClash {x y : T} (e : x = y) (h : sz x < sz y) : False :=
  Nat.ne_of_lt h (congrArg sz e)

theorem r1_self (z : T) : r1 z z = none := none_of _ fun _ h => by
  obtain ⟨_, _, e1, e2⟩ := r1_spec _ _ _ h
  exact sizeClash (congrArg right (e1.symm.trans e2)) (lowLeft _ _)

theorem r2_self (z : T) : r2 z z = none := none_of _ fun _ h => by
  obtain ⟨_, _, e, _⟩ := r2_spec _ _ _ h
  exact sizeClash e (cr _ (cl (cr _ (lowLeft _ _)) _))

theorem r1_sq (x z : T) : r1 x (.n z z) = none := none_of _ fun _ h => by
  obtain ⟨_, _, _, e⟩ := r1_spec _ _ _ h
  exact sizeClash ((congrArg left e).symm.trans (congrArg right e)) (cr _ (lowLeft _ _))

theorem r2_sq (x z : T) : r2 x (.n z z) = none := none_of _ fun _ h => by
  obtain ⟨_, _, e, _⟩ := r2_spec _ _ _ h
  exact sizeClash ((congrArg left e).symm.trans (congrArg right e)) (cr _ (lowLeft _ _))

theorem r1_right (x z : T) : r1 z (.n x (.n z z)) = none := none_of _ fun _ h => by
  obtain ⟨_, _, e1, e2⟩ := r1_spec _ _ _ h
  exact sizeClash ((congrArg left (congrArg right e2)).symm.trans e1) (lowRight _ _)

theorem r2_right (x z : T) : r2 z (.n x (.n z z)) = none := none_of _ fun _ h => by
  obtain ⟨_, _, e, _⟩ := r2_spec _ _ _ h
  exact sizeClash (congrArg left (congrArg right e)) (cr _ (lowLeft _ _))

/-- The right factor of the law is the free tree `z ◇ (x ◇ (z ◇ z))`. -/
theorem right_factor (x z : T) : op z (op x (op z z)) = .n z (.n x (.n z z)) := by
  rw [op_free z z (r1_self z) (r2_self z), op_free x (.n z z) (r1_sq x z) (r2_sq x z),
    op_free z (.n x (.n z z)) (r1_right x z) (r2_right x z)]

/-! ## The three cases for the left factor `y ◇ x` -/

/-- Case R1: `y ◇ x` was rewritten to `t` with `x = z1 ◇ (t ◇ (z1 ◇ z1))`; then R2 applies at the root. -/
theorem case_r1 (t z z1 : T) :
    op t (.n z (.n (.n z1 (.n t (.n z1 z1))) (.n z z))) = .n z1 (.n t (.n z1 z1)) :=
  op_r2 _ _ _
    (none_of _ fun t' h => by
      have ⟨y2, z0, e1, e2⟩ := r1_spec _ _ _ h

      have ez : T.n z1 (.n t (.n z1 z1)) = t' := congrArg left (congrArg right e2)
      exact sizeClash (e1.trans (congrArg (T.n y2) ez.symm)) (cr _ (cr _ (lowLeft _ _))))
    (r2_intro t z z1)

/-- Case R2: `y ◇ x` was rewritten to `w1 ◇ (y ◇ (w1 ◇ w1))`; then R2 applies again at the root. -/
theorem case_r2 (y z z1 w1 : T) :
    op (.n w1 (.n y (.n w1 w1))) (.n z (.n (.n z1 (.n (.n w1 (.n y (.n w1 w1))) (.n z1 z1))) (.n z z)))
      = .n z1 (.n (.n w1 (.n y (.n w1 w1))) (.n z1 z1)) :=
  case_r1 (.n w1 (.n y (.n w1 w1))) z z1

/-- **The model satisfies law 17260.** -/
theorem model_law (x y z : T) : op (op y x) (op z (op x (op z z))) = x := by
  rw [right_factor]
  cases h1 : r1 y x with
  | some t =>
    have ⟨y1, z1, _, hx⟩ := r1_spec _ _ _ h1
    rw [op_r1 _ _ _ h1, hx]
    exact case_r1 t z z1
  | none =>
    cases h2 : r2 y x with
    | some t =>
      have ⟨z1, w1, hx, ht⟩ := r2_spec _ _ _ h2
      rw [op_r2 _ _ _ h1 h2, ht, hx]
      exact case_r2 y z z1 w1
    | none =>
      rw [op_free _ _ h1 h2]
      exact op_r1 _ _ _ (r1_intro y x z)

/-- The model has two different elements. -/
theorem model_not_trivial : T.a ≠ T.n T.a T.a := by decide

/-- The model has an element of every size, so it is infinite. -/
theorem sz_onto : ∀ k : Nat, ∃ t : T, sz t = k
  | 0 => ⟨.a, rfl⟩
  | k + 1 =>
    have ⟨t, ht⟩ := sz_onto k
    ⟨.n t .a, by rw [sz_n, ht]; rfl⟩

/-- **Law 17260 does not imply the trivial law `x = y`.** -/
theorem law17260_not_implies_trivial :
    ¬ ∀ (M : Type) (m : M → M → M), (∀ x y z : M, x = m (m y x) (m z (m x (m z z)))) → ∀ x y : M, x = y :=
  fun H => model_not_trivial (H T op (fun x y z => (model_law x y z).symm) T.a (T.n T.a T.a))

end Crystal.Order5.Law17260
