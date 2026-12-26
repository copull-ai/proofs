set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option autoImplicit false

/-!
SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai
Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs
No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application.

# Finite lower bounds for identities with five products

Every lower-bound proof operates over an arbitrary carrier `M` with `[DecidableEq M]`
and `AtMostFour M`, discharged by an axiom-free symbolic refutation-tree verifier.
-/

namespace Crystal.Order5.SmallModelExclusion

/-- In a carrier of this size any list of 5 distinct elements is impossible. -/
def AtMostFour (M : Type) : Prop :=
  ∀ a b c d e : M,
    b ≠ a → c ≠ a → c ≠ b → d ≠ a → d ≠ b → d ≠ c →
    e ≠ a → e ≠ b → e ≠ c → e ≠ d → False

private def shrink (k a x : Nat) : Nat := if x = k then a else x
private theorem smaller {k a x : Nat} (ha : a ≤ k) (hx : x ≤ k) (h : x ≠ a) : shrink k a x < k := by
  unfold shrink; split
  · next hxk => exact Nat.lt_of_le_of_ne ha (fun e => h (hxk.trans e.symm))
  · next hxk => exact Nat.lt_of_le_of_ne hx hxk
private theorem stillApart {k a x y : Nat} (hx : x ≠ a) (hy : y ≠ a) (h : x ≠ y) : shrink k a x ≠ shrink k a y := by
  unfold shrink; split
  · next hxk =>
    split
    · next hyk => exact False.elim (h (hxk.trans hyk.symm))
    · next => exact Ne.symm hy
  · next =>
    split
    · next => exact hx
    · next => exact h
private theorem bound3 {a b c : Nat} (ha : a < 2) (hb : b < 2) (hc : c < 2) (ba : b ≠ a) (ca : c ≠ a) (cb : c ≠ b) : False :=
  Nat.not_lt_zero _ (smaller (Nat.le_of_lt_succ (smaller (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hb) ba))
    (Nat.le_of_lt_succ (smaller (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hc) ca)) (stillApart ca ba cb))
private theorem bound4 {a b c d : Nat} (ha : a < 3) (hb : b < 3) (hc : c < 3) (hd : d < 3)
    (ba : b ≠ a) (ca : c ≠ a) (cb : c ≠ b) (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c) : False :=
  bound3 (smaller (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hb) ba) (smaller (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hc) ca)
    (smaller (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hd) da) (stillApart ca ba cb) (stillApart da ba db) (stillApart da ca dc)
theorem finAtMostFour {n : Nat} (hn : n ≤ 4) : AtMostFour (Fin n) :=
  fun a b c d e ba ca cb da db dc ea eb ec ed =>
    have ha := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le a.isLt hn)
    have hba : b.val ≠ a.val := fun h => ba (Fin.ext h); have hca : c.val ≠ a.val := fun h => ca (Fin.ext h)
    have hda : d.val ≠ a.val := fun h => da (Fin.ext h); have hea : e.val ≠ a.val := fun h => ea (Fin.ext h)
    bound4 (smaller ha (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le b.isLt hn)) hba)
      (smaller ha (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le c.isLt hn)) hca)
      (smaller ha (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le d.isLt hn)) hda)
      (smaller ha (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le e.isLt hn)) hea)
      (stillApart hca hba (fun h => cb (Fin.ext h))) (stillApart hda hba (fun h => db (Fin.ext h)))
      (stillApart hda hca (fun h => dc (Fin.ext h))) (stillApart hea hba (fun h => eb (Fin.ext h)))
      (stillApart hea hca (fun h => ec (Fin.ext h))) (stillApart hea hda (fun h => ed (Fin.ext h)))

private inductive Idx4 | A | B | C | D
private inductive Cell4 | u | v (x : Idx4)
private inductive Pair4 | none | some (u v : Idx4)
private inductive Row4 | mk (c0 c1 c2 c3 : Cell4)
private inductive Tab4 | mk (r0 r1 r2 r3 : Row4)
private inductive K4 | k2 | k3 | k4
private inductive Term | vx | vy | vz | ap (l r : Term)
private inductive Cert4
  | L (x y z : Idx4) | T (x y z : Idx4) (k : Cert4)
  | S2 (u v : Idx4) (c0 c1 cf : Cert4) | S3 (u v : Idx4) (c0 c1 c2 cf : Cert4) | S4 (u v : Idx4) (c0 c1 c2 c3 : Cert4)

private def Idx4.beq (x y : Idx4) : Bool := match x with
  | .A => match y with | .A => true | .B => false | .C => false | .D => false
  | .B => match y with | .A => false | .B => true | .C => false | .D => false
  | .C => match y with | .A => false | .B => false | .C => true | .D => false
  | .D => match y with | .A => false | .B => false | .C => false | .D => true
private def active4 (k : K4) (i : Idx4) : Bool := match k with
  | .k2 => match i with | .A => true | .B => true | .C => false | .D => false
  | .k3 => match i with | .A => true | .B => true | .C => true | .D => false
  | .k4 => true
private def Row4.get (r : Row4) (j : Idx4) : Cell4 := match r with | .mk c0 c1 c2 c3 => match j with | .A => c0 | .B => c1 | .C => c2 | .D => c3
private def Row4.set (r : Row4) (j : Idx4) (x : Cell4) : Row4 := match r with | .mk c0 c1 c2 c3 => match j with
  | .A => .mk x c1 c2 c3 | .B => .mk c0 x c2 c3 | .C => .mk c0 c1 x c3 | .D => .mk c0 c1 c2 x
private def Tab4.get (t : Tab4) (i j : Idx4) : Cell4 := match t with | .mk r0 r1 r2 r3 => match i with | .A => r0.get j | .B => r1.get j | .C => r2.get j | .D => r3.get j
private def Tab4.set (t : Tab4) (i j x : Idx4) : Tab4 := match t with | .mk r0 r1 r2 r3 => match i with
  | .A => .mk (r0.set j (.v x)) r1 r2 r3 | .B => .mk r0 (r1.set j (.v x)) r2 r3
  | .C => .mk r0 r1 (r2.set j (.v x)) r3 | .D => .mk r0 r1 r2 (r3.set j (.v x))
private def emptyTab4 : Tab4 := let r := Row4.mk .u .u .u .u; .mk r r r r
private def initNd4 : Tab4 := emptyTab4.set .A .A .B
private def initDg4 : Tab4 := (emptyTab4.set .A .A .A).set .B .B .B
private def addDiag4 (diag : Bool) (i : Idx4) (t : Tab4) : Tab4 := match diag with | true => t.set i i i | false => t
private def evalM {M : Type} (op : M → M → M) (x y z : M) : Term → M
  | .vx => x | .vy => y | .vz => z | .ap l r => op (evalM op x y z l) (evalM op x y z r)
private def evalT (t : Tab4) (x y z : Idx4) : Term → Cell4
  | .vx => .v x | .vy => .v y | .vz => .v z
  | .ap l r => match evalT t x y z l with | .u => .u | .v p => match evalT t x y z r with | .u => .u | .v q => t.get p q
private def evalPair4 (lhs rhs : Term) (k : K4) (t : Tab4) (x y z : Idx4) : Pair4 :=
  match active4 k x && active4 k y && active4 k z with
  | false => .none | true => match evalT t x y z lhs with | .u => .none | .v p => match evalT t x y z rhs with | .u => .none | .v q => .some p q
private def check4 (lhs rhs : Term) (diag : Bool) (k : K4) (t : Tab4) : Cert4 → Bool
  | .L x y z => match evalPair4 lhs rhs k t x y z with
    | .none => false | .some p q => match t.get p q with | .u => false | .v w => match w.beq x with | true => false | false => true
  | .T x y z next => match evalPair4 lhs rhs k t x y z with | .none => false | .some p q => check4 lhs rhs diag k (t.set p q x) next
  | .S2 p q c0 c1 cf => match k with
    | .k2 => active4 .k2 p && active4 .k2 q && check4 lhs rhs diag .k2 (t.set p q .A) c0 &&
        check4 lhs rhs diag .k2 (t.set p q .B) c1 && check4 lhs rhs diag .k3 (addDiag4 diag .C (t.set p q .C)) cf
    | .k3 => false | .k4 => false
  | .S3 p q c0 c1 c2 cf => match k with
    | .k2 => false
    | .k3 => active4 .k3 p && active4 .k3 q && check4 lhs rhs diag .k3 (t.set p q .A) c0 &&
        check4 lhs rhs diag .k3 (t.set p q .B) c1 && check4 lhs rhs diag .k3 (t.set p q .C) c2 &&
        check4 lhs rhs diag .k4 (addDiag4 diag .D (t.set p q .D)) cf
    | .k4 => false
  | .S4 p q c0 c1 c2 c3 => match k with
    | .k2 => false | .k3 => false
    | .k4 => check4 lhs rhs diag .k4 (t.set p q .A) c0 && check4 lhs rhs diag .k4 (t.set p q .B) c1 &&
        check4 lhs rhs diag .k4 (t.set p q .C) c2 && check4 lhs rhs diag .k4 (t.set p q .D) c3

private def isVal4 : Cell4 → Prop | .u => False | .v _ => True
private theorem cell4_u_ne {x : Idx4} (h : Cell4.u = Cell4.v x) : False := Eq.mp (congrArg isVal4 h.symm) trivial
private theorem cell4_inj {x y : Idx4} (h : Cell4.v x = Cell4.v y) : x = y := congrArg (fun | Cell4.u => x | Cell4.v z => z) h
private def isSome4 : Pair4 → Prop | .none => False | .some _ _ => True
private theorem pair4_none_ne {p q : Idx4} (h : Pair4.none = Pair4.some p q) : False := Eq.mp (congrArg isSome4 h.symm) trivial
private theorem and_t {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by cases x <;> cases y <;> first | exact ⟨rfl, rfl⟩ | exact Bool.noConfusion h
private theorem row4_get_set (r : Row4) (j b x w : Idx4) (h : (r.set j (.v x)).get b = .v w) : (b = j ∧ w = x) ∨ r.get b = .v w := by
  cases r; cases j <;> cases b <;> first | exact Or.inl ⟨rfl, (cell4_inj h).symm⟩ | exact Or.inr h
private theorem tab4_get_set (t : Tab4) (i j a b x w : Idx4) (h : (t.set i j x).get a b = .v w) : (a = i ∧ b = j ∧ w = x) ∨ t.get a b = .v w := by
  cases t; cases i <;> cases a
  all_goals first | exact Or.inr h | exact match row4_get_set _ j b x w h with | Or.inl ⟨hb, hw⟩ => Or.inl ⟨rfl, hb, hw⟩ | Or.inr hr => Or.inr hr

private def Distinct4 {M : Type} (k : K4) (e : Idx4 → M) : Prop :=
  ∀ x y : Idx4, active4 k x = true → active4 k y = true → x.beq y = false → e x ≠ e y
private structure Valid4 {M : Type} (op : M → M → M) (k : K4) (e : Idx4 → M) (t : Tab4) : Prop where
  dist : Distinct4 k e
  tok : ∀ a b r, t.get a b = .v r → active4 k a = true ∧ active4 k b = true ∧ active4 k r = true ∧ op (e a) (e b) = e r
private theorem valid4_set {M : Type} {op : M → M → M} {k : K4} {e : Idx4 → M} {t : Tab4} (hv : Valid4 op k e t)
    {p q r : Idx4} (hp : active4 k p = true) (hq : active4 k q = true) (hr : active4 k r = true)
    (heq : op (e p) (e q) = e r) : Valid4 op k e (t.set p q r) :=
  ⟨hv.dist, fun a b w h => match tab4_get_set t p q a b r w h with
    | Or.inl ⟨ha, hb, hw⟩ => ha ▸ hb ▸ hw ▸ ⟨hp, hq, hr, heq⟩ | Or.inr ho => hv.tok a b w ho⟩
private theorem valid4_addDiag {M : Type} {op : M → M → M} {diag : Bool} {k : K4} {e : Idx4 → M} {t : Tab4}
    (hdiag : diag = true → ∀ x, op x x = x) (hv : Valid4 op k e t) {i : Idx4} (hi : active4 k i = true) : Valid4 op k e (addDiag4 diag i t) := by
  cases diag; exact hv; exact valid4_set hv hi hi hi (hdiag rfl (e i))
private theorem evalT_sound {M : Type} {op : M → M → M} {k : K4} {e : Idx4 → M} {t : Tab4} (hv : Valid4 op k e t)
    {x y z : Idx4} (hx : active4 k x = true) (hy : active4 k y = true) (hz : active4 k z = true) :
    ∀ (tm : Term) {r : Idx4}, evalT t x y z tm = .v r → active4 k r = true ∧ evalM op (e x) (e y) (e z) tm = e r
  | .vx, _, h => cell4_inj h ▸ ⟨hx, rfl⟩ | .vy, _, h => cell4_inj h ▸ ⟨hy, rfl⟩ | .vz, _, h => cell4_inj h ▸ ⟨hz, rfl⟩
  | .ap l r, _, h => by
    unfold evalT at h; cases hl : evalT t x y z l with | u => rw [hl] at h; exact False.elim (cell4_u_ne h) | v p =>
    rw [hl] at h; cases hr : evalT t x y z r with | u => rw [hr] at h; exact False.elim (cell4_u_ne h) | v q =>
    rw [hr] at h; have ⟨_, el⟩ := evalT_sound hv hx hy hz l hl; have ⟨_, er⟩ := evalT_sound hv hx hy hz r hr
    have ⟨_, _, hact, hop⟩ := hv.tok p q _ h; exact ⟨hact, by unfold evalM; rw [el, er, hop]⟩
private theorem evalPair4_sound {M : Type} {op : M → M → M} {lhs rhs : Term} {k : K4} {e : Idx4 → M} {t : Tab4}
    (w : ∀ x y z, x = op (evalM op x y z lhs) (evalM op x y z rhs)) (hv : Valid4 op k e t)
    {x y z p q : Idx4} (hp : evalPair4 lhs rhs k t x y z = .some p q) :
    active4 k x = true ∧ active4 k p = true ∧ active4 k q = true ∧ op (e p) (e q) = e x := by
  unfold evalPair4 at hp; cases ha : (active4 k x && active4 k y && active4 k z) <;> rw [ha] at hp
  · exact False.elim (pair4_none_ne hp)
  have ⟨hxy, hz⟩ := and_t ha; have ⟨hx, hy⟩ := and_t hxy
  cases hl : evalT t x y z lhs with | u => rw [hl] at hp; exact False.elim (pair4_none_ne hp) | v p0 =>
  rw [hl] at hp; cases hr : evalT t x y z rhs with | u => rw [hr] at hp; exact False.elim (pair4_none_ne hp) | v q0 =>
  rw [hr] at hp; have hp0 : p0 = p := congrArg (fun | Pair4.none => p0 | Pair4.some a _ => a) hp
  have hq0 : q0 = q := congrArg (fun | Pair4.none => q0 | Pair4.some _ b => b) hp
  subst hp0; subst hq0; have ⟨hp', el⟩ := evalT_sound hv hx hy hz lhs hl; have ⟨hq', er⟩ := evalT_sound hv hx hy hz rhs hr
  exact ⟨hx, hp', hq', by rw [← el, ← er]; exact (w (e x) (e y) (e z)).symm⟩
private theorem valid4_ext2 {M : Type} {op : M → M → M} {e : Idx4 → M} {t : Tab4} (hv : Valid4 op .k2 e t)
    {z : M} (h0 : z ≠ e .A) (h1 : z ≠ e .B) : Valid4 op .k3 (fun | .A => e .A | .B => e .B | .C => z | .D => e .D) t :=
  ⟨fun x y hx hy hne => by
     cases x <;> cases y <;> first
       | exact Bool.noConfusion hx | exact Bool.noConfusion hy | exact Bool.noConfusion hne
       | exact hv.dist _ _ rfl rfl rfl | exact h0 | exact h1 | exact Ne.symm h0 | exact Ne.symm h1,
   fun a b r h => have ⟨ha, hb, hr, heq⟩ := hv.tok a b r h; by
     cases a <;> cases b <;> cases r <;> first
       | exact Bool.noConfusion ha | exact Bool.noConfusion hb | exact Bool.noConfusion hr | exact ⟨rfl, rfl, rfl, heq⟩⟩
private theorem valid4_ext3 {M : Type} {op : M → M → M} {e : Idx4 → M} {t : Tab4} (hv : Valid4 op .k3 e t)
    {z : M} (h0 : z ≠ e .A) (h1 : z ≠ e .B) (h2 : z ≠ e .C) : Valid4 op .k4 (fun | .A => e .A | .B => e .B | .C => e .C | .D => z) t :=
  ⟨fun x y hx hy hne => by
     cases x <;> cases y <;> first
       | exact Bool.noConfusion hx | exact Bool.noConfusion hy | exact Bool.noConfusion hne
       | exact hv.dist _ _ rfl rfl rfl | exact h0 | exact h1 | exact h2 | exact Ne.symm h0 | exact Ne.symm h1 | exact Ne.symm h2,
   fun a b r h => have ⟨ha, hb, hr, heq⟩ := hv.tok a b r h; by
     cases a <;> cases b <;> cases r <;> first
       | exact Bool.noConfusion ha | exact Bool.noConfusion hb | exact Bool.noConfusion hr | exact ⟨rfl, rfl, rfl, heq⟩⟩
private theorem sound4 {M : Type} {op : M → M → M} {lhs rhs : Term} {diag : Bool}
    (w : ∀ x y z, x = op (evalM op x y z lhs) (evalM op x y z rhs))
    (lim : AtMostFour M) (hdiag : diag = true → ∀ x, op x x = x) :
    ∀ {k : K4} {e : Idx4 → M} {t : Tab4} {c : Cert4}, Valid4 op k e t → check4 lhs rhs diag k t c = true → False
  | k, e, t, .L x y z, hv, hc => by
    unfold check4 at hc; cases hp : evalPair4 lhs rhs k t x y z with
    | none => rw [hp] at hc; exact Bool.noConfusion hc
    | some p q => rw [hp] at hc; dsimp only at hc; cases hg : t.get p q with
      | u => rw [hg] at hc; exact Bool.noConfusion hc
      | v w0 =>
        rw [hg] at hc; dsimp only at hc; cases hne : w0.beq x <;> rw [hne] at hc
        · have ⟨hx, _, _, hlaw⟩ := evalPair4_sound w hv hp; have ⟨_, _, hw0, hop⟩ := hv.tok p q w0 hg; exact hv.dist w0 x hw0 hx hne (hop.symm.trans hlaw)
        · exact Bool.noConfusion hc
  | k, e, t, .T x y z next, hv, hc => by
    unfold check4 at hc; cases hp : evalPair4 lhs rhs k t x y z with
    | none => rw [hp] at hc; exact Bool.noConfusion hc
    | some p q => rw [hp] at hc; have ⟨hx, hp', hq', hlaw⟩ := evalPair4_sound w hv hp; exact sound4 w lim hdiag (valid4_set hv hp' hq' hx hlaw) hc
  | k, e, t, .S2 p q c0 c1 cf, hv, hc => by
    cases k <;> unfold check4 at hc <;> first | exact Bool.noConfusion hc | (
      have ⟨h1, hcf⟩ := and_t hc; have ⟨h2, hc1⟩ := and_t h1; have ⟨h3, hc0⟩ := and_t h2; have ⟨hp, hq⟩ := and_t h3
      have p0 : op (e p) (e q) ≠ e .A := fun h => sound4 w lim hdiag (valid4_set hv hp hq rfl h) hc0
      have p1 : op (e p) (e q) ≠ e .B := fun h => sound4 w lim hdiag (valid4_set hv hp hq rfl h) hc1
      have hset : Valid4 op .k3 _ (t.set p q .C) := valid4_set (valid4_ext2 hv p0 p1)
        (by cases p <;> first | rfl | exact Bool.noConfusion hp) (by cases q <;> first | rfl | exact Bool.noConfusion hq) rfl
        (by cases p <;> cases q <;> first | rfl | exact Bool.noConfusion hp | exact Bool.noConfusion hq)
      exact sound4 w lim hdiag (valid4_addDiag hdiag hset rfl) hcf)
  | k, e, t, .S3 p q c0 c1 c2 cf, hv, hc => by
    cases k <;> unfold check4 at hc <;> first | exact Bool.noConfusion hc | (
      have ⟨h1, hcf⟩ := and_t hc; have ⟨h2, hc2⟩ := and_t h1; have ⟨h3, hc1⟩ := and_t h2; have ⟨h4, hc0⟩ := and_t h3; have ⟨hp, hq⟩ := and_t h4
      have p0 : op (e p) (e q) ≠ e .A := fun h => sound4 w lim hdiag (valid4_set hv hp hq rfl h) hc0
      have p1 : op (e p) (e q) ≠ e .B := fun h => sound4 w lim hdiag (valid4_set hv hp hq rfl h) hc1
      have p2 : op (e p) (e q) ≠ e .C := fun h => sound4 w lim hdiag (valid4_set hv hp hq rfl h) hc2
      have hset : Valid4 op .k4 _ (t.set p q .D) := valid4_set (valid4_ext3 hv p0 p1 p2) rfl rfl rfl
        (by cases p <;> cases q <;> first | rfl | exact Bool.noConfusion hp | exact Bool.noConfusion hq)
      exact sound4 w lim hdiag (valid4_addDiag hdiag hset rfl) hcf)
  | k, e, t, .S4 p q c0 c1 c2 c3, hv, hc => by
    cases k <;> unfold check4 at hc <;> first | exact Bool.noConfusion hc | (
      have ⟨h1, hc3⟩ := and_t hc; have ⟨h2, hc2⟩ := and_t h1; have ⟨hc0, hc1⟩ := and_t h2
      exact lim (e .A) (e .B) (e .C) (e .D) (op (e p) (e q))
        (hv.dist .B .A rfl rfl rfl) (hv.dist .C .A rfl rfl rfl) (hv.dist .C .B rfl rfl rfl)
        (hv.dist .D .A rfl rfl rfl) (hv.dist .D .B rfl rfl rfl) (hv.dist .D .C rfl rfl rfl)
        (fun h => sound4 w lim hdiag (valid4_set hv rfl rfl rfl h) hc0) (fun h => sound4 w lim hdiag (valid4_set hv rfl rfl rfl h) hc1)
        (fun h => sound4 w lim hdiag (valid4_set hv rfl rfl rfl h) hc2) (fun h => sound4 w lim hdiag (valid4_set hv rfl rfl rfl h) hc3))

private def env2 {M : Type} (x y : M) : Idx4 → M | .A => x | .B => y | .C => x | .D => x
private theorem valid_empty4 {M : Type} {op : M → M → M} {x y : M} (h : y ≠ x) : Valid4 op .k2 (env2 x y) emptyTab4 :=
  ⟨fun i j hi hj hne => by cases i <;> cases j <;> first | exact Bool.noConfusion hi | exact Bool.noConfusion hj | exact Bool.noConfusion hne | exact h | exact Ne.symm h,
   fun a b _ hg => by cases a <;> cases b <;> exact False.elim (cell4_u_ne hg)⟩
private theorem trivial_of_cert {M : Type} [DecidableEq M] {op : M → M → M} (lhs rhs : Term) (cnd cdg : Cert4)
    (hnd : check4 lhs rhs false .k2 initNd4 cnd = true) (hdg : check4 lhs rhs true .k2 initDg4 cdg = true)
    (lim : AtMostFour M) (w : ∀ x y z, x = op (evalM op x y z lhs) (evalM op x y z rhs)) : ∀ a b : M, a = b :=
  have diag : ∀ x, op x x = x := fun _ => Decidable.byContradiction fun ha =>
    sound4 w lim (fun h => Bool.noConfusion h) (valid4_set (valid_empty4 ha) (p := .A) (q := .A) (r := .B) rfl rfl rfl rfl) hnd
  fun a b => Decidable.byContradiction fun e =>
    sound4 w lim (fun _ => diag) (valid4_set (valid4_set (valid_empty4 (Ne.symm e))
      (p := .A) (q := .A) (r := .A) rfl rfl rfl (diag a)) (p := .B) (q := .B) (r := .B) rfl rfl rfl (diag b)) hdg
private theorem no_model_of {n : Nat} {P : (Fin n → Fin n → Fin n) → Prop} (triv : ∀ op, P op → ∀ a b : Fin n, a = b) (lo : 2 ≤ n) : ¬ ∃ op, P op :=
  fun ⟨G, h⟩ => (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val (triv G h ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) lo⟩ ⟨1, lo⟩))
section Certs
open Idx4 Cert4
private def cert_Law12294_nd : Cert4 :=
  S2 B A (S2 A B (L A A A) (L A A A) (T A A A (T A C A (S3 C C (T C C A (L C B A)) (T A C C (L C B A)) (T A C C (L C B A)) (S4 A D (L C C A) (T A D A (L D C A))
  (L C C A) (T C C A (T A D C (T C D D (L D D C))))))))) (S2 B B (L A A A) (T A A A (L A B A)) (T A A A (T A C A (S3 A B (L A B A) (T A B A (L B C A)) (S3 C C (
  L C C A) (L B B C) (T B B C (L B C C)) (T B B C (T B D B (L D A A)))) (S4 B D (L A B C) (L A B C) (T B D B (L D A A)) (L A B C)))))) (S3 C B (L A A A) (
  T A A A (T A B A (S3 B B (L B B A) (L B B A) (L B B B) (S4 D D (L B B C) (L B B C) (L B B C) (T B B C (T D D B (L B D B))))))) (T A A A (T A C A (S3 C A (
  T C A B (L A B A)) (S3 B B (L A A B) (T A A B (L A B B)) (L B B B) (T A A B (T A D A (L D C A)))) (L C A B) (S4 A D (L C A B) (T A D A (L D C A)) (L C A B) (
  L C A B))))) (T A A A (T A D A (S4 D D (T D D A (L D B C)) (S4 A B (T A B A (L B C B)) (T A B A (L B D A)) (L D D A) (L D D A)) (S4 A C (T A C A (L C C A)) (
  T A C A (L C D A)) (L D D A) (L D D A)) (T D D A (L A D D))))))
private def cert_Law12294_dg : Cert4 :=
  S2 A B (T A B A (L B A A)) (S2 B A (L A B A) (L A A B) (S3 B C (L B A A) (T B C B (L C B A)) (T B A A (L B C A)) (T B A A (S4 B D (T A D B (T B C B (T B C C (
  L C A B)))) (T B D A (L D B A)) (L B D A) (L B D A))))) (S3 C B (T B B A (L B C B)) (L C B A) (T B B A (L B C B)) (S4 C D (T C B A (T A B B (T B A A (L B C A)
  ))) (L C B A) (T C B A (T C D C (L D C B))) (T C B A (L C D B))))
private def cert_Law13102_nd : Cert4 :=
  S2 A B (S2 B B (T A B A (L B A B)) (L A B A) (T A B A (T A C A (L C B A)))) (S2 B B (L A A B) (L A B A) (T A B A (T A C A (L C B A)))) (S3 A C (L A A A) (
  S3 B B (L A A B) (L A B A) (T A B A (T A C A (L C B A))) (T A B A (T A D A (L D B A)))) (S3 C C (L A A C) (T A C A (T A B A (L A A C))) (L A C A) (T A C A (
  T A D A (L A A C)))) (S4 D A (L A A A) (L A A A) (L A A A) (T A A A (S4 D D (L A D A) (T A D A (L A D D)) (L D A A) (L A D A)))))
private def cert_Law13102_dg : Cert4 :=
  S2 A B (T A B A (L B A A)) (L A B A) (T A B A (T B C B (S3 A C (L A B C) (L A A C) (L A A C) (T A C A (T C D C (S4 A D (L A A D) (T A D A (L C A D)) (L A A C)
  (L A A D)))))))
private def cert_Law17260_nd : Cert4 :=
  S2 B B (T A A B (L A B B)) (S2 A B (L A A A) (L A A A) (T B A B (T B B A (L C B A)))) (S3 A C (T B B A (S3 B A (L A B B) (L A A B) (T A A B (T A B B (L B B B)
  )) (T A A B (T A B B (S4 D B (L A A D) (L A A D) (L C A D) (T C A D (L D B A))))))) (T B B A (L B C A)) (T B B A (T B B C (L B C C))) (S4 A B (L A A A) (
  L A A A) (T A A A (T A A B (L A B B))) (T B A A (L A A D))))
private def cert_dg_common : Cert4 := S2 A B (L B A B) (L A A B) (T B A B (L C C B))
private def cert_Law17286_nd : Cert4 :=
  S2 A B (T A A A (S2 B A (L A B B) (L A A B) (T A B A (S3 B C (L A A B) (L B A B) (L A A B) (T A A B (T B A B (S4 A C (L B A A) (L C A B) (L B A A) (L B A A)))
  ))))) (T A A A (S2 B A (L A B A) (L B A A) (T A A B (L B A B)))) (S3 A C (T A A A (L A B A)) (T A A A (S3 C A (L A C A) (L C A A) (T A C A (T A C C (T C A A (
  L C B A)))) (S4 A D (L C A A) (T C A A (L A A B)) (L C A A) (T C A A (S4 B A (L A B A) (L B A B) (T A B A (L A A C)) (L B B A)))))) (T A A A (S3 B A (L A B A)
  (T A A B (L B B A)) (T A B A (L B A A)) (T A A B (T A B A (T A B B (S4 D A (L A D A) (L D B A) (T A D A (T B A D (L C A A))) (L D B D))))))) (T A A A (S4 D A 
  (T A D A (L A D D)) (T D B A (T D A A (S4 B A (L A B A) (T B A A (L D C A)) (T A B A (L B A A)) (L A B A)))) (T A D A (S4 D C (L C D D) (T B A D (T B C D (
  L C D B))) (T B A D (L C D D)) (L B A D))) (T A D A (T B A D (L C A A))))))
private def cert_Law20911_nd : Cert4 :=
  S2 B A (T A A A (L A B B)) (T A A A (L A A B)) (S3 C A (L A A A) (T A A A (L A A B)) (T A A A (S3 C C (L A A C) (T A A C (T A B C (L B A A))) (L A C A) (
  T A C C (T A D A (T C D A (L C D B)))))) (T A A A (S4 D D (T A D A (L D A D)) (S4 A D (L D A D) (T D A A (L D A B)) (T D A D (S4 C D (T D A A (L A B A)) (
  S4 D A (L A A D) (T A A D (L A B A)) (T A A D (L A B A)) (T A A D (L A B A))) (L D A A) (L D A C))) (L D A D)) (T A D A (S4 A D (L D A D) (T D A A (L D A B)) 
  (T D D A (L D D B)) (L D A A))) (L A D A))))
private def cert_Law20911_dg : Cert4 := T A B A (T B A B (L B B A))
private def cert_Law21714_nd : Cert4 :=
  S2 A B (L A A A) (T A A A (S2 B A (L A B A) (L A B A) (T B A B (L B A C)))) (T A A A (S3 C A (T A C A (L A C B)) (T C C C (S3 A C (L A A B) (T A A B (L A C A)
  ) (T C A C (T C C A (T C C B (L B A A)))) (T A A B (S4 C B (L A C A) (T A C A (T B C B (L B C C))) (T C C A (T C C B (L B B A))) (T A C B (S4 A D (L A A C) (
  L A A C) (L C A A) (L C A A))))))) (T A C A (L A C B)) (S4 A C (L A A B) (T A A B (T C A B (L C A D))) (T C A C (L C A D)) (T A A B (L A C A)))))
private def cert_Law21714_dg : Cert4 := S2 A B (L B A B) (L A A B) (S3 A C (L B A B) (L A A B) (L A A B) (T A A B (L C A C)))
private def cert_Law21864_nd : Cert4 :=
  S2 A B (L A A A) (T A A A (L A B A)) (T A A A (S3 C A (T A A C (L C C B)) (T C C C (S3 C B (T C A C (L C B C)) (S3 B A (T A A B (L B C C)) (L B A C) (L C B C)
  (T C B C (S4 B C (T B C C (L B D C)) (L B B A) (L B B A) (T B B A (T B B C (L D D C)))))) (T C A C (L C B B)) (T C A C (S4 A C (L A B A) (L A B A) (T A C A (
  T C A A (L C D A))) (T A B A (L C B A)))))) (L C C C) (T C C C (S4 D C (L D D D) (T D D D (S4 A C (T A B A (L D A D)) (T A B A (L D C D)) (L A B A) (L A B A))
  ) (T C C D (L D D A)) (L D D D)))))
private def cert_Law21864_dg : Cert4 :=
  S2 A B (S2 B A (L B A A) (L A B A) (T A B A (S3 A C (L C A A) (L A A B) (L A C A) (T A A B (L C A C))))) (S2 B A (L A B A) (L A A B) (T A B A (L B B C))) (
  S3 B C (L B B A) (T B C A (L C B B)) (L B C A) (T B B A (S4 B D (L D B D) (T B C A (L C B B)) (L B C A) (L B D B))))
private def cert_Law21865_nd : Cert4 :=
  S2 A B (L A A A) (T A A A (L A B A)) (T A A A (S3 C A (T C A C (L C B C)) (T C A C (S3 A C (T A A C (L A C C)) (S3 C B (L A C A) (T A C A (T B A B (L B C C)))
  (L C A A) (T A C A (T C A A (T C A D (L C B C))))) (S3 C B (L A C A) (L C A A) (L C A A) (T A C A (T C A A (T C A D (L C B C))))) (S4 B A (T A B B (L A B C)) 
  (L B C A) (T A A B (T C B C (L C D A))) (S4 A D (L A A C) (T A A B (L A B B)) (T A A B (L A C B)) (T A A C (L A C B)))))) (L C C C) (T C C C (S4 D C (L D C D)
  (L D C D) (L D D D) (L D D D)))))
private def cert_Law21865_dg : Cert4 :=
  S2 A B (L B A B) (S2 B A (L A A B) (L A A B) (T A C B (S3 B C (L A B B) (L A B B) (L B A A) (T B A A (L B B C))))) (T B A B (S3 B C (T C B C (S3 B A (L A A B)
  (L A A B) (L A A B) (T A D B (T B B C (L B D A))))) (L C A B) (L B A C) (T C D B (S4 B D (T B B C (L B B D)) (L B B D) (L B A C) (L B B C)))))
private def cert_Law22446_nd : Cert4 :=
  S2 A B (L A A B) (S2 B B (T A A B (L A B A)) (L A A B) (T A A B (T A B B (S3 A C (T A A C (L C A C)) (T A A C (L B A A)) (L B A C) (T B A C (T C A C (L D A D)
  )))))) (S3 C B (L A C B) (L A A B) (T A A B (T C A B (S3 A C (T C A C (L C B B)) (T C A C (L B A B)) (T A A C (T C A A (L B A B))) (S4 B A (L C B B) (L A A A)
  (L C B B) (T A A A (T C B B (T C B C (T D A C (L D B A))))))))) (T A A B (T A C B (S4 A D (T A C D (T D A D (T D B A (L D B B)))) (T D A D (S4 B A (L B A A) (
  L A A A) (T A A A (L C A D)) (T D B D (T B A B (L B A D))))) (T A A D (T A C D (L D C A))) (T A A D (T A C D (L D C A)))))))
private def cert_Law23337_nd : Cert4 :=
  S2 B A (S2 A B (L A A A) (L A A A) (T A B A (L A A B))) (S2 A B (L A A A) (T A A A (L A A B)) (T A A A (L A A B))) (S3 A C (S3 C A (L A B C) (T A A C (L C A B
  )) (L C A A) (T A B C (S4 A D (L C A A) (T C A A (T A A A (L C A C))) (L C A A) (L A A D)))) (S3 C B (T A A C (L A B C)) (L A A C) (L B C A) (T A A C (S4 D B 
  (T B C A (L A A A)) (T B C A (S4 A D (T D A B (S4 D A (T A A D (L A B D)) (L A A D) (T A A D (T C C D (L B A C))) (L D A A))) (L A A D) (T D A B (S4 D C (
  T A A D (L A B A)) (L A A D) (T A A D (L D A C)) (L D A C))) (L D C B))) (L B C A) (L B C A)))) (S3 C C (T A A C (L A B C)) (T A A C (T C A B (L C C B))) (
  L A A C) (T A A C (T C A C (T C A D (L C C D))))) (S4 A B (T A A A (L A B A)) (T A A A (T B C A (S4 D A (T A D A (L A D B)) (T D B A (T A A B (T A A C (
  L A B A)))) (L D B A) (T A D A (L B C D))))) (T A A A (S4 C A (L A B A) (T A B A (L A B B)) (T C C C (L C D C)) (T A B A (T C A C (L C C A))))) (T A A A (
  T A A C (L A B C)))))
private def cert_Law23337_dg : Cert4 := S2 A B (L B A B) (L A A B) (S3 C B (L B A B) (L C C B) (L B A B) (T B A B (L D D B)))
private def cert_Law23357_nd : Cert4 :=
  S2 B A (S2 A B (L A A A) (L A A A) (T A A A (L A A B))) (S2 A B (L A A A) (T A A A (L A B A)) (T A A A (S3 B B (L A B B) (L A B C) (T A B C (L B B C)) (
  T A B C (L B B C))))) (S3 A C (T A A C (L A B A)) (S3 A B (T A A A (T A C A (L B A A))) (T A A A (L A B A)) (T A A B (L A B A)) (T A A A (S4 C B (L A B A) (
  L C A A) (L A B A) (L C A A)))) (T A A C (S3 C A (T A C A (L B C A)) (T C C C (L B C C)) (L A C A) (T C C C (L C C D)))) (S4 A D (T A A C (T A C A (L B D B)))
  (T A A C (L A B A)) (T A A C (S4 C A (T A C A (L B D B)) (T C C C (T D A A (L A C C))) (L A C A) (T C C C (T D A C (L D A D))))) (T A A C (S4 D A (L C A C) (
  T D C D (T D A A (T A D B (L A D D)))) (L A D A) (L C A C)))))
private def cert_Law23357_dg : Cert4 := S2 A B (S2 B A (L B A A) (L A B A) (T B A A (L B A C))) (L A A B) (S3 A C (L C A B) (L A A B) (L A A B) (T A A B (L D A C)))
end Certs
namespace Law12294
def Holds {M : Type} (op : M → M → M) : Prop := ∀ x y z, x = op y (op (op (op z y) x) (op x y))
theorem trivial_of_small {M : Type} [DecidableEq M] {op : M → M → M} (lim : AtMostFour M) (w : Holds op) : ∀ a b : M, a = b := trivial_of_cert (.vy) (.ap (.ap (.ap .vz .vy) .vx) (.ap .vx .vy)) cert_Law12294_nd cert_Law12294_dg (by decide +kernel) (by decide +kernel) lim w
theorem no_model {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 4) : ¬ ∃ op : Fin n → Fin n → Fin n, Holds op := no_model_of (fun _ h => trivial_of_small (finAtMostFour hi) h) lo
theorem no_model_2 : ¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G y (G (G (G z y) x) (G x y)) := no_model (by decide) (by decide)
theorem no_model_3 : ¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G y (G (G (G z y) x) (G x y)) := no_model (by decide) (by decide)
theorem no_model_4 : ¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G y (G (G (G z y) x) (G x y)) := no_model (by decide) (by decide)
theorem no_model_up_to_4 : (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G y (G (G (G z y) x) (G x y))) ∧ (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G y (G (G (G z y) x) (G x y))) ∧ (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G y (G (G (G z y) x) (G x y))) := ⟨no_model_2, no_model_3, no_model_4⟩
end Law12294
namespace Law13102
def Holds {M : Type} (op : M → M → M) : Prop := ∀ x y z, x = op y (op (op z (op x (op x z))) y)
theorem trivial_of_small {M : Type} [DecidableEq M] {op : M → M → M} (lim : AtMostFour M) (w : Holds op) : ∀ a b : M, a = b := trivial_of_cert (.vy) (.ap (.ap .vz (.ap .vx (.ap .vx .vz))) .vy) cert_Law13102_nd cert_Law13102_dg (by decide +kernel) (by decide +kernel) lim w
theorem no_model {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 4) : ¬ ∃ op : Fin n → Fin n → Fin n, Holds op := no_model_of (fun _ h => trivial_of_small (finAtMostFour hi) h) lo
theorem no_model_2 : ¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G y (G (G z (G x (G x z))) y) := no_model (by decide) (by decide)
theorem no_model_3 : ¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G y (G (G z (G x (G x z))) y) := no_model (by decide) (by decide)
theorem no_model_4 : ¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G y (G (G z (G x (G x z))) y) := no_model (by decide) (by decide)
theorem no_model_up_to_4 : (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G y (G (G z (G x (G x z))) y)) ∧ (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G y (G (G z (G x (G x z))) y)) ∧ (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G y (G (G z (G x (G x z))) y)) := ⟨no_model_2, no_model_3, no_model_4⟩
end Law13102
namespace Law17260
def Holds {M : Type} (op : M → M → M) : Prop := ∀ x y z, x = op (op y x) (op z (op x (op z z)))
theorem trivial_of_small {M : Type} [DecidableEq M] {op : M → M → M} (lim : AtMostFour M) (w : Holds op) : ∀ a b : M, a = b := trivial_of_cert (.ap .vy .vx) (.ap .vz (.ap .vx (.ap .vz .vz))) cert_Law17260_nd cert_dg_common (by decide +kernel) (by decide +kernel) lim w
theorem no_model {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 4) : ¬ ∃ op : Fin n → Fin n → Fin n, Holds op := no_model_of (fun _ h => trivial_of_small (finAtMostFour hi) h) lo
theorem no_model_2 : ¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y x) (G z (G x (G z z))) := no_model (by decide) (by decide)
theorem no_model_3 : ¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y x) (G z (G x (G z z))) := no_model (by decide) (by decide)
theorem no_model_4 : ¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y x) (G z (G x (G z z))) := no_model (by decide) (by decide)
theorem no_model_up_to_4 : (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y x) (G z (G x (G z z)))) ∧ (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y x) (G z (G x (G z z)))) ∧ (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y x) (G z (G x (G z z)))) := ⟨no_model_2, no_model_3, no_model_4⟩
end Law17260
namespace Law17286
def Holds {M : Type} (op : M → M → M) : Prop := ∀ x y z, x = op (op y x) (op z (op z (op x z)))
theorem trivial_of_small {M : Type} [DecidableEq M] {op : M → M → M} (lim : AtMostFour M) (w : Holds op) : ∀ a b : M, a = b := trivial_of_cert (.ap .vy .vx) (.ap .vz (.ap .vz (.ap .vx .vz))) cert_Law17286_nd cert_dg_common (by decide +kernel) (by decide +kernel) lim w
theorem no_model {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 4) : ¬ ∃ op : Fin n → Fin n → Fin n, Holds op := no_model_of (fun _ h => trivial_of_small (finAtMostFour hi) h) lo
theorem no_model_2 : ¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y x) (G z (G z (G x z))) := no_model (by decide) (by decide)
theorem no_model_3 : ¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y x) (G z (G z (G x z))) := no_model (by decide) (by decide)
theorem no_model_4 : ¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y x) (G z (G z (G x z))) := no_model (by decide) (by decide)
theorem no_model_up_to_4 : (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y x) (G z (G z (G x z)))) ∧ (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y x) (G z (G z (G x z)))) ∧ (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y x) (G z (G z (G x z)))) := ⟨no_model_2, no_model_3, no_model_4⟩
end Law17286
namespace Law20911
def Holds {M : Type} (op : M → M → M) : Prop := ∀ x y z, x = op (op y y) (op (op (op z x) x) z)
theorem trivial_of_small {M : Type} [DecidableEq M] {op : M → M → M} (lim : AtMostFour M) (w : Holds op) : ∀ a b : M, a = b := trivial_of_cert (.ap .vy .vy) (.ap (.ap (.ap .vz .vx) .vx) .vz) cert_Law20911_nd cert_Law20911_dg (by decide +kernel) (by decide +kernel) lim w
theorem no_model {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 4) : ¬ ∃ op : Fin n → Fin n → Fin n, Holds op := no_model_of (fun _ h => trivial_of_small (finAtMostFour hi) h) lo
theorem no_model_2 : ¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y y) (G (G (G z x) x) z) := no_model (by decide) (by decide)
theorem no_model_3 : ¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y y) (G (G (G z x) x) z) := no_model (by decide) (by decide)
theorem no_model_4 : ¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y y) (G (G (G z x) x) z) := no_model (by decide) (by decide)
theorem no_model_up_to_4 : (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y y) (G (G (G z x) x) z)) ∧ (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y y) (G (G (G z x) x) z)) ∧ (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y y) (G (G (G z x) x) z)) := ⟨no_model_2, no_model_3, no_model_4⟩
end Law20911
namespace Law21714
def Holds {M : Type} (op : M → M → M) : Prop := ∀ x y z, x = op (op y (op y x)) (op x (op x z))
theorem trivial_of_small {M : Type} [DecidableEq M] {op : M → M → M} (lim : AtMostFour M) (w : Holds op) : ∀ a b : M, a = b := trivial_of_cert (.ap .vy (.ap .vy .vx)) (.ap .vx (.ap .vx .vz)) cert_Law21714_nd cert_Law21714_dg (by decide +kernel) (by decide +kernel) lim w
theorem no_model {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 4) : ¬ ∃ op : Fin n → Fin n → Fin n, Holds op := no_model_of (fun _ h => trivial_of_small (finAtMostFour hi) h) lo
theorem no_model_2 : ¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y (G y x)) (G x (G x z)) := no_model (by decide) (by decide)
theorem no_model_3 : ¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y (G y x)) (G x (G x z)) := no_model (by decide) (by decide)
theorem no_model_4 : ¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y (G y x)) (G x (G x z)) := no_model (by decide) (by decide)
theorem no_model_up_to_4 : (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y (G y x)) (G x (G x z))) ∧ (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y (G y x)) (G x (G x z))) ∧ (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y (G y x)) (G x (G x z))) := ⟨no_model_2, no_model_3, no_model_4⟩
end Law21714
namespace Law21864
def Holds {M : Type} (op : M → M → M) : Prop := ∀ x y z, x = op (op y (op z x)) (op x (op x y))
theorem trivial_of_small {M : Type} [DecidableEq M] {op : M → M → M} (lim : AtMostFour M) (w : Holds op) : ∀ a b : M, a = b := trivial_of_cert (.ap .vy (.ap .vz .vx)) (.ap .vx (.ap .vx .vy)) cert_Law21864_nd cert_Law21864_dg (by decide +kernel) (by decide +kernel) lim w
theorem no_model {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 4) : ¬ ∃ op : Fin n → Fin n → Fin n, Holds op := no_model_of (fun _ h => trivial_of_small (finAtMostFour hi) h) lo
theorem no_model_2 : ¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y (G z x)) (G x (G x y)) := no_model (by decide) (by decide)
theorem no_model_3 : ¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y (G z x)) (G x (G x y)) := no_model (by decide) (by decide)
theorem no_model_4 : ¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y (G z x)) (G x (G x y)) := no_model (by decide) (by decide)
theorem no_model_up_to_4 : (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y (G z x)) (G x (G x y))) ∧ (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y (G z x)) (G x (G x y))) ∧ (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y (G z x)) (G x (G x y))) := ⟨no_model_2, no_model_3, no_model_4⟩
end Law21864
namespace Law21865
def Holds {M : Type} (op : M → M → M) : Prop := ∀ x y z, x = op (op y (op z x)) (op x (op x z))
theorem trivial_of_small {M : Type} [DecidableEq M] {op : M → M → M} (lim : AtMostFour M) (w : Holds op) : ∀ a b : M, a = b := trivial_of_cert (.ap .vy (.ap .vz .vx)) (.ap .vx (.ap .vx .vz)) cert_Law21865_nd cert_Law21865_dg (by decide +kernel) (by decide +kernel) lim w
theorem no_model {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 4) : ¬ ∃ op : Fin n → Fin n → Fin n, Holds op := no_model_of (fun _ h => trivial_of_small (finAtMostFour hi) h) lo
theorem no_model_2 : ¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y (G z x)) (G x (G x z)) := no_model (by decide) (by decide)
theorem no_model_3 : ¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y (G z x)) (G x (G x z)) := no_model (by decide) (by decide)
theorem no_model_4 : ¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y (G z x)) (G x (G x z)) := no_model (by decide) (by decide)
theorem no_model_up_to_4 : (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y (G z x)) (G x (G x z))) ∧ (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y (G z x)) (G x (G x z))) ∧ (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y (G z x)) (G x (G x z))) := ⟨no_model_2, no_model_3, no_model_4⟩
end Law21865
namespace Law21866
def Holds {M : Type} (op : M → M → M) : Prop := ∀ x y z w, x = op (op y (op z x)) (op x (op x w))
theorem law21865_of_law21866 {M : Type} {op : M → M → M} (h : Holds op) : Law21865.Holds op := fun x y z => h x y z z
theorem no_model {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 4) : ¬ ∃ op : Fin n → Fin n → Fin n, Holds op := fun ⟨op, h⟩ => Law21865.no_model lo hi ⟨op, law21865_of_law21866 h⟩
theorem no_model_2 : ¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z w : Fin 2, x = G (G y (G z x)) (G x (G x w)) := no_model (by decide) (by decide)
theorem no_model_3 : ¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z w : Fin 3, x = G (G y (G z x)) (G x (G x w)) := no_model (by decide) (by decide)
theorem no_model_4 : ¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z w : Fin 4, x = G (G y (G z x)) (G x (G x w)) := no_model (by decide) (by decide)
theorem no_model_up_to_4 : (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z w : Fin 2, x = G (G y (G z x)) (G x (G x w))) ∧ (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z w : Fin 3, x = G (G y (G z x)) (G x (G x w))) ∧ (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z w : Fin 4, x = G (G y (G z x)) (G x (G x w))) := ⟨no_model_2, no_model_3, no_model_4⟩
end Law21866
namespace Law22446
def Holds {M : Type} (op : M → M → M) : Prop := ∀ x y z, x = op (op y (op x x)) (op (op x z) z)
theorem trivial_of_small {M : Type} [DecidableEq M] {op : M → M → M} (lim : AtMostFour M) (w : Holds op) : ∀ a b : M, a = b := trivial_of_cert (.ap .vy (.ap .vx .vx)) (.ap (.ap .vx .vz) .vz) cert_Law22446_nd cert_dg_common (by decide +kernel) (by decide +kernel) lim w
theorem no_model {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 4) : ¬ ∃ op : Fin n → Fin n → Fin n, Holds op := no_model_of (fun _ h => trivial_of_small (finAtMostFour hi) h) lo
theorem no_model_2 : ¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y (G x x)) (G (G x z) z) := no_model (by decide) (by decide)
theorem no_model_3 : ¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y (G x x)) (G (G x z) z) := no_model (by decide) (by decide)
theorem no_model_4 : ¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y (G x x)) (G (G x z) z) := no_model (by decide) (by decide)
theorem no_model_up_to_4 : (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G y (G x x)) (G (G x z) z)) ∧ (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G y (G x x)) (G (G x z) z)) ∧ (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G y (G x x)) (G (G x z) z)) := ⟨no_model_2, no_model_3, no_model_4⟩
end Law22446
namespace Law23337
def Holds {M : Type} (op : M → M → M) : Prop := ∀ x y z, x = op (op (op y x) x) (op z (op x z))
theorem trivial_of_small {M : Type} [DecidableEq M] {op : M → M → M} (lim : AtMostFour M) (w : Holds op) : ∀ a b : M, a = b := trivial_of_cert (.ap (.ap .vy .vx) .vx) (.ap .vz (.ap .vx .vz)) cert_Law23337_nd cert_Law23337_dg (by decide +kernel) (by decide +kernel) lim w
theorem no_model {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 4) : ¬ ∃ op : Fin n → Fin n → Fin n, Holds op := no_model_of (fun _ h => trivial_of_small (finAtMostFour hi) h) lo
theorem no_model_2 : ¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G (G y x) x) (G z (G x z)) := no_model (by decide) (by decide)
theorem no_model_3 : ¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G (G y x) x) (G z (G x z)) := no_model (by decide) (by decide)
theorem no_model_4 : ¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G (G y x) x) (G z (G x z)) := no_model (by decide) (by decide)
theorem no_model_up_to_4 : (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G (G y x) x) (G z (G x z))) ∧ (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G (G y x) x) (G z (G x z))) ∧ (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G (G y x) x) (G z (G x z))) := ⟨no_model_2, no_model_3, no_model_4⟩
end Law23337
namespace Law23357
def Holds {M : Type} (op : M → M → M) : Prop := ∀ x y z, x = op (op (op y x) y) (op x (op y z))
theorem trivial_of_small {M : Type} [DecidableEq M] {op : M → M → M} (lim : AtMostFour M) (w : Holds op) : ∀ a b : M, a = b := trivial_of_cert (.ap (.ap .vy .vx) .vy) (.ap .vx (.ap .vy .vz)) cert_Law23357_nd cert_Law23357_dg (by decide +kernel) (by decide +kernel) lim w
theorem no_model {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 4) : ¬ ∃ op : Fin n → Fin n → Fin n, Holds op := no_model_of (fun _ h => trivial_of_small (finAtMostFour hi) h) lo
theorem no_model_2 : ¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G (G y x) y) (G x (G y z)) := no_model (by decide) (by decide)
theorem no_model_3 : ¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G (G y x) y) (G x (G y z)) := no_model (by decide) (by decide)
theorem no_model_4 : ¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G (G y x) y) (G x (G y z)) := no_model (by decide) (by decide)
theorem no_model_up_to_4 : (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y z : Fin 2, x = G (G (G y x) y) (G x (G y z))) ∧ (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y z : Fin 3, x = G (G (G y x) y) (G x (G y z))) ∧ (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y z : Fin 4, x = G (G (G y x) y) (G x (G y z))) := ⟨no_model_2, no_model_3, no_model_4⟩
end Law23357
theorem law20911_squares_constant {M : Type} (op : M → M → M)
    (h : ∀ x y z : M, x = op (op y y) (op (op (op z x) x) z)) : ∀ x y : M, op x x = op y y :=
  have l1 : ∀ x y z : M, op (op x x) (op y (op (op (op z y) y) z)) = op (op (op z y) y) z := fun x y z =>
    (congrArg (fun t => op (op x x) (op t (op (op (op z y) y) z))) (h y (op (op (op z y) y) z) z)).trans (h (op (op (op z y) y) z) x (op (op (op z y) y) z)).symm
  have l2 : ∀ x y z : M, op (op x x) (op y y) = op (op (op z (op y y)) (op y y)) z := fun x y z => (congrArg (fun t => op (op x x) t) (h (op y y) y z)).trans (l1 x (op y y) z)
  have l3 : ∀ x y z : M, op (op x x) (op (op y y) (op z z)) = op z z := fun x y z => (congrArg (fun t => op (op x x) t) (l2 y z x)).trans (h (op z z) x x).symm
  have l5 : ∀ x y : M, op (op x x) (op y y) = op (op y y) (op y y) := fun x y => (congrArg (fun t => op (op x x) t) (l3 x y y).symm).trans (l3 x x (op y y))
  have l10 : ∀ x y : M, op (op (op x (op y y)) (op y y)) x = op (op y y) (op y y) := fun x y => (l2 x y x).symm.trans (l5 x y)
  have l16 : ∀ x y : M, op x x = op y y := fun x y =>
    ((((l3 x (op y y) x).symm.trans (congrArg (fun t => op (op x x) (op t (op x x))) (l5 (op y y) y).symm)).trans
      (congrArg (fun t => op (op x x) (op (op t (op y y)) (op x x))) (l10 x y).symm)).trans
      (congrArg (fun t => op (op x x) (op (op t (op y y)) (op x x))) (l2 x y x).symm)).trans (h (op y y) x (op x x)).symm
  fun x y => (l16 y x).symm

theorem law13102_cube_left {M : Type} (op : M → M → M)
    (h : ∀ x y z : M, x = op y (op (op z (op x (op x z))) y)) : ∀ x : M, x = op (op x x) x :=
  have l1 : ∀ x y z w : M, op (op (op x (op y (op y x))) (op z (op w (op w z)))) y = w := fun x y z w =>
    (congrArg (fun t => op (op (op x (op y (op y x))) (op z (op w (op w z)))) t) (h y (op z (op w (op w z))) x)).trans (h w (op (op x (op y (op y x))) (op z (op w (op w z)))) z).symm
  have l14 : ∀ x y z w u : M, op x (op (op y (op (op (op z (op y (op y z))) (op w (op u (op u w)))) u)) x) = op (op z (op y (op y z))) (op w (op u (op u w))) := fun x y z w u =>
    (congrArg (fun t => op x (op (op y (op (op (op z (op y (op y z))) (op w (op u (op u w)))) t)) x)) (l1 z y w u).symm).trans (h (op (op z (op y (op y z))) (op w (op u (op u w)))) x y).symm
  have l15 : ∀ x y z w : M, op x (op (op y y) x) = op (op z (op y (op y z))) (op w (op y (op y w))) := fun x y z w => (congrArg (fun t => op x (op (op y t) x)) (l1 z y w y).symm).trans (l14 x y z w y)
  have l16 : ∀ x y : M, op (op x (op (op y y) x)) y = y := fun x y => (congrArg (fun t => op t y) (l15 x y x x)).trans (l1 x y x y)
  have l26 : ∀ x y z w : M, op (op x (op y (op y x))) (op z (op y (op y z))) = op w (op (op y y) w) := fun x y z w => (l15 (op y (op y (op y y))) y x z).symm.trans (l15 w y y (op y y)).symm
  have l27 : ∀ x y z : M, op x (op (op y y) x) = op z (op (op y y) z) := fun x y z => (l15 x y x x).trans (l26 x y x z)
  have l50 : ∀ x y z : M, op x x = op y (op (op (op z (op x (op x z))) (op z (op x (op x z)))) y) := fun x y z => (congrArg (fun t => op x t) (l1 z x z x).symm).trans (l27 x (op z (op x (op x z))) y)
  have l51 : ∀ x y z : M, op x (op (op y (op (op z z) y)) x) = op z z := fun x y z => (congrArg (fun t => op x (op t x)) (l15 y z x x)).trans (l50 z x x).symm
  have l53 : ∀ x y z w : M, op (op (op x (op y (op y x))) (op z (op (op w w) z))) y = op w w := fun x y z w =>
    (congrArg (fun t => op (op (op x (op y (op y x))) (op z (op (op w w) z))) t) (h y (op z (op (op w w) z)) x)).trans (l51 (op (op x (op y (op y x))) (op z (op (op w w) z))) z w)
  have l54 : ∀ x : M, op (op x x) (op x x) = op x x := fun x =>
    (congrArg (fun t => op t (op x x)) (l51 (op (op x x) (op (op x x) (op (op x x) (op x x)))) (op x x) x).symm).trans (l53 (op x x) (op x x) (op (op x x) (op (op x x) (op x x))) x)
  have l55 : ∀ x : M, op (op x x) x = x := fun x => ((congrArg (fun t => op t x) (l54 x).symm).trans (congrArg (fun t => op (op (op x x) t) x) (l54 x).symm)).trans (l16 (op x x) x)
  fun x => (l55 x).symm

end Crystal.Order5.SmallModelExclusion
