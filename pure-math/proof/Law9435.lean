set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option autoImplicit false

/-!
# A smallest nontrivial model of an order-five identity (Law 9435)

Copyright (c) 2026 Natsuki Yamaguchi
Website: https://copull.ai
Repository: https://github.com/copull-ai/proofs
SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0

Law 9435 denotes `x = y · ((y · x) · (x · (x · y)))`. The lower bound applies to
any carrier `M` with `[DecidableEq M]` and `AtMostSix M`, using left-cancellation
and an axiom-free symbolic refutation-tree verifier. The upper bound is a 7-element model.
-/

namespace Crystal.Order5.Law9435

def Holds {M : Type} (op : M → M → M) : Prop :=
  ∀ x y, x = op y (op (op y x) (op x (op x y)))

/-- In a carrier of this size any list of seven distinct elements is impossible. -/
def AtMostSix (M : Type) : Prop :=
  ∀ a b c d e f g : M,
    b ≠ a → c ≠ a → c ≠ b → d ≠ a → d ≠ b → d ≠ c →
    e ≠ a → e ≠ b → e ≠ c → e ≠ d → f ≠ a → f ≠ b → f ≠ c → f ≠ d → f ≠ e →
    g ≠ a → g ≠ b → g ≠ c → g ≠ d → g ≠ e → g ≠ f → False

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
private def shrinkList (k a : Nat) : List Nat → List Nat | [] => [] | x :: xs => shrink k a x :: shrinkList k a xs
private def AllLt (k : Nat) : List Nat → Prop | [] => True | x :: xs => x < k ∧ AllLt k xs
private def AllNe (a : Nat) : List Nat → Prop | [] => True | x :: xs => x ≠ a ∧ AllNe a xs
private def PairwiseNe : List Nat → Prop | [] => True | x :: xs => AllNe x xs ∧ PairwiseNe xs
private theorem shrinkList_len (k a : Nat) : ∀ xs, (shrinkList k a xs).length = xs.length | [] => rfl | _ :: xs => congrArg Nat.succ (shrinkList_len k a xs)
private theorem allLt_shrink {k a : Nat} (ha : a ≤ k) : ∀ {xs}, AllLt (k + 1) xs → AllNe a xs → AllLt k (shrinkList k a xs)
  | [], _, _ => trivial | _ :: _, ⟨hx, hxs⟩, ⟨hna, hnas⟩ => ⟨smaller ha (Nat.le_of_lt_succ hx) hna, allLt_shrink ha hxs hnas⟩
private theorem allNe_shrink {k a y : Nat} (hy : y ≠ a) : ∀ {xs}, AllNe a xs → AllNe y xs → AllNe (shrink k a y) (shrinkList k a xs)
  | [], _, _ => trivial | _ :: _, ⟨hxa, hxas⟩, ⟨hxy, hxys⟩ => ⟨stillApart hxa hy hxy, allNe_shrink hy hxas hxys⟩
private theorem pairwise_shrink {k a : Nat} : ∀ {xs}, AllNe a xs → PairwiseNe xs → PairwiseNe (shrinkList k a xs)
  | [], _, _ => trivial | _ :: _, ⟨hxa, hxas⟩, ⟨hxy, hpw⟩ => ⟨allNe_shrink hxa hxas hxy, pairwise_shrink hxas hpw⟩
private theorem no_more : ∀ (k : Nat) (xs : List Nat), AllLt k xs → PairwiseNe xs → k < xs.length → False
  | 0, [], _, _, hlen => Nat.not_lt_zero _ hlen | 0, _ :: _, ⟨hx, _⟩, _, _ => Nat.not_lt_zero _ hx
  | _ + 1, [], _, _, hlen => Nat.not_lt_zero _ hlen
  | k + 1, a :: rest, ⟨ha, hrest⟩, ⟨hne, hpw⟩, hlen =>
    no_more k (shrinkList k a rest) (allLt_shrink (Nat.le_of_lt_succ ha) hrest hne) (pairwise_shrink hne hpw) ((shrinkList_len k a rest).symm ▸ Nat.lt_of_succ_lt_succ hlen)
theorem finAtMostSix {n : Nat} (hn : n ≤ 6) : AtMostSix (Fin n) :=
  fun a b c d e f g ba ca cb da db dc ea eb ec ed fa fb fc fd fe ga gb gc gd ge gf =>
    no_more 6 [a.val, b.val, c.val, d.val, e.val, f.val, g.val]
      ⟨Nat.lt_of_lt_of_le a.isLt hn, Nat.lt_of_lt_of_le b.isLt hn, Nat.lt_of_lt_of_le c.isLt hn, Nat.lt_of_lt_of_le d.isLt hn,
       Nat.lt_of_lt_of_le e.isLt hn, Nat.lt_of_lt_of_le f.isLt hn, Nat.lt_of_lt_of_le g.isLt hn, trivial⟩
      ⟨⟨fun h => ba (Fin.ext h), fun h => ca (Fin.ext h), fun h => da (Fin.ext h), fun h => ea (Fin.ext h), fun h => fa (Fin.ext h), fun h => ga (Fin.ext h), trivial⟩,
       ⟨fun h => cb (Fin.ext h), fun h => db (Fin.ext h), fun h => eb (Fin.ext h), fun h => fb (Fin.ext h), fun h => gb (Fin.ext h), trivial⟩,
       ⟨fun h => dc (Fin.ext h), fun h => ec (Fin.ext h), fun h => fc (Fin.ext h), fun h => gc (Fin.ext h), trivial⟩,
       ⟨fun h => ed (Fin.ext h), fun h => fd (Fin.ext h), fun h => gd (Fin.ext h), trivial⟩,
       ⟨fun h => fe (Fin.ext h), fun h => ge (Fin.ext h), trivial⟩, ⟨fun h => gf (Fin.ext h), trivial⟩, ⟨trivial, trivial⟩⟩ (Nat.lt_succ_self 6)

private theorem twoSided {M : Type} [DecidableEq M] (h : AtMostSix M) (L R : M → M) (H : ∀ x, L (R x) = x) (v : M) : R (L v) = v :=
  Decidable.byContradiction fun hn =>
    have off : ∀ t, R t ≠ v := fun t e => hn (((congrArg (fun z => R (L z)) e.symm).trans (congrArg R (H t))).trans e)
    have step : ∀ {x y}, x ≠ y → R x ≠ R y := fun d e => d ((H _).symm.trans ((congrArg L e).trans (H _)))
    h v (R v) (R (R v)) (R (R (R v))) (R (R (R (R v)))) (R (R (R (R (R v))))) (R (R (R (R (R (R v))))))
      (off _) (off _) (step (off _)) (off _) (step (off _)) (step (step (off _))) (off _) (step (off _)) (step (step (off _))) (step (step (step (off _))))
      (off _) (step (off _)) (step (step (off _))) (step (step (step (off _)))) (step (step (step (step (off _)))))
      (off _) (step (off _)) (step (step (off _))) (step (step (step (off _)))) (step (step (step (step (off _))))) (step (step (step (step (step (off _))))))

private structure Facts {M : Type} (op : M → M → M) : Prop where
  law : Holds op
  inj : ∀ {y x z}, op y x = op y z → x = z
  six : AtMostSix M
private theorem factsOf {M : Type} [DecidableEq M] {op : M → M → M} (h : AtMostSix M) (H : Holds op) : Facts op :=
  let R (y x : M) := op (op y x) (op x (op x y))
  have inv (y : M) := twoSided h (op y) (R y) (fun x => (H x y).symm)
  ⟨H, fun e => (inv _ _).symm.trans ((congrArg (R _) e).trans (inv _ _)), h⟩
private theorem nextD {M : Type} {op : M → M → M} {x y a b u d : M} (w : Facts op) (yu : op y x = u) (xa : op x y = a) (xb : op x a = b) (ud : op u b = d) : op y d = x := by
  have h := (w.law x y).symm; rw [yu, xa, xb, ud] at h; exact h
private theorem nextB {M : Type} {op : M → M → M} {x y a b u d : M} (w : Facts op) (yu : op y x = u) (xa : op x y = a) (xb : op x a = b) (yd : op y d = x) : op u b = d := w.inj ((nextD w yu xa xb rfl).trans yd.symm)
private theorem nextA {M : Type} {op : M → M → M} {x y a b u d : M} (w : Facts op) (yu : op y x = u) (yd : op y d = x) (ud : op u b = d) (xa : op x y = a) : op x a = b := w.inj ((nextB w yu xa rfl yd).trans ud.symm)
private theorem nextX {M : Type} {op : M → M → M} {x y a b u d : M} (w : Facts op) (yu : op y x = u) (yd : op y d = x) (ud : op u b = d) (xb : op x a = b) : op x y = a := w.inj ((nextA w yu yd ud rfl).trans xb.symm)
private theorem fixed {M : Type} {op : M → M → M} {x y : M} (w : Facts op) (diag : ∀ t, op t t = t) (e : y ≠ x) (h : op y x = x) : False :=
  e (w.inj (w.inj ((w.inj ((nextB w h rfl rfl h : op x (op x (op x y)) = x).trans (diag x).symm)).trans (diag x).symm) |>.trans (diag x).symm))

private inductive Idx6 | A | B | C | D | E | F
private inductive Cell6 | u | v (x : Idx6)
private inductive Triple6 | none | some (p q r : Idx6)
private inductive Row6 | mk (c0 c1 c2 c3 c4 c5 : Cell6)
private inductive Tab6 | mk (r0 r1 r2 r3 r4 r5 : Row6)
private inductive K6 | k2 | k3 | k4 | k5 | k6
private inductive Step6 | s0 | s1 | s2 | s3 | s4 | s5 | sf
private inductive Mode6 | main | split (p q : Idx6) (st : Step6)
private inductive Rule6 | P (x y : Idx6) | Q (x y d : Idx6) | U (x y d b : Idx6) | V (x y d b a : Idx6)
private inductive Cert6 | K (r : Rule6) | T (r : Rule6) (k : Cert6) | W (p q : Idx6) (body : Cert6) | Y (ch rest : Cert6) | N (cf : Cert6) | Z

private def Idx6.beq (x y : Idx6) : Bool := match x with
  | .A => match y with | .A => true | .B => false | .C => false | .D => false | .E => false | .F => false
  | .B => match y with | .A => false | .B => true | .C => false | .D => false | .E => false | .F => false
  | .C => match y with | .A => false | .B => false | .C => true | .D => false | .E => false | .F => false
  | .D => match y with | .A => false | .B => false | .C => false | .D => true | .E => false | .F => false
  | .E => match y with | .A => false | .B => false | .C => false | .D => false | .E => true | .F => false
  | .F => match y with | .A => false | .B => false | .C => false | .D => false | .E => false | .F => true
private def active6 (k : K6) (i : Idx6) : Bool := match k with
  | .k2 => match i with | .A => true | .B => true | .C => false | .D => false | .E => false | .F => false
  | .k3 => match i with | .A => true | .B => true | .C => true | .D => false | .E => false | .F => false
  | .k4 => match i with | .A => true | .B => true | .C => true | .D => true | .E => false | .F => false
  | .k5 => match i with | .A => true | .B => true | .C => true | .D => true | .E => true | .F => false
  | .k6 => true
private def K6.succ : K6 → K6 | .k2 => .k3 | .k3 => .k4 | .k4 => .k5 | .k5 => .k6 | .k6 => .k6
private def freshIdx6 : K6 → Idx6 | .k2 => .C | .k3 => .D | .k4 => .E | .k5 => .F | .k6 => .F
private def Row6.get (r : Row6) (j : Idx6) : Cell6 := match r with | .mk c0 c1 c2 c3 c4 c5 => match j with | .A => c0 | .B => c1 | .C => c2 | .D => c3 | .E => c4 | .F => c5
private def Row6.set (r : Row6) (j : Idx6) (x : Cell6) : Row6 := match r with | .mk c0 c1 c2 c3 c4 c5 => match j with
  | .A => .mk x c1 c2 c3 c4 c5 | .B => .mk c0 x c2 c3 c4 c5 | .C => .mk c0 c1 x c3 c4 c5
  | .D => .mk c0 c1 c2 x c4 c5 | .E => .mk c0 c1 c2 c3 x c5 | .F => .mk c0 c1 c2 c3 c4 x
private def Tab6.row (t : Tab6) (i : Idx6) : Row6 := match t with | .mk r0 r1 r2 r3 r4 r5 => match i with | .A => r0 | .B => r1 | .C => r2 | .D => r3 | .E => r4 | .F => r5
private def Tab6.get (t : Tab6) (i j : Idx6) : Cell6 := (t.row i).get j
private def Tab6.set (t : Tab6) (i j x : Idx6) : Tab6 := match t with | .mk r0 r1 r2 r3 r4 r5 => match i with
  | .A => .mk (r0.set j (.v x)) r1 r2 r3 r4 r5 | .B => .mk r0 (r1.set j (.v x)) r2 r3 r4 r5 | .C => .mk r0 r1 (r2.set j (.v x)) r3 r4 r5
  | .D => .mk r0 r1 r2 (r3.set j (.v x)) r4 r5 | .E => .mk r0 r1 r2 r3 (r4.set j (.v x)) r5 | .F => .mk r0 r1 r2 r3 r4 (r5.set j (.v x))
private def emptyTab6 : Tab6 := let r := Row6.mk .u .u .u .u .u .u; .mk r r r r r r
private def initNd6 : Tab6 := emptyTab6.set .A .A .B
private def initDg6 : Tab6 := (emptyTab6.set .A .A .A).set .B .B .B
private def addDiag6 (diag : Bool) (i : Idx6) (t : Tab6) : Tab6 := match diag with | true => t.set i i i | false => t
private def cellIs6 (c : Cell6) (x : Idx6) : Bool := match c with | .u => false | .v y => y.beq x
private def rowHasOther6 (row : Row6) (q r : Idx6) : Bool := match row with | .mk c0 c1 c2 c3 c4 c5 => match q with
  | .A => cellIs6 c1 r || cellIs6 c2 r || cellIs6 c3 r || cellIs6 c4 r || cellIs6 c5 r
  | .B => cellIs6 c0 r || cellIs6 c2 r || cellIs6 c3 r || cellIs6 c4 r || cellIs6 c5 r
  | .C => cellIs6 c0 r || cellIs6 c1 r || cellIs6 c3 r || cellIs6 c4 r || cellIs6 c5 r
  | .D => cellIs6 c0 r || cellIs6 c1 r || cellIs6 c2 r || cellIs6 c4 r || cellIs6 c5 r
  | .E => cellIs6 c0 r || cellIs6 c1 r || cellIs6 c2 r || cellIs6 c3 r || cellIs6 c5 r
  | .F => cellIs6 c0 r || cellIs6 c1 r || cellIs6 c2 r || cellIs6 c3 r || cellIs6 c4 r
private def conflictsRow6 (diag : Bool) (row : Row6) (p q r : Idx6) : Bool :=
  (diag && !p.beq q && r.beq q) || (match row.get q with | .u => false | .v w => !w.beq r) || rowHasOther6 row q r
private def bindC (c : Cell6) (f : Idx6 → Triple6) : Triple6 := match c with | .u => .none | .v x => f x
private def guardT (b : Bool) (x : Triple6) : Triple6 := match b with | false => .none | true => x
private def evalRule6 (k : K6) (t : Tab6) : Rule6 → Triple6
  | .P x y => guardT (active6 k x && active6 k y) (bindC (t.get y x) fun u => bindC (t.get x y) fun a => bindC (t.get x a) fun b => bindC (t.get u b) fun d => .some y d x)
  | .Q x y d => guardT (active6 k x && active6 k y && active6 k d && cellIs6 (t.get y d) x) (bindC (t.get y x) fun u => bindC (t.get x y) fun a => bindC (t.get x a) fun b => .some u b d)
  | .U x y d b => guardT (active6 k x && active6 k y && active6 k d && active6 k b && cellIs6 (t.get y d) x) (bindC (t.get y x) fun u => guardT (cellIs6 (t.get u b) d) (bindC (t.get x y) fun a => .some x a b))
  | .V x y d b a => guardT (active6 k x && active6 k y && active6 k d && active6 k b && active6 k a && cellIs6 (t.get y d) x && cellIs6 (t.get x a) b) (bindC (t.get y x) fun u => guardT (cellIs6 (t.get u b) d) (.some x y a))
private def nextFree6 (diag : Bool) (k : K6) (row : Row6) (p q : Idx6) (st : Step6) : Step6 :=
  let ok (r : Idx6) := active6 k r && !conflictsRow6 diag row p q r
  let f5 := match ok .F with | true => .s5 | false => .sf; let f4 := match ok .E with | true => .s4 | false => f5
  let f3 := match ok .D with | true => .s3 | false => f4; let f2 := match ok .C with | true => .s2 | false => f3
  let f1 := match ok .B with | true => .s1 | false => f2; let f0 := match ok .A with | true => .s0 | false => f1
  match st with | .s0 => f0 | .s1 => f1 | .s2 => f2 | .s3 => f3 | .s4 => f4 | .s5 => f5 | .sf => .sf
private def check6 (diag : Bool) (k : K6) (t : Tab6) (m : Mode6) : Cert6 → Bool
  | .K rl => match m with | .main => (match evalRule6 k t rl with | .none => false | .some p q r => conflictsRow6 diag (t.row p) p q r) | .split _ _ _ => false
  | .T rl next => match m with | .main => (match evalRule6 k t rl with | .none => false | .some p q r => check6 diag k (t.set p q r) .main next) | .split _ _ _ => false
  | .W p q body => match m with | .main => active6 k p && active6 k q && check6 diag k t (.split p q .s0) body | .split _ _ _ => false
  | .Y ch rest => match m with
    | .main => false | .split p q st => match nextFree6 diag k (t.row p) p q st with
      | .s0 => check6 diag k (t.set p q .A) .main ch && check6 diag k t (.split p q .s1) rest | .s1 => check6 diag k (t.set p q .B) .main ch && check6 diag k t (.split p q .s2) rest
      | .s2 => check6 diag k (t.set p q .C) .main ch && check6 diag k t (.split p q .s3) rest | .s3 => check6 diag k (t.set p q .D) .main ch && check6 diag k t (.split p q .s4) rest
      | .s4 => check6 diag k (t.set p q .E) .main ch && check6 diag k t (.split p q .s5) rest | .s5 => check6 diag k (t.set p q .F) .main ch && check6 diag k t (.split p q .sf) rest | .sf => false
  | .N cf => match m with
    | .main => false | .split p q st => match nextFree6 diag k (t.row p) p q st with
      | .sf => match k with
        | .k6 => false | .k2 => check6 diag .k3 (addDiag6 diag .C (t.set p q .C)) .main cf | .k3 => check6 diag .k4 (addDiag6 diag .D (t.set p q .D)) .main cf
        | .k4 => check6 diag .k5 (addDiag6 diag .E (t.set p q .E)) .main cf | .k5 => check6 diag .k6 (addDiag6 diag .F (t.set p q .F)) .main cf
      | .s0 => false | .s1 => false | .s2 => false | .s3 => false | .s4 => false | .s5 => false
  | .Z => match m with
    | .main => false | .split p q st => match nextFree6 diag k (t.row p) p q st with
      | .sf => match k with | .k6 => true | .k2 => false | .k3 => false | .k4 => false | .k5 => false
      | .s0 => false | .s1 => false | .s2 => false | .s3 => false | .s4 => false | .s5 => false

private def isVal6 : Cell6 → Prop | .u => False | .v _ => True
private theorem cell6_u_ne {x : Idx6} (h : Cell6.u = Cell6.v x) : False := Eq.mp (congrArg isVal6 h.symm) trivial
private theorem cell6_inj {x y : Idx6} (h : Cell6.v x = Cell6.v y) : x = y := congrArg (fun | Cell6.u => x | Cell6.v z => z) h
private def isSome6 : Triple6 → Prop | .none => False | .some _ _ _ => True
private theorem triple6_none_ne {p q r : Idx6} (h : Triple6.none = Triple6.some p q r) : False := Eq.mp (congrArg isSome6 h.symm) trivial
private theorem and_t : ∀ {x y : Bool}, (x && y) = true → x = true ∧ y = true | true, true, _ => ⟨rfl, rfl⟩ | false, _, h => Bool.noConfusion h | true, false, h => Bool.noConfusion h
private theorem or_t : ∀ {x y : Bool}, (x || y) = true → x = true ∨ y = true | true, _, _ => Or.inl rfl | false, true, _ => Or.inr rfl | false, false, h => Bool.noConfusion h
private theorem not_t : ∀ {x : Bool}, (!x) = true → x = false | false, _ => rfl | true, h => Bool.noConfusion h
private theorem idx6_beq_eq {x y : Idx6} (h : x.beq y = true) : x = y := by cases x <;> cases y <;> first | exact rfl | exact Bool.noConfusion h
private theorem cellIs6_eq : ∀ {c : Cell6} {x : Idx6}, cellIs6 c x = true → c = .v x | .u, _, h => Bool.noConfusion h | .v _, _, h => congrArg Cell6.v (idx6_beq_eq h)
private theorem bindC_some : ∀ {c : Cell6} {f : Idx6 → Triple6} {p q r : Idx6}, bindC c f = .some p q r → ∃ x, c = .v x ∧ f x = .some p q r
  | .u, _, _, _, _, h => False.elim (triple6_none_ne h) | .v x, _, _, _, _, h => ⟨x, rfl, h⟩
private theorem guardT_some : ∀ {b : Bool} {x : Triple6} {p q r : Idx6}, guardT b x = .some p q r → b = true ∧ x = .some p q r
  | false, _, _, _, _, h => False.elim (triple6_none_ne h) | true, _, _, _, _, h => ⟨rfl, h⟩
private theorem row6_get_set (r : Row6) (j b x w : Idx6) (h : (r.set j (.v x)).get b = .v w) : (b = j ∧ w = x) ∨ r.get b = .v w := by
  cases r; cases j <;> cases b <;> first | exact Or.inl ⟨rfl, (cell6_inj h).symm⟩ | exact Or.inr h
private theorem tab6_get_set (t : Tab6) (i j a b x w : Idx6) (h : (t.set i j x).get a b = .v w) : (a = i ∧ b = j ∧ w = x) ∨ t.get a b = .v w := by
  cases t; cases i <;> cases a
  all_goals first | exact Or.inr h | exact match row6_get_set _ j b x w h with | Or.inl ⟨hb, hw⟩ => Or.inl ⟨rfl, hb, hw⟩ | Or.inr hr => Or.inr hr

private def Distinct6 {M : Type} (k : K6) (e : Idx6 → M) : Prop :=
  ∀ x y : Idx6, active6 k x = true → active6 k y = true → x.beq y = false → e x ≠ e y
private structure Valid6 {M : Type} (op : M → M → M) (k : K6) (e : Idx6 → M) (t : Tab6) : Prop where
  dist : Distinct6 k e
  tok : ∀ a b r, t.get a b = .v r → active6 k a = true ∧ active6 k b = true ∧ active6 k r = true ∧ op (e a) (e b) = e r
private theorem valid6_set {M : Type} {op : M → M → M} {k : K6} {e : Idx6 → M} {t : Tab6} (hv : Valid6 op k e t)
    {p q r : Idx6} (hp : active6 k p = true) (hq : active6 k q = true) (hr : active6 k r = true) (heq : op (e p) (e q) = e r) : Valid6 op k e (t.set p q r) :=
  ⟨hv.dist, fun a b w h => match tab6_get_set t p q a b r w h with | Or.inl ⟨ha, hb, hw⟩ => ha ▸ hb ▸ hw ▸ ⟨hp, hq, hr, heq⟩ | Or.inr ho => hv.tok a b w ho⟩
private theorem valid6_addDiag {M : Type} {op : M → M → M} {diag : Bool} {k : K6} {e : Idx6 → M} {t : Tab6}
    (hdiag : diag = true → ∀ x, op x x = x) (hv : Valid6 op k e t) {i : Idx6} (hi : active6 k i = true) : Valid6 op k e (addDiag6 diag i t) :=
  match diag with | false => hv | true => valid6_set hv hi hi hi (hdiag rfl (e i))
private theorem rowHasOther6_sound (row : Row6) {q r : Idx6} (hr : rowHasOther6 row q r = true) : ∃ c : Idx6, c.beq q = false ∧ row.get c = .v r :=
  have go : ∀ (i0 i1 i2 i3 i4 : Idx6) {c0 c1 c2 c3 c4 : Cell6}, (cellIs6 c0 r || cellIs6 c1 r || cellIs6 c2 r || cellIs6 c3 r || cellIs6 c4 r) = true →
      (i0.beq q = false ∧ row.get i0 = c0) → (i1.beq q = false ∧ row.get i1 = c1) → (i2.beq q = false ∧ row.get i2 = c2) →
      (i3.beq q = false ∧ row.get i3 = c3) → (i4.beq q = false ∧ row.get i4 = c4) → ∃ c : Idx6, c.beq q = false ∧ row.get c = .v r :=
    fun _ _ _ _ _ {_ _ _ _ _} h h0 h1 h2 h3 h4 =>
      match or_t h with | Or.inr hc4 => ⟨_, h4.1, h4.2.trans (cellIs6_eq hc4)⟩ | Or.inl h => match or_t h with
        | Or.inr hc3 => ⟨_, h3.1, h3.2.trans (cellIs6_eq hc3)⟩ | Or.inl h => match or_t h with
          | Or.inr hc2 => ⟨_, h2.1, h2.2.trans (cellIs6_eq hc2)⟩ | Or.inl h => match or_t h with
            | Or.inr hc1 => ⟨_, h1.1, h1.2.trans (cellIs6_eq hc1)⟩ | Or.inl hc0 => ⟨_, h0.1, h0.2.trans (cellIs6_eq hc0)⟩
  match row, q, hr with
  | .mk _ _ _ _ _ _, .A, h => go .B .C .D .E .F h ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  | .mk _ _ _ _ _ _, .B, h => go .A .C .D .E .F h ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  | .mk _ _ _ _ _ _, .C, h => go .A .B .D .E .F h ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  | .mk _ _ _ _ _ _, .D, h => go .A .B .C .E .F h ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  | .mk _ _ _ _ _ _, .E, h => go .A .B .C .D .F h ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  | .mk _ _ _ _ _ _, .F, h => go .A .B .C .D .E h ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
private theorem conflictsRow6_sound {M : Type} {op : M → M → M} {diag : Bool} {k : K6} {e : Idx6 → M} {t : Tab6}
    (w : Facts op) (hdiag : diag = true → ∀ x, op x x = x) (hv : Valid6 op k e t) {p q r : Idx6}
    (hp : active6 k p = true) (hq : active6 k q = true) (hr : active6 k r = true)
    (hc : conflictsRow6 diag (t.row p) p q r = true) (heq : op (e p) (e q) = e r) : False := by
  unfold conflictsRow6 at hc; rcases or_t hc with h1 | hrow
  · rcases or_t h1 with hfix | hcl
    · have ⟨hd1, hrq⟩ := and_t hfix; have ⟨hdt, hpq⟩ := and_t hd1; exact fixed w (hdiag hdt) (hv.dist p q hp hq (not_t hpq)) (idx6_beq_eq hrq ▸ heq)
    · cases hg : (t.row p).get q with
      | u => rw [hg] at hcl; exact Bool.noConfusion hcl
      | v w0 => rw [hg] at hcl; dsimp only at hcl; have ⟨_, _, hw0, hpw⟩ := hv.tok p q w0 hg; exact hv.dist w0 r hw0 hr (not_t hcl) (hpw.symm.trans heq)
  · have ⟨c, hne, hpc⟩ := rowHasOther6_sound (t.row p) hrow; have ⟨_, hcact, _, hop⟩ := hv.tok p c r hpc; exact hv.dist c q hcact hq hne (w.inj (hop.trans heq.symm))
private theorem evalRule6_sound {M : Type} {op : M → M → M} {k : K6} {e : Idx6 → M} {t : Tab6}
    (w : Facts op) (hv : Valid6 op k e t) {rl : Rule6} {p q r : Idx6} (hr : evalRule6 k t rl = .some p q r) :
    active6 k p = true ∧ active6 k q = true ∧ active6 k r = true ∧ op (e p) (e q) = e r := by
  have ti : ∀ {p0 q0 r0}, Triple6.some p0 q0 r0 = Triple6.some p q r → p0 = p ∧ q0 = q ∧ r0 = r := fun h =>
    ⟨congrArg (fun | Triple6.none => p | Triple6.some a _ _ => a) h, congrArg (fun | Triple6.none => q | Triple6.some _ b _ => b) h, congrArg (fun | Triple6.none => r | Triple6.some _ _ c => c) h⟩
  cases rl with
  | P x y =>
    have ⟨ha, h1⟩ := guardT_some hr; have ⟨hx, hy⟩ := and_t ha; have ⟨u, hu, h2⟩ := bindC_some h1; have ⟨a, hxa, h3⟩ := bindC_some h2
    have ⟨b, hxb, h4⟩ := bindC_some h3; have ⟨d, hud, h5⟩ := bindC_some h4; have ⟨e1, e2, e3⟩ := ti h5; subst e1; subst e2; subst e3
    have ⟨_, _, _, eyu⟩ := hv.tok y x u hu; have ⟨_, _, _, exa⟩ := hv.tok x y a hxa; have ⟨_, _, _, exb⟩ := hv.tok x a b hxb; have ⟨_, _, hd, eud⟩ := hv.tok u b d hud; exact ⟨hy, hd, hx, nextD w eyu exa exb eud⟩
  | Q x y d =>
    have ⟨ha, h1⟩ := guardT_some hr; have ⟨h1a, hyd⟩ := and_t ha; have ⟨_, hd⟩ := and_t h1a; have ⟨u, hu, h2⟩ := bindC_some h1
    have ⟨a, hxa, h3⟩ := bindC_some h2; have ⟨b, hxb, h4⟩ := bindC_some h3; have ⟨e1, e2, e3⟩ := ti h4; subst e1; subst e2; subst e3
    have ⟨_, _, hu', eyu⟩ := hv.tok y x u hu; have ⟨_, _, _, exa⟩ := hv.tok x y a hxa; have ⟨_, _, hb', exb⟩ := hv.tok x a b hxb; have ⟨_, _, _, eyd⟩ := hv.tok y d x (cellIs6_eq hyd); exact ⟨hu', hb', hd, nextB w eyu exa exb eyd⟩
  | U x y d b =>
    have ⟨ha, h1⟩ := guardT_some hr; have ⟨h1a, hyd⟩ := and_t ha; have ⟨h2a, hb⟩ := and_t h1a; have ⟨h3a, _⟩ := and_t h2a; have ⟨hx, _⟩ := and_t h3a
    have ⟨u, hu, h2⟩ := bindC_some h1; have ⟨hud, h3⟩ := guardT_some h2; have ⟨a, hxa, h4⟩ := bindC_some h3; have ⟨e1, e2, e3⟩ := ti h4; subst e1; subst e2; subst e3
    have ⟨_, _, _, eyu⟩ := hv.tok y x u hu; have ⟨_, _, _, eyd⟩ := hv.tok y d x (cellIs6_eq hyd); have ⟨_, _, _, eud⟩ := hv.tok u b d (cellIs6_eq hud); have ⟨_, _, ha', exa⟩ := hv.tok x y a hxa; exact ⟨hx, ha', hb, nextA w eyu eyd eud exa⟩
  | V x y d b a =>
    have ⟨ha, h1⟩ := guardT_some hr; have ⟨h1a, hxb⟩ := and_t ha; have ⟨h2a, hyd⟩ := and_t h1a; have ⟨h3a, ha'⟩ := and_t h2a; have ⟨h4a, _⟩ := and_t h3a; have ⟨h5a, _⟩ := and_t h4a; have ⟨hx, hy⟩ := and_t h5a
    have ⟨u, hu, h2⟩ := bindC_some h1; have ⟨hud, h3⟩ := guardT_some h2; have ⟨e1, e2, e3⟩ := ti h3; subst e1; subst e2; subst e3
    have ⟨_, _, _, eyu⟩ := hv.tok y x u hu; have ⟨_, _, _, eyd⟩ := hv.tok y d x (cellIs6_eq hyd); have ⟨_, _, _, eud⟩ := hv.tok u b d (cellIs6_eq hud); have ⟨_, _, _, exb⟩ := hv.tok x a b (cellIs6_eq hxb); exact ⟨hx, hy, ha', nextX w eyu eyd eud exb⟩

private def before6 (i : Idx6) : Step6 → Bool
  | .s0 => false
  | .s1 => match i with | .A => true | .B => false | .C => false | .D => false | .E => false | .F => false
  | .s2 => match i with | .A => true | .B => true | .C => false | .D => false | .E => false | .F => false
  | .s3 => match i with | .A => true | .B => true | .C => true | .D => false | .E => false | .F => false
  | .s4 => match i with | .A => true | .B => true | .C => true | .D => true | .E => false | .F => false
  | .s5 => match i with | .A => true | .B => true | .C => true | .D => true | .E => true | .F => false
  | .sf => true
private def stepIdx6 : Step6 → Idx6 | .s0 => .A | .s1 => .B | .s2 => .C | .s3 => .D | .s4 => .E | .s5 => .F | .sf => .F
private theorem nextFree6_props {M : Type} {op : M → M → M} {diag : Bool} {k : K6} {e : Idx6 → M} {t : Tab6}
    (w : Facts op) (hdiag : diag = true → ∀ x, op x x = x) (hv : Valid6 op k e t) {p q : Idx6} (hp : active6 k p = true) (hq : active6 k q = true) (st : Step6)
    (prev : ∀ i, active6 k i = true → before6 i st = true → op (e p) (e q) ≠ e i) :
    (∀ i, active6 k i = true → before6 i (nextFree6 diag k (t.row p) p q st) = true → op (e p) (e q) ≠ e i) ∧
    (nextFree6 diag k (t.row p) p q st ≠ .sf → active6 k (stepIdx6 (nextFree6 diag k (t.row p) p q st)) = true) :=
  have one : ∀ (r : Idx6) (u1 u2 nxt : Step6), stepIdx6 u1 = r → (∀ i, before6 i u2 = true → before6 i u1 = true ∨ i = r) →
      ((∀ i, active6 k i = true → before6 i u2 = true → op (e p) (e q) ≠ e i) → (∀ i, active6 k i = true → before6 i nxt = true → op (e p) (e q) ≠ e i) ∧ (nxt ≠ .sf → active6 k (stepIdx6 nxt) = true)) →
      (∀ i, active6 k i = true → before6 i u1 = true → op (e p) (e q) ≠ e i) →
      (∀ i, active6 k i = true → before6 i (match active6 k r && !conflictsRow6 diag (t.row p) p q r with | true => u1 | false => nxt) = true → op (e p) (e q) ≠ e i) ∧
      ((match active6 k r && !conflictsRow6 diag (t.row p) p q r with | true => u1 | false => nxt) ≠ .sf → active6 k (stepIdx6 (match active6 k r && !conflictsRow6 diag (t.row p) p q r with | true => u1 | false => nxt)) = true) :=
    fun r u1 u2 nxt hidx hinc ih pr => by
      cases hok : (active6 k r && !conflictsRow6 diag (t.row p) p q r)
      · exact ih (fun i hi hb => match hinc i hb with
          | Or.inl h1 => pr i hi h1
          | Or.inr heq => heq ▸ fun h => by
              have hri : active6 k r = true := heq ▸ hi; rw [hri] at hok; cases hc : conflictsRow6 diag (t.row p) p q r <;> rw [hc] at hok
              · exact Bool.noConfusion hok
              · exact conflictsRow6_sound w hdiag hv hp hq hri hc h)
      · exact ⟨pr, fun _ => hidx.symm ▸ (and_t hok).1⟩
  have pf : (∀ i, active6 k i = true → before6 i .sf = true → op (e p) (e q) ≠ e i) → (∀ i, active6 k i = true → before6 i .sf = true → op (e p) (e q) ≠ e i) ∧ (Step6.sf ≠ .sf → active6 k (stepIdx6 .sf) = true) := fun pr => ⟨pr, fun h => False.elim (h rfl)⟩
  have p5 := one .F .s5 .sf .sf rfl (fun | .F, _ => Or.inr rfl | .A, _ => Or.inl rfl | .B, _ => Or.inl rfl | .C, _ => Or.inl rfl | .D, _ => Or.inl rfl | .E, _ => Or.inl rfl) pf
  have p4 := one .E .s4 .s5 _ rfl (fun | .E, _ => Or.inr rfl | .F, h => Bool.noConfusion h | .A, _ => Or.inl rfl | .B, _ => Or.inl rfl | .C, _ => Or.inl rfl | .D, _ => Or.inl rfl) p5
  have p3 := one .D .s3 .s4 _ rfl (fun | .D, _ => Or.inr rfl | .E, h => Bool.noConfusion h | .F, h => Bool.noConfusion h | .A, _ => Or.inl rfl | .B, _ => Or.inl rfl | .C, _ => Or.inl rfl) p4
  have p2 := one .C .s2 .s3 _ rfl (fun | .C, _ => Or.inr rfl | .D, h => Bool.noConfusion h | .E, h => Bool.noConfusion h | .F, h => Bool.noConfusion h | .A, _ => Or.inl rfl | .B, _ => Or.inl rfl) p3
  have p1 := one .B .s1 .s2 _ rfl (fun | .B, _ => Or.inr rfl | .C, h => Bool.noConfusion h | .D, h => Bool.noConfusion h | .E, h => Bool.noConfusion h | .F, h => Bool.noConfusion h | .A, _ => Or.inl rfl) p2
  have p0 := one .A .s0 .s1 _ rfl (fun | .A, _ => Or.inr rfl | .B, h => Bool.noConfusion h | .C, h => Bool.noConfusion h | .D, h => Bool.noConfusion h | .E, h => Bool.noConfusion h | .F, h => Bool.noConfusion h) p1
  match st, prev with | .s0, pr => p0 pr | .s1, pr => p1 pr | .s2, pr => p2 pr | .s3, pr => p3 pr | .s4, pr => p4 pr | .s5, pr => p5 pr | .sf, pr => pf pr

private def setEnv6 {M : Type} (e : Idx6 → M) (j : Idx6) (z : M) (i : Idx6) : M := match i.beq j with | true => z | false => e i
private theorem act6_mono {k : K6} {i : Idx6} (h : active6 k i = true) : active6 k.succ i = true := by cases k <;> cases i <;> first | exact rfl | exact Bool.noConfusion h
private theorem act6_ne_fr {k : K6} {i : Idx6} (hk : k ≠ .k6) (h : active6 k i = true) : i.beq (freshIdx6 k) = false := by cases k <;> cases i <;> first | exact rfl | exact Bool.noConfusion h | exact False.elim (hk rfl)
private theorem act6_split {k : K6} {i : Idx6} (h : active6 k.succ i = true) : i = freshIdx6 k ∨ active6 k i = true := by cases k <;> cases i <;> first | exact Or.inl rfl | exact Or.inr rfl | exact Bool.noConfusion h
private theorem act6_fr : ∀ k : K6, active6 k.succ (freshIdx6 k) = true | .k2 => rfl | .k3 => rfl | .k4 => rfl | .k5 => rfl | .k6 => rfl
private theorem setEnv6_eq {M : Type} {k : K6} (hk : k ≠ .k6) (e : Idx6 → M) (z : M) {i : Idx6} (hi : active6 k i = true) : setEnv6 e (freshIdx6 k) z i = e i := by unfold setEnv6; rw [act6_ne_fr hk hi]
private theorem setEnv6_fr {M : Type} (k : K6) (e : Idx6 → M) (z : M) : setEnv6 e (freshIdx6 k) z (freshIdx6 k) = z := by unfold setEnv6; cases k <;> rfl
private theorem valid6_ext {M : Type} {op : M → M → M} {k : K6} {e : Idx6 → M} {t : Tab6} (hk : k ≠ .k6) (hv : Valid6 op k e t) {z : M} (hz : ∀ i, active6 k i = true → z ≠ e i) : Valid6 op k.succ (setEnv6 e (freshIdx6 k) z) t :=
  ⟨fun x y hx hy hne => by
     rcases act6_split hx with rfl | hx'
     · rcases act6_split hy with hy0 | hy'
       · rw [hy0] at hne; cases k <;> exact Bool.noConfusion hne
       · rw [setEnv6_fr, setEnv6_eq hk e z hy']; exact hz y hy'
     · rcases act6_split hy with rfl | hy'
       · rw [setEnv6_eq hk e z hx', setEnv6_fr]; exact Ne.symm (hz x hx')
       · rw [setEnv6_eq hk e z hx', setEnv6_eq hk e z hy']; exact hv.dist x y hx' hy' hne,
   fun a b r hg => have ⟨ha, hb, hr, hop⟩ := hv.tok a b r hg
     ⟨act6_mono ha, act6_mono hb, act6_mono hr, (setEnv6_eq hk e z ha).symm ▸ (setEnv6_eq hk e z hb).symm ▸ (setEnv6_eq hk e z hr).symm ▸ hop⟩⟩

private def Goal6 {M : Type} (op : M → M → M) (k : K6) (e : Idx6 → M) : Mode6 → Prop
  | .main => False | .split p q st => active6 k p = true → active6 k q = true → (∀ i, active6 k i = true → before6 i st = true → op (e p) (e q) ≠ e i) → False
private def isSf : Step6 → Prop | .sf => True | .s0 => False | .s1 => False | .s2 => False | .s3 => False | .s4 => False | .s5 => False
private def isK6 : K6 → Prop | .k6 => True | .k2 => False | .k3 => False | .k4 => False | .k5 => False
private theorem sound6 {M : Type} {op : M → M → M} {diag : Bool} (w : Facts op) (hdiag : diag = true → ∀ x, op x x = x) :
    ∀ {c : Cert6} {k : K6} {e : Idx6 → M} {t : Tab6} {m : Mode6}, Valid6 op k e t → check6 diag k t m c = true → Goal6 op k e m
  | .K rl, k, e, t, m, hv, hc => by
    cases m <;> unfold check6 at hc
    · cases hr : evalRule6 k t rl with
      | none => rw [hr] at hc; exact Bool.noConfusion hc
      | some p q r => rw [hr] at hc; dsimp only at hc; have ⟨hp, hq, hr', hop⟩ := evalRule6_sound w hv hr; exact conflictsRow6_sound w hdiag hv hp hq hr' hc hop
    · exact Bool.noConfusion hc
  | .T rl next, k, e, t, m, hv, hc => by
    cases m <;> unfold check6 at hc
    · cases hr : evalRule6 k t rl with
      | none => rw [hr] at hc; exact Bool.noConfusion hc
      | some p q r => rw [hr] at hc; dsimp only at hc; have ⟨hp, hq, hr', hop⟩ := evalRule6_sound w hv hr; exact sound6 w hdiag (valid6_set hv hp hq hr' hop) hc
    · exact Bool.noConfusion hc
  | .W p q body, k, e, t, m, hv, hc => by
    cases m <;> unfold check6 at hc
    · have ⟨h1, hbody⟩ := and_t hc; have ⟨hp, hq⟩ := and_t h1; exact sound6 w hdiag hv hbody hp hq (fun _ _ hb => Bool.noConfusion hb)
    · exact Bool.noConfusion hc
  | .Y ch rest, k, e, t, m, hv, hc => by
    cases m with | main => unfold check6 at hc; exact Bool.noConfusion hc | split p q st =>
      intro hp hq prev; have ⟨href, hact⟩ := nextFree6_props w hdiag hv hp hq st prev
      have go : ∀ (r : Idx6) (u1 u2 : Step6), nextFree6 diag k (t.row p) p q st = u1 → (u1 ≠ .sf) → stepIdx6 u1 = r →
          (∀ i, before6 i u2 = true → before6 i u1 = true ∨ i = r) → (check6 diag k (t.set p q r) .main ch && check6 diag k t (.split p q u2) rest) = true → False :=
        fun r u1 u2 hnf hns hidx hinc hcc => have ⟨hch, hrest⟩ := and_t hcc; have hr : active6 k r = true := hidx ▸ hnf ▸ hact (hnf.symm ▸ hns)
          have hne : op (e p) (e q) ≠ e r := fun h => sound6 w hdiag (valid6_set hv hp hq hr h) hch
          sound6 w hdiag hv hrest hp hq (fun i hi hb => match hinc i hb with | Or.inl h1 => href i hi (hnf ▸ h1) | Or.inr heq => heq ▸ hne)
      unfold check6 at hc; dsimp only at hc; cases hnf : nextFree6 diag k (t.row p) p q st <;> rw [hnf] at hc <;> dsimp only at hc
      · exact go .A .s0 .s1 hnf (fun h => Eq.mp (congrArg isSf h.symm) trivial) rfl (fun | .A, _ => Or.inr rfl | .B, h => Bool.noConfusion h | .C, h => Bool.noConfusion h | .D, h => Bool.noConfusion h | .E, h => Bool.noConfusion h | .F, h => Bool.noConfusion h) hc
      · exact go .B .s1 .s2 hnf (fun h => Eq.mp (congrArg isSf h.symm) trivial) rfl (fun | .B, _ => Or.inr rfl | .C, h => Bool.noConfusion h | .D, h => Bool.noConfusion h | .E, h => Bool.noConfusion h | .F, h => Bool.noConfusion h | .A, _ => Or.inl rfl) hc
      · exact go .C .s2 .s3 hnf (fun h => Eq.mp (congrArg isSf h.symm) trivial) rfl (fun | .C, _ => Or.inr rfl | .D, h => Bool.noConfusion h | .E, h => Bool.noConfusion h | .F, h => Bool.noConfusion h | .A, _ => Or.inl rfl | .B, _ => Or.inl rfl) hc
      · exact go .D .s3 .s4 hnf (fun h => Eq.mp (congrArg isSf h.symm) trivial) rfl (fun | .D, _ => Or.inr rfl | .E, h => Bool.noConfusion h | .F, h => Bool.noConfusion h | .A, _ => Or.inl rfl | .B, _ => Or.inl rfl | .C, _ => Or.inl rfl) hc
      · exact go .E .s4 .s5 hnf (fun h => Eq.mp (congrArg isSf h.symm) trivial) rfl (fun | .E, _ => Or.inr rfl | .F, h => Bool.noConfusion h | .A, _ => Or.inl rfl | .B, _ => Or.inl rfl | .C, _ => Or.inl rfl | .D, _ => Or.inl rfl) hc
      · exact go .F .s5 .sf hnf (fun h => Eq.mp (congrArg isSf h.symm) trivial) rfl (fun | .F, _ => Or.inr rfl | .A, _ => Or.inl rfl | .B, _ => Or.inl rfl | .C, _ => Or.inl rfl | .D, _ => Or.inl rfl | .E, _ => Or.inl rfl) hc
      · exact Bool.noConfusion hc
  | .N cf, k, e, t, m, hv, hc => by
    cases m with | main => unfold check6 at hc; exact Bool.noConfusion hc | split p q st =>
      intro hp hq prev; have ⟨href, _⟩ := nextFree6_props w hdiag hv hp hq st prev; unfold check6 at hc; dsimp only at hc
      cases hnf : nextFree6 diag k (t.row p) p q st <;> rw [hnf] at hc <;> dsimp only at hc <;> first | exact Bool.noConfusion hc | (
        have hall : ∀ i, active6 k i = true → op (e p) (e q) ≠ e i := fun i hi => href i hi (hnf ▸ rfl)
        have go : (hk : k ≠ .k6) → check6 diag k.succ (addDiag6 diag (freshIdx6 k) (t.set p q (freshIdx6 k))) .main cf = true → False := fun hk hcf =>
          sound6 w hdiag (valid6_addDiag hdiag (valid6_set (valid6_ext hk hv hall) (act6_mono hp) (act6_mono hq) (act6_fr k)
            (by rw [setEnv6_eq hk e _ hp, setEnv6_eq hk e _ hq, setEnv6_fr])) (act6_fr k)) hcf
        cases k <;> first | exact Bool.noConfusion hc | exact go (fun h => Eq.mp (congrArg isK6 h.symm) trivial) hc)
  | .Z, k, e, t, m, hv, hc => by
    cases m with | main => unfold check6 at hc; exact Bool.noConfusion hc | split p q st =>
      intro hp hq prev; have ⟨href, _⟩ := nextFree6_props w hdiag hv hp hq st prev; unfold check6 at hc; dsimp only at hc
      cases hnf : nextFree6 diag k (t.row p) p q st <;> rw [hnf] at hc <;> dsimp only at hc <;> first | exact Bool.noConfusion hc | (
        cases k <;> first | exact Bool.noConfusion hc | (
          have hall : ∀ i, op (e p) (e q) ≠ e i := fun i => href i rfl (hnf ▸ rfl)
          exact w.six (e .A) (e .B) (e .C) (e .D) (e .E) (e .F) (op (e p) (e q))
            (hv.dist .B .A rfl rfl rfl) (hv.dist .C .A rfl rfl rfl) (hv.dist .C .B rfl rfl rfl) (hv.dist .D .A rfl rfl rfl) (hv.dist .D .B rfl rfl rfl) (hv.dist .D .C rfl rfl rfl)
            (hv.dist .E .A rfl rfl rfl) (hv.dist .E .B rfl rfl rfl) (hv.dist .E .C rfl rfl rfl) (hv.dist .E .D rfl rfl rfl)
            (hv.dist .F .A rfl rfl rfl) (hv.dist .F .B rfl rfl rfl) (hv.dist .F .C rfl rfl rfl) (hv.dist .F .D rfl rfl rfl) (hv.dist .F .E rfl rfl rfl)
            (hall .A) (hall .B) (hall .C) (hall .D) (hall .E) (hall .F)))

private def env2 {M : Type} (x y : M) : Idx6 → M | .A => x | .B => y | .C => x | .D => x | .E => x | .F => x
private theorem empty_row_get : ∀ j : Idx6, (Row6.mk .u .u .u .u .u .u).get j = .u | .A => rfl | .B => rfl | .C => rfl | .D => rfl | .E => rfl | .F => rfl
private theorem valid_empty6 {M : Type} {op : M → M → M} {x y : M} (h : y ≠ x) : Valid6 op .k2 (env2 x y) emptyTab6 :=
  ⟨fun i j hi hj hne => by cases i <;> cases j <;> first | exact Bool.noConfusion hi | exact Bool.noConfusion hj | exact Bool.noConfusion hne | exact h | exact Ne.symm h,
   fun a b _ hg => False.elim (cell6_u_ne ((by cases a <;> exact empty_row_get b : emptyTab6.get a b = .u).symm.trans hg))⟩

section Certs
open Idx6 Rule6 Cert6
private def cert_9435_nd : Cert6 :=
  W A B (Y (T (Q A A B) (K (U B A A B))) (N (W A C (Y (T (Q A A C) (W C A (Y (K (P A C)) (Y (T (U C A B A) (K (P C B))) (Y (T (U C A B A) (K (V C B C A C))) (N 
  (T (U C A B A) (W C B (Y (K (P B C)) (Y (T (U C B C B) (K (P C C))) (N (W C E (Y (K (P C B)) (Y (K (Q C B C)) (N (T (Q C B C) (W C C (Y (T (Q B C C) (K 
  (P C E))) Z)))))))))))))))))) (N (W A D (Y (T (Q A A D) (W B A (Y (T (Q B A A) (T (Q C A B) (K (U D A C B)))) (Y (W B D (Y (K (P A B)) (Y (K (P A B)) (N (T 
  (P A B) (W B B (Y (T (Q B A A) (K (Q B B A))) (N (T (Q B A A) (W B F (Y (T (Q B B A) (W C A (Y (K (P A C)) (Y (K (P A C)) (Y (T (Q A C F) (T (V C B F A F) (T 
  (P C F) (K (P F C))))) (Y (T (Q A C F) (W C E (Y (T (Q C A B) (K (V D A C B B))) (Y (T (Q C A B) (T (V D A C B C) (K (V C D A E A)))) (Y (T (Q C A B) (T 
  (V D A C B D) (T (U D D A E) (K (P B D))))) (Y (T (Q C A B) (T (V D A C B F) (K (V C B F A F)))) Z)))))) (Y (T (Q C A B) (K (U D A C B))) Z))))))) Z))))))))))
  ) (Y (T (Q B A A) (K (P A B))) (N (W B E (Y (T (Q B A A) (T (Q C A B) (K (U D A C B)))) (Y (T (Q B A A) (W E D (Y (K (P A B)) (Y (T (P A B) (T (V E B A B D) (
  T (Q B E D) (T (U D A C B) (K (U D D A B)))))) (Y (K (P A B)) (Y (T (P A B) (K (P B C))) (Y (K (P A B)) (N (T (P A B) (T (V E B A F D) (W B B (Y (T (Q B B E) 
  (W C A (Y (K (P A C)) (Y (K (P A C)) (Y (T (Q A C B) (K (Q C A B))) (Y (T (Q C B B) (K (U C A B F))) Z)))))) (Y (T (Q B B E) (W F B (Y (K (Q F B B)) (Y (K 
  (P F B)) (Y (T (U F B B A) (T (V C F B A B) (K (P F C)))) (Y (T (U F B B A) (K (V A F D B A))) (Y (T (U F B B A) (K (Q F F B))) Z))))))) Z))))))))))))) (Y (T 
  (Q B A A) (W C A (Y (K (P A C)) (Y (K (P C C)) (Y (K (P C C)) (Y (T (Q A C C) (T (V E B A C A) (K (P B E)))) (N (T (Q A C C) (W A F (Y (T (P C C) (W A E (Y (
  W C F (Y (T (Q C A B) (K (V D A C B B))) (Y (T (P A F) (T (Q C A B) (T (V D A C B D) (W D B (Y (K (P A D)) (Y (T (P A D) (K (V C D B A C))) (Y (K (P D D)) (Y 
  (T (P A D) (K (P D F))) Z)))))))) (Y (T (Q C A B) (T (V D A C B E) (K (V C B E A C)))) Z)))) Z))) (Y (T (P C C) (T (V F C A C A) (K (P C F)))) Z))))))))))) 
  (N (T (Q B A A) (W C A (Y (K (P A C)) (Y (K (P A C)) (Y (T (Q A C F) (T (U D A C B) (T (U C A B F) (W F C (Y (T (P C F) (W A F (Y (W A E (Y (K (P A F)) Z)) 
  (Y (K (P A F)) Z)))) (Y (T (U F C D C) (T (P A D) (T (P C D) (T (Q C F B) (K (P D B)))))) (Y (K (P C F)) (Y (T (U F C D C) (T (Q F D A) (K (V D B C B F)))) 
  (Y (T (U F C D C) (T (Q C F E) (K (P A B)))) (Y (T (U F C D C) (K (P F F))) Z)))))))))) (Y (T (Q A C F) (W A E (Y (W E F (Y (K (P E A)) (Y (T (Q E A E) (T 
  (U B E F A) (K (Q A B F)))) (Y (T (Q E A E) (T (V C E F A F) (T (Q C A B) (T (V D A C B F) (W E D (Y (K (P A B)) (Y (T (P A B) (K (P B B))) (Y (T (P A B) (K 
  (V D B C B F))) Z)))))))) (Y (T (Q E A E) (K (P A B))) (Y (K (Q E A E)) Z)))))) (Y (W A F (Y (W E D (Y (K (P A B)) (Y (T (P A B) (T (P B B) (W B D (Y (W E F 
  (Y (T (Q A E F) (K (Q E A F))) (Y (T (Q E A F) (T (V F E A F C) (T (P A E) (K (V C E F E A))))) (Y (T (Q E A F) (W F A (Y (K (P A F)) (Y (T (P A F) (K (P B F)
  )) (Y (K (P A F)) (Y (K (P F A)) (Y (K (P A F)) Z))))))) (Y (T (Q E A F) (K (P A E))) Z))))) Z)))) (Y (K (P A B)) (Y (T (P A B) (W C E (Y (T (Q C A B) (K 
  (V D A C B B))) (Y (T (Q C A B) (T (V D A C B C) (K (V D B C B C)))) (Y (T (Q C A B) (T (V D A C B D) (K (V D B C B D)))) (Y (T (Q C A B) (T (V D A C B F) (K 
  (V D B C B F)))) Z)))))) (Y (K (P A B)) Z)))))) Z)) Z)))) (Y (T (Q C A B) (K (U D A C B))) Z)))))))))))))))))) (N (W A E (Y (T (Q A A E) (W E A (Y (K (P A E))
  (Y (T (U E A D C) (W B B (Y (K (P A E)) (Y (K (P A E)) (Y (T (P A E) (W C B (Y (K (U C B B A)) (Y (K (P C B)) (Y (T (U C B B A) (K (U C C B A))) (Y (T 
  (U C B B A) (K (V C E B A D))) (Y (T (U C B B A) (K (U C E B A))) (N (T (U C B B A) (K (V C E B A F))))))))))) (Y (W B A (Y (K (P A B)) (Y (T (Q B A A) (K 
  (V B E A D B))) (Y (T (Q B A A) (K (V B E A E C))) (N (W B E (Y (K (U E B C B)) (Y (T (Q B E A) (K (U B A A D))) (Y (T (Q B E A) (K (U B A A E))) Z))))))))) 
  (N (W B A (Y (K (P A B)) (Y (T (Q B A A) (K (V B E A F B))) (Y (T (Q B A A) (K (V B E A E C))) (Y (W B D (Y (T (Q B A A) (K (V B E A A D))) (Y (T (Q B A A) (
  K (V B E A B D))) (Y (T (Q B A A) (K (V B E A C D))) Z)))) Z)))))))))))) (Y (K (U E A D C)) (Y (T (U E A D C) (W D A (Y (K (P A D)) (Y (T (U D A C D) (K 
  (P A E))) (Y (T (U D A C D) (W C A (Y (K (P A D)) (Y (T (P A D) (K (P A E))) (Y (K (P A D)) (Y (T (P A D) (T (V C D A D A) (K (P D C)))) (Y (T (P A D) (T 
  (V C D A E A) (K (Q D E A)))) (N (T (P A D) (T (V C D A F A) (K (V D E A D C)))))))))))) (Y (T (P A D) (K (P D A))) (Y (T (P A D) (K (P D D))) (N (T 
  (U D A C D) (W A F (Y (W F A (Y (K (P A D)) (Y (T (P A D) (K (P A E))) (Y (T (P A D) (T (V F D A C A) (W D D (Y (T (P D F) (K (P F A))) (Y (K (P D F)) (Y (K 
  (P D F)) Z)))))) (Y (T (P A D) (T (P A F) (K (P D F)))) (Y (T (P A D) (T (V F D A E A) (K (Q A F D)))) (Y (K (P A D)) Z))))))) Z))))))))))) (Y (T (U E A D C) 
  (W E B (Y (K (P A E)) (Y (K (P A E)) (Y (T (P A E) (W B E (Y (K (P E B)) (Y (T (Q E B C) (T (Q B A A) (K (U E E A E)))) (Y (T (Q E B C) (W E C (Y (T 
  (V C E E C A) (K (P E C))) (N (T (Q E E A) (T (Q A C F) (K (V C B E A F)))))))) (Y (T (Q E B C) (T (U D A C E) (W D E (Y (K (P D E)) (Y (K (P E D)) (Y (T 
  (U D E B A) (K (P E D))) (N (T (U D E B A) (T (Q E D C) (T (Q A D F) (T (P A C) (K (U E E A C))))))))))))) (N (T (Q E B C) (W A F (Y (W E C (Y (T (Q E E A) (
  T (P B C) (T (P A F) (W B F (Y (K (P F B)) (Y (K (V B A A B F)) (Y (K (P B F)) (Y (T (Q B E C) (T (Q F B E) (K (V D A C E C)))) Z)))))))) (Y (T (Q E E A) (K 
  (P A F))) Z))) Z)))))))))) (N (T (P A E) (W A F (Y (W E C (Y (T (Q E E A) (W B E (Y (K (P B C)) (Y (K (V B A A B E)) (Y (K (U C B E A)) (Y (T (P B C) (K 
  (Q C E E))) (Y (T (P B C) (T (Q E B C) (T (P A F) (T (U B E C A) (K (P F B)))))) Z))))))) (Y (T (Q E E A) (W E D (Y (W C A (Y (T (Q A C D) (K (V B A A D E))) 
  (Y (T (Q A C D) (T (Q C E E) (K (U D A C E)))) (Y (T (Q C A B) (T (U D A C E) (K (V D C A E B)))) (Y (K (P A C)) (Y (T (Q A C D) (T (V B E D E C) (K (P E B)))
  ) Z)))))) Z))) Z))) Z))))))))) (N (T (U E A D C) (W A F (Y (W D A (Y (K (P A D)) (Y (T (U D A C F) (W B A (Y (K (P A B)) (Y (K (P A D)) (Y (T (Q B A A) (T 
  (V C A B A E) (T (Q A C E) (K (V E C A E E))))) (Y (T (P A D) (K (P A B))) (Y (T (P A D) (W F D (Y (K (P A B)) (Y (T (P A B) (T (P B B) (T (P D F) (T 
  (Q F A F) (K (U F B A B)))))) (Y (K (P A B)) (Y (T (P A B) (T (Q B D A) (K (P D F)))) (Y (T (U F D B A) (K (U E F D C))) (Y (T (P A B) (T (Q B A A) (T 
  (U F D B A) (K (V F E A A F))))) Z)))))))) Z))))))) (Y (T (U D A C F) (W C A (Y (K (P A D)) (Y (W B E (Y (K (P A C)) (Y (T (P A C) (K (V B A A B E))) (Y (T 
  (P A C) (K (V B A A C E))) (Y (T (P A C) (K (V B A A D E))) (Y (T (P A C) (K (V B A A F E))) Z)))))) (Y (K (P A D)) (Y (T (P A D) (K (P D D))) (Y (T (P A D) (
  W E E (Y (K (P A C)) (Y (W E D (Y (K (P D E)) (Y (K (P D E)) (Y (K (P E D)) Z)))) (Y (T (P A C) (T (Q C D A) (T (U F E A D) (T (Q A F E) (K (P D C)))))) (Y (
  T (P A C) (K (P C A))) Z)))))) (Y (T (P A D) (W F E (Y (K (P A C)) (Y (T (P A C) (K (P C B))) (Y (T (P A C) (T (P C C) (T (V F C A C E) (K (Q F E A))))) (Y (
  T (P A C) (K (U F E A D))) (Y (T (P A C) (W E C (Y (K (P E F)) (Y (T (Q C E F) (T (Q E F E) (K (V B E C F F)))) (Y (K (P C E)) (Y (K (P C E)) Z)))))) (Y (T 
  (P A C) (K (P C A))) Z)))))))) Z)))))))) (Y (T (P A D) (K (P D A))) (Y (T (P A D) (T (U D A C F) (W E D (Y (T (Q A E D) (T (P D E) (T (V F D E D B) (T 
  (Q D F B) (T (Q E B C) (T (Q B A A) (W E C (Y (K (P E C)) (Y (K (U C E F A)) Z))))))))) (Y (W B A (Y (K (P A B)) (Y (T (P D E) (T (Q E D A) (T (U F D E D) (K 
  (P A F))))) (Y (T (Q B A A) (T (P D E) (T (P E C) (K (U C E F E))))) (Y (K (P D E)) (Y (K (P D E)) Z)))))) (Y (K (P D E)) (Y (K (P D E)) Z))))))) (Y (K 
  (U D A C F)) Z))))))) Z))))))))))) (N (W A F (Y (T (Q A A F) (W F A (Y (K (P A F)) (Y (T (U F A E D) (W B B (Y (K (P A F)) (Y (K (P A F)) (Y (T (P A F) (
  W B A (Y (K (P A B)) (Y (T (Q B A A) (K (Q B B A))) (Y (W B D (Y (T (Q B A A) (K (V C B B A A))) (Y (T (Q B A A) (K (U C B B A))) (Y (W B F (Y (T (Q A B F) (
  K (P B F))) (Y (T (Q B B F) (K (P C F))) Z))) Z)))) (Y (W B E (Y (T (Q B A A) (K (V C B B A A))) (Y (T (Q B A A) (K (U C B B A))) (Y (W B F (Y (K (U F B C B))
  (Y (T (Q B B F) (K (P C F))) Z))) Z)))) Z)))))) (Y (T (P A F) (W B F (Y (K (P F B)) (Y (T (Q B F A) (T (V D F B A D) (T (Q F B C) (T (U D D F E) (T (Q A D D) 
  (W B D (Y (K (P B B)) (Y (T (Q B B F) (K (P D A))) Z)))))))) (Y (T (Q B F A) (K (U D F B A))) (Y (T (Q F B C) (W B E (Y (T (Q B F A) (K (V D F B A A))) (Y (T 
  (Q B F A) (T (V D A C A B) (K (V D F B A B)))) (Y (T (Q B F A) (T (V D A C A C) (K (V D F B A C)))) Z))))) Z)))))) (Y (T (P A F) (W B F (Y (K (U F B C B)) (Y 
  (W B A (Y (K (P A B)) (Y (K (U F B C A)) (Y (W B D (Y (T (Q B A A) (K (P A C))) (Y (K (U F B C D)) Z))) Z)))) (Y (T (Q B F A) (W D A (Y (K (P A D)) (Y (T 
  (Q A D F) (W F C (Y (K (P C F)) (Y (K (P F C)) (Y (T (U F C F C) (K (P F F))) Z))))) (Y (K (P A D)) (Y (T (Q A D F) (K (P E F))) (Y (T (Q A D F) (K 
  (V F D A F F))) Z))))))) (Y (W B D (Y (T (Q B F A) (T (Q D A C) (T (U E A D B) (W B A (Y (K (P A B)) (Y (T (Q A B D) (K (V C E A D D))) Z)))))) (Y (T 
  (Q B F A) (T (U D B F C) (K (U F B C A)))) (Y (W B A (Y (K (P A B)) (Y (K (P A B)) Z))) Z)))) Z)))))) Z))))))) (Y (T (U F A E D) (W E A (Y (K (P A E)) (Y (T 
  (U E A D C) (W B A (Y (K (P A B)) (Y (K (P A E)) (Y (T (Q B A A) (K (V B E A F C))) (Y (W B D (Y (T (Q B A A) (K (V B E A A D))) (Y (T (Q B A A) (K 
  (V B E A B D))) (Y (T (Q B A A) (K (V B E A C D))) (Y (T (Q B A A) (K (V B E A E D))) Z))))) (Y (T (P A E) (T (P E E) (W B E (Y (K (Q A B E)) (Y (T (Q B A A) 
  (K (U B E A B))) (Y (T (Q B A A) (K (Q B E A))) (Y (T (Q B A A) (K (U B E A D))) Z))))))) Z))))))) (Y (K (U E A D C)) (Y (T (U E A D C) (W D A (Y (K (P A E)) 
  (Y (T (U D A C D) (W B F (Y (K (P A D)) (Y (K (P A D)) (Y (T (P A D) (K (V B D A C F))) (Y (T (P A D) (K (V B D A D F))) (Y (T (P A D) (K (V B D A E F))) Z)))
  )))) (Y (T (U D A C D) (W C F (Y (K (P A D)) (Y (T (P A D) (K (U C F A B))) (Y (K (P A D)) (Y (T (P A D) (T (V C D A D F) (K (Q C F A)))) (Y (T (P A D) (K 
  (U C F A E))) (Y (T (P A D) (K (V C D A F F))) Z)))))))) (Y (K (P A E)) (Y (T (P A E) (K (P E E))) (Y (T (U D A C D) (W F F (Y (K (P A D)) (Y (T (P A D) (T 
  (V F D A B F) (K (U D F C A)))) (Y (T (P A D) (T (Q D E A) (T (V F D A E F) (T (U F F D A) (T (Q A F E) (T (V B A A F C) (K (U C B A E)))))))) (Y (K (P A D)) 
  Z)))))) Z)))))))) (Y (T (P A E) (K (P E A))) (Y (T (P A E) (T (U E A D C) (W F E (Y (T (Q A F E) (T (V C E F E B) (T (Q E C B) (T (P E F) (T (Q F B C) (T 
  (Q F E A) (K (Q B A A)))))))) (Y (W F B (Y (T (Q A F B) (T (P C B) (K (P E F)))) (Y (T (Q E F B) (T (Q F E A) (T (U B A A E) (T (U C E F E) (T (Q A C E) (K 
  (V B F E E B))))))) (Y (T (Q F E A) (T (V B A A F C) (K (P E F)))) Z)))) (Y (K (P E F)) (Y (K (P E F)) Z))))))) Z)))))))) (Y (K (U F A E D)) (Y (T (U F A E D)
  (W E A (Y (K (P A E)) (Y (T (U E A D E) (K (P A F))) (Y (T (U E A D E) (W C A (Y (K (P A C)) (Y (T (P A E) (K (P A F))) (Y (K (P A E)) (Y (T (P A E) (T 
  (V C E A D A) (T (Q A C E) (T (P D E) (W E E (Y (T (P E C) (K (P C C))) (Y (K (P E C)) Z))))))) (Y (T (P A E) (T (V C E A E A) (K (P E C)))) (Y (T (P A C) (T 
  (P A E) (K (V C E A F A)))) Z)))))))) (Y (T (U E A D E) (W D A (Y (K (P A E)) (Y (T (P A E) (K (P A F))) (Y (T (P A E) (T (V D E A C A) (K (V E F A E D)))) 
  (Y (K (P A E)) (Y (T (P A E) (T (V D E A E A) (K (P E D)))) (Y (T (P A E) (T (V D E A F A) (K (Q E F A)))) Z)))))))) (Y (T (P A E) (K (P E A))) (Y (T (P A E) 
  (K (P E E))) Z)))))))) (Y (T (U F A E D) (W F D (Y (K (Q A F D)) (Y (T (Q F F A) (W D A (Y (T (Q A D B) (T (V B D A F C) (K (V F B C D F)))) (Y (K 
  (V D F F C A)) (Y (T (Q A D B) (K (Q D F F))) (Y (T (Q A D B) (W E A (Y (K (P A E)) (Y (K (U D A C A)) (Y (T (P A E) (K (P E E))) (Y (T (P A E) (K (P E A))) 
  (Y (K (P A E)) Z))))))) (Y (K (P A D)) Z))))))) (Y (T (Q F F A) (W F B (Y (K (P A F)) (Y (K (P A F)) (Y (T (P A F) (W F C (Y (W B F (Y (K (P F B)) (Y (T 
  (Q F B C) (T (Q B A A) (K (P F C)))) (Y (T (Q B F C) (T (U E F B A) (W E A (Y (K (Q A E C)) (Y (T (Q A E C) (K (P D A))) (Y (K (P A E)) (Y (K (P A E)) Z))))))
  ) (Y (T (Q F B C) (T (Q A D C) (T (U C F D F) (K (V D F F C A))))) (Y (T (Q F B C) (T (U B F C A) (T (V D A C A C) (T (U E A D F) (T (Q A D C) (W B A (Y (K 
  (Q A B E)) (Y (K (P B A)) (Y (T (U C F D A) (T (U C C F E) (K (V C E A E A)))) Z))))))))) Z)))))) Z))) Z))))) (Y (T (Q F F A) (W F B (Y (K (P A F)) (Y (K 
  (P A F)) (Y (T (P A F) (W F E (Y (W B F (Y (K (P F B)) (Y (T (Q F B C) (T (Q B A A) (K (U C F B A)))) (Y (T (Q B F E) (T (U C F B A) (T (Q F B C) (K (P A C)))
  )) (Y (T (Q F B C) (T (Q A D E) (K (U B F E F)))) (Y (T (Q F B C) (T (V D A C A E) (T (U E A D F) (K (V E D A F C))))) Z)))))) Z))) Z))))) Z)))))) Z)))))))) Z
  )))))))))))))
private def cert_9435_dg : Cert6 :=
  W A B (N (W C A (Y (W C B (Y (W B C (Y (K (U B C A A)) (N (T (U B C A A) (W D B (Y (T (P C B) (T (U D B C B) (K (Q B D A)))) (Y (K (P C B)) (N (T (P C B) (T 
  (U D B C B) (T (U B D E E) (T (P B A) (K (P C A)))))))))))))) (N (W A D (Y (K (V B A D B B)) (N (W A C (Y (K (Q C A B)) (Y (K (P C A)) (N (T (Q C A B) (W A F 
  (Y (K (P A C)) (Y (W A E (Y (W C D (Y (K (Q A C D)) (Y (W C F (Y (T (Q A C F) (W B A (Y (K (P A B)) (Y (K (P B A)) (Y (T (U B A E D) (K (V E A D E E))) Z)))))
  Z)) (Y (K (V D C B D D)) Z)))) Z)) Z)))))))))))))) (N (W A D (Y (W B A (Y (T (U B A D A) (K (U A B C C))) (Y (T (U B A D A) (T (U A B D D) (W D B (Y (K 
  (P A C)) (Y (K (P A C)) (N (T (P A C) (T (U D B A A) (W C D (Y (K (P C A)) (Y (K (P C A)) (N (T (Q C A B) (T (Q B D F) (T (U E D B D) (T (U D E F F) (K 
  (P D A)))))))))))))))))) (N (T (U B A D A) (T (U A B E E) (W C D (Y (T (U A C D D) (T (Q C A B) (T (P A E) (K (P B E))))) (Y (K (Q C A B)) (Y (K (P C A)) (N (
  T (Q C A B) (W E B (Y (K (U E B A A)) (Y (K (Q B E F)) (Y (T (Q B E F) (T (U E B A A) (K (U D E B D)))) (Y (K (Q B E F)) Z))))))))))))))))) (N (W A C (Y (T 
  (U C A B B) (W C E (Y (T (Q A C E) (W C B (Y (T (P C D) (T (Q D C A) (T (P C B) (K (P A B))))) (N (W A F (Y (W A E (Y (W C F (Y (K (V E C F E E)) Z)) Z)) Z)))
  ))) (N (W A F (Y (W A E (Y (W C F (Y (T (Q A C F) (W D F (Y (K (Q D C A)) (Y (K (P D C)) (Y (K (U C D F F)) (Y (K (V F A E F F)) Z)))))) (Y (W C B (Y (T 
  (Q A C B) (W E C (Y (T (P C E) (T (U E C F F) (T (Q A E C) (T (Q E A D) (K (P F C)))))) (Y (T (U E C F F) (T (V D A F B C) (K (Q C D A)))) (Y (T (U E C F F) (
  K (V D A F D D))) (Y (K (U E C F F)) Z)))))) Z)) Z))) Z)) Z)))))) (Y (W D E (Y (K (P A C)) (Y (T (P A C) (T (U C A B E) (W A E (Y (W D A (Y (K (P A D)) (Y (T 
  (Q D A C) (T (P A D) (K (P D C)))) (N (W A F Z))))) (N (W A F (Y (W C F (Y (W B C (Y (T (U B C F E) (T (P C B) (K (P B A)))) (Y (T (U B C F E) (K (P C B))) 
  (Y (K (U B C F E)) (Y (T (U B C F E) (K (V F A E F F))) Z))))) Z)) Z))))))) (Y (K (P A C)) (N (T (P A C) (W C D (Y (K (Q C A B)) (Y (K (P C A)) (Y (T 
  (Q C A B) (W D C (Y (T (P C D) (K (U A D C C))) (Y (K (P D C)) Z)))) Z)))))))))) (N (W A F (Y (W C B (Y (K (Q A C B)) (Y (W C D (Y (K (Q A C D)) (Y (K 
  (Q C A B)) (Y (K (P C A)) Z)))) (Y (K (V B A F B B)) Z)))) (Y (T (P A C) (T (Q C A B) (W A E (Y (W C B (Y (K (V B A E B B)) (Y (W C E (Y (W F B (Y (K 
  (Q A F B)) (Y (K (Q F A C)) (Y (K (P F A)) (Y (K (V B C E B B)) Z))))) Z)) Z))) Z)))) Z))))))))))))))
end Certs

theorem trivial_of_card_le_six {M : Type} [DecidableEq M] {op : M → M → M} (h : AtMostSix M) (H : Holds op) : ∀ a b : M, a = b :=
  have w := factsOf h H
  have hnd : check6 false .k2 initNd6 .main cert_9435_nd = true := by decide +kernel
  have hdg : check6 true .k2 initDg6 .main cert_9435_dg = true := by decide +kernel
  have diag : ∀ x, op x x = x := fun _ => Decidable.byContradiction fun ha =>
    sound6 w (fun hb => Bool.noConfusion hb) (valid6_set (valid_empty6 ha) (p := .A) (q := .A) (r := .B) rfl rfl rfl rfl) hnd
  fun a b => Decidable.byContradiction fun e =>
    sound6 w (fun _ => diag) (valid6_set (valid6_set (valid_empty6 (Ne.symm e))
      (p := .A) (q := .A) (r := .A) rfl rfl rfl (diag a)) (p := .B) (q := .B) (r := .B) rfl rfl rfl (diag b)) hdg
theorem no_model {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 6) : ¬ ∃ G : Fin n → Fin n → Fin n, ∀ x y, x = G y (G (G y x) (G x (G x y))) :=
  fun ⟨G, h⟩ => (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val (trivial_of_card_le_six (op := G) (finAtMostSix hi) h ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) lo⟩ ⟨1, lo⟩))
theorem no_model_2 : ¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y : Fin 2, x = G y (G (G y x) (G x (G x y))) := no_model (by decide) (by decide)
theorem no_model_3 : ¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y : Fin 3, x = G y (G (G y x) (G x (G x y))) := no_model (by decide) (by decide)
theorem no_model_4 : ¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y : Fin 4, x = G y (G (G y x) (G x (G x y))) := no_model (by decide) (by decide)
theorem no_model_5 : ¬ ∃ G : Fin 5 → Fin 5 → Fin 5, ∀ x y : Fin 5, x = G y (G (G y x) (G x (G x y))) := no_model (by decide) (by decide)
theorem no_model_6 : ¬ ∃ G : Fin 6 → Fin 6 → Fin 6, ∀ x y : Fin 6, x = G y (G (G y x) (G x (G x y))) := no_model (by decide) (by decide)
def mul (x y : Fin 7) : Fin 7 := ⟨(5 * x.val + 3 * y.val) % 7, Nat.mod_lt _ (by decide)⟩
theorem model_law9435 : ∀ x y : Fin 7, x = (mul y (mul (mul y x) (mul x (mul x y)))) := by decide +kernel
theorem model_law : ∀ x y : Fin 7, x = mul y (mul (mul y x) (mul x (mul x y))) := model_law9435
theorem model_not_trivial : (⟨0, by decide⟩ : Fin 7) ≠ (⟨1, by decide⟩ : Fin 7) := by decide
theorem law9435_not_implies_trivial : ¬ ∀ (M : Type) (op : M → M → M), (∀ x y : M, x = (op y (op (op y x) (op x (op x y))))) → ∀ x y : M, x = y :=
  fun H => model_not_trivial (H (Fin 7) mul model_law9435 (⟨0, by decide⟩ : Fin 7) (⟨1, by decide⟩ : Fin 7))
theorem model_not_commutative : (mul (⟨0, by decide⟩ : Fin 7) (⟨1, by decide⟩ : Fin 7)) ≠ (mul (⟨1, by decide⟩ : Fin 7) (⟨0, by decide⟩ : Fin 7)) := by decide
theorem law9435_not_implies_commutative : ¬ ∀ (M : Type) (op : M → M → M), (∀ x y : M, x = (op y (op (op y x) (op x (op x y))))) → ∀ x y : M, (op x y) = (op y x) :=
  fun H => model_not_commutative (H (Fin 7) mul model_law9435 (⟨0, by decide⟩ : Fin 7) (⟨1, by decide⟩ : Fin 7))
theorem model_not_associative : (mul (⟨0, by decide⟩ : Fin 7) (mul (⟨0, by decide⟩ : Fin 7) (⟨1, by decide⟩ : Fin 7))) ≠ (mul (mul (⟨0, by decide⟩ : Fin 7) (⟨0, by decide⟩ : Fin 7)) (⟨1, by decide⟩ : Fin 7)) := by decide
theorem law9435_not_implies_associative : ¬ ∀ (M : Type) (op : M → M → M), (∀ x y : M, x = (op y (op (op y x) (op x (op x y))))) → ∀ x y z : M, (op x (op y z)) = (op (op x y) z) :=
  fun H => model_not_associative (H (Fin 7) mul model_law9435 (⟨0, by decide⟩ : Fin 7) (⟨0, by decide⟩ : Fin 7) (⟨1, by decide⟩ : Fin 7))
theorem summary : (∃ G : Fin 7 → Fin 7 → Fin 7, ∀ x y : Fin 7, x = G y (G (G y x) (G x (G x y)))) ∧ (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y : Fin 2, x = G y (G (G y x) (G x (G x y)))) ∧ (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y : Fin 3, x = G y (G (G y x) (G x (G x y)))) ∧ (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y : Fin 4, x = G y (G (G y x) (G x (G x y)))) :=
  ⟨⟨mul, model_law⟩, no_model_2, no_model_3, no_model_4⟩
theorem minimal_model_7 : (∃ G : Fin 7 → Fin 7 → Fin 7, ∀ x y : Fin 7, x = G y (G (G y x) (G x (G x y)))) ∧ (¬ ∃ G : Fin 2 → Fin 2 → Fin 2, ∀ x y : Fin 2, x = G y (G (G y x) (G x (G x y)))) ∧ (¬ ∃ G : Fin 3 → Fin 3 → Fin 3, ∀ x y : Fin 3, x = G y (G (G y x) (G x (G x y)))) ∧ (¬ ∃ G : Fin 4 → Fin 4 → Fin 4, ∀ x y : Fin 4, x = G y (G (G y x) (G x (G x y)))) ∧ (¬ ∃ G : Fin 5 → Fin 5 → Fin 5, ∀ x y : Fin 5, x = G y (G (G y x) (G x (G x y)))) ∧ (¬ ∃ G : Fin 6 → Fin 6 → Fin 6, ∀ x y : Fin 6, x = G y (G (G y x) (G x (G x y)))) :=
  ⟨⟨mul, model_law⟩, no_model_2, no_model_3, no_model_4, no_model_5, no_model_6⟩

end Crystal.Order5.Law9435
