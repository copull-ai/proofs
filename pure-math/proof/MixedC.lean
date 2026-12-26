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

Finite mixed van der Waerden lower bounds W(3, k) > N.
Each colouring is given by its sorted red list in [0, N); red 3-AP avoidance is
checked by two-pointer merge and blue k-AP avoidance by residue-class gap scans.
-/

namespace MixedCertificate

def Mono (c : Nat → Bool) (b : Bool) (k n : Nat) : Prop :=
  ∃ a d, 0 < d ∧ a + (k-1)*d < n ∧ ∀ i, i < k → c (a+i*d) = b

def GoodColouring (N k : Nat) (c : Nat → Bool) : Prop :=
  (∀ a d, 1 ≤ a → 1 ≤ d → a + 2 * d ≤ N →
      ¬ (c a = true ∧ c (a + d) = true ∧ c (a + 2 * d) = true)) ∧
  (∀ a d, 1 ≤ a → 1 ≤ d → a + (k - 1) * d ≤ N → ¬ ∀ j, j < k → c (a + j * d) = false)

def translated (c : Nat → Bool) (x : Nat) : Bool := c (x-1)

private theorem both {x y : Bool} (e : (x && y) = true) : x = true ∧ y = true := by
  cases x with | false => exact False.elim (Bool.noConfusion e) | true => exact ⟨rfl, e⟩

private theorem either {x y : Bool} (e : (x || y) = true) : x = true ∨ y = true := by
  cases x with | false => exact Or.inr e | true => exact Or.inl rfl

private theorem lt_of_ble_false : ∀ {a b : Nat}, Nat.ble a b = false → b < a
  | 0, _, h => False.elim (Bool.noConfusion h)
  | a + 1, 0, _ => Nat.succ_pos a
  | _ + 1, _ + 1, h => Nat.succ_lt_succ (lt_of_ble_false h)

private theorem dropRight (t : Nat) : ∀ u, t + u - u = t
  | 0 => rfl | u + 1 => (Nat.succ_sub_succ (t + u) u).trans (dropRight t u)

private theorem addM (a b : Nat) : ∀ c, (a + b) * c = a * c + b * c
  | 0 => rfl
  | c + 1 => by rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, addM a b c, Nat.add_assoc, Nat.add_left_comm (b * c) a b, ← Nat.add_assoc]

private theorem cancelLeft : ∀ {a b c : Nat}, a + b ≤ a + c → b ≤ c
  | 0, _, _, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | _ + 1, _, _, h => by rw [Nat.succ_add, Nat.succ_add] at h; exact cancelLeft (Nat.le_of_succ_le_succ h)

private theorem mulCancelRight {a b d : Nat} (hd : 0 < d) (h : a * d ≤ b * d) : a ≤ b :=
  Nat.le_of_not_gt fun hlt => Nat.not_lt_of_ge h (by
    have h1 : (b + 1) * d ≤ a * d := Nat.mul_le_mul_right d hlt
    have h2 : b * d < b * d + d := Nat.lt_add_of_pos_right hd
    rw [← Nat.succ_mul] at h2; exact Nat.lt_of_lt_of_le h2 h1)

private theorem subAdd {a b : Nat} (h : b ≤ a) : b + (a - b) = a := by
  induction b generalizing a with
  | zero => rw [Nat.zero_add]; rfl
  | succ b ih => cases a with
    | zero => exact False.elim (Nat.not_lt_zero b h)
    | succ a => rw [Nat.succ_sub_succ, Nat.succ_add]; exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

private theorem exists_qr (d : Nat) (hd : 0 < d) : ∀ a, ∃ q t, q < d ∧ q + t * d = a
  | 0 => ⟨0, 0, hd, by rw [Nat.zero_mul, Nat.add_zero]⟩
  | a + 1 => by
    obtain ⟨q, t, hq, heq⟩ := exists_qr d hd a
    cases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hq) with
    | inl h =>
      refine ⟨0, t + 1, hd, ?_⟩
      have h1 : 0 + (t + 1) * d = d + t * d := by rw [Nat.zero_add, Nat.succ_mul, Nat.add_comm]
      have h2 : d + t * d = (q + t * d) + 1 := by rw [← h, Nat.succ_add]
      exact h1.trans (h2.trans (congrArg Nat.succ heq))
    | inr h => exact ⟨q + 1, t, h, by rw [Nat.succ_add, heq]⟩

def memList (rs : List Nat) (x : Nat) : Bool :=
  match rs with | [] => false | r :: rest => Nat.beq x r || memList rest x

private theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl | n + 1 => beq_self n

private theorem memList_true_iff {x : Nat} : ∀ {rs : List Nat}, memList rs x = true ↔ x ∈ rs
  | [] => ⟨fun h => False.elim (Bool.noConfusion h), fun h => nomatch h⟩
  | r :: rest => ⟨fun h => by
      unfold memList at h; cases hb : Nat.beq x r
      · rw [hb, Bool.false_or] at h; exact List.Mem.tail r ((memList_true_iff (rs := rest)).mp h)
      · rw [Nat.eq_of_beq_eq_true hb]; exact List.Mem.head rest,
    fun h => by unfold memList; cases h with
      | head => rw [beq_self x]; rfl | tail _ h' => rw [(memList_true_iff (rs := rest)).mpr h', Bool.or_true]⟩

private theorem mem_cons_cases {x y : Nat} {ys : List Nat} (h : x ∈ y :: ys) : x = y ∨ x ∈ ys := by
  cases h with | head => exact Or.inl rfl | tail _ h' => exact Or.inr h'

def isSorted : List Nat → Bool
  | [] => true
  | a :: rest => match rest with | [] => true | b :: _ => Nat.ble (a + 1) b && isSorted rest

private theorem sorted_tail {a : Nat} {rest : List Nat} (h : isSorted (a :: rest) = true) : isSorted rest = true := by
  cases rest with | nil => rfl | cons _ _ => exact (both h).2

private theorem sorted_lt {a : Nat} : ∀ {rest : List Nat}, isSorted (a :: rest) = true → ∀ {x : Nat}, x ∈ rest → a < x
  | [], _, _, hx => nomatch hx
  | _ :: _, hs, _, hx => by
    have ⟨hab, hrest⟩ := both hs; have hlt := Nat.le_of_ble_eq_true hab
    cases hx with | head => exact hlt | tail _ hx' => exact Nat.lt_trans hlt (sorted_lt hrest hx')

def advance (t : Nat) : List Nat → Option (List Nat)
  | [] => some []
  | c :: cs => match Nat.ble c t with
    | true => match Nat.ble t c with | true => none | false => advance t cs
    | false => some (c :: cs)

private theorem advance_sound {t : Nat} : ∀ {cs cs' : List Nat}, isSorted cs = true → advance t cs = some cs' →
    t ∉ cs ∧ isSorted cs' = true ∧ (∀ x, x ∈ cs → t < x → x ∈ cs')
  | [], _, _, he => by cases he; exact ⟨(fun h => nomatch h), rfl, (fun _ h _ => nomatch h)⟩
  | c :: cs, _, hs, he => by
    unfold advance at he; cases h1 : Nat.ble c t
    · rw [h1] at he; dsimp only at he; cases he; have htc := lt_of_ble_false h1
      refine ⟨fun hm => ?_, hs, fun _ hx _ => hx⟩
      cases hm with | head => exact Nat.lt_irrefl t htc | tail _ hm' => exact Nat.lt_irrefl t (Nat.lt_trans htc (sorted_lt hs hm'))
    · rw [h1] at he; dsimp only at he; cases h2 : Nat.ble t c
      · rw [h2] at he; dsimp only at he; have hct := lt_of_ble_false h2
        have ⟨hnot, hs', hcov⟩ := advance_sound (sorted_tail hs) he
        refine ⟨fun hm => ?_, hs', fun x hx htx => ?_⟩
        · cases hm with | head => exact Nat.lt_irrefl t hct | tail _ hm' => exact hnot hm'
        · cases hx with | head => exact False.elim (Nat.lt_irrefl t (Nat.lt_trans htx hct)) | tail _ hx' => exact hcov x hx' htx
      · rw [h2] at he; dsimp only at he; nomatch he

def checkFrom (a : Nat) : List Nat → List Nat → Bool
  | [], _ => true
  | b :: bs, cs => match advance (b + (b - a)) cs with | none => false | some cs' => checkFrom a bs cs'

private theorem checkFrom_sound {a : Nat} {orig : List Nat} :
    ∀ {bs cs : List Nat} {lb : Nat}, isSorted bs = true → isSorted cs = true →
      (∀ x, x ∈ orig → lb ≤ x → x ∈ cs) → (∀ b, b ∈ bs → a < b ∧ lb ≤ b + (b - a)) →
      checkFrom a bs cs = true → ∀ b, b ∈ bs → b + (b - a) ∉ orig
  | [], _, _, _, _, _, _, _, _, hb => nomatch hb
  | b :: bs, cs, _, hbs, hcs, hcov, hlb, hok, b', hb' => by
    unfold checkFrom at hok; cases hadv : advance (b + (b - a)) cs with
    | none => rw [hadv] at hok; exact Bool.noConfusion hok
    | some cs' =>
      rw [hadv] at hok; dsimp only at hok
      have ⟨hnot, hcs', hkeep⟩ := advance_sound hcs hadv; have ⟨hab, hlb_b⟩ := hlb b (List.Mem.head bs)
      cases hb' with
      | head => exact fun hm => hnot (hcov _ hm hlb_b)
      | tail _ hb'' =>
        refine checkFrom_sound (lb := b + (b - a)) (sorted_tail hbs) hcs' (fun x hx hle => ?_) (fun u hu => ?_) hok b' hb''
        · have hx_cs := hcov x hx (Nat.le_trans hlb_b hle)
          cases Nat.eq_or_lt_of_le hle with | inl heq => exact False.elim (hnot (heq ▸ hx_cs)) | inr hlt => exact hkeep x hx_cs hlt
        · have hbu := sorted_lt hbs hu
          exact ⟨Nat.lt_trans hab hbu, Nat.add_le_add (Nat.le_of_lt hbu) (Nat.sub_le_sub_right (Nat.le_of_lt hbu) a)⟩

def redOK : List Nat → Bool
  | [] => true | a :: rest => checkFrom a rest rest && redOK rest

private theorem redOK_sound : ∀ {rs : List Nat}, isSorted rs = true → redOK rs = true →
    ∀ {a b : Nat}, a ∈ rs → b ∈ rs → a < b → b + (b - a) ∉ rs
  | [], _, _, _, _, ha, _, _ => nomatch ha
  | x :: rest, hs, hr, a, b, ha, hb, hab => by
    have ⟨hcf, hrest⟩ := both hr
    rcases mem_cons_cases ha with rfl | ha'
    · rcases mem_cons_cases hb with hba | hb'
      · exact False.elim (Nat.lt_irrefl b (hba ▸ hab))
      · have hnot := checkFrom_sound (orig := rest) (lb := a) (sorted_tail hs) (sorted_tail hs) (fun _ hx _ => hx)
          (fun u hu => ⟨sorted_lt hs hu, Nat.le_trans (Nat.le_of_lt (sorted_lt hs hu)) (Nat.le_add_right u _)⟩) hcf b hb'
        intro hm; rcases mem_cons_cases hm with heq | hm'
        · have hlt : a < b + (b - a) := Nat.lt_of_lt_of_le hab (Nat.le_add_right b _); rw [heq] at hlt; exact Nat.lt_irrefl a hlt
        · exact hnot hm'
    · rcases mem_cons_cases hb with rfl | hb'
      · exact False.elim (Nat.lt_irrefl b (Nat.lt_trans (sorted_lt hs ha') hab))
      · intro hm; rcases mem_cons_cases hm with heq | hm'
        · have hlt : x < b + (b - a) := Nat.lt_trans (sorted_lt hs ha') (Nat.lt_of_lt_of_le hab (Nat.le_add_right b _)); rw [heq] at hlt; exact Nat.lt_irrefl x hlt
        · exact redOK_sound (sorted_tail hs) hrest ha' hb' hab hm'

def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true | n + 1 => p n && allBelow p n

private theorem allBelow_sound {p : Nat → Bool} : ∀ {n : Nat}, allBelow p n = true → ∀ i, i < n → p i = true
  | 0, _, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | n + 1, h, i, hi => by
    have ⟨hn, hrest⟩ := both h
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with | inl heq => exact heq.symm ▸ hn | inr hlt => exact allBelow_sound hrest i hlt

def checkClass (n span d next : Nat) : List Nat → Bool
  | [] => false
  | r :: rs => match Nat.ble next r && Nat.beq (next + ((r - next) / d) * d) r with
    | false => checkClass n span d next rs
    | true => Nat.ble r (next + span) && (Nat.ble n (r + d + span) || checkClass n span d (r + d) rs)

private theorem checkClass_sound {n k d : Nat} (hk : 0 < k) (hd : 0 < d) :
    ∀ {rs : List Nat} {next : Nat}, (Nat.ble n (next + (k - 1) * d) || checkClass n ((k - 1) * d) d next rs) = true →
      ∀ t, next + t * d + (k - 1) * d < n → ∃ i, i < k ∧ next + t * d + i * d ∈ rs
  | [], _, hc, _, hlt => by
    rcases either hc with hdone | hfalse
    · exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_ble_eq_true hdone) (Nat.add_le_add_right (Nat.le_add_right _ _) _)) hlt)
    · exact False.elim (Bool.noConfusion hfalse)
  | r :: rs, next, hc, t, hlt => by
    rcases either hc with hdone | hcc
    · exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_ble_eq_true hdone) (Nat.add_le_add_right (Nat.le_add_right _ _) _)) hlt)
    · unfold checkClass at hcc
      cases hm : (Nat.ble next r && Nat.beq (next + ((r - next) / d) * d) r)
      · rw [hm] at hcc; dsimp only at hcc
        obtain ⟨i, hi, hmem⟩ := checkClass_sound hk hd (by rw [hcc, Bool.or_true]) t hlt; exact ⟨i, hi, List.Mem.tail r hmem⟩
      · rw [hm] at hcc; dsimp only at hcc
        have ⟨hrle, hrest⟩ := both hcc; let q := (r - next) / d
        have hr_eq : next + q * d = r := Nat.eq_of_beq_eq_true (both hm).2
        cases Nat.lt_or_ge q t with
        | inl hqt =>
          let t' := t - (q + 1)
          have heq : r + d + t' * d = next + t * d := by
            rw [← hr_eq, Nat.add_assoc next (q * d) d, ← Nat.succ_mul, Nat.add_assoc next ((q + 1) * d), ← addM (q + 1) t' d, subAdd hqt]
          obtain ⟨i, hi, hmem⟩ := checkClass_sound hk hd hrest t' (heq.symm ▸ hlt); exact ⟨i, hi, heq ▸ List.Mem.tail r hmem⟩
        | inr htq =>
          let i := q - t
          have hhit : next + t * d + i * d = r := by rw [Nat.add_assoc, ← addM t i d, subAdd htq, hr_eq]
          have hi_le : i ≤ k - 1 := Nat.le_trans (Nat.sub_le q t) (mulCancelRight hd (cancelLeft (hr_eq.symm ▸ Nat.le_of_ble_eq_true hrle)))
          have hk1 : k - 1 + 1 = k := by rw [Nat.add_comm]; exact subAdd hk
          exact ⟨i, hk1 ▸ Nat.lt_succ_of_le hi_le, hhit.symm ▸ List.Mem.head rs⟩

def blueOK (n k b : Nat) (rs : List Nat) : Bool :=
  allBelow (fun i => let d := i + 1; let s := (k - 1) * d; allBelow (fun q => Nat.ble n (q + s) || checkClass n s d q rs) d) b

def certOK (n k b : Nat) (rs : List Nat) : Bool :=
  Nat.ble 1 k && Nat.ble n ((k - 1) * (b + 1)) && isSorted rs && redOK rs && blueOK n k b rs

private theorem certSafe {n k b : Nat} {rs : List Nat} (hc : certOK n k b rs = true) :
    (∀ a d, 0 < d → memList rs a = true → memList rs (a + d) = true → memList rs (a + 2 * d) = false) ∧
    (∀ a d, 0 < d → a + (k - 1) * d < n → ∃ i, i < k ∧ memList rs (a + i * d) = true) := by
  have ⟨h1, hblue⟩ := both hc; have ⟨h2, hred⟩ := both h1; have ⟨h3, hsort⟩ := both h2; have ⟨hk, hbound⟩ := both h3
  refine ⟨fun a d hd fa fb => ?_, fun a d hd he => ?_⟩
  · cases h2d : memList rs (a + 2 * d)
    · rfl
    · exfalso
      have hnot := redOK_sound hsort hred (memList_true_iff.mp fa) (memList_true_iff.mp fb) (Nat.lt_add_of_pos_right hd)
      have h2 : (a + d) + ((a + d) - a) = a + 2 * d := by
        have hsub : a + d - a = d := by rw [Nat.add_comm a d]; exact dropRight d a
        rw [hsub, Nat.two_mul, Nat.add_assoc]
      rw [h2] at hnot; exact hnot (memList_true_iff.mp h2d)
  · have hd_lt : d < b + 1 := Nat.lt_of_not_ge fun hge =>
      Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_ble_eq_true hbound) (Nat.le_trans (Nat.mul_le_mul_left (k - 1) hge) (Nat.le_add_left _ a))) he
    cases d with | zero => exact False.elim (Nat.not_lt_zero 0 hd) | succ j =>
      obtain ⟨q, t, hq, haeq⟩ := exists_qr (j + 1) hd a
      have hcls := allBelow_sound (allBelow_sound hblue j (Nat.lt_of_succ_lt_succ hd_lt)) q hq
      obtain ⟨i, hi, hm⟩ := checkClass_sound (Nat.le_of_ble_eq_true hk) hd hcls t (haeq.symm ▸ he)
      exact ⟨i, hi, memList_true_iff.mpr (haeq ▸ hm)⟩

theorem translateGood {n k b : Nat} {rs : List Nat} (hc : certOK n k b rs = true) :
    GoodColouring n k (translated (memList rs)) := by
  have ⟨hR, hB⟩ := certSafe hc
  refine ⟨fun a d ha hd e f => ?_, fun a d ha hd e f => ?_⟩
  · cases a with | zero => exact Nat.not_lt_zero 0 ha | succ a =>
      rw [Nat.succ_add] at e; obtain ⟨fa, fb, fc⟩ := f; unfold translated at fa fb fc; rw [Nat.succ_add] at fb fc
      exact Bool.noConfusion (fc.symm.trans (hR a d hd fa fb))
  · cases a with | zero => exact Nat.not_lt_zero 0 ha | succ a =>
      rw [Nat.succ_add] at e; obtain ⟨i, hi, hm⟩ := hB a d hd e
      have fj := f i hi; unfold translated at fj; rw [Nat.succ_add] at fj; exact Bool.noConfusion (fj.symm.trans hm)

theorem lowerBound {n k b : Nat} {rs : List Nat} (hc : certOK n k b rs = true)
    (p : Nat) (h : ∀ c, Mono c true 3 p ∨ Mono c false k p) : n + 1 ≤ p := by
  have ⟨hR, hB⟩ := certSafe hc; apply Nat.lt_of_not_ge; intro small
  cases h (memList rs) with
  | inl t =>
    obtain ⟨a, d, hd, _, f⟩ := t
    have r := f 0 (by decide); have s := f 1 (by decide); have z := f 2 (by decide)
    rw [Nat.zero_mul, Nat.add_zero] at r; rw [Nat.one_mul] at s; exact Bool.noConfusion (z.symm.trans (hR a d hd r s))
  | inr t =>
    obtain ⟨a, d, hd, e, f⟩ := t
    obtain ⟨i, hi, hm⟩ := hB a d hd (Nat.lt_of_lt_of_le e small); exact Bool.noConfusion ((f i hi).symm.trans hm)

end MixedCertificate

namespace MixedProgression28
open MixedCertificate
private def reds : List Nat :=
  [27, 38, 61, 63, 80, 94, 111, 132, 137, 154, 156, 168, 169, 172, 174, 178, 185, 186, 205, 209, 215, 230, 243, 265, 280, 294, 296, 297, 302, 326,
   331, 333, 359, 378, 390, 394, 396, 400, 405, 413, 431, 442, 444, 452, 470, 482, 487, 501, 502, 505, 507, 511, 519, 538, 542, 548, 563, 576, 593,
   598, 613, 627, 629, 630, 649, 659, 664, 666, 692, 711, 723, 733, 738, 740, 764, 775, 785, 798, 815]
def paint : Nat → Bool := memList reds
private theorem cert : certOK 826 28 30 reds = true := by decide +kernel
theorem good_colouring_3_28_826 : GoodColouring 826 28 (translated paint) := translateGood cert
theorem exists_good_colouring_3_28_826 : ∃ c : Nat → Bool, GoodColouring 826 28 c := ⟨translated paint, good_colouring_3_28_826⟩
theorem W_3_28_lower (n : Nat) (h : ∀ c, Mono c true 3 n ∨ Mono c false 28 n) : 827 ≤ n := lowerBound cert n h
end MixedProgression28

namespace MixedProgression29
open MixedCertificate
private def reds : List Nat :=
  [15, 37, 56, 74, 93, 115, 118, 126, 152, 154, 167, 185, 192, 200, 201, 204, 222, 228, 229, 231, 242, 249, 263, 265, 268, 286, 303, 311, 316, 337,
   339, 342, 348, 360, 386, 397, 423, 426, 427, 444, 448, 459, 464, 485, 487, 490, 497, 518, 533, 534, 537, 555, 561, 562, 564, 575, 582, 596, 598,
   601, 611, 619, 629, 636, 644, 649, 670, 672, 675, 693, 719, 722, 730, 756, 760, 777, 784, 797, 823, 830, 858]
def paint : Nat → Bool := memList reds
private theorem cert : certOK 867 29 30 reds = true := by decide +kernel
theorem good_colouring_3_29_867 : GoodColouring 867 29 (translated paint) := translateGood cert
theorem exists_good_colouring_3_29_867 : ∃ c : Nat → Bool, GoodColouring 867 29 c := ⟨translated paint, good_colouring_3_29_867⟩
theorem W_3_29_lower (n : Nat) (h : ∀ c, Mono c true 3 n ∨ Mono c false 29 n) : 868 ≤ n := lowerBound cert n h
end MixedProgression29

namespace MixedProgression30
open MixedCertificate
private def reds : List Nat :=
  [22, 39, 62, 89, 97, 99, 108, 110, 133, 146, 163, 171, 178, 188, 200, 207, 208, 224, 225, 239, 247, 256, 258, 282, 289, 318, 326, 330, 335, 358,
   367, 369, 372, 373, 385, 387, 410, 422, 437, 441, 461, 466, 483, 484, 496, 498, 504, 533, 540, 541, 543, 554, 557, 572, 580, 591, 615, 622, 651,
   659, 665, 668, 669, 688, 691, 700, 702, 706, 718, 720, 737, 763, 765, 770, 794, 811, 816, 817, 831, 844, 848, 876, 887]
def paint : Nat → Bool := memList reds
private theorem cert : certOK 902 30 31 reds = true := by decide +kernel
theorem good_colouring_3_30_902 : GoodColouring 902 30 (translated paint) := translateGood cert
theorem exists_good_colouring_3_30_902 : ∃ c : Nat → Bool, GoodColouring 902 30 c := ⟨translated paint, good_colouring_3_30_902⟩
theorem W_3_30_lower (n : Nat) (h : ∀ c, Mono c true 3 n ∨ Mono c false 30 n) : 903 ≤ n := lowerBound cert n h
end MixedProgression30

namespace MixedProgression31
open MixedCertificate
private def reds : List Nat :=
  [12, 32, 49, 60, 70, 74, 79, 94, 107, 122, 141, 142, 153, 158, 172, 181, 187, 189, 200, 218, 234, 251, 260, 266, 275, 277, 282, 291, 311, 328, 334,
   353, 358, 384, 399, 416, 420, 430, 437, 451, 463, 466, 478, 492, 499, 509, 513, 530, 545, 571, 576, 595, 601, 618, 638, 647, 652, 654, 663, 669,
   678, 695, 711, 729, 740, 742, 748, 757, 771, 776, 787, 788, 807, 822, 835, 850, 855, 859, 869, 880, 897, 917]
def paint : Nat → Bool := memList reds
private theorem cert : certOK 930 31 30 reds = true := by decide +kernel
theorem good_colouring_3_31_930 : GoodColouring 930 31 (translated paint) := translateGood cert
theorem exists_good_colouring_3_31_930 : ∃ c : Nat → Bool, GoodColouring 930 31 c := ⟨translated paint, good_colouring_3_31_930⟩
theorem W_3_31_lower (n : Nat) (h : ∀ c, Mono c true 3 n ∨ Mono c false 31 n) : 931 ≤ n := lowerBound cert n h
end MixedProgression31

namespace MixedProgression32
open MixedCertificate
private def reds : List Nat :=
  [15, 42, 48, 60, 65, 80, 85, 102, 131, 154, 157, 163, 171, 191, 194, 196, 213, 227, 233, 237, 245, 250, 264, 274, 289, 318, 326, 342, 353, 355,
   356, 375, 376, 379, 393, 400, 422, 450, 453, 455, 464, 472, 487, 501, 504, 529, 540, 546, 548, 566, 577, 578, 583, 612, 622, 634, 635, 644, 651,
   659, 671, 675, 686, 688, 689, 718, 733, 751, 755, 768, 782, 788, 805, 819, 823, 834, 857, 860, 873, 881, 910, 931, 934, 940, 945, 968, 977]
def paint : Nat → Bool := memList reds
private theorem cert : certOK 1006 32 32 reds = true := by decide +kernel
theorem good_colouring_3_32_1006 : GoodColouring 1006 32 (translated paint) := translateGood cert
theorem exists_good_colouring_3_32_1006 : ∃ c : Nat → Bool, GoodColouring 1006 32 c := ⟨translated paint, good_colouring_3_32_1006⟩
theorem W_3_32_lower (n : Nat) (h : ∀ c, Mono c true 3 n ∨ Mono c false 32 n) : 1007 ≤ n := lowerBound cert n h
end MixedProgression32

namespace MixedProgression33
open MixedCertificate
private def reds : List Nat :=
  [29, 36, 51, 63, 85, 100, 103, 122, 124, 140, 153, 179, 196, 198, 210, 211, 216, 227, 233, 247, 264, 285, 288, 302, 325, 331, 336, 338, 358, 368,
   373, 383, 399, 401, 420, 432, 433, 438, 442, 447, 450, 479, 486, 494, 524, 529, 549, 560, 561, 580, 595, 597, 603, 618, 635, 664, 671, 692, 701,
   706, 714, 729, 734, 753, 765, 775, 780, 783, 788, 806, 808, 812, 827, 857, 876, 877, 880, 891, 894, 914, 917, 928, 956, 975, 988, 993, 1014, 1024,
   1049]
def paint : Nat → Bool := memList reds
private theorem cert : certOK 1063 33 33 reds = true := by decide +kernel
theorem good_colouring_3_33_1063 : GoodColouring 1063 33 (translated paint) := translateGood cert
theorem exists_good_colouring_3_33_1063 : ∃ c : Nat → Bool, GoodColouring 1063 33 c := ⟨translated paint, good_colouring_3_33_1063⟩
-- The certified value 1064 is weaker than the best published bound for `k = 33` (1084); the name records the proved value.
theorem W_3_33_lower_1064 (n : Nat) (h : ∀ c, Mono c true 3 n ∨ Mono c false 33 n) : 1064 ≤ n := lowerBound cert n h
end MixedProgression33
