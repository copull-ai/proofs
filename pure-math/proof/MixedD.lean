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

namespace MixedProgression34
open MixedCertificate
private def reds : List Nat :=
  [32, 40, 42, 51, 81, 105, 109, 110, 121, 125, 143, 146, 156, 162, 179, 195, 216, 217, 220, 229, 230, 232, 264, 283, 290, 303, 310, 328, 332, 340,
   341, 368, 375, 378, 380, 405, 406, 414, 417, 421, 443, 468, 479, 491, 512, 523, 542, 549, 550, 579, 587, 591, 606, 634, 636, 637, 658, 660, 665,
   673, 676, 697, 698, 727, 735, 754, 764, 775, 784, 813, 819, 821, 822, 824, 828, 856, 859, 865, 898, 923, 930, 956, 967, 970, 994, 997, 999, 1009,
   1023, 1034, 1046, 1067, 1080, 1097, 1105, 1109]
def paint : Nat → Bool := memList reds
private theorem cert : certOK 1143 34 34 reds = true := by decide +kernel
theorem good_colouring_3_34_1143 : GoodColouring 1143 34 (translated paint) := translateGood cert
theorem exists_good_colouring_3_34_1143 : ∃ c : Nat → Bool, GoodColouring 1143 34 c := ⟨translated paint, good_colouring_3_34_1143⟩
theorem W_3_34_lower (n : Nat) (h : ∀ c, Mono c true 3 n ∨ Mono c false 34 n) : 1144 ≤ n := lowerBound cert n h
end MixedProgression34

namespace MixedProgression35
open MixedCertificate
private def reds : List Nat :=
  [34, 59, 68, 91, 95, 96, 107, 137, 145, 150, 165, 181, 189, 211, 218, 224, 238, 261, 263, 276, 279, 292, 300, 312, 313, 318, 322, 330, 349, 355,
   359, 364, 367, 374, 409, 429, 438, 440, 446, 464, 475, 478, 497, 501, 520, 522, 552, 571, 575, 608, 609, 612, 618, 646, 663, 688, 692, 705, 707,
   725, 734, 736, 757, 771, 794, 803, 810, 818, 840, 853, 873, 885, 908, 910, 919, 921, 927, 941, 956, 966, 982, 984, 995, 1003, 1019, 1033, 1038,
   1052, 1077, 1090, 1112, 1136, 1143, 1144, 1169]
def paint : Nat → Bool := memList reds
private theorem cert : certOK 1204 35 35 reds = true := by decide +kernel
theorem good_colouring_3_35_1204 : GoodColouring 1204 35 (translated paint) := translateGood cert
theorem exists_good_colouring_3_35_1204 : ∃ c : Nat → Bool, GoodColouring 1204 35 c := ⟨translated paint, good_colouring_3_35_1204⟩
theorem W_3_35_lower (n : Nat) (h : ∀ c, Mono c true 3 n ∨ Mono c false 35 n) : 1205 ≤ n := lowerBound cert n h
end MixedProgression35

namespace MixedProgression36
open MixedCertificate
private def reds : List Nat :=
  [10, 44, 61, 74, 81, 93, 119, 121, 126, 132, 135, 148, 155, 185, 187, 192, 210, 237, 259, 261, 274, 278, 280, 283, 284, 298, 304, 321, 354, 357,
   377, 378, 380, 385, 389, 415, 426, 459, 465, 468, 483, 491, 502, 520, 537, 542, 563, 580, 594, 600, 613, 617, 629, 631, 666, 676, 687, 718, 722,
   728, 755, 765, 777, 784, 787, 821, 824, 835, 838, 859, 866, 870, 895, 912, 932, 933, 935, 940, 944, 962, 970, 987, 1009, 1036, 1038, 1044, 1061,
   1088, 1092, 1097, 1098, 1112, 1117, 1120, 1129, 1131, 1154, 1171, 1192, 1221, 1223]
def paint : Nat → Bool := memList reds
private theorem cert : certOK 1257 36 35 reds = true := by decide +kernel
theorem good_colouring_3_36_1257 : GoodColouring 1257 36 (translated paint) := translateGood cert
theorem exists_good_colouring_3_36_1257 : ∃ c : Nat → Bool, GoodColouring 1257 36 c := ⟨translated paint, good_colouring_3_36_1257⟩
theorem W_3_36_lower (n : Nat) (h : ∀ c, Mono c true 3 n ∨ Mono c false 36 n) : 1258 ≤ n := lowerBound cert n h
end MixedProgression36

namespace MixedProgression37
open MixedCertificate
private def reds : List Nat :=
  [5, 39, 62, 65, 78, 79, 98, 113, 123, 136, 152, 177, 197, 215, 223, 224, 232, 234, 247, 250, 261, 284, 293, 326, 330, 337, 357, 372, 394, 395, 398,
   411, 419, 446, 469, 472, 474, 478, 511, 515, 530, 542, 560, 579, 580, 583, 585, 589, 597, 620, 653, 676, 678, 707, 708, 713, 745, 752, 770, 774,
   789, 811, 816, 824, 839, 875, 881, 898, 918, 922, 927, 929, 953, 964, 996, 1009, 1011, 1023, 1027, 1040, 1046, 1061, 1064, 1075, 1103, 1134, 1135,
   1138, 1140, 1149, 1152, 1157, 1185, 1187, 1188, 1196, 1226, 1231, 1246, 1263, 1282, 1297, 1319, 1320, 1332]
def paint : Nat → Bool := memList reds
private theorem cert : certOK 1338 37 37 reds = true := by decide +kernel
theorem good_colouring_3_37_1338 : GoodColouring 1338 37 (translated paint) := translateGood cert
theorem exists_good_colouring_3_37_1338 : ∃ c : Nat → Bool, GoodColouring 1338 37 c := ⟨translated paint, good_colouring_3_37_1338⟩
theorem W_3_37_lower (n : Nat) (h : ∀ c, Mono c true 3 n ∨ Mono c false 37 n) : 1339 ≤ n := lowerBound cert n h
end MixedProgression37

namespace MixedProgression38
open MixedCertificate
private def reds : List Nat :=
  [34, 49, 57, 71, 94, 96, 109, 133, 146, 160, 162, 163, 192, 197, 200, 225, 236, 244, 274, 279, 299, 308, 311, 330, 331, 353, 368, 382, 390, 408,
   409, 414, 441, 445, 447, 458, 479, 496, 515, 525, 538, 540, 562, 569, 607, 614, 630, 644, 651, 664, 673, 706, 711, 717, 737, 741, 752, 774, 775,
   780, 799, 828, 866, 873, 885, 889, 900, 908, 922, 923, 928, 963, 969, 974, 1000, 1006, 1007, 1011, 1039, 1050, 1056, 1080, 1085, 1108, 1117, 1130,
   1147, 1161, 1162, 1167, 1188, 1199, 1233, 1241, 1243, 1258, 1264, 1292, 1300, 1302, 1309, 1310, 1330, 1347]
def paint : Nat → Bool := memList reds
private theorem cert : certOK 1378 38 37 reds = true := by decide +kernel
theorem good_colouring_3_38_1378 : GoodColouring 1378 38 (translated paint) := translateGood cert
theorem exists_good_colouring_3_38_1378 : ∃ c : Nat → Bool, GoodColouring 1378 38 c := ⟨translated paint, good_colouring_3_38_1378⟩
theorem W_3_38_lower (n : Nat) (h : ∀ c, Mono c true 3 n ∨ Mono c false 38 n) : 1379 ≤ n := lowerBound cert n h
end MixedProgression38

namespace MixedProgression39
open MixedCertificate
private def reds : List Nat :=
  [2, 7, 21, 56, 58, 79, 101, 121, 129, 132, 169, 190, 193, 194, 203, 228, 241, 247, 275, 294, 306, 314, 321, 352, 358, 375, 380, 407, 412, 413, 442,
   445, 450, 453, 460, 479, 506, 524, 528, 536, 553, 565, 571, 574, 597, 601, 608, 613, 650, 675, 684, 701, 708, 722, 724, 759, 786, 823, 830, 833,
   839, 856, 872, 876, 886, 894, 906, 909, 934, 950, 978, 980, 983, 987, 997, 1015, 1017, 1018, 1055, 1078, 1079, 1091, 1116, 1145, 1152, 1182, 1183,
   1189, 1190, 1194, 1227, 1230, 1231, 1237, 1240, 1256, 1261, 1269, 1274, 1304, 1313, 1336, 1341, 1374, 1387]
def paint : Nat → Bool := memList reds
private theorem cert : certOK 1418 39 37 reds = true := by decide +kernel
theorem good_colouring_3_39_1418 : GoodColouring 1418 39 (translated paint) := translateGood cert
theorem exists_good_colouring_3_39_1418 : ∃ c : Nat → Bool, GoodColouring 1418 39 c := ⟨translated paint, good_colouring_3_39_1418⟩
theorem W_3_39_lower (n : Nat) (h : ∀ c, Mono c true 3 n ∨ Mono c false 39 n) : 1419 ≤ n := lowerBound cert n h
end MixedProgression39
