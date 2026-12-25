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

namespace MixedProgression21
open MixedCertificate
private def reds : List Nat :=
  [8, 26, 28, 35, 37, 47, 60, 61, 81, 100, 104, 106, 109, 122, 123, 129, 130, 132, 143, 162, 166, 168, 169, 178, 191, 212, 231, 235, 237, 245, 254,
   267, 268, 270, 288, 307, 311, 313, 314, 323, 329, 336, 337, 350, 357, 373, 375, 380, 382, 394]
def paint : Nat → Bool := memList reds
private theorem cert : certOK 415 21 20 reds = true := by decide +kernel
theorem good_colouring_3_21_415 : GoodColouring 415 21 (translated paint) := translateGood cert
theorem exists_good_colouring_3_21_415 : ∃ c : Nat → Bool, GoodColouring 415 21 c := ⟨translated paint, good_colouring_3_21_415⟩
theorem W_3_21_lower (n : Nat) (h : ∀ c, Mono c true 3 n ∨ Mono c false 21 n) : 416 ≤ n := lowerBound cert n h
end MixedProgression21

namespace MixedProgression22
open MixedCertificate
private def reds : List Nat :=
  [2, 3, 21, 22, 32, 45, 47, 60, 76, 79, 90, 95, 103, 109, 122, 132, 134, 138, 147, 151, 153, 163, 176, 182, 190, 195, 206, 209, 225, 238, 240, 253,
   263, 264, 282, 283, 293, 306, 308, 321, 337, 340, 351, 356, 364, 370, 383, 393, 395, 399, 408, 414, 424, 437, 443, 451]
def paint : Nat → Bool := memList reds
private theorem cert : certOK 463 22 22 reds = true := by decide +kernel
theorem good_colouring_3_22_463 : GoodColouring 463 22 (translated paint) := translateGood cert
theorem exists_good_colouring_3_22_463 : ∃ c : Nat → Bool, GoodColouring 463 22 c := ⟨translated paint, good_colouring_3_22_463⟩
theorem W_3_22_lower (n : Nat) (h : ∀ c, Mono c true 3 n ∨ Mono c false 22 n) : 464 ≤ n := lowerBound cert n h
end MixedProgression22

namespace MixedProgression23
open MixedCertificate
private def reds : List Nat :=
  [4, 5, 8, 26, 31, 33, 49, 66, 71, 77, 98, 100, 103, 112, 113, 115, 120, 136, 139, 144, 161, 171, 182, 184, 194, 205, 213, 231, 238, 240, 260, 277,
   299, 300, 320, 327, 330, 343, 345, 346, 351, 353, 374, 388, 389, 401, 411, 412, 419, 424, 438, 440, 444, 453, 463, 484, 490, 509, 513]
def paint : Nat → Bool := memList reds
private theorem cert : certOK 515 23 23 reds = true := by decide +kernel
theorem good_colouring_3_23_515 : GoodColouring 515 23 (translated paint) := translateGood cert
theorem exists_good_colouring_3_23_515 : ∃ c : Nat → Bool, GoodColouring 515 23 c := ⟨translated paint, good_colouring_3_23_515⟩
theorem W_3_23_lower (n : Nat) (h : ∀ c, Mono c true 3 n ∨ Mono c false 23 n) : 516 ≤ n := lowerBound cert n h
end MixedProgression23

namespace MixedProgression24
open MixedCertificate
private def reds : List Nat :=
  [21, 40, 57, 62, 70, 77, 79, 94, 98, 99, 108, 116, 120, 123, 144, 145, 149, 157, 173, 181, 185, 186, 207, 210, 214, 222, 232, 251, 253, 260, 282,
   290, 301, 309, 331, 338, 340, 359, 369, 377, 381, 384, 405, 406, 410, 418, 434, 442, 446, 447, 468, 471, 475, 483, 492, 493, 497, 512, 514, 521,
   529, 534, 551, 570]
def paint : Nat → Bool := memList reds
private theorem cert : certOK 592 24 25 reds = true := by decide +kernel
theorem good_colouring_3_24_592 : GoodColouring 592 24 (translated paint) := translateGood cert
theorem exists_good_colouring_3_24_592 : ∃ c : Nat → Bool, GoodColouring 592 24 c := ⟨translated paint, good_colouring_3_24_592⟩
theorem W_3_24_lower (n : Nat) (h : ∀ c, Mono c true 3 n ∨ Mono c false 24 n) : 593 ≤ n := lowerBound cert n h
end MixedProgression24

namespace MixedProgression25
open MixedCertificate
private def reds : List Nat :=
  [16, 19, 39, 48, 56, 76, 85, 90, 92, 98, 116, 127, 149, 150, 153, 155, 166, 174, 187, 192, 196, 203, 211, 223, 227, 241, 246, 264, 266, 270, 277,
   278, 285, 303, 312, 320, 334, 349, 352, 357, 371, 372, 381, 389, 409, 418, 423, 425, 433, 449, 460, 470, 482, 483, 486, 488, 499, 505, 520, 525,
   529, 536, 544, 556, 560, 574, 579, 597, 599, 603, 610, 611, 636, 645]
def paint : Nat → Bool := memList reds
private theorem cert : certOK 655 25 27 reds = true := by decide +kernel
theorem good_colouring_3_25_655 : GoodColouring 655 25 (translated paint) := translateGood cert
theorem exists_good_colouring_3_25_655 : ∃ c : Nat → Bool, GoodColouring 655 25 c := ⟨translated paint, good_colouring_3_25_655⟩
theorem W_3_25_lower (n : Nat) (h : ∀ c, Mono c true 3 n ∨ Mono c false 25 n) : 656 ≤ n := lowerBound cert n h
end MixedProgression25

namespace MixedProgression26
open MixedCertificate
private def reds : List Nat :=
  [10, 34, 45, 47, 68, 73, 85, 92, 104, 105, 108, 114, 121, 127, 151, 156, 158, 166, 184, 201, 203, 215, 216, 219, 221, 225, 230, 233, 252, 256, 262,
   277, 290, 307, 312, 332, 341, 343, 344, 349, 363, 378, 380, 401, 406, 425, 437, 438, 441, 447, 454, 460, 484, 489, 491, 499, 515, 517, 534, 536,
   548, 549, 552, 554, 558, 563, 566, 585, 595, 610, 623, 640, 645, 665, 674, 677, 696, 700]
def paint : Nat → Bool := memList reds
private theorem cert : certOK 726 26 29 reds = true := by decide +kernel
theorem good_colouring_3_26_726 : GoodColouring 726 26 (translated paint) := translateGood cert
theorem exists_good_colouring_3_26_726 : ∃ c : Nat → Bool, GoodColouring 726 26 c := ⟨translated paint, good_colouring_3_26_726⟩
theorem W_3_26_lower (n : Nat) (h : ∀ c, Mono c true 3 n ∨ Mono c false 26 n) : 727 ≤ n := lowerBound cert n h
end MixedProgression26

namespace MixedProgression27
open MixedCertificate
private def reds : List Nat :=
  [24, 28, 34, 53, 71, 73, 76, 98, 102, 110, 113, 134, 135, 148, 164, 175, 187, 191, 201, 208, 222, 245, 249, 250, 259, 265, 286, 293, 295, 312, 320,
   324, 330, 332, 333, 335, 357, 360, 361, 376, 386, 404, 406, 409, 413, 431, 435, 441, 443, 446, 467, 468, 481, 497, 520, 524, 534, 541, 555, 578,
   582, 583, 592, 598, 619, 628, 645, 653, 657, 663, 665, 666, 668, 693, 700, 709, 730, 746, 763]
def paint : Nat → Bool := memList reds
private theorem cert : certOK 769 27 29 reds = true := by decide +kernel
theorem good_colouring_3_27_769 : GoodColouring 769 27 (translated paint) := translateGood cert
theorem exists_good_colouring_3_27_769 : ∃ c : Nat → Bool, GoodColouring 769 27 c := ⟨translated paint, good_colouring_3_27_769⟩
theorem W_3_27_lower (n : Nat) (h : ∀ c, Mono c true 3 n ∨ Mono c false 27 n) : 770 ≤ n := lowerBound cert n h
end MixedProgression27
