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

# Exact Van der Waerden Numbers `W(3, 3..5)` & Lower Bounds for `W(3, 7..10)` (`GreensOpenProblems/14`)

Benchmark provenance (statements of the upstream project, restated here with this file's own definitions):
  `FormalConjectures/GreensOpenProblems/14.lean :: Green14.W_3_3`, `W_3_4`, `W_3_5`
  (`@[category research solved, AMS 5 11]`). For `k = 7, 8, 9, 10` this file proves only the
  lower-bound half of the known values `46`, `58`, `77`, `97` (explicit colourings of
  `{1..45}`, `{1..57}`, `{1..76}`, `{1..96}`); the matching upper bounds are not proved here.
-/

namespace Crystal.Green14Bounds

def IsMonoAP : Nat → Nat → Nat → Bool → (Nat → Bool) → Prop
  | 0, _, _, _, _ => True
  | k + 1, a, d, val, c => c a = val ∧ IsMonoAP k (a + d) d val c

def VdWGuarantee3 (r N : Nat) : Prop :=
  ∀ c : Nat → Bool,
    (∃ a d : Nat, 1 ≤ a ∧ 1 ≤ d ∧ a + 2 * d ≤ N ∧ IsMonoAP 3 a d false c) ∨
    (∃ a d : Nat, 1 ≤ a ∧ 1 ≤ d ∧ a + (r - 1) * d ≤ N ∧ IsMonoAP r a d true c)

def IsExactVdW3 (r N : Nat) : Prop :=
  1 ≤ N ∧ ¬ VdWGuarantee3 r (N - 1) ∧ VdWGuarantee3 r N

/-! ## Checking a packed two-colouring -/

def bitVal : Bool → Nat
  | false => 0
  | true  => 1

def allBit (b mulD : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, cur => Nat.beq (Nat.mod cur 2) b && allBit b mulD k (Nat.div cur mulD)

def maskColor (C x : Nat) : Bool :=
  Nat.beq (Nat.mod (Nat.div C (Nat.pow 2 (Nat.sub x 1))) 2) 1

end Crystal.Green14Bounds

namespace Crystal.Green14Bounds

private abbrev pos2 : 0 < 2 := Nat.succ_pos 1
private theorem pow2_pos (k : Nat) : 0 < 2 ^ k := Nat.pow_pos pos2

private theorem splitBoth {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => exact False.elim (Bool.noConfusion h)
  | true => exact ⟨rfl, h⟩

private theorem natMulA (a b : Nat) : (c : Nat) → a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => (congrArg (· + a * b) (natMulA a b c)).trans (Nat.mul_add a (b * c) b).symm

private theorem shrink (a : Nat) : {b c : Nat} → a + b = a + c → b = c := by
  induction a with
  | zero => intro b c h; rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ a ih => intro b c h; rw [Nat.succ_add, Nat.succ_add] at h; exact ih (Nat.succ.inj h)

private theorem dropTail (c : Nat) : (a : Nat) → c + a - a = c
  | 0 => rfl
  | a + 1 => (Nat.succ_sub_succ (c + a) a).trans (dropTail c a)

private theorem refill {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    cases a with
    | zero => exact False.elim (Nat.not_lt_zero b h)
    | succ a =>
      rw [Nat.succ_sub_succ, Nat.add_succ]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

private theorem modCoreEq (x y : Nat) (hy : 0 < y) : Nat.modCore x y = x % y := by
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

private theorem division (x y : Nat) (hy : 0 < y) : y * (x / y) + x % y = x := by
  have go : ∀ f u (hf : u < f), y * Nat.div.go y hy f u hf + Nat.modCore.go y hy f u hf = u := by
    intro f; induction f with
    | zero => intro u hf; exact False.elim (Nat.not_succ_le_zero u hf)
    | succ _ ih =>
      intro u hf; rw [Nat.div.go, Nat.modCore.go]; split
      · rename_i hx; rw [Nat.mul_succ, Nat.add_right_comm, ih, refill hx]
      · exact Nat.zero_add u
  rw [← modCoreEq x y hy]; change y * Nat.div x y + Nat.modCore x y = x
  unfold Nat.div Nat.modCore; split
  · apply go
  · contradiction

private theorem remLt (x y : Nat) (hy : 0 < y) : x % y < y := modCoreEq x y hy ▸ Nat.modCore_lt hy

private theorem components (x y q r : Nat) (hy : 0 < y) (hr : r < y) (e : y * q + r = x) : x / y = q ∧ x % y = r := by
  have fb : ∀ a b c d, c < y → a < b → y * a + c ≠ y * b + d := fun a b c d hc hab eq =>
    Nat.lt_irrefl _ (eq ▸ Nat.lt_of_lt_of_le (by rw [Nat.mul_succ]; exact Nat.add_lt_add_left hc _)
      (Nat.le_trans (Nat.mul_le_mul_left y hab) (Nat.le_add_right (y * b) d)))
  have t := (division x y hy).trans e.symm
  have l : x / y = q := Nat.le_antisymm (Nat.le_of_not_gt (fun h => fb _ _ _ _ hr h t.symm))
    (Nat.le_of_not_gt (fun h => fb _ _ _ _ (remLt _ _ hy) h t))
  rw [l] at t; exact ⟨l, shrink _ t⟩

private theorem addMulMod (m q u : Nat) (hm : 0 < m) : (m * q + u) % m = u % m :=
  (components (m * q + u) m (q + u / m) (u % m) hm (remLt u m hm)
    (by rw [Nat.mul_add, Nat.add_assoc, division u m hm])).2

private theorem sumBack {x y : Nat} (h : x ≤ y) : x + (y - x) = y :=
  (Nat.add_comm _ _).trans (refill h)

private theorem parity (v : Nat) : v % 2 = 0 ∨ v % 2 = 1 :=
  (by decide : ∀ i : Fin 2, i.val = 0 ∨ i.val = 1) ⟨_, remLt v 2 pos2⟩

private theorem powers (a b : Nat) : 2 ^ (a + b) = 2 ^ a * 2 ^ b := by
  induction b with
  | zero => exact (Nat.mul_one _).symm
  | succ b ih =>
    rw [Nat.add_succ, Nat.pow_succ, ih, Nat.pow_succ, natMulA]

private theorem divideBound {k d v : Nat} (hd : 0 < d) (h : d * k ≤ v) : k ≤ v / d := by
  have sm : d * (v / d) + v % d < d * (v / d) + d :=
    Nat.add_lt_add_left (remLt _ _ hd) _
  rw [division v d hd, ← Nat.mul_succ] at sm
  apply Nat.le_of_not_gt
  intro ht
  exact Nat.lt_irrefl v (Nat.lt_of_lt_of_le sm (Nat.le_trans (Nat.mul_le_mul_left d ht) h))

private theorem divideOne (x : Nat) : x / 1 = x :=
  (components x 1 x 0 (Nat.succ_pos _) (Nat.succ_pos _) (Nat.one_mul x)).1

private theorem divideZero {x : Nat} (h : 0 < x) : 0 / x = 0 :=
  (components 0 x 0 0 h h rfl).1

private theorem divideSteps (m k : Nat) {d : Nat} (hd : 0 < d) :
    (m + k * d) / d = m / d + k := by
  apply (components (m + k * d) d (m / d + k) (m % d) hd (remLt _ _ hd) _).1
  rw [Nat.mul_add, Nat.add_right_comm, division _ _ hd, Nat.mul_comm d k]

private theorem divideNext (m : Nat) {d : Nat} (hd : 0 < d) :
    (m + d) / d = m / d + 1 :=
  (congrArg (fun t => (m + t) / d) (Nat.one_mul d).symm).trans (divideSteps m 1 hd)

private theorem evenDrop (x k : Nat) : (x + k * 2) % 2 = x % 2 := by
  rw [Nat.add_comm, Nat.mul_comm k, addMulMod _ _ _ pos2]

private theorem twice (x : Nat) {y z : Nat} (hy : 0 < y) (hz : 0 < z) :
    x / y / z = x / (y * z) := by
  have small : y * ((x / y) % z) + x % y < y * z :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (remLt x y hy) _)
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left y (remLt _ _ hz))
  have whole : y * z * (x / y / z) + (y * (x / y % z) + x % y) = x := by
    rw [← Nat.add_assoc, natMulA, ← Nat.mul_add, division _ _ hz, division _ _ hy]
  exact (components _ _ _ _ (Nat.mul_pos hy hz) small whole).1.symm

theorem allBit_of_monoAP (C : Nat) (val : Bool) (d : Nat) :
    ∀ (L i : Nat), IsMonoAP L (i + 1) d val (maskColor C) →
      allBit (bitVal val) (2 ^ d) L (C / 2 ^ i) = true := by
  intro L
  induction L with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro i ⟨hhead, htail⟩
    unfold allBit
    change (Nat.beq ((C / 2 ^ i) % 2) (bitVal val) && allBit (bitVal val) (2 ^ d) k (C / 2 ^ i / 2 ^ d)) = true
    have hbit : Nat.beq ((C / 2 ^ i) % 2) (bitVal val) = true := by
      unfold maskColor at hhead
      change Nat.beq ((C / 2 ^ ((i + 1) - 1)) % 2) 1 = val at hhead
      rw [dropTail] at hhead
      rcases parity (C / 2 ^ i) with h0 | h1
      · rw [h0] at hhead ⊢; cases val <;> first | rfl | cases hhead
      · rw [h1] at hhead ⊢; cases val <;> first | rfl | cases hhead
    rw [hbit, Bool.true_and, twice _ (pow2_pos _) (pow2_pos _), ← powers]
    have htail' : IsMonoAP k ((i + d) + 1) d val (maskColor C) := by
      rw [← Nat.add_right_comm i 1 d]; exact htail
    exact ih (i + d) htail'

def noSteps (b k cur : Nat) : Nat → Bool
  | 0 => true
  | d' + 1 => !(allBit b (Nat.pow 2 (Nat.succ d')) (Nat.succ k) cur) && noSteps b k cur d'

theorem noSteps_sound {b k cur : Nat} :
    ∀ {D d : Nat}, noSteps b k cur D = true → 1 ≤ d → d ≤ D →
      allBit b (2 ^ d) (k + 1) cur = false := by
  intro D
  induction D with
  | zero => intro d _ hd1 hd0; exact absurd (Nat.lt_of_lt_of_le hd1 hd0) (Nat.lt_irrefl 0)
  | succ d' ih =>
    intro d hok hd1 hdle
    unfold noSteps at hok
    have ⟨hcur, hprev⟩ := splitBoth hok
    match Nat.eq_or_lt_of_le hdle with
    | Or.inl heq =>
      rw [heq]
      cases hm : allBit b (Nat.pow 2 (Nat.succ d')) (Nat.succ k) cur
      · rfl
      · rw [hm] at hcur; nomatch hcur
    | Or.inr hlt =>
      exact ih hprev hd1 (Nat.le_of_lt_succ hlt)

def forceNat (n : Nat) (k : Nat → Bool) : Bool :=
  match n with
  | 0 => k 0
  | Nat.succ m => k (Nat.succ m)

theorem forceNat_eq (n : Nat) (k : Nat → Bool) : forceNat n k = k n := by
  cases n <;> rfl

/-- Linear-shift progression scanner (`cur` shifts by `div 2` each step — zero `2^(M-rem)` calls!). -/
def noAPScan (b k : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, cur =>
    (match Nat.beq (Nat.mod cur 2) b with
     | false => true
     | true  => noSteps b k cur (Nat.div rem k)) &&
    forceNat (Nat.div cur 2) (noAPScan b k rem)

theorem noAPScan_sound {b k : Nat} (hk : 1 ≤ k) :
    ∀ (rem cur j d : Nat), 1 ≤ d → j + k * d < rem →
      noAPScan b k rem cur = true →
      allBit b (2 ^ d) (k + 1) (cur / 2 ^ j) = false := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ hlt _; exact absurd hlt (Nat.not_lt_zero _)
  | succ r' ih =>
    intro cur j d hd1 hfit hok
    unfold noAPScan at hok
    rw [forceNat_eq] at hok
    have ⟨h0, htl⟩ := splitBoth hok
    cases j with
    | zero =>
      rw [Nat.pow_zero, divideOne]
      rw [Nat.zero_add] at hfit
      cases hb : Nat.beq (Nat.mod cur 2) b
      · unfold allBit
        change (Nat.beq (Nat.mod cur 2) b && _) = false
        rw [hb]; rfl
      · rw [hb] at h0; dsimp only at h0
        have hd_le : d ≤ r' / k :=
          divideBound hk (Nat.le_of_lt_succ hfit)
        exact noSteps_sound h0 hd1 hd_le
    | succ j' =>
      have hfit' : j' + k * d < r' := by
        rw [Nat.succ_add] at hfit
        exact Nat.lt_of_succ_lt_succ hfit
      have hsub := ih (Nat.div cur 2) j' d hd1 hfit' htl
      change allBit b (2 ^ d) (k + 1) (cur / 2 / 2 ^ j') = false at hsub
      rw [twice _ pos2 (pow2_pos _), ← Nat.pow_succ'] at hsub
      exact hsub

def avoidsVdWMask (r M C : Nat) : Bool :=
  noAPScan 0 2 M C && noAPScan 1 (Nat.sub r 1) M C

/-- A colouring accepted by `avoidsVdWMask` has no colour-`0` progression of length 3 inside `{1..M}`. -/
theorem mask_no_ap3 {r M C : Nat} (hw : avoidsVdWMask r M C = true) {i d : Nat} (hd1 : 1 ≤ d)
    (hlt : i + 2 * d < M) : ¬ IsMonoAP 3 (i + 1) d false (maskColor C) := fun hm3 => by
  have htrue := allBit_of_monoAP C false d (2 + 1) i hm3
  dsimp [bitVal] at htrue
  have hfalse := noAPScan_sound (Nat.le_of_ble_eq_true rfl : 1 ≤ 2) M C i d hd1 hlt (splitBoth hw).1
  rw [hfalse] at htrue; nomatch htrue

/-- A colouring accepted by `avoidsVdWMask` has no colour-`1` progression of length `r` inside `{1..M}`. -/
theorem mask_no_apr {r M C : Nat} (hr : 2 ≤ r) (hw : avoidsVdWMask r M C = true) {i d : Nat}
    (hd1 : 1 ≤ d) (hlt : i + (r - 1) * d < M) : ¬ IsMonoAP r (i + 1) d true (maskColor C) := fun hmr => by
  have hk1 : 1 ≤ r - 1 := Nat.sub_le_sub_right hr 1
  have hk_eq : (r - 1) + 1 = r := refill (Nat.le_trans (Nat.le_succ 1) hr)
  have hmr' : IsMonoAP ((r - 1) + 1) (i + 1) d true (maskColor C) := by rw [hk_eq]; exact hmr
  have htrue := allBit_of_monoAP C true d ((r - 1) + 1) i hmr'
  dsimp [bitVal] at htrue
  have hfalse := noAPScan_sound hk1 M C i d hd1 hlt (splitBoth hw).2
  rw [hfalse] at htrue; nomatch htrue

theorem not_vdw_of_mask {r M C : Nat} (hr : 2 ≤ r)
    (hw : avoidsVdWMask r M C = true) : ¬ VdWGuarantee3 r M := by
  intro hg
  rcases hg (maskColor C) with ⟨a, d, ha1, hd1, hfit, hm3⟩ | ⟨a, d, ha1, hd1, hfit, hmr⟩
  · have hi_eq : (a - 1) + 1 = a := refill ha1
    have hlt : (a - 1) + 2 * d < M := by
      have ha : ((a - 1) + 2 * d) + 1 = a + 2 * d := by rw [Nat.add_right_comm (a - 1) _ 1, hi_eq]
      exact Nat.lt_of_succ_le (by rw [Nat.succ_eq_add_one, ha]; exact hfit)
    exact mask_no_ap3 hw hd1 hlt (by rw [hi_eq]; exact hm3)
  · have hi_eq : (a - 1) + 1 = a := refill ha1
    have hlt : (a - 1) + (r - 1) * d < M := by
      have ha : ((a - 1) + (r - 1) * d) + 1 = a + (r - 1) * d := by
        rw [Nat.add_right_comm (a - 1) _ 1, hi_eq]
      exact Nat.lt_of_succ_le (by rw [Nat.succ_eq_add_one, ha]; exact hfit)
    exact mask_no_apr hr hw hd1 hlt (by rw [hi_eq]; exact hmr)

/-! ## Constructive 5-Opcode Unit-Propagation DPLL Bit-Stream Verifier -/

def ConsistentMask (mask : Nat) (val : Bool) (c : Nat → Bool) : Prop :=
  ∀ j : Nat, (mask / 2 ^ j) % 2 = 1 → c (j + 1) = val

theorem consistentMask_zero (val : Bool) (c : Nat → Bool) : ConsistentMask 0 val c := by
  intro j h; rw [divideZero (pow2_pos j)] at h; nomatch h

theorem consistentMask_set {m u : Nat} {val : Bool} {c : Nat → Bool}
    (hc : ConsistentMask m val c)
    (hz : (m / 2 ^ u) % 2 = 0)
    (hcu : c (u + 1) = val) :
    ConsistentMask (m + 2 ^ u) val c := by
  intro j hj
  match Nat.lt_or_ge j u with
  | Or.inl hlt =>
    have hd : u = j + ((u - (j + 1)) + 1) := by
      have h1 : (j + 1) + (u - (j + 1)) = u := sumBack hlt
      rw [Nat.add_assoc j 1 _, Nat.add_comm 1 _] at h1
      exact h1.symm
    have hpow : 2 ^ u = (2 ^ (u - (j + 1)) * 2) * 2 ^ j := by
      conv => lhs; rw [hd]
      rw [powers, Nat.pow_succ, Nat.mul_comm (2 ^ j) _]
    rw [hpow, divideSteps _ _ (pow2_pos j), evenDrop] at hj
    exact hc j hj
  | Or.inr hge =>
    match Nat.eq_or_lt_of_le hge with
    | Or.inl heq => rw [← heq]; exact hcu
    | Or.inr hgt =>
      have hd : j = (u + 1) + (j - (u + 1)) := (sumBack hgt).symm
      have hdiv_u1 : (m + 2 ^ u) / (2 ^ u * 2) = m / (2 ^ u * 2) := by
        rw [← twice _ (pow2_pos u) pos2, ← twice _ (pow2_pos u) pos2, divideNext m (pow2_pos u)]
        let q := m / 2 ^ u
        have hdm : q = 2 * (q / 2) := by
          have hd0 := (division q 2 pos2).symm
          rw [hz, Nat.add_zero] at hd0
          exact hd0
        exact (components (q + 1) 2 (q / 2) 1 pos2 (by decide)
          (congrArg (fun n => n + 1) hdm.symm)).1
      have hpow : 2 ^ j = (2 ^ u * 2) * 2 ^ (j - (u + 1)) := by
        conv => lhs; rw [hd]
        rw [powers, Nat.pow_succ]
      rw [hpow, ← twice _ (Nat.mul_pos (pow2_pos u) pos2) (pow2_pos _), hdiv_u1,
        twice _ (Nat.mul_pos (pow2_pos u) pos2) (pow2_pos _), ← hpow] at hj
      exact hc j hj

theorem monoAP_of_allBit_mask {mask : Nat} {val : Bool} {c : Nat → Bool}
    (hc : ConsistentMask mask val c) (d : Nat) :
    ∀ (L i : Nat), allBit 1 (2 ^ d) L (mask / 2 ^ i) = true →
      IsMonoAP L (i + 1) d val c := by
  intro L
  induction L with
  | zero => intro _ _; trivial
  | succ k ih =>
    intro i hok
    unfold allBit at hok
    change (Nat.beq ((mask / 2 ^ i) % 2) 1 && allBit 1 (2 ^ d) k (mask / 2 ^ i / 2 ^ d)) = true at hok
    have ⟨hcur, htl⟩ := splitBoth hok
    have hhead : c (i + 1) = val := hc i (Nat.eq_of_beq_eq_true hcur)
    rw [twice _ (pow2_pos _) (pow2_pos _), ← powers] at htl
    have htail := ih (i + d) htl
    rw [Nat.add_right_comm i d 1] at htail
    exact ⟨hhead, htail⟩

def checkLeafAP (N len a d mask : Nat) : Bool :=
  Nat.ble 1 a && Nat.ble 1 d && Nat.ble (Nat.add a (Nat.mul (Nat.sub len 1) d)) N &&
  allBit 1 (Nat.pow 2 d) len (Nat.div mask (Nat.pow 2 (Nat.sub a 1)))

theorem leafAP_sound {N len a d mask : Nat} {val : Bool} {c : Nat → Bool}
    (hc : ConsistentMask mask val c)
    (hok : checkLeafAP N len a d mask = true) :
    ∃ a0 d0 : Nat, 1 ≤ a0 ∧ 1 ≤ d0 ∧ a0 + (len - 1) * d0 ≤ N ∧ IsMonoAP len a0 d0 val c := by
  unfold checkLeafAP at hok
  have ⟨h13, hbit⟩ := splitBoth hok
  have ⟨h12, hfit_b⟩ := splitBoth h13
  have ⟨ha_b, hd_b⟩ := splitBoth h12
  have ha1 : 1 ≤ a := Nat.le_of_ble_eq_true ha_b
  have hm := monoAP_of_allBit_mask hc d len (a - 1) hbit
  rw [refill ha1] at hm
  exact ⟨a, d, ha1, Nat.le_of_ble_eq_true hd_b, Nat.le_of_ble_eq_true hfit_b, hm⟩

def dispatch5 (tag : Nat) (b0 b1 b2 b3 b4 : Unit → Bool) : Bool :=
  match tag with
  | 0 => b0 ()
  | 1 => b1 ()
  | 2 => b2 ()
  | 3 => b3 ()
  | _ + 4 => b4 ()

def checkPackedDT : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, N, r, code, mF, mT =>
    dispatch5 (Nat.mod code 8)
      (fun _ =>
        checkLeafAP N 3 (Nat.mod (Nat.div code 8) 64) (Nat.mod (Nat.div code 512) 64) mF)
      (fun _ =>
        checkLeafAP N r (Nat.mod (Nat.div code 8) 64) (Nat.mod (Nat.div code 512) 64) mT)
      (fun _ =>
        let v := Nat.mod (Nat.div code 8) 64
        let a := Nat.mod (Nat.div code 512) 64
        let d := Nat.mod (Nat.div code 32768) 64
        let w := Nat.pow 2 (Nat.sub v 1)
        Nat.ble 1 v &&
        Nat.beq (Nat.mod (Nat.div mF w) 2) 0 && Nat.beq (Nat.mod (Nat.div mT w) 2) 0 &&
        checkLeafAP N 3 a d (Nat.add mF w) &&
        forceNat (Nat.div code 2097152) (fun cSub =>
          forceNat (Nat.add mT w) (fun mT' => checkPackedDT fuel N r cSub mF mT')))
      (fun _ =>
        let v := Nat.mod (Nat.div code 8) 64
        let a := Nat.mod (Nat.div code 512) 64
        let d := Nat.mod (Nat.div code 32768) 64
        let w := Nat.pow 2 (Nat.sub v 1)
        Nat.ble 1 v &&
        Nat.beq (Nat.mod (Nat.div mF w) 2) 0 && Nat.beq (Nat.mod (Nat.div mT w) 2) 0 &&
        checkLeafAP N r a d (Nat.add mT w) &&
        forceNat (Nat.div code 2097152) (fun cSub =>
          forceNat (Nat.add mF w) (fun mF' => checkPackedDT fuel N r cSub mF' mT)))
      (fun _ =>
        let v := Nat.mod (Nat.div code 8) 64
        let lenL := Nat.mod (Nat.div code 512) 65536
        let rest := Nat.div code 33554432
        let pL := Nat.mul (Nat.pow (Nat.pow 2 128) (Nat.div lenL 128)) (Nat.pow 2 (Nat.mod lenL 128))
        let w := Nat.pow 2 (Nat.sub v 1)
        Nat.ble 1 v &&
        Nat.beq (Nat.mod (Nat.div mF w) 2) 0 && Nat.beq (Nat.mod (Nat.div mT w) 2) 0 &&
        forceNat (Nat.mod rest pL) (fun cL =>
          forceNat (Nat.add mF w) (fun mF' => checkPackedDT fuel N r cL mF' mT)) &&
        forceNat (Nat.div rest pL) (fun cR =>
          forceNat (Nat.add mT w) (fun mT' => checkPackedDT fuel N r cR mF mT')))

theorem checkPackedDT_sound {N r : Nat} :
    ∀ (fuel code mF mT : Nat) (c : Nat → Bool),
      checkPackedDT fuel N r code mF mT = true →
      ConsistentMask mF false c →
      ConsistentMask mT true c →
      (∃ a d : Nat, 1 ≤ a ∧ 1 ≤ d ∧ a + 2 * d ≤ N ∧ IsMonoAP 3 a d false c) ∨
      (∃ a d : Nat, 1 ≤ a ∧ 1 ≤ d ∧ a + (r - 1) * d ≤ N ∧ IsMonoAP r a d true c) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; nomatch h
  | succ f ih =>
    intro code mF mT c hchk hcF hcT
    unfold checkPackedDT at hchk
    cases ht0 : Nat.mod code 8 with
    | zero =>
      rw [ht0] at hchk; dsimp [dispatch5] at hchk
      exact Or.inl (leafAP_sound hcF hchk)
    | succ t1 =>
      cases t1 with
      | zero =>
        rw [ht0] at hchk; dsimp [dispatch5] at hchk
        exact Or.inr (leafAP_sound hcT hchk)
      | succ t2 =>
        cases t2 with
        | zero =>
          rw [ht0] at hchk; dsimp [dispatch5] at hchk
          rw [forceNat_eq, forceNat_eq] at hchk
          have ⟨h14, hsub⟩ := splitBoth hchk
          have ⟨h13, hleaf⟩ := splitBoth h14
          have ⟨h12, hzT_b⟩ := splitBoth h13
          have ⟨hv_b, hzF_b⟩ := splitBoth h12
          let v := (code / 8) % 64
          have hv_eq : (v - 1) + 1 = v := refill (Nat.le_of_ble_eq_true hv_b)
          cases hcv : c v
          · have hcv' : c ((v - 1) + 1) = false := by rw [hv_eq]; exact hcv
            exact Or.inl (leafAP_sound (consistentMask_set hcF (Nat.eq_of_beq_eq_true hzF_b) hcv') hleaf)
          · have hcv' : c ((v - 1) + 1) = true := by rw [hv_eq]; exact hcv
            exact ih _ _ _ c hsub hcF (consistentMask_set hcT (Nat.eq_of_beq_eq_true hzT_b) hcv')
        | succ t3 =>
          cases t3 with
          | zero =>
            rw [ht0] at hchk; dsimp [dispatch5] at hchk
            rw [forceNat_eq, forceNat_eq] at hchk
            have ⟨h14, hsub⟩ := splitBoth hchk
            have ⟨h13, hleaf⟩ := splitBoth h14
            have ⟨h12, hzT_b⟩ := splitBoth h13
            have ⟨hv_b, hzF_b⟩ := splitBoth h12
            let v := (code / 8) % 64
            have hv_eq : (v - 1) + 1 = v := refill (Nat.le_of_ble_eq_true hv_b)
            cases hcv : c v
            · have hcv' : c ((v - 1) + 1) = false := by rw [hv_eq]; exact hcv
              exact ih _ _ _ c hsub (consistentMask_set hcF (Nat.eq_of_beq_eq_true hzF_b) hcv') hcT
            · have hcv' : c ((v - 1) + 1) = true := by rw [hv_eq]; exact hcv
              exact Or.inr (leafAP_sound (consistentMask_set hcT (Nat.eq_of_beq_eq_true hzT_b) hcv') hleaf)
          | succ t4 =>
            rw [ht0] at hchk; dsimp [dispatch5] at hchk
            rw [forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq] at hchk
            have ⟨h14, ht_ok⟩ := splitBoth hchk
            have ⟨h13, hf_ok⟩ := splitBoth h14
            have ⟨h12, hzT_b⟩ := splitBoth h13
            have ⟨hv_b, hzF_b⟩ := splitBoth h12
            let v := (code / 8) % 64
            have hv_eq : (v - 1) + 1 = v := refill (Nat.le_of_ble_eq_true hv_b)
            cases hcv : c v
            · have hcv' : c ((v - 1) + 1) = false := by rw [hv_eq]; exact hcv
              exact ih _ _ _ c hf_ok
                (consistentMask_set hcF (Nat.eq_of_beq_eq_true hzF_b) hcv') hcT
            · have hcv' : c ((v - 1) + 1) = true := by rw [hv_eq]; exact hcv
              exact ih _ _ _ c ht_ok hcF
                (consistentMask_set hcT (Nat.eq_of_beq_eq_true hzT_b) hcv')

theorem vdw_upper_of_packed {fuel N r code : Nat}
    (hcert : checkPackedDT fuel N r code 0 0 = true) : VdWGuarantee3 r N :=
  fun c => checkPackedDT_sound fuel code 0 0 c hcert
    (consistentMask_zero false c) (consistentMask_zero true c)

private def code33 : Nat := 3581471496021550629512699073066655881028097556026810910392938663323633913922799627734880579438564650130675533411195943186891515409456990441185763122835375173223056706752558555561866400478410960768229518747836916640047922999652756834962319626930732
private def code34 : Nat := 90038716298456668122329593700168170589366386603634603534634103013770896299235901487648258475083597384792047128333287713338073328260751039280018575901319889452274478444372667806747866108495696082585281938634924482456175574499541851036164260962093181722849726079700918764615857916588061188443330137036119244589186359294094425903432586149952360742660974080439221661834236219725066504220048879549846572004047412518849202853974451785467151852272590357682781640780207127710903470420751211157363006055059998516085590602752118167937434065884129481107921762904916338194136409735482625488963537583462174575929275246881762544915511081764887923247839985423530057713041727677206825437143609255230228444056476153851920963064855510737911395997626627373072829855858691365630154818444735644361391343002640132829882277963336221056854677942871775334505886911744152090423714771753015476346670852307574094915934019408160014936921961184332
private def code35 : Nat := 2337284922258921851951277954011752441608367902488712763056408921586182330672313326496649775636577284468206824946701873658774254146220196378953975577685331933583235835667892113514876460148734313220363457325267815485802761927688551732689637093275157581828427631840257761704160480135863658627891940184766998895221983583735312790709796693026976419228268579245749040901551538676840759063774254050674160039053368155974324345055619164984947597076862954067338219436111629503880106834817401002259190844642016546797773712827355944775408506294901201506028822188198707845791140538209939406689808958095175255972109040312596066410576122588974477517533634306445523560240194028486970236683043310775956742930484784599621811957259260693479780832573189958127619514711605580124969880250238604936824316968445365865879416521721538068932700370239300104756042220166073797648786335586053230167320087660450719787106768060450093169897767062618162004643582857366337835380680503105809988827070616022150992494991387256095108106205978459012612654301140939481299985843453098122803314919867042075236236621258026498075208802960235425286469449225150025989101561988734398227509012029765326400639510714764947099771818000296683642817362068056143431105706966348188385036067273243994192850339576230507884020639064016620322592358267177344477777610173177550223591798136970595300216153842400617619363364440086679114058468099031407358862260016259393616460734465355395673817796931322521092251233213234278943733120465607007713182192430610270611175160518509800940017537448611529968294127490818040429213007182998767433693869330631602258343590780633557930084176087780852959522311790716249852877737507897203080750531933573528423475132422805133736797936640852023551986567486904803922965026699265928546072860403535763552217369497513143282319507231476281433537789791301402393630756676515645610999252460604182966653993133540836338126659407149575115259396920057662564298612346678793278736322780966134243849285926675569293320586830366962189659525790849334569845850085290289008075312465326397825049950798871638514512472803227491376882859328131720251478577607142460394422991471075082540348376273896637621509184589582903755448698022653946505418668258611493769763286243002147208330066554429846274630175827831349433012797174460292476784840530523964702764134965194170647041549494855135832927234688976051809805992223247481927565702218302323983998578772464704018486800991330195634708906577807244110215893151537154919695994381168939149520860105513283059803705042042315996924588463195557187790361662534872111194734872902970029586207546228203861930138730613007221620604417821341611613457731355566204464608316866772112155648190432523176774061380170650040183612357042348261497271187685042130898511774502945376066979180241570232645480390297474426548257551810993182078264430045314091257525253206137098671443512319891446030555484250729144295372194972723936005260328812499285747461401278040831256808225986097429912668

private theorem cert_exact_3_to_5 :
    (avoidsVdWMask 3 8 204 &&
     checkPackedDT 10 9 3 code33 0 0 &&
     avoidsVdWMask 4 17 119719 &&
     checkPackedDT 17 18 4 code34 0 0 &&
     avoidsVdWMask 5 21 1416860 &&
     checkPackedDT 22 22 5 code35 0 0) = true := by decide +kernel

private theorem cert_lower_7_to_10 :
    (avoidsVdWMask 7 45 17437156073151 &&
     avoidsVdWMask 8 57 103405699718426479 &&
     avoidsVdWMask 9 76 74957978590245075414975 &&
     avoidsVdWMask 10 96 78907767064602055971192434175) = true := by decide +kernel

theorem exact_W_3_3_4_5 :
    IsExactVdW3 3 9 ∧ IsExactVdW3 4 18 ∧ IsExactVdW3 5 22 := by
  have ⟨h15, c_u22⟩ := splitBoth cert_exact_3_to_5
  have ⟨h14, c_l21⟩ := splitBoth h15
  have ⟨h13, c_u18⟩ := splitBoth h14
  have ⟨h12, c_l17⟩ := splitBoth h13
  have ⟨c_l8, c_u9⟩ := splitBoth h12
  exact ⟨⟨Nat.le_of_ble_eq_true rfl, not_vdw_of_mask (Nat.le_of_ble_eq_true rfl) c_l8,
    vdw_upper_of_packed c_u9⟩,
   ⟨Nat.le_of_ble_eq_true rfl, not_vdw_of_mask (Nat.le_of_ble_eq_true rfl) c_l17,
    vdw_upper_of_packed c_u18⟩,
   ⟨Nat.le_of_ble_eq_true rfl, not_vdw_of_mask (Nat.le_of_ble_eq_true rfl) c_l21,
    vdw_upper_of_packed c_u22⟩⟩

theorem lower_bounds_W_3_7_to_10 :
    ¬ VdWGuarantee3 7 45 ∧
    ¬ VdWGuarantee3 8 57 ∧
    ¬ VdWGuarantee3 9 76 ∧
    ¬ VdWGuarantee3 10 96 := by
  have ⟨h13, c_l96⟩ := splitBoth cert_lower_7_to_10
  have ⟨h12, c_l76⟩ := splitBoth h13
  have ⟨c_l45, c_l57⟩ := splitBoth h12
  exact ⟨not_vdw_of_mask (Nat.le_of_ble_eq_true rfl) c_l45,
   not_vdw_of_mask (Nat.le_of_ble_eq_true rfl) c_l57,
   not_vdw_of_mask (Nat.le_of_ble_eq_true rfl) c_l76,
   not_vdw_of_mask (Nat.le_of_ble_eq_true rfl) c_l96⟩


/-! ## Division-Free `UInt64` 128-Bit M5 Word Kernels & M7 Soundness Bridges -/

private theorem modSmall {x m : Nat} (hm : 0 < m) (h : x < m) : x % m = x :=
  (components x m 0 x hm h (by rw [Nat.mul_zero, Nat.zero_add])).2

private theorem iteTrue0 {P : Prop} [Decidable P] {α : Sort _} {a b : α} (h : P) :
    (if P then a else b) = a := by
  cases ‹Decidable P› with
  | isFalse hn => exact False.elim (hn h)
  | isTrue _ => rfl

private theorem iteFalse0 {P : Prop} [Decidable P] {α : Sort _} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  cases ‹Decidable P› with
  | isFalse _ => rfl
  | isTrue hp => exact False.elim (h hp)

private theorem u64_add_toNat {a b : UInt64} (h : a.toNat + b.toNat < 18446744073709551616) :
    (a + b).toNat = a.toNat + b.toNat :=
  modSmall (by decide) h

private theorem u64_sub_toNat {a b : UInt64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  let W := 18446744073709551616
  have hWpos : 0 < W := by decide
  have ha : a.toNat < W := a.toBitVec.toFin.isLt
  have hb : b.toNat ≤ W := Nat.le_of_lt b.toBitVec.toFin.isLt
  have hsum : W - b.toNat + a.toNat = W * 1 + (a.toNat - b.toNat) := by
    apply shrink b.toNat
    have hl : b.toNat + (W - b.toNat + a.toNat) = W + a.toNat := by
      rw [← Nat.add_assoc, Nat.add_comm b.toNat (W - b.toNat), refill hb]
    have hr : b.toNat + (W * 1 + (a.toNat - b.toNat)) = W + a.toNat := by
      rw [Nat.mul_one, Nat.add_left_comm, Nat.add_comm b.toNat (a.toNat - b.toNat), refill h]
    exact hl.trans hr.symm
  change (W - b.toNat + a.toNat) % W = a.toNat - b.toNat
  rw [hsum, addMulMod W 1 _ hWpos]
  exact modSmall hWpos (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha)

def pow2_64 (k : UInt64) : UInt64 :=
  let r0 : UInt64 := if k < 32 then k else k - 32
  let p0 : UInt64 := if k < 32 then 1 else 0x100000000
  let r1 : UInt64 := if r0 < 16 then r0 else r0 - 16
  let p1 : UInt64 := if r0 < 16 then p0 else p0 * 0x10000
  let r2 : UInt64 := if r1 < 8 then r1 else r1 - 8
  let p2 : UInt64 := if r1 < 8 then p1 else p1 * 0x100
  let r3 : UInt64 := if r2 < 4 then r2 else r2 - 4
  let p3 : UInt64 := if r2 < 4 then p2 else p2 * 0x10
  let r4 : UInt64 := if r3 < 2 then r3 else r3 - 2
  let p4 : UInt64 := if r3 < 2 then p3 else p3 * 4
  if r4 < 1 then p4 else p4 * 2

def u64Bit (w idx : UInt64) : UInt64 :=
  if idx < 64 then
    if w * pow2_64 (63 - idx) < 0x8000000000000000 then 0 else 1
  else 0

private theorem sub_lt_of_lt_double {x b : Nat} (hge : b ≤ x) (hlt : x < b + b) : x - b < b := by
  apply Nat.lt_of_not_ge
  intro hge2
  have h1 : b + b ≤ (x - b) + b := Nat.add_le_add_right hge2 b
  rw [refill hge] at h1
  exact Nat.not_le_of_gt hlt h1

private theorem stage_spec {B P r p : UInt64} {b : Nat}
    (hB : B.toNat = b) (hP : P.toNat = 2 ^ b)
    (hr : r.toNat < b + b) (hp : p.toNat * 2 ^ r.toNat < 18446744073709551616) :
    let r' := if r < B then r else r - B
    let p' := if r < B then p else p * P
    r'.toNat < b ∧ p'.toNat * 2 ^ r'.toNat = p.toNat * 2 ^ r.toNat := by
  dsimp only
  cases Nat.lt_or_ge r.toNat b with
  | inl hlt =>
    have hltB : r < B := by show r.toNat < B.toNat; rw [hB]; exact hlt
    rw [iteTrue0 hltB, iteTrue0 hltB]
    exact ⟨hlt, rfl⟩
  | inr hge =>
    have hnltB : ¬ (r < B) := by show ¬ (r.toNat < B.toNat); rw [hB]; exact Nat.not_lt_of_ge hge
    rw [iteFalse0 hnltB, iteFalse0 hnltB]
    have hsub : (r - B).toNat = r.toNat - b := by
      rw [u64_sub_toNat (by rw [hB]; exact hge), hB]
    have hr'_lt : (r - B).toNat < b := by rw [hsub]; exact sub_lt_of_lt_double hge hr
    have hsplit : 2 ^ r.toNat = 2 ^ b * 2 ^ (r.toNat - b) := by
      have he : b + (r.toNat - b) = r.toNat := (Nat.add_comm _ _).trans (refill hge)
      conv => lhs; rw [← he]
      exact powers b (r.toNat - b)
    have hpP_lt : p.toNat * 2 ^ b < 18446744073709551616 := by
      have hle : p.toNat * 2 ^ b * 1 ≤ p.toNat * 2 ^ b * 2 ^ (r.toNat - b) :=
        Nat.mul_le_mul_left _ (pow2_pos _)
      rw [Nat.mul_one, natMulA, ← hsplit] at hle
      exact Nat.lt_of_le_of_lt hle hp
    have hpP : (p * P).toNat = p.toNat * 2 ^ b := by
      change (p.toNat * P.toNat) % 18446744073709551616 = _
      rw [hP]
      exact modSmall (by decide) hpP_lt
    refine ⟨hr'_lt, ?_⟩
    rw [hpP, hsub, natMulA, ← hsplit]

private theorem pow2_lt_64 {k : Nat} (hk : k < 64) : 2 ^ k < 18446744073709551616 := by
  have hd : 64 = k + ((63 - k) + 1) := by
    have h1 : (k + 1) + (63 - k) = 64 := by
      have hle : k ≤ 63 := Nat.le_of_lt_succ hk
      rw [Nat.add_right_comm k 1 (63 - k), Nat.add_comm k (63 - k), refill hle]
    rw [Nat.add_assoc, Nat.add_comm 1 (63 - k)] at h1
    exact h1.symm
  have h64 : 2 ^ 64 = 18446744073709551616 := by decide
  rw [← h64, hd, powers]
  have h2 : 2 ≤ 2 ^ ((63 - k) + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.le_mul_of_pos_right 2 (pow2_pos (63 - k))
  have hle : 2 ^ k * 2 ≤ 2 ^ k * 2 ^ ((63 - k) + 1) := Nat.mul_le_mul_left (2 ^ k) h2
  rw [Nat.mul_two] at hle
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (pow2_pos k)) hle

private theorem pow2_64_toNat_of_lt (k : UInt64) (hk : k.toNat < 64) :
    (pow2_64 k).toNat = 2 ^ k.toNat := by
  have h0 : (1 : UInt64).toNat * 2 ^ k.toNat < 18446744073709551616 := by
    rw [show (1 : UInt64).toNat = 1 by decide, Nat.one_mul]; exact pow2_lt_64 hk
  let r0 : UInt64 := if k < 32 then k else k - 32
  let p0 : UInt64 := if k < 32 then 1 else 0x100000000
  have hp0_eq : p0 = (if k < 32 then (1 : UInt64) else (1 : UInt64) * 0x100000000) := by
    cases Nat.lt_or_ge k.toNat 32 with
    | inl h =>
      have hk32 : k < 32 := h
      change (if k < 32 then (1 : UInt64) else 0x100000000) = _
      rw [iteTrue0 hk32, iteTrue0 hk32]
    | inr h =>
      have hnk32 : ¬ (k < 32) := Nat.not_lt_of_ge h
      change (if k < 32 then (1 : UInt64) else 0x100000000) = _
      rw [iteFalse0 hnk32, iteFalse0 hnk32]; decide
  have ⟨hr0_raw, hp0_raw⟩ := stage_spec (B := 32) (P := 0x100000000) (r := k) (p := 1) (b := 32) (by decide) (by decide) hk h0
  have hr0 : r0.toNat < 32 := hr0_raw
  have hp0 : p0.toNat * 2 ^ r0.toNat = (1 : UInt64).toNat * 2 ^ k.toNat := by rw [hp0_eq]; exact hp0_raw
  let r1 : UInt64 := if r0 < 16 then r0 else r0 - 16
  let p1 : UInt64 := if r0 < 16 then p0 else p0 * 0x10000
  have ⟨hr1, hp1⟩ : r1.toNat < 16 ∧ p1.toNat * 2 ^ r1.toNat = p0.toNat * 2 ^ r0.toNat :=
    stage_spec (B := 16) (P := 0x10000) (r := r0) (p := p0) (b := 16) (by decide) (by decide) hr0 (hp0.symm ▸ h0)
  let r2 : UInt64 := if r1 < 8 then r1 else r1 - 8
  let p2 : UInt64 := if r1 < 8 then p1 else p1 * 0x100
  have h10 := hp1.trans hp0
  have ⟨hr2, hp2⟩ : r2.toNat < 8 ∧ p2.toNat * 2 ^ r2.toNat = p1.toNat * 2 ^ r1.toNat :=
    stage_spec (B := 8) (P := 0x100) (r := r1) (p := p1) (b := 8) (by decide) (by decide) hr1 (h10.symm ▸ h0)
  let r3 : UInt64 := if r2 < 4 then r2 else r2 - 4
  let p3 : UInt64 := if r2 < 4 then p2 else p2 * 0x10
  have h20 := hp2.trans h10
  have ⟨hr3, hp3⟩ : r3.toNat < 4 ∧ p3.toNat * 2 ^ r3.toNat = p2.toNat * 2 ^ r2.toNat :=
    stage_spec (B := 4) (P := 0x10) (r := r2) (p := p2) (b := 4) (by decide) (by decide) hr2 (h20.symm ▸ h0)
  let r4 : UInt64 := if r3 < 2 then r3 else r3 - 2
  let p4 : UInt64 := if r3 < 2 then p3 else p3 * 4
  have h30 := hp3.trans h20
  have ⟨hr4, hp4⟩ : r4.toNat < 2 ∧ p4.toNat * 2 ^ r4.toNat = p3.toNat * 2 ^ r3.toNat :=
    stage_spec (B := 2) (P := 4) (r := r3) (p := p3) (b := 2) (by decide) (by decide) hr3 (h30.symm ▸ h0)
  let r5 : UInt64 := if r4 < 1 then r4 else r4 - 1
  let p5 : UInt64 := if r4 < 1 then p4 else p4 * 2
  have h40 := hp4.trans h30
  have ⟨hr5, hp5⟩ : r5.toNat < 1 ∧ p5.toNat * 2 ^ r5.toNat = p4.toNat * 2 ^ r4.toNat :=
    stage_spec (B := 1) (P := 2) (r := r4) (p := p4) (b := 1) (by decide) (by decide) hr4 (h40.symm ▸ h0)
  have h50 : p5.toNat * 2 ^ r5.toNat = (1 : UInt64).toNat * 2 ^ k.toNat := hp5.trans h40
  have hr5_zero : r5.toNat = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hr5) (Nat.zero_le _)
  rw [hr5_zero, Nat.pow_zero, Nat.mul_one, show (1 : UInt64).toNat = 1 by decide, Nat.one_mul] at h50
  exact h50

private theorem pow2_64_spec (idx : UInt64) (h : idx.toNat < 64) :
    (pow2_64 (63 - idx)).toNat = 2 ^ (63 - idx.toNat) := by
  have hle : idx.toNat ≤ (63 : UInt64).toNat := Nat.le_of_lt_succ h
  have hsub : (63 - idx).toNat = 63 - idx.toNat := u64_sub_toNat hle
  have h63 : (63 - idx).toNat < 64 := by rw [hsub]; exact Nat.lt_succ_of_le (Nat.sub_le 63 idx.toNat)
  rw [pow2_64_toNat_of_lt (63 - idx) h63, hsub]

private theorem u64Bit_toNat (w idx : UInt64) (hidx : idx.toNat < 64) :
    (u64Bit w idx).toNat = (w.toNat / 2 ^ idx.toNat) % 2 := by
  let i := idx.toNat
  let p := 2 ^ i
  let s := 2 ^ (63 - i)
  let H := 9223372036854775808
  let W := 18446744073709551616
  have hWpos : 0 < W := by decide
  have hle63 : i ≤ 63 := Nat.le_of_lt_succ hidx
  have hps : s * p = H := by
    change 2 ^ (63 - i) * 2 ^ i = 2 ^ 63
    rw [← powers (63 - i) i, refill hle63]
  have h2ps : s * (p * 2) = W := by
    change 2 ^ (63 - i) * 2 ^ (i + 1) = 2 ^ 64
    rw [← powers (63 - i) (i + 1), ← Nat.add_assoc, refill hle63]
  let q := w.toNat / p
  let r := w.toNat % p
  let q2 := q / 2
  let b := q % 2
  have hdiv1 : p * q + r = w.toNat := division w.toNat p (pow2_pos i)
  have hr : r < p := remLt w.toNat p (pow2_pos i)
  have hdiv2 : 2 * q2 + b = q := division q 2 pos2
  have hw_decomp : w.toNat = p * 2 * q2 + (p * b + r) := by
    calc w.toNat
      _ = p * (2 * q2 + b) + r := by rw [hdiv2, hdiv1]
      _ = p * (2 * q2) + p * b + r := by rw [Nat.mul_add]
      _ = p * 2 * q2 + (p * b + r) := by rw [← natMulA p 2 q2, Nat.add_assoc]
  have hmul_decomp : w.toNat * s = W * q2 + (H * b + s * r) := by
    calc w.toNat * s
      _ = s * w.toNat := Nat.mul_comm _ _
      _ = s * (p * 2 * q2 + (p * b + r)) := by rw [hw_decomp]
      _ = s * (p * 2 * q2) + s * (p * b + r) := Nat.mul_add _ _ _
      _ = s * (p * 2) * q2 + (s * (p * b) + s * r) := by rw [← natMulA s (p * 2) q2, Nat.mul_add]
      _ = W * q2 + ((s * p) * b + s * r) := by rw [h2ps, ← natMulA s p b]
      _ = W * q2 + (H * b + s * r) := by rw [hps]
  have hsr_lt : s * r < H := by
    have h1 : s * (r + 1) ≤ s * p := Nat.mul_le_mul_left s hr
    rw [Nat.mul_succ, hps] at h1
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (pow2_pos (63 - i))) h1
  have hprod_toNat : (w * pow2_64 (63 - idx)).toNat = (H * b + s * r) % W := by
    change (w.toNat * (pow2_64 (63 - idx)).toNat) % W = _
    rw [pow2_64_spec idx hidx]
    change (w.toNat * s) % W = _
    rw [hmul_decomp, addMulMod W q2 _ hWpos]
  have hlt64 : idx < 64 := hidx
  unfold u64Bit
  rw [iteTrue0 hlt64]
  have hH_val : (0x8000000000000000 : UInt64).toNat = H := by decide
  rcases parity q with hb0 | hb1
  · have hb0' : b = 0 := hb0
    have hval : (w * pow2_64 (63 - idx)).toNat = s * r := by
      rw [hprod_toNat, hb0', Nat.mul_zero, Nat.zero_add]
      exact modSmall hWpos (Nat.lt_trans hsr_lt (by decide : H < W))
    have hltH : w * pow2_64 (63 - idx) < 0x8000000000000000 := by
      show (w * pow2_64 (63 - idx)).toNat < (0x8000000000000000 : UInt64).toNat
      rw [hval, hH_val]; exact hsr_lt
    rw [iteTrue0 hltH]; exact (by decide : (0 : UInt64).toNat = 0).trans hb0'.symm
  · have hb1' : b = 1 := hb1
    have hltW : H + s * r < W := by
      have hHH : H + H = W := by decide
      rw [← hHH]; exact Nat.add_lt_add_left hsr_lt H
    have hval : (w * pow2_64 (63 - idx)).toNat = H + s * r := by
      rw [hprod_toNat, hb1', Nat.mul_one]
      exact modSmall hWpos hltW
    have hgeH : ¬ (w * pow2_64 (63 - idx) < 0x8000000000000000) := by
      show ¬ ((w * pow2_64 (63 - idx)).toNat < (0x8000000000000000 : UInt64).toNat)
      rw [hval, hH_val]; exact Nat.not_lt_of_ge (Nat.le_add_right H (s * r))
    rw [iteFalse0 hgeH]; exact (by decide : (1 : UInt64).toNat = 1).trans hb1'.symm

def mask128Nat (hi lo : UInt64) : Nat :=
  18446744073709551616 * hi.toNat + lo.toNat

def bit128_64 (hi lo idx0 : UInt64) : UInt64 :=
  if idx0 < 64 then u64Bit lo idx0
  else if idx0 < 128 then u64Bit hi (idx0 - 64)
  else 0

def tripleZero128_64 (hi lo a0 d : UInt64) : UInt64 :=
  let b0 := bit128_64 hi lo a0
  let a1 := a0 + d
  let b1 := bit128_64 hi lo a1
  let b2 := bit128_64 hi lo (a1 + d)
  if b0 + b1 + b2 < 1 then 1 else 0

def run1_128_64 (hi lo a0 d r base : UInt64) : UInt64 :=
  if base < r then bit128_64 hi lo (a0 + base * d) else 1

def run2_128_64 (hi lo a0 d r base : UInt64) : UInt64 :=
  if run1_128_64 hi lo a0 d r base < 1 then 0 else run1_128_64 hi lo a0 d r (base + 1)

def run4_128_64 (hi lo a0 d r base : UInt64) : UInt64 :=
  if run2_128_64 hi lo a0 d r base < 1 then 0 else run2_128_64 hi lo a0 d r (base + 2)

def run8_128_64 (hi lo a0 d r base : UInt64) : UInt64 :=
  if run4_128_64 hi lo a0 d r base < 1 then 0 else run4_128_64 hi lo a0 d r (base + 4)

def run16_128_64 (hi lo a0 d r base : UInt64) : UInt64 :=
  if run8_128_64 hi lo a0 d r base < 1 then 0 else run8_128_64 hi lo a0 d r (base + 8)

def run32_128_64 (hi lo a0 d r base : UInt64) : UInt64 :=
  if run16_128_64 hi lo a0 d r base < 1 then 0 else run16_128_64 hi lo a0 d r (base + 16)

def run64_128_64 (hi lo a0 d r base : UInt64) : UInt64 :=
  if run32_128_64 hi lo a0 d r base < 1 then 0 else run32_128_64 hi lo a0 d r (base + 32)

def monoOneRun128_64 (hi lo a0 d r : UInt64) : UInt64 :=
  if run64_128_64 hi lo a0 d r 0 < 1 then 0 else run64_128_64 hi lo a0 d r 64

private theorem bit128_64_toNat (hi lo idx0 : UInt64) (hidx : idx0.toNat < 128) :
    (bit128_64 hi lo idx0).toNat = (mask128Nat hi lo / 2 ^ idx0.toNat) % 2 := by
  let i := idx0.toNat
  let W := 18446744073709551616
  have hWpos : 0 < W := by decide
  unfold bit128_64
  cases Nat.lt_or_ge i 64 with
  | inl hlt64 =>
    have h64 : idx0 < 64 := hlt64
    rw [iteTrue0 h64, u64Bit_toNat lo idx0 hlt64]
    have hle63 : i ≤ 63 := Nat.le_of_lt_succ hlt64
    have hW_split : W = (2 ^ (63 - i) * 2) * 2 ^ i := by
      change 2 ^ 64 = (2 ^ (63 - i) * 2) * 2 ^ i
      have h1 : 2 ^ (63 - i) * 2 = 2 ^ ((63 - i) + 1) := rfl
      rw [h1, ← powers ((63 - i) + 1) i, Nat.add_right_comm (63 - i) 1 i, refill hle63]
    have hmask : mask128Nat hi lo = lo.toNat + ((hi.toNat * 2 ^ (63 - i)) * 2) * 2 ^ i := by
      unfold mask128Nat
      change W * hi.toNat + lo.toNat = _
      rw [Nat.add_comm, hW_split, Nat.mul_comm ((2 ^ (63 - i) * 2) * 2 ^ i) hi.toNat,
          ← natMulA hi.toNat (2 ^ (63 - i) * 2) (2 ^ i), ← natMulA hi.toNat (2 ^ (63 - i)) 2]
    rw [hmask, divideSteps lo.toNat _ (pow2_pos i), evenDrop]
  | inr hge64 =>
    have hn64 : ¬ (idx0 < 64) := Nat.not_lt_of_ge hge64
    have h128 : idx0 < 128 := hidx
    rw [iteFalse0 hn64, iteTrue0 h128]
    have hsub : (idx0 - 64).toNat = i - 64 := u64_sub_toNat hge64
    have hj_lt : (idx0 - 64).toNat < 64 := by rw [hsub]; exact sub_lt_of_lt_double hge64 hidx
    rw [u64Bit_toNat hi (idx0 - 64) hj_lt, hsub]
    have hi_eq : i = 64 + (i - 64) := (sumBack hge64).symm
    have hpow : 2 ^ i = W * 2 ^ (i - 64) := by
      conv => lhs; rw [hi_eq]
      exact powers 64 (i - 64)
    have hdivW : mask128Nat hi lo / W = hi.toNat :=
      (components (mask128Nat hi lo) W hi.toNat lo.toNat hWpos lo.toBitVec.toFin.isLt rfl).1
    rw [hpow, ← twice _ hWpos (pow2_pos (i - 64)), hdivW]

private theorem u64_ext {a b : UInt64} (h : a.toNat = b.toNat) : a = b := by
  cases a with | ofBitVec av => cases b with | ofBitVec bv =>
  cases av with | ofFin af => cases bv with | ofFin bf =>
  cases af with | mk an ah => cases bf with | mk bn bh =>
  dsimp [UInt64.toNat, BitVec.toNat] at h; subst h; rfl

theorem m7_bit128_64_eq_maskColor (hi lo idx0 : UInt64) (hidx : idx0.toNat < 128) :
    bit128_64 hi lo idx0 = (if maskColor (mask128Nat hi lo) (idx0.toNat + 1) then 1 else 0) := by
  have hbt := bit128_64_toNat hi lo idx0 hidx
  unfold maskColor
  change _ = (if Nat.beq ((mask128Nat hi lo / 2 ^ ((idx0.toNat + 1) - 1)) % 2) 1 = true then (1 : UInt64) else 0)
  rw [dropTail idx0.toNat 1]
  apply u64_ext
  rw [hbt]
  rcases parity (mask128Nat hi lo / 2 ^ idx0.toNat) with h0 | h1
  · rw [h0]; decide
  · rw [h1]; decide

private theorem bit128_zero_iff {hi lo idx0 : UInt64} (hidx : idx0.toNat < 128) :
    (bit128_64 hi lo idx0).toNat = 0 ↔ maskColor (mask128Nat hi lo) (idx0.toNat + 1) = false := by
  rw [m7_bit128_64_eq_maskColor hi lo idx0 hidx]
  cases maskColor (mask128Nat hi lo) (idx0.toNat + 1) with
  | false => exact ⟨fun _ => rfl, fun _ => by decide⟩
  | true => exact ⟨fun h => False.elim (Nat.noConfusion h), fun h => Bool.noConfusion h⟩

theorem m7_tripleZero128_64_iff_monoAP3 (hi lo a0 d : UInt64)
    (hfit : a0.toNat + 2 * d.toNat < 128) :
    tripleZero128_64 hi lo a0 d = 1 ↔
      IsMonoAP 3 (a0.toNat + 1) d.toNat false (maskColor (mask128Nat hi lo)) := by
  have h2d : 2 * d.toNat = d.toNat + d.toNat := Nat.two_mul d.toNat
  have ha2_lt : a0.toNat + d.toNat + d.toNat < 128 := by rw [Nat.add_assoc, ← h2d]; exact hfit
  have ha1_lt : a0.toNat + d.toNat < 128 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) ha2_lt
  have ha0_lt : a0.toNat < 128 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) ha1_lt
  have ha1_eq : (a0 + d).toNat = a0.toNat + d.toNat :=
    u64_add_toNat (Nat.lt_trans ha1_lt (by decide))
  have ha2_eq : (a0 + d + d).toNat = a0.toNat + d.toNat + d.toNat := by
    rw [u64_add_toNat (by rw [ha1_eq]; exact Nat.lt_trans ha2_lt (by decide)), ha1_eq]
  let b0 := bit128_64 hi lo a0
  let b1 := bit128_64 hi lo (a0 + d)
  let b2 := bit128_64 hi lo (a0 + d + d)
  have hb0_le : b0.toNat ≤ 1 := by
    rw [bit128_64_toNat hi lo a0 ha0_lt]; exact Nat.le_of_lt_succ (remLt _ 2 pos2)
  have hb1_le : b1.toNat ≤ 1 := by
    rw [bit128_64_toNat hi lo (a0 + d) (ha1_eq ▸ ha1_lt)]; exact Nat.le_of_lt_succ (remLt _ 2 pos2)
  have hb2_le : b2.toNat ≤ 1 := by
    rw [bit128_64_toNat hi lo (a0 + d + d) (ha2_eq ▸ ha2_lt)]; exact Nat.le_of_lt_succ (remLt _ 2 pos2)
  have hsum_eq : (b0 + b1 + b2).toNat = b0.toNat + b1.toNat + b2.toNat := by
    have h01 : b0.toNat + b1.toNat ≤ 2 := Nat.add_le_add hb0_le hb1_le
    have h012 : b0.toNat + b1.toNat + b2.toNat ≤ 3 := Nat.add_le_add h01 hb2_le
    have e01 : (b0 + b1).toNat = b0.toNat + b1.toNat :=
      u64_add_toNat (Nat.lt_of_le_of_lt h01 (by decide))
    rw [u64_add_toNat (by rw [e01]; exact Nat.lt_of_le_of_lt h012 (by decide)), e01]
  unfold tripleZero128_64
  change (if b0 + b1 + b2 < 1 then (1 : UInt64) else 0) = 1 ↔
    (maskColor (mask128Nat hi lo) (a0.toNat + 1) = false ∧
     maskColor (mask128Nat hi lo) ((a0.toNat + 1) + d.toNat) = false ∧
     maskColor (mask128Nat hi lo) (((a0.toNat + 1) + d.toNat) + d.toNat) = false ∧ True)
  have hpos1 : (a0.toNat + 1) + d.toNat = (a0 + d).toNat + 1 := by
    rw [ha1_eq, Nat.add_right_comm a0.toNat 1 d.toNat]
  have hpos2 : ((a0.toNat + 1) + d.toNat) + d.toNat = (a0 + d + d).toNat + 1 := by
    rw [hpos1, ha2_eq, ha1_eq, Nat.add_right_comm (a0.toNat + d.toNat) 1 d.toNat]
  rw [hpos2, hpos1]
  cases Nat.lt_or_ge (b0.toNat + b1.toNat + b2.toNat) 1 with
  | inl hlt =>
    have hlt64 : b0 + b1 + b2 < 1 := by
      show (b0 + b1 + b2).toNat < (1 : UInt64).toNat
      rw [hsum_eq]; exact hlt
    rw [iteTrue0 hlt64]
    have hsum0 : b0.toNat + b1.toNat + b2.toNat = 0 :=
      Nat.le_antisymm (Nat.le_of_lt_succ hlt) (Nat.zero_le _)
    have hb2_0 : b2.toNat = 0 :=
      Nat.le_antisymm (by rw [← hsum0]; exact Nat.le_add_left _ _) (Nat.zero_le _)
    have h01_0 : b0.toNat + b1.toNat = 0 :=
      Nat.le_antisymm (by rw [← hsum0]; exact Nat.le_add_right _ _) (Nat.zero_le _)
    have hb1_0 : b1.toNat = 0 :=
      Nat.le_antisymm (by rw [← h01_0]; exact Nat.le_add_left _ _) (Nat.zero_le _)
    have hb0_0 : b0.toNat = 0 :=
      Nat.le_antisymm (by rw [← h01_0]; exact Nat.le_add_right _ _) (Nat.zero_le _)
    exact ⟨fun _ => ⟨(bit128_zero_iff ha0_lt).1 hb0_0,
      (bit128_zero_iff (ha1_eq ▸ ha1_lt)).1 hb1_0,
      (bit128_zero_iff (ha2_eq ▸ ha2_lt)).1 hb2_0, trivial⟩, fun _ => rfl⟩
  | inr hge =>
    have hnlt64 : ¬ (b0 + b1 + b2 < 1) := by
      show ¬ ((b0 + b1 + b2).toNat < (1 : UInt64).toNat)
      rw [hsum_eq]; exact Nat.not_lt_of_ge hge
    rw [iteFalse0 hnlt64]
    refine ⟨fun h => False.elim ((by decide : (0 : UInt64) ≠ 1) h), fun ⟨hc0, hc1, hc2, _⟩ => ?_⟩
    have hb0_0 : b0.toNat = 0 := (bit128_zero_iff ha0_lt).2 hc0
    have hb1_0 : b1.toNat = 0 := (bit128_zero_iff (ha1_eq ▸ ha1_lt)).2 hc1
    have hb2_0 : b2.toNat = 0 := (bit128_zero_iff (ha2_eq ▸ ha2_lt)).2 hc2
    rw [hb0_0, hb1_0, hb2_0] at hge
    exact False.elim (Nat.not_lt_zero 0 hge)

private theorem isMonoAP_iff_forall : (k a d : Nat) → (val : Bool) → (c : Nat → Bool) →
    (IsMonoAP k a d val c ↔ ∀ j, j < k → c (a + j * d) = val)
  | 0, _, _, _, _ =>
    ⟨fun _ j hj => False.elim (Nat.not_lt_zero j hj), fun _ => trivial⟩
  | k + 1, a, d, val, c => by
    unfold IsMonoAP
    have ih := isMonoAP_iff_forall k (a + d) d val c
    constructor
    · intro ⟨h0, hrest_ap⟩ j hj
      have hrest := ih.1 hrest_ap
      cases j with
      | zero => rw [Nat.zero_mul, Nat.add_zero]; exact h0
      | succ j =>
        have hstep := hrest j (Nat.le_of_succ_le_succ hj)
        have heq : (a + d) + j * d = a + (j + 1) * d := by
          rw [Nat.succ_mul, Nat.add_comm (j * d) d, ← Nat.add_assoc]
        rw [← heq]; exact hstep
    · intro hall
      refine ⟨by have h := hall 0 (Nat.succ_pos k); rw [Nat.zero_mul, Nat.add_zero] at h; exact h, ih.2 ?_⟩
      intro j hj
      have h := hall (j + 1) (Nat.succ_le_succ hj)
      have heq : (a + d) + j * d = a + (j + 1) * d := by
        rw [Nat.succ_mul, Nat.add_comm (j * d) d, ← Nat.add_assoc]
      rw [heq]; exact h

private def TermOne (hi lo a0 d r : UInt64) (k : Nat) : Prop :=
  k < r.toNat → maskColor (mask128Nat hi lo) ((a0.toNat + 1) + k * d.toNat) = true

private theorem run1_spec {hi lo a0 d r : UInt64}
    (hbound : ∀ k, k < r.toNat → a0.toNat + k * d.toNat < 128) (base : UInt64) :
    (run1_128_64 hi lo a0 d r base = 0 ∨ run1_128_64 hi lo a0 d r base = 1) ∧
    (run1_128_64 hi lo a0 d r base = 1 ↔ ∀ j, j < 1 → TermOne hi lo a0 d r (base.toNat + j)) := by
  unfold run1_128_64
  cases Nat.lt_or_ge base.toNat r.toNat with
  | inl hlt =>
    have hlt64 : base < r := hlt
    rw [iteTrue0 hlt64]
    have hpos_lt : a0.toNat + base.toNat * d.toNat < 128 := hbound base.toNat hlt
    have hmul_lt : base.toNat * d.toNat < 18446744073709551616 :=
      Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hpos_lt) (by decide)
    have hmul_eq : (base * d).toNat = base.toNat * d.toNat := modSmall (by decide) hmul_lt
    have hidx_eq : (a0 + base * d).toNat = a0.toNat + base.toNat * d.toNat := by
      rw [u64_add_toNat (by rw [hmul_eq]; exact Nat.lt_trans hpos_lt (by decide)), hmul_eq]
    have hidx_lt : (a0 + base * d).toNat < 128 := hidx_eq ▸ hpos_lt
    rw [m7_bit128_64_eq_maskColor hi lo (a0 + base * d) hidx_lt, hidx_eq]
    have hshift : a0.toNat + base.toNat * d.toNat + 1 = (a0.toNat + 1) + base.toNat * d.toNat :=
      Nat.add_right_comm a0.toNat (base.toNat * d.toNat) 1
    rw [hshift]
    cases hc : maskColor (mask128Nat hi lo) ((a0.toNat + 1) + base.toNat * d.toNat) with
    | false =>
      refine ⟨Or.inl rfl, ⟨fun h => False.elim ((by decide : (0 : UInt64) ≠ 1) h), fun hall => ?_⟩⟩
      have h0 := hall 0 (by decide)
      unfold TermOne at h0
      rw [Nat.add_zero] at h0
      have hfalse := h0 hlt
      rw [hc] at hfalse
      exact Bool.noConfusion hfalse
    | true =>
      refine ⟨Or.inr rfl, ⟨fun _ j hj => ?_, fun _ => rfl⟩⟩
      have hj0 : j = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.zero_le _)
      subst hj0
      intro _
      rw [Nat.add_zero]; exact hc
  | inr hge =>
    have hnlt64 : ¬ (base < r) := Nat.not_lt_of_ge hge
    rw [iteFalse0 hnlt64]
    refine ⟨Or.inr rfl, ⟨fun _ j hj => ?_, fun _ => rfl⟩⟩
    have hj0 : j = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.zero_le _)
    subst hj0
    intro hlt
    rw [Nat.add_zero] at hlt
    exact False.elim (Nat.not_le_of_gt hlt hge)

private theorem combine_run {P : Nat → Prop} {L : Nat} {u v : UInt64} {b : Nat}
    (hu01 : u = 0 ∨ u = 1) (hv01 : v = 0 ∨ v = 1)
    (hu : u = 1 ↔ ∀ j, j < L → P (b + j))
    (hv : v = 1 ↔ ∀ j, j < L → P (b + L + j)) :
    ((if u < 1 then (0 : UInt64) else v) = 0 ∨ (if u < 1 then (0 : UInt64) else v) = 1) ∧
    ((if u < 1 then (0 : UInt64) else v) = 1 ↔ ∀ j, j < L + L → P (b + j)) := by
  rcases hu01 with rfl | rfl
  · have hlt : (0 : UInt64) < 1 := by decide
    rw [iteTrue0 hlt]
    refine ⟨Or.inl rfl, ⟨fun h => False.elim ((by decide : (0 : UInt64) ≠ 1) h), fun hall => ?_⟩⟩
    exact hu.2 (fun j hj => hall j (Nat.lt_of_lt_of_le hj (Nat.le_add_right L L)))
  · have hnlt : ¬ ((1 : UInt64) < 1) := by decide
    rw [iteFalse0 hnlt]
    refine ⟨hv01, ⟨fun hv1 j hj => ?_, fun hall => hv.2 (fun j hj => ?_)⟩⟩
    · cases Nat.lt_or_ge j L with
      | inl hltL => exact (hu.1 rfl) j hltL
      | inr hgeL =>
        have hsub_lt : j - L < L := sub_lt_of_lt_double hgeL hj
        have hstep := (hv.1 hv1) (j - L) hsub_lt
        have heq : b + L + (j - L) = b + j := by
          rw [Nat.add_assoc, Nat.add_comm L (j - L), refill hgeL]
        rw [heq] at hstep; exact hstep
    · have hj2 : L + j < L + L := Nat.add_lt_add_left hj L
      have h := hall (L + j) hj2
      rw [← Nat.add_assoc] at h; exact h

private theorem run2_spec {hi lo a0 d r : UInt64}
    (hbound : ∀ k, k < r.toNat → a0.toNat + k * d.toNat < 128)
    (base : UInt64) (hb : base.toNat + 1 < 256) :
    (run2_128_64 hi lo a0 d r base = 0 ∨ run2_128_64 hi lo a0 d r base = 1) ∧
    (run2_128_64 hi lo a0 d r base = 1 ↔ ∀ j, j < 2 → TermOne hi lo a0 d r (base.toNat + j)) := by
  have heq : (base + 1).toNat = base.toNat + 1 := u64_add_toNat (Nat.lt_trans hb (by decide))
  have s1 := run1_spec (hi := hi) (lo := lo) (a0 := a0) (d := d) (r := r) hbound base
  have s2 := run1_spec (hi := hi) (lo := lo) (a0 := a0) (d := d) (r := r) hbound (base + 1)
  rw [heq] at s2
  exact combine_run s1.1 s2.1 s1.2 s2.2

private theorem run4_spec {hi lo a0 d r : UInt64}
    (hbound : ∀ k, k < r.toNat → a0.toNat + k * d.toNat < 128)
    (base : UInt64) (hb : base.toNat + 3 < 256) :
    (run4_128_64 hi lo a0 d r base = 0 ∨ run4_128_64 hi lo a0 d r base = 1) ∧
    (run4_128_64 hi lo a0 d r base = 1 ↔ ∀ j, j < 4 → TermOne hi lo a0 d r (base.toNat + j)) := by
  have hb1 : base.toNat + 1 < 256 := Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hb
  have hb2 : base.toNat + 2 < 256 := Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hb
  have heq : (base + 2).toNat = base.toNat + 2 := u64_add_toNat (Nat.lt_trans hb2 (by decide))
  have s1 := run2_spec (hi := hi) (lo := lo) (a0 := a0) (d := d) (r := r) hbound base hb1
  have s2 := run2_spec (hi := hi) (lo := lo) (a0 := a0) (d := d) (r := r) hbound (base + 2)
    (by rw [heq, Nat.add_assoc]; exact hb)
  rw [heq] at s2
  exact combine_run s1.1 s2.1 s1.2 s2.2

private theorem run8_spec {hi lo a0 d r : UInt64}
    (hbound : ∀ k, k < r.toNat → a0.toNat + k * d.toNat < 128)
    (base : UInt64) (hb : base.toNat + 7 < 256) :
    (run8_128_64 hi lo a0 d r base = 0 ∨ run8_128_64 hi lo a0 d r base = 1) ∧
    (run8_128_64 hi lo a0 d r base = 1 ↔ ∀ j, j < 8 → TermOne hi lo a0 d r (base.toNat + j)) := by
  have hb3 : base.toNat + 3 < 256 := Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hb
  have hb4 : base.toNat + 4 < 256 := Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hb
  have heq : (base + 4).toNat = base.toNat + 4 := u64_add_toNat (Nat.lt_trans hb4 (by decide))
  have s1 := run4_spec (hi := hi) (lo := lo) (a0 := a0) (d := d) (r := r) hbound base hb3
  have s2 := run4_spec (hi := hi) (lo := lo) (a0 := a0) (d := d) (r := r) hbound (base + 4)
    (by rw [heq, Nat.add_assoc]; exact hb)
  rw [heq] at s2
  exact combine_run s1.1 s2.1 s1.2 s2.2

private theorem run16_spec {hi lo a0 d r : UInt64}
    (hbound : ∀ k, k < r.toNat → a0.toNat + k * d.toNat < 128)
    (base : UInt64) (hb : base.toNat + 15 < 256) :
    (run16_128_64 hi lo a0 d r base = 0 ∨ run16_128_64 hi lo a0 d r base = 1) ∧
    (run16_128_64 hi lo a0 d r base = 1 ↔ ∀ j, j < 16 → TermOne hi lo a0 d r (base.toNat + j)) := by
  have hb7 : base.toNat + 7 < 256 := Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hb
  have hb8 : base.toNat + 8 < 256 := Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hb
  have heq : (base + 8).toNat = base.toNat + 8 := u64_add_toNat (Nat.lt_trans hb8 (by decide))
  have s1 := run8_spec (hi := hi) (lo := lo) (a0 := a0) (d := d) (r := r) hbound base hb7
  have s2 := run8_spec (hi := hi) (lo := lo) (a0 := a0) (d := d) (r := r) hbound (base + 8)
    (by rw [heq, Nat.add_assoc]; exact hb)
  rw [heq] at s2
  exact combine_run s1.1 s2.1 s1.2 s2.2

private theorem run32_spec {hi lo a0 d r : UInt64}
    (hbound : ∀ k, k < r.toNat → a0.toNat + k * d.toNat < 128)
    (base : UInt64) (hb : base.toNat + 31 < 256) :
    (run32_128_64 hi lo a0 d r base = 0 ∨ run32_128_64 hi lo a0 d r base = 1) ∧
    (run32_128_64 hi lo a0 d r base = 1 ↔ ∀ j, j < 32 → TermOne hi lo a0 d r (base.toNat + j)) := by
  have hb15 : base.toNat + 15 < 256 := Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hb
  have hb16 : base.toNat + 16 < 256 := Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hb
  have heq : (base + 16).toNat = base.toNat + 16 := u64_add_toNat (Nat.lt_trans hb16 (by decide))
  have s1 := run16_spec (hi := hi) (lo := lo) (a0 := a0) (d := d) (r := r) hbound base hb15
  have s2 := run16_spec (hi := hi) (lo := lo) (a0 := a0) (d := d) (r := r) hbound (base + 16)
    (by rw [heq, Nat.add_assoc]; exact hb)
  rw [heq] at s2
  exact combine_run s1.1 s2.1 s1.2 s2.2

private theorem run64_spec {hi lo a0 d r : UInt64}
    (hbound : ∀ k, k < r.toNat → a0.toNat + k * d.toNat < 128)
    (base : UInt64) (hb : base.toNat + 63 < 256) :
    (run64_128_64 hi lo a0 d r base = 0 ∨ run64_128_64 hi lo a0 d r base = 1) ∧
    (run64_128_64 hi lo a0 d r base = 1 ↔ ∀ j, j < 64 → TermOne hi lo a0 d r (base.toNat + j)) := by
  have hb31 : base.toNat + 31 < 256 := Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hb
  have hb32 : base.toNat + 32 < 256 := Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hb
  have heq : (base + 32).toNat = base.toNat + 32 := u64_add_toNat (Nat.lt_trans hb32 (by decide))
  have s1 := run32_spec (hi := hi) (lo := lo) (a0 := a0) (d := d) (r := r) hbound base hb31
  have s2 := run32_spec (hi := hi) (lo := lo) (a0 := a0) (d := d) (r := r) hbound (base + 32)
    (by rw [heq, Nat.add_assoc]; exact hb)
  rw [heq] at s2
  exact combine_run s1.1 s2.1 s1.2 s2.2

private theorem le_pred_of_lt_pos {k r : Nat} (hk : k < r) : k ≤ r - 1 := by
  cases r with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ r' => exact Nat.le_of_lt_succ hk

private theorem monoOneRun128_64_spec (hi lo a0 d r : UInt64)
    (hfit : a0.toNat + (r.toNat - 1) * d.toNat < 128) :
    (monoOneRun128_64 hi lo a0 d r = 0 ∨ monoOneRun128_64 hi lo a0 d r = 1) ∧
    (monoOneRun128_64 hi lo a0 d r = 1 ↔ ∀ j, j < 64 + 64 → TermOne hi lo a0 d r (0 + j)) := by
  have hbound : ∀ k, k < r.toNat → a0.toNat + k * d.toNat < 128 := fun k hk =>
    Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_right d.toNat (le_pred_of_lt_pos hk)) a0.toNat)
      hfit
  have s1 := run64_spec (hi := hi) (lo := lo) (a0 := a0) (d := d) (r := r) hbound 0 (by decide)
  have s2 := run64_spec (hi := hi) (lo := lo) (a0 := a0) (d := d) (r := r) hbound 64 (by decide)
  have h0 : (0 : UInt64).toNat = 0 := by decide
  have h64 : (64 : UInt64).toNat = 0 + 64 := by decide
  rw [h0] at s1
  rw [h64] at s2
  exact combine_run s1.1 s2.1 s1.2 s2.2

theorem m7_monoOneRun128_64_iff_monoAP (hi lo a0 d r : UInt64)
    (hr128 : r.toNat ≤ 128)
    (hfit : a0.toNat + (r.toNat - 1) * d.toNat < 128) :
    monoOneRun128_64 hi lo a0 d r = 1 ↔
      IsMonoAP r.toNat (a0.toNat + 1) d.toNat true (maskColor (mask128Nat hi lo)) := by
  have htop := (monoOneRun128_64_spec hi lo a0 d r hfit).2
  have hap := isMonoAP_iff_forall r.toNat (a0.toNat + 1) d.toNat true (maskColor (mask128Nat hi lo))
  refine htop.trans (Iff.trans ?_ hap.symm)
  constructor
  · intro hall j hj
    have hj128 : j < 64 + 64 := Nat.lt_of_lt_of_le hj hr128
    have ht := hall j hj128
    unfold TermOne at ht
    rw [Nat.zero_add] at ht
    exact ht hj
  · intro hall j _
    unfold TermOne
    rw [Nat.zero_add]
    intro hjr
    exact hall j hjr

/-! ## The Kernels on Checked Colourings and on the Lower-Bound Witnesses (M6) -/

private theorem ite_one_zero_of_ne_one {P : Prop} [Decidable P]
    (h : (if P then (1 : UInt64) else 0) ≠ 1) : (if P then (1 : UInt64) else 0) = 0 := by
  cases ‹Decidable P› with
  | isFalse _ => rfl
  | isTrue _ => exact False.elim (h rfl)

/-- **M6 on checked colourings (colour `0`).** If the two-limb word pair `(hi, lo)` packs a
    colouring accepted by `avoidsVdWMask r M` with `M ≤ 128`, the 3-progression kernel returns `0`
    on every progression that stays inside `{1..M}`. -/
theorem m7_tripleZero128_64_zero_on_checked_mask (hi lo : UInt64) {r M : Nat} (hM : M ≤ 128)
    (hw : avoidsVdWMask r M (mask128Nat hi lo) = true) (a0 d : UInt64) (hd : 1 ≤ d.toNat)
    (hfit : a0.toNat + 2 * d.toNat < M) : tripleZero128_64 hi lo a0 d = 0 :=
  ite_one_zero_of_ne_one (fun h1 => mask_no_ap3 hw hd hfit
    ((m7_tripleZero128_64_iff_monoAP3 hi lo a0 d (Nat.lt_of_lt_of_le hfit hM)).1 h1))

/-- **M6 on checked colourings (colour `1`).** Under the same hypothesis the run kernel returns `0`
    on every `r`-term progression that stays inside `{1..M}` (`rr` is the word holding `r`). -/
theorem m7_monoOneRun128_64_zero_on_checked_mask (hi lo : UInt64) {r M : Nat} (hr : 2 ≤ r)
    (hM : M ≤ 128) (hw : avoidsVdWMask r M (mask128Nat hi lo) = true) (a0 d rr : UInt64)
    (hd : 1 ≤ d.toNat) (hrr : rr.toNat = r) (hfit : a0.toNat + (r - 1) * d.toNat < M) :
    monoOneRun128_64 hi lo a0 d rr = 0 := by
  subst hrr
  have hfit128 : a0.toNat + (rr.toNat - 1) * d.toNat < 128 := Nat.lt_of_lt_of_le hfit hM
  have hk : rr.toNat - 1 ≤ (rr.toNat - 1) * d.toNat := by
    have h := Nat.mul_le_mul_left (rr.toNat - 1) hd
    rw [Nat.mul_one] at h; exact h
  have hk128 : rr.toNat - 1 < 128 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hk (Nat.le_add_left _ _)) hfit128
  have hr128 : rr.toNat ≤ 128 :=
    refill (Nat.le_trans (Nat.le_succ 1) hr) ▸ Nat.succ_le_of_lt hk128
  cases (monoOneRun128_64_spec hi lo a0 d rr hfit128).1 with
  | inl h0 => exact h0
  | inr h1 =>
    exact False.elim (mask_no_apr hr hw hd hfit
      ((m7_monoOneRun128_64_iff_monoAP hi lo a0 d rr hr128 hfit128).1 h1))

private theorem lower_witness_words :
    mask128Nat 0 0x00000fdbe77e5ebf = 17437156073151 ∧
    mask128Nat 0 0x016f5eef9f77af6f = 103405699718426479 ∧
    mask128Nat 0x0000000000000fdf 0x7aebdf6fbd75efbf = 74957978590245075414975 ∧
    mask128Nat 0x00000000fef6f99f 0xdeff5fef3f33edff = 78907767064602055971192434175 := by decide

/-- The four colourings behind `lower_bounds_W_3_7_to_10`, read as the two-limb words replayed by
    the C99 certifier, are accepted by the checker. -/
private theorem lower_witness_checks :
    avoidsVdWMask 7 45 (mask128Nat 0 0x00000fdbe77e5ebf) = true ∧
    avoidsVdWMask 8 57 (mask128Nat 0 0x016f5eef9f77af6f) = true ∧
    avoidsVdWMask 9 76 (mask128Nat 0x0000000000000fdf 0x7aebdf6fbd75efbf) = true ∧
    avoidsVdWMask 10 96 (mask128Nat 0x00000000fef6f99f 0xdeff5fef3f33edff) = true := by
  have ⟨h13, c96⟩ := splitBoth cert_lower_7_to_10
  have ⟨h12, c76⟩ := splitBoth h13
  have ⟨c45, c57⟩ := splitBoth h12
  have ⟨w45, w57, w76, w96⟩ := lower_witness_words
  exact ⟨w45 ▸ c45, w57 ▸ c57, w76 ▸ c76, w96 ▸ c96⟩

/-- **M6 on the lower-bound witnesses (colour `0`).** On the four witness words of
    `lower_bounds_W_3_7_to_10`, the unmodified 3-progression kernel returns `0` for every start `a0`
    and every step `d ≥ 1` whose progression stays inside the coloured range. -/
theorem m7_tripleZero128_64_zero_on_lower_bound_witnesses (a0 d : UInt64) (hd : 1 ≤ d.toNat) :
    (a0.toNat + 2 * d.toNat < 45 → tripleZero128_64 0 0x00000fdbe77e5ebf a0 d = 0) ∧
    (a0.toNat + 2 * d.toNat < 57 → tripleZero128_64 0 0x016f5eef9f77af6f a0 d = 0) ∧
    (a0.toNat + 2 * d.toNat < 76 →
      tripleZero128_64 0x0000000000000fdf 0x7aebdf6fbd75efbf a0 d = 0) ∧
    (a0.toNat + 2 * d.toNat < 96 →
      tripleZero128_64 0x00000000fef6f99f 0xdeff5fef3f33edff a0 d = 0) :=
  have ⟨c45, c57, c76, c96⟩ := lower_witness_checks
  ⟨m7_tripleZero128_64_zero_on_checked_mask _ _ (by decide) c45 a0 d hd,
   m7_tripleZero128_64_zero_on_checked_mask _ _ (by decide) c57 a0 d hd,
   m7_tripleZero128_64_zero_on_checked_mask _ _ (by decide) c76 a0 d hd,
   m7_tripleZero128_64_zero_on_checked_mask _ _ (by decide) c96 a0 d hd⟩

/-- **M6 on the lower-bound witnesses (colour `1`).** On the same four witness words, the
    unmodified run kernel returns `0` for every in-range progression of length `7`, `8`, `9`, `10`
    respectively. -/
theorem m7_monoOneRun128_64_zero_on_lower_bound_witnesses (a0 d : UInt64) (hd : 1 ≤ d.toNat) :
    (a0.toNat + 6 * d.toNat < 45 → monoOneRun128_64 0 0x00000fdbe77e5ebf a0 d 7 = 0) ∧
    (a0.toNat + 7 * d.toNat < 57 → monoOneRun128_64 0 0x016f5eef9f77af6f a0 d 8 = 0) ∧
    (a0.toNat + 8 * d.toNat < 76 →
      monoOneRun128_64 0x0000000000000fdf 0x7aebdf6fbd75efbf a0 d 9 = 0) ∧
    (a0.toNat + 9 * d.toNat < 96 →
      monoOneRun128_64 0x00000000fef6f99f 0xdeff5fef3f33edff a0 d 10 = 0) :=
  have ⟨c45, c57, c76, c96⟩ := lower_witness_checks
  ⟨m7_monoOneRun128_64_zero_on_checked_mask _ _ (by decide) (by decide) c45 a0 d 7 hd (by decide),
   m7_monoOneRun128_64_zero_on_checked_mask _ _ (by decide) (by decide) c57 a0 d 8 hd (by decide),
   m7_monoOneRun128_64_zero_on_checked_mask _ _ (by decide) (by decide) c76 a0 d 9 hd (by decide),
   m7_monoOneRun128_64_zero_on_checked_mask _ _ (by decide) (by decide) c96 a0 d 10 hd (by decide)⟩

end Crystal.Green14Bounds
