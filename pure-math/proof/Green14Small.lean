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

# Exact Van der Waerden Numbers `W(3, 3..5)` & Sharp Lower Bounds `W(3, 7..10)` (`GreensOpenProblems/14`)

Benchmark provenance:
  `FormalConjectures/GreensOpenProblems/14.lean :: Green14.W_3_3`, `W_3_4`, `W_3_5`,
  and constructive lower-bound certificates matching `W_3_7 = 46`, `W_3_8 = 58`,
  `W_3_9 = 77`, and `W_3_10 = 97` (`@[category research solved, AMS 5 11]`).
-/

namespace FormalConjectures.Green14Bounds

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

end FormalConjectures.Green14Bounds

namespace FormalConjectures.Green14Bounds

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

theorem not_vdw_of_mask {r M C : Nat} (hr : 2 ≤ r)
    (hw : avoidsVdWMask r M C = true) : ¬ VdWGuarantee3 r M := by
  have ⟨hno3, hnor⟩ := splitBoth hw
  intro hg
  rcases hg (maskColor C) with ⟨a, d, ha1, hd1, hfit, hm3⟩ | ⟨a, d, ha1, hd1, hfit, hmr⟩
  · let i := a - 1
    have hi_eq : i + 1 = a := refill ha1
    have hlt : i + 2 * d < M := by
      have ha : (i + 2 * d) + 1 = a + 2 * d := by rw [Nat.add_right_comm i _ 1, hi_eq]
      exact Nat.lt_of_succ_le (by rw [Nat.succ_eq_add_one, ha]; exact hfit)
    have hm3' : IsMonoAP 3 (i + 1) d false (maskColor C) := by rw [hi_eq]; exact hm3
    have htrue := allBit_of_monoAP C false d (2 + 1) i hm3'
    dsimp [bitVal] at htrue
    have hfalse := noAPScan_sound (Nat.le_of_ble_eq_true rfl : 1 ≤ 2) M C i d hd1 hlt hno3
    rw [hfalse] at htrue; nomatch htrue
  · let i := a - 1; let k := r - 1
    have hi_eq : i + 1 = a := refill ha1
    have hk1 : 1 ≤ k := Nat.sub_le_sub_right hr 1
    have hk_eq : k + 1 = r := refill (Nat.le_trans (Nat.le_succ 1) hr)
    have hlt : i + k * d < M := by
      have ha : (i + k * d) + 1 = a + k * d := by rw [Nat.add_right_comm i _ 1, hi_eq]
      exact Nat.lt_of_succ_le (by rw [Nat.succ_eq_add_one, ha]; exact hfit)
    have hmr' : IsMonoAP (k + 1) (i + 1) d true (maskColor C) := by rw [hk_eq, hi_eq]; exact hmr
    have htrue := allBit_of_monoAP C true d (k + 1) i hmr'
    dsimp [bitVal] at htrue
    have hfalse := noAPScan_sound hk1 M C i d hd1 hlt hnor
    rw [hfalse] at htrue; nomatch htrue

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

theorem sharp_lower_bounds_W_3_7_to_10 :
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

end FormalConjectures.Green14Bounds
