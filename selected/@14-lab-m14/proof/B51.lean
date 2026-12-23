/- Copyright (c) 2026 Natsuki Yamaguchi. Licensed under CC BY-NC 4.0 (https://creativecommons.org/licenses/by-nc/4.0/). No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. -/
set_option genInjectivity false
/-!
# Two vessels, reversible sensor control, and exact observation windows
-/
set_option genInjectivity false
set_option genCtorIdx false
set_option backward.match.sparseCases false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0
set_option maxRecDepth 32000

namespace NaturalProof

private theorem assoc (a b c : Nat) : (a*b)*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => exact (congrArg (·+a*b) ih).trans (Nat.mul_add _ _ _).symm

private theorem subAdd {a b : Nat} (h : b≤a) : a-b+b=a := by
  obtain ⟨k,hk⟩ := Nat.le.dest h
  subst a
  induction b generalizing k with
  | zero => rw [Nat.zero_add]; rfl
  | succ b ih =>
    rw [Nat.succ_add,Nat.succ_sub_succ_eq_sub]
    exact congrArg Nat.succ (ih k (Nat.le_add_right _ _))

private theorem modSmall (x y : Nat) (h : x<y) : Nat.modCore x y=x := by
  unfold Nat.modCore
  split
  · rw [Nat.modCore.go]
    split
    · exact False.elim (Nat.not_le_of_gt h (by assumption))
    · rfl
  · rfl

private theorem modCore (x y : Nat) (hy : 0<y) : Nat.modCore x y=x%y := by
  cases x with
  | zero => exact modSmall 0 y hy
  | succ n =>
    change Nat.modCore (n+1) y = (if y≤n+1 then Nat.modCore (n+1) y else n+1)
    split
    · rfl
    · exact modSmall _ _ (Nat.lt_of_not_ge (by assumption))

private theorem pairGo (y : Nat) (hy : 0<y) (f x : Nat) (hf : x<f) :
    y * Nat.div.go y hy f x hf + Nat.modCore.go y hy f x hf = x := by
  induction f generalizing x with
  | zero => exact False.elim (Nat.not_succ_le_zero x hf)
  | succ f ih =>
    rw [Nat.div.go, Nat.modCore.go]
    split
    · rename_i hx
      rw [Nat.mul_succ,Nat.add_right_comm,ih,subAdd hx]
    · exact Nat.zero_add x

private theorem division (x y : Nat) (hy : 0<y) : y*(x/y)+x%y=x := by
  rw [←modCore x y hy]
  change y*Nat.div x y+Nat.modCore x y=x
  unfold Nat.div Nat.modCore
  split
  · apply pairGo
  · contradiction

private theorem uniqueQuot {y q r q' r' : Nat} (hr : r<y) (hs : r'<y)
    (h : y*q+r=y*q'+r') : q=q' := by
  have forbid : ∀ a b c d : Nat, c<y → a<b → y*a+c≠y*b+d := by
    intro a b c d hc hab e
    have lt : y*a+c<y*(a+1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left hc _
    have le := Nat.le_trans (Nat.mul_le_mul_left y hab) (Nat.le_add_right (y*b) d)
    exact Nat.lt_irrefl _ (e ▸ Nat.lt_of_lt_of_le lt le)
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun hab => forbid _ _ _ _ hs hab h.symm))
    (Nat.le_of_not_gt (fun hab => forbid _ _ _ _ hr hab h))

private theorem remainder_lt (x y : Nat) (hy : 0<y) : x%y<y := by
  rw [←modCore _ _ hy]
  exact Nat.modCore_lt hy

private theorem cancelAdd (a : Nat) {b c : Nat} (h : a+b=a+c) : b=c := by
  induction a with
  | zero => rw [Nat.zero_add,Nat.zero_add] at h; exact h
  | succ a ih => rw [Nat.succ_add,Nat.succ_add] at h; exact ih (Nat.succ.inj h)

private theorem components (x y q r : Nat) (hy : 0<y) (hr : r<y) (e : y*q+r=x) :
    x/y=q ∧ x%y=r := by
  have k := division x y hy
  have t := k.trans e.symm
  have l := uniqueQuot (remainder_lt _ _ hy) hr t
  rw [l] at t
  exact ⟨l,cancelAdd _ t⟩

private theorem shiftedMod (x y k : Nat) (hy : 0<y) : (y*k+x)%y=x%y := by
  apply (components _ _ (k+x/y) (x%y) hy (remainder_lt _ _ hy) ?_).2
  rw [Nat.mul_add,Nat.add_assoc,division _ _ hy]

private theorem div_le_from {k x y : Nat} (hk : 0<k) (h : x*k≤y) : x≤y/k := by
  apply Nat.le_of_not_gt
  intro less
  have next := Nat.mul_le_mul_left k less
  change k*(y/k)+k≤k*x at next
  have last := Nat.add_lt_add_left (remainder_lt y k hk) (k*(y/k))
  rw [division y k hk] at last
  exact Nat.not_lt_of_ge h (Nat.lt_of_lt_of_le last ((Nat.mul_comm k x) ▸ next))

end NaturalProof
namespace SmallArithmetic
private theorem appendSub (a b : Nat) : a+b-b=a := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ,Nat.succ_sub_succ]; exact ih
private theorem fill {a b : Nat} (h : a≤b) : a+(b-a)=b := (Nat.add_comm _ _).trans (NaturalProof.subAdd h)
private theorem predPos {v : Nat} (h : 2≤v) : 1≤v-1 := by
  cases v with | zero => contradiction | succ j => exact Nat.le_of_succ_le_succ h
private theorem modTwo (x : Nat) : x%2=0 ∨ x%2=1 := by
  have t := NaturalProof.remainder_lt x 2 (by decide)
  cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with
  | inl e => exact .inr e
  | inr e => exact .inl (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ e))
private theorem powSum (a b c : Nat) : a^(b+c)=a^b*a^c := by
  induction c with
  | zero => exact (Nat.mul_one _).symm
  | succ c ih => rw [Nat.add_succ,Nat.pow_succ,Nat.pow_succ a c,ih,NaturalProof.assoc]
private theorem zeroDiv (x : Nat) : 0/x=0 := by
  cases x with
  | zero => rfl
  | succ x => exact (NaturalProof.components 0 _ 0 0 (Nat.succ_pos x) (Nat.succ_pos x) rfl).1
private theorem divOne (x : Nat) : x/1=x :=
  (NaturalProof.components x 1 x 0 (by decide) (by decide) (Nat.one_mul x)).1
private theorem divZero (x : Nat) : x/0=0 := by
  change Nat.div x 0=0
  unfold Nat.div
  split <;> first | rfl | contradiction
private theorem divDiv (x y z : Nat) : x/y/z=x/(y*z) := by
  cases y with
  | zero => rw [Nat.zero_mul,divZero x,zeroDiv z]
  | succ y =>
    cases z with
    | zero => rw [Nat.mul_zero,divZero,divZero]
    | succ z =>
      let b := y+1
      let c := z+1
      have hb : 0<b := Nat.succ_pos _
      have hc : 0<c := Nat.succ_pos _
      have small : b*((x/b)%c)+x%b<b*c := by
        have h := Nat.add_lt_add_left (NaturalProof.remainder_lt x b hb) (b*((x/b)%c))
        have endpt := Nat.mul_le_mul_left b (NaturalProof.remainder_lt (x/b) c hc)
        rw [Nat.mul_succ] at endpt
        exact Nat.lt_of_lt_of_le h endpt
      apply Eq.symm
      apply (NaturalProof.components x (b*c) (x/b/c) (b*((x/b)%c)+x%b) (Nat.mul_pos hb hc) small ?_).1
      rw [NaturalProof.assoc,←Nat.add_assoc,←Nat.mul_add,NaturalProof.division _ c hc,NaturalProof.division _ b hb]
private theorem addQ (x y : Nat) {z : Nat} (hz : 0<z) : (x+z*y)/z=x/z+y := by
  apply (NaturalProof.components _ _ _ (x%z) hz (NaturalProof.remainder_lt _ _ hz) ?_).1
  rw [Nat.mul_add,Nat.add_right_comm,NaturalProof.division _ _ hz]
private theorem addQR (x y : Nat) {z : Nat} (hz : 0<z) : (x+y*z)/z=x/z+y := by
  rw [Nat.mul_comm y z]; exact addQ x y hz
private theorem incQ (x : Nat) {z : Nat} (hz : 0<z) : (x+z)/z=x/z+1 := by
  have r := addQ x 1 hz
  rw [Nat.mul_one] at r; exact r
private theorem addR (x y z : Nat) : (x+y*z)%z=x%z := by
  cases z with
  | zero => rfl
  | succ z =>
    rw [Nat.add_comm,Nat.mul_comm y]
    exact NaturalProof.shiftedMod _ _ _ (Nat.succ_pos _)
private theorem boolAnd {a b : Bool} (h : (a && b)=true) : a=true ∧ b=true := by
  cases a with | false => contradiction | true => exact ⟨rfl,h⟩
end SmallArithmetic

namespace FormalConjectures.Green14W36

set_option exponentiation.threshold 65536

private abbrev pos2 : 0 < 2 := Nat.succ_pos 1
private theorem pow2_pos (k : Nat) : 0 < 2 ^ k := Nat.pow_pos pos2

noncomputable def IsMonoAP : Nat → Nat → Nat → Bool → (Nat → Bool) → Prop
  | 0, _, _, _, _ => True
  | k + 1, a, d, val, c => c a = val ∧ IsMonoAP k (a + d) d val c

noncomputable def VdWGuarantee3 (r N : Nat) : Prop :=
  ∀ c : Nat → Bool,
    (∃ a d : Nat, 1 ≤ a ∧ 1 ≤ d ∧ a + 2 * d ≤ N ∧ IsMonoAP 3 a d false c) ∨
    (∃ a d : Nat, 1 ≤ a ∧ 1 ≤ d ∧ a + (r - 1) * d ≤ N ∧ IsMonoAP r a d true c)

noncomputable def IsExactVdW3 (r N : Nat) : Prop :=
  1 ≤ N ∧ ¬ VdWGuarantee3 r (N - 1) ∧ VdWGuarantee3 r N

noncomputable def bitVal : Bool → Nat
  | false => 0
  | true  => 1

noncomputable def allBit (b mulD : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, cur => Nat.beq (Nat.mod cur 2) b && allBit b mulD k (Nat.div cur mulD)

noncomputable def maskColor (C x : Nat) : Bool :=
  Nat.beq (Nat.mod (Nat.div C (Nat.pow 2 (Nat.sub x 1))) 2) 1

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
      rw [SmallArithmetic.appendSub] at hhead
      rcases SmallArithmetic.modTwo (C / 2 ^ i) with h0 | h1
      · rw [h0] at hhead ⊢; cases val <;> first | rfl | cases hhead
      · rw [h1] at hhead ⊢; cases val <;> first | rfl | cases hhead
    rw [hbit, Bool.true_and, SmallArithmetic.divDiv, ← SmallArithmetic.powSum]
    have htail' : IsMonoAP k ((i + d) + 1) d val (maskColor C) := by
      rw [← Nat.add_right_comm i 1 d]; exact htail
    exact ih (i + d) htail'

noncomputable def noSteps (b k cur : Nat) : Nat → Bool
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
    have ⟨hcur, hprev⟩ := SmallArithmetic.boolAnd hok
    match Nat.eq_or_lt_of_le hdle with
    | Or.inl heq =>
      rw [heq]
      cases hm : allBit b (Nat.pow 2 (Nat.succ d')) (Nat.succ k) cur
      · rfl
      · rw [hm] at hcur; nomatch hcur
    | Or.inr hlt =>
      exact ih hprev hd1 (Nat.le_of_lt_succ hlt)

noncomputable def forceNat (n : Nat) (k : Nat → Bool) : Bool :=
  match n with
  | 0 => k 0
  | Nat.succ m => k (Nat.succ m)

theorem forceNat_eq (n : Nat) (k : Nat → Bool) : forceNat n k = k n := by
  cases n <;> rfl

/-- Linear-shift progression scanner (`cur` shifts by `div 2` each step — zero `2^(M-rem)` calls!). -/
noncomputable def noAPScan (b k : Nat) : Nat → Nat → Bool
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
    have ⟨h0, htl⟩ := SmallArithmetic.boolAnd hok
    cases j with
    | zero =>
      rw [Nat.pow_zero, SmallArithmetic.divOne]
      rw [Nat.zero_add] at hfit
      cases hb : Nat.beq (Nat.mod cur 2) b
      · unfold allBit
        change (Nat.beq (Nat.mod cur 2) b && _) = false
        rw [hb]; rfl
      · rw [hb] at h0; dsimp only at h0
        have hd_le : d ≤ r' / k :=
          NaturalProof.div_le_from hk (by rw [Nat.mul_comm]; exact Nat.le_of_lt_succ hfit)
        exact noSteps_sound h0 hd1 hd_le
    | succ j' =>
      have hfit' : j' + k * d < r' := by
        rw [Nat.succ_add] at hfit
        exact Nat.lt_of_succ_lt_succ hfit
      have hsub := ih (Nat.div cur 2) j' d hd1 hfit' htl
      change allBit b (2 ^ d) (k + 1) (cur / 2 / 2 ^ j') = false at hsub
      rw [SmallArithmetic.divDiv, ← Nat.pow_succ'] at hsub
      exact hsub

noncomputable def avoidsVdWMask (r M C : Nat) : Bool :=
  noAPScan 0 2 M C && noAPScan 1 (Nat.sub r 1) M C

theorem not_vdw_of_mask {r M C : Nat} (hr : 2 ≤ r)
    (hw : avoidsVdWMask r M C = true) : ¬ VdWGuarantee3 r M := by
  have ⟨hno3, hnor⟩ := SmallArithmetic.boolAnd hw
  intro hg
  rcases hg (maskColor C) with ⟨a, d, ha1, hd1, hfit, hm3⟩ | ⟨a, d, ha1, hd1, hfit, hmr⟩
  · let i := a - 1
    have hi_eq : i + 1 = a := NaturalProof.subAdd ha1
    have hlt : i + 2 * d < M := by
      have ha : (i + 2 * d) + 1 = a + 2 * d := by rw [Nat.add_right_comm i _ 1, hi_eq]
      exact Nat.lt_of_succ_le (by rw [Nat.succ_eq_add_one, ha]; exact hfit)
    have hm3' : IsMonoAP 3 (i + 1) d false (maskColor C) := by rw [hi_eq]; exact hm3
    have htrue := allBit_of_monoAP C false d (2 + 1) i hm3'
    dsimp [bitVal] at htrue
    have hfalse := noAPScan_sound (Nat.le_of_ble_eq_true rfl : 1 ≤ 2) M C i d hd1 hlt hno3
    rw [hfalse] at htrue; nomatch htrue
  · let i := a - 1; let k := r - 1
    have hi_eq : i + 1 = a := NaturalProof.subAdd ha1
    have hk1 : 1 ≤ k := SmallArithmetic.predPos hr
    have hk_eq : k + 1 = r := NaturalProof.subAdd (Nat.le_trans (Nat.le_succ 1) hr)
    have hlt : i + k * d < M := by
      have ha : (i + k * d) + 1 = a + k * d := by rw [Nat.add_right_comm i _ 1, hi_eq]
      exact Nat.lt_of_succ_le (by rw [Nat.succ_eq_add_one, ha]; exact hfit)
    have hmr' : IsMonoAP (k + 1) (i + 1) d true (maskColor C) := by rw [hk_eq, hi_eq]; exact hmr
    have htrue := allBit_of_monoAP C true d (k + 1) i hmr'
    dsimp [bitVal] at htrue
    have hfalse := noAPScan_sound hk1 M C i d hd1 hlt hnor
    rw [hfalse] at htrue; nomatch htrue

/-! ## Constructive 5-Opcode Unit-Propagation DPLL Bit-Stream Verifier -/

noncomputable def ConsistentMask (mask : Nat) (val : Bool) (c : Nat → Bool) : Prop :=
  ∀ j : Nat, (mask / 2 ^ j) % 2 = 1 → c (j + 1) = val

theorem consistentMask_zero (val : Bool) (c : Nat → Bool) : ConsistentMask 0 val c := by
  intro j h; rw [SmallArithmetic.zeroDiv] at h; nomatch h

theorem consistentMask_set {m u : Nat} {val : Bool} {c : Nat → Bool}
    (hc : ConsistentMask m val c)
    (hz : (m / 2 ^ u) % 2 = 0)
    (hcu : c (u + 1) = val) :
    ConsistentMask (m + 2 ^ u) val c := by
  intro j hj
  match Nat.lt_or_ge j u with
  | Or.inl hlt =>
    have hd : u = j + ((u - (j + 1)) + 1) := by
      have h1 : (j + 1) + (u - (j + 1)) = u := SmallArithmetic.fill hlt
      rw [Nat.add_assoc j 1 _, Nat.add_comm 1 _] at h1
      exact h1.symm
    have hpow : 2 ^ u = (2 ^ (u - (j + 1)) * 2) * 2 ^ j := by
      conv => lhs; rw [hd]
      rw [SmallArithmetic.powSum, Nat.pow_succ, Nat.mul_comm (2 ^ j) _]
    rw [hpow, SmallArithmetic.addQR _ _ (pow2_pos j), SmallArithmetic.addR] at hj
    exact hc j hj
  | Or.inr hge =>
    match Nat.eq_or_lt_of_le hge with
    | Or.inl heq => rw [← heq]; exact hcu
    | Or.inr hgt =>
      have hd : j = (u + 1) + (j - (u + 1)) := (SmallArithmetic.fill hgt).symm
      have hdiv_u1 : (m + 2 ^ u) / (2 ^ u * 2) = m / (2 ^ u * 2) := by
        rw [← SmallArithmetic.divDiv, ← SmallArithmetic.divDiv,
            SmallArithmetic.incQ m (pow2_pos u)]
        let q := m / 2 ^ u
        have hdm : q = 2 * (q / 2) := by
          have hd0 := (NaturalProof.division q 2 (by decide)).symm
          rw [hz, Nat.add_zero] at hd0
          exact hd0
        have hq1 : q + 1 = 1 + 2 * (q / 2) :=
          (Nat.add_comm q 1).trans (congrArg (1 + ·) hdm)
        rw [hq1, SmallArithmetic.addQ 1 (q / 2) pos2, Nat.zero_add]
      have hpow : 2 ^ j = (2 ^ u * 2) * 2 ^ (j - (u + 1)) := by
        conv => lhs; rw [hd]
        rw [SmallArithmetic.powSum, Nat.pow_succ]
      rw [hpow, ← SmallArithmetic.divDiv, hdiv_u1, SmallArithmetic.divDiv, ← hpow] at hj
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
    have ⟨hcur, htl⟩ := SmallArithmetic.boolAnd hok
    have hhead : c (i + 1) = val := hc i (Nat.eq_of_beq_eq_true hcur)
    rw [SmallArithmetic.divDiv, ← SmallArithmetic.powSum] at htl
    have htail := ih (i + d) htl
    rw [Nat.add_right_comm i d 1] at htail
    exact ⟨hhead, htail⟩

noncomputable def checkLeafAP (N len a d mask : Nat) : Bool :=
  Nat.ble 1 a && Nat.ble 1 d && Nat.ble (Nat.add a (Nat.mul (Nat.sub len 1) d)) N &&
  allBit 1 (Nat.pow 2 d) len (Nat.div mask (Nat.pow 2 (Nat.sub a 1)))

theorem leafAP_sound {N len a d mask : Nat} {val : Bool} {c : Nat → Bool}
    (hc : ConsistentMask mask val c)
    (hok : checkLeafAP N len a d mask = true) :
    ∃ a0 d0 : Nat, 1 ≤ a0 ∧ 1 ≤ d0 ∧ a0 + (len - 1) * d0 ≤ N ∧ IsMonoAP len a0 d0 val c := by
  unfold checkLeafAP at hok
  have ⟨h13, hbit⟩ := SmallArithmetic.boolAnd hok
  have ⟨h12, hfit_b⟩ := SmallArithmetic.boolAnd h13
  have ⟨ha_b, hd_b⟩ := SmallArithmetic.boolAnd h12
  have ha1 : 1 ≤ a := Nat.le_of_ble_eq_true ha_b
  have hm := monoAP_of_allBit_mask hc d len (a - 1) hbit
  rw [NaturalProof.subAdd ha1] at hm
  exact ⟨a, d, ha1, Nat.le_of_ble_eq_true hd_b, Nat.le_of_ble_eq_true hfit_b, hm⟩

noncomputable def dispatch5 (tag : Nat) (b0 b1 b2 b3 b4 : Unit → Bool) : Bool :=
  match tag with
  | 0 => b0 ()
  | 1 => b1 ()
  | 2 => b2 ()
  | 3 => b3 ()
  | _ + 4 => b4 ()

noncomputable def checkPackedDT : Nat → Nat → Nat → Nat → Nat → Nat → Bool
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
        let pL := Nat.pow 2 lenL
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
          have ⟨h14, hsub⟩ := SmallArithmetic.boolAnd hchk
          have ⟨h13, hleaf⟩ := SmallArithmetic.boolAnd h14
          have ⟨h12, hzT_b⟩ := SmallArithmetic.boolAnd h13
          have ⟨hv_b, hzF_b⟩ := SmallArithmetic.boolAnd h12
          let v := (code / 8) % 64
          have hv_eq : (v - 1) + 1 = v := NaturalProof.subAdd (Nat.le_of_ble_eq_true hv_b)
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
            have ⟨h14, hsub⟩ := SmallArithmetic.boolAnd hchk
            have ⟨h13, hleaf⟩ := SmallArithmetic.boolAnd h14
            have ⟨h12, hzT_b⟩ := SmallArithmetic.boolAnd h13
            have ⟨hv_b, hzF_b⟩ := SmallArithmetic.boolAnd h12
            let v := (code / 8) % 64
            have hv_eq : (v - 1) + 1 = v := NaturalProof.subAdd (Nat.le_of_ble_eq_true hv_b)
            cases hcv : c v
            · have hcv' : c ((v - 1) + 1) = false := by rw [hv_eq]; exact hcv
              exact ih _ _ _ c hsub (consistentMask_set hcF (Nat.eq_of_beq_eq_true hzF_b) hcv') hcT
            · have hcv' : c ((v - 1) + 1) = true := by rw [hv_eq]; exact hcv
              exact Or.inr (leafAP_sound (consistentMask_set hcT (Nat.eq_of_beq_eq_true hzT_b) hcv') hleaf)
          | succ t4 =>
            rw [ht0] at hchk; dsimp [dispatch5] at hchk
            rw [forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq] at hchk
            have ⟨h14, ht_ok⟩ := SmallArithmetic.boolAnd hchk
            have ⟨h13, hf_ok⟩ := SmallArithmetic.boolAnd h14
            have ⟨h12, hzT_b⟩ := SmallArithmetic.boolAnd h13
            have ⟨hv_b, hzF_b⟩ := SmallArithmetic.boolAnd h12
            let v := (code / 8) % 64
            have hv_eq : (v - 1) + 1 = v := NaturalProof.subAdd (Nat.le_of_ble_eq_true hv_b)
            cases hcv : c v
            · have hcv' : c ((v - 1) + 1) = false := by rw [hv_eq]; exact hcv
              exact ih _ _ _ c hf_ok
                (consistentMask_set hcF (Nat.eq_of_beq_eq_true hzF_b) hcv') hcT
            · have hcv' : c ((v - 1) + 1) = true := by rw [hv_eq]; exact hcv
              exact ih _ _ _ c ht_ok hcF
                (consistentMask_set hcT (Nat.eq_of_beq_eq_true hzT_b) hcv')

private noncomputable def code36F : Nat := 87829815900349251527467859993006079179517964048863694479989505775070327787455613817883225026429623108302701250195172781569903377425682474881720594865779647499637859195952336427913707268450281495569705660743144105203459315772506289260520258809239953643594553484879459602563596269728564619908201331491716337569138626577911736423898249099051716727629903914101532634802101637092850784693695952649917490582120708754286492832106974701836949791594808607460330600501151672339230600706753215339039813035459885746372666430784187005791526127423600037196487597855602197089721175966449806260000896294886746547807757434923383287843856248760118814778898742814494389639920836854310159352203345176363037656649201955587793988478393333204978353420381462734116019287602663259486631417445422638417201313630475665613498779501285830507570498608280058449576580063580262905516055387957863339178811504885461711125702656784916479720595551116051873510302633274248751152583491105979302616441229381418952264578004999941201131213245938445463660450015237136114374259067559265870267173849052110540984593671444075600044024487292279715173776052047641167073602681223829998492543020554169937380496892108212610724027974131065397288060903854493889456091069386299927316457577213716625596085985595300102841199905540628702675499077738611659492791534544727731675055982140782243112117665743189563873721305571308328992631623561898565721580808850455415661112301709729098013052083338482257642808518391359165162499089646072929139904900502174973254037295236263665176807281959070277975526853004112611725426917423825570068754564006430809701297727256763692024545843910713615752181468197398393941640395906928357858603851231270726544866546104732654021536496978936300146609844976942574491677683322575708180759122895072842348288727904376306551324689010738964336787716073192731563477713651349040060515112775208925259136557120752060788190153110783507249832500281380423238987547243892491694638684595623481863639945788284098400250761262046613955377339052545175581854196481640998912129927750125301761269113541318916603845319830501158973894536693061755302469454858092029434456428397012275276534641410358209605198523127123965613990612559624503449525636910383179220565698012850497731884780305479135826093365818262148959212118653579925521826303944712911076534405361511801337726072997711560187022127565504421692555759173116820874799061101553507931876315853611247906636024445365192815196614983602203078182892254602558726774221495682996299229855224932935128893689088839573508093533340144139273046041355121153355592280459109492887239673568331504357283392421097747783659097008462236284420916207713234136077474661430130113308327432062391955798738482469660930109956125217502194565762823391099637623817735037762754688723856177288018877722765630910112483146864984246967664210415777945847836893659905608665050452756353538740358007991319376759813939169181048760261981761775450824461295801217924230224589310814955785313640872239203634106102894142519732089953326622148900272504926767591692159395994976731926484917541971267208682345714727551643123498777070062059310312771965209952587192874671879199208913073535471901426665910141055250715008274893189357271649886435862121171028383957749702110063804905405384344287345989253391912469356259024865558448090379110232875796625857027561864818909528702331547823708681108137044704018484620695480347155060979591190106479446264771212523891934956722823222333492663415869908717996292522718322367671632885732824770734318949831747390688860547150696869284787177263583796807300159349611513893220327527361667735193802689100319777068227816884805349108846064110050263676
private noncomputable def code36T : Nat := 463136401088859223658282235570448340395935705762309585586721363464067405525674100025191781147742139945191314493482448154169025264327970002624564839001921667913983551851023865016637982231356921814335665375141684976605990173457918579870699973835602042987988825305619450400823298639553868338876680370898711332124288504248441065860820683486382280118927232660272343112710154745940642881120001686910047913325834902882818875788843613251725413124172159775857418469404259218964902073504649458686952790530041756024557111066748977205827840269250531600886607019999776960064280830302017734470378319762827063899685612724887900540717252679323796826986492907826495987701054724003487726443013241584460138436058247640583201746197183353461238598928893776519859985724751630019013252251660647697972228902162904310004702121182059517431365308299798307324175361934808445591616514312848966085165757470887812987766295344113115558531205296180621631120248237545824053103785583106581183527862398741012274098060819856419029493001969446360267617145176931462007324629386953025038987321317016164744069730395077517713135157756556179482760452070911394519352886401708087220157541373352618379206709896796281507552919767794753737759513353616204732993644275079852283041123037615347230100662951815859303877762512664929312897783874044429261364035735991021102358438608143968934526792233510621235723033909805200155910138817869255574951461771129001881404369999893370879024934285947156420629293135134198559038668173777686788208677269786668621226282077442032433115124653164907630975242208958408442340889917474326035177294264868367730920871171629645712017491918047776349236247577012069899334917363909808767321599358612259728127926352343932220688588758090010133599300203910250452658541887320723184323520659389687138175179065772812990474044192180067280812917028730408310439875866482006308961071218638512323209433271673781221403013337933024303844720893689154733123844227884950046223884249114927536956815361459713012985443498385894758151205304329991553440642586277789945490159851146304666646135967369279120297855417772689718137055265996483913403469064119620094905251488206278796166485427010080839687476190867673034411377415542718540396650263688603383551283605071590142361676160862265097618575392003764066346882275907312942890719713463794340332705692577913938548794717338478407232413261589758265680712804733376277649704974599511224917739483441270743303379984659052926390095063583304853910348011642996538733990619240772428516458643387235314533934728604331168395442806870412168295076512513927226445612753003647101226810634309870167923180559144345081215392825497617013466589431235468883557947253859831528083722928402833025489331348444402013017515927623612341175137360901428897195259960022475927075128269480910870385240992098506915463036221937398594398016936411213115976937210906135123292649038944781932930977213015245646413300565049567899833313046265555514059424553501827861213993648078627314651952086118284496877063966855463179271072366353770801194950064443275856739957706107972951464401117320978722551218749332571689474448006390720724641383644463142898523448592306723492302465680931875587166691533701073562563517757739458062528839175643950702629577059736223406470805232306746574749835657093660497447636635979830043944165971481344840067551761175247724552647297114371493233373271828483206890562559062011630491154294048757842640431390819455722458489388887957420644550414726682496109473625947350062027682408887267258247337273073269769159699538195626864420602807065459584963660735292230928039577110150726296340404041910056981082818753662167793834729373350323298414711894185403937675432575084746302069867564434157230048778969526087866694880049598687035143677213549936145573286378243407598480425051088249306108986227641524944042763236047618220424274302321598036802691241963373910725693101866812685725549959793570537000260277387156990310710558075927569314631865947402517157632859994379355517010633050874148798702989379088766332446035556636813792356120222671684313023154239699499256985635479532683170799744626535234075917028531381001164460888284598979848089483405071289960800178155885942485909584967979520417642412959072267400853331628383222274630681650829100655943500085256357114823663565764859529201963166887581461685523068288557283125648650819063694713665819895552448526945789622236376818682768607980156546868497941499794983341084860226033717520614951284979148417223664620424741606227095569234681534017610791077975538139298489328717625751272986234445754065504607920989019184644292185311174403404095327687154282629341312600714802785703999596333798284240312213323453210270347718889235204227553348865302022122183664943582897147033634660863794103005928384567929527368497144040922389568733740764945658579839882616026822312895797484471435026460484606551345322869069889658300872436666495488779662458199457142742418960248000402124050305732335445883194769965338316605242580267008277333230722093251984992264007158591066977118130665874679690093725106686484303580536443263185018214530959359087512075332884060991273011925518265117418082887912077187316069804802434163906630769272209570300598708572981277075654561804086992440002143769836198186189600364198394633149459647339337145258298210598724233102991982708188926336456413673657739911279761434218255861770724829452071316960279873180991658414110675249923519148773370481952653407869238074321387498433106409994244718892846417755633863492133568019393293910500330621864984595235932888845778442559757676906388486730262754195479224292859038547131483805056668647327015436415502892882112642050174884291432718613911329258089869134723096449133077636909886619053209493338960973323987022093962366403272757905980701783982638786088522761017235667858371528418146520032873012862151294996969936021145321063282970432577588271574191465279457603811417599793573185133080062409761368993817960879032510609618602199528396237896879952400053542795048436363986348646986631963507813612412357249924925886022658952456734739496932353026416004992783029931184030163379139992265814553946008374220760782855657279289339729066566387984799747506141564797713099446612424264778326580021741673825126326334836604606289108785799757697963021669527929806980875585423855556740985527733443206472021299238805096092568518867749222489681265613027190122542237959688058502152238345861310405979518632945330112863133247683319122312804066011648587413929414644233409278291593658461138423394297602771268548918372540858765925269507967871521173988753167178518744158649023234464501871741155862245931102624361546714774698808660233774725618860970936760434214746098084739758274335098744271266797700242714575834231971855436022612784363911845812034166110463462330149484835387780715710573312318325554982489362681557897900838045762034008170185059550973895748422788

private theorem cert_w36_F_and_low :
    (avoidsVdWMask 6 31 981323679 &&
     checkPackedDT 30 32 6 code36F 65536 0) = true := by decide

private theorem cert_w36_T :
    checkPackedDT 30 32 6 code36T 0 65536 = true := by decide

theorem vdw_upper_32 : VdWGuarantee3 6 32 := by
  have ⟨_, cF⟩ := SmallArithmetic.boolAnd cert_w36_F_and_low
  intro c
  have hc0F := consistentMask_zero false c
  have hc0T := consistentMask_zero true c
  cases hroot : c (16 + 1)
  · have hc1F : ConsistentMask 65536 false c := by
      have heq : 0 + 2 ^ 16 = 65536 := rfl
      rw [← heq]; exact consistentMask_set hc0F rfl hroot
    exact checkPackedDT_sound 30 code36F 65536 0 c cF hc1F hc0T
  · have hc1T : ConsistentMask 65536 true c := by
      have heq : 0 + 2 ^ 16 = 65536 := rfl
      rw [← heq]; exact consistentMask_set hc0T rfl hroot
    exact checkPackedDT_sound 30 code36T 0 65536 c cert_w36_T hc0F hc1T

/-- **Constructive Resolution of `Green14.W_3_6`**: `W(3, 6) = 32`! -/
theorem exact_W_3_6 : IsExactVdW3 6 32 :=
  let ⟨c_low, _⟩ := SmallArithmetic.boolAnd cert_w36_F_and_low
  ⟨Nat.le_of_ble_eq_true rfl,
   not_vdw_of_mask (Nat.le_of_ble_eq_true rfl) c_low,
   vdw_upper_32⟩

end FormalConjectures.Green14W36

set_option autoImplicit false
set_option maxRecDepth 100000

namespace WordRecoveryBasis
theorem modSmall {x m : Nat} (h : x < m) : x % m = x := by
  cases x with
  | zero => rfl
  | succ x =>
    change (if m ≤ x+1 then _ else _) = _
    split
    next k => exact False.elim (Nat.not_le_of_gt h k)
    next => rfl

theorem goSmall {m f x : Nat} (hm : 0 < m) (hf : x < f) (h : x < m) :
    Nat.modCore.go m hm f x hf = x := by
  cases f with
  | zero => exact False.elim (Nat.not_lt_zero _ hf)
  | succ f =>
    change dite _ _ _ = _
    split
    next k => exact False.elim (Nat.not_le_of_gt h k)
    next => rfl

theorem goIndependent {m : Nat} (hm : 0 < m) (a b x : Nat) (ha : x<a) (hb : x<b) :
    Nat.modCore.go m hm a x ha = Nat.modCore.go m hm b x hb := by
  induction a generalizing b x with
  | zero => exact False.elim (Nat.not_lt_zero _ ha)
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero _ hb)
    | succ b =>
      change dite _ _ _ = dite _ _ _
      split
      next h => exact ih b _ _ _
      next => rfl

theorem asGo {m : Nat} (hm : 0 < m) (x : Nat) :
    x % m = Nat.modCore.go m hm (x+1) x (Nat.lt_succ_self x) := by
  cases x with
  | zero => exact (goSmall hm _ hm).symm
  | succ x =>
    change (if m ≤ x+1 then Nat.modCore _ m else _) = _
    split
    next h =>
      unfold Nat.modCore
      split
      next => rfl
      next hn => exact False.elim (hn hm)
    next hn => exact (goSmall hm _ (Nat.lt_of_not_ge hn)).symm

theorem dropChunk {m x : Nat} (hm : 0 < m) (hx : m ≤ x) : x % m = (x-m) % m := by
  rw [asGo hm x, asGo hm (x-m)]
  change dite _ _ _ = _
  split
  next => exact goIndependent hm _ _ _ _ _
  next hn => exact False.elim (hn hx)

theorem subTail (x m : Nat) : (x+m)-m=x := by
  induction m with
  | zero => rfl
  | succ m ih => exact (Nat.succ_sub_succ_eq_sub ..).trans ih

theorem putBack {m x : Nat} (h : m≤x) : (x-m)+m=x := by
  obtain ⟨k,hk⟩ := Nat.le.dest h
  rw [← hk, Nat.add_comm m k, subTail]

theorem period (x m : Nat) (h : 0<m) : (x+m)%m=x%m := by
  rw [dropChunk h (Nat.le_add_left _ _), subTail]

end WordRecoveryBasis

namespace HeatRing
open WordRecoveryBasis

/-! ## Small tools -/

theorem iteTrue {α : Type} {p : Prop} [d : Decidable p] (h : p) (a b : α) : (if p then a else b) = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse n => exact absurd h n

theorem iteFalse {α : Type} {p : Prop} [d : Decidable p] (h : ¬ p) (a b : α) : (if p then a else b) = b := by
  cases d with
  | isTrue t => exact absurd t h
  | isFalse _ => rfl

theorem addRightCancel {a b : Nat} : (c : Nat) → a + c = b + c → a = b
  | 0, h => h
  | c + 1, h => addRightCancel c (Nat.succ.inj h)

theorem leSub {m o c : Nat} (h : m + o ≤ c) : m ≤ c - o := by
  have k := Nat.sub_le_sub_right h o
  rw [subTail] at k
  exact k

/-! ## Remainders of sums -/

theorem addModFuel {m : Nat} (hm : 0 < m) (z : Nat) :
    (n x : Nat) → x ≤ n → (x % m + z) % m = (x + z) % m
  | 0, x, h => by
    have x0 : x = 0 := Nat.le_antisymm h (Nat.zero_le x)
    rw [x0, modSmall hm]
  | n + 1, x, h => by
    cases Nat.lt_or_ge x m with
    | inl lt => rw [modSmall lt]
    | inr ge =>
      have small : x - m ≤ n :=
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le hm ge) hm) h)
      have ih := addModFuel hm z n (x - m) small
      have e : (x - m) + z + m = x + z := by
        rw [Nat.add_assoc, Nat.add_comm z m, ← Nat.add_assoc, putBack ge]
      rw [dropChunk hm ge, ih, ← e, period _ _ hm]

theorem addModL {m : Nat} (hm : 0 < m) (x z : Nat) : (x % m + z) % m = (x + z) % m :=
  addModFuel hm z x x (Nat.le_refl x)

theorem addModR {m : Nat} (hm : 0 < m) (x z : Nat) : (x + z % m) % m = (x + z) % m := by
  rw [Nat.add_comm x (z % m), addModL hm, Nat.add_comm]

theorem wrapAssoc {m : Nat} (hm : 0 < m) (x y z : Nat) :
    ((x + y) % m + z) % m = (x + (y + z) % m) % m := by
  rw [addModL hm, addModR hm, Nat.add_assoc]

theorem wrapCancel {m x y z : Nat} (hm : 0 < m) (hx : x < m) (hy : y < m) (hz : z ≤ m)
    (h : (x + z) % m = (y + z) % m) : x = y := by
  have k : ∀ w, w < m → ((w + z) % m + (m - z)) % m = w := by
    intro w hw
    rw [addModL hm, Nat.add_assoc, Nat.add_comm z (m - z), putBack hz, period _ _ hm, modSmall hw]
  have a := k x hx
  rw [h, k y hy] at a
  exact a.symm

theorem wrapSubExact {M a b : Nat} (hM : 0 < M) (hab : b ≤ a) (ha : a < M) : (M - b + a) % M = a - b := by
  have hb : b ≤ M := Nat.le_trans hab (Nat.le_of_lt ha)
  have x : (a - b) + (M - b + b) = M - b + ((a - b) + b) := by
    rw [Nat.add_comm (a - b) (M - b + b), Nat.add_assoc, Nat.add_comm b (a - b)]
  rw [putBack hb, putBack hab] at x
  rw [← x, period _ _ hM]
  exact modSmall (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)

/-! ## Carriers: anything that can be added up -/

class Tally (α : Type) where
  zero : α
  add : α → α → α
  assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  comm : ∀ a b : α, add a b = add b a
  zero_add : ∀ a : α, add zero a = a
  cancel : ∀ a b c : α, add a c = add b c → a = b

instance natTally : Tally Nat where
  zero := 0
  add := Nat.add
  assoc := Nat.add_assoc
  comm := Nat.add_comm
  zero_add := Nat.zero_add
  cancel := fun _ _ c h => addRightCancel c h

/-- A machine word type: `size` values, read as the whole numbers `0 … size - 1`; sums and
differences wrap around. -/
class Machine (W : Type) where
  size : Nat
  toNat : W → Nat
  toNat_lt : ∀ a : W, toNat a < size
  toNat_inj : ∀ a b : W, toNat a = toNat b → a = b
  add : W → W → W
  sub : W → W → W
  toNat_add : ∀ a b : W, toNat (add a b) = (toNat a + toNat b) % size
  toNat_sub : ∀ a b : W, toNat (sub a b) = (size - toNat b + toNat a) % size
  zero : W
  one : W
  toNat_zero : toNat zero = 0
  toNat_one : toNat one = 1
  lt : W → W → Prop
  decLt : ∀ a b : W, Decidable (lt a b)
  lt_iff : ∀ a b : W, lt a b ↔ toNat a < toNat b

instance {W : Type} [Machine W] (a b : W) : Decidable (Machine.lt a b) := Machine.decLt a b

theorem Machine.size_pos (W : Type) [Machine W] : 0 < Machine.size W :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (Machine.toNat_lt (Machine.zero : W))

/-- Words with wrapping addition can be added up like whole numbers. -/
instance machineTally {W : Type} [Machine W] : Tally W where
  zero := Machine.zero
  add := Machine.add
  assoc := fun a b c => Machine.toNat_inj _ _ (by
    rw [Machine.toNat_add, Machine.toNat_add, Machine.toNat_add, Machine.toNat_add]
    exact wrapAssoc (Machine.size_pos W) _ _ _)
  comm := fun a b => Machine.toNat_inj _ _ (by
    rw [Machine.toNat_add, Machine.toNat_add, Nat.add_comm])
  zero_add := fun a => Machine.toNat_inj _ _ (by
    rw [Machine.toNat_add, Machine.toNat_zero, Nat.zero_add]
    exact modSmall (Machine.toNat_lt a))
  cancel := fun a b c h => Machine.toNat_inj _ _ (by
    have k := congrArg Machine.toNat h
    rw [Machine.toNat_add, Machine.toNat_add] at k
    exact wrapCancel (Machine.size_pos W) (Machine.toNat_lt a) (Machine.toNat_lt b)
      (Nat.le_of_lt (Machine.toNat_lt c)) k)

theorem subAddW {W : Type} [Machine W] (x y : W) : Machine.add (Machine.sub x y) y = x := by
  apply Machine.toNat_inj
  have hy : Machine.toNat y ≤ Machine.size W := Nat.le_of_lt (Machine.toNat_lt y)
  rw [Machine.toNat_add, Machine.toNat_sub, addModL (Machine.size_pos W), Nat.add_assoc,
    Nat.add_comm (Machine.toNat x) (Machine.toNat y), ← Nat.add_assoc, putBack hy, Nat.add_comm,
    period _ _ (Machine.size_pos W), modSmall (Machine.toNat_lt x)]

instance : Machine UInt64 where
  size := 18446744073709551616
  toNat := UInt64.toNat
  toNat_lt := UInt64.toNat_lt
  toNat_inj := fun _ _ h => UInt64.toNat_inj.mp h
  add := fun a b => a + b
  sub := fun a b => a - b
  toNat_add := fun _ _ => rfl
  toNat_sub := fun _ _ => rfl
  zero := 0
  one := 1
  toNat_zero := rfl
  toNat_one := rfl
  lt := fun a b => a < b
  decLt := fun a b => inferInstanceAs (Decidable (a < b))
  lt_iff := fun _ _ => Iff.rfl

end HeatRing

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius.Transfer
open HeatRing WordRecoveryBasis
section

/-- A nonnegative scale with a unit, decidable strict comparison and subtraction
    that puts the amount back whenever the stock covers it. -/
class Scale (R : Type) [Tally R] where
  unit : R
  minus : R → R → R
  lt : R → R → Prop
  test : ∀ a b : R, Decidable (lt a b)
  floor : ∀ a : R, ¬ lt a Tally.zero
  restore : ∀ a p : R, (¬ lt a p) → Tally.add (minus a p) p = a

instance scaleNat : Scale Nat where
  unit := 1
  minus := Nat.sub
  lt := fun a b => a < b
  test := fun a b => inferInstanceAs (Decidable (a < b))
  floor := fun a => Nat.not_lt_of_ge (Nat.zero_le a)
  restore := fun _ _ h => putBack (Nat.le_of_not_lt h)

instance scaleW {W : Type} [Machine W] : Scale W where
  unit := Machine.one
  minus := Machine.sub
  lt := Machine.lt
  test := Machine.decLt
  floor := fun a h => by
    have d := (Machine.lt_iff a Machine.zero).mp h
    rw [Machine.toNat_zero] at d
    exact Nat.not_lt_of_ge (Nat.zero_le _) d
  restore := fun a p _ => subAddW a p

variable {R : Type} [Tally R] [Scale R]

instance (a b : R) : Decidable (Scale.lt a b) := Scale.test a b

def move (s d p : R) : R × R := (Scale.minus s p, Tally.add d p)

theorem balance_of_backing (s d p : R) (h : ¬ Scale.lt s p) :
    Tally.add (move s d p).1 (move s d p).2 = Tally.add s d := by
  change Tally.add (Scale.minus s p) (Tally.add d p) = _
  rw [Tally.comm d p, ← Tally.assoc, Scale.restore s p h]

end
end Frobenius.Transfer

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius.Transfer
open HeatRing WordRecoveryBasis
section

/-- Overfilled initial vessels may keep what they held, but may receive no more. -/
def high (d c : Nat) : Nat := if c < d then d else c

def Fits (s d c m : Nat) : Prop := m ≤ s ∧ m ≤ c - d

def Law (s d c m : Nat) : Prop :=
  (s - m) + (d + m) = s + d ∧ d + m ≤ high d c

theorem sub_empty {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  have e : b - b = 0 := by
    have k := subTail 0 b
    rw [Nat.zero_add] at k
    exact k
  exact Nat.le_antisymm (Nat.le_trans (Nat.sub_le_sub_right h b) (Nat.le_of_eq e)) (Nat.zero_le _)

theorem high_both (d c : Nat) : d ≤ high d c ∧ c ≤ high d c := by
  unfold high
  by_cases h : c < d
  · rw [iteTrue h]
    exact ⟨Nat.le_refl _,Nat.le_of_lt h⟩
  rw [iteFalse h]
  exact ⟨Nat.le_of_not_lt h,Nat.le_refl _⟩

theorem high_below {d c T : Nat} (l : d ≤ T) (r : c ≤ T) : high d c ≤ T := by
  unfold high
  by_cases h : c < d
  · rw [iteTrue h]
    exact l
  rw [iteFalse h]
  exact r

theorem room_iff {d c m : Nat} : m ≤ c-d ↔ d+m ≤ high d c := by
  unfold high
  by_cases h : c < d
  · rw [iteTrue h, sub_empty (Nat.le_of_lt h)]
    constructor
    · intro fit
      rw [Nat.le_antisymm fit (Nat.zero_le m)]
      exact Nat.le_refl _
    · intro fit
      have t := leSub (show m+d ≤ d by rw [Nat.add_comm]; exact fit)
      rw [sub_empty (Nat.le_refl d)] at t
      exact t
  rw [iteFalse h]
  constructor
  · intro fit
    rw [Nat.add_comm d]
    exact Nat.le_trans (Nat.add_le_add_right fit d)
      (Nat.le_of_eq (putBack (Nat.le_of_not_lt h)))
  · intro fit
    rw [Nat.add_comm d] at fit
    exact leSub fit

/-- The two guards are precisely conservation and the receiving bound. -/
theorem law_iff (s d c m : Nat) : Law s d c m ↔ Fits s d c m := by
  constructor
  · intro h
    have e := h.1
    rw [Nat.add_comm d m, ← Nat.add_assoc] at e
    have t := addRightCancel d e
    exact ⟨Nat.le_trans (Nat.le_add_left m (s-m)) (Nat.le_of_eq t), room_iff.mpr h.2⟩
  · intro h
    exact ⟨balance_of_backing (R:=Nat) s d m (Nat.not_lt_of_ge h.1), room_iff.mp h.2⟩

end
end Frobenius.Transfer

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius.Transfer
open HeatRing WordRecoveryBasis
section

variable {W : Type} [Machine W]

def readPair (z : W × W) : Nat × Nat :=
  (Machine.toNat z.1, Machine.toNat z.2)

def Exact (s d p : W) : Prop :=
  readPair (move s d p) = move (Machine.toNat s) (Machine.toNat d) (Machine.toNat p)

def limit (W : Type) [Machine W] : Nat := Machine.size W - 1

theorem upper (w : W) : Machine.toNat w ≤ limit W := leSub (Machine.toNat_lt w)

theorem limit_below (W : Type) [Machine W] : limit W < Machine.size W :=
  Nat.le_of_eq (putBack (show 1 ≤ Machine.size W from Machine.size_pos W))

theorem exact_remainder (s p : W) :
    Machine.toNat (Machine.sub s p) = Machine.toNat s - Machine.toNat p ↔
      Machine.toNat p ≤ Machine.toNat s := by
  rw [Machine.toNat_sub]
  constructor
  · intro h
    by_cases small : Machine.toNat s < Machine.toNat p
    · have hp := Machine.toNat_lt p
      have restore := putBack (Nat.le_of_lt hp)
      have lo : Machine.size W - Machine.toNat p + Machine.toNat s < Machine.size W :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left small _) (Nat.le_of_eq restore)
      rw [modSmall lo, sub_empty (Nat.le_of_lt small)] at h
      have vanish : Machine.size W - Machine.toNat p = 0 :=
        Nat.le_antisymm (Nat.le_trans (Nat.le_add_right _ (Machine.toNat s)) (Nat.le_of_eq h))
          (Nat.zero_le _)
      rw [vanish,Nat.zero_add] at restore
      exact False.elim ((Nat.not_le_of_lt hp) (Nat.le_of_eq restore.symm))
    exact Nat.le_of_not_lt small
  · intro h
    exact wrapSubExact (Machine.size_pos W) h (Machine.toNat_lt s)

theorem exact_inflow (d p : W) :
    Machine.toNat (Machine.add d p) = Machine.toNat d + Machine.toNat p ↔
      Machine.toNat d + Machine.toNat p < Machine.size W := by
  constructor
  · intro h
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq h.symm) (Machine.toNat_lt _)
  · intro h
    exact (Machine.toNat_add d p).trans (modSmall h)

theorem exact_iff_bounds (s d p : W) :
    Exact s d p ↔ Machine.toNat p ≤ Machine.toNat s ∧
      Machine.toNat d + Machine.toNat p < Machine.size W := by
  constructor
  · intro h
    exact ⟨(exact_remainder s p).mp (congrArg Prod.fst h),
      (exact_inflow d p).mp (congrArg Prod.snd h)⟩
  · intro h
    change (Machine.toNat (Machine.sub s p), Machine.toNat (Machine.add d p)) =
      (Machine.toNat s - Machine.toNat p, Machine.toNat d + Machine.toNat p)
    rw [(exact_remainder s p).mpr h.1, (exact_inflow d p).mpr h.2]

/-- At every representable capacity the physical law is equivalent to exact
    execution together with respect for that capacity on the machine. -/
theorem law_execution (s d p : W) (c : Nat) (hc : c < Machine.size W) :
    Law (Machine.toNat s) (Machine.toNat d) c (Machine.toNat p) ↔
      (Exact s d p ∧ Machine.toNat (move s d p).2 ≤ high (Machine.toNat d) c) := by
  constructor
  · intro h
    have cap : high (Machine.toNat d) c ≤ limit W :=
      high_below (upper d) (leSub hc)
    have z := (exact_iff_bounds s d p).mpr
      ⟨((law_iff _ _ _ _).mp h).1, Nat.lt_of_le_of_lt (Nat.le_trans h.2 cap) (limit_below W)⟩
    exact ⟨z,Nat.le_trans (Nat.le_of_eq (congrArg Prod.snd z)) h.2⟩
  · intro h
    apply (law_iff _ _ _ _).mpr
    exact ⟨((exact_iff_bounds s d p).mp h.1).1,
      room_iff.mpr (Nat.le_trans (Nat.le_of_eq (congrArg Prod.snd h.1).symm) h.2)⟩

/-- At maximal capacity the entire physical law equals exact execution,
    even for an arbitrary proposed transfer with no guards. -/
theorem law_at_limit (s d p : W) :
    Law (Machine.toNat s) (Machine.toNat d) (limit W) (Machine.toNat p) ↔ Exact s d p := by
  have t := law_execution s d p (limit W) (limit_below W)
  exact ⟨fun h => (t.mp h).1, fun h => t.mpr
    ⟨h,Nat.le_trans (upper _) (high_both _ _).2⟩⟩

end
end Frobenius.Transfer

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Frobenius.Transfer
open HeatRing WordRecoveryBasis
section

variable {W : Type} [Machine W]

theorem selected (x y v w : W) {X Y V K : Nat}
    (hx : Machine.toNat x=X) (hy : Machine.toNat y=Y)
    (hv : X < Y → Machine.toNat v=V) (hw : ¬ X < Y → Machine.toNat w=K) :
    Machine.toNat (if Machine.lt x y then v else w) = if X<Y then V else K := by
  have link := Machine.lt_iff x y
  rw [hx,hy] at link
  by_cases h : X < Y
  · rw [iteTrue h,iteTrue (link.mpr h)]
    exact hv h
  rw [iteFalse h, iteFalse (fun t => h (link.mp t))]
  exact hw h

def readCommands (u : Nat → W) (i : Nat) : Nat := Machine.toNat (u i)

end
end Frobenius.Transfer

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

/- Erdős 645. A finite obstruction on [1,46] forces the required progression. -/
namespace Erdos645.Bounded

private def Goal (c : Nat → Bool) : Prop :=
  ∃ x d : Nat, 0 < x ∧ x < d ∧ x+2*d ≤ 46 ∧ ∃ C, c x = C ∧ c (x+d) = C ∧ c (x+2*d) = C

private theorem hit (c : Nat → Bool) (x d : Nat) (hx : 0 < x) (hd : x < d) (edge : x+2*d ≤ 46)
    (b : Bool) (h₀ : c x = b) (h₁ : c (x+d) = b) (h₂ : c (x+2*d) = b) : Goal c :=
  ⟨x,d,hx,hd,edge,b,h₀,h₁,h₂⟩

set_option maxHeartbeats 2000000 in
theorem until_46 (c : Nat → Bool) : ∃ x d, 0 < x ∧ x < d ∧ x+2*d ≤ 46 ∧
    (∃ C, c x = C ∧ c (x+d) = C ∧ c (x+2*d) = C) := by
  cases h3 : c 3
  · cases h11 : c 11
    · cases h19 : c 19
      · exact hit c 3 8 (by decide) (by decide) (by decide) false h3 h11 h19
      · cases h7 : c 7
        · exact hit c 3 4 (by decide) (by decide) (by decide) false h3 h7 h11
        · cases h1 : c 1
          · cases h5 : c 5
            · exact hit c 1 2 (by decide) (by decide) (by decide) false h1 h3 h5
            · cases h21 : c 21
              · exact hit c 1 10 (by decide) (by decide) (by decide) false h1 h11 h21
              · cases h13 : c 13
                · cases h23 : c 23
                  · exact hit c 3 10 (by decide) (by decide) (by decide) false h3 h13 h23
                  · cases h8 : c 8
                    · exact hit c 3 5 (by decide) (by decide) (by decide) false h3 h8 h13
                    · cases h14 : c 14
                      · cases h25 : c 25
                        · exact hit c 3 11 (by decide) (by decide) (by decide) false h3 h14 h25
                        · cases h12 : c 12
                          · cases h42 : c 42
                            · cases h27 : c 27
                              · exact hit c 12 15 (by decide) (by decide) (by decide) false h12 h27 h42
                              · cases h46 : c 46
                                · cases h29 : c 29
                                  · exact hit c 12 17 (by decide) (by decide) (by decide) false h12 h29 h46
                                  · cases h9 : c 9
                                    · cases h4 : c 4
                                      · exact hit c 4 5 (by decide) (by decide) (by decide) false h4 h9 h14
                                      · cases h17 : c 17
                                        · exact hit c 1 8 (by decide) (by decide) (by decide) false h1 h9 h17
                                        · cases h30 : c 30
                                          · exact hit c 14 16 (by decide) (by decide) (by decide) false h14 h30 h46
                                          · exact hit c 4 13 (by decide) (by decide) (by decide) true h4 h17 h30
                                    · exact hit c 9 10 (by decide) (by decide) (by decide) true h9 h19 h29
                                · exact hit c 8 19 (by decide) (by decide) (by decide) true h8 h27 h46
                            · exact hit c 8 17 (by decide) (by decide) (by decide) true h8 h25 h42
                          · exact hit c 5 7 (by decide) (by decide) (by decide) true h5 h12 h19
                      · exact hit c 5 9 (by decide) (by decide) (by decide) true h5 h14 h23
                · exact hit c 5 8 (by decide) (by decide) (by decide) true h5 h13 h21
          · cases h13 : c 13
            · cases h8 : c 8
              · exact hit c 3 5 (by decide) (by decide) (by decide) false h3 h8 h13
              · cases h15 : c 15
                · cases h9 : c 9
                  · exact hit c 3 6 (by decide) (by decide) (by decide) false h3 h9 h15
                  · cases h17 : c 17
                    · cases h5 : c 5
                      · exact hit c 5 6 (by decide) (by decide) (by decide) false h5 h11 h17
                      · cases h23 : c 23
                        · exact hit c 3 10 (by decide) (by decide) (by decide) false h3 h13 h23
                        · cases h14 : c 14
                          · cases h25 : c 25
                            · exact hit c 3 11 (by decide) (by decide) (by decide) false h3 h14 h25
                            · cases h29 : c 29
                              · cases h12 : c 12
                                · cases h46 : c 46
                                  · exact hit c 12 17 (by decide) (by decide) (by decide) false h12 h29 h46
                                  · cases h4 : c 4
                                    · cases h37 : c 37
                                      · cases h20 : c 20
                                        · exact hit c 3 17 (by decide) (by decide) (by decide) false h3 h20 h37
                                        · cases h39 : c 39
                                          · cases h26 : c 26
                                            · exact hit c 4 11 (by decide) (by decide) (by decide) false h4 h15 h26
                                            · cases h44 : c 44
                                              · exact hit c 14 15 (by decide) (by decide) (by decide) false h14 h29 h44
                                              · exact hit c 8 18 (by decide) (by decide) (by decide) true h8 h26 h44
                                          · exact hit c 1 19 (by decide) (by decide) (by decide) true h1 h20 h39
                                      · exact hit c 1 18 (by decide) (by decide) (by decide) true h1 h19 h37
                                    · exact hit c 4 21 (by decide) (by decide) (by decide) true h4 h25 h46
                                · exact hit c 5 7 (by decide) (by decide) (by decide) true h5 h12 h19
                              · exact hit c 9 10 (by decide) (by decide) (by decide) true h9 h19 h29
                          · exact hit c 5 9 (by decide) (by decide) (by decide) true h5 h14 h23
                    · exact hit c 1 8 (by decide) (by decide) (by decide) true h1 h9 h17
                · exact hit c 1 7 (by decide) (by decide) (by decide) true h1 h8 h15
            · exact hit c 1 6 (by decide) (by decide) (by decide) true h1 h7 h13
    · cases h1 : c 1
      · cases h5 : c 5
        · exact hit c 1 2 (by decide) (by decide) (by decide) false h1 h3 h5
        · cases h17 : c 17
          · cases h9 : c 9
            · exact hit c 1 8 (by decide) (by decide) (by decide) false h1 h9 h17
            · cases h13 : c 13
              · cases h23 : c 23
                · exact hit c 3 10 (by decide) (by decide) (by decide) false h3 h13 h23
                · cases h14 : c 14
                  · cases h8 : c 8
                    · exact hit c 3 5 (by decide) (by decide) (by decide) false h3 h8 h13
                    · cases h25 : c 25
                      · exact hit c 3 11 (by decide) (by decide) (by decide) false h3 h14 h25
                      · cases h39 : c 39
                        · cases h20 : c 20
                          · exact hit c 1 19 (by decide) (by decide) (by decide) false h1 h20 h39
                          · cases h35 : c 35
                            · cases h19 : c 19
                              · exact hit c 3 16 (by decide) (by decide) (by decide) false h3 h19 h35
                              · cases h29 : c 29
                                · cases h12 : c 12
                                  · cases h46 : c 46
                                    · exact hit c 12 17 (by decide) (by decide) (by decide) false h12 h29 h46
                                    · cases h4 : c 4
                                      · cases h42 : c 42
                                        · cases h27 : c 27
                                          · exact hit c 12 15 (by decide) (by decide) (by decide) false h12 h27 h42
                                          · exact hit c 8 19 (by decide) (by decide) (by decide) true h8 h27 h46
                                        · exact hit c 8 17 (by decide) (by decide) (by decide) true h8 h25 h42
                                      · exact hit c 4 21 (by decide) (by decide) (by decide) true h4 h25 h46
                                  · exact hit c 5 7 (by decide) (by decide) (by decide) true h5 h12 h19
                                · exact hit c 9 10 (by decide) (by decide) (by decide) true h9 h19 h29
                            · exact hit c 11 12 (by decide) (by decide) (by decide) true h11 h23 h35
                        · exact hit c 11 14 (by decide) (by decide) (by decide) true h11 h25 h39
                  · exact hit c 5 9 (by decide) (by decide) (by decide) true h5 h14 h23
              · cases h21 : c 21
                · cases h39 : c 39
                  · exact hit c 3 18 (by decide) (by decide) (by decide) false h3 h21 h39
                  · cases h25 : c 25
                    · cases h14 : c 14
                      · exact hit c 3 11 (by decide) (by decide) (by decide) false h3 h14 h25
                      · cases h4 : c 4
                        · cases h46 : c 46
                          · exact hit c 4 21 (by decide) (by decide) (by decide) false h4 h25 h46
                          · cases h30 : c 30
                            · exact hit c 4 13 (by decide) (by decide) (by decide) false h4 h17 h30
                            · exact hit c 14 16 (by decide) (by decide) (by decide) true h14 h30 h46
                        · exact hit c 4 5 (by decide) (by decide) (by decide) true h4 h9 h14
                    · exact hit c 11 14 (by decide) (by decide) (by decide) true h11 h25 h39
                · exact hit c 5 8 (by decide) (by decide) (by decide) true h5 h13 h21
          · exact hit c 5 6 (by decide) (by decide) (by decide) true h5 h11 h17
      · cases h21 : c 21
        · cases h39 : c 39
          · exact hit c 3 18 (by decide) (by decide) (by decide) false h3 h21 h39
          · cases h25 : c 25
            · cases h20 : c 20
              · cases h37 : c 37
                · exact hit c 3 17 (by decide) (by decide) (by decide) false h3 h20 h37
                · cases h19 : c 19
                  · cases h35 : c 35
                    · exact hit c 3 16 (by decide) (by decide) (by decide) false h3 h19 h35
                    · cases h23 : c 23
                      · cases h13 : c 13
                        · exact hit c 3 10 (by decide) (by decide) (by decide) false h3 h13 h23
                        · cases h14 : c 14
                          · exact hit c 3 11 (by decide) (by decide) (by decide) false h3 h14 h25
                          · cases h7 : c 7
                            · cases h9 : c 9
                              · cases h15 : c 15
                                · exact hit c 3 6 (by decide) (by decide) (by decide) false h3 h9 h15
                                · cases h8 : c 8
                                  · cases h29 : c 29
                                    · exact hit c 9 10 (by decide) (by decide) (by decide) false h9 h19 h29
                                    · cases h44 : c 44
                                      · cases h26 : c 26
                                        · exact hit c 8 18 (by decide) (by decide) (by decide) false h8 h26 h44
                                        · cases h4 : c 4
                                          · cases h46 : c 46
                                            · exact hit c 4 21 (by decide) (by decide) (by decide) false h4 h25 h46
                                            · cases h12 : c 12
                                              · cases h30 : c 30
                                                · cases h17 : c 17
                                                  · exact hit c 4 13 (by decide) (by decide) (by decide) false h4 h17 h30
                                                  · cases h5 : c 5
                                                    · exact hit c 5 7 (by decide) (by decide) (by decide) false h5 h12 h19
                                                    · exact hit c 5 6 (by decide) (by decide) (by decide) true h5 h11 h17
                                                · exact hit c 14 16 (by decide) (by decide) (by decide) true h14 h30 h46
                                              · exact hit c 12 17 (by decide) (by decide) (by decide) true h12 h29 h46
                                          · exact hit c 4 11 (by decide) (by decide) (by decide) true h4 h15 h26
                                      · exact hit c 14 15 (by decide) (by decide) (by decide) true h14 h29 h44
                                  · exact hit c 1 7 (by decide) (by decide) (by decide) true h1 h8 h15
                              · cases h4 : c 4
                                · cases h17 : c 17
                                  · cases h46 : c 46
                                    · exact hit c 4 21 (by decide) (by decide) (by decide) false h4 h25 h46
                                    · cases h30 : c 30
                                      · exact hit c 4 13 (by decide) (by decide) (by decide) false h4 h17 h30
                                      · exact hit c 14 16 (by decide) (by decide) (by decide) true h14 h30 h46
                                  · exact hit c 1 8 (by decide) (by decide) (by decide) true h1 h9 h17
                                · exact hit c 4 5 (by decide) (by decide) (by decide) true h4 h9 h14
                            · exact hit c 1 6 (by decide) (by decide) (by decide) true h1 h7 h13
                      · exact hit c 11 12 (by decide) (by decide) (by decide) true h11 h23 h35
                  · exact hit c 1 18 (by decide) (by decide) (by decide) true h1 h19 h37
              · exact hit c 1 19 (by decide) (by decide) (by decide) true h1 h20 h39
            · exact hit c 11 14 (by decide) (by decide) (by decide) true h11 h25 h39
        · exact hit c 1 10 (by decide) (by decide) (by decide) true h1 h11 h21
  · cases h11 : c 11
    · cases h1 : c 1
      · cases h21 : c 21
        · exact hit c 1 10 (by decide) (by decide) (by decide) false h1 h11 h21
        · cases h39 : c 39
          · cases h25 : c 25
            · exact hit c 11 14 (by decide) (by decide) (by decide) false h11 h25 h39
            · cases h20 : c 20
              · exact hit c 1 19 (by decide) (by decide) (by decide) false h1 h20 h39
              · cases h37 : c 37
                · cases h19 : c 19
                  · exact hit c 1 18 (by decide) (by decide) (by decide) false h1 h19 h37
                  · cases h35 : c 35
                    · cases h23 : c 23
                      · exact hit c 11 12 (by decide) (by decide) (by decide) false h11 h23 h35
                      · cases h13 : c 13
                        · cases h14 : c 14
                          · cases h7 : c 7
                            · exact hit c 1 6 (by decide) (by decide) (by decide) false h1 h7 h13
                            · cases h9 : c 9
                              · cases h4 : c 4
                                · exact hit c 4 5 (by decide) (by decide) (by decide) false h4 h9 h14
                                · cases h17 : c 17
                                  · exact hit c 1 8 (by decide) (by decide) (by decide) false h1 h9 h17
                                  · cases h46 : c 46
                                    · cases h30 : c 30
                                      · exact hit c 14 16 (by decide) (by decide) (by decide) false h14 h30 h46
                                      · exact hit c 4 13 (by decide) (by decide) (by decide) true h4 h17 h30
                                    · exact hit c 4 21 (by decide) (by decide) (by decide) true h4 h25 h46
                              · cases h15 : c 15
                                · cases h8 : c 8
                                  · exact hit c 1 7 (by decide) (by decide) (by decide) false h1 h8 h15
                                  · cases h29 : c 29
                                    · cases h44 : c 44
                                      · exact hit c 14 15 (by decide) (by decide) (by decide) false h14 h29 h44
                                      · cases h26 : c 26
                                        · cases h4 : c 4
                                          · exact hit c 4 11 (by decide) (by decide) (by decide) false h4 h15 h26
                                          · cases h46 : c 46
                                            · cases h12 : c 12
                                              · exact hit c 12 17 (by decide) (by decide) (by decide) false h12 h29 h46
                                              · cases h30 : c 30
                                                · exact hit c 14 16 (by decide) (by decide) (by decide) false h14 h30 h46
                                                · cases h17 : c 17
                                                  · cases h5 : c 5
                                                    · exact hit c 5 6 (by decide) (by decide) (by decide) false h5 h11 h17
                                                    · exact hit c 5 7 (by decide) (by decide) (by decide) true h5 h12 h19
                                                  · exact hit c 4 13 (by decide) (by decide) (by decide) true h4 h17 h30
                                            · exact hit c 4 21 (by decide) (by decide) (by decide) true h4 h25 h46
                                        · exact hit c 8 18 (by decide) (by decide) (by decide) true h8 h26 h44
                                    · exact hit c 9 10 (by decide) (by decide) (by decide) true h9 h19 h29
                                · exact hit c 3 6 (by decide) (by decide) (by decide) true h3 h9 h15
                          · exact hit c 3 11 (by decide) (by decide) (by decide) true h3 h14 h25
                        · exact hit c 3 10 (by decide) (by decide) (by decide) true h3 h13 h23
                    · exact hit c 3 16 (by decide) (by decide) (by decide) true h3 h19 h35
                · exact hit c 3 17 (by decide) (by decide) (by decide) true h3 h20 h37
          · exact hit c 3 18 (by decide) (by decide) (by decide) true h3 h21 h39
      · cases h5 : c 5
        · cases h17 : c 17
          · exact hit c 5 6 (by decide) (by decide) (by decide) false h5 h11 h17
          · cases h9 : c 9
            · cases h13 : c 13
              · cases h21 : c 21
                · exact hit c 5 8 (by decide) (by decide) (by decide) false h5 h13 h21
                · cases h39 : c 39
                  · cases h25 : c 25
                    · exact hit c 11 14 (by decide) (by decide) (by decide) false h11 h25 h39
                    · cases h14 : c 14
                      · cases h4 : c 4
                        · exact hit c 4 5 (by decide) (by decide) (by decide) false h4 h9 h14
                        · cases h46 : c 46
                          · cases h30 : c 30
                            · exact hit c 14 16 (by decide) (by decide) (by decide) false h14 h30 h46
                            · exact hit c 4 13 (by decide) (by decide) (by decide) true h4 h17 h30
                          · exact hit c 4 21 (by decide) (by decide) (by decide) true h4 h25 h46
                      · exact hit c 3 11 (by decide) (by decide) (by decide) true h3 h14 h25
                  · exact hit c 3 18 (by decide) (by decide) (by decide) true h3 h21 h39
              · cases h23 : c 23
                · cases h14 : c 14
                  · exact hit c 5 9 (by decide) (by decide) (by decide) false h5 h14 h23
                  · cases h8 : c 8
                    · cases h25 : c 25
                      · cases h39 : c 39
                        · exact hit c 11 14 (by decide) (by decide) (by decide) false h11 h25 h39
                        · cases h20 : c 20
                          · cases h35 : c 35
                            · exact hit c 11 12 (by decide) (by decide) (by decide) false h11 h23 h35
                            · cases h19 : c 19
                              · cases h29 : c 29
                                · exact hit c 9 10 (by decide) (by decide) (by decide) false h9 h19 h29
                                · cases h12 : c 12
                                  · exact hit c 5 7 (by decide) (by decide) (by decide) false h5 h12 h19
                                  · cases h46 : c 46
                                    · cases h4 : c 4
                                      · exact hit c 4 21 (by decide) (by decide) (by decide) false h4 h25 h46
                                      · cases h42 : c 42
                                        · exact hit c 8 17 (by decide) (by decide) (by decide) false h8 h25 h42
                                        · cases h27 : c 27
                                          · exact hit c 8 19 (by decide) (by decide) (by decide) false h8 h27 h46
                                          · exact hit c 12 15 (by decide) (by decide) (by decide) true h12 h27 h42
                                    · exact hit c 12 17 (by decide) (by decide) (by decide) true h12 h29 h46
                              · exact hit c 3 16 (by decide) (by decide) (by decide) true h3 h19 h35
                          · exact hit c 1 19 (by decide) (by decide) (by decide) true h1 h20 h39
                      · exact hit c 3 11 (by decide) (by decide) (by decide) true h3 h14 h25
                    · exact hit c 3 5 (by decide) (by decide) (by decide) true h3 h8 h13
                · exact hit c 3 10 (by decide) (by decide) (by decide) true h3 h13 h23
            · exact hit c 1 8 (by decide) (by decide) (by decide) true h1 h9 h17
        · exact hit c 1 2 (by decide) (by decide) (by decide) true h1 h3 h5
    · cases h19 : c 19
      · cases h7 : c 7
        · cases h1 : c 1
          · cases h13 : c 13
            · exact hit c 1 6 (by decide) (by decide) (by decide) false h1 h7 h13
            · cases h8 : c 8
              · cases h15 : c 15
                · exact hit c 1 7 (by decide) (by decide) (by decide) false h1 h8 h15
                · cases h9 : c 9
                  · cases h17 : c 17
                    · exact hit c 1 8 (by decide) (by decide) (by decide) false h1 h9 h17
                    · cases h5 : c 5
                      · cases h23 : c 23
                        · cases h14 : c 14
                          · exact hit c 5 9 (by decide) (by decide) (by decide) false h5 h14 h23
                          · cases h25 : c 25
                            · cases h29 : c 29
                              · exact hit c 9 10 (by decide) (by decide) (by decide) false h9 h19 h29
                              · cases h12 : c 12
                                · exact hit c 5 7 (by decide) (by decide) (by decide) false h5 h12 h19
                                · cases h46 : c 46
                                  · cases h4 : c 4
                                    · exact hit c 4 21 (by decide) (by decide) (by decide) false h4 h25 h46
                                    · cases h37 : c 37
                                      · exact hit c 1 18 (by decide) (by decide) (by decide) false h1 h19 h37
                                      · cases h20 : c 20
                                        · cases h39 : c 39
                                          · exact hit c 1 19 (by decide) (by decide) (by decide) false h1 h20 h39
                                          · cases h26 : c 26
                                            · cases h44 : c 44
                                              · exact hit c 8 18 (by decide) (by decide) (by decide) false h8 h26 h44
                                              · exact hit c 14 15 (by decide) (by decide) (by decide) true h14 h29 h44
                                            · exact hit c 4 11 (by decide) (by decide) (by decide) true h4 h15 h26
                                        · exact hit c 3 17 (by decide) (by decide) (by decide) true h3 h20 h37
                                  · exact hit c 12 17 (by decide) (by decide) (by decide) true h12 h29 h46
                            · exact hit c 3 11 (by decide) (by decide) (by decide) true h3 h14 h25
                        · exact hit c 3 10 (by decide) (by decide) (by decide) true h3 h13 h23
                      · exact hit c 5 6 (by decide) (by decide) (by decide) true h5 h11 h17
                  · exact hit c 3 6 (by decide) (by decide) (by decide) true h3 h9 h15
              · exact hit c 3 5 (by decide) (by decide) (by decide) true h3 h8 h13
          · cases h5 : c 5
            · cases h21 : c 21
              · cases h13 : c 13
                · exact hit c 5 8 (by decide) (by decide) (by decide) false h5 h13 h21
                · cases h23 : c 23
                  · cases h8 : c 8
                    · cases h14 : c 14
                      · exact hit c 5 9 (by decide) (by decide) (by decide) false h5 h14 h23
                      · cases h25 : c 25
                        · cases h12 : c 12
                          · exact hit c 5 7 (by decide) (by decide) (by decide) false h5 h12 h19
                          · cases h42 : c 42
                            · exact hit c 8 17 (by decide) (by decide) (by decide) false h8 h25 h42
                            · cases h27 : c 27
                              · cases h46 : c 46
                                · exact hit c 8 19 (by decide) (by decide) (by decide) false h8 h27 h46
                                · cases h29 : c 29
                                  · cases h9 : c 9
                                    · exact hit c 9 10 (by decide) (by decide) (by decide) false h9 h19 h29
                                    · cases h4 : c 4
                                      · cases h17 : c 17
                                        · cases h30 : c 30
                                          · exact hit c 4 13 (by decide) (by decide) (by decide) false h4 h17 h30
                                          · exact hit c 14 16 (by decide) (by decide) (by decide) true h14 h30 h46
                                        · exact hit c 1 8 (by decide) (by decide) (by decide) true h1 h9 h17
                                      · exact hit c 4 5 (by decide) (by decide) (by decide) true h4 h9 h14
                                  · exact hit c 12 17 (by decide) (by decide) (by decide) true h12 h29 h46
                              · exact hit c 12 15 (by decide) (by decide) (by decide) true h12 h27 h42
                        · exact hit c 3 11 (by decide) (by decide) (by decide) true h3 h14 h25
                    · exact hit c 3 5 (by decide) (by decide) (by decide) true h3 h8 h13
                  · exact hit c 3 10 (by decide) (by decide) (by decide) true h3 h13 h23
              · exact hit c 1 10 (by decide) (by decide) (by decide) true h1 h11 h21
            · exact hit c 1 2 (by decide) (by decide) (by decide) true h1 h3 h5
        · exact hit c 3 4 (by decide) (by decide) (by decide) true h3 h7 h11
      · exact hit c 3 8 (by decide) (by decide) (by decide) true h3 h11 h19

end Erdos645.Bounded

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseWindow
open HeatRing WordRecoveryBasis FormalConjectures.Green14W36 Frobenius.Transfer
section

/-- A gap that can be paid from x after reserving y also fits before the reservation. -/
def Nested (R : Type) [Tally R] [Scale R] : Prop :=
  ∀ x y q : R, (¬Scale.lt x y) → (¬Scale.lt (Scale.minus x y) q) → ¬Scale.lt x q

theorem nested_nat : Nested Nat := by
  intro x y q _ h
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_not_lt (show ¬x-y<q from h)) (Nat.sub_le x y))

theorem nested_word (W : Type) [Machine W] : Nested W := by
  intro x y q enough small
  have a : Machine.toNat y≤Machine.toNat x :=
    Nat.le_of_not_lt (fun h => enough ((Machine.lt_iff x y).mpr h))
  have b : Machine.toNat q≤Machine.toNat (Machine.sub x y) :=
    Nat.le_of_not_lt (fun h => small ((Machine.lt_iff _ _).mpr h))
  rw [(exact_remainder x y).mpr a] at b
  intro lt
  exact Nat.not_lt_of_ge (Nat.le_trans b (Nat.sub_le _ _)) ((Machine.lt_iff _ _).mp lt)

theorem reorder {R : Type} [Tally R] (a b c d : R) :
    Tally.add (Tally.add a b) (Tally.add c d) = Tally.add (Tally.add a d) (Tally.add c b) := by
  rw [Tally.assoc,Tally.assoc a d,Tally.comm b, Tally.assoc c d b,Tally.comm c,Tally.assoc d b c,
     Tally.comm b c]

variable {R : Type} [Tally R] [Scale R]

/-- At most one nonzero order is permitted. Both valves read the old stocks. -/
def give (a b q : R) : R :=
  if Scale.lt a b then Tally.zero else
  if Scale.lt (Scale.minus a b) q then Tally.zero else q

def level (a b q : R) : R :=
  Tally.add (Scale.minus a (give a b q)) (give b a q)

def exchange (z : R × R) (q : R) : R × R :=
  (level z.1 z.2 q, level z.2 z.1 q)

def path (z : R × R) (input : Nat → R) : Nat → R × R
  | 0 => z
  | t+1 => exchange (path z input t) (input t)

theorem covered (nested : Nested R) (a b q : R) : ¬Scale.lt a (give a b q) := by
  unfold give
  by_cases lt : Scale.lt a b
  · rw [iteTrue lt]
    exact Scale.floor _
  rw [iteFalse lt]
  by_cases small : Scale.lt (Scale.minus a b) q
  · rw [iteTrue small]
    exact Scale.floor _
  rw [iteFalse small]
  exact nested a b q lt small

theorem conserved_pulse (nested : Nested R) (z : R × R) (q : R) :
    Tally.add (exchange z q).1 (exchange z q).2=Tally.add z.1 z.2 := by
  change Tally.add (level z.1 z.2 q) (level z.2 z.1 q)=_
  unfold level
  rw [reorder,Scale.restore _ _ (covered nested _ _ _),Scale.restore _ _ (covered nested _ _ _)]

theorem conserved_path (nested : Nested R) (z : R × R) (input : Nat → R) (t : Nat) :
    Tally.add (path z input t).1 (path z input t).2=Tally.add z.1 z.2 := by
  induction t with
  | zero => rfl
  | succ t ih => exact (conserved_pulse nested _ _).trans ih

end
end PulseWindow

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseWindow
open HeatRing WordRecoveryBasis FormalConjectures.Green14W36 Frobenius.Transfer
section

def low (a b : Nat) := if a < b then a else b

def Inside (l h : Nat) (z : Nat × Nat) : Prop :=
  (l≤z.1 ∧ z.1≤h) ∧ (l≤z.2 ∧ z.2≤h)

theorem low_both (a b : Nat) : low a b≤a ∧ low a b≤b := by
  unfold low
  by_cases lt : a<b
  · rw [iteTrue lt]
    exact ⟨Nat.le_refl _,Nat.le_of_lt lt⟩
  rw [iteFalse lt]
  exact ⟨Nat.le_of_not_lt lt,Nat.le_refl _⟩

theorem paid_gap (s d q : Nat) : give s d q ≤ s-d := by
  change (if s<d then 0 else if s-d<q then 0 else q) ≤ s-d
  by_cases lt : s<d
  · rw [iteTrue lt]
    exact Nat.zero_le _
  rw [iteFalse lt]
  by_cases small : s-d<q
  · rw [iteTrue small]
    exact Nat.zero_le _
  rw [iteFalse small]
  exact Nat.le_of_not_lt small

theorem wrong_side {s d : Nat} (h : s≤d) (q : Nat) : give s d q=0 :=
  Nat.eq_zero_of_le_zero (Nat.le_trans (paid_gap _ _ q) (Nat.le_of_eq (sub_empty h)))

theorem only_one (a b q : Nat) : give a b q=0 ∨ give b a q=0 := by
  cases Nat.le_total a b with
  | inl h => exact Or.inl (wrong_side h q)
  | inr h => exact Or.inr (wrong_side h q)

/-- The upper envelope and conservation at an arbitrary proposed directed move.
    No feasibility condition has been supplied here. -/
theorem envelope_iff (s d p : Nat) : Law s d s p ↔ p≤s-d :=
  (law_iff s d s p).trans ⟨fun h => h.2,fun h => ⟨Nat.le_trans h (Nat.sub_le _ _),h⟩⟩

theorem obeys (s d q : Nat) : Law s d s (give s d q) :=
  (envelope_iff _ _ _).mpr (paid_gap s d q)

theorem level_inside {a b l h : Nat} (la : l≤a) (lb : l≤b)
    (ah : a≤h) (bh : b≤h) (q : Nat) :
    l≤level a b q ∧ level a b q≤h := by
  change l≤a-give a b q+give b a q ∧ a-give a b q+give b a q≤h
  constructor
  · apply Nat.le_trans _ (Nat.le_add_right _ _)
    cases Nat.le_total a b with
    | inl ab =>
      rw [wrong_side ab]
      exact la
    | inr ba =>
      apply leSub
      rw [Nat.add_comm l]
      exact Nat.le_trans (Nat.add_le_add (paid_gap _ _ _) lb) (Nat.le_of_eq (putBack ba))
  · exact Nat.le_trans (Nat.add_le_add_right (Nat.sub_le _ _) _)
      (Nat.le_trans (obeys b a q).2 (high_below ah bh))

theorem pulse_inside {l h : Nat} {z : Nat × Nat} (inside : Inside l h z) (q : Nat) :
    Inside l h (exchange z q) :=
  ⟨level_inside inside.1.1 inside.2.1 inside.1.2 inside.2.2 q,
   level_inside inside.2.1 inside.1.1 inside.2.2 inside.1.2 q⟩

theorem follows {l h : Nat} {z : Nat × Nat} (inside : Inside l h z) (input : Nat → Nat)
    (t : Nat) : Inside l h (path z input t) := by
  induction t with
  | zero => exact inside
  | succ t ih => exact pulse_inside ih _

theorem physical_path (a b : Nat) (input : Nat → Nat) (t : Nat) :
    (path (a,b) input t).1 + (path (a,b) input t).2 = a+b ∧
    Inside (low a b) (high a b) (path (a,b) input t) :=
  ⟨conserved_path nested_nat _ _ _,
   follows ⟨⟨(low_both a b).1,(high_both a b).1⟩,⟨(low_both a b).2,(high_both a b).2⟩⟩ _ _⟩

end
end PulseWindow

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseWindow
open HeatRing WordRecoveryBasis FormalConjectures.Green14W36 Frobenius.Transfer
section

variable {W : Type} [Machine W]

theorem envelope_implementation (s d p : W) :
    Machine.toNat p≤Machine.toNat s-Machine.toNat d ↔
      Exact s d p ∧ Machine.toNat (move s d p).2≤high (Machine.toNat d) (Machine.toNat s) :=
  (envelope_iff _ _ _).symm.trans (law_execution s d p (Machine.toNat s) (Machine.toNat_lt s))

theorem ceiling_iff (s d p : W) (full : Machine.toNat s=limit W) :
    Machine.toNat p≤Machine.toNat s-Machine.toNat d ↔ Exact s d p := by
  refine Iff.trans (envelope_iff _ _ _).symm ?_
  have eqn := law_at_limit s d p
  conv at eqn => lhs; arg 3; rw [←full]
  exact eqn

theorem read_give (a b q : W) :
    Machine.toNat (give a b q)=give (Machine.toNat a) (Machine.toNat b) (Machine.toNat q) := by
  change Machine.toNat (if Machine.lt a b then Machine.zero else
    if Machine.lt (Machine.sub a b) q then Machine.zero else q) =
      if Machine.toNat a<Machine.toNat b then 0 else
        if Machine.toNat a-Machine.toNat b<Machine.toNat q then 0 else Machine.toNat q
  apply selected _ _ _ _ rfl rfl (fun _ => Machine.toNat_zero)
  intro h
  exact selected _ _ _ _ ((exact_remainder a b).mpr (Nat.le_of_not_lt h)) rfl
    (fun _ => Machine.toNat_zero) (fun _ => rfl)

theorem read_law (a b q : W) :
    Law (Machine.toNat a) (Machine.toNat b) (Machine.toNat a) (Machine.toNat (give a b q)) := by
  rw [read_give]
  exact obeys _ _ _

/-- Two directed transfer bounds certify the outgoing subtraction and the final
    addition at one port. The other port uses the same law with the inputs interchanged. -/
theorem sum_after_both (a b p r : W)
    (outgoing : Law (Machine.toNat a) (Machine.toNat b) (Machine.toNat a) (Machine.toNat p))
    (incoming : Law (Machine.toNat b) (Machine.toNat a) (Machine.toNat b) (Machine.toNat r)) :
    Machine.toNat (Machine.sub a p)=Machine.toNat a-Machine.toNat p ∧
    Machine.toNat (Machine.add (Machine.sub a p) r)=
      Machine.toNat a-Machine.toNat p+Machine.toNat r := by
  have x := ((law_execution a b p _ (Machine.toNat_lt a)).mp outgoing).1
  have y := ((law_execution b a r _ (Machine.toNat_lt b)).mp incoming).1
  have hx := (exact_remainder a p).mpr (((exact_iff_bounds a b p).mp x).1)
  have hy := ((exact_iff_bounds b a r).mp y).2
  have bound : Machine.toNat (Machine.sub a p)+Machine.toNat r < Machine.size W := by
    rw [hx]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.sub_le _ _) _) hy
  exact ⟨hx,((exact_inflow _ _).mpr bound).trans (congrArg (fun t => t+Machine.toNat r) hx)⟩

theorem read_level (a b q : W) :
    Machine.toNat (level a b q)=level (Machine.toNat a) (Machine.toNat b) (Machine.toNat q) := by
  have e := (sum_after_both a b _ _ (read_law a b q) (read_law b a q)).2
  rw [read_give,read_give] at e
  exact e

theorem read_exchange (z : W × W) (q : W) :
    readPair (exchange z q)=exchange (readPair z) (Machine.toNat q) :=
  Prod.ext (read_level z.1 z.2 q) (read_level z.2 z.1 q)

theorem read_path (z : W × W) (u : Nat → W) (t : Nat) :
    readPair (path z u t)=path (readPair z) (readCommands u) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [path,path,read_exchange,ih]
    rfl

theorem machine_physics (a b : W) (u : Nat → W) (t : Nat) :
    let z := readPair (path (a,b) u t)
    z.1+z.2 = Machine.toNat a+Machine.toNat b ∧
      Inside (low (Machine.toNat a) (Machine.toNat b)) (high (Machine.toNat a) (Machine.toNat b)) z := by
  rw [read_path]
  exact physical_path _ _ _ _

end
end PulseWindow

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseWindow
open HeatRing WordRecoveryBasis FormalConjectures.Green14W36 Frobenius.Transfer
section

def give64 (a b q : UInt64) : UInt64 :=
  if a < b then 0 else if a - b < q then 0 else q

def level64 (a b q : UInt64) : UInt64 :=
  a - give64 a b q + give64 b a q

def bit64 (a b : UInt64) : UInt64 :=
  if a < b then 1 else 0

def aim64 (a b flag : UInt64) : UInt64 :=
  if a < b then
    if flag < 1 then b - a else 0
  else
    if flag < 1 then 0 else a - b

def emit64 (a b q : UInt64) : UInt64 :=
  bit64 (level64 a b q) (level64 b a q)

def measure {R : Type} [Tally R] [Scale R] (z : R × R) : Bool :=
  if Scale.lt z.1 z.2 then true else false

def plan {R : Type} [Tally R] [Scale R] (a b flag : R) : R :=
  if Scale.lt a b then
    if Scale.lt flag Scale.unit then Scale.minus b a else Tally.zero
  else
    if Scale.lt flag Scale.unit then Tally.zero else Scale.minus a b

def tag (b : Bool) : UInt64 := if b = true then 1 else 0

def board (z : UInt64 × UInt64) (u : Nat → UInt64) : Nat → UInt64 × UInt64
  | 0 => z
  | t+1 =>
    let w := board z u t
    (level64 w.1 w.2 (u t), level64 w.2 w.1 (u t))

theorem ports_equal (a b q : UInt64) :
    give64 a b q=give a b q ∧ level64 a b q=level a b q ∧ aim64 a b q=plan a b q :=
  ⟨rfl,rfl,rfl⟩

theorem board_path (z : UInt64 × UInt64) (u : Nat → UInt64) (t : Nat) :
    board z u t=path z u t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [board,path,ih]; rfl

theorem board_truth (z : UInt64 × UInt64) (u : Nat → UInt64) (t : Nat) :
    readPair (board z u t)=path (readPair z) (readCommands u) t := by
  rw [board_path,read_path]

theorem read_plan {W : Type} [Machine W] (a b flag : W) :
    Machine.toNat (plan a b flag)=plan (Machine.toNat a) (Machine.toNat b)
      (Machine.toNat flag) := by
  change Machine.toNat (if Machine.lt a b then
      if Machine.lt flag Machine.one then Machine.sub b a else Machine.zero
    else if Machine.lt flag Machine.one then Machine.zero else Machine.sub a b)=
    if Machine.toNat a < Machine.toNat b then
      if Machine.toNat flag<1 then Machine.toNat b-Machine.toNat a else 0
    else if Machine.toNat flag<1 then 0 else Machine.toNat a-Machine.toNat b
  apply selected _ _ _ _ rfl rfl
  · intro h
    exact selected _ _ _ _ rfl Machine.toNat_one
      (fun _ => (exact_remainder _ _).mpr (Nat.le_of_lt h)) (fun _ => Machine.toNat_zero)
  · intro h
    exact selected _ _ _ _ rfl Machine.toNat_one (fun _ => Machine.toNat_zero)
      (fun _ => (exact_remainder _ _).mpr (Nat.le_of_not_lt h))

theorem read_measure {W : Type} [Machine W] (z : W × W) :
    measure z=measure (readPair z) := by
  change (if Machine.lt z.1 z.2 then true else false) =
    (if Machine.toNat z.1 < Machine.toNat z.2 then true else false)
  by_cases lt : Machine.lt z.1 z.2
  · rw [iteTrue lt,iteTrue ((Machine.lt_iff _ _).mp lt)]
  · have n : ¬ Machine.toNat z.1 < Machine.toNat z.2 :=
      fun h => lt ((Machine.lt_iff _ _).mpr h)
    rw [iteFalse lt,iteFalse n]

theorem bit_exact (a b : UInt64) : bit64 a b=tag (measure (a,b)) := by
  change (if a<b then 1 else 0 : UInt64)=tag (if a<b then true else false)
  by_cases lt : a<b
  · rw [iteTrue lt,iteTrue lt];rfl
  · rw [iteFalse lt,iteFalse lt];rfl

theorem emit_exact (z : UInt64 × UInt64) (u : Nat → UInt64) (t : Nat) :
    let w := board z u t
    emit64 w.1 w.2 (u t)=tag (measure (path (readPair z) (readCommands u) (t+1))) := by
  rw [←board_truth,←read_measure]
  exact bit_exact _ _

end
end PulseWindow

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseWindow
open HeatRing WordRecoveryBasis FormalConjectures.Green14W36 Frobenius.Transfer
section

theorem paid_in_full {a b : Nat} (h : b ≤ a) : give a b (a-b)=a-b := by
  change (if a<b then 0 else if a-b<a-b then 0 else a-b)=a-b
  rw [iteFalse (Nat.not_lt_of_ge h),iteFalse (Nat.lt_irrefl _)]

theorem exchange_zero (z : Nat × Nat) : exchange z 0=z := by
  have none (a b : Nat) : give a b 0=0 := by
    change (if a<b then 0 else if a-b<0 then 0 else 0)=0
    rw [iteFalse (Nat.not_lt_zero _)]
    by_cases h : a<b
    · exact iteTrue h _ _
    · exact iteFalse h _ _
  change (level z.1 z.2 0,level z.2 z.1 0)=z
  unfold level
  rw [none,none]
  rfl

theorem exchange_gap {a b : Nat} (h : b ≤ a) : exchange (a,b) (a-b)=(b,a) := by
  have side : a-(a-b)=b := by
    have e := putBack h
    rw [Nat.add_comm] at e
    exact (congrArg (fun t => t-(a-b)) e.symm).trans (subTail b (a-b))
  change (level a b (a-b), level b a (a-b))=(b,a)
  unfold level
  rw [paid_in_full h,wrong_side h]
  change (a-(a-b), b+(a-b))=(b,a)
  rw [side,Nat.add_comm b,putBack h]

theorem exchange_symm {R : Type} [Tally R] [Scale R] (z : R × R) (q : R) :
    exchange z.swap q=(exchange z q).swap := rfl

theorem exchange_gap_rev {a b : Nat} (h : a ≤ b) : exchange (a,b) (b-a)=(b,a) :=
  congrArg Prod.swap (exchange_gap h)

def orient {R : Type} [Tally R] [Scale R] (z : R × R) (p : Bool) : R × R :=
  if measure z=p then z else z.swap

theorem planned_step (z : Nat × Nat) (p : Bool) :
    exchange z (plan z.1 z.2 (Machine.toNat (tag p)))=orient z p := by
  cases z with
  | mk a b =>
    change exchange (a,b)
      (if a<b then if Machine.toNat (tag p)<1 then b-a else 0
       else if Machine.toNat (tag p)<1 then 0 else a-b) =
        if (if a<b then true else false)=p then (a,b) else (b,a)
    by_cases lt : a<b
    · rw [iteTrue lt,iteTrue lt]
      cases p with
      | false => exact exchange_gap_rev (Nat.le_of_lt lt)
      | true => exact exchange_zero (a,b)
    · rw [iteFalse lt,iteFalse lt]
      cases p with
      | false => exact exchange_zero (a,b)
      | true => exact exchange_gap (Nat.le_of_not_lt lt)

theorem read_unique {W : Type} [Machine W] {x y : W × W}
    (h : readPair x=readPair y) : x=y :=
  Prod.ext (Machine.toNat_inj _ _ (congrArg Prod.fst h))
    (Machine.toNat_inj _ _ (congrArg Prod.snd h))

theorem aim_exact (z : UInt64 × UInt64) (p : Bool) :
    exchange z (aim64 z.1 z.2 (tag p))=orient z p := by
  apply read_unique
  change readPair (exchange z (plan z.1 z.2 (tag p)))=_
  rw [read_exchange,read_plan]
  have e := planned_step (readPair z) p
  refine e.trans ?_
  unfold orient
  rw [read_measure z]
  by_cases same : measure (readPair z)=p
  · rw [iteTrue same,iteTrue same]
  · rw [iteFalse same,iteFalse same]
    rfl

end
end PulseWindow

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseWindow
open HeatRing WordRecoveryBasis FormalConjectures.Green14W36 Frobenius.Transfer
section

variable {W : Type} [Machine W]

theorem reverse_bit (z : W × W) (h : z.1 ≠ z.2) : measure z.swap=(!measure z) := by
  let a := Machine.toNat z.1
  let b := Machine.toNat z.2
  have ne : a≠b := fun eq => h (Machine.toNat_inj _ _ eq)
  rw [read_measure,read_measure z]
  change (if b<a then true else false)=(!(if a<b then true else false))
  by_cases lt : b<a
  · rw [iteTrue lt,iteFalse (Nat.not_lt_of_ge (Nat.le_of_lt lt))]
    rfl
  · have st : a<b := Nat.lt_of_le_of_ne (Nat.le_of_not_lt lt) ne
    rw [iteFalse lt,iteTrue st]
    rfl

theorem oriented (z : W × W) (h : z.1 ≠ z.2) (p : Bool) :
    (orient z p).1≠(orient z p).2 ∧ measure (orient z p)=p := by
  unfold orient
  by_cases same : measure z=p
  · rw [iteTrue same]
    exact ⟨h,same⟩
  rw [iteFalse same,reverse_bit z h]
  refine ⟨fun eq => h eq.symm,?_⟩
  revert same
  cases measure z <;> cases p <;> decide

theorem orient_pair (z : W × W) (p : Bool) : orient z p=z ∨ orient z p=z.swap := by
  unfold orient
  by_cases h : measure z=p
  · exact Or.inl (iteTrue h _ _)
  · exact Or.inr (iteFalse h _ _)

def driven (z : UInt64 × UInt64) (goal : Nat → Bool) : Nat → UInt64 × UInt64
  | 0 => z
  | t+1 => orient (driven z goal t) (goal (t+1))

def instructions (z : UInt64 × UInt64) (goal : Nat → Bool) (t : Nat) : UInt64 :=
  let w := driven z goal t
  aim64 w.1 w.2 (tag (goal (t+1)))

theorem follow (z : UInt64 × UInt64) (goal : Nat → Bool) (t : Nat) :
    board z (instructions z goal) t=driven z goal t := by
  rw [board_path]
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [path,ih,driven]
    exact aim_exact _ _

theorem preserves_two (z : UInt64 × UInt64) (goal : Nat → Bool) (t : Nat) :
    driven z goal t=z ∨ driven z goal t=z.swap := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [driven]
    cases orient_pair (driven z goal t) (goal (t+1)) with
    | inl e => rw [e];exact ih
    | inr e =>
      rw [e]
      cases ih with
      | inl k => exact Or.inr (congrArg Prod.swap k)
      | inr k => exact Or.inl (congrArg Prod.swap k)

theorem steer (z : UInt64 × UInt64) (ne : z.1≠z.2) (goal : Nat → Bool) (t : Nat) :
    measure (board z (instructions z goal) (t+1))=goal (t+1) := by
  rw [follow,driven]
  apply (oriented _ _ _).2
  cases preserves_two z goal t with
  | inl e => rw [e];exact ne
  | inr e => rw [e];exact fun eq => ne eq.symm

def sample (z : UInt64 × UInt64) (u : Nat → UInt64) (s i : Nat) : Bool :=
  measure (board z u (s+i))

theorem sample_emit (z : UInt64 × UInt64) (u : Nat → UInt64) (s i : Nat) :
    let w := board z u (s+i)
    emit64 w.1 w.2 (u (s+i))=tag (sample z u s (i+1)) :=
  bit_exact _ _

theorem realize (z : UInt64 × UInt64) (ne : z.1≠z.2) (s : Nat) (c : Nat → Bool) :
    ∃ u : Nat → UInt64, ∀ i : Nat, 1 ≤ i → sample z u s i = c i := by
  let goal := fun n => c (n-s)
  refine ⟨instructions z goal,?_⟩
  intro i hi
  cases i with
  | zero => exact (Nat.not_succ_le_zero _ hi).elim
  | succ i =>
    have e : sample z (instructions z goal) s (i+1)=c (s+(i+1)-s) :=
      steer z ne goal (s+i)
    refine e.trans (congrArg c ?_)
    rw [Nat.add_comm s,subTail]

end
end PulseWindow

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseWindow
open HeatRing WordRecoveryBasis FormalConjectures.Green14W36 Frobenius.Transfer
section

/-- False denotes the first tank not being lower, true denotes it being lower. -/
def Pattern (r n : Nat) (c : Nat → Bool) : Prop :=
  (∃ a d : Nat, 1 ≤ a ∧ 1 ≤ d ∧ a+2*d ≤ n ∧ IsMonoAP 3 a d false c) ∨
  (∃ a d : Nat, 1 ≤ a ∧ 1 ≤ d ∧ a+(r-1)*d ≤ n ∧ IsMonoAP r a d true c)

theorem progression_copy {f g : Nat → Bool}
    (e : ∀ i, 1≤i → f i=g i) (k a d : Nat) (b : Bool) (start : 1≤a)
    (h : IsMonoAP k a d b f) : IsMonoAP k a d b g := by
  induction k generalizing a with
  | zero => exact True.intro
  | succ k ih =>
    rw [IsMonoAP] at h ⊢
    exact ⟨(e _ start).symm.trans h.1, ih _ (Nat.le_trans start (Nat.le_add_right a d)) h.2⟩

theorem pattern_copy {f g : Nat → Bool} {r n m : Nat}
    (e : ∀ i, 1≤i → f i=g i) (bound : n≤m)
    (h : Pattern r n f) : Pattern r m g := by
  rcases h with ⟨a,d,ha,hd,fit,seen⟩ | ⟨a,d,ha,hd,fit,seen⟩
  · exact Or.inl ⟨a,d,ha,hd,Nat.le_trans fit bound, progression_copy e _ _ _ _ ha seen⟩
  · exact Or.inr ⟨a,d,ha,hd,Nat.le_trans fit bound, progression_copy e _ _ _ _ ha seen⟩

theorem patterns_iff (z : UInt64 × UInt64) (ne : z.1 ≠ z.2) (s r n : Nat) :
    (∀ u, Pattern r n (sample z u s)) ↔ VdWGuarantee3 r n := by
  refine ⟨?_,fun h u => h _⟩
  intro full c
  obtain ⟨u,e⟩ := realize z ne s c
  exact pattern_copy e (Nat.le_refl _) (full u)

theorem first_32 (z : UInt64 × UInt64) (u : Nat → UInt64) (s : Nat) :
    Pattern 6 32 (sample z u s) :=
  exact_W_3_6.2.2 _

theorem mask_miss {k C n a d : Nat} {b : Bool} (kpos : 1≤k) (start : 1≤a)
    (step : 1≤d) (fit : a+k*d≤n) (scan : noAPScan (bitVal b) k n C=true) :
    ¬ IsMonoAP (k+1) a d b (maskColor C) := by
  intro seen
  have shift : (a-1)+1=a := putBack start
  have lt : (a-1)+k*d < n := by
    apply Nat.lt_of_succ_le
    rw [Nat.succ_eq_add_one,Nat.add_right_comm,shift]
    exact fit
  have yes := allBit_of_monoAP C b d (k+1) (a-1) (by rw [shift];exact seen)
  have no := noAPScan_sound kpos n C (a-1) d step lt scan
  rw [no] at yes
  exact Bool.noConfusion yes

theorem mask_31 : ¬Pattern 6 31 (maskColor 981323679) := by
  rintro (⟨a,d,ha,hd,fit,seen⟩ | ⟨a,d,ha,hd,fit,seen⟩)
  · exact mask_miss (by decide : 1≤2) ha hd fit (by decide) seen
  · exact mask_miss (by decide : 1≤5) ha hd fit (by decide) seen

theorem delay_31 (z : UInt64 × UInt64) (ne : z.1 ≠ z.2) (s : Nat) :
    ∃ u, (∀ i, 1≤i → sample z u s i = maskColor 981323679 i) ∧
      ¬Pattern 6 31 (sample z u s) := by
  obtain ⟨u,e⟩ := realize z ne s (maskColor 981323679)
  exact ⟨u,e,fun h => mask_31 (pattern_copy e (Nat.le_refl _) h)⟩

theorem sharp_32 (z : UInt64 × UInt64) (ne : z.1 ≠ z.2) (s n : Nat) :
    (∀ u, Pattern 6 n (sample z u s)) ↔ 32≤n := by
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro low
    apply exact_W_3_6.2.1
    have allc := (patterns_iff z ne s _ _).mp h
    intro c
    exact pattern_copy (fun _ _ => rfl) (Nat.le_of_lt_succ low) (allc c)
  · intro enough u
    exact pattern_copy (fun _ _ => rfl) enough (first_32 z u s)

end
end PulseWindow

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseWindow
open HeatRing WordRecoveryBasis FormalConjectures.Green14W36 Frobenius.Transfer
section

def Sparse (n : Nat) (c : Nat → Bool) : Prop :=
  ∃ x d : Nat, 0<x ∧ x<d ∧ x+2*d≤n ∧
    ∃ b, c x=b ∧ c (x+d)=b ∧ c (x+2*d)=b

theorem sparse_unbounded (c : Nat → Bool) :
    ∃ x d, 0<x ∧ x<d ∧ (∃ b, c x=b ∧ c (x+d)=b ∧ c (x+2*d)=b) := by
  obtain ⟨x,d,hx,hd,_,e⟩ := Erdos645.Bounded.until_46 c
  exact ⟨x,d,hx,hd,e⟩

theorem first_46 (z : UInt64 × UInt64) (u : Nat → UInt64) (s : Nat) :
    Sparse 46 (sample z u s) :=
  Erdos645.Bounded.until_46 _

theorem sparse_copy {f g : Nat → Bool} {n m : Nat}
    (e : ∀ i, 1≤i → f i=g i) (bound : n≤m)
    (h : Sparse n f) : Sparse m g := by
  obtain ⟨x,d,hx,hd,fit,b,p,q,r⟩ := h
  exact ⟨x,d,hx,hd,Nat.le_trans fit bound,b,(e _ hx).symm.trans p,
    (e _ (Nat.le_trans hx (Nat.le_add_right _ _))).symm.trans q,
    (e _ (Nat.le_trans hx (Nat.le_add_right _ _))).symm.trans r⟩

/-- Four runs, on [1,4], [5,16], [17,29], and [30,45]. -/
def cut (i : Nat) : Bool :=
  if i<5 then false else if i<17 then true else if i<30 then false else true

theorem cut_low {i : Nat} (h : cut i = false) :
    i≤4 ∨ 17≤i ∧ i≤29 := by
  unfold cut at h
  by_cases a : i<5
  · exact Or.inl (Nat.le_of_lt_succ a)
  rw [iteFalse a] at h
  by_cases b : i<17
  · rw [iteTrue b] at h;exact Bool.noConfusion h
  rw [iteFalse b] at h
  by_cases c : i<30
  · exact Or.inr ⟨Nat.le_of_not_lt b,Nat.le_of_lt_succ c⟩
  rw [iteFalse c] at h;exact Bool.noConfusion h

theorem cut_high {i : Nat} (h : cut i = true) :
    (5≤i ∧ i≤16) ∨ 30≤i := by
  unfold cut at h
  by_cases a : i<5
  · rw [iteTrue a] at h;exact Bool.noConfusion h
  rw [iteFalse a] at h
  by_cases b : i<17
  · exact Or.inl ⟨Nat.le_of_not_lt a,Nat.le_of_lt_succ b⟩
  rw [iteFalse b] at h
  by_cases c : i<30
  · rw [iteTrue c] at h;exact Bool.noConfusion h
  exact Or.inr (Nat.le_of_not_lt c)

theorem cut_45 : ¬Sparse 45 cut := by
  rintro ⟨x,d,hx,hd,fit,b,first,mid,last⟩
  have lower (k : Nat) (e : k≤x) : k+2*(k+1)≤x+2*d :=
    Nat.add_le_add e (Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.succ_le_succ e) hd))
  have small : x≤14 := by
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_not_ge
    intro too
    exact (by decide : ¬15+2*(15+1)≤45) (Nat.le_trans (lower 15 too) fit)
  have eqn : (x+d)+(x+d)=x+(x+2*d) := by
    rw [Nat.add_assoc,Nat.add_comm d (x+d),Nat.add_assoc,Nat.two_mul]
  have clash {l u : Nat} (bad : ¬l≤u) (left : l≤(x+d)+(x+d)) (right : x+(x+2*d)≤u) :
      False := by
    rw [eqn] at left
    exact bad (Nat.le_trans left right)
  have clash' {l u : Nat} (bad : ¬l≤u) (left : l≤x+(x+2*d)) (right : (x+d)+(x+d)≤u) :
      False := by
    rw [eqn] at right
    exact bad (Nat.le_trans left right)
  cases b with
  | false =>
    have early : x≤4 := (cut_low first).elim id (fun e =>
      False.elim ((by decide : ¬ 17≤14) (Nat.le_trans e.1 small)))
    have inside : 17≤x+2*d ∧ x+2*d≤29 := (cut_low last).elim
      (fun e => False.elim ((by decide : ¬ 5≤4) (Nat.le_trans (lower 1 hx) e))) id
    cases cut_low mid with
    | inl e => exact clash' (by decide : ¬1+17≤4+4) (Nat.add_le_add hx inside.1) (Nat.add_le_add e e)
    | inr e =>
      exact clash (by decide : ¬17+17≤4+29) (Nat.add_le_add e.1 e.1) (Nat.add_le_add early inside.2)
  | true =>
    have late : 5≤x := (cut_high first).elim And.left (Nat.le_trans (by decide : 5≤30))
    have endrun : 30≤x+2*d := (cut_high last).elim
      (fun e => False.elim ((by decide : ¬17≤16) (Nat.le_trans (lower 5 late) e.2))) id
    cases cut_high mid with
    | inl e => exact clash' (by decide : ¬5+30≤16+16) (Nat.add_le_add late endrun) (Nat.add_le_add e.2 e.2)
    | inr e => exact clash (by decide : ¬30+30≤14+45) (Nat.add_le_add e e) (Nat.add_le_add small fit)

theorem delay_45 (z : UInt64 × UInt64) (ne : z.1 ≠ z.2) (s : Nat) :
    ∃ u, (∀ i, 1≤i → sample z u s i = cut i) ∧ ¬Sparse 45 (sample z u s) := by
  obtain ⟨u,e⟩ := realize z ne s cut
  exact ⟨u,e,fun h => cut_45 (sparse_copy e (Nat.le_refl _) h)⟩

theorem sharp_46 (z : UInt64 × UInt64) (ne : z.1 ≠ z.2) (s n : Nat) :
    (∀ u, Sparse n (sample z u s)) ↔ 46≤n := by
  constructor
  · intro h
    obtain ⟨u,_,miss⟩ := delay_45 z ne s
    exact Nat.le_of_not_lt (fun early =>
      miss (sparse_copy (fun _ _ => rfl) (Nat.le_of_lt_succ early) (h u)))
  · intro enough u
    exact sparse_copy (fun _ _ => rfl) enough (first_46 z u s)

end
end PulseWindow

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseWindow
open HeatRing WordRecoveryBasis FormalConjectures.Green14W36 Frobenius.Transfer
section

theorem tied_step (a q : Nat) : exchange (a,a) q = (a,a) := by
  change (level a a q,level a a q)=(a,a)
  unfold level
  rw [wrong_side (Nat.le_refl a)]
  rfl

theorem frozen (a : UInt64) (u : Nat → UInt64) (t : Nat) :
    board (a,a) u t=(a,a) := by
  apply read_unique
  rw [board_truth]
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [path,ih]
    exact tied_step _ _

theorem frozen_bit (a : UInt64) (u : Nat → UInt64) (s i : Nat) :
    sample (a,a) u s i = false := by
  unfold sample
  rw [frozen,read_measure]
  exact iteFalse (Nat.lt_irrefl (Machine.toNat a)) true false

theorem minimum_pattern {n : Nat} {c : Nat → Bool} (h : Pattern 6 n c) : 3≤n := by
  rcases h with ⟨_,_,a,d,fit,_⟩ | ⟨_,_,a,d,fit,_⟩
  · exact Nat.le_trans (Nat.add_le_add a (Nat.mul_le_mul_left 2 d)) fit
  · exact Nat.le_trans (by decide : 3≤6)
      (Nat.le_trans (Nat.add_le_add a (Nat.mul_le_mul_left 5 d)) fit)

theorem minimum_sparse {n : Nat} {c : Nat → Bool} (h : Sparse n c) : 5≤n := by
  obtain ⟨_,_,a,d,fit,_⟩ := h
  exact Nat.le_trans (Nat.add_le_add a
    (Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.succ_le_succ a) d))) fit

theorem tied_clocks (a : UInt64) (u : Nat → UInt64) (s n : Nat) :
    (Pattern 6 n (sample (a,a) u s) ↔ 3≤n) ∧ (Sparse n (sample (a,a) u s) ↔ 5≤n) := by
  have b := frozen_bit a u s
  refine ⟨⟨minimum_pattern,?_⟩,⟨minimum_sparse,?_⟩⟩
  · intro hn
    exact Or.inl ⟨1,1,by decide,by decide,hn,b 1,b 2,b 3,True.intro⟩
  · intro hn
    exact ⟨1,2,by decide,by decide,hn,false,b 1,b 3,b 5⟩

def waiting (a b : UInt64) (tied free : Nat) : Nat :=
  if a=b then tied else free

theorem clocks (a b : UInt64) (s n : Nat) :
    ((∀ u, Pattern 6 n (sample (a,b) u s)) ↔ waiting a b 3 32≤n) ∧
    ((∀ u, Sparse n (sample (a,b) u s)) ↔ waiting a b 5 46≤n) := by
  unfold waiting
  by_cases same : a=b
  · rw [same,iteTrue (Eq.refl b),iteTrue (Eq.refl b)]
    exact ⟨⟨fun h => (tied_clocks b (fun _ => 0) s n).1.mp (h _),
      fun hn u => (tied_clocks b u s n).1.mpr hn⟩,
      ⟨fun h => (tied_clocks b (fun _ => 0) s n).2.mp (h _),
      fun hn u => (tied_clocks b u s n).2.mpr hn⟩⟩
  rw [iteFalse same,iteFalse same]
  exact ⟨sharp_32 (a,b) same s n,sharp_46 (a,b) same s n⟩

end
end PulseWindow

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseWindow
open HeatRing WordRecoveryBasis FormalConjectures.Green14W36 Frobenius.Transfer
section

variable (z : UInt64 × UInt64)

def Agrees (u v : Nat → UInt64) (s : Nat) : Prop :=
  ∀ i, i<s → u i=v i

def join (u : Nat → UInt64) (s : Nat) (v : Nat → UInt64) (i : Nat) : UInt64 :=
  if i<s then u i else v (i-s)

theorem joined (u : Nat → UInt64) (s : Nat) (v : Nat → UInt64) :
    Agrees u (join u s v) s ∧ ∀ i, join u s v (s+i)=v i := by
  constructor
  · intro i lt;exact (iteTrue lt _ _).symm
  · intro i
    unfold join
    rw [iteFalse (Nat.not_lt_of_ge (Nat.le_add_right s i)),Nat.add_comm s,subTail]

theorem same_prefix (u v : Nat → UInt64) (s : Nat) (h : Agrees u v s) :
    board z u s=board z v s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [board_path,board_path,path,path,←board_path,←board_path]
    rw [ih (fun i lt => h i (Nat.lt_trans lt (Nat.lt_succ_self _))), h s (Nat.lt_succ_self _)]

theorem restart (u v w : Nat → UInt64) (s : Nat) (prefixOK : Agrees u v s)
    (tailOK : ∀ i, v (s+i)=w i) (i : Nat) :
    board z v (s+i) = board (board z u s) w i := by
  induction i with
  | zero => exact (same_prefix z u v s prefixOK).symm
  | succ i ih =>
    rw [←Nat.add_assoc, board_path,board_path (board z u s),path,path,←board_path,←board_path]
    rw [ih,tailOK i]

theorem samples_reset (u v w : Nat → UInt64) (s : Nat) (prefixOK : Agrees u v s)
    (tailOK : ∀ i, v (s+i)=w i) (i : Nat) :
    sample z v s i = sample (board z u s) w 0 i := by
  unfold sample
  rw [Nat.zero_add,restart z u v w s prefixOK tailOK]

theorem extend_iff (u : Nat → UInt64) (s : Nat) (P : (Nat → Bool) → Prop)
    (transfer : ∀ {f g}, (∀ i, f i=g i) → P f → P g) :
    (∀ v, Agrees u v s → P (sample z v s)) ↔ ∀ w, P (sample (board z u s) w 0) := by
  constructor
  · intro full w
    have e := joined u s w
    exact transfer (samples_reset z u _ w s e.1 e.2) (full _ e.1)
  · intro full v eqn
    let w := fun i => v (s+i)
    exact transfer (fun i => (samples_reset z u v w s eqn (fun _ => rfl) i).symm) (full w)

/-- Once a prefix has already been measured, use the levels at the end of
    that prefix. No freedom to replace past commands is used. -/
theorem clocks_after (u : Nat → UInt64) (s n : Nat) :
    let w := board z u s
    ((∀ v, Agrees u v s → Pattern 6 n (sample z v s)) ↔ waiting w.1 w.2 3 32≤n) ∧
    ((∀ v, Agrees u v s → Sparse n (sample z v s)) ↔ waiting w.1 w.2 5 46≤n) := by
  let w := board z u s
  have c := clocks w.1 w.2 0 n
  exact ⟨(extend_iff z u s (Pattern 6 n)
    (fun e => pattern_copy (fun i _ => e i) (Nat.le_refl _))).trans c.1,
      (extend_iff z u s (Sparse n)
    (fun e => sparse_copy (fun i _ => e i) (Nat.le_refl _))).trans c.2⟩

end
end PulseWindow

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseWindow
open HeatRing WordRecoveryBasis FormalConjectures.Green14W36 Frobenius.Transfer
section

def liftPair (z : Nat × Nat) (k : Nat) : Nat × Nat := (z.1+k,z.2+k)

theorem shift_minus (a b k : Nat) : a+k-(b+k)=a-b := by
  induction k with
  | zero => rfl
  | succ k ih => exact (Nat.succ_sub_succ_eq_sub _ _).trans ih

theorem shift_give (a b k q : Nat) : give (a+k) (b+k) q=give a b q := by
  change (if a+k<b+k then 0 else if a+k-(b+k)<q then 0 else q)=
    (if a<b then 0 else if a-b<q then 0 else q)
  rw [shift_minus]
  by_cases lt : a<b
  · rw [iteTrue lt,iteTrue (Nat.add_lt_add_right lt k)]
  · rw [iteFalse lt,iteFalse (Nat.not_lt_of_ge (Nat.add_le_add_right (Nat.le_of_not_lt lt) k))]

theorem shift_level (a b k q : Nat) : level (a+k) (b+k) q=level a b q+k := by
  unfold level
  rw [shift_give,shift_give]
  let d := give a b q
  have hd : d≤a := Nat.le_trans (paid_gap _ _ _) (Nat.sub_le _ _)
  have e : a+k-d=a-d+k := by
    apply addRightCancel d
    rw [putBack (Nat.le_trans hd (Nat.le_add_right a k)),Nat.add_right_comm,putBack hd]
  change a+k-d+give b a q=a-d+give b a q+k
  rw [e,Nat.add_right_comm]

theorem shift_path (z : Nat × Nat) (k : Nat) (u : Nat → Nat) (t : Nat) :
    path (liftPair z k) u t=liftPair (path z u t) k := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [path,path,ih]
    exact Prod.ext (shift_level _ _ _ _) (shift_level _ _ _ _)

theorem shift_measure (z : Nat × Nat) (k : Nat) : measure (liftPair z k)=measure z := by
  change (if z.1+k<z.2+k then true else false)=(if z.1<z.2 then true else false)
  by_cases lt : z.1<z.2
  · rw [iteTrue lt,iteTrue (Nat.add_lt_add_right lt k)]
  · rw [iteFalse lt,iteFalse (Nat.not_lt_of_ge (Nat.add_le_add_right (Nat.le_of_not_lt lt) k))]

/-- Equality of signed differences without subtracting in a signed word. -/
def Aligned (z w : Nat × Nat) : Prop :=
  z.1+w.2=w.1+z.2

theorem align_traces {z w : Nat × Nat} (e : Aligned z w) (u : Nat → Nat) (t : Nat) :
    measure (path z u t)=measure (path w u t) := by
  have m : liftPair z w.2=liftPair w z.2 := Prod.ext e (Nat.add_comm _ _)
  rw [←shift_measure (path z u t) w.2,←shift_path,m,shift_path,shift_measure]

def SameRecord (z w : UInt64 × UInt64) : Prop :=
  ∀ (u : Nat → UInt64) (t : Nat), measure (board z u t)=measure (board w u t)

theorem record_of_align {z w : UInt64 × UInt64} (e : Aligned (readPair z) (readPair w)) :
    SameRecord z w := by
  intro u t
  rw [read_measure,read_measure (board w u t),board_truth,board_truth]
  exact align_traces e _ _

theorem known_sum {z w : Nat × Nat} (signed : Aligned z w)
    (total : z.1+z.2=w.1+w.2) : z=w := by
  unfold Aligned at signed
  have equ : z.1+z.1=w.1+w.1 := by
    apply addRightCancel (z.2+w.2)
    rw [←Nat.add_assoc,Nat.add_right_comm z.1 z.1 z.2,Nat.add_assoc (z.1+z.2),total,signed,
      ←Nat.add_assoc,Nat.add_right_comm w.1 w.2 w.1,Nat.add_assoc (w.1+w.1), Nat.add_comm w.2 z.2]
  have first : z.1=w.1 := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_lt (fun lt => Nat.ne_of_lt (Nat.add_lt_add lt lt) equ.symm)
    · exact Nat.le_of_not_lt (fun lt => Nat.ne_of_lt (Nat.add_lt_add lt lt) equ)
  rw [Nat.add_comm z.1,Nat.add_comm w.1,first] at total
  exact Prod.ext first (addRightCancel _ total)

end
end PulseWindow

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseWindow
open HeatRing WordRecoveryBasis FormalConjectures.Green14W36 Frobenius.Transfer
section

def spanN (z : Nat × Nat) : Nat := if z.1<z.2 then z.2-z.1 else z.1-z.2

def spanQ (z : UInt64 × UInt64) : UInt64 := if z.1<z.2 then z.2-z.1 else z.1-z.2

theorem read_span (z : UInt64 × UInt64) :
    Machine.toNat (spanQ z)=spanN (readPair z) := by
  change Machine.toNat (if Machine.lt z.1 z.2 then Machine.sub z.2 z.1 else Machine.sub z.1 z.2)=
    if Machine.toNat z.1<Machine.toNat z.2 then Machine.toNat z.2-Machine.toNat z.1 else
      Machine.toNat z.1-Machine.toNat z.2
  exact selected _ _ _ _ rfl rfl
    (fun h => (exact_remainder _ _).mpr (Nat.le_of_lt h))
    (fun h => (exact_remainder _ _).mpr (Nat.le_of_not_lt h))

theorem swap_span (z : UInt64 × UInt64) : exchange z (spanQ z)=z.swap := by
  apply read_unique
  rw [read_exchange,read_span]
  change exchange (readPair z) (spanN (readPair z))=(readPair z).swap
  unfold spanN
  by_cases lt : (readPair z).1 < (readPair z).2
  · rw [iteTrue lt];exact exchange_gap_rev (Nat.le_of_lt lt)
  rw [iteFalse lt];exact exchange_gap (Nat.le_of_not_lt lt)

theorem excessive {z : Nat × Nat} {q : Nat} (lt : spanN z < q) :
    exchange z q=z := by
  have none (a b : Nat) (too : a-b<q) : give a b q=0 := by
    change (if a<b then 0 else if a-b<q then 0 else q)=0
    rw [iteTrue too]
    by_cases h : a<b
    · exact iteTrue h _ _
    · exact iteFalse h _ _
  have unspent : give z.1 z.2 q=0 ∧ give z.2 z.1 q=0 := by
    unfold spanN at lt
    by_cases h : z.1<z.2
    · rw [iteTrue h] at lt
      exact ⟨wrong_side (Nat.le_of_lt h) _,none _ _ lt⟩
    rw [iteFalse h] at lt
    exact ⟨none _ _ lt,wrong_side (Nat.le_of_not_lt h) _⟩
  change (level z.1 z.2 q,level z.2 z.1 q)=z
  unfold level
  rw [unspent.1,unspent.2]
  rfl

theorem span_detect {z w : UInt64 × UInt64} (eqn : measure z=measure w)
    (test : measure (exchange z (spanQ z))=measure (exchange w (spanQ z))) :
    spanN (readPair z)≤spanN (readPair w) := by
  apply Nat.le_of_not_lt
  intro lt
  have distinct : z.1≠z.2 := by
    intro same
    have access : (readPair z).1=(readPair z).2 := congrArg Machine.toNat same
    unfold spanN at lt
    rw [access,iteFalse (Nat.lt_irrefl _),sub_empty (Nat.le_refl _)] at lt
    exact Nat.not_lt_zero _ lt
  have still : exchange w (spanQ z)=w := by
    apply read_unique
    rw [read_exchange,read_span]
    exact excessive lt
  rw [swap_span,still,reverse_bit z distinct,eqn] at test
  revert test
  cases measure w <;> decide

theorem align_from_span {z w : Nat × Nat} (eqn : measure z=measure w) (span : spanN z=spanN w) :
    Aligned z w := by
  unfold spanN at span
  unfold Aligned
  change (if z.1<z.2 then true else false)=(if w.1<w.2 then true else false) at eqn
  by_cases a : z.1<z.2
  · rw [iteTrue a] at eqn span
    by_cases b : w.1<w.2
    · rw [iteTrue b] at span
      have t := congrArg (fun d => d+z.1+w.1) span
      change z.2-z.1+z.1+w.1=w.2-w.1+z.1+w.1 at t
      rw [putBack (Nat.le_of_lt a),Nat.add_right_comm,putBack (Nat.le_of_lt b),
          Nat.add_comm z.2,Nat.add_comm w.2] at t
      exact t.symm
    rw [iteFalse b] at eqn
    exact Bool.noConfusion eqn
  rw [iteFalse a] at eqn span
  by_cases b : w.1<w.2
  · rw [iteTrue b] at eqn;exact Bool.noConfusion eqn
  rw [iteFalse b] at span
  have t := congrArg (fun d => d+z.2+w.2) span
  change z.1-z.2+z.2+w.2=w.1-w.2+z.2+w.2 at t
  rw [putBack (Nat.le_of_not_lt a),Nat.add_right_comm,putBack (Nat.le_of_not_lt b)] at t
  exact t

/-- The first comparison and one fresh trial per candidate gap decide whether
    two starting states have the same records for every string of commands. -/
def Trials (z w : UInt64 × UInt64) : Prop :=
  measure z=measure w ∧
  measure (exchange z (spanQ z))=measure (exchange w (spanQ z)) ∧
  measure (exchange z (spanQ w))=measure (exchange w (spanQ w))

theorem trials_align {z w : UInt64 × UInt64} (e : Trials z w) :
    Aligned (readPair z) (readPair w) := by
  apply align_from_span
  · rw [←read_measure,←read_measure]
    exact e.1
  · exact Nat.le_antisymm (span_detect e.1 e.2.1) (span_detect e.1.symm e.2.2.symm)

theorem trials_iff (z w : UInt64 × UInt64) : Trials z w ↔ SameRecord z w := by
  constructor
  · exact fun h => record_of_align (trials_align h)
  · intro full
    exact ⟨full (fun _ => 0) 0,full (fun _ => spanQ z) 1,full (fun _ => spanQ w) 1⟩

theorem observable_iff (z w : UInt64 × UInt64) :
    SameRecord z w ↔ Aligned (readPair z) (readPair w) :=
  ⟨fun h => trials_align ((trials_iff z w).mpr h),record_of_align⟩

theorem recover {z w : UInt64 × UInt64} (h : Trials z w)
    (total : Machine.toNat z.1+Machine.toNat z.2=Machine.toNat w.1+Machine.toNat w.2) : z=w :=
  read_unique (known_sum (trials_align h) total)

end
end PulseWindow

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseWindow
open HeatRing WordRecoveryBasis FormalConjectures.Green14W36 Frobenius.Transfer
section

theorem pulse_inverse {R : Type} [Tally R] [Scale R] (z : R × R) (q : R)
    (mode : exchange z q=z ∨ exchange z q=z.swap) :
    exchange (exchange z q) q=z := by
  cases mode with
  | inl e => rw [e,e]
  | inr e => rw [e,exchange_symm,e];rfl

theorem reversible_plan (z : UInt64 × UInt64) (p : Bool) :
    let q := aim64 z.1 z.2 (tag p)
    exchange (exchange z q) q=z ∧
    exchange (exchange (readPair z) (Machine.toNat q)) (Machine.toNat q)=readPair z := by
  let q := aim64 z.1 z.2 (tag p)
  have e : exchange (exchange z q) q=z := by
    apply pulse_inverse
    rw [show exchange z q=orient z p from aim_exact z p]
    exact orient_pair z p
  refine ⟨e,?_⟩
  have mapped := congrArg readPair e
  rw [read_exchange,read_exchange] at mapped
  exact mapped

theorem equalize :
    exchange ((2,8) : UInt64 × UInt64) 3=(5,5) ∧
    exchange ((8,2) : UInt64 × UInt64) 3=(5,5) ∧
    exchange ((2,8) : Nat × Nat) 3=(5,5) ∧
    exchange ((8,2) : Nat × Nat) 3=(5,5) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem hidden_pair :
    SameRecord (7,3) (8,4) ∧
    ((7,3) : UInt64 × UInt64) ≠ (8,4) := by
  exact ⟨record_of_align rfl,by decide⟩

theorem wrapped_meter :
    let h : UInt64 := 9223372036854775808
    SameRecord (0,0) (h,h) ∧ (0+0 : UInt64)=h+h ∧
      (0+0 : Nat)≠Machine.toNat h+Machine.toNat h := by
  exact ⟨record_of_align rfl,rfl,by decide⟩

theorem exact_can_overshoot :
    Exact (2 : UInt64) 1 2 ∧ ¬Law 2 1 2 2 ∧
    move (2 : UInt64) 1 2=(0,3) ∧ exchange ((2,1) : UInt64 × UInt64) 2=(2,1) := by
  exact ⟨(exact_iff_bounds _ _ _).mpr ⟨by decide,by decide⟩,
    fun h => (by decide : ¬2≤2-1) ((envelope_iff _ _ _).mp h),rfl,rfl⟩

theorem unsafe_at_max :
    let m : UInt64 := 18446744073709551615
    ¬Exact m m 1 ∧ (move m m 1).2=0 ∧ exchange (m,m) 1=(m,m) := by
  refine ⟨?_,rfl,rfl⟩
  intro h
  have bad := ((exact_iff_bounds _ _ _).mp h).2
  exact (by decide : ¬18446744073709551615+1<18446744073709551616) bad

end
end PulseWindow

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace PulseWindow
open HeatRing WordRecoveryBasis FormalConjectures.Green14W36 Frobenius.Transfer
section

/-- Each arithmetic port, including the value used to choose the next
    command, has natural-number semantics for every machine word. -/
theorem whole_readout (a b q : UInt64) :
    let A := Machine.toNat a
    let B := Machine.toNat b
    let Q := Machine.toNat q
    Machine.toNat (give64 a b q)=give A B Q ∧
    Machine.toNat (level64 a b q)=level A B Q ∧
    Machine.toNat (aim64 a b q)=plan A B Q ∧
    bit64 a b=tag (measure (A,B)) ∧
    emit64 a b q=tag (measure (exchange (A,B) Q)) := by
  refine ⟨read_give _ _ _,read_level _ _ _,read_plan _ _ _,?_,?_⟩
  · rw [bit_exact,read_measure]
    rfl
  · exact emit_exact (a,b) (fun _ => q) 0

/-- Inputs, clock, and state are shared between the transfer mechanism,
    its arithmetic justification, and both observable lengths. -/
theorem tracking (a b : UInt64) (u : Nat → UInt64) (t n : Nat) :
    let w := board (a,b) u t
    let A := Machine.toNat a
    let B := Machine.toNat b
    let x := Machine.toNat w.1
    let y := Machine.toNat w.2
    let p := give64 w.1 w.2 (u t)
    let r := give64 w.2 w.1 (u t)
    readPair w=path (A,B) (readCommands u) t ∧
    x+y=A+B ∧ Inside (low A B) (high A B) (readPair w) ∧
    Law x y x (Machine.toNat p) ∧ Law y x y (Machine.toNat r) ∧
    Exact w.1 w.2 p ∧ Exact w.2 w.1 r ∧
    emit64 w.1 w.2 (u t)=tag (sample (a,b) u t 1) ∧
    ((∀ v, Agrees u v t → Pattern 6 n (sample (a,b) v t)) ↔ waiting w.1 w.2 3 32≤n) ∧
    ((∀ v, Agrees u v t → Sparse n (sample (a,b) v t)) ↔ waiting w.1 w.2 5 46≤n) := by
  have law (s d : UInt64) := read_law s d (u t)
  have ex (s d : UInt64) := ((law_execution s d (give s d (u t)) _ (Machine.toNat_lt s)).mp
    (law s d)).1
  have phys := machine_physics a b u t
  rw [←board_path] at phys
  exact ⟨board_truth _ _ _,phys.1,phys.2,law _ _,law _ _,ex _ _,ex _ _,
    sample_emit (a,b) u t 0,clocks_after _ _ _ _⟩

theorem originals_and_scope :
    IsExactVdW3 6 32 ∧ (∀ c : Nat → Bool, Sparse 46 c) ∧ ¬Sparse 45 cut ∧
    (∀ a b : UInt64, ∀ s n : Nat,
      ((∀ u, Pattern 6 n (sample (a,b) u s)) ↔ waiting a b 3 32≤n) ∧
      ((∀ u, Sparse n (sample (a,b) u s)) ↔ waiting a b 5 46≤n)) ∧
    ∀ z w : UInt64 × UInt64,
      (Trials z w ↔ SameRecord z w) ∧
      (SameRecord z w ↔ Aligned (readPair z) (readPair w)) :=
  ⟨exact_W_3_6,Erdos645.Bounded.until_46,cut_45,clocks,fun z w =>
    ⟨trials_iff z w,observable_iff z w⟩⟩

end
end PulseWindow
