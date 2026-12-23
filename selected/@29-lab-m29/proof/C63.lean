/- Copyright (c) 2026 Natsuki Yamaguchi. Licensed under CC BY-NC 4.0 (https://creativecommons.org/licenses/by-nc/4.0/). No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. -/
set_option genInjectivity false
/-!
# Monitoring finite nested observations

An interior index must refer to the current recording. The last sample can
deviate upwards until the next sample arrives. A finite check and the
existence of an infinite continuation are separate observations. Interval
readings can express either a choice or a non-vacuous universal statement.
-/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0
set_option maxRecDepth 32000

namespace NaturalProof

private theorem subAdd {a b : Nat} (h : b≤a) : a-b+b=a := by
  obtain ⟨k,hk⟩ := Nat.le.dest h
  subst a
  induction b generalizing k with
  | zero => rw [Nat.zero_add]; rfl
  | succ b ih =>
    rw [Nat.succ_add,Nat.succ_sub_succ_eq_sub]
    exact congrArg Nat.succ (ih k (Nat.le_add_right _ _))

private theorem subZero {n m : Nat} (h : n≤m) : n-m=0 := by
  induction m generalizing n with
  | zero => exact Nat.eq_zero_of_le_zero h
  | succ m ih =>
    cases n with
    | zero => exact Nat.zero_sub _
    | succ n => rw [Nat.succ_sub_succ_eq_sub]; exact ih (Nat.le_of_succ_le_succ h)

private theorem subCases (a b : Nat) : (b≤a ∧ a-b+b=a) ∨ (a≤b ∧ a-b=0) := by
  cases Nat.le_total b a with
  | inl h => exact .inl ⟨h,subAdd h⟩
  | inr h => exact .inr ⟨h,subZero h⟩

end NaturalProof

namespace SignedProof

private noncomputable def pos : Int → Nat | .ofNat n => n | .negSucc _ => 0

private noncomputable def neg : Int → Nat | .ofNat _ => 0 | .negSucc n => n+1

private noncomputable def Balance (z : Int) (a b : Nat) : Prop := pos z+b=neg z+a

private theorem cg {a b c d : Nat} (h : a=b) (g : c=d) : a+c=b+d := congr (congrArg Nat.add h) g

private theorem cancelRight {a b : Nat} (t : Nat) (h : a+t=b+t) : a=b := by
  induction t with
  | zero => exact h
  | succ k ih => exact ih (Nat.succ.inj h)

private theorem cancelLe {a b : Nat} (t : Nat) (h : a+t≤b+t) : a≤b := by
  induction t with
  | zero => exact h
  | succ k ih => exact ih (Nat.le_of_succ_le_succ h)

private theorem balanceSelf (x : Int) : Balance x (pos x) (neg x) := Nat.add_comm _ _

private theorem subStep (a b : Nat) : Int.subNatNat (a+1) (b+1)=Int.subNatNat a b := by
  unfold Int.subNatNat
  rw [Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub]

private theorem difBalance (a b : Nat) : Balance (Int.subNatNat a b) a b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => exact Nat.zero_add _
  | succ a ih =>
    cases b with
    | zero =>
      have cl : Int.subNatNat (a+1) 0=Int.ofNat (a+1) := by unfold Int.subNatNat; rw [Nat.zero_sub]; rfl
      rw [cl]; exact (Nat.zero_add _).symm
    | succ b =>
      rw [subStep]; exact congrArg Nat.succ (ih b)

private theorem reposition {x : Int} {a b c d : Nat} (h : Balance x a b) (e : a+d=c+b) : Balance x c d := by
  apply cancelRight (b:=neg x+c) (a:=pos x+d) b
  calc
    _ = (pos x+b)+d := by simp only [-eq_self,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]; rfl
    _ = (neg x+a)+d := congrArg (fun t => t+d) h
    _ = (neg x+c)+b := (Nat.add_assoc _ _ _).trans ((congrArg (fun t => neg x+t) e).trans (Nat.add_assoc _ _ _).symm)

private theorem canonicalAdd (x y : Int) : Balance (x+y) (pos x+pos y) (neg x+neg y) := by
  cases x with
  | ofNat a => cases y with
    | ofNat b => change (a+b)+(0+0)=0+(a+b); exact (Nat.zero_add _).symm
    | negSucc b => change Balance (Int.subNatNat a (b+1)) (a+0) (0+(b+1)); rw [Nat.zero_add]; exact difBalance _ _
  | negSucc a => cases y with
    | ofNat b => change Balance (Int.subNatNat b (a+1)) (0+b) ((a+1)+0); rw [Nat.zero_add]; exact difBalance _ _
    | negSucc b =>
      change 0+((a+1)+(b+1))=((a+b)+2)+(0+0)
      rw [Nat.zero_add,Nat.succ_add]; rfl

private theorem addRep {x y : Int} {a b c d : Nat} (hx : Balance x a b) (hy : Balance y c d) : Balance (x+y) (a+c) (b+d) := by
  apply reposition (canonicalAdd x y)
  calc
    (pos x+pos y)+(b+d) = (pos x+b)+(pos y+d) := by simp only [-eq_self,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]; rfl
    _ = (neg x+a)+(neg y+c) := cg hx hy
    _ = (a+c)+(neg x+neg y) := by simp only [-eq_self,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]; rfl

private theorem negPos (x : Int) : pos (-x)=neg x ∧ neg (-x)=pos x := by
  cases x with
  | ofNat n => cases n <;> exact ⟨rfl,rfl⟩
  | negSucc n => exact ⟨rfl,rfl⟩

private theorem negRep {x : Int} {a b : Nat} (h : Balance x a b) : Balance (-x) b a := by
  unfold Balance; rw [(negPos x).1,(negPos x).2]; exact h.symm

private theorem nn (x : Int) : Int.NonNeg x ↔ neg x≤pos x := by
  cases x with
  | ofNat n => exact ⟨fun _ => Nat.zero_le _,fun _ => Int.NonNeg.mk _⟩
  | negSucc n => exact ⟨(fun h => nomatch h),fun h => False.elim (Nat.not_succ_le_zero n h)⟩

private theorem nnRep {x : Int} {a b : Nat} (h : Balance x a b) : Int.NonNeg x ↔ b≤a := by
  constructor
  · intro hp
    apply cancelLe (pos x)
    calc
      b+pos x = neg x+a := (Nat.add_comm _ _).trans h
      _ ≤ pos x+a := Nat.add_le_add_right ((nn x).mp hp) _
      _ = _ := Nat.add_comm _ _
  · intro le
    apply (nn x).mpr
    apply cancelLe b
    calc
      neg x+b ≤ neg x+a := Nat.add_le_add_left le _
      _ = pos x+b := h.symm

private theorem orderRep {x y : Int} {a b c d : Nat} (hx : Balance x a b) (hy : Balance y c d) : x≤y ↔ d+a≤c+b :=
  nnRep (addRep hy (negRep hx))

private theorem addLe {x y z t : Int} (h : x≤y) (g : z≤t) : x+z≤y+t := by
  apply (orderRep (addRep (balanceSelf x) (balanceSelf z)) (addRep (balanceSelf y) (balanceSelf t))).mpr
  calc
    _ = (neg y+pos x)+(neg t+pos z) := by simp only [-eq_self,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]; rfl
    _ ≤ (pos y+neg x)+(pos t+neg z) := Nat.add_le_add ((orderRep (balanceSelf x) (balanceSelf y)).mp h) ((orderRep (balanceSelf z) (balanceSelf t)).mp g)
    _ = _ := by simp only [-eq_self,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]; rfl

private theorem natural (a : Nat) : Balance (Int.ofNat a) a 0 := (Nat.zero_add _).symm

private theorem negative (a : Nat) : Balance (Int.negOfNat a) 0 a := by
  cases a with
  | zero => rfl
  | succ n => exact Nat.zero_add _

private theorem distN (a b c : Nat) : (a+b)*c=a*c+b*c :=
  (Nat.mul_comm _ _).trans ((Nat.mul_add _ _ _).trans (cg (Nat.mul_comm _ _) (Nat.mul_comm _ _)))

private theorem shiftMul {a b e f : Nat} (h : a+f=b+e) (c d : Nat) :
    (a*c+b*d)+(e*d+f*c)=(e*c+f*d)+(a*d+b*c) := by
  calc
    _ = (a*c+f*c)+(b*d+e*d) := by simp only [-eq_self,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]; rfl
    _ = (b*c+e*c)+(a*d+f*d) := cg ((distN _ _ _).symm.trans ((congrArg (fun t => t*c) h).trans (distN _ _ _))) ((distN _ _ _).symm.trans ((congrArg (fun t => t*d) h.symm).trans (distN _ _ _)))
    _ = _ := by simp only [-eq_self,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]; rfl

private theorem shiftRight {a b e f : Nat} (h : a+f=b+e) (c d : Nat) :
    (c*a+d*b)+(c*f+d*e)=(c*e+d*f)+(c*b+d*a) := by
  have H := shiftMul h c d
  simp only [-eq_self,Nat.mul_comm,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] at H ⊢
  exact H

private theorem canonicalMul (x y : Int) : Balance (x*y) (pos x*pos y+neg x*neg y) (pos x*neg y+neg x*pos y) := by
  cases x <;> cases y <;> simp only [-eq_self,pos,neg,Nat.zero_mul,Nat.mul_zero,Nat.zero_add,Nat.add_zero] <;> first | exact natural _ | exact negative _

private theorem mulRep {x y : Int} {a b c d : Nat} (hx : Balance x a b) (hy : Balance y c d) : Balance (x*y) (a*c+b*d) (a*d+b*c) :=
  reposition (reposition (canonicalMul x y) (shiftMul hx (pos y) (neg y))) (shiftRight hy a b)

private theorem refl (x : Int) : x≤x := (orderRep (balanceSelf x) (balanceSelf x)).mpr (Nat.le_of_eq (Nat.add_comm _ _))

private theorem trans {x y z : Int} (h : x≤y) (g : y≤z) : x≤z := by
  apply (orderRep (balanceSelf x) (balanceSelf z)).mpr
  apply cancelLe (pos y+neg y)
  calc
    _ = (neg y+pos x)+(neg z+pos y) := by simp only [-eq_self,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]; rfl
    _ ≤ (pos y+neg x)+(pos z+neg y) := Nat.add_le_add ((orderRep (balanceSelf x) (balanceSelf y)).mp h) ((orderRep (balanceSelf y) (balanceSelf z)).mp g)
    _ = _ := by simp only [-eq_self,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]; rfl

private theorem balanceInject {x y : Int} (h : pos x+neg y=pos y+neg x) : x=y := by
  cases x with
  | ofNat a => cases y with
    | ofNat b => exact congrArg Int.ofNat h
    | negSucc b => exact False.elim (Nat.noConfusion h)
  | negSucc a => cases y with
    | ofNat b => exact False.elim (Nat.noConfusion h.symm)
    | negSucc b =>
      have e : b+1=a+1 := (Nat.zero_add _).symm.trans (h.trans (Nat.zero_add _))
      exact congrArg Int.negSucc (Nat.succ.inj e.symm)

private theorem antisymm {x y : Int} (h : x≤y) (k : y≤x) : x=y := by
  apply balanceInject
  have a := (orderRep (balanceSelf x) (balanceSelf y)).mp h
  have b := (orderRep (balanceSelf y) (balanceSelf x)).mp k
  exact Nat.le_antisymm ((Nat.add_comm (neg y) (pos x)) ▸ a) ((Nat.add_comm (neg x) (pos y)) ▸ b)

private theorem equalRep {x y : Int} {a b c d : Nat} (hx : Balance x a b) (hy : Balance y c d) (e : a+d=c+b) : x=y := by
  apply antisymm
  · exact (orderRep hx hy).mpr (Nat.le_of_eq ((Nat.add_comm _ _).trans e))
  · exact (orderRep hy hx).mpr (Nat.le_of_eq ((Nat.add_comm _ _).trans e.symm))

private theorem mulAssocN (a b c : Nat) : (a*b)*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change (a*b)*c+a*b=a*(b*c+b)
    rw [Nat.mul_add,ih]

private theorem mulLeftN (a b c : Nat) : a*(b*c)=b*(a*c) :=
  (mulAssocN a b c).symm.trans ((congrArg (fun z => z*c) (Nat.mul_comm a b)).trans (mulAssocN b a c))

private theorem add_comm (a b : Int) : a+b=b+a := by
  apply equalRep (addRep (balanceSelf a) (balanceSelf b)) (addRep (balanceSelf b) (balanceSelf a))
  simp only [-eq_self,distN,Nat.mul_add,Nat.zero_mul,Nat.mul_zero,Nat.one_mul,Nat.mul_one,Nat.zero_add,Nat.add_zero,mulAssocN,Nat.mul_comm,mulLeftN,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> rfl

private theorem mul_comm (a b : Int) : a*b=b*a := by
  apply equalRep (mulRep (balanceSelf a) (balanceSelf b)) (mulRep (balanceSelf b) (balanceSelf a))
  simp only [-eq_self,distN,Nat.mul_add,Nat.zero_mul,Nat.mul_zero,Nat.one_mul,Nat.mul_one,Nat.zero_add,Nat.add_zero,mulAssocN,Nat.mul_comm,mulLeftN,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> rfl

private theorem add_assoc (a b c : Int) : (a+b)+c=a+(b+c) := by
  apply equalRep (addRep (addRep (balanceSelf a) (balanceSelf b)) (balanceSelf c)) (addRep (balanceSelf a) (addRep (balanceSelf b) (balanceSelf c)))
  simp only [-eq_self,distN,Nat.mul_add,Nat.zero_mul,Nat.mul_zero,Nat.one_mul,Nat.mul_one,Nat.zero_add,Nat.add_zero,mulAssocN,Nat.mul_comm,mulLeftN,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> rfl

private theorem mul_assoc (a b c : Int) : (a*b)*c=a*(b*c) := by
  apply equalRep (mulRep (mulRep (balanceSelf a) (balanceSelf b)) (balanceSelf c)) (mulRep (balanceSelf a) (mulRep (balanceSelf b) (balanceSelf c)))
  simp only [-eq_self,distN,Nat.mul_add,Nat.zero_mul,Nat.mul_zero,Nat.one_mul,Nat.mul_one,Nat.zero_add,Nat.add_zero,mulAssocN,Nat.mul_comm,mulLeftN,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> rfl

private theorem add_zero (a : Int) : a+0=a := by
  apply equalRep (addRep (balanceSelf a) (natural 0)) (balanceSelf a)
  simp only [-eq_self,distN,Nat.mul_add,Nat.zero_mul,Nat.mul_zero,Nat.one_mul,Nat.mul_one,Nat.zero_add,Nat.add_zero,mulAssocN,Nat.mul_comm,mulLeftN,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> rfl

private theorem mul_one (a : Int) : a*1=a := by
  apply equalRep (mulRep (balanceSelf a) (natural 1)) (balanceSelf a)
  simp only [-eq_self,distN,Nat.mul_add,Nat.zero_mul,Nat.mul_zero,Nat.one_mul,Nat.mul_one,Nat.zero_add,Nat.add_zero,mulAssocN,Nat.mul_comm,mulLeftN,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> rfl

private theorem mul_zero (a : Int) : a*0=0 := by
  apply equalRep (mulRep (balanceSelf a) (natural 0)) (natural 0)
  simp only [-eq_self,distN,Nat.mul_add,Nat.zero_mul,Nat.mul_zero,Nat.one_mul,Nat.mul_one,Nat.zero_add,Nat.add_zero,mulAssocN,Nat.mul_comm,mulLeftN,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> rfl

private theorem mul_add (a b c : Int) : a*(b+c)=a*b+a*c := by
  apply equalRep (mulRep (balanceSelf a) (addRep (balanceSelf b) (balanceSelf c))) (addRep (mulRep (balanceSelf a) (balanceSelf b)) (mulRep (balanceSelf a) (balanceSelf c)))
  simp only [-eq_self,distN,Nat.mul_add,Nat.zero_mul,Nat.mul_zero,Nat.one_mul,Nat.mul_one,Nat.zero_add,Nat.add_zero,mulAssocN,Nat.mul_comm,mulLeftN,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> rfl

private theorem add_mul (a b c : Int) : (a+b)*c=a*c+b*c := by
  apply equalRep (mulRep (addRep (balanceSelf a) (balanceSelf b)) (balanceSelf c)) (addRep (mulRep (balanceSelf a) (balanceSelf c)) (mulRep (balanceSelf b) (balanceSelf c)))
  simp only [-eq_self,distN,Nat.mul_add,Nat.zero_mul,Nat.mul_zero,Nat.one_mul,Nat.mul_one,Nat.zero_add,Nat.add_zero,mulAssocN,Nat.mul_comm,mulLeftN,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> rfl

private theorem sub_mul (a b c : Int) : (a-b)*c=a*c-b*c := by
  apply equalRep (mulRep (addRep (balanceSelf a) (negRep (balanceSelf b))) (balanceSelf c)) (addRep (mulRep (balanceSelf a) (balanceSelf c)) (negRep (mulRep (balanceSelf b) (balanceSelf c))))
  simp only [-eq_self,distN,Nat.mul_add,Nat.zero_mul,Nat.mul_zero,Nat.one_mul,Nat.mul_one,Nat.zero_add,Nat.add_zero,mulAssocN,Nat.mul_comm,mulLeftN,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> rfl

private theorem sub_sub (a b c : Int) : (a-b)-c=a-(b+c) := by
  apply equalRep (addRep (addRep (balanceSelf a) (negRep (balanceSelf b))) (negRep (balanceSelf c))) (addRep (balanceSelf a) (negRep (addRep (balanceSelf b) (balanceSelf c))))
  simp only [-eq_self,distN,Nat.mul_add,Nat.zero_mul,Nat.mul_zero,Nat.one_mul,Nat.mul_one,Nat.zero_add,Nat.add_zero,mulAssocN,Nat.mul_comm,mulLeftN,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> rfl

private theorem sub_zero (a : Int) : a-0=a := by
  apply equalRep (addRep (balanceSelf a) (negRep (natural 0))) (balanceSelf a)
  simp only [-eq_self,distN,Nat.mul_add,Nat.zero_mul,Nat.mul_zero,Nat.one_mul,Nat.mul_one,Nat.zero_add,Nat.add_zero,mulAssocN,Nat.mul_comm,mulLeftN,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> rfl

private theorem zero_add (a : Int) : 0+a=a := (add_comm 0 a).trans (add_zero a)

private theorem one_mul (a : Int) : 1*a=a := (mul_comm 1 a).trans (mul_one a)

private theorem zero_mul (a : Int) : 0*a=0 := (mul_comm 0 a).trans (mul_zero a)

private theorem add_left_comm (a b c : Int) : a+(b+c)=b+(a+c) := (add_assoc _ _ _).symm.trans ((congrArg (·+c) (add_comm _ _)).trans (add_assoc _ _ _))

private theorem neg_mul (a b : Int) : (-a)*b= -(a*b) := by
  have e := sub_mul 0 a b
  change (0 + -a)*b=0*b + -(a*b) at e
  rw [zero_add,zero_mul,zero_add] at e
  exact e

private theorem ofNat_le {a b : Nat} : (Int.ofNat a ≤ Int.ofNat b) ↔ a≤b := by
  have h := orderRep (natural a) (natural b)
  rw [Nat.zero_add] at h
  exact h

private theorem ofNat_lt {a b : Nat} : (Int.ofNat a < Int.ofNat b) ↔ a<b := ofNat_le

private theorem add_nonneg {a b : Int} (ha : 0≤a) (hb : 0≤b) : 0≤a+b := addLe ha hb

private theorem sub_nonneg {a b : Int} : 0≤a-b ↔ b≤a := by
  change ((a-b)-0).NonNeg ↔ (a-b).NonNeg
  rw [sub_zero]

private theorem band {a b : Bool} (h : (a && b)=true) : a=true ∧ b=true := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | cases h

private theorem notLeLt {a b : Int} (h : ¬a≤b) : b<a := by
  let x := balanceSelf a
  let y := balanceSelf b
  have l := Nat.lt_of_not_ge (fun k => h ((orderRep x y).mpr k))
  apply (orderRep (addRep y (natural 1)) x).mpr
  change neg a + (pos b+1) ≤ pos a+(neg b+0)
  rw [Nat.add_comm (neg a) (pos b+1),Nat.succ_add,Nat.add_zero,Nat.add_comm (pos a) (neg b)]
  exact l

private theorem noLt {a b : Int} (p : a<b) (q : b≤a) : False := by
  have h := trans p q
  have bad := (orderRep (addRep (balanceSelf a) (natural 1)) (balanceSelf a)).mp h
  change neg a+(pos a+1) ≤ pos a+(neg a+0) at bad
  change neg a+(pos a+1) ≤ pos a+neg a at bad
  rw [Nat.add_comm (pos a) (neg a)] at bad
  exact Nat.lt_irrefl _ bad

private theorem proveLe {a b : Int} (f : b<a → False) : a≤b := if h : a≤b then h else False.elim (f (notLeLt h))

private theorem proveLt {a b : Int} (f : b≤a → False) : a<b := if h : b≤a then False.elim (f h) else notLeLt h

private theorem ltAsDiff {a b : Int} (h : a<b) : 0≤(b-a)-1 := by
  apply sub_nonneg.mpr
  change ((b-a)-1).NonNeg
  rw [sub_sub]
  exact h

private theorem eqLe {a b : Int} (h : a=b) : a≤b := h ▸ refl a

private theorem eqNat {a b : Nat} (h : Int.ofNat a=Int.ofNat b) : a=b := Int.ofNat.inj h

end SignedProof

namespace LinearProof
set_option genInjectivity false in
set_option genCtorIdx false in
private inductive Term where
  | c (v : Int)
  | x (i : Nat)
  | plus (a b : Term)
  | minus (a b : Term)
  | opposite (a : Term)
  | times (k : Int) (a : Term)
  | rightTimes (a : Term) (k : Int)

private noncomputable def get : List Int → Nat → Int
  | [], _ => 0
  | a::_, 0 => a
  | _::as, i+1 => get as i

private noncomputable def val (xs : List Int) : Term → Int
  | .c k => k
  | .x i => get xs i
  | .plus a b => val xs a + val xs b
  | .minus a b => val xs a - val xs b
  | .opposite a => -val xs a
  | .times k a => k*val xs a
  | .rightTimes a k => val xs a*k

private noncomputable def dot : List Int → List Int → Int
  | [], _ => 0
  | a::as, [] => a*0 + dot as []
  | a::as, x::xs => a*x + dot as xs

private noncomputable def basis : Nat → List Int
  | 0 => [1]
  | i+1 => 0::basis i

private noncomputable def addRows : List Int → List Int → List Int
  | [], bs => bs
  | a::as, [] => a::as
  | a::as, b::bs => (a+b)::addRows as bs

private noncomputable def scale (k : Int) : List Int → List Int
  | [] => []
  | a::as => (k*a)::scale k as

private noncomputable def norm : Term → List Int
  | .c k => [k]
  | .x i => 0::basis i
  | .plus a b => addRows (norm a) (norm b)
  | .minus a b => addRows (norm a) (scale (-1) (norm b))
  | .opposite a => scale (-1) (norm a)
  | .times k a => scale k (norm a)
  | .rightTimes a k => scale k (norm a)

private theorem emptyDot (r : List Int) : dot r []=0 := by
  induction r with
  | nil => rfl
  | cons a r h => change a*0+dot r []=0; rw [SignedProof.mul_zero,h]; rfl

private theorem basisDot (xs : List Int) (i : Nat) : dot (basis i) xs=get xs i := by
  induction i generalizing xs with
  | zero => cases xs with
    | nil => exact emptyDot _
    | cons x l => change 1*x + 0=x; rw [SignedProof.one_mul,SignedProof.add_zero]
  | succ i ih => cases xs with
    | nil => exact emptyDot _
    | cons x l => change 0*x + dot (basis i) l=get l i; rw [SignedProof.zero_mul,SignedProof.zero_add,ih]

private theorem addDot (xs a b : List Int) : dot (addRows a b) xs=dot a xs+dot b xs := by
  induction a generalizing b xs with
  | nil => exact (SignedProof.zero_add _).symm
  | cons a as ih =>
    cases b with
    | nil => exact (SignedProof.add_zero _).symm
    | cons b bs =>
      cases xs with
      | nil => rw [emptyDot,emptyDot,emptyDot]; rfl
      | cons x xs =>
        change (a+b)*x+dot (addRows as bs) xs=(a*x+dot as xs)+(b*x+dot bs xs)
        rw [SignedProof.add_mul,ih]
        simp only [-eq_self, SignedProof.add_assoc,SignedProof.add_comm,SignedProof.add_left_comm] <;> rfl

private theorem scaleDot (k : Int) (xs r : List Int) : dot (scale k r) xs=k*dot r xs := by
  induction r generalizing xs with
  | nil => exact (SignedProof.mul_zero _).symm
  | cons a r ih =>
    cases xs with
    | nil => rw [emptyDot,emptyDot,SignedProof.mul_zero]
    | cons x xs => change (k*a)*x+dot (scale k r) xs=k*(a*x+dot r xs); rw [SignedProof.mul_assoc,ih,SignedProof.mul_add]

private theorem minusOne (x : Int) : (-1)*x= -x := (SignedProof.neg_mul 1 x).trans (congrArg Neg.neg (SignedProof.one_mul x))

private theorem sound (xs : List Int) (e : Term) : dot (norm e) (1::xs) = val xs e := by
  induction e with
  | c k => change k*1+0=k; rw [SignedProof.mul_one,SignedProof.add_zero]
  | x i => change 0*1+dot (basis i) xs=get xs i; exact (SignedProof.zero_add _).trans (basisDot xs i)
  | plus a b ha hb => change dot (addRows _ _) _ = _; rw [addDot,ha,hb]; rfl
  | minus a b ha hb => change dot (addRows _ (scale _ _)) _ = _; rw [addDot,scaleDot,ha,hb,minusOne]; rfl
  | opposite a h => change dot (scale _ _) _ = _; rw [scaleDot,h,minusOne]; rfl
  | times k a h => change dot (scale _ _) _ = _; rw [scaleDot,h]; rfl
  | rightTimes a k h => change dot (scale _ _) _ = _; rw [scaleDot,h,SignedProof.mul_comm]; rfl

private noncomputable def zeros : List Int → Bool
  | [] => true
  | a::r => decide (a=0) && zeros r

private theorem zerosDot (r xs : List Int) (h : zeros r=true) : dot r xs=0 := by
  induction r generalizing xs with
  | nil => rfl
  | cons a r ih =>
    have p := SignedProof.band h
    have e : a=0 := of_decide_eq_true p.1
    cases xs with
    | nil => exact emptyDot _
    | cons x xs => change a*x+dot r xs=0; rw [e,SignedProof.zero_mul,ih xs p.2]; rfl

private noncomputable def noSolution : List Int → Bool
  | [] => false
  | c::r => decide (c<0) && zeros r

private theorem impossible (xs : List Int) (e : Term) (check : noSolution (norm e)=true)
    (h : 0≤val xs e) : False := by
  have t := sound xs e
  cases he : norm e with
  | nil => rw [he] at check; cases check
  | cons c r =>
    rw [he] at check t
    have p := SignedProof.band check
    have neg : c<0 := of_decide_eq_true p.1
    change c*1+dot r xs=val xs e at t
    rw [SignedProof.mul_one,zerosDot r xs p.2,SignedProof.add_zero] at t
    rw [←t] at h
    exact SignedProof.noLt neg h

end LinearProof

set_option hygiene false in
local macro "countStep0" : tactic =>
  `(tactic| first
    | (expose_names
       apply SignedProof.ofNat_le.mp
       apply SignedProof.proveLe
       intro contra
       exact LinearProof.impossible [Int.ofNat (k)] (.plus (.minus (.c (0)) (.plus (.plus (.x 0) (.c (1))) (.c (1)))) (.x 0)) (by decide +kernel) (SignedProof.add_nonneg (SignedProof.sub_nonneg.mpr (SignedProof.ofNat_le.mpr (hn))) (SignedProof.ofNat_le.mpr (Nat.zero_le (k)) : 0 ≤ Int.ofNat (k)))))
set_option hygiene false in
local macro "countStep1" : tactic =>
  `(tactic| first
    | (expose_names
       apply SignedProof.ofNat_le.mp
       apply SignedProof.proveLe
       intro contra
       exact LinearProof.impossible [Int.ofNat (k), Int.ofNat (m)] (.plus (.minus (.plus (.x 1) (.c (1))) (.plus (.plus (.x 0) (.c (1))) (.c (1)))) (.minus (.minus (.plus (.x 0) (.c (1))) (.x 1)) (.c (1)))) (by decide +kernel) (SignedProof.add_nonneg (SignedProof.sub_nonneg.mpr (SignedProof.ofNat_le.mpr (hn))) (SignedProof.ltAsDiff (contra)))))
set_option hygiene false in
local macro "countStep2" : tactic =>
  `(tactic| first
    | (expose_names
       apply SignedProof.ofNat_lt.mp
       apply SignedProof.proveLt
       intro contra
       exact LinearProof.impossible [Int.ofNat (m), Int.ofNat (k)] (.plus (.plus (.minus (.x 0) (.plus (.x 1) (.c (1)))) (.x 1)) (.minus (.c (0)) (.x 0))) (by decide +kernel) (SignedProof.add_nonneg (SignedProof.add_nonneg (SignedProof.sub_nonneg.mpr (SignedProof.ofNat_le.mpr (hm))) (SignedProof.ofNat_le.mpr (Nat.zero_le (k)) : 0 ≤ Int.ofNat (k))) (SignedProof.sub_nonneg.mpr (contra)))))
set_option hygiene false in
local macro "countStep3" : tactic =>
  `(tactic| first
    | (expose_names
       apply SignedProof.ofNat_le.mp
       apply SignedProof.proveLe
       intro contra
       exact LinearProof.impossible [Int.ofNat (k), Int.ofNat (f (m + 1)), Int.ofNat (f (f m))] (.plus (.plus (.minus (.x 2) (.plus (.x 0) (.c (1)))) (.minus (.minus (.x 1) (.x 2)) (.c (1)))) (.minus (.minus (.plus (.plus (.x 0) (.c (1))) (.c (1))) (.x 1)) (.c (1)))) (by decide +kernel) (SignedProof.add_nonneg (SignedProof.add_nonneg (SignedProof.sub_nonneg.mpr (SignedProof.ofNat_le.mpr (a))) (SignedProof.ltAsDiff (SignedProof.ofNat_lt.mpr (b)))) (SignedProof.ltAsDiff (contra)))))
set_option hygiene false in
local macro "countStep4" : tactic =>
  `(tactic| first
    | (expose_names
       rcases NaturalProof.subCases (f i) (1) with hcaseValue0 | hcaseValue0
       · apply SignedProof.ofNat_le.mp
         apply SignedProof.proveLe
         intro contra
         exact LinearProof.impossible [Int.ofNat (f i - 1), Int.ofNat (f i)] (.plus (.minus (.x 1) (.plus (.x 0) (.c (1)))) (.minus (.minus (.plus (.x 0) (.c (1))) (.x 1)) (.c (1)))) (by decide +kernel) (SignedProof.add_nonneg (SignedProof.sub_nonneg.mpr (SignedProof.eqLe (congrArg Int.ofNat (hcaseValue0.2)))) (SignedProof.ltAsDiff (contra)))
       · apply SignedProof.ofNat_le.mp
         apply SignedProof.proveLe
         intro contra
         exact LinearProof.impossible [Int.ofNat (f i - 1), Int.ofNat (f i)] (.plus (.plus (.minus (.minus (.x 1) (.c (0))) (.c (1))) (.minus (.c (0)) (.x 0))) (.minus (.minus (.plus (.x 0) (.c (1))) (.x 1)) (.c (1)))) (by decide +kernel) (SignedProof.add_nonneg (SignedProof.add_nonneg (SignedProof.ltAsDiff (SignedProof.ofNat_lt.mpr (this))) (SignedProof.sub_nonneg.mpr (SignedProof.eqLe (congrArg Int.ofNat (hcaseValue0.2))))) (SignedProof.ltAsDiff (contra)))))
set_option hygiene false in
local macro "countStep5" : tactic =>
  `(tactic| first
    | (expose_names
       rcases NaturalProof.subCases (f i) (1) with hcaseValue0 | hcaseValue0
       · apply SignedProof.ofNat_lt.mp
         apply SignedProof.proveLt
         intro contra
         exact LinearProof.impossible [Int.ofNat (f i), Int.ofNat (f (i + 1)), Int.ofNat (f i - 1), Int.ofNat (f (f i))] (.plus (.plus (.plus (.minus (.x 3) (.plus (.x 2) (.c (1)))) (.minus (.minus (.x 1) (.x 3)) (.c (1)))) (.minus (.plus (.x 2) (.c (1))) (.x 0))) (.minus (.x 0) (.x 1))) (by decide +kernel) (SignedProof.add_nonneg (SignedProof.add_nonneg (SignedProof.add_nonneg (SignedProof.sub_nonneg.mpr (SignedProof.ofNat_le.mpr (a))) (SignedProof.ltAsDiff (SignedProof.ofNat_lt.mpr (b)))) (SignedProof.sub_nonneg.mpr (SignedProof.eqLe (congrArg Int.ofNat (hcaseValue0.2)).symm))) (SignedProof.sub_nonneg.mpr (contra)))
       · apply SignedProof.ofNat_lt.mp
         apply SignedProof.proveLt
         intro contra
         exact LinearProof.impossible [Int.ofNat (f i), Int.ofNat (f (i + 1)), Int.ofNat (f i - 1), Int.ofNat (f (f i))] (.plus (.plus (.plus (.plus (.minus (.x 3) (.plus (.x 2) (.c (1)))) (.minus (.minus (.x 1) (.x 3)) (.c (1)))) (.minus (.c (1)) (.x 0))) (.x 2)) (.minus (.x 0) (.x 1))) (by decide +kernel) (SignedProof.add_nonneg (SignedProof.add_nonneg (SignedProof.add_nonneg (SignedProof.add_nonneg (SignedProof.sub_nonneg.mpr (SignedProof.ofNat_le.mpr (a))) (SignedProof.ltAsDiff (SignedProof.ofNat_lt.mpr (b)))) (SignedProof.sub_nonneg.mpr (SignedProof.ofNat_le.mpr (hcaseValue0.1)))) (SignedProof.ofNat_le.mpr (Nat.zero_le (f i - 1)) : 0 ≤ Int.ofNat (f i - 1))) (SignedProof.sub_nonneg.mpr (contra)))))
set_option hygiene false in
local macro "countStep6" : tactic =>
  `(tactic| first
    | (expose_names
       rcases NaturalProof.subCases (n) (1) with hcaseValue0 | hcaseValue0
       · apply SignedProof.ofNat_le.mp
         apply SignedProof.proveLe
         intro contra
         exact LinearProof.impossible [Int.ofNat (n - 1), Int.ofNat (n)] (.plus (.minus (.x 1) (.plus (.x 0) (.c (1)))) (.minus (.minus (.plus (.x 0) (.c (1))) (.x 1)) (.c (1)))) (by decide +kernel) (SignedProof.add_nonneg (SignedProof.sub_nonneg.mpr (SignedProof.eqLe (congrArg Int.ofNat (hcaseValue0.2)))) (SignedProof.ltAsDiff (contra)))
       · apply SignedProof.ofNat_le.mp
         apply SignedProof.proveLe
         intro contra
         exact LinearProof.impossible [Int.ofNat (n - 1), Int.ofNat (n)] (.plus (.plus (.minus (.minus (.x 1) (.c (0))) (.c (1))) (.minus (.c (0)) (.x 0))) (.minus (.minus (.plus (.x 0) (.c (1))) (.x 1)) (.c (1)))) (by decide +kernel) (SignedProof.add_nonneg (SignedProof.add_nonneg (SignedProof.ltAsDiff (SignedProof.ofNat_lt.mpr (hn))) (SignedProof.sub_nonneg.mpr (SignedProof.eqLe (congrArg Int.ofNat (hcaseValue0.2))))) (SignedProof.ltAsDiff (contra)))))
set_option hygiene false in
local macro "countStep7" : tactic =>
  `(tactic| first
    | (expose_names
       apply SignedProof.ofNat_lt.mp
       apply SignedProof.proveLt
       intro contra
       exact LinearProof.impossible [Int.ofNat (i), Int.ofNat (k)] (.plus (.plus (.minus (.minus (.x 0) (.c (0))) (.c (1))) (.x 1)) (.minus (.c (0)) (.plus (.x 0) (.x 1)))) (by decide +kernel) (SignedProof.add_nonneg (SignedProof.add_nonneg (SignedProof.ltAsDiff (SignedProof.ofNat_lt.mpr (hi))) (SignedProof.ofNat_le.mpr (Nat.zero_le (k)) : 0 ≤ Int.ofNat (k))) (SignedProof.sub_nonneg.mpr (contra)))))
set_option hygiene false in
local macro "countStep8" : tactic =>
  `(tactic| first
    | (expose_names
       apply SignedProof.ofNat_lt.mp
       apply SignedProof.proveLt
       intro contra
       exact LinearProof.impossible [Int.ofNat (n)] (.plus (.minus (.minus (.x 0) (.c (0))) (.c (1))) (.minus (.c (0)) (.plus (.x 0) (.c (1))))) (by decide +kernel) (SignedProof.add_nonneg (SignedProof.ltAsDiff (SignedProof.ofNat_lt.mpr (hn))) (SignedProof.sub_nonneg.mpr (contra)))))
set_option hygiene false in
local macro "countStep9" : tactic =>
  `(tactic| first
    | (expose_names
       rcases NaturalProof.subCases (f n) (n + 1) with hcaseValue0 | hcaseValue0
       · apply SignedProof.eqNat
         apply SignedProof.antisymm
         · apply SignedProof.proveLe
           intro contra
           exact LinearProof.impossible [Int.ofNat (n), Int.ofNat (f n - (n + 1)), Int.ofNat (f n)] (.plus (.minus (.x 2) (.plus (.x 1) (.plus (.x 0) (.c (1))))) (.minus (.minus (.plus (.plus (.x 0) (.c (1))) (.x 1)) (.x 2)) (.c (1)))) (by decide +kernel) (SignedProof.add_nonneg (SignedProof.sub_nonneg.mpr (SignedProof.eqLe (congrArg Int.ofNat (hcaseValue0.2)))) (SignedProof.ltAsDiff (contra)))
         · apply SignedProof.proveLe
           intro contra
           exact LinearProof.impossible [Int.ofNat (n), Int.ofNat (f n - (n + 1)), Int.ofNat (f n)] (.plus (.minus (.plus (.x 1) (.plus (.x 0) (.c (1)))) (.x 2)) (.minus (.minus (.x 2) (.plus (.plus (.x 0) (.c (1))) (.x 1))) (.c (1)))) (by decide +kernel) (SignedProof.add_nonneg (SignedProof.sub_nonneg.mpr (SignedProof.eqLe (congrArg Int.ofNat (hcaseValue0.2)).symm)) (SignedProof.ltAsDiff (contra)))
       · apply SignedProof.eqNat
         apply SignedProof.antisymm
         · apply SignedProof.proveLe
           intro contra
           exact LinearProof.impossible [Int.ofNat (n), Int.ofNat (f n - (n + 1)), Int.ofNat (f n)] (.plus (.plus (.minus (.x 2) (.plus (.x 0) (.c (1)))) (.minus (.c (0)) (.x 1))) (.minus (.minus (.plus (.plus (.x 0) (.c (1))) (.x 1)) (.x 2)) (.c (1)))) (by decide +kernel) (SignedProof.add_nonneg (SignedProof.add_nonneg (SignedProof.sub_nonneg.mpr (SignedProof.ofNat_le.mpr (h))) (SignedProof.sub_nonneg.mpr (SignedProof.eqLe (congrArg Int.ofNat (hcaseValue0.2))))) (SignedProof.ltAsDiff (contra)))
         · apply SignedProof.proveLe
           intro contra
           exact LinearProof.impossible [Int.ofNat (n), Int.ofNat (f n - (n + 1)), Int.ofNat (f n)] (.plus (.plus (.minus (.plus (.x 0) (.c (1))) (.x 2)) (.x 1)) (.minus (.minus (.x 2) (.plus (.plus (.x 0) (.c (1))) (.x 1))) (.c (1)))) (by decide +kernel) (SignedProof.add_nonneg (SignedProof.add_nonneg (SignedProof.sub_nonneg.mpr (SignedProof.ofNat_le.mpr (hcaseValue0.1))) (SignedProof.ofNat_le.mpr (Nat.zero_le (f n - (n + 1))) : 0 ≤ Int.ofNat (f n - (n + 1)))) (SignedProof.ltAsDiff (contra)))))
set_option hygiene false in
local macro "countStep10" : tactic =>
  `(tactic| first
    | (expose_names
       apply SignedProof.eqNat
       apply SignedProof.antisymm
       · apply SignedProof.proveLe
         intro contra
         exact LinearProof.impossible [Int.ofNat (f (n + 1)), Int.ofNat (f (f n))] (.plus (.minus (.x 1) (.x 0)) (.minus (.minus (.x 0) (.x 1)) (.c (1)))) (by decide +kernel) (SignedProof.add_nonneg (SignedProof.sub_nonneg.mpr (SignedProof.ofNat_le.mpr (m))) (SignedProof.ltAsDiff (SignedProof.ofNat_lt.mpr (this))))
       · apply SignedProof.proveLe
         intro contra
         exact LinearProof.impossible [Int.ofNat (f n), Int.ofNat (n)] (.plus (.minus (.x 0) (.plus (.x 1) (.c (1)))) (.minus (.minus (.x 1) (.x 0)) (.c (1)))) (by decide +kernel) (SignedProof.add_nonneg (SignedProof.sub_nonneg.mpr (SignedProof.ofNat_le.mpr (h))) (SignedProof.ltAsDiff (contra)))))
set_option hygiene false in
local macro "countStep11" : tactic =>
  `(tactic| first
    | (expose_names
       rcases NaturalProof.subCases (n) (1) with hcaseValue0 | hcaseValue0
       · apply SignedProof.eqNat
         apply SignedProof.antisymm
         · apply SignedProof.proveLe
           intro contra
           exact LinearProof.impossible [Int.ofNat (f n), Int.ofNat (n)] (.plus (.minus (.minus (.plus (.x 1) (.c (1))) (.x 0)) (.c (1))) (.minus (.minus (.x 0) (.x 1)) (.c (1)))) (by decide +kernel) (SignedProof.add_nonneg (SignedProof.ltAsDiff (SignedProof.notLeLt (fun hh => (h) (SignedProof.ofNat_le.mp hh)))) (SignedProof.ltAsDiff (contra)))
         · apply SignedProof.proveLe
           intro contra
           exact LinearProof.impossible [Int.ofNat (f n), Int.ofNat (n), Int.ofNat (n - 1)] (.plus (.plus (.minus (.x 0) (.plus (.x 2) (.c (1)))) (.minus (.plus (.x 2) (.c (1))) (.x 1))) (.minus (.minus (.x 1) (.x 0)) (.c (1)))) (by decide +kernel) (SignedProof.add_nonneg (SignedProof.add_nonneg (SignedProof.sub_nonneg.mpr (SignedProof.ofNat_le.mpr (base))) (SignedProof.sub_nonneg.mpr (SignedProof.eqLe (congrArg Int.ofNat (hcaseValue0.2)).symm))) (SignedProof.ltAsDiff (contra)))
       · apply SignedProof.eqNat
         apply SignedProof.antisymm
         · apply SignedProof.proveLe
           intro contra
           exact LinearProof.impossible [Int.ofNat (f n), Int.ofNat (n)] (.plus (.minus (.minus (.plus (.x 1) (.c (1))) (.x 0)) (.c (1))) (.minus (.minus (.x 0) (.x 1)) (.c (1)))) (by decide +kernel) (SignedProof.add_nonneg (SignedProof.ltAsDiff (SignedProof.notLeLt (fun hh => (h) (SignedProof.ofNat_le.mp hh)))) (SignedProof.ltAsDiff (contra)))
         · apply SignedProof.proveLe
           intro contra
           exact LinearProof.impossible [Int.ofNat (f n), Int.ofNat (n), Int.ofNat (n - 1)] (.plus (.plus (.plus (.minus (.x 0) (.plus (.x 2) (.c (1)))) (.minus (.c (1)) (.x 1))) (.x 2)) (.minus (.minus (.x 1) (.x 0)) (.c (1)))) (by decide +kernel) (SignedProof.add_nonneg (SignedProof.add_nonneg (SignedProof.add_nonneg (SignedProof.sub_nonneg.mpr (SignedProof.ofNat_le.mpr (base))) (SignedProof.sub_nonneg.mpr (SignedProof.ofNat_le.mpr (hcaseValue0.1)))) (SignedProof.ofNat_le.mpr (Nat.zero_le (n - 1)) : 0 ≤ Int.ofNat (n - 1))) (SignedProof.ltAsDiff (contra)))))

set_option genInjectivity false
noncomputable section
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
noncomputable section
/-! IMO 1977, problem 6. Raise the uniform lower bound on each tail.
The resulting expansiveness makes the original inequality an upper bound. -/
theorem imo_1977_p6 (f : Nat → Nat) (pos : ∀ n, 0 < f n)
    (step : ∀ n, 0 < n → f (f n) < f (n+1)) :
    ∀ n, 0 < n → f n = n := by
  have tail (k : Nat) : ∀ n, k+1 ≤ n → k+1 ≤ f n := by
    induction k with
    | zero => exact fun n _ => pos n
    | succ k ih =>
      intro n hn
      cases n with
      | zero => countStep0
      | succ m =>
        have hm : k+1 ≤ m := by countStep1
        have a := ih (f m) (ih m hm)
        have b := step m (by countStep2)
        countStep3
  have grows (i : Nat) (hi : 0<i) : f i < f (i+1) := by
    have a := tail (f i-1) (f i) (by have := pos i; countStep4)
    have b := step i hi
    have := pos i
    countStep5
  intro n hn
  have base := tail (n-1) n (by countStep6)
  have mono (i k : Nat) (hi : 0<i) : f i ≤ f (i+k) := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => exact Nat.le_trans ih (Nat.le_of_lt (grows (i+k) (by countStep7)))
  by_cases h : n+1 ≤ f n
  · have m := mono (n+1) (f n-(n+1)) (by countStep8)
    rw [show n+1+(f n-(n+1))=f n by countStep9] at m
    have := step n hn
    countStep10
  · countStep11

namespace CompositeFoundation.GeneralArithmetic
private theorem yesIf {c : Prop} [d : Decidable c] (h : c) {α : Type} {a b : α} :
    (if c then a else b)=a := by cases d with | isTrue _ => rfl | isFalse v => exact False.elim (v h)
private theorem noIf {c : Prop} [d : Decidable c] (h : ¬c) {α : Type} {a b : α} :
    (if c then a else b)=b := by cases d with | isFalse _ => rfl | isTrue v => exact False.elim (h v)
theorem pigeonhole_no_injection (n : Nat) (f : Nat → Nat) (bound : ∀ i, i≤n → f i<n)
    (inj : ∀ i j, i≤n → j≤n → f i=f j → i=j) : False := by
  induction n generalizing f with
  | zero => exact Nat.not_lt_zero _ (bound 0 (Nat.le_refl _))
  | succ n ih =>
    let terminalRow := f (n+1)
    let g := fun i => if f i=n then terminalRow else f i
    have small (i : Nat) (hi : i≤n) : f i≠terminalRow := by
      intro e
      have bad := inj i _ (Nat.le_succ_of_le hi) (Nat.le_refl _) e
      rw [bad] at hi;exact Nat.not_succ_le_self _ hi
    apply ih g
    · intro i hi
      unfold g
      if e : f i=n then
        rw [yesIf e]
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (bound (n+1) (Nat.le_refl _))) with
        | inl he => exact False.elim (small i hi (e.trans he.symm))
        | inr hl => exact hl
      else
        rw [noIf e]
        exact match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (bound i (Nat.le_succ_of_le hi))) with
          | .inl he => False.elim (e he) | .inr hl => hl
    · intro i j hi hj e
      apply inj i j (Nat.le_succ_of_le hi) (Nat.le_succ_of_le hj)
      unfold g at e
      if ai : f i=n then
        rw [yesIf ai] at e
        if aj : f j=n then exact ai.trans aj.symm else
          rw [noIf aj] at e;exact False.elim (small j hj e.symm)
      else
        rw [noIf ai] at e
        if aj : f j=n then
          rw [yesIf aj] at e;exact False.elim (small i hi e)
        else rw [noIf aj] at e;exact e
end CompositeFoundation.GeneralArithmetic

namespace WordRecoveryBasis
theorem modSmall {x m : Nat} (h : x < m) : x % m = x := by
  cases x with
  | zero => rfl
  | succ x =>
    change (if m ≤ x+1 then _ else _) = _
    split
    next k => exact False.elim (Nat.not_le_of_gt h k)
    next => rfl

theorem subTail (x m : Nat) : (x+m)-m=x := by
  induction m with
  | zero => rfl
  | succ m ih => exact (Nat.succ_sub_succ_eq_sub ..).trans ih

theorem putBack {m x : Nat} (h : m≤x) : (x-m)+m=x := by
  obtain ⟨k,hk⟩ := Nat.le.dest h
  rw [← hk, Nat.add_comm m k, subTail]

end WordRecoveryBasis

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace OrderedMonitor

def echoCellWord (h x u v : UInt64) : UInt64 :=
  if 0<x then if x≤h then if u<v then 1 else 0 else 0 else 0

def echoFitsWord (mode i lower upper : UInt64) : UInt64 :=
  if mode=0 then
    if lower≤i then if i≤upper then 1 else 0 else 0
  else
    if lower=i then if upper=i then 1 else 0 else 0

def echoEndsWord (mode i lower upper : UInt64) : UInt64 :=
  if lower≤upper then
    if mode=0 then if i≤upper then 1 else 0
    else if i≤lower then 1 else 0
  else 0

def echoShareWord (left right : UInt64) : UInt64 := left*right

def echoHiWord (mode h l lower upper : UInt64) : UInt64 :=
  if h=0 then
    if l<18446744073709551615 then
      if echoFitsWord mode (l+1) lower upper=1 then 0 else 1
    else 1
  else 1

def echoLoWord (mode h l lower upper : UInt64) : UInt64 :=
  if h=0 then
    if l<18446744073709551615 then
      if echoFitsWord mode (l+1) lower upper=1 then l+1
      else if echoEndsWord mode (l+1) lower upper=1 then 0 else 1
    else 1
  else 1

def echoReadWord (h l : UInt64) : UInt64 :=
  if h=0 then 0 else if l=0 then 1 else 2

end OrderedMonitor

namespace OrderedMonitor
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 90000

abbrev Graph := Nat → Nat → Prop
def InRange (h i : Nat) : Prop := 0<i ∧ i≤h
def Inside (h i : Nat) : Prop := 0<i ∧ i<h
def Total (R : Graph) (h : Nat) : Prop :=
  ∀ i, InRange h i → ∃ j, R i j
def Protocol (R : Graph) (h : Nat) : Prop :=
  (∀ i j, InRange h i → R i j → 0<j) ∧
  (∀ i j, Inside h i → R i j → j≤h) ∧
  (∀ i j k u, Inside h i → R i j → R j k → R (i+1) u → k<u)
def Fixed (R : Graph) (h : Nat) : Prop :=
  (∀ i j, Inside h i → R i j → i=j) ∧
  (∀ j, 0<h → R h j → h≤j)

theorem tail {R : Graph} {h : Nat} (t : Total R h) (p : Protocol R h) (k : Nat) :
    ∀ i j, k+1≤i → i≤h → R i j → k+1≤j := by
  induction k with
  | zero => exact fun i j lo hi e => p.1 i j ⟨lo,hi⟩ e
  | succ k ih =>
    intro i j lo hi e
    cases i with
    | zero => exact False.elim (Nat.not_lt_zero _ lo)
    | succ i =>
      have low := Nat.le_of_succ_le_succ lo
      have pos := Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) low
      have mid := Nat.le_trans (Nat.le_succ i) hi
      obtain ⟨x,a⟩:=t i ⟨pos,mid⟩
      have xlo:=ih i x low mid a
      have xhi:=p.2.1 i x ⟨pos,hi⟩ a
      obtain ⟨y,b⟩:=t x ⟨Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) xlo,xhi⟩
      exact Nat.lt_of_le_of_lt (ih x y xlo xhi b) (p.2.2 i x y j ⟨pos,hi⟩ a b e)

theorem diagonal {R : Graph} {h i j : Nat} (t : Total R h) (p : Protocol R h)
    (s : InRange h i) (e : R i j) : i≤j := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ k => exact tail t p k _ _ (Nat.le_refl _) s.2 e

theorem rises {R : Graph} {h i j u : Nat} (t : Total R h) (p : Protocol R h)
    (s : Inside h i) (a : R i j) (b : R (i+1) u) : j<u := by
  have inside : InRange h j := ⟨p.1 i j ⟨s.1,Nat.le_of_lt s.2⟩ a,p.2.1 i j s a⟩
  obtain ⟨k,e⟩:=t j inside
  exact Nat.lt_of_le_of_lt (diagonal t p inside e) (p.2.2 i j k u s a e b)

theorem separated {R : Graph} {h i x : Nat} (t : Total R h) (p : Protocol R h)
    (pos : 0<i) (a : R i x) (j : Nat) (lt : i<j) (y : Nat) (hi : j≤h) (b : R j y) : x<y := by
  induction lt generalizing y with
  | refl => exact rises t p ⟨pos,hi⟩ a b
  | @step j l ih =>
    have inside : InRange h j:=⟨Nat.lt_trans pos l,Nat.le_trans (Nat.le_succ j) hi⟩
    obtain ⟨u,c⟩:=t j inside
    exact Nat.lt_trans (ih u inside.2 c) (rises t p ⟨inside.1,hi⟩ c b)

theorem no_jump {R : Graph} {h i j : Nat} (t : Total R h) (p : Protocol R h)
    (s : Inside h i) (e : R i j) : i=j := by
  apply Nat.le_antisymm (diagonal t p ⟨s.1,Nat.le_of_lt s.2⟩ e)
  apply Nat.le_of_not_gt
  intro l
  have jh:=p.2.1 _ _ s e
  obtain ⟨u,b⟩:=t (i+1) ⟨Nat.zero_lt_succ _,s.2⟩
  cases Nat.eq_or_lt_of_le (show i+1≤j from l) with
  | inl eq =>
    rw [←eq] at e
    exact Nat.lt_irrefl _ (p.2.2 _ _ _ _ s e b b)
  | inr gap =>
    obtain ⟨k,c⟩:=t j ⟨Nat.lt_trans s.1 l,jh⟩
    exact Nat.not_lt_of_ge (Nat.le_of_lt (separated t p (Nat.zero_lt_succ _) b _ gap k jh c))
      (p.2.2 _ _ _ _ s e c b)

theorem fixed_protocol {R : Graph} {h : Nat} (f : Fixed R h) : Protocol R h := by
  refine ⟨?_,?_,?_⟩
  · intro i j s e
    cases Nat.lt_or_eq_of_le s.2 with
    | inl lt => exact Nat.lt_of_lt_of_eq s.1 (f.1 i j ⟨s.1,lt⟩ e)
    | inr eq =>
      obtain ⟨pos,_⟩:=s
      rw [eq] at e pos
      exact Nat.lt_of_lt_of_le pos (f.2 _ pos e)
  · intro i j s e
    exact Nat.le_trans (Nat.le_of_eq (f.1 _ _ s e).symm) (Nat.le_of_lt s.2)
  · intro i j k u s a b c
    rw [←f.1 _ _ s a] at b
    rw [←f.1 _ _ s b]
    cases Nat.lt_or_eq_of_le (show i+1≤h from s.2) with
    | inl lt => exact Nat.le_of_eq (f.1 _ _ ⟨Nat.zero_lt_succ _,lt⟩ c)
    | inr eq =>
      have z:=Nat.lt_trans s.1 s.2
      rw [eq] at c
      exact Nat.le_trans (Nat.le_of_eq eq) (f.2 _ z c)

theorem finite_rigidity {R : Graph} {h : Nat} (t : Total R h) :
    Protocol R h ↔ Fixed R h :=
  ⟨fun p => ⟨fun _ _ s e => no_jump t p s e,
              fun _ b e => diagonal t p ⟨b,Nat.le_refl _⟩ e⟩,
   fixed_protocol⟩

end OrderedMonitor

namespace OrderedMonitor

/- No uniqueness assumption on each set of possible successors. -/
def Indexed {α : Type} (z : Nat → α) (R : α → α → Prop) (h : Nat) : Graph :=
  fun i j => InRange h j ∧ R (z i) (z j)

theorem carrier {α : Type} {z : Nat → α} {R lt : α → α → Prop} {h : Nat}
    (order : ∀ i j, InRange h i → InRange h j → lt (z i) (z j) → i<j)
    (live : ∀ i, InRange h i → ∃ y, R (z i) y)
    (cover : ∀ i y, InRange h i → R (z i) y → ∃ j, InRange h j ∧ y=z j)
    (step : ∀ i x y v, Inside h i → R (z i) x → R x y → R (z (i+1)) v → lt y v) :
    ∀ i y, InRange h i → (R (z i) y ↔ y=z i) := by
  have t : Total (Indexed z R h) h := by
    intro i s
    obtain ⟨y,e⟩:=live i s
    obtain ⟨j,r,k⟩:=cover i y s e
    rw [k] at e
    exact ⟨j,r,e⟩
  have p : Protocol (Indexed z R h) h :=
    ⟨fun _ _ _ a => a.1.1,fun _ _ _ a => a.1.2,
     fun _ _ _ _ s a b c => order _ _ b.1 c.1 (step _ _ _ _ s a.2 b.2 c.2)⟩
  have diag (i y) (s : InRange h i) (e : R (z i) y) : y=z i := by
    obtain ⟨j,r,k⟩:=cover i y s e
    rw [k] at e
    have ij : Indexed z R h i j:=⟨r,e⟩
    have lo:=diagonal t p s ij
    have hi : j≤i := by
      cases Nat.lt_or_eq_of_le s.2 with
      | inl l => exact Nat.le_of_eq (no_jump t p ⟨s.1,l⟩ ij).symm
      | inr eq => rw [eq];exact r.2
    exact k.trans (congrArg z (Nat.le_antisymm hi lo))
  intro i y s
  refine ⟨diag _ _ s,?_⟩
  intro b
  obtain ⟨v,a⟩:=live i s
  rw [←(diag i v s a).trans b.symm]
  exact a

theorem carrier_converse {α : Type} {z : Nat → α} {R lt : α → α → Prop} {h : Nat}
    (order : ∀ i, Inside h i → lt (z i) (z (i+1)))
    (diag : ∀ i y, InRange h i → (R (z i) y ↔ y=z i)) :
    ∀ i x y v, Inside h i → R (z i) x → R x y → R (z (i+1)) v → lt y v := by
  intro i x y v s a b c
  have d:=diag i y ⟨s.1,Nat.le_of_lt s.2⟩
  rw [(diag i x ⟨s.1,Nat.le_of_lt s.2⟩).mp a] at b
  rw [d.mp b,(diag (i+1) v ⟨Nat.zero_lt_succ _,s.2⟩).mp c]
  exact order i s

end OrderedMonitor

namespace OrderedMonitor

def GraphOf (f : Nat → Nat) : Graph := fun i j => f i=j
def Observed (f : Nat → Nat) (h : Nat) : Prop :=
  (∀ i, InRange h i → 0<f i) ∧ (∀ i, Inside h i → f i≤h ∧ f (f i)<f (i+1))
def Fits (f : Nat → Nat) (h : Nat) : Prop :=
  (∀ i, Inside h i → f i=i) ∧ h≤f h
def Exact (f : Nat → Nat) (h : Nat) : Prop := ∀ i, InRange h i → f i=i
def Infinite (f : Nat → Nat) : Prop :=
  (∀ n, 0<f n) ∧ (∀ n, 0<n → f (f n)<f (n+1))
def Extends (f : Nat → Nat) (h : Nat) : Prop :=
  ∃ g, Infinite g ∧ ∀ i, InRange h i → f i=g i

theorem graph_total (f : Nat → Nat) (h : Nat) : Total (GraphOf f) h :=
  fun i _ => ⟨f i,rfl⟩

theorem graph_test (f : Nat → Nat) (h : Nat) : Observed f h ↔ Protocol (GraphOf f) h := by
  unfold Protocol GraphOf
  constructor
  · intro a
    refine ⟨fun i j s e => Nat.lt_of_lt_of_eq (a.1 i s) e,
      fun i j s e => Nat.le_trans (Nat.le_of_eq e.symm) (a.2 i s).1,?_⟩
    intro i j k u s x y z
    rw [←y,←x,←z]
    exact (a.2 i s).2
  · intro a
    exact ⟨fun i s => a.1 i (f i) s rfl,
      fun i s => ⟨a.2.1 _ _ s rfl,a.2.2 i (f i) (f (f i)) (f (i+1)) s rfl rfl rfl⟩⟩

theorem observed_iff (f : Nat → Nat) (h : Nat) : Observed f h ↔ Fits f h := by
  apply (graph_test f h).trans
  apply (finite_rigidity (graph_total f h)).trans
  unfold Fixed GraphOf
  constructor
  · intro a
    refine ⟨fun i s => (a.1 i _ s rfl).symm,?_⟩
    cases Nat.eq_zero_or_pos h with
    | inl e => rw [e];exact Nat.zero_le _
    | inr e => exact a.2 _ e rfl
  · intro a
    exact ⟨fun i _ s e => (a.1 i s).symm.trans e,
      fun _ _ e => Nat.le_trans a.2 (Nat.le_of_eq e)⟩

def identity (n : Nat) := if n=0 then 1 else n

theorem identity_ok (n : Nat) (pos : 0<n) : identity n=n := by
  unfold identity
  split
  next e => exact False.elim (Nat.ne_of_gt pos e)
  next => rfl

theorem infinite_identity : Infinite identity := by
  constructor
  · intro n
    cases Nat.eq_zero_or_pos n with
    | inl e => rw [e];exact Nat.lt_succ_self _
    | inr e => rw [identity_ok n e];exact e
  · intro n pos
    rw [identity_ok n pos,identity_ok n pos,identity_ok _ (Nat.zero_lt_succ _)]
    exact Nat.lt_succ_self _

theorem witness :
    (∀ n, 0<identity n) ∧ (∀ n, 0<n → identity (identity n)<identity (n+1)) ∧
    0<(1:Nat) ∧ identity 1=1 :=
  ⟨infinite_identity.1,infinite_identity.2,Nat.zero_lt_succ _,
    imo_1977_p6 identity infinite_identity.1 infinite_identity.2 1 (Nat.zero_lt_succ _)⟩

theorem infinite_iff (f : Nat → Nat) :
    Infinite f ↔ 0<f 0 ∧ ∀ i, 0<i → f i=i := by
  constructor
  · intro p
    exact ⟨p.1 0,imo_1977_p6 f p.1 p.2⟩
  · intro p
    constructor
    · intro i
      cases Nat.eq_zero_or_pos i with
      | inl e => rw [e];exact p.1
      | inr e => rw [p.2 _ e];exact e
    · intro i pos
      rw [p.2 i pos,p.2 i pos,p.2 _ (Nat.zero_lt_succ _)]
      exact Nat.lt_succ_self _

theorem extends_iff (f : Nat → Nat) (h : Nat) : Extends f h ↔ Exact f h := by
  constructor
  · rintro ⟨g,p,a⟩ i s
    exact (a i s).trans (((infinite_iff g).mp p).2 _ s.1)
  · intro e
    exact ⟨identity,infinite_identity,fun i s => (e i s).trans (identity_ok i s.1).symm⟩

theorem exact_implies {f : Nat → Nat} {h : Nat} (e : Exact f h) : Observed f h := by
  apply (observed_iff _ _).mpr
  refine ⟨fun i s => e i ⟨s.1,Nat.le_of_lt s.2⟩,?_⟩
  cases Nat.eq_zero_or_pos h with
  | inl eq => rw [eq];exact Nat.zero_le _
  | inr p => exact Nat.le_of_eq (e _ ⟨p,Nat.le_refl _⟩).symm

theorem observed_succ (f : Nat → Nat) (n : Nat) :
    Observed f (n+1) ↔ Exact f n ∧ n+1≤f (n+1) := by
  apply (observed_iff _ _).trans
  exact ⟨fun a => ⟨fun i s => a.1 _ ⟨s.1,Nat.lt_succ_of_le s.2⟩,a.2⟩,
         fun a => ⟨fun i s => a.1 _ ⟨s.1,Nat.le_of_lt_succ s.2⟩,a.2⟩⟩

theorem exact_succ (f : Nat → Nat) (n : Nat) :
    Exact f (n+1) ↔ Exact f n ∧ f (n+1)=n+1 := by
  constructor
  · intro a
    exact ⟨fun i s => a i ⟨s.1,Nat.le_trans s.2 (Nat.le_succ n)⟩,
           a _ ⟨Nat.zero_lt_succ _,Nat.le_refl _⟩⟩
  · rintro ⟨a,b⟩ i s
    cases Nat.eq_or_lt_of_le s.2 with
    | inl e => rw [e];exact b
    | inr e => exact a _ ⟨s.1,Nat.le_of_lt_succ e⟩

theorem continuation (f : Nat → Nat) (n : Nat) :
    Extends f n ↔ ∃ g, Observed g (n+1) ∧ ∀ i, InRange n i → g i=f i := by
  apply (extends_iff f n).trans
  constructor
  · intro e
    exact ⟨identity,exact_implies (fun i s => identity_ok i s.1),
      fun i s => (identity_ok i s.1).trans (e i s).symm⟩
  · rintro ⟨g,gok,p⟩ i s
    exact (p i s).symm.trans (((observed_succ g n).mp gok).1 i s)

end OrderedMonitor

namespace OrderedMonitor

abbrev Box := Nat × Nat
abbrev Tape := Nat → Box

def Between (p : Box) (v : Nat) := p.1≤v ∧ v≤p.2
def Readings (input : Tape) (h : Nat) (f : Nat → Nat) : Prop :=
  ∀ i, InRange h i → Between (input i) (f i)
def Realizable (input : Tape) (h : Nat) : Prop := ∃ f, Readings input h f

/- Universal tests are non-vacuous, even when a bound pair is malformed. -/
def Evidence : Nat → Tape → Nat → ((Nat → Nat) → Prop) → Prop
  | 0,input,h,P => ∃ f, Readings input h f ∧ P f
  | _+1,input,h,P => Realizable input h ∧ ∀ f, Readings input h f → P f

def Possible (d : Nat) (input : Tape) (h : Nat) :=
  Evidence d input h (fun f => Observed f h)
def Persistent (d : Nat) (input : Tape) (h : Nat) :=
  Evidence d input h (fun f => Extends f h)
def Single : Nat → Nat → Box → Prop
  | 0,i,p => Between p i
  | _+1,i,p => p.1=i ∧ p.2=i
def Terminal : Nat → Nat → Box → Prop
  | 0,i,p => p.1≤p.2 ∧ i≤p.2
  | _+1,i,p => p.1≤p.2 ∧ i≤p.1

def Clean (d : Nat) (input : Tape) (h : Nat) :=
  ∀ i, InRange h i → Single d i (input i)

theorem low_reading {input : Tape} {h : Nat} (a : Realizable input h) :
    Readings input h (fun i => (input i).1) := by
  obtain ⟨f,e⟩:=a
  exact fun i s => ⟨Nat.le_refl _,Nat.le_trans (e i s).1 (e i s).2⟩

theorem upper_reading {input : Tape} {h : Nat} (a : Realizable input h) :
    Readings input h (fun i => (input i).2) := by
  obtain ⟨f,e⟩:=a
  exact fun i s => ⟨Nat.le_trans (e i s).1 (e i s).2,Nat.le_refl _⟩

theorem choice_forced {i d v : Nat} {p : Box} (one : Single (d+1) i p)
    (read : Between p v) : v=i := by
  obtain ⟨a,b⟩:=read
  change p.1=i ∧ p.2=i at one
  rw [one.1] at a
  rw [one.2] at b
  exact Nat.le_antisymm b a

theorem contains_index {i d : Nat} {p : Box} (one : Single d i p) : Between p i := by
  cases d with
  | zero => exact one
  | succ d =>
    change p.1=i ∧ p.2=i at one
    exact ⟨Nat.le_of_eq one.1,Nat.le_of_eq one.2.symm⟩

theorem persists (d : Nat) (a : Tape) (n : Nat) :
    Persistent d a n ↔ Clean d a n := by
  cases d with
  | zero =>
    constructor
    · rintro ⟨f,r,e⟩ i s
      have v:=r i s
      rw [((extends_iff f n).mp e) _ s] at v
      exact v
    · intro c
      exact ⟨id,c,(extends_iff id n).mpr (fun _ _ => rfl)⟩
  | succ d =>
    constructor
    · rintro ⟨t,u⟩ i s
      exact ⟨((extends_iff _ _).mp (u _ (low_reading t))) i s,
             ((extends_iff _ _).mp (u _ (upper_reading t))) i s⟩
    · intro c
      refine ⟨⟨id,fun i s => contains_index (c i s)⟩,?_⟩
      intro f r
      exact (extends_iff _ _).mpr (fun i s => choice_forced (c i s) (r i s))

theorem sample_end {n d : Nat} {a : Tape} (clean : Clean d a n)
    (yes : Terminal d (n+1) (a (n+1))) :
    ∃ f, Readings a (n+1) f ∧ Observed f (n+1) := by
  have terminal : (a (n+1)).1≤(a (n+1)).2 ∧ n+1≤(a (n+1)).2 := by
    cases d with
    | zero => exact yes
    | succ k =>
      change _≤_ ∧ _≤_ at yes
      exact ⟨yes.1,Nat.le_trans yes.2 yes.1⟩
  let f (i : Nat) := if i=n+1 then (a i).2 else i
  have prior (i : Nat) (s : InRange n i) : f i=i := by
    unfold f
    split
    next e => exact False.elim (Nat.not_le_of_lt (Nat.lt_succ_self _) (e ▸ s.2))
    next => rfl
  have top : f (n+1)=(a (n+1)).2 := by unfold f;split; rfl; contradiction
  refine ⟨f,?_,(observed_succ _ _).mpr ⟨prior,by rw [top];exact terminal.2⟩⟩
  intro i s
  cases Nat.eq_or_lt_of_le s.2 with
  | inl e =>
    rw [e,top]
    exact ⟨terminal.1,Nat.le_refl _⟩
  | inr e =>
    have inside : InRange n i := ⟨s.1,Nat.le_of_lt_succ e⟩
    rw [prior _ inside];exact contains_index (clean i inside)

theorem allowed (d : Nat) (a : Tape) (n : Nat) :
    Possible d a (n+1) ↔ Clean d a n ∧ Terminal d (n+1) (a (n+1)) := by
  have prior (i : Nat) (s : InRange n i) : InRange (n+1) i :=
    ⟨s.1,Nat.le_trans s.2 (Nat.le_succ _)⟩
  have endpt : InRange (n+1) (n+1) := ⟨Nat.zero_lt_succ _,Nat.le_refl _⟩
  cases d with
  | zero =>
    constructor
    · rintro ⟨f,r,e⟩
      obtain ⟨p,h⟩:=(observed_succ _ _).mp e
      have m:=r (n+1) endpt
      refine ⟨?_,Nat.le_trans m.1 m.2,Nat.le_trans h m.2⟩
      intro i s
      have v:=r i (prior i s)
      rw [p i s] at v;exact v
    · exact fun ⟨c,t⟩ => sample_end c t
  | succ d =>
    constructor
    · rintro ⟨r,p⟩
      have x:=(observed_succ _ _).mp (p _ (low_reading r))
      have y:=(observed_succ _ _).mp (p _ (upper_reading r))
      exact ⟨fun i s => ⟨x.1 _ s,y.1 _ s⟩,(low_reading r _ endpt).2,x.2⟩
    · rintro ⟨c,t⟩
      obtain ⟨f,r,_⟩:=sample_end c t
      refine ⟨⟨f,r⟩,?_⟩
      intro g u
      apply (observed_succ _ _).mpr
      exact ⟨fun i s => choice_forced (c i s) (u i (prior i s)),
        Nat.le_trans t.2 (u _ endpt).1⟩

theorem clean_start (d : Nat) (a : Tape) : Clean d a 0 :=
  fun _ s => False.elim (Nat.not_lt_of_ge s.2 s.1)

theorem first_observation (d : Nat) (a : Tape) : Possible d a 0 := by
  have reading : Readings a 0 id := fun _ s => False.elim (Nat.not_lt_of_ge s.2 s.1)
  have visible (f : Nat → Nat) : Observed f 0 :=
    exact_implies (fun _ s => False.elim (Nat.not_lt_of_ge s.2 s.1))
  cases d with
  | zero => exact ⟨id,reading,visible _⟩
  | succ _ => exact ⟨⟨id,reading⟩, fun _ _ => visible _⟩

theorem clean_next (d : Nat) (a : Tape) (n : Nat) :
    Clean d a (n+1) ↔ Clean d a n ∧ Single d (n+1) (a (n+1)) := by
  constructor
  · intro c
    exact ⟨fun i s => c i ⟨s.1,Nat.le_trans s.2 (Nat.le_succ _)⟩,
           c _ ⟨Nat.zero_lt_succ _,Nat.le_refl _⟩⟩
  · rintro ⟨c,s⟩ i bound
    cases Nat.eq_or_lt_of_le bound.2 with
    | inl e => rw [e];exact s
    | inr l => exact c i ⟨bound.1,Nat.le_of_lt_succ l⟩

end OrderedMonitor

namespace OrderedMonitor

instance singleTest (d i : Nat) (p : Box) : Decidable (Single d i p) := by
  cases d with
  | zero => exact inferInstanceAs (Decidable (p.1≤i ∧ i≤p.2))
  | succ _ => exact inferInstanceAs (Decidable (p.1=i ∧ p.2=i))

instance terminalTest (d i : Nat) (p : Box) : Decidable (Terminal d i p) := by
  cases d with
  | zero => exact inferInstanceAs (Decidable (p.1≤p.2 ∧ i≤p.2))
  | succ _ => exact inferInstanceAs (Decidable (p.1≤p.2 ∧ i≤p.1))

theorem terminal_of_single {d i : Nat} {p : Box} (e : Single d i p) :
    Terminal d i p := by
  cases d with
  | zero =>
    have a:=contains_index e
    exact ⟨Nat.le_trans a.1 a.2,a.2⟩
  | succ d =>
    change p.1=i ∧ p.2=i at e
    exact ⟨Nat.le_of_eq (e.1.trans e.2.symm),Nat.le_of_eq e.1.symm⟩

theorem terminal_le {d i : Nat} {p : Box} (e : Terminal d i p) : i≤p.2 := by
  cases d with
  | zero => exact e.2
  | succ d => exact Nat.le_trans e.2 e.1

theorem yes {P : Prop} [dec : Decidable P] {α : Type} {a b : α} (e : P) :
    (if P then a else b)=a := by
  cases dec with | isTrue _ => rfl | isFalse k => exact False.elim (k e)

theorem no {P : Prop} [dec : Decidable P] {α : Type} {a b : α} (e : ¬P) :
    (if P then a else b)=b := by
  cases dec with | isTrue k => exact False.elim (e k) | isFalse _ => rfl

theorem plus_cancel {a b : Nat} (c : Nat) (h : c+a=c+b) : a=b := by
  rw [Nat.add_comm c a,Nat.add_comm c b] at h
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.succ.inj h)

theorem put {a b : Nat} (e : a≤b) : a+(b-a)=b :=
  (Nat.add_comm a _).trans (WordRecoveryBasis.putBack e)

def leftover (m s : Nat) := m+2-s
def tick (m d s : Nat) (p : Box) :=
  if s<m then
    if Single d (s+1) p then s+1 else if Terminal d (s+1) p then m+1 else m+2
  else m+2
def debit (m d s : Nat) (p : Box) :=
  if s<m then
    if Single d (s+1) p then 1 else if Terminal d (s+1) p then m+1-s else leftover m s
  else leftover m s

def Balance (m d s : Nat) (p : Box) (y : Nat) : Prop :=
  y≤m+2 ∧ debit m d s p+leftover m y=leftover m s

theorem tick_bound (m d s : Nat) (p : Box) : tick m d s p≤m+2 := by
  unfold tick
  split
  next a =>
    split
    next => exact Nat.le_trans a (Nat.le_succ_of_le (Nat.le_succ _))
    next => split;exact Nat.le_succ _;exact Nat.le_refl _
  next => exact Nat.le_refl _

theorem movement {m d s : Nat} (p : Box) (w : s≤m+2) :
    s+debit m d s p=tick m d s p := by
  unfold tick debit leftover
  by_cases a : s<m
  · rw [yes a,yes a]
    by_cases b : Single d (s+1) p
    · rw [yes b,yes b]
    · rw [no b,no b]
      by_cases c : Terminal d (s+1) p
      · rw [yes c,yes c];exact put (Nat.le_succ_of_le (Nat.le_of_lt a))
      · rw [no c,no c];exact put w
  · rw [no a,no a];exact put w

theorem balance_of_tick {m d s : Nat} (w : s≤m+2) (p : Box) :
    Balance m d s p (tick m d s p) := by
  have t:=tick_bound m d s p
  refine ⟨t,?_⟩
  apply plus_cancel s
  rw [←Nat.add_assoc,movement p w]
  exact (put t).trans (put w).symm

theorem recovered {m d s y : Nat} {p : Box} (w : s≤m+2) (b : Balance m d s p y) :
    y=s+debit m d s p := by
  have e : s+debit m d s p+leftover m y=m+2 := by
    rw [Nat.add_assoc,b.2]
    exact put w
  apply plus_cancel (leftover m y)
  rw [Nat.add_comm (leftover m y) y,Nat.add_comm (leftover m y) (s+_)]
  exact (put b.1).trans e.symm

theorem balance_iff {m d s : Nat} (w : s≤m+2) (p : Box) (y : Nat) :
    Balance m d s p y ↔ y=tick m d s p := by
  constructor
  · intro a;exact (recovered w a).trans (movement p w)
  · intro a;rw [a];exact balance_of_tick w p

theorem debit_bound {m d s : Nat} (w : s≤m+2) (p : Box) :
    debit m d s p≤leftover m s := by
  have h:=Nat.le_add_right (debit m d s p) (leftover m (tick m d s p))
  rw [(balance_of_tick w p).2] at h
  exact h

def course (m d s : Nat) (a : Tape) : Nat → Nat
  | 0 => s
  | n+1 => tick m d (course m d s a n) (a (n+1))

def cost (m d s : Nat) (a : Tape) : Nat → Nat
  | 0 => 0
  | n+1 => cost m d s a n+debit m d (course m d s a n) (a (n+1))

theorem course_bound {m s : Nat} (w : s≤m+2) (d : Nat) (a : Tape) (n : Nat) :
    course m d s a n≤m+2 := by
  cases n with
  | zero => exact w
  | succ _ => exact tick_bound _ _ _ _

theorem capacity {m s : Nat} (w : s≤m+2) (d : Nat) (a : Tape) (n : Nat) :
    cost m d s a n+leftover m (course m d s a n)=leftover m s := by
  induction n with
  | zero => exact Nat.zero_add _
  | succ n ih =>
    rw [cost,course,Nat.add_assoc,(balance_of_tick (course_bound w _ _ n) _).2]
    exact ih

theorem trajectory_iff {m s : Nat} (w : s≤m+2) (d : Nat) (a : Tape) (r : Nat → Nat) :
    (r 0=s ∧ ∀ n, Balance m d (r n) (a (n+1)) (r (n+1))) ↔
      ∀ n, r n=course m d s a n := by
  constructor
  · rintro ⟨start,step⟩ n
    induction n with
    | zero => exact start
    | succ n ih =>
      have b:=step n
      rw [ih] at b
      exact (balance_iff (course_bound w d a n) _ _).mp b
  · intro e
    refine ⟨e 0,?_⟩
    intro n
    rw [e n,e (n+1)]
    exact balance_of_tick (course_bound w d a n) _

end OrderedMonitor

namespace OrderedMonitor

def Bounded (m : Nat) (a : Tape) := ∀ n, (a n).2≤m
def phase (m s : Nat) : Nat := if s≤m then 0 else if s=m+1 then 1 else 2
def Classifies (d : Nat) (a : Tape) (n b : Nat) : Prop :=
  b≤2 ∧ (b=0 ↔ Persistent d a n) ∧ (b≤1 ↔ Possible d a n)

theorem clean_bound {m n d : Nat} {a : Tape} (lim : Bounded m a) (c : Clean d a n) :
    n≤m := by
  cases Nat.eq_zero_or_pos n with
  | inl e => rw [e];exact Nat.zero_le _
  | inr e => exact Nat.le_trans (contains_index (c n ⟨e,Nat.le_refl _⟩)).2 (lim n)

theorem tick_exact {m d s : Nat} {p : Box} (b : tick m d s p≤m) :
    s<m ∧ Single d (s+1) p ∧ tick m d s p=s+1 := by
  have hn : ¬m+2≤m :=
    fun e => Nat.not_succ_le_self m (Nat.le_trans (Nat.le_succ _) e)
  unfold tick at b ⊢
  by_cases a : s<m
  · rw [yes a] at b ⊢
    by_cases c : Single d (s+1) p
    · rw [yes c];exact ⟨a,c,rfl⟩
    · rw [no c] at b
      split at b
      next => exact False.elim (Nat.not_succ_le_self m b)
      next => exact False.elim (hn b)
  · rw [no a] at b;exact False.elim (hn b)

theorem tick_open (m d s : Nat) (p : Box) :
    tick m d s p≤m+1 ↔ s<m ∧ Terminal d (s+1) p := by
  unfold tick
  by_cases a : s<m
  · rw [yes a]
    by_cases c : Single d (s+1) p
    · rw [yes c]
      exact ⟨fun _ => ⟨a,terminal_of_single c⟩,fun _ => Nat.le_succ_of_le a⟩
    · rw [no c]
      by_cases e : Terminal d (s+1) p
      · rw [yes e]
        exact ⟨fun _ => ⟨a,e⟩,fun _ => Nat.le_refl _⟩
      · rw [no e]
        exact ⟨fun b => False.elim (Nat.not_succ_le_self _ b),
          fun b => False.elim (e b.2)⟩
  · rw [no a]
    exact ⟨fun b => False.elim (Nat.not_succ_le_self _ b),
          fun b => False.elim (a b.1)⟩

theorem proper_line (m : Nat) (a : Tape) (d n : Nat)
    (b : course m d 0 a n≤m) : Clean d a n ∧ course m d 0 a n=n := by
  induction n with
  | zero => exact ⟨clean_start d a,rfl⟩
  | succ n ih =>
    rw [course] at b ⊢
    obtain ⟨e,c,u⟩:=tick_exact b
    obtain ⟨p,v⟩:=ih (Nat.le_of_lt e)
    rw [v] at c
    exact ⟨(clean_next _ _ _).mpr ⟨p,c⟩,u.trans (congrArg Nat.succ v)⟩

theorem proper_value {m : Nat} {a : Tape} (lim : Bounded m a) (d n : Nat)
    (e : Clean d a n) : course m d 0 a n=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have inside : n<m:=clean_bound lim e
    obtain ⟨before,now⟩:=(clean_next _ _ _).mp e
    rw [course,ih before,tick,yes inside,yes now]

theorem class_live {m : Nat} {a : Tape} (lim : Bounded m a) (d n : Nat) :
    course m d 0 a n≤m ↔ Persistent d a n :=
  ⟨fun b => (persists d a n).mpr (proper_line _ _ _ _ b).1,
   fun e => Nat.le_trans (Nat.le_of_eq (proper_value lim d n ((persists _ _ _).mp e)))
     (clean_bound lim ((persists _ _ _).mp e))⟩

theorem class_open {m : Nat} {a : Tape} (lim : Bounded m a) (d n : Nat) :
    course m d 0 a n≤m+1 ↔ Possible d a n := by
  cases n with
  | zero => exact ⟨fun _ => first_observation _ _,fun _ => Nat.zero_le _⟩
  | succ n =>
    rw [course]
    apply (tick_open _ _ _ _).trans
    apply Iff.trans _ (allowed d a n).symm
    constructor
    · rintro ⟨b,t⟩
      obtain ⟨c,e⟩:=proper_line _ _ _ _ (Nat.le_of_lt b)
      rw [e] at t
      exact ⟨c,t⟩
    · rintro ⟨c,t⟩
      rw [proper_value lim d n c]
      exact ⟨Nat.le_trans (terminal_le t) (lim _),t⟩

theorem phase_info (m s : Nat) :
    phase m s≤2 ∧ (phase m s=0 ↔ s≤m) ∧ (phase m s≤1 ↔ s≤m+1) := by
  unfold phase
  by_cases b : s≤m
  · rw [yes b]
    exact ⟨Nat.zero_le _,⟨fun _ => b,fun _ => rfl⟩,
      ⟨fun _ => Nat.le_succ_of_le b,fun _ => Nat.zero_le _⟩⟩
  · rw [no b]
    by_cases e : s=m+1
    · rw [yes e]
      exact ⟨by decide,
        ⟨fun h => False.elim ((by decide : (1:Nat)≠0) h),fun h => False.elim (b h)⟩,
        ⟨fun _ => Nat.le_of_eq e,fun _ => Nat.le_refl _⟩⟩
    · rw [no e]
      have f : ¬s≤m+1 :=
        fun h => e (Nat.le_antisymm h (Nat.lt_of_not_ge b))
      exact ⟨Nat.le_refl _,
        ⟨fun h => False.elim ((by decide : (2:Nat)≠0) h),fun h => False.elim (b h)⟩,
        ⟨fun h => False.elim (Nat.not_succ_le_self _ h),fun h => False.elim (f h)⟩⟩

theorem possible_signal {m : Nat} {a : Tape} (lim : Bounded m a) (d n : Nat) :
    Classifies d a n (phase m (course m d 0 a n)) := by
  obtain ⟨v,x,y⟩:=phase_info m (course m d 0 a n)
  exact ⟨v,x.trans (class_live lim d n),y.trans (class_open lim d n)⟩

theorem after_capacity {m n : Nat} {a : Tape} (lim : Bounded m a) (d : Nat) (h : m<n) :
    ¬Possible d a n := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n =>
    intro p
    exact Nat.not_le_of_lt h (Nat.le_trans (terminal_le ((allowed _ _ _).mp p).2) (lim _))

theorem terminal_inheritance {m d n : Nat} {a : Tape} (lim : Bounded m a)
    (p : Possible d a (n+1)) :
    Persistent d a n ∧ n+1≤m :=
  ⟨(persists _ _ _).mpr ((allowed _ _ _).mp p).1,
   Nat.le_trans (terminal_le ((allowed _ _ _).mp p).2) (lim _)⟩

end OrderedMonitor

namespace OrderedMonitor

abbrev Step := Nat → Box → Nat
def run (f : Step) (x : Nat) (a : Tape) : Nat → Nat
  | 0 => x
  | n+1 => f (run f x a n) (a (n+1))

/- The clock is hidden. Only states actually produced from reset are bounded. -/
def Recognizes (m d q : Nat) (f : Step) (x : Nat) (read : Nat → Nat) : Prop :=
  ∀ a, Bounded m a → ∀ n, run f x a n<q ∧ Classifies d a n (read (run f x a n))
def Enough (m d q : Nat) : Prop := ∃ f x read, Recognizes m d q f x read

theorem turnstile (m d : Nat) (a : Tape) (n : Nat) :
    run (tick m d) 0 a n=course m d 0 a n := by
  induction n with
  | zero => rfl
  | succ i ih => exact congrArg (fun s => tick m d s (a (i+1))) ih

theorem sufficient {m d q : Nat} (c : m+3≤q) : Enough m d q := by
  refine ⟨tick m d,0,phase m,?_⟩
  intro a lim n
  rw [turnstile]
  exact ⟨Nat.lt_of_le_of_lt (course_bound (Nat.zero_le _) _ _ _) c,possible_signal lim _ _⟩

def sequence (i v : Nat) : Tape := fun n => if n≤i then (n,n) else (v,v)
def fresh (f : Step) (x i : Nat) := run f x (sequence i 0) i

theorem seq_limit {m i v : Nat} (a : i≤m) (b : v≤m) :
    Bounded m (sequence i v) := by
  intro n
  unfold sequence
  split
  next e => exact Nat.le_trans e a
  next => exact b

theorem seq_clean (i v d : Nat) : Clean d (sequence i v) i := by
  intro j s
  rw [sequence,yes s.2]
  cases d with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ _ => exact ⟨rfl,rfl⟩

theorem seq_tail (i v : Nat) : sequence i v (i+1)=(v,v) := by
  rw [sequence,no (Nat.not_succ_le_self i)]

theorem seq_fit (i v d : Nat) :
    Persistent d (sequence i v) (i+1) ↔ i+1=v := by
  apply (persists _ _ _).trans
  apply (clean_next _ _ _).trans
  rw [seq_tail]
  constructor
  · intro p
    have e:=contains_index p.2
    exact Nat.le_antisymm e.2 e.1
  · intro e
    rw [←e]
    refine ⟨seq_clean _ _ _,?_⟩
    cases d with
    | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    | succ _ => exact ⟨rfl,rfl⟩

theorem seq_open (i v d : Nat) :
    Possible d (sequence i v) (i+1) ↔ i+1≤v := by
  apply (allowed _ _ _).trans
  rw [seq_tail]
  constructor
  · intro p;exact terminal_le p.2
  · intro e
    refine ⟨seq_clean _ _ _,?_⟩
    cases d with
    | zero => exact ⟨Nat.le_refl _,e⟩
    | succ _ => exact ⟨Nat.le_refl _,e⟩

theorem same_prefix (f : Step) (x i v n : Nat) (le : n≤i) :
    run f x (sequence i v) n=run f x (sequence i 0) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,run,ih (Nat.le_trans (Nat.le_succ _) le)]
    rw [show sequence i v (n+1)=(n+1,n+1) by rw [sequence,yes le],
        show sequence i 0 (n+1)=(n+1,n+1) by rw [sequence,yes le]]

theorem next_sample (f : Step) (x i v : Nat) :
    run f x (sequence i v) (i+1)=f (fresh f x i) (v,v) := by
  rw [run,seq_tail,same_prefix _ _ _ _ _ (Nat.le_refl _)]
  rfl

theorem distinguish {m d q x i j : Nat} {f : Step} {read : Nat → Nat}
    (c : Recognizes m d q f x read) (l : i<j) (b : j≤m) :
    fresh f x i≠fresh f x j := by
  intro e
  have v : i+1≤m:=Nat.le_trans l b
  have a:=(c _ (seq_limit (Nat.le_of_lt v) v) (i+1)).2.2.1
  have t:=(c _ (seq_limit b v) (j+1)).2.2.1
  have r:=a.mpr ((seq_fit _ _ _).mpr rfl)
  rw [next_sample,e,←next_sample f x j (i+1)] at r
  exact Nat.ne_of_gt l (Nat.succ.inj ((seq_fit _ _ _).mp (t.mp r)))

def index (m : Nat) (f : Step) (x i : Nat) :=
  if i≤m then fresh f x i
  else if i=m+1 then run f x (sequence 0 2) 1 else run f x (sequence 0 0) 1

theorem phase_history {m d q x : Nat} {f : Step} {read : Nat → Nat}
    (c : Recognizes m d q f x read) (p : 2≤m) (i : Nat) :
    index m f x i<q ∧ read (index m f x i)=phase m i := by
  unfold index phase
  by_cases l : i≤m
  · rw [yes l,yes l]
    have h:=c _ (seq_limit l (Nat.zero_le _)) i
    exact ⟨h.1,h.2.2.1.mpr ((persists _ _ _).mpr (seq_clean _ _ _))⟩
  · rw [no l,no l]
    by_cases v : i=m+1
    · rw [yes v,yes v]
      have h:=c _ (seq_limit (Nat.zero_le _) p) 1
      have lo : read (run f x (sequence 0 2) 1)≠0 :=
        mt (h.2.2.1.mp) (mt (seq_fit _ _ _).mp (by decide))
      exact ⟨h.1,Nat.le_antisymm (h.2.2.2.mpr ((seq_open _ _ _).mpr (by decide)))
        (Nat.pos_of_ne_zero lo)⟩
    · rw [no v,no v]
      have h:=c _ (seq_limit (Nat.zero_le _) (Nat.zero_le _)) 1
      have lo : ¬ read (run f x (sequence 0 0) 1)≤1 :=
        mt (h.2.2.2.mp) (mt (seq_open _ _ _).mp (by decide))
      exact ⟨h.1,Nat.le_antisymm h.2.1 (Nat.lt_of_not_ge lo)⟩

theorem two_tail {m i j : Nat} (bi : i≤m+2) (bj : j≤m+2)
    (lo : ¬i≤m) (eq : phase m i=phase m j) : i=j := by
  have a:=phase_info m i
  have b:=phase_info m j
  have nt : ¬j≤m:=fun l => lo (a.2.1.mp (eq.trans (b.2.1.mpr l)))
  by_cases x : i≤m+1
  · have y:=b.2.2.mp (eq ▸ a.2.2.mpr x)
    exact (Nat.le_antisymm x (Nat.lt_of_not_ge lo)).trans
      (Nat.le_antisymm y (Nat.lt_of_not_ge nt)).symm
  · have y : ¬ j≤m+1:=fun e => x (a.2.2.mp (eq.symm ▸ b.2.2.mpr e))
    exact (Nat.le_antisymm bi (Nat.lt_of_not_ge x)).trans
      (Nat.le_antisymm bj (Nat.lt_of_not_ge y)).symm

theorem distinct_states {m d q x : Nat} {f : Step} {read : Nat → Nat}
    (c : Recognizes m d q f x read) (p : 2≤m) (i j : Nat)
    (hi : i≤m+2) (hj : j≤m+2) (e : index m f x i=index m f x j) : i=j := by
  have a := (phase_history c p i).2
  have b := (phase_history c p j).2
  have eq:=a.symm.trans ((congrArg read e).trans b)
  by_cases l : i≤m
  · have v:=(phase_info m j).2.1.mp (eq.symm.trans ((phase_info _ _).2.1.mpr l))
    rw [index,index,yes l,yes v] at e
    exact Nat.le_antisymm (Nat.le_of_not_gt (fun k => distinguish c k l e.symm))
      (Nat.le_of_not_gt (fun k => distinguish c k v e))
  · exact two_tail hi hj l eq

theorem minimum {m d q : Nat} (p : 2≤m) : Enough m d q ↔ m+3≤q := by
  refine ⟨?_,sufficient⟩
  rintro ⟨f,x,read,c⟩
  apply Nat.lt_of_not_ge
  intro bad
  exact CompositeFoundation.GeneralArithmetic.pigeonhole_no_injection q (index m f x)
    (fun i _ => (phase_history c p i).1)
    (fun i j a b => distinct_states c p i j (Nat.le_trans a bad) (Nat.le_trans b bad))

end OrderedMonitor

namespace OrderedMonitor

abbrev Driven := Nat → Nat → Box → Nat
def play (f : Driven) (x : Nat) (a : Tape) : Nat → Nat
  | 0 => x
  | n+1 => f n (play f x a n) (a (n+1))

def WithClock (m d q : Nat) :=
  ∃ (f : Driven) (x : Nat) (read : Nat → Nat → Nat),
    ∀ a, Bounded m a → ∀ n, play f x a n<q ∧ Classifies d a n (read n (play f x a n))

def pulse (m d n b : Nat) (p : Box) : Nat :=
  phase m (tick m d (if b=0 then n else m+2) p)

theorem synchronize (m : Nat) (a : Tape) (d n : Nat) :
    play (pulse m d) 0 a n=phase m (course m d 0 a n) := by
  induction n with
  | zero =>
    rw [play,course,phase,yes (Nat.zero_le _)]
  | succ n ih =>
    rw [play,course,pulse,ih]
    by_cases h : course m d 0 a n≤m
    · have e:=(proper_line m a d n h).2
      rw [yes ((phase_info _ _).2.1.mpr h),e]
    · have k : ¬course m d 0 a n<m:=mt Nat.le_of_lt h
      rw [no (mt (phase_info _ _).2.1.mp h),tick,tick,
          no k,no (Nat.not_lt_of_ge (Nat.le_succ_of_le (Nat.le_succ _)))]

theorem driven_upper {m d q : Nat} (cap : 3≤q) : WithClock m d q := by
  refine ⟨pulse m d,0,fun _ b => b,?_⟩
  intro a lim n
  rw [synchronize m a]
  have claim:=possible_signal lim d n
  exact ⟨Nat.lt_of_le_of_lt claim.1 cap,claim⟩

theorem separate_three {i j b d : Nat} (l : i<j) (r : j≤2)
    (x : Classifies d (sequence 0 i) 1 b)
    (y : Classifies d (sequence 0 j) 1 b) : False := by
  have jp : 1≤j:=Nat.lt_of_le_of_lt (Nat.zero_le _) l
  have ok := y.2.2.mpr ((seq_open 0 j d).mpr jp)
  have ip : 1≤i:=(seq_open 0 i d).mp (x.2.2.mp ok)
  have e : 1=i:=Nat.le_antisymm ip (Nat.le_of_succ_le_succ (Nat.le_trans l r))
  have b0:=x.2.1.mpr ((seq_fit 0 i d).mpr e)
  exact Nat.ne_of_lt l (e.symm.trans ((seq_fit 0 j d).mp (y.2.1.mp b0)))

theorem driven_minimum {m d q : Nat} (p : 2≤m) : WithClock m d q ↔ 3≤q := by
  refine ⟨?_,driven_upper⟩
  rintro ⟨f,x,read,h⟩
  apply Nat.lt_of_not_ge
  intro small
  let e (v : Nat) := play f x (sequence 0 v) 1
  have ready (v : Nat) (b : v≤q) :
      e v<q ∧ Classifies d (sequence 0 v) 1 (read 1 (e v)) :=
    h _ (seq_limit (Nat.zero_le _) (Nat.le_trans (Nat.le_trans b small) p)) 1
  apply CompositeFoundation.GeneralArithmetic.pigeonhole_no_injection q e
      (fun i a => (ready i a).1)
  intro i j a b t
  have xi:=(ready i a).2
  have yj:=(ready j b).2
  rw [t] at xi
  exact Nat.le_antisymm
    (Nat.le_of_not_gt (fun l => separate_three l (Nat.le_trans a small) yj xi))
    (Nat.le_of_not_gt (fun l => separate_three l (Nat.le_trans b small) xi yj))

def width : Nat := 18446744073709551616
def maxIndex : Nat := 18446744073709551615
def top : UInt64 := 18446744073709551615

theorem record_bits (d : Nat) :
    Enough maxIndex d (2^65) ∧ ¬Enough maxIndex d (2^64) ∧
    WithClock maxIndex d 3 ∧ ¬WithClock maxIndex d 2 :=
  ⟨sufficient (by decide),mt (minimum (by decide)).mp (by decide),
   driven_upper (by decide),mt (driven_minimum (by decide)).mp (by decide)⟩

end OrderedMonitor

namespace OrderedMonitor
abbrev Cell := UInt64 × UInt64
abbrev Inputs := Nat → Cell
def unpack (c : Cell) : Box := (c.1.toNat,c.2.toNat)
def view (a : Inputs) : Tape := fun n => unpack (a n)
def Flag (b : UInt64) (P : Prop) : Prop := (b=1 ↔ P) ∧ (b=0 ∨ b=1)
theorem max_word (x : UInt64) : x.toNat≤maxIndex := Nat.le_of_lt_succ (UInt64.toNat_lt_size x)
theorem upper (a : Inputs) : Bounded maxIndex (view a) := fun i => max_word (a i).2

theorem flag_false {P : Prop} (x : ¬P) : Flag 0 P :=
  ⟨⟨fun h => False.elim ((by decide : (0:UInt64)≠1) h),fun p => False.elim (x p)⟩,Or.inl rfl⟩

theorem flag_true {P : Prop} (x : P) : Flag 1 P :=
  ⟨⟨fun _ => x,fun _ => rfl⟩,Or.inr rfl⟩

theorem single_bit {u p : Prop} [dec : Decidable u] (h : u ↔ p) :
    Flag (if u then 1 else 0) p := by
  cases dec with
  | isTrue t => exact flag_true (h.mp t)
  | isFalse f => exact flag_false (mt h.mpr f)

theorem both_bits {u p g : Prop} [dec : Decidable u] (h : u ↔ p)
    {b : UInt64} (e : Flag b g) : Flag (if u then b else 0) (p ∧ g) := by
  cases dec with
  | isTrue t =>
    exact ⟨⟨fun one => ⟨h.mp t,e.1.mp one⟩,fun a => e.1.mpr a.2⟩,e.2⟩
  | isFalse f => exact flag_false (fun a => f (h.mpr a.1))

theorem combined {x y : UInt64} {p q : Prop} (u : Flag x p) (v : Flag y q) :
    Flag (echoShareWord x y) (p ∧ q) := by
  have back (a : p ∧ q) : echoShareWord x y=1 := by rw [u.1.mpr a.1,v.1.mpr a.2];rfl
  have bad : (0:UInt64)≠1 := by decide
  cases u.2 with
  | inl a =>
    have z : echoShareWord x y=0 := by
      cases v.2 with
      | inl b => rw [a,b];rfl
      | inr b => rw [a,b];rfl
    exact ⟨⟨fun h => False.elim (bad (z.symm.trans h)),back⟩,Or.inl z⟩
  | inr a =>
    cases v.2 with
    | inl b =>
      have z : echoShareWord x y=0 := by rw [a,b];rfl
      exact ⟨⟨fun h => False.elim (bad (z.symm.trans h)),back⟩,Or.inl z⟩
    | inr b =>
      have t:=And.intro (u.1.mp a) (v.1.mp b)
      exact ⟨⟨fun _ => t,back⟩,Or.inr (back t)⟩

theorem cell_flag (h x u v : UInt64) :
    Flag (echoCellWord h x u v) (0<x.toNat ∧ x.toNat≤h.toNat ∧ u.toNat<v.toNat) :=
  both_bits UInt64.lt_iff_toNat_lt
    (both_bits UInt64.le_iff_toNat_le (single_bit UInt64.lt_iff_toNat_lt))

theorem exact_flag (d i l u : UInt64) :
    Flag (echoFitsWord d i l u) (Single d.toNat i.toNat (l.toNat,u.toNat)) := by
  unfold echoFitsWord
  cases e : d.toNat with
  | zero =>
    rw [yes (UInt64.toNat_inj.mp e : d=0)]
    exact both_bits UInt64.le_iff_toNat_le (single_bit UInt64.le_iff_toNat_le)
  | succ k =>
    have ne : d≠0:=fun v => Nat.ne_of_gt (Nat.zero_lt_succ k)
      (e.symm.trans (congrArg UInt64.toNat v))
    rw [no ne]
    exact both_bits UInt64.toNat_inj.symm (single_bit UInt64.toNat_inj.symm)

theorem final_flag (d i l u : UInt64) :
    Flag (echoEndsWord d i l u) (Terminal d.toNat i.toNat (l.toNat,u.toNat)) := by
  unfold echoEndsWord
  cases e : d.toNat with
  | zero =>
    rw [yes (UInt64.toNat_inj.mp e : d=0)]
    exact both_bits UInt64.le_iff_toNat_le (single_bit UInt64.le_iff_toNat_le)
  | succ k =>
    have ne : d≠0:=fun v => Nat.ne_of_gt (Nat.zero_lt_succ k)
      (e.symm.trans (congrArg UInt64.toNat v))
    rw [no ne]
    exact both_bits UInt64.le_iff_toNat_le (single_bit UInt64.le_iff_toNat_le)

theorem unit_word {l : UInt64} (lt : l<top) :
    (l+1).toNat=l.toNat+1 := by
  rw [UInt64.toNat_add]
  exact WordRecoveryBasis.modSmall (show l.toNat+1<width from
    Nat.succ_lt_succ (UInt64.lt_iff_toNat_lt.mp lt))

theorem exact_after {l : UInt64} (lt : l<top) (d a b : UInt64) :
    echoFitsWord d (l+1) a b=1 ↔ Single d.toNat (l.toNat+1) (a.toNat,b.toNat) := by
  have e:=(exact_flag d (l+1) a b).1
  rw [unit_word lt] at e;exact e

theorem final_after {l : UInt64} (lt : l<top) (d a b : UInt64) :
    echoEndsWord d (l+1) a b=1 ↔ Terminal d.toNat (l.toNat+1) (a.toNat,b.toNat) := by
  have e:=(final_flag d (l+1) a b).1
  rw [unit_word lt] at e;exact e

end OrderedMonitor

namespace OrderedMonitor
def ordinal (s : Cell) :=
  if s.1=0 then s.2.toNat else if s.2=0 then maxIndex+1 else maxIndex+2
def proper (s : Cell) : Prop := s.1=0 ∨ (s.1=1 ∧ (s.2=0 ∨ s.2=1))
def latch (s : Cell) := echoReadWord s.1 s.2
def update (d : UInt64) (s p : Cell) : Cell :=
  (echoHiWord d s.1 s.2 p.1 p.2,echoLoWord d s.1 s.2 p.1 p.2)
def chip (d : UInt64) (s : Cell) (v : Inputs) : Nat → Cell
  | 0 => s
  | n+1 => update d (chip d s v n) (v (n+1))

theorem ordinal_bound (s : Cell) : ordinal s≤maxIndex+2 := by
  unfold ordinal
  split
  next => exact Nat.le_succ_of_le (Nat.le_succ_of_le (max_word _))
  next => split;exact Nat.le_succ _;exact Nat.le_refl _

theorem word_read (s : Cell) : (latch s).toNat=phase maxIndex (ordinal s) := by
  unfold latch echoReadWord phase ordinal
  by_cases a : s.1=0
  · rw [yes a,yes a,yes (max_word _)];rfl
  · rw [no a,no a]
    by_cases b : s.2=0
    · rw [yes b,yes b,no (Nat.not_succ_le_self _),yes rfl];rfl
    · have h : ¬maxIndex+2≤maxIndex :=
        fun e => Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_succ _) e)
      rw [no b,no b,no h,no (Nat.ne_of_gt (Nat.lt_succ_self _))]
      rfl

theorem canonical {d h l a b : UInt64} : proper (update d (h,l) (a,b)) := by
  dsimp only [proper,update,echoHiWord,echoLoWord]
  by_cases g : h=0
  · rw [yes g,yes g]
    by_cases room : l<18446744073709551615
    · rw [yes room,yes room]
      by_cases good : echoFitsWord d (l+1) a b=1
      · rw [yes good];exact Or.inl rfl
      · rw [no good,no good]
        split
        next => exact Or.inr ⟨rfl,Or.inl rfl⟩
        next => exact Or.inr ⟨rfl,Or.inr rfl⟩
    · rw [no room,no room];exact Or.inr ⟨rfl,Or.inr rfl⟩
  · rw [no g,no g];exact Or.inr ⟨rfl,Or.inr rfl⟩

theorem after_reset (d : UInt64) (s : Cell) (v : Inputs) (n : Nat) :
    proper (chip d s v (n+1)) := canonical

theorem from_ordinal {x y : Cell} (px : proper x) (py : proper y)
    (e : ordinal x=ordinal y) : x=y := by
  obtain ⟨u,v⟩:=x
  obtain ⟨a,b⟩:=y
  dsimp only [proper] at px py
  have far (n : UInt64) : n.toNat≠maxIndex+1 := Nat.ne_of_lt (Nat.lt_succ_of_le (max_word n))
  have last (n : UInt64) : n.toNat≠maxIndex+2 :=
    Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_succ_of_le (max_word n)))
  cases px with
  | inl c =>
    rw [c] at e ⊢
    cases py with
    | inl g =>
      rw [g] at e ⊢
      have t : v=b:=UInt64.toNat_inj.mp e
      rw [t]
    | inr r =>
      rw [r.1] at e
      cases r.2 with
      | inl j => rw [j] at e;exact False.elim (far _ e)
      | inr j => rw [j] at e;exact False.elim (last _ e)
  | inr p =>
    rw [p.1] at e ⊢
    cases py with
    | inl g =>
      rw [g] at e
      cases p.2 with
      | inl j => rw [j] at e;exact False.elim (far _ e.symm)
      | inr j => rw [j] at e;exact False.elim (last _ e.symm)
    | inr r =>
      rw [r.1] at e ⊢
      have bad : maxIndex+1≠maxIndex+2 := Nat.ne_of_lt (Nat.lt_succ_self _)
      cases p.2 with
      | inl j =>
        rw [j] at e ⊢
        cases r.2 with
        | inl k => rw [k]
        | inr k => rw [k] at e;exact False.elim (bad e)
      | inr j =>
        rw [j] at e ⊢
        cases r.2 with
        | inl k => rw [k] at e;exact False.elim (bad e.symm)
        | inr k => rw [k]

theorem advanced (d : UInt64) (s p : Cell) :
    ordinal s+debit maxIndex d.toNat (ordinal s) (unpack p)=ordinal (update d s p) := by
  obtain ⟨h,l⟩:=s
  obtain ⟨a,b⟩:=p
  dsimp only [update,echoHiWord,echoLoWord,unpack]
  by_cases h0 : h=0
  · have os : ordinal (h,l)=l.toNat := by dsimp only [ordinal];rw [yes h0]
    rw [os,yes h0,yes h0,debit]
    by_cases room : l<18446744073709551615
    · have w : l.toNat<maxIndex:=UInt64.lt_iff_toNat_lt.mp room
      rw [yes room,yes room,yes w]
      by_cases one : echoFitsWord d (l+1) a b=1
      · rw [yes one,yes one,yes ((exact_after room d a b).mp one)]
        exact (unit_word room).symm
      · rw [no one,no one,no (mt (exact_after room d a b).mpr one)]
        by_cases last : echoEndsWord d (l+1) a b=1
        · rw [yes last,yes ((final_after room d a b).mp last)]
          exact put (Nat.le_succ_of_le (max_word l))
        · rw [no last,no (mt (final_after room d a b).mpr last)]
          exact put (Nat.le_succ_of_le (Nat.le_succ_of_le (max_word l)))
    · have w : ¬l.toNat<maxIndex := fun e => room (UInt64.lt_iff_toNat_lt.mpr e)
      rw [no room,no room,no w]
      exact put (Nat.le_succ_of_le (Nat.le_succ_of_le (max_word l)))
  · have w : ¬ordinal (h,l)<maxIndex := by
      dsimp only [ordinal]
      rw [no h0]
      split
      next => exact Nat.not_lt_of_ge (Nat.le_succ _)
      next => exact Nat.not_lt_of_ge (Nat.le_succ_of_le (Nat.le_succ _))
    rw [no h0,no h0,debit,no w]
    exact put (ordinal_bound _)

theorem local_conservation (d : UInt64) (s p : Cell) :
    Balance maxIndex d.toNat (ordinal s) (unpack p) (ordinal (update d s p)) := by
  refine ⟨ordinal_bound _,?_⟩
  apply plus_cancel (ordinal s)
  rw [←Nat.add_assoc,advanced]
  exact (put (ordinal_bound _)).trans (put (ordinal_bound _)).symm

theorem local_iff (d : UInt64) (s p t : Cell) :
    Balance maxIndex d.toNat (ordinal s) (unpack p) (ordinal t) ∧ proper t ↔
      t=update d s p := by
  constructor
  · rintro ⟨e,g⟩
    apply from_ordinal g canonical
    exact (recovered (ordinal_bound _) e).trans (advanced _ _ _)
  · intro e;rw [e];exact ⟨local_conservation _ _ _,canonical⟩

theorem chip_step (d : UInt64) (s p : Cell) :
    ordinal (update d s p)=tick maxIndex d.toNat (ordinal s) (unpack p) :=
  (balance_iff (ordinal_bound s) _ _).mp (local_conservation _ _ _)

theorem trace_iff (d : UInt64) (s : Cell) (a : Inputs) (r : Nat → Cell) :
    (r 0=s ∧ ∀ n, Balance maxIndex d.toNat (ordinal (r n)) (unpack (a (n+1)))
      (ordinal (r (n+1))) ∧ proper (r (n+1))) ↔ (∀ n, r n=chip d s a n) := by
  constructor
  · rintro ⟨beginning,jumps⟩ n
    induction n with
    | zero => exact beginning
    | succ n ih =>
      have e:=(local_iff d _ _ _).mp (jumps n)
      rw [ih] at e
      exact e
  · intro e
    refine ⟨e 0,?_⟩
    intro n
    rw [e (n+1),e n]
    exact (local_iff d _ _ _).mpr rfl

theorem all_steps (d : UInt64) (s : Cell) (a : Inputs) (n : Nat) :
    ordinal (chip d s a n)=course maxIndex d.toNat (ordinal s) (view a) n :=
  (trajectory_iff (ordinal_bound s) d.toNat (view a) (fun k => ordinal (chip d s a k))).mp
    ⟨rfl,fun _ => local_conservation _ _ _⟩ n

theorem classified (d : UInt64) (a : Inputs) (n : Nat) :
    Classifies d.toNat (view a) n (latch (chip d (0,0) a n)).toNat := by
  rw [word_read,all_steps]
  exact possible_signal (upper a) d.toNat n

end OrderedMonitor

namespace OrderedMonitor
def join {α : Type} (mul : α → α → α) (x y : α×α) : α×α :=
  (mul x.1 y.1,mul x.1 y.2)

theorem reassociate {α : Type} (mul : α → α → α) (x y z : α×α)
    (assoc : ∀ a b, mul x.1 (mul a b)=mul (mul x.1 a) b) :
    join mul x (join mul y z)=join mul (join mul x y) z := by
  dsimp only [join]
  rw [assoc,assoc]

theorem share_one (y : UInt64) : echoShareWord 1 y=y := by
  apply UInt64.toNat_inj.mp
  rw [echoShareWord,UInt64.toNat_mul]
  change 1*y.toNat%width=y.toNat
  rw [Nat.one_mul]
  exact WordRecoveryBasis.modSmall (UInt64.toNat_lt_size y)

theorem share_zero (y : UInt64) : echoShareWord 0 y=0 := by
  apply UInt64.toNat_inj.mp
  rw [echoShareWord,UInt64.toNat_mul]
  change 0*y.toNat%width=0
  rw [Nat.zero_mul]
  rfl

theorem share_assoc {k : UInt64} (h : k=0 ∨ k=1) (x y : UInt64) :
    echoShareWord k (echoShareWord x y)=echoShareWord (echoShareWord k x) y := by
  cases h with
  | inl z => rw [z,share_zero,share_zero,share_zero]
  | inr o => rw [o,share_one,share_one]

def packet (d : UInt64) (a : Inputs) (n : Nat) : Cell :=
  (echoFitsWord d (UInt64.ofNat n) (a n).1 (a n).2,
   echoEndsWord d (UInt64.ofNat n) (a n).1 (a n).2)
def strips (d : UInt64) (a : Inputs) (o : Nat) : Nat → Cell
  | 0 => (1,1)
  | n+1 => join echoShareWord (strips d a o n) (packet d a (o+n+1))
def safeStrip (d : UInt64) (a : Inputs) (n : Nat) : Cell :=
  if n≤maxIndex then strips d a 0 n else (0,0)

theorem segment_bit (d : UInt64) (a : Inputs) (o n : Nat) :
    (strips d a o n).1=0 ∨ (strips d a o n).1=1 := by
  induction n with
  | zero => exact Or.inr rfl
  | succ n ih =>
    dsimp only [strips,join]
    cases ih with
    | inl v => exact Or.inl (by rw [v,share_zero])
    | inr v =>
      rw [v,share_one]
      exact (exact_flag _ _ _ _).2

theorem segment_cut (d : UInt64) (a : Inputs) (o n k : Nat) :
    strips d a o (n+(k+1))=join echoShareWord (strips d a o n) (strips d a (o+n) (k+1)) := by
  induction k with
  | zero =>
    dsimp only [strips,join]
    rw [share_one,share_one];rfl
  | succ k ih =>
    rw [Nat.add_succ,strips,ih,←Nat.add_assoc o n (k+1)]
    exact (reassociate _ _ (strips d a (o+n) (k+1)) (packet d a (o+n+(k+1)+1)) (share_assoc (segment_bit d a o n))).symm

theorem empty_right_is_not_a_row :
    join echoShareWord (0,1) (1,1)≠(0,1) :=
  fun e => (by decide : (0:UInt64)≠1) (congrArg Prod.snd e)

theorem transport {b : UInt64} {p q : Prop} (e : p ↔ q) (h : Flag b p) : Flag b q :=
  ⟨h.1.trans e,h.2⟩

theorem row_flags {n : Nat} (h : n≤maxIndex) (d : UInt64) (a : Inputs) :
    Flag (packet d a n).1 (Single d.toNat n (view a n)) ∧
    Flag (packet d a n).2 (Terminal d.toNat n (view a n)) := by
  have idn : (UInt64.ofNat n).toNat=n := WordRecoveryBasis.modSmall (show n<width from Nat.succ_le_succ h)
  have f:=exact_flag d (UInt64.ofNat n) (a n).1 (a n).2
  have t:=final_flag d (UInt64.ofNat n) (a n).1 (a n).2
  rw [idn] at f t
  exact ⟨f,t⟩

theorem strip_flags {n : Nat} (h : n≤maxIndex) (d : UInt64) (a : Inputs) :
    Flag (strips d a 0 n).1 (Clean d.toNat (view a) n) ∧
    Flag (strips d a 0 n).2 (Possible d.toNat (view a) n) := by
  induction n with
  | zero => exact ⟨flag_true (clean_start _ _),flag_true (first_observation _ _)⟩
  | succ n ih =>
    rw [strips,Nat.zero_add]
    have x:=(ih (Nat.le_of_succ_le h)).1
    have r:=row_flags h d a
    exact ⟨transport (clean_next _ _ _).symm (combined x r.1),
      transport (allowed _ _ _).symm (combined x r.2)⟩

theorem every_size (d : UInt64) (a : Inputs) (n : Nat) :
    Flag (safeStrip d a n).1 (Persistent d.toNat (view a) n) ∧
    Flag (safeStrip d a n).2 (Possible d.toNat (view a) n) := by
  unfold safeStrip
  by_cases b : n≤maxIndex
  · rw [yes b]
    have x:=strip_flags b d a
    exact ⟨transport (persists _ _ _).symm x.1,x.2⟩
  · rw [no b]
    have x:=after_capacity (upper a) d.toNat (Nat.lt_of_not_ge b)
    exact ⟨flag_false (fun p => b (clean_bound (upper a) ((persists _ _ _).mp p))),flag_false x⟩

theorem same_answer (d : UInt64) (a : Inputs) (n : Nat) :
    ((safeStrip d a n).1=1 ↔ (latch (chip d (0,0) a n)).toNat=0) ∧
    ((safeStrip d a n).2=1 ↔ (latch (chip d (0,0) a n)).toNat≤1) := by
  have g:=every_size d a n
  have z:=(classified d a n).2
  exact ⟨g.1.1.trans z.1.symm,g.2.1.trans z.2.symm⟩
end OrderedMonitor

namespace OrderedMonitor
def overflow (n i : Nat) := if i=n then n+2 else if n+1<i then 1 else i

theorem beyond (n : Nat) :
    overflow n n=n+2 ∧ overflow n (n+1)=n+1 ∧ overflow n (n+2)=1 := by
  constructor
  · rw [overflow,yes rfl]
  · constructor
    · rw [overflow,no (Nat.ne_of_gt (Nat.lt_succ_self _)),no (Nat.lt_irrefl _)]
    · rw [overflow,no (Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_succ _))),yes (Nat.lt_succ_self _)]

theorem overstep {n i : Nat} (le : i≤n+1) :
    i≤overflow n i ∧ overflow n i≤n+2 := by
  rw [overflow,no (Nat.not_lt_of_ge le)]
  split
  next => exact ⟨Nat.le_succ_of_le le,Nat.le_refl _⟩
  next => exact ⟨Nat.le_refl _,Nat.le_succ_of_le le⟩

theorem one_extra_slot (n : Nat) (pos : 0<n) :
    (∀ i, InRange (n+1) i → 0<overflow n i ∧ overflow n i≤n+2) ∧
    (∀ i, Inside (n+1) i → overflow n (overflow n i)<overflow n (i+1)) ∧
    ¬Observed (overflow n) (n+1) ∧ ¬Fits (overflow n) (n+1) := by
  have wrong : ¬Fits (overflow n) (n+1) := fun h =>
    Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_succ _))
      ((beyond n).1.symm.trans (h.1 n ⟨pos,Nat.lt_succ_self n⟩))
  refine ⟨fun i s => ⟨Nat.lt_of_lt_of_le s.1 (overstep s.2).1,(overstep s.2).2⟩,
    ?_,mt (observed_iff _ _).mp wrong,wrong⟩
  intro i s
  have h:=Nat.le_of_lt_succ s.2
  by_cases ne : i=n
  · rw [ne,(beyond n).1,(beyond n).2.2,(beyond n).2.1]
    exact Nat.succ_lt_succ pos
  · have t : overflow n i=i := by rw [overflow,no ne,no (Nat.not_lt_of_ge (Nat.le_succ_of_le h))]
    rw [t,t]
    exact (overstep s.2).1

theorem terminal_surplus (n d : Nat) :
    Possible d (sequence n (n+2)) (n+1) ∧ ¬Persistent d (sequence n (n+2)) (n+1) :=
  ⟨(seq_open _ _ _).mpr (Nat.le_succ _),mt (seq_fit _ _ _).mp (Nat.ne_of_lt (Nat.lt_succ_self _))⟩

theorem quantifier_gap :
    Possible 1 (fun _ => (1,2)) 1 ∧ Persistent 0 (fun _ => (1,2)) 1 ∧
    ¬Persistent 1 (fun _ => (1,2)) 1 := by
  have x:=every_size 1 (fun _ => (1,2)) 1
  have y:=every_size 0 (fun _ => (1,2)) 1
  exact ⟨x.2.1.mp rfl,y.1.1.mp rfl,mt x.1.1.mpr (by decide : (0:UInt64)≠1)⟩

theorem nonvacuous :
    ¬Possible 1 (fun _ => (2,1)) 1 ∧ ¬Persistent 1 (fun _ => (2,1)) 1 := by
  have x:=every_size 1 (fun _ => (2,1)) 1
  have bad : (0:UInt64)≠1 := by decide
  exact ⟨mt x.2.1.mpr bad,mt x.1.1.mpr bad⟩

theorem bound_necessary (d : Nat) :
    debit 0 d 0 (0,0)+leftover 0 3=leftover 0 0 ∧ tick 0 d 0 (0,0)≠3 :=
  ⟨rfl,Nat.ne_of_lt (Nat.lt_succ_self 2)⟩

theorem canonical_necessary :
    Balance maxIndex 0 0 (0,0) (ordinal (2,1)) ∧ (2,1)≠update 0 (0,0) (0,0) := by
  exact ⟨local_conservation 0 (0,0) (0,0),
         fun e => (by decide : (2:UInt64)≠1) (congrArg Prod.fst e)⟩

theorem counter_rollover :
    echoFitsWord 0 (top+1) 0 0=1 ∧ echoReadWord (echoHiWord 0 0 top 0 0)
      (echoLoWord 0 0 top 0 0)=2 := ⟨rfl,rfl⟩

theorem indistinguishable_readout :
    latch (0,0)=latch (0,1) ∧
    latch (update 0 (0,0) (1,1))≠latch (update 0 (0,1) (1,1)) :=
  ⟨rfl,(by decide : (0:UInt64)≠2)⟩
end OrderedMonitor
