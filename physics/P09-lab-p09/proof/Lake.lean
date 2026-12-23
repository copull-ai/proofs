set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

namespace Reading

theorem noWrap {x n : Nat} (h : x < n) : x % n = x := by
  cases x with
  | zero => rfl
  | succ x =>
    change (if n ≤ x + 1 then _ else _) = _
    split
    next k => exact False.elim (Nat.not_le_of_gt h k)
    next => rfl

def Fits (w : UInt32) (v b : Nat) : Prop := w.toNat = v ∧ v ≤ b

theorem byte (w : UInt8) : Fits w.toUInt32 w.toNat 255 :=
  ⟨rfl, Nat.le_of_lt_succ (UInt8.toNat_lt w)⟩

theorem sum {a b : UInt32} {x y m n : Nat}
    (h : Fits a x m) (k : Fits b y n) (room : m + n < 4294967296) :
    Fits (a+b) (x+y) (m+n) :=
  have bound := Nat.add_le_add h.right k.right
  have eval : (a+b).toNat = (a.toNat + b.toNat) % 4294967296 := rfl
  ⟨by rw [eval, h.left, k.left, noWrap (Nat.lt_of_le_of_lt bound room)], bound⟩

end Reading

namespace Lake

theorem erode {R : Type} [Add R] [Sub R] [LE R]
    (aa : ∀ a b c : R, a+b+c=a+(b+c))
    (refl : ∀ a : R, a≤a)
    (anti : ∀ a b : R, a≤b → b≤a → a=b)
    (res : ∀ x y z : R, x-y≤z ↔ x≤y+z)
    (h b d : R) : (h-b)-d = h-(b+d) := by
  apply anti
  · apply (res _ _ _).mpr
    apply (res _ _ _).mpr
    rw [← aa]
    exact (res ..).mp (refl _)
  · apply (res _ _ _).mpr
    rw [aa]
    exact (res ..).mp ((res ..).mp (refl _))

def force {R : Type} [Add R] [Mul R] (d e s : R) := (d*d+e*e)+(s+s)

theorem restore {R : Type} [Add R] [Mul R]
    (aa : ∀ a b c : R, a+b+c=a+(b+c)) (ac : ∀ a b : R, a+b=b+a)
    (h d e s : R) (level : d=e) (offset : d*d+s=h*h) :
    force d e s = h*h+h*h := by
  unfold force
  rw [← level, aa,← aa (d*d) s, ac (d*d) s,aa s,← aa (d*d),offset]

theorem gap {a b : Nat} (h : a≤b) : ∃ d, b=a+d := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step _ ih =>
    obtain ⟨d,k⟩ := ih
    exact ⟨d+1,congrArg Nat.succ k⟩

theorem subTail (c a : Nat) : (c+a)-a=c := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Nat.add_succ,Nat.succ_sub_succ]
    exact ih

theorem diff {a v : Nat} (h : v≤a) : (a-v)+v=a := by
  obtain ⟨d,k⟩ := gap h
  rw [k,Nat.add_comm v d,subTail]

theorem zeroDiff {a b : Nat} (h : a≤b) : a-b=0 := by
  induction a generalizing b with
  | zero => exact Nat.zero_sub _
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero a h)
    | succ b =>
      rw [Nat.succ_sub_succ]
      exact ih (Nat.le_of_succ_le_succ h)

theorem remove (k a b : Nat) (h : k+a=k+b) : a=b := by
  induction k with
  | zero => rw [Nat.zero_add,Nat.zero_add] at h; exact h
  | succ k ih => rw [Nat.succ_add,Nat.succ_add] at h; exact ih (Nat.succ.inj h)

theorem resid (x b z : Nat) : x-b≤z ↔ x≤b+z := by
  constructor
  · intro h
    exact Or.elim (Nat.le_total x b)
      (fun e => Nat.le_trans e (Nat.le_add_right _ _))
      (fun e =>
        have k := Nat.add_le_add_left h b
        by rw [Nat.add_comm b (x-b),diff e] at k; exact k)
  · intro h
    exact Or.elim (Nat.le_total x b)
      (fun e => by rw [zeroDiff e]; exact Nat.zero_le _)
      (fun e => Nat.le_of_not_gt (fun k =>
        have w := Nat.add_lt_add_left k b
        by rw [Nat.add_comm b (x-b),diff e] at w; exact Nat.not_lt_of_ge h w))

def crest (b c : Nat) := if b≤c then c else b

theorem higher (b c : Nat) : b≤crest b c ∧ c≤crest b c :=
  Decidable.byCases (p:=b≤c)
    (fun h => by rw [crest,ite_eq_left h]; exact ⟨h,Nat.le_refl _⟩)
    (fun h => by rw [crest,ite_eq_right h]; exact ⟨Nat.le_refl _,Nat.le_of_not_ge h⟩)

theorem broad (b c : Nat) (h : b≤c) : crest b c=c := ite_eq_left h

theorem lower (b c : Nat) (h : c≤b) : crest b c=b :=
  Decidable.byCases (p:=b≤c)
    (fun k => (broad b c k).trans (Nat.le_antisymm h k))
    (fun k => ite_eq_right k)

theorem symmetric (b c : Nat) : crest b c=crest c b :=
  Or.elim (Nat.le_total b c)
    (fun h => (broad _ _ h).trans (lower _ _ h).symm)
    (fun h => (lower _ _ h).trans (broad _ _ h).symm)

def trim (h b c : Nat) := h-(crest b c-b)

def side (h d e : Nat) := force d e (h*h-d*d)

theorem trimLe (h b c : Nat) : trim h b c≤h := Nat.sub_le _ _

theorem shared (h b c : Nat) : trim (h-b) b c = h-crest b c := by
  unfold trim
  rw [erode Nat.add_assoc Nat.le_refl (fun _ _ => Nat.le_antisymm) resid,
    Nat.add_comm b, diff (higher b c).left]

theorem surface (h b : Nat) : b+(h-b)=crest h b :=
  Or.elim (Nat.le_total h b)
    (fun e => by rw [zeroDiff e,Nat.add_zero,broad _ _ e])
    (fun e => by rw [Nat.add_comm b,diff e,lower _ _ e])

theorem coincide (h b c : Nat) : trim (h-b) b c=trim (h-c) c b := by
  rw [shared,shared,symmetric b]

theorem uncut (h b c : Nat) (e : c≤b) : trim h b c=h := by
  rw [trim,lower b c e,zeroDiff (Nat.le_refl b),Nat.sub_zero]

theorem highSide {h k b c : Nat} (rise : b≤c) (wet : 0<k)
    (e : trim h b c=trim k c b) : b+h=c+k := by
  rw [uncut k c b rise,trim,broad b c rise] at e
  have t : c-b≤h := Nat.le_of_not_gt (fun n =>
    have u := zeroDiff (Nat.le_of_lt n)
    Nat.not_le_of_gt wet (Nat.le_of_eq (e.symm.trans u)))
  have delta := diff t
  rw [e] at delta
  rw [← delta,Nat.add_comm k,← Nat.add_assoc,Nat.add_comm b,diff rise]

theorem wetIff (h k b c : Nat) (wet : 0<h) (wet' : 0<k) :
    trim h b c = trim k c b ↔ b+h=c+k := by
  constructor
  · intro e
    exact Or.elim (Nat.le_total b c) (fun u => highSide u wet' e)
      (fun u => (highSide u wet e.symm).symm)
  · intro e
    have left : b+h-b=h := by rw [Nat.add_comm b h,subTail]
    have right : c+k-c=k := by rw [Nat.add_comm c k,subTail]
    have same := coincide (b+h) b c
    rw [left,e,right] at same
    exact same

theorem corrected {h d e : Nat} (eq : d=e) (le : d≤h) : side h d e=h*h+h*h :=
  restore Nat.add_assoc Nat.add_comm _ _ _ _ eq
    (by rw [Nat.add_comm,diff (Nat.mul_le_mul le le)])

theorem separated :
    trim 2 0 5 = trim 0 5 0 ∧ trim 0 5 0 = trim 3 0 5 ∧
    ¬(∃ h : Nat, h-0=2 ∧ h-5=0 ∧ h-0=3) :=
  ⟨rfl,rfl,fun e => Exists.elim e (fun _ k =>
    (by decide : (2:Nat) ≠ 3) (k.left.symm.trans k.right.right))⟩

theorem missing :
    trim 4 1 3=2 ∧ trim 2 3 1=2 ∧ force 2 2 0 ≠ 4*4+4*4 ∧ side 4 2 2=4*4+4*4 :=
  ⟨rfl,rfl,by unfold force; decide,rfl⟩

end Lake

namespace Lake

abbrev Line := Nat → Nat
abbrev History := Nat → Line

def face (b h : Line) (i j : Nat) := trim (h i) (b i) (b j)
def push (b h : Line) (i j : Nat) :=
  side (h i) (face b h i j) (face b h j i)
def stream (a d : Nat) := a*d+a*d

def Quiet (p m : History) (t : Nat) := ∀ i, p t i=m t i
def Mirror (b l r h : Line) := ∀ i,
  face b h i (l i)=face b h (l i) i ∧ face b h i (r i)=face b h (r i) i

def Step (b l r q g : Line) (a c h p m : History) (t : Nat) :=
  0<q t ∧ (Quiet p m t → ∀ i,
    q t*h (t+1) i + (stream (a t i) (face b (h t) i (l i)) +
      stream (c t i) (face b (h t) i (r i))) =
    q t*h t i + (stream (a t i) (face b (h t) (l i) i) +
      stream (c t i) (face b (h t) (r i) i)) ∧
    q t*p (t+1) i + g t*push b (h t) i (r i) =
    q t*m (t+1) i + g t*push b (h t) i (l i))

def HistoryOf (b l r q g : Line) (a c h p m : History) (n : Nat) :=
  ∀ t, t<n → Step b l r q g a c h p m t

theorem advance (b l r q g : Line) (a c h p m : History) (n : Nat) :
    HistoryOf b l r q g a c h p m (n+1) ↔
      HistoryOf b l r q g a c h p m n ∧ Step b l r q g a c h p m n :=
  ⟨fun h => ⟨fun t e => h t (Nat.le_succ_of_le e),h n (Nat.lt_succ_self _)⟩,
    fun h t e => Or.elim (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e))
      (fun v => by rw [v]; exact h.right) (h.left t)⟩

theorem scale {q x y z : Nat} (hq : 0<q) (h : q*x+z=q*y+z) : x=y := by
  rw [Nat.add_comm (q*x),Nat.add_comm (q*y)] at h
  have t := remove _ _ _ h
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq t) hq)
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq t.symm) hq)

theorem standing {b h : Line} {i j : Nat} (eq : face b h i j=face b h j i) :
    push b h i j = h i*h i+h i*h i :=
  corrected eq (trimLe ..)

theorem next {b l r q g : Line} {a c h p m : History} {t : Nat}
    (law : Step b l r q g a c h p m t) (rest : Quiet p m t)
    (same : Mirror b l r (h t)) : (∀ i, h (t+1) i=h t i) ∧ Quiet p m (t+1) := by
  constructor
  · intro i
    have mass := (law.right rest i).left
    rw [(same i).left,(same i).right] at mass
    exact scale law.left mass
  · intro i
    have motion := (law.right rest i).right
    rw [standing (same i).left,standing (same i).right] at motion
    exact scale law.left motion

theorem equilibrium (b l r q g : Line) (a c h p m : History) (n : Nat)
    (law : HistoryOf b l r q g a c h p m n)
    (rest : Quiet p m 0) (same : Mirror b l r (h 0)) :
    (∀ i, h n i=h 0 i) ∧ Quiet p m n := by
  induction n with
  | zero => exact ⟨fun _ => rfl,rest⟩
  | succ n ih =>
    have step := (advance ..).mp law
    have past := ih step.left
    have pattern : Mirror b l r (h n) := by
      intro i
      unfold face
      rw [past.left,past.left (l i),past.left (r i)]
      exact same i
    have outcome := next step.right past.right pattern
    exact ⟨fun i => (outcome.left i).trans (past.left i),outcome.right⟩

theorem fill {h b : Line} {z : Nat} (height : ∀ i, h i=z-b i) (i j : Nat) :
    face b h i j=z-crest (b i) (b j) := by
  rw [face,height,shared]

theorem flat {h b : Line} {z : Nat} (height : ∀ i, h i=z-b i) (i j : Nat) :
    face b h i j=face b h j i := by
  rw [fill height,fill height,symmetric]

theorem still (z : Nat) (b l r q g : Line) (a c h p m : History) (n : Nat)
    (law : HistoryOf b l r q g a c h p m n)
    (rest : Quiet p m 0) (height : ∀ i, h 0 i=z-b i) :
    (∀ i, h n i=z-b i) ∧ Quiet p m n :=
  have u := equilibrium b l r q g a c h p m n law rest
    (fun i => ⟨flat height i (l i),flat height i (r i)⟩)
  ⟨fun i => (u.left i).trans (height i),u.right⟩

theorem pool (b h : Line) (n : Nat) (wet : ∀ i, i≤n → 0<h i)
    (same : ∀ i, i<n → face b h i (i+1)=face b h (i+1) i) :
    b n+h n=b 0+h 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have tail := (wetIff _ _ _ _ (wet n (Nat.le_succ _)) (wet _ (Nat.le_refl _))).mp
      (same n (Nat.lt_succ_self _))
    exact tail.symm.trans (ih (fun i e => wet i (Nat.le_succ_of_le e))
      (fun i e => same i (Nat.le_succ_of_le e)))

end Lake

namespace Lake

def levelWord (b h : UInt8) : UInt16 := b.toUInt16+h.toUInt16
def crestWord (b c : UInt8) : UInt8 := if b≤c then c else b
def depthWord (h b c : UInt8) : UInt8 :=
  let d := crestWord b c-b
  if d≤h then h-d else 0
def fluxWord (a d : UInt8) : UInt16 := a.toUInt16*d.toUInt16
def sourceWord (h d : UInt8) : UInt16 :=
  if d≤h then fluxWord h h - fluxWord d d else 0
def forceWord (h d e : UInt8) : UInt32 :=
  let change := (sourceWord h d).toUInt32
  ((fluxWord d d).toUInt32 + (fluxWord e e).toUInt32) + (change + change)

theorem levelEquation (b h : UInt8) : levelWord b h=b.toUInt16+h.toUInt16 := rfl
theorem crestEquation (b c : UInt8) : crestWord b c=(if b≤c then c else b) := rfl
theorem depthEquation (h b c : UInt8) :
    depthWord h b c=(if crestWord b c-b≤h then h-(crestWord b c-b) else 0) := rfl
theorem fluxEquation (a d : UInt8) : fluxWord a d=a.toUInt16*d.toUInt16 := rfl
theorem sourceEquation (h d : UInt8) :
    sourceWord h d=(if d≤h then fluxWord h h-fluxWord d d else 0) := rfl
theorem forceEquation (h d e : UInt8) :
    forceWord h d e=((fluxWord d d).toUInt32+(fluxWord e e).toUInt32) +
      ((sourceWord h d).toUInt32+(sourceWord h d).toUInt32) := rfl

theorem goSmall {n x : Nat} (h : x<n) (p : 0<n) (k : Nat) (t : x<k) :
    Nat.modCore.go n p k x t=x := by
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero x t)
  | succ k =>
    rw [Nat.modCore.go]
    exact dite_eq_right (Nat.not_le_of_gt h)

theorem oneLap {n x : Nat} (h : x<n+1) : ((n+1)+x)%(n+1)=x := by
  rw [Nat.add_comm]
  change (if n+1 ≤ x+(n+1) then _ else _) = _
  rw [ite_eq_left (Nat.le_add_left _ _)]
  change Nat.modCore (x+(n+1)) (n+1) = _
  unfold Nat.modCore
  rw [dite_eq_left (Nat.zero_lt_succ n),Nat.modCore.go,dite_eq_left (Nat.le_add_left _ _)]
  exact (goSmall (by rw [subTail]; exact h) _ _ _).trans (subTail x (n+1))

theorem minus {a v n : Nat} (h : v≤a) (k : a<n+1) :
    ((n+1)-v+a)%(n+1)=a-v := by
  have q : (n+1)-v+a = n+1+(a-v) := by
    calc
      _ = (n+1)-v+((a-v)+v) := congrArg (fun z => (n+1)-v+z) (diff h).symm
      _ = _ := by
        rw [Nat.add_comm (a-v),← Nat.add_assoc,diff (Nat.le_trans h (Nat.le_of_lt k))]
  rw [q,oneLap (Nat.lt_of_le_of_lt (Nat.sub_le _ _) k)]

theorem wordDiff (a v : UInt8) (h : v≤a) : (a-v).toNat = a.toNat-v.toNat :=
  minus (a:=a.toNat) (v:=v.toNat) (n:=255) h (UInt8.toNat_lt a)

theorem exactLevel (b h : UInt8) : (levelWord b h).toNat=b.toNat+h.toNat := by
  rw [levelEquation]
  exact Reading.noWrap (x:=b.toNat+h.toNat) (n:=65536)
    (Nat.lt_of_le_of_lt (Nat.add_le_add (Reading.byte b).right (Reading.byte h).right) (by decide))

theorem exactCrest (b c : UInt8) : (crestWord b c).toNat=crest b.toNat c.toNat := by
  rw [crestEquation,crest]
  exact Decidable.byCases (p:=b≤c)
    (fun h => by rw [ite_eq_left h,ite_eq_left (show b.toNat≤c.toNat from h)])
    (fun h => by rw [ite_eq_right h,ite_eq_right (show ¬ b.toNat≤c.toNat from h)])

theorem exactDepth (h b c : UInt8) :
    (depthWord h b c).toNat=trim h.toNat b.toNat c.toNat := by
  have k : b.toNat≤(crestWord b c).toNat := by
    rw [exactCrest]
    exact (higher ..).left
  have t := wordDiff (crestWord b c) b k
  rw [exactCrest] at t
  rw [depthEquation,trim,← t]
  exact Decidable.byCases (p:=crestWord b c-b≤h)
    (fun e => by rw [ite_eq_left e]; exact wordDiff _ _ e)
    (fun e => by
      rw [ite_eq_right e,zeroDiff (show h.toNat≤(crestWord b c-b).toNat from Nat.le_of_not_ge e)]
      rfl)

theorem exactFlux (a d : UInt8) : (fluxWord a d).toNat=a.toNat*d.toNat := by
  rw [fluxEquation]
  exact Reading.noWrap (x:=a.toNat*d.toNat) (n:=65536)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Reading.byte a).right (Reading.byte d).right) (by decide))

theorem exactSource (h d : UInt8) :
    (sourceWord h d).toNat=h.toNat*h.toNat-d.toNat*d.toNat := by
  rw [sourceEquation]
  exact Decidable.byCases (p:=d≤h)
    (fun e => by
      rw [ite_eq_left e,← exactFlux,← exactFlux]
      have k : (fluxWord d d).toNat≤(fluxWord h h).toNat := by
        rw [exactFlux,exactFlux]; exact Nat.mul_le_mul e e
      exact minus (n:=65535) k (UInt16.toNat_lt _))
    (fun e => by
      have k : h.toNat≤d.toNat := Nat.le_of_not_ge e
      rw [ite_eq_right e,zeroDiff (Nat.mul_le_mul k k)]
      rfl)

theorem pack (a : UInt16) {x : Nat} (h : a.toNat=x) : Reading.Fits a.toUInt32 x 65535 :=
  ⟨h,by rw [← h]; exact Nat.le_of_lt_succ (UInt16.toNat_lt a)⟩

theorem exactForce (h d e : UInt8) :
    (forceWord h d e).toNat=side h.toNat d.toNat e.toNat := by
  rw [forceEquation]
  have first := Reading.sum (pack _ (exactFlux d d)) (pack _ (exactFlux e e)) (by decide)
  have change := pack _ (exactSource h d)
  exact (Reading.sum first (Reading.sum change change (by decide)) (by decide)).left

end Lake

namespace Lake

abbrev Readings := Nat → Nat → UInt8
def row (x : Nat → UInt8) (i : Nat) := (x i).toNat
def series (x : Readings) (t : Nat) := row (x t)
def port (b : Nat → UInt8) (h : Readings) (t i j : Nat) :=
  (depthWord (h t i) (b i) (b j)).toNat

theorem exactPort (b : Nat → UInt8) (h : Readings) (t i j : Nat) :
    port b h t i j=face (row b) (series h t) i j :=
  exactDepth (h t i) (b i) (b j)

def routed (b : Nat → UInt8) (h : Readings) (t i j : Nat) :=
  (forceWord (h t i) (depthWord (h t i) (b i) (b j))
    (depthWord (h t j) (b j) (b i))).toNat

theorem exactRouted (b : Nat → UInt8) (h : Readings) (t i j : Nat) :
    routed b h t i j=push (row b) (series h t) i j := by
  unfold routed
  rw [exactForce,exactDepth,exactDepth]
  rfl

section View

variable (z : Nat) (b : Nat → UInt8) (l r q g : Line) (a c h : Readings) (p m : History) (n : Nat)
variable (law : HistoryOf (row b) l r q g (series a) (series c) (series h) p m n)
variable (rest : Quiet p m 0) (height : ∀ i, (h 0 i).toNat=z-(b i).toNat)
include law rest height

theorem profileRead :
    (∀ i, (h n i).toNat=z-(b i).toNat) ∧ Quiet p m n :=
  still z _ _ _ _ _ _ _ _ _ _ n law rest height

theorem levelRead (i : Nat) :
    (levelWord (b i) (h n i)).toNat=crest z (b i).toNat := by
  rw [exactLevel,(profileRead z b l r q g a c h p m n law rest height).left,surface]

theorem depthRead (i j : Nat) :
    port b h n i j=z-(crestWord (b i) (b j)).toNat := by
  rw [exactPort,exactCrest]
  exact fill (b:=row b) (h:=series h n)
    (profileRead z b l r q g a c h p m n law rest height).left i j

theorem fluxRead (i : Nat) :
    (fluxWord (c n i) (depthWord (h n i) (b i) (b (r i)))).toNat =
    (fluxWord (c n i) (depthWord (h n (r i)) (b (r i)) (b i))).toNat := by
  rw [exactFlux,exactFlux,exactDepth,exactDepth]
  exact congrArg (fun d => (c n i).toNat*d)
    (flat (b:=row b) (h:=series h n)
      (profileRead z b l r q g a c h p m n law rest height).left i (r i))

theorem sourceRead (i j : Nat) :
    port b h n i j * port b h n i j +
      (sourceWord (h n i) (depthWord (h n i) (b i) (b j))).toNat =
    (z-(b i).toNat)*(z-(b i).toNat) := by
  have t := (profileRead z b l r q g a c h p m n law rest height).left i
  rw [← t, exactSource,exactDepth,exactPort]
  have k := trimLe (h n i).toNat (b i).toNat (b j).toNat
  rw [Nat.add_comm]
  exact diff (Nat.mul_le_mul k k)

theorem forceRead (i j : Nat) :
    routed b h n i j = (z-(b i).toNat)*(z-(b i).toNat)+(z-(b i).toNat)*(z-(b i).toNat) := by
  have t := (profileRead z b l r q g a c h p m n law rest height).left
  rw [exactRouted,← t i]
  exact standing (flat (b:=row b) (h:=series h n) t i j)

theorem faceBalance (i : Nat) : routed b h n i (l i)=routed b h n i (r i) :=
  (forceRead z b l r q g a c h p m n law rest height i (l i)).trans
    (forceRead z b l r q g a c h p m n law rest height i (r i)).symm

end View

theorem exampleStep :
    levelWord 1 4=5 ∧ levelWord 3 2=5 ∧ crestWord 1 3=3 ∧
    depthWord 4 1 3=2 ∧ depthWord 2 3 1=2 ∧ fluxWord 7 2=14 ∧
    sourceWord 4 2=12 ∧ forceWord 4 2 2=32 ∧ forceWord 2 2 2=8 ∧
    depthWord 4 1 7=0 ∧ sourceWord 4 0=16 ∧ forceWord 4 0 0=32 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Lake
