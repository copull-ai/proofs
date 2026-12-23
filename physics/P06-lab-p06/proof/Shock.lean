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

theorem times {a b : UInt32} {x y m n : Nat}
    (h : Fits a x m) (k : Fits b y n) (room : m * n < 4294967296) :
    Fits (a*b) (x*y) (m*n) :=
  have bound := Nat.mul_le_mul h.right k.right
  have eval : (a*b).toNat = (a.toNat * b.toNat) % 4294967296 := rfl
  ⟨by rw [eval, h.left, k.left, noWrap (Nat.lt_of_le_of_lt bound room)], bound⟩

end Reading

namespace Shock

def four {R : Type} [Add R] (x : R) := (x+x)+(x+x)


def thrust {R : Type} [Add R] [Mul R] (m v p : R) := p + four (m*v)

def power {R : Type} [Add R] [Mul R] (m v p : R) := (p+m*v)*v

def heat {R : Type} [Mul R] (p v : R) := p*v*v

def Across {R : Type} [Add R] [Mul R] (m v p w q : R) : Prop :=
  thrust m v p = thrust m w q ∧ power m v p = power m w q

class Laws (R : Type) [Add R] [Mul R] : Prop where
  aa : ∀ a b c : R, (a+b)+c=a+(b+c)
  ac : ∀ a b : R, a+b=b+a
  ma : ∀ a b c : R, a*b*c=a*(b*c)
  mc : ∀ a b : R, a*b=b*a
  md : ∀ a b c : R, a*(b+c)=a*b+a*c
  strip : ∀ k a b : R, k+a=k+b → a=b

section General

variable {R : Type} [Add R] [Mul R] [Laws R]
open Laws

theorem swap (a b c : R) : a*b*c = a*c*b := by
  rw [ma, mc b c, ← ma]

theorem spread (a b c : R) : (a+b)*c = a*c+b*c := by
  rw [mc, md, mc c a,mc c b]

theorem weave (a b c d : R) : (a+b)+(c+d)=(a+c)+(b+d) := by
  rw [aa, ← aa b,ac b c, aa c,← aa]

theorem collect (a b : R) : four (a+b) = four a + four b := by
  unfold four
  rw [weave a b a b, weave (a+a) (b+b)]

theorem scale (a b : R) : four a * b = four (a*b) := by
  unfold four
  rw [spread,spread]

theorem pressure {m p w q d : R} (e : thrust m (w+d) p = thrust m w q) :
    q=p+four (m*d) := by
  unfold thrust at e
  rw [md, collect, ac (four (m*w)), ← aa, ac (p+_), ac q] at e
  exact (strip _ _ _ e).symm

theorem work {m p w q d : R} (h : Across m (w+d) p w q) :
    p*d+(m*d)*d = (m*d)*w+(m*d)*w := by
  have e := h.right
  rw [power, power, pressure h.left, md m, ← aa p, aa p (four _), ac (four _) (m*w), ← aa p] at e
  rw [md, spread (p + m*w), spread (p+m*w) (m*d) d, spread p (m*w) d,
    swap m w d, spread (p+m*w) (four _), scale, aa ((p+m*w)*w)] at e
  have t := strip _ _ _ e
  rw [aa (p*d), ac (m*d*w) (m*d*d), ← aa (p*d), ac (p*d+_), ← aa] at t
  exact strip _ _ _ t

theorem expand (p w d : R) :
    heat p (w+d) = heat p w + ((p*d*w+p*d*w)+p*d*d) := by
  unfold heat
  rw [md p,md,spread,spread,swap p w d,aa,← aa (p*d*w)]

theorem cubic {m p w q d : R} (h : Across m (w+d) p w q) :
    heat q w = heat p (w+d) + m*d*d*d := by
  have e := work h
  rw [expand, pressure h.left, heat, spread, spread, scale, scale,
    aa (heat p w), aa (p*d*w+p*d*w), ← spread (p*d) (m*d*d) d]
  rw [e,spread (m*d*w),swap (m*d) w d, weave (p*d*w) (p*d*w),
    ← spread (p*d) (m*d*d) w,e, spread (m*d*w)]
  rfl

end General

theorem group (a b c : Nat) : a*b*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

theorem leftStrip (k a b : Nat) (h : k+a=k+b) : a=b := by
  induction k with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ k ih => rw [Nat.succ_add, Nat.succ_add] at h; exact ih (Nat.succ.inj h)

instance lawNat : Laws Nat :=
  ⟨Nat.add_assoc,Nat.add_comm,group,Nat.mul_comm,Nat.mul_add,leftStrip⟩

end Shock

namespace Shock

def Jump (r v p s w q : Nat) : Prop :=
  r*v=s*w ∧ thrust (r*v) v p = thrust (s*w) w q ∧
  power (r*v) v p = power (s*w) w q

def Entropy (r p s q : Nat) : Prop := heat p s ≤ heat q r

theorem shared {r v p s w q : Nat} (h : Jump r v p s w q) : Across (r*v) v p w q := by
  have t := h.right
  rw [← h.left] at t
  exact t

theorem scaleTwo (a b c : Nat) (hc : 0<c) :
    a*(c*c) ≤ b*(c*c) ↔ a ≤ b := by
  rw [Nat.mul_comm a, Nat.mul_comm b]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h (Nat.mul_pos hc hc), Nat.mul_le_mul_left _⟩

theorem grid (a b : Nat) : (a*a)*(b*b) = (a*b)*(a*b) := by
  rw [group a a, ← group a b, group a b (a*b), Nat.mul_comm b (a*b)]

theorem exchange (p s v : Nat) : heat p s * (v*v) = heat p v * (s*s) := by
  unfold heat
  rw [group p s,group p v,group p,group p (v*v),Nat.mul_comm (s*s)]

theorem measure (r v p s w q : Nat) (hv : 0<v) (hw : 0<w)
    (m : r*v=s*w) (hp : 0<r*v) : Entropy r p s q ↔ heat p v ≤ heat q w := by
  unfold Entropy
  have l : heat p s*(v*v)*(w*w) = heat p v*((r*v)*(r*v)) := by
    rw [exchange p, group,grid,m]
  have k : heat q r*(v*v)*(w*w) = heat q w*((r*v)*(r*v)) := by
    rw [swap _ (v*v), exchange q, group,grid]
  exact Iff.trans (scaleTwo _ _ v hv).symm
    (Iff.trans (scaleTwo _ _ w hw).symm
      (by rw [l,k]; exact scaleTwo _ _ _ hp))

theorem reverse {m v p w q : Nat} (h : Across m v p w q) : Across m w q v p :=
  ⟨h.left.symm, h.right.symm⟩

theorem gap {a b : Nat} (h : a≤b) : ∃ d, b=a+d := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step _ ih =>
    obtain ⟨d,k⟩ := ih
    exact ⟨d+1,congrArg Nat.succ k⟩

theorem decline {m v p w q : Nat} (h : Across m v p w q) (e : w≤v) :
    heat p v ≤ heat q w := by
  obtain ⟨d,k⟩ := gap e
  rw [k] at h
  rw [k, cubic h]
  exact Nat.le_add_right _ _

theorem strict {m v p w q : Nat} (h : Across m v p w q) (hp : 0<m) (e : w<v) :
    heat p v < heat q w := by
  obtain ⟨d,k⟩ := gap (Nat.le_of_lt e)
  have pos : 0<d := by
    rw [k] at e
    exact Nat.pos_of_ne_zero (fun t => by rw [t] at e; exact Nat.lt_irrefl _ e)
  rw [k] at h
  rw [k, cubic h]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp pos) pos) pos)

theorem selection {r v p s w q : Nat} (h : Jump r v p s w q)
    (hv : 0<v) (hw : 0<w) (hm : 0<r*v) : Entropy r p s q ↔ w≤v := by
  have c := shared h
  exact Iff.trans (measure r v p s w q hv hw h.left hm)
    ⟨fun e => Nat.le_of_not_gt (fun k => Nat.not_lt_of_ge e (strict (reverse c) hm k)),decline c⟩

def History (r v p : Nat → Nat) (n : Nat) : Prop :=
  ∀ i, i<n → Jump (r i) (v i) (p i) (r (i+1)) (v (i+1)) (p (i+1))

theorem advance (r v p : Nat → Nat) (i : Nat) :
    History r v p (i+1) ↔ History r v p i ∧
      Jump (r i) (v i) (p i) (r (i+1)) (v (i+1)) (p (i+1)) :=
  ⟨fun h => ⟨fun j e => h j (Nat.le_succ_of_le e),h i (Nat.lt_succ_self i)⟩,
   fun h j e => Or.elim (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e))
     (fun k => by rw [k]; exact h.right) (h.left j)⟩

theorem conserve (r v p : Nat → Nat) (n : Nat) (h : History r v p n) :
    Jump (r 0) (v 0) (p 0) (r n) (v n) (p n) := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have t := (advance ..).mp h
    have old := ih t.left
    exact ⟨old.left.trans t.right.left,old.right.left.trans t.right.right.left,
      old.right.right.trans t.right.right.right⟩

theorem entropyGain (r v p : Nat → Nat) (n d : Nat) (h : History r v p n)
    (drop : v 0=v n+d) :
    heat (p n) (v n) = heat (p 0) (v 0) + (r 0*v 0)*d*d*d := by
  have c := shared (conserve r v p n h)
  rw [drop] at c
  rw [drop]
  exact cubic c

theorem ordered (r v p : Nat → Nat) (n : Nat) (h : History r v p n)
    (positive : ∀ i, i≤n → 0<r i ∧ 0<v i ∧ 0<p i)
    (accepted : ∀ i, i<n → Entropy (r i) (p i) (r (i+1)) (p (i+1))) :
    v n ≤ v 0 := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have step := (advance ..).mp h
    have past := positive n (Nat.le_succ _)
    have now := positive _ (Nat.le_refl _)
    have bound := (selection step.right past.right.left now.right.left
      (Nat.mul_pos past.left past.right.left)).mp (accepted n (Nat.lt_succ_self n))
    exact Nat.le_trans bound (ih step.left (fun i e => positive i (Nat.le_succ_of_le e))
      (fun i e => accepted i (Nat.le_succ_of_le e)))

theorem opposite :
    Jump 1 2 2 2 1 10 ∧ Entropy 1 2 2 10 ∧ Jump 2 1 10 1 2 2 ∧ ¬Entropy 2 10 1 2 :=
  ⟨⟨rfl,rfl,rfl⟩,by unfold Entropy heat; decide,⟨rfl,rfl,rfl⟩,by unfold Entropy heat; decide⟩

end Shock

namespace Shock

def massWord (r v : UInt8) : UInt16 := r.toUInt16 * v.toUInt16

def heatWord (p v : UInt8) : UInt32 := (massWord p v).toUInt32 * v.toUInt32

def thrustWord (r v p : UInt8) : UInt32 :=
  let x := heatWord r v
  p.toUInt32 + ((x+x)+(x+x))

def powerWord (r v p : UInt8) : UInt32 :=
  (p.toUInt32 + heatWord r v) * v.toUInt32

def entropyWord (r p s q : UInt8) : UInt8 :=
  if heatWord p s ≤ heatWord q r then 1 else 0

theorem massEquation (r v : UInt8) : massWord r v = r.toUInt16 * v.toUInt16 := rfl

theorem heatEquation (p v : UInt8) :
    heatWord p v = (massWord p v).toUInt32 * v.toUInt32 := rfl

theorem thrustEquation (r v p : UInt8) :
    thrustWord r v p = p.toUInt32 + four (heatWord r v) := rfl

theorem powerEquation (r v p : UInt8) :
    powerWord r v p = (p.toUInt32 + heatWord r v) * v.toUInt32 := rfl

theorem entropyEquation (r p s q : UInt8) :
    entropyWord r p s q = (if heatWord p s ≤ heatWord q r then 1 else 0) := rfl

theorem exactMass (r v : UInt8) :
    (massWord r v).toNat = r.toNat*v.toNat := by
  rw [massEquation]
  have k := Nat.mul_le_mul (Reading.byte r).right (Reading.byte v).right
  exact Reading.noWrap (x:=r.toNat*v.toNat) (n:=65536) (Nat.lt_of_le_of_lt k (by decide))

theorem exactHeat (p v : UInt8) :
    Reading.Fits (heatWord p v) (heat p.toNat v.toNat) (255*255*255) := by
  rw [heatEquation]
  have k : Reading.Fits (massWord p v).toUInt32 (p.toNat*v.toNat) (255*255) :=
    ⟨exactMass p v, Nat.mul_le_mul (Reading.byte p).right (Reading.byte v).right⟩
  exact Reading.times k (Reading.byte v) (by decide)

theorem exactThrust (r v p : UInt8) :
    (thrustWord r v p).toNat = thrust (r.toNat*v.toNat) v.toNat p.toNat := by
  rw [thrustEquation]
  have k := exactHeat r v
  have t := Reading.sum k k (by decide)
  exact (Reading.sum (Reading.byte p) (Reading.sum t t (by decide)) (by decide)).left

theorem exactPower (r v p : UInt8) :
    (powerWord r v p).toNat = power (r.toNat*v.toNat) v.toNat p.toNat := by
  rw [powerEquation]
  have k := Reading.sum (Reading.byte p) (exactHeat r v) (by decide)
  exact (Reading.times k (Reading.byte v) (by decide)).left

theorem exactEntropy (r p s q : UInt8) :
    entropyWord r p s q = 1 ↔ Entropy r.toNat p.toNat s.toNat q.toNat := by
  rw [entropyEquation, Entropy, ← (exactHeat p s).left, ← (exactHeat q r).left]
  constructor
  · intro e
    exact Decidable.byContradiction (fun h => by
      rw [ite_eq_right (show ¬ heatWord p s ≤ heatWord q r from h)] at e
      exact (by decide : (0:UInt8) ≠ 1) e)
  · intro h
    exact ite_eq_left h

def raw (x : Nat → UInt8) (i : Nat) := (x i).toNat

def Same (r v p s w q : UInt8) : Prop :=
  (massWord r v).toNat = (massWord s w).toNat ∧
  (thrustWord r v p).toNat = (thrustWord s w q).toNat ∧
  (powerWord r v p).toNat = (powerWord s w q).toNat

theorem exactJump (r v p s w q : UInt8) :
    Same r v p s w q ↔ Jump r.toNat v.toNat p.toNat s.toNat w.toNat q.toNat := by
  unfold Same Jump
  rw [exactMass, exactMass, exactThrust, exactThrust, exactPower, exactPower]

def Scan (r v p : Nat → UInt8) (n : Nat) : Prop :=
  ∀ i, i<n → Same (r i) (v i) (p i) (r (i+1)) (v (i+1)) (p (i+1))

theorem exactScan (r v p : Nat → UInt8) (n : Nat) :
    Scan r v p n ↔ History (raw r) (raw v) (raw p) n :=
  ⟨fun h i k => (exactJump ..).mp (h i k),fun h i k => (exactJump ..).mpr (h i k)⟩

theorem endRead (r v p : Nat → UInt8) (n : Nat) (h : Scan r v p n) :
    Same (r 0) (v 0) (p 0) (r n) (v n) (p n) :=
  (exactJump ..).mpr (conserve _ _ _ n ((exactScan ..).mp h))

theorem gainRead (r v p : Nat → UInt8) (n d : Nat) (h : Scan r v p n)
    (drop : (v 0).toNat=(v n).toNat+d) :
    (heatWord (p n) (v n)).toNat =
      (heatWord (p 0) (v 0)).toNat + (massWord (r 0) (v 0)).toNat*d*d*d := by
  rw [(exactHeat ..).left,(exactHeat ..).left,exactMass]
  exact entropyGain _ _ _ n d ((exactScan ..).mp h) drop

theorem entropyRead (r v p : Nat → UInt8) (n : Nat) (h : Scan r v p n)
    (first : 0<(v 0).toNat) (last : 0<(v n).toNat)
    (flux : 0<(massWord (r 0) (v 0)).toNat) :
    entropyWord (r 0) (p 0) (r n) (p n) = 1 ↔ (v n).toNat ≤ (v 0).toNat := by
  rw [exactMass] at flux
  exact Iff.trans (exactEntropy ..)
    (selection (conserve _ _ _ n ((exactScan ..).mp h)) first last flux)

theorem trailRead (r v p : Nat → UInt8) (n : Nat) (h : Scan r v p n)
    (positive : ∀ i, i≤n → 0<(r i).toNat ∧ 0<(v i).toNat ∧ 0<(p i).toNat)
    (accepted : ∀ i, i<n → entropyWord (r i) (p i) (r (i+1)) (p (i+1))=1) :
    entropyWord (r 0) (p 0) (r n) (p n) = 1 := by
  have k := positive 0 (Nat.zero_le _)
  have f : 0<(massWord (r 0) (v 0)).toNat := by
    rw [exactMass]
    exact Nat.mul_pos k.left k.right.left
  exact (entropyRead _ _ _ n h k.right.left (positive n (Nat.le_refl _)).right.left f).mpr
    (ordered _ _ _ n ((exactScan ..).mp h) positive
      (fun i e => (exactEntropy ..).mp (accepted i e)))

theorem reversal :
    Same 1 2 2 2 1 10 ∧ Same 2 1 10 1 2 2 ∧
    entropyWord 1 2 2 10=1 ∧ entropyWord 2 10 1 2=0 :=
  ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,rfl,rfl⟩

end Shock
