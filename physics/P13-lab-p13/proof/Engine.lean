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

theorem times {a b : UInt32} {x y m n : Nat}
    (h : Fits a x m) (k : Fits b y n) (room : m * n < 4294967296) :
    Fits (a*b) (x*y) (m*n) :=
  have bound := Nat.mul_le_mul h.right k.right
  have eval : (a*b).toNat = (a.toNat * b.toNat) % 4294967296 := rfl
  ⟨by rw [eval, h.left, k.left, noWrap (Nat.lt_of_le_of_lt bound room)], bound⟩

end Reading
set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Engine

def total {R : Type} [Add R] (z : R) (f : Nat → R) : Nat → R
  | 0 => z
  | i+1 => total z f i + f i

structure Heat (R : Type) where
  take : Nat → R
  give : Nat → R
  start : R
  finish : R

section Flux
variable {R : Type} [Add R] [Mul R]

def parallel (f g : Heat R) : Heat R :=
  ⟨fun i => f.take i + g.take i, fun i => f.give i + g.give i,
   f.start + g.start, f.finish + g.finish⟩

omit [Add R] in
def repeatCycle (k : R) (f : Heat R) : Heat R :=
  ⟨fun i => k*f.take i,fun i => k*f.give i,k*f.start,k*f.finish⟩

def bank (z base : R) (theta : Nat → R) (n : Nat) (u v : Nat → R) : Heat R :=
  ⟨fun i => theta i*v i,fun i => theta i*u i,
    base*total z u n, base*total z v n⟩

structure Plan [LE R] (z base : R) (theta : Nat → R) (n : Nat) (active : Heat R → Prop) : Prop where
  combine : ∀ f g, active f → active g → active (parallel f g)
  repeatable : ∀ k f, active f → active (repeatCycle k f)
  reversible : ∀ u v, active (bank z base theta n u v)
  kelvin : ∀ f, active f → (∀ i, i<n → f.take i = f.give i) → f.start ≤ f.finish

def Clausius [LE R] (z : R) (w : Nat → R) (n : Nat) (f : Heat R) :=
  total z (fun i => w i*f.take i) n ≤ total z (fun i => w i*f.give i) n

theorem close [LE R]
    (ac : ∀ a b : R, a+b=b+a)
    (ma : ∀ a b c : R, a*b*c=a*(b*c))
    (z base q : R) (za : ∀ a : R, z+a=a) (mz : ∀ a : R, a*z=z)
    (positive : ∀ a b : R, base*a≤base*b → a≤b)
    (theta w : Nat → R) (n : Nat) (same : ∀ i, i<n → theta i*w i=q)
    (active : Heat R → Prop) (law : Plan z base theta n active)
    (f : Heat R) (realized : active f) (outside : f.start=z ∧ f.finish=z) :
    Clausius z w n f := by
  let g := bank z base theta n (fun i => w i*f.take i) (fun i => w i*f.give i)
  have built := law.combine (repeatCycle q f) g (law.repeatable q f realized)
    (law.reversible _ _)
  have balanced : ∀ i, i<n → (parallel (repeatCycle q f) g).take i =
      (parallel (repeatCycle q f) g).give i := by
    intro i e
    change q*f.take i + theta i*(w i*f.give i) = q*f.give i + theta i*(w i*f.take i)
    rw [← ma,← ma,same i e,ac]
  have result := law.kelvin _ built balanced
  change q*f.start + base*total z (fun i => w i*f.take i) n ≤
         q*f.finish + base*total z (fun i => w i*f.give i) n at result
  rw [outside.left,outside.right,mz,za,za] at result
  exact positive _ _ result

theorem engineLaw [LE R]
    (ac : ∀ a b : R, a+b=b+a)
    (left : ∀ a b c : R, a*(b+c)=a*b+a*c)
    (right : ∀ a b c : R, (a+b)*c=a*c+b*c)
    (cancel : ∀ a b t : R, a+t≤b+t ↔ a≤b)
    (c d x y : R) :
    (c*(x+y)≤(c+d)*y ↔ c*x≤d*y) ∧
    ((c+d)*x≤d*(x+y) ↔ c*x≤d*y) := by
  constructor
  · rw [left,right,ac (c*y) (d*y)]
    exact cancel _ _ _
  · rw [right,left,ac (d*x) (d*y)]
    exact cancel _ _ _

end Flux

theorem group (a b c : Nat) : a*b*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

theorem spread (a b c : Nat) : (a+b)*c=a*c+b*c := by
  rw [Nat.mul_comm,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

theorem strip (a b t : Nat) : a+t≤b+t ↔ a≤b := by
  constructor
  · intro h
    induction t with
    | zero => exact h
    | succ t ih => exact ih (Nat.le_of_succ_le_succ h)
  · exact fun h => Nat.add_le_add_right h _

def Exchange (c d x y : Nat) := c*(x+y)≤(c+d)*y
def Carnot (c d x y : Nat) := (c+d)*x≤d*(x+y)
def Check (c d x y : Nat) := c*x≤d*y

theorem equivalence (c d x y : Nat) :
    (Exchange c d x y ↔ Check c d x y) ∧ (Carnot c d x y ↔ Check c d x y) :=
  engineLaw Nat.add_comm Nat.mul_add spread strip c d x y

def profile (a b : Nat) : Nat → Nat
  | 0 => a
  | _+1 => b

def cycle (x y : Nat) : Heat Nat := ⟨profile (x+y) 0,profile 0 y,0,0⟩

theorem physical (c d x y b : Nat) (positive : 0<b)
    (active : Heat Nat → Prop)
    (law : Plan 0 b (profile (c+d) c) 2 active)
    (realized : active (cycle x y)) : Exchange c d x y := by
  have shared : ∀ i, i<2 → profile (c+d) c i * profile c (c+d) i = (c+d)*c := by
    intro i _
    cases i with
    | zero => rfl
    | succ i => exact Nat.mul_comm c (c+d)
  have t := close Nat.add_comm group 0 b _ Nat.zero_add Nat.mul_zero
    (fun _ _ h => Nat.le_of_mul_le_mul_left h positive)
    _ _ 2 shared active law _ realized ⟨rfl,rfl⟩
  change 0+c*(x+y)+(c+d)*0 ≤ 0+c*0+(c+d)*y at t
  rw [Nat.zero_add,Nat.mul_zero,Nat.add_zero,Nat.mul_zero,Nat.zero_add] at t
  exact t

theorem sharp (c d r : Nat) :
    c*(d*r+c*r)=(c+d)*(c*r) ∧ (c+d)*(d*r)=d*(d*r+c*r) := by
  rw [Nat.add_comm (d*r),← spread c d r,← group,← group (c+d) c,
      ← group (c+d) d,← group d,Nat.mul_comm c (c+d),Nat.mul_comm d (c+d)]
  exact ⟨rfl,rfl⟩

theorem noWork (c x y : Nat) (cold : 0<c) (h : Carnot c 0 x y) : x=0 := by
  have t := (equivalence ..).right.mp h
  have e : c*x≤c*0 := by
    unfold Check at t
    rw [Nat.zero_mul] at t
    exact t
  exact Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_left e cold)

def amount (f : Nat → Nat) (s : Nat) := total 0 (fun i => f (s+i))
def Controls (c d : Nat) (x y : Nat → Nat) (n : Nat) :=
  ∀ i, i<n → Check c d (x i) (y i)
def Limits (c d : Nat) (x y : Nat → Nat) (n : Nat) :=
  ∀ s m, s+m≤n → Exchange c d (amount x s m) (amount y s m) ∧
    Carnot c d (amount x s m) (amount y s m)

theorem advance (x : Nat → Nat) (s m : Nat) :
    amount x s (m+1)=amount x s m+x (s+m) := rfl

theorem accumulated (c d : Nat) (x y : Nat → Nat) (n : Nat)
    (accepted : Controls c d x y n) (s m : Nat) (e : s+m≤n) :
    Check c d (amount x s m) (amount y s m) := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    rw [advance,advance,Check,Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add (ih (Nat.le_of_succ_le e)) (accepted _ e)

theorem windows (c d : Nat) (x y : Nat → Nat) (n : Nat) :
    Controls c d x y n ↔ Limits c d x y n := by
  constructor
  · intro h s m e
    have k := accumulated c d x y n h s m e
    exact ⟨(equivalence ..).left.mpr k,(equivalence ..).right.mpr k⟩
  · intro h i e
    have k := (h i 1 e).right
    rw [advance,advance] at k
    change Carnot c d (0+x i) (0+y i) at k
    rw [Nat.zero_add,Nat.zero_add] at k
    exact (equivalence ..).right.mp k

end Engine
namespace Engine

theorem swap (a b c : Nat) : a*(b*c)=b*(a*c) := by
  rw [← group,Nat.mul_comm a b,group]

theorem weave (a b c d : Nat) : (a+b)+(c+d)=(a+c)+(b+d) := by
  rw [Nat.add_assoc,← Nat.add_assoc b,Nat.add_comm b c,Nat.add_assoc,← Nat.add_assoc a]

theorem sums (f g h : Nat → Nat) (n : Nat) (e : ∀ i, i<n → f i=g i+h i) :
    total 0 f n=total 0 g n+total 0 h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,total,ih (fun i t => e i (Nat.le_succ_of_le t)),e n (Nat.lt_succ_self _),weave]

theorem factors (k : Nat) (f g : Nat → Nat) (n : Nat)
    (e : ∀ i, i<n → f i=k*g i) : total 0 f n=k*total 0 g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,ih (fun i t => e i (Nat.le_succ_of_le t)),e n (Nat.lt_succ_self _),Nat.mul_add]

def cost (q b : Nat) (w : Nat → Nat) (n t : Nat) (f : Nat → Nat) :=
  q*t+b*total 0 (fun i => w i*f i) n

def Budget (q b : Nat) (w : Nat → Nat) (n : Nat) (f : Heat Nat) :=
  cost q b w n f.start f.take ≤ cost q b w n f.finish f.give

theorem costSum (q b : Nat) (w : Nat → Nat) (n x y : Nat) (f g : Nat → Nat) :
    cost q b w n (x+y) (fun i => f i+g i)=cost q b w n x f+cost q b w n y g := by
  unfold cost
  rw [sums _ (fun i => w i*f i) (fun i => w i*g i) n (fun i _ => Nat.mul_add _ _ _),
      Nat.mul_add,Nat.mul_add,weave]

theorem costScale (q b : Nat) (w : Nat → Nat) (n k x : Nat) (f : Nat → Nat) :
    cost q b w n (k*x) (fun i => k*f i)=k*cost q b w n x f := by
  unfold cost
  rw [factors k _ (fun i => w i*f i) n (fun i _ => swap _ _ _),
      swap q k,swap b k,← Nat.mul_add]

theorem costPump (q b : Nat) (theta w : Nat → Nat) (n : Nat)
    (same : ∀ i, i<n → theta i*w i=q) (u v : Nat → Nat) :
    cost q b w n (b*total 0 u n) (fun i => theta i*v i)=
      q*(b*total 0 u n)+q*(b*total 0 v n) := by
  have t : ∀ i, i<n → w i*(theta i*v i)=q*v i := by
    intro i e
    rw [← group,Nat.mul_comm (w i),same i e]
  unfold cost
  rw [factors q _ v n t,swap b q]

theorem cone (q b : Nat) (theta w : Nat → Nat) (n : Nat)
    (same : ∀ i, i<n → theta i*w i=q) (pos : 0<q) :
    Plan 0 b theta n (Budget q b w n) := by
  constructor
  · intro f g h k
    unfold Budget parallel
    dsimp only
    rw [costSum,costSum]
    exact Nat.add_le_add h k
  · intro k f h
    unfold Budget repeatCycle
    dsimp only
    rw [costScale,costScale]
    exact Nat.mul_le_mul_left k h
  · intro u v
    unfold Budget bank
    dsimp only
    rw [costPump q b theta w n same,costPump q b theta w n same,
        Nat.add_comm (q*(b*total 0 u n))]
    exact Nat.le_refl _
  · intro f h balanced
    have e : total 0 (fun i => w i*f.take i) n = total 0 (fun i => w i*f.give i) n := by
      clear h same
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [total,total,ih (fun i t => balanced i (Nat.le_succ_of_le t)),balanced n (Nat.lt_succ_self _)]
    unfold Budget cost at h
    rw [e] at h
    exact Nat.le_of_mul_le_mul_left ((strip ..).mp h) pos

theorem attainable (c d x y : Nat) (pos : 0<c) :
    (∃ active, Plan 0 1 (profile (c+d) c) 2 active ∧ active (cycle x y)) ↔ Carnot c d x y := by
  have t := equivalence c d x y
  constructor
  · intro h
    obtain ⟨active,law,realized⟩ := h
    exact t.right.mpr (t.left.mp (physical _ _ _ _ 1 (by decide) active law realized))
  · intro h
    have shared : ∀ i, i<2 → profile (c+d) c i * profile c (c+d) i = (c+d)*c := by
      intro i _
      cases i with
      | zero => rfl
      | succ i => exact Nat.mul_comm c (c+d)
    refine ⟨_,cone _ 1 _ _ 2 shared (Nat.mul_pos (Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _)) pos),?_⟩
    change 0+1*(0+c*(x+y)+(c+d)*0) ≤ 0+1*(0+c*0+(c+d)*y)
    rw [Nat.mul_zero,Nat.add_zero,Nat.mul_zero,Nat.one_mul,Nat.one_mul,
        Nat.zero_add,Nat.zero_add,Nat.zero_add,Nat.zero_add]
    exact t.left.mpr (t.right.mp h)

end Engine
namespace Engine

def heatWord (x y : UInt8) : UInt16 := x.toUInt16 + y.toUInt16
def pairWord (a b : UInt8) : UInt16 := a.toUInt16 * b.toUInt16
def scaleWord (a b t : UInt8) : UInt32 := (heatWord a b).toUInt32 * t.toUInt32
def checkWord (c d x y : UInt8) : UInt8 :=
  if pairWord c x ≤ pairWord d y then 1 else 0

theorem heatEquation (x y : UInt8) : heatWord x y = x.toUInt16+y.toUInt16 := rfl
theorem pairEquation (a b : UInt8) : pairWord a b = a.toUInt16*b.toUInt16 := rfl
theorem scaleEquation (a b t : UInt8) :
    scaleWord a b t = (heatWord a b).toUInt32*t.toUInt32 := rfl
theorem checkEquation (c d x y : UInt8) :
    checkWord c d x y = (if pairWord c x≤pairWord d y then 1 else 0) := rfl

theorem exactHeat (x y : UInt8) : (heatWord x y).toNat = x.toNat+y.toNat := by
  rw [heatEquation]
  exact Reading.noWrap (x:=x.toNat+y.toNat) (n:=65536)
    (Nat.lt_of_le_of_lt (Nat.add_le_add (Reading.byte x).right (Reading.byte y).right) (by decide))

theorem exactPair (a b : UInt8) : (pairWord a b).toNat = a.toNat*b.toNat := by
  rw [pairEquation]
  exact Reading.noWrap (x:=a.toNat*b.toNat) (n:=65536)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Reading.byte a).right (Reading.byte b).right) (by decide))

theorem exactScale (a b t : UInt8) :
    (scaleWord a b t).toNat = (a.toNat+b.toNat)*t.toNat := by
  rw [scaleEquation]
  have s : Reading.Fits (heatWord a b).toUInt32 (a.toNat+b.toNat) (255+255) :=
    ⟨exactHeat ..,Nat.add_le_add (Reading.byte a).right (Reading.byte b).right⟩
  exact (Reading.times s (Reading.byte t) (by decide)).left

theorem exactCheck (c d x y : UInt8) :
    checkWord c d x y = (if c.toNat*x.toNat≤d.toNat*y.toNat then 1 else 0) := by
  rw [checkEquation,← exactPair,← exactPair]
  rfl

theorem pass (c d x y : UInt8) :
    checkWord c d x y=1 ↔ Check c.toNat d.toNat x.toNat y.toNat := by
  rw [exactCheck]
  exact ⟨fun h => Decidable.byContradiction (p:=c.toNat*x.toNat≤d.toNat*y.toNat)
    (fun e => by rw [ite_eq_right e] at h; exact (by decide : (0:UInt8) ≠ 1) h),
    fun e => ite_eq_left e⟩

def val (x : Nat → UInt8) (i : Nat) := (x i).toNat

def monitor (a c d : UInt8) (x y : Nat → UInt8) : Nat → UInt8
  | 0 => a
  | n+1 => if checkWord c d (x n) (y n)=1 then monitor a c d x y n else 0

theorem exactMonitor (a c d : UInt8) (x y : Nat → UInt8) (n : Nat) :
    (Controls c.toNat d.toNat (val x) (val y) n → monitor a c d x y n=a) ∧
    (monitor a c d x y n≠0 → Controls c.toNat d.toNat (val x) (val y) n) := by
  induction n with
  | zero => exact ⟨fun _ => rfl,fun _ i e => False.elim (Nat.not_lt_zero i e)⟩
  | succ n ih =>
    rw [monitor]
    constructor
    · intro h
      rw [ite_eq_left ((pass ..).mpr (h n (Nat.lt_succ_self _)))]
      exact ih.left (fun i e => h i (Nat.le_succ_of_le e))
    · intro h
      have u : checkWord c d (x n) (y n)=1 :=
        Decidable.byContradiction (fun e => by rw [ite_eq_right e] at h; exact h rfl)
      rw [ite_eq_left u] at h
      intro i e
      exact Or.elim (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e))
        (fun z => by rw [z]; exact (pass ..).mp u) (ih.right h i)

def Ledger (c d : UInt8) (x y : Nat → UInt8) (s m : Nat) :=
  amount (fun i => (scaleWord (x i) (y i) c).toNat) s m ≤
    amount (fun i => (scaleWord c d (y i)).toNat) s m ∧
  amount (fun i => (scaleWord c d (x i)).toNat) s m ≤
    amount (fun i => (scaleWord (x i) (y i) d).toNat) s m

theorem straight (c d : UInt8) (x : Nat → UInt8) (s m : Nat) :
    amount (fun i => (scaleWord c d (x i)).toNat) s m =
      (c.toNat+d.toNat)*amount (val x) s m :=
  factors _ _ _ m (fun _ _ => exactScale ..)

theorem thermal (b : UInt8) (x y : Nat → UInt8) (s m : Nat) :
    amount (fun i => (scaleWord (x i) (y i) b).toNat) s m =
      b.toNat*(amount (val x) s m+amount (val y) s m) := by
  have t := factors b.toNat
    (fun i => (scaleWord (x (s+i)) (y (s+i)) b).toNat)
    (fun i => val x (s+i)+val y (s+i)) m
    (fun _ _ => by rw [exactScale,Nat.mul_comm]; rfl)
  rw [sums _ (fun i => val x (s+i)) (fun i => val y (s+i)) m (fun _ _ => rfl)] at t
  exact t

theorem exactLedger (c d : UInt8) (x y : Nat → UInt8) (s m : Nat) :
    Ledger c d x y s m ↔
      Exchange c.toNat d.toNat (amount (val x) s m) (amount (val y) s m) ∧
      Carnot c.toNat d.toNat (amount (val x) s m) (amount (val y) s m) := by
  rw [Ledger,thermal,straight,straight,thermal]
  exact Iff.rfl

theorem readLimits (a c d : UInt8) (x y : Nat → UInt8) (n : Nat) (live : a≠0) :
    monitor a c d x y n≠0 ↔ ∀ s m, s+m≤n → Ledger c d x y s m := by
  have t := exactMonitor a c d x y n
  exact ⟨fun h s m e => (exactLedger ..).mpr ((windows ..).mp (t.right h) s m e),
    fun h => by
      have z := (windows ..).mpr (fun s m e => (exactLedger ..).mp (h s m e))
      rw [t.left z]
      exact live⟩

theorem readPhysical (c d : UInt8) (x y : Nat → UInt8) (n b : Nat)
    (positive : 0<b) (active : Heat Nat → Prop)
    (law : Plan 0 b (profile (c.toNat+d.toNat) c.toNat) 2 active)
    (realized : ∀ i, i<n → active (cycle (val x i) (val y i))) :
    ∀ s m, s+m≤n → Ledger c d x y s m := by
  have k : Controls c.toNat d.toNat (val x) (val y) n :=
    fun i e => (equivalence ..).left.mp (physical _ _ _ _ b positive active law (realized i e))
  have ok : (1:UInt8)≠0 := by decide
  apply (readLimits 1 c d x y n ok).mp
  rw [(exactMonitor ..).left k]
  exact ok

theorem examples :
    checkWord 3 2 2 3=1 ∧ checkWord 3 2 3 3=0 ∧ checkWord 3 2 1 3=1 ∧
    scaleWord 255 255 255=130050 ∧ heatWord 255 255=510 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Engine
