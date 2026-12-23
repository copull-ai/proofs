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

end Reading
set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace GasLattice

theorem group (a b c : Nat) : a*b*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

theorem spread (a b c : Nat) : (a+b)*c=a*c+b*c := by
  rw [Nat.mul_comm,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

theorem swap (a b c : Nat) : a*b*c=a*c*b := by
  rw [group,Nat.mul_comm b c,← group]

theorem mesh {R : Type} [Mul R] (ma : ∀ a b c : R, a*b*c=a*(b*c))
    (mc : ∀ a b : R, a*b=b*a) (a b c d : R) :
    (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [ma,← ma b,mc b c,ma,← ma a]

theorem grid (a b n : Nat) : (a*b)^n=a^n*b^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,ih,mesh group Nat.mul_comm]

theorem remove (a b t : Nat) (h : a+t≤b+t) : a≤b := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih (Nat.le_of_succ_le_succ h)

theorem power (x n : Nat) : x^n ≤ (x+1)^n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [Nat.pow_succ,Nat.pow_succ]
    exact Nat.mul_le_mul ih (Nat.le_succ x)

theorem lower (x n : Nat) :
    x^n*x + x^n*n ≤ (x+1)^n*x := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have e := Nat.add_le_add (Nat.mul_le_mul_right x ih)
      (Nat.mul_le_mul_right x (power x n))
    rw [spread,swap (x^n) n,← spread ((x+1)^n*x),
        ← Nat.mul_succ ((x+1)^n) x] at e
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_succ (x^n*x) n,← Nat.add_assoc]
    exact e

theorem upper (x n : Nat) :
    (x+1)^n*(x+1) ≤ x^n*(x+1)+(x+1)^n*n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have e := Nat.mul_le_mul_right x ih
    rw [spread,swap (x^n),swap ((x+1)^n) n] at e
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_succ ((x+1)^n*(x+1)),
        Nat.mul_succ ((x+1)^n*(x+1)),← Nat.add_assoc]
    exact Nat.add_le_add_right
      (Nat.le_trans e (Nat.add_le_add_left (Nat.mul_le_mul_right n
        (Nat.mul_le_mul_left ((x+1)^n) (Nat.le_succ x))) _)) _

theorem square (m : Nat) : (m+1)*(m+1)=(m+2)*m+1 := by
  rw [Nat.mul_succ,Nat.succ_mul (m+1),Nat.add_assoc]

theorem first (m x : Nat) (e : x=(m+2)*m) :
    (x+1)^m*(m+1) ≤ x^m*(m+2) := by
  have t := Nat.mul_le_mul_right (m+2) (upper x m)
  rw [spread,swap ((x+1)^m) (x+1),swap (x^m) (x+1),group ((x+1)^m) m,
    Nat.mul_comm m (m+2),← e,Nat.mul_succ ((x+1)^m) (m+1),spread] at t
  have k := Nat.le_trans t (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ x)) _)
  have f := remove _ _ _ k
  rw [Nat.mul_comm _ (x+1),Nat.mul_comm (x^m*(m+2))] at f
  exact Nat.le_of_mul_le_mul_left f (Nat.zero_lt_succ x)

theorem second (m x : Nat) (e : x=(m+2)*m) (pos : 0<m) :
    x^(m+1)*(m+2) ≤ (x+1)^(m+1)*(m+1) := by
  have z : 0<x := by rw [e]; exact Nat.mul_pos (Nat.zero_lt_succ _) pos
  have t := Nat.mul_le_mul_right (m+1) (lower x (m+1))
  rw [spread,swap (x^(m+1)) x,group (x^(m+1)) (m+1) (m+1),square,← e,
      swap ((x+1)^(m+1)) x] at t
  have f := Nat.le_trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left (x^(m+1)) (Nat.le_succ x)) _) t
  rw [← spread,Nat.mul_comm _ x,Nat.mul_comm _ x] at f
  rw [Nat.mul_succ (x^(m+1)) (m+1)]
  exact Nat.le_of_mul_le_mul_left f z

def Ratio (a b c d : Nat) := a*d ≤ c*b

theorem chain {a b c d e f : Nat} (pos : 0<d)
    (h : Ratio a b c d) (k : Ratio c d e f) : Ratio a b e f := by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    d*(a*f) = a*d*f := by rw [Nat.mul_comm a d,group]
    _ ≤ c*b*f := Nat.mul_le_mul_right f h
    _ = b*(c*f) := by rw [Nat.mul_comm c b,group]
    _ ≤ b*(e*d) := Nat.mul_le_mul_left b k
    _ = d*(e*b) := by rw [Nat.mul_comm e d,← group,Nat.mul_comm b d,group,Nat.mul_comm b e]

theorem up (m : Nat) : Ratio ((m+1)^m) (m^m) ((m+2)^(m+1)) ((m+1)^(m+1)) := by
  rw [Ratio,Nat.pow_succ,Nat.pow_succ,← group,swap ((m+2)^m),← grid,← grid,square]
  exact first m _ rfl

theorem down (m : Nat) (p : 0<m) :
    Ratio ((m+2)^(m+2)) ((m+1)^(m+2)) ((m+1)^(m+1)) (m^(m+1)) := by
  rw [Ratio,Nat.pow_succ _ (m+1),Nat.pow_succ _ (m+1),swap ((m+2)^(m+1)),← group,
    ← grid,← grid,square]
  exact second m _ rfl p

theorem mid (m : Nat) : Ratio ((m+1)^m) (m^m) ((m+1)^(m+1)) (m^(m+1)) := by
  rw [Ratio,Nat.pow_succ,Nat.pow_succ,← group,swap ((m+1)^m) (m+1)]
  exact Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem compare (u x : Nat) (p : 0<x) :
    Ratio ((u+1)^u) (u^u) ((x+1)^(x+1)) (x^(x+1)) := by

  have pos (m : Nat) : 0<m^m := by
    cases m with
    | zero => exact Nat.zero_lt_succ 0
    | succ n => exact Nat.pow_pos (Nat.zero_lt_succ n)
  exact Or.elim (Nat.le_total u x)
    (fun h => by
      have push : Ratio ((u+1)^u) (u^u) ((x+1)^x) (x^x) := by
        clear p
        induction h with
        | refl => exact Nat.le_refl _
        | @step n _ ih => exact chain (pos n) ih (up n)
      exact chain (pos x) push (mid x))
    (fun h => by
      have pull : Ratio ((u+1)^(u+1)) (u^(u+1)) ((x+1)^(x+1)) (x^(x+1)) := by
        induction h with
        | refl => exact Nat.le_refl _
        | @step n e ih => exact chain (Nat.pow_pos (Nat.le_trans p e)) (down n (Nat.le_trans p e)) ih
      exact chain (Nat.pow_pos (Nat.le_trans p h)) (mid u) pull)

def weight (n : Nat) := n^n

theorem tangent (u x : Nat) :
    weight (u+1)*(weight x*x) ≤ weight (x+1)*(weight u*(u+1)) := by
  cases x with
  | zero => exact Nat.zero_le _
  | succ x =>
    have d := Nat.mul_le_mul_right (u+1) (compare u (x+1) (Nat.zero_lt_succ _))
    rw [swap ((u+1)^u),group ((x+2)^(x+2)),Nat.pow_succ _ (x+1)] at d
    unfold weight
    rw [Nat.pow_succ (u+1)]
    exact d

end GasLattice
namespace GasLattice

def product {R : Type} [Mul R] (h : R → R) (a b c d : R) :=
  h a*h b*(h c*h d)

theorem collision {R : Type} [Add R] [Mul R] [LE R]
    (ma : ∀ a b c : R, a*b*c=a*(b*c)) (mc : ∀ a b : R, a*b=b*a)
    (mul : ∀ a b c d : R, a≤b → c≤d → a*c≤b*d)
    (tr : ∀ a b c : R, a≤b → b≤c → a≤c)
    (refl : ∀ a : R, a≤a) (h : R → R) (e x y u v : R)
    (slope : ∀ a b : R, h (a+e)*(h b*b) ≤ h (b+e)*(h a*(a+e)))
    (test : (u+e)*(v+e) ≤ x*y)
    (cancel : ∀ a b : R, x*y*a ≤ x*y*b → a≤b) :
    product h x y (u+e) (v+e) ≤ product h (x+e) (y+e) u v := by
  have t := mul _ _ _ _ (slope u x) (slope v y)
  rw [mesh ma mc (h (u+e)) _ (h (v+e)),mesh ma mc (h x) x,
      mesh ma mc (h (x+e)) _ (h (y+e)),mesh ma mc (h u) (u+e),
      ← ma,← ma (h (x+e)*_),mc (h (u+e)*h (v+e)) (h x*h y),
      mc _ (x*y)] at t
  apply cancel
  rw [mc (x*y) (product h (x+e) (y+e) u v)]
  exact tr _ _ _ t (mul _ _ _ _ (refl _) test)

theorem decrease (x y u v : Nat) (test : (u+1)*(v+1)≤x*y) :
    product weight x y (u+1) (v+1) ≤ product weight (x+1) (y+1) u v :=
  collision group Nat.mul_comm (fun _ _ _ _ => Nat.mul_le_mul) (fun _ _ _ => Nat.le_trans)
    Nat.le_refl weight 1 x y u v tangent test
    (fun _ _ h => Nat.le_of_mul_le_mul_left h
      (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.zero_lt_succ u) (Nat.zero_lt_succ v)) test))

structure Pop (R : Type) where
  east : R
  west : R
  north : R
  south : R

def turn {R : Type} (s : Pop R) : Pop R := ⟨s.north,s.south,s.east,s.west⟩

def exponentialH (s : Pop Nat) := product weight s.east s.west s.north s.south

def particles (s : Pop Nat) := s.east+s.west+(s.north+s.south)

def directed (x y u v : Nat) := x+v=u+y

def Sound (s t : Pop Nat) :=
  particles s=particles t ∧ directed s.east s.west t.east t.west ∧
  directed s.north s.south t.north t.south ∧ exponentialH t ≤ exponentialH s

theorem steady (s : Pop Nat) : Sound s s := ⟨rfl,rfl,rfl,Nat.le_refl _⟩

theorem symmetry (s t : Pop Nat) (h : Sound s t) : Sound (turn s) (turn t) := by
  refine ⟨?_,h.right.right.left,h.right.left,?_⟩
  · have e := h.left
    unfold particles at e
    unfold particles turn
    rw [Nat.add_comm (s.east+s.west),Nat.add_comm (t.east+t.west)] at e
    exact e
  · have e := h.right.right.right
    unfold exponentialH product at e
    rw [Nat.mul_comm (weight t.east*weight t.west),Nat.mul_comm (weight s.east*weight s.west)] at e
    exact e

theorem moveMass {R : Type} [Add R]
    (aa : ∀ a b c : R, a+b+c=a+(b+c)) (ac : ∀ a b : R, a+b=b+a)
    (x y u v delta : R) :
    (x+delta+(y+delta))+(u+v)=(x+y)+(u+delta+(v+delta)) := by
  have shift (a b : R) : a+delta+(b+delta) = a+b+(delta+delta) := by
    rw [aa,← aa delta b,ac delta b,aa b,← aa]
  rw [shift,shift,aa (x+y),ac (delta+delta)]

theorem moveDirection {R : Type} [Add R]
    (aa : ∀ a b c : R, a+b+c=a+(b+c)) (ac : ∀ a b : R, a+b=b+a)
    (x y delta : R) : x+delta+y=x+(y+delta) := by
  rw [aa,ac delta y]

theorem transfer (x y u v : Nat) (test : (u+1)*(v+1)≤x*y) :
    Sound ⟨x+1,y+1,u,v⟩ ⟨x,y,u+1,v+1⟩ := by
  refine ⟨?_,?_,?_,decrease _ _ _ _ test⟩
  · exact moveMass Nat.add_assoc Nat.add_comm x y u v 1
  · exact moveDirection Nat.add_assoc Nat.add_comm x y 1
  · exact (moveDirection Nat.add_assoc Nat.add_comm u v 1).symm

def Allowed (a b c d : Nat) : Prop :=
  c<255 ∧ d<255 ∧ (c+1)*(d+1)≤(a-1)*(b-1)

instance decideAllowed (a b c d : Nat) : Decidable (Allowed a b c d) := by
  unfold Allowed
  infer_instance

def forward (s : Pop Nat) : Pop Nat :=
  if Allowed s.east s.west s.north s.south then
    ⟨s.east-1,s.west-1,s.north+1,s.south+1⟩ else s

theorem boundary (a b c d : Nat) :
    (forward ⟨a,b,c,d⟩).north=c+1 ↔ Allowed a b c d := by
  unfold forward
  exact Decidable.byCases (p:=Allowed a b c d)
    (fun h => by rw [ite_eq_left h]; exact ⟨fun _ => h,fun _ => rfl⟩)
    (fun h => by rw [ite_eq_right h]; exact ⟨fun e => False.elim (Nat.ne_of_lt (Nat.lt_succ_self c) e),
      fun e => False.elim (h e)⟩)

theorem preserves (s : Pop Nat) : Sound s (forward s) := by
  obtain ⟨a,b,c,d⟩ := s
  unfold forward
  exact Decidable.byCases (p:=Allowed a b c d)
    (fun h => by
      rw [ite_eq_left h]
      have m := h.right.right
      have pos := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.zero_lt_succ c) (Nat.zero_lt_succ d)) m
      cases a with
      | zero => rw [Nat.zero_sub,Nat.zero_mul] at pos; exact False.elim (Nat.lt_irrefl _ pos)
      | succ x =>
        cases b with
        | zero => rw [Nat.zero_sub,Nat.mul_zero] at pos; exact False.elim (Nat.lt_irrefl _ pos)
        | succ y => exact transfer x y c d m)
    (fun h => by rw [ite_eq_right h]; exact steady _)

def step (s : Pop Nat) (reverse : Bool) :=
  if reverse then turn (forward (turn s)) else forward s

theorem advance (s : Pop Nat) (reverse : Bool) : Sound s (step s reverse) := by
  cases reverse with
  | false => exact preserves _
  | true => exact symmetry _ _ (preserves (turn s))

theorem cancelSum (a b t : Nat) (h : a+t=b+t) : a=b := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih (Nat.succ.inj h)

theorem through {a b c d e f : Nat} (h : directed a b c d) (k : directed c d e f) :
    directed a b e f := by
  unfold directed at *
  apply cancelSum _ _ d
  rw [Nat.add_right_comm a,h,Nat.add_right_comm c,k,Nat.add_right_comm e]

theorem append {s t u : Pop Nat} (h : Sound s t) (k : Sound t u) : Sound s u :=
  ⟨h.left.trans k.left,through h.right.left k.right.left,
   through h.right.right.left k.right.right.left,Nat.le_trans k.right.right.right h.right.right.right⟩

def evolution (s : Pop Nat) (dir : Nat → Bool) : Nat → Pop Nat
  | 0 => s
  | i+1 => step (evolution s dir i) (dir i)

theorem history (s : Pop Nat) (dir : Nat → Bool) (n : Nat) :
    Sound s (evolution s dir n) := by
  induction n with
  | zero => exact steady _
  | succ i ih => exact append ih (advance _ _)

theorem witness :
    forward ⟨2,2,0,0⟩=⟨1,1,1,1⟩ ∧
    exponentialH ⟨1,1,1,1⟩ < exponentialH ⟨2,2,0,0⟩ ∧
    1*1≥0*2 ∧ exponentialH ⟨1,1,0,2⟩ < exponentialH ⟨0,0,1,3⟩ :=
  ⟨rfl,by decide,by decide,by decide⟩

end GasLattice
namespace GasLattice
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

theorem wordDiff (a v : UInt8) (h : v≤a) : (a-v).toNat = a.toNat-v.toNat := by
  have q : 256-v.toNat+a.toNat = 256+(a.toNat-v.toNat) := by
    have d := diff (a:=a.toNat) (v:=v.toNat) h
    have k := diff (Nat.le_of_lt (UInt8.toNat_lt v))
    calc
      _ = 256-v.toNat+((a.toNat-v.toNat)+v.toNat) := congrArg (fun z => 256-v.toNat+z) d.symm
      _ = _ := by rw [Nat.add_comm (a.toNat-_),← Nat.add_assoc,k]
  change (256-v.toNat+a.toNat)%256=_
  rw [q,oneLap (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (UInt8.toNat_lt a))]

theorem small (x y : UInt8) :
    (x.toUInt16*y.toUInt16).toNat = x.toNat*y.toNat :=
  Reading.noWrap (x:=x.toNat*y.toNat) (n:=65536)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Reading.byte x).right (Reading.byte y).right) (by decide))
def debitWord (x : UInt8) : UInt8 := if 1≤x then x-1 else 0
def creditWord (x : UInt8) : UInt8 := if x<255 then x+1 else x
def pairWord (x y : UInt8) : UInt16 := x.toUInt16 * y.toUInt16
def massWord (a b c d : UInt8) : UInt16 :=
  (a.toUInt16+b.toUInt16)+(c.toUInt16+d.toUInt16)
def gateWord (a b c d : UInt8) : UInt8 :=
  if c<255 then
    if d<255 then
      if pairWord (creditWord c) (creditWord d) ≤ pairWord (debitWord a) (debitWord b)
      then 1 else 0
    else 0
  else 0

theorem debitEquation (x : UInt8) : debitWord x = (if 1≤x then x-1 else 0) := rfl
theorem creditEquation (x : UInt8) : creditWord x = (if x<255 then x+1 else x) := rfl
theorem pairEquation (x y : UInt8) : pairWord x y = x.toUInt16*y.toUInt16 := rfl
theorem massEquation (a b c d : UInt8) :
    massWord a b c d = (a.toUInt16+b.toUInt16)+(c.toUInt16+d.toUInt16) := rfl
theorem gateEquation (a b c d : UInt8) :
    gateWord a b c d =
      (if c<255 then if d<255 then
        if pairWord (creditWord c) (creditWord d) ≤ pairWord (debitWord a) (debitWord b)
        then 1 else 0 else 0 else 0) := rfl

theorem exactDebit (x : UInt8) : (debitWord x).toNat = x.toNat-1 := by
  rw [debitEquation]
  exact Decidable.byCases (p:=(1:UInt8)≤x)
    (fun h => by rw [ite_eq_left h]; exact wordDiff x 1 h)
    (fun h => by
      have z : x.toNat≤0 := Nat.le_of_lt_succ (Nat.lt_of_not_ge h)
      rw [ite_eq_right h,Nat.eq_zero_of_le_zero z]
      rfl)

theorem exactCredit (x : UInt8) :
    (creditWord x).toNat = if x.toNat<255 then x.toNat+1 else x.toNat := by
  rw [creditEquation]
  exact Decidable.byCases (p:=x<255)
    (fun h => by
      rw [ite_eq_left h,ite_eq_left (show x.toNat<255 from h)]
      exact Reading.noWrap (x:=x.toNat+1) (n:=256) (Nat.succ_lt_succ h))
    (fun h => by rw [ite_eq_right h,ite_eq_right (show ¬ x.toNat<255 from h)])

theorem exactPair (x y : UInt8) : (pairWord x y).toNat = x.toNat*y.toNat := by
  rw [pairEquation]
  exact small x y

theorem exactMass (a b c d : UInt8) :
    (massWord a b c d).toNat = a.toNat+b.toNat+(c.toNat+d.toNat) := by
  rw [massEquation]
  have s := Nat.add_le_add (Reading.byte a).right (Reading.byte b).right
  have t := Nat.add_le_add (Reading.byte c).right (Reading.byte d).right
  change ((a.toNat+b.toNat)%65536+(c.toNat+d.toNat)%65536)%65536=_
  rw [Reading.noWrap (Nat.lt_of_le_of_lt s (by decide : 255+255<65536)),
      Reading.noWrap (Nat.lt_of_le_of_lt t (by decide : 255+255<65536)),
      Reading.noWrap (Nat.lt_of_le_of_lt (Nat.add_le_add s t) (by decide : 510+510<65536))]

theorem exactGate (a b c d : UInt8) :
    gateWord a b c d = (if Allowed a.toNat b.toNat c.toNat d.toNat then 1 else 0) := by
  rw [gateEquation]
  have yes (h : Allowed a.toNat b.toNat c.toNat d.toNat) :
      pairWord (creditWord c) (creditWord d) ≤ pairWord (debitWord a) (debitWord b) := by
    change (pairWord _ _).toNat ≤ (pairWord _ _).toNat
    rw [exactPair,exactPair,exactDebit,exactDebit,exactCredit,exactCredit,ite_eq_left h.left,
        ite_eq_left h.right.left]
    exact h.right.right
  have no (h : ¬ Allowed a.toNat b.toNat c.toNat d.toNat)
      (u : c<255) (v : d<255) :
      ¬pairWord (creditWord c) (creditWord d) ≤ pairWord (debitWord a) (debitWord b) := by
    intro e
    change (pairWord _ _).toNat ≤ (pairWord _ _).toNat at e
    rw [exactPair,exactPair,exactDebit,exactDebit,exactCredit,exactCredit,
        ite_eq_left (show c.toNat<255 from u),ite_eq_left (show d.toNat<255 from v)] at e
    exact h ⟨u,v,e⟩
  exact Decidable.byCases (p:=Allowed a.toNat b.toNat c.toNat d.toNat)
    (fun h => by rw [ite_eq_left h,ite_eq_left (show c<255 from h.left),
      ite_eq_left (show d<255 from h.right.left),ite_eq_left (yes h)])
    (fun h => by
      rw [ite_eq_right h]
      exact Decidable.byCases (p:=c<255)
        (fun u => by
          rw [ite_eq_left u]
          exact Decidable.byCases (p:=d<255)
            (fun v => by rw [ite_eq_left v,ite_eq_right (no h u v)])
            (fun v => ite_eq_right v))
        (fun u => ite_eq_right u))

def decode (s : Pop UInt8) : Pop Nat :=
  ⟨s.east.toNat,s.west.toNat,s.north.toNat,s.south.toNat⟩

def collide (s : Pop UInt8) : Pop UInt8 :=
  if gateWord s.east s.west s.north s.south=1 then
    ⟨debitWord s.east,debitWord s.west,creditWord s.north,creditWord s.south⟩ else s

theorem exactCollision (s : Pop UInt8) : decode (collide s)=forward (decode s) := by
  obtain ⟨a,b,c,d⟩ := s
  unfold collide forward decode
  dsimp only
  rw [exactGate]
  exact Decidable.byCases (p:=Allowed a.toNat b.toNat c.toNat d.toNat)
    (fun h => by
      rw [ite_eq_left h,ite_eq_left h,ite_eq_left (Eq.refl _)]
      dsimp only
      rw [exactDebit,exactDebit,exactCredit,exactCredit,ite_eq_left h.left,ite_eq_left h.right.left])
    (fun h => by rw [ite_eq_right h,ite_eq_right h,ite_eq_right (by decide : (0:UInt8) ≠ 1)])

def run (s : Pop UInt8) (dir : Nat → Bool) : Nat → Pop UInt8
  | 0 => s
  | i+1 => if dir i then turn (collide (turn (run s dir i))) else collide (run s dir i)

theorem exactRun (s : Pop UInt8) (dir : Nat → Bool) (n : Nat) :
    decode (run s dir n) = evolution (decode s) dir n := by
  have t (r : Pop UInt8) : decode (turn r) = turn (decode r) := rfl
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,evolution,step]
    exact Decidable.byCases (p:=dir n=true)
      (fun h => by rw [ite_eq_left h,ite_eq_left h,t,exactCollision,t,ih])
      (fun h => by rw [ite_eq_right h,ite_eq_right h,exactCollision,ih])

def rawMass (s : Pop UInt8) := (massWord s.east s.west s.north s.south).toNat

theorem output (s : Pop UInt8) (dir : Nat → Bool) (n : Nat) :
    Sound (decode s) (decode (run s dir n)) := by
  rw [exactRun]
  exact history _ _ _

theorem massRead (s : Pop UInt8) (dir : Nat → Bool) (n : Nat) :
    rawMass s = rawMass (run s dir n) := by
  unfold rawMass
  rw [exactMass,exactMass]
  exact (output s dir n).left

theorem entropyRead (s : Pop UInt8) (dir : Nat → Bool) (n : Nat) :
    exponentialH (decode (run s dir n)) ≤ exponentialH (decode s) :=
  (output s dir n).right.right.right

theorem endpoints :
    gateWord 2 2 0 0=1 ∧ gateWord 1 1 0 2=0 ∧ gateWord 255 255 255 0=0 ∧
    run ⟨0,0,4,4⟩ (fun _ => true) 2=⟨2,2,2,2⟩ := ⟨rfl,rfl,rfl,rfl⟩

end GasLattice
