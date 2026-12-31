set_option genInjectivity false

/-
SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
Copyright (c) 2026 Natsuki Yamaguchi. "Copull"
https://copull.ai
https://github.com/copull-ai/proofs
Academic noncommercial use only. No patent license is granted.

Module and theorem architecture
The square-level comparison transports cusp eigenfunctions through a finite unit quotient.
Two-jet and period identities isolate the analytic input to square_level_spectrum_iff.
A five-cycle separates two integral lattices with identical rational operator data.
Simultaneous density recovers multiplicities and continuous entries from a trace.
Field conjugation and multiquadratic quotients distinguish local and global tests.
Packet.step records a conjugated cell and follows an even character along every stream.
UnitProduct.step checks a common residue for every character of a fixed level.
-/

namespace Bridge

class Abel (K : Type) extends Add K, Zero K, Neg K where
  assoc (x y z : K) : x + y + z = x + (y + z)
  comm (x y : K) : x + y = y + x
  zeroAdd (x : K) : 0 + x = x
  opposite (x : K) : x + -x = 0

class Scalar (K : Type) extends Abel K, Mul K, One K where
  times (x y z : K) : x * y * z = x * (y * z)
  swap (x y : K) : x * y = y * x
  unit (x : K) : 1 * x = x
  distrib (x y z : K) : x * (y + z) = x * y + x * z

end Bridge

namespace Bridge
open Abel Scalar

section
variable {K : Type} [Abel K]

theorem addZero (x : K) : x + 0 = x :=
  (comm _ _).trans (zeroAdd x)

theorem negAdd (x : K) : -x + x = 0 :=
  (comm _ _).trans (opposite x)

theorem remove (x y : K) : x + (-x + y) = y := by
  rw [← assoc, opposite, zeroAdd]

theorem cancel {s x y : K} (h : s + x = s + y) : x = y := by
  have e := congrArg (fun z => -s + z) h
  change -s + (s + x) = -s + (s + y) at e
  rw [← assoc, ← assoc, negAdd, zeroAdd, zeroAdd] at e
  exact e

theorem switch (x y z : K) : x + (y + z) = y + (x + z) := by
  rw [← assoc, comm x y, assoc]

theorem shuffle (a b c d : K) : a + b + (c + d) = a + c + (b + d) := by
  rw [assoc, switch b c, ← assoc]

theorem diffZero {a b : K} : -a + b = 0 ↔ a = b := by
  constructor
  · intro h
    exact (cancel (h.trans (negAdd a).symm)).symm
  · intro h
    rw [h, negAdd]

theorem negNeg (a : K) : - -a = a :=
  cancel ((opposite (-a)).trans (negAdd a).symm)

theorem negZero : -(0 : K) = 0 :=
  (zeroAdd _).symm.trans (opposite 0)

theorem negSum (a b : K) : -(a + b) = -a + -b := by
  apply cancel (s := a + b)
  rw [opposite, shuffle, opposite, opposite, zeroAdd]

end

section
variable {K : Type} [Scalar K]

theorem mulOne (a : K) : a * 1 = a :=
  (swap _ _).trans (unit a)

theorem mulZero (a : K) : a * 0 = 0 := by
  apply cancel (s := a * 0)
  rw [← distrib, zeroAdd, addZero]

theorem zeroMul (a : K) : 0 * a = 0 :=
  (swap _ _).trans (mulZero a)

theorem mulNeg (a b : K) : a * -b = -(a * b) := by
  apply cancel (s := a * b)
  rw [← distrib, opposite, mulZero, opposite]

theorem negMul (a b : K) : -a * b = -(a * b) := by
  rw [swap, mulNeg, swap]

theorem expand (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [swap, distrib, swap c a, swap c b]

theorem commute (a b c : K) : a * (b * c) = b * (a * c) := by
  rw [← times, swap a b, times]

theorem pair (a b c d : K) : a * b * (c * d) = a * c * (b * d) := by
  rw [times, commute b c, ← times]

end
end Bridge

/- I. The principal congruence subgroup and the square-level spectrum. -/

namespace Bridge
open Abel Scalar

/- At the large level a cell (a,b,q,d) means c = n²q. At the small
   level it means that BOTH off-diagonal entries are multiples of n. -/
structure Mat (K : Type) where
  a : K
  b : K
  c : K
  d : K

namespace Mat
variable {K : Type} [Scalar K]

def prod (g h : Mat K) : Mat K :=
  ⟨g.a*h.a + g.b*h.c, g.a*h.b + g.b*h.d,
   g.c*h.a + g.d*h.c, g.c*h.b + g.d*h.d⟩

def special (g : Mat K) : Prop := g.a * g.d = 1 + g.b * g.c

def large (n : K) (g : Mat K) : Mat K := ⟨g.a, g.b, n*(n*g.c), g.d⟩
def small (n : K) (g : Mat K) : Mat K := ⟨g.a, n*g.b, n*g.c, g.d⟩

def compose (n : K) (g h : Mat K) : Mat K :=
  ⟨g.a*h.a + g.b*(n*(n*h.c)), g.a*h.b + g.b*h.d,
   g.c*h.a + g.d*h.c, n*(n*g.c)*h.b + g.d*h.d⟩

theorem specialProduct {g h : Mat K} (hg : g.special) (hh : h.special) :
    (prod g h).special := by
  unfold special prod at *
  dsimp only
  rw [expand, distrib, distrib, pair g.a h.a, pair g.a h.a, pair g.b h.c, pair g.b h.c,
      expand, distrib, distrib, pair g.a h.b, pair g.a h.b, pair g.b h.d, pair g.b h.d,
      swap h.b h.a, swap h.c h.b, swap h.d h.a, swap h.d h.c, hg, hh]
  rw [expand, unit, expand, unit, distrib, mulOne]
  simp only [assoc]
  rw [switch (1 : K) (g.a*g.c*(h.a*h.b)), switch (g.b*g.c) (g.b*g.c*(h.b*h.c))]

theorem scaleProduct (n : K) (g h : Mat K) :
    large n (compose n g h) = prod (large n g) (large n h) := by
  unfold large compose prod
  dsimp only
  rw [distrib n, distrib n, ← times n g.c, ← times n (n*g.c),
      commute n g.d, commute n g.d]

theorem diagonalProduct (n : K) (g h : Mat K) :
    small n (compose n g h) = prod (small n g) (small n h) := by
  unfold small compose prod
  dsimp only
  rw [times n g.b (n*h.c), commute n g.b, distrib n, commute n g.a,
      ← times n g.b, distrib n, ← times n g.c, commute n g.d,
      times n (n*g.c), commute n (n*g.c)]

theorem squareConjugacy (n : K) (g : Mat K) :
    (large n g).special ↔ (small n g).special := by
  unfold special large small
  dsimp only
  rw [times, commute n g.b]

def act (g : Mat K) (p : K × K) : K × K :=
  (g.a*p.1 + g.b*p.2, g.c*p.1 + g.d*p.2)

def dilate (n : K) (p : K × K) : K × K := (n*p.1,p.2)

theorem scaleAction (n : K) (g : Mat K) (p : K × K) :
    dilate n ((large n g).act p) = (small n g).act (dilate n p) := by
  unfold act dilate large small
  dsimp only
  rw [distrib, commute n g.a, ← times n g.b, times n (n*g.c), commute n (n*g.c)]

theorem scaleClosed {n : K} {g h : Mat K}
    (hg : (large n g).special) (hh : (large n h).special) :
    (small n (compose n g h)).special :=
  (squareConjugacy n _).mp ((scaleProduct n g h).symm ▸ specialProduct hg hh)

end Mat
end Bridge

namespace Bridge
open Abel Scalar Mat

structure Reduction {K : Type} (n : K) (S : Type) [Scalar K] [Scalar S] where
  red : K → S
  add (x y) : red (x + y) = red x + red y
  mul (x y) : red (x * y) = red x * red y
  one : red 1 = 1
  vanishes : red n = 0

namespace Reduction
variable {K S : Type} [Scalar K] [Scalar S] {n : K} (r : Reduction n S)

def image (g : Mat K) : Mat S :=
  ⟨r.red g.a, r.red g.b, r.red g.c, r.red g.d⟩

def identity (S : Type) [Scalar S] : Mat S := ⟨1,0,0,1⟩

theorem respects (g h : Mat K) :
    r.image (prod g h) = prod (r.image g) (r.image h) := by
  unfold image prod
  dsimp only
  rw [r.add, r.add, r.add, r.add, r.mul, r.mul, r.mul, r.mul, r.mul, r.mul, r.mul, r.mul]

/- Normality of the principal kernel even in the full group. -/
theorem normal {g h k : Mat K} (inv : r.image (prod g h) = identity S)
    (principal : r.image k = identity S) :
    r.image (prod (prod g k) h) = identity S := by
  rw [r.respects, r.respects, principal]
  rw [r.respects] at inv
  have e : prod (r.image g) (identity S) = r.image g := by
    unfold prod identity
    dsimp only
    rw [mulOne, mulZero, addZero, mulZero, mulOne, zeroAdd,
        mulOne, mulZero, addZero, mulZero, mulOne, zeroAdd]
  rw [e, inv]

theorem diagonal (g : Mat K) :
    r.image (small n g) = ⟨r.red g.a, 0, 0, r.red g.d⟩ := by
  unfold image small
  dsimp only
  rw [r.mul, r.mul, r.vanishes, zeroMul, zeroMul]

theorem unitPair {g : Mat K} (hg : (large n g).special) :
    r.red g.a * r.red g.d = 1 := by
  have e := congrArg r.red ((squareConjugacy n g).mp hg)
  change r.red (g.a * g.d) = r.red (1 + n*g.b * (n*g.c)) at e
  rw [r.mul, r.add, r.one, r.mul, r.mul, r.vanishes, zeroMul, zeroMul, addZero] at e
  exact e

theorem bottomProduct (g h : Mat K) :
    r.red (compose n g h).d = r.red g.d * r.red h.d := by
  have e := (r.diagonal (compose n g h)).symm
  rw [diagonalProduct, r.respects, r.diagonal, r.diagonal] at e
  have d := congrArg Mat.d e
  change r.red (compose n g h).d = 0 * 0 + r.red g.d * r.red h.d at d
  rw [zeroMul, zeroAdd] at d
  exact d

theorem principalKernel {g : Mat K} (hg : (large n g).special) :
    r.image (small n g) = identity S ↔ r.red g.d = 1 := by
  rw [r.diagonal]
  constructor
  · intro h
    exact congrArg Mat.d h
  · intro h
    have e := r.unitPair hg
    rw [h, mulOne] at e
    rw [h, e]
    rfl

theorem liftUnit (a d q : K) (h : a * d = 1 + n*q) :
    ∃ g : Mat K, (large n g).special ∧ r.red g.d = r.red d := by
  refine ⟨⟨(1 + -(n*q))*a, -(q*q), 1, d⟩, ?_, rfl⟩
  change (1 + -(n*q))*a*d = 1 + -(q*q)*(n*(n*1))
  rw [times, h, mulOne, negMul, swap (q*q), pair n n, expand, unit, negMul,
      distrib, mulOne, negSum, assoc, ← assoc (n*q), opposite, zeroAdd]

end Reduction
end Bridge

namespace Bridge
open Abel Scalar

/- Lists carry multiplicities. All uses of reindexing carry a permutation. -/
variable {I J K : Type} [Scalar K]

def total (l : List I) (f : I → K) : K :=
  List.foldr (fun i a => f i + a) 0 l

namespace total

theorem congr (l : List I) {f g : I → K} (h : ∀ i, f i = g i) :
    total l f = total l g := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (congrArg (· + total l f) (h i)).trans (congrArg (g i + ·) ih)

theorem vanishes (l : List I) {f : I → K} (h : ∀ i, i ∈ l → f i = 0) :
    total l f = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change f i + total l f = 0
    rw [h i (.head _), zeroAdd]
    exact ih fun j hj => h j (.tail _ hj)

theorem extract (l : List I) {f : I → K} (test : ∀ a : K, a = 0 ∨ a ≠ 0)
    (ne : total l f ≠ 0) : ∃ i, i ∈ l ∧ f i ≠ 0 := by
  induction l with
  | nil => exact False.elim (ne rfl)
  | cons i l ih =>
    cases test (f i) with
    | inr e => exact ⟨i,.head _,e⟩
    | inl e =>
      change f i + total l f ≠ 0 at ne
      rw [e, zeroAdd] at ne
      obtain ⟨j,hj,h⟩ := ih ne
      exact ⟨j, .tail i hj, h⟩

theorem perm {l m : List I} (p : List.Perm l m) (f : I → K) :
    total l f = total m f := by
  induction p with
  | nil => rfl
  | cons i _ ih => exact congrArg (f i + ·) ih
  | swap i j l => exact switch (f j) (f i) (total l f)
  | trans _ _ ih jh => exact ih.trans jh

theorem translate {l : List I} {s : I → I}
    (p : List.Perm l (l.map s)) (f : I → K) :
    total l f = total l (fun i => f (s i)) := by
  refine (perm p f).trans ?_
  clear p
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (f (s i) + ·) ih

theorem scale (l : List I) (a : K) (f : I → K) :
    total l (fun i => a * f i) = a * total l f := by
  induction l with
  | nil => exact (mulZero a).symm
  | cons i l ih =>
    change a * f i + total l _ = a * (f i + total l f)
    rw [ih, distrib]

theorem add (l : List I) (f g : I → K) :
    total l (fun i => f i + g i) = total l f + total l g := by
  induction l with
  | nil => exact (zeroAdd 0).symm
  | cons i l ih =>
    change f i + g i + total l _ = f i + total l f + (g i + total l g)
    rw [ih, shuffle]

theorem interchange (l : List I) (m : List J) (f : I → J → K) :
    total l (fun i => total m (f i)) = total m (fun j => total l (fun i => f i j)) := by
  induction l with
  | nil => exact (vanishes m (f := fun _ => (0 : K)) (fun _ _ => rfl)).symm
  | cons i l ih =>
    change total m (f i) + total l _ = total m (fun j => f i j + total l (fun t => f t j))
    rw [ih, add]

theorem constant (l : List I) (a : K) :
    total l (fun _ => a) = a * total l (fun _ => 1) :=
  (congr l (fun _ => (mulOne a).symm)).trans (scale l a (fun _ => 1))

end total

/- Scalar separation is the domain law used in character orthogonality. -/
class Domain (K : Type) [Scalar K] : Prop where
  separate {x y z : K} : x ≠ y → x * z = y * z → z = 0

theorem total.eigenSum [Domain K] {l : List I} {s : I → I}
    (p : List.Perm l (l.map s)) (f : I → K) {a : K}
    (ha : a ≠ 1) (h : ∀ i, f (s i) = a * f i) : total l f = 0 := by
  apply Domain.separate ha
  rw [unit, ← total.scale]
  exact ((total.translate p f).trans (total.congr l h)).symm

end Bridge

namespace Bridge
open Abel Scalar

/- Input to finite Fourier analysis: a separating multiplicatively closed
   catalogue on the units. Neither orthogonality nor inversion is a field. -/
structure Duality (U X K : Type) [Scalar K] where
  e : U
  rest : List U
  noRepeat : ∀ u, u ∈ rest → u ≠ e
  mul : U → U → U
  inv : U → U
  invOne : inv e = e
  invProd (u v) : inv (mul u v) = mul (inv u) (inv v)
  right (v) : List.Perm (e :: rest) ((e :: rest).map (fun u => mul u v))
  chars : List X
  join : X → X → X
  twist (y) : List.Perm chars (chars.map (fun x => join x y))
  value : X → U → K
  base (x) : value x e = 1
  inverse (x u) : value x u * value x (inv u) = 1
  onUnits (x u v) : value x (mul u v) = value x u * value x v
  onChars (x y u) : value (join x y) u = value x u * value y u
  detect (u) : u ≠ e → ∃ x, value x u ≠ 1
  distinct (x y) : x ≠ y → ∃ u, value x u ≠ value y u
  weight : K
  countUnits : weight * total (e :: rest) (fun _ => 1) = 1
  countChars : weight * total chars (fun _ => 1) = 1

namespace Duality
variable {U X K Z : Type} [Scalar K] (d : Duality U X K)

def units := d.e :: d.rest

def coefficient (x : X) (a : U → K) : K :=
  d.weight * total d.units (fun u => d.value x u * a u)

theorem covariance (x : X) (a b : U → K) (v : U)
    (act : ∀ u, b (d.mul u v) = a u) :
    d.coefficient x b = d.value x v * d.coefficient x a := by
  unfold coefficient units
  rw [total.translate (d.right v), commute (d.value x v) d.weight, ← total.scale _ (d.value x v)]
  apply congrArg (d.weight * ·)
  apply total.congr
  intro u
  rw [act, d.onUnits, times, commute]

theorem diagonalCoefficient (x : X) (a : K) :
    d.coefficient x (fun u => d.value x (d.inv u) * a) = a := by
  have h (u : U) : d.value x u * (d.value x (d.inv u) * a) = a := by
    rw [← times, d.inverse, unit]
  unfold coefficient units
  rw [total.congr _ h, total.constant, commute, d.countUnits, mulOne]

variable [Domain K]

theorem characterSum {u : U} (hu : u ≠ d.e) :
    total d.chars (fun x => d.value x u) = 0 := by
  obtain ⟨y,hy⟩ := d.detect u hu
  apply total.eigenSum (d.twist y) _ hy
  intro x
  rw [d.onChars, swap]

theorem offDiagonal {x y : X} (h : x ≠ y) (a : K) :
    d.coefficient x (fun u => d.value y (d.inv u) * a) = 0 := by
  obtain ⟨v,hv⟩ := d.distinct x y h
  have ne : d.value x v * d.value y (d.inv v) ≠ 1 := by
    intro e
    apply hv
    have q := congrArg (· * d.value y v) e
    rw [times, swap (d.value y (d.inv v)), d.inverse, mulOne, unit] at q
    exact q
  unfold coefficient
  have z : total d.units (fun u => d.value x u * (d.value y (d.inv u) * a)) = 0 := by
    apply total.eigenSum (d.right v) _ ne
    intro u
    rw [d.onUnits, d.invProd, d.onUnits, ← times, pair,
        times, commute (d.value x u * d.value y (d.inv u)), times (d.value x u)]
  rw [z, mulZero]

theorem inversion (a : U → K) :
    total d.chars (fun x => d.coefficient x a) = a d.e := by
  have h (u : U) : u ∈ d.rest → total d.chars (fun x => d.value x u * a u) = 0 := by
    intro hu
    have eq (x : X) : d.value x u * a u = a u * d.value x u := swap _ _
    rw [total.congr _ eq, total.scale, d.characterSum (d.noRepeat _ hu), mulZero]
  unfold coefficient units
  rw [total.scale, total.interchange d.chars (d.e :: d.rest)
    (fun x u => d.value x u * a u)]
  change d.weight * (total d.chars (fun x => d.value x d.e * a d.e) +
    total d.rest (fun u => total d.chars (fun x => d.value x u * a u))) = _
  rw [total.vanishes _ h, addZero]
  have atOne (x : X) : d.value x d.e * a d.e = a d.e := by rw [d.base, unit]
  rw [total.congr _ atOne, total.constant, commute, d.countChars, mulOne]

end Duality
end Bridge

namespace Bridge
open Abel Scalar Mat Reduction

namespace Mat
variable {R : Type} [Scalar R]

def adj (g : Mat R) : Mat R := ⟨g.d,-g.b,-g.c,g.a⟩

theorem adjSpecial {g : Mat R} (h : special g) : special g.adj := by
  change g.d*g.a = 1 + -g.b * -g.c
  rw [swap, negMul, mulNeg, negNeg]
  exact h

theorem leftInverse {g : Mat R} (h : special g) : prod g.adj g = identity R := by
  unfold prod adj identity
  dsimp only
  unfold special at h
  rw [negMul, negMul, negMul, negMul, swap g.d g.a, h, swap g.d g.b,
      swap g.c g.a, swap g.c g.b, assoc, opposite, addZero, opposite, negAdd,
      switch, negAdd, addZero]

def scaleMatrix (n : R) : Mat R := ⟨n,0,0,1⟩

theorem extAction {g h : Mat R} (same : ∀ p, g.act p = h.act p) : g = h := by
  have x := same (1,0)
  have y := same (0,1)
  unfold act at x y
  dsimp only at x y
  rw [mulOne, mulZero, addZero, mulOne, mulZero, addZero,
      mulOne, mulZero, addZero, mulOne, mulZero, addZero] at x
  rw [mulZero, mulOne, zeroAdd, mulZero, mulOne, zeroAdd,
      mulZero, mulOne, zeroAdd, mulZero, mulOne, zeroAdd] at y
  have a : g.a = h.a := congrArg Prod.fst x
  have c : g.c = h.c := congrArg Prod.snd x
  have b : g.b = h.b := congrArg Prod.fst y
  have d : g.d = h.d := congrArg Prod.snd y
  exact (show (⟨g.a,g.b,g.c,g.d⟩ : Mat R) = ⟨h.a,h.b,h.c,h.d⟩ by rw [a,b,c,d])

theorem conjugate (n : R) (g : Mat R) :
    prod (scaleMatrix n) (large n g) = prod (small n g) (scaleMatrix n) := by
  apply extAction
  intro p
  have eq := scaleAction n g p
  unfold prod scaleMatrix act
  dsimp only
  rw [zeroMul, addZero, zeroMul, addZero, zeroMul, unit, zeroAdd, zeroMul, unit,
      zeroAdd, mulZero, addZero, mulZero, mulOne, zeroAdd, mulZero, addZero,
      mulZero, mulOne, zeroAdd, times, times n (large n g).b,
      ← distrib, times, times]
  exact eq

end Mat

/- A left action on a space of points. Only positive determinant
   matrices are used. The scale must be onto (in particular n is nonzero). -/
structure Plane {R : Type} [Scalar R] (n : R) (Z : Type) where
  move : Mat R → Z → Z
  unit (z) : move (identity R) z = z
  law (g h : Mat R) : (special g ∨ g = scaleMatrix n) →
    (special h ∨ h = scaleMatrix n) →
    ∀ z, move (prod g h) z = move g (move h z)
  onto (z) : ∃ w, move (scaleMatrix n) w = z

namespace Plane
variable {R S Z K : Type} [Scalar R] [Scalar S] {n : R} (p : Plane n Z)
    (r : Reduction n S)

def scale (z : Z) := p.move (scaleMatrix n) z

theorem rescale {g : Mat R} (h : (large n g).special) (z : Z) :
    p.scale (p.move (large n g) z) = p.move (small n g) (p.scale z) := by
  unfold scale
  rw [← p.law _ _ (.inr rfl) (.inl h), conjugate,
      p.law _ _ (.inl ((squareConjugacy n g).mp h)) (.inr rfl)]

def principal (f : Z → K) : Prop :=
  ∀ g, special g → r.image g = identity S → ∀ z, f (p.move g z) = f z

theorem kernelLift {f : Z → K} (fixed : p.principal r f)
    {g : Mat R} (hg : (large n g).special) (hd : r.red g.d = 1) (z : Z) :
    f (p.scale (p.move (large n g) z)) = f (p.scale z) := by
  rw [p.rescale hg]
  exact fixed _ ((squareConjugacy n g).mp hg) ((r.principalKernel hg).mpr hd) _

theorem equalTranslate {f : Z → K} (fixed : p.principal r f)
    {g h : Mat R} (hg : (large n g).special) (hh : (large n h).special)
    (hd : r.red g.d = r.red h.d) (z : Z) :
    f (p.scale (p.move (large n g) z)) = f (p.scale (p.move (large n h) z)) := by
  have a : large n h.adj = (large n h).adj := by
    unfold large adj
    dsimp only
    rw [mulNeg, mulNeg]
  have hi : (large n h.adj).special := a.symm ▸ adjSpecial hh
  have hd' : r.red (compose n g h.adj).d = 1 := by
    rw [r.bottomProduct, hd, swap]
    exact r.unitPair hh
  have hi' := (squareConjugacy n _).mpr (scaleClosed hg hi)
  have e := p.kernelLift r fixed hi' hd' (p.move (large n h) z)
  rw [scaleProduct, p.law _ _ (.inl hg) (.inl hi), a,
      ← p.law _ _ (.inl (adjSpecial hh)) (.inl hh), leftInverse hh, p.unit] at e
  exact e

end Plane
end Bridge

namespace Bridge
open Scalar Mat

/- A finite choice proof using only the supplied equality decision. -/
theorem finiteSections {U V : Type} [DecidableEq U] (base : V)
    (P : U → V → Prop) (h : ∀ u, ∃ v, P u v) (l : List U) :
    ∃ f : U → V, ∀ u, u ∈ l → P u (f u) := by
  induction l with
  | nil =>
    refine ⟨fun _ => base, ?_⟩
    intro u hu
    cases hu
  | cons i l ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨x,hx⟩ := h i
    refine ⟨fun u => if u = i then x else f u, ?_⟩
    intro u hu
    change P u (if u = i then x else f u)
    cases decEq u i with
    | isTrue e =>
      subst u
      rw [ite_eq_left rfl]
      exact hx
    | isFalse e =>
      rw [ite_eq_right e]
      cases hu with
      | head => exact False.elim (e rfl)
      | tail _ q => exact hf u q

variable {R S U X K Z : Type} [Scalar R] [Scalar S] [Scalar K] {n : R}
    {r : Reduction n S} {d : Duality U X K}

/- The unit coordinates include Bézout data for the reduction R → S.
   In the standard case R = ℤ and S = ℤ/Nℤ. -/
structure Coordinates (r : Reduction n S) (d : Duality U X K) where
  residue : U → S
  cover (s : S) : (∃ a, a*s = 1) → ∃ u, residue u = s
  full (u : U) : u ∈ d.units
  one : residue d.e = 1
  times (u v) : residue (d.mul u v) = residue u * residue v
  inverse (u) : residue (d.inv u) * residue u = 1
  bezout (u) : ∃ a t q, a * t = 1 + n*q ∧ r.red t = residue u

namespace Coordinates
variable (c : Coordinates r d)

def lifts (s : U → Mat R) : Prop :=
  ∀ u, (large n (s u)).special ∧ r.red (s u).d = c.residue u

theorem sections [DecidableEq U] : ∃ s, c.lifts s := by
  have h (u : U) : ∃ g : Mat R, (large n g).special ∧ r.red g.d = c.residue u := by
    obtain ⟨a,t,q,h,e⟩ := c.bezout u
    obtain ⟨g,hg,eg⟩ := r.liftUnit a t q h
    exact ⟨g,hg,eg.trans e⟩
  obtain ⟨s,hs⟩ := finiteSections (Reduction.identity R)
    (fun u g => (large n g).special ∧ r.red g.d = c.residue u) h d.units
  exact ⟨s,fun u => hs u (c.full u)⟩

def transforms (p : Plane n Z) (x : X) (F : Z → K) : Prop :=
  ∀ g, (large n g).special → ∀ u, r.red g.d = c.residue u →
    ∀ z, F (p.move (large n g) z) = d.value x u * F z

theorem everywhere {p : Plane n Z} {x : X} {F : Z → K} (law : c.transforms p x F)
    {g : Mat R} (hg : (large n g).special) :
    ∃ u, c.residue u = r.red g.d ∧ ∀ z, F (p.move (large n g) z) = d.value x u * F z := by
  obtain ⟨u,hu⟩ := c.cover _ ⟨_,r.unitPair hg⟩
  exact ⟨u,hu,law g hg u hu.symm⟩

variable (p : Plane n Z) (s : U → Mat R)

def translate (u : U) (z : Z) := p.move (large n (s (d.inv u))) z

def project (x : X) (F : Z → K) (z : Z) : K :=
  d.coefficient x (fun u => F (translate (d := d) p s u z))

theorem modular {f : Z → K} (fixed : p.principal r f) (hs : c.lifts s) (x : X) :
    c.transforms p x (project (d := d) p s x (fun z => f (p.scale z))) := by
  intro g hg v hv z
  apply d.covariance
  intro u
  let k := s (d.inv (d.mul u v))
  have hk : (large n k).special := (hs _).1
  have hkg := (squareConjugacy n _).mpr (scaleClosed hk hg)
  have e : r.red (compose n k g).d = r.red (s (d.inv u)).d := by
    rw [r.bottomProduct, hv, (hs _).2]
    rw [(hs _).2, d.invProd, c.times, Scalar.times, c.inverse, mulOne]
  change f (p.scale (p.move (large n k) (p.move (large n g) z))) = _
  rw [← p.law _ _ (.inl hk) (.inl hg), ← scaleProduct]
  exact p.equalTranslate r fixed hkg (hs _).1 e z

variable [Domain K]

theorem reconstruction {f : Z → K} (fixed : p.principal r f) (hs : c.lifts s) (z : Z) :
    total d.chars (fun x => project (d := d) p s x (fun w => f (p.scale w)) z) =
      f (p.scale z) := by
  unfold project translate
  rw [d.inversion, d.invOne]
  exact p.kernelLift r fixed (hs d.e).1 ((hs _).2.trans c.one) _

theorem dirichlet_character_projection_orthogonality {x y : X} {F : Z → K}
    (law : c.transforms p y F) (hs : c.lifts s) (z : Z) :
    project (d := d) p s y F z = F z ∧ (x ≠ y → project (d := d) p s x F z = 0) := by
  have h (u : U) : F (translate (d := d) p s u z) = d.value y (d.inv u) * F z :=
    law _ (hs _).1 _ (hs _).2 z
  have eq (b : X) : project (d := d) p s b F z =
      d.coefficient b (fun u => d.value y (d.inv u) * F z) := by
    unfold project Duality.coefficient
    apply congrArg (d.weight * ·)
    exact total.congr _ (fun u => congrArg (d.value b u * ·) (h u))
  exact ⟨(eq y).trans (d.diagonalCoefficient y _), fun ne => (eq x).trans (d.offDiagonal ne _)⟩

end Coordinates
end Bridge

namespace Bridge
open Abel Scalar Mat

variable {K Z R S U X : Type} [Scalar K] [Scalar R] [Scalar S] {n : R}

/- Two-jet chain rule. a+ib is the complex derivative and q+ir the
   second derivative. The mixed and first-order terms change sign. -/
structure Jet (K : Type) where
  x : K
  y : K
  xx : K
  xy : K
  yy : K

namespace Jet

def drift (j : Jet K) (a b q t : K) :=
  (a*b + a*b)*j.xy + (q*j.x + t*j.y)

def pull (j : Jet K) (a b q t : K) : Jet K :=
  ⟨a*j.x + b*j.y, a*j.y + -(b*j.x),
   (a*a*j.xx + b*b*j.yy) + j.drift a b q t,
   (a*a + -(b*b))*j.xy + (a*b)*(j.yy + -j.xx) + (-t*j.x + q*j.y),
   (b*b*j.xx + a*a*j.yy) + -j.drift a b q t⟩

def lap (j : Jet K) (y : K) := -(y*y) * (j.xx + j.yy)

theorem conformal (j : Jet K) (a b q t y Y : K)
    (metric : Y*Y = y*y*(a*a + b*b)) :
    (j.pull a b q t).lap y = j.lap Y := by
  unfold lap pull
  dsimp only
  rw [shuffle, opposite, addZero, shuffle, ← expand, ← expand,
      comm (b*b) (a*a), ← distrib, ← times, negMul, metric]

theorem dilation (j : Jet K) (a y : K) :
    (j.pull a 0 0 0).lap y = j.lap (a*y) := by
  apply conformal
  rw [mulZero, addZero, pair, swap (a*a)]

/- At i the two diagonal Lie squares each give f_yy + f_y.
   The mixed derivatives give f_xx and f_xx - 2 f_y. -/
theorem rank_two_casimir (j : Jet K) (half : K) (two : half + half = 1) :
    -half * ((j.yy + j.y + j.xx) + (j.xx + -(j.y + j.y) + (j.yy + j.y))) =
      j.lap 1 := by
  have h : j.xx + -(j.y + j.y) + (j.yy + j.y) = j.yy + -j.y + j.xx := by
    rw [assoc, comm j.xx, switch (-(j.y+j.y)) j.yy,
        negSum, assoc (-j.y), negAdd, addZero]
  rw [h, shuffle, shuffle j.yy j.y, opposite, addZero, shuffle j.yy j.yy,
      comm j.yy j.xx, negMul, distrib, ← expand, two, unit]
  unfold lap
  rw [unit, negMul, unit]

end Jet

/- These are the analytic inputs. The admissible class is linear and
   closed under rational cusp changes. No spectral bound is assumed. -/
structure Calculus (p : Plane n Z) (K : Type) [Scalar K] where
  height : Z → K
  factor : K
  jet : (Z → K) → Z → Jet K
  good : (Z → K) → Prop
  zero : good (fun _ => 0)
  add (f g) : good f → good g → good (fun z => f z + g z)
  scalar (a : K) (f) : good f → good (fun z => a * f z)
  changeCusp (m) : (special m ∨ m = scaleMatrix n) → ∀ f, good f → good (fun z => f (p.move m z))
  zeroRule (z) : (jet (fun _ => 0) z).xx + (jet (fun _ => 0) z).yy = 0
  addRule (f g) : good f → good g → ∀ z,
    (jet (fun w => f w + g w) z).xx + (jet (fun w => f w + g w) z).yy =
    ((jet f z).xx + (jet f z).yy) + ((jet g z).xx + (jet g z).yy)
  scalarRule (a : K) (f) : good f → ∀ z,
    (jet (fun w => a * f w) z).xx + (jet (fun w => a * f w) z).yy =
    a * ((jet f z).xx + (jet f z).yy)
  scaleHeight (z) : height (p.scale z) = factor * height z
  scaleJet (f) : good f → ∀ z,
    jet (fun w => f (p.scale w)) z = (jet f (p.scale z)).pull factor 0 0 0
  mobius (m) : special m → ∀ z, ∃ a b q t,
    height (p.move m z) * height (p.move m z) = height z * height z * (a*a + b*b) ∧
    ∀ f, good f → jet (fun w => f (p.move m w)) z = (jet f (p.move m z)).pull a b q t

namespace Calculus
variable {p : Plane n Z} (L : Calculus p K) {μ : K} {f g : Z → K}

def eigen (μ : K) (f : Z → K) : Prop :=
  L.good f ∧ ∀ z, (L.jet f z).lap (L.height z) = μ * f z

theorem levelN2_conjugation_preserves_laplace_witness (hf : L.eigen μ f) :
    L.eigen μ (fun z => f (p.scale z)) := by
  refine ⟨L.changeCusp _ (.inr rfl) _ hf.1, ?_⟩
  intro z
  rw [L.scaleJet f hf.1, Jet.dilation, ← L.scaleHeight]
  exact hf.2 _

theorem translateEigen (hf : L.eigen μ f) {m : Mat R} (hm : m.special) :
    L.eigen μ (fun z => f (p.move m z)) := by
  refine ⟨L.changeCusp _ (.inl hm) _ hf.1, ?_⟩
  intro z
  obtain ⟨a,b,q,t,h,e⟩ := L.mobius m hm z
  rw [e f hf.1, Jet.conformal _ _ _ _ _ _ _ h]
  exact hf.2 _

theorem scaleEigen (hf : L.eigen μ f) (a : K) : L.eigen μ (fun z => a * f z) := by
  refine ⟨L.scalar _ _ hf.1, ?_⟩
  intro z
  unfold Jet.lap
  rw [L.scalarRule _ _ hf.1, commute, commute μ a]
  exact congrArg (a * ·) (hf.2 z)

theorem addEigen (hf : L.eigen μ f) (hg : L.eigen μ g) :
    L.eigen μ (fun z => f z + g z) := by
  refine ⟨L.add _ _ hf.1 hg.1, ?_⟩
  intro z
  have a := hf.2 z
  have b := hg.2 z
  unfold Jet.lap at a b ⊢
  rw [L.addRule _ _ hf.1 hg.1, distrib, a, b, distrib]

theorem totalEigen {I : Type} (l : List I) (w : I → Z → K)
    (hw : ∀ i, L.eigen μ (w i)) : L.eigen μ (fun z => total l (fun i => w i z)) := by
  induction l with
  | nil =>
    change L.eigen μ (fun _ => 0)
    refine ⟨L.zero, ?_⟩
    intro z
    unfold Jet.lap
    rw [L.zeroRule, mulZero, mulZero]
  | cons i l ih => exact L.addEigen (hw i) ih

end Calculus
end Bridge

namespace Bridge
open Scalar Mat Coordinates Reduction

variable {R S U X K Z : Type} [Scalar R] [Scalar S] [Scalar K] {n : R}
    {r : Reduction n S} {d : Duality U X K} {p : Plane n Z}
    (c : Coordinates r d) (L : Calculus p K) {f : Z → K} {μ : K}

/- The reverse implication uses the kernel of reduction on the two
   off-diagonal entries. No character of higher conductor is admitted. -/
theorem principal_of_character_sum
    (divides : ∀ t, r.red t = 0 → ∃ q, t = n*q)
    (F : X → Z → K) (law : ∀ x, c.transforms p x (F x))
    (recover : ∀ z, total d.chars (fun x => F x z) = f (p.scale z)) :
    p.principal r f := by
  intro g hg eg z
  have b : r.red g.b = 0 := congrArg Mat.b eg
  have k : r.red g.c = 0 := congrArg Mat.c eg
  have t : r.red g.d = 1 := congrArg Mat.d eg
  obtain ⟨b',hb⟩ := divides _ b
  obtain ⟨k',hk⟩ := divides _ k
  let h : Mat R := ⟨g.a,b',k',g.d⟩
  have eq : small n h = g := by
    change (⟨g.a,n*b',n*k',g.d⟩ : Mat R) = g
    rw [← hb, ← hk]
  have hl := (squareConjugacy n h).mpr (eq.symm ▸ hg)
  obtain ⟨w, hw⟩ := p.onto z
  change p.scale w = z at hw
  rw [← hw, ← eq, ← p.rescale hl, ← recover, ← recover]
  apply total.congr
  intro x
  rw [law x _ hl d.e (t.trans c.one.symm), d.base, unit]

theorem scale_eigenvalue_iff (hf : L.good f) :
    L.eigen μ (fun z => f (p.scale z)) ↔ L.eigen μ f := by
  refine ⟨fun h => ⟨hf, ?_⟩, L.levelN2_conjugation_preserves_laplace_witness⟩
  intro z
  obtain ⟨w,hw⟩ := p.onto z
  change p.scale w = z at hw
  have e := h.2 w
  dsimp only at e
  rw [L.scaleJet f hf, Jet.dilation, ← L.scaleHeight, hw] at e
  exact e

theorem projectedEigen {s : U → Mat R} (hs : c.lifts s)
    (hf : L.eigen μ f) (x : X) :
    L.eigen μ (project (d := d) p s x (fun z => f (p.scale z))) := by
  have dil := L.levelN2_conjugation_preserves_laplace_witness hf
  have w (u : U) : L.eigen μ
      (fun z => d.value x u * f (p.scale (translate (d := d) p s u z))) :=
    L.scaleEigen (L.translateEigen dil (hs _).1) _
  exact L.scaleEigen (L.totalEigen d.units _ w) _

variable [Domain K] [DecidableEq U]

theorem principal_character_decomposition_iff
    (divides : ∀ t, r.red t = 0 → ∃ q, t = n*q) (hf : L.eigen μ f) :
    p.principal r f ↔ ∃ F : X → Z → K,
      (∀ x, c.transforms p x (F x) ∧ L.eigen μ (F x)) ∧
      ∀ z, total d.chars (fun x => F x z) = f (p.scale z) := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := c.sections
    exact ⟨fun x => project (d := d) p s x (fun z => f (p.scale z)),
      fun x => ⟨c.modular p s h hs x, projectedEigen c L hs hf x⟩,
      c.reconstruction p s h hs⟩
  · intro h
    obtain ⟨F,law,eq⟩ := h
    exact principal_of_character_sum c divides F (fun x => (law x).1) eq

theorem nonzero_nebentypus_component
    (test : ∀ a : K, a = 0 ∨ a ≠ 0)
    (h : p.principal r f) (hf : L.eigen μ f) {z : Z} (nonzero : f z ≠ 0) :
    ∃ (s : U → Mat R) (x : X) (w : Z), c.lifts s ∧ x ∈ d.chars ∧ p.scale w = z ∧
      let F := project (d := d) p s x (fun t => f (p.scale t))
      F w ≠ 0 ∧ c.transforms p x F ∧ L.eigen μ F := by
  obtain ⟨s,hs⟩ := c.sections
  obtain ⟨w,hw⟩ := p.onto z
  change p.scale w = z at hw
  have e := c.reconstruction p s h hs w
  rw [hw] at e
  obtain ⟨x,hx,hne⟩ := total.extract _ test (fun h0 => nonzero (e.symm.trans h0))
  exact ⟨s,x,w,hs,hx,hw,hne,c.modular p s h hs x,projectedEigen c L hs hf x⟩

end Bridge

namespace Bridge
open Abel Scalar

/- At a rational cusp the change of variable is affine, with slope
   h/k and hk = N. The interval N² therefore traverses h² old periods. -/
namespace Cusp

variable {K Z : Type} [Scalar K]

def repeatSum (n : Nat) (a : K) : K := Nat.rec (motive := fun _ => K) 0 (fun _ x => a + x) n

theorem copies (n : Nat) (a : K) : repeatSum n 1 * a = repeatSum n a := by
  induction n with
  | zero => exact zeroMul a
  | succ n ih =>
    change (1 + repeatSum n 1) * a = a + repeatSum n a
    rw [expand, unit, ih]

structure Integral (Z K : Type) [Scalar K] where
  shift : Z → K → Z
  segment : Z → K → K
  zero (z) : segment z 0 = 0
  cut (z u v) : segment z (u + v) = segment z u + segment (shift z u) v

theorem repeatZero (I : Integral Z K) {w : K} (h : ∀ z, I.segment z w = 0)
    (n : Nat) (z : Z) : I.segment z (repeatSum n w) = 0 := by
  induction n generalizing z with
  | zero => exact I.zero z
  | succ n ih =>
    change I.segment z (w + repeatSum n w) = 0
    rw [I.cut, h, ih, zeroAdd]

theorem square_level_zero_mean [Domain K] (I J : Integral Z K) (affine : Z → Z)
    (N k slope : K) (a : Nat) (width : repeatSum a 1 * k = N)
    (ratio : slope * k = repeatSum a 1) (positive : slope ≠ 0)
    (subst : ∀ z u, slope * J.segment z u = I.segment (affine z) (slope*u))
    (h : ∀ z, I.segment z N = 0) (z : Z) : J.segment z (N*N) = 0 := by
  have e : slope * N = repeatSum a 1 * repeatSum a 1 := by
    rw [← width, commute, ratio]
  have len : slope * (N*N) = repeatSum a (repeatSum a N) := by
    rw [← times, e, times, copies, copies]
  apply Domain.separate positive
  rw [zeroMul, subst, len]
  exact repeatZero I (repeatZero I h a) a _

end Cusp
end Bridge

namespace Bridge.LinearAction

class CharZero (K : Type) [Scalar K] : Prop where
  faithful {a b} : Cusp.repeatSum a (1:K) = Cusp.repeatSum b 1 → a = b

class FieldUnits (K : Type) [Scalar K] : Prop where
  invert (a : K) : a ≠ 0 → ∃ b, b*a = 1

end Bridge.LinearAction

namespace Bridge
open Scalar Abel Mat Reduction Coordinates

variable {R S U X Z K : Type} [Scalar R] [Scalar S] [Scalar K] {N : R}
    (r : Reduction N S)

/- The d-map on the full upper triangular preimage has the wrong
   kernel. The translation by one is an explicit witness. -/
theorem translation_obstruction (ne : (1:S) ≠ 0) :
    ∃ g : Mat R, g.special ∧ r.red g.c = 0 ∧ r.red g.d = 1 ∧ r.image g ≠ identity S := by
  have z : r.red 0 = 0 := by
    apply cancel (s := r.red 0)
    rw [← r.add,zeroAdd,addZero]
  refine ⟨⟨1,1,0,1⟩,?_,z,r.one,?_⟩
  · change (1:R)*1 = 1+1*0
    rw [unit,mulZero,addZero]
  · intro h
    exact ne (r.one.symm.trans (congrArg Mat.b h))

theorem diagonal_coset_iff {g h : Mat R} (a : (large N g).special)
    (b : (large N h).special) :
    r.image (prod (small N g) (small N h).adj) = identity S ↔ r.red g.d = r.red h.d := by
  have e : small N h.adj = (small N h).adj := by
    unfold small adj
    dsimp only
    rw [mulNeg,mulNeg]
  have k := adjSpecial ((squareConjugacy N h).mp b)
  rw [← e] at k
  have t := (squareConjugacy N h.adj).mpr k
  have u := (squareConjugacy N _).mpr (scaleClosed a t)
  rw [← e,← diagonalProduct]
  refine (r.principalKernel u).trans ?_
  rw [r.bottomProduct]
  change r.red g.d * r.red h.a = 1 ↔ r.red g.d = r.red h.d
  constructor
  · intro f
    have q := congrArg (· * r.red h.d) f
    change r.red g.d * r.red h.a * r.red h.d = 1 * r.red h.d at q
    rw [Scalar.times,r.unitPair b,mulOne,unit] at q
    exact q
  · intro f
    rw [f,swap,r.unitPair b]

variable {r} {d : Duality U X K} {p : Plane N Z}
    (c : Coordinates r d) (L : Calculus p K)

/- A single inflated character already suffices in the reverse direction. -/
theorem descent_of_inflated_character {μ : K} {f : Z → K} {x : X}
    (divides : ∀ t, r.red t = 0 → ∃ q, t = N*q)
    (law : c.transforms p x (fun z => f (p.scale z))) (good : L.good f)
    (eig : L.eigen μ (fun z => f (p.scale z))) {w} (nz : f (p.scale w) ≠ 0) :
    p.principal r f ∧ L.eigen μ f ∧ ∃ z, f z ≠ 0 := by
  refine ⟨?_,(scale_eigenvalue_iff L good).mp eig,p.scale w,nz⟩
  intro g hg eg z
  have b : r.red g.b = 0 := congrArg Mat.b eg
  have k : r.red g.c = 0 := congrArg Mat.c eg
  have t : r.red g.d = 1 := congrArg Mat.d eg
  obtain ⟨b',hb⟩ := divides _ b
  obtain ⟨k',hk⟩ := divides _ k
  let h : Mat R := ⟨g.a,b',k',g.d⟩
  have eq : small N h = g := by
    change (⟨g.a,N*b',N*k',g.d⟩ : Mat R) = g
    rw [← hb,← hk]
  have hl := (squareConjugacy N h).mpr (eq.symm ▸ hg)
  obtain ⟨y,hy⟩ := p.onto z
  change p.scale y = z at hy
  rw [← hy,← eq,← p.rescale hl]
  have j := law h hl d.e (t.trans c.one.symm) y
  rw [d.base,unit] at j
  exact j

end Bridge

namespace Bridge.Cusp
open Scalar Abel LinearAction
variable {K Z : Type} [Scalar K]

/- Periodicity of the integrand, stated directly on its integrals. -/
def Periodic (I : Integral Z K) (w : K) :=
  ∀ z l, I.segment (I.shift z w) l = I.segment z l

theorem repeated_period (I : Integral Z K) (w : K) (p : Periodic I w) (z : Z) (m : Nat) :
    I.segment z (repeatSum m w) = repeatSum m (I.segment z w) := by
  induction m with
  | zero => exact I.zero z
  | succ m ih =>
    change I.segment z (w + repeatSum m w) = I.segment z w + repeatSum m (I.segment z w)
    rw [I.cut,p,ih]

theorem remove_repetitions [Domain K] (I : Integral Z K) (w : K) (p : Periodic I w)
    (m : Nat) (nz : repeatSum m (1:K) ≠ 0) {z : Z}
    (h : I.segment z (repeatSum m w) = 0) : I.segment z w = 0 := by
  apply Domain.separate nz
  rw [zeroMul,copies,← repeated_period I w p,h]

theorem repeat_add (m n : Nat) (x : K) :
    repeatSum (m+n) x = repeatSum n x + repeatSum m x := by
  induction n with
  | zero => exact (zeroAdd _).symm
  | succ n ih =>
    change x + repeatSum (m+n) x = x + repeatSum n x + repeatSum m x
    rw [ih,assoc]

theorem repeat_mul (m n : Nat) (x : K) :
    repeatSum (m*n) x = repeatSum n (repeatSum m x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,repeat_add,ih]
    rfl

/- In the reverse direction, one short interval may be only a fraction
   of a known period. First repeat it N² times, then cancel the period count. -/
theorem principal_level_zero_mean [Domain K] (I J : Integral Z K) (affine : Z → Z)
    (m a : Nat) (N slope : K) (width : repeatSum m 1 = N) (nz : N ≠ 0)
    (ratio : slope*N = repeatSum a 1 * repeatSum a 1) (positive : slope ≠ 0)
    (subst : ∀ z u, slope * J.segment z u = I.segment (affine z) (slope*u))
    (p : Periodic J N) (h : ∀ z, I.segment z (N*N) = 0) (z : Z) : J.segment z N = 0 := by
  have pos : repeatSum (m*m) (1:K) ≠ 0 := by
    rw [repeat_mul,← copies m (repeatSum m (1:K)),width]
    intro e
    exact nz (Domain.separate nz (e.trans (zeroMul N).symm))
  have length : slope * repeatSum (m*m) N = repeatSum a (repeatSum a (N*N)) := by
    rw [repeat_mul,← copies m (repeatSum m N),← copies m N,width,← times,ratio,
      times,copies,copies]
  apply remove_repetitions J N p (m*m) pos
  apply Domain.separate positive
  rw [zeroMul,subst,length]
  exact repeatZero I (repeatZero I h a) a _

end Bridge.Cusp

namespace Bridge
open Scalar Abel Mat Coordinates

variable {R S U X Z K I Y : Type} [Scalar R] [Scalar S] [Scalar K] {N : R}
    {r : Reduction N S} {d : Duality U X K} {p : Plane N Z}
    (c : Coordinates r d) (L : Calculus p K) {f : Z → K} {μ : K}

def central (R : Type) [Scalar R] : Mat R := ⟨-1,0,0,-1⟩

theorem central_even [LinearAction.FieldUnits K] {x : X} {F : Z → K} (law : c.transforms p x F)
    {w : Z} (nonzero : F w ≠ 0) (fix : p.move (central R) w = w)
    (u : U) (hu : c.residue u = r.red (-1)) : d.value x u = 1 := by
  have e : large N (central R) = central R := by
    unfold large central
    dsimp only
    rw [mulZero,mulZero]
  have sp : (large N (central R)).special := by
    rw [e]
    change (-1:R) * -1 = 1 + 0*0
    rw [negMul,unit,negNeg,mulZero,addZero]
  have h := law (central R) sp u hu.symm w
  rw [e,fix] at h
  obtain ⟨a,ha⟩ := LinearAction.FieldUnits.invert _ nonzero
  have t := congrArg (a * ·) h
  change a * F w = a * (d.value x u * F w) at t
  rw [ha,commute,ha,mulOne] at t
  exact t.symm

/- Only the indicated comparison and real-place hypotheses enter.
   A positive exceptional integer is indexed by a natural number.
   The specialization of bound is reality and real part at least 1/4. -/
structure RationalComparison (c : Coordinates r d) (L : Calculus p K)
    (I Y : Type) (bound : K → Prop) where
  ideal : I
  upper : Z → Y
  family : (Z → K) → I → Y → K
  base (F w) : family F ideal (upper w) = F w
  weightZero : X → K → (Z → K) → Prop
  form : X → K → (I → Y → K) → Prop
  maass : Nat → K → (Y → K) → Prop
  zero (x eigenvalue F) : weightZero x eigenvalue F ↔ c.transforms p x F ∧ L.eigen eigenvalue F
  forms (x eigenvalue F) : weightZero x eigenvalue F ↔ form x eigenvalue (family F)
  component (x eigenvalue H) : form x eigenvalue H → ∀ i, maass 0 eigenvalue (H i)
  real (k eigenvalue H) : maass k eigenvalue H → (∃ y, H y ≠ 0) →
    bound eigenvalue ∨ ∃ l : Nat, 2 ≤ l ∧ l ≤ k

theorem principal_bound_from_rational_comparison [Domain K] [DecidableEq U]
    (test : ∀ a : K, a = 0 ∨ a ≠ 0)
    (h : p.principal r f) (hf : L.eigen μ f) {z : Z} (nonzero : f z ≠ 0)
    {bound : K → Prop} (q : RationalComparison c L I Y bound) :
    ∃ (s : U → Mat R) (x : X) (w : Z), c.lifts s ∧ x ∈ d.chars ∧ p.scale w = z ∧
      let F := project (d := d) p s x (fun y => f (p.scale y))
      q.form x μ (q.family F) ∧ q.family F q.ideal (q.upper w) ≠ 0 ∧ bound μ := by
  obtain ⟨s,x,w,hs,hx,hw,good⟩ := nonzero_nebentypus_component c L test h hf nonzero
  let F := project (d := d) p s x (fun y => f (p.scale y))
  have g : F w ≠ 0 ∧ c.transforms p x F ∧ L.eigen μ F := good
  have form := (q.forms x μ F).mp ((q.zero x μ F).mpr g.2)
  have m := q.component x μ _ form q.ideal
  have ne : q.family F q.ideal (q.upper w) ≠ 0 := by rw [q.base]; exact g.1
  refine ⟨s,x,w,hs,hx,hw,form,ne,?_⟩
  cases q.real _ _ _ m ⟨_,ne⟩ with
  | inl a => exact a
  | inr e =>
    obtain ⟨l,u,v⟩ := e
    exact False.elim (Nat.not_lt_zero 1 (Nat.le_trans u v))

end Bridge

namespace Bridge
variable {R S U X Z K : Type} [Scalar R] [Scalar S] [Scalar K] {N : R}
    {r : Reduction N S} {d : Duality U X K} {p : Plane N Z}

/- Equality of the two sets of spectral parameters, with no counting
   of eigenfunctions. The inverse dilation must preserve admissibility. -/
theorem square_level_spectrum_iff [Domain K] [DecidableEq U]
    (c : Coordinates r d) (L : Calculus p K) (μ : K)
    (test : ∀ a : K, a = 0 ∨ a ≠ 0) (divides : ∀ t, r.red t = 0 → ∃ q, t = N*q)
    (inverse : ∀ F, L.good F → ∃ f, L.good f ∧ (fun z => f (p.scale z)) = F) :
    (∃ (f : Z → K) (z : Z), p.principal r f ∧ L.eigen μ f ∧ f z ≠ 0) ↔
    (∃ x F w, c.transforms p x F ∧ L.eigen μ F ∧ F w ≠ 0) := by
  constructor
  · intro h
    obtain ⟨f,z,hf,he,hz⟩ := h
    obtain ⟨s,x,w,_,_,_,good⟩ := nonzero_nebentypus_component c L test hf he hz
    exact ⟨x,_,w,good.2.1,good.2.2,good.1⟩
  · intro h
    obtain ⟨x,F,w,hx,he,hw⟩ := h
    obtain ⟨f,hf,rfl⟩ := inverse F he.1
    obtain ⟨a,b,z,hz⟩ := descent_of_inflated_character c L divides hx hf he hw
    exact ⟨f,z,a,b,hz⟩

end Bridge

/- II. The permutation lattice, the split lattice and rational transport. -/

namespace Bridge
open Abel Scalar

/- Coordinates on the two integral models. In the split model s belongs to
   the extra line. The four remaining coordinates use [e₁], …, [e₄]. -/
structure Five (K : Type) where
  s : K
  x : K
  y : K
  z : K
  w : K

namespace Five
variable {K : Type}

def rotate (v : Five K) : Five K := ⟨v.w,v.s,v.x,v.y,v.z⟩

def replace (a : K) (v : Five K) : Five K := ⟨a,v.x,v.y,v.z,v.w⟩

def diagonal (a : K) : Five K := ⟨a,a,a,a,a⟩

def plus [Add K] (u v : Five K) : Five K :=
  ⟨u.s+v.s,u.x+v.x,u.y+v.y,u.z+v.z,u.w+v.w⟩

def scale [Mul K] (a : K) (v : Five K) : Five K :=
  ⟨a*v.s,a*v.x,a*v.y,a*v.z,a*v.w⟩

def tailSum [Add K] (v : Five K) := (v.x + v.y) + (v.z + v.w)
def sum [Add K] (v : Five K) := v.s + v.tailSum
def five [Add K] (a : K) := (diagonal a).sum

section
variable [Abel K]

def delta (v : Five K) : Five K := ⟨0,-v.s+v.x,-v.s+v.y,-v.s+v.z,-v.s+v.w⟩
def compareMap (v : Five K) := replace v.sum v.delta
def companion (v : Five K) : Five K := ⟨v.s,-v.w,-v.w+v.x,-v.w+v.y,-v.w+v.z⟩

theorem sumAdd (u v : Five K) : (u.plus v).sum = u.sum + v.sum := by
  unfold sum tailSum plus
  dsimp only
  rw [shuffle u.x, shuffle u.z, shuffle (u.x+u.y), shuffle u.s]

theorem compareAdd (u v : Five K) :
    (u.plus v).compareMap = u.compareMap.plus v.compareMap := by
  unfold compareMap
  rw [sumAdd]
  unfold plus delta replace
  dsimp only
  rw [negSum, shuffle (-u.s) (-v.s), shuffle (-u.s) (-v.s),
      shuffle (-u.s) (-v.s), shuffle (-u.s) (-v.s)]

theorem translateDelta (a : K) (v : Five K) :
    ((diagonal a).plus v).delta = v.delta := by
  have t (b : K) : -(a + v.s) + (a + b) = -v.s + b := by
    rw [negSum, shuffle, negAdd, zeroAdd]
  unfold delta plus diagonal
  dsimp only
  rw [t,t,t,t]

theorem restore (v : Five K) : (diagonal v.s).plus v.delta = v := by
  unfold delta plus diagonal
  dsimp only
  rw [addZero, remove, remove, remove, remove]

theorem quotient_by_diagonal (u v : Five K) :
    u.delta = v.delta ↔ ∃ a : K, u = (diagonal a).plus v := by
  constructor
  · intro h
    refine ⟨u.s + -v.s, ?_⟩
    have e : (diagonal u.s).plus v.delta = (diagonal (u.s + -v.s)).plus v := by
      unfold delta plus diagonal
      dsimp only
      rw [addZero, assoc, negAdd, addZero, assoc, assoc, assoc, assoc]
    exact (restore u).symm.trans ((congrArg (plus (diagonal u.s)) h).trans e)
  · intro h
    obtain ⟨a,e⟩ := h
    rw [e, translateDelta]

theorem splitDelta (v : Five K) : (replace 0 v).delta = replace 0 v := by
  unfold delta replace
  dsimp only
  rw [negZero, zeroAdd, zeroAdd, zeroAdd, zeroAdd]

def descend (T : Five K → Five K) (v : Five K) :=
  replace v.s (T (replace 0 v)).delta

/- Applies to every permutation of the five roots. -/
theorem permutation_equivariance (T : Five K → Five K)
    (traceSum : ∀ v, (T v).sum = v.sum)
    (fix : ∀ a v, T ((diagonal a).plus v) = (diagonal a).plus (T v)) (v : Five K) :
    (T v).compareMap = descend T v.compareMap := by
  have e := congrArg T (restore v)
  rw [fix] at e
  have same := congrArg delta e
  rw [translateDelta] at same
  unfold compareMap descend
  rw [traceSum, ← same]
  rfl

theorem sumRotation (v : Five K) : v.rotate.sum = v.sum := by
  unfold sum tailSum rotate
  dsimp only
  rw [comm v.w, assoc v.s, assoc v.s, assoc v.x, assoc v.y, assoc v.x]

theorem integral_intertwiner (v : Five K) :
    v.rotate.compareMap = v.compareMap.companion := by
  rw [permutation_equivariance rotate sumRotation (fun _ _ => rfl)]
  unfold descend rotate companion delta replace
  dsimp only
  rw [addZero]

theorem sumDelta (v : Five K) : v.sum = five v.s + v.delta.tailSum := by
  have e := congrArg sum (restore v)
  rw [sumAdd] at e
  have h : v.delta.sum = v.delta.tailSum := zeroAdd _
  rw [h] at e
  exact e.symm

def unsplit (divide : K → K) (v : Five K) :=
  (diagonal (divide (v.s + -v.tailSum))).plus (replace 0 v)

theorem rational_equivalence (divide : K → K)
    (left : ∀ a, divide (five a) = a) (right : ∀ a, five (divide a) = a)
    (v : Five K) :
    unsplit divide v.compareMap = v ∧ (unsplit divide v).compareMap = v := by
  constructor
  · change (diagonal (divide (v.sum + -v.delta.tailSum))).plus v.delta = v
    rw [sumDelta, assoc, opposite, addZero, left, restore]
  · unfold unsplit compareMap
    rw [translateDelta, splitDelta, sumAdd]
    change replace (five (divide (v.s + -v.tailSum)) + (0 + v.tailSum)) (replace 0 v) = v
    rw [right, zeroAdd, assoc, negAdd, addZero]
    rfl

end

theorem compareScale [Scalar K] (a : K) (v : Five K) :
    (scale a v).compareMap = scale a v.compareMap := by
  unfold compareMap delta replace sum tailSum scale
  dsimp only
  rw [distrib, distrib, distrib, distrib, distrib, distrib, distrib, distrib, mulNeg]

end Five
end Bridge

namespace Bridge.Five
open Abel Scalar

variable {K : Type} [Scalar K]

/- A dimension certificate is a linear parametrization by n independent
   scalars, bijective onto the fixed space. Injectivity is pointwise. -/
def fixedDimension (F : Five K → Five K) (n : Nat) : Prop :=
  ∃ chart : (Fin n → K) → Five K,
    (∀ a b t, chart (fun i => a i + t * b i) = (chart a).plus (scale t (chart b))) ∧
    (∀ a b, chart a = chart b → ∀ i, a i = b i) ∧
    (∀ v, F v = v ↔ ∃ a, chart a = v)

omit [Scalar K] in
theorem rotationFixed (v : Five K) : v.rotate = v ↔ diagonal v.s = v := by
  constructor
  · intro h
    have a : v.s = v.x := congrArg Five.x h
    have b : v.x = v.y := congrArg Five.y h
    have c : v.y = v.z := congrArg Five.z h
    have d : v.z = v.w := congrArg Five.w h
    change (⟨v.s,v.s,v.s,v.s,v.s⟩ : Five K) = ⟨v.s,v.x,v.y,v.z,v.w⟩
    rw [a,b,c,d]
  · intro h
    exact (congrArg rotate h.symm).trans h

theorem regular_fixed_dimension : fixedDimension (@rotate K) 1 := by
  let i : Fin 1 := ⟨0,Nat.zero_lt_succ _⟩
  refine ⟨fun a => diagonal (a i), fun _ _ _ => rfl, ?_, ?_⟩
  · intro a b h j
    have e : a i = b i := congrArg Five.s h
    cases j with
    | mk t ht =>
      cases t with
      | zero => exact e
      | succ t => exact False.elim (Nat.not_lt_zero t (Nat.lt_of_succ_lt_succ ht))
  · intro v
    constructor
    · intro h
      exact ⟨fun _ => v.s,(rotationFixed v).mp h⟩
    · intro h
      obtain ⟨a,e⟩ := h
      exact (congrArg rotate e.symm).trans e

theorem fiveZero (ch : five (1 : K) = 0) (x : K) : five x = 0 := by
  have e := congrArg (· * x) ch
  change ((1 + ((1+1)+(1+1))) : K) * x = 0 * x at e
  rw [expand, expand, expand, unit, zeroMul] at e
  exact e

def splitPair (s x : K) : Five K := ⟨s,x,x+x,x+(x+x),-x⟩

theorem companionFixed (ch : five (1 : K) = 0) (v : Five K) :
    v.companion = v ↔ splitPair v.s v.x = v := by
  constructor
  · intro h
    have a : -v.w = v.x := congrArg Five.x h
    have b : -v.w + v.x = v.y := congrArg Five.y h
    have c : -v.w + v.y = v.z := congrArg Five.z h
    have d : -v.x = v.w := (congrArg Neg.neg a.symm).trans (negNeg _)
    rw [a] at b c
    change (⟨v.s,v.x,v.x+v.x,v.x+(v.x+v.x),-v.x⟩ : Five K) = ⟨v.s,v.x,v.y,v.z,v.w⟩
    rw [b,c,d]
  · intro h
    have last : v.x + (v.x + (v.x + v.x)) = -v.x := by
      apply cancel (s := v.x)
      rw [opposite, ← assoc v.x v.x (v.x + v.x)]
      exact fiveZero ch _
    have e : (splitPair v.s v.x).companion = splitPair v.s v.x := by
      unfold splitPair companion
      dsimp only
      rw [negNeg, last]
    exact (congrArg companion h.symm).trans (e.trans h)

theorem split_fixed_dimension (ch : five (1 : K) = 0) :
    fixedDimension (@companion K _) 2 := by
  let i : Fin 2 := ⟨0,Nat.zero_lt_succ _⟩
  let j : Fin 2 := ⟨1,Nat.lt_succ_self _⟩
  refine ⟨fun a => splitPair (a i) (a j), ?_, ?_, ?_⟩
  · intro a b t
    dsimp only
    unfold splitPair plus scale
    dsimp only
    rw [shuffle, shuffle (a j) (t*b j), negSum, ← mulNeg, ← distrib, ← distrib]
  · intro a b h u
    cases u with
    | mk m hm =>
      cases m with
      | zero => exact congrArg Five.s h
      | succ m =>
        cases m with
        | zero => exact congrArg Five.x h
        | succ m =>
          exact False.elim (Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hm)))
  · intro v
    constructor
    · intro h
      exact ⟨fun k => match k.val with | 0 => v.s | _+1 => v.x, (companionFixed ch v).mp h⟩
    · intro h
      obtain ⟨a,e⟩ := h
      subst v
      exact (companionFixed ch _).mpr rfl

theorem padic5_frobenius_lattice_kernel_separation (ch : five (1 : K) = 0) :
    fixedDimension (@rotate K) 1 ∧ fixedDimension (@companion K _) 2 :=
  ⟨regular_fixed_dimension,split_fixed_dimension ch⟩

end Bridge.Five

namespace Bridge.Five
open Abel Scalar

variable {K : Type} [Scalar K]

def norm (F : Five K → Five K) (v : Five K) :=
  v.plus ((F v).plus ((F (F v)).plus ((F (F (F v))).plus (F (F (F (F v)))))))

theorem normNaturality {F G : Five K → Five K} (A : Five K → Five K)
    (add : ∀ v w, A (v.plus w) = (A v).plus (A w))
    (eq : ∀ v, A (F v) = G (A v)) (v : Five K) :
    A (norm F v) = norm G (A v) := by
  unfold norm
  rw [add,add,add,add,eq,eq,eq,eq,eq,eq,eq,eq,eq,eq]

theorem normRotation (v : Five K) : norm rotate v = diagonal v.sum := by
  have move (u : Five K) : (norm rotate u).s = u.sum := by
    change u.s + (u.w + (u.z + (u.y + u.x))) = u.s + (u.x + u.y + (u.z + u.w))
    rw [comm u.y, ← assoc u.w, comm u.w, comm (u.z+u.w)]
  have a : (norm rotate v).w = v.sum := (move v.rotate).trans (sumRotation _)
  have b : (norm rotate v).z = v.sum :=
    (move v.rotate.rotate).trans ((sumRotation _).trans (sumRotation _))
  have c : (norm rotate v).y = v.sum :=
    (move v.rotate.rotate.rotate).trans ((sumRotation _).trans ((sumRotation _).trans (sumRotation _)))
  have d : (norm rotate v).x = v.sum := (move v.rotate.rotate.rotate.rotate).trans
    ((sumRotation _).trans ((sumRotation _).trans ((sumRotation _).trans (sumRotation _))))
  let t := norm rotate v
  change (⟨t.s,t.x,t.y,t.z,t.w⟩ : Five K) = diagonal v.sum
  unfold t
  rw [move, d, c, b, a]
  rfl

theorem replaceNorm (a : K) (v : Five K) :
    norm companion (replace a v) = replace (five a) (norm companion v) := by
  have h : a + (a + (a + (a + a))) = five a := by
    rw [← assoc a a (a+a)]
    rfl
  unfold norm plus companion replace
  dsimp only
  rw [h]

theorem normSplit (v : Five K) :
    norm companion v = replace (five v.s) (diagonal 0) := by
  have e := normNaturality compareMap compareAdd integral_intertwiner (replace 0 v)
  rw [normRotation] at e
  have q := congrArg (replace v.s) (show (replace 0 v).delta = replace 0 v from splitDelta v)
  have f : replace v.s (compareMap (replace 0 v)) = v := q
  have eq := replaceNorm v.s (compareMap (replace 0 v))
  rw [f, ← e] at eq
  have d (x : K) : (diagonal x).delta = diagonal 0 := by
    unfold delta diagonal
    dsimp only
    rw [negAdd]
  unfold compareMap at eq
  rw [d] at eq
  exact eq

theorem norm_obstructs_integral_conjugacy
    (ch : five (1 : K) = 0) (nz : (1 : K) ≠ 0) (A : Five K → Five K)
    (add : ∀ v w, A (v.plus w) = (A v).plus (A w))
    (eq : ∀ v, A v.rotate = (A v).companion) :
    ¬ (∀ v w, A v = A w → v = w) := by
  intro inj
  have fixed (v : Five K) : A (diagonal v.sum) = diagonal 0 := by
    rw [← normRotation, normNaturality A add eq, normSplit, fiveZero ch]
    rfl
  have hit (s : K) : A (diagonal s) = diagonal 0 := by
    have e := fixed ⟨s,0,0,0,0⟩
    unfold sum tailSum at e
    dsimp only at e
    rw [zeroAdd, zeroAdd, addZero] at e
    exact e
  exact nz (congrArg Five.s (inj _ _ ((hit 1).trans (hit 0).symm)))

end Bridge.Five

namespace Bridge.Five
open Abel Scalar

/- Laplace expansion, with the five images of the basis stored as columns.
   The parameter T may itself be the indeterminate in a polynomial ring. -/
variable {K : Type} [Scalar K]

def det3 (a b c d e f g h i : K) :=
  a*(e*i + -(f*h)) + -(b*(d*i + -(f*g))) + c*(d*h + -(e*g))

def det4 (a b c d e f g h i j k l m n p q : K) :=
  a * det3 f g h j k l n p q + -(b * det3 e g h i k l m p q)
   + c * det3 e f h i j l m n q + -(d * det3 e f g i j k m n p)

def determinant (F : Five K → Five K) : K :=
  let a := F ⟨1,0,0,0,0⟩
  let b := F ⟨0,1,0,0,0⟩
  let c := F ⟨0,0,1,0,0⟩
  let d := F ⟨0,0,0,1,0⟩
  let e := F ⟨0,0,0,0,1⟩
  a.s * det4 b.x b.y b.z b.w c.x c.y c.z c.w d.x d.y d.z d.w e.x e.y e.z e.w
  + -(a.x * det4 b.s b.y b.z b.w c.s c.y c.z c.w d.s d.y d.z d.w e.s e.y e.z e.w)
  + a.y * det4 b.s b.x b.z b.w c.s c.x c.z c.w d.s d.x d.z d.w e.s e.x e.z e.w
  + -(a.z * det4 b.s b.x b.y b.w c.s c.x c.y c.w d.s d.x d.y d.w e.s e.x e.y e.w)
  + a.w * det4 b.s b.x b.y b.z c.s c.x c.y c.z d.s d.x d.y d.z e.s e.x e.y e.z

def characteristic (F : Five K → Five K) (t : K) :=
  determinant (fun v => (scale t v).plus (scale (-1) (F v)))

theorem determinant_comparison : determinant (@compareMap K _) = five (1 : K) := by
  unfold determinant compareMap replace delta sum tailSum
  dsimp only
  conv => lhs; simp only [det4, det3, mulZero, zeroMul, unit, mulOne, addZero, zeroAdd, negZero, negNeg, negMul]
  unfold five sum tailSum diagonal
  dsimp only
  rw [assoc, assoc, assoc, assoc]

theorem regular_polynomial (t : K) :
    characteristic rotate t = t*(t*(t*(t*t))) + -1 := by
  unfold characteristic determinant scale rotate plus
  dsimp only
  conv => lhs; simp only [det4, det3, mulZero, zeroMul, mulOne, addZero, zeroAdd, negZero, negNeg, mulNeg]

theorem split_polynomial (t : K) :
    characteristic companion t = (t + -1) * (t*(t*(t*(t+1)+1)+1)+1) := by
  unfold characteristic determinant scale companion plus
  dsimp only
  conv => lhs; simp only [det4, det3, mulZero, zeroMul, mulOne, addZero, zeroAdd, negZero, negNeg, mulNeg]

theorem cyclotomicStep (t x a : K) (e : (t + -1) * x = a + -1) :
    (t + -1) * (t*x + 1) = t*a + -1 := by
  rw [distrib, mulOne, commute, e, distrib, mulNeg, mulOne,
      assoc, ← assoc (-t), negAdd, zeroAdd]

def trace (F : Five K → Five K) : K :=
  (F ⟨1,0,0,0,0⟩).s + ((F ⟨0,1,0,0,0⟩).x + (F ⟨0,0,1,0,0⟩).y) +
    ((F ⟨0,0,0,1,0⟩).z + (F ⟨0,0,0,0,1⟩).w)

theorem frobenius_characteristic_polynomial (t : K) :
    characteristic rotate t = t*(t*(t*(t*t))) + -1 ∧
    characteristic companion t = characteristic rotate t ∧
    trace (@rotate K) = trace (@companion K _) := by
  refine ⟨regular_polynomial t, ?_, ?_⟩
  · have e := cyclotomicStep t 1 t (mulOne _)
    rw [mulOne] at e
    rw [split_polynomial, regular_polynomial]
    exact cyclotomicStep _ _ _ (cyclotomicStep _ _ _ (cyclotomicStep _ _ _ e))
  · unfold trace rotate companion
    dsimp only
    rw [negZero, zeroAdd, zeroAdd, zeroAdd, zeroAdd, addZero, addZero, opposite]

end Bridge.Five

namespace Bridge
open Five

inductive Residue
  | zero | one | two | three | four

namespace Residue

def next : Residue → Residue
  | zero => one
  | one => two
  | two => three
  | three => four
  | four => zero

def add (x y : Residue) : Residue :=
  match x with
  | zero => y
  | one => y.next
  | two => y.next.next
  | three => y.next.next.next
  | four => y.next.next.next.next

def negative : Residue → Residue
  | zero => zero
  | one => four
  | two => three
  | three => two
  | four => one

def product (x y : Residue) : Residue :=
  match x with
  | zero => zero
  | one => y
  | two => add y y
  | three => add (add y y) y
  | four => negative y

theorem addition (x y z : Residue) : add (add x y) z = add x (add y z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem multiplication (x y z : Residue) : product (product x y) z = product x (product y z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem distribution (x y z : Residue) : product x (add y z) = add (product x y) (product x z) := by
  cases x <;> cases y <;> cases z <;> rfl

instance fieldOperations : Scalar Residue where
  add := add
  zero := zero
  neg := negative
  mul := product
  one := one
  assoc := addition
  comm := by intro x y; cases x <;> cases y <;> rfl
  zeroAdd := by intro x; rfl
  opposite := by intro x; cases x <;> rfl
  times := multiplication
  swap := by intro x y; cases x <;> cases y <;> rfl
  unit := by intro x; rfl
  distrib := distribution

def reciprocal : Residue → Residue
  | zero => zero
  | one => one
  | two => three
  | three => two
  | four => four

theorem field (x : Residue) (h : x ≠ 0) : x * x.reciprocal = 1 := by
  cases x with
  | zero => exact False.elim (h rfl)
  | one | two | three | four => rfl

theorem distinct : (1 : Residue) ≠ 0 := by
  intro h
  change one = zero at h
  cases h

theorem mod_five_kernel_and_norm :
    fixedDimension (@rotate Residue) 1 ∧ fixedDimension (@companion Residue _) 2 ∧
    ∀ A : Five Residue → Five Residue, (∀ v w, A (v.plus w) = (A v).plus (A w)) →
      (∀ v, A v.rotate = (A v).companion) → ¬ (∀ v w, A v = A w → v = w) := by
  have ch : five (1 : Residue) = 0 := rfl
  have dims := padic5_frobenius_lattice_kernel_separation ch
  exact ⟨dims.1,dims.2, norm_obstructs_integral_conjugacy ch distinct⟩

end Residue
end Bridge

namespace Bridge
open Scalar Abel Five
variable {K : Type} [Scalar K]

def powFive (t : K) := t*(t*(t*(t*t)))

/- Both a+1 and -a satisfy x² = x+u with u = a(a+1). -/
theorem quadraticReduction (x u : K) (h : x*x = x+u) :
    powFive x = x*(1 + u + u + u + u*u) + (u + u*u + u*u) := by
  have step (b c : K) : x*(x*b+c) = x*(b+c) + u*b := by
    rw [distrib, ← times, h, expand, distrib, assoc, comm (u*b), assoc]
  have e : x*(x+u) = x*(1+u) + u := by
    rw [distrib, h, distrib, mulOne, assoc, comm u, assoc]
  unfold powFive
  rw [h,e,step,step]
  conv => lhs; simp only [distrib, mulOne, assoc, switch, comm]
  conv => rhs; simp only [distrib, mulOne, assoc, switch, comm]

theorem binomial_five (a : K) :
    powFive (a+1) = powFive a + 1 + five (a*(a+1) + a*(a+1)*(a*(a+1))) := by
  let u := a*(a+1)
  have he : (a+1)*(a+1) = (a+1)+u := by rw [expand, unit, comm]
  have hf : -a * -a = -a + u := by
    unfold u
    rw [negMul, mulNeg, negNeg, distrib, mulOne, comm (a*a), ← assoc, negAdd, zeroAdd]
  have e : powFive (-a) = -powFive a := by
    unfold powFive
    conv => lhs; simp only [negMul, mulNeg, negNeg]
  have s : powFive (a+1) + -powFive a = 1 + five (u + u*u) := by
    rw [← e, quadraticReduction _ _ he, quadraticReduction _ _ hf, shuffle,
        ← expand, comm a, assoc (1 : K) a, opposite, addZero, unit]
    unfold five Five.sum tailSum diagonal
    dsimp only
    conv => lhs; simp only [assoc, comm, switch]
    conv => rhs; simp only [assoc, comm, switch]
  rw [assoc, ← s, switch, opposite, addZero]

end Bridge

namespace Bridge
open Scalar Abel Five
variable {K I : Type} [Scalar K]

/- Monicity by divided differences. No factorization library is needed. -/
def monic (n : Nat) : (K → K) → Prop :=
  Nat.rec (motive := fun _ => (K → K) → Prop)
    (fun p => ∀ x, p x = 1)
    (fun _ smaller p => ∀ a, ∃ q, smaller q ∧ ∀ x, p x = p a + (-a + x) * q x) n

theorem hornerMonic (n : Nat) (p : K → K) (hp : monic n p) (b : K) :
    monic (n+1) (fun x => x*p x + b) := by
  induction n generalizing p b with
  | zero =>
    intro a
    refine ⟨fun _ => 1, fun _ => rfl, ?_⟩
    intro x
    dsimp only
    rw [hp x, hp a, mulOne, mulOne, mulOne, assoc a, switch a b, remove, comm]
  | succ n ih =>
    intro a
    obtain ⟨q,hq,e⟩ := hp a
    refine ⟨fun x => x*q x + p a, ih q hq (p a), ?_⟩
    intro x
    dsimp only
    rw [e x, distrib, commute x, distrib (-a+x), expand (-a) x (p a), negMul]
    rw [assoc (a*p a), switch (a*p a) b, switch (a*p a), remove, comm b, comm ((-a+x)*(x*q x))]

theorem exhaustRoots [Domain K] (nz : (1 : K) ≠ 0) (test : ∀ a b : K, a = b ∨ a ≠ b)
    (f : I → K) (inj : ∀ i j, f i = f j → i = j)
    (l : List I) (nd : l.Nodup) (p : K → K) (hp : monic l.length p)
    (roots : ∀ i, i ∈ l → p (f i) = 0)
    (w : K) (hw : p w = 0) : ∃ i, f i = w := by
  induction l generalizing p with
  | nil => exact False.elim (nz ((hp w).symm.trans hw))
  | cons i l ih =>
    cases test (f i) w with
    | inl e => exact ⟨i,e⟩
    | inr ne =>
      obtain ⟨q,hq,eq⟩ := hp (f i)
      have nextRoot (x : K) (hx : p x = 0) (diff : f i ≠ x) : q x = 0 := by
        have h := eq x
        rw [hx, roots i (.head _), zeroAdd, expand, negMul] at h
        exact Domain.separate diff (diffZero.mp h.symm)
      cases nd with
      | cons fresh rest =>
        exact ih rest q hq (fun j hj => nextRoot _ (roots j (.tail _ hj))
          (fun e => fresh j hj (inj i j e))) (nextRoot w hw ne)

theorem quinticMonic : monic 5 (fun x : K => powFive x + -(x+1)) := by
  have a : monic 0 (fun _ : K => 1) := fun _ => rfl
  have b := hornerMonic 0 _ a 0
  have c := hornerMonic 1 _ b 0
  have d := hornerMonic 2 _ c 0
  have e := hornerMonic 3 _ d (-1)
  have f := hornerMonic 4 _ e (-1)
  intro v
  obtain ⟨q,hq,h⟩ := f v
  refine ⟨q,hq,?_⟩
  intro x
  have s := h x
  dsimp only at s
  rw [mulOne, addZero, addZero, addZero, distrib, mulNeg, mulOne, assoc,
      mulOne, addZero, addZero, addZero, distrib, mulNeg, mulOne, assoc (v*_)] at s
  dsimp only
  rw [negSum,negSum]
  exact s

end Bridge

namespace Bridge
open Scalar Abel Five

structure PrimeMap (K : Type) [Scalar K] where
  map : Residue → K
  nontrivial : (1 : K) ≠ 0
  zero : map 0 = 0
  one : map 1 = 1
  add (i j) : map (i+j) = map i + map j
  mul (i j) : map (i*j) = map i * map j

namespace PrimeMap
variable {K : Type} [Scalar K] (b : PrimeMap K)

theorem faithful (x y : Residue) (h : b.map x = b.map y) : x = y := by
  have reflect (z : Residue) (hz : b.map z = 0) : z = 0 := by
    have e : z = 0 ∨ z ≠ 0 := by
      cases z with
      | zero => exact .inl rfl
      | one | two | three | four => exact .inr (by intro eq; cases eq)
    cases e with
    | inl a => exact a
    | inr ne =>
      have t := congrArg b.map (Residue.field z ne)
      rw [b.mul, b.one, hz, zeroMul] at t
      exact False.elim (b.nontrivial t.symm)
  apply diffZero.mp
  apply reflect
  rw [b.add, ← h, ← b.add, negAdd, b.zero]

include b in
theorem characteristicFive : five (1 : K) = 0 := by
  have e := congrArg b.map (show five (1 : Residue) = 0 from rfl)
  unfold five Five.sum tailSum diagonal at e
  dsimp only at e
  rw [b.add, b.add, b.add, b.one, b.zero] at e
  exact e

def root (a : K) (j : Residue) := a + b.map j

theorem shift (a : K) (i : Residue) : b.root a i.next = b.root a i + 1 := by
  change a + b.map (1+i) = (a+b.map i)+1
  rw [b.add,b.one,comm (1 : K),assoc]

theorem orbit (a : K) (h : powFive a = a+1) (i : Residue) :
    powFive (b.root a i) = b.root a i + 1 := by
  have start : powFive (b.root a .zero) = b.root a .zero + 1 := by
    change powFive (a+b.map 0) = a+b.map 0 + 1
    rw [b.zero,addZero,h]
  have step (j : Residue) (e : powFive (b.root a j) = b.root a j + 1) :
      powFive (b.root a j.next) = b.root a j.next + 1 := by
    rw [b.shift, binomial_five, fiveZero b.characteristicFive, addZero, e]
  cases i with
  | zero => exact start
  | one => exact step .zero start
  | two => exact step .one (step .zero start)
  | three => exact step .two (step .one (step .zero start))
  | four => exact step .three (step .two (step .one (step .zero start)))

theorem frobenius_five_cycle [Domain K] (test : ∀ x y : K, x = y ∨ x ≠ y)
    (a : K) (h : powFive a = a + 1) :
    (∀ i j, b.root a i = b.root a j → i = j) ∧
    (∀ i, powFive (b.root a i) = b.root a i.next) ∧
    (∀ w, powFive w = w + 1 ↔ ∃ i, b.root a i = w) := by
  have inj (i j) (e : b.root a i = b.root a j) : i = j := b.faithful i j (cancel e)
  refine ⟨inj, fun i => (b.orbit a h i).trans (b.shift _ _).symm, ?_⟩
  let l : List Residue := [.zero,.one,.two,.three,.four]
  have nd : l.Nodup := by
    unfold l List.Nodup
    refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))
    all_goals
      intro j hj eq
      subst j
      repeat (cases hj <;> rename_i hj)
  intro w
  constructor
  · intro e
    apply exhaustRoots b.nontrivial test _ inj l nd _ quinticMonic
    · intro i _
      rw [b.orbit a h, opposite]
    · rw [e,opposite]
  · intro e
    obtain ⟨i,eq⟩ := e
    rw [← eq, b.orbit a h]

end PrimeMap
end Bridge

namespace Bridge.Five
open Scalar Abel
variable {K : Type} [Scalar K]

theorem five_mul (a : K) : five 1 * a = five a := by
  unfold five sum tailSum diagonal
  dsimp only
  rw [expand,expand,expand,unit]

theorem five_nonzero [LinearAction.CharZero K] : five (1:K) ≠ 0 := by
  intro z
  have t : Cusp.repeatSum 5 (1:K) = Cusp.repeatSum 0 1 := by
    change 1 + (1 + (1 + (1 + ((1:K)+0)))) = 0
    rw [addZero]
    rw [← assoc 1 1 (1+1)]
    exact z
  have f : (5:Nat) = 0 := LinearAction.CharZero.faithful t
  cases f

def obstruction (v : Five K) : K := v.s + -v.tailSum

theorem image_defect (v : Five K) : obstruction v.compareMap = five v.s := by
  change v.sum + -v.delta.tailSum = five v.s
  rw [sumDelta,assoc,opposite,addZero]

theorem comparison_image (v : Five K) :
    (∃ u : Five K, u.compareMap = v) ↔ (∃ a, v.obstruction = five a) := by
  constructor
  · intro h
    obtain ⟨u,rfl⟩ := h
    exact ⟨u.s,image_defect u⟩
  · intro h
    obtain ⟨a,e⟩ := h
    refine ⟨(diagonal a).plus (replace 0 v),?_⟩
    unfold compareMap
    rw [translateDelta,splitDelta,sumAdd]
    change replace (five a + (0 + v.tailSum)) (replace 0 v) = v
    rw [← e,zeroAdd]
    unfold obstruction
    rw [assoc,negAdd,addZero]
    rfl

theorem reduced_comparison_kernel (ch : five (1:K) = 0) (v : Five K) :
    v.compareMap = diagonal 0 ↔ diagonal v.s = v := by
  constructor
  · intro h
    have e : v.delta = diagonal 0 := congrArg (replace 0) h
    have k := restore v
    rw [e] at k
    unfold diagonal plus at k
    dsimp only at k
    rw [addZero] at k
    exact k
  · intro h
    have e : (diagonal v.s).compareMap = diagonal 0 := by
      unfold compareMap
      rw [show (diagonal v.s).sum = 0 from fiveZero ch _]
      unfold delta diagonal replace
      dsimp only
      rw [negAdd]
    exact (congrArg compareMap h.symm).trans e

/- Applying the norm to e₀ forces the image of the primitive diagonal
   to be five times a vector. This is impossible for an isomorphism. -/
theorem no_integral_isomorphism (localRing : ∀ a : K, five a ≠ 1)
    (A : Five K → Five K)
    (add : ∀ v w, A (v.plus w) = (A v).plus (A w))
    (eq : ∀ v, A v.rotate = (A v).companion)
    (onto : ∀ y, ∃ v, A v = y) (inj : ∀ v w, A v = A w → v = w) : False := by
  let u := (⟨1,0,0,0,0⟩ : Five K)
  let t := (A u).s
  obtain ⟨v,hv⟩ := onto ⟨t,0,0,0,0⟩
  have e := normNaturality A add eq u
  rw [normRotation,normSplit] at e
  have s : u.sum = 1 := by
    change 1 + (0+0+(0+(0:K))) = 1
    rw [zeroAdd,zeroAdd,addZero]
  rw [s] at e
  have a : A (v.plus ((v.plus v).plus (v.plus v))) = A (diagonal 1) := by
    rw [add,add,add,hv,e]
    unfold plus
    dsimp only
    rw [zeroAdd,zeroAdd,zeroAdd]
    rfl
  exact localRing v.s (congrArg Five.s (inj _ _ a))

end Bridge.Five

namespace Bridge
open Scalar Abel

/- A compatible integral action on the ambient vector space is forced
   by the scalar action on the field. -/
theorem scalar_tower_uniqueness {O K V : Type} [One K] (onField : O → K → K)
    (act : K → V → V) (one : ∀ v, act 1 v = v) (a b : O → V → V)
    (ha : ∀ z x v, a z (act x v) = act (onField z x) v)
    (hb : ∀ z x v, b z (act x v) = act (onField z x) v) (z v) :
    a z v = b z v := by
  have t := (ha z 1 v).trans (hb z 1 v).symm
  rw [one] at t
  exact t

/- Expressions generate the integral subalgebra inside the rational
   endomorphism algebra. The scalar alphabet O remains integral. -/
inductive Expression (G O : Type) where
  | generator (g : G)
  | constant (r : O)
  | add (p q : Expression G O)
  | mul (p q : Expression G O)

namespace Five
variable {K G O : Type} [Scalar K]

def evaluate (embed : O → K) (T : G → Five K → Five K) :
    Expression G O → Five K → Five K
  | .generator g => T g
  | .constant a => scale (embed a)
  | .add p q => fun v => plus (evaluate embed T p v) (evaluate embed T q v)
  | .mul p q => fun v => evaluate embed T p (evaluate embed T q v)

def generated (embed : O → K) (T : G → Five K → Five K) (E : Five K → Five K) :=
  ∃ p, ∀ v, E v = evaluate embed T p v

theorem transport_expression (embed : O → K) (T : G → Five K → Five K)
    (s : ∀ g v, (T g v).sum = v.sum)
    (a : ∀ g x v, T g ((diagonal x).plus v) = (diagonal x).plus (T g v))
    (p : Expression G O) (v : Five K) :
    (evaluate embed T p v).compareMap =
      evaluate embed (fun g => descend (T g)) p v.compareMap := by
  induction p generalizing v with
  | generator g => exact permutation_equivariance _ (s g) (a g) v
  | constant r => exact compareScale _ _
  | add p q hp hq =>
    rw [evaluate,evaluate,compareAdd,hp,hq]
  | mul p q hp hq =>
    rw [evaluate,evaluate,hp,hq]

theorem traceCongr {E H : Five K → Five K} (e : ∀ v, E v = H v) : trace E = trace H := by
  unfold trace
  rw [e,e,e,e,e]

theorem same_spanned_algebra {embed : O → K} {T J : G → Five K → Five K}
    (h : ∀ g v, T g v = J g v) (E : Five K → Five K) :
    generated embed T E ↔ generated embed J E := by
  have e (p : Expression G O) (v : Five K) : evaluate embed T p v = evaluate embed J p v := by
    induction p generalizing v with
    | generator g => exact h g v
    | constant r => rfl
    | add p q hp hq =>
      rw [evaluate,evaluate]
      dsimp only
      rw [hp,hq]
    | mul p q hp hq =>
      rw [evaluate,evaluate]
      dsimp only
      rw [hp,hq]
  exact ⟨fun ⟨p,hp⟩ => ⟨p,fun x => (hp x).trans (e p x)⟩,
    fun ⟨p,hp⟩ => ⟨p,fun x => (hp x).trans (e p x).symm⟩⟩

end Five
end Bridge

namespace Bridge.Five
open Scalar Abel LinearAction
variable {K G O : Type} [Scalar K]

theorem invert_comparison [FieldUnits K] [CharZero K] :
    ∃ d : K, ∀ v : Five K, unsplit (fun a => d*a) v.compareMap = v ∧
      (unsplit (fun a => d*a) v).compareMap = v := by
  obtain ⟨d,h⟩ := FieldUnits.invert _ (five_nonzero (K := K))
  have left (a : K) : d*five a = a := by
    rw [← five_mul,← times,h,unit]
  have right (a : K) : five (d*a) = a := by
    rw [← five_mul,Bridge.commute,five_mul,left]
  exact ⟨d,rational_equivalence _ left right⟩

def identify (d : K) (H : Five K → Five K) (v : Five K) : Five K :=
  unsplit (fun a => d*a) (H v.compareMap)

/- After identification, both the generators and every integral word
   in them coincide pointwise, including products in either order. -/
theorem rational_shtuka_transport [FieldUnits K] [CharZero K]
    (embed : O → K) (T : G → Five K → Five K)
    (s : ∀ g v, (T g v).sum = v.sum)
    (a : ∀ g x v, T g ((diagonal x).plus v) = (diagonal x).plus (T g v)) :
    ∃ d : K,
      (∀ E, generated embed T E ↔ generated embed (fun g => identify d (descend (T g))) E) ∧
      ∀ p : Expression G O,
        (∀ v, identify d (evaluate embed (fun g => descend (T g)) p) v = evaluate embed T p v) ∧
        trace (identify d (evaluate embed (fun g => descend (T g)) p)) = trace (evaluate embed T p) := by
  obtain ⟨d,h⟩ := invert_comparison (K := K)
  have e (p : Expression G O) (v : Five K) :
      identify d (evaluate embed (fun g => descend (T g)) p) v = evaluate embed T p v := by
    unfold identify
    rw [← transport_expression embed T s a]
    exact (h _).1
  exact ⟨d,fun _ => same_spanned_algebra (fun g v => (e (.generator g) v).symm) _,
    fun p => ⟨e p,traceCongr (e p)⟩⟩

end Bridge.Five

/- III. Simultaneous density, trace reconstruction and continuous summands. -/

namespace Bridge
open Scalar Abel

/- A common ambient module containing one representative of each
   simple type under consideration. The acting group can be infinite. -/
structure LinearAction (G K V : Type) [Scalar K] [Abel V] where
  e : G
  mul : G → G → G
  run : G → V → V
  scale : K → V → V
  identity (v) : run e v = v
  action (g h v) : run g (run h v) = run (mul g h) v
  add (g v w) : run g (v+w) = run g v + run g w
  zero (g) : run g 0 = 0
  scalar (g a v) : run g (scale a v) = scale a (run g v)
  zeroVector (a) : scale a 0 = 0
  zeroScalar (v) : scale 0 v = 0
  minus (v) : scale (-1) v = -v
  distribute (a v w) : scale a (v+w) = scale a v + scale a w
  commute (a b v) : scale a (scale b v) = scale b (scale a v)

namespace LinearAction
variable {G K V I B : Type} [Scalar K] [Abel V] (L : LinearAction G K V)

/- Membership of the image of the group algebra, with finite derivations. -/
inductive Span : (V → V) → Prop where
  | zero : Span (fun _ => 0)
  | id : Span (fun v => v)
  | plus {A B} : Span A → Span B → Span (fun v => A v + B v)
  | scalar (a : K) {A} : Span A → Span (fun v => L.scale a (A v))
  | left (g : G) {A} : Span A → Span (fun v => L.run g (A v))

structure Stable (P : V → Prop) : Prop where
  zero : P 0
  add {x y} : P x → P y → P (x+y)
  scale (a : K) {x} : P x → P (L.scale a x)
  group (g : G) {x} : P x → P (L.run g x)

theorem spanPreserves {A : V → V} (ha : L.Span A) {P} (hp : L.Stable P)
    {x} (hx : P x) : P (A x) := by
  induction ha with
  | zero => exact hp.zero
  | id => exact hx
  | plus _ _ h j => exact hp.add h j
  | scalar a _ h => exact hp.scale a h
  | left g _ h => exact hp.group g h

theorem difference {A B : V → V} (h : L.Span A) (j : L.Span B) :
    L.Span (fun v => A v + L.scale (-1) (B v)) :=
  .plus h (.scalar _ j)

/- Relations avoid choosing a representative for each vector. -/
structure LinearGraph (P Q : V → Prop) (T : V → V → Prop) : Prop where
  sides {x y} : T x y → P x ∧ Q y
  defined (x) : P x → ∃ y, T x y
  vertical (y) : T 0 y → y = 0
  zero : T 0 0
  add {x y x' y'} : T x y → T x' y' → T (x+x') (y+y')
  scale (a : K) {x y} : T x y → T (L.scale a x) (L.scale a y)

def Intertwines (T : V → V → Prop) : Prop :=
  ∀ g x y, T x y → T (L.run g x) (L.run g y)

theorem singleValued {P Q T} (h : L.LinearGraph P Q T)
    {x y z} (a : T x y) (b : T x z) : y = z := by
  have t := h.add (h.scale (-1) a) b
  rw [L.minus, L.minus, negAdd] at t
  exact diffZero.mp (h.vertical _ t)

/- The split-field input is existence of an eigenvector for an endomorphism.
   The other two inputs are simplicity and inequivalence of the blocks. -/
structure Simples (I : Type) where
  sub : I → V → Prop
  stable (i) : L.Stable (sub i)
  simple (i) (P : V → Prop) : L.Stable P → (∀ v, P v → sub i v) →
    (∀ v, P v → v = 0) ∨ (∀ v, sub i v → P v)
  eigen (i) (T : V → V → Prop) : L.LinearGraph (sub i) (sub i) T →
    ∃ x a, x ≠ 0 ∧ T x (L.scale a x)
  rigid (i j) (T : V → V → Prop) : L.LinearGraph (sub i) (sub j) T →
    L.Intertwines T → (∀ x, T x 0 → x = 0) →
    (∀ y, sub j y → ∃ x, T x y) → i = j

variable {L} (S : L.Simples I)

theorem Simples.endomorphism {i} {T} (h : L.LinearGraph (S.sub i) (S.sub i) T)
    (commutes : L.Intertwines T) :
    ∃ a : K, ∀ x y, T x y → y = L.scale a x := by
  obtain ⟨v,a,nz,hv⟩ := S.eigen _ _ h
  let P (x : V) := T x (L.scale a x)
  have st : L.Stable P := by
    constructor
    · unfold P
      rw [L.zeroVector]
      exact h.zero
    · intro x y hx hy
      unfold P
      rw [L.distribute]
      exact h.add hx hy
    · intro b x hx
      unfold P
      rw [L.commute a]
      exact h.scale b hx
    · intro g x hx
      unfold P
      rw [← L.scalar]
      exact commutes _ _ _ hx
  cases S.simple i P st (fun _ hx => (h.sides hx).1) with
  | inl bot => exact False.elim (nz (bot v hv))
  | inr top =>
    exact ⟨a,fun x _ hx => L.singleValued h hx (top x (h.sides hx).1)⟩

theorem Simples.schur {i j} {T} (h : L.LinearGraph (S.sub i) (S.sub j) T)
    (commutes : L.Intertwines T) :
    ∃ a : K, ∀ x y, T x y → y = L.scale a x := by
  have z : (∀ x y, T x y → y = 0) → ∃ a : K, ∀ x y, T x y → y = L.scale a x := by
    intro hz
    exact ⟨0,fun x y hxy => (hz x y hxy).trans (L.zeroScalar x).symm⟩
  have ker : L.Stable (fun x => T x 0) := by
    constructor
    · exact h.zero
    · intro x y hx hy
      have e := h.add hx hy
      rw [zeroAdd] at e
      exact e
    · intro a x hx
      have e := h.scale a hx
      rw [L.zeroVector] at e
      exact e
    · intro g x hx
      have e := commutes g x 0 hx
      rw [L.zero] at e
      exact e
  have image : L.Stable (fun y => ∃ x, T x y) := by
    constructor
    · exact ⟨0,h.zero⟩
    · intro x y hx hy
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      exact ⟨_,h.add ha hb⟩
    · intro a y hy
      obtain ⟨x,hx⟩ := hy
      exact ⟨_,h.scale a hx⟩
    · intro g y hy
      obtain ⟨x,hx⟩ := hy
      exact ⟨_,commutes g _ _ hx⟩
  cases S.simple i _ ker (fun _ hx => (h.sides hx).1) with
  | inr all => exact z (fun x _ hx => L.singleValued h hx (all x (h.sides hx).1))
  | inl trivial =>
    cases S.simple j _ image (fun _ hy => Exists.elim hy (fun _ t => (h.sides t).2)) with
    | inl none => exact z (fun x y t => none y ⟨x,t⟩)
    | inr onto =>
      have e := S.rigid i j T h commutes trivial onto
      subst j
      exact S.endomorphism h commutes

end LinearAction
end Bridge

namespace Bridge.LinearAction
open Scalar Abel
variable {G K V I B : Type} [Scalar K] [Abel V]
  {L : LinearAction G K V} {S : L.Simples I}

/- One joint coordinate frame for the inequivalent simple blocks.
   Only the duality equations of the basis will be needed. -/
structure Frame (S : L.Simples I) (B : Type) where
  order : List B
  clean : order.Nodup
  all (b) : b ∈ order
  label : B → I
  cover (i) : ∃ b, label b = i
  vec : B → V
  mem (b) : S.sub (label b) (vec b)
  coord : B → V → K
  add (b x y) : coord b (x+y) = coord b x + coord b y
  linear (b a x) : coord b (L.scale a x) = a * coord b x
  self (b) : coord b (vec b) = 1
  other (b c) : b ≠ c → coord b (vec c) = 0
  nonzero : (1:K) ≠ 0

namespace Frame

variable (F : Frame S B)

theorem atZero (b) : F.coord b 0 = 0 := by
  have e := F.linear b 0 0
  rw [L.zeroScalar,zeroMul] at e
  exact e

def Dense (l : List B) : Prop :=
  ∀ t : B → V, (∀ b, S.sub (F.label b) (t b)) →
    ∃ A, L.Span A ∧ ∀ b, b ∈ l → A (F.vec b) = t b

def Reach (h : B) (l : List B) (y : V) : Prop :=
  ∃ A, L.Span A ∧ (∀ b, b ∈ l → A (F.vec b) = 0) ∧ A (F.vec h) = y

theorem reachStable (h : B) (l : List B) : L.Stable (F.Reach h l) := by
  constructor
  · exact ⟨_,.zero,fun _ _ => rfl,rfl⟩
  · intro x y hx hy
    obtain ⟨A,a,p,rfl⟩ := hx
    obtain ⟨C,c,q,rfl⟩ := hy
    refine ⟨_,.plus a c,?_,rfl⟩
    intro b hb
    rw [p b hb,q b hb,zeroAdd]
  · intro a x hx
    obtain ⟨A,e,p,rfl⟩ := hx
    refine ⟨_,.scalar a e,?_,rfl⟩
    intro b hb
    rw [p b hb,L.zeroVector]
  · intro g x hx
    obtain ⟨A,e,p,rfl⟩ := hx
    refine ⟨_,.left g e,?_,rfl⟩
    intro b hb
    rw [p b hb,L.zero]

def Relation (h : B) (l : List B) (b : B) (x y : V) : Prop :=
  ∃ A, L.Span A ∧ (∀ j, j ∈ l → j ≠ b → A (F.vec j) = 0) ∧
    A (F.vec b) = x ∧ A (F.vec h) = y

theorem equivariant (h : B) (l : List B) (b : B) :
    L.Intertwines (F.Relation h l b) := by
  intro g x y t
  obtain ⟨A,a,p,rfl,rfl⟩ := t
  refine ⟨_,.left g a,?_,rfl,rfl⟩
  intro j hj ne
  rw [p j hj ne,L.zero]

variable [DecidableEq B]

theorem selector {l : List B} (d : F.Dense l) {b : B} (hb : b ∈ l)
    (x : V) (hx : S.sub (F.label b) x) :
    ∃ A, L.Span A ∧ (∀ j, j ∈ l → j ≠ b → A (F.vec j) = 0) ∧ A (F.vec b) = x := by
  let t (j : B) := if j = b then x else 0
  have ht : ∀ j, S.sub (F.label j) (t j) := by
    intro j
    unfold t
    by_cases e : j = b
    · rw [ite_eq_left e,e]
      exact hx
    · rw [ite_eq_right e]
      exact (S.stable _).zero
  obtain ⟨A,a,h⟩ := d t ht
  exact ⟨A,a,fun j hj ne => (h j hj).trans (ite_eq_right ne),(h b hb).trans (ite_eq_left rfl)⟩

theorem asGraph {h b : B} {l : List B} (d : F.Dense l) (hb : b ∈ l)
    (bad : ∀ v, F.Reach h l v → v = 0) :
    L.LinearGraph (S.sub (F.label b)) (S.sub (F.label h)) (F.Relation h l b) := by
  constructor
  · intro x y r
    obtain ⟨A,a,_,rfl,rfl⟩ := r
    exact ⟨L.spanPreserves a (S.stable _) (F.mem _),L.spanPreserves a (S.stable _) (F.mem _)⟩
  · intro x hx
    obtain ⟨A,a,p,t⟩ := F.selector d hb x hx
    exact ⟨_,A,a,p,t,rfl⟩
  · intro y r
    obtain ⟨A,a,p,z,t⟩ := r
    refine bad y ⟨A,a,?_,t⟩
    intro j hj
    by_cases e : j = b
    · rw [e,z]
    · exact p j hj e
  · exact ⟨_,.zero,fun _ _ _ => rfl,rfl,rfl⟩
  · intro x y u v hx hu
    obtain ⟨A,a,p,rfl,rfl⟩ := hx
    obtain ⟨C,c,q,rfl,rfl⟩ := hu
    refine ⟨_,.plus a c,?_,rfl,rfl⟩
    intro j hj ne
    rw [p j hj ne,q j hj ne,zeroAdd]
  · intro a x y hx
    obtain ⟨A,f,p,rfl,rfl⟩ := hx
    refine ⟨_,.scalar a f,?_,rfl,rfl⟩
    intro j hj ne
    rw [p j hj ne,L.zeroVector]

end Frame
end Bridge.LinearAction

namespace Bridge.LinearAction
open Scalar Abel
variable {G K V I B : Type} [Scalar K] [Abel V]
  {L : LinearAction G K V} {S : L.Simples I}

namespace Frame
variable (F : Frame S B)
variable [DecidableEq B]

/- If all operators killing the tail also kill the head, each selector
   induces an intertwiner from its own block to the head block. -/
theorem dependentCoordinate {h : B} {l : List B} (d : F.Dense l)
    (fresh : ∀ b, b ∈ l → h ≠ b) (bad : ∀ v, F.Reach h l v → v = 0)
    (xs : List B) (clean : xs.Nodup) (sub : ∀ b, b ∈ xs → b ∈ l)
    (A : V → V) (a : L.Span A) (fixed : ∀ j, j ∈ xs → A (F.vec j) = F.vec j)
    (off : ∀ j, j ∈ l → j ∉ xs → A (F.vec j) = 0) : F.coord h (A (F.vec h)) = 0 := by
  induction xs generalizing A with
  | nil =>
    have e := bad _ ⟨A,a,fun j hj => off j hj (by intro r; cases r),rfl⟩
    rw [e,F.atZero]
  | cons b xs ih =>
    cases clean with
    | cons disj rest =>
      have hb := sub b (.head _)
      obtain ⟨C,c,q,t⟩ := F.selector d hb (F.vec b) (F.mem b)
      obtain ⟨u,hu⟩ := S.schur (F.asGraph d hb bad) (F.equivariant _ _ _)
      have eq := hu _ _ ⟨C,c,q,t,rfl⟩
      have z : F.coord h (C (F.vec h)) = 0 := by
        rw [eq,F.linear,F.other h b (fresh _ hb),mulZero]
      have r : F.coord h (A (F.vec h) + L.scale (-1) (C (F.vec h))) = 0 := by
        refine ih rest (fun j hj => sub j (.tail _ hj)) _ (L.difference a c) ?_ ?_
        · intro j hj
          rw [fixed j (.tail _ hj),q j (sub j (.tail _ hj)) (Ne.symm (disj j hj)),
            L.zeroVector,addZero]
        · intro j hj notIn
          by_cases e : j = b
          · rw [e,fixed b (.head _),t,L.minus,opposite]
          · have n : j ∉ b :: xs := by
              intro mem
              cases mem with
              | head => exact e rfl
              | tail _ p => exact notIn p
            rw [off j hj n,q j hj e,L.zeroVector,zeroAdd]
      rw [F.add,F.linear,z,mulZero,addZero] at r
      exact r

theorem reachAll {h : B} {l : List B} (d : F.Dense l)
    (fresh : ∀ b, b ∈ l → h ≠ b) (clean : l.Nodup) :
    ∀ y, S.sub (F.label h) y → F.Reach h l y := by
  have inside : ∀ y, F.Reach h l y → S.sub (F.label h) y := by
    intro y hy
    obtain ⟨A,a,_,rfl⟩ := hy
    exact L.spanPreserves a (S.stable _) (F.mem _)
  cases S.simple _ _ (F.reachStable h l) inside with
  | inr full => exact full
  | inl bad =>
    have z := F.dependentCoordinate d fresh bad l clean (fun _ x => x) _ .id
      (fun _ _ => rfl) (fun _ p n => False.elim (n p))
    exact False.elim (F.nonzero ((F.self h).symm.trans z))

theorem simultaneous_density (l : List B) (clean : l.Nodup) : F.Dense l := by
  induction l with
  | nil => exact fun _ _ => ⟨_,.zero,fun _ e => by cases e⟩
  | cons h l ih =>
    cases clean with
    | cons fresh rest =>
      intro t ht
      obtain ⟨A,a,p⟩ := ih rest t ht
      have r := (S.stable _).scale (-1) (L.spanPreserves a (S.stable _) (F.mem h))
      rw [L.minus] at r
      obtain ⟨C,c,q,v⟩ := F.reachAll (ih rest) fresh rest _ ((S.stable _).add r (ht h))
      refine ⟨_,.plus a c,?_⟩
      intro b hb
      cases hb with
      | head => rw [v,remove]
      | tail _ e => rw [p b e,q b e,addZero]

end Frame
end Bridge.LinearAction

namespace Bridge.LinearAction
open Scalar Abel
variable {G K V I B : Type} [Scalar K] [Abel V]
  {L : LinearAction G K V} {S : L.Simples I}

/- A space of scalar observations, e.g. continuous functions, functions
   constant on right cosets of a fixed normal subgroup, or just zero. -/
structure Signals (L : LinearAction G K V) where
  has : (G → K) → Prop
  congr {f h} : has f → (∀ g, f g = h g) → has h
  zero : has (fun _ => 0)
  add {f h} : has f → has h → has (fun g => f g + h g)
  scalar (a : K) {f} : has f → has (fun g => a * f g)
  shift (b : G) {f} : has f → has (fun g => f (L.mul g b))

def zeroSignals (L : LinearAction G K V) : L.Signals where
  has f := ∀ g, f g = 0
  congr p h g := (h g).symm.trans (p g)
  zero _ := rfl
  add p q g := by dsimp only; rw [p,q,zeroAdd]
  scalar a _ p g := by dsimp only; rw [p,mulZero]
  shift b _ p g := p (L.mul g b)

namespace Frame
variable (F : Frame S B)

def test (m : I → K) (A : V → V) (g : G) : K :=
  total F.order (fun b => m (F.label b) * F.coord b (L.run g (A (F.vec b))))

def trace (m : I → K) (g : G) : K := F.test m (fun v => v) g

theorem traceAdd (m n : I → K) (g : G) :
    F.trace (fun i => m i + n i) g = F.trace m g + F.trace n g := by
  unfold trace test
  rw [← total.add]
  exact total.congr _ (fun _ => expand _ _ _)

theorem traceNeg (m : I → K) (g : G) :
    F.trace (fun i => -m i) g = -(F.trace m g) := by
  apply cancel (s := F.trace m g)
  rw [← F.traceAdd,opposite]
  apply total.vanishes
  intro b _
  dsimp only
  rw [opposite,zeroMul]

theorem extend_observations (U : L.Signals) {m : I → K}
    (obs : U.has (F.trace m)) {A : V → V} (ha : L.Span A) : U.has (F.test m A) := by
  induction ha with
  | zero =>
    apply U.congr U.zero
    intro g
    symm
    apply total.vanishes
    intro b _
    rw [L.zero,F.atZero,mulZero]
  | id => exact obs
  | plus _ _ h j =>
    apply U.congr (U.add h j)
    intro g
    unfold test
    rw [← total.add]
    apply total.congr
    intro b
    rw [L.add,F.add,distrib]
  | scalar a _ h =>
    apply U.congr (U.scalar a h)
    intro g
    unfold test
    rw [← total.scale]
    apply total.congr
    intro b
    rw [L.scalar,F.linear,Bridge.commute]
  | left g _ h =>
    apply U.congr (U.shift g h)
    intro u
    apply total.congr
    intro b
    rw [L.action]

theorem isolate (l : List B) (nd : l.Nodup) {b : B} (hb : b ∈ l)
    (f : B → K) (off : ∀ j, j ∈ l → j ≠ b → f j = 0) : total l f = f b := by
  induction l with
  | nil => cases hb
  | cons j l ih =>
    cases nd with
    | cons fresh rest =>
      change f j + total l f = f b
      cases hb with
      | head =>
        rw [total.vanishes l (f := f) (fun k hk =>
          off k (.tail _ hk) (Ne.symm (fresh k hk))),addZero]
      | tail _ mem =>
        rw [off j (.head _) (fresh _ mem),zeroAdd]
        exact ih rest mem (fun k hk => off k (.tail _ hk))

variable [DecidableEq B]

theorem recover_entry (U : L.Signals) {m : I → K} (obs : U.has (F.trace m))
    (b : B) (v : V) (hv : S.sub (F.label b) v) :
    U.has (fun g => m (F.label b) * F.coord b (L.run g v)) := by
  obtain ⟨A,a,p,t⟩ := F.selector (F.simultaneous_density _ F.clean) (F.all b) v hv
  apply U.congr (F.extend_observations U obs a)
  intro g
  unfold test
  rw [isolate _ F.clean (F.all b)]
  · rw [t]
  · intro j hj ne
    rw [p j hj ne,L.zero,F.atZero,mulZero]

end Frame
end Bridge.LinearAction

namespace Bridge.LinearAction
open Scalar Abel
variable {G K V I B : Type} [Scalar K] [Abel V]
  {L : LinearAction G K V} {S : L.Simples I}

/- Characteristic zero is used exactly when passing from scalar traces
   to natural multiplicities, or dividing out an occupied multiplicity. -/
def weight (K : Type) [Scalar K] (m : I → Nat) (i : I) : K := Cusp.repeatSum (m i) 1

theorem weightAdd (a b : Nat) :
    Cusp.repeatSum (a+b) (1:K) = Cusp.repeatSum a 1 + Cusp.repeatSum b 1 := by
  induction b with
  | zero => exact (addZero _).symm
  | succ b ih =>
    change 1 + Cusp.repeatSum (a+b) (1:K) = Cusp.repeatSum a 1 + (1 + Cusp.repeatSum b 1)
    rw [ih,switch]

namespace Frame
variable (F : Frame S B) [DecidableEq B]

theorem scalar_trace_injective (m n : I → K) (h : ∀ g, F.trace m g = F.trace n g)
    (i : I) : m i = n i := by
  have hn : L.zeroSignals.has (F.trace (fun j => -m j + n j)) := by
    intro g
    rw [F.traceAdd,F.traceNeg,h,negAdd]
  obtain ⟨b,rfl⟩ := F.cover i
  have e := F.recover_entry L.zeroSignals hn b (F.vec b) (F.mem b) L.e
  change (-m (F.label b) + n (F.label b)) * F.coord b (L.run L.e (F.vec b)) = 0 at e
  rw [L.identity,F.self,mulOne] at e
  exact diffZero.mp e

def character (m : I → Nat) : G → K := F.trace (weight K m)

omit [DecidableEq B] in
theorem directSum (m n : I → Nat) (g : G) :
    F.character (fun i => m i + n i) g = F.character m g + F.character n g := by
  unfold character
  rw [← F.traceAdd]
  apply total.congr
  intro b
  exact congrArg (· * _) (weightAdd _ _)

variable [CharZero K]

theorem brauer_nesbitt (m n : I → Nat) :
    (∀ g, F.character m g = F.character n g) ↔ (∀ i, m i = n i) := by
  constructor
  · intro h i
    exact CharZero.faithful (K := K) (F.scalar_trace_injective _ _ h i)
  · intro h g
    apply total.congr
    intro b
    unfold weight
    rw [h]

theorem trace_summand_multiplicities (u w v : I → Nat)
    (h : ∀ g, F.character u g + F.character w g = F.character v g) (i : I) :
    u i + w i = v i :=
  (F.brauer_nesbitt (fun j => u j + w j) v).mp
    (fun g => (F.directSum u w g).trans (h g)) i

def InSignals (U : L.Signals) (m : I → Nat) : Prop :=
  ∀ b, m (F.label b) ≠ 0 → ∀ v, S.sub (F.label b) v →
    U.has (fun g => F.coord b (L.run g v))

theorem constituent_signals [FieldUnits K] (U : L.Signals) {m : I → Nat}
    (h : U.has (F.character m)) : F.InSignals U m := by
  intro b nz v hv
  have ne : weight K m (F.label b) ≠ 0 :=
    fun e => nz (CharZero.faithful (K := K) (b := 0) e)
  obtain ⟨a,ha⟩ := FieldUnits.invert _ ne
  apply U.congr (U.scalar a (F.recover_entry U h b v hv))
  intro g
  rw [← times,ha,unit]

theorem summand_signals [FieldUnits K] (U : L.Signals) (u w v : I → Nat)
    (h : ∀ g, F.character u g + F.character w g = F.character v g)
    (obs : U.has (F.character v)) : F.InSignals U u ∧ F.InSignals U w := by
  have p := F.constituent_signals U obs
  have sub (b : B) : v (F.label b) = 0 → u (F.label b) = 0 ∧ w (F.label b) = 0 := by
    intro z
    have e := (F.trace_summand_multiplicities u w v h (F.label b)).trans z
    cases t : w (F.label b) with
    | zero =>
      rw [t] at e
      exact ⟨e,rfl⟩
    | succ k =>
      rw [t] at e
      cases e
  exact ⟨fun b nz => p b (fun e => nz (sub b e).1),fun b nz => p b (fun e => nz (sub b e).2)⟩

end Frame
end Bridge.LinearAction

namespace Bridge
open Scalar Abel

/- Neighborhoods suffice. No choice of a sequence or of a limit. -/
structure Germs (X : Type) where
  near : X → (X → Prop) → Prop
  all (x) : near x (fun _ => True)
  up {x P Q} : near x P → (∀ y, P y → Q y) → near x Q
  inter {x P Q} : near x P → near x Q → near x (fun y => P y ∧ Q y)
  here {x P} : near x P → P x

variable {X Y Z K G V I B : Type}

def Germs.Cont (D : Germs X) (T : Germs Y) (f : X → Y) : Prop :=
  ∀ x P, T.near (f x) P → D.near x (fun y => P (f y))

def Germs.Dense (D : Germs X) (E : X → Prop) : Prop :=
  ∀ x P, D.near x P → ∃ y, E y ∧ P y

def Germs.Hausdorff (T : Germs Y) : Prop :=
  ∀ a b, a ≠ b → ∃ P Q, T.near a P ∧ T.near b Q ∧ ∀ z, P z → Q z → False

namespace Germs
variable {D : Germs X} {T : Germs Y} {U : Germs Z}

theorem Cont.congr {f h} (hf : D.Cont T f) (p : ∀ x, f x = h x) : D.Cont T h := by
  intro x P hP
  rw [← p] at hP
  exact D.up (hf x P hP) (fun y hy => (p y) ▸ hy)

theorem const (D : Germs X) (T : Germs Y) (a : Y) : D.Cont T (fun _ => a) :=
  fun x _ hp => D.up (D.all x) (fun _ _ => T.here hp)

theorem Cont.comp {f : X → Y} {h : Y → Z} (hh : T.Cont U h)
    (hf : D.Cont T f) : D.Cont U (fun x => h (f x)) :=
  fun x P hp => hf x _ (hh (f x) P hp)

theorem dense_collision {E : X → Prop} (d : D.Dense E) (sep : T.Hausdorff)
    {f h : X → Y} (cf : D.Cont T f) (matchOn : ∀ x, E x → f x = h x)
    {x : X} (different : f x ≠ h x) : ¬ D.Cont T h := by
  intro ch
  obtain ⟨P,Q,p,q,disjoint⟩ := sep _ _ different
  obtain ⟨y,ey,a,b⟩ := d x _ (D.inter (cf x P p) (ch x Q q))
  exact disjoint (h y) ((matchOn y ey) ▸ a) b

theorem dense_equality [DecidableEq Y] {E : X → Prop} (d : D.Dense E) (sep : T.Hausdorff)
    {f h : X → Y} (cf : D.Cont T f) (ch : D.Cont T h)
    (matchOn : ∀ x, E x → f x = h x) (x) : f x = h x := by
  by_cases e : f x = h x
  · exact e
  · exact False.elim (dense_collision d sep cf matchOn e ch)

end Germs

variable [Scalar K] [Abel V]

structure ScalarTopology (K : Type) [Scalar K] extends Germs K where
  hausdorff : toGerms.Hausdorff
  addition (a b P) : near (a+b) P →
    ∃ U V, near a U ∧ near b V ∧ ∀ x y, U x → V y → P (x+y)
  scale (a : K) : toGerms.Cont toGerms (fun x => a*x)

namespace ScalarTopology
variable (T : ScalarTopology K)

theorem sum {D : Germs X} {f h : X → K} (cf : D.Cont T.toGerms f)
    (ch : D.Cont T.toGerms h) : D.Cont T.toGerms (fun x => f x + h x) := by
  intro x P hp
  obtain ⟨U,W,u,w,m⟩ := T.addition _ _ P hp
  exact D.up (D.inter (cf x U u) (ch x W w)) (fun _ r => m _ _ r.1 r.2)

variable {L : LinearAction G K V}

def functions (D : Germs G) (shift : ∀ b, D.Cont D (fun g => L.mul g b)) : L.Signals where
  has f := D.Cont T.toGerms f
  congr h p := h.congr p
  zero := D.const _ _
  add a b := T.sum a b
  scalar a _ h := (T.scale a).comp h
  shift b _ h := h.comp (shift b)

end ScalarTopology

namespace LinearAction.Frame
variable {L : LinearAction G K V} {S : L.Simples I}
  (F : Frame S B) [DecidableEq B] [CharZero K]

theorem continuous_trace_uniqueness [DecidableEq K]
    (D : Germs G) (T : ScalarTopology K) {E} (d : D.Dense E) (m n : I → Nat)
    (a : D.Cont T.toGerms (F.character m)) (b : D.Cont T.toGerms (F.character n))
    (p : ∀ g, E g → F.character m g = F.character n g) :
    ∀ i, m i = n i :=
  (F.brauer_nesbitt m n).mp (Germs.dense_equality d T.hausdorff a b p)

theorem continuous_summands [FieldUnits K] (D : Germs G) (T : ScalarTopology K)
    (shift : ∀ b, D.Cont D (fun g => L.mul g b))
    (u w v : I → Nat) (h : ∀ g, F.character u g + F.character w g = F.character v g)
    (obs : D.Cont T.toGerms (F.character v)) :
    F.InSignals (T.functions (L := L) D shift) u ∧ F.InSignals (T.functions (L := L) D shift) w :=
  F.summand_signals _ u w v h obs

end LinearAction.Frame
end Bridge

namespace Bridge
open Scalar Abel

/- A polynomial reduced modulo t² is specified by its first two
   coefficients. We apply this to det(1 - tA). -/
structure LinearTerm (K : Type) where
  constant : K
  slope : K

namespace LinearTerm

variable {K B : Type} [Scalar K]

def zero : LinearTerm K := ⟨0,0⟩
def one : LinearTerm K := ⟨1,0⟩
def add (a b : LinearTerm K) : LinearTerm K :=
  ⟨a.constant + b.constant,a.slope + b.slope⟩
def mul (a b : LinearTerm K) : LinearTerm K :=
  ⟨a.constant * b.constant,a.slope * b.constant + a.constant * b.slope⟩
def unitTerm (a : K) : LinearTerm K := ⟨1,-a⟩

theorem unitProduct (a b : K) : mul (unitTerm a) (unitTerm b) = unitTerm (a+b) := by
  unfold mul unitTerm
  dsimp only
  rw [unit,mulOne,unit,negSum]

theorem unitUnique {a b : K} (e : unitTerm a = unitTerm b) : a = b := by
  have t := congrArg (fun z => -z.slope) e
  change - -a = - -b at t
  rw [negNeg,negNeg] at t
  exact t

theorem rightZero (a : LinearTerm K) : mul a zero = zero := by
  unfold mul zero
  dsimp only
  rw [mulZero,mulZero,zeroAdd]

def product (l : List B) (f : B → LinearTerm K) : LinearTerm K :=
  List.foldr (fun b r => mul (f b) r) one l

theorem diagonal (l : List B) (x : B → K) :
    product l (fun b => unitTerm (x b)) = unitTerm (total l x) := by
  induction l with
  | nil =>
    change LinearTerm.mk 1 0 = LinearTerm.mk (1:K) (-0)
    rw [negZero]
  | cons b l ih =>
    change mul (unitTerm (x b)) (product l _) = unitTerm (x b + total l x)
    rw [ih,unitProduct]

theorem factor {l : List B} (f : B → LinearTerm K) {i : B} (hi : i ∈ l)
    (z : (f i).constant = 0) : (product l f).constant = 0 := by
  induction hi with
  | head l =>
    change (f i).constant * (product l f).constant = 0
    rw [z,zeroMul]
  | @tail j l _ ih =>
    change (f j).constant * (product l f).constant = 0
    rw [ih,mulZero]

theorem both {a b : LinearTerm K} (x : a.constant = 0) (y : b.constant = 0) :
    mul a b = zero := by
  unfold mul zero
  rw [x,y,zeroMul,mulZero,zeroMul,zeroAdd]

theorem twoFactors {l : List B} (f : B → LinearTerm K) {i j : B}
    (hi : i ∈ l) (hj : j ∈ l) (ne : i ≠ j)
    (x : (f i).constant = 0) (y : (f j).constant = 0) : product l f = zero := by
  induction l with
  | nil => cases hi
  | cons b l ih =>
    change mul (f b) (product l f) = zero
    cases hi with
    | head =>
      cases hj with
      | head => exact False.elim (ne rfl)
      | tail _ hy => exact both x (factor f hy y)
    | tail _ hx =>
      cases hj with
      | head => exact both y (factor f hx x)
      | tail _ hy => rw [ih hx hy,rightZero]

end LinearTerm
end Bridge

namespace Bridge.LinearTerm
open Scalar Abel

variable {K B P G : Type} [Scalar K]

/- A nonidentity permutation moves at least two rows. Its sign can be
   arbitrary here since its entire contribution has order at least two. -/
structure Moved (B K : Type) where
  perm : B → B
  inj {i j} : perm i = perm j → i = j
  first : B
  moved : perm first ≠ first
  sign : K

def summand [DecidableEq B] (l : List B) (A : B → B → K) (p : Moved B K) : LinearTerm K :=
  mul ⟨p.sign,0⟩ (product l (fun i => ⟨if p.perm i = i then 1 else 0,-A i (p.perm i)⟩))

theorem offDiagonal [DecidableEq B] {l : List B} (all : ∀ b, b ∈ l)
    (A : B → B → K) (p : Moved B K) : summand l A p = zero := by
  have move : p.perm (p.perm p.first) ≠ p.perm p.first := fun h => p.moved (p.inj h)
  unfold summand
  rw [twoFactors _ (all _) (all _) p.moved (ite_eq_right move) (ite_eq_right p.moved),
    rightZero]

structure Matrix (K : Type) where
  rows : Type
  eq : DecidableEq rows
  order : List rows
  all (b) : b ∈ order
  rest : List (Moved rows K)
  entry : rows → rows → K

def trace (A : Matrix K) := total A.order (fun i => A.entry i i)

def reciprocal (A : Matrix K) : LinearTerm K :=
  A.rest.foldr (fun p t => add (@summand K A.rows _ A.eq A.order A.entry p) t)
    (product A.order (fun i => unitTerm (A.entry i i)))

theorem linear_coefficient (A : Matrix K) : reciprocal A = unitTerm (trace A) := by
  letI : DecidableEq A.rows := A.eq
  unfold reciprocal trace
  rw [diagonal]
  induction A.rest with
  | nil => rfl
  | cons p l ih =>
    rw [List.foldr_cons,ih,offDiagonal A.all A.entry p]
    unfold add zero
    dsimp only
    rw [zeroAdd,zeroAdd]

theorem blocks (l : List P) (A : P → Matrix K) :
    product l (fun i => reciprocal (A i)) = unitTerm (total l (fun i => trace (A i))) := by
  induction l with
  | nil => exact diagonal ([] : List P) (fun i => trace (A i))
  | cons p l ih =>
    change mul (reciprocal (A p)) (product l _) =
      unitTerm (trace (A p) + total l (fun i => trace (A i)))
    rw [ih,linear_coefficient,unitProduct]

theorem trace_of_charpoly_product (R : Matrix K) (l : List P) (A : P → Matrix K)
    (e : reciprocal R = product l (fun i => reciprocal (A i))) :
    trace R = total l (fun i => trace (A i)) :=
  unitUnique ((linear_coefficient R).symm.trans (e.trans (blocks l A)))

end Bridge.LinearTerm

namespace Bridge.LinearAction
open Scalar Abel
variable {G K V I B : Type} [Scalar K] [Abel V]
  {L : LinearAction G K V} {S : L.Simples I}

namespace Frame
variable (F : Frame S B)
variable {P : Type} [DecidableEq I]

def single (j i : I) := if i = j then 1 else (0 : Nat)

def counts (l : List P) (r : P → I) : I → Nat :=
  l.foldr (fun p c i => c i + single (r p) i) (fun _ => 0)

theorem present {l : List P} (r : P → I) {p : P} (h : p ∈ l) : counts l r (r p) ≠ 0 := by
  induction h with
  | head l =>
    change counts l r (r p) + single (r p) (r p) ≠ 0
    unfold single
    rw [ite_eq_left rfl]
    intro e
    cases e
  | @tail j l _ ih =>
    change counts l r (r p) + single (r j) (r p) ≠ 0
    cases single (r j) (r p) with
    | zero => exact ih
    | succ k => intro e; cases e

theorem countTrace (l : List P) (r : P → I) (A : P → LinearTerm.Matrix K) (g : G)
    (a : ∀ p, p ∈ l → LinearTerm.trace (A p) = F.character (single (r p)) g) :
    F.character (counts l r) g = total l (fun p => LinearTerm.trace (A p)) := by
  induction l with
  | nil =>
    apply total.vanishes
    intro b _
    exact zeroMul _
  | cons p l ih =>
    change F.character (fun i => counts l r i + single (r p) i) g =
      LinearTerm.trace (A p) + total l (fun j => LinearTerm.trace (A j))
    rw [F.directSum,comm,ih (fun j hj => a j (.tail _ hj)),a p (.head _)]

variable [DecidableEq B] [CharZero K]

/- Only the occurrences in l are constrained. A matrix can have a
   different index type for each occurrence. t is a trace profile
   of the ambient representation (a composition series suffices). -/
theorem exact_summands [FieldUnits K] (l : List P) (r : P → I) (t : I → Nat)
    (R : G → LinearTerm.Matrix K) (A : G → P → LinearTerm.Matrix K)
    (ambient : ∀ g, LinearTerm.trace (R g) = F.character t g)
    (simple : ∀ g p, p ∈ l → LinearTerm.trace (A g p) = F.character (single (r p)) g)
    (prod : ∀ g, LinearTerm.reciprocal (R g) =
      LinearTerm.product l (fun p => LinearTerm.reciprocal (A g p)))
    (D : Germs G) (T : ScalarTopology K) (shift : ∀ b, D.Cont D (fun g => L.mul g b))
    (obs : D.Cont T.toGerms (fun g => LinearTerm.trace (R g))) :
    (∀ i, counts l r i = t i) ∧
    ∀ p, p ∈ l → counts l r (r p) ≠ 0 ∧
      ∀ b, F.label b = r p → ∀ v, S.sub (F.label b) v →
        D.Cont T.toGerms (fun g => F.coord b (L.run g v)) := by
  have eq (g) : F.character (counts l r) g = LinearTerm.trace (R g) :=
    (F.countTrace l r (A g) g (simple g)).trans
      (LinearTerm.trace_of_charpoly_product (R g) l (A g) (prod g)).symm
  refine ⟨(F.brauer_nesbitt _ _).mp (fun g => (eq g).trans (ambient g)),?_⟩
  intro p hp
  refine ⟨present r hp,?_⟩
  intro b hb
  have c := F.constituent_signals (T.functions (L := L) D shift) (m := counts l r)
    (obs.congr fun g => (eq g).symm)
  exact c b (by rw [hb]; exact present r hp)

end Frame
end Bridge.LinearAction

namespace Bridge.LinearAction
open Scalar Abel
variable {G K V I B : Type} [Scalar K] [Abel V]
  {L : LinearAction G K V} {S : L.Simples I}

/- For example take g ~ h when h = i g for an element i of inertia. -/
structure RightStable (L : LinearAction G K V) where
  rel : G → G → Prop
  shift (b : G) {g h} : rel g h → rel (L.mul g b) (L.mul h b)

def RightStable.constant (R : L.RightStable) : L.Signals where
  has f := ∀ g h, R.rel g h → f g = f h
  congr a p g h e := (p g).symm.trans ((a g h e).trans (p h))
  zero _ _ _ := rfl
  add a b g h e := by dsimp only; rw [a g h e,b g h e]
  scalar x _ a g h e := congrArg (x * ·) (a g h e)
  shift b _ a g h e := a _ _ (R.shift b e)

namespace Frame
variable (F : Frame S B) [DecidableEq B] [CharZero K]

/- u is the profile after twisting. v is the profile of the integral
   representation. w records the factors of an arbitrary complement. -/
theorem continuous_complement_iff [FieldUnits K] (D : Germs G) (T : ScalarTopology K)
    (shift : ∀ b, D.Cont D (fun g => L.mul g b)) (u v : I → Nat)
    (obs : D.Cont T.toGerms (F.character v)) :
    (∃ w, ∀ g, F.character v g = F.character u g + F.character w g) ↔
    (∃ w, (∀ g, F.character v g = F.character u g + F.character w g) ∧
      F.InSignals (T.functions (L := L) D shift) w ∧
      ∀ R : L.RightStable, R.constant.has (F.character v) → F.InSignals R.constant w) := by
  constructor
  · intro h
    obtain ⟨w,e⟩ := h
    have eq g := (e g).symm
    exact ⟨w,e,(F.continuous_summands D T shift u w v eq obs).2,
      fun R hR => (F.summand_signals R.constant u w v eq hR).2⟩
  · intro h
    obtain ⟨w,e,_⟩ := h
    exact ⟨w,e⟩

/- Geometric input on the integral side is kept separate. Twisting
   transports simple labels and geometricity descends under untwisting. -/
theorem descent_under_untwisting (original u w v : I → Nat) (twist : I → I)
    (moves : ∀ i, original i ≠ 0 → u (twist i) ≠ 0)
    (eq : ∀ g, F.character v g = F.character u g + F.character w g)
    (good : I → Prop) (untwist : ∀ i, good (twist i) → good i)
    (arithmetic : ∀ j, v j ≠ 0 → good j) :
    ∀ i, original i ≠ 0 → good i := by
  intro i hi
  apply untwist
  apply arithmetic
  intro z
  have e := (F.trace_summand_multiplicities u w v (fun g => (eq g).symm) (twist i)).trans z
  cases h : w (twist i) with
  | zero =>
    rw [h] at e
    exact moves i hi e
  | succ k =>
    rw [h] at e
    cases e

end Frame
end Bridge.LinearAction

/- IV. Discontinuous characters, extensions and simultaneous twists. -/

namespace Bridge
open Scalar Abel

/- Pull complex conjugation back along the field identification.
   All natural numbers are fixed. No square root of -1 is fixed. -/
structure FieldChart (K C : Type) [Scalar K] [Scalar C] where
  toComplex : K → C
  back : C → K
  left (x) : back (toComplex x) = x
  right (x) : toComplex (back x) = x
  one : toComplex 1 = 1
  add (x y) : toComplex (x+y) = toComplex x + toComplex y
  mul (x y) : toComplex (x*y) = toComplex x * toComplex y

structure Conjugation (C : Type) [Scalar C] where
  bar : C → C
  twice (x) : bar (bar x) = x
  one : bar 1 = 1
  add (x y) : bar (x+y) = bar x + bar y
  mul (x y) : bar (x*y) = bar x * bar y
  real (x) : bar x = x → x*x ≠ -1

namespace FieldChart
variable {K C : Type} [Scalar K] [Scalar C] (f : FieldChart K C) (c : Conjugation C)

def twist (x : K) : K := f.back (c.bar (f.toComplex x))

theorem inj {x y} (e : f.toComplex x = f.toComplex y) : x = y :=
  (f.left x).symm.trans ((congrArg f.back e).trans (f.left y))

theorem zero : f.toComplex 0 = 0 := by
  apply cancel (s := f.toComplex 0)
  rw [← f.add,zeroAdd,addZero]

theorem minusOne : f.toComplex (-1) = -1 := by
  apply cancel (s := (1:C))
  rw [opposite,← f.one,← f.add,opposite,f.zero]

theorem involution (x) : f.twist c (f.twist c x) = x := by
  unfold twist
  rw [f.right,c.twice,f.left]

theorem additive (x y) : f.twist c (x+y) = f.twist c x + f.twist c y := by
  apply f.inj
  unfold twist
  rw [f.right,f.add,c.add,f.add,f.right,f.right]

theorem multiplicative (x y) : f.twist c (x*y) = f.twist c x * f.twist c y := by
  apply f.inj
  unfold twist
  rw [f.right,f.mul,c.mul,f.mul,f.right,f.right]

theorem fixedOne : f.twist c 1 = 1 := by
  unfold twist
  rw [f.one,c.one]
  exact (congrArg f.back f.one.symm).trans (f.left 1)

theorem fixedZero : f.twist c 0 = 0 := by
  apply cancel (s := f.twist c 0)
  rw [← f.additive,zeroAdd,addZero]

theorem naturals (n : Nat) : f.twist c (Cusp.repeatSum n 1) = Cusp.repeatSum n 1 := by
  induction n with
  | zero => exact f.fixedZero c
  | succ n ih =>
    change f.twist c (1+Cusp.repeatSum n 1) = 1+Cusp.repeatSum n 1
    rw [f.additive,f.fixedOne,ih]

theorem moved {t} (e : t*t = -1) : t ≠ f.twist c t := by
  intro p
  have h := congrArg f.toComplex p
  unfold twist at h
  rw [f.right] at h
  apply c.real (f.toComplex t) h.symm
  rw [← f.mul,e,f.minusOne]

end FieldChart
end Bridge

namespace Bridge
open Scalar Abel

variable {K C G : Type} [Scalar K] [Scalar C]

/- Finite residue classes describe the image of each neighborhood.
   The natural representative stays in the image (also for units). -/
structure AdicImage (D : Germs G) (a : G → K) where
  allowed : K → Prop
  residue : Nat → K → Nat
  lift (g U) : D.near g U → ∃ n, ∀ z, allowed z → residue n z = residue n (a g) →
    ∃ h, U h ∧ a h = z
  representative (n g) :
    allowed (Cusp.repeatSum (residue n (a g)) 1) ∧
    residue n (Cusp.repeatSum (residue n (a g)) 1) = residue n (a g)
  root : ∃ g, a g * a g = -1

def rationalPoints (a : G → K) (g : G) : Prop := ∃ n, a g = Cusp.repeatSum n 1

theorem AdicImage.approx {D : Germs G} {a : G → K} (q : AdicImage D a) (g U)
    (u : D.near g U) : ∃ n h, U h ∧ a h = Cusp.repeatSum (q.residue n (a g)) 1 := by
  obtain ⟨n,k⟩ := q.lift g U u
  exact ⟨n,k _ (q.representative n g).1 (q.representative n g).2⟩

theorem AdicImage.dense {D : Germs G} {a : G → K} (q : AdicImage D a) :
    D.Dense (rationalPoints a) := by
  intro g U u
  obtain ⟨_,x,hx,t⟩ := q.approx g U u
  exact ⟨x,⟨_,t⟩,hx⟩

structure Character (e : G) (m : G → G → G) (K : Type) [Scalar K] where
  val : G → K
  identity : val e = 1
  product (g h) : val (m g h) = val g * val h
  unit (g) : ∃ x, x * val g = 1

namespace Character
variable {e : G} {m : G → G → G} (a : Character e m K)
  (f : FieldChart K C) (c : Conjugation C)

def pull : Character e m K where
  val g := f.twist c (a.val g)
  identity := by rw [a.identity,f.fixedOne]
  product g h := by rw [a.product,f.multiplicative]
  unit g := by
    obtain ⟨x,hx⟩ := a.unit g
    exact ⟨f.twist c x,by rw [← f.multiplicative,hx,f.fixedOne]⟩

theorem discontinuous_automorphism_twist (D : Germs G) (T : ScalarTopology K)
    (q : AdicImage D a.val) (p : D.Cont T.toGerms a.val) :
    ∃ b : Character e m K, (∀ g, f.twist c (b.val g) = a.val g) ∧
      (∀ g, rationalPoints a.val g → a.val g = b.val g) ∧
      (∀ g U, D.near g U → ∃ n h, U h ∧ a.val h = Cusp.repeatSum (q.residue n (a.val g)) 1 ∧
        b.val h = a.val h) ∧
      (∃ g, a.val g ≠ b.val g) ∧ ¬ D.Cont T.toGerms b.val := by
  have onDense (g) (hg : rationalPoints a.val g) : a.val g = (a.pull f c).val g := by
    obtain ⟨n,w⟩ := hg
    change a.val g = f.twist c (a.val g)
    rw [w,f.naturals]
  obtain ⟨g,hg⟩ := q.root
  have diff : a.val g ≠ (a.pull f c).val g := f.moved c hg
  refine ⟨a.pull f c,fun x => f.involution c (a.val x),onDense,?_,⟨g,diff⟩,
    Germs.dense_collision q.dense T.hausdorff p onDense diff⟩
  intro x U u
  obtain ⟨n,h,v,e⟩ := q.approx x U u
  exact ⟨n,h,v,e,(onDense h ⟨_,e⟩).symm⟩

end Character
end Bridge

namespace Bridge
open Scalar Abel
variable {K C G : Type} [Scalar K] [Scalar C]

namespace Mat
def unipotent (x : K) : Mat K := ⟨1,x,0,1⟩
def trace (A : Mat K) := A.a + A.d
def characteristic (A : Mat K) (z : K) := (z + -A.a) * (z + -A.d) + -(A.b * A.c)

theorem upperProduct (x y : K) : prod (unipotent x) (unipotent y) = unipotent (x+y) := by
  unfold prod unipotent
  dsimp only
  rw [unit,mulZero,addZero,unit,mulOne,comm y,unit,zeroMul,zeroMul,zeroAdd,zeroAdd]

theorem upperSpectrum (x z : K) :
    characteristic (unipotent x) z = (z + -1)*(z + -1) := by
  unfold characteristic unipotent
  dsimp only
  rw [mulZero,negZero,addZero]

theorem upperSpecial (x : K) : (unipotent x).special := by
  unfold special unipotent
  dsimp only
  rw [unit,mulZero,addZero]

end Mat

structure MatrixRep (e : G) (m : G → G → G) (K : Type) [Scalar K] where
  val : G → Mat K
  identity : val e = Mat.unipotent 0
  product (g h) : val (m g h) = Mat.prod (val g) (val h)
  determinant (g) : (val g).special

structure Additive (e : G) (m : G → G → G) (K : Type) [Scalar K] where
  val : G → K
  identity : val e = 0
  product (g h) : val (m g h) = val g + val h

namespace Additive
variable {e : G} {m : G → G → G} (a : Additive e m K)
  (f : FieldChart K C) (c : Conjugation C)

def defect (g : G) : K := -a.val g + f.twist c (a.val g)

def shear : MatrixRep e m K where
  val g := Mat.unipotent (a.defect f c g)
  identity := by unfold defect; rw [a.identity,f.fixedZero,negAdd]
  product g h := by
    unfold defect
    rw [a.product,f.additive,negSum,shuffle,Mat.upperProduct]
  determinant _ := Mat.upperSpecial _

/- For m = 0 in the trace identity, take the three-dimensional
   trivial ambient module and a one-dimensional trivial summand. -/
theorem discontinuous_complement (D : Germs G) (T : ScalarTopology K)
    (q : AdicImage D a.val) :
    ∃ B : MatrixRep e m K,
      (∀ g, B.val g = Mat.unipotent (a.defect f c g)) ∧
      (∀ g, 1 + (1 + 1) = 1 + (B.val g).trace) ∧
      (∀ g z, (B.val g).characteristic z = (z + -1)*(z + -1)) ∧
      (∀ g U, D.near g U → ∃ n h, U h ∧ a.val h = Cusp.repeatSum (q.residue n (a.val g)) 1 ∧
        B.val h = Mat.unipotent 0) ∧
      ¬ D.Cont T.toGerms (fun g => (B.val g).b) := by
  have onDense (g) (hg : rationalPoints a.val g) : (0:K) = a.defect f c g := by
    obtain ⟨n,w⟩ := hg
    unfold defect
    rw [w,f.naturals,negAdd]
  obtain ⟨g,hg⟩ := q.root
  have diff : (0:K) ≠ a.defect f c g := fun t => f.moved c hg (diffZero.mp t.symm)
  refine ⟨a.shear f c,fun _ => rfl,fun _ => rfl,fun _ _ => Mat.upperSpectrum _ _,?_,
    Germs.dense_collision q.dense T.hausdorff (D.const _ 0) onDense diff⟩
  intro x U u
  obtain ⟨n,h,v,e⟩ := q.approx x U u
  exact ⟨n,h,v,e,congrArg Mat.unipotent (onDense h ⟨_,e⟩).symm⟩

end Additive
end Bridge

namespace Bridge.Cantor

abbrev Stream := Nat → Bool

def plus (x y : Stream) (k : Nat) : Bool := x k ^^ y k
def empty : Stream := fun _ => false
def same (n : Nat) (x y : Stream) := ∀ j, j < n → y j = x j
def tail (x : Stream) (b : Bool) := ∃ n, ∀ j, n ≤ j → x j = b

theorem upper (a b : Nat) : ∃ n, a ≤ n ∧ b ≤ n := by
  cases Nat.le_total a b with
  | inl h => exact ⟨b,h,Nat.le_refl _⟩
  | inr h => exact ⟨a,Nat.le_refl _,h⟩

def cylinders : Germs Stream where
  near x U := ∃ n, ∀ y, same n x y → U y
  all _ := ⟨0,fun _ _ => True.intro⟩
  up a h := by
    obtain ⟨n,t⟩ := a
    exact ⟨n,fun y hy => h y (t y hy)⟩
  inter a b := by
    obtain ⟨m,s⟩ := a
    obtain ⟨n,t⟩ := b
    obtain ⟨k,u,v⟩ := upper m n
    exact ⟨k,fun y hy =>
      ⟨s y (fun j hj => hy j (Nat.lt_of_lt_of_le hj u)),
       t y (fun j hj => hy j (Nat.lt_of_lt_of_le hj v))⟩⟩
  here a := by
    obtain ⟨_,h⟩ := a
    exact h _ (fun _ _ => rfl)

theorem direct_sum_dense : cylinders.Dense (fun x => tail x false) := by
  intro x U u
  obtain ⟨n,h⟩ := u
  let y (j : Nat) := if j < n then x j else false
  exact ⟨y,⟨n,fun _ p => ite_eq_right (Nat.not_lt.mpr p)⟩,
    h y (fun _ p => ite_eq_left p)⟩

theorem tail_add {x y : Stream} {a b : Bool} (h : tail x a) (k : tail y b) :
    tail (plus x y) (a ^^ b) := by
  obtain ⟨m,s⟩ := h
  obtain ⟨n,t⟩ := k
  obtain ⟨l,u,v⟩ := upper m n
  refine ⟨l,?_⟩
  intro j hj
  unfold plus
  rw [s _ (Nat.le_trans u hj),t _ (Nat.le_trans v hj)]

theorem tail_single {x : Stream} {a b : Bool} (h : tail x a) (k : tail x b) : a = b := by
  obtain ⟨m,s⟩ := h
  obtain ⟨n,t⟩ := k
  obtain ⟨l,u,v⟩ := upper m n
  exact (s l u).symm.trans (t l v)

/- Algebraic extension principle over the two-element field.
   The customary basis-extension argument is an explicit input. -/
def ExtendLinearForms : Prop :=
  ∀ R : Stream → Bool → Prop, R empty false →
    (∀ x a b, R x a → R x b → a = b) →
    (∀ x y a b, R x a → R y b → R (plus x y) (a ^^ b)) →
    ∃ p : Stream → Bool, (∀ x y, p (plus x y) = (p x ^^ p y)) ∧ ∀ x a, R x a → p x = a

end Bridge.Cantor

namespace Bridge
open Scalar Abel
variable {K : Type} [Scalar K]

def parity (b : Bool) : K := if b then -1 else 1

theorem parity_product (a b : Bool) : parity (a ^^ b) = (parity a : K) * parity b := by
  cases a with
  | false =>
    cases b with
    | false => exact (unit _).symm
    | true => exact (unit _).symm
  | true =>
    cases b with
    | false => exact (mulOne _).symm
    | true =>
      change (1:K) = -1 * -1
      rw [negMul,unit,negNeg]

theorem parity_square (b : Bool) : (parity b : K) * parity b = 1 := by
  rw [← parity_product]
  cases b <;> rfl

namespace Cantor

theorem discontinuous_sign (h : ExtendLinearForms) (T : ScalarTopology K)
    (distinct : (1:K) ≠ -1) :
    ∃ b : Character empty plus K, (∀ g, tail g false → b.val g = 1) ∧
      b.val (fun _ => true) = -1 ∧ ¬ cylinders.Cont T.toGerms b.val := by
  have z : tail empty false := ⟨0,fun _ _ => rfl⟩
  obtain ⟨p,hp,q⟩ := h tail z (fun _ _ _ a b => tail_single a b)
    (fun _ _ _ _ a b => tail_add a b)
  let b : Character empty plus K := {
    val := fun g => parity (p g)
    identity := by rw [q _ _ z]; rfl
    product := fun g u => by rw [hp,parity_product]
    unit := fun _ => ⟨_,parity_square _⟩ }
  have a : ∀ g, tail g false → b.val g = 1 := by
    intro g hg
    change parity (p g) = (1:K)
    rw [q g _ hg]
    rfl
  have e : b.val (fun _ => true) = -1 := by
    change parity (p (fun _ => true)) = -(1:K)
    rw [q _ true ⟨0,fun _ _ => rfl⟩]
    rfl
  exact ⟨b,a,e,Germs.dense_collision direct_sum_dense T.hausdorff (cylinders.const _ 1)
    (fun x hx => (a x hx).symm) (x := fun _ => true) (fun u => distinct (u.trans e))⟩

end Cantor
end Bridge

namespace Bridge.Cantor
open Abel Scalar

/- In a multiquadratic quotient, inertia at a new ramified prime can
   flip just one sign. Closed image and openness are stated explicitly. -/
structure QuadraticTower {G : Type} (D : Germs G) (e : G) (m : G → G → G)
    (observed : G → Prop) where
  read : G → Stream
  identity : read e = empty
  product (g h) : read (m g h) = plus (read g) (read h)
  pivot (j : Nat) : ∃ g, read g j = true ∧ ∀ i, i < j → read g i = false
  closedImage (x : Stream) : (∀ n, ∃ g, same n x (read g)) → ∃ g, read g = x
  openImage (g U) : D.near g U → cylinders.near (read g) (fun y => ∃ h, U h ∧ read h = y)
  splitting (g) : observed g → tail (read g) false

namespace QuadraticTower
variable {G K : Type} {D : Germs G} {e : G} {m : G → G → G} {observed : G → Prop}
  (Q : QuadraticTower D e m observed)

theorem onto (x : Stream) : ∃ g, Q.read g = x := by
  apply Q.closedImage
  intro n
  induction n with
  | zero => exact ⟨e,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ n ih =>
    obtain ⟨g,t⟩ := ih
    have extend (h : G) (a : same n x (Q.read h)) (b : Q.read h n = x n) :
        same n.succ x (Q.read h) := by
      intro i hi
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
      | inl p => rw [p,b]
      | inr p => exact a i p
    by_cases eq : Q.read g n = x n
    · exact ⟨g,extend g t eq⟩
    obtain ⟨u,v,w⟩ := Q.pivot n
    refine ⟨m g u,extend _ ?_ ?_⟩
    · intro i hi
      rw [Q.product]
      unfold plus
      rw [w i hi,t i hi]
      cases x i <;> rfl
    · rw [Q.product]
      unfold plus
      rw [v]
      cases z : Q.read g n <;> cases a : x n
      · exact False.elim (eq (z.trans a.symm))
      · rfl
      · rfl
      · exact False.elim (eq (z.trans a.symm))

theorem dense : D.Dense (fun g => tail (Q.read g) false) := by
  intro g U u
  obtain ⟨x,hx,t,a,b⟩ := direct_sum_dense _ _ (Q.openImage g U u)
  exact ⟨t,(show tail (Q.read t) false from b.symm ▸ hx),a⟩

variable [Scalar K]

def pull (b : Character empty plus K) : Character e m K where
  val g := b.val (Q.read g)
  identity := by rw [Q.identity,b.identity]
  product g h := by rw [Q.product,b.product]
  unit g := b.unit _

end QuadraticTower
end Bridge.Cantor

namespace Bridge
open Scalar Abel Cantor

variable {G K : Type} [Scalar K] {D : Germs G} {e : G} {m : G → G → G}
  {observed : G → Prop}

def Character.tensor (a b : Character e m K) : Character e m K where
  val x := a.val x * b.val x
  identity := by rw [a.identity,b.identity,Scalar.unit]
  product g h := by rw [a.product,b.product,pair]
  unit g := by
    obtain ⟨x,u⟩ := a.unit g
    obtain ⟨y,v⟩ := b.unit g
    exact ⟨x*y,by rw [pair,u,v,Scalar.unit]⟩

/- Locally invisible twists agree even on every specified decomposition
   subgroup. The global character identity changes at a different element. -/
theorem locally_invisible_twist (Q : QuadraticTower D e m observed)
    (ext : ExtendLinearForms) (T : ScalarTopology K) (sep : (1:K) ≠ -1)
    (a : Character e m K) (cont : D.Cont T.toGerms a.val) :
    ∃ b : Character e m K, (∀ g, observed g → b.val g = 1) ∧
      (∀ g, tail (Q.read g) false → (a.tensor b).val g = a.val g) ∧
      (∃ h, b.val h = -1 ∧ a.val h ≠ (a.tensor b).val h) ∧
      ¬ D.Cont T.toGerms (a.tensor b).val := by
  obtain ⟨p,hp,f,_⟩ := discontinuous_sign ext T sep
  let b := Q.pull p
  have onDense (g) (hg : tail (Q.read g) false) : a.val g = (a.tensor b).val g := by
    change a.val g = a.val g * p.val (Q.read g)
    rw [hp _ hg,mulOne]
  obtain ⟨h,hh⟩ := Q.onto (fun _ => true)
  have minus : b.val h = -1 := (congrArg p.val hh).trans f
  have ne : a.val h ≠ (a.tensor b).val h := by
    intro eq
    obtain ⟨x,z⟩ := a.unit h
    have t := congrArg (x * ·) eq
    change x * a.val h = x * (a.val h * b.val h) at t
    rw [← times,z,unit,minus] at t
    exact sep t
  exact ⟨b,fun g t => hp _ (Q.splitting g t),fun g t => (onDense g t).symm,⟨h,minus,ne⟩,
    Germs.dense_collision Q.dense T.hausdorff cont onDense ne⟩

end Bridge

namespace Bridge
open Scalar Abel

/- A determinant of arbitrary rank, evaluated on the pencil I - t A.
   Only entrywise congruence is needed for simultaneous scalar twisting. -/
structure Pencil (G K : Type) [Scalar K] where
  row : Type
  eye : row → row → K
  det : (row → row → K) → K
  congr {M N} : (∀ i j, M i j = N i j) → det M = det N
  entry : G → row → row → K

namespace Pencil
variable {G K I : Type} [Scalar K] {e : G} {m : G → G → G}

def eval (A : Pencil G K) (g : G) (t : K) :=
  A.det (fun i j => A.eye i j + -(t * A.entry g i j))

def twist (A : Pencil G K) (b : Character e m K) : Pencil G K :=
  {A with entry := fun g i j => b.val g * A.entry g i j}

theorem scale (A : Pencil G K) (b : Character e m K) (g : G) (t : K) :
    (A.twist b).eval g t = A.eval g (t * b.val g) := by
  apply A.congr
  intro i j
  change A.eye i j + -(t * (b.val g * A.entry g i j)) = A.eye i j + -(t*b.val g * A.entry g i j)
  rw [times]

def blockProduct (l : List I) (B : I → Pencil G K) (g : G) (t : K) :=
  l.foldr (fun i u => (B i).eval g t * u) 1

theorem scaleBlocks (l : List I) (B : I → Pencil G K) (b : Character e m K) (g : G) (t : K) :
    blockProduct l (fun i => (B i).twist b) g t = blockProduct l B g (t*b.val g) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change ((B i).twist b).eval g t * blockProduct l _ g t =
      (B i).eval g (t*b.val g) * blockProduct l B g (t*b.val g)
    rw [scale,ih]

def ExactProduct (A : Pencil G K) (l : List I) (B : I → Pencil G K) :=
  ∀ g t, A.eval g t = blockProduct l B g t

theorem simultaneous_twist_iff (A : Pencil G K) (l : List I)
    (B : I → Pencil G K) (b : Character e m K) :
    A.ExactProduct l B ↔ (A.twist b).ExactProduct l (fun i => (B i).twist b) := by
  constructor
  · intro h g t
    rw [scale,scaleBlocks,h]
  · intro h g t
    obtain ⟨x,hx⟩ := b.unit g
    have u := h g (t*x)
    rw [scale,scaleBlocks,times,hx,mulOne] at u
    exact u

theorem local_entries (A : Pencil G K) (b : Character e m K) (g : G) (h : b.val g = 1)
    (i j : A.row) : (A.twist b).entry g i j = A.entry g i j := by
  change b.val g * A.entry g i j = A.entry g i j
  rw [h,unit]

end Pencil
end Bridge

namespace Bridge.Pencil
open Scalar Abel Cantor
variable {G K I : Type} [Scalar K] {D : Germs G} {e : G} {m : G → G → G}
  {observed : G → Prop}

def ContinuousEntries (A : Pencil G K) (D : Germs G) (T : ScalarTopology K) :=
  ∀ i j, D.Cont T.toGerms (fun g => A.entry g i j)

def PositiveRank (A : Pencil G K) := ∀ g, ∃ i j, A.entry g i j ≠ 0

def SameLocal (A : Pencil G K) (b : Character e m K) (seen : G → Prop) :=
  ∀ g, seen g → ∀ i j : A.row, (A.twist b).entry g i j = A.entry g i j

theorem discontinuous_simultaneous_twist [Domain K] (Q : QuadraticTower D e m observed)
    (ext : ExtendLinearForms) (T : ScalarTopology K) (sep : (1:K) ≠ -1)
    (A : Pencil G K) (l : List I) (B : I → Pencil G K)
    (prod : A.ExactProduct l B) (pos : A.PositiveRank) (cont : A.ContinuousEntries D T) :
    ∃ b : Character e m K,
      (∀ g, tail (Q.read g) false → b.val g = 1) ∧
      A.SameLocal b observed ∧ (∀ i, (B i).SameLocal b observed) ∧
      (A.twist b).ExactProduct l (fun i => (B i).twist b) ∧
      ¬ (A.twist b).ContinuousEntries D T ∧
      ∀ i, (B i).PositiveRank → (B i).ContinuousEntries D T →
        ¬ ((B i).twist b).ContinuousEntries D T := by
  let a : Character e m K :=
    ⟨fun _ => 1,rfl,fun _ _ => (unit _).symm,fun _ => ⟨1,unit _⟩⟩
  obtain ⟨b,hb,u,⟨h,hh,_⟩,_⟩ := locally_invisible_twist Q ext T sep a (D.const _ 1)
  have hidden (g) (hg : tail (Q.read g) false) : b.val g = 1 :=
    (unit _).symm.trans (u g hg)
  have fail (M : Pencil G K) (p : M.PositiveRank) (c : M.ContinuousEntries D T) :
      ¬ (M.twist b).ContinuousEntries D T := by
    obtain ⟨i,j,nz⟩ := p h
    have ne : M.entry h i j ≠ (M.twist b).entry h i j := by
      intro eq
      change M.entry h i j = b.val h * M.entry h i j at eq
      rw [hh] at eq
      exact nz (Domain.separate sep ((unit _).trans eq))
    intro t
    exact Germs.dense_collision Q.dense T.hausdorff (c i j)
      (h := fun g => (M.twist b).entry g i j)
      (fun g hg => (local_entries M b g (hidden g hg) i j).symm) (x := h) ne (t i j)
  exact ⟨b,hidden,fun g t => local_entries A b g (hb g t),
    fun i g t => local_entries (B i) b g (hb g t),(simultaneous_twist_iff A l B b).mp prod,
    fail A pos cont,fun i => fail (B i)⟩

end Bridge.Pencil

/- V. A four-lane certificate for a conjugated cell and its character action. -/

namespace Bridge.Packet

/- Lower digits determine disjoint intervals for the remaining digits. -/
theorem ordered {r a b x y : Nat} (ha : a < r) (lt : x < y) :
    a + r*x < b + r*y := by
  have t : a + r*x < r*x.succ := by
    rw [Nat.mul_succ,Nat.add_comm a]
    exact Nat.add_lt_add_left ha _
  exact Nat.lt_of_lt_of_le t (Nat.le_trans (Nat.mul_le_mul_left r lt) (Nat.le_add_left _ _))

theorem unique_digits {r a b x y : Nat} (ha : a < r) (hb : b < r)
    (e : a + r*x = b + r*y) : a = b ∧ x = y := by
  have f : x = y := by
    apply Nat.le_antisymm
    · exact Nat.not_lt.mp (fun h => Nat.ne_of_lt (ordered hb h) e.symm)
    · exact Nat.not_lt.mp (fun h => Nat.ne_of_lt (ordered ha h) e)
  subst y
  refine ⟨?_,rfl⟩
  apply Nat.le_antisymm
  · exact Nat.not_lt.mp (fun h => Nat.ne_of_lt (Nat.add_lt_add_right h _) e.symm)
  · exact Nat.not_lt.mp (fun h => Nat.ne_of_lt (Nat.add_lt_add_right h _) e)

def fl (s : Bool) : Nat := if s then 32768 else 0

def code (s : Bool) (n a b q d : Nat) :=
  a + 256*n + 65536*(n*b + 65536*(n*q + 65536*(d + fl s)))

def inRange (n a b q d : Nat) : Prop := n < 256 ∧ a < n ∧ b < n ∧ q < n ∧ d < n

theorem cellBounds {n a : Nat} (hn : n < 256) (ha : a < n) :
    a < 256 ∧ a + 256*n < 65536 ∧ n*a < 65536 := by
  have m : n ≤ 255 := Nat.le_of_lt_succ hn
  have x : a ≤ 254 := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le ha m)
  exact ⟨Nat.lt_trans ha hn,
    Nat.lt_of_le_of_lt (Nat.add_le_add x (Nat.mul_le_mul_left 256 m)) (by decide),
    Nat.lt_of_le_of_lt (Nat.mul_le_mul m x) (by decide)⟩

theorem times_inj {a b n : Nat} (hn : 0 < n) (eq : n*a = n*b) : a = b := by
  apply Nat.le_antisymm
  · exact Nat.not_lt.mp (fun h => Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left h hn) eq.symm)
  · exact Nat.not_lt.mp (fun h => Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left h hn) eq)

theorem flag_inj {s t : Bool} (eq : fl s = fl t) : s = t := by
  cases s <;> cases t
  · rfl
  · cases eq
  · cases eq
  · rfl

theorem packet_injective {n a b q d m x y z w : Nat} {s t : Bool}
    (l : inRange n a b q d) (r : inRange m x y z w) (h : code s n a b q d = code t m x y z w) :
    s = t ∧ n = m ∧ a = x ∧ b = y ∧ q = z ∧ d = w := by
  obtain ⟨hn,ha,hb,hq,hd⟩ := l
  obtain ⟨hm,hx,hy,hz,hw⟩ := r
  have la := cellBounds hn ha
  have rx := cellBounds hm hx
  obtain ⟨p,h1⟩ := unique_digits la.2.1 rx.2.1 h
  obtain ⟨u,rfl⟩ := unique_digits la.1 rx.1 p
  obtain ⟨v,h2⟩ := unique_digits (cellBounds hn hb).2.2 (cellBounds hm hy).2.2 h1
  obtain ⟨w1,h3⟩ := unique_digits (cellBounds hn hq).2.2 (cellBounds hm hz).2.2 h2
  have pe : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  have bd : d < 32768 := Nat.lt_trans (Nat.lt_trans hd hn) (by decide)
  have bw : w < 32768 := Nat.lt_trans (Nat.lt_trans hw hm) (by decide)
  have ft : s = t := by
    apply flag_inj
    cases s <;> cases t
    · rfl
    · have e : d + 0 = w + 32768 := h3
      exact False.elim (Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq e.symm)) bd)
    · have e : d + 32768 = w + 0 := h3
      exact False.elim (Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq e)) bw)
    · rfl
  subst t
  have last : d = w := by
    apply Nat.le_antisymm
    · exact Nat.not_lt.mp (fun e => Nat.ne_of_lt (Nat.add_lt_add_right e _) h3.symm)
    · exact Nat.not_lt.mp (fun e => Nat.ne_of_lt (Nat.add_lt_add_right e _) h3)
  exact ⟨rfl,rfl,u,times_inj pe v,times_inj pe w1,last⟩

end Bridge.Packet

namespace Bridge.Packet
variable {n a b q d : Nat}

theorem bit_small (s : Bool) : fl s ≤ 32768 := by
  cases s
  · exact Nat.zero_le _
  · exact Nat.le_refl _

theorem clear_high (h : inRange n a b q d) : code false n a b q d < 9223372036854775808 := by
  obtain ⟨hn,ha,hb,hq,hd⟩ := h
  have p := Nat.le_of_lt_succ (cellBounds hn ha).2.1
  have r := Nat.le_of_lt_succ (cellBounds hn hb).2.2
  have t := Nat.le_of_lt_succ (cellBounds hn hq).2.2
  have w : d ≤ 255 := Nat.le_of_lt_succ (Nat.lt_trans hd hn)
  have u := Nat.add_le_add t (Nat.mul_le_mul_left 65536 w)
  have v := Nat.add_le_add r (Nat.mul_le_mul_left 65536 u)
  exact Nat.lt_of_le_of_lt (Nat.add_le_add p (Nat.mul_le_mul_left 65536 v)) (by decide)

theorem set_high (n a b q d : Nat) : 9223372036854775808 ≤ code true n a b q d := by
  have u := Nat.le_trans (Nat.mul_le_mul_left 65536 (Nat.le_add_left 32768 d))
    (Nat.le_add_left _ (n*q))
  have v := Nat.le_trans (Nat.mul_le_mul_left 65536 u) (Nat.le_add_left _ (n*b))
  exact Nat.le_trans (Nat.mul_le_mul_left 65536 v) (Nat.le_add_left _ (a + 256*n))

theorem reject_separate (s t : Bool) (h : inRange n a b q d) :
    code s n a b q d ≠ code t 0 0 0 0 0 := by
  intro eq
  have u := cellBounds h.1 h.2.1
  have z : 0 + 256*0 < 65536 := by decide
  have e := (unique_digits u.2.1 z eq).1
  have f := (unique_digits u.1 (Nat.zero_lt_succ 255) e).2
  exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le a) h.2.1) f.symm

theorem noWrap {x : Nat} (h : x < 18446744073709551616) : x % 18446744073709551616 = x := by
  cases x with
  | zero => rfl
  | succ x => exact ite_eq_right (Nat.not_le.mpr h)

structure Exact (x : UInt64) (value bound : Nat) : Prop where
  read : x.toNat = value
  cap : value ≤ bound

namespace Exact
variable {x y : UInt64} {u v l k : Nat}

theorem add (h : Exact x u l) (j : Exact y v k) (p : l+k < 18446744073709551616) :
    Exact (x+y) (u+v) (l+k) := by
  have t := Nat.add_le_add h.cap j.cap
  refine ⟨?_,t⟩
  change (x.toNat + y.toNat) % 18446744073709551616 = u+v
  rw [h.read,j.read,noWrap (Nat.lt_of_le_of_lt t p)]

theorem mul (h : Exact x u l) (j : Exact y v k) (p : l*k < 18446744073709551616) :
    Exact (x*y) (u*v) (l*k) := by
  have t := Nat.mul_le_mul h.cap j.cap
  refine ⟨?_,t⟩
  change (x.toNat * y.toNat) % 18446744073709551616 = u*v
  rw [h.read,j.read,noWrap (Nat.lt_of_le_of_lt t p)]

end Exact
end Bridge.Packet

namespace Bridge.Packet

/- The low lane stores the level and the first diagonal digit. The two
   middle lanes are the off-diagonal entries after integer conjugation.
   The high lane holds d and the accumulated sign bit. -/
@[inline] def pack {A : Type} [Add A] [Mul A] (byte base s n a b q d : A) :=
  a + byte*n + base*(n*b + base*(n*q + base*(d + s)))

theorem pack_refines_code (n a b q d : UInt64) (s : Bool)
    (h : inRange n.toNat a.toNat b.toNat q.toNat d.toNat) :
    (pack 256 65536 (if s then 32768 else 0) n a b q d).toNat =
      code s n.toNat a.toNat b.toNat q.toNat d.toNat := by
  obtain ⟨hn,ha,hb,hq,hd⟩ := h
  have B : Exact 65536 65536 65536 := ⟨rfl,Nat.le_refl _⟩
  have A : Exact 256 256 256 := ⟨rfl,Nat.le_refl _⟩
  have C : Exact (if s then 32768 else 0) (fl s) 32768 := by
    refine ⟨?_,bit_small _⟩
    cases s <;> rfl
  have N : Exact n n.toNat 255 := ⟨rfl,Nat.le_of_lt_succ hn⟩
  have digit (x : UInt64) (hx : x.toNat < n.toNat) : Exact x x.toNat 254 :=
    ⟨rfl,Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hx N.cap)⟩
  have l := (digit a ha).add (A.mul N (by decide)) (by decide)
  have r := (digit d hd).add C (by decide)
  have t := (N.mul (digit q hq) (by decide)).add (B.mul r (by decide)) (by decide)
  have u := (N.mul (digit b hb) (by decide)).add (B.mul t (by decide)) (by decide)
  exact (l.add (B.mul u (by decide)) (by decide)).read

@[inline] def check {A : Type} [LT A] [DecidableLT A] (limit n a b q d : A) : Bool :=
  decide (n < limit) && decide (a < n) && decide (b < n) && decide (q < n) && decide (d < n)

@[inline] def twist {A : Type} [LT A] [DecidableLT A] (two four five n d : A) : Bool :=
  !(decide (n < five)) && !(decide (five < n)) && !(decide (d < two)) && decide (d < four)

theorem split_test {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true => exact ⟨rfl,h⟩

theorem check_iff (n a b q d : Nat) :
    check 256 n a b q d = true ↔ inRange n a b q d := by
  unfold check inRange
  constructor
  · intro h
    obtain ⟨h,hd⟩ := split_test h
    obtain ⟨h,hq⟩ := split_test h
    obtain ⟨h,hb⟩ := split_test h
    obtain ⟨hn,ha⟩ := split_test h
    exact ⟨of_decide_eq_true hn,of_decide_eq_true ha,of_decide_eq_true hb,
      of_decide_eq_true hq,of_decide_eq_true hd⟩
  · intro h
    obtain ⟨hn,ha,hb,hq,hd⟩ := h
    rw [decide_eq_true hn,decide_eq_true ha,decide_eq_true hb,decide_eq_true hq,
      decide_eq_true hd]
    rfl

end Bridge.Packet

namespace Bridge.Packet

/- Rejected coordinates encode level zero and preserve the sign.
   At level five the nontrivial even quadratic character is used.
   At the other levels the sign action is trivial. -/
@[inline] def transition {A : Type} [Add A] [Mul A] [LT A] [DecidableLT A]
    (zero two four five byte half base boundary state n a b q d : A) :=
  let prior := !(decide (state < boundary))
  if check byte n a b q d then
    let s := prior ^^ twist two four five n d
    pack byte base (if s then half else zero) n a b q d
  else if prior then boundary else zero

def step (state n a b q d : UInt64) : UInt64 :=
  transition 0 2 4 5 256 32768 65536 9223372036854775808 state n a b q d

theorem scalar_step (state n a b q d : UInt64) :
    step state n a b q d =
      transition 0 2 4 5 256 32768 65536 9223372036854775808 state n a b q d := rfl

def sign (x : Nat) := !(decide (x < 9223372036854775808))

def letter (n a b q d : Nat) :=
  if check 256 n a b q d then twist 2 4 5 n d else false

def next (s : Bool) (n a b q d : Nat) :=
  if check 256 n a b q d then code (s ^^ twist 2 4 5 n d) n a b q d
  else code s 0 0 0 0 0

theorem bit_read (s : Bool) {n a b q d} (h : inRange n a b q d) :
    sign (code s n a b q d) = s := by
  unfold sign
  cases s with
  | false => rw [decide_eq_true (clear_high h)]; rfl
  | true => rw [decide_eq_false (Nat.not_lt.mpr (set_high _ _ _ _ _))]; rfl

theorem sentinel (s : Bool) : sign (code s 0 0 0 0 0) = s := by
  cases s with
  | false =>
    have e : code false 0 0 0 0 0 = 0 := rfl
    rw [e]
    rfl
  | true =>
    unfold sign
    rw [decide_eq_false (Nat.not_lt.mpr (set_high _ _ _ _ _))]
    rfl

theorem decode_next (s : Bool) (n a b q d : Nat) :
    sign (next s n a b q d) = (s ^^ letter n a b q d) := by
  unfold next letter
  by_cases h : check 256 n a b q d = true
  · rw [ite_eq_left h,ite_eq_left h]
    exact bit_read _ ((check_iff _ _ _ _ _).mp h)
  · rw [ite_eq_right h,ite_eq_right h,sentinel]
    cases s <;> rfl

theorem all_word_inputs (state n a b q d : UInt64) :
    (step state n a b q d).toNat = next (sign state.toNat) n.toNat a.toNat b.toNat q.toNat d.toNat := by
  rw [scalar_step]
  change (if check 256 n.toNat a.toNat b.toNat q.toNat d.toNat then
      pack 256 65536 (if sign state.toNat ^^ twist 2 4 5 n.toNat d.toNat then 32768 else 0)
        n a b q d
    else if sign state.toNat then 9223372036854775808 else 0).toNat = _
  unfold next
  by_cases h : check 256 n.toNat a.toNat b.toNat q.toNat d.toNat = true
  · rw [ite_eq_left h,ite_eq_left h]
    exact pack_refines_code _ _ _ _ _ _ ((check_iff _ _ _ _ _).mp h)
  · rw [ite_eq_right h,ite_eq_right h]
    cases sign state.toNat <;> rfl

end Bridge.Packet

namespace Bridge
namespace Residue

def quadratic : Residue → Bool
  | two => true
  | three => true
  | zero => false
  | one => false
  | four => false

theorem quadratic_product (u v : Residue) (a : u ≠ 0) (b : v ≠ 0) :
    quadratic (u*v) = (quadratic u ^^ quadratic v) := by
  cases u with
  | zero => exact False.elim (a rfl)
  | one | two | three | four =>
    cases v with
    | zero => exact False.elim (b rfl)
    | one | two | three | four => rfl

theorem even_sign (u : Residue) : quadratic (-u) = quadratic u := by
  cases u <;> rfl

def digit : Nat → Residue
  | 2 => two
  | 3 => three
  | 4 => four
  | _ => one

theorem digit_nonzero (d : Nat) : digit d ≠ 0 := by
  unfold digit
  split <;> intro e <;> cases e

theorem digit_sign (d : Nat) :
    (!(decide (d < 2)) && decide (d < 4)) = quadratic (digit d) := by
  cases d with
  | zero => rfl
  | succ d =>
    cases d with
    | zero => rfl
    | succ d =>
      cases d with
      | zero => rfl
      | succ d =>
        cases d with
        | zero => rfl
        | succ d =>
          have h : ¬ d+4 < 4 := Nat.not_lt.mpr (Nat.le_add_left 4 d)
          change (!(decide (d+4 < 2)) && decide (d+4 < 4)) = quadratic (digit (d+4))
          rw [decide_eq_false h]
          cases d <;> cases decide (_ < 2) <;> rfl

end Residue

namespace Packet
open Residue

/- A level-five bottom digit of zero is a nonunit and defaults to one.
   A valid group matrix never needs this default. -/
def unitDigit (n a b q d : Nat) : Residue :=
  if check 256 n a b q d then
    if !(decide (n < 5)) && !(decide (5 < n)) then digit d else one
  else one

theorem unit_nonzero (n a b q d : Nat) : unitDigit n a b q d ≠ 0 := by
  unfold unitDigit
  cases check 256 n a b q d with
  | false => exact distinct
  | true =>
    cases (!(decide (n < 5)) && !(decide (5 < n))) with
    | false => exact distinct
    | true => exact digit_nonzero _

theorem letter_quadratic (n a b q d : Nat) : letter n a b q d = quadratic (unitDigit n a b q d) := by
  unfold letter unitDigit twist
  cases check 256 n a b q d with
  | false => rfl
  | true =>
    cases (!(decide (n < 5)) && !(decide (5 < n))) with
    | false => rfl
    | true => exact digit_sign d

end Packet
end Bridge

namespace Bridge.Packet
open Scalar Abel Mat Residue
variable {R U X Z K : Type} [Scalar R] [Scalar K] {N : R}
  {r : Reduction N Residue} {d : Duality U X K} {p : Plane N Z}
  {c : Coordinates r d} {x : X} {F : Z → K}

theorem path {V : Type} (s : V) (b : Nat → V → V) :
    ∃ f : Nat → V, f 0 = s ∧ ∀ t, f t.succ = b t (f t) :=
  ⟨Nat.rec (motive := fun _ => V) s b,rfl,fun _ => rfl⟩

theorem unit_product {u v : Residue} (a : u ≠ 0) (b : v ≠ 0) : u*v ≠ 0 := by
  intro z
  have t := congrArg (· * v.reciprocal) z
  change u*v*v.reciprocal = 0 * v.reciprocal at t
  rw [times,field v b,mulOne,zeroMul] at t
  exact a t

theorem prefix_units (h : Nat → Residue) (v : Nat → Residue) (nz : ∀ t, v t ≠ 0)
    (start : h 0 ≠ 0) (mul : ∀ t, h t.succ = h t * v t) (t : Nat) :
    h t ≠ 0 ∧ quadratic (h t.succ) = (quadratic (h t) ^^ quadratic (v t)) := by
  have a : ∀ j, h j ≠ 0 := by
    intro j
    induction j with
    | zero => exact start
    | succ j ih =>
      rw [mul]
      exact unit_product ih (nz j)
  exact ⟨a t,by rw [mul,quadratic_product _ _ (a t) (nz t)]⟩

def Lifts (r : Reduction N Residue) (v : Nat → Residue) (g : Nat → Mat R) :=
  ∀ t, (large N (g t)).special ∧ r.red (g t).d = v t

theorem lift_path [DecidableEq U] [DecidableEq Residue] (c : Coordinates r d)
    (v : Nat → Residue) (nz : ∀ t, v t ≠ 0) : ∃ g, Lifts r v g := by
  obtain ⟨s,hs⟩ := c.sections
  let l : List Residue := [.one,.two,.three,.four]
  have pre (u : Residue) : ∃ j, u ≠ 0 → c.residue j = u := by
    by_cases h : u = 0
    · exact ⟨d.e,fun a => False.elim (a h)⟩
    · obtain ⟨j,hj⟩ := c.cover u ⟨u.reciprocal,(swap _ _).trans (field _ h)⟩
      exact ⟨j,fun _ => hj⟩
  obtain ⟨k,hk⟩ := finiteSections d.e _ pre l
  refine ⟨fun i => s (k (v i)),?_⟩
  intro i
  have h : v i ∈ l := by
    cases t : v i with
    | zero => exact False.elim (nz i t)
    | one => exact .head _
    | two => exact .tail _ (.head _)
    | three => exact .tail _ (.tail _ (.head _))
    | four => exact .tail _ (.tail _ (.tail _ (.head _)))
  exact ⟨(hs _).1,(hs _).2.trans (hk _ h (nz i))⟩

end Bridge.Packet

namespace Bridge.Packet
open Scalar Abel Mat Residue
variable {R U X Z K : Type} [Scalar R] [Scalar K] {N : R}
  {r : Reduction N Residue} {d : Duality U X K} {p : Plane N Z}
  {c : Coordinates r d} {x : X} {F : Z → K}

/- The mathematical state may start in either sign coset. Each step is
   an arbitrary lift of the designated lower-right residue. -/
theorem spectral_orbit (L : Calculus p K) {μ : K} (eig : L.eigen μ F)
    (law : c.transforms p x F) (chi : ∀ u, d.value x u = parity (quadratic (c.residue u)))
    (v h : Nat → Residue) (g : Nat → Mat R) (z : Nat → Z)
    (nz : ∀ t, v t ≠ 0) (start : h 0 ≠ 0)
    (mul : ∀ t, h t.succ = h t * v t) (ls : Lifts r v g)
    (move : ∀ t, z t.succ = p.move (large N (g t)) (z t)) (t : Nat) :
    parity (quadratic (h t)) * F (z 0) = parity (quadratic (h 0)) * F (z t) ∧
    F (z t) * F (z t) = F (z 0) * F (z 0) ∧
    (L.jet F (z t)).lap (L.height (z t)) = μ * F (z t) := by
  have act (j : Nat) : F (z j.succ) = parity (quadratic (v j)) * F (z j) := by
    obtain ⟨u,hu,hh⟩ := c.everywhere law (ls j).1
    rw [move,hh,chi,hu,(ls j).2]
  induction t with
  | zero => exact ⟨rfl,rfl,eig.2 _⟩
  | succ t ih =>
    refine ⟨?_,?_,eig.2 _⟩
    · rw [(prefix_units h v nz start mul t).2,parity_product,act,
        swap (parity (quadratic (h t))),times,ih.1,Bridge.commute]
    · rw [act,pair,parity_square,unit,ih.2.1]

def input (n a b q d : Nat → UInt64) (t : Nat) : Residue :=
  unitDigit (n t).toNat (a t).toNat (b t).toNat (q t).toNat (d t).toNat

def runs (state n a b q d : Nat → UInt64) :=
  ∀ t : Nat, state t.succ = step (state t) (n t) (a t) (b t) (q t) (d t)

theorem read_stream {w n a b q d : Nat → UInt64} (run : runs w n a b q d)
    (h : Nat → Residue) (nz : h 0 ≠ 0)
    (start : sign (w 0).toNat = quadratic (h 0))
    (mul : ∀ t, h t.succ = h t * input n a b q d t) (t : Nat) :
    sign (w t).toNat = quadratic (h t) := by
  induction t with
  | zero => exact start
  | succ t ih =>
    rw [run,all_word_inputs,decode_next,letter_quadratic,ih,
      (prefix_units h _ (fun _ => unit_nonzero _ _ _ _ _) nz mul t).2]

end Bridge.Packet

namespace Bridge.Packet
open Scalar Abel Mat Residue
variable {R U X Z K : Type} [Scalar R] [Scalar K] {N : R}
  {r : Reduction N Residue} {d : Duality U X K} {p : Plane N Z}
  {c : Coordinates r d} {x : X} {F : Z → K}

theorem detector (s : Bool) : ∃ v : Residue, v ≠ 0 ∧ s = quadratic v := by
  cases s with
  | false => exact ⟨one,distinct,rfl⟩
  | true => exact ⟨two,(fun e => by cases e),rfl⟩

theorem word_orbit (L : Calculus p K) {μ : K} (eig : L.eigen μ F)
    (law : c.transforms p x F) (chi : ∀ u, d.value x u = parity (quadratic (c.residue u)))
    (n a b q d0 w : Nat → UInt64) (run : runs w n a b q d0)
    (g : Nat → Mat R) (z : Nat → Z) (ls : Lifts r (input n a b q d0) g)
    (move : ∀ t, z t.succ = p.move (large N (g t)) (z t)) (t : Nat) :
    parity (sign (w t).toNat) * F (z 0) = parity (sign (w 0).toNat) * F (z t) ∧
    F (z t) * F (z t) = F (z 0) * F (z 0) ∧
    (L.jet F (z t)).lap (L.height (z t)) = μ * F (z t) := by
  obtain ⟨v,nz,hv⟩ := detector (sign (w 0).toNat)
  obtain ⟨h,hh,hm⟩ := path v (fun j u => u * input n a b q d0 j)
  have st : sign (w 0).toNat = quadratic (h 0) := by rw [hh,hv]
  have z0 : h 0 ≠ 0 := by rw [hh]; exact nz
  rw [read_stream run h z0 st hm,st]
  exact spectral_orbit L eig law chi _ h g z (fun _ => unit_nonzero _ _ _ _ _) z0 hm ls move t

/- All initial words, points, input streams and observation times.
   The projection comes from the principal-level eigenfunction itself. -/
theorem projected_character_stream [DecidableEq U] [DecidableEq Residue]
    (L : Calculus p K) {μ : K} {f : Z → K} (eig : L.eigen μ f) (h : p.principal r f)
    (c : Coordinates r d) (x : X) (chi : ∀ u, d.value x u = parity (quadratic (c.residue u)))
    (seed : UInt64) (point : Z) (n a b q d0 : Nat → UInt64) :
    ∃ (s : U → Mat R) (w : Nat → UInt64) (g : Nat → Mat R) (z : Nat → Z),
      c.lifts s ∧ w 0 = seed ∧ z 0 = point ∧ runs w n a b q d0 ∧
      Lifts r (input n a b q d0) g ∧ (∀ t, z t.succ = p.move (large N (g t)) (z t)) ∧
      let F := Coordinates.project (d := d) p s x (fun y => f (p.scale y))
      ∀ t, parity (sign (w t).toNat) * F point = parity (sign seed.toNat) * F (z t) ∧
        F (z t) * F (z t) = F point * F point ∧
        (L.jet F (z t)).lap (L.height (z t)) = μ * F (z t) := by
  obtain ⟨s,hs⟩ := c.sections
  obtain ⟨w,sw,hw⟩ := path seed (fun j u => step u (n j) (a j) (b j) (q j) (d0 j))
  obtain ⟨g,hg⟩ := lift_path c (input n a b q d0) (fun _ => unit_nonzero _ _ _ _ _)
  obtain ⟨z,sz,hz⟩ := path point (fun j u => p.move (large N (g j)) u)
  refine ⟨s,w,g,z,hs,sw,sz,hw,hg,hz,?_⟩
  intro F t
  have e := word_orbit L (projectedEigen c L hs eig x) (c.modular p s h hs x)
    chi n a b q d0 w hw g z hg hz t
  rw [sw,sz] at e
  exact e

end Bridge.Packet

namespace Bridge.Packet
open Scalar Abel Mat Residue

/- A proposed non-rejection record decodes exactly, including its sign.
   The digit bounds alone say nothing about a determinant. -/
theorem attest_iff (w n a b q d : UInt64) {m x y z u : Nat} {s : Bool}
    (target : inRange m x y z u) :
    (step w n a b q d).toNat = code s m x y z u ↔
      (sign w.toNat ^^ twist 2 4 5 m u) = s ∧ n.toNat = m ∧ a.toNat = x ∧
        b.toNat = y ∧ q.toNat = z ∧ d.toNat = u := by
  rw [all_word_inputs]
  constructor
  · intro e
    unfold next at e
    by_cases h : check 256 n.toNat a.toNat b.toNat q.toNat d.toNat = true
    · rw [ite_eq_left h] at e
      obtain ⟨f,rfl,rfl,rfl,rfl,rfl⟩ :=
        packet_injective ((check_iff _ _ _ _ _).mp h) target e
      exact ⟨f,rfl,rfl,rfl,rfl,rfl⟩
    · rw [ite_eq_right h] at e
      exact False.elim (reject_separate _ _ target e.symm)
  · intro h
    obtain ⟨f,rfl,rfl,rfl,rfl,rfl⟩ := h
    unfold next
    rw [ite_eq_left ((check_iff _ _ _ _ _).mpr target),f]

theorem read_next (w n a b q d : UInt64) :
    sign (step w n a b q d).toNat =
      (sign w.toNat ^^ letter n.toNat a.toNat b.toNat q.toNat d.toNat) := by
  rw [all_word_inputs,decode_next]

theorem recover_prior (w n a b q d : UInt64) :
    (sign (step w n a b q d).toNat ^^ letter n.toNat a.toNat b.toNat q.toNat d.toNat) =
    sign w.toNat := by
  rw [read_next]
  cases sign w.toNat <;> cases letter n.toNat a.toNat b.toNat q.toNat d.toNat <;> rfl

theorem same_future_iff (w v : UInt64) :
    (∀ n a b q d, step w n a b q d = step v n a b q d) ↔ sign w.toNat = sign v.toNat := by
  constructor
  · intro h
    have e := recover_prior w 5 1 0 0 1
    rw [h,recover_prior] at e
    exact e.symm
  · intro h n a b q d
    apply UInt64.toNat_inj.mp
    rw [all_word_inputs,all_word_inputs,h]

/- Two valid lifts from the same point separate the two sign classes.
   The conclusion concerns the same nonzero form in both branches. -/
theorem two_observable_signs {R U X Z K : Type} [Scalar R] [Scalar K] [Domain K]
    {N : R} {r : Reduction N Residue} {d : Duality U X K} {p : Plane N Z}
    (c : Coordinates r d) (x : X) (F : Z → K) (z : Z)
    (law : c.transforms p x F) (chi : ∀ u, d.value x u = parity (quadratic (c.residue u)))
    (nz : F z ≠ 0) (sep : (1:K) ≠ -1) :
    ∃ i j : Mat R, (large N i).special ∧ (large N j).special ∧ r.red i.d = one ∧
      r.red j.d = two ∧ F (p.move (large N i) z) ≠ F (p.move (large N j) z) := by
  have t : two ≠ 0 := by intro e; cases e
  obtain ⟨u,hu⟩ := c.cover two ⟨_,(swap _ _).trans (field _ t)⟩
  obtain ⟨a,b,k,h,f⟩ := c.bezout u
  obtain ⟨j,hj,ej⟩ := r.liftUnit a b k h
  obtain ⟨a',b',k',h',f'⟩ := c.bezout d.e
  obtain ⟨i,hi,ei⟩ := r.liftUnit a' b' k' h'
  refine ⟨i,j,hi,hj,ei.trans (f'.trans c.one),ej.trans (f.trans hu),?_⟩
  intro e
  rw [law _ hi _ (ei.trans f'),law _ hj _ (ej.trans f),chi,chi,c.one,hu] at e
  exact nz (Domain.separate sep e)

end Bridge.Packet

/- VI. A certified running product for all characters, with absorbing rejection. -/

namespace Bridge.UnitProduct
open Packet

/- The inverse and both quotients are untrusted witnesses. The extra n
   admits the unique residue 0 at n = 1 without a signed quotient. -/
def Valid (w n d u k q y : Nat) : Prop :=
  n < 4294967296 ∧ w < n ∧ d < n ∧ u < n ∧ k < n ∧ q < n ∧ y < n ∧
  u*d + n = n*k + 1 ∧ w*d = n*q + y

@[inline] def equalWord (a b : UInt64) := !(decide (a < b)) && !(decide (b < a))

@[inline] def bounded (w n d u k q y : UInt64) :=
  decide (n < 4294967296) && (decide (w < n) && (decide (d < n) &&
    (decide (u < n) && (decide (k < n) && (decide (q < n) && decide (y < n))))))

@[inline] def accepts (w n d u k q y : UInt64) :=
  bounded w n d u k q y && (equalWord (u*d+n) (n*k+1) && equalWord (w*d) (n*q+y))

def step (w n d u k q y : UInt64) : UInt64 :=
  if accepts w n d u k q y then y else 4294967296

theorem scalar_step (w n d u k q y : UInt64) :
    step w n d u k q y = if accepts w n d u k q y then y else 4294967296 := rfl

theorem same_iff (a b : UInt64) : equalWord a b = true ↔ a.toNat = b.toNat := by
  change (!(decide (a.toNat < b.toNat)) && !(decide (b.toNat < a.toNat))) = true ↔ _
  constructor
  · intro h
    obtain ⟨p,q⟩ := split_test h
    apply Nat.le_antisymm
    · apply Nat.not_lt.mp
      intro lt
      rw [decide_eq_true lt] at q
      cases q
    · apply Nat.not_lt.mp
      intro lt
      rw [decide_eq_true lt] at p
      cases p
  · intro e
    rw [e,decide_eq_false (Nat.lt_irrefl _)]
    rfl

theorem both {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by
  constructor
  · exact split_test
  · intro h
    rw [h.1,h.2]
    rfl

theorem ranges (w n d u k q y : UInt64) :
    bounded w n d u k q y = true ↔
      n.toNat < 4294967296 ∧ w.toNat < n.toNat ∧ d.toNat < n.toNat ∧
      u.toNat < n.toNat ∧ k.toNat < n.toNat ∧ q.toNat < n.toNat ∧ y.toNat < n.toNat := by
  unfold bounded
  constructor
  · intro h
    obtain ⟨a,l⟩ := split_test h
    obtain ⟨b,l⟩ := split_test l
    obtain ⟨c,l⟩ := split_test l
    obtain ⟨t,l⟩ := split_test l
    obtain ⟨e,l⟩ := split_test l
    obtain ⟨f,g⟩ := split_test l
    exact ⟨of_decide_eq_true a, of_decide_eq_true b, of_decide_eq_true c,
      of_decide_eq_true t, of_decide_eq_true e, of_decide_eq_true f, of_decide_eq_true g⟩
  · intro h
    obtain ⟨a,b,c,t,e,f,g⟩ := h
    exact both.mpr ⟨decide_eq_true (show n < 4294967296 from a),both.mpr ⟨decide_eq_true (show w < n from b),
      both.mpr ⟨decide_eq_true (show d < n from c),both.mpr ⟨decide_eq_true (show u < n from t),
      both.mpr ⟨decide_eq_true (show k < n from e),both.mpr ⟨decide_eq_true (show q < n from f),
      decide_eq_true (show y < n from g)⟩⟩⟩⟩⟩⟩

theorem exact_checks (w n d u k q y : UInt64) :
    accepts w n d u k q y = true ↔ Valid w.toNat n.toNat d.toNat u.toNat k.toNat q.toNat y.toNat := by
  unfold accepts
  have read {a : UInt64} (h : a.toNat < 4294967296) : Exact a a.toNat 4294967295 :=
    ⟨rfl,Nat.le_of_lt_succ h⟩
  have work (hn : n.toNat < 4294967296) (hw : w.toNat < n.toNat) (hd : d.toNat < n.toNat)
      (hu : u.toNat < n.toNat) (hk : k.toNat < n.toNat) (hq : q.toNat < n.toNat)
      (hy : y.toNat < n.toNat) :
      ((u*d+n).toNat = (n*k+1).toNat ∧ (w*d).toNat = (n*q+y).toNat) ↔
      (u.toNat*d.toNat+n.toNat = n.toNat*k.toNat+1 ∧ w.toNat*d.toNat = n.toNat*q.toNat+y.toNat) := by
    have digit {a : UInt64} (h : a.toNat < n.toNat) := read (Nat.lt_trans h hn)
    have one : Exact 1 1 1 := ⟨rfl,Nat.le_refl _⟩
    rw [(((digit hu).mul (digit hd) (by decide)).add (read hn) (by decide)).read,
      (((read hn).mul (digit hk) (by decide)).add one (by decide)).read,
      ((digit hw).mul (digit hd) (by decide)).read,
      (((read hn).mul (digit hq) (by decide)).add (digit hy) (by decide)).read]
  constructor
  · intro h
    obtain ⟨p,h'⟩ := split_test h
    obtain ⟨a,b,c,t,e,f,g⟩ := (ranges _ _ _ _ _ _ _).mp p
    obtain ⟨i,j⟩ := split_test h'
    exact ⟨a,b,c,t,e,f,g,(work a b c t e f g).mp ⟨(same_iff _ _).mp i,(same_iff _ _).mp j⟩⟩
  · intro h
    obtain ⟨a,b,c,t,e,f,g,r⟩ := h
    obtain ⟨i,j⟩ := (work a b c t e f g).mpr r
    exact both.mpr ⟨(ranges _ _ _ _ _ _ _).mpr ⟨a,b,c,t,e,f,g⟩,
      both.mpr ⟨(same_iff _ _).mpr i,(same_iff _ _).mpr j⟩⟩

end Bridge.UnitProduct

namespace Bridge.UnitProduct
open Packet

/- The answer is canonical even if two different inverse certificates
   were submitted. No primality or cyclicity of the unit group is used. -/
theorem unique_product {w n d u k q y v l p z : Nat}
    (a : Valid w n d u k q y) (b : Valid w n d v l p z) : y = z ∧ q = p := by
  obtain ⟨_,_,_,_,_,_,ay,_,eq⟩ := a
  obtain ⟨_,_,_,_,_,_,bz,_,ez⟩ := b
  apply unique_digits ay bz
  rw [Nat.add_comm y,Nat.add_comm z,← eq,ez]

structure Row where
  d : UInt64
  u : UInt64
  k : UInt64
  q : UInt64
  y : UInt64

def fits (w n : UInt64) (b : Row) :=
  Valid w.toNat n.toNat b.d.toNat b.u.toNat b.k.toNat b.q.toNat b.y.toNat

def live (n w : UInt64) : Prop := n.toNat < 4294967296 ∧ w.toNat < n.toNat

def advance (w n : UInt64) (b : Row) := step w n b.d b.u b.k b.q b.y

theorem passes {n w : UInt64} {b : Row} (h : fits w n b) :
    live n w ∧ advance w n b = b.y ∧ live n b.y := by
  have t := (exact_checks _ _ _ _ _ _ _).mpr h
  obtain ⟨a,c,_,_,_,_,e,_⟩ := h
  refine ⟨⟨a,c⟩,?_,a,e⟩
  unfold advance
  rw [scalar_step,ite_eq_left t]

theorem fails {n w : UInt64} {b : Row} (h : ¬ fits w n b) :
    advance w n b = 4294967296 ∧ ¬ live n (advance w n b) := by
  have t : ¬ accepts w n b.d b.u b.k b.q b.y = true :=
    fun p => h ((exact_checks _ _ _ _ _ _ _).mp p)
  unfold advance
  rw [scalar_step,ite_eq_right t]
  exact ⟨rfl,fun x => Nat.lt_irrefl _ (Nat.lt_trans x.2 x.1)⟩

theorem live_iff (w n : UInt64) (b : Row) : live n (advance w n b) ↔ fits w n b := by
  constructor
  · intro l
    by_cases h : accepts w n b.d b.u b.k b.q b.y = true
    · exact (exact_checks _ _ _ _ _ _ _).mp h
    · exact False.elim ((fails (b := b) (w := w) (n := n)
        (fun a => h ((exact_checks _ _ _ _ _ _ _).mpr a))).2 l)
  · intro h
    obtain ⟨_,e,t⟩ := passes h
    rw [e]
    exact t

def Runs (n : UInt64) (w : Nat → UInt64) (a : Nat → Row) :=
  ∀ t : Nat, w t.succ = advance (w t) n (a t)

theorem absorbing {n : UInt64} {w : Nat → UInt64} {a : Nat → Row}
    (run : Runs n w a) {t : Nat} (bad : ¬ live n (w t)) (j : Nat) :
    w (t+j).succ = 4294967296 ∧ ¬ live n (w (t+j).succ) := by
  induction j with
  | zero =>
    rw [run]
    exact fails (fun h => bad (passes h).1)
  | succ j ih =>
    rw [run]
    exact fails (fun h => ih.2 (passes h).1)

theorem prefix_iff {n : UInt64} {w : Nat → UInt64} {a : Nat → Row}
    (run : Runs n w a) (t : Nat) :
    live n (w t) ↔ live n (w 0) ∧ ∀ i, i < t → fits (w i) n (a i) := by
  induction t with
  | zero =>
    exact ⟨fun h => ⟨h,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩,fun h => h.1⟩
  | succ t ih =>
    have e : live n (w t.succ) ↔ fits (w t) n (a t) := by
      rw [run]
      exact live_iff _ _ _
    constructor
    · intro l
      have h := e.mp l
      obtain ⟨p,q⟩ := ih.mp (passes h).1
      refine ⟨p,?_⟩
      intro i hi
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
      | inl v => exact v.symm ▸ h
      | inr v => exact q _ v
    · intro x
      exact e.mpr (x.2 _ (Nat.lt_succ_self _))

end Bridge.UnitProduct

namespace Bridge.UnitProduct
open Abel Scalar Mat Reduction Cusp

variable {R S U X Z K : Type} [Scalar R] [Scalar S] [Scalar K] {N : R}
    {r : Reduction N S} {d : Duality U X K} {p : Plane N Z}

/- The prefix is a product in the actual square-level group. It acts
   on every projected character on the same initial point. -/
def prefixMatrix (N : R) (a : Nat → Mat R) (t : Nat) : Mat R :=
  Nat.rec (motive := fun _ => Mat R) (identity R) (fun j g => compose N (a j) g) t

theorem prefix_special (a : Nat → Mat R) (t : Nat)
    (ok : ∀ i, i < t → (large N (a i)).special) : (large N (prefixMatrix N a t)).special := by
  induction t with
  | zero =>
    change (1:R) * 1 = 1 + 0 * (N*(N*0))
    rw [unit,zeroMul,addZero]
  | succ t ih =>
    change (large N (compose N (a t) (prefixMatrix N a t))).special
    rw [scaleProduct]
    exact specialProduct (ok _ (Nat.lt_succ_self t))
      (ih (fun i h => ok _ (Nat.lt_trans h (Nat.lt_succ_self _))))

theorem prefix_orbit (c : Coordinates r d) (L : Calculus p K) (a : Nat → Mat R)
    {x : X} {μ : K} {F : Z → K} (law : c.transforms p x F) (eig : L.eigen μ F)
    (z : Z) (t : Nat) (ok : ∀ i, i < t → (large N (a i)).special) :
    let g := prefixMatrix N a t
    let y := p.move (large N g) z
    (large N g).special ∧ (L.jet F y).lap (L.height y) = μ * F y ∧
    ∃ u, c.residue u = r.red g.d ∧ F y = d.value x u * F z ∧
      d.value x (d.inv u) * F y = F z := by
  intro g y
  have sp := prefix_special a t ok
  obtain ⟨u,h,v⟩ := c.everywhere law sp
  refine ⟨sp,eig.2 y,u,h,v z,?_⟩
  unfold y g
  rw [v,← times,swap (d.value x (d.inv u)),d.inverse,unit]

def nat (R : Type) [Scalar R] (n : Nat) : R := repeatSum n 1

theorem nat_add (m n : Nat) : nat R (m+n) = nat R m + nat R n := by
  unfold nat
  rw [repeat_add,comm]

theorem nat_mul (m n : Nat) : nat R (m*n) = nat R m * nat R n := by
  unfold nat
  rw [repeat_mul,swap,copies]

theorem nat_one : nat R 1 = 1 := addZero (1:R)

def liftCell (N a d q : R) : Mat R := ⟨(1 + -(N*q))*a,-(q*q),1,d⟩

theorem lifted (a b k : R) (h : a*b + N = N*k + 1) :
    (large N (liftCell N a b (k + -1))).special := by
  have e : a*b = 1 + N*(k + -1) := by
    rw [distrib,mulNeg,mulOne,← assoc,comm (1:R),← h,assoc,opposite,addZero]
  let q := k + -1
  change (1 + -(N*q))*a*b = 1 + -(q*q)*(N*(N*1))
  change a*b = 1 + N*q at e
  rw [times,e,mulOne,negMul,swap (q*q),pair N N,expand,unit,negMul,distrib (N*q),
    mulOne,negSum,assoc,← assoc (N*q),opposite,zeroAdd]

def matrix (N : R) (b : Row) : Mat R :=
  liftCell N (nat R b.u.toNat) (nat R b.d.toNat) (nat R b.k.toNat + -1)

theorem row_transfer (r : Reduction N S) {w n : UInt64} {b : Row}
    (level : nat R n.toNat = N) (ok : fits w n b) :
    (large N (matrix N b)).special ∧
    r.red (nat R b.y.toNat) = r.red (matrix N b).d * r.red (nat R w.toNat) := by
  obtain ⟨_,_,_,_,_,_,_,h,t⟩ := ok
  constructor
  · have e := congrArg (nat R) h
    rw [nat_add,nat_add,nat_mul,nat_mul,nat_one,level] at e
    exact lifted _ _ _ e
  · have e := congrArg r.red (congrArg (nat R) t)
    rw [nat_add,nat_mul,nat_mul,level,r.add,r.mul,r.mul,r.vanishes,zeroMul,zeroAdd,swap] at e
    exact e.symm

end Bridge.UnitProduct

namespace Bridge.UnitProduct
open Abel Scalar Mat Reduction Coordinates

variable {R S U X Z K : Type} [Scalar R] [Scalar S] [Scalar K] {N : R}
    {r : Reduction N S} {d : Duality U X K} {p : Plane N Z}
    {n : UInt64} {w : Nat → UInt64} {a : Nat → Row}

theorem read_prefix (r : Reduction N S) (level : nat R n.toNat = N)
    (run : Runs n w a) (t : Nat) (ok : live n (w t)) :
    r.red (nat R (w t).toNat) =
      r.red (prefixMatrix N (fun i => matrix N (a i)) t).d * r.red (nat R (w 0).toNat) := by
  induction t with
  | zero =>
    change _ = r.red 1 * _
    rw [r.one,unit]
  | succ t ih =>
    have h := ((prefix_iff run _).mp ok).2 t (Nat.lt_succ_self _)
    have s := passes h
    let A (i) := matrix N (a i)
    change _ = r.red (compose N (A t) (prefixMatrix N A t)).d * _
    rw [run,s.2.1,(row_transfer r level h).2,ih s.1,r.bottomProduct,Scalar.times]

/- A common observation for a family of eigenfunctions. All coordinates
   use the same point, matrix product and recovered unit. -/
theorem family_orbit (c : Coordinates r d) (L : Calculus p K)
    (F : X → Z → K) (μ : K) (law : ∀ j, c.transforms p j (F j))
    (eig : ∀ j, L.eigen μ (F j)) (x : X) (v : Z) (nz : F x v ≠ 0)
    (level : nat R n.toNat = N) (run : Runs n w a) (t : Nat) (ok : live n (w t)) :
    let g := prefixMatrix N (fun i => matrix N (a i)) t
    let y := p.move (large N g) v
    (large N g).special ∧ F x y ≠ 0 ∧
    ∃ u, c.residue u = r.red g.d ∧
      r.red (nat R (w t).toNat) = c.residue u * r.red (nat R (w 0).toNat) ∧
      (r.red (nat R (w 0).toNat) = 1 → r.red (nat R (w t).toNat) = c.residue u) ∧
      d.value x (d.inv u) * F x y = F x v ∧
      ∀ j, F j y = d.value j u * F j v ∧
        (L.jet (F j) y).lap (L.height y) = μ * F j y := by
  intro g y
  let A (i) := matrix N (a i)
  have legal (i) (hi : i < t) : (large N (A i)).special :=
    (row_transfer r level (((prefix_iff run t).mp ok).2 i hi)).1
  have orb := prefix_orbit c L A (law x) (eig x) v t legal
  have sp := orb.1
  obtain ⟨u,hu,_,inv⟩ := orb.2.2
  have inv' : d.value x (d.inv u) * F x y = F x v := inv
  have read : r.red (nat R (w t).toNat) = c.residue u * r.red (nat R (w 0).toNat) := by
    rw [hu]
    exact read_prefix r level run t ok
  refine ⟨sp,?_,u,hu,read,?_,inv',?_⟩
  · intro zero
    rw [zero,mulZero] at inv'
    exact nz inv'.symm
  · intro one
    rw [read,one,mulOne]
  · intro j
    exact ⟨law j g sp u hu.symm v,(eig j).2 _⟩

/- The modulus is a parameter. All seven input words are checked,
   including the witnesses for both divisions. Each live prefix recovers
   the actual reduced lower-right entry when the seed represents one. -/
theorem character_readback [Domain K] [DecidableEq U]
    (c : Coordinates r d) (L : Calculus p K) (test : ∀ a : K, a = 0 ∨ a ≠ 0)
    {f : Z → K} {μ : K} {z : Z} (fixed : p.principal r f)
    (eig : L.eigen μ f) (ne : f z ≠ 0) (n : UInt64) (level : nat R n.toNat = N)
    (seed : UInt64) (a : Nat → Row) :
    ∃ (s : U → Mat R) (x : X) (v : Z) (w : Nat → UInt64),
      c.lifts s ∧ x ∈ d.chars ∧ p.scale v = z ∧ w 0 = seed ∧ Runs n w a ∧
      let F := fun j => project (d := d) p s j (fun y => f (p.scale y))
      F x v ≠ 0 ∧ ∀ t,
      (live n (w t) ↔ live n seed ∧ ∀ i, i < t → fits (w i) n (a i)) ∧
      (¬ live n (w t) → ∀ k : Nat, w (t+k).succ = 4294967296) ∧
      (live n (w t) →
        let g := prefixMatrix N (fun i => matrix N (a i)) t
        let y := p.move (large N g) v
        (large N g).special ∧ F x y ≠ 0 ∧
        ∃ u, c.residue u = r.red g.d ∧
          r.red (nat R (w t).toNat) = c.residue u * r.red (nat R (w 0).toNat) ∧
          (r.red (nat R (w 0).toNat) = 1 → r.red (nat R (w t).toNat) = c.residue u) ∧
          d.value x (d.inv u) * F x y = F x v ∧
          ∀ j, F j y = d.value j u * F j v ∧
            (L.jet (F j) y).lap (L.height y) = μ * F j y) := by
  obtain ⟨s,x,v,h⟩ := nonzero_nebentypus_component c L test fixed eig ne
  let w := Nat.rec (motive := fun _ => UInt64) seed (fun i r => advance r n (a i))
  have run : Runs n w a := fun _ => rfl
  have hs := h.1
  refine ⟨s,x,v,w,hs,h.2.1,h.2.2.1,rfl,run,?_⟩
  intro F
  have nz : F x v ≠ 0 := h.2.2.2.1
  exact ⟨nz,fun t => ⟨prefix_iff run t,
    fun bad k => (absorbing run bad k).1,
    family_orbit c L F μ (c.modular p s fixed hs) (projectedEigen c L hs eig) x v nz level run t⟩⟩

end Bridge.UnitProduct
