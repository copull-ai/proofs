set_option genInjectivity false
/- SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
   Natsuki Yamaguchi · Copull
   https://copull.ai
   https://github.com/copull-ai/proofs

   A symplectic alphabet for unsigned Pauli supports. -/
namespace QldpcCongruentProof

inductive Letter where
  | one
  | x
  | z
  | y

namespace Letter

def bitX : Letter → Bool
  | one => false
  | x => true
  | z => false
  | y => true

def bitZ : Letter → Bool
  | one => false
  | x => false
  | z => true
  | y => true

def bits (a b : Bool) : Letter :=
  match a with
  | false => match b with
    | false => one
    | true => z
  | true => match b with
    | false => x
    | true => y

def fuse (a b : Letter) : Letter :=
  bits (Bool.xor a.bitX b.bitX) (Bool.xor a.bitZ b.bitZ)

def pair (a b : Letter) : Bool :=
  Bool.xor (a.bitX && b.bitZ) (a.bitZ && b.bitX)

def cost : Letter → Nat
  | one => 0
  | x => 1
  | z => 1
  | y => 1

end Letter

structure Four where
  a : Letter
  b : Letter
  c : Letter
  e : Letter

end QldpcCongruentProof

namespace QldpcCongruentProof
open Letter

namespace Four

def cost (q : Four) : Nat :=
  q.a.cost + q.b.cost + q.c.cost + q.e.cost

def pairing (p q : Four) : Bool :=
  Bool.xor (Bool.xor (p.a.pair q.a) (p.b.pair q.b))
    (Bool.xor (p.c.pair q.c) (p.e.pair q.e))

def repeatLabel (u : Letter) : Four := ⟨u,u,u,u⟩

def move (q : Four) (u : Letter) : Four :=
  ⟨q.a.fuse u, q.b.fuse u, q.c.fuse u, q.e.fuse u⟩

def closed (q : Four) : Prop := q.e = (q.a.fuse q.b).fuse q.c

def encode (l r : Letter) : Four :=
  let v := bits l.bitX (Bool.xor l.bitX l.bitZ)
  ⟨v.fuse r, bits v.bitX r.bitZ, bits r.bitX v.bitZ, one⟩

def left (q : Four) : Letter :=
  let u := Bool.xor q.a.bitX q.c.bitX
  bits u (Bool.xor (Bool.xor q.a.bitZ q.b.bitZ) u)

def right (q : Four) : Letter :=
  bits (Bool.xor q.a.bitX q.b.bitX) (Bool.xor q.a.bitZ q.c.bitZ)

theorem projection (a b u : Letter) :
    let q := (encode a b).move u
    q.left = a ∧ q.right = b ∧ q.closed := by
  cases a <;> cases b <;> cases u <;> exact ⟨rfl,rfl,rfl⟩

theorem reconstruction (q : Four) (h : q.closed) :
    q = (encode q.left q.right).move q.e := by
  cases q with
  | mk a b c e =>
    change e = (a.fuse b).fuse c at h
    cases h
    cases a <;> cases b <;> cases c <;> rfl

theorem lower (q : Four) (h : q.closed) :
    q.left.cost + q.right.cost ≤ q.cost := by
  cases q with
  | mk a b c e =>
    change e = (a.fuse b).fuse c at h
    cases h
    cases a <;> cases b <;> cases c <;> decide

theorem pairingLeft (l : Letter) (q : Four) :
    (encode l one).pairing q = l.pair q.left := by
  cases q with
  | mk a b c e => cases l <;> cases a <;> cases b <;> cases c <;> rfl

theorem pairingRight (r : Letter) (q : Four) :
    (encode one r).pairing q = r.pair q.right := by
  cases q with
  | mk a b c e => cases r <;> cases a <;> cases b <;> cases c <;> rfl

theorem equality (p r : Letter) :
    p = r ↔ p.bitZ = r.bitZ ∧ p.bitX = r.bitX := by
  constructor
  · intro h
    cases h
    exact ⟨rfl,rfl⟩
  · intro h
    have inverse (a : Letter) : bits a.bitX a.bitZ = a := by cases a <;> rfl
    have e : bits p.bitX p.bitZ = bits r.bitX r.bitZ :=
      (congrArg (fun u => bits u p.bitZ) h.right).trans
        (congrArg (bits r.bitX) h.left)
    exact (inverse p).symm.trans (e.trans (inverse r))

theorem balanced (a b c e : Bool) :
    e = Bool.xor (Bool.xor a b) c ↔
      Bool.xor (Bool.xor a b) (Bool.xor c e) = false := by
  cases a <;> cases b <;> cases c <;> cases e <;> constructor
    <;> intro k <;> first | rfl | cases k

theorem parity (q : Four) :
    q.closed ↔
      (repeatLabel x).pairing q = false ∧ (repeatLabel z).pairing q = false := by
  have xx (p : Letter) : x.pair p = p.bitZ := by cases p <;> rfl
  have zz (p : Letter) : z.pair p = p.bitX := by cases p <;> rfl
  have fx (p r : Letter) : (p.fuse r).bitX = Bool.xor p.bitX r.bitX := by
    cases p <;> cases r <;> rfl
  have fz (p r : Letter) : (p.fuse r).bitZ = Bool.xor p.bitZ r.bitZ := by
    cases p <;> cases r <;> rfl
  have h := equality q.e ((q.a.fuse q.b).fuse q.c)
  rw [fx, fx, fz, fz] at h
  have a := balanced q.a.bitZ q.b.bitZ q.c.bitZ q.e.bitZ
  have b := balanced q.a.bitX q.b.bitX q.c.bitX q.e.bitX
  change _ ↔
    Bool.xor (Bool.xor (x.pair q.a) (x.pair q.b))
      (Bool.xor (x.pair q.c) (x.pair q.e)) = false ∧
    Bool.xor (Bool.xor (z.pair q.a) (z.pair q.b))
      (Bool.xor (z.pair q.c) (z.pair q.e)) = false
  rw [xx, xx, xx, xx, zz, zz, zz, zz]
  exact ⟨fun u => ⟨a.mp (h.mp u).left, b.mp (h.mp u).right⟩,
    fun u => h.mpr ⟨a.mpr u.left, b.mpr u.right⟩⟩

end Four

end QldpcCongruentProof

namespace QldpcCongruentProof
open Letter

/- A patch has a distinguished physical qubit. Its other qubits and its row
   indices are independent types. The outer pairing omits the port. -/
structure Patch (E G : Type) where
  size : E → Nat
  test : G → E → Bool
  port : G → Letter
  span : E → Letter → Prop

namespace Patch

variable {E F G H : Type} (A : Patch E G) (B : Patch F H)

def normal (v : E) (p : Letter) : Prop :=
  ∀ i, A.test i v = (A.port i).pair p

def excludes (d : Nat) : Prop :=
  ∀ v p, A.normal v p → A.size v + p.cost < d → A.span v p

def jointNormal (a : E) (b : F) (q : Four) : Prop :=
  (Four.repeatLabel x).pairing q = false ∧
  (Four.repeatLabel z).pairing q = false ∧
  (∀ i, A.test i a = (Four.encode (A.port i) one).pairing q) ∧
  (∀ j, B.test j b = (Four.encode one (B.port j)).pairing q)

def jointSpan (a : E) (b : F) (q : Four) : Prop :=
  ∃ l r u, A.span a l ∧ B.span b r ∧ q = (Four.encode l r).move u

theorem normalRule (a : E) (b : F) (q : Four) :
    jointNormal A B a b q ↔ q.closed ∧ A.normal a q.left ∧ B.normal b q.right := by
  constructor
  · intro h
    exact ⟨(Four.parity q).mpr ⟨h.1,h.2.1⟩,
      fun i => (h.2.2.1 i).trans (Four.pairingLeft _ _),
      fun j => (h.2.2.2 j).trans (Four.pairingRight _ _)⟩
  · intro h
    have hc := (Four.parity q).mp h.1
    exact ⟨hc.1,hc.2,
      fun i => (h.2.1 i).trans (Four.pairingLeft _ _).symm,
      fun j => (h.2.2 j).trans (Four.pairingRight _ _).symm⟩

theorem spanRule (a : E) (b : F) (q : Four) :
    jointSpan A B a b q ↔ q.closed ∧ A.span a q.left ∧ B.span b q.right := by
  constructor
  · intro h
    obtain ⟨l,r,u,hl,hr,e⟩ := h
    cases e
    have f := Four.projection l r u
    exact ⟨f.2.2,f.1.symm ▸ hl,f.2.1.symm ▸ hr⟩
  · intro h
    exact ⟨q.left,q.right,q.e,h.2.1,h.2.2,Four.reconstruction _ h.1⟩

theorem projectionBound (a : E) (b : F) (q : Four) (hc : q.closed) :
    A.size a + q.left.cost ≤ A.size a + B.size b + q.cost ∧
    B.size b + q.right.cost ≤ A.size a + B.size b + q.cost := by
  have t := Four.lower q hc
  exact ⟨Nat.add_le_add (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) t),
    Nat.add_le_add (Nat.le_add_left _ _)
      (Nat.le_trans (Nat.le_add_left _ _) t)⟩

theorem gluing (d f : Nat) (hd : d ≤ f) (ha : A.excludes d) (hb : B.excludes f)
    (a : E) (b : F) (q : Four) (hn : jointNormal A B a b q)
    (hw : A.size a + B.size b + q.cost < d) : jointSpan A B a b q := by
  have h := (normalRule A B a b q).mp hn
  have t := projectionBound A B a b q h.1
  exact (spanRule A B a b q).mpr ⟨h.1,
    ha a _ h.2.1 (Nat.lt_of_le_of_lt t.1 hw),
    hb b _ h.2.2 (Nat.lt_of_le_of_lt t.2 (Nat.lt_of_lt_of_le hw hd))⟩

theorem avoidedPort (a : E) (b : F) (an : A.normal a one) (al : ¬ A.span a one)
    (bn : B.normal b one) (bz : B.size b = 0) :
    let q := Four.encode one one
    jointNormal A B a b q ∧ ¬ jointSpan A B a b q ∧
      A.size a + B.size b + q.cost = A.size a := by
  let q := Four.encode one one
  exact ⟨(normalRule A B a b q).mpr ⟨rfl,an,bn⟩,
    fun h => al ((spanRule A B a b q).mp h).2.1,
    congrArg (fun t => A.size a + t) bz⟩

theorem twoPatchDistance (ha : A.excludes 16) (hb : B.excludes 18)
    (a : E) (b : F) (an : A.normal a one) (al : ¬ A.span a one)
    (aw : A.size a = 16) (bn : B.normal b one) (bz : B.size b = 0) :
    (∀ v w q, jointNormal A B v w q → A.size v + B.size w + q.cost < 16 →
      jointSpan A B v w q) ∧
    (∃ q, jointNormal A B a b q ∧ ¬ jointSpan A B a b q ∧
      A.size a + B.size b + q.cost = 16) := by
  have hu := avoidedPort A B a b an al bn bz
  exact ⟨gluing A B 16 18 (by decide) ha hb,
    Four.encode one one,hu.1,hu.2.1,hu.2.2.trans aw⟩

end Patch

end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Pulse

/- A shared syndrome increment acts on every packed bit. -/
def step (value increment : UInt64) : UInt64 :=
  if increment < 1 then value else 18446744073709551615 - value

def bitStep (value increment : UInt64) : UInt64 :=
  if increment < 1 then value else if value < 1 then 1 else 0

def flag (word : UInt64) : Bool :=
  if word < 1 then false else true

def transport {A B I : Type} (f : A → I → A) (g : B → I → B)
    (view : A → B) : Prop :=
  ∀ s i, view (f s i) = g (view s) i

def trace {A I : Type} (f : A → I → A) (s : A) (input : Nat → I) : Nat → A
  | 0 => s
  | t+1 => f (trace f s input t) (input t)

theorem naturality {A B I : Type} (f : A → I → A) (g : B → I → B)
    (view : A → B) (stepLaw : transport f g view)
    (s : A) (input : Nat → I) (t : Nat) :
    view (trace f s input t) = trace g (view s) input t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact (stepLaw _ _).trans (congrArg (fun u => g u (input t)) ih)

def parity (s : Bool) (word : UInt64) : Bool := Bool.xor s (flag word)

theorem readBit : transport bitStep parity flag := by
  intro s u
  unfold bitStep parity
  by_cases hu : u < 1
  · rw [ite_eq_left hu]
    have he : flag u = false := ite_eq_left hu
    rw [he]
    cases flag s <;> rfl
  · rw [ite_eq_right hu]
    have he : flag u = true := ite_eq_right hu
    rw [he]
    by_cases hs : s < 1
    · have h : flag s = false := ite_eq_left hs
      rw [ite_eq_left hs,h]
      rfl
    · have h : flag s = true := ite_eq_right hs
      rw [ite_eq_right hs,h]
      rfl

theorem bitTruth (s : UInt64) (input : Nat → UInt64) (t : Nat) :
    flag (trace bitStep s input t) = trace parity (flag s) input t :=
  naturality _ _ _ readBit _ _ _

theorem distinct : flag (bitStep 0 0) ≠ flag (bitStep 0 1) := by
  intro h
  cases h

theorem rebuild {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    cases a with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ a =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

theorem strip (n m : Nat) : n + m - m = n := by
  induction m with
  | zero => rfl
  | succ m ih => exact (Nat.succ_sub_succ_eq_sub ..).trans ih

theorem once (m r : Nat) (h : r < m) : (m + r) % m = r := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le r) h
  have le : m ≤ m + r := Nat.le_add_right _ _
  have sub : m + r - m = r := (congrArg (fun n => n - m) (Nat.add_comm m r)).trans (strip r m)
  generalize he : m + r = u at *
  cases u with
  | zero => exact False.elim (Nat.not_le_of_gt hm le)
  | succ u =>
    change (if m ≤ u+1 then Nat.modCore (u+1) m else u+1) = r
    rw [ite_eq_left le]
    unfold Nat.modCore
    split
    · rw [Nat.modCore.go]
      split
      · rw [Nat.modCore.go]
        split
        · rename_i hle
          rw [sub] at hle
          exact False.elim (Nat.not_le_of_gt h hle)
        · exact sub
      · exact False.elim ((by assumption : ¬ m ≤ u + 1) le)
    · exact False.elim ((by assumption : ¬ 0 < m) hm)

end Pulse
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Pulse

def limit : Nat := 18446744073709551615

theorem wrapped (b a m : Nat) (h : b ≤ a) (lt : a < m) :
    (m - b + a) % m = a - b := by
  have t := Nat.lt_of_le_of_lt (Nat.sub_le a b) lt
  have rb := rebuild (Nat.le_of_lt (Nat.lt_of_le_of_lt h lt))
  have e : m - b + a = m + (a - b) := by
    calc
      _ = m - b + (a - b + b) := congrArg (fun u => m - b + u) (rebuild h).symm
      _ = _ := by rw [← Nat.add_assoc, Nat.add_right_comm, rb]
  rw [e]
  exact once _ _ t

theorem subtract (w : UInt64) :
    (18446744073709551615 - w).toNat = limit - w.toNat := by
  have h : w.toNat.succ ≤ limit.succ := w.toNat_lt_size
  have lt : limit < 2 ^ 64 := by decide
  rw [UInt64.toNat_sub]
  exact wrapped _ limit _ (Nat.le_of_succ_le_succ h) lt

def mirror (s : Nat) (word : UInt64) : Nat :=
  if word < 1 then s else limit - s

theorem readWord : transport step mirror UInt64.toNat := by
  intro value word
  unfold step mirror
  split
  · rfl
  · exact subtract value

theorem wordTruth (s : UInt64) (input : Nat → UInt64) (t : Nat) :
    (trace step s input t).toNat = trace mirror s.toNat input t :=
  naturality _ _ _ readWord _ _ _

end Pulse
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Pulse

def digit (b : Bool) : Nat := if b then 1 else 0

def pack (values : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t+1 => 2 * pack values t + digit (values t)

def ones : Nat → Nat
  | 0 => 0
  | t+1 => 2 * ones t + 1

theorem shuffle (a b c d : Nat) : a + b + (c + d) = a + c + (b + d) := by
  rw [← Nat.add_assoc, Nat.add_right_comm a b c, Nat.add_assoc]

theorem complement (values : Nat → Bool) (n : Nat) :
    pack values n + pack (fun i => !(values i)) n = ones n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have inv (v : Bool) : digit v + digit (!v) = 1 := by cases v <;> rfl
    change 2 * pack values n + digit (values n) +
      (2 * pack (fun i => !(values i)) n + digit (!(values n))) = 2 * ones n + 1
    rw [shuffle, ← Nat.mul_add, ih, inv]

def columns (values : Nat → Bool) (word : UInt64) : Nat → Bool :=
  if word < 1 then values else fun i => !(values i)

theorem mirrorPacked :
    transport columns mirror (fun v => pack v 64) := by
  intro v word
  unfold columns mirror
  split
  · rfl
  · have e : pack v 64 + pack (fun i => !(v i)) 64 = limit :=
      (complement v 64).trans (by rfl)
    rw [← e, Nat.add_comm (pack v 64), strip]

theorem allColumns (v : Nat → Bool) (w : UInt64) (init : w.toNat = pack v 64)
    (input : Nat → UInt64) (t : Nat) :
    (trace step w input t).toNat = pack (trace columns v input t) 64 ∧
    ∀ i, trace columns v input t i = trace parity (v i) input t := by
  have e := naturality _ _ _ mirrorPacked v input t
  constructor
  · exact (wordTruth w input t).trans
      ((congrArg (fun s => trace mirror s input t) init).trans e.symm)
  · intro i
    have law : transport columns parity (fun x => x i) := by
      intro x u
      change columns x u i = parity (x i) u
      unfold columns parity flag
      split
      · cases x i <;> rfl
      · change (!(x i)) = Bool.xor (x i) true
        cases x i <;> rfl
    exact naturality columns parity (fun x => x i) law v input t

end Pulse
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Grid

/- x is the absolute change of 2u+v, y the absolute change of v.
   In the equilateral grid the squared length is reported in quarters.
   In the rational grid it is reported in millionths. -/
def squared (x y form : UInt64) : UInt64 :=
  if x < 15 then
    if y < 9 then
      if form < 1 then x*x + 3*(y*y) else 251001*(x*x) + 753424*(y*y)
    else 50000000
  else 50000000

def value (x y form : Nat) : Nat :=
  if x < 15 then
    if y < 9 then
      if form < 1 then x*x + 3*(y*y) else 251001*(x*x) + 753424*(y*y)
    else 50000000
  else 50000000

theorem small {x m : Nat} (h : x < m) : x % m = x := by
  cases x with
  | zero => rfl
  | succ x =>
    change (if m ≤ x+1 then _ else _) = _
    split
    · exact False.elim (Nat.not_le_of_gt h (by assumption))
    · rfl

theorem boundedProduct (a b : UInt64) {u v : Nat}
    (hu : a.toNat ≤ u) (hv : b.toNat ≤ v) (lt : u*v < 2 ^ 64) :
    (a*b).toNat = a.toNat*b.toNat ∧ (a*b).toNat ≤ u*v := by
  have bound := Nat.mul_le_mul hu hv
  have e := (UInt64.toNat_mul a b).trans (small (Nat.lt_of_le_of_lt bound lt))
  exact ⟨e, e.symm ▸ bound⟩

theorem sum (a b : UInt64) {u v : Nat}
    (ha : a.toNat ≤ u) (hb : b.toNat ≤ v) (lt : u+v < 2 ^ 64) :
    (a+b).toNat = a.toNat+b.toNat :=
  (UInt64.toNat_add a b).trans (small (Nat.lt_of_le_of_lt (Nat.add_le_add ha hb) lt))

theorem toNatural (x y form : UInt64) :
    (squared x y form).toNat = value x.toNat y.toNat form.toNat := by
  unfold squared value
  by_cases a : x < 15
  · have ax : x.toNat < 15 := a
    rw [ite_eq_left a, ite_eq_left ax]
    by_cases b : y < 9
    · have byy : y.toNat < 9 := b
      rw [ite_eq_left b, ite_eq_left byy]
      have x2 := boundedProduct x x (Nat.le_of_lt ax) (Nat.le_of_lt ax) (by decide)
      have y2 := boundedProduct y y (Nat.le_of_lt byy) (Nat.le_of_lt byy) (by decide)
      by_cases c : form < 1
      · have cf : form.toNat < 1 := c
        have r := boundedProduct 3 (y*y) (show (3 : UInt64).toNat ≤ 3 from Nat.le_refl _) y2.2 (by decide)
        rw [ite_eq_left c, ite_eq_left cf, sum _ _ x2.2 r.2 (by decide), x2.1, r.1, y2.1]
        rfl
      · have cf : ¬form.toNat < 1 := c
        have l := boundedProduct 251001 (x*x)
          (show (251001 : UInt64).toNat ≤ 251001 from Nat.le_refl _) x2.2 (by decide)
        have r := boundedProduct 753424 (y*y)
          (show (753424 : UInt64).toNat ≤ 753424 from Nat.le_refl _) y2.2 (by decide)
        rw [ite_eq_right c, ite_eq_right cf, sum _ _ l.2 r.2 (by decide), l.1, r.1, x2.1, y2.1]
        rfl
    · have byy : ¬y.toNat < 9 := b
      rw [ite_eq_right b, ite_eq_right byy]
      rfl
  · have ax : ¬x.toNat < 15 := a
    rw [ite_eq_right a, ite_eq_right ax]
    rfl

def bound (form : Nat) : Nat := if form < 1 then 196 else 49000000

def metric (x y form : Nat) : Nat :=
  if form < 1 then x*x + 3*(y*y) else 251001*(x*x) + 753424*(y*y)

theorem sound (x y form : UInt64) (h : (squared x y form).toNat ≤ bound form.toNat) :
    metric x.toNat y.toNat form.toNat ≤ bound form.toNat := by
  have bad : ¬ 50000000 ≤ bound form.toNat := by
    unfold bound
    split <;> decide
  rw [toNatural] at h
  unfold value at h
  split at h
  · split at h
    · exact h
    · exact False.elim (bad h)
  · exact False.elim (bad h)

end Grid
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Enumerator

/- A natural-number version of the dual argument. The two arrays of the
   transform contain the positive and negative binomial terms. -/
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

def inner (f g : Nat → Nat) (n : Nat) : Nat :=
  total (fun i => f i * g i) n

theorem join (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total (fun i => f i + g i) n + (f n + g n) =
      total f n + f n + (total g n + g n)
    rw [ih, Pulse.shuffle]

theorem times (c : Nat) (f : Nat → Nat) (n : Nat) :
    c * total f n = total (fun i => c * f i) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Nat.mul_add _ _ _).trans (congrArg (fun u => u + c * f n) ih)

theorem agree (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have p := ih (fun i b => h i (Nat.lt_succ_of_lt b))
    exact (congrArg (fun u => u + f n) p).trans
      (congrArg (fun u => total g n + u) (h n (Nat.lt_succ_self _)))

theorem exchange (f : Nat → Nat → Nat) (m n : Nat) :
    total (fun i => total (f i) n) m =
      total (fun j => total (fun i => f i j) m) n := by
  induction n with
  | zero =>
    change total (fun _ => 0) m = 0
    induction m with
    | zero => rfl
    | succ m ih => exact ih
  | succ n ih =>
    exact (join (fun i => total (f i) n) (fun i => f i n) m).trans
      (congrArg (fun u => u + total (fun i => f i n) m) ih)

theorem group (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem adjoint (n : Nat) (f g : Nat → Nat) (k : Nat → Nat → Nat) :
    inner f (fun i => inner g (k i) n) n =
      inner g (fun j => inner f (fun i => k i j) n) n := by
  let t (i j : Nat) := f i * (g j * k i j)
  have pre := agree n (fun i => f i * inner g (k i) n)
    (fun i => total (t i) n) (fun _ _ => times _ _ _)
  have post := agree n (fun j => g j * inner f (fun i => k i j) n)
    (fun j => total (fun i => t i j) n) (by
      intro j _
      unfold inner
      rw [times]
      apply agree
      intro i _
      unfold t
      rw [← group, ← group, Nat.mul_comm (g j)])
  exact pre.trans ((exchange t n n).trans post.symm)

theorem strict (n : Nat) (f g : Nat → Nat) (origin : f 0 < g 0)
    (other : ∀ i, i ≤ n → f i ≤ g i) : total f (n+1) < total g (n+1) := by
  induction n with
  | zero =>
    change 0 + f 0 < 0 + g 0
    exact Nat.add_lt_add_left origin _
  | succ n ih =>
    have h := ih (fun i b => other i (Nat.le.step b))
    exact Nat.add_lt_add_of_lt_of_le h (other (n+1) (Nat.le_refl _))

def transform (k : Nat → Nat → Nat) (a : Nat → Nat) (m j : Nat) : Nat :=
  inner a (fun i => k i j) m

def dualValue (k : Nat → Nat → Nat) (w : Nat → Nat) (m i : Nat) : Nat :=
  inner w (k i) m

theorem excluded (n d s threshold : Nat) (a w : Nat → Nat)
    (p q : Nat → Nat → Nat) (identity : a 0 = 1)
    (support : ∀ j, d ≤ j → w j = 0)
    (mac : ∀ j, j < d → transform p a (n+1) j = transform q a (n+1) j + s * a j)
    (gap : dualValue q w (n+1) 0 + threshold * w 0 < dualValue p w (n+1) 0)
    (slack : ∀ i, i ≤ n →
      dualValue q w (n+1) i + threshold * w i ≤ dualValue p w (n+1) i) :
    threshold < s := by
  let m := n+1
  let lo (i : Nat) := a i * (dualValue q w m i + s * w i)
  let hi (i : Nat) := a i * dualValue p w m i
  let extra (i : Nat) := a i * (s * w i)
  have component (j : Nat) : w j * transform p a m j =
      w j * transform q a m j + extra j := by
    unfold extra
    cases Nat.lt_or_ge j d with
    | inl lt =>
      have h := mac j lt
      change transform p a m j = _ at h
      rw [h, Nat.mul_add]
      have r : w j * (s * a j) = a j * (s * w j) := by
        rw [← group, Nat.mul_comm (w j) s, Nat.mul_comm (s * w j)]
      rw [r]
    | inr ge => rw [support j ge, Nat.zero_mul, Nat.zero_mul, Nat.mul_zero, Nat.mul_zero]
  have equality : total hi m = total lo m := by
    have e := agree m lo (fun i => a i * dualValue q w m i + extra i)
      (fun _ _ => Nat.mul_add _ _ _)
    have l := agree m (fun j => w j * transform p a m j)
      (fun j => w j * transform q a m j + extra j) (fun j _ => component j)
    exact (adjoint m a w p).trans (l.trans
      ((join (fun j => w j * transform q a m j) extra m).trans
        ((congrArg (fun u => u + total extra m) (adjoint m a w q).symm).trans
          ((join (fun i => a i * dualValue q w m i) extra m).symm.trans e.symm))))
  apply Nat.lt_of_not_ge
  intro small
  have tight (i : Nat) := Nat.mul_le_mul_right (w i) small
  have first : lo 0 < hi 0 := by
    unfold lo hi
    rw [identity,Nat.one_mul,Nat.one_mul]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_refl _) (tight 0)) gap
  have rest (i : Nat) (b : i ≤ n) : lo i ≤ hi i :=
    Nat.mul_le_mul_left _ (Nat.le_trans
      (Nat.add_le_add (Nat.le_refl _) (tight i)) (slack i b))
  have ne := strict n lo hi first rest
  exact Nat.lt_irrefl _ (equality ▸ ne : total lo m < total lo m)

theorem patches (n k : Nat) (outside : Nat → Nat)
    (clean : ∀ i, i < 144 → k ≤ outside i)
    (count : total outside 144 = n * 136) : k * 144 ≤ n * 136 := by
  have t (r : Nat) (h : r ≤ 144) : k * r ≤ total outside r := by
    induction r with
    | zero => exact Nat.le_refl _
    | succ r ih =>
      rw [Nat.mul_succ]
      exact Nat.add_le_add (ih (Nat.le_of_lt h)) (clean r h)
  exact count ▸ t 144 (Nat.le_refl _)

end Enumerator
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Symplectic

open Letter

/- An entry 3q, 3q+1 or 3q+2 is X, Z or Y at q. Repetitions are
   permitted. A shortest expression is the physical Pauli weight. -/
abbrev Word := Nat → Letter
abbrev Row := List Nat

def label (t : Nat) : Letter :=
  if t % 3 = 0 then x else if t % 3 = 1 then z else y

def singleton (t q : Nat) : Letter :=
  if t / 3 = q then label t else one

def read : Row → Word
  | [] => fun _ => one
  | t::ts => fun q => (singleton t q).fuse (read ts q)

def test : Row → Word → Bool
  | [], _ => false
  | t::ts, v => Bool.xor ((label t).pair (v (t / 3))) (test ts v)

def legal (n : Nat) : Row → Prop
  | [] => True
  | t::ts => t < 3*n ∧ legal n ts

def normal (S : Row → Prop) (v : Word) : Prop :=
  ∀ r, S r → test r v = false

inductive InSpan (S : Row → Prop) : Word → Prop where
  | empty : InSpan S (fun _ => one)
  | next {r : Row} {w : Word} : S r → InSpan S w →
      InSpan S (fun i => (read r i).fuse (w i))
  | agree {a b : Word} : InSpan S a → (∀ i, a i = b i) → InSpan S b

variable {S : Row → Prop}

theorem point (u v : Nat) :
    (label u).pair (singleton v (u / 3)) = (label v).pair (singleton u (v / 3)) := by
  unfold singleton
  by_cases e : v / 3 = u / 3
  · rw [ite_eq_left e, ite_eq_left e.symm]
    cases label u <;> cases label v <;> rfl
  · rw [ite_eq_right e, ite_eq_right (fun h => e h.symm)]
    cases label u <;> cases label v <;> rfl

theorem distribute (a b c : Letter) :
    a.pair (b.fuse c) = Bool.xor (a.pair b) (a.pair c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bilinear (r : Row) (u v : Word) :
    test r (fun i => (u i).fuse (v i)) = Bool.xor (test r u) (test r v) := by
  induction r with
  | nil => rfl
  | cons t ts ih =>
    rw [test, distribute, ih, test, test]
    generalize (label t).pair (u (t/3)) = a
    generalize (label t).pair (v (t/3)) = b
    cases a <;> cases b <;> cases test ts u <;> cases test ts v <;> rfl

theorem zero (r : Row) : test r (fun _ => one) = false := by
  induction r with
  | nil => rfl
  | cons t ts ih =>
    rw [test, ih]
    cases label t <;> rfl

theorem leaf (r : Row) (t : Nat) : test r (singleton t) = (label t).pair (read r (t/3)) := by
  induction r with
  | nil =>
    rw [read, test]
    cases label t <;> rfl
  | cons u us ih => rw [test, ih, point u t, read, distribute]

theorem symmetric (r s : Row) : test r (read s) = test s (read r) := by
  induction r with
  | nil => exact (zero s).symm
  | cons t ts ih =>
    change _ = test s (fun i => (singleton t i).fuse (read ts i))
    rw [test, ih, bilinear, leaf]

theorem vanishes (u : Row) (v : Word) (hu : normal S (read u)) (hv : InSpan S v) :
    test u v = false := by
  induction hv with
  | empty => exact zero _
  | next h _ ih => rw [bilinear, symmetric, hu _ h, ih]; rfl
  | @agree a b _ eq ih =>
    have e (w : Row) : test w b = test w a := by
      induction w with
      | nil => rfl
      | cons t ts h => rw [test, test, eq, h]
    exact (e u).trans ih

def excludes (S : Row → Prop) (n d : Nat) : Prop :=
  ∀ r : Row, legal n r → normal S (read r) → r.length < d → InSpan S (read r)

def exactDistance (S : Row → Prop) (n d : Nat) : Prop :=
  (∃ r : Row, legal n r ∧ normal S (read r) ∧ ¬InSpan S (read r) ∧ r.length = d) ∧
  (∀ r : Row, legal n r → normal S (read r) → ¬InSpan S (read r) → d ≤ r.length)

theorem exactOfPair (n d : Nat) (upper dual : Row)
    (low : excludes S n d) (fits : legal n upper) (wt : upper.length = d)
    (a : normal S (read upper)) (b : normal S (read dual))
    (crossing : test upper (read dual) = true) : exactDistance S n d := by
  have outside : ¬InSpan S (read upper) := by
    intro inRows
    have contra := (symmetric upper dual).trans (vanishes _ _ b inRows)
    cases crossing.symm.trans contra
  exact ⟨⟨upper,fits,a,outside,wt⟩,
    fun r hr hn h => Nat.le_of_not_gt (fun hw => h (low r hr hn hw))⟩

end Symplectic
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Symplectic

open Pulse

def send (b : Bool) : UInt64 := if b then 1 else 0

def series (v : Word) : Row → Nat → UInt64
  | [] => fun _ => 0
  | t::ts => fun i =>
    match i with
    | 0 => send ((label t).pair (v (t / 3)))
    | k+1 => series v ts k

def checked (r : Row) (v : Word) : Bool :=
  flag (trace bitStep 0 (series v r) r.length)

theorem first {A I : Type} (f : A → I → A) (s : A) (input : Nat → I) (n : Nat) :
    trace f s input (n+1) =
      trace f (f s (input 0)) (fun j => input (j+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun u => f u (input (n+1))) ih

theorem linearTrace (s : Bool) (v : Word) (r : Row) :
    trace parity s (series v r) r.length = Bool.xor s (test r v) := by
  induction r generalizing s with
  | nil => cases s <;> rfl
  | cons t ts ih =>
    rw [List.length_cons, first]
    change trace parity (parity s (send _)) (series v ts) ts.length = _
    rw [ih, test]
    generalize (label t).pair (v (t/3)) = a
    cases s <;> cases a <;> cases test ts v <;> rfl

theorem checkRule (r : Row) (v : Word) : checked r v = test r v := by
  unfold checked
  rw [bitTruth, linearTrace]
  cases test r v <;> rfl

theorem packedRule (r : Row) (v : Word) (state : Nat → Bool) (x : UInt64)
    (start : x.toNat = pack state 64) :
    (trace step x (series v r) r.length).toNat =
      pack (trace columns state (series v r) r.length) 64 ∧
    ∀ i, trace columns state (series v r) r.length i = Bool.xor (state i) (test r v) := by
  have t := allColumns state x start (series v r) r.length
  exact ⟨t.1,fun i => (t.2 i).trans (linearTrace _ _ _)⟩

def commutes (S : Row → Prop) : Prop :=
  ∀ r, S r → normal S (read r)

theorem checkRows (S : Row → Prop)
    (h : ∀ r, S r → ∀ s, S s → checked s (read r) = false) : commutes S :=
  fun r hr s hs => (checkRule _ _).symm.trans (h r hr s hs)

end Symplectic
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Symplectic

open Letter

/- An incidence column lists the rows with X and Z bits at one site.
   A Y entry belongs to both lists. Positions in a fork alternate
   between its two children, starting on the left. -/
inductive Sheet where
  | leaf (xs zs : List Nat)
  | fork (left right : Sheet)

namespace Sheet

def atSite : Sheet → Nat → List Nat × List Nat
  | leaf xs zs => fun q => if q = 0 then (xs,zs) else ([],[])
  | fork l r => fun q =>
    if q % 2 = 0 then atSite l (q / 2) else atSite r (q / 2)

def hit (i j : Nat) : Bool := if i = j then true else false

def count (i : Nat) : List Nat → Bool
  | [] => false
  | h::t => Bool.xor (hit i h) (count i t)

theorem concat (i : Nat) (a b : List Nat) :
    count i (a ++ b) = Bool.xor (count i a) (count i b) := by
  induction a with
  | nil =>
    change count i b = Bool.xor false (count i b)
    cases count i b <;> rfl
  | cons u us ih =>
    change Bool.xor (hit i u) (count i (us ++ b)) =
      Bool.xor (Bool.xor (hit i u) (count i us)) (count i b)
    rw [ih]
    cases hit i u <;> cases count i us <;> cases count i b <;> rfl

def check (A : Sheet) (i : Nat) : Word :=
  fun q => bits (count i (A.atSite q).1) (count i (A.atSite q).2)

def incidence (A : Sheet) (m : Nat) (r : Row) : Prop :=
  ∃ i, i < m ∧ ∀ q, read r q = A.check i q

def contribution (a : Letter) (c : List Nat × List Nat) : List Nat :=
  (if a.bitX then c.2 else []) ++ (if a.bitZ then c.1 else [])

theorem single (a : Letter) (xs zs : List Nat) (i : Nat) :
    a.pair (bits (count i xs) (count i zs)) =
      count i (contribution a (xs,zs)) := by
  unfold contribution
  rw [concat]
  cases a
  · change _ = Bool.xor false false
    cases count i xs <;> cases count i zs <;> rfl
  · change _ = Bool.xor (count i zs) false
    cases count i xs <;> cases count i zs <;> rfl
  · change _ = Bool.xor false (count i xs)
    cases count i xs <;> cases count i zs <;> rfl
  · change _ = Bool.xor (count i zs) (count i xs)
    cases count i xs <;> cases count i zs <;> rfl

def collect (A : Sheet) : Row → List Nat
  | [] => []
  | t::ts => contribution (label t) (A.atSite (t / 3)) ++ collect A ts

theorem accumulated (A : Sheet) (i : Nat) (r : Row) :
    test r (A.check i) = count i (A.collect r) := by
  induction r with
  | nil => rfl
  | cons t ts ih =>
    rw [test,collect,concat,ih]
    exact congrArg (fun u => Bool.xor u (count i (A.collect ts)))
      (single _ (A.atSite (t / 3)).1 (A.atSite (t / 3)).2 i)

def dropMate (a : Nat) : List Nat → Option (List Nat)
  | [] => none
  | h::t =>
    if a = h then some t else
      match dropMate a t with
      | none => none
      | some rest => some (h::rest)

theorem remove (a i : Nat) (x y : List Nat) (h : dropMate a x = some y) :
    count i x = Bool.xor (hit i a) (count i y) := by
  induction x generalizing y with
  | nil => cases h
  | cons b xs ih =>
    rw [dropMate] at h
    split at h
    · rename_i e
      cases e
      cases h
      rfl
    · split at h
      · cases h
      · rename_i ys eq
        cases h
        rw [count,count,ih ys eq]
        cases hit i a <;> cases hit i b <;> cases count i ys <;> rfl

def balanced : Nat → List Nat → Bool
  | 0 => fun l => match l with
    | [] => true
    | _::_ => false
  | t+1 => fun l =>
    match l with
    | [] => true
    | a::xs => match dropMate a xs with
      | none => false
      | some ys => balanced t ys

theorem even (t i : Nat) (l : List Nat) (h : balanced t l = true) :
    count i l = false := by
  induction t generalizing l with
  | zero => cases l <;> first | rfl | cases h
  | succ t ih =>
    cases l with
    | nil => rfl
    | cons a xs =>
      rw [balanced] at h
      cases r : dropMate a xs with
      | none =>
        change (match dropMate a xs with | none => false | some ys => balanced t ys) = true at h
        rw [r] at h
        cases h
      | some ys =>
        change (match dropMate a xs with | none => false | some ys => balanced t ys) = true at h
        rw [r] at h
        rw [count,remove a i xs ys r,ih ys h]
        cases hit i a <;> rfl

theorem passes (A : Sheet) (m t : Nat) (w : Row) (h : balanced t (A.collect w) = true) :
    normal (A.incidence m) (read w) := by
  intro r hr
  obtain ⟨i,_,same⟩ := hr
  have eq (s : Row) : test s (read r) = test s (A.check i) := by
    induction s with
    | nil => rfl
    | cons a as ih => rw [test,test,same,ih]
  exact (symmetric r w).trans ((eq w).trans ((accumulated A i w).trans (even t i _ h)))

theorem exact (A : Sheet) (m n d : Nat) (w u : Row)
    (a : balanced 128 (A.collect w) = true) (b : balanced 128 (A.collect u) = true)
    (valid : legal n w) (weight : w.length = d) (odd : test w (read u) = true)
    (low : excludes (A.incidence m) n d) : exactDistance (A.incidence m) n d :=
  exactOfPair _ _ _ _ low valid weight (A.passes m _ _ a) (A.passes m _ _ b) odd

end Sheet
end Symplectic
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Symplectic

def selection (b : Nat → Row) (r : Nat) (x : Row) : Prop :=
  ∃ i, i < r ∧ x = b i

def covers (S : Row → Prop) (b : Nat → Row) (r : Nat) : Prop :=
  (∀ i, i < r → InSpan S (read (b i))) ∧
  ∀ x, S x → InSpan (selection b r) (read x)

def basisSize (S : Row → Prop) (r : Nat) : Prop :=
  ∃ b, covers S b r ∧ ∀ i, i < r → ¬InSpan (selection b i) (read (b i))

/- The ith pivot probe evaluates to one on the ith selected row and
   to zero on every earlier row. The original and selected rows are
   required to span each other. -/
def pivots (S : Row → Prop) (r : Nat) : Prop :=
  ∃ b t : Nat → Row, covers S b r ∧
    ∀ i, i < r → checked (b i) (read (t i)) = true ∧
      ∀ j, j < i → checked (b j) (read (t i)) = false

theorem dimension (S : Row → Prop) (r : Nat) (h : pivots S r) : basisSize S r := by
  obtain ⟨b,t,cover,diagonal⟩ := h
  refine ⟨b,cover,?_⟩
  intro i hi dep
  have check := diagonal i hi
  have dual : normal (selection b i) (read (t i)) := by
    intro x hx
    obtain ⟨j,hj,e⟩ := hx
    cases e
    exact (checkRule _ _).symm.trans (check.2 j hj)
  have no := (checkRule _ _).trans ((symmetric _ _).trans (vanishes _ _ dual dep))
  cases (check.1.symm.trans no)

def physical (S : Row → Prop) (n k r : Nat) : Prop :=
  commutes S ∧ basisSize S r ∧ k + r = n

theorem dimensionRule (S : Row → Prop) (n k r : Nat)
    (orthogonal : ∀ a, S a → ∀ b, S b → checked b (read a) = false)
    (cert : pivots S r) (count : k + r = n) : physical S n k r :=
  ⟨checkRows S orthogonal,dimension S r cert,count⟩

end Symplectic
namespace Enumerator

def feasible (n d s threshold : Nat) : Prop :=
  ∃ (a w : Nat → Nat) (p q : Nat → Nat → Nat),
    a 0 = 1 ∧ (∀ j, d ≤ j → w j = 0) ∧
    (∀ j, j < d → transform p a (n+1) j = transform q a (n+1) j + s * a j) ∧
    dualValue q w (n+1) 0 + threshold * w 0 < dualValue p w (n+1) 0 ∧
    (∀ i, i ≤ n →
      dualValue q w (n+1) i + threshold * w i ≤ dualValue p w (n+1) i)

theorem strip {a b : Nat} (c : Nat) (h : a+c ≤ b+c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.le_of_succ_le_succ h)

theorem ceiling (n d k r e u : Nat) (c : k+r = n) (bound : u+(e+1) = n)
    (proof : feasible n d (2^r) (2^e)) : k ≤ u := by
  obtain ⟨a,w,p,q,h₁,h₂,h₃,h₄,h₅⟩ := proof
  have small := excluded _ _ _ _ a w p q h₁ h₂ h₃ h₄ h₅
  have large : e < r := Nat.lt_of_not_ge
    (fun h => Nat.not_le_of_gt small (Nat.pow_le_pow_right (by decide) h))
  have eq := Nat.add_le_add (Nat.le_refl k) (show e+1 ≤ r from large)
  exact strip (e+1) (Nat.le_trans eq (Nat.le_of_eq (c.trans bound.symm)))

end Enumerator
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Enumerator

/- Integer quaternary Krawtchouk columns. No subtraction of signed
   binomial terms is needed. -/
def binomial (n : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => binomial n j * (n-j) / (j+1)

def summand (n i j a : Nat) : Nat :=
  binomial i a * (binomial (n-i) (j-a) * 3^(j-a))

def positive (n i j : Nat) : Nat :=
  total (fun a => if a % 2 = 0 then summand n i j a else 0) (j+1)

def negative (n i j : Nat) : Nat :=
  total (fun a => if a % 2 = 0 then 0 else summand n i j a) (j+1)

def table : List Nat → Nat → Nat
  | [] => fun _ => 0
  | h::t => fun i =>
    match i with
    | 0 => h
    | j+1 => table t j

def coefficient (d : Nat) (w : List Nat) (j : Nat) : Nat :=
  if j < d then table w j else 0

def dualCertificate (n d e : Nat) (w : List Nat) : Prop :=
  let v := coefficient d w
  dualValue (negative n) v (n+1) 0 + 2^e * v 0 < dualValue (positive n) v (n+1) 0 ∧
  ∀ i, i ≤ n →
    dualValue (negative n) v (n+1) i + 2^e * v i ≤ dualValue (positive n) v (n+1) i

def identityBelow (n d r : Nat) (a : Nat → Nat) : Prop :=
  a 0 = 1 ∧ ∀ j, j < d →
    transform (positive n) a (n+1) j = transform (negative n) a (n+1) j + 2^r * a j

theorem kBound (n d e u : Nat) (w : List Nat) (tot : u+(e+1) = n)
    (cert : dualCertificate n d e w) (k r : Nat) (size : k+r = n)
    (a : Nat → Nat) (law : identityBelow n d r a) : k ≤ u := by
  have zero (j : Nat) (h : d ≤ j) : coefficient d w j = 0 :=
    ite_eq_right (Nat.not_lt_of_ge h)
  exact ceiling n d k r e u size tot
    ⟨a,coefficient d w,positive n,negative n,law.1,zero,law.2,cert.1,cert.2⟩

end Enumerator
namespace Grid

def unit (form : Nat) : Nat := if form < 1 then 4 else 1000000

def separate (x y : Nat) : Prop := 2 ≤ x ∨ 2 ≤ y ∨ (1 ≤ x ∧ 1 ≤ y)

theorem monotone {x y u v : Nat} (form : Nat) (a : x ≤ u) (b : y ≤ v) :
    metric x y form ≤ metric u v form := by
  have p := Nat.mul_le_mul a a
  have q := Nat.mul_le_mul b b
  unfold metric
  split
  · exact Nat.add_le_add p (Nat.mul_le_mul_left _ q)
  · exact Nat.add_le_add (Nat.mul_le_mul_left _ p) (Nat.mul_le_mul_left _ q)

theorem spacing (x y form : Nat) (h : separate x y) : unit form ≤ metric x y form := by
  cases h with
  | inl a =>
    apply Nat.le_trans _ (monotone form a (Nat.zero_le y))
    unfold unit metric
    split <;> decide
  | inr h =>
    cases h with
    | inl b =>
      apply Nat.le_trans _ (monotone form (Nat.zero_le x) b)
      unfold unit metric
      split <;> decide
    | inr z =>
      apply Nat.le_trans _ (monotone form z.1 z.2)
      unfold unit metric
      split <;> decide

theorem rational (x y : Nat) (h : x*x+3*(y*y) ≤ 172) :
    251001*(x*x)+753424*(y*y) ≤ 49000000 := by
  have e : 251142 * 3 = 753426 := rfl
  have a := Nat.mul_le_mul_left 251142 h
  rw [Nat.mul_add,← Enumerator.group 251142 3,e] at a
  have b := Nat.add_le_add
    (Nat.mul_le_mul_right (x*x) (show 251001 ≤ 251142 by decide))
    (Nat.mul_le_mul_right (y*y) (show 753424 ≤ 753426 by decide))
  exact Nat.le_trans b (Nat.le_trans a (by decide))

structure Layout where
  dx : Nat → Nat → UInt64
  dy : Nat → Nat → UInt64
  layer : Nat → Bool

def same (g : Layout) (i j : Nat) : Prop :=
  (g.dx i j).toNat = 0 ∧ (g.dy i j).toNat = 0

def validSites (n : Nat) (g : Layout) : Prop :=
  ∀ i, i < n → ∀ j, j < n → i ≠ j →
    (same g i j ∧ g.layer i ≠ g.layer j) ∨ separate (g.dx i j).toNat (g.dy i j).toNat

def nearby (n : Nat) (g : Layout) (form : UInt64) (edges : Nat → Nat → Prop) : Prop :=
  (∀ i, i < n → ∀ j, j < n → i ≠ j →
    (same g i j ∧ g.layer i ≠ g.layer j) ∨
      unit form.toNat ≤ metric (g.dx i j).toNat (g.dy i j).toNat form.toNat) ∧
  ∀ i j, edges i j →
    metric (g.dx i j).toNat (g.dy i j).toNat form.toNat ≤ bound form.toNat

theorem layout (n : Nat) (g : Layout) (form : UInt64) (edges : Nat → Nat → Prop)
    (sites : validSites n g)
    (rowTest : ∀ i j, edges i j →
      (squared (g.dx i j) (g.dy i j) form).toNat ≤ bound form.toNat) :
    nearby n g form edges := by
  constructor
  · intro i hi j hj ne
    cases sites i hi j hj ne with
    | inl pair => exact Or.inl pair
    | inr far => exact Or.inr (spacing _ _ _ far)
  · exact fun i j h => sound _ _ _ (rowTest i j h)

end Grid
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Index

theorem digits (m : Nat) (hm : 0 < m) (s t : Nat) (lt : t < s) :
    m * Nat.div.go m hm s t lt + Nat.modCore.go m hm s t lt = t := by
  induction s generalizing t with
  | zero => exact False.elim (Nat.not_lt_zero t lt)
  | succ s ih =>
    rw [Nat.div.go, Nat.modCore.go]
    split
    · rename_i h
      rw [Nat.mul_succ,Nat.add_right_comm,ih]
      exact Pulse.rebuild h
    · exact Nat.zero_add _

theorem expand (t m : Nat) (hm : 0 < m) :
    m * (t / m) + t % m = t := by
  have equ : t % m = Nat.modCore t m := by
    unfold Nat.modCore
    rw [dite_eq_left hm, Nat.modCore.go]
    cases t with
    | zero =>
      rw [dite_eq_right (Nat.not_le_of_gt hm)]
      rfl
    | succ t =>
      change (if m ≤ t+1 then Nat.modCore (t+1) m else t+1) = _
      by_cases good : m ≤ t+1
      · rw [ite_eq_left good]
        unfold Nat.modCore
        rw [dite_eq_left hm,Nat.modCore.go]
      · rw [ite_eq_right good,dite_eq_right good]
  rw [equ]
  change m * Nat.div t m + Nat.modCore t m = t
  unfold Nat.div Nat.modCore
  rw [dite_eq_left hm,dite_eq_left hm]
  exact digits _ _ _ _ _

theorem below {t q m : Nat} (hm : 0 < m) (h : t < m*q) : t/m < q := by
  apply Nat.lt_of_not_ge
  intro u
  have hi := Nat.le_trans (Nat.mul_le_mul_left m u)
    (Nat.le_add_right (m * (t/m)) (t%m))
  rw [expand _ _ hm] at hi
  exact Nat.not_le_of_gt h hi

theorem above {t q m : Nat} (hm : 0 < m) (h : m*q ≤ t) : q ≤ t/m := by
  apply Nat.le_of_not_gt
  intro u
  have hi := Nat.le_trans (Nat.mul_le_mul_left m u) h
  have lo : m * (t / m) + t%m < m * (t/m+1) := by
    rw [Nat.mul_succ]
    exact Nat.add_lt_add_left (Nat.mod_lt _ hm) _
  rw [expand _ _ hm] at lo
  exact Nat.not_le_of_gt lo hi

theorem decode (q j : Nat) (small : j < 3) :
    (3*q+j)/3 = q ∧ (3*q+j)%3 = j := by
  have right : 3*q + j < 3*(q+1) := by
    rw [Nat.mul_succ]
    exact Nat.add_lt_add_left small _
  have top := below (by decide : 0 < 3) right
  have bottom := above (by decide : 0 < 3) (Nat.le_add_right (3*q) j)
  have e := Nat.le_antisymm (Nat.le_of_succ_le_succ top) bottom
  have eq := expand (3*q+j) 3 (by decide)
  rw [e] at eq
  have both := (Nat.add_comm _ _).trans (eq.trans (Nat.add_comm _ _))
  exact ⟨e,Nat.le_antisymm (Enumerator.strip _ (Nat.le_of_eq both))
    (Enumerator.strip _ (Nat.le_of_eq both.symm))⟩

end Index
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Symplectic

open Letter

def put (q : Nat) (r : Row) : Letter → Row
  | one => r
  | x => (3*q)::r
  | z => (3*q+1)::r
  | y => (3*q+2)::r

theorem singleSite (q j : Nat) (h : j < 3) (i : Nat) :
    singleton (3*q+j) i = if q = i then label j else one := by
  have t := Index.decode q j h
  unfold singleton label
  rw [t.1,t.2,Grid.small h]

theorem writeAt (q : Nat) (w : Row) (a : Letter) (i : Nat) :
    read (put q w a) i = (if q = i then a else one).fuse (read w i) := by
  cases a with
  | one =>
    rw [put]
    by_cases h : q = i
    · rw [ite_eq_left h]
      cases read w i <;> rfl
    · rw [ite_eq_right h]
      cases read w i <;> rfl
  | x =>
    exact congrArg (fun u : Letter => u.fuse (read w i)) (singleSite q 0 (by decide) i)
  | z =>
    exact congrArg (fun u : Letter => u.fuse (read w i)) (singleSite q 1 (by decide) i)
  | y =>
    exact congrArg (fun u : Letter => u.fuse (read w i)) (singleSite q 2 (by decide) i)

theorem presentation (v : Word) (n : Nat) :
    ∃ r : Row, ∀ i, read r i = if i < n then v i else one := by
  induction n with
  | zero =>
    exact ⟨[],fun i => (ite_eq_right (Nat.not_lt_zero i)).symm⟩
  | succ n ih =>
    obtain ⟨r,h⟩ := ih
    refine ⟨put n r (v n),?_⟩
    intro i
    rw [writeAt,h]
    by_cases e : n = i
    · cases e
      rw [ite_eq_left rfl,ite_eq_right (Nat.lt_irrefl n),ite_eq_left (Nat.lt_succ_self n)]
      cases v n <;> rfl
    · rw [ite_eq_right e]
      by_cases a : i < n
      · rw [ite_eq_left a,ite_eq_left (Nat.lt_succ_of_lt a)]
        cases v i <;> rfl
      · have b : ¬ i < n+1 := fun l =>
          e (Nat.le_antisymm (Nat.le_of_not_gt a) (Nat.le_of_succ_le_succ l))
        rw [ite_eq_right a,ite_eq_right b]
        rfl

namespace Sheet

theorem finite (A : Sheet) : ∃ n : Nat, ∀ q, n ≤ q → A.atSite q = ([],[]) := by
  induction A with
  | leaf a b =>
    refine ⟨1,?_⟩
    intro q h
    exact ite_eq_right (fun k => Nat.not_succ_le_zero _ (k ▸ h))
  | fork l r hl hr =>
    obtain ⟨s,a⟩ := hl
    obtain ⟨t,b⟩ := hr
    refine ⟨2*(s+t),?_⟩
    intro q h
    have d := Index.above (by decide : 0 < 2) h
    change (if q%2 = 0 then l.atSite (q/2) else r.atSite (q/2)) = ([],[])
    split
    · exact a _ (Nat.le_trans (Nat.le_add_right _ _) d)
    · exact b _ (Nat.le_trans (Nat.le_add_left _ _) d)

theorem realize (A : Sheet) (i : Nat) : ∃ r : Row, ∀ q, read r q = A.check i q := by
  obtain ⟨n,h⟩ := finite A
  obtain ⟨r,b⟩ := presentation (A.check i) n
  refine ⟨r,?_⟩
  intro q
  rw [b]
  split
  · rfl
  · unfold check
    rw [h q (Nat.le_of_not_gt (by assumption))]
    rfl

theorem syndrome (A : Sheet) (m : Nat) (s : Row) :
    normal (A.incidence m) (read s) ↔ ∀ i, i < m → test s (A.check i) = false := by
  have same (r : Row) (i : Nat) (hr : ∀ q, read r q = A.check i q) (w : Row) :
      test w (read r) = test w (A.check i) := by
    induction w with
    | nil => rfl
    | cons a t ih => rw [test,test,hr,ih]
  constructor
  · intro hn i hi
    obtain ⟨r,hr⟩ := realize A i
    exact (same r i hr s).symm.trans ((symmetric s r).trans (hn r ⟨i,hi,hr⟩))
  · intro hn r h
    obtain ⟨i,hi,hr⟩ := h
    exact (symmetric r s).trans ((same r i hr s).trans (hn i hi))

end Sheet
end Symplectic
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Symplectic
namespace Sheet
open Letter

/- At every site two check rows carry X and Z respectively. This is
   an independent exclusion of all physical weight-one errors. -/

theorem parts {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | cases h

end Sheet
end Symplectic
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Symplectic

theorem joinLength (u v : Row) : (u ++ v).length = u.length + v.length := by
  induction u with
  | nil => exact (Nat.zero_add _).symm
  | cons a t ih =>
    change (t ++ v).length + 1 = t.length.succ + v.length
    rw [ih,Nat.succ_add]

theorem joinLegal (n : Nat) (u v : Row) (a : legal n u) (b : legal n v) :
    legal n (u ++ v) := by
  induction u with
  | nil => exact b
  | cons x t ih => exact ⟨a.1,ih a.2⟩

theorem concatenate (u v : Row) (x : Word) :
    test (u ++ v) x = Bool.xor (test u x) (test v x) := by
  induction u with
  | nil =>
    change test v x = Bool.xor false (test v x)
    cases test v x <;> rfl
  | cons a t ih =>
    change Bool.xor ((label a).pair (x (a/3))) (test (t ++ v) x) =
      Bool.xor (Bool.xor ((label a).pair (x (a/3))) (test t x)) (test v x)
    rw [ih]
    cases (label a).pair (x (a/3)) <;> cases test t x <;> cases test v x <;> rfl

theorem divide (n a b : Nat) (r : Row) (l : legal n r) (s : r.length ≤ a+b) :
    ∃ u v : Row, legal n u ∧ legal n v ∧ u.length ≤ a ∧ v.length ≤ b ∧ u ++ v = r := by
  induction a generalizing r with
  | zero =>
    rw [Nat.zero_add] at s
    exact ⟨[],r,True.intro,l,Nat.zero_le _,s,rfl⟩
  | succ a ih =>
    cases r with
    | nil => exact ⟨[],[],True.intro,True.intro,Nat.zero_le _,Nat.zero_le _,rfl⟩
    | cons h t =>
      rw [Nat.succ_add] at s
      obtain ⟨u,v,lu,lv,wu,wv,eq⟩ := ih t l.2 (Nat.le_of_succ_le_succ s)
      exact ⟨h::u,v,⟨l.1,lu⟩,lv,Nat.succ_le_succ wu,wv,congrArg (List.cons h) eq⟩

namespace Sheet

/- For odd target distance the two radii are equal. For even distance
   one radius is smaller by one. Products of equal-syndrome errors must
   be stabilizers. This includes degenerate error classes. -/
def sameCosets (A : Sheet) (m n a b : Nat) : Prop :=
  ∀ u v : Row, legal n u → legal n v → u.length ≤ a → v.length ≤ b →
    (∀ i, i < m → count i (A.collect u) = count i (A.collect v)) →
    InSpan (A.incidence m) (read (u ++ v))

theorem equality (A : Sheet) (m : Nat) (u v : Row) :
    normal (A.incidence m) (read (u ++ v)) ↔
      ∀ i, i < m → count i (A.collect u) = count i (A.collect v) := by
  have law (i : Nat) : test (u ++ v) (A.check i) =
      Bool.xor (count i (A.collect u)) (count i (A.collect v)) := by
    rw [concatenate,accumulated,accumulated]
  constructor
  · intro hn i hi
    have e := (law i).symm.trans ((syndrome _ _ _).mp hn i hi)
    have eq (x y : Bool) (z : Bool.xor x y = false) : x = y := by
      cases x <;> cases y <;> first | rfl | cases z
    exact eq _ _ e
  · intro h
    apply (syndrome _ _ _).mpr
    intro i hi
    rw [law,h i hi]
    cases count i (A.collect v) <;> rfl

theorem criterion (A : Sheet) (m n a b : Nat) :
    sameCosets A m n a b ↔ excludes (A.incidence m) n (a+b+1) := by
  constructor
  · intro h r l hn lt
    obtain ⟨u,v,lu,lv,s,t,e⟩ := divide n a b r l (Nat.le_of_succ_le_succ lt)
    cases e
    exact h u v lu lv s t ((equality _ _ _ _).mp hn)
  · intro h u v lu lv s t eq
    have small : (u ++ v).length ≤ a+b := by
      rw [joinLength]
      exact Nat.add_le_add s t
    exact h _ (joinLegal _ _ _ lu lv) ((equality _ _ _ _).mpr eq) (Nat.succ_le_succ small)

end Sheet
end Symplectic
end QldpcCongruentProof

namespace QldpcCongruentProof
open Symplectic Symplectic.Sheet

def edge (A : Sheet) (m i j : Nat) : Prop :=
  ∃ t, t < m ∧ A.check t i ≠ Letter.one ∧ A.check t j ≠ Letter.one

def assembly (A : Sheet) (m n k r : Nat) : Prop :=
  let S := A.incidence m
  (∀ a, S a → ∀ b, S b → checked b (read a) = false) →
    pivots S r → physical S n k r

def placement (A : Sheet) (m n : Nat) (form : UInt64) : Prop :=
  ∀ g : Grid.Layout, Grid.validSites n g →
    (∀ i j, edge A m i j →
      (Grid.squared (g.dx i j) (g.dy i j) form).toNat ≤ Grid.bound form.toNat) →
    Grid.nearby n g form (edge A m)

def dimensionBounds (n d e u g : Nat) (coeffs : List Nat) : Prop :=
  (Enumerator.dualCertificate n d e coeffs →
    ∀ k r, k+r = n → ∀ a, Enumerator.identityBelow n d r a → k ≤ u) ∧
  ∀ k, ∀ remaining : Nat → Nat, (∀ i, i < 144 → k ≤ remaining i) →
    Enumerator.total remaining 144 = n*136 → k ≤ g

/- The explicit Pauli pair and the exclusion below two are closed.
   The higher distance uses an equal-syndrome coset condition.
   Rank, placement and universal bounds list their separate inputs. -/
def statement (A : Sheet) (m n k r d a b e u g : Nat) (form : UInt64)
    (w t coeffs : List Nat) : Prop :=
  let S := A.incidence m
  (legal n w ∧ normal S (read w) ∧ ¬InSpan S (read w) ∧ w.length = d) ∧
  (legal n t ∧ normal S (read t) ∧ test w (read t) = true) ∧
  excludes S n 2 ∧ ¬excludes S n (d+1) ∧
  ((A.sameCosets m n a b ↔ excludes S n d) ∧ (A.sameCosets m n a b → exactDistance S n d)) ∧
  assembly A m n k r ∧ placement A m n form ∧ dimensionBounds n d e u g coeffs ∧
  128*n < 19*k*(d*d)

end QldpcCongruentProof

namespace QldpcCongruentProof

namespace Cyclic

abbrev Col := List Nat × List Nat

def baseAt : List Col → Nat → Col
  | [] => fun _ => ([],[])
  | c::cs => fun i =>
    match i with
    | 0 => c
    | j+1 => baseAt cs j

/- The number r stores a row group and its shift at column zero.
   The two lists have respective slopes one and z. A mirror has
   z = p-1, and an ordinary lift has z = 1. -/
def slide (p t : Nat) (r : Nat) : Nat := p*(r/p)+(r+t)%p

def moved (p t : Nat) : List Nat → List Nat
  | [] => []
  | r::rs => slide p t r :: moved p t rs

def lifted (p z : Nat) (cols : List Col) (q : Nat) : Col :=
  let c := baseAt cols (q/p)
  (moved p q c.1,moved p (z*q) c.2)

/- The tree gives random access to the columns and is finite even on
   malformed data. On a domain of length n we choose depth with 2^depth ≥ n. -/
def page (col : Nat → Col) (q : Nat) : Symplectic.Sheet :=
  .leaf (col q).1 (col q).2

def expand (col : Nat → Col) : Nat → Nat → Nat → Nat → Symplectic.Sheet
  | 0 => fun _ q _ => page col q
  | d+1 => fun n q s =>
    if n < 2 then page col q else
      .fork (expand col d ((n+1)/2) q (s+s)) (expand col d (n/2) (q+s) (s+s))

def array (p z : Nat) (cols : List Col) (n : Nat) :=
  expand (lifted p z cols) 10 n 0 1

end Cyclic
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Cyclic

def capacity : Nat → Nat
  | 0 => 1
  | d+1 => 2 * capacity d

theorem leafAt (C : Nat → Col) (q x s : Nat) (lt : q < 1) :
    (page C x).atSite q = C (x+q*s) := by
  have e : q = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ lt)
  rw [e,Nat.zero_mul]
  rfl

theorem lookup (C : Nat → Col) (d n x s q : Nat) (size : n ≤ capacity d) (lt : q < n) :
    (expand C d n x s).atSite q = C (x+q*s) := by
  induction d generalizing n x s q with
  | zero => exact leafAt C _ _ _ (Nat.lt_of_lt_of_le lt size)
  | succ d ih =>
    change (if n < 2 then page C x else Symplectic.Sheet.fork
      (expand C d ((n+1)/2) x (s+s)) (expand C d (n/2) (x+s) (s+s))).atSite q = _
    split
    · exact leafAt _ _ _ _ (Nat.lt_of_lt_of_le lt (Nat.le_of_succ_le_succ (by assumption)))
    · have h : n ≤ 2*capacity d := size
      have a : (n+1)/2 ≤ capacity d :=
        Nat.le_of_succ_le_succ (Index.below (by decide : 0 < 2)
          (show n+1 < 2*(capacity d+1) by rw [Nat.mul_succ]; exact Nat.succ_le_succ (Nat.succ_le_succ h)))
      have b : n/2 ≤ capacity d :=
        Nat.le_of_succ_le_succ (Index.below (by decide : 0 < 2)
          (show n < 2*(capacity d+1) by rw [Nat.mul_succ]; exact Nat.le_trans (Nat.succ_le_succ h) (Nat.le_succ _)))
      have eq := Index.expand q 2 (by decide)
      have scale : (q/2)*(s+s) = 2*(q/2)*s := by
        rw [Nat.mul_add,Enumerator.group,Nat.two_mul]
      change (if q%2 = 0 then (expand C d ((n+1)/2) x (s+s)).atSite (q/2)
        else (expand C d (n/2) (x+s) (s+s)).atSite (q/2)) = _
      by_cases even : q%2 = 0
      · rw [even] at eq
        have le : 2*(q/2+1) ≤ n+1 := by
          rw [Nat.mul_succ]
          exact Nat.succ_le_succ (Nat.lt_of_le_of_lt (Nat.le_of_eq eq) lt)
        rw [ite_eq_left even,ih _ _ _ _ a (Index.above (by decide : 0 < 2) le),scale]
        exact congrArg (fun t => C (x+t*s)) eq
      · have some : 1 ≤ q%2 :=
          Nat.succ_le_of_lt (Nat.lt_of_not_ge (fun z => even (Nat.eq_zero_of_le_zero z)))
        have one : q%2 = 1 :=
          Nat.le_antisymm (Nat.le_of_succ_le_succ (Nat.mod_lt q (by decide : 0 < 2))) some
        rw [one] at eq
        have le : 2*(q/2+1) ≤ n := by
          rw [Nat.mul_succ]
          exact Nat.lt_of_le_of_lt (Nat.le_of_eq eq) lt
        rw [ite_eq_right even,ih _ _ _ _ b (Index.above (by decide : 0 < 2) le),scale]
        rw [Nat.add_right_comm, Nat.add_assoc, ← Nat.succ_mul]
        exact congrArg (fun t => C (x+t*s)) eq

theorem address (C : Nat → Col) (n q : Nat) (h : n ≤ 1024) (hq : q < n) :
    (expand C 10 n 0 1).atSite q = C q := by
  rw [lookup C 10 n 0 1 q h hq, Nat.zero_add,Nat.mul_one]

end Cyclic
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Cyclic
open Symplectic Symplectic.Sheet

/- The leading incidence needs only its band, not the current
   translate within it. These tests are made once per orbit. -/
def apart (p i : Nat) : List Nat → Bool
  | [] => true
  | h::t => if i = h/p then false else apart p i t

def singled (m p : Nat) (other : List Nat) : List Nat → Bool
  | [] => false
  | h::t => if p*(h/p+1) ≤ m then apart p (h/p) (t ++ other) else false

def marked (m p : Nat) (a : Col) : Bool :=
  singled m p [] a.1 && singled m p a.1 a.2

def compact (m p : Nat) : List Col → Bool
  | [] => true
  | h::t => marked m p h && compact m p t

theorem point (m p : Nat) (C : List Col) (h : compact m p C = true)
    (i : Nat) (lt : i < C.length) : marked m p (baseAt C i) = true := by
  induction C generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ lt)
  | cons c cs ih =>
    rw [compact] at h
    cases i with
    | zero => exact (parts h).1
    | succ i => exact ih (parts h).2 i (Nat.le_of_succ_le_succ lt)

theorem band (p t r : Nat) (hp : 0 < p) :
    slide p t r < p*(r/p+1) ∧ (slide p t r)/p = r/p := by
  have up : slide p t r < p*(r/p+1) := by
    rw [Nat.mul_succ]
    exact Nat.add_lt_add_left (Nat.mod_lt _ hp) _
  exact ⟨up,Nat.le_antisymm (Nat.le_of_succ_le_succ (Index.below hp up))
    (Index.above hp (Nat.le_add_right _ _))⟩

theorem splitApart (p i : Nat) (a b : List Nat) (h : apart p i (a ++ b) = true) :
    apart p i a = true ∧ apart p i b = true := by
  induction a with
  | nil => exact ⟨rfl,h⟩
  | cons x xs ih =>
    change (if i = x/p then false else apart p i (xs ++ b)) = true at h
    split at h
    · cases h
    · have r := ih h
      rw [apart,ite_eq_right (by assumption)]
      exact ⟨r.1,r.2⟩

theorem absent (p i t : Nat) (hp : 0 < p) (a : List Nat)
    (h : apart p (i/p) a = true) : count i (moved p t a) = false := by
  induction a with
  | nil => rfl
  | cons r rs ih =>
    rw [apart] at h
    split at h
    · cases h
    · rename_i e
      have neq : i ≠ slide p t r := by
        intro same
        exact e ((congrArg (fun u => u/p) same).trans (band _ _ _ hp).2)
      rw [moved,count,ih h]
      unfold hit
      rw [ite_eq_right neq]
      rfl

theorem selected (m p u v : Nat) (hp : 0 < p) (a b : List Nat)
    (h : singled m p b a = true) :
    ∃ i, i < m ∧ count i (moved p u a) = true ∧ count i (moved p v b) = false := by
  cases a with
  | nil => cases h
  | cons r rs =>
    rw [singled] at h
    split at h
    · rename_i lt
      have z := band p u r hp
      rw [← z.2] at h
      obtain ⟨s,t⟩ := splitApart _ _ _ _ h
      refine ⟨_,Nat.lt_of_lt_of_le z.1 lt,?_,absent _ _ _ hp _ t⟩
      rw [moved,count,absent _ _ _ hp _ s]
      have id : hit (slide p u r) (slide p u r) = true := ite_eq_left rfl
      rw [id]
      rfl
    · cases h

end Cyclic
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Cyclic
open Letter Symplectic Symplectic.Sheet

def splits (A : Sheet) (m q : Nat) : Prop :=
  (∃ i, i < m ∧ (A.check i q).bitX = true) ∧ (∃ j, j < m ∧ A.check j q = z)

theorem liftMark (m p z' u : Nat) (hp : 0 < p) (a : Col)
    (h : marked m p a = true) :
    let b := moved p u a.1
    let c := moved p (z'*u) a.2
    (∃ i, i < m ∧ (bits (count i b) (count i c)).bitX = true) ∧
      (∃ j, j < m ∧ bits (count j b) (count j c) = z) := by
  obtain ⟨i,hi,xi,_⟩ := selected m p u 0 hp _ _ (parts h).1
  obtain ⟨j,hj,zj,xj⟩ := selected m p (z'*u) u hp _ _ (parts h).2
  refine ⟨⟨i,hi,?_⟩,j,hj,?_⟩
  · rw [xi]
    cases count i (moved p (z'*u) a.2) <;> rfl
  · rw [xj,zj]
    rfl

theorem singles (m n : Nat) (A : Sheet) (h : ∀ q, q < n → splits A m q) :
    excludes (A.incidence m) n 2 := by
  intro r valid hn lt
  cases r with
  | nil => exact InSpan.empty
  | cons a t =>
    cases t with
    | cons h t =>
      exact False.elim (Nat.not_lt_zero _
        (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ lt)))
    | nil =>
      obtain ⟨⟨i,hi,xi⟩,j,hj,zj⟩ := h (a/3) (Index.below (by decide : 0 < 3) valid.1)
      have p := (syndrome A m [a]).mp hn
      have b := p i hi
      have c := p j hj
      rw [test] at b
      rw [test,zj] at c
      unfold label at b c
      split at c
      · cases c
      · rename_i h
        rw [ite_eq_right h] at b
        split at c
        · rw [ite_eq_left (by assumption)] at b
          cases k : A.check i (a/3) <;> rw [k] at xi b <;> cases xi <;> cases b
        · cases c

theorem orbit (m n p z' : Nat) (cols : List Col) (hp : 0 < p)
    (size : n = p*cols.length) (cap : n ≤ 1024) (good : compact m p cols = true) :
    excludes ((array p z' cols n).incidence m) n 2 := by
  apply singles
  intro q hq
  have within : q/p < cols.length := Index.below hp (size ▸ hq)
  have f := liftMark m p z' q hp _ (point _ _ _ good _ within)
  unfold splits check array
  rw [address _ _ _ cap hq]
  exact f

end Cyclic
end QldpcCongruentProof

namespace QldpcCongruentProof
open Symplectic Symplectic.Sheet

theorem confirmed (A : Sheet) (m n k r d a b e u g : Nat) (form : UInt64)
    (w t coeffs : List Nat)
    (support : excludes (A.incidence m) n 2)
    (first : balanced 128 (collect A w) = true)
    (second : balanced 128 (collect A t) = true)
    (good : legal n w) (other : legal n t) (wt : w.length = d)
    (cross : test w (read t) = true)
    (size : k+r = n) (radii : a+b+1 = d) (sum : u+(e+1) = n)
    (rounding : n*136 < (g+1)*144) (score : 128*n < 19*k*(d*d)) :
    statement A m n k r d a b e u g form w t coeffs := by
  have x := A.passes m _ _ first
  have y := A.passes m _ _ second
  have outside : ¬InSpan (A.incidence m) (read w) := by
    intro dep
    cases cross.symm.trans ((symmetric w t).trans (vanishes _ _ y dep))
  refine ⟨⟨good,x,outside,wt⟩,⟨other,y,cross⟩,support,?_,?_,?_,?_,?_,score⟩
  · intro more
    exact outside (more w good x (Nat.succ_le_succ (Nat.le_of_eq wt)))
  · have c := criterion A m n a b
    rw [radii] at c
    exact ⟨c,fun h => Sheet.exact _ _ _ _ _ _ first second good wt cross (c.mp h)⟩
  · exact fun orthogonal basis => dimensionRule _ _ _ _ orthogonal basis size
  · exact fun g => Grid.layout n g form (edge A m)
  · refine ⟨Enumerator.kBound n d e u coeffs sum,?_⟩
    intro k remaining clean count
    apply Nat.le_of_not_gt
    intro big
    have low := Nat.mul_le_mul_right 144 big
    exact Nat.not_le_of_gt rounding
      (Nat.le_trans low (Enumerator.patches _ _ _ clean count))

end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Q200K25D11

open Symplectic Symplectic.Sheet

def upper : Row := [12,63,163,214,239,252,290,297,379,401,423]
def partner : Row := [10,64,108,160,204,214,270,348,384,417,438,444,495,558]
def factors : List Nat := [621438082171,20679196444,10616233534,621034684,219266044,13953274,3750782,206822,43862,1512,252]

def columns : List Cyclic.Col := [
  ([0,50,100], [25,55,150]),
  ([25,105,125], [50,149]),
  ([0,75], [25,121,131]),
  ([0,25,155], [75,150]),
  ([50,104,163], [92,112,125]),
  ([75,158], [67,99]),
  ([25,82,138], [18,149,150]),
  ([0,107], [43,14,55])]

def checks : Sheet := Cyclic.array 25 24 columns 200

theorem visible : excludes (checks.incidence 175) 200 2 :=
  Cyclic.orbit 175 200 25 24 columns (by decide) rfl (by decide) rfl

theorem leftClosed : balanced 128 (collect checks upper) = true := by rfl
theorem rightClosed : balanced 128 (collect checks partner) = true := by rfl

theorem witness : legal 200 upper := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem companion : legal 200 partner := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem crossing : test upper (read partner) = true := by rfl

theorem record :
    statement checks 175 200 25 175 11 5 5 39 160 188 1 upper partner factors :=
  confirmed checks 175 200 25 175 11 5 5 39 160 188 1 upper partner factors
    visible leftClosed rightClosed witness companion rfl crossing rfl rfl rfl (by decide) (by decide)

end Q200K25D11

namespace Q208K27D12

open Symplectic Symplectic.Sheet

def upper : Row := [0,73,94,152,316,385,391,526,534,537,560,598]
def partner : Row := [21,31,90,121,181,199,228,274,295,344,442,451,558,589]
def factors : List Nat := [757297808437,24232512964,12427918834,699729844,246516916,15110314,4050782,215222,45542,1512,252]

def columns : List Cyclic.Col := [
  ([0,26], [131,1,43]),
  ([26,52], [17,61,177]),
  ([52,78], [129,90,174]),
  ([0,99], [69,103,153]),
  ([0,104], [103,124,131]),
  ([130,156], [27,96,147]),
  ([0,108,176], [27,124,153]),
  ([26,72,165], [109,61,157])]

def checks : Sheet := Cyclic.array 26 25 columns 208

theorem visible : excludes (checks.incidence 182) 208 2 :=
  Cyclic.orbit 182 208 26 25 columns (by decide) rfl (by decide) rfl

theorem leftClosed : balanced 128 (collect checks upper) = true := by rfl
theorem rightClosed : balanced 128 (collect checks partner) = true := by rfl

theorem witness : legal 208 upper := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem companion : legal 208 partner := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem crossing : test upper (read partner) = true := by rfl

theorem record :
    statement checks 182 208 27 181 12 5 6 39 168 196 1 upper partner factors :=
  confirmed checks 182 208 27 181 12 5 6 39 168 196 1 upper partner factors
    visible leftClosed rightClosed witness companion rfl crossing rfl rfl rfl (by decide) (by decide)

end Q208K27D12

namespace Q216K24D13

open Symplectic Symplectic.Sheet

def upper : Row := [24,106,125,244,315,318,458,487,527,532,576,603,610]
def partner : Row := [25,97,132,207,240,279,282,313,349,351,357,387,422,448,641,645]
def factors : List Nat := [96789521616355,3579098467960,1844951060548,124309474066,44458157206,3448188766,951705406,71096382,15796158,966168,174048,6468,924]

def columns : List Cyclic.Col := [
  ([0,24], [73,25,169]),
  ([24,144], [1,97,148]),
  ([24,92,175], [66,73,148]),
  ([72,120,156], [109,127]),
  ([0,48,116], [169,65]),
  ([0,25,133], [65,96,128]),
  ([0,95], [128,145,177]),
  ([72,119,176], [1,62,109]),
  ([24,69,154], [129,169])]

def checks : Sheet := Cyclic.array 24 23 columns 216

theorem visible : excludes (checks.incidence 192) 216 2 :=
  Cyclic.orbit 192 216 24 23 columns (by decide) rfl (by decide) rfl

theorem leftClosed : balanced 128 (collect checks upper) = true := by rfl
theorem rightClosed : balanced 128 (collect checks partner) = true := by rfl

theorem witness : legal 216 upper := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem companion : legal 216 partner := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem crossing : test upper (read partner) = true := by rfl

theorem record :
    statement checks 192 216 24 192 13 6 6 46 169 204 1 upper partner factors :=
  confirmed checks 192 216 24 192 13 6 6 46 169 204 1 upper partner factors
    visible leftClosed rightClosed witness companion rfl crossing rfl rfl rfl (by decide) (by decide)

end Q216K24D13

namespace Q216K28D12

open Symplectic Symplectic.Sheet

def upper : Row := [9,55,73,137,184,205,290,298,321,414,427,477]
def partner : Row := [2,10,19,82,91,138,164,172,202,228,262,286,324,496]
def factors : List Nat := [32211886211640,1141745162175,515525265054,34567975269,10131386904,795092664,167456144,12796112,1926512,122682,11172,462]

def columns : List Cyclic.Col := [
  ([0,27], [135,0,33]),
  ([27,54], [6,59,187]),
  ([54,81], [121,103,163]),
  ([0,97], [60,94,147]),
  ([0,108], [94,121,135]),
  ([135,162], [27,82,145]),
  ([0,123,187], [27,121,147]),
  ([27,79,185], [123,59,162])]

def checks : Sheet := Cyclic.array 27 26 columns 216

theorem visible : excludes (checks.incidence 189) 216 2 :=
  Cyclic.orbit 189 216 27 26 columns (by decide) rfl (by decide) rfl

theorem leftClosed : balanced 128 (collect checks upper) = true := by rfl
theorem rightClosed : balanced 128 (collect checks partner) = true := by rfl

theorem witness : legal 216 upper := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem companion : legal 216 partner := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem crossing : test upper (read partner) = true := by rfl

theorem record :
    statement checks 189 216 28 188 12 5 6 41 174 204 1 upper partner factors :=
  confirmed checks 189 216 28 188 12 5 6 41 174 204 1 upper partner factors
    visible leftClosed rightClosed witness companion rfl crossing rfl rfl rfl (by decide) (by decide)

end Q216K28D12

namespace Q225K25D13

open Symplectic Symplectic.Sheet

def upper : Row := [3,15,46,142,162,286,315,321,430,477,497,505,658]
def partner : Row := [22,40,108,112,168,255,261,264,312,322,387,390,396,418,491,612,615]
def factors : List Nat := [61976684823818,2200256600306,1132820382029,73362012917,26165728067,1952712482,536912960,38623788,8546916,503496,90426,3234,462]

def columns : List Cyclic.Col := [
  ([0,25], [75,45,175]),
  ([45,150], [0,100,169]),
  ([25,92,189], [50,75,164]),
  ([75,125,171], [104,141]),
  ([0,64,112], [175,51]),
  ([0,49,133], [51,121,135]),
  ([0,81], [135,150,183]),
  ([75,121,183], [0,67,104]),
  ([25,50,153], [134,175])]

def checks : Sheet := Cyclic.array 25 24 columns 225

theorem visible : excludes (checks.incidence 200) 225 2 :=
  Cyclic.orbit 200 225 25 24 columns (by decide) rfl (by decide) rfl

theorem leftClosed : balanced 128 (collect checks upper) = true := by rfl
theorem rightClosed : balanced 128 (collect checks partner) = true := by rfl

theorem witness : legal 225 upper := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem companion : legal 225 partner := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem crossing : test upper (read partner) = true := by rfl

theorem record :
    statement checks 200 225 25 200 13 6 6 46 178 212 1 upper partner factors :=
  confirmed checks 200 225 25 200 13 6 6 46 178 212 1 upper partner factors
    visible leftClosed rightClosed witness companion rfl crossing rfl rfl rfl (by decide) (by decide)

end Q225K25D13

namespace Q243K27D13

open Symplectic Symplectic.Sheet

def upper : Row := [3,7,88,161,331,345,354,396,532,561,605,647,651]
def partner : Row := [96,136,225,279,333,372,378,413,493,507,582,586,646,664,678,704]
def factors : List Nat := [197551110985804,6494580803440,3336621626872,200501725384,71164685188,4937667310,1348488118,90315414,19842270,1088640,194460,6468,924]

def columns : List Cyclic.Col := [
  ([0,27], [81,27,189]),
  ([27,162], [0,108,187]),
  ([27,107,204], [66,81,187]),
  ([81,135,181], [116,147]),
  ([0,54,134], [189,63]),
  ([0,30,146], [63,132,150]),
  ([0,105], [150,162,207]),
  ([81,132,207], [0,65,116]),
  ([27,56,175], [153,189])]

def checks : Sheet := Cyclic.array 27 26 columns 243

theorem visible : excludes (checks.incidence 216) 243 2 :=
  Cyclic.orbit 216 243 27 26 columns (by decide) rfl (by decide) rfl

theorem leftClosed : balanced 128 (collect checks upper) = true := by rfl
theorem rightClosed : balanced 128 (collect checks partner) = true := by rfl

theorem witness : legal 243 upper := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem companion : legal 243 partner := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem crossing : test upper (read partner) = true := by rfl

theorem record :
    statement checks 216 243 27 216 13 6 6 47 195 229 1 upper partner factors :=
  confirmed checks 216 243 27 216 13 6 6 47 195 229 1 upper partner factors
    visible leftClosed rightClosed witness companion rfl crossing rfl rfl rfl (by decide) (by decide)

end Q243K27D13

end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Q216K26D12

open Symplectic Symplectic.Sheet

def upper : Row := [0,18,60,93,120,150,210,246,270,438,444,474]
def partner : Row := [4,169,184,277,313,328,442,445,484,520,529,556]
def factors : List Nat := [32211886211640,1141745162175,515525265054,34567975269,10131386904,795092664,167456144,12796112,1926512,122682,11172,462]

def columns : List Cyclic.Col := [
  ([24,36,60], [132,180]),
  ([0,48], [96,108,190]),
  ([36,72], [109,156,168]),
  ([48,70], [144,171,190]),
  ([0,46,84], [119,190]),
  ([24,51,88], [111,120]),
  ([0,51,62], [120,148,174]),
  ([24,46,65], [132,159,178]),
  ([0,12,83], [102,108,120]),
  ([36,88], [120,132,161]),
  ([0,17,92], [96,148]),
  ([12,63,79], [142,175]),
  ([48,76,88], [144,161]),
  ([12,86], [102,142,180]),
  ([12,24], [120,155,180]),
  ([24,58,75], [106,155,159]),
  ([36,62,83], [120,134,156]),
  ([0,23,32], [102,119,174])]

def checks : Sheet := Cyclic.array 12 1 columns 216

theorem visible : excludes (checks.incidence 192) 216 2 :=
  Cyclic.orbit 192 216 12 1 columns (by decide) rfl (by decide) rfl

theorem leftClosed : balanced 128 (collect checks upper) = true := by rfl
theorem rightClosed : balanced 128 (collect checks partner) = true := by rfl

theorem witness : legal 216 upper := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem companion : legal 216 partner := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem crossing : test upper (read partner) = true := by rfl

theorem record :
    statement checks 192 216 26 190 12 5 6 41 174 204 1 upper partner factors :=
  confirmed checks 192 216 26 190 12 5 6 41 174 204 1 upper partner factors
    visible leftClosed rightClosed witness companion rfl crossing rfl rfl rfl (by decide) (by decide)

end Q216K26D12

namespace Q234K28D12

open Symplectic Symplectic.Sheet

def upper : Row := [66,102,183,207,225,228,246,345,402,435,648,672]
def partner : Row := [22,133,190,313,331,346,391,445,463,484,508,682]
def factors : List Nat := [52321051787628,1712043361344,770817167436,47837277111,13923037776,1014403956,211399280,15041978,2235128,132888,11928,462]

def columns : List Cyclic.Col := [
  ([26,39,65], [143,195]),
  ([0,52], [104,117,204]),
  ([39,78], [120,169,182]),
  ([52,74], [156,188,204]),
  ([0,48,91], [129,204]),
  ([26,63,103], [128,130]),
  ([0,63,73], [130,168,186]),
  ([26,42,71], [143,178,185]),
  ([0,13,88], [110,117,130]),
  ([39,92], [132,143,175]),
  ([0,19,102], [104,168]),
  ([13,74,83], [146,187]),
  ([52,81,103], [156,173]),
  ([13,95], [110,146,195]),
  ([13,26], [130,162,195]),
  ([26,57,87], [109,162,178]),
  ([39,75,90], [132,153,169]),
  ([0,25,27], [110,129,186])]

def checks : Sheet := Cyclic.array 13 1 columns 234

theorem visible : excludes (checks.incidence 208) 234 2 :=
  Cyclic.orbit 208 234 13 1 columns (by decide) rfl (by decide) rfl

theorem leftClosed : balanced 128 (collect checks upper) = true := by rfl
theorem rightClosed : balanced 128 (collect checks partner) = true := by rfl

theorem witness : legal 234 upper := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem companion : legal 234 partner := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem crossing : test upper (read partner) = true := by rfl

theorem record :
    statement checks 208 234 28 206 12 5 6 42 191 221 1 upper partner factors :=
  confirmed checks 208 234 28 206 12 5 6 42 191 221 1 upper partner factors
    visible leftClosed rightClosed witness companion rfl crossing rfl rfl rfl (by decide) (by decide)

end Q234K28D12

namespace Q216K36D14

open Symplectic Symplectic.Sheet

def upper : Row := [84,126,156,201,207,213,300,345,375,417,423,429,516,591]
def partner : Row := [25,97,262,322,325,340,349,379,388,430,457,532,556,604]
def factors : List Nat := [20326722717323160,845744279308605,392698269122220,31390547602860,9740002259664,935546947704,217533057264,21290751664,3819694704,339953922,45314472,3232152,266112,12012]

def columns : List Cyclic.Col := [
  ([36,54,72], [126,144,162]),
  ([36,68,87], [126,158,177]),
  ([18,66,80], [108,158,175]),
  ([18,59,79], [108,151,174]),
  ([0,64,86], [90,157,179]),
  ([0,63,78], [90,156,171]),
  ([0,18,36], [105,125,129]),
  ([0,19,38], [105,108,131]),
  ([0,33,48,72], [102,119,129,171]),
  ([0,22,53,80], [102,108,134,179]),
  ([0,35,49,59], [103,119,131,157]),
  ([0,23,52,58], [103,125,134,156])]

def checks : Sheet := Cyclic.array 18 1 columns 216

theorem visible : excludes (checks.incidence 180) 216 2 :=
  Cyclic.orbit 180 216 18 1 columns (by decide) rfl (by decide) rfl

theorem leftClosed : balanced 128 (collect checks upper) = true := by rfl
theorem rightClosed : balanced 128 (collect checks partner) = true := by rfl

theorem witness : legal 216 upper := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem companion : legal 216 partner := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem crossing : test upper (read partner) = true := by rfl

theorem record :
    statement checks 180 216 36 180 14 6 7 48 167 204 0 upper partner factors :=
  confirmed checks 180 216 36 180 14 6 7 48 167 204 0 upper partner factors
    visible leftClosed rightClosed witness companion rfl crossing rfl rfl rfl (by decide) (by decide)

end Q216K36D14

namespace Q252K42D14

open Symplectic Symplectic.Sheet

def upper : Row := [66,126,132,135,195,249,276,279,291,339,342,387,594,714]
def partner : Row := [1,124,127,163,172,226,238,241,262,319,379,442,508,514]
def factors : List Nat := [4326181031967372,154319368759497,71214554751372,4907993814756,1500080849208,125070664023,28415617668,2430009068,423368652,33108669,4269444,268884,21384,858]

def columns : List Cyclic.Col := [
  ([42,63,84], [147,168,189]),
  ([42,69,104], [147,174,209]),
  ([21,68,87], [126,176,208]),
  ([21,67,91], [126,175,191]),
  ([0,76,96], [105,187,200]),
  ([0,79,101], [105,169,205]),
  ([0,21,42], [115,143,147]),
  ([0,37,60], [115,138,165]),
  ([0,35,59,104], [108,139,147,205]),
  ([0,34,53,99], [108,138,162,200]),
  ([0,32,61,81], [110,139,165,187]),
  ([0,36,58,63], [110,143,162,169])]

def checks : Sheet := Cyclic.array 21 1 columns 252

theorem visible : excludes (checks.incidence 210) 252 2 :=
  Cyclic.orbit 210 252 21 1 columns (by decide) rfl (by decide) rfl

theorem leftClosed : balanced 128 (collect checks upper) = true := by rfl
theorem rightClosed : balanced 128 (collect checks partner) = true := by rfl

theorem witness : legal 252 upper := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem companion : legal 252 partner := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem crossing : test upper (read partner) = true := by rfl

theorem record :
    statement checks 210 252 42 210 14 6 7 49 202 238 0 upper partner factors :=
  confirmed checks 210 252 42 210 14 6 7 49 202 238 0 upper partner factors
    visible leftClosed rightClosed witness companion rfl crossing rfl rfl rfl (by decide) (by decide)

end Q252K42D14

namespace Q264K44D14

open Symplectic Symplectic.Sheet

def upper : Row := [24,93,102,168,234,255,270,282,390,423,546,612,633,765]
def partner : Row := [13,46,112,157,166,223,232,235,304,334,391,400,655,766]
def factors : List Nat := [84171404441707176,2866167388207353,1320440448026748,87005413826652,26482161259056,2114962465440,477439253904,39181471504,6770943312,508956210,65026920,3941784,310464,12012]

def columns : List Cyclic.Col := [
  ([44,66,88], [154,176,198]),
  ([44,84,94], [154,194,204]),
  ([22,81,99], [132,195,201]),
  ([22,69,95], [132,183,219]),
  ([0,76,101], [110,179,204]),
  ([0,79,108], [110,182,211]),
  ([0,22,44], [129,149,157]),
  ([0,40,58], [129,145,171]),
  ([0,36,51,97], [121,134,157,211]),
  ([0,25,50,90], [121,145,156,204]),
  ([0,28,47,83], [117,134,171,179]),
  ([0,43,54,86], [117,149,156,182])]

def checks : Sheet := Cyclic.array 22 1 columns 264

theorem visible : excludes (checks.incidence 220) 264 2 :=
  Cyclic.orbit 220 264 22 1 columns (by decide) rfl (by decide) rfl

theorem leftClosed : balanced 128 (collect checks upper) = true := by rfl
theorem rightClosed : balanced 128 (collect checks partner) = true := by rfl

theorem witness : legal 264 upper := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem companion : legal 264 partner := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem crossing : test upper (read partner) = true := by rfl

theorem record :
    statement checks 220 264 44 220 14 6 7 50 213 249 1 upper partner factors :=
  confirmed checks 220 264 44 220 14 6 7 50 213 249 1 upper partner factors
    visible leftClosed rightClosed witness companion rfl crossing rfl rfl rfl (by decide) (by decide)

end Q264K44D14

namespace Q288K48D16

open Symplectic Symplectic.Sheet

def upper : Row := [15,87,153,168,225,264,288,336,342,408,441,513,633,687,720,792]
def partner : Row := [34,70,88,91,223,256,289,370,466,481,505,514,610,631,697,703]
def factors : List Nat := [2346878503461265632,84114378410221017,39437270250095862,2773004195200887,872495958658860,75928601520909,18114037106274,1670775298539,316504045064,28094896881,4231095822,331494207,37725732,2330757,165594,6435]

def columns : List Cyclic.Col := [
  ([48,72,96], [168,192,216]),
  ([48,90,110], [168,210,230]),
  ([24,92,108], [144,197,232]),
  ([24,94,103], [144,199,227]),
  ([0,94,108], [120,208,227]),
  ([0,91,116], [120,205,235]),
  ([0,24,48], [141,157,179]),
  ([0,40,51], [141,149,182]),
  ([0,32,53,97], [125,162,179,235]),
  ([0,43,59,113], [125,149,185,227]),
  ([0,35,64,86], [136,162,182,208]),
  ([0,30,67,83], [136,157,185,205])]

def checks : Sheet := Cyclic.array 24 1 columns 288

theorem visible : excludes (checks.incidence 240) 288 2 :=
  Cyclic.orbit 240 288 24 1 columns (by decide) rfl (by decide) rfl

theorem leftClosed : balanced 128 (collect checks upper) = true := by rfl
theorem rightClosed : balanced 128 (collect checks partner) = true := by rfl

theorem witness : legal 288 upper := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem companion : legal 288 partner := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem crossing : test upper (read partner) = true := by rfl

theorem record :
    statement checks 240 288 48 240 16 7 8 57 230 272 0 upper partner factors :=
  confirmed checks 240 288 48 240 16 7 8 57 230 272 0 upper partner factors
    visible leftClosed rightClosed witness companion rfl crossing rfl rfl rfl (by decide) (by decide)

end Q288K48D16

end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Wing
open Letter Symplectic Symplectic.Sheet

/- The second block of the joined construction. There are twelve
   row bands of length 24, starting after the first 448 rows. -/
def row (h t : Nat) := 448 + (24*(h%12) + t%24)

theorem inside (h t : Nat) : row h t < 738 := by
  have a : 24*(h%12+1) ≤ 24*12 := Nat.mul_le_mul_left 24 (Nat.mod_lt h (by decide : 0 < 12))
  rw [Nat.mul_succ] at a
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt t (by decide : 0 < 24)) _) a) 448)
    (by decide : 448+24*12 ≤ 738)

theorem source (h t : Nat) : (row h t - 448)/24 = h%12 := by
  have e : row h t - 448 = 24*(h%12)+t%24 := by
    unfold row
    rw [Nat.add_comm 448,Pulse.strip]
  rw [e]
  have hi : 24*(h%12)+t%24 < 24*(h%12+1) := by
    rw [Nat.mul_succ]
    exact Nat.add_lt_add_left (Nat.mod_lt _ (by decide : 0 < 24)) _
  exact Nat.le_antisymm (Nat.le_of_succ_le_succ (Index.below (by decide : 0 < 24) hi))
    (Index.above (by decide : 0 < 24) (Nat.le_add_right _ _))

def diff (a b : Nat) : Bool := if a%12 = b%12 then false else true

theorem miss {a b : Nat} (h : diff a b = true) (t u : Nat) : hit (row a t) (row b u) = false := by
  unfold diff at h
  split at h
  · cases h
  · rename_i e
    unfold hit
    apply ite_eq_right
    intro eq
    exact e ((source a t).symm.trans ((congrArg (fun r => (r-448)/24) eq).trans (source b u)))

def clear (h r : Nat) : Bool := diff r h && (diff r (h+1) && diff r (h+2))
def clean (h r : Nat) : Bool :=
  (diff h (h+1) && diff h (h+2)) &&
    (if clear h r then diff r (r+1) && diff r (r+5)
     else clear h (r+5) && (diff (r+5) (r+1) && diff (r+5) r))

def all (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && all f n

theorem each (f : Nat → Bool) (n i : Nat) (ok : all f n = true) (lt : i < n) :
    f i = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    rw [all] at ok
    cases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ lt) with
    | inl smaller => exact ih (parts ok).2 smaller
    | inr e => cases e; exact (parts ok).1

theorem distinct (h r : Nat) (hh : h < 12) (hr : r < 12) : clean h r = true :=
  each (clean h) 12 r (each (fun v => all (clean v) 12) 12 h rfl hh) hr

def signals (m : Nat) (c : Cyclic.Col) : Prop :=
  (∃ i, i < m ∧ (bits (count i c.1) (count i c.2)).bitX = true) ∧
  (∃ j, j < m ∧ bits (count j c.1) (count j c.2) = z)

def first (h t : Nat) := [row h t,row (h+1) (7*t+7),row (h+2) (t+2)]
def second (h r u : Nat) :=
  let a := row r u
  let b := row (r+1) (u+8)
  let c := row (r+5) (u+22+12*(r%2))
  if clear h r then [a,b,c] else [c,b,a]

theorem front (a b c t u v : Nat) (h : (diff a b && diff a c) = true) :
    count (row a t) [row a t,row b u,row c v] = true := by
  have e : hit (row a t) (row a t) = true := ite_eq_left rfl
  rw [count,count,count,e,miss (parts h).1,miss (parts h).2]
  rfl

theorem outside (h r u t : Nat) (ok : clear h r = true) :
    count (row r u) (first h t) = false := by
  have x := parts ok
  have y := parts x.2
  rw [first,count,count,count,miss x.1,miss y.1,miss y.2]
  rfl

theorem independent (h r t u : Nat) (hh : h < 12) (hr : r < 12) :
    signals 738 (first h t,second h r u) := by
  have good := parts (distinct _ _ hh hr)
  constructor
  · refine ⟨_,inside h t,?_⟩
    change (bits (count _ (first h t)) (count _ (second h r u))).bitX = true
    rw [first,front _ _ _ _ _ _ good.1]
    cases count (row h t) (second h r u) <;> rfl
  · have g := good.2
    change ∃ j, j < 738 ∧ bits (count j (first h t)) (count j (second h r u)) = z
    unfold second
    split at g
    · rename_i e
      refine ⟨_,inside r u,?_⟩
      rw [ite_eq_left e,front _ _ _ _ _ _ g,outside _ _ _ _ e]
      rfl
    · rename_i e
      refine ⟨_,inside (r+5) (u+22+12*(r%2)),?_⟩
      rw [ite_eq_right e,front _ _ _ _ _ _ (parts g).2,outside _ _ _ _ (parts g).1]
      rfl

def affine (i : Nat) : Cyclic.Col :=
  let h := (i/24)%12
  let t := i%24
  let r := (3*h+8*t)%12
  let u := (8*h+6*(h%2)+15*t)%24
  (first h t,second h r u)

theorem marked (i : Nat) : signals 738 (affine i) :=
  independent _ _ _ _ (Nat.mod_lt _ (by decide : 0 < 12)) (Nat.mod_lt _ (by decide : 0 < 12))

end Wing
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Q802K80D16

open Symplectic Symplectic.Sheet

def upper : Row := [60,81,180,252,327,330,348,447,543,561,618,639,681,843,1395,1524]
def partner : Row := [91,166,448,637,700,712,853,892,904,955,973,1099,1234,1288,1336,1501]
def factors : List Nat := [90471244620371747296,1052423869785478096,531465280310568496,11809087309346170,4032742573671466,109420772335204,28372775457424,800270166784,167174527088,4338158904,754105032,15512772,2281092,27456,3432]

def columns : List Cyclic.Col := [
  ([0,96,160], [352,384]),
  ([128,167], [224,320,391]),
  ([64,117], [288,352,416]),
  ([64,128,192], [288,331]),
  ([32,135], [231,256,447]),
  ([0,32,200], [256,352]),
  ([32,64,159], [330,352,390]),
  ([96,138,171], [259,298,363]),
  ([0,128,213], [320,440]),
  ([96,200], [224,352,427]),
  ([64,176,209], [233,390]),
  ([0,170], [297,384,440]),
  ([0,56,127], [255,297]),
  ([0,86], [255,256,320]),
  ([32,95,177], [265,330,447]),
  ([32,102,209], [265,305,390])]

def inner : List Cyclic.Col := [
  ([15,39,110,582,601,632,736], [238,15,39,110,312,450,632,640,737]),
  ([15,39,110,736], [450,632,640,737]),
  ([582,601,632,736], [15,39,110,238,312,737]),
  ([736], [737])]

def qubit (q : Nat) : Cyclic.Col :=
  if q < 511 then Cyclic.lifted 32 1 columns (if q < 399 then q else q+1)
  else if q < 798 then Wing.affine (if q < 645 then q-511 else q-510)
  else Cyclic.baseAt inner (q-798)

def checks : Sheet := Cyclic.expand qubit 10 802 0 1

theorem interior (q : Nat) (lt : q < 512) :
    Wing.signals 738 (Cyclic.lifted 32 1 columns q) :=
  Cyclic.liftMark 738 32 1 q (by decide) _
    (Cyclic.point 738 32 columns rfl _ (Index.below (by decide : 0 < 32) lt))

theorem idle (a : List Nat) : Cyclic.moved 1 0 a = a := by
  induction a with
  | nil => rfl
  | cons u us ih =>
    have e : Cyclic.slide 1 0 u = u := Index.expand u 1 (by decide)
    rw [Cyclic.moved,e,ih]

theorem last (q : Nat) (lt : q < 4) :
    Wing.signals 738 (Cyclic.baseAt inner q) := by
  have good := Cyclic.point 738 1 inner rfl q lt
  have marked := Cyclic.liftMark 738 1 1 0 (by decide) _ good
  let c := Cyclic.baseAt inner q
  change Wing.signals 738 (Cyclic.moved 1 0 c.1,Cyclic.moved 1 0 c.2) at marked
  rw [idle,idle] at marked
  exact marked

theorem visible : excludes (checks.incidence 738) 802 2 := by
  apply Cyclic.singles
  intro q hq
  have f : Wing.signals 738 (qubit q) := by
    unfold qubit
    split
    · rename_i h
      split
      · exact interior _ (Nat.lt_of_lt_of_le h (by decide))
      · exact interior _ (Nat.succ_le_succ h)
    · split
      · exact Wing.marked _
      · rename_i h
        have le := Nat.le_of_not_gt h
        have a := Pulse.rebuild le
        have l : q-798+798 < 4+798 := Nat.lt_of_le_of_lt (Nat.le_of_eq a) hq
        have b : q-798+1+798 ≤ 4+798 := by
          rw [Nat.add_right_comm]
          exact l
        exact last _ (Enumerator.strip _ b)
  unfold Cyclic.splits check checks
  rw [Cyclic.address _ _ _ (by decide) hq]
  exact f

theorem leftClosed : balanced 128 (collect checks upper) = true := by rfl
theorem rightClosed : balanced 128 (collect checks partner) = true := by rfl

theorem witness : legal 802 upper := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem companion : legal 802 partner := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem crossing : test upper (read partner) = true := by rfl

theorem record :
    statement checks 738 802 80 722 16 7 8 66 735 757 0 upper partner factors :=
  confirmed checks 738 802 80 722 16 7 8 66 735 757 0 upper partner factors
    visible leftClosed rightClosed witness companion rfl crossing rfl rfl rfl (by decide) (by decide)

end Q802K80D16

end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Q234K26D14

open Symplectic Symplectic.Sheet

def upper : Row := [7,16,68,76,81,154,288,313,366,380,406,466,475,678]
def partner : Row := [4,82,118,151,195,255,292,301,346,394,440,502,517,526,570]
def factors : List Nat := [157193287000660,5366261721808,2759789184832,172041306886,61206456466,4401392932,1205955604,83653920,18442536,1047816,187656,6468,924]

def columns : List Cyclic.Col := [
  ([0,26], [79,27,183]),
  ([26,156], [1,105,156]),
  ([26,82,194], [67,79,156]),
  ([78,130,161], [126,145]),
  ([0,52,108], [183,70]),
  ([0,49,148], [70,108,142]),
  ([0,81], [142,157,192]),
  ([78,107,191], [1,71,126]),
  ([26,53,167], [139,183])]

def checks : Sheet := Cyclic.array 26 25 columns 234

theorem visible : excludes (checks.incidence 208) 234 2 :=
  Cyclic.orbit 208 234 26 25 columns (by decide) rfl (by decide) rfl

theorem leftClosed : balanced 128 (collect checks upper) = true := by rfl
theorem rightClosed : balanced 128 (collect checks partner) = true := by rfl

theorem witness : legal 234 upper := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem companion : legal 234 partner := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem crossing : test upper (read partner) = true := by rfl

theorem record :
    statement checks 208 234 26 208 14 6 7 47 186 221 1 upper partner factors :=
  confirmed checks 208 234 26 208 14 6 7 47 186 221 1 upper partner factors
    visible leftClosed rightClosed witness companion rfl crossing rfl rfl rfl (by decide) (by decide)

end Q234K26D14

end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Rate

/- N surviving qubits, r independent checks, t total weight, s saved
   weight. The hypotheses here are the counting inequalities after
   removing one-site stabilizers and choosing a lightest basis. -/
theorem sumScale (a b n : Nat) : (a+b)*n = a*n + b*n := by
  rw [Nat.mul_comm,Nat.mul_add,Nat.mul_comm n a,Nat.mul_comm n b]

end Rate
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Rate

theorem dimension {n k r a b u : Nat} (mass : a*n ≤ (a+b)*r)
    (size : k+r = n) (target : b*n < (a+b)*(u+1)) : k ≤ u := by
  have raw := Nat.add_le_add (Nat.le_refl ((a+b)*k)) mass
  rw [← Nat.mul_add,size,sumScale a b n,Nat.add_comm (a*n)] at raw
  apply Nat.le_of_not_gt
  intro small
  have total := Nat.le_trans (Nat.mul_le_mul_left (a+b) small)
    (Enumerator.strip (a*n) raw)
  exact Nat.not_le_of_gt target total

end Rate
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Rate

/- Two different nonidentity letters on a matched site provide both
   syndrome bits on their incident rows. -/
def flip (u v : Letter) (o t : Bool) : Letter :=
  (if o then v else Letter.one).fuse (if t then u else Letter.one)

theorem repair (u v : Letter) (diff : u.pair v = true) (o t : Bool) :
    (flip u v o t).pair u = o ∧ (flip u v o t).pair v = t := by
  cases u <;> cases v <;> cases diff <;> cases o <;> cases t <;> exact ⟨rfl,rfl⟩

/- The loss at one site is the reduction in the weight budget of the
   basis obtained by including its short stabilizer. The three exceptional
   degrees are 2, 3 and 4. Every other case follows from disjointness. -/
def credit (s p a : Nat) : Prop :=
  2 ≤ s ∧ p+p ≤ s ∧ (s = 2 → 2 ≤ a) ∧
  (s = 3 → p = 1 → 1 ≤ a) ∧ (s = 4 → p = 2 → 1 ≤ a)

theorem allowance {s p a : Nat} (h : credit s p a) : 3+p ≤ s+a := by
  obtain ⟨vis,dis,d₂,d₃,d₄⟩ := h
  by_cases enough : 3+p ≤ s
  · exact Nat.le_trans enough (Nat.le_add_right _ _)
  have short : s < 3+p := Nat.lt_of_not_ge enough
  cases p with
  | zero =>
    have e : s = 2 := Nat.le_antisymm (Nat.le_of_succ_le_succ short) vis
    exact Nat.le_trans (by decide : 3 ≤ 2+2) (Nat.add_le_add vis (d₂ e))
  | succ p =>
    cases p with
    | zero =>
      by_cases eq : s = 2
      · exact (Nat.add_le_add vis (d₂ eq) : 2+2 ≤ s+a)
      have lo : 3 ≤ s := Nat.lt_of_le_of_ne vis (fun t => eq t.symm)
      have e : s = 3 := Nat.le_antisymm (Nat.le_of_succ_le_succ short) lo
      exact Nat.add_le_add lo (d₃ e rfl)
    | succ p =>
      cases p with
      | zero =>
        have e : s = 4 := Nat.le_antisymm (Nat.le_of_succ_le_succ short) dis
        exact (Nat.add_le_add dis (d₄ e rfl) : 4+1 ≤ s+a)
      | succ p =>
        exact False.elim (enough (Nat.le_trans
          (Nat.add_le_add (Nat.le_add_left 3 p) (Nat.le_refl (p+3))) dis))

theorem summed (m : Nat) (s p a : Nat → Nat)
    (localBound : ∀ i, i < m → credit (s i) (p i) (a i)) :
    3*m + Enumerator.total p m ≤ Enumerator.total s m + Enumerator.total a m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    have h := ih (fun i hi => localBound i (Nat.lt_succ_of_lt hi))
    have z := Nat.add_le_add h (allowance (localBound m (Nat.lt_succ_self _)))
    rw [Pulse.shuffle, Pulse.shuffle (Enumerator.total s m)] at z
    rw [Nat.mul_succ,Enumerator.total,Enumerator.total,Enumerator.total]
    exact z

/- There are g disjoint degree-two sites and m remaining sites.
   Each matched pair must anticommute again outside the matching.
   The final budget accounts for simultaneous independent repairs. -/
def account (n w bound : Nat) : Prop :=
  ∀ N k r g m : Nat, ∀ s p a : Nat → Nat,
    N ≤ n → k+r = N → m+g = N →
    g ≤ Enumerator.total p m →
    (∀ i, i < m → credit (s i) (p i) (a i)) →
    Enumerator.total s m + Enumerator.total a m + 2*g ≤ w*r → k ≤ bound

theorem matchingCap (n w u b : Nat) (parts : w = 3+b) (round : b*n < (3+b)*(u+1)) :
    account n w u := by
  intro N k r g m s p a active size length paired bound budget
  have mass : 3*N ≤ w*r := by
    calc
      _ = 3*m+g+2*g := by
        rw [← length,Nat.mul_add]
        have e := sumScale 1 2 g
        rw [Nat.one_mul] at e
        rw [Nat.add_assoc,e]
      _ ≤ 3*m+Enumerator.total p m+2*g :=
        Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) paired) (Nat.le_refl _)
      _ ≤ _ := Nat.le_trans
        (Nat.add_le_add (summed m s p a bound) (Nat.le_refl _)) budget
  rw [parts] at mass
  exact dimension mass size (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left b active) round)

end Rate
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Rate

/- After pivot removal, a unit column can occur at most once in a
   row. The three counts refer to all columns, columns of degree two,
   and, for distance seven, edges from the unit rows to the other rows. -/
theorem edges (b x s : Nat) (ends : 2*b ≤ 8*s+x)
    (apart : 2*b+7*x ≤ 9*s) : 16*b ≤ 65*s := by
  have t := Nat.add_le_add (Nat.mul_le_mul_left 7 ends) apart
  rw [Nat.mul_add,← Enumerator.group,← Enumerator.group,
    ← Nat.add_assoc,Nat.add_right_comm (7*8*s),← sumScale,← sumScale] at t
  exact Enumerator.strip (7*x) t

theorem weighted (p q m a b s t : Nat) (first : 2*m ≤ t+a)
    (second : 3*m ≤ t+(2*a+b)) (graph : q*b ≤ (p+q*2)*s) :
    (p*2+q*3)*m ≤ (p+q)*t+(p+q*2)*(a+s) := by
  calc
    _ = p*(2*m)+q*(3*m) := by rw [sumScale,Enumerator.group,Enumerator.group]
    _ ≤ p*(t+a)+q*(t+(2*a+b)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ first) (Nat.mul_le_mul_left _ second)
    _ = (p+q)*t+((p+q*2)*a+q*b) := by
      rw [Nat.mul_add p,Nat.mul_add q,Nat.mul_add q,Pulse.shuffle,← Nat.add_assoc (p*a),
        sumScale p q t,sumScale p (q*2) a,Enumerator.group]
    _ ≤ _ := by
      rw [Nat.mul_add (p+q*2)]
      exact Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add (Nat.le_refl _) graph)

theorem restore (n r h m t c u v w : Nat)
    (count : m+h = 2*n) (budget : t+3*h ≤ w*r)
    (bound : c*m ≤ u*t+v*r) (size : c ≤ u*3) :
    c*2*n ≤ (u*w+v)*r := by
  calc
    _ = c*m+c*h := by rw [Enumerator.group,← count,Nat.mul_add]
    _ ≤ u*t+v*r+u*3*h := Nat.add_le_add bound (Nat.mul_le_mul_right h size)
    _ = u*(t+3*h)+v*r := by
      rw [Nat.add_right_comm,Enumerator.group,Nat.mul_add]
    _ ≤ _ := by
      rw [sumScale,Enumerator.group]
      exact Nat.add_le_add (Nat.mul_le_mul_left u budget) (Nat.le_refl _)

def incidenceCap (n w p q val : Nat) : Prop :=
  ∀ k r h m t a s b : Nat, k+r = n → m+h = 2*n → a+s = r →
    t+3*h ≤ w*r → 2*m ≤ t+a → 3*m ≤ t+(2*a+b) → q*b ≤ (p+q*2)*s → k ≤ val

theorem binaryBound (n w p q u c : Nat) (total : (p+q)*w+(p+q*2) = (p*2+q*3)*2+c)
    (round : c*n < ((p*2+q*3)*2+c)*(u+1)) :
    incidenceCap n w p q u := by
  intro k r h m t a s b size count rows budget low high graph
  have h₁ := weighted p q m a b s t low high graph
  rw [rows] at h₁
  have h₂ : p*2+q*3 ≤ (p+q)*3 := by
    rw [sumScale p q]
    exact Nat.add_le_add (Nat.mul_le_mul_left p (by decide : 2 ≤ 3)) (Nat.le_refl _)
  have h₃ := restore _ _ _ _ _ _ _ _ _ count budget h₁ h₂
  rw [total] at h₃
  exact dimension h₃ size round

end Rate
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Receiver

open Pulse Symplectic Symplectic.Sheet

/- The same arbitrary initial word is used on both errors for each
   row. Comparisons are of the zero/nonzero flags, including at time
   zero. Initial words may differ across the rows. -/
def lastBit (s : UInt64) (v : Word) (u : Row) : Bool :=
  flag (trace bitStep s (series v u) u.length)

theorem cancellation (c x y : Bool) : Bool.xor c x = Bool.xor c y ↔ x = y := by
  constructor
  · intro h
    cases c <;> cases x <;> cases y <;> first | rfl | cases h
  · intro h
    cases h
    rfl

theorem decoded (A : Sheet) (i : Nat) (s : UInt64) (u v : Row) :
    lastBit s (A.check i) u = lastBit s (A.check i) v ↔
    count i (A.collect u) = count i (A.collect v) := by
  unfold lastBit
  rw [bitTruth,bitTruth,linearTrace,linearTrace,accumulated,accumulated]
  exact cancellation _ _ _

def reliable (A : Sheet) (m n a b : Nat) (init : Nat → UInt64) : Prop :=
  ∀ u v : Row, legal n u → legal n v → u.length ≤ a → v.length ≤ b →
    (∀ i, i < m → lastBit (init i) (A.check i) u = lastBit (init i) (A.check i) v) →
    InSpan (A.incidence m) (read (u ++ v))

theorem transportRule (A : Sheet) (m n a b : Nat) (init : Nat → UInt64) :
    reliable A m n a b init ↔ A.sameCosets m n a b := by
  constructor
  · intro e u v x y s t h
    exact e _ _ x y s t (fun i j => (decoded _ _ _ _ _).mpr (h i j))
  · intro e u v x y s t h
    exact e _ _ x y s t (fun i j => (decoded _ _ _ _ _).mp (h i j))

theorem decision (A : Sheet) (m n a b : Nat) (init : Nat → UInt64) :
    reliable A m n a b init ↔ excludes (A.incidence m) n (a+b+1) :=
  (transportRule _ _ _ _ _ _).trans (criterion _ _ _ _ _)

theorem minimum {A : Sheet} {m n k r d a b e u g : Nat} {form : UInt64}
    {w t coefficients : List Nat}
    (entry : statement A m n k r d a b e u g form w t coefficients)
    (init : Nat → UInt64) (h : reliable A m n a b init) :
    exactDistance (A.incidence m) n d :=
  entry.2.2.2.2.1.2 ((transportRule _ _ _ _ _ _).mp h)

/- A packed transition broadcasts one commutation bit to all lanes.
   Equality with this value covers arbitrary initial lane patterns. -/
theorem lanes (u : Row) (v : Word) (pattern : Nat → Bool) (x : UInt64)
    (hx : x.toNat = pack pattern 64) :
    (trace step x (series v u) u.length).toNat =
      pack (fun i => Bool.xor (pattern i) (test u v)) 64 := by
  obtain ⟨eq,h⟩ := packedRule u v pattern x hx
  have same (a b : Nat → Bool) (e : ∀ i, a i = b i) (n : Nat) : pack a n = pack b n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pack,pack,e,ih]
  exact eq.trans (same _ _ h 64)

end Receiver
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Symplectic
namespace Separate

open Letter

def axis (b : Bool) : Letter := if b then x else z
def part (b : Bool) (u : Letter) : Letter :=
  if b then bits u.bitX false else bits false u.bitZ

def row (b : Bool) : Row → Row
  | [] => []
  | t::ts => put (t/3) (row b ts) (part b (label t))

theorem image (b : Bool) (r : Row) (i : Nat) :
    read (row b r) i = part b (read r i) := by
  induction r with
  | nil => cases b <;> rfl
  | cons t ts ih =>
    rw [row,writeAt,ih,read]
    unfold singleton
    change _ = part b ((if t/3 = i then label t else one).fuse (read ts i))
    by_cases h : t/3 = i
    · rw [ite_eq_left h,ite_eq_left h]
      cases b <;> cases label t <;> cases read ts i <;> rfl
    · rw [ite_eq_right h,ite_eq_right h]
      cases b <;> cases read ts i <;> rfl

theorem appendTest (q : Nat) (r : Row) (v : Word) (u : Letter) :
    test (put q r u) v = Bool.xor (u.pair (v q)) (test r v) := by
  cases u with
  | one => rw [put]; cases v q <;> cases test r v <;> rfl
  | x =>
    have t := Index.decode q 0 (by decide)
    change test ((3*q+0)::r) v = _
    rw [test,t.1]
    unfold label
    rw [t.2]
    rfl
  | z =>
    have t := Index.decode q 1 (by decide)
    rw [put,test,t.1]
    unfold label
    rw [t.2]
    rfl
  | y =>
    have t := Index.decode q 2 (by decide)
    rw [put,test,t.1]
    unfold label
    rw [t.2]
    rfl

theorem adjoint (b : Bool) (r : Row) (v : Word) :
    test (row b r) v = test r (fun i => part (!b) (v i)) := by
  induction r with
  | nil => rfl
  | cons t ts ih =>
    rw [row,appendTest,ih,test]
    have eq (a c : Letter) : (part b a).pair c = a.pair (part (!b) c) := by
      cases b <;> cases a <;> cases c <;> rfl
    rw [eq]

def homogeneous (v : Word) : Prop :=
  ∃ b, ∀ i, v i = one ∨ v i = axis b

theorem testEqual (r : Row) (v w : Word) (e : ∀ i, v i = w i) :
    test r v = test r w := by
  induction r with
  | nil => rfl
  | cons t ts ih => rw [test,test,e,ih]

theorem projected {S : Row → Prop} (css : ∀ h, S h → homogeneous (read h))
    (b : Bool) (r : Row) (hn : normal S (read r)) : normal S (read (row b r)) := by
  intro u hu
  rw [symmetric,adjoint]
  obtain ⟨c,p⟩ := css u hu
  have eq (i : Nat) : part (!b) (read u i) =
      (if c = !b then read u i else one) := by
    cases p i with
    | inl t => rw [t]; cases b <;> cases c <;> rfl
    | inr t => rw [t]; cases b <;> cases c <;> rfl
  by_cases e : c = !b
  · have yes (i : Nat) := (eq i).trans (ite_eq_left e)
    exact (testEqual r _ (read u) yes).trans ((symmetric _ _).trans (hn u hu))
  · have no (i : Nat) := (eq i).trans (ite_eq_right e)
    exact (testEqual r _ (fun _ => one) no).trans (zero r)

theorem together {S : Row → Prop} {u v : Word} (h : InSpan S u) (g : InSpan S v) :
    InSpan S (fun i => (u i).fuse (v i)) := by
  induction h with
  | empty =>
    apply InSpan.agree g
    intro i
    cases v i <;> rfl
  | @next r w hr _ ih =>
    apply InSpan.agree (InSpan.next hr ih)
    intro i
    change _ = ((read r i).fuse (w i)).fuse (v i)
    cases read r i <;> cases w i <;> cases v i <;> rfl
  | @agree a b _ e ih =>
    apply InSpan.agree ih
    intro i
    rw [e]

def pureAxis (b : Bool) : Row → Prop
  | [] => True
  | t::ts => label t = axis b ∧ pureAxis b ts

theorem typed (n : Nat) (b : Bool) (r : Row) (h : legal n r) :
    legal n (row b r) ∧ pureAxis b (row b r) ∧ (row b r).length ≤ r.length := by
  induction r with
  | nil => exact ⟨True.intro,True.intro,Nat.le_refl _⟩
  | cons t ts ih =>
    obtain ⟨l,p,w⟩ := ih h.2
    have low := Nat.mul_le_mul_left 3 (Index.below (by decide : 0 < 3) h.1)
    rw [Nat.mul_succ] at low
    have ok (j : Nat) (k : j < 3) : 3*(t/3)+j < 3*n :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left k _) low
    have top (j : Nat) (k : j < 3) : label (3*(t/3)+j) = label j := by
      unfold label
      rw [(Index.decode _ j k).2,Grid.small k]
    have same := Nat.le_trans w (Nat.le_succ _)
    have more := Nat.succ_le_succ w
    rw [row]
    cases b <;> cases label t <;>
      first
      | exact ⟨l,p,same⟩
      | exact ⟨⟨ok 0 (by decide),l⟩,⟨top 0 (by decide),p⟩,more⟩
      | exact ⟨⟨ok 1 (by decide),l⟩,⟨top 1 (by decide),p⟩,more⟩

end Separate
end Symplectic
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Symplectic.Separate

open Letter

def tally : Nat → Bool
  | 0 => false
  | n+1 => !(tally n)

def full (n : Nat) (b : Bool) : Word :=
  fun i => if i < n then axis b else one

theorem signal (n : Nat) (b : Bool) (r : Row) (l : legal n r) (p : pureAxis b r) :
    test r (full n (!b)) = tally r.length := by
  induction r with
  | nil => rfl
  | cons t ts ih =>
    have h := ih l.2 p.2
    have e : full n (!b) (t/3) = axis (!b) :=
      ite_eq_left (Index.below (by decide : 0 < 3) l.1)
    rw [test,h,e,p.1,List.length_cons,tally]
    cases b <;> cases tally ts.length <;> rfl

def pureBelow (S : Row → Prop) (n d : Nat) : Prop :=
  ∀ b r, legal n r → pureAxis b r → normal S (read r) →
    r.length < d → InSpan S (read r)

theorem reduce {S : Row → Prop} {n d : Nat}
    (css : ∀ a, S a → homogeneous (read a)) (sides : pureBelow S n d) :
    excludes S n d := by
  intro r l h w
  have within (b : Bool) : InSpan S (read (row b r)) := by
    obtain ⟨j,p,t⟩ := typed n b r l
    exact sides _ _ j p (projected css b r h) (Nat.lt_of_le_of_lt t w)
  apply InSpan.agree (together (within true) (within false))
  intro i
  rw [image,image]
  cases read r i <;> rfl

/- The final odd weight is excluded by an all-ones parity check on
   each side. In particular 15 steps to 16 with no extra search. -/
theorem nextEven {S : Row → Prop} {n d : Nat}
    (css : ∀ a, S a → homogeneous (read a))
    (ones : ∀ b, InSpan S (full n b))
    (odd : tally d = true)
    (sides : pureBelow S n d) : excludes S n (d+1) := by
  apply reduce css
  intro b r l p h w
  have e := (signal n b r l p).symm.trans (vanishes _ _ h (ones (!b)))
  have neq : r.length ≠ d := by
    intro eq
    rw [eq,odd] at e
    cases e
  exact sides b r l p h (Nat.lt_of_le_of_ne (Nat.le_of_succ_le_succ w) neq)

end Symplectic.Separate
end QldpcCongruentProof

/- The rate results state ceilings under the accounting hypotheses.
   Each measured result for distance specifies the exact remaining
   equal-syndrome test. Its proof accepts any initial word per row. -/
namespace QldpcCongruentProof
open Symplectic Symplectic.Sheet

namespace Q200K25D11

theorem rate : Rate.account 200 6 100 :=
  Rate.matchingCap 200 6 100 3 rfl (by decide)

theorem measured (init : Nat → UInt64)
    (collision : Receiver.reliable checks 175 200 5 5 init) :
    exactDistance (checks.incidence 175) 200 11 :=
  Receiver.minimum record init collision

end Q200K25D11

namespace Q208K27D12

theorem rate : Rate.account 208 6 104 :=
  Rate.matchingCap 208 6 104 3 rfl (by decide)

theorem measured (init : Nat → UInt64)
    (collision : Receiver.reliable checks 182 208 5 6 init) :
    exactDistance (checks.incidence 182) 208 12 :=
  Receiver.minimum record init collision

end Q208K27D12

namespace Q216K24D13

theorem rate : Rate.account 216 6 108 :=
  Rate.matchingCap 216 6 108 3 rfl (by decide)

theorem measured (init : Nat → UInt64)
    (collision : Receiver.reliable checks 192 216 6 6 init) :
    exactDistance (checks.incidence 192) 216 13 :=
  Receiver.minimum record init collision

end Q216K24D13

namespace Q216K26D12

theorem rate : Rate.incidenceCap 216 6 3 2 75 :=
  Rate.binaryBound 216 6 3 2 75 13 rfl (by decide)

theorem measured (init : Nat → UInt64)
    (collision : Receiver.reliable checks 192 216 5 6 init) :
    exactDistance (checks.incidence 192) 216 12 :=
  Receiver.minimum record init collision

end Q216K26D12

namespace Q216K28D12

theorem rate : Rate.account 216 6 108 :=
  Rate.matchingCap 216 6 108 3 rfl (by decide)

theorem measured (init : Nat → UInt64)
    (collision : Receiver.reliable checks 189 216 5 6 init) :
    exactDistance (checks.incidence 189) 216 12 :=
  Receiver.minimum record init collision

end Q216K28D12

namespace Q216K36D14

theorem rate : Rate.incidenceCap 216 8 33 16 108 :=
  Rate.binaryBound 216 8 33 16 108 229 rfl (by decide)

theorem measured (init : Nat → UInt64)
    (collision : Receiver.reliable checks 180 216 6 7 init) :
    exactDistance (checks.incidence 180) 216 14 :=
  Receiver.minimum record init collision

end Q216K36D14

namespace Q225K25D13

theorem rate : Rate.account 225 6 112 :=
  Rate.matchingCap 225 6 112 3 rfl (by decide)

theorem measured (init : Nat → UInt64)
    (collision : Receiver.reliable checks 200 225 6 6 init) :
    exactDistance (checks.incidence 200) 225 13 :=
  Receiver.minimum record init collision

end Q225K25D13

namespace Q234K26D14

theorem rate : Rate.account 234 6 117 :=
  Rate.matchingCap 234 6 117 3 rfl (by decide)

theorem measured (init : Nat → UInt64)
    (collision : Receiver.reliable checks 208 234 6 7 init) :
    exactDistance (checks.incidence 208) 234 14 :=
  Receiver.minimum record init collision

end Q234K26D14

namespace Q234K28D12

theorem rate : Rate.incidenceCap 234 6 3 2 82 :=
  Rate.binaryBound 234 6 3 2 82 13 rfl (by decide)

theorem measured (init : Nat → UInt64)
    (collision : Receiver.reliable checks 208 234 5 6 init) :
    exactDistance (checks.incidence 208) 234 12 :=
  Receiver.minimum record init collision

end Q234K28D12

namespace Q243K27D13

theorem rate : Rate.account 243 6 121 :=
  Rate.matchingCap 243 6 121 3 rfl (by decide)

theorem measured (init : Nat → UInt64)
    (collision : Receiver.reliable checks 216 243 6 6 init) :
    exactDistance (checks.incidence 216) 243 13 :=
  Receiver.minimum record init collision

end Q243K27D13

namespace Q252K42D14

theorem rate : Rate.incidenceCap 252 8 33 16 126 :=
  Rate.binaryBound 252 8 33 16 126 229 rfl (by decide)

theorem measured (init : Nat → UInt64)
    (collision : Receiver.reliable checks 210 252 6 7 init) :
    exactDistance (checks.incidence 210) 252 14 :=
  Receiver.minimum record init collision

end Q252K42D14

namespace Q264K44D14

theorem rate : Rate.incidenceCap 264 8 33 16 132 :=
  Rate.binaryBound 264 8 33 16 132 229 rfl (by decide)

theorem measured (init : Nat → UInt64)
    (collision : Receiver.reliable checks 220 264 6 7 init) :
    exactDistance (checks.incidence 220) 264 14 :=
  Receiver.minimum record init collision

end Q264K44D14

namespace Q288K48D16

theorem rate : Rate.incidenceCap 288 8 33 16 144 :=
  Rate.binaryBound 288 8 33 16 144 229 rfl (by decide)

/- Each all-ones check is a row combination. These assumptions and the
   pure-sector exclusions suffice for the last, odd, cutoff. -/
theorem fromParity
    (css : ∀ a, checks.incidence 240 a → Separate.homogeneous (read a))
    (ones : ∀ b, InSpan (checks.incidence 240) (Separate.full 288 b))
    (sides : Separate.pureBelow (checks.incidence 240) 288 15) :
    exactDistance (checks.incidence 240) 288 16 :=
  Sheet.exact _ _ _ _ _ _ leftClosed rightClosed witness rfl crossing
    (Separate.nextEven css ones rfl sides)

theorem measured (init : Nat → UInt64)
    (collision : Receiver.reliable checks 240 288 7 8 init) :
    exactDistance (checks.incidence 240) 288 16 :=
  Receiver.minimum record init collision

end Q288K48D16

namespace Q802K80D16

theorem rate : Rate.account 802 8 501 :=
  Rate.matchingCap 802 8 501 5 rfl (by decide)

/- The factorization only asserts how the support is split, how a
   commuting word restricts and how the span lifts. It puts no distance
   bound on the new code. -/
def factorization {E F G H : Type} (A : Patch E G) (B : Patch F H) : Prop :=
  ∀ r, legal 802 r → ∃ a b, ∃ q : Four,
    A.size a + B.size b + q.cost ≤ r.length ∧
    (normal (checks.incidence 738) (read r) → Patch.jointNormal A B a b q) ∧
    (Patch.jointSpan A B a b q → InSpan (checks.incidence 738) (read r))

theorem fromParents {E F G H : Type} (A : Patch E G) (B : Patch F H)
    (first : A.excludes 16) (second : B.excludes 18) (split : factorization A B) :
    exactDistance (checks.incidence 738) 802 16 := by
  apply Sheet.exact _ _ _ _ _ _ leftClosed rightClosed witness rfl crossing
  intro r l h w
  obtain ⟨a,b,q,wt,comm,lift⟩ := split r l
  exact lift (Patch.gluing A B 16 18 (by decide) first second a b q (comm h)
    (Nat.lt_of_le_of_lt wt w))

theorem measured (init : Nat → UInt64)
    (collision : Receiver.reliable checks 738 802 7 8 init) :
    exactDistance (checks.incidence 738) 802 16 :=
  Receiver.minimum record init collision

end Q802K80D16

end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Cyclic
open Letter Symplectic Symplectic.Sheet

/- Common translations are bijections on each row band. This version
   allows opposite Pauli labels to occur at different shifts of a band. -/
theorem ordered (p t : Nat) (hp : 0 < p) {r s : Nat}
    (same : slide p t r = slide p t s) : s ≤ r := by
  apply Nat.le_of_not_gt
  intro small
  have layer : r/p = s/p := (band p t r hp).2.symm.trans
    ((congrArg (fun v => v/p) same).trans (band p t s hp).2)
  unfold slide at same
  rw [layer,Nat.add_comm (p*(s/p)),Nat.add_comm (p*(s/p))] at same
  have residue : (r+t)%p = (s+t)%p :=
    Nat.le_antisymm (Enumerator.strip _ (Nat.le_of_eq same))
      (Enumerator.strip _ (Nat.le_of_eq same.symm))
  have gap : (r+t)/p < (s+t)/p := by
    apply Nat.lt_of_not_ge
    intro reverse
    have le := Nat.add_le_add (Nat.mul_le_mul_left p reverse) (Nat.le_of_eq residue.symm)
    rw [Index.expand _ _ hp,Index.expand _ _ hp] at le
    exact Nat.not_le_of_gt small (Enumerator.strip t le)
  have size := Nat.add_le_add (Nat.mul_le_mul_left p gap) (Nat.le_of_eq residue)
  rw [Nat.mul_succ,Nat.add_right_comm,Index.expand _ _ hp,Index.expand _ _ hp,
      Nat.add_right_comm] at size
  have top : s < p*(s/p+1) := by
    rw [Nat.mul_succ]
    have up := Nat.add_lt_add_left (Nat.mod_lt s hp) (p*(s/p))
    rw [Index.expand _ _ hp] at up
    exact up
  have bottom : p*(s/p) ≤ r := by
    rw [← layer]
    have up := Nat.le_add_right (p*(r/p)) (r%p)
    rw [Index.expand _ _ hp] at up
    exact up
  rw [Nat.mul_succ] at top
  exact Nat.not_le_of_gt top (Nat.le_trans (Nat.add_le_add_right bottom p)
    (Enumerator.strip t size))

theorem injective (p t r s : Nat) (hp : 0 < p)
    (same : slide p t r = slide p t s) : r = s :=
  Nat.le_antisymm (ordered _ _ hp same.symm) (ordered _ _ hp same)

def avoids (i : Nat) : List Nat → Bool
  | [] => true
  | r::rs => if i = r then false else avoids i rs

def visible (m p : Nat) (a : Col) : Bool :=
  singled m p [] a.1 && (singled m p [] a.2 &&
    match a.2 with
    | [] => false
    | i::_ => avoids i a.1)

def paired (m p : Nat) : List Col → Bool
  | [] => true
  | h::t => visible m p h && paired m p t

theorem clear (p t i : Nat) (hp : 0 < p) (a : List Nat) (h : avoids i a = true) :
    count (slide p t i) (moved p t a) = false := by
  induction a with
  | nil => rfl
  | cons r rs ih =>
    rw [avoids] at h
    split at h
    · cases h
    · rename_i different
      have neq : slide p t i ≠ slide p t r := fun eq => different (injective _ _ _ _ hp eq)
      rw [moved,count,ih h]
      unfold hit
      rw [ite_eq_right neq]
      rfl

theorem signals (m p t : Nat) (hp : 0 < p) (a : Col)
    (h : visible m p a = true) :
    (∃ i, i < m ∧ (bits (count i (moved p t a.1)) (count i (moved p t a.2))).bitX = true) ∧
    (∃ j, j < m ∧ bits (count j (moved p t a.1)) (count j (moved p t a.2)) = z) := by
  unfold visible at h
  obtain ⟨i,hi,xi,_⟩ := selected m p t 0 hp _ _ (parts h).1
  refine ⟨⟨i,hi,?_⟩,?_⟩
  · rw [xi]
    cases count i (moved p t a.2) <;> rfl
  · have g := (parts h).2
    cases a with
    | mk x b =>
      cases b with
      | nil => cases g
      | cons j u =>
        have ok : singled m p [] (j::u) = true := (parts g).1
        have missing : avoids j x = true := (parts g).2
        rw [singled] at ok
        split at ok
        · rename_i inside
          have b := band p t j hp
          rw [← b.2] at ok
          have rem := (splitApart p _ u [] ok).1
          refine ⟨_,Nat.lt_of_lt_of_le b.1 inside,?_⟩
          change bits (count _ (moved p t x)) (count _ (moved p t (j::u))) = z
          rw [clear _ _ _ hp _ missing,moved,count,absent _ _ _ hp _ rem]
          have id : hit (slide p t j) (slide p t j) = true := ite_eq_left rfl
          rw [id]
          rfl
        · cases ok

theorem translation (m n p : Nat) (cols : List Col) (hp : 0 < p)
    (size : n = p*cols.length) (cap : n ≤ 1024) (good : paired m p cols = true) :
    excludes ((array p 1 cols n).incidence m) n 2 := by
  have visit (C : List Col) (h : paired m p C = true) (i : Nat) (lt : i < C.length) :
      visible m p (baseAt C i) = true := by
    induction C generalizing i with
    | nil => exact False.elim (Nat.not_lt_zero _ lt)
    | cons c cs ih =>
      rw [paired] at h
      cases i with
      | zero => exact (parts h).1
      | succ i => exact ih (parts h).2 i (Nat.le_of_succ_le_succ lt)
  apply singles
  intro q hq
  have within : q/p < cols.length := Index.below hp (size ▸ hq)
  have f := signals m p q hp _ (visit _ good _ within)
  unfold splits check array
  rw [address _ _ _ cap hq]
  unfold lifted
  rw [Nat.one_mul]
  exact f

end Cyclic
end QldpcCongruentProof

namespace QldpcCongruentProof
namespace Cover
open Symplectic Symplectic.Sheet

/- Absolute values of the two diagonal coordinates of a midpoint
   step are (0,0), (1,1), (2,0), or (0,2). A shared tree edge
   contributes once to each objective, in either orientation. -/
inductive Step where
  | stay
  | axial
  | rising
  | falling

def cost (b : Bool) : Step → Nat
  | .stay => 0
  | .axial => 1
  | .rising => if b then 2 else 0
  | .falling => if b then 0 else 2

def total (b : Bool) : List Step → Nat
  | [] => 0
  | h::t => total b t + cost b h

theorem unionBound (l : List Step) :
    total true l + total false l ≤ l.length + l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons h t ih =>
    have budget : cost true h + cost false h ≤ 1+1 := by cases h <;> decide
    rw [total,total,List.length_cons,Nat.add_add_add_comm,
        Nat.add_add_add_comm t.length 1 t.length 1]
    exact Nat.add_le_add ih budget

theorem half {a b : Nat} (h : a+a ≤ b+b) : a ≤ b := by
  apply Nat.le_of_not_gt
  intro small
  exact Nat.not_le_of_gt (Nat.add_lt_add small small) h

/- The hypotheses retained from the graph argument are explicit.
   A noncontractible simple cycle has either an unrepeated axial
   projection, a displacement in both even periods, or two independent
   fundamental cycles on a tree with two extra edges. -/
def paths (a w : Nat) : Prop :=
  a+a ≤ w ∨
  ((a+a)+((a+1)+(a+1)) ≤ w+w) ∨
  ∃ l : List Step, l.length ≤ w+1 ∧ a+(a+1) ≤ total true l ∧
    a+(a+1) ≤ total false l

theorem minimum (a w : Nat) (path : paths a w) : a+a ≤ w := by
  cases path with
  | inl h => exact h
  | inr rest =>
    cases rest with
    | inl bound =>
      have h := Nat.le_trans (Nat.add_le_add (Nat.le_refl (a+a))
        (Nat.add_le_add (Nat.le_succ a) (Nat.le_succ a))) bound
      exact half h
    | inr joint =>
      obtain ⟨l,cap,x,y⟩ := joint
      exact Nat.le_of_succ_le_succ (Nat.le_trans
        (half (Nat.le_trans (Nat.add_le_add x y) (unionBound l))) cap)

def reduction (S : Row → Prop) (n a : Nat) : Prop :=
  ∀ r, legal n r → normal S (read r) → InSpan S (read r) ∨ paths a r.length

theorem exclusion (S : Row → Prop) (n a : Nat) (h : reduction S n a) :
    excludes S n (a+a) := by
  intro r good regular short
  cases h r good regular with
  | inl inside => exact inside
  | inr path => exact False.elim (Nat.not_le_of_gt short (minimum _ _ path))

def rectangular (A : Sheet) (m n k r d a b e u g : Nat) (form : UInt64)
    (w t coeffs : List Nat) : Prop :=
  let S := A.incidence m
  (legal n w ∧ normal S (read w) ∧ ¬InSpan S (read w) ∧ w.length = d) ∧
  (legal n t ∧ normal S (read t) ∧ test w (read t) = true) ∧
  excludes S n 2 ∧ ¬excludes S n (d+1) ∧
  ((A.sameCosets m n a b ↔ excludes S n d) ∧ (A.sameCosets m n a b → exactDistance S n d)) ∧
  assembly A m n k r ∧ placement A m n form ∧ dimensionBounds n d e u g coeffs ∧
  (reduction S n (d/2) → exactDistance S n d)

theorem assemble (A : Sheet) (m n k r d a b e u g : Nat) (form : UInt64)
    (w t coeffs : List Nat)
    (support : excludes (A.incidence m) n 2)
    (first : balanced 128 (collect A w) = true)
    (second : balanced 128 (collect A t) = true)
    (good : legal n w) (other : legal n t) (wt : w.length = d)
    (cross : test w (read t) = true)
    (size : k+r = n) (radii : a+b+1 = d) (sum : u+(e+1) = n)
    (rounding : n*136 < (g+1)*144) (period : d/2+d/2 = d) :
    rectangular A m n k r d a b e u g form w t coeffs := by
  have x := A.passes m _ _ first
  have y := A.passes m _ _ second
  have outside : ¬InSpan (A.incidence m) (read w) := by
    intro dep
    cases cross.symm.trans ((symmetric w t).trans (vanishes _ _ y dep))
  refine ⟨⟨good,x,outside,wt⟩,⟨other,y,cross⟩,support,?_,?_,?_,?_,?_,?_⟩
  · intro more
    exact outside (more w good x (Nat.succ_le_succ (Nat.le_of_eq wt)))
  · have c := criterion A m n a b
    rw [radii] at c
    exact ⟨c,fun h => Sheet.exact _ _ _ _ _ _ first second good wt cross (c.mp h)⟩
  · exact fun orthogonal basis => dimensionRule _ _ _ _ orthogonal basis size
  · exact fun g => Grid.layout n g form (edge A m)
  · refine ⟨Enumerator.kBound n d e u coeffs sum,?_⟩
    intro k remaining clean count
    apply Nat.le_of_not_gt
    intro big
    have low := Nat.mul_le_mul_right 144 big
    exact Nat.not_le_of_gt rounding
      (Nat.le_trans low (Enumerator.patches _ _ _ clean count))

  · intro reductionData
    have low := exclusion _ _ _ reductionData
    rw [period] at low
    exact Sheet.exact _ _ _ _ _ _ first second good wt cross low

end Cover
end QldpcCongruentProof

namespace QldpcCongruentProof

namespace Q840K1D40

open Symplectic Symplectic.Sheet

def upper : Row := [1,64,126,189,253,316,378,441,505,568,630,693,757,820,882,945,1009,1072,1134,1197,1261,1324,1386,1449,1513,1576,1638,1701,1765,1828,1890,1953,2017,2080,2142,2205,2269,2332,2394,2457]
def partner : Row := [1,3,7,9,13,15,19,21,25,27,31,33,37,39,43,45,49,51,55,57,61,63,67,69,73,75,79,81,85,87,91,93,97,99,103,105,109,111,115,117,121,123]
def factors : List Nat := [5862655731514906256181553077251131846707315766896,183717320550798624424173837865399877571258082866,91211768365844944288276917398647787489979431676,5986471524861074708508562999248210697593541206,2061116497610726535095683632694537458356788296,182665132260031164284881806630083479848125166,49779405042980863729423972209915151516407996,5201856606557496625320161874272399730484986,1203075689496978081786042401807054134241856,138132833775705146835170290418132318733516,28244282990156922938325583194419950996896,3411652138642147148625521328029973007356,632329450615634929740254094614199488136,78047270081457206544480217727846470476,13314059410914887717912401327927552896,1644615484440963583891885555941905556,260535902694499145328964144135798872,31701851266600853869375039724136210,4684940086390767772218813558061524,554339303298856912259860637184006,76515912229721871817647571831792,8704121564634063840132919621710,1120540685161197582230664349044,121208956351163322512266240266,14495891209540108873316985672,1473940933475238785258891820,162670094345018774459333040,15344845454832504398007300,1547241726490157978126280,133229502415364938987620,12092740726273914641040,930278942826412213980,74301159632781886200,4950729302849600985,335001671450741790,18401290108140555,979359465615300,40481814261735,1380232551390,34461632205]

def columns : List Cyclic.Col := [
  ([0,818], [41,819]),
  ([41,42], [0,83]),
  ([83,84], [42,125]),
  ([125,126], [84,167]),
  ([167,168], [126,209]),
  ([209,210], [168,251]),
  ([251,252], [210,293]),
  ([293,294], [252,335]),
  ([335,336], [294,377]),
  ([377,378], [336,419]),
  ([419,420], [378,461]),
  ([461,462], [420,503]),
  ([503,504], [462,545]),
  ([545,546], [504,587]),
  ([587,588], [546,629]),
  ([629,630], [588,671]),
  ([671,672], [630,713]),
  ([713,714], [672,755]),
  ([755,756], [714,797]),
  ([797,798], [756,839])]

def checks : Sheet := Cyclic.array 42 1 columns 840

theorem visible : excludes (checks.incidence 840) 840 2 :=
  Cyclic.translation 840 840 42 columns (by decide) rfl (by decide) rfl

theorem leftClosed : balanced 128 (collect checks upper) = true := by rfl
theorem rightClosed : balanced 128 (collect checks partner) = true := by rfl

theorem witness : legal 840 upper := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem companion : legal 840 partner := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem crossing : test upper (read partner) = true := by decide +kernel

theorem record :
    Cover.rectangular checks 840 840 1 839 40 19 20 159 680 793 1 upper partner factors :=
  Cover.assemble checks 840 840 1 839 40 19 20 159 680 793 1 upper partner factors
    visible leftClosed rightClosed witness companion rfl crossing rfl rfl rfl (by decide) rfl

theorem rate : Rate.account 840 4 210 :=
  Rate.matchingCap 840 4 210 1 rfl (by decide)

theorem measured (init : Nat → UInt64)
    (collision : Receiver.reliable checks 840 840 19 20 init) :
    exactDistance (checks.incidence 840) 840 40 :=
  record.2.2.2.2.1.2 ((Receiver.transportRule _ _ _ _ _ _).mp collision)

end Q840K1D40

namespace Q760K1D38

open Symplectic Symplectic.Sheet

def upper : Row := [1,60,120,181,241,300,360,421,481,540,600,661,721,780,840,901,961,1020,1080,1141,1201,1260,1320,1381,1441,1500,1560,1621,1681,1740,1800,1861,1921,1980,2040,2101,2161,2220]
def partner : Row := [1,3,7,9,13,15,19,21,25,27,31,33,37,39,43,45,49,51,55,57,61,63,67,69,73,75,79,81,85,87,91,93,97,99,103,105,109,111,115,117]
def factors : List Nat := [356366348352494596344447524572691742876025651,11248589042201094595234120842076204423883176,5792181780378272433191221178351057570884876,376565601867230384057173447028429405881726,135842528972260294579219418821227531592426,11815279530937645924478571484172458369576,3383181065324275014627003652753697142376,344892432266737057236428397674164496776,83766108643124274113116565831324139976,9340580237935021924014673661026705126,2000921319825137415856516758111302926,233791641007180618056843947744437618,45242064680088561122065254139503274,5378813122268006219861598951677002,954114629904117099886701977436298,112954725413901137895582096022090,18522408973121782634600760614602,2146393336244314516500783253378,326725717505629708309074288226,36514059772300589653472434002,5164055961983632627856657394,548786959735913523893924322,71973397222927177258104546,7165901532191315621036898,867615646834086590147682,79543144375096424169030,8826341111848617156150,728746087625109916110,73319326737013896990,5281612273950478350,474432708847661070,28333895714543310,2221694091159630,99771518909040,6596845494360,172427570700,9075135300]

def columns : List Cyclic.Col := [
  ([0,739], [39,740]),
  ([39,40], [0,79]),
  ([79,80], [40,119]),
  ([119,120], [80,159]),
  ([159,160], [120,199]),
  ([199,200], [160,239]),
  ([239,240], [200,279]),
  ([279,280], [240,319]),
  ([319,320], [280,359]),
  ([359,360], [320,399]),
  ([399,400], [360,439]),
  ([439,440], [400,479]),
  ([479,480], [440,519]),
  ([519,520], [480,559]),
  ([559,560], [520,599]),
  ([599,600], [560,639]),
  ([639,640], [600,679]),
  ([679,680], [640,719]),
  ([719,720], [680,759])]

def checks : Sheet := Cyclic.array 40 1 columns 760

theorem visible : excludes (checks.incidence 760) 760 2 :=
  Cyclic.translation 760 760 40 columns (by decide) rfl (by decide) rfl

theorem leftClosed : balanced 128 (collect checks upper) = true := by rfl
theorem rightClosed : balanced 128 (collect checks partner) = true := by rfl

theorem witness : legal 760 upper := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem companion : legal 760 partner := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,True.intro⟩

theorem crossing : test upper (read partner) = true := by decide +kernel

theorem record :
    Cover.rectangular checks 760 760 1 759 38 18 19 147 612 717 1 upper partner factors :=
  Cover.assemble checks 760 760 1 759 38 18 19 147 612 717 1 upper partner factors
    visible leftClosed rightClosed witness companion rfl crossing rfl rfl rfl (by decide) rfl

theorem rate : Rate.account 760 4 190 :=
  Rate.matchingCap 760 4 190 1 rfl (by decide)

theorem measured (init : Nat → UInt64)
    (collision : Receiver.reliable checks 760 760 18 19 init) :
    exactDistance (checks.incidence 760) 760 38 :=
  record.2.2.2.2.1.2 ((Receiver.transportRule _ _ _ _ _ _).mp collision)

end Q760K1D38

end QldpcCongruentProof
