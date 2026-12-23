set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-!
A finite mixed van der Waerden lower bound.

The colouring is explicit. Check red progressions by their first two red
positions. For blue, each difference d has two small lists of offsets.
They exhibit a red term in the first window of each residue class and in
every full window immediately following a red term. Sliding a window by d
then proves it for every start. The offset tables need not be trusted.
-/

namespace MixedCertificate

def Mono (c : Nat → Bool) (b : Bool) (k n : Nat) : Prop :=
  ∃ a d, 0 < d ∧ a + (k-1)*d < n ∧ ∀ i, i < k → c (a+i*d) = b

def scan (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && scan p n

theorem both {x y : Bool} (e : (x && y) = true) : x = true ∧ y = true := by
  cases x <;> cases y <;> first | exact ⟨rfl,rfl⟩ | exact Bool.noConfusion e

theorem scanned (p : Nat → Bool) : ∀ n, scan p n = true → ∀ i, i < n → p i = true
  | 0, _, i, h => False.elim (Nat.not_lt_zero i h)
  | n+1, e, i, h => by
    unfold scan at e
    have z := both e
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl t => exact t.symm ▸ z.1
    | inr t => exact scanned p n z.2 i t

def position (code i : Nat) : Nat := Nat.shiftRight code (11*i) % 2048

def shade (bits i : Nat) : Bool := Nat.beq (Nat.shiftRight bits i % 2) 1

def address (table i : Nat) : Nat := Nat.shiftRight table (8*i) % 256

def hint (code i : Nat) : Nat := Nat.shiftRight code (6*i) % 64

def indexOK (n m : Nat) (c : Nat → Bool) (x slot : Nat → Nat) : Bool :=
  scan (fun i => if c i then decide (slot i < m) && decide (x (slot i) = i) else true) n

def pairOK (m : Nat) (c : Nat → Bool) (x : Nat → Nat) : Bool :=
  scan (fun i => scan (fun j =>
    if x i < x j then decide (c (x j + (x j - x i)) = false) else true) m) m

def touch (n k d : Nat) (c : Nat → Bool) (a i : Nat) : Bool :=
  if a + (k-1)*d < n then decide (i < k) && c (a+i*d) else true

def rowOK (n m k d : Nat) (c : Nat → Bool) (x : Nat → Nat) (code : Nat) : Bool :=
  scan (fun j => touch n k d c j (hint code j)) d &&
  scan (fun j => touch n k d c (x j + d) (hint code (d+j))) m

def tableOK (n m k b : Nat) (c : Nat → Bool) (x codes : Nat → Nat) : Bool :=
  scan (fun i => rowOK n m k (i+1) c x (codes i)) b

theorem locate {n m : Nat} {c : Nat → Bool} {x slot : Nat → Nat}
    (h : indexOK n m c x slot = true) {i : Nat} (hi : i < n) (r : c i = true) :
    ∃ j, j < m ∧ x j = i := by
  have t := scanned _ _ h i hi
  change (if c i then decide (slot i < m) && decide (x (slot i) = i) else true) = true at t
  rw [r, ite_eq_left rfl] at t
  exact ⟨slot i, of_decide_eq_true (both t).1, of_decide_eq_true (both t).2⟩

theorem dropRight (t : Nat) : ∀ u, t+u-u=t
  | 0 => rfl
  | u+1 => (Nat.succ_sub_succ (t+u) u).trans (dropRight t u)

theorem redSafe {n m : Nat} {c : Nat → Bool} {x slot : Nat → Nat}
    (hi : indexOK n m c x slot = true) (hp : pairOK m c x = true)
    (a d : Nat) (hd : 0 < d) (e : a + 2*d < n) (f : c a = true) (g : c (a+d) = true) :
    c (a+2*d) = false := by
  have ex : a+2*d = a+d+d := by rw [Nat.two_mul, Nat.add_assoc]
  rw [ex] at e
  have h := Nat.lt_of_le_of_lt (Nat.le_add_right (a+d) d) e
  obtain ⟨i,u,v⟩ := locate hi (Nat.lt_of_le_of_lt (Nat.le_add_right a d) h) f
  obtain ⟨j,r,s⟩ := locate hi h g
  have z := scanned _ _ (scanned _ _ hp i u) j r
  change (if x i < x j then decide (c (x j + (x j - x i)) = false) else true) = true at z
  rw [v,s,ite_eq_left (Nat.lt_add_of_pos_right hd)] at z
  have sub : a+d-a = d := by rw [Nat.add_comm a d]; exact dropRight d a
  rw [ex]
  rw [sub] at z
  exact of_decide_eq_true z

def Hit (k d : Nat) (c : Nat → Bool) (a : Nat) : Prop := ∃ i, i < k ∧ c (a+i*d) = true

theorem touched {n k d a i : Nat} {c : Nat → Bool}
    (h : touch n k d c a i = true) (e : a + (k-1)*d < n) : Hit k d c a := by
  unfold touch at h
  rw [ite_eq_left e] at h
  exact ⟨i, of_decide_eq_true (both h).1, (both h).2⟩

/-- All full windows are hit. Fuel is a structural bound on the starting index. -/
theorem hitAll {n m k d : Nat} {c : Nat → Bool} {x slot : Nat → Nat} {code : Nat}
    (hi : indexOK n m c x slot = true) (hr : rowOK n m k d c x code = true)
    (hd : 0 < d) (fuel a : Nat) (ha : a < fuel) (e : a + (k-1)*d < n) : Hit k d c a := by
  induction fuel generalizing a with
  | zero => exact False.elim (Nat.not_lt_zero a ha)
  | succ fuel ih =>
    cases Nat.lt_or_ge a d with
    | inl h => exact touched (scanned _ _ (both hr).1 a h) e
    | inr h =>
      have back : a-d+d=a := refill h
      have small : a-d < a := by
        have q : a-d < a-d+d := Nat.lt_add_of_pos_right hd
        rw [back] at q
        exact q
      have p := ih (a-d) (Nat.lt_of_lt_of_le small (Nat.le_of_lt_succ ha))
        (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_of_lt small) _) e)
      obtain ⟨j,r,s⟩ := p
      cases j with
      | zero =>
        rw [Nat.zero_mul, Nat.add_zero] at s
        have r0 := Nat.lt_of_le_of_lt (Nat.le_add_right a ((k-1)*d)) e
        obtain ⟨l,u,v⟩ := locate hi (Nat.lt_trans small r0) s
        have q := scanned _ _ (both hr).2 l u
        change touch n k d c (x l + d) (hint code (d+l)) = true at q
        rw [v,back] at q
        exact touched q e
      | succ j =>
        rw [Nat.succ_mul, Nat.add_comm (j*d) d, ← Nat.add_assoc, back] at s
        exact ⟨j, Nat.lt_of_succ_lt r, s⟩
where
  refill {a b : Nat} (h : b ≤ a) : a - b + b = a := by
    induction b generalizing a with
    | zero => rfl
    | succ b ih =>
      cases a with
      | zero => exact False.elim (Nat.not_lt_zero b h)
      | succ a =>
        rw [Nat.succ_sub_succ, Nat.add_succ]
        exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

theorem longSafe {n m k b : Nat} {c : Nat → Bool} {x slot codes : Nat → Nat}
    (hi : indexOK n m c x slot = true) (ht : tableOK n m k b c x codes = true)
    (bound : n ≤ (k-1)*(b+1)) (a d : Nat) (hd : 0 < d) (e : a + (k-1)*d < n) :
    Hit k d c a := by
  have hd' : d < b+1 := Nat.lt_of_not_ge fun h =>
    (Nat.not_lt_of_ge (Nat.le_trans bound
      (Nat.le_trans (Nat.mul_le_mul_left (k-1) h) (Nat.le_add_left _ a)))) e
  cases d with
  | zero => exact False.elim (Nat.not_lt_zero 0 hd)
  | succ j =>
    have r := scanned _ _ ht j (Nat.lt_of_succ_lt_succ hd')
    exact hitAll hi r hd (a+1) a (Nat.lt_succ_self a) e
end MixedCertificate
namespace MixedCertificate

/-- Equivalent one-based question, used for the finite coloring certificate. -/
def GoodColouring (N k : Nat) (c : Nat → Bool) : Prop :=
  (∀ a d, 1 ≤ a → 1 ≤ d → a + 2 * d ≤ N →
      ¬ (c a = true ∧ c (a + d) = true ∧ c (a + 2 * d) = true)) ∧
  (∀ a d, 1 ≤ a → 1 ≤ d → a + (k - 1) * d ≤ N → ¬ ∀ j, j < k → c (a + j * d) = false)

def translated (c : Nat → Bool) (x : Nat) : Bool := c (x-1)

theorem translateGood {n m k b : Nat} {c : Nat → Bool} {x slot codes : Nat → Nat}
    (hi : indexOK n m c x slot = true) (hp : pairOK m c x = true)
    (ht : tableOK n m k b c x codes = true) (bound : n ≤ (k-1)*(b+1)) :
    GoodColouring n k (translated c) := by
  constructor
  · intro a d ha hd e f
    cases a with
    | zero => exact Nat.not_lt_zero 0 ha
    | succ a =>
      rw [Nat.succ_add] at e
      obtain ⟨f,g,j⟩ := f
      unfold translated at f g j
      rw [Nat.succ_add] at g j
      exact Bool.noConfusion (j.symm.trans (redSafe hi hp a d hd e f g))
  · intro a d ha hd e f
    cases a with
    | zero => exact Nat.not_lt_zero 0 ha
    | succ a =>
      rw [Nat.succ_add] at e
      obtain ⟨i,u,v⟩ := longSafe hi ht bound a d hd e
      have j := f i u
      unfold translated at j
      rw [Nat.succ_add] at j
      exact Bool.noConfusion (j.symm.trans v)

theorem lowerBound {n m k b : Nat} {c : Nat → Bool} {x slot codes : Nat → Nat}
    (hi : indexOK n m c x slot = true) (hp : pairOK m c x = true)
    (ht : tableOK n m k b c x codes = true) (bound : n ≤ (k-1)*(b+1))
    (p : Nat) (h : ∀ c, Mono c true 3 p ∨ Mono c false k p) : n+1 ≤ p := by
  apply Nat.lt_of_not_ge
  intro small
  cases h c with
  | inl t =>
    obtain ⟨a,d,hd,e,f⟩ := t
    have r := f 0 (by decide)
    have s := f 1 (by decide)
    have z := f 2 (by decide)
    rw [Nat.zero_mul, Nat.add_zero] at r
    rw [Nat.one_mul] at s
    exact Bool.noConfusion (z.symm.trans
      (redSafe hi hp a d hd (Nat.lt_of_lt_of_le e small) r s))
  | inr t =>
    obtain ⟨a,d,hd,e,f⟩ := t
    obtain ⟨i,u,v⟩ := longSafe hi ht bound a d hd (Nat.lt_of_lt_of_le e small)
    exact Bool.noConfusion ((f i u).symm.trans v)

end MixedCertificate

set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace MixedBound11N113
open MixedCertificate

/- Local finite search, zero-based.
   Red positions on [0,112]. Both colors are tested for every positive difference. -/
def paint : Nat → Bool := shade 0x1400b400a0c010080162010a200

def places : Nat → Nat := position 0xd01982d8590b0158258490861081c02f0480881081d02803c06809

def lookup : Nat → Nat := address 0x130012000000000000000000001100100f000e000000000000000000000d000c00000000000b0a000000000000000000090000000000000000080000000000000000000007000605000000040000000000000000030000000002000100000000000000000000000000

def offsets : Nat → Nat
  | 0 => 0xa04004a04500920a0400c81010c9
  | 1 => 0x18018008910924018118600110a
  | 2 => 0x8101089089280142146046103
  | 3 => 0x441c41072400c70c00c8085
  | 4 => 0x10c328700a0030c10891c3
  | 5 => 0x108182142200105043086
  | 6 => 0x241001040281109241088
  | 7 => 0x4304204a042204047
  | 8 => 0x50890c12411c2201
  | 9 => 0x810304304a242
  | 10 => 0x10c3
  | _ => 0

theorem indexed : indexOK 113 20 paint places lookup = true := by decide +kernel

theorem short : pairOK 20 paint places = true := by decide +kernel

theorem long : tableOK 113 20 11 11 paint places offsets = true := by decide +kernel

theorem limit : 113 ≤ (11-1)*(11+1) := by decide +kernel

theorem good_colouring_3_11_113 : GoodColouring 113 11 (translated paint) :=
  translateGood indexed short long limit

theorem exists_good_colouring_3_11_113 : ∃ c : Nat → Bool, GoodColouring 113 11 c :=
  ⟨_, good_colouring_3_11_113⟩

/-- This is a lower bound. No claim is made about a matching upper bound. -/
theorem W_3_11_lower (n : Nat)
    (h : ∀ c, Mono c true 3 n ∨ Mono c false 11 n) : 114 ≤ n :=
  lowerBound indexed short long limit n h

end MixedBound11N113

namespace MixedBound12N134
open MixedCertificate

/- Local finite search, zero-based.
   Red positions on [0,133]. Both colors are tested for every positive difference. -/
def paint : Nat → Bool := shade 0x100802450128800c0045202890040200

def places : Nat → Nat := position 0x3e0730d2198310600b01542984f0861081b0320600b41282303e07009009

def lookup : Nat → Nat := address 0x1500000000000000001400000000000000000013000012000000110010000000000000000f00000e000d0000000c00000000000000000000000b0a000000000000000000000009000000080007000006000000000000000500040000000300000200000000000000000001000000000000000000000000000000000000

def offsets : Nat → Nat
  | 0 => 0x2090830470810cb00b0c1087043089209
  | 1 => 0x10a0400c900114a14100a0c004910a109
  | 2 => 0x4800404324328100910100808b243
  | 3 => 0x41c00870802490470041c61c4087
  | 4 => 0x61441860050460c12010c7187
  | 5 => 0x47009107009105144048143
  | 6 => 0x40852010060c61c21011c4
  | 7 => 0x314b0cb0c6103102046
  | 8 => 0x200320a1431490c1
  | 9 => 0x60010c60c520a0c5
  | 10 => 0x4007042283243106
  | 11 => 0xc4
  | _ => 0

theorem indexed : indexOK 134 22 paint places lookup = true := by decide +kernel

theorem short : pairOK 22 paint places = true := by decide +kernel

theorem long : tableOK 134 22 12 12 paint places offsets = true := by decide +kernel

theorem limit : 134 ≤ (12-1)*(12+1) := by decide +kernel

theorem good_colouring_3_12_134 : GoodColouring 134 12 (translated paint) :=
  translateGood indexed short long limit

theorem exists_good_colouring_3_12_134 : ∃ c : Nat → Bool, GoodColouring 134 12 c :=
  ⟨_, good_colouring_3_12_134⟩

/-- This is a lower bound. No claim is made about a matching upper bound. -/
theorem W_3_12_lower (n : Nat)
    (h : ∀ c, Mono c true 3 n ∨ Mono c false 12 n) : 135 ≤ n :=
  lowerBound indexed short long limit n h

end MixedBound12N134

namespace MixedBound13N159
open MixedCertificate

/- Local finite search, zero-based.
   Red positions on [0,158]. Both colors are tested for every positive difference. -/
def paint : Nat → Bool := shade 0x4012080040a0841011a0012050020b0440808014

def places : Nat → Nat := position 0x13c2504888b0fc1dc3a86f0d41902e0580ae1542404507c0f01882b0520a01101e02e03c02002

def lookup : Nat → Nat := address 0x1b0000000000000000001a0000190000000000180000000000000000000000001700000000000016001500000000001400000000130000000000120000000000000011000000100f000e0000000000000000000000000d00000c0000000000000b000a000000000000000000000900000000000800070600000000000500000004000000000000030000000000000002000000000000000000000100000000

def offsets : Nat → Nat
  | 0 => 0x214c1811441470c004c08604a1410050c61ca042
  | 1 => 0x2890022420c12c01c71002420090812033001c1
  | 2 => 0x30204a0480c700400908b046001245109180045
  | 3 => 0x10b0401470c328210a0441801012060c0281
  | 4 => 0x42c008224110320c0c20430852c0100203
  | 5 => 0x2021011403070040881090c00801c5
  | 6 => 0xc91422801400c7084140300087
  | 7 => 0x2cb0032031c0183043200140145
  | 8 => 0xc0002011032460c10800c02c8
  | 9 => 0x4608510820a040080103
  | 10 => 0x1803032820c6100180088
  | 11 => 0x40421470c20c0040105
  | 12 => 0xc9
  | _ => 0

theorem indexed : indexOK 159 28 paint places lookup = true := by decide +kernel

theorem short : pairOK 28 paint places = true := by decide +kernel

theorem long : tableOK 159 28 13 13 paint places offsets = true := by decide +kernel

theorem limit : 159 ≤ (13-1)*(13+1) := by decide +kernel

theorem good_colouring_3_13_159 : GoodColouring 159 13 (translated paint) :=
  translateGood indexed short long limit

theorem exists_good_colouring_3_13_159 : ∃ c : Nat → Bool, GoodColouring 159 13 c :=
  ⟨_, good_colouring_3_13_159⟩

/-- This is a lower bound. No claim is made about a matching upper bound. -/
theorem W_3_13_lower (n : Nat)
    (h : ∀ c, Mono c true 3 n ∨ Mono c false 13 n) : 160 ≤ n :=
  lowerBound indexed short long limit n h

end MixedBound13N159

namespace MixedBound14N185
open MixedCertificate

/- One-based mask from Crystal_FormalConj_Green14_W3_14_gt_185.lean, shifted down by one bit.
   Red positions on [0,184]. Both colors are tested for every positive difference. -/
def paint : Nat → Bool := shade 0x50006080805008080310004c00a0804140088016100420

def places : Nat → Nat := position 0x5b0b414c2944f89711c2304187b0e21c03605e0b61682784d08e0f81c03605609c0e01a03205005005

def lookup : Nat → Nat := address 0x1d001c000000000000000000000000001b1a000000000019000000000000001800000000000000001700160000000000000000150000000000000014000000000000000000131200000011000000000000000000000000001000000f0e000000000000000000000d000c00000000000b00000000000000000a0000000000090008000000000000000000000700000006000000000000000000000500040300000000020000000000000000000100000000000000000000

def offsets : Nat → Nat
  | 0 => 0xd0051c80481c900334200a04520504a0ca040109105
  | 1 => 0x32c024310d04628114008d080341300182109085
  | 2 => 0x23422c52441401432c10812cb1042400441010cd
  | 3 => 0x130600b1c00880463011801863010c4242045
  | 4 => 0x114030724218308210c08214c00100714c141
  | 5 => 0x224204500c00514d28408008a001183109
  | 6 => 0x80450c22832c30c114b08200304b184
  | 7 => 0x31801432472800481060021410c7
  | 8 => 0xd0c33460c10c11c208d00a102046
  | 9 => 0x1831c23460010c21c20051061c1
  | 10 => 0x3451c214004c142002087147
  | 11 => 0x1851403410c40020c2089
  | 12 => 0x13402080450031c2182
  | 13 => 0xa0c2
  | _ => 0

theorem indexed : indexOK 185 30 paint places lookup = true := by decide +kernel

theorem short : pairOK 30 paint places = true := by decide +kernel

theorem long : tableOK 185 30 14 14 paint places offsets = true := by decide +kernel

theorem limit : 185 ≤ (14-1)*(14+1) := by decide +kernel

theorem good_colouring_3_14_185 : GoodColouring 185 14 (translated paint) :=
  translateGood indexed short long limit

theorem exists_good_colouring_3_14_185 : ∃ c : Nat → Bool, GoodColouring 185 14 c :=
  ⟨_, good_colouring_3_14_185⟩

/-- This is a lower bound. No claim is made about a matching upper bound. -/
theorem W_3_14_lower (n : Nat)
    (h : ∀ c, Mono c true 3 n ∨ Mono c false 14 n) : 186 ≤ n :=
  lowerBound indexed short long limit n h

end MixedBound14N185

namespace MixedBound15N217
open MixedCertificate

/- One-based mask from Crystal_FormalConj_Green14_W3_15_gt_217.lean, shifted down by one bit.
   Red positions on [0,216]. Both colors are tested for every positive difference. -/
def paint : Nat → Bool := shade 0x8808c10010803004042200180404008021416002080300180400

def places : Nat → Nat := position 0x19e32c618bf17c2e0560a713a2704908a10a2043a0730d41882b84d0901182003e07a0c4158210400500980a

def lookup : Nat → Nat := address 0x1f0000001e000000000000001d0000001c1b00000000001a00000000000000000000001900000000180000000000000000001716000000000000000000150000000000000014000000001300000012000000000000000000000000111000000000000000000f000000000000000e000000000000000000000d0000000000000000000c000000000b000a00000000000900080700000000000000000000000600000000000500000000000000000004030000000000000000000000020100000000000000000000000000000000000000

def offsets : Nat → Nat
  | 0 => 0x70c014b1090091c40cc0081ca2440450402c52402c020a
  | 1 => 0x214b1071032c12861033443000801c5084385184245
  | 2 => 0x1c430614708914214d1842c11000c13090c70860cb
  | 3 => 0x328114024c1c118c2860410c22831c214c102205
  | 4 => 0x30028538118d04020c04808a045245043186302
  | 5 => 0x10228218e2850052010081010c83011430cc
  | 6 => 0xb10308b0052ca0820cb14128208404a187
  | 7 => 0x24634e0000492010cb08a2871c2081104
  | 8 => 0x24e0cb0c02c11443440061030c5382048
  | 9 => 0x2c03072000840800491ca2c60c3181
  | 10 => 0x1430c00c904004114510634e303
  | 11 => 0x718004434008104b1851c5106
  | 12 => 0x8420010a04114328830c
  | 13 => 0x2c93803440c10421850c5
  | 14 => 0xa04108210d
  | _ => 0

theorem indexed : indexOK 217 32 paint places lookup = true := by decide +kernel

theorem short : pairOK 32 paint places = true := by decide +kernel

theorem long : tableOK 217 32 15 15 paint places offsets = true := by decide +kernel

theorem limit : 217 ≤ (15-1)*(15+1) := by decide +kernel

theorem good_colouring_3_15_217 : GoodColouring 217 15 (translated paint) :=
  translateGood indexed short long limit

theorem exists_good_colouring_3_15_217 : ∃ c : Nat → Bool, GoodColouring 217 15 c :=
  ⟨_, good_colouring_3_15_217⟩

/-- This is a lower bound. No claim is made about a matching upper bound. -/
theorem W_3_15_lower (n : Nat)
    (h : ∀ c, Mono c true 3 n ∨ Mono c false 15 n) : 218 ≤ n :=
  lowerBound indexed short long limit n h

end MixedBound15N217

namespace MixedBound16N237
open MixedCertificate

/- One-based mask from Crystal_FormalConj_Green14_W3_16_gt_237.lean, shifted down by one bit.
   Red positions on [0,236]. Both colors are tested for every positive difference. -/
def paint : Nat → Bool := shade 0x60010140882006200050022009008000c045020080040016300208100

def places : Nat → Nat := position 0x710e11a8330650c317e2e4570ad1522684c08d1121fc3e0730c61882d0560a8134218360500981282104005407808

def lookup : Nat → Nat := address 0x21200000000000000000000000001f000000000000001e001d0000000000001c0000001b00000000001a000000000000000000001918000000170000000000000000000000000000160015000000000000000000001400000013000000000000000000120000110000000000000000100000000000000000000000000000000f0e000000000000000d0000000c000b0000000000000a0000000000000000000900000000000000000000000008000000000000000000000000000700060500000004030000000000000000000002000000000001000000000000000000000000000000

def offsets : Nat → Nat
  | 0 => 0xc1c118314a00338128324220f0070c118930d0400c0285188
  | 1 => 0x300e04234504900d0443451cc0c100a10e18038108508b1c4
  | 2 => 0x460ca10628420008d3020c108f2483001810c11c2305
  | 3 => 0x430600f1820cd04024e1c72832400423050c9142
  | 4 => 0x892420453443842822411492c500030410a046103
  | 5 => 0x1461011883410091c434710a001003306081189
  | 6 => 0x32431cb3810092412860041cb00c104145043
  | 7 => 0x4600a1070c334110c00134204408a20b101
  | 8 => 0x28900e0c22892c41812403010c4084106
  | 9 => 0x210508d2cb2422400c80450c3084
  | 10 => 0xc318b0c10013811c00cb0c12c8183
  | 11 => 0x1832882401813cc0401441830430c7
  | 12 => 0x1020020892c008234d3810cd
  | 13 => 0xd342102080046082206046
  | 14 => 0x1420c00813080823c1
  | _ => 0

theorem indexed : indexOK 237 34 paint places lookup = true := by decide +kernel

theorem short : pairOK 34 paint places = true := by decide +kernel

theorem long : tableOK 237 34 16 15 paint places offsets = true := by decide +kernel

theorem limit : 237 ≤ (16-1)*(15+1) := by decide +kernel

theorem good_colouring_3_16_237 : GoodColouring 237 16 (translated paint) :=
  translateGood indexed short long limit

theorem exists_good_colouring_3_16_237 : ∃ c : Nat → Bool, GoodColouring 237 16 c :=
  ⟨_, good_colouring_3_16_237⟩

/-- This is a lower bound. No claim is made about a matching upper bound. -/
theorem W_3_16_lower (n : Nat)
    (h : ∀ c, Mono c true 3 n ∨ Mono c false 16 n) : 238 ≤ n :=
  lowerBound indexed short long limit n h

end MixedBound16N237

namespace MixedBound17N278
open MixedCertificate

/- One-based mask from Crystal_FormalConj_Green14_W3_17_gt_278.lean, shifted down by one bit.
   Red positions on [0,277]. Both colors are tested for every positive difference. -/
def paint : Nat → Bool := shade 0x2041100204100c00a04050080050000803300400028004028081400c0208100220810

def places : Nat → Nat := position 0x222428821001ea3b8740df1bc34c688ca1843005b8aa15025c4688c1122203f06d0d61782a8530961102103706c0b41382002a04405804

def lookup : Nat → Nat := address 0x2700000000000026000000000025000000240000000000000000000023000000000000220000000000210000000000000000201f000000000000000000001e001d0000000000001c000000000000001b001a0000000000000000190000000000000000000000001800170000000000000000000000000000000016000000000000000000151400001312000000000000000000110000000000000000000000000000000010000f0000000000000000000000000e00000000000000000d000c000000000000000b0000000000000a0009000000000000000000000807000000000000000006000000000005000000000000040000000000000000000003000000020000000000010000000000000000000000

def offsets : Nat → Nat
  | 0 => 0x50ca18520028118704830140900200940130804718128020518a0c5184
  | 1 => 0x808a1050090c030a00f10d04110d00f2800cc00914408a20108d142
  | 2 => 0x900cb0842421c44082401042091021d01022430812c5101403047
  | 3 => 0x2040491851474060002862871450501840890c814018608d101
  | 4 => 0x473822c114a00140508a40108b0c7042388081180343089
  | 5 => 0x30c91842ca1861060c328b24404400508a00e0400c5249
  | 6 => 0x3850c11c10c81474100030c108900e0c20071c008f303
  | 7 => 0x30e2032c330308200830b10404c08e1c7106080048084
  | 8 => 0x862c014b1c01470020c124720140f0c0081185
  | 9 => 0x893c90091410c018f2c80040c604610020304e
  | 10 => 0x100530c0044030400432c11874012c03c6101
  | 11 => 0x510700708204914a0070421040400ce1ce
  | 12 => 0xc19000940900c005241182180104143
  | 13 => 0x10f3c10410c30041d004e14004c189
  | 14 => 0x201014c38c0030843412402c1243
  | 15 => 0x334508800a208083040144042
  | 16 => 0x800cd201
  | _ => 0

theorem indexed : indexOK 278 40 paint places lookup = true := by decide +kernel

theorem short : pairOK 40 paint places = true := by decide +kernel

theorem long : tableOK 278 40 17 17 paint places offsets = true := by decide +kernel

theorem limit : 278 ≤ (17-1)*(17+1) := by decide +kernel

theorem good_colouring_3_17_278 : GoodColouring 278 17 (translated paint) :=
  translateGood indexed short long limit

theorem exists_good_colouring_3_17_278 : ∃ c : Nat → Bool, GoodColouring 278 17 c :=
  ⟨_, good_colouring_3_17_278⟩

/-- This is a lower bound. No claim is made about a matching upper bound. -/
theorem W_3_17_lower (n : Nat)
    (h : ∀ c, Mono c true 3 n ∨ Mono c false 17 n) : 279 ≤ n :=
  lowerBound indexed short long limit n h

end MixedBound17N278

namespace MixedBound18N311
open MixedCertificate

/- One-based mask from Crystal_FormalConj_Green14_W3_18_gt_311.lean, shifted down by one bit.
   Red positions on [0,310]. Both colors are tested for every positive difference. -/
def paint : Nat → Bool := shade 0x1008800031800408020200d840101080010020020040008404010d802020081000c6000088040

def places : Nat → Nat := position 0x981272464448810c2163f87b8ed1ca36c6d0d81ae348640c01762b0508951141ec3b06e0c817c2f05c0b61442483f0700ac1502604a04c07806

def lookup : Nat → Nat := address 0x2900000000000000002800000027000000000000000000000000000000000026250000002423000000000000000000000000220000000000002100000000000000000020000000000000001f0000000000000000001e1d001c1b000000001a000000000000000000190000000000000018000000001700000000000000000000000000001600000000000000000000150000000000000000000000140000000000000000000013000000000000000000000000000012000000001100000000000000100000000000000000000f000000000e0d000c0b0000000000000000000a000000000000000900000000000000000008000000000000070000000000000000000000000605000000040300000000000000000000000000000000000200000001000000000000000000000000000000

def offsets : Nat → Nat
  | 0 => 0x34400c03062472400401091c438a2ca3841c91000402472463000c0443206
  | 1 => 0x83c10862440c444004210334930540c24310d0800440c444918108804f1c3
  | 2 => 0x14624514b00004414d10c0d111130510100034514b24614114808c182
  | 3 => 0x804620c0010c118440244f1014460c10100462043002050070c124e
  | 4 => 0x4938f00120008a34f08044100a3cd0480440c900038f2431c7043
  | 5 => 0x8218f20120f20e0880023c60821443c20021c53cf0860c1
  | 6 => 0xc624618d0c60cd4490420c01811083033c008b145086
  | 7 => 0x34920740020e0400c90034052c634214304010b085247
  | 8 => 0x53c524114e0403810433c804304201110028a3c4087
  | 9 => 0xe04800b3c71801003c110738c1c40430c004910420a
  | 10 => 0x1891433cf0011033cf3430c11c30c11800c120b14a
  | 11 => 0x481cc3040831c50810c21c71840403080430d0
  | 12 => 0x42c200244118e00208e1c54003030c11c7
  | 13 => 0x28f0031cb04740714208610004c147043
  | 14 => 0x2c810c1090820c6382080181106181
  | 15 => 0x1008100538508210334008604d14c
  | 16 => 0x600c1033050821400c208140b
  | 17 => 0x530204c
  | _ => 0

theorem indexed : indexOK 311 42 paint places lookup = true := by decide +kernel

theorem short : pairOK 42 paint places = true := by decide +kernel

theorem long : tableOK 311 42 18 18 paint places offsets = true := by decide +kernel

theorem limit : 311 ≤ (18-1)*(18+1) := by decide +kernel

theorem good_colouring_3_18_311 : GoodColouring 311 18 (translated paint) :=
  translateGood indexed short long limit

theorem exists_good_colouring_3_18_311 : ∃ c : Nat → Bool, GoodColouring 311 18 c :=
  ⟨_, good_colouring_3_18_311⟩

/-- This is a lower bound. No claim is made about a matching upper bound. -/
theorem W_3_18_lower (n : Nat)
    (h : ∀ c, Mono c true 3 n ∨ Mono c false 18 n) : 312 ≤ n :=
  lowerBound indexed short long limit n h

end MixedBound18N311

namespace MixedBound19N348
open MixedCertificate

/- One-based mask from Crystal_FormalConj_Green14_W3_19_gt_348.lean, shifted down by one bit.
   Red positions on [0,347]. Both colors are tested for every positive difference. -/
def paint : Nat → Bool := shade 0x3004000c4100900200010020208c1001008100404200008001880812040000a004001980002010600900420

def places : Nat → Nat := position 0xac95829c4fc9f13a2684ac9411d2184047c8f31de3b8740dc1a6330610ba16a28c4a09311e21c4007d0ec18c3085609011c220430620a01102102e05005005

def lookup : Nat → Nat := address 0x2d2c0000000000000000002b00000000000000000000000000002a290000002800000000002700000000000000002600002500000000000000000000240000000000000000000000000000000023000000000000000000002200000000000000210000000000200000001f1e00000000001d00000000000000000000001c00000000000000001b0000000000001a000000000000000000190000000000000018000000001700000000000000000000000000000000001600000000000000000000000000001514000000130000000000000012000000000000110000100000000000000f0000000000000000000000000000000000000e000d000000000000000000000c000000000000000000000000000b0a0000090800000000000000000000000000000000000700000000000000000600000000000504000000000000000000030000020000000000000000000100000000000000000000

def offsets : Nat → Nat
  | 0 => 0x3800c52022902871430052c81891c444e0031c608648128d002011205009089105
  | 1 => 0x8914634d0c204e08534710338848704324410c00f18c04120d087106108085
  | 2 => 0x29030b0452410c230e1491443100c40092c630810024508130e0071010cb
  | 3 => 0x18604d01220218328140b34300110d4081873460002c6303284146142045
  | 4 => 0x91010043101811003824004020414894840890094021810c100610d381
  | 5 => 0x14524021022cf3c128210528648808408c00a1c70c200114320c
  | 6 => 0x200621238730a0c01c01821410d140d0c80060520c2009043287
  | 7 => 0x3803051812c030638548318724314348114508e08a002201105
  | 8 => 0x464902d20440ce2c21412010064042cb0470c3004402048
  | 9 => 0x20a04e04000d1093ca1021113ca00100b1061880030871c1
  | 10 => 0x48504a0c500b18c3811c214014f0c004a0c600b306083
  | 11 => 0x2421882851070c81910c304904008114f003207106
  | 12 => 0x5000604a34f14308100024d2403c204500b1450cb
  | 13 => 0x120c18114e1c038118210004a0c100d285151
  | 14 => 0x112c034218100c1c410018110c002091309
  | 15 => 0x124008228a20e1cc4803c2045001102088
  | 16 => 0x883410853c52001d220100404f142
  | 17 => 0xc104309140015014a002201244
  | 18 => 0x148204f
  | _ => 0

theorem indexed : indexOK 348 46 paint places lookup = true := by decide +kernel

theorem short : pairOK 46 paint places = true := by decide +kernel

theorem long : tableOK 348 46 19 19 paint places offsets = true := by decide +kernel

theorem limit : 348 ≤ (19-1)*(19+1) := by decide +kernel

theorem good_colouring_3_19_348 : GoodColouring 348 19 (translated paint) :=
  translateGood indexed short long limit

theorem exists_good_colouring_3_19_348 : ∃ c : Nat → Bool, GoodColouring 348 19 c :=
  ⟨_, good_colouring_3_19_348⟩

/-- This is a lower bound. No claim is made about a matching upper bound. -/
theorem W_3_19_lower (n : Nat)
    (h : ∀ c, Mono c true 3 n ∨ Mono c false 19 n) : 349 ≤ n :=
  lowerBound indexed short long limit n h

end MixedBound19N348

namespace MixedBound20N388
open MixedCertificate

/- One-based mask from Crystal_FormalConj_Green14_W3_20_gt_388.lean, shifted down by one bit.
   Red positions on [0,387]. Both colors are tested for every positive difference. -/
def paint : Nat → Bool := shade 0x1001080a10004010a00063401000020085044008000402000100220a10040000802c6000508020008501080080000

def places : Nat → Nat := position 0x2e0590af9572aa540a11382664c49112123a4708d1101fa3cc770ec1cc3886b8c617a2b05089d12e254480860e61a4338660c4184290500961041982e0580900f813

def lookup : Nat → Nat := address 0x2f00000000000000000000002e000000002d000000000000002c002b000000002a000000000000000000000000002900000000000000000028000000002700260000000000000000000000000000252400000023220021000000000000000000200000000000000000000000000000000000001f0000000000000000001e000000001d001c00000000001b0000001a00000000000000000000190000000000000000000000000000000018000000000000000017000000000000000000000000000000001600000000000000000000150000001400000000001300120000000011000000000000000000100000000000000000000000000000000000000f0000000000000000000e000d0c0000000b0a00000000000000000000000000000900080000000007000000000000000000060000000000000000000000000005000000000400030000000000000002000000000100000000000000000000000000000000000000000000000000000000000000

def offsets : Nat → Nat
  | 0 => 0x2c41c110d24404e0030012522440450ca40840a0c504425224100300e04424d1011c42d3
  | 1 => 0x30091844002870420043c440008134d30c34108034440400f0421c0284190003245252
  | 2 => 0x61c42c41480400cb3042c10c43824511010ce10b30300b0441481072c61040ce18c
  | 3 => 0x2081c30060421cf2880401863cf1803c118f20a0870010cf18714820110210b409
  | 4 => 0x40510404ca0421d24cc0811c00530522800021000530110401034d018d
  | 5 => 0x14634500138d20820f00120f14d04614038210d0c514a2812872070c6
  | 6 => 0x14b0051c20c63c34821804051cf1404821002c11c03461cd08610614e
  | 7 => 0x63c31c73c31c03c73c61433c00471030863c02030c548408a20a
  | 8 => 0x1001452122040834c54c30490424850c32c7084285403207084
  | 9 => 0x944e00334024034624504e08025120004c0492431842880c8
  | 10 => 0x2ca14810a0d010b4020410891cd0c32c50811091c90c4344
  | 11 => 0x3470860070842cc34604208814044320304814e108203
  | 12 => 0xc08c0060c32d24830c80801431c244b0c1086346205
  | 13 => 0x31c224e28e0450032861431852850c21d0043083487
  | 14 => 0x201012185000442186287246142101352085
  | 15 => 0x10cb1d34c1042242111193186242045105
  | 16 => 0x4d1c10111c11422c2348112349181183
  | 17 => 0xc21108c0450c228215120d10d042
  | 18 => 0x30473120811c5202142204145181
  | 19 => 0x3c20c2144204
  | _ => 0

theorem indexed : indexOK 388 48 paint places lookup = true := by decide +kernel

theorem short : pairOK 48 paint places = true := by decide +kernel

theorem long : tableOK 388 48 20 20 paint places offsets = true := by decide +kernel

theorem limit : 388 ≤ (20-1)*(20+1) := by decide +kernel

theorem good_colouring_3_20_388 : GoodColouring 388 20 (translated paint) :=
  translateGood indexed short long limit

theorem exists_good_colouring_3_20_388 : ∃ c : Nat → Bool, GoodColouring 388 20 c :=
  ⟨_, good_colouring_3_20_388⟩

/-- This is a lower bound. No claim is made about a matching upper bound. -/
theorem W_3_20_lower (n : Nat)
    (h : ∀ c, Mono c true 3 n ∨ Mono c false 20 n) : 389 ≤ n :=
  lowerBound indexed short long limit n h

end MixedBound20N388

namespace MixedBound24N592
open MixedCertificate

/- One-based mask from Crystal_FormalConj_Green14_W3_24_gt_592.lean, shifted down by one bit.
   Red positions on [0,591]. Both colors are tested for every positive difference. -/
def paint : Nat → Bool := shade 0x4000080004202050002300808100000c40400040460000122020080001408000020200404000010280001004044800006202000202300000810100c4000a0404200010000200000

def places : Nat → Nat := position 0x11d22742c84504a024007c4f69ec3c676cea1bf37c6e8d91a2334658ca9802fa5e4b89672a8548a593525a4888d1041fa3ec740de1ac348678ba1722d45689d12a2444807b0e81b0318620bc13c2684607c0e414015

def lookup : Nat → Nat := address 0x3d0000000000000000000000000000000000003c000000000000000000000000000000003b000000003a000000000000003900000000000038003700000000000000000000000000003600000035340000000000000000330000000000000032000000000000310000000000000000000000000000000000000000302f0000002e000000000000002d0000000000000000000000000000002c000000000000002b0000002a29000000000000000000000000000000000000000028000027000000260000000000000025000000000000000000240000000000000000000000000000000000002300220000000000002100000000000000000000000000000000000000000020000000000000001f000000000000000000001e000000000000001d0000000000000000000000000000000000000000001c0000000000001b001a00000000000000000000000000000000000019000000000000000000180000000000000017000000160000150000000000000000000000000000000000000000141300000012000000000000001100000000000000000000000000000010000000000000000f0000000e0d00000000000000000000000000000000000000000c0000000000000b000000000000000a000000000000000009080000000700000000000000000000000000000600050000000000000400000000000000030000000002000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000

def offsets : Nat → Nat
  | 0 => 0x4901071813830081c65000c73c70c05020c72520465472875460522470c25000c73c70c05061c8003381187110495
  | 1 => 0x44a0c900b0491032cd2810c70c150a2c10c454034a0d70ca5c03440c154b2810c70c150a3432c404900b0c9291294
  | 2 => 0x1021063421441902831c70cd1802831551824c93c824f0864c50c01952831c70cd18a1021501060843492d4347
  | 3 => 0x440114640004304055414005529018e04b0532d318e0402854000430405541811550044050444084cf14a
  | 4 => 0x220e00f24c1c024430204c3c924525215024905224230400f24c1c024c08804008f38200548f4cb108
  | 5 => 0x528b0430c118d0d304228b5c91074041d144908140328b0430c118d5c50c24ca2c31461053060ca352
  | 6 => 0xd00c508f00648908048e30618044251130008e2460d20c50801923c124201014e18815034b203
  | 7 => 0xf08e00a3c844800500914949600848258800100428f44008a38f20200a30624708d30c1c5
  | 8 => 0x304e1c01cc3c229000a4411d10d01cc3c30c618e0c00463870034050c61cd20409340b
  | 9 => 0x1871040843c25841004044155461c43c31841961001011cd3c108f1c914b389306084
  | 10 => 0x5300604e3464d304334108e4d318504218d1c10c14d104118124f0c8406385347
  | 11 => 0x3c35140c82043c04c13c50010404c62c204f2541410943c250504918f183205309
  | 12 => 0x1450935821951100401041000441135461025920021454445411c91081cb0d4
  | 13 => 0xc804d20d58134434130108504c2870043c15823033022061500442882d4105
  | 14 => 0xd33003041ca10d30a5880021070131002412894031c21862813051c430e
  | 15 => 0x3852c710004d3872175c61c71080472c71031061cb0c2584047186249
  | 16 => 0x8140540a05014008214040008014a2851510cc1085823c1284354
  | 17 => 0x70414511c114044d0c704d08134319220b25614310a102050206
  | 18 => 0x4021465140060444830042872490c71c919154d0c5101103
  | 19 => 0x1130b1400c61c02870c40855c420b3031c52891c7183042
  | 20 => 0x2c028804420204520308320a14434c0d220a1472c1
  | 21 => 0x2000140041c11893520860c420f4042031ca393
  | 22 => 0x25700718e04224c4070833831044d22440c9
  | 23 => 0x3820043471c12021842910950c90ce104186
  | 24 => 0x40483421c7304087403283293
  | _ => 0

theorem indexed : indexOK 592 62 paint places lookup = true := by decide +kernel

theorem short : pairOK 62 paint places = true := by decide +kernel

theorem long : tableOK 592 62 24 25 paint places offsets = true := by decide +kernel

theorem limit : 592 ≤ (24-1)*(25+1) := by decide +kernel

theorem good_colouring_3_24_592 : GoodColouring 592 24 (translated paint) :=
  translateGood indexed short long limit

theorem exists_good_colouring_3_24_592 : ∃ c : Nat → Bool, GoodColouring 592 24 c :=
  ⟨_, good_colouring_3_24_592⟩

/-- This is a lower bound. No claim is made about a matching upper bound. -/
theorem W_3_24_lower (n : Nat)
    (h : ∀ c, Mono c true 3 n ∨ Mono c false 24 n) : 593 ≤ n :=
  lowerBound indexed short long limit n h

end MixedBound24N592
