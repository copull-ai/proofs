set_option genInjectivity false

namespace ShaStream

class Machine (S I : Type) where
  push : S → I → S

def run {S I : Type} [m : Machine S I] (seed : S) (input : Nat → I) : Nat → S
  | 0 => seed
  | t + 1 => m.push (run seed input t) (input t)

theorem advance {S I : Type} [m : Machine S I] (seed : S) (input : Nat → I) (t : Nat) :
    run seed input (t + 1) = m.push (run seed input t) (input t) := rfl

theorem preserve {S I : Type} [m : Machine S I] (P : Nat → S → Prop)
    (seed : S) (input : Nat → I) (start : P 0 seed)
    (step : ∀ t s, P t s → P (t + 1) (m.push s (input t))) (n : Nat) :
    P n (run seed input n) :=
  Nat.rec (motive := fun t => P t (run seed input t))
    start (fun t h => step t (run seed input t) h) n

theorem split {S I : Type} [m : Machine S I] (seed : S) (input : Nat → I) (n k : Nat) :
    run (run seed input n) (fun t => input (n + t)) k = run seed input (n + k) :=
  preserve (fun t s => s = run seed input (n + t))
    (run seed input n) (fun t => input (n + t)) rfl
    (fun t _ eq => congrArg (fun s => m.push s (input (n + t))) eq) k

theorem agree {S I : Type} [m : Machine S I] (other : Machine S I)
    (law : ∀ s i, m.push s i = other.push s i) (seed : S) (input : Nat → I) (n : Nat) :
    @run S I m seed input n = @run S I other seed input n :=
  @preserve S I m (fun t s => s = @run S I other seed input t) seed input rfl
    (fun t s eq => Eq.trans (law s (input t))
      (congrArg (fun x => other.push x (input t)) eq)) n

theorem oneStepIff {S I : Type} [m : Machine S I] (other : Machine S I) :
    (∀ s i, m.push s i = other.push s i) ↔
    (∀ seed input n, @run S I m seed input n = @run S I other seed input n) :=
  ⟨fun law => @agree S I m other law, fun all s i => all s (fun _ => i) 1⟩

end ShaStream

namespace ShaStream

theorem mapTwo {A B C : Type} (f : A → B → C) {x u : A} {y v : B}
    (hx : x = u) (hy : y = v) : f x y = f u v :=
  Eq.trans (congrArg (fun z => f z y) hx) (congrArg (f u) hy)

theorem mapThree {A B C D : Type} (f : A → B → C → D) {x u : A} {y v : B} {z w : C}
    (hx : x = u) (hy : y = v) (hz : z = w) : f x y z = f u v w :=
  Eq.trans (congrArg (fun p => f p y z) hx) (mapTwo (f u) hy hz)

-- The top bit after multiplying by 2^i modulo 2^32 is bit 31-i of the original word.
-- The scalar implementation uses UInt32 arithmetic and unsigned comparisons.
def high (x scale : UInt32) : UInt32 := (decide (2147483648 ≤ x * scale)).toUInt32

def mark (x scale : UInt32) : Bool :=
  decide (2147483648 ≤ (x.toNat * scale.toNat) % 4294967296)

theorem highExact (x scale : UInt32) : high x scale = (mark x scale).toUInt32 := rfl

def chDigit (a b c : UInt32) : UInt32 := a * b + (1 - a) * c

def majDigit (a b c : UInt32) : UInt32 := a * b + (a + b - 2 * a * b) * c

def xorDigit (a b c : UInt32) : UInt32 :=
  let ab := a + b - 2 * a * b
  ab + c - 2 * ab * c

def chBool (a b c : Bool) : Bool := cond a b c
def majBool (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)
def xorBool (a b c : Bool) : Bool := Bool.xor (Bool.xor a b) c

theorem chTruth (a b c : Bool) :
    chDigit a.toUInt32 b.toUInt32 c.toUInt32 = (chBool a b c).toUInt32 := by
  cases a <;> cases b <;> cases c <;> rfl

theorem majTruth (a b c : Bool) :
    majDigit a.toUInt32 b.toUInt32 c.toUInt32 = (majBool a b c).toUInt32 := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xorTruth (a b c : Bool) :
    xorDigit a.toUInt32 b.toUInt32 c.toUInt32 = (xorBool a b c).toUInt32 := by
  cases a <;> cases b <;> cases c <;> rfl

-- Read high bits first. Each step shifts the partial numeral left and appends one digit.
-- The fixed-width versions below specialize this recurrence to direct scalar calls.
def readHigh (p : UInt32 → UInt32) : Nat → UInt32
  | 0 => 0
  | n + 1 => 2 * readHigh p n + p (UInt32.ofNat (2 ^ n))

theorem readCongr {p q : UInt32 → UInt32} (same : ∀ i, p i = q i) (n : Nat) :
    readHigh p n = readHigh q n :=
  Nat.rec (motive := fun k => readHigh p k = readHigh q k) rfl
    (fun k eq => mapTwo (fun a b => 2 * a + b) eq (same (UInt32.ofNat (2 ^ k)))) n


@[inline] def read6 (p : UInt32 → UInt32) : UInt32 :=
  let h0 : UInt32 := 0
  let h1 := 2 * h0 + p 1
  let h2 := 2 * h1 + p 2
  let h3 := 2 * h2 + p 4
  let h4 := 2 * h3 + p 8
  let h5 := 2 * h4 + p 16
  let h6 := 2 * h5 + p 32
  h6

@[inline] def read7 (p : UInt32 → UInt32) : UInt32 :=
  let h6 : UInt32 := read6 p
  let h7 := 2 * h6 + p 64
  h7

@[inline] def read10 (p : UInt32 → UInt32) : UInt32 :=
  let h7 : UInt32 := read7 p
  let h8 := 2 * h7 + p 128
  let h9 := 2 * h8 + p 256
  let h10 := 2 * h9 + p 512
  h10

@[inline] def read13 (p : UInt32 → UInt32) : UInt32 :=
  let h10 : UInt32 := read10 p
  let h11 := 2 * h10 + p 1024
  let h12 := 2 * h11 + p 2048
  let h13 := 2 * h12 + p 4096
  h13

@[inline] def read14 (p : UInt32 → UInt32) : UInt32 :=
  let h13 : UInt32 := read13 p
  let h14 := 2 * h13 + p 8192
  h14

@[inline] def read15 (p : UInt32 → UInt32) : UInt32 :=
  let h14 : UInt32 := read14 p
  let h15 := 2 * h14 + p 16384
  h15

@[inline] def read19 (p : UInt32 → UInt32) : UInt32 :=
  let h15 : UInt32 := read15 p
  let h16 := 2 * h15 + p 32768
  let h17 := 2 * h16 + p 65536
  let h18 := 2 * h17 + p 131072
  let h19 := 2 * h18 + p 262144
  h19

@[inline] def read21 (p : UInt32 → UInt32) : UInt32 :=
  let h19 : UInt32 := read19 p
  let h20 := 2 * h19 + p 524288
  let h21 := 2 * h20 + p 1048576
  h21

@[inline] def read22 (p : UInt32 → UInt32) : UInt32 :=
  let h21 : UInt32 := read21 p
  let h22 := 2 * h21 + p 2097152
  h22

@[inline] def read25 (p : UInt32 → UInt32) : UInt32 :=
  let h22 : UInt32 := read22 p
  let h23 := 2 * h22 + p 4194304
  let h24 := 2 * h23 + p 8388608
  let h25 := 2 * h24 + p 16777216
  h25

@[inline] def read26 (p : UInt32 → UInt32) : UInt32 :=
  let h25 : UInt32 := read25 p
  let h26 := 2 * h25 + p 33554432
  h26

@[inline] def read29 (p : UInt32 → UInt32) : UInt32 :=
  let h26 : UInt32 := read26 p
  let h27 := 2 * h26 + p 67108864
  let h28 := 2 * h27 + p 134217728
  let h29 := 2 * h28 + p 268435456
  h29

@[inline] def read30 (p : UInt32 → UInt32) : UInt32 :=
  let h29 : UInt32 := read29 p
  let h30 := 2 * h29 + p 536870912
  h30

@[inline] def read32 (p : UInt32 → UInt32) : UInt32 :=
  let h30 : UInt32 := read30 p
  let h31 := 2 * h30 + p 1073741824
  let h32 := 2 * h31 + p 2147483648
  h32

theorem read7Exact (p : UInt32 → UInt32) : read7 p = readHigh p 7 := rfl
theorem read10Exact (p : UInt32 → UInt32) : read10 p = readHigh p 10 := rfl
theorem read13Exact (p : UInt32 → UInt32) : read13 p = readHigh p 13 := rfl
theorem read14Exact (p : UInt32 → UInt32) : read14 p = readHigh p 14 := rfl
theorem read15Exact (p : UInt32 → UInt32) : read15 p = readHigh p 15 := rfl
theorem read19Exact (p : UInt32 → UInt32) : read19 p = readHigh p 19 := rfl
theorem read21Exact (p : UInt32 → UInt32) : read21 p = readHigh p 21 := rfl
theorem read22Exact (p : UInt32 → UInt32) : read22 p = readHigh p 22 := rfl
theorem read25Exact (p : UInt32 → UInt32) : read25 p = readHigh p 25 := rfl
theorem read26Exact (p : UInt32 → UInt32) : read26 p = readHigh p 26 := rfl
theorem read29Exact (p : UInt32 → UInt32) : read29 p = readHigh p 29 := rfl
theorem read30Exact (p : UInt32 → UInt32) : read30 p = readHigh p 30 := rfl
theorem read32Exact (p : UInt32 → UInt32) : read32 p = readHigh p 32 := rfl

def choose (x y z : UInt32) : UInt32 :=
  read32 (fun i => chDigit (high x i) (high y i) (high z i))

def majority (x y z : UInt32) : UInt32 :=
  read32 (fun i => majDigit (high x i) (high y i) (high z i))

def xor3 (x y z : UInt32) : UInt32 :=
  read32 (fun i => xorDigit (high x i) (high y i) (high z i))

def byColumn (gate : Bool → Bool → Bool → Bool) (x y z : UInt32) : UInt32 :=
  readHigh (fun i => (gate (mark x i) (mark y i) (mark z i)).toUInt32) 32

theorem chooseExact (x y z : UInt32) : choose x y z = byColumn chBool x y z :=
  Eq.trans (read32Exact (fun i => chDigit (high x i) (high y i) (high z i)))
    (readCongr (fun i => chTruth (mark x i) (mark y i) (mark z i)) 32)

theorem majorityExact (x y z : UInt32) : majority x y z = byColumn majBool x y z :=
  Eq.trans (read32Exact (fun i => majDigit (high x i) (high y i) (high z i)))
    (readCongr (fun i => majTruth (mark x i) (mark y i) (mark z i)) 32)

theorem xor3Exact (x y z : UInt32) : xor3 x y z = byColumn xorBool x y z :=
  Eq.trans (read32Exact (fun i => xorDigit (high x i) (high y i) (high z i)))
    (readCongr (fun i => xorTruth (mark x i) (mark y i) (mark z i)) 32)

end ShaStream

namespace ShaStream

-- A right rotation by r adds two disjoint parts. The integer proof of twoParts below
-- identifies the top 32-r bits as a quotient and proves the final sum fits.
def leading (x : UInt32) (n : Nat) : UInt32 :=
  readHigh (fun i => (mark x i).toUInt32) n

def rotate (x : UInt32) (r : Nat) : UInt32 :=
  x * UInt32.ofNat (2 ^ (32 - r)) + leading x (32 - r)

def shr (x : UInt32) (r : Nat) : UInt32 := leading x (32 - r)

def sumBits (i j k : Nat) (x : UInt32) : UInt32 :=
  byColumn xorBool (rotate x i) (rotate x j) (rotate x k)

def scheduleBits (i j k : Nat) (x : UInt32) : UInt32 :=
  byColumn xorBool (rotate x i) (rotate x j) (shr x k)


def r2 (x : UInt32) : UInt32 := x * 1073741824 + read30 (high x)
theorem r2Exact (x : UInt32) : r2 x = rotate x 2 :=
  congrArg (fun y => x * 1073741824 + y) (read30Exact (high x))

def r6 (x : UInt32) : UInt32 := x * 67108864 + read26 (high x)
theorem r6Exact (x : UInt32) : r6 x = rotate x 6 :=
  congrArg (fun y => x * 67108864 + y) (read26Exact (high x))

def r7 (x : UInt32) : UInt32 := x * 33554432 + read25 (high x)
theorem r7Exact (x : UInt32) : r7 x = rotate x 7 :=
  congrArg (fun y => x * 33554432 + y) (read25Exact (high x))

def r11 (x : UInt32) : UInt32 := x * 2097152 + read21 (high x)
theorem r11Exact (x : UInt32) : r11 x = rotate x 11 :=
  congrArg (fun y => x * 2097152 + y) (read21Exact (high x))

def r13 (x : UInt32) : UInt32 := x * 524288 + read19 (high x)
theorem r13Exact (x : UInt32) : r13 x = rotate x 13 :=
  congrArg (fun y => x * 524288 + y) (read19Exact (high x))

def r17 (x : UInt32) : UInt32 := x * 32768 + read15 (high x)
theorem r17Exact (x : UInt32) : r17 x = rotate x 17 :=
  congrArg (fun y => x * 32768 + y) (read15Exact (high x))

def r18 (x : UInt32) : UInt32 := x * 16384 + read14 (high x)
theorem r18Exact (x : UInt32) : r18 x = rotate x 18 :=
  congrArg (fun y => x * 16384 + y) (read14Exact (high x))

def r19 (x : UInt32) : UInt32 := x * 8192 + read13 (high x)
theorem r19Exact (x : UInt32) : r19 x = rotate x 19 :=
  congrArg (fun y => x * 8192 + y) (read13Exact (high x))

def r22 (x : UInt32) : UInt32 := x * 1024 + read10 (high x)
theorem r22Exact (x : UInt32) : r22 x = rotate x 22 :=
  congrArg (fun y => x * 1024 + y) (read10Exact (high x))

def r25 (x : UInt32) : UInt32 := x * 128 + read7 (high x)
theorem r25Exact (x : UInt32) : r25 x = rotate x 25 :=
  congrArg (fun y => x * 128 + y) (read7Exact (high x))

def s3 (x : UInt32) : UInt32 := read29 (high x)
theorem s3Exact (x : UInt32) : s3 x = shr x 3 := read29Exact (high x)

def s10 (x : UInt32) : UInt32 := read22 (high x)
theorem s10Exact (x : UInt32) : s10 x = shr x 10 := read22Exact (high x)

def big0 (x : UInt32) : UInt32 := xor3 (r2 x) (r13 x) (r22 x)
theorem big0Exact (x : UInt32) :
    big0 x = sumBits 2 13 22 x :=
  Eq.trans (xor3Exact (r2 x) (r13 x) (r22 x))
    (mapThree (byColumn xorBool) (r2Exact x) (r13Exact x) (r22Exact x))

def big1 (x : UInt32) : UInt32 := xor3 (r6 x) (r11 x) (r25 x)
theorem big1Exact (x : UInt32) :
    big1 x = sumBits 6 11 25 x :=
  Eq.trans (xor3Exact (r6 x) (r11 x) (r25 x))
    (mapThree (byColumn xorBool) (r6Exact x) (r11Exact x) (r25Exact x))

def small0 (x : UInt32) : UInt32 := xor3 (r7 x) (r18 x) (s3 x)
theorem small0Exact (x : UInt32) :
    small0 x = scheduleBits 7 18 3 x :=
  Eq.trans (xor3Exact (r7 x) (r18 x) (s3 x))
    (mapThree (byColumn xorBool) (r7Exact x) (r18Exact x) (s3Exact x))

def small1 (x : UInt32) : UInt32 := xor3 (r17 x) (r19 x) (s10 x)
theorem small1Exact (x : UInt32) :
    small1 x = scheduleBits 17 19 10 x :=
  Eq.trans (xor3Exact (r17 x) (r19 x) (s10 x))
    (mapThree (byColumn xorBool) (r17Exact x) (r19Exact x) (s10Exact x))

def plus (x y : UInt32) : UInt32 := x + y

def expand (w0 w1 w9 w14 : UInt32) : UInt32 :=
  plus (plus (plus w0 (small0 w1)) w9) (small1 w14)

def first (h e f g k w : UInt32) : UInt32 :=
  plus (plus (plus (plus h (big1 e)) (choose e f g)) k) w

def second (a b c : UInt32) : UInt32 := plus (big0 a) (majority a b c)

def pack (a b c d : UInt8) : UInt32 :=
  ((a.toUInt32 * 256 + b.toUInt32) * 256 + c.toUInt32) * 256 + d.toUInt32

-- The byte cursor runs from 0 to 63. Its branch observes the public position.
def next (i : UInt32) : UInt32 := if i = 63 then 0 else i + 1

theorem plusExact (x y : UInt32) :
    (plus x y).toNat = (x.toNat + y.toNat) % 4294967296 := rfl

theorem expandCode (a b c d : UInt32) :
    expand a b c d = a + small0 b + c + small1 d := rfl

theorem firstCode (h e f g k w : UInt32) :
    first h e f g k w = h + big1 e + choose e f g + k + w := rfl

theorem secondCode (a b c : UInt32) : second a b c = big0 a + majority a b c := rfl

theorem expandExact (a b c d : UInt32) :
    expand a b c d = a + scheduleBits 7 18 3 b + c + scheduleBits 17 19 10 d :=
  Eq.trans (expandCode a b c d)
    (mapTwo (fun x y => a + x + c + y) (small0Exact b) (small1Exact d))

theorem firstExact (h e f g k w : UInt32) :
    first h e f g k w = h + sumBits 6 11 25 e + byColumn chBool e f g + k + w :=
  Eq.trans (firstCode h e f g k w)
    (mapTwo (fun x y => h + x + y + k + w) (big1Exact e) (chooseExact e f g))

theorem secondExact (a b c : UInt32) :
    second a b c = sumBits 2 13 22 a + byColumn majBool a b c :=
  Eq.trans (secondCode a b c)
    (mapTwo (fun x y => x + y) (big0Exact a) (majorityExact a b c))

theorem packCode (a b c d : UInt8) :
    pack a b c d =
      ((a.toUInt32 * 256 + b.toUInt32) * 256 + c.toUInt32) * 256 + d.toUInt32 := rfl

theorem nextCode (i : UInt32) : next i = (if i = 63 then 0 else i + 1) := rfl

end ShaStream

namespace ShaStream

theorem smallRemainder {n m : Nat} (h : n < m) : n % m = n :=
  Nat.casesOn (motive := fun v => v < m → v % m = v) n
    (fun _ => rfl)
    (fun k hk =>
      show (if m ≤ k + 1 then Nat.modCore (k + 1) m else k + 1) = k + 1 from
        ite_eq_right (Nat.not_le_of_lt hk)) h

theorem byteBound {x m : Nat} (hx : x < m) (b : UInt8) :
    x * 256 + b.toNat < m * 256 :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left b.toNat_lt_size (x * 256))
    (Eq.subst (motive := fun v => v ≤ m * 256) (Nat.succ_mul x 256)
      (Nat.mul_le_mul_right 256 hx))

theorem byteExact {x : UInt32} {n m : Nat} (b : UInt8) (eq : x.toNat = n)
    (hn : n < m) (hm : m * 256 ≤ 4294967296) :
    (x * 256 + b.toUInt32).toNat = n * 256 + b.toNat :=
  have bound : n * 256 + b.toNat < 4294967296 :=
    Nat.lt_of_lt_of_le (byteBound hn b) hm
  have product : n * 256 < 4294967296 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) bound
  Eq.trans (congrArg (fun v => (v * 256 % 4294967296 + b.toNat) % 4294967296) eq)
    (Eq.trans (congrArg (fun v => (v + b.toNat) % 4294967296)
      (smallRemainder product)) (smallRemainder bound))

theorem packExact (a b c d : UInt8) :
    (pack a b c d).toNat = ((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat :=
  have h1 := a.toNat_lt_size
  have h2 := byteBound h1 b
  have h3 := byteBound h2 c
  have e1 : a.toUInt32.toNat = a.toNat := rfl
  have e2 := byteExact b e1 h1 (by decide)
  have e3 := byteExact c e2 h2 (by decide)
  Eq.trans (congrArg UInt32.toNat (packCode a b c d)) (byteExact d e3 h3 (by decide))

theorem nextExact (i : UInt32) :
    (next i).toNat = if i = 63 then 0 else (i.toNat + 1) % 4294967296 :=
  Decidable.byCases (p := i = 63)
    (fun eq => Eq.trans (congrArg UInt32.toNat
      (Eq.trans (nextCode i) (ite_eq_left eq))) (Eq.symm (ite_eq_left eq)))
    (fun ne => Eq.trans (congrArg UInt32.toNat
      (Eq.trans (nextCode i) (ite_eq_right ne))) (Eq.symm (ite_eq_right ne)))

theorem belowLast {i : UInt32} (bound : i.toNat < 64) (ne : i ≠ 63) : i.toNat < 63 :=
  Or.elim (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ bound))
    (fun h => False.elim (ne (UInt32.toNat.inj h))) (fun h => h)

theorem nextLow {i : UInt32} (bound : i.toNat < 64) (ne : i ≠ 63) :
    (next i).toNat = i.toNat + 1 :=
  Eq.trans (nextExact i) (Eq.trans (ite_eq_right ne)
    (smallRemainder (Nat.lt_trans (Nat.succ_lt_succ (belowLast bound ne)) (by decide))))

theorem nextBoundary (i : UInt32) (bound : i.toNat < 64) :
    next i = 0 ↔ i = 63 :=
  ⟨fun zero => Decidable.byCases (p := i = 63) (fun h => h)
    (fun ne => False.elim ((Nat.ne_of_gt (Nat.succ_pos i.toNat))
      (Eq.trans (Eq.symm (nextLow bound ne)) (congrArg UInt32.toNat zero)))),
   fun eq => Eq.trans (nextCode i) (ite_eq_left eq)⟩

theorem nextBound (i : UInt32) (bound : i.toNat < 64) : (next i).toNat < 64 :=
  Decidable.byCases (p := i = 63)
    (fun eq => Eq.subst (motive := fun v : UInt32 => v.toNat < 64)
      (Eq.symm ((nextBoundary i bound).mpr eq)) (by decide))
    (fun ne => Eq.subst (motive := fun v => v < 64)
      (Eq.symm (nextLow bound ne)) (Nat.succ_lt_succ (belowLast bound ne)))

def finishCount (blocks : Nat) (i : UInt32) : Nat := if i = 63 then blocks + 1 else blocks

theorem counted (blocks : Nat) (i : UInt32) (bound : i.toNat < 64) :
    64 * finishCount blocks i + (next i).toNat = 64 * blocks + i.toNat + 1 :=
  Decidable.byCases (p := i = 63)
    (fun eq => Eq.subst
      (motive := fun j => 64 * finishCount blocks j + (next j).toNat = 64 * blocks + j.toNat + 1)
      (Eq.symm eq) (Nat.mul_succ 64 blocks))
    (fun ne =>
      mapTwo (fun x y => 64 * x + y) (show finishCount blocks i = blocks from ite_eq_right ne)
        (nextLow bound ne))

def addN (a b : Nat) : Nat := (a + b) % 4294967296
def subN (a b : Nat) : Nat := (4294967296 - b + a) % 4294967296
def mulN (a b : Nat) : Nat := (a * b) % 4294967296

theorem chArithmetic (a b c : UInt32) :
    (chDigit a b c).toNat =
      addN (mulN a.toNat b.toNat) (mulN (subN 1 a.toNat) c.toNat) := rfl

theorem majArithmetic (a b c : UInt32) :
    (majDigit a b c).toNat =
      addN (mulN a.toNat b.toNat)
        (mulN (subN (addN a.toNat b.toNat) (mulN (mulN 2 a.toNat) b.toNat)) c.toNat) := rfl

theorem xorArithmetic (a b c : UInt32) :
    (xorDigit a b c).toNat =
      let ab := subN (addN a.toNat b.toNat) (mulN (mulN 2 a.toNat) b.toNat)
      subN (addN ab c.toNat) (mulN (mulN 2 ab) c.toNat) := rfl

end ShaStream

namespace ShaStream

-- The following arithmetic derives a remainder from any bounded quotient decomposition.
theorem restoreGap {x y : Nat} (h : x ≤ y) : x + (y - x) = y :=
  Nat.rec (motive := fun a => ∀ b, a ≤ b → a + (b - a) = b)
    (fun b _ => Nat.zero_add b)
    (fun a prev b =>
      Nat.casesOn (motive := fun c => a + 1 ≤ c → a + 1 + (c - (a + 1)) = c) b
        (fun bad => False.elim (Nat.not_succ_le_zero _ bad))
        (fun c bound => Eq.trans
          (congrArg (fun z => a + 1 + z) (Nat.succ_sub_succ_eq_sub c a))
          (Eq.trans (Nat.succ_add a (c - a))
            (congrArg Nat.succ (prev c (Nat.le_of_succ_le_succ bound)))))) x y h

theorem dropHead (x y : Nat) : x + y - x = y :=
  Nat.rec (motive := fun a => a + y - a = y) (Nat.zero_add y)
    (fun a prev => Eq.trans (congrArg (fun v => v - (a + 1)) (Nat.succ_add a y))
      (Eq.trans (Nat.succ_sub_succ_eq_sub _ _) prev)) x

theorem timesThree (a b c : Nat) : a * b * c = a * (b * c) :=
  Nat.rec (motive := fun v => a * b * v = a * (b * v)) rfl
    (fun v prev => Eq.trans (congrArg (fun z => z + a * b) prev)
      (Eq.symm (Nat.mul_add a (b * v) b))) c

theorem stopResidue {m x n : Nat} (hm : 0 < m) (hf : x < n + 1) (lt : x < m) :
    Nat.modCore.go m hm (n + 1) x hf = x :=
  dite_eq_right (Nat.not_le_of_lt lt)

theorem takeResidue {m x n : Nat} (hm : 0 < m) (hf : x < n + 1) (le : m ≤ x) :
    Nat.modCore.go m hm (n + 1) x hf =
      Nat.modCore.go m hm n (x - m) (Nat.div_rec_fuel_lemma hm le hf) :=
  dite_eq_left le

theorem initialResidue {m : Nat} (hm : 0 < m) (x : Nat) :
    x % m = Nat.modCore.go m hm (x + 1) x (Nat.lt_succ_self x) := by
  cases x with
  | zero => exact Eq.symm (stopResidue hm (Nat.lt_succ_self 0) hm)
  | succ k =>
    change (if m ≤ k + 1 then Nat.modCore (k + 1) m else k + 1) = _
    apply Decidable.byCases (p := m ≤ k + 1)
    · intro le
      rw [ite_eq_left le]
      unfold Nat.modCore
      exact dite_eq_left hm
    · intro lt
      exact Eq.trans (ite_eq_right lt)
        (Eq.symm (stopResidue hm (Nat.lt_succ_self (k + 1)) (Nat.lt_of_not_le lt)))

theorem coreResidue {m r : Nat} (hr : r < m) (hm : 0 < m) (fuel : Nat) :
    ∀ x q (hf : x < fuel), x = m * q + r → Nat.modCore.go m hm fuel x hf = r := by
  induction fuel with
  | zero => exact fun x _ impossible => False.elim (Nat.not_lt_zero x impossible)
  | succ n ih =>
    intro x q hf e
    cases q with
    | zero =>
      have xe : x = r := Eq.trans e (Nat.zero_add _)
      exact Eq.trans (stopResidue hm hf (Eq.subst (motive := fun v => v < m) (Eq.symm xe) hr)) xe
    | succ k =>
      have xe : x = m + (m * k + r) :=
        Eq.trans e (Eq.trans (congrArg (fun v => v + r) (Nat.add_comm (m * k) m))
          (Nat.add_assoc m (m * k) r))
      have le : m ≤ x := Eq.subst (motive := fun v => m ≤ v) (Eq.symm xe)
        (Nat.le_add_right _ _)
      exact Eq.trans (takeResidue hm hf le)
        (ih (x - m) k (Nat.div_rec_fuel_lemma hm le hf)
          (Eq.trans (congrArg (fun v => v - m) xe) (dropHead _ _)))

theorem residual {x m q r : Nat} (hr : r < m) (eq : x = m * q + r) : x % m = r :=
  have hm := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  Eq.trans (initialResidue hm x) (coreResidue hr hm (x + 1) x q (Nat.lt_succ_self x) eq)

end ShaStream

namespace ShaStream

abbrev radix : Nat := 4294967296
abbrev half : Nat := 2147483648

-- Induct over binary digits to relate the running numeral to the original input word.
def highBit (x : Nat) : Nat := if half ≤ x then 1 else 0
def twiceLow (x : Nat) : Nat := if half ≤ x then 2 * (x - half) else 2 * x

theorem bitRange (x : Nat) : highBit x < 2 := by
  unfold highBit
  exact Decidable.byCases (p := half ≤ x)
    (fun h => Eq.subst (motive := fun v => v < 2) (Eq.symm (ite_eq_left h)) (by decide))
    (fun h => Eq.subst (motive := fun v => v < 2) (Eq.symm (ite_eq_right h)) (by decide))

theorem doubleSplit {x : Nat} (hx : x < radix) :
    2 * x = radix * highBit x + twiceLow x ∧ twiceLow x < radix := by
  unfold highBit twiceLow
  apply Decidable.byCases (p := half ≤ x)
  · intro le
    rw [ite_eq_left le, ite_eq_left le]
    have low : x - half < half := Nat.lt_of_not_ge (fun bad =>
      Nat.not_le_of_lt hx
        (Eq.subst (motive := fun t => radix ≤ t) (restoreGap le)
          (Nat.add_le_add_left bad half)))
    exact ⟨Eq.trans (congrArg (fun t => 2 * t) (Eq.symm (restoreGap le)))
      (Nat.mul_add 2 half (x - half)), Nat.mul_lt_mul_of_pos_left low (by decide : 0 < 2)⟩
  · intro lt
    rw [ite_eq_right lt, ite_eq_right lt]
    exact ⟨Eq.symm (Nat.zero_add _),
      Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_le lt) (by decide : 0 < 2)⟩

theorem scaleFits {n : Nat} (h : n < 32) : 2 ^ n < radix :=
  Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ h))
    (by decide : 2 ^ 31 < radix)

theorem scaleValue {n : Nat} (h : n < 32) : (UInt32.ofNat (2 ^ n)).toNat = 2 ^ n :=
  smallRemainder (scaleFits h)

theorem bitValue (x : UInt32) (s : UInt32) :
    (mark x s).toUInt32.toNat = highBit ((x.toNat * s.toNat) % radix) := by
  let p := half ≤ (x.toNat * s.toNat) % radix
  change (decide p).toUInt32.toNat = if p then 1 else 0
  cases h : decide p with
  | false => exact Eq.symm (ite_eq_right (of_decide_eq_false h))
  | true => exact Eq.symm (ite_eq_left (of_decide_eq_true h))

theorem extendBound {u n b : Nat} (hu : u < 2 ^ n) (hb : b < 2) :
    2 * u + b < 2 ^ (n + 1) :=
  have lt : 2 * u + b < 2 * (u + 1) := Nat.add_lt_add_left hb (2 * u)
  have le : 2 * (u + 1) ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 hu
  Eq.subst (motive := fun v => 2 * u + b < v) (Nat.mul_comm 2 (2 ^ n))
    (Nat.lt_of_lt_of_le lt le)

theorem extendExact (u b : UInt32) (h : 2 * u.toNat + b.toNat < radix) :
    (2 * u + b).toNat = 2 * u.toNat + b.toNat :=
  have prod : 2 * u.toNat < radix := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h
  Eq.trans (congrArg (fun v => (v + b.toNat) % radix)
    (smallRemainder prod)) (smallRemainder h)

theorem doubleColumn (u v : Nat) (hv : v < radix) :
    (radix * u + v) * 2 = radix * (2 * u + highBit v) + twiceLow v := by
  rw [Nat.mul_comm _ 2, Nat.mul_add 2, (doubleSplit hv).left,
      ← timesThree 2 radix u, Nat.mul_comm 2 radix, timesThree radix 2 u,
      Nat.mul_add radix (2 * u), Nat.add_assoc]

theorem leadingValue (x : UInt32) (n : Nat) (h : n ≤ 32) :
    (leading x n).toNat < 2 ^ n ∧
    x.toNat * 2 ^ n = radix * (leading x n).toNat + (x.toNat * 2 ^ n) % radix := by
  induction n with
  | zero =>
    have e : x.toNat * 2 ^ 0 = x.toNat := Nat.mul_one _
    rw [e, smallRemainder x.toNat_lt_size]
    exact ⟨Nat.zero_lt_succ 0, Eq.symm (Nat.zero_add _)⟩
  | succ n ih =>
    let u := leading x n
    let v := (x.toNat * 2 ^ n) % radix
    let b := (mark x (UInt32.ofNat (2 ^ n))).toUInt32
    have old := ih (Nat.le_of_lt h)
    have hv : v < radix := Nat.mod_lt _ (by decide)
    have be : b.toNat = highBit v := Eq.trans (bitValue x _)
      (congrArg (fun z => highBit ((x.toNat * z) % radix)) (scaleValue h))
    have low : 2 * u.toNat + b.toNat < 2 ^ (n + 1) :=
      extendBound old.left (Eq.subst (motive := fun w => w < 2) (Eq.symm be) (bitRange v))
    have val : (leading x (n + 1)).toNat = 2 * u.toNat + b.toNat :=
      extendExact u b (Nat.lt_of_lt_of_le low
        (Nat.pow_le_pow_right (by decide : 0 < 2) h))
    have eq : x.toNat * 2 ^ (n + 1) = radix * (leading x (n + 1)).toNat + twiceLow v :=
      Eq.trans (Eq.symm (timesThree x.toNat (2 ^ n) 2))
        (Eq.trans (congrArg (fun w => w * 2) old.right)
          (Eq.trans (doubleColumn u.toNat v hv)
            (congrArg (fun w => radix * w + twiceLow v)
              (Eq.symm (Eq.trans val (congrArg (fun z => 2 * u.toNat + z) be))))))
    exact ⟨Eq.subst (motive := fun w => w < 2 ^ (n + 1)) (Eq.symm val) low,
      Eq.trans eq (congrArg (fun w => radix * (leading x (n + 1)).toNat + w)
        (Eq.symm (residual (doubleSplit hv).right eq)))⟩

end ShaStream

namespace ShaStream

theorem joinPowers (a b : Nat) : 2 ^ a * 2 ^ b = 2 ^ (a + b) :=
  Nat.rec (motive := fun n => 2 ^ a * 2 ^ n = 2 ^ (a + n)) (Nat.mul_one _)
    (fun n ih => Eq.trans (Eq.symm (timesThree (2 ^ a) (2 ^ n) 2))
      (congrArg (fun z => z * 2) ih)) b

theorem scaledWhole {s p : Nat} (splitRadix : s * p = radix) (a : Nat) :
    s * a * p = radix * a :=
  Eq.trans (timesThree s a p)
    (Eq.trans (congrArg (fun z => s * z) (Nat.mul_comm a p))
      (Eq.trans (Eq.symm (timesThree s p a)) (congrArg (fun z => z * a) splitRadix)))

theorem quotientBounds {x s p u v : Nat} (splitRadix : s * p = radix) (hp : 0 < p)
    (hv : v < radix) (hu : u < p) (e : x * p = radix * u + v) :
    (s * u ≤ x ∧ x < s * (u + 1)) ∧ v + u < radix := by
  have lower : s * u * p ≤ x * p := by
    rw [scaledWhole splitRadix, e]
    exact Nat.le_add_right _ _
  have upper : x * p < s * (u + 1) * p := by
    rw [scaledWhole splitRadix, e]
    exact Nat.add_lt_add_left hv (radix * u)
  have low : s * u ≤ x := Nat.le_of_not_gt (fun h =>
    Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right h hp) lower)
  have top : x < s * (u + 1) := Nat.lt_of_not_ge (fun h =>
    Nat.not_le_of_lt upper (Nat.mul_le_mul_right p h))
  have gap : (x + 1) * p ≤ s * (u + 1) * p := Nat.mul_le_mul_right p top
  rw [Nat.succ_mul, e, scaledWhole splitRadix, Nat.mul_succ, Nat.add_assoc] at gap
  have room : v + p ≤ radix :=
    Nat.le_of_not_gt (fun h => Nat.not_le_of_lt (Nat.add_lt_add_left h (radix * u)) gap)
  exact ⟨⟨low, top⟩, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hu v) room⟩

theorem twoParts (x : UInt32) (r : Nat) (hr : r ≤ 32) :
    let right := (shr x r).toNat
    (2 ^ r * right ≤ x.toNat ∧ x.toNat < 2 ^ r * (right + 1)) ∧
    (x.toNat * 2 ^ (32 - r)) % radix + right < radix :=
  have width : 2 ^ r * 2 ^ (32 - r) = radix :=
    Eq.trans (joinPowers r _) (congrArg (fun z => 2 ^ z) (restoreGap hr))
  have read := leadingValue x (32 - r) (Nat.sub_le _ _)
  quotientBounds width (Nat.two_pow_pos _) (Nat.mod_lt _ (by decide)) read.left read.right

theorem shiftValue (x : UInt32) (r : Nat) (hr : r ≤ 32) :
    2 ^ r * (shr x r).toNat ≤ x.toNat ∧ x.toNat < 2 ^ r * ((shr x r).toNat + 1) :=
  (twoParts x r hr).left

theorem rotationValue (x : UInt32) (r : Nat) (lo : 0 < r) (hi : r ≤ 32) :
    (rotate x r).toNat =
      (x.toNat * 2 ^ (32 - r)) % radix + (shr x r).toNat :=
  have small : 32 - r < 32 := Nat.sub_lt (by decide) lo
  Eq.trans (congrArg (fun s => ((x.toNat * s) % radix + (shr x r).toNat) % radix)
    (scaleValue small)) (smallRemainder (twoParts x r hi).right)

def numeral (p : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * numeral p n + p n

def column (gate : Bool → Bool → Bool → Bool) (x y z : UInt32) (i : UInt32) : Bool :=
  gate (mark x i) (mark y i) (mark z i)

def digit (p : UInt32 → Bool) (i : Nat) : Nat :=
  if p (UInt32.ofNat (2 ^ i)) then 1 else 0

theorem digitExact (p : UInt32 → Bool) (i : Nat) :
    (p (UInt32.ofNat (2 ^ i))).toUInt32.toNat = digit p i := by
  unfold digit
  cases p (UInt32.ofNat (2 ^ i)) <;> rfl

theorem foldDigits (p : UInt32 → Bool) (n : Nat) (le : n ≤ 32) :
    (readHigh (fun s => (p s).toUInt32) n).toNat = numeral (digit p) n ∧
    numeral (digit p) n < 2 ^ n := by
  induction n with
  | zero => exact ⟨rfl, Nat.zero_lt_succ 0⟩
  | succ n ih =>
    let u := readHigh (fun s => (p s).toUInt32) n
    let b := (p (UInt32.ofNat (2 ^ n))).toUInt32
    have old := ih (Nat.le_of_lt le)
    have db : digit p n < 2 := by
      unfold digit
      cases p (UInt32.ofNat (2 ^ n)) <;> decide
    have h : numeral (digit p) (n + 1) < 2 ^ (n + 1) := extendBound old.right db
    have total : 2 * u.toNat + b.toNat = numeral (digit p) (n + 1) :=
      mapTwo (fun x y => 2 * x + y) old.left (digitExact p n)
    have bound : 2 * u.toNat + b.toNat < radix :=
      Eq.subst (motive := fun x => x < radix) (Eq.symm total)
        (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide : 0 < 2) le))
    exact ⟨Eq.trans (extendExact u b bound) total, h⟩

theorem columnsValue (gate : Bool → Bool → Bool → Bool) (x y z : UInt32) :
    (byColumn gate x y z).toNat = numeral (digit (column gate x y z)) 32 :=
  (foldDigits (column gate x y z) 32 (Nat.le_refl 32)).left

end ShaStream

namespace ShaStream

-- The reference round builds Boolean columns as bounded natural numerals.
-- Every rotation is reconstructed from its two numerical parts.
def bitWord (gate : Bool → Bool → Bool → Bool) (x y z : UInt32) : UInt32 :=
  UInt32.ofNatLT (numeral (digit (column gate x y z)) 32)
    (foldDigits (column gate x y z) 32 (Nat.le_refl 32)).right

theorem bitWordExact (gate : Bool → Bool → Bool → Bool) (x y z : UInt32) :
    byColumn gate x y z = bitWord gate x y z :=
  UInt32.toNat.inj (columnsValue gate x y z)

def rightWord (x : UInt32) (r : Nat) (hr : r ≤ 32) : UInt32 :=
  let v := (shr x r).toNat
  have before : v ≤ 2 ^ r * v :=
    Eq.subst (motive := fun z => z ≤ 2 ^ r * v) (Nat.one_mul v)
      (Nat.mul_le_mul_right v (Nat.two_pow_pos r))
  UInt32.ofNatLT v (Nat.lt_of_le_of_lt (Nat.le_trans before (shiftValue x r hr).left)
    x.toNat_lt_size)

def rotateWord (x : UInt32) (r : Nat) (hr : r ≤ 32) : UInt32 :=
  UInt32.ofNatLT ((x.toNat * 2 ^ (32 - r)) % radix + (shr x r).toNat)
    (twoParts x r hr).right

theorem rotateWordExact (x : UInt32) (r : Nat) (lo : 0 < r) (hi : r ≤ 32) :
    rotate x r = rotateWord x r hi := UInt32.toNat.inj (rotationValue x r lo hi)

def sumModel (i j k : Nat) (a : i ≤ 32) (b : j ≤ 32) (c : k ≤ 32) (x : UInt32) : UInt32 :=
  bitWord xorBool (rotateWord x i a) (rotateWord x j b) (rotateWord x k c)

def scheduleModel (i j k : Nat) (a : i ≤ 32) (b : j ≤ 32) (c : k ≤ 32) (x : UInt32) :
    UInt32 :=
  bitWord xorBool (rotateWord x i a) (rotateWord x j b) (rightWord x k c)

theorem sumModelExact (i j k : Nat) (x : UInt32)
    (a : i ≤ 32) (b : j ≤ 32) (c : k ≤ 32) (p : 0 < i) (q : 0 < j) (r : 0 < k) :
    sumBits i j k x = sumModel i j k a b c x :=
  Eq.trans (bitWordExact xorBool (rotate x i) (rotate x j) (rotate x k))
    (mapThree (bitWord xorBool) (rotateWordExact x i p a) (rotateWordExact x j q b)
      (rotateWordExact x k r c))

theorem scheduleModelExact (i j k : Nat) (x : UInt32)
    (a : i ≤ 32) (b : j ≤ 32) (c : k ≤ 32) (p : 0 < i) (q : 0 < j) :
    scheduleBits i j k x = scheduleModel i j k a b c x :=
  Eq.trans (bitWordExact xorBool (rotate x i) (rotate x j) (shr x k))
    (mapThree (bitWord xorBool) (rotateWordExact x i p a) (rotateWordExact x j q b)
      (show shr x k = rightWord x k c from rfl))

theorem firstModel (h e f g k w : UInt32) :
    first h e f g k w =
      h + sumModel 6 11 25 (by decide) (by decide) (by decide) e + bitWord chBool e f g + k + w :=
  Eq.trans (firstExact h e f g k w)
    (mapTwo (fun x y => h + x + y + k + w)
      (sumModelExact 6 11 25 e (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (bitWordExact chBool e f g))

theorem secondModel (x y z : UInt32) :
    second x y z =
      sumModel 2 13 22 (by decide) (by decide) (by decide) x + bitWord majBool x y z :=
  Eq.trans (secondExact x y z)
    (mapTwo (fun p q => p + q)
      (sumModelExact 2 13 22 x (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (bitWordExact majBool x y z))

theorem expandModel (a b c d : UInt32) :
    expand a b c d = a + scheduleModel 7 18 3 (by decide) (by decide) (by decide) b
      + c + scheduleModel 17 19 10 (by decide) (by decide) (by decide) d :=
  Eq.trans (expandExact a b c d)
    (mapTwo (fun x y => a + x + c + y)
      (scheduleModelExact 7 18 3 b (by decide) (by decide) (by decide) (by decide) (by decide))
      (scheduleModelExact 17 19 10 d (by decide) (by decide) (by decide) (by decide) (by decide)))

end ShaStream

namespace ShaStream

structure Digest where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

structure Window where
  w0 : UInt32
  w1 : UInt32
  w2 : UInt32
  w3 : UInt32
  w4 : UInt32
  w5 : UInt32
  w6 : UInt32
  w7 : UInt32
  w8 : UInt32
  w9 : UInt32
  w10 : UInt32
  w11 : UInt32
  w12 : UInt32
  w13 : UInt32
  w14 : UInt32
  w15 : UInt32

structure Frame where
  core : Digest
  words : Window

abbrev Bytes := Nat → UInt8

-- The eight initial words and the 64 round constants are the SHA-256 literals.
def initial : Digest :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
   0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

def constantAt (t : Nat) : UInt32 :=
  if t < 64 then
    if t < 32 then
      if t < 16 then
        if t < 8 then
          if t < 4 then
            if t < 2 then
              if t < 1 then
                0x428a2f98
              else
                0x71374491
            else
              if t < 3 then
                0xb5c0fbcf
              else
                0xe9b5dba5
          else
            if t < 6 then
              if t < 5 then
                0x3956c25b
              else
                0x59f111f1
            else
              if t < 7 then
                0x923f82a4
              else
                0xab1c5ed5
        else
          if t < 12 then
            if t < 10 then
              if t < 9 then
                0xd807aa98
              else
                0x12835b01
            else
              if t < 11 then
                0x243185be
              else
                0x550c7dc3
          else
            if t < 14 then
              if t < 13 then
                0x72be5d74
              else
                0x80deb1fe
            else
              if t < 15 then
                0x9bdc06a7
              else
                0xc19bf174
      else
        if t < 24 then
          if t < 20 then
            if t < 18 then
              if t < 17 then
                0xe49b69c1
              else
                0xefbe4786
            else
              if t < 19 then
                0x0fc19dc6
              else
                0x240ca1cc
          else
            if t < 22 then
              if t < 21 then
                0x2de92c6f
              else
                0x4a7484aa
            else
              if t < 23 then
                0x5cb0a9dc
              else
                0x76f988da
        else
          if t < 28 then
            if t < 26 then
              if t < 25 then
                0x983e5152
              else
                0xa831c66d
            else
              if t < 27 then
                0xb00327c8
              else
                0xbf597fc7
          else
            if t < 30 then
              if t < 29 then
                0xc6e00bf3
              else
                0xd5a79147
            else
              if t < 31 then
                0x06ca6351
              else
                0x14292967
    else
      if t < 48 then
        if t < 40 then
          if t < 36 then
            if t < 34 then
              if t < 33 then
                0x27b70a85
              else
                0x2e1b2138
            else
              if t < 35 then
                0x4d2c6dfc
              else
                0x53380d13
          else
            if t < 38 then
              if t < 37 then
                0x650a7354
              else
                0x766a0abb
            else
              if t < 39 then
                0x81c2c92e
              else
                0x92722c85
        else
          if t < 44 then
            if t < 42 then
              if t < 41 then
                0xa2bfe8a1
              else
                0xa81a664b
            else
              if t < 43 then
                0xc24b8b70
              else
                0xc76c51a3
          else
            if t < 46 then
              if t < 45 then
                0xd192e819
              else
                0xd6990624
            else
              if t < 47 then
                0xf40e3585
              else
                0x106aa070
      else
        if t < 56 then
          if t < 52 then
            if t < 50 then
              if t < 49 then
                0x19a4c116
              else
                0x1e376c08
            else
              if t < 51 then
                0x2748774c
              else
                0x34b0bcb5
          else
            if t < 54 then
              if t < 53 then
                0x391c0cb3
              else
                0x4ed8aa4a
            else
              if t < 55 then
                0x5b9cca4f
              else
                0x682e6ff3
        else
          if t < 60 then
            if t < 58 then
              if t < 57 then
                0x748f82ee
              else
                0x78a5636f
            else
              if t < 59 then
                0x84c87814
              else
                0x8cc70208
          else
            if t < 62 then
              if t < 61 then
                0x90befffa
              else
                0xa4506ceb
            else
              if t < 63 then
                0xbef9a3f7
              else
                0xc67178f2
  else 0

def load (p : Bytes) (i : Nat) : UInt32 :=
  pack (p i) (p (i + 1)) (p (i + 2)) (p (i + 3))

def readFour (p : Bytes) (i : Nat) : UInt32 :=
  let a := p i
  let b := p (i + 1)
  let c := p (i + 2)
  let d := p (i + 3)
  UInt32.ofNatLT (((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat)
    (byteBound (byteBound (byteBound a.toNat_lt_size b) c) d)

theorem loadExact (p : Bytes) (i : Nat) : load p i = readFour p i :=
  UInt32.toNat.inj (packExact (p i) (p (i + 1)) (p (i + 2)) (p (i + 3)))

def blockWords (v : Nat → UInt32) : Window :=
  ⟨v 0, v 4, v 8, v 12, v 16, v 20, v 24, v 28,
   v 32, v 36, v 40, v 44, v 48, v 52, v 56, v 60⟩

theorem blockCongr {x y : Nat → UInt32} (same : ∀ i, x i = y i) : blockWords x = blockWords y := by
  unfold blockWords
  rw [same 0, same 4, same 8, same 12, same 16, same 20, same 24, same 28,
      same 32, same 36, same 40, same 44, same 48, same 52, same 56, same 60]

-- In round t the first word is W[t]. The new last word is W[t+16].
def slide (w : Window) (v : UInt32) : Window :=
  ⟨w.w1, w.w2, w.w3, w.w4, w.w5, w.w6, w.w7, w.w8,
   w.w9, w.w10, w.w11, w.w12, w.w13, w.w14, w.w15, v⟩

def replaceFrame (s : Frame) (t1 t2 v : UInt32) : Frame :=
  let q := s.core
  ⟨⟨plus t1 t2, q.a, q.b, q.c, plus q.d t1, q.e, q.f, q.g⟩, slide s.words v⟩

@[instance_reducible] def wordRound : Machine Frame UInt32 :=
  ⟨fun s k =>
    let q := s.core
    let w := s.words
    replaceFrame s (first q.h q.e q.f q.g k w.w0) (second q.a q.b q.c)
      (expand w.w0 w.w1 w.w9 w.w14)⟩

@[instance_reducible] def bitRound : Machine Frame UInt32 :=
  ⟨fun s k =>
    let q := s.core
    let w := s.words
    let t1 := q.h + sumModel 6 11 25 (by decide) (by decide) (by decide) q.e + bitWord chBool q.e q.f q.g + k + w.w0
    let t2 := sumModel 2 13 22 (by decide) (by decide) (by decide) q.a + bitWord majBool q.a q.b q.c
    let v := w.w0 + scheduleModel 7 18 3 (by decide) (by decide) (by decide) w.w1 + w.w9 + scheduleModel 17 19 10 (by decide) (by decide) (by decide) w.w14
    ⟨⟨t1 + t2, q.a, q.b, q.c, q.d + t1, q.e, q.f, q.g⟩, slide w v⟩⟩

theorem roundExact (s : Frame) (k : UInt32) : wordRound.push s k = bitRound.push s k :=
  let q := s.core
  let w := s.words
  mapThree (replaceFrame s) (firstModel q.h q.e q.f q.g k w.w0)
    (secondModel q.a q.b q.c) (expandModel w.w0 w.w1 w.w9 w.w14)

theorem roundsAgree (seed : Frame) (constants : Nat → UInt32) (t : Nat) :
    @run _ _ wordRound seed constants t = @run _ _ bitRound seed constants t :=
  @agree _ _ wordRound bitRound roundExact seed constants t

def feed (seed q : Digest) : Digest :=
  ⟨plus seed.a q.a, plus seed.b q.b, plus seed.c q.c, plus seed.d q.d,
   plus seed.e q.e, plus seed.f q.f, plus seed.g q.g, plus seed.h q.h⟩

@[instance_reducible] def wordBlock : Machine Digest Bytes :=
  ⟨fun seed p =>
    let r := @run _ _ wordRound ⟨seed, blockWords (load p)⟩ constantAt 64
    feed seed r.core⟩

@[instance_reducible] def bitBlock : Machine Digest Bytes :=
  ⟨fun seed p =>
    let r := @run _ _ bitRound ⟨seed, blockWords (readFour p)⟩ constantAt 64
    feed seed r.core⟩

theorem blockExact (seed : Digest) (p : Bytes) :
    wordBlock.push seed p = bitBlock.push seed p :=
  congrArg (fun r : Frame => feed seed r.core)
    (Eq.trans (roundsAgree ⟨seed, blockWords (load p)⟩ constantAt 64)
      (congrArg (fun w => @run _ _ bitRound ⟨seed, w⟩ constantAt 64)
        (blockCongr (loadExact p))))

theorem blocksAgree (seed : Digest) (blocks : Nat → Bytes) (n : Nat) :
    @run _ _ wordBlock seed blocks n = @run _ _ bitBlock seed blocks n :=
  @agree _ _ wordBlock bitBlock blockExact seed blocks n

end ShaStream

namespace ShaStream

-- The number of committed blocks is an unbounded logical counter. Only the prefix of
-- the pending buffer below the cursor belongs to the current incomplete block.
structure Stream where
  chain : Digest
  buffer : Bytes
  blocks : Nat
  used : UInt32

def start : Stream := ⟨initial, fun _ => 0, 0, 0⟩

def written (s : Stream) (b : UInt8) : Bytes :=
  fun i => if i = s.used.toNat then b else s.buffer i

def afterWrite (block : Machine Digest Bytes) (s : Stream) (b : UInt8) : Digest :=
  if s.used = 63 then block.push s.chain (written s b) else s.chain

@[instance_reducible] def wordByte : Machine Stream UInt8 :=
  ⟨fun s b =>
    ⟨afterWrite wordBlock s b, written s b, finishCount s.blocks s.used, next s.used⟩⟩

@[instance_reducible] def bitByte : Machine Stream UInt8 :=
  ⟨fun s b =>
    ⟨afterWrite bitBlock s b, written s b, finishCount s.blocks s.used,
     if s.used = 63 then 0 else s.used + 1⟩⟩

theorem updated (s : Stream) (b : UInt8) :
    (wordByte.push s b).buffer s.used.toNat = b := ite_eq_left rfl

theorem retained (s : Stream) (b : UInt8) (i : Nat) (ne : i ≠ s.used.toNat) :
    (wordByte.push s b).buffer i = s.buffer i := ite_eq_right ne

theorem commits (s : Stream) (b : UInt8) (eq : s.used = 63) :
    (wordByte.push s b).chain = wordBlock.push s.chain (written s b) := ite_eq_left eq

theorem holds (s : Stream) (b : UInt8) (ne : s.used ≠ 63) :
    (wordByte.push s b).chain = s.chain := ite_eq_right ne

theorem chainExact (s : Stream) (b : UInt8) :
    afterWrite wordBlock s b = afterWrite bitBlock s b :=
  Decidable.byCases (p := s.used = 63)
    (fun eq => Eq.trans (commits s b eq)
      (Eq.trans (blockExact s.chain (written s b)) (Eq.symm (ite_eq_left eq))))
    (fun ne => Eq.trans (holds s b ne) (Eq.symm (ite_eq_right ne)))

theorem byteStepExact (s : Stream) (b : UInt8) :
    wordByte.push s b = bitByte.push s b :=
  mapTwo (fun d j => Stream.mk d (written s b) (finishCount s.blocks s.used) j)
    (chainExact s b) (nextCode s.used)

def absorb (s : Stream) (data : Bytes) (n : Nat) : Stream := @run _ _ wordByte s data n
def reference (s : Stream) (data : Bytes) (n : Nat) : Stream := @run _ _ bitByte s data n

theorem streamExact (s : Stream) (data : Bytes) (n : Nat) :
    absorb s data n = reference s data n :=
  @agree _ _ wordByte bitByte byteStepExact s data n

theorem partition (s : Stream) (data : Bytes) (m n : Nat) :
    absorb (absorb s data m) (fun t => data (m + t)) n = absorb s data (m + n) :=
  @split _ _ wordByte s data m n

def size (s : Stream) : Nat := 64 * s.blocks + s.used.toNat

theorem conserved (s : Stream) (data : Bytes) (h : s.used.toNat < 64) (n : Nat) :
    (absorb s data n).used.toNat < 64 ∧ size (absorb s data n) = size s + n :=
  @preserve _ _ wordByte (fun t state => state.used.toNat < 64 ∧ size state = size s + t)
    s data ⟨h, rfl⟩
    (fun _ st inv =>
      ⟨nextBound st.used inv.left,
       Eq.trans (counted st.blocks st.used inv.left) (congrArg Nat.succ inv.right)⟩) n

theorem nextLedger (s : Stream) (data : Bytes) (h : s.used.toNat < 64) (n : Nat) :
    let st := absorb s data n
    64 * finishCount st.blocks st.used + (next st.used).toNat = size s + (n + 1) :=
  let inv := conserved s data h n
  let st := absorb s data n
  Eq.trans (counted st.blocks st.used inv.left) (congrArg Nat.succ inv.right)

end ShaStream

namespace ShaStream

-- Finalization emits one marker, zero filler and exactly eight big-endian length bytes.
-- The length field is exact for whole-byte inputs shorter than 2^61 bytes.
def beforeLength (used : UInt32) : Nat :=
  if used.toNat < 56 then 56 - used.toNat else 120 - used.toNat

def extraBlocks (used : UInt32) : Nat := if used.toNat < 56 then 1 else 2

def padding (bytes gap i : Nat) : UInt8 :=
  if i = 0 then 128 else if i < gap then 0
  else UInt8.ofNat ((bytes * 8) >>> ((7 - (i - gap)) * 8))

theorem lengthFits (n : Nat) (h : n < 2305843009213693952) :
    n * 8 < 18446744073709551616 :=
  Nat.mul_lt_mul_of_pos_right h (by decide : 0 < 8)

theorem positiveGap {x y : Nat} (lt : x < y) : 0 < y - x :=
  Nat.pos_of_ne_zero (fun eq => Nat.ne_of_lt lt
    (Eq.trans (congrArg (fun z => x + z) (Eq.symm eq)) (restoreGap (Nat.le_of_lt lt))))

theorem markerFits (i : UInt32) (h : i.toNat < 64) : 0 < beforeLength i := by
  unfold beforeLength
  apply Decidable.byCases (p := i.toNat < 56)
  · intro yes
    rw [ite_eq_left yes]
    exact positiveGap yes
  · intro no
    rw [ite_eq_right no]
    exact positiveGap (Nat.lt_trans h (by decide : 64 < 120))

theorem oneBlockIff (i : UInt32) : extraBlocks i = 1 ↔ i.toNat < 56 :=
  ⟨fun eq => Decidable.byCases (p := i.toNat < 56) (fun h => h)
    (fun no => False.elim ((by decide : (2 : Nat) ≠ 1)
      (Eq.trans (Eq.symm (show extraBlocks i = 2 from ite_eq_right no)) eq))),
   fun lt => ite_eq_left lt⟩

theorem twoBlockIff (i : UInt32) : extraBlocks i = 2 ↔ 56 ≤ i.toNat :=
  ⟨fun eq => Nat.le_of_not_lt (fun lt => (by decide : (1 : Nat) ≠ 2)
    (Eq.trans (Eq.symm ((oneBlockIff i).mpr lt)) eq)),
   fun le => ite_eq_right (Nat.not_lt_of_ge le)⟩

theorem paddingCount (i : UInt32) (h : i.toNat < 64) :
    i.toNat + (beforeLength i + 8) = 64 * extraBlocks i := by
  unfold beforeLength extraBlocks
  apply Decidable.byCases (p := i.toNat < 56)
  · intro lt
    rw [ite_eq_left lt, ite_eq_left lt, ← Nat.add_assoc, restoreGap (Nat.le_of_lt lt)]
  · intro ge
    have le : i.toNat ≤ 120 := Nat.le_trans (Nat.le_of_lt h) (by decide)
    rw [ite_eq_right ge, ite_eq_right ge, ← Nat.add_assoc, restoreGap le]

theorem marker (bytes gap : Nat) : padding bytes gap 0 = 128 := rfl

theorem zeroFill (bytes gap i : Nat) (startAt : 0 < i) (hi : i < gap) :
    padding bytes gap i = 0 :=
  Eq.trans (ite_eq_right (Nat.ne_of_gt startAt)) (ite_eq_left hi)

theorem lengthByte (bytes gap k : Nat) (h : 0 < gap) :
    (padding bytes gap (gap + k)).toNat = ((bytes * 8) >>> ((7 - k) * 8)) % 256 := by
  have le : gap ≤ gap + k := Nat.le_add_right _ _
  unfold padding
  rw [ite_eq_right (Nat.ne_of_gt (Nat.lt_of_lt_of_le h le)),
      ite_eq_right (Nat.not_lt_of_ge le), dropHead]
  rfl

def finish (s : Stream) : Stream :=
  let gap := beforeLength s.used
  absorb s (padding (size s) gap) (gap + 8)

def finishModel (s : Stream) : Stream :=
  let gap := beforeLength s.used
  reference s (padding (size s) gap) (gap + 8)

theorem finishExact (s : Stream) : finish s = finishModel s :=
  let gap := beforeLength s.used
  streamExact s (padding (size s) gap) (gap + 8)

theorem finishSize (s : Stream) (h : s.used.toNat < 64) :
    size (finish s) = 64 * (s.blocks + extraBlocks s.used) :=
  let gap := beforeLength s.used
  Eq.trans (conserved s (padding (size s) gap) h (gap + 8)).right
    (Eq.trans (Nat.add_assoc (64 * s.blocks) s.used.toNat (gap + 8))
      (Eq.trans (congrArg (fun z => 64 * s.blocks + z) (paddingCount s.used h))
        (Eq.symm (Nat.mul_add 64 s.blocks (extraBlocks s.used)))))

theorem usedValue (s : Stream) (h : s.used.toNat < 64) :
    size s % 64 = s.used.toNat :=
  residual (q := s.blocks) h rfl

theorem aligned (s : Stream) (h : s.used.toNat < 64) : (finish s).used = 0 :=
  let gap := beforeLength s.used
  have bound : (finish s).used.toNat < 64 :=
    (conserved s (padding (size s) gap) h (gap + 8)).left
  UInt32.toNat.inj (Eq.trans (Eq.symm (usedValue (finish s) bound))
    (residual (q := s.blocks + extraBlocks s.used) (by decide : 0 < 64) (finishSize s h)))

theorem wholeBlocks {s : Stream} {n : Nat} (zero : s.used = 0)
    (total : size s = 64 * n) : s.blocks = n :=
  have eq : 64 * s.blocks = 64 * n :=
    Eq.trans (congrArg (fun x : UInt32 => 64 * s.blocks + x.toNat) (Eq.symm zero)) total
  Nat.le_antisymm
    (Nat.le_of_not_gt (fun lt => Nat.ne_of_lt
      (Nat.mul_lt_mul_of_pos_left lt (by decide : 0 < 64)) (Eq.symm eq)))
    (Nat.le_of_not_gt (fun lt => Nat.ne_of_lt
      (Nat.mul_lt_mul_of_pos_left lt (by decide : 0 < 64)) eq))

theorem finishBlocks (s : Stream) (h : s.used.toNat < 64) :
    (finish s).blocks = s.blocks + extraBlocks s.used :=
  wholeBlocks (aligned s h) (finishSize s h)

def hash (data : Bytes) (n : Nat) : Digest := (finish (absorb start data n)).chain

def hashModel (data : Bytes) (n : Nat) : Digest :=
  (finishModel (reference start data n)).chain

theorem hashExact (data : Bytes) (n : Nat) : hash data n = hashModel data n :=
  congrArg Stream.chain (Eq.trans (finishExact (absorb start data n))
    (congrArg finishModel (streamExact start data n)))

theorem splitExact (data : Bytes) (m n : Nat) :
    (finish (absorb (absorb start data m) (fun t => data (m + t)) n)).chain =
    hashModel data (m + n) :=
  Eq.trans (congrArg (fun s => (finish s).chain) (partition start data m n))
    (hashExact data (m + n))

theorem messageSize (data : Bytes) (n : Nat) :
    (absorb start data n).used.toNat < 64 ∧ size (absorb start data n) = n :=
  let r := conserved start data (by decide) n
  ⟨r.left, Eq.trans r.right (Nat.zero_add n)⟩

end ShaStream

namespace ShaStream

-- A prefix invariant identifies the concrete source byte in every live buffer slot.
def Pending (data : Bytes) (s : Stream) : Prop :=
  ∀ i, i < s.used.toNat → s.buffer i = data (64 * s.blocks + i)

theorem keepPending (data : Bytes) (n : Nat) (s : Stream) (inv : Pending data s)
    (bound : s.used.toNat < 64) (clock : size s = n) :
    Pending data (wordByte.push s (data n)) := by
  intro i hi
  change i < (next s.used).toNat at hi
  apply Decidable.byCases (p := s.used = 63)
  · intro done
    have e := (nextBoundary s.used bound).mpr done
    rw [e] at hi
    exact False.elim (Nat.not_lt_zero i hi)
  · intro wait
    rw [nextLow bound wait] at hi
    have count : (wordByte.push s (data n)).blocks = s.blocks := ite_eq_right wait
    rw [count]
    exact Or.elim (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi))
      (fun eq => Eq.subst
        (motive := fun j => (wordByte.push s (data n)).buffer j = data (64 * s.blocks + j))
        (Eq.symm eq) (Eq.trans (updated s _) (congrArg data (Eq.symm clock))))
      (fun lt => Eq.trans (retained s _ i (Nat.ne_of_lt lt)) (inv i lt))

theorem pending (data : Bytes) (n : Nat) : Pending data (absorb start data n) :=
  @preserve _ _ wordByte
    (fun t s => Pending data s ∧ s.used.toNat < 64 ∧ size s = t) start data
    ⟨fun i hi => False.elim (Nat.not_lt_zero i hi), by decide, rfl⟩
    (fun t s h =>
      ⟨keepPending data t s h.left h.right.left h.right.right,
       nextBound s.used h.right.left,
       Eq.trans (counted s.blocks s.used h.right.left) (congrArg Nat.succ h.right.right)⟩) n
    |>.left

def chunks (data : Bytes) (block i : Nat) : UInt8 := data (64 * block + i)

theorem completedBytes (data : Bytes) (n : Nat) (s : Stream) (inv : Pending data s)
    (clock : size s = n) (last : s.used = 63) (i : Nat) (hi : i < 64) :
    written s (data n) i = chunks data s.blocks i :=
  have bound : i ≤ s.used.toNat :=
    Eq.subst (motive := fun x : UInt32 => i ≤ x.toNat) (Eq.symm last) (Nat.le_of_lt_succ hi)
  Or.elim (Nat.eq_or_lt_of_le bound)
    (fun eq => Eq.subst (motive := fun j => written s (data n) j = chunks data s.blocks j)
      (Eq.symm eq) (Eq.trans (updated s _) (congrArg data (Eq.symm clock))))
    (fun lt => Eq.trans (retained s _ i (Nat.ne_of_lt lt)) (inv i lt))

theorem fullWord {p q : Bytes} (same : ∀ i, i < 64 → p i = q i)
    (i : Nat) (hi : i + 3 < 64) : load p i = load q i := by
  have b2 := Nat.lt_of_succ_lt hi
  have b1 := Nat.lt_of_succ_lt b2
  have b0 := Nat.lt_of_succ_lt b1
  unfold load
  rw [same i b0, same (i + 1) b1, same (i + 2) b2, same (i + 3) hi]

theorem fullWindow {p q : Bytes} (same : ∀ i, i < 64 → p i = q i) :
    blockWords (load p) = blockWords (load q) := by
  unfold blockWords
  rw [fullWord same 0 (by decide), fullWord same 4 (by decide),
      fullWord same 8 (by decide), fullWord same 12 (by decide),
      fullWord same 16 (by decide), fullWord same 20 (by decide),
      fullWord same 24 (by decide), fullWord same 28 (by decide),
      fullWord same 32 (by decide), fullWord same 36 (by decide),
      fullWord same 40 (by decide), fullWord same 44 (by decide),
      fullWord same 48 (by decide), fullWord same 52 (by decide),
      fullWord same 56 (by decide), fullWord same 60 (by decide)]

theorem fullBlock {p q : Bytes} (same : ∀ i, i < 64 → p i = q i) (seed : Digest) :
    wordBlock.push seed p = bitBlock.push seed q :=
  Eq.trans (congrArg (fun w => feed seed (@run _ _ wordRound ⟨seed, w⟩ constantAt 64).core)
    (fullWindow same)) (blockExact seed q)

theorem committed (data : Bytes) (n : Nat) (last : (absorb start data n).used = 63) :
    let s := absorb start data n
    (absorb start data (n + 1)).chain = bitBlock.push s.chain (chunks data s.blocks) :=
  let s := absorb start data n
  Eq.trans (commits s (data n) last)
    (fullBlock (completedBytes data n s (pending data n) (messageSize data n).right last) s.chain)

def batch (data : Bytes) (count : Nat) : Digest :=
  @run _ _ bitBlock initial (chunks data) count

theorem batchStep (data : Bytes) (count : Nat) :
    batch data (count + 1) = bitBlock.push (batch data count) (chunks data count) :=
  @advance _ _ bitBlock initial (chunks data) count

theorem consumed (data : Bytes) (n : Nat) :
    (absorb start data n).chain = batch data (absorb start data n).blocks := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let s := absorb start data n
    change (wordByte.push s (data n)).chain = batch data (finishCount s.blocks s.used)
    apply Decidable.byCases (p := s.used = 63)
    · intro last
      have count : finishCount s.blocks s.used = s.blocks + 1 := ite_eq_left last
      exact Eq.trans (committed data n last)
        (Eq.trans (congrArg (fun d => bitBlock.push d (chunks data s.blocks)) ih)
          (Eq.trans (Eq.symm (batchStep data s.blocks))
            (congrArg (batch data) (Eq.symm count))))
    · intro wait
      have count : finishCount s.blocks s.used = s.blocks := ite_eq_right wait
      exact Eq.trans (holds s (data n) wait) (Eq.trans ih (congrArg (batch data) (Eq.symm count)))

end ShaStream

namespace ShaStream

theorem samePrefix {S I : Type} [m : Machine S I] (seed : S) (x y : Nat → I) (n : Nat)
    (same : ∀ t, t < n → x t = y t) : run seed x n = run seed y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact mapTwo m.push (ih (fun t lt => same t (Nat.le_succ_of_le lt)))
      (same n (Nat.lt_succ_self n))

def appended (data : Bytes) (n : Nat) (tail : Bytes) : Bytes :=
  fun i => if i < n then data i else tail (i - n)

theorem appendedExact (data : Bytes) (n : Nat) (tail : Bytes) (k : Nat) :
    absorb start (appended data n tail) (n + k) = absorb (absorb start data n) tail k :=
  let v := appended data n tail
  have before : absorb start v n = absorb start data n :=
    @samePrefix _ _ wordByte start v data n (fun _ lt => ite_eq_left lt)
  have after : ∀ i, i < k → v (n + i) = tail i :=
    fun i _ => Eq.trans (ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right n i)))
      (congrArg tail (dropHead n i))
  Eq.trans (Eq.symm (partition start v n k))
    (Eq.trans (congrArg (fun s => absorb s (fun i => v (n + i)) k) before)
      (@samePrefix _ _ wordByte (absorb start data n) (fun i => v (n + i)) tail k after))

def padded (data : Bytes) (n r : Nat) : Bytes :=
  appended data n (padding n (if r < 56 then 56 - r else 120 - r))

-- The batch specification reads complete 64-byte windows from the padded input.
-- Use n = 64*q + r with r below 64.
def batchHash (data : Bytes) (n q r : Nat) : Digest :=
  batch (padded data n r) (q + if r < 56 then 1 else 2)

theorem terminalState (data : Bytes) (n : Nat) :
    let s := absorb start data n
    absorb start (padded data n s.used.toNat) (n + (beforeLength s.used + 8)) = finish s :=
  let s := absorb start data n
  let gap := beforeLength s.used
  Eq.trans (appendedExact data n (padding n gap) (gap + 8))
    (congrArg (fun t => absorb s (padding t gap) (gap + 8)) (Eq.symm (messageSize data n).right))

theorem asBatch (data : Bytes) (n : Nat) :
    let s := absorb start data n
    hash data n = batchHash data n s.blocks s.used.toNat :=
  let s := absorb start data n
  let m := n + (beforeLength s.used + 8)
  let full := padded data n s.used.toNat
  have state : absorb start full m = finish s := terminalState data n
  have count : (absorb start full m).blocks = s.blocks + extraBlocks s.used :=
    Eq.trans (congrArg Stream.blocks state) (finishBlocks s (messageSize data n).left)
  Eq.trans (congrArg Stream.chain (Eq.symm state))
    (Eq.trans (consumed full m) (congrArg (batch full) count))

theorem sameCount {a b r : Nat} (e : 64 * a + r = 64 * b + r) : a = b :=
  have eq : 64 * a = 64 * b :=
    Eq.trans (Eq.symm (dropHead r (64 * a)))
      (Eq.trans (congrArg (fun z => z - r)
        (Eq.trans (Nat.add_comm r (64 * a)) (Eq.trans e (Nat.add_comm (64 * b) r))))
        (dropHead r (64 * b)))
  Nat.le_antisymm
    (Nat.le_of_not_gt (fun lt => Nat.ne_of_lt
      (Nat.mul_lt_mul_of_pos_left lt (by decide : 0 < 64)) (Eq.symm eq)))
    (Nat.le_of_not_gt (fun lt => Nat.ne_of_lt
      (Nat.mul_lt_mul_of_pos_left lt (by decide : 0 < 64)) eq))

-- The streaming digest equals direct compression of the original padded bytes.
-- The result is the eight canonical digest words in order.
theorem batchExact (data : Bytes) (n q r : Nat) (division : n = 64 * q + r) (short : r < 64) :
    hash data n = batchHash data n q r :=
  let s := absorb start data n
  have span : size s = 64 * q + r := Eq.trans (messageSize data n).right division
  have last : s.used.toNat = r :=
    Eq.trans (Eq.symm (usedValue s (messageSize data n).left)) (residual short span)
  have count : s.blocks = q :=
    sameCount (Eq.trans (congrArg (fun z => 64 * s.blocks + z) (Eq.symm last)) span)
  Eq.trans (asBatch data n) (mapTwo (batchHash data n) count last)

theorem splitBatch (data : Bytes) (m n q r : Nat)
    (division : m + n = 64 * q + r) (short : r < 64) :
    (finish (absorb (absorb start data m) (fun t => data (m + t)) n)).chain =
    batchHash data (m + n) q r :=
  Eq.trans (congrArg (fun s => (finish s).chain) (partition start data m n))
    (batchExact data (m + n) q r division short)

end ShaStream
