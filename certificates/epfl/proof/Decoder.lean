set_option genInjectivity false
/- SPDX-License-Identifier: MIT
   Natsuki Yamaguchi, Copull
   https://copull.ai
   https://github.com/copull-ai/proofs

   EPFL 8-to-256 decoder. Input a is count[0], h is count[7].
   Output address i..p is little endian, p = false selects selectp1.
   The meaning of each port is determined by the two BLIF files identified
   below. The accompanying checker binds their cubes to this model.
-/
namespace Decoder

/- Evaluate the two possible continuations of a Boolean input. -/
def both (f : Bool → Bool) : Bool := f false && f true

theorem point {f : Bool → Bool} (h : both f = true) (b : Bool) : f b = true := by
  unfold both at h
  cases e : f false
  · rw [e] at h
    cases h
  · rw [e] at h
    cases b
    · exact e
    · exact h

def full (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  both fun a => both fun b => both fun c => both fun d =>
  both fun e => both fun z => f a b c d e z

theorem choose {f : Bool → Bool → Bool → Bool → Bool → Bool → Bool}
    (h : full f = true) (a b c d e z : Bool) : f a b c d e z = true :=
  point (point (point (point (point (point h a) b) c) d) e) z

def agree (x y : Bool) : Bool := bif y then x else !x

theorem agreeTrue {x y : Bool} (h : agree x y = true) : x = y := by
  cases x <;> cases y <;> first | rfl | cases h

/- Select by a pair of address bits, least significant first. -/
@[noinline] def pick (a b r s t u : Bool) : Bool :=
  bif b then (bif a then u else t) else (bif a then s else r)

/- A three-bit population count has parity as its low bit, majority as
   its high bit. This selects the row of a symmetric three-bit cofactor. -/
@[noinline] def byWeight (a b c r s t u : Bool) : Bool :=
  pick (agree (agree a b) c) ((a && b) || ((a || b) && c)) r s t u

def sense (x : UInt64) : Bool := if x < 1 then false else true

def drive (x : Bool) : UInt64 := bif x then 1 else 0

theorem senseDrive (x : Bool) : sense (drive x) = x := by cases x <;> rfl

@[noinline] def cell (a b c w : Bool) : Bool := a && b && c && w

/- Original BLIF (SHA-256)
   47cd7abc0e02c47e56c148040027eb8d6c054d3c89265310e5001f79393468bf
   Each positive AND cone expands to one minterm on all eight pins.
   The first six literals form the bank-independent part. -/
def direct (i j k l m n a b c d e f : Bool) : Bool :=
  ((agree a i && agree c k) && (agree b j && agree d l)) && (agree e m && agree f n)

/- Mapped BLIF (SHA-256)
   08c8dc04a96bc5f0b52cd4b3f5e995b280fd0c36964bf4fb3dec2dda19c7f309
   The four shared w signals classify the weight of a..f modulo four.
   A leaf fixes three pins and tests one w. Its three omitted target
   bits agree. Their weight lies between zero and three inclusive,
   so the residue determines it uniquely. Each leaf is shared here
   across four addresses that differ only in o,p. The selectors choose
   which physical output to read and are outside the mapped circuit. -/
def routed (i j k l m n a b c d e f : Bool) : Bool :=
  let u0 := byWeight a b c true false false false
  let u1 := byWeight a b c false true false false
  let u2 := byWeight a b c false false true false
  let u3 := byWeight a b c false false false true
  let w0 := byWeight d e f u0 u3 u2 u1
  let w1 := byWeight d e f u1 u0 u3 u2
  let w2 := byWeight d e f u2 u1 u0 u3
  let w3 := byWeight d e f u3 u2 u1 u0
  pick m n
    (pick k l
      (pick i j (cell (!d) (!e) (!f) w0) (cell a (!e) (!f) w1) (cell b (!e) (!f) w1) (cell a b (!f) w2))
      (pick i j (cell c (!e) (!f) w1) (cell a c (!f) w2) (cell b c (!f) w2) (cell (!d) (!e) (!f) w3))
      (pick i j (cell d (!e) (!f) w1) (cell a d (!f) w2) (cell b d (!f) w2) (cell (!c) (!e) (!f) w3))
      (pick i j (cell c d (!f) w2) (cell (!b) (!e) (!f) w3) (cell (!a) (!e) (!f) w3) (cell d (!e) (!f) w0)))
    (pick k l
      (pick i j (cell (!d) e (!f) w1) (cell a e (!f) w2) (cell b e (!f) w2) (cell (!c) (!d) (!f) w3))
      (pick i j (cell c e (!f) w2) (cell (!b) (!d) (!f) w3) (cell (!a) (!d) (!f) w3) (cell (!d) e (!f) w0))
      (pick i j (cell d e (!f) w2) (cell (!b) (!c) (!f) w3) (cell (!a) (!c) (!f) w3) (cell (!c) e (!f) w0))
      (pick i j (cell (!a) (!b) (!f) w3) (cell (!b) e (!f) w0) (cell (!a) e (!f) w0) (cell d e (!f) w1)))
    (pick k l
      (pick i j (cell (!d) (!e) f w1) (cell a (!e) f w2) (cell b (!e) f w2) (cell (!c) (!d) (!e) w3))
      (pick i j (cell c (!e) f w2) (cell (!b) (!d) (!e) w3) (cell (!a) (!d) (!e) w3) (cell (!d) (!e) f w0))
      (pick i j (cell d (!e) f w2) (cell (!b) (!c) (!e) w3) (cell (!a) (!c) (!e) w3) (cell (!c) (!e) f w0))
      (pick i j (cell (!a) (!b) (!e) w3) (cell (!b) (!e) f w0) (cell (!a) (!e) f w0) (cell d (!e) f w1)))
    (pick k l
      (pick i j (cell (!d) e f w2) (cell (!b) (!c) (!d) w3) (cell (!a) (!c) (!d) w3) (cell (!c) (!d) f w0))
      (pick i j (cell (!a) (!b) (!d) w3) (cell (!b) (!d) f w0) (cell (!a) (!d) f w0) (cell (!d) e f w1))
      (pick i j (cell (!a) (!b) (!c) w3) (cell (!b) (!c) f w0) (cell (!a) (!c) f w0) (cell (!c) e f w1))
      (pick i j (cell (!a) (!b) f w0) (cell (!b) e f w1) (cell (!a) e f w1) (cell d e f w2)))

def aligned (i j k l m n a b c d e f : Bool) : Bool :=
  agree (routed i j k l m n a b c d e f) (direct i j k l m n a b c d e f)

/- Every low input and output address, checked by kernel reduction. -/
theorem low (i j k l m n a b c d e f : Bool) :
    routed i j k l m n a b c d e f = direct i j k l m n a b c d e f := by
  have t : full (fun r s t u v w => full (aligned r s t u v w)) = true := rfl
  exact agreeTrue (choose (choose t i j k l m n) a b c d e f)

def original (a b c d e f g h i j k l m n o p : Bool) : Bool :=
  direct i j k l m n a b c d e f && (agree g o && agree h (!p))

def implementation (a b c d e f g h i j k l m n o p : Bool) : Bool :=
  routed i j k l m n a b c d e f && (agree g o && agree h (!p))

theorem equivalent (a b c d e f g h i j k l m n o p : Bool) :
    implementation a b c d e f g h i j k l m n o p =
    original a b c d e f g h i j k l m n o p :=
  congrArg (fun z => z && (agree g o && agree h (!p))) (low i j k l m n a b c d e f)

/- The scalar interface treats every nonzero input word as one. -/
def query (a b c d e f g h i j k l m n o p : UInt64) : UInt64 :=
  drive (implementation (sense a) (sense b) (sense c) (sense d) (sense e) (sense f) (sense g)
    (sense h) (sense i) (sense j) (sense k) (sense l) (sense m) (sense n) (sense o) (sense p))

theorem query_correct (a b c d e f g h i j k l m n o p : UInt64) :
    query a b c d e f g h i j k l m n o p =
    drive (original (sense a) (sense b) (sense c) (sense d) (sense e) (sense f) (sense g)
      (sense h) (sense i) (sense j) (sense k) (sense l) (sense m) (sense n) (sense o) (sense p)) :=
  congrArg drive (equivalent (sense a) (sense b) (sense c) (sense d) (sense e) (sense f) (sense g)
    (sense h) (sense i) (sense j) (sense k) (sense l) (sense m) (sense n) (sense o) (sense p))

theorem query_bits (a b c d e f g h i j k l m n o p : Bool) :
    query (drive a) (drive b) (drive c) (drive d) (drive e) (drive f) (drive g) (drive h)
      (drive i) (drive j) (drive k) (drive l) (drive m) (drive n) (drive o) (drive p) =
    drive (original a b c d e f g h i j k l m n o p) := by
  rw [query_correct,
    senseDrive a, senseDrive b, senseDrive c, senseDrive d, senseDrive e, senseDrive f, senseDrive g, senseDrive h,
    senseDrive i, senseDrive j, senseDrive k, senseDrive l, senseDrive m, senseDrive n, senseDrive o, senseDrive p]

end Decoder
