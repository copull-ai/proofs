set_option genInjectivity false
/- SPDX-License-Identifier: MIT
   Natsuki Yamaguchi, Copull
   https://copull.ai
   https://github.com/copull-ai/proofs

   Compositional equivalence of seven local substitutions in the EPFL
   square circuit. Each substitution reads at most seven Boolean signals.
   Three fixed bits select a substitution. Unused inputs are immaterial.
-/
namespace SquarePatch

def together (f : Bool → Bool) : Bool := f false && f true

theorem atBit {f : Bool → Bool} (h : together f = true) (b : Bool) : f b = true := by
  unfold together at h
  cases e : f false
  · rw [e] at h
    cases h
  · rw [e] at h
    cases b
    · exact e
    · exact h

abbrev Edit := Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool

def test (f : Edit) : Bool :=
  together fun u => together fun v => together fun w =>
  together fun a => together fun b => together fun c => together fun d =>
  together fun e => together fun h => together fun k => f u v w a b c d e h k

theorem instanceOf {f : Edit} (t : test f = true) (u v w a b c d e h k : Bool) :
    f u v w a b c d e h k = true :=
  atBit (atBit (atBit (atBit (atBit (atBit (atBit (atBit (atBit (atBit t u) v) w)
    a) b) c) d) e) h) k

def agree (x y : Bool) : Bool := bif x then y else !y

theorem ofAgreement {x y : Bool} (t : agree x y = true) : x = y := by
  cases x <;> cases y <;> first | rfl | cases t

def sense (x : UInt64) : Bool := if x < 1 then false else true

def drive (b : Bool) : UInt64 := bif b then 1 else 0

theorem senseDrive (b : Bool) : sense (drive b) = b := by cases b <;> rfl

/- An input, a common six-pin gate (including projections and constants),
   or a replacement with an ordered boundary. Sharing in an acyclic network
   can be unfolded without changing any input index. -/
inductive Wire where
  | input (i : Nat)
  | shared (op : Bool → Bool → Bool → Bool → Bool → Bool → Bool) (a b c d e h : Wire)
  | site (u v w : Bool) (a b c d e h k : Wire)

def read (edit : Edit) (bits : Nat → Bool) : Wire → Bool
  | .input i => bits i
  | .shared op a b c d e h =>
    op (read edit bits a) (read edit bits b) (read edit bits c) (read edit bits d)
       (read edit bits e) (read edit bits h)
  | .site u v w a b c d e h k =>
    edit u v w (read edit bits a) (read edit bits b) (read edit bits c) (read edit bits d)
      (read edit bits e) (read edit bits h) (read edit bits k)

theorem substitute {p q : Edit}
    (localEq : ∀ u v w a b c d e h k, p u v w a b c d e h k = q u v w a b c d e h k)
    (bits : Nat → Bool) (z : Wire) : read p bits z = read q bits z := by
  induction z with
  | input _ => rfl
  | shared _ _ _ _ _ _ _ ha hb hc hd he hh =>
    rw [read, read, ha, hb, hc, hd, he, hh]
  | site _ _ _ _ _ _ _ _ _ _ ha hb hc hd he hh hk =>
    rw [read, read, ha, hb, hc, hd, he, hh, hk, localEq]

end SquarePatch

namespace SquarePatch

/- BLIF SHA-256, in order before and after the edit.
   01910158d0e36fe85e9f26e29808365e150c5fce84aa03821be72f884bea8b3c
   a6e407a14d0f665f7caa58604fb3260bc7f6b67dc4ac8662f9a5694afb84f32b
   The three selector bits u,v,w are little endian.
   The list over each definition orders its boundary from a to k.
   The all-ones selector returns false in both circuits. -/

/- m_1369   m_1052, m_1118, m_1176, m_1269, m_1292, m_704, m_857 -/
@[noinline] def old0 (a b c d e h k : Bool) : Bool :=
  let t0 := (agree h (bif d then (bif b then (!e && k) else (!k && e)) else (agree a (bif e then (b && k) else (b || k)))))
  let t1 := (!(agree c t0))
  (bif t1 then (bif e then (b && (k && (!(agree c h)))) else (bif c then (!h && (b || k)) else (h && (b || k)))) else (bif e then (bif c then (!h || (b && k)) else (h || (b && k))) else (b || (k || (!(agree c h))))))

/- m_1370   m_1176, m_1250, m_1270, m_1292, m_1293, m_1295, m_1316 -/
@[noinline] def old1 (a b c d e h k : Bool) : Bool :=
  let t0 := (!(agree a k))
  (!(agree t0 (bif d then (e || (bif h then (b && c) else (b || c))) else (e && (bif h then (b && c) else (b || c))))))

/- m_1425   m_1176, m_1316, m_1317, m_1370, m_1371, m_1399 -/
@[noinline] def old2 (a b c d e h : Bool) : Bool :=
  let t0 := (!(agree a b))
  (agree e (agree h (bif d then c else t0)))

/- m_1484   m_1176, m_1316, m_1317, m_1370, m_1371, m_1399, m_1462 -/
@[noinline] def old3 (a b c d e h k : Bool) : Bool :=
  let t0 := (!(agree a b))
  let t1 := (agree e (agree h (bif d then c else t0)))
  (bif k then (bif e then (!h && (t1 && (!c || (!t0)))) else (bif h then (t1 && (!c || (!t0))) else (bif t0 then (!c || t1) else (!t1 || c)))) else (bif t1 then (e && (h && (c || t0))) else (bif e then (bif t0 then (!c || (!h)) else (c || h)) else (h && (c || t0)))))

/- asquared[105]   asquared[104], m_1176, m_1292, m_1316 -/
@[noinline] def old4 (a b c d : Bool) : Bool :=
  let t0 := (!(agree b d))
  (agree t0 (!c || a))

/- asquared[106]   asquared[104], m_1176, m_1292, m_1316, m_1399 -/
@[noinline] def old5 (a b c d e : Bool) : Bool :=
  let t0 := (!(agree b d))
  (agree e (!c || (!t0 || a)))

/- asquared[108]   asquared[104], m_1176, m_1292, m_1316, m_1399, m_1462, m_1482 -/
@[noinline] def old6 (a b c d e h k : Bool) : Bool :=
  let t0 := (!(agree b d))
  (!(agree k (!a && (c && (e && (h && t0))))))

def old (u v w a b c d e h k : Bool) : Bool :=
  (bif w then
    (bif v then
      (bif u then false else old6 a b c d e h k)
      else
      (bif u then old5 a b c d e else old4 a b c d))
    else
    (bif v then
      (bif u then old3 a b c d e h k else old2 a b c d e h)
      else
      (bif u then old1 a b c d e h k else old0 a b c d e h k)))

/- m_1369   m_1052, m_1118, m_1176, m_1269, m_1292, m_704, m_857 -/
@[noinline] def new0 (a b c d e h k : Bool) : Bool :=
  let t0 := (agree h (bif d then (bif b then (!e && k) else (!k && e)) else (agree a (bif e then (b && k) else (b || k)))))
  (bif t0 then (bif h then (bif e then (a && k) else (a || k)) else c) else (bif h then (!c) else (bif e then (a && k) else (a || k))))

/- m_1370   m_1176, m_1250, m_1270, m_1292, m_1293, m_1295, m_1316 -/
@[noinline] def new1 (a b c d e h k : Bool) : Bool :=
  let t0 := (agree d (agree e (bif h then (b && c) else (b || c))))
  (agree a (agree k (bif t0 then (d && e) else (d || e))))

/- m_1425   m_1176, m_1316, m_1317, m_1370, m_1371, m_1399 -/
@[noinline] def new2 (a b c d e h : Bool) : Bool :=
  (agree e (agree h (bif d then c else (!(agree a b)))))

/- m_1484   m_1176, m_1316, m_1317, m_1370, m_1371, m_1399, m_1462 -/
@[noinline] def new3 (a b c d e h k : Bool) : Bool :=
  let t0 := (agree e (agree h (bif d then c else (!(agree a b)))))
  (!(agree k (bif t0 then (e && h) else (e || h))))

/- asquared[105]   asquared[104], m_1176, m_1292, m_1316 -/
@[noinline] def new4 (a b c d : Bool) : Bool :=
  (agree b (agree d (!a && c)))

/- asquared[106]   asquared[104], m_1176, m_1292, m_1316, m_1399 -/
@[noinline] def new5 (a b c d e : Bool) : Bool :=
  let t0 := (agree b (agree d (!a && c)))
  (agree e (t0 || (agree b d)))

/- asquared[108]   asquared[104], m_1176, m_1292, m_1316, m_1399, m_1462, m_1482 -/
@[noinline] def new6 (a b c d e h k : Bool) : Bool :=
  let t0 := (agree b (agree d (!a && c)))
  (agree k (!c || (!e || (!h || (a || t0)))))

def new (u v w a b c d e h k : Bool) : Bool :=
  (bif w then
    (bif v then
      (bif u then false else new6 a b c d e h k)
      else
      (bif u then new5 a b c d e else new4 a b c d))
    else
    (bif v then
      (bif u then new3 a b c d e h k else new2 a b c d e h)
      else
      (bif u then new1 a b c d e h k else new0 a b c d e h k)))

theorem localEquality (u v w a b c d e h k : Bool) :
    new u v w a b c d e h k = old u v w a b c d e h k := by
  have t : test (fun i j l p q r s x y z =>
    agree (new i j l p q r s x y z) (old i j l p q r s x y z)) = true := rfl
  exact ofAgreement (instanceOf t u v w a b c d e h k)

theorem network (bits : Nat → Bool) (out : Wire) :
    read new bits out = read old bits out :=
  substitute localEquality bits out

/- Scalar interface. Each nonzero input word denotes true. -/
def query (u v w a b c d e h k : UInt64) : UInt64 :=
  drive (new (sense u) (sense v) (sense w) (sense a) (sense b)
    (sense c) (sense d) (sense e) (sense h) (sense k))

theorem queryCorrect (u v w a b c d e h k : UInt64) :
    query u v w a b c d e h k =
    drive (old (sense u) (sense v) (sense w) (sense a) (sense b)
      (sense c) (sense d) (sense e) (sense h) (sense k)) :=
  congrArg drive (localEquality (sense u) (sense v) (sense w) (sense a) (sense b)
    (sense c) (sense d) (sense e) (sense h) (sense k))

theorem queryBits (u v w a b c d e h k : Bool) :
    query (drive u) (drive v) (drive w) (drive a) (drive b)
      (drive c) (drive d) (drive e) (drive h) (drive k) =
    drive (old u v w a b c d e h k) := by
  rw [queryCorrect, senseDrive, senseDrive, senseDrive, senseDrive, senseDrive,
    senseDrive, senseDrive, senseDrive, senseDrive, senseDrive]

end SquarePatch
