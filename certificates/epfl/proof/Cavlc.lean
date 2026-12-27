set_option genInjectivity false
/- SPDX-License-Identifier: MIT
   Natsuki Yamaguchi, Copull
   https://copull.ai
   https://github.com/copull-ai/proofs

   EPFL CAVLC. The ten inputs in declaration order are totalcoeffs[0..4],
   ctable[0..2], trailingones[0..1]. All assignments are specified.
   The output tuple is coeff_token[0..5] followed by ctoken_len[0..4].
-/
namespace Cavlc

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


def agree (a b : Bool) : Bool := bif a then b else !b

theorem agreeTrue {a b : Bool} (h : agree a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem split {x y : Bool} (h : (x && y) = true) : (x = true) ∧ (y = true) := by
  cases x
  · cases h
  · exact ⟨rfl, h⟩

structure Code where
  p0 : Bool
  p1 : Bool
  p2 : Bool
  p3 : Bool
  p4 : Bool
  p5 : Bool
  p6 : Bool
  p7 : Bool
  p8 : Bool
  p9 : Bool
  p10 : Bool

def same (x y : Code) : Bool :=
  agree x.p0 y.p0 && (
  agree x.p1 y.p1 && (
  agree x.p2 y.p2 && (
  agree x.p3 y.p3 && (
  agree x.p4 y.p4 && (
  agree x.p5 y.p5 && (
  agree x.p6 y.p6 && (
  agree x.p7 y.p7 && (
  agree x.p8 y.p8 && (
  agree x.p9 y.p9 && (
  agree x.p10 y.p10))))))))))

theorem sameTrue {x y : Code} (h : same x y = true) : x = y := by
  cases x
  cases y
  unfold same at h
  have e0 := agreeTrue (split h).1
  have h := (split h).2
  have e1 := agreeTrue (split h).1
  have h := (split h).2
  have e2 := agreeTrue (split h).1
  have h := (split h).2
  have e3 := agreeTrue (split h).1
  have h := (split h).2
  have e4 := agreeTrue (split h).1
  have h := (split h).2
  have e5 := agreeTrue (split h).1
  have h := (split h).2
  have e6 := agreeTrue (split h).1
  have h := (split h).2
  have e7 := agreeTrue (split h).1
  have h := (split h).2
  have e8 := agreeTrue (split h).1
  have h := (split h).2
  have e9 := agreeTrue (split h).1
  have h := (split h).2
  have e10 := agreeTrue h
  exact congr (congr (congr (congr (congr (congr (congr (congr (congr (congr (congrArg Code.mk e0) e1) e2) e3) e4) e5) e6) e7) e8) e9) e10

/- Original BLIF, SHA-256 4fa57f4dd3064e2e5acb444577dcc99b8db1eb8d41dbbe11d3ecd7d22fa4107f
   These five primitives are the five two-input truth tables in the file.
   Only single-use wires are inlined. The shared wires keep their own bindings. -/
@[noinline] def neither (a b : Bool) : Bool := !a && !b
@[noinline] def leftOnly (a b : Bool) : Bool := a && !b
@[noinline] def rightOnly (a b : Bool) : Bool := !a && b
@[noinline] def together (a b : Bool) : Bool := a && b
@[noinline] def either (a b : Bool) : Bool := a || b

def original (a b c d e f g h i j : Bool) : Code :=
  let r10 := neither d f
  let r11 := rightOnly b j
  let r12 := rightOnly a j
  let r13 := leftOnly b r12
  let r16 := leftOnly a j
  let r17 := neither b r16
  let r18 := leftOnly b j
  let r23 := neither c f
  let r25 := together b c
  let r28 := neither c d
  let r29 := leftOnly j r28
  let r30 := together a d
  let r33 := leftOnly b d
  let r39 := together h i
  let r40 := rightOnly f r39
  let r45 := neither f j
  let r48 := leftOnly a c
  let r50 := leftOnly c j
  let r51 := neither a b
  let r52 := together r50 r51
  let r58 := neither a c
  let r62 := neither a j
  let r63 := together a j
  let r64 := neither r62 r63
  let r65 := leftOnly b r64
  let r72 := rightOnly b c
  let r78 := neither c r16
  let r83 := together c j
  let r84 := rightOnly c r18
  let r86 := neither a d
  let r91 := leftOnly c d
  let r93 := leftOnly b i
  let r96 := neither b j
  let r104 := rightOnly a r28
  let r105 := rightOnly i r96
  let r113 := neither i j
  let r114 := rightOnly g r113
  let r115 := together e i
  let r120 := together e j
  let r122 := together f g
  let r127 := neither b d
  let r128 := rightOnly c r127
  let r131 := either (neither e (neither (neither g (neither (neither i (neither (neither c (neither
    (together r10 (neither r11 r13)) (rightOnly r17 (neither h r18)))) (neither h (rightOnly
    (neither j (neither (neither a r23) r25)) (neither (neither b (neither r29 r30)) r33)))))
    (neither d (neither (rightOnly (neither (leftOnly b (neither r40 (rightOnly h j)))
    (rightOnly (leftOnly b h) r45)) r48) (together r40 r52))))) (neither h (rightOnly
    (leftOnly d (neither (leftOnly i (neither (leftOnly g (neither f (together r11 r58)))
    (together f (together c r65)))) (neither f (neither (neither i (neither b r12)) (together
    r16 r72))))) (rightOnly (leftOnly i (neither (leftOnly f (neither (leftOnly g r78)
    (together r28 r65))) (together g (rightOnly (neither r83 r84) r86)))) (neither (neither f
    (neither (neither a (neither (together r11 r91) r93)) (neither i (neither r83 (leftOnly
    r96 (leftOnly d (rightOnly c g))))))) (together r104 r105))))))) (rightOnly a (together
    (neither h (neither (leftOnly f (neither r114 (together g r115))) (rightOnly i (neither
    (neither (leftOnly g j) r120) r122)))) r128))
  let r132 := together a i
  let r134 := neither c i
  let r138 := rightOnly f i
  let r139 := together g j
  let r140 := neither r138 r139
  let r143 := rightOnly i r45
  let r149 := rightOnly g j
  let r150 := leftOnly f i
  let r158 := together g i
  let r161 := rightOnly a f
  let r162 := rightOnly i j
  let r166 := neither g i
  let r174 := rightOnly g i
  let r180 := together f r134
  let r181 := neither d i
  let r182 := neither r138 r181
  let r187 := neither c (together d i)
  let r189 := rightOnly c i
  let r190 := together a r189
  let r191 := leftOnly a f
  let r200 := neither b i
  let r203 := rightOnly a i
  let r204 := neither b g
  let r205 := together a b
  let r214 := leftOnly d i
  let r215 := neither b c
  let r220 := together d r25
  let r231 := leftOnly c r51
  let r242 := either (neither h (neither (neither d (neither (neither b (neither (neither e (neither
    (leftOnly f (neither (together r83 r132) (together r62 r134))) (leftOnly c (rightOnly
    (neither a r140) (neither (together i r139) r143))))) (together r58 (neither r149 (neither
    r120 (neither g (neither r115 r150))))))) (neither e (neither (leftOnly b (neither
    (neither c (neither (together a (neither r140 r158)) (together r161 r162))) (neither j
    (neither r166 (leftOnly r138 (neither c (rightOnly a g))))))) (together r50 r174)))))
    (neither e (neither (neither j (neither (neither g (rightOnly (neither b (neither r180
    (together a r182))) (neither (neither a r187) (leftOnly b (rightOnly r190 (neither r161
    r191)))))) (neither f (neither (together d (neither (leftOnly c (rightOnly b g)) r200))
    (rightOnly c (rightOnly r203 (neither r204 r205))))))) (leftOnly j (neither (leftOnly g
    (rightOnly (leftOnly a (neither (together b f) (together r214 r215))) (neither (leftOnly f
    r28) r220))) (together r150 r220))))))) (together r10 (rightOnly g (neither e (neither r52
    (leftOnly h (neither (rightOnly i (neither r231 (leftOnly r78 r205))) (together r18
    r189)))))))
  let r243 := rightOnly d j
  let r247 := leftOnly d r189
  let r249 := leftOnly c f
  let r254 := rightOnly f g
  let r255 := rightOnly i r254
  let r270 := leftOnly g i
  let r271 := together b r243
  let r278 := leftOnly i j
  let r281 := rightOnly d e
  let r287 := together i r63
  let r293 := neither r162 r278
  let r298 := rightOnly b d
  let r302 := rightOnly b i
  let r308 := together b j
  let r313 := together c r113
  let r317 := leftOnly g r11
  let r320 := neither r96 r308
  let r330 := neither f g
  let r339 := either (neither h (neither (neither a (neither (neither e (rightOnly (rightOnly g (neither
    r243 (neither r33 r162))) (rightOnly (neither j (neither (leftOnly b (neither (leftOnly f
    r247) (leftOnly i (leftOnly d r249)))) (together r127 r255))) (rightOnly (leftOnly f
    (neither (neither b r187) (leftOnly c r174))) (neither (leftOnly d (neither (neither c
    (neither j (leftOnly g (together b i)))) (rightOnly b r162))) (together r270 r271))))))
    (rightOnly c (rightOnly (rightOnly f (neither r166 r278)) (rightOnly b r281))))) (neither
    e (neither (neither g (neither (neither d (neither (leftOnly b (neither (leftOnly f
    (neither r113 r287)) (rightOnly f r83))) (leftOnly c (rightOnly r96 r293)))) (leftOnly a
    (neither (rightOnly (leftOnly f r298) (rightOnly c r113)) (together r29 r302)))))
    (leftOnly r191 (neither (leftOnly d (rightOnly (leftOnly g (neither r302 (together c
    r308))) (neither (leftOnly i r50) r313))) (neither c (neither (leftOnly i (neither r18
    r317)) (leftOnly r181 r320))))))))) (together r330 (together r28 (neither e (neither
    (leftOnly b (neither r62 (together r39 r63))) (together r16 r200)))))
  let r344 := together i j
  let r347 := rightOnly c r281
  let r351 := together f i
  let r369 := together f j
  let r374 := leftOnly d f
  let r386 := leftOnly d g
  let r387 := together c r386
  let r397 := neither g r369
  let r409 := neither h (neither (neither a (neither (neither b (neither (neither e (neither (leftOnly d
    r149) (together c g))) (rightOnly (neither r122 (together r330 r344)) r347))) (neither e
    (neither (leftOnly b (rightOnly (leftOnly c (neither r143 (together r149 r351))) (neither
    r255 (leftOnly d (leftOnly f r174))))) (together c r254))))) (neither e (rightOnly
    (leftOnly a (neither (leftOnly b (rightOnly (neither j (neither (leftOnly c r182)
    (rightOnly c r351))) (neither (neither c (neither d (rightOnly i r369))) (neither (neither
    g r214) r374)))) (neither j (neither (rightOnly d r254) (together r180 r204)))))
    (rightOnly (neither b (neither (leftOnly j (neither (rightOnly r28 r254) r387)) (neither i
    (neither r386 (rightOnly j r254))))) (neither (leftOnly d (neither (neither c (neither r45
    r166)) (leftOnly r397 (neither r308 r351)))) (together r254 (together b r278)))))))
  let r411 := leftOnly d e
  let r413 := rightOnly a r215
  let r417 := together r122 (neither h (neither (rightOnly e r231) (rightOnly (neither r281 r411)
    r413)))
  let r418 := together r51 r347
  let r422 := together r122 (neither h (neither r418 (leftOnly r411 r413)))
  let r423 := neither b f
  let r438 := neither r113 r344
  let r439 := leftOnly g r438
  let r441 := neither r50 (rightOnly c j)
  let r462 := neither a g
  let r468 := together a r158
  let r473 := neither a i
  let r479 := rightOnly c f
  let r485 := leftOnly c r113
  let r494 := together c i
  let r507 := neither (neither e (neither (neither d (neither (neither h (leftOnly (neither (leftOnly i
    (neither (leftOnly a (neither (rightOnly g (neither j (leftOnly c r423))) (together f
    r308))) (together c (neither a r45)))) (leftOnly f (neither r105 (together c r12))))
    (together r439 r441))) (leftOnly r330 (neither (neither a (neither r84 (leftOnly r72
    (leftOnly i (leftOnly h j))))) (rightOnly c (leftOnly h (neither r113 (together r132
    r308)))))))) (neither h (rightOnly (leftOnly d (rightOnly (neither f (leftOnly (neither
    (leftOnly a (neither r105 r308)) (together c r18)) (together r462 (rightOnly r200 r320))))
    (neither (leftOnly j (neither (rightOnly i r205) (neither c (neither r93 r468))))
    (together r18 (neither r191 r473))))) (neither (leftOnly b (neither (neither i (neither
    (rightOnly r64 r479) (leftOnly r12 (neither g r249)))) (leftOnly g (neither r287 r485))))
    (neither b (neither (rightOnly c (neither j (neither r191 (neither i r462)))) (together
    r12 r494)))))))) (neither h (neither r122 (together r104 (rightOnly b e))))
  let r534 := rightOnly a r134
  let r542 := rightOnly c d
  let r549 := leftOnly f j
  let r556 := together d f
  let r566 := together c d
  let r574 := together i r369
  let r591 := leftOnly e h
  let r594 := neither (neither e (neither (neither h (neither (neither f (rightOnly (leftOnly b
    (rightOnly (neither c (rightOnly (leftOnly a (neither r139 (rightOnly d i))) (neither
    (leftOnly j (neither r270 (together r203 r386))) (rightOnly j r158)))) (neither (leftOnly
    c (neither (rightOnly d r344) (neither g (neither r132 (leftOnly d r344))))) (rightOnly d
    r114)))) (neither (neither b (rightOnly (leftOnly d (neither (rightOnly c (neither g
    (neither r62 r162))) (rightOnly a r439))) (neither (neither j (neither r468 r534))
    (leftOnly r485 (neither g r181))))) (together r542 (rightOnly j r270))))) (neither g
    (rightOnly (leftOnly b (rightOnly (neither d (neither (leftOnly i (neither (leftOnly a
    r441) (rightOnly a r549))) (together r83 r150))) (neither (neither i (neither (neither a
    (neither r50 r556)) (together d r479))) (together r542 r549)))) (neither (neither b
    (neither (leftOnly f (neither r566 (neither r438 (neither c r30)))) (together r30 r313)))
    (together r566 r574)))))) (together r10 (leftOnly r204 (neither (rightOnly a (leftOnly c
    r293)) (together r48 (rightOnly j r39))))))) (together (together r23 r86) (together r204
    r591))
  let r599 := neither r10 (rightOnly b f)
  let r628 := neither b r113
  let r656 := neither (neither e (neither (neither h (neither (neither g (rightOnly (neither i
    (rightOnly (neither a (neither r271 (together r215 r549))) (neither (rightOnly c
    (rightOnly r599 (neither r96 r243))) (leftOnly r91 (leftOnly r320 r423))))) (neither
    (neither j (neither (leftOnly i (neither (rightOnly c (neither r86 r599)) (together r127
    r191))) (together r25 (neither r556 (neither f r203))))) (leftOnly j (neither (together b
    (neither r247 (neither r249 r556))) (together r189 (rightOnly r161 r298))))))) (leftOnly
    r374 (rightOnly (leftOnly a (neither r317 (leftOnly c r628))) (neither (leftOnly c
    (neither g r93)) (leftOnly r317 (leftOnly i r18))))))) (rightOnly g (leftOnly r10 (neither
    (neither b (neither (neither j (neither r190 (neither a (neither r134 r494)))) (together
    r83 r473))) (together r308 r534)))))) (together r413 (together r10 r591))
  let r664 := neither d r45
  let r695 := rightOnly (leftOnly e r128) (rightOnly (neither r628 (neither h (together r191 r387)))
    (rightOnly (leftOnly a (neither h r128)) (rightOnly (leftOnly h r91) (rightOnly (leftOnly
    b (rightOnly (neither c (neither r664 (leftOnly r203 (leftOnly d r139)))) (neither
    (rightOnly f (rightOnly r344 r387)) (neither d (neither g r574))))) (neither (neither b
    (neither (neither c (neither (leftOnly d (neither r139 (leftOnly r203 r397))) (neither d
    (leftOnly e r330)))) (together c (leftOnly r664 (neither i r369))))) (leftOnly g (neither
    f r91)))))))
  let r702 := together r330 (neither h (neither r418 (together c (leftOnly r411 (neither r13 (neither i
    r17))))))
  ⟨r131, r242, r339, r409, r417, r422, r507, r594, r656, r695, r702⟩

/- Mapped BLIF, SHA-256 e288135456e46bc64d349785c57a8b9f298f3811940c3c6487da292f323c479c
   Circuit lineage includes Kaiyan Chang (PR 153), Nahum Ochoa (PR 146)
   and Reichl and Slivovsky (2026).
   mux s x y selects x when s is false. In each cell, a is the least
   significant address bit. A comment records the 64-bit truth mask. -/
@[noinline] def mux (s x y : Bool) : Bool := bif s then y else x

/- 0x09f8003c003e0101 -/
@[noinline] def tile10 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux c (mux b (!a) false) false) (mux d (mux c (mux b a true) (!b)) false)) (mux e (mux d
  (mux c b (!b)) false) (mux d (mux c (mux b false a) true) (mux c (mux b (!a) a) false)))

/- 0x8148400be2048823 -/
@[noinline] def tile11 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux c (!b) (mux b a false)) (mux b false a)) (mux d (mux c (mux b false (!a)) false)
  (mux c (mux b a false) (mux b a true)))) (mux e (mux d (mux c (mux b true a) false) (mux c false (mux b
  false (!a)))) (mux d (mux c (mux b false a) (mux b false (!a))) (mux c (mux b (!a) false) (mux b false
  a))))

/- 0x89d7423f403d18a8 -/
@[noinline] def tile12 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux c (mux b false a) a) (mux c (mux b false a) (mux b (!a) false))) (mux d (mux c
  (mux b (!a) true) (!b)) (mux c false (mux b false (!a))))) (mux e (mux d (mux c true (!b)) (mux c (mux b a
  false) (mux b false (!a)))) (mux d (mux c (mux b true (!a)) (mux b (!a) true)) (mux c (mux b (!a) a) (mux
  b false a))))

/- 0x003f800382058002 -/
@[noinline] def tile13 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux c (mux b a false) false) (mux c false (mux b false a))) (mux d (mux c (!a) false)
  (mux c (mux b a false) (mux b false a)))) (mux e (mux d (mux c (!b) false) (mux c false (mux b false a)))
  (mux d (mux c true (!b)) false))

/- 0x104f27735375f467 -/
@[noinline] def tile14 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux c (mux b true (!a)) (mux b a (!a))) (mux c (mux b false (!a)) true)) (mux d (mux
  c (!a) (mux b true (!a))) (mux c (!b) (!a)))) (mux e (mux d (mux c (!b) (mux b true (!a))) (mux c (mux b
  true (!a)) (mux b a false))) (mux d (mux c true (mux b false (!a))) (mux c false (mux b (!a) false))))

/- 0x0000000100000000 -/
@[noinline] def tile15 (a b c d e f : Bool) : Bool :=
  mux f false (mux e (mux d (mux c (mux b (!a) false) false) false) false)

/- 0x000800100014001f -/
@[noinline] def tile16 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux c true (mux b (!a) false)) false) (mux d (mux c (mux b false (!a)) (mux b (!a)
  false)) false)) (mux e (mux d (mux c false (mux b (!a) false)) false) (mux d (mux c (mux b false a) false)
  false))

/- 0x0000300003170303 -/
@[noinline] def tile17 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux c (!b) false) (mux d (mux c (mux b true (!a)) (mux b (!a) false)) (mux c (!b) false)))
  (mux e (mux d false (mux c false (!b))) false)

/- 0x2017258c299f11a5 -/
@[noinline] def tile18 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux c (!a) a) (mux b (!a) false)) (mux d (mux c true (mux b (!a) a)) (mux c (mux b
  (!a) a) (mux b a false)))) (mux e (mux d (mux c b (mux b false a)) (mux c (!a) (mux b a false))) (mux d
  (mux c (mux b true (!a)) (mux b (!a) false)) (mux c false (mux b a false))))

/- 0xfd4b0761550223bb -/
@[noinline] def tile19 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux b true a) (mux c (!b) (mux b a false))) (mux d (mux c (mux b a false) false)
  (!a))) (mux e (mux d (mux c (mux b (!a) false) (mux b a (!a))) (mux c (mux b true (!a)) false)) (mux d
  (mux c (mux b true a) (mux b false (!a))) (mux c (mux b (!a) true) true)))

/- 0x3c0828239c834fcd -/
@[noinline] def tile20 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux c (mux b (!a) true) b) (mux c true (mux b false (!a)))) (mux d (mux c (!b) (mux b
  false a)) (mux c b (mux b (!a) a)))) (mux e (mux d (mux c (!b) (mux b a false)) (mux c (mux b false a)
  (mux b a false))) (mux d (mux c (mux b false a) false) (mux c b (!b))))

/- 0x336eb7be8ddbb485 -/
@[noinline] def tile21 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux c (!a) (mux b false a)) (mux c (mux b false (!a)) (mux b true a))) (mux d (mux c
  (mux b true a) (mux b (!a) true)) (mux c (mux b (!a) true) (mux b false a)))) (mux e (mux d (mux c (mux b
  a true) (mux b true a)) (mux c (mux b true (!a)) (mux b true a))) (mux d (mux c (mux b a true) (mux b a
  (!a))) (!b)))

/- 0xc34711d333ab0127 -/
@[noinline] def tile22 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux c (mux b true (!a)) (mux b a false)) (mux c (mux b (!a) false) false)) (mux d
  (mux c (mux b true a) a) (!b))) (mux e (mux d (mux c (!b) (mux b (!a) true)) (mux b (!a) false)) (mux d
  (mux c (mux b true (!a)) (mux b false (!a))) (mux c (!b) b)))

/- 0x78003c043c021f01 -/
@[noinline] def tile23 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux c (mux b (!a) false) false) (mux c true (mux b (!a) false))) (mux d (mux c (mux b
  a false) false) (mux c b (!b)))) (mux e (mux d (mux c (mux b false (!a)) false) (mux c b (!b))) (mux d
  false (mux c (mux b false a) (mux b true (!a)))))

/- 0x1313131301031113 -/
@[noinline] def tile24 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux c (!b) (mux b (!a) false)) (mux b (!a) false)) (mux d (mux c (!b) false) (mux c
  (mux b (!a) false) false))) (mux c (!b) (mux b (!a) false))

/- 0x73306b2f71312211 -/
@[noinline] def tile25 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux b (!a) false) (mux b a false)) (mux d (mux c (mux b (!a) false) (!b)) (mux c (mux
  b (!a) false) (mux b true (!a))))) (mux e (mux d (mux c true (mux b a false)) (mux c (mux b true a) (mux b
  a (!a)))) (mux d (mux c false (!b)) (mux c (!b) (mux b true (!a)))))

/- 0x1101000300180007 -/
@[noinline] def tile26 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux c (mux b true (!a)) false) false) (mux d (mux c (mux b false a) (mux b (!a)
  false)) false)) (mux e (mux d (mux c (!b) false) false) (mux d (mux c (mux b (!a) false) false) (mux b
  (!a) false)))

/- 0x0004312208080102 -/
@[noinline] def tile27 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux c (mux b a false) false) (mux c (mux b (!a) false) false)) (mux c (mux b false a)
  false)) (mux e (mux d (mux b a false) (mux c (mux b (!a) false) (!b))) (mux d (mux c (mux b false (!a))
  false) false))

/- 0xa127880f986dba23 -/
@[noinline] def tile28 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux c (!b) (mux b a false)) (mux c a (mux b true a))) (mux d (mux c (mux b (!a) true)
  (mux b a (!a))) (mux c (mux b false a) (mux b (!a) a)))) (mux e (mux d (!c) (mux b false a)) (mux d (mux c
  (mux b true (!a)) (mux b a false)) (mux c (mux b (!a) false) a)))

/- 0x3ff0bde4bdd38f34 -/
@[noinline] def tile29 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux c (mux b false (!a)) (!b)) (mux c true (mux b false a))) (mux d (mux c (!b) (mux
  b (!a) true)) (mux c (mux b (!a) true) (mux b true a)))) (mux e (mux d (mux c (mux b false (!a)) (mux b a
  true)) (mux c (mux b (!a) true) (mux b true a))) (mux d c (mux c true (!b))))

/- 0xc018021c602f79ea -/
@[noinline] def tile30 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux c a (mux b a true)) (mux c (mux b (!a) a) (mux b true (!a)))) (mux d (mux c true
  (mux b a false)) (mux c false (mux b a (!a))))) (mux e (mux d (mux c b (mux b (!a) false)) (mux c (mux b a
  false) false)) (mux d (mux c (mux b false a) (mux b (!a) false)) (mux c false b)))

/- 0x043666551077f7e1 -/
@[noinline] def tile31 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux c (mux b (!a) false) (mux b a true)) (mux c (mux b true (!a)) true)) (mux d (mux
  b true (!a)) (mux c false (mux b (!a) false)))) (mux e (mux d (!a) (mux b a (!a))) (mux d (mux c (mux b a
  (!a)) (!b)) (mux c (mux b false (!a)) false)))

/- 0xaaaa42e796b1ef77 -/
@[noinline] def tile32 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux b true (!a)) (mux c true (mux b a true))) (mux d (mux c (mux b (!a) false) (mux b
  true a)) (mux c (mux b a (!a)) (mux b (!a) a)))) (mux e (mux d (mux c (mux b true (!a)) (mux b a true))
  (mux c (mux b a false) (mux b false (!a)))) a)

/- 0x414dbe1f75899844 -/
@[noinline] def tile33 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux b false (!a)) (mux c (mux b false a) (mux b (!a) a))) (mux d (mux c (mux b (!a)
  a) (mux b false a)) (mux c (!a) (mux b true (!a))))) (mux e (mux d (mux c true (mux b (!a) false)) (mux c
  (mux b a true) (mux b true a))) (mux d (mux c (mux b (!a) true) (mux b false (!a))) (mux c (mux b (!a)
  false) (mux b false (!a)))))

/- 0xb0b0bc3cbe94ff48 -/
@[noinline] def tile34 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux c (mux b false a) (mux b false (!a))) true) (mux d (mux c (mux b false (!a)) (mux
  b (!a) a)) (mux c (mux b a true) (mux b true a)))) (mux e (mux d (mux c b (!b)) (mux c b (mux b true a)))
  (mux c false (mux b true a)))

/- 0xb4c8bf307d18ff85 -/
@[noinline] def tile35 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux c (!a) (mux b false a)) true) (mux d (mux c (mux b false a) (mux b (!a) false))
  (mux c (mux b (!a) true) (mux b true (!a))))) (mux e (mux d (mux c false (!b)) (mux c true (mux b true
  a))) (mux d (mux c (mux b false a) b) (mux c (mux b false (!a)) (mux b true a))))

/- 0xb8bcbdb9c5deae8f -/
@[noinline] def tile36 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux c true (mux b false a)) (mux c (mux b a true) a)) (mux d (mux c (mux b a true)
  (mux b (!a) true)) (mux c (!a) b))) (mux e (mux d (mux c (mux b (!a) a) (mux b true a)) (mux c (mux b (!a)
  true) (mux b true a))) (mux d (mux c b (mux b true a)) (mux c (mux b false a) (mux b true a))))

/- 0x000000010000fff0 -/
@[noinline] def tile37 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d c true) false) (mux e (mux d (mux c (mux b (!a) false) false) false) false)

/- 0xb36020c5d9d526ee -/
@[noinline] def tile38 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux b a true) (mux c (mux b a (!a)) (mux b a false))) (mux d (mux c (!a) (mux b (!a)
  true)) (mux c (mux b (!a) a) (mux b (!a) true)))) (mux e (mux d (mux c (!a) b) (mux c false (mux b a
  false))) (mux d (mux c false (mux b a (!a))) (mux c (!b) (mux b true a))))

/- 0xda555a0ef3c94f59 -/
@[noinline] def tile39 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux c (mux b (!a) a) (!a)) (mux c true (mux b false (!a)))) (mux d (mux c (mux b (!a)
  a) b) (mux c (!b) true))) (mux e (mux d (mux c (mux b a true) false) (mux c a (!a))) (mux d (!a) (mux c a
  (mux b (!a) true))))

/- 0x404020c000100000 -/
@[noinline] def tile40 (a b c d e f : Bool) : Bool :=
  mux f (mux e false (mux d (mux c false (mux b (!a) false)) false)) (mux e (mux d (mux c false b) (mux c
  false (mux b a false))) (mux c false (mux b false (!a))))

/- 0x4150e9be0110c9d8 -/
@[noinline] def tile41 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux c (mux b false a) (mux b (!a) true)) (mux c (mux b (!a) a) b)) (mux d (mux c
  false (mux b (!a) false)) (mux c (mux b (!a) false) false))) (mux e (mux d (mux c (mux b a true) (mux b
  true a)) (mux c (mux b (!a) a) (mux b a true))) (mux d (mux c false (!a)) (mux c (mux b (!a) false) (mux b
  false (!a)))))

/- 0x8c450b1f2539066d -/
@[noinline] def tile42 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux c (mux b (!a) true) (mux b a (!a))) (mux c (mux b a (!a)) false)) (mux d (mux c
  (mux b (!a) a) (!b)) (mux c (!a) (mux b a false)))) (mux e (mux d (mux c true (mux b (!a) false)) (mux c
  (mux b true a) false)) (mux d (mux c (!a) (mux b false (!a))) (mux c b (mux b false a))))

/- 0x81fa3072f586c7ed -/
@[noinline] def tile43 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux c (mux b (!a) true) (mux b a true)) (mux c (mux b true (!a)) b)) (mux d (mux c
  (mux b a (!a)) (mux b false a)) (mux c (!a) true))) (mux e (mux d (mux c (mux b a false) (mux b true
  (!a))) (mux c false (!b))) (mux d (mux c a true) (mux c (mux b (!a) false) (mux b false a))))

/- 0x70f100e08000c010 -/
@[noinline] def tile44 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux c false (mux b (!a) false)) (mux c false b)) (mux d false (mux c false (mux b
  false a)))) (mux e (mux d (mux c false (mux b a true)) false) (mux d (mux c (mux b (!a) false) true) (mux
  c false (mux b true (!a)))))

/- 0x403360007a3aae00 -/
@[noinline] def tile45 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d false (mux c (mux b a true) a)) (mux d (mux c a (!b)) (mux c a (mux b true (!a)))))
  (mux e (mux d false (mux c false (mux b a (!a)))) (mux d (!b) (mux c false (mux b false (!a)))))

/- 0x8880000800000000 -/
@[noinline] def tile46 (a b c d e f : Bool) : Bool :=
  mux f false (mux e (mux d (mux c (mux b false a) false) false) (mux d (mux c false (mux b false a)) (mux b
  false a)))

/- 0xb7ffffff88000000 -/
@[noinline] def tile47 (a b c d e f : Bool) : Bool :=
  mux f (mux e false (mux d false (mux b false a))) (mux e true (mux d true (mux c (mux b true (!a)) (mux b
  true a))))

/- 0x9edefe8abfcfffcf -/
@[noinline] def tile48 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux c true b) true) (mux d (mux c true b) (mux c true (mux b true a)))) (mux e (mux d
  (mux c a (mux b false a)) (mux c (mux b a true) true)) (mux d (mux c (mux b a true) (mux b (!a) true))
  (mux c (mux b a true) (mux b (!a) a))))

/- 0x6fb7df7f3fe37f97 -/
@[noinline] def tile49 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d (mux c (mux b true (!a)) (mux b (!a) a)) (mux c true (mux b true (!a)))) (mux d (mux c
  (!b) (mux b a true)) (mux c true (!b)))) (mux e (mux d (mux c true (mux b true (!a))) (mux c true (mux b
  (!a) true))) (mux d (mux c (mux b true (!a)) (mux b true a)) (mux c true (mux b a (!a)))))

/- 0x57350c00effebfff -/
@[noinline] def tile50 (a b c d e f : Bool) : Bool :=
  mux f (mux e (mux d true (mux c true (mux b true a))) (mux d (mux c (mux b a true) true) (mux c true (mux
  b a true)))) (mux e (mux d false (mux c b false)) (mux d (mux c (!a) (!b)) (mux c (mux b true (!a))
  (!a))))

/- 0x0004000000050000 -/
@[noinline] def tile51 (a b c d e f : Bool) : Bool :=
  mux f (mux e false (mux d (mux c (!a) false) false)) (mux e false (mux d (mux c (mux b false (!a)) false)
  false))

@[inline] def mapped (a b c d e f g h i j : Bool) : Code :=
  let v10 := tile10 a b c d i j
  let v11 := tile11 a b c d i j
  let v12 := tile12 a b c d i j
  let v13 := tile13 a b c d i j
  let v14 := tile14 g f v10 v11 v12 v13
  let v15 := tile15 a b c d h e
  let v16 := tile16 a b c d i j
  let v17 := tile17 g h v15 f v16 e
  let v18 := tile18 a b c i j f
  let v19 := tile19 a c d i j f
  let v20 := tile20 b c d i j g
  let v21 := tile21 g d b v18 v19 v20
  let v22 := tile22 g v15 v17 f h v21
  let v23 := tile23 a b c d i j
  let v24 := tile24 h e d a c v23
  let v25 := tile25 j g a b c d
  let v26 := tile26 f g v22 v24 v10 v25
  let v27 := tile27 v14 e h i v15 v26
  let v28 := tile28 a b c d i j
  let v29 := tile29 a b c d i j
  let v30 := tile30 a b c d i j
  let v31 := tile31 g f v28 v13 v29 v30
  let v32 := tile32 b c i j f g
  let v33 := tile33 g f d a v32 v28
  let v34 := tile34 a b c d i j
  let v35 := tile35 a b c d i j
  let v36 := tile36 g h f v34 v35 v10
  let v37 := tile37 a b c d h e
  let v38 := tile38 f v24 v36 v13 v37 v10
  let v39 := tile39 j g a b c d
  let v40 := tile40 v15 v17 v33 v38 b v39
  let v41 := tile41 e h v31 j v22 v40
  let v42 := tile42 j g a b c d
  let v43 := tile43 i f v42 v39 v25 a
  let v44 := tile44 a b v17 v22 v37 v43
  let v45 := tile45 d v33 g v15 v17 v20
  let v46 := tile46 g f a b c v37
  let v47 := tile47 d g c f v24 v46
  let v48 := tile48 g f v24 v36 v13 v37
  let v49 := tile49 v23 v24 v37 g v38 v48
  let v50 := tile50 g v24 v10 v23 v37 v49
  let v51 := tile51 g c f v24 v37 b
  ⟨v27, v41, v44, v45, v46, v47, v22, v48, v49, v50, v51⟩

/- Exhaustive Boolean reduction. Each bound variable covers both phases. -/
def batch (a b c : Bool) : Bool :=
  both fun d => both fun e => both fun f => both fun g => both fun h => both fun i => both fun j =>
  same (mapped a b c d e f g h i j) (original a b c d e f g h i j)

theorem block0 : batch false false false = true := rfl
theorem block1 : batch true false false = true := rfl
theorem block2 : batch false true false = true := rfl
theorem block3 : batch true true false = true := rfl
theorem block4 : batch false false true = true := rfl
theorem block5 : batch true false true = true := rfl
theorem block6 : batch false true true = true := rfl
theorem block7 : batch true true true = true := rfl

theorem covered (a b c : Bool) : batch a b c = true := by
  cases c <;> cases b <;> cases a
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7

theorem equivalent (a b c d e f g h i j : Bool) : mapped a b c d e f g h i j = original a b c d e f g h i j :=
  sameTrue (point (point (point (point (point (point (point (covered a b c) d) e) f) g) h) i) j)

/- Packed word. Token bits occupy positions 0..5 and length bits 6..10. -/
def sense (x : UInt64) : Bool := if x < 1 then false else true

def emit (x : Bool) (w : UInt64) : UInt64 := bif x then w else 0

@[inline] def pack (r : Code) : UInt64 :=
  ((((emit r.p0 1 + emit r.p1 2) + (emit r.p2 4 + emit r.p3 8)) + ((emit r.p4 16 +
    emit r.p5 32) + (emit r.p6 64 + emit r.p7 128))) + ((emit r.p8 256 + emit r.p9 512)
    + emit r.p10 1024))

def encode (a b c d e f g h i j : UInt64) : UInt64 :=
  pack (mapped (sense a) (sense b) (sense c) (sense d) (sense e)
    (sense f) (sense g) (sense h) (sense i) (sense j))

theorem encode_correct (a b c d e f g h i j : UInt64) :
    encode a b c d e f g h i j =
    pack (original (sense a) (sense b) (sense c) (sense d) (sense e)
      (sense f) (sense g) (sense h) (sense i) (sense j)) :=
  congrArg pack (equivalent (sense a) (sense b) (sense c) (sense d) (sense e)
      (sense f) (sense g) (sense h) (sense i) (sense j))

theorem readPin (x : Bool) : sense (emit x 1) = x := by cases x <;> rfl

theorem encode_bits (a b c d e f g h i j : Bool) :
    encode (emit a 1) (emit b 1) (emit c 1) (emit d 1) (emit e 1)
      (emit f 1) (emit g 1) (emit h 1) (emit i 1) (emit j 1) =
    pack (original a b c d e f g h i j) := by
  rw [encode_correct,
    readPin a, readPin b, readPin c, readPin d, readPin e, readPin f, readPin g,
    readPin h, readPin i, readPin j]

end Cavlc
