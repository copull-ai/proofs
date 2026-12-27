set_option genInjectivity false
/- SPDX-License-Identifier: MIT
   Natsuki Yamaguchi, Copull
   https://copull.ai
   https://github.com/copull-ai/proofs

   Exact size and depth of the eight-input, 256-output one-hot decoder.
   A single-output lookup table may depend on at most six signals.
   Constants, wires and either phase are free. Earlier outputs may be reused.

   The shared-input partition is inspired by Kevin Alexander's submission
   to lsils/benchmarks, PR 42. The upper bound here uses two instances
   of a single predicate with one polarity change. The lower bound is
   proved by three-dimensional faces of the Boolean cube, without an
   external decision procedure. The matching BLIF has SHA-256
   d3be070085d6e14f3858f999710397b3ee9bc4b1cec826592adfe906f8b304ea.
   The accompanying executable checks the finite file correspondence.
-/
namespace Corner

inductive Pin where
  | a | b | c | d | e | f | g | h
  deriving DecidableEq

abbrev Point := Pin → Bool
abbrev Signal := Point → Bool

def flip (x : Point) (i : Pin) : Point :=
  fun j => if j = i then !(x j) else x j

def Same (x y : Point) : Prop := ∀ i, x i = y i

def Diff (x y : Point) : Prop := ∃ i, x i ≠ y i

def Spot (f : Signal) (x : Point) : Prop :=
  ∀ y, f y = f x ↔ Same y x

def Holds {α : Type} (xs : List α) (p : α → Prop) : Prop := ∀ i, i ∈ xs → p i

def Separated {α : Type} : List α → Prop
  | [] => True
  | i :: is => (i ∈ is → False) ∧ Separated is

structure Triple where
  a : Pin
  b : Pin
  c : Pin
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

def Has (t : Triple) (i : Pin) : Prop := i = t.a ∨ i = t.b ∨ i = t.c

def Apart (t s : Triple) : Prop := ∀ i, Has t i → Has s i → False

def Off (t : Triple) (x y : Point) : Prop := ∀ i, (Has t i → False) → x i = y i

def Isolates (f : Signal) (x : Point) (t : Triple) : Prop :=
  ∀ z, Off t z x → Diff z x → f z ≠ f x

def Supported (f : Signal) (pins : List Pin) : Prop :=
  ∀ x y, Holds pins (fun i => x i = y i) → f x = f y

def Inside (t : Triple) (pins : List Pin) : Prop := ∀ i, Has t i → i ∈ pins

def invert (x : Point) (t : Triple) : Point :=
  flip (flip (flip x t.a) t.b) t.c

theorem removeOne {α : Type} {a : α} {xs : List α} (atX : a ∈ xs) :
    ∃ ys : List α, xs.length = ys.length.succ ∧
      (∀ z, z ∈ xs → z = a ∨ z ∈ ys) ∧ (∀ z, z ∈ ys → z ∈ xs) := by
  induction atX with
  | head tail =>
    refine ⟨tail, rfl, ?_, fun _ h => .tail _ h⟩
    intro z h
    cases h with
    | head => exact .inl rfl
    | tail _ h => exact .inr h
  | tail b _ ih =>
    obtain ⟨ys, eq, up, back⟩ := ih
    refine ⟨b :: ys, congrArg Nat.succ eq, ?_, ?_⟩
    · intro z h
      cases h with
      | head => exact .inr (.head _)
      | tail _ h =>
        cases up z h with
        | inl e => exact .inl e
        | inr hz => exact .inr (.tail _ hz)
    · intro z h
      cases h with
      | head => exact .head _
      | tail _ h => exact .tail _ (back _ h)

theorem enough {α : Type} (xs : List α) (apart : Separated xs) {ys : List α}
    (subset : Holds xs (fun x => x ∈ ys)) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨zs, e, forward, _⟩ := removeOne (subset a (.head _))
    rw [e]
    apply Nat.succ_le_succ
    apply ih apart.2
    intro z h
    cases forward z (subset z (.tail a h)) with
    | inl eq => exact False.elim (apart.1 (eq ▸ h))
    | inr hz => exact hz

theorem miss {α : Type} {a b : α} {xs : List α}
    (ne : a ≠ b) (other : a ∈ xs → False) : a ∈ b :: xs → False := by
  intro h
  cases h with
  | head => exact ne rfl
  | tail _ h => exact other h

def front (t : Triple) (xs : List Pin) := t.a :: t.b :: t.c :: xs

theorem spread (t : Triple) {xs : List Pin} (sep : Separated xs)
    (fresh : ∀ i, Has t i → i ∈ xs → False) : Separated (front t xs) :=
  ⟨miss t.ab (miss t.ac (fresh _ (.inl rfl))),
   miss t.bc (fresh _ (.inr (.inl rfl))), fresh _ (.inr (.inr rfl)), sep⟩

theorem frontCases {t : Triple} {xs : List Pin} {i : Pin} (h : i ∈ front t xs) :
    Has t i ∨ i ∈ xs := by
  cases h with
  | head => exact .inl (.inl rfl)
  | tail _ h =>
    cases h with
    | head => exact .inl (.inr (.inl rfl))
    | tail _ h =>
      cases h with
      | head => exact .inl (.inr (.inr rfl))
      | tail _ h => exact .inr h

theorem cover {pins : List Pin} {t u : Triple} (size : pins.length ≤ 6)
    (it : Inside t pins) (iu : Inside u pins) (dis : Apart t u)
    (i : Pin) (mem : i ∈ pins) (nt : Has t i → False) (nu : Has u i → False) :
    False := by
  have empty : Separated ([] : List Pin) := trivial
  have du := spread u empty (by intro j _ h; cases h)
  have both := spread t du (by
    intro j h m
    cases frontCases m with
    | inl k => exact dis j h k
    | inr f => cases f)
  have sep : Separated (i :: front t (front u [])) := by
    refine ⟨?_, both⟩
    intro h
    cases frontCases h with
    | inl k => exact nt k
    | inr m =>
      cases frontCases m with
      | inl k => exact nu k
      | inr f => cases f
  have absurd : 7 ≤ 6 := Nat.le_trans (enough _ sep (by
    intro j h
    cases h with
    | head => exact mem
    | tail _ h =>
      cases frontCases h with
      | inl k => exact it j k
      | inr m =>
        cases frontCases m with
        | inl k => exact iu j k
        | inr f => cases f)) size
  exact Nat.not_succ_le_self 6 absurd

theorem atPin (x : Point) (i : Pin) : flip x i i ≠ x i := by
  unfold flip
  rw [ite_eq_left rfl]
  cases x i <;> intro h <;> cases h

theorem elsewhere (x : Point) {i j : Pin} (ne : j ≠ i) : flip x i j = x j := by
  unfold flip
  rw [ite_eq_right ne]

theorem fixed {x y : Point} {i j : Pin} (ne : x j ≠ y j) (apart : j ≠ i) :
    flip x i j ≠ y j := by
  rw [elsewhere _ apart]
  exact ne

theorem stay {t : Triple} {x y : Point} {i : Pin} (h : Off t x y) (hi : Has t i) :
    Off t (flip x i) y := by
  intro j hj
  exact ((elsewhere (i := i) (j := j) x (fun (he : j = i) => hj (he.symm ▸ hi)))).trans (h j hj)

theorem across (x : Point) (t : Triple) :
    Off t (invert x t) x ∧ invert x t t.a ≠ x t.a ∧
    invert x t t.b ≠ x t.b ∧ invert x t t.c ≠ x t.c := by
  have ba : t.b ≠ t.a := fun e => t.ab e.symm
  have ca : t.c ≠ t.a := fun e => t.ac e.symm
  have cb : t.c ≠ t.b := fun e => t.bc e.symm
  refine ⟨stay (stay (stay (fun _ _ => rfl) (.inl rfl)) (.inr (.inl rfl)))
    (.inr (.inr rfl)), fixed (fixed (atPin x t.a) t.ab) t.ac, ?_, ?_⟩
  · apply fixed _ t.bc
    exact fun h => atPin (flip x t.a) t.b (h.trans (elsewhere x ba).symm)
  · exact fun h => atPin (flip (flip x t.a) t.b) t.c
      (h.trans ((elsewhere (flip x t.a) cb).trans (elsewhere x ca)).symm)

theorem twoShades {a b c : Bool} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> first | rfl | exact False.elim (ha rfl) | exact False.elim (hb rfl)

theorem hasOr (t : Triple) (i : Pin) : Has t i ∨ (Has t i → False) := by
  unfold Has
  exact Decidable.em _

theorem different {f : Signal} {x : Point} {t : Triple} (iso : Isolates f x t)
    {i : Pin} (hi : Has t i) : f (flip x i) ≠ f x :=
  iso _ (stay (fun _ _ => rfl) hi) ⟨i, atPin x i⟩

theorem memberOr (i : Pin) (pins : List Pin) : i ∈ pins ∨ (i ∈ pins → False) := by
  induction pins with
  | nil => exact .inr (by intro h; cases h)
  | cons p _ ih =>
    cases Decidable.em (i = p) with
    | inl e => exact .inl (e.symm ▸ List.Mem.head _)
    | inr ne =>
      cases ih with
      | inl h => exact .inl (.tail _ h)
      | inr h => exact .inr (miss ne h)

theorem within {f : Signal} {pins : List Pin} {x : Point} {t : Triple}
    (dep : Supported f pins) (iso : Isolates f x t) : Inside t pins := by
  intro i hi
  cases memberOr i pins with
  | inl h => exact h
  | inr no =>
    exact False.elim (different iso hi (dep _ _ fun j hj =>
      elsewhere x (fun e => no (e ▸ hj))))

/- At a vertex at distance at least two from an isolated corner,
   all three edges of this face preserve the color. -/
theorem flat {f : Signal} {x y : Point} {t : Triple} (iso : Isolates f x t)
    (off : Off t y x) (hb : y t.b ≠ x t.b) (hc : y t.c ≠ x t.c)
    (i : Pin) (hi : Has t i) : f (flip y i) = f y := by
  apply twoShades _ (iso y off ⟨t.b, hb⟩)
  apply iso _ (stay off hi)
  cases Decidable.em (t.b = i) with
  | inl he => exact ⟨t.c, fixed hc (fun e => t.bc (he.trans e.symm))⟩
  | inr ne => exact ⟨t.b, fixed hb ne⟩

theorem away {f : Signal} {x y : Point} {t u : Triple} (iso : Isolates f x t)
    (off : Off t y x) (hb : y t.b ≠ x t.b) (hc : y t.c ≠ x t.c)
    (next : Isolates f y u) : Apart t u :=
  fun i left right => different next right (flat iso off hb hc i left)

theorem forced {pins : List Pin} {t u v : Triple} (size : pins.length ≤ 6)
    (it : Inside t pins) (iu : Inside u pins) (iv : Inside v pins)
    (tu : Apart t u) (tv : Apart t v) {i : Pin} (hi : Has u i) : Has v i := by
  cases hasOr v i with
  | inl m => exact m
  | inr n => exact False.elim (cover size it iv tv i (iu i hi) (fun h => tu i h hi) n)

/- The two adjacent vertices at distances three and two have the same
   remaining free triple. Inverting it at both vertices leaves their
   connecting edge flat, together with the other three edges at its end. -/
theorem impossible {f : Signal} {pins : List Pin} (size : pins.length ≤ 6)
    (dep : Supported f pins) (every : ∀ x, ∃ t, Isolates f x t) : False := by
  let o : Point := fun _ => false
  obtain ⟨a, ha⟩ := every o
  let u := invert o a
  let v := flip u a.a
  have atr : Has a a.a := .inl rfl
  obtain ⟨ofU, _, bu, cu⟩ := across o a
  have ofV : Off a v o := stay ofU atr
  have bv : v a.b ≠ o a.b := fixed bu (fun h => a.ab h.symm)
  have cv : v a.c ≠ o a.c := fixed cu (fun h => a.ac h.symm)
  obtain ⟨b, hb⟩ := every u
  obtain ⟨c, hc⟩ := every v
  have ab := away ha ofU bu cu hb
  have ac := away ha ofV bv cv hc
  have sbc := @forced pins a b c size (within dep ha) (within dep hb) (within dep hc) ab ac
  let z := invert u b
  obtain ⟨ofZ, _, bz, cz⟩ := across u b
  have ofW : Off c (flip z a.a) v := by
    intro i hi
    have e : z i = u i := ofZ i (fun h => hi (sbc h))
    unfold v flip
    rw [e]
  have dw : Diff (flip z a.a) v := by
    have ne : b.b ≠ a.a := fun e => ab _ (e.symm ▸ atr) (.inr (.inl rfl))
    exact ⟨b.b, fun he => fixed bz ne (he.trans (elsewhere u ne))⟩
  have eq : f (flip z a.a) = f z := by
    have vu : f v = f u := flat ha ofU bu cu a.a atr
    apply twoShades _ (hb z ofZ ⟨b.b, bz⟩)
    rw [← vu]
    exact hc _ ofW dw
  obtain ⟨d, hd⟩ := every z
  have bd := away hb ofZ bz cz hd
  have ad := forced size (within dep hb) (within dep ha) (within dep hd)
    (fun i l r => ab i r l) bd atr
  exact different hd ad eq

theorem nextPin (i : Pin) : ∃ j : Pin, i ≠ j := by
  cases i
  · exact ⟨.b, fun h => nomatch h⟩
  all_goals exact ⟨.a, fun h => nomatch h⟩

theorem oneSpot {g : Signal} {x y : Point} (p : Spot g x) (q : Spot g y) : Same x y := by
  intro i
  cases Decidable.em (x i = y i) with
  | inl h => exact h
  | inr h =>
    obtain ⟨j, ne⟩ := nextPin i
    have ax : g (flip x j) ≠ g x := fun e => atPin x j ((p _).mp e j)
    have ay : g (flip x j) ≠ g y := fun e => h ((elsewhere x ne).symm.trans ((q _).mp e i))
    have xy : g x = g y := twoShades (Ne.symm ax) (Ne.symm ay)
    exact (q _).mp xy i

/- Build two extensions of every partial address. -/
def put (i : Pin) (b : Bool) (x : Point) : Point :=
  fun j => if j = i then b else x j

def grow (i : Pin) : List Point → List Point
  | [] => []
  | x :: xs => put i false x :: put i true x :: grow i xs

def addresses : List Pin → List Point
  | [] => [fun _ => false]
  | i :: ps => grow i (addresses ps)

theorem growCount (i : Pin) (xs : List Point) :
    (grow i xs).length = xs.length + xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (grow i xs).length.succ.succ = xs.length.succ + xs.length.succ
    rw [ih, Nat.succ_add, Nat.add_succ]

def width : List Pin → Nat
  | [] => 1
  | _ :: ps => let k := width ps; k + k

theorem countRows (ps : List Pin) : (addresses ps).length = width ps := by
  induction ps with
  | nil => rfl
  | cons i ps ih =>
    rw [addresses, growCount, ih]
    rfl

theorem extended {x : Point} {xs : List Point} (atX : x ∈ xs) (i : Pin) (b : Bool) :
    put i b x ∈ grow i xs := by
  induction atX with
  | head =>
    cases b
    · exact .head _
    · exact .tail _ (.head _)
  | tail _ _ ih => exact .tail _ (.tail _ ih)

theorem complete (ps : List Pin) (x : Point) :
    ∃ y, y ∈ addresses ps ∧ Holds ps (fun i => x i = y i) := by
  induction ps with
  | nil => exact ⟨fun _ => false, .head _, by intro i m; cases m⟩
  | cons i ps ih =>
    obtain ⟨y, mem, rep⟩ := ih
    refine ⟨put i (x i) y, extended mem _ _, ?_⟩
    intro j h
    unfold put
    split
    · rename_i e; exact congrArg x e
    · rename_i ne
      cases h with
      | head => exact False.elim (ne rfl)
      | tail _ m => exact rep j m

/- The same address set is used to count independent demands in the
   lower bound and to construct all output slots in the upper bound. -/
def Distinguishes (ps : List Pin) (x y : Point) : Prop :=
  ∃ i, i ∈ ps ∧ x i ≠ y i

def Rows (ps : List Pin) : List Point → Prop
  | [] => True
  | x :: xs => Holds xs (Distinguishes ps x) ∧ Rows ps xs

theorem origin {i : Pin} {x : Point} {xs : List Point} (m : x ∈ grow i xs) :
    ∃ y, y ∈ xs ∧ ∃ b, x = put i b y := by
  induction xs with
  | nil => cases m
  | cons y ys ih =>
    cases m with
    | head => exact ⟨y, .head _, false, rfl⟩
    | tail _ m =>
      cases m with
      | head => exact ⟨y, .head _, true, rfl⟩
      | tail _ m =>
        obtain ⟨z, mem, b, e⟩ := ih m
        exact ⟨z, .tail y mem, b, e⟩

theorem growRows {ps : List Pin} {i : Pin} (fresh : i ∈ ps → False)
    (xs : List Point) (good : Rows ps xs) : Rows (i :: ps) (grow i xs) := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    have prev (b : Bool) : Holds (grow i xs) (Distinguishes (i :: ps) (put i b x)) := by
      intro y mem
      obtain ⟨z, old, r, rfl⟩ := origin mem
      obtain ⟨j, inPins, diff⟩ := good.1 z old
      have ne : j ≠ i := fun e => fresh (e ▸ inPins)
      refine ⟨j, .tail _ inPins, ?_⟩
      unfold put
      rw [ite_eq_right ne, ite_eq_right ne]
      exact diff
    refine ⟨?_, prev true, ih good.2⟩
    intro y mem
    cases mem with
    | head =>
      refine ⟨i, .head _, ?_⟩
      unfold put
      rw [ite_eq_left rfl, ite_eq_left rfl]
      intro h
      cases h
    | tail _ m => exact prev false y m

theorem independent (ps : List Pin) (sep : Separated ps) : Rows ps (addresses ps) := by
  induction ps with
  | nil => exact ⟨(by intro i h; cases h), True.intro⟩
  | cons i ps ih => exact growRows sep.1 _ (ih sep.2)

theorem allocation {ps : List Pin} (xs : List Point) (sep : Rows ps xs) (pool : List Signal)
    (served : ∀ x, x ∈ xs → ∃ g, g ∈ pool ∧ Spot g x) :
    xs.length ≤ pool.length ∧ (pool.length ≤ xs.length → ∀ f, f ∈ pool → ∃ x, Spot f x) := by
  induction xs generalizing pool with
  | nil =>
    refine ⟨Nat.zero_le _, ?_⟩
    intro bound f mem
    cases pool with
    | nil => cases mem
    | cons => cases bound
  | cons x xs ih =>
    obtain ⟨g, member, seen⟩ := served x (.head _)
    obtain ⟨rest, len, up, _⟩ := removeOne member
    have smaller : ∀ y, y ∈ xs → ∃ f, f ∈ rest ∧ Spot f y := by
      intro y h
      obtain ⟨f, m, hf⟩ := served y (.tail _ h)
      cases up f m with
      | inr v => exact ⟨f, v, hf⟩
      | inl e =>
        obtain ⟨i, _, ne⟩ := sep.1 y h
        exact False.elim (ne (oneSpot seen (e ▸ hf : Spot g y) i))
    have reduced := ih sep.2 rest smaller
    rw [len]
    refine ⟨Nat.succ_le_succ reduced.1, ?_⟩
    intro bound f m
    cases up f m with
    | inl e => exact ⟨x, e.symm ▸ seen⟩
    | inr h => exact reduced.2 (Nat.le_of_succ_le_succ bound) f h

def inputs : List Pin := [.a, .b, .c, .d, .e, .f, .g, .h]

theorem eight : Separated inputs := by
  unfold inputs
  repeat' first
    | exact True.intro
    | constructor
    | apply miss
    | intro e; cases e

theorem seek (xs pins : List Pin) :
    (∃ i : Pin, i ∈ pins → False) ∨ Holds xs (fun i => i ∈ pins) := by
  induction xs with
  | nil => exact .inr (by intro i h; cases h)
  | cons pa xs ih =>
    cases memberOr pa pins with
    | inr ne => exact .inl ⟨pa, ne⟩
    | inl yes =>
      cases ih with
      | inl ok => exact .inl ok
      | inr h =>
        apply Or.inr
        intro j hj
        cases hj with
        | head => exact yes
        | tail _ rest => exact h j rest

theorem freePin (pins : List Pin) (small : pins.length ≤ 7) :
    ∃ i : Pin, i ∈ pins → False := by
  cases seek inputs pins with
  | inl h => exact h
  | inr h => exact False.elim (Nat.not_succ_le_self 7 (Nat.le_trans (enough _ eight h) small))

theorem freeFace (pins : List Pin) (small : pins.length ≤ 5) :
    ∃ t, ∀ i, Has t i → i ∈ pins → False := by
  have two : (pins.length.succ).succ ≤ 7 := Nat.succ_le_succ (Nat.succ_le_succ small)
  obtain ⟨pa, ha⟩ := freePin pins (Nat.le_succ_of_le (Nat.le_succ_of_le small))
  obtain ⟨pb, hb⟩ := freePin (pa :: pins) (Nat.le_succ_of_le (Nat.succ_le_succ small))
  obtain ⟨pc, hc⟩ := freePin (pb :: pa :: pins) two
  have ab : pa ≠ pb := fun e => hb (e ▸ List.Mem.head _)
  have ac : pa ≠ pc := fun e => hc (List.Mem.tail _ (e ▸ List.Mem.head _))
  have bc : pb ≠ pc := fun e => hc (e ▸ List.Mem.head _)
  refine ⟨⟨pa,pb,pc,ab,ac,bc⟩, ?_⟩
  intro i hi h
  change i = pa ∨ i = pb ∨ i = pc at hi
  cases hi with
  | inl e => exact ha (e ▸ h)
  | inr e =>
    cases e with
    | inl r => exact hb (.tail pa (r ▸ h))
    | inr r => exact hc (.tail pb (.tail pa (r ▸ h)))

/- A free source depends on at most one input. A gate can compute any
   Boolean function of its at most six sources. Dependence is insensitive
   to the phase of a source, so no extra charge is made for negation. -/
def Free (g : Signal) : Prop := ∃ i : Pin, ∀ x y : Point, x i = y i → g x = g y

def Available (pool : List Signal) (g : Signal) : Prop := Free g ∨ g ∈ pool

def Gate (pool : List Signal) (g : Signal) : Prop :=
  ∃ taps : List Signal, taps.length ≤ 6 ∧ Holds taps (Available pool) ∧
    ∀ x y, Holds taps (fun f => f x = f y) → g x = g y

def Routed (h : Signal) : List Signal → Prop
  | [] => True
  | g :: gs => Gate (h :: gs) g ∧ Routed h gs

def AllOutputs (pool : List Signal) : Prop :=
  ∀ x, ∃ f, Available pool f ∧ Spot f x

def Implements (size : Nat) : Prop :=
  AllOutputs [] ∨ ∃ h gs, Gate [] h ∧ Routed h gs ∧ AllOutputs (h :: gs) ∧
    gs.length.succ ≤ size

theorem smallSupport (taps : List Signal) (available : Holds taps (Available [])) :
    ∃ pins : List Pin, pins.length = taps.length ∧
      ∀ x y : Point, Holds pins (fun i => x i = y i) → Holds taps (fun f => f x = f y) := by
  induction taps with
  | nil => exact ⟨[], rfl, by intro x y _ g h; cases h⟩
  | cons g gs ih =>
    obtain ⟨pins, e, use⟩ := ih (fun f m => available f (.tail _ m))
    cases available g (.head _) with
    | inr bad => cases bad
    | inl hg =>
      obtain ⟨i, dep⟩ := hg
      refine ⟨i :: pins, congrArg Nat.succ e, ?_⟩
      intro x y agree f mem
      cases mem with
      | head => exact dep x y (agree i (.head _))
      | tail _ q => exact use x y (fun j m => agree j (.tail _ m)) f q

theorem firstSupport {h : Signal} (gate : Gate [] h) :
    ∃ pins : List Pin, pins.length ≤ 6 ∧ Supported h pins := by
  obtain ⟨taps, size, available, eval⟩ := gate
  obtain ⟨pins, e, use⟩ := smallSupport taps available
  exact ⟨pins, e.symm ▸ size, fun x y agree => eval x y (use x y agree)⟩

theorem notSpot {g : Signal} {pins : List Pin} (small : pins.length ≤ 7)
    (dep : Supported g pins) (x : Point) (spot : Spot g x) : False := by
  obtain ⟨i, hi⟩ := freePin pins small
  have eq : g (flip x i) = g x := dep _ _ fun j hj => elsewhere x (fun e => hi (e ▸ hj))
  exact atPin x i ((spot _).mp eq i)

theorem noFree {g : Signal} {x : Point} (free : Free g) (spot : Spot g x) : False := by
  obtain ⟨i, use⟩ := free
  exact notSpot (pins := [i]) (Nat.succ_le_succ (Nat.zero_le 6)) (fun u v h => use u v (h i (.head _))) x spot

/- A pointwise test for a single wire. A different minterm can be
   held inactive by fixing just one bit on which its address differs. -/
def Local (x : Point) (f : Signal) : Prop :=
  ∃ i : Pin, ∀ y : Point, y i = x i → f y = f x

theorem searchPin (xs : List Pin) (x y : Point) :
    Diff x y ∨ Holds xs (fun i => x i = y i) := by
  induction xs with
  | nil => exact .inr (by intro i h; cases h)
  | cons j _ ih =>
    cases Decidable.em (x j = y j) with
    | inr ne => exact .inl ⟨j, ne⟩
    | inl e =>
      cases ih with
      | inl good => exact .inl good
      | inr rest =>
        apply Or.inr
        intro i mem
        cases mem with
        | head => exact e
        | tail _ h => exact rest i h

theorem allPins (i : Pin) : i ∈ inputs := by
  unfold inputs
  cases i <;> repeat' first | exact .head _ | apply List.Mem.tail

theorem reuse {f : Signal} {t : Point} (tag : Spot f t) (x : Point) : Local x f ∨ Spot f x := by
  cases searchPin inputs x t with
  | inl ne =>
    obtain ⟨i, diff⟩ := ne
    refine .inl ⟨i, ?_⟩
    intro y same
    have no : f x ≠ f t := fun e => diff ((tag x).mp e i)
    exact twoShades (fun e => diff (same.symm.trans ((tag y).mp e i))) no
  | inr same =>
    have xt : Same x t := fun i => same i (allPins i)
    have e := (tag x).mpr xt
    exact .inr (fun y =>
      ⟨fun h i => ((tag y).mp (h.trans e) i).trans (xt i).symm,
       fun h => ((tag y).mpr (fun i => (h i).trans (xt i))).trans e.symm⟩)

def Frozen (x : Point) (ps : List Pin) (y : Point) : Prop := Holds ps (fun i => y i = x i)

def Quiet (x : Point) (taps : List Signal) (y : Point) : Prop := Holds taps (fun f => f y = f x)

theorem restrictPins (x : Point) (h : Signal) (taps : List Signal)
    (test : Holds taps (fun g => g = h ∨ Local x g)) :
    ∃ ps : List Pin,
      (ps.length = taps.length ∧ ∀ y, Frozen x ps y → Quiet x taps y) ∨
      (ps.length < taps.length ∧ ∀ y, Frozen x ps y → h y = h x → Quiet x taps y) := by
  induction taps with
  | nil => exact ⟨[], .inl ⟨rfl, by intro y _ f mem; cases mem⟩⟩
  | cons g tail ih =>
    obtain ⟨ps, res⟩ := ih (fun f m => test f (.tail _ m))
    cases test g (.head _) with
    | inl e =>
      refine ⟨ps, .inr ⟨?_, ?_⟩⟩
      · cases res with
        | inl direct => exact Nat.succ_le_succ (Nat.le_of_eq direct.1)
        | inr shared => exact Nat.le_succ_of_le shared.1
      · intro y fix eq f mem
        cases mem with
        | head => exact e.symm ▸ eq
        | tail _ m =>
          cases res with
          | inl direct => exact direct.2 y fix f m
          | inr shared => exact shared.2 y fix eq f m
    | inr localPin =>
      obtain ⟨i, dep⟩ := localPin
      refine ⟨i :: ps, ?_⟩
      cases res with
      | inl direct =>
        refine .inl ⟨congrArg Nat.succ direct.1, ?_⟩
        intro y fix f mem
        cases mem with
        | head => exact dep y (fix _ (.head _))
        | tail _ m => exact direct.2 y (fun j hj => fix j (.tail _ hj)) f m
      | inr shared =>
        refine .inr ⟨Nat.succ_le_succ shared.1, ?_⟩
        intro y fix eq f mem
        cases mem with
        | head => exact dep y (fix _ (.head _))
        | tail _ m => exact shared.2 y (fun j hj => fix j (.tail _ hj)) eq f m

theorem isolate {h g : Signal} {gs : List Signal} {x : Point}
    (gate : Gate (h :: gs) g) (spot : Spot g x) (prev : Holds gs (Local x)) :
    ∃ t, Isolates h x t := by
  obtain ⟨taps, size, available, eval⟩ := gate
  have roles : Holds taps (fun f => f = h ∨ Local x f) := by
    intro f m
    cases available f m with
    | inl source =>
      obtain ⟨i, fixedBit⟩ := source
      exact .inr ⟨i, fun y => fixedBit y x⟩
    | inr seen =>
      cases seen with
      | head => exact .inl rfl
      | tail _ k => exact .inr (prev f k)
  obtain ⟨ps, use⟩ := restrictPins x h taps roles
  cases use with
  | inl direct =>
    have few := Nat.le_trans (Nat.le_of_eq direct.1) size
    obtain ⟨i, hi⟩ := freePin ps (Nat.le_succ_of_le few)
    have frozen : Frozen x ps (flip x i) :=
      fun j hj => elsewhere x (fun e => hi (e ▸ hj))
    exact False.elim (atPin x i ((spot _).mp (eval _ _ (direct.2 _ frozen)) i))
  | inr shared =>
    have small : ps.length ≤ 5 := Nat.le_of_succ_le_succ (Nat.le_trans shared.1 size)
    obtain ⟨t, avoid⟩ := freeFace ps small
    refine ⟨t, ?_⟩
    intro y off diff eq
    obtain ⟨j, hj⟩ := diff
    have frozen : Frozen x ps y := fun i hi => off i (fun m => avoid i m hi)
    exact hj ((spot y).mp (eval y x (shared.2 y frozen eq)) j)

theorem walk {h : Signal} (gs : List Signal) (route : Routed h gs)
    (tags : ∀ g, g ∈ gs → ∃ t, Spot g t) (x : Point) :
    Holds gs (Local x) ∨ ∃ t, Isolates h x t := by
  induction gs with
  | nil => exact .inl (by intro g mem; cases mem)
  | cons g gs ih =>
    cases ih route.2 (fun z hz => tags z (.tail _ hz)) with
    | inr iso => exact .inr iso
    | inl prev =>
      obtain ⟨t, ht⟩ := tags g (.head _)
      cases reuse ht x with
      | inr spot => exact .inr (isolate route.1 spot prev)
      | inl localPin =>
        apply Or.inl
        intro f mem
        cases mem with
        | head => exact localPin
        | tail _ m => exact prev f m

theorem mustSeparate {h : Signal} (gs : List Signal) (route : Routed h gs)
    (tags : ∀ g, g ∈ gs → ∃ t, Spot g t)
    (required : ∀ x, ∃ f, f ∈ gs ∧ Spot f x) (x : Point) : ∃ t, Isolates h x t := by
  cases walk gs route tags x with
  | inr iso => exact iso
  | inl all =>
    obtain ⟨g, mem, spot⟩ := required x
    obtain ⟨i, one⟩ := all g mem
    obtain ⟨j, ne⟩ := nextPin i
    have eq := one (flip x j) (elsewhere x ne)
    exact False.elim (atPin x j ((spot _).mp eq j))

theorem lower {size : Nat} (real : Implements size) : 258 ≤ size := by
  cases real with
  | inl wires =>
    obtain ⟨g, av, spot⟩ := wires (fun _ => false)
    cases av with
    | inl free => exact False.elim (noFree free spot)
    | inr bad => cases bad
  | inr built =>
    obtain ⟨h, gs, first, route, outputs, budget⟩ := built
    obtain ⟨pins, few, dep⟩ := firstSupport first
    have required : ∀ x, ∃ f, f ∈ gs ∧ Spot f x := by
      intro x
      obtain ⟨f, av, spot⟩ := outputs x
      cases av with
      | inl free => exact False.elim (noFree free spot)
      | inr seen =>
        cases seen with
        | head => exact False.elim (notSpot (Nat.le_succ_of_le few) dep x spot)
        | tail _ m => exact ⟨f, m, spot⟩
    have full := allocation _ (independent inputs eight) gs (fun x _ => required x)
    rw [countRows] at full
    cases Nat.lt_or_ge 256 gs.length with
    | inl large => exact Nat.le_trans (Nat.succ_le_succ large) budget
    | inr small =>
      have every := mustSeparate gs route (full.2 small) required
      exact False.elim (impossible few dep every)

/- Two shared predicates. A six-bit row comes with the promise c = e
   at the address being decoded. The promise places no restriction
   on the signals presented to the circuit. -/
def sameBit (x y : Bool) : Bool := bif x then y else !y

def differentBit (x y : Bool) : Bool := bif x then !y else y

def pick (s x y : Bool) : Bool := bif s then x else y

def middle (a b d f : Bool) : Bool :=
  differentBit (differentBit d f) (differentBit a f && differentBit b d)

def shared (a b c d e f : Bool) : Bool :=
  pick (sameBit c e) (middle a b d f) e

def signature (a b c d e f u v w z : Bool) : Bool :=
  let mark := shared a b c d e f
  let first := sameBit b d
  let second := sameBit a f
  let third := sameBit mark e
  sameBit (pick first a f) u && sameBit (pick second b d) v &&
    sameBit (pick third c e) w && sameBit mark z

def probe (a b c d e f i j k l m n : Bool) : Bool :=
  signature a b c d e f
    (pick (sameBit b d) i n) (pick (sameBit a f) j l)
    (pick (sameBit (shared a b c d e f) e) k m) (shared i j k l m n)

def equalSix (a b c d e f i j k l m n : Bool) : Bool :=
  sameBit a i && sameBit b j && sameBit c k && sameBit d l && sameBit e m && sameBit f n

def both (f : Bool → Bool) : Bool := f false && f true

theorem atBit {f : Bool → Bool} (h : both f = true) (b : Bool) : f b = true := by
  unfold both at h
  cases e : f false
  · rw [e] at h
    cases h
  · rw [e] at h
    cases b
    · exact e
    · exact h

theorem cert {x y : Bool} (h : sameBit x y = true) : x = y := by
  cases x <;> cases y <;> first | rfl | cases h

def group (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  both fun i => both fun j => both fun k => both fun l => both fun m => both fun n =>
    f i j k l m n

theorem atGroup {f : Bool → Bool → Bool → Bool → Bool → Bool → Bool}
    (h : group f = true) (i j k l m n : Bool) : f i j k l m n = true :=
  atBit (atBit (atBit (atBit (atBit (atBit h i) j) k) l) m) n

def tileCheck (a b c d f i j k l m n : Bool) : Bool :=
  sameBit (probe a b c d c f i j k l m n) (equalSix a b c d c f i j k l m n)

theorem exactProbe (a b c d e f i j k l m n : Bool) (promise : c = e) :
    probe a b c d e f i j k l m n = equalSix a b c d e f i j k l m n := by
  have check : (both fun r => both fun s => both fun t => both fun u => both fun v =>
      group (tileCheck r s t u v)) = true := rfl
  cases promise
  exact cert (atGroup (atBit (atBit (atBit (atBit (atBit check a) b) c) d) f) i j k l m n)

/- The selector fixes the wiring for the requested output. It does
   not appear in the two-level network. -/
def branch (a b c d e f g h i j k l m n o p : Bool) : Bool :=
  sameBit g o && sameBit h p && probe a b c d e f i j k l m n

def output (a b c d e f g h i j k l m n o p : Bool) : Bool :=
  pick (sameBit c e) (branch a b c d e f g h i j k l m n o p)
    (branch g h (!c) d e f a b o p (!k) l m n i j)

def pin (i : Pin) : Signal := fun x => x i
def inverted (i : Pin) : Signal := fun x => !(x i)

def leaf (x y : Point) : Bool :=
  output (x .a) (x .b) (x .c) (x .d) (x .e) (x .f) (x .g) (x .h)
    (y .a) (y .b) (y .c) (y .d) (y .e) (y .f) (y .g) (y .h)

theorem sameSelf (x : Bool) : sameBit x x = true := by cases x <;> rfl

theorem parts {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by
  cases x
  · cases h
  · exact ⟨rfl,h⟩

theorem openSix {a b c d e f i j k l m n : Bool}
    (h : equalSix a b c d e f i j k l m n = true) :
    i = a ∧ j = b ∧ k = c ∧ l = d ∧ m = e ∧ n = f := by
  obtain ⟨t, ef⟩ := parts h
  obtain ⟨t, ee⟩ := parts t
  obtain ⟨t, ed⟩ := parts t
  obtain ⟨t, ec⟩ := parts t
  obtain ⟨ea, eb⟩ := parts t
  exact ⟨(cert ea).symm, (cert eb).symm, (cert ec).symm,
    (cert ed).symm, (cert ee).symm, (cert ef).symm⟩

theorem inverse {a b : Bool} (h : (!a) = !b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem opposite {a b : Bool} (h : sameBit a b = false) : (!a) = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem exactLeaf (x y : Point) : leaf x y = true ↔ Same y x := by
  unfold leaf output
  cases test : sameBit (x .c) (x .e) with
  | false =>
    rw [show ∀ u v, pick false u v = v from fun _ _ => rfl]
    unfold branch
    rw [exactProbe _ _ _ _ _ _ _ _ _ _ _ _ (opposite test)]
    constructor
    · intro h
      obtain ⟨two, six⟩ := parts h
      obtain ⟨ha,hb⟩ := parts two
      obtain ⟨hg,hh,hc,hd,he,hf⟩ := openSix six
      intro i
      cases i
      · exact (cert ha).symm
      · exact (cert hb).symm
      · exact inverse hc
      · exact hd
      · exact he
      · exact hf
      · exact hg
      · exact hh
    · intro h
      unfold equalSix
      rw [h .a, h .b, h .c, h .d, h .e, h .f, h .g, h .h]
      repeat rw [sameSelf]
      rfl
  | true =>
    rw [show ∀ u v, pick true u v = u from fun _ _ => rfl]
    unfold branch
    rw [exactProbe _ _ _ _ _ _ _ _ _ _ _ _ (cert test)]
    constructor
    · intro h
      obtain ⟨two, six⟩ := parts h
      obtain ⟨hg,hh⟩ := parts two
      obtain ⟨ha,hb,hc,hd,he,hf⟩ := openSix six
      intro i
      cases i
      · exact ha
      · exact hb
      · exact hc
      · exact hd
      · exact he
      · exact hf
      · exact (cert hg).symm
      · exact (cert hh).symm
    · intro h
      unfold equalSix
      rw [h .a, h .b, h .c, h .d, h .e, h .f, h .g, h .h]
      repeat rw [sameSelf]
      rfl

theorem fromSix {pool : List Signal} {out a b c d e f : Signal}
    (ha : Available pool a) (hb : Available pool b) (hc : Available pool c)
    (hd : Available pool d) (he : Available pool e) (hf : Available pool f)
    (use : ∀ x y, a x = a y → b x = b y → c x = c y → d x = d y →
      e x = e y → f x = f y → out x = out y) : Gate pool out := by
  refine ⟨[a,b,c,d,e,f], Nat.le_refl _, ?_, ?_⟩
  · intro g mem
    cases mem with
    | head => exact ha
    | tail _ mem =>
      cases mem with
      | head => exact hb
      | tail _ mem =>
        cases mem with
        | head => exact hc
        | tail _ mem =>
          cases mem with
          | head => exact hd
          | tail _ mem =>
            cases mem with
            | head => exact he
            | tail _ mem =>
              cases mem with
              | head => exact hf
              | tail _ mem => cases mem
  · intro x y eq
    exact use x y (eq a (.head _)) (eq b (.tail _ (.head _)))
      (eq c (.tail _ (.tail _ (.head _)))) (eq d (.tail _ (.tail _ (.tail _ (.head _)))))
      (eq e (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
      (eq f (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))

theorem directPin (i : Pin) : Free (pin i) :=
  ⟨i, fun _ _ h => h⟩

theorem reversePin (i : Pin) : Free (inverted i) :=
  ⟨i, fun _ _ h => congrArg Bool.not h⟩

def macroGate (a b c d e f : Signal) : Signal :=
  fun y => shared (a y) (b y) (c y) (d y) (e y) (f y)

theorem sharedGate {pool : List Signal} {a b c d e f : Signal}
    (ha : Free a) (hb : Free b) (hc : Free c) (hd : Free d) (he : Free e) (hf : Free f) :
    Gate pool (macroGate a b c d e f) := by
  apply fromSix (.inl ha) (.inl hb) (.inl hc) (.inl hd) (.inl he) (.inl hf)
  intro x y u v w i j k
  unfold macroGate
  rw [u,v,w,i,j,k]

def tapped (s : Bool) (a b : Signal) : Signal := fun x => pick s (a x) (b x)

theorem freeTap (s : Bool) {a b : Signal} (left : Free a) (right : Free b) :
    Free (tapped s a b) := by
  cases s
  · exact right
  · exact left

theorem branchGate {pool : List Signal} {a b c d e f g h out : Signal}
    (ha : Free a) (hb : Free b) (hc : Free c) (hd : Free d)
    (he : Free e) (hf : Free f) (hg : Free g) (hh : Free h)
    (used : macroGate a b c d e f ∈ pool) (r s t u v w k l : Bool)
    (bind : ∀ y, out y = branch r s t u v w k l (a y) (b y) (c y) (d y) (e y)
      (f y) (g y) (h y)) : Gate pool out := by
  apply fromSix (.inl hg) (.inl hh) (.inl (freeTap (sameBit s u) ha hf))
    (.inl (freeTap (sameBit r w) hb hd))
    (.inl (freeTap (sameBit (shared r s t u v w) v) hc he)) (.inr used)
  intro x y p q ij kl mn aux
  rw [bind, bind]
  unfold branch probe
  unfold tapped at ij kl mn
  unfold macroGate at aux
  rw [p,q,ij,kl,mn,aux]

def left : Signal := macroGate (pin .a) (pin .b) (pin .c) (pin .d) (pin .e) (pin .f)
def right : Signal := macroGate (pin .g) (pin .h) (inverted .c) (pin .d) (pin .e) (pin .f)

theorem wired {pool : List Signal} (hl : left ∈ pool) (hr : right ∈ pool)
    (x : Point) : Gate pool (leaf x) := by
  cases test : sameBit (x .c) (x .e) with
  | false =>
    apply branchGate (directPin .g) (directPin .h) (reversePin .c) (directPin .d)
      (directPin .e) (directPin .f) (directPin .a) (directPin .b) hr
      (x .g) (x .h) (!(x .c)) (x .d) (x .e) (x .f) (x .a) (x .b)
    intro y
    unfold leaf output
    rw [test]
    rfl
  | true =>
    apply branchGate (directPin .a) (directPin .b) (directPin .c) (directPin .d)
      (directPin .e) (directPin .f) (directPin .g) (directPin .h) hl
      (x .a) (x .b) (x .c) (x .d) (x .e) (x .f) (x .g) (x .h)
    intro y
    unfold leaf output
    rw [test]
    rfl

def fan : List Point → List Signal
  | [] => [right]
  | x :: xs => leaf x :: fan xs

theorem rightGate (pool : List Signal) : Gate pool right :=
  sharedGate (directPin .g) (directPin .h) (reversePin .c)
    (directPin .d) (directPin .e) (directPin .f)

theorem build (xs : List Point) :
    (fan xs).length = xs.length.succ ∧ right ∈ fan xs ∧ Routed left (fan xs) := by
  induction xs with
  | nil =>
    exact ⟨rfl, .head _, rightGate _, True.intro⟩
  | cons x xs ih =>
    exact ⟨congrArg Nat.succ ih.1, .tail _ ih.2.1, wired (.head _) (.tail _ ih.2.1) x, ih.2.2⟩

theorem slot {x : Point} {xs : List Point} (mem : x ∈ xs) : leaf x ∈ fan xs := by
  induction mem with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem allLeaves : AllOutputs (left :: fan (addresses inputs)) := by
  intro x
  obtain ⟨y, mem, rep⟩ := complete inputs x
  have eq : Same x y := fun i => rep i (allPins i)
  have onX := (exactLeaf y x).mpr eq
  refine ⟨leaf y, .inr (.tail _ (slot mem)), ?_⟩
  intro z
  rw [onX]
  exact ⟨fun h i => ((exactLeaf y z).mp h i).trans (eq i).symm,
    fun h => (exactLeaf y z).mpr (fun i => (h i).trans (eq i))⟩

/- A two-level implementation has two independent first-level wires.
   Every other wire can be read from just those two and the inputs. -/
def Staged (size : Nat) : Prop :=
  ∃ h k gs, Gate [] h ∧ Gate [] k ∧ k ∈ gs ∧ Holds gs (Gate [h,k]) ∧
    Routed h gs ∧ AllOutputs (h :: gs) ∧ gs.length.succ ≤ size

theorem shallow (xs : List Point) : Holds (fan xs) (Gate [left,right]) := by
  induction xs with
  | nil =>
    intro f m
    cases m with
    | head => exact rightGate _
    | tail _ m => cases m
  | cons x xs ih =>
    intro f m
    cases m with
    | head => exact wired (.head _) (.tail _ (.head _)) x
    | tail _ m => exact ih f m

theorem staged {size : Nat} (room : 258 ≤ size) : Staged size := by
  have done := build (addresses inputs)
  refine ⟨left, right, fan (addresses inputs), sharedGate (directPin .a) (directPin .b)
    (directPin .c) (directPin .d) (directPin .e) (directPin .f),
    rightGate _, done.2.1, shallow _, done.2.2, allLeaves, ?_⟩
  rw [done.1, countRows]
  exact room

theorem upper {size : Nat} (room : 258 ≤ size) : Implements size := by
  obtain ⟨h,_,gs,first,_,_,_,route,outputs,budget⟩ := staged room
  exact .inr ⟨h,gs,first,route,outputs,budget⟩

theorem depthOneImpossible (gs : List Signal) (direct : Holds gs (Gate []))
    (all : AllOutputs gs) : False := by
  obtain ⟨g, av, spot⟩ := all (fun _ => false)
  cases av with
  | inl pinOnly => exact noFree pinOnly spot
  | inr member =>
    obtain ⟨pins, few, dep⟩ := firstSupport (direct g member)
    exact notSpot (Nat.le_succ_of_le few) dep _ spot

theorem optimum (size : Nat) : Implements size ↔ 258 ≤ size := ⟨lower, upper⟩

/- Word interface. Every nonzero port word is sensed as true.
   The first eight inputs are an output address, the last eight are data.
   On the benchmark, the address of output j is j with its high bit flipped. -/
def sense (x : UInt64) : Bool := if x < 1 then false else true

def drive (b : Bool) : UInt64 := bif b then 1 else 0

def load (a b c d e f g h : UInt64) : Point
  | .a => sense a
  | .b => sense b
  | .c => sense c
  | .d => sense d
  | .e => sense e
  | .f => sense f
  | .g => sense g
  | .h => sense h

def query (a b c d e f g h i j k l m n o p : UInt64) : UInt64 :=
  drive (output (sense a) (sense b) (sense c) (sense d) (sense e) (sense f) (sense g) (sense h)
    (sense i) (sense j) (sense k) (sense l) (sense m) (sense n) (sense o) (sense p))

theorem normal (b : Bool) : sense (drive b) = b := by cases b <;> rfl

theorem queryBits (x y : Point) :
    query (drive (x .a)) (drive (x .b)) (drive (x .c)) (drive (x .d))
      (drive (x .e)) (drive (x .f)) (drive (x .g)) (drive (x .h))
      (drive (y .a)) (drive (y .b)) (drive (y .c)) (drive (y .d))
      (drive (y .e)) (drive (y .f)) (drive (y .g)) (drive (y .h)) =
      drive (leaf x y) := by
  unfold query
  repeat rw [normal]
  rfl

theorem queryCorrect (a b c d e f g h i j k l m n o p : UInt64) :
    query a b c d e f g h i j k l m n o p = 1 ↔
      Same (load i j k l m n o p) (load a b c d e f g h) := by
  refine Iff.trans ?_ (exactLeaf _ _)
  let t := leaf (load a b c d e f g h) (load i j k l m n o p)
  change drive t = 1 ↔ t = true
  exact ⟨fun h => (normal t).symm.trans (congrArg sense h), fun h => congrArg drive h⟩

/- The two physical helper pins are exposed so that their complete
   tables can be compared with the submitted definitions. -/
def leftPort (a b c d e f : UInt64) : UInt64 :=
  drive (shared (sense a) (sense b) (sense c) (sense d) (sense e) (sense f))

def rightPort (g h c d e f : UInt64) : UInt64 :=
  drive (shared (sense g) (sense h) (!(sense c)) (sense d) (sense e) (sense f))

theorem helperPorts (a b c d e f g h : UInt64) :
    leftPort a b c d e f = drive (left (load a b c d e f g h)) ∧
    rightPort g h c d e f = drive (right (load a b c d e f g h)) :=
  ⟨rfl,rfl⟩

def bank (h : UInt64) : UInt64 := bif sense h then 0 else 1

def selectPin (a b c d e f g h i j k l m n o p : UInt64) : UInt64 :=
  query a b c d e f g (bank h) i j k l m n o p

theorem physical (a b c d e f g h i j k l m n o p : UInt64) :
    selectPin a b c d e f g h i j k l m n o p = 1 ↔
      sense i = sense a ∧ sense j = sense b ∧ sense k = sense c ∧ sense l = sense d ∧
      sense m = sense e ∧ sense n = sense f ∧ sense o = sense g ∧ sense p = !(sense h) := by
  refine Iff.trans (queryCorrect _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  have hi : sense (bank h) = !(sense h) := by
    unfold bank
    cases sense h <;> rfl
  constructor
  · intro eq
    exact ⟨eq .a, eq .b, eq .c, eq .d, eq .e, eq .f, eq .g, (eq .h).trans hi⟩
  · intro eq
    obtain ⟨ea,eb,ec,ed,ee,ef,eg,eh⟩ := eq
    intro bit
    cases bit
    · exact ea
    · exact eb
    · exact ec
    · exact ed
    · exact ee
    · exact ef
    · exact eg
    · exact eh.trans hi.symm

end Corner
