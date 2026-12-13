import Planar.Events

/-!
# Linear regions of the pulse calculation

A node stands for any split distances in a region. The coefficients
of the two Laurent polynomials are integers. Each exponent is affine.
A delay or repeated reflection adds one variable. Its size is unbounded.
-/

namespace Planar.Sieve.Calendar

/-- An event still to be analyzed. -/
structure Node where
  /-- Constraints on all lengths chosen so far. -/
  bounds : Region
  /-- Position in the pulse grammar for this signal. -/
  lane : Band
  /-- Distance from the first split to the first pulse. -/
  a : Form
  /-- Complementary length including the delay. -/
  b : Form
  /-- Distance between reflections in a burst. -/
  beat : Form
  /-- Residual numerator as a Laurent sum. -/
  num : Series
  /-- Residual denominator as a Laurent sum. -/
  den : Series

namespace Node

/-- A realization retaining the original input lengths. -/
structure Fits (t : Node) (z : R) (h : Int) (x : Live) (a b : Int) (v : List Int) : Prop where
  holds : t.bounds.Holds v
  left : t.a.atV v=a
  right : t.b.atV v=b
  rhythm : t.beat.atV v=h
  hit : x t.lane (t.num.value z v) (t.den.value z v)

/-- A feasible continuation at some point of this region. -/
def occurs (t : Node) (z : R) (h : Int) (x : Live) (a b : Int) := ∃ v, t.Fits z h x a b v

/-- Impose one more nonnegative form. -/
def restrict (t : Node) (e : Form) := {t with bounds := e::t.bounds}

/-- Combine terms after proving their exponents equal. -/
def rename (t : Node) (p q : Form) :=
  {t with num := Series.fuse p q t.num, den := Series.fuse p q t.den}

/-- Change the signal and its background, preserving all lengths. -/
def toLane (t : Node) (lane : Band) (num den : Series) :=
  {t with lane,num,den}

/-- Require a gap greater than four beats. -/
def room (k h : Form) := (k.diff (h.scale 4)).move (-1)

/-- A reflection at an unspecified position before the next pulse. -/
def pause (t : Node) (k : Form) (u : Series) (r : Int) : Node :=
  let m := k.fresh ((k.c-r)%82)
  ⟨room m t.beat.push::room (k.push.diff m) t.beat.push::t.bounds.map Form.push,
    .reflection,t.a.push,t.b.push,t.beat.push,u.push.delay m,t.den.push⟩

/-- Single reflection, including the first pulse. -/
def single (t : Node) (k : Form) (d : Int) (u : Series) (j : Band) : Node :=
  let y := t.den.join (u.delay k).neg
  t.toLane j (u.neg.join (y.scale d)) y

/-- Clear the common factor in the geometric sum. -/
def sweep (t : Node) (k : Form) (d : Int) (u : Series) (j : Band) : Node :=
  let f := k.fresh (tint k.c)
  let c := polarity k.c
  let minGap := t.beat.push.scale (if k.c%2=0 then 2 else 1)
  let y := (t.den.join (t.den.delay t.beat)).push.join
    (((u.push.delay f).scale c).join (u.delay (k.plus t.beat)).push.neg)
  let r := ((u.join (u.delay t.beat)).push.scale c).join (y.scale (-(c*d)))
  ⟨room f t.beat.push::((k.push.diff f).diff minGap)::t.bounds.map Form.push,
    j,t.a.push,t.b.push,t.beat.push,r,y⟩

/-- A reserved phase cannot be dismissed by an arithmetic rule. -/
def options (t : Node) (k : Form) (d : Int) (u : Series) : List Node :=
  if reserved (k.c%41) then [t] else
  match burstExit (k.c%41) (polarity k.c*d) with
  | none => []
  | some j =>
    (if k.c%2=0 then [t.single k d u j] else []) ++ [t.sweep k d u j]

/-- All possible successors. A payment must be closed by checking its exact signal. -/
def children (t : Node) (k : Form) (d : Int) : List Node :=
  let u := t.num.align k
  let s := t.restrict (room k t.beat)
  let pass := match plain t.lane (k.c%82) d with
    | some j => [s.toLane j (u.join (t.den.scale (-d))) t.den]
    | none => []
  let wait := match waitFor t.lane with
    | some r => [s.pause k u r]
    | none => []
  pass ++ wait ++ (if t.lane=.reflection then s.options k d u else []) ++
    (if t.lane=.pay then [s] else [])

end Node
end Planar.Sieve.Calendar
