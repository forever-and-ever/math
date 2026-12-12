import Planar.Events

/-!
# Linear regions of the four-exit calculation

A node stands for any split distances in a region. The coefficients
of the two Laurent polynomials are integers. Each exponent is affine.
A test adds one variable. No bound is placed on its size.
-/

namespace Planar.Sieve.Calendar

/-- An event still to be analyzed. -/
structure Node where
  /-- Constraints on all lengths chosen so far. -/
  bounds : Region
  /-- Background and entry condition for this signal. -/
  lane : Band
  /-- Distance from the first split to the mirror. -/
  a : Form
  /-- Complementary length including the delay. -/
  b : Form
  /-- Residual numerator as a Laurent sum. -/
  num : Series
  /-- Residual denominator as a Laurent sum. -/
  den : Series

namespace Node

/-- A realization retaining the original input lengths. -/
structure Fits (t : Node) (z : Int) (x : Live) (a b : Int) (v : List Int) : Prop where
  holds : t.bounds.Holds v
  left : t.a.atV v=a
  right : t.b.atV v=b
  hit : x t.lane (t.num.value z v) (t.den.value z v)

/-- A feasible continuation at some point of this region. -/
def occurs (t : Node) (z : Int) (x : Live) (a b : Int) := ∃ v, t.Fits z x a b v

/-- Impose one more nonnegative form. -/
def restrict (t : Node) (e : Form) := {t with bounds := e::t.bounds}

/-- Combine terms after proving their exponents equal. -/
def rename (t : Node) (p q : Form) :=
  {t with num := Series.fuse p q t.num, den := Series.fuse p q t.den}

/-- Change the signal and its background, preserving all lengths. -/
def toLane (t : Node) (lane : Band) (num den : Series) :=
  {t with lane,num,den}

/-- Introduce the independent gap from a second split to a negative pulse. -/
def second (t : Node) (i : Int) (k : Form) (u : Series) : Node :=
  let f := k.fresh i
  let v := u.push
  let d := t.den.push.join (v.delay f)
  let a := v.join d
  let b := (d.join a.neg).join (a.slide (-1)).neg
  ⟨f.move (-5)::(k.push.diff f).move (-1)::t.bounds.map Form.push,
    .initial,t.a.push,t.b.push,a,b⟩

/-- Zero background: read a one normally, or arm the nine-block cycle. -/
def zero (t : Node) (k : Form) (d : Int) (u : Series) : List Node :=
  if d==1 then
    let r := u.join t.den.neg
    [t.toLane .bare r t.den,(t.toLane .armed r u).restrict (k.move (-2))]
  else []

/-- Include the proposed successor only when its guard passes. -/
def offer (ok : Bool) (t : Node) : List Node := if ok then [t] else []

/-- Every cycle reading, including a split before the marker. -/
def cycle (t : Node) (i : Int) (k : Form) (d : Int) (u : Series) : List Node :=
  let r := u.join (t.den.scale (-d))
  offer (passes i d) (t.toLane (.scan i) r t.den) ++
  offer (d==1 && i==1) (t.toLane .echo r.neg (t.den.join (r.slide 1).neg)) ++
  offer (d== -1 && i==2) (t.toLane (.pay false) r.neg (t.den.join r.neg)) ++
  offer (d== -1) (t.second i k u)

/-- Shift the numerator down to its leading term. -/
def children (t : Node) (k : Form) (d : Int) : List Node :=
  let u := t.num.align k
  let s := if t.lane.reserved then t.restrict (k.move (-5)) else t
  match t.lane with
  | .initial | .bare => s.zero k d u
  | .armed => s.cycle (k.c%9) k d u
  | .scan i => s.cycle ((i+k.c)%9) k d u
  | .echo => offer (d==1) (s.toLane (.pay true) (u.join t.den.neg) u)
  | .pay _ => offer (d==1 && k.c%9==1) (t.restrict (k.move (-101)))

end Node
end Planar.Sieve.Calendar
