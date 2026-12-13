import Planar.Events

/-!
# Linear regions of the pulse calculation

A node stands for any split distances in a region. The coefficients
of the two Laurent polynomials are integers. Each exponent is affine.
A delayed split adds one variable. No bound is placed on its size.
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

/-- Give a delayed split its own length variable. -/
def second (t : Node) (k : Form) (u : Series) : Node :=
  let f := k.fresh ((k.c-3)%7)
  let v := u.push.delay f
  ⟨f.move (-5)::(k.push.diff f).move (-5)::t.bounds.map Form.push,
    .split,t.a.push,t.b.push,v,t.den.push.join v.neg⟩

/-- Include the proposed successor only when its guard passes. -/
def offer (ok : Bool) (t : Node) : List Node := if ok then [t] else []

/-- All the alternatives at the leading pulse. Neither the payment nor the timer test alone
does not close a branch: the exact series still have to be checked. -/
def children (t : Node) (k : Form) (d : Int) : List Node :=
  let u := t.num.align k
  let r := u.join (t.den.scale (-d))
  let s := if t.lane==.split then t.restrict (k.move (-5)) else t
  let pass := match advance t.lane (k.c%7) d with
    | some j => [s.toLane j r (if j.shear then t.den.join r.neg else t.den)]
    | none => []
  pass ++ offer t.lane.wait (s.second k u) ++ offer ((t.lane==.pay && k.c%7==2) || (t.lane==.split && k.c%7==4)) t

end Node
end Planar.Sieve.Calendar
