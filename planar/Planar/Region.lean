import Planar.Events

/-!
# Linear regions of the pulse calculation

A node stands for any split distances in a region. The coefficients
of the two Laurent polynomials are integers. Each exponent is affine.
A split or a charge adds one variable. No bound is placed on its size.
-/

namespace Planar.Sieve.Calendar

/-- An event still to be analyzed. -/
structure Node where
  /-- Constraints on all lengths chosen so far. -/
  bounds : Region
  /-- Background and entry condition for this signal. -/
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

/-- Introduce the independent gap from a Q split to the pulse. -/
def second (t : Node) (i : Int) (k : Form) (u : Series) : Node :=
  let f := k.fresh ((i-1)%7)
  let v := u.push.delay f
  ⟨f.move (-5)::(k.push.diff f)::t.bounds.map Form.push,
    .row false 0 true,t.a.push,t.b.push,v,t.den.push.join v⟩

/-- Pay f and start reading the table 2f blocks in. We keep all
charges congruent to one modulo seven, not only the actual charge. -/
def pay (t : Node) (k : Form) (u : Series) : Node :=
  let f := k.fresh 1
  let e := k.push.diff (f.scale 3)
  let n := u.push.delay e
  let d := t.den.push.join (u.push.delay (k.push.diff f)).neg
  ⟨f.move (-100)::e.move (-1)::t.bounds.map Form.push,
    .table 2,t.a.push,t.b.push,n,d⟩

/-- Include the proposed successor only when its guard passes. -/
def offer (ok : Bool) (t : Node) : List Node := if ok then [t] else []

/-- Ordinary reading, three ports at the pulse, or a preceding split. -/
def cycle (t : Node) (q : Bool) (i : Int) (k : Form) (d : Int) (u : Series) : List Node :=
  let r := u.join (t.den.scale (-d))
  offer (passes q i d) (t.toLane (.row q i false) r t.den) ++
  offer (!q && d==1 && i==1) (t.toLane (.row true 0 true) r.neg t.den) ++
  offer (!q && d== -1 && i==1) (t.toLane (.row false 6 true) r u.neg) ++
  offer (q && d==1 && i==2) (t.toLane .pay r.neg u) ++
  offer q (t.second i k u)

/-- Shift the numerator down to its leading term. -/
def children (t : Node) (k : Form) (d : Int) : List Node :=
  let u := t.num.align k
  match t.lane with
  | .row q i fresh =>
    let s := if fresh then t.restrict (k.move (-5)) else t
    s.cycle q ((i+k.c)%7) k d u
  | .pay => [t.pay k u]
  | .table i =>
    let j := (i+k.c)%7
    if d != 1 then [] else if j==0 then [t]
    else [t.toLane (.table j) (u.join t.den.neg) t.den]

end Node
end Planar.Sieve.Calendar
