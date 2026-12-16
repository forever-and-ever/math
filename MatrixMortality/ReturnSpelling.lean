import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic

/-!
# The seven-place return alphabet: finite prefix calculation

Work in powers of q, with v = −1 + q⁸/(1−q⁷) to the precision used here.
At each affine reset the running exponent is the number of toggles less
the number of resets. An exceptional return is recorded by twice its
normalized constant term. The connection between these calculations
and unrestricted paths is made in the return reader.
-/

namespace MatrixMortality.ReturnSpelling

/-- A coefficient window, queried only up to the specified precision. -/
abbrev Jet := Nat → Int

/-- Coefficients of v^e through degree 36, including negative e. -/
def power (e : Int) (j : Nat) : Int :=
  let s := if e%2=0 then 1 else -1
  let b := e*(e-1)/2
  let c := b*(e-2)/3
  s * match j with
      | 0 => 1
      | 8 | 15 | 22 | 29 | 36 => -e
      | 16 => b
      | 23 => 2*b
      | 30 => 3*b
      | 24 => -c
      | 31 => -3*c
      | 32 => c*(e-3)/4
      | _ => 0

/-- The zero word repeated forever, through degree 36. -/
def origin (j : Nat) : Int :=
  ((List.range (j+1)).map fun k =>
    power (if k%7=6 then -4 else -(k%7 : Nat)) (j-k)).sum

/-- A digit modifies the last reset of a block. -/
def digit (p : Jet) (atIndex : Nat) (d : Int) : Jet := fun j =>
  p j + if atIndex ≤ j then d*(power (-5) (j-atIndex) - power (-4) (j-atIndex)) else 0

/-- Each of the first eight coefficients must have absolute value one. -/
def signed (p : Jet) := (List.range 8).all fun j => (p j).natAbs == 1

/-- Cumulative toggle counts in reverse order, before the final padding. -/
def ordinary (w : List Int) : Bool :=
  w == [2,0,0,0,0,0,0] || w == [1,0,0,0,0,0,0] || w == [2,2,0,0,0,0,0]

/-- The next digit first enters coefficient 8 at resets 5, 12, 19 and 26. -/
def extend (i : Nat) (p : Jet) (ds : List Int) : List (Jet × List Int) :=
  if i%7 != 5 then [(p,ds)]
  else
    let b := ((p 8).natAbs + max (6+i) ((p 9).natAbs+3) + 5)/2
    (List.range (2*b+1)).filterMap fun j =>
      let d := (j : Int)-b
      if ds.headD 0 < 0 && d < -1 then none else some (digit p 8 d,d::ds)

/-- Initial signs required for a gate, up to the leading orientation. -/
def face (p : Jet) : Bool :=
  let s := p 0
  p 1 == s && p 2 == -s && p 3 == s && p 4 == -s && p 5 == s && p 6 == -s && p 7 == s

/-- No unknown coefficient may be inspected before it is exposed. -/
def exceptional (i : Nat) (p : Jet) (e h : Int) (w ds : List Int) : Bool :=
  if !face p then true
  else if w == [2,0,0,0,0,0] then true
  else if i%7 = 4 then false
  else
    let twice := 1-e-p 0*p 9
    let pass := twice == 0 || ((h == 0 || h == 2) && twice == 2)
    !pass ||
      (w == [0,0,0,0,0,0] && ((h == 0 && ds == [0,1]) || (h == 2 && ds == [-1,1]))) ||
      (w == [10,10,10,10,10,7,3,2,2,2,2,2,2] &&
        ((h == 0 && ds == [0,-1,1]) || (h == 2 && ds == [1,-1,1]) ||
        (h == 4 && ds == [2,-1,1])))

/-- A live affine path at the depth bound is a failure, not a rejection.
The last exponent must cover the trailing toggles even at a stop. -/
def sweep : Nat → Nat → Int → List Int → List Int → Jet → Bool
  | 0, _, _, _, _, _ => false
  | n+1, i, lo, w, ds, p =>
    !signed p || (extend i p ds).all fun (q,bits) =>
      let openAt := fun e => decide (lo ≤ e) && power e 0 == q 0 &&
        !(ordinary w && decide (0 ≤ e))
      let c := q 0 * q 8
      let ok := fun e => openAt e && (i%7 == 4 || decide (e ≤ (q 9).natAbs+2))
      ([-1,1] : List Int).all (fun a =>
        let e := a-c
        !(ok e) || sweep n (i+1) (e-1) ((e+i)::w) bits
          (fun j => q (j+1)-power e (j+1))) &&
      ([0,1,2,4] : List Int).all fun h =>
        let e := -1-h-c
        !(openAt e) || exceptional i q e h ((e+i)::w) bits

/-- The first digit is forced by coefficient 6. The initial floor −6 allows
the six pending toggles at the start or immediately following a reflection. -/
def cleared : Bool :=
  ([0,1] : List Int).all fun d => sweep 28 0 (-6) [] [d] (digit origin 6 d)

-- The kernel reduces the entire prefix tree, including all choices of later digits.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem checked : cleared = true := by decide +kernel

/-- After undoing a misplaced reflection there is no code boundary.
Even a prospective exceptional return is counted as a surviving path. -/
def trapped : Nat → Int → Jet → Bool
  | 0, _, _ => false
  | n+1, lo, p =>
    let allowed := fun e => decide (lo ≤ e) && power e 0 == p 0
    let c := p 0 * p 8
    !signed p ||
      ((!face p || ([0,1,2,4] : List Int).all fun h => !allowed (-1-h-c)) &&
        ([-1,1] : List Int).all fun a =>
          let e := a-c
          !allowed e || trapped n (e-1) (fun j => p (j+1)-power e (j+1)))

/-- In the short exceptional prefix the next undetermined digit d
can only be 1 or 2, by monotonicity of the toggle counts. -/
def short (d : Int) : List Int :=
  [1,-1,1,-1,1,-1,1,-1,-7,6,-5,4,-3,2*d-2,4*d-7,2*d-10,20,-31,13]

/-- Forced preimage prefix at the thirteen-letter exception. -/
def long : List Int := [1,-1,1,-1,1,-1,1,1,-17,4]

/-- Check only coefficients inside the given window. -/
def blocked (p : List Int) := trapped (p.length-8) 0 (fun j => p[j]?.getD 0)

theorem blocked_preimages : blocked (short 1) ∧ blocked (short 2) ∧ blocked long := by
  decide +kernel

end MatrixMortality.ReturnSpelling
