import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.Ring

/-!
# Seven phases of a delayed write

The sustained component of a write is N/D. A complete train of seven
writes absorbs the denominator. The incomplete trains here match the
signal exactly up to Laurent polynomials Q. The spread of their residue
totals bounds the space needed to move Q off the signal track.
-/

namespace MatrixMortality.HeptagonalRelay

/-- A Laurent polynomial as exponent–coefficient pairs. -/
abbrev Terms := List (ℤ × ℤ)

/-- Evaluation at a rational argument, nonzero in the routing identity. -/
def value (x : ℚ) : Terms → ℚ
  | [] => 0
  | (i,a)::p => x^i*a + value x p

private def insertTerm (i a : ℤ) : Terms → Terms
  | [] => if a=0 then [] else [(i,a)]
  | (j,b)::p =>
    if i=j then
      if a+b=0 then p else (j,a+b)::p
    else (j,b)::insertTerm i a p

private def add : Terms → Terms → Terms
  | [], q => q
  | (i,a)::p, q => insertTerm i a (add p q)

private def mul : Terms → Terms → Terms
  | [], _ => []
  | (i,a)::p, q => add (q.map fun (j,b) => (i+j,a*b)) (mul p q)

private theorem insert_value (x : ℚ) (i a : ℤ) (p : Terms) :
    value x (insertTerm i a p) = x^i*a + value x p := by
  induction p with
  | nil =>
    by_cases h : a=0 <;> simp [insertTerm,h,value]
  | cons e p ih =>
    obtain ⟨j,b⟩ := e
    rw [insertTerm,value]
    split
    · subst j
      split
      · rename_i cancel
        rw [eq_neg_of_add_eq_zero_left cancel,Int.cast_neg]
        ring
      · rw [value,Int.cast_add]
        ring
    · rw [value,ih]
      ring

private theorem add_value (x : ℚ) (p q : Terms) :
    value x (add p q) = value x p + value x q := by
  induction p with
  | nil => simp [value,add]
  | cons e p ih =>
    obtain ⟨i,a⟩ := e
    rw [add,insert_value,value,ih,add_assoc]

private theorem mul_value {x : ℚ} (hx : x ≠ 0) (p q : Terms) :
    value x (mul p q) = value x p * value x q := by
  induction p with
  | nil => simp [value,mul]
  | cons e p ih =>
    obtain ⟨i,a⟩ := e
    rw [mul,add_value,ih,value,add_mul]
    refine congrArg (· + value x p * value x q) ?_
    clear ih
    induction q with
    | nil => simp [value]
    | cons t q step =>
      obtain ⟨j,b⟩ := t
      rw [List.map_cons,value,value,zpow_add₀ hx,Int.cast_mul,step]
      ring

/-- Low exponent first, with zero coefficients omitted. -/
def N : Terms := [(-1,-1),(0,-1),(1,1),(3,1),(4,-1),(5,-1)]

/-- A unit impulse at each listed index, counting multiplicities. -/
def ones (l : List ℤ) : Terms := l.map fun i => (i,1)

/-- The seven-place train. -/
def D : Terms := ones [0,1,2,3,4,5,6]

/-- Signal numerator (1 + x + x²)(1 + x²). -/
def U : Terms := [(0,1),(1,1),(2,2),(3,1),(4,1)]

/-- The two boundaries and the two polarities on either side of the time cutoff. -/
inductive Packet
  | start | earlyPlus | earlyMinus | latePlus | lateMinus | finish

namespace Packet

/-- Single writes, at offsets measured in shifts of J. -/
def pins : Packet → List ℤ
  | start => [2,16,30,5,19,33,8,22,6,20,17,18]
  | earlyPlus => [5,6,8,2]
  | earlyMinus => [17,18,14]
  | latePlus => [-8,-9,-12,-13]
  | lateMinus => [-14,-3,-4]
  | finish => [-9,-12,-3,-4]

/-- Required numerator: −xf, ±fg or −f(f+g). -/
def target : Packet → Terms
  | start => [(1,-1),(2,-1),(3,-1)]
  | earlyPlus | latePlus => U
  | earlyMinus | lateMinus => U.map fun (i,a) => (i,-a)
  | finish => [(0,-2),(1,-3),(2,-5),(3,-3),(4,-2)]

/-- Working space after removing the required numerator. -/
def window : Packet → ℤ × ℤ
  | start => (1,32)
  | earlyPlus | earlyMinus => (0,17)
  | latePlus | lateMinus | finish => (-15,-2)

/-- Eliminate powers in increasing order, using D's constant coefficient one. -/
private def peel : Nat → ℤ → Terms → Terms
  | 0, _, _ => []
  | k+1, i, w =>
    let a := ((w.filter fun e => e.1 == i).map Prod.snd).sum
    if a=0 then peel k (i+1) w
    else (i,a)::peel k (i+1) (add (mul [(i,-a)] D) w)

/-- The Laurent quotient after subtracting the required numerator. -/
def remainder (p : Packet) : Terms :=
  let neg := p.target.map fun (i,a) => (i,-a)
  peel (p.window.2-p.window.1+1).toNat p.window.1 (add (mul N (ones p.pins)) neg)

private theorem certify (p : Packet) :
    add (mul N (ones p.pins))
      (mul [(0,-1)] (add p.target (mul D p.remainder))) = [] := by
  cases p <;> decide +kernel

/-- Exact routing, with no truncation in the Laurent variable. -/
theorem route (p : Packet) {x : ℚ} (hx : x ≠ 0) :
    value x N * value x (ones p.pins) =
      value x p.target + value x D * value x p.remainder := by
  have balance := congrArg (value x) (certify p)
  rw [add_value,mul_value hx,mul_value hx,add_value,mul_value hx] at balance
  simpa [value,sub_eq_add_neg,← sub_eq_zero] using balance

/-- Signed total of the quotient in one residue class modulo seven. -/
def mass (p : Packet) (i : ℤ) : ℤ :=
  ((p.remainder.filter fun e => e.1%7 == i).map Prod.snd).sum

/-- Reserved columns per residue class. -/
def room : Packet → ℤ
  | start | earlyPlus | earlyMinus => 10
  | latePlus | lateMinus | finish => 7

/-- A full set of seven adjacent places can add one to each residue total.
Only the difference between the largest and smallest totals costs space. -/
theorem footprint (p : Packet) :
    (p.remainder.all fun e => p.window.1 ≤ e.1 && e.1 ≤ p.window.2) = true ∧
    ((List.range 7).all fun i =>
      (List.range 7).all fun j => decide (p.mass i - p.mass j ≤ p.room)) = true := by
  cases p <;> decide +kernel

end Packet

end MatrixMortality.HeptagonalRelay
