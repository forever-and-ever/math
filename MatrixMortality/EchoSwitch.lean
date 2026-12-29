import MatrixMortality.MovingStrips
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
# A switch heard one block later

Two traversals write the same change with opposite signs, at relative
weight 1 + bμ. This supplies a digit one base-b position later. The
local tests below use the incoming change; the conclusion uses the
actual two changes made in the preceding block.
-/

namespace MatrixMortality.EchoSwitch

open Finset

variable {D Y : ℕ → Set ℤ} {n : ℕ} {b μ : ℤ}

/-- Ordinary block choices and incoming switches together cover each digit. -/
def Full (D Y : ℕ → Set ℤ) (n : ℕ) (b μ : ℤ) : Prop :=
  ∀ i < n, ∀ t : ℤ, ∃ d ∈ D i, ∃ y ∈ Y i, b ∣ t - (d - μ*y)

private theorem digits (base : ∀ i, 0 ∈ D i ∧ 0 ∈ Y i)
    (full : Full D Y n b μ) (z : ℤ) :
    ∃ d y : ℕ → ℤ, (∀ i, d i ∈ D i ∧ y i ∈ Y i) ∧
      b^n ∣ z - ∑ i ∈ range n, b^i * (d i - μ*y i) := by
  induction n with
  | zero => exact ⟨fun _ => 0, fun _ => 0, base, by rw [pow_zero]; exact one_dvd _⟩
  | succ n ih =>
    obtain ⟨d,y,valid,t,rem⟩ := ih fun i lt => full i (Nat.lt_succ_of_lt lt)
    obtain ⟨u,hu,v,hv,k,step⟩ := full n (Nat.lt_succ_self n) t
    let d' := Function.update d n u
    let y' := Function.update y n v
    have next (i : ℕ) : d' i ∈ D i ∧ y' i ∈ Y i := by
      by_cases h : i = n
      · subst i
        simpa [d', y'] using And.intro hu hv
      simpa [d', y', h] using valid i
    have earlier : ∑ i ∈ range n, b^i * (d' i - μ*y' i) =
        ∑ i ∈ range n, b^i * (d i - μ*y i) := by
      refine sum_congr rfl fun i hi => ?_
      simp [d', y', ne_of_lt (mem_range.mp hi)]
    refine ⟨d',y',next,k,?_⟩
    rw [sum_range_succ, earlier, show d' n = u from Function.update_self ..,
      show y' n = v from Function.update_self .., ← sub_sub, rem, ← mul_sub,
      step, pow_succ, mul_assoc]

/-- All b^n residues from the two opposing switches and the ordinary data.
Index the switch at position i by its destination i+1. -/
theorem cover (base : ∀ i, 0 ∈ D i ∧ 0 ∈ Y i) (first : ∀ y ∈ Y 0, y = 0)
    (full : Full D Y n b μ) (z : ℤ) :
    ∃ d y : ℕ → ℤ, (∀ i < n, d i ∈ D i ∧ y (i+1) ∈ Y (i+1)) ∧
      b^n ∣ z - ∑ i ∈ range n, b^i * (d i + y (i+1) - (1+b*μ)*y (i+1)) := by
  obtain ⟨d,y,valid,t,eq⟩ := digits base full z
  have start := first _ (valid 0).2
  let carry (i : ℕ) := b^i * (μ*y i)
  have difference :
      (∑ i ∈ range n, b^i * (d i - μ*y i)) -
        (∑ i ∈ range n, b^i * (d i + y (i+1) - (1+b*μ)*y (i+1))) =
        carry n - carry 0 := by
    rw [← sum_sub_distrib, ← sum_range_sub carry n]
    refine sum_congr rfl fun i _ => ?_
    dsimp [carry]
    rw [pow_succ]
    ring
  refine ⟨d,y,fun i _ => ⟨(valid i).1,(valid (i+1)).2⟩,t + μ*y n,?_⟩
  rw [show carry 0 = 0 by simp [carry, start], sub_zero] at difference
  rw [← sub_add_sub_cancel z (∑ i ∈ range n, b^i * (d i - μ*y i)),
    eq, difference, mul_add]

/-! ## Finite inequalities -/

private abbrev Rate := ℕ × ℕ × ℕ × ℕ

/-- A rate (k,m,A,B) gives gain k/m and log₂(A/B)/m bits of information. -/
private def rich (p : ℕ) (up down : Rate) : Bool :=
  let (k,m,u,v) := up
  let (j,n,c,d) := down
  0 < m && 0 < n && 0 < v && 0 < d && u > v && c > d &&
    (u^2)^n * c^m > 2^(m*n) * ((v^2)^n * d^m) &&
    233*p*(2*k*n) > 233*p*(j*m) + 86*m*n

private def moving (a s p q e f : ℕ) : Bool :=
  let h := a-1
  let u := MovingStrips.ratio a 2 p q
  let v := MovingStrips.ratio h 0 e f
  0 < p && 0 < q && 0 < f && 2*f ≤ h*e &&
    rich (a+s) (p,a*p+q,u.1,u.2) (e,h*e-f,v.1,v.2)

/-- Rows give the minority count, multiplicity in the prescribed type
and number of codewords. The entropy includes permuting the type. -/
private def code (a : ℕ) (up : Bool) (rows : List (ℕ × ℕ × ℕ)) : Rate :=
  let total := (rows.map fun r => r.2.1).sum
  rows.foldl (fun (k,m,u,v) (w,t,q) =>
    let g := 17 - 2*w
    let l := if up then a*g+w else (a-1)*g-w
    (k+t*g, m+t*l, u*q^t, v*t^t)) (0,0,total^total,1)

/-- The two-climb entropy and gain inequalities, without logarithms. -/
theorem table :
    moving 3 7 2 1 9 1 ∧ moving 4 2 3 2 9 2 ∧ moving 5 1 3 2 2 1 ∧
    moving 6 0 2 2 4 2 ∧ moving 7 0 2 3 7 3 ∧ moving 8 0 1 2 5 2 ∧
    moving 9 0 1 2 3 2 ∧
    rich 5 (code 4 true [(3,1,543),(4,2,1684),(5,1,3686),(6,1,5616)])
      (code 4 false [(2,1,90),(3,1,349),(4,1,849)]) ∧
    rich 5 (code 5 true [(3,1,646),(4,2,1684),(5,3,3689),(6,3,5626),(7,1,5411)])
      (code 5 false [(2,1,90),(3,1,349),(4,1,896),(5,1,1431)]) := by
  decide +kernel

/-- Expansion margins for the two dyadic depths and eight ternary bounds. -/
theorem margins :
    2^21 > 3^(13:ℕ) ∧ 2^22 > 3^(12:ℕ) ∧
    2^21 * 16^3 < 3^(21:ℕ) ∧ 2^14 * 16^2 < 3^(14:ℕ) ∧
    2^69 * 16^10 < 3^(69:ℕ) ∧ 2^55 * 16^8 < 3^(55:ℕ) ∧
    2^21 * 8^4 < 3^(21:ℕ) ∧ 2^16 * 8^3 < 3^(16:ℕ) ∧
    2^31 * 8^6 < 3^(31:ℕ) ∧ 2^118 * 8^23 < 3^(118:ℕ) := by
  decide +kernel

end MatrixMortality.EchoSwitch
