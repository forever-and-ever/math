import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# A drop between two clocks in a tame projective group

Use eigenbases with the repeller first. If the bridge sends the first
repeller to the second attractor, the commutator of the transported
clock and the second clock is a shear. A projective order prime to the
residue characteristic forces the shear to vanish.
-/

namespace MatrixMortality.ClockTame

open Matrix

variable {K : Type*} [Field K]

/-- A commutator representative without division. -/
def clash (r s : K) (w : Matrix (Fin 2) (Fin 2) K) :=
  let x := w * !![r,0;0,1] * w.adjugate
  let y := !![s,0;0,1]
  x * y * (y * x).adjugate

private theorem shear (u t : K) (n : ℕ) :
    !![u,0;t,u]^(n+1) = !![u^(n+1),0; (n+1 : K)*u^n*t,u^(n+1)] := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ _ (n+1), ih, mul_fin_two, Nat.cast_succ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem collision (r s b c d : K) :
    clash r s !![0,b;c,d] =
      !![(b*c)^2*r*s,0; -b*c^2*r*(r-1)*(s-1)*d,(b*c)^2*r*s] := by
  simp only [clash, adjugate_fin_two_of, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- If both clock ratios survive reduction and the commutator has tame
order, the opposite pair of axes must also agree. -/
theorem reverse {r s b c d z : K} {n : ℕ}
    (hr : r ≠ 0) (hs : s ≠ 0) (left : r ≠ 1) (right : s ≠ 1)
    (hb : b ≠ 0) (hc : c ≠ 0) (tame : (n+1 : K) ≠ 0)
    (order : clash r s !![0,b;c,d]^(n+1) = z • (1 : Matrix (Fin 2) (Fin 2) K)) :
    d = 0 := by
  have h := congrArg (fun m : Matrix (Fin 2) (Fin 2) K => m 1 0) order
  rw [collision, shear] at h
  have vanish : (n+1 : K) * ((b*c)^2*r*s)^n * (-b*c^2*r*(r-1)*(s-1)*d) = 0 := by
    simpa [Matrix.one_apply] using h
  have score := (mul_eq_zero.mp vanish).resolve_left
    (mul_ne_zero tame (pow_ne_zero _ (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ (mul_ne_zero hb hc)) hr) hs)))
  exact (mul_eq_zero.mp score).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr hb) (pow_ne_zero _ hc)) hr)
    (sub_ne_zero.mpr left)) (sub_ne_zero.mpr right))

end MatrixMortality.ClockTame
