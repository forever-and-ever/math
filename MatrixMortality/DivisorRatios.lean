import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import MatrixMortality.PrimeDepth

/-!
# Divisor ratios and the positive shear monoid

Three choices for a prime give a collision bound with threshold three.
A ratio in a specified interval and residue class supplies the middle
shear of a factorization. The matrices so obtained act both on real
directions and on two digits at a large prime.
-/

namespace MatrixMortality.DivisorRatios

open Finset

/-- Fix one assignment of the primes. If the collision bound costs
a factor ρ per initial match, the mean cost stays bounded when
ρ < 3: take K ≥ max(1, 2/(3-ρ)). -/
theorem collisions {ρ K : ℝ} (pos : 0 ≤ ρ) (base : 1 ≤ K) (gap : 2+K*ρ ≤ 3*K)
    {n : ℕ} (u : Fin n → Fin 3) (f : (Fin n → Fin 3) → ℝ) {D : ℝ} (size : 0 ≤ D)
    (same : f u ≤ D*ρ^n)
    (split : ∀ v (i : Fin n), (∀ j < i, v j = u j) → v i ≠ u i → f v ≤ D*ρ^i.val) :
    ∑ v, f v ≤ 3^n*K*D := by
  induction n generalizing D with
  | zero =>
    rw [Fintype.sum_unique]
    have point (v : Fin 0 → Fin 3) : f v ≤ 3^0*K*D := by
      rw [Subsingleton.elim v u, pow_zero, one_mul]
      have unit : f u ≤ D := by simpa using same
      exact unit.trans (le_mul_of_one_le_left size base)
    exact point _
  | succ n ih =>
    let tail (j : Fin n) := u j.succ
    let push (t : Fin 3) (v : Fin n → Fin 3) :=
      Fin.cons (α := fun _ => Fin 3) t v
    have kept : ∑ v, f (push (u 0) v) ≤ 3^n*K*(D*ρ) := by
      refine ih tail (fun v => f (push (u 0) v)) (mul_nonneg size pos) ?_ ?_
      · have back : push (u 0) tail = u := Fin.cons_self_tail u
        rw [back]
        exact same.trans_eq (by ring)
      · intro v i before different
        have agree (j : Fin (n+1)) (less : j < i.succ) : push (u 0) v j = u j := by
          cases j using Fin.cases with
          | zero => rfl
          | succ j =>
            rw [show push (u 0) v j.succ = v j from Fin.cons_succ _ _ _]
            exact before j (Fin.succ_lt_succ_iff.mp less)
        have atCut : push (u 0) v i.succ ≠ u i.succ := by
          rw [show push (u 0) v i.succ = v i from Fin.cons_succ _ _ _]
          exact different
        exact (split _ _ agree atCut).trans_eq (by rw [Fin.val_succ]; ring)
    have row (t : Fin 3) :
        ∑ v, f (push t v) ≤ 3^n*D + if t = u 0 then 3^n*K*(D*ρ)-3^n*D else 0 := by
      by_cases eq : t = u 0
      · rw [if_pos eq, eq]
        exact kept.trans_eq (by ring)
      · rw [if_neg eq, add_zero]
        calc
          _ ≤ ∑ _v : Fin n → Fin 3, D := by
            refine sum_le_sum fun v _ => ?_
            have near := split (push t v) 0 (fun j less => (Fin.not_lt_zero j less).elim) eq
            simpa using near
          _ = _ := by simp
    calc
      _ = ∑ t, ∑ v, f (push t v) := by
        rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 3)).sum_comp f, Fintype.sum_prod_type]
        rfl
      _ ≤ ∑ t : Fin 3,
          (3^n*D + if t = u 0 then 3^n*K*(D*ρ)-3^n*D else 0) :=
        sum_le_sum fun t _ => row t
      _ = 3^n*D*(2+K*ρ) := by
        rw [sum_add_distrib]
        simp
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left gap (mul_nonneg (by positivity) size)).trans_eq (by ring)

/-- A first moment and the pair bound suffice even with unequal
probabilities on the configurations of primes. -/
theorem mass {ι : Type*} (s : Finset ι) (w count : ι → ℝ)
    (pos : ∀ i ∈ s, 0 ≤ w i) {L B : ℝ} (low : 0 ≤ L)
    (first : L ≤ ∑ i ∈ s, w i * count i)
    (second : ∑ i ∈ s, w i * (count i)^2 ≤ B) :
    L^2 ≤ (∑ i ∈ s, if count i = 0 then 0 else w i) * B := by
  have good (i : ι) (mem : i ∈ s) : 0 ≤ if count i = 0 then 0 else w i :=
    by split
       · exact le_refl _
       · exact pos i mem
  calc
    _ ≤ (∑ i ∈ s, w i * count i)^2 := pow_le_pow_left₀ low first _
    _ ≤ (∑ i ∈ s, if count i = 0 then 0 else w i) * ∑ i ∈ s, w i * (count i)^2 := by
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul s good
        (fun i h => mul_nonneg (pos i h) (sq_nonneg _)) ?_
      intro i _
      by_cases zero : count i = 0
      · simp [zero]
      · rw [if_neg zero]
        exact le_of_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left second (sum_nonneg good)

open PrimeDepth

section Factors

variable {K : Type*} [Field K]

/-- Write the upper right entry left after subtracting k/R times the
bottom row as H/(R S). The off-diagonal coefficients of the two
lower shifts then need only the denominator H. -/
theorem factor (x y : K) {A B C D S R H k : K}
    (det : A*D-B*C = S^2) (cut : H = B*R-k*D)
    (s : S ≠ 0) (r : R ≠ 0) (h : H ≠ 0) :
    let out := lower ((D-S)*R/H)
      (upper (H/(R*S)) (lower (((A-S)*R-k*C)/H) (x,y)))
    upper (k/R) out = ((A*x+B*y)/S,(C*x+D*y)/S) := by
  let p := ((A-S)*R-k*C)/H
  let top := x+(H/(R*S))*(y+p*x)
  have first : R*S*top = (A*R-k*C)*x + H*y := by
    unfold top p
    field_simp
    ring
  have more : S*(y+p*x+(D-S)*R/H*top) = C*x+D*y := by
    refine mul_left_cancel₀ h ?_
    unfold p
    field_simp
    linear_combination (D-S) * first + R*x * det - C*x * cut
  have second := (eq_div_iff s).mpr ((mul_comm _ S).trans more)
  refine Prod.ext ?_ second
  change top+k/R*(y+p*x+(D-S)*R/H*top) = _
  rw [second]
  field_simp
  linear_combination first + y * cut

end Factors

section Signs

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The exact open interval of ratios H/R giving strictly positive
outer shifts, expressed without division. -/
theorem window {A B C D S R H k : K} (det : A*D-B*C = S^2) (cut : H = B*R-k*D)
    (d : 0 < D) (left : (D-S)*S*R < C*H) (right : H < B*R) :
    0 < k ∧ 0 < (A-S)*R-k*C := by
  have start : 0 < k*D := by linarith only [cut, right]
  have stop : 0 < ((A-S)*R-k*C)*D := by
    have eq : ((A-S)*R-k*C)*D = C*H-(D-S)*S*R := by
      linear_combination R * det - C * cut
    exact eq.symm ▸ sub_pos.mpr left
  exact ⟨pos_of_mul_pos_left start d.le, pos_of_mul_pos_left stop d.le⟩

/-- Two balanced rows suffice for the finite correction modulo the
level. After taking a primitive first row, move the first coordinate
of its complement to [W,W+s). Here the index is r W. -/
theorem complement {r W s t x y : K}
    (rp : 0 < r) (p : 0 < W) (a : r ≤ 4*s) (b : s ≤ 8*W)
    (lo : s ≤ 4*t) (hi : t ≤ 4*s) (left : W ≤ x) (right : x < W+s)
    (det : s*y-t*x = r*W) :
    W ≤ x ∧ x < 9*W ∧ W ≤ 4*y ∧ y < 40*W := by
  have sp : 0 < s := by linarith only [rp, a]
  have xp := p.trans_le left
  have low : s*W ≤ s*(4*y) := by
    linarith only [det, mul_pos rp p, mul_le_mul_of_nonneg_right lo xp.le,
      mul_le_mul_of_nonneg_left left sp.le]
  have xlim : x < 9*W := by linarith only [right, b]
  have high : s*y < s*(40*W) := by
    linarith only [det, mul_le_mul_of_nonneg_right a p.le,
      mul_le_mul_of_nonneg_right hi xp.le, mul_lt_mul_of_pos_left xlim sp]
  exact ⟨left, xlim, (mul_le_mul_iff_right₀ sp).mp low, (mul_lt_mul_iff_right₀ sp).mp high⟩

end Signs

section Loops

variable {K : Type*} [CommRing K]

/-- Numerator of the map with eigenvalue P on (s,t), when
h s + k t = P² - 1. -/
def loop (s t h k : K) (v : K × K) : K × K :=
  (v.1+s*(h*v.1+k*v.2), v.2+t*(h*v.1+k*v.2))

/-- Real height changes in opposite directions on the two sides of
the fixed ray. The second change uses the adjugate. -/
theorem changes (x y : K) {s t h k P : K} (fix : h*s+k*t = P^2-1) :
    let z := loop s t h k (x,y)
    (1+s*h)*(1+t*k)-s*k*(t*h) = P^2 ∧
      z.1+z.2-P^2*(x+y) = (h-k)*(t*x-s*y) ∧
      ((1+t*k)*x-s*k*y)+((1+s*h)*y-t*h*x)-(x+y) = -(h-k)*(t*x-s*y) := by
  refine ⟨?_, ?_, by ring⟩
  · linear_combination fix
  · unfold loop
    dsimp
    linear_combination (x+y) * fix

/-- Projective agreement through two digits permits division by
P². Varying the row moves the output along the fixed vector. -/
theorem landing (x y j m : K) {s t h k P : K} (fix : h*s+k*t = P^2-1) :
    let z := loop s t h k (x,y)
    let c := 1+j*m*(t*x-s*y)
    loop s t (h+j*m*t) (k-j*m*s) (s+P^2*x,t+P^2*y) =
      (P^2*(z.1+s*c), P^2*(z.2+t*c)) := by
  unfold loop
  refine Prod.ext ?_ ?_
  · dsimp
    linear_combination s * fix
  · dsimp
    linear_combination t * fix

/-- Two landings on the same forbidden ray modulo P². The
coefficient of the parameter difference has just one copy of
the transverse error, even if the third digit agrees. -/
theorem forbidden (s t x y a b u v i j m : K)
    (first : (x+i*m*(t*a-s*b)*s)*v = (y+i*m*(t*a-s*b)*t)*u)
    (second : (x+j*m*(t*a-s*b)*s)*v = (y+j*m*(t*a-s*b)*t)*u) :
    (i-j)*m*(t*a-s*b)*(s*v-t*u) = 0 := by
  linear_combination first - second

end Loops

section Backwards

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Undo a matrix of determinant P² at an irrational real slope.
A lower approximation b/d and an upper bound for c relative to d
control the residual second coordinate. -/
theorem retreat {x a b c d m T P : K} (det : a*d-b*c = P^2)
    (low : 0 < d*x-b) (near : d*(d*x-b) ≤ T) (p : 0 < d) (q : 0 < c)
    (r : 0 < m) (small : c ≤ 2*m*d) (gap : 2*m*T < P^2) :
    0 < a-c*x ∧ (d*x-b)+(a-c*x) ≤ (T+P^2)/d := by
  have rest : d*(a-c*x) = P^2-c*(d*x-b) := by linear_combination det
  have cost : c*(d*x-b) < P^2 := by
    calc
      _ ≤ 2*m*d*(d*x-b) := mul_le_mul_of_nonneg_right small low.le
      _ = 2*m*(d*(d*x-b)) := by ring
      _ ≤ 2*m*T := mul_le_mul_of_nonneg_left near (by positivity)
      _ < _ := gap
  have pos : 0 < d*(a-c*x) := rest.symm ▸ sub_pos.mpr cost
  exact ⟨pos_of_mul_pos_right pos p.le,
    (le_div_iff₀ p).mpr (by linarith only [near, rest, mul_pos q low])⟩

end Backwards

end MatrixMortality.DivisorRatios
