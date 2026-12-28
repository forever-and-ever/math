import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One loop at two places

A positive word fixing (a,b) gives an integral multiple of its inverse
which fixes the column pointwise. In reverse it magnifies real errors.
Reading the same steps forwards removes congruence precision.
-/

namespace MatrixMortality.ShearLens

/-- Center (a,b) and the row of the rank-one perturbation of the identity. -/
structure Lens where
  /-- Top of the fixed column. -/
  a : ℤ
  /-- Bottom of the fixed column. -/
  b : ℤ
  /-- Weight on the top coordinate in the invariant linear form. -/
  h : ℤ
  /-- Weight on the bottom coordinate in the invariant linear form. -/
  k : ℤ
  top : 0 < a
  bottom : 0 < b
  left : 0 ≤ h
  right : 0 ≤ k

variable (L : Lens)

/-- Determinant of the integral inverse. -/
def rate : ℤ := 1 + L.a*L.h + L.b*L.k

/-- Signed transverse coordinate. -/
def gap (x y : ℤ) : ℤ := L.b*x-L.a*y

/-- Normalized inverse, with no division. -/
def burst (v : ℤ × ℤ) : ℤ × ℤ :=
  (v.1+L.k*gap L v.1 v.2, v.2-L.h*gap L v.1 v.2)

private theorem powers (n : ℕ) :
    ∃ t : ℤ, 0 ≤ t ∧ rate L ^ n = 1+(rate L-1)*t ∧
      ∀ x y, (burst L)^[n] (x,y) = (x+L.k*t*gap L x y, y-L.h*t*gap L x y) := by
  induction n with
  | zero => exact ⟨0, le_rfl, by ring, fun x y => by simp⟩
  | succ n ih =>
    obtain ⟨t, ht, eq, run⟩ := ih
    have pos : 0 < rate L := by
      have := L.top
      have := L.bottom
      have := L.left
      have := L.right
      unfold rate
      positivity
    refine ⟨1+rate L*t, by positivity, ?_, fun x y => ?_⟩
    · rw [pow_succ, eq]
      ring
    · rw [Function.iterate_succ_apply', run]
      unfold burst gap rate
      exact Prod.ext (by dsimp; ring) (by dsimp; ring)

private theorem split {r q d : ℤ} (big : 1 < r) (nz : d ≠ 0) (ball : q ∣ d) :
    ∃ n : ℕ, ∃ z, d = r^n*z ∧ q ∣ z ∧ ¬ q*r ∣ z := by
  by_cases deep : q*r ∣ d
  · obtain ⟨c, eq⟩ := deep
    have fact : d = r*(q*c) := eq.trans (by ring)
    have nonzero : q*c ≠ 0 := fun h => nz (by rw [fact, h, mul_zero])
    have shrink : (q*c).natAbs < d.natAbs := by
      rw [fact, Int.natAbs_mul r]
      exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr nonzero) (show 1 < r.natAbs by omega)
    obtain ⟨n, z, decomp, keep, stop⟩ := split big nonzero (dvd_mul_right q c)
    exact ⟨n+1, z, by rw [fact, decomp, pow_succ]; ring, keep, stop⟩
  · exact ⟨0, d, by simp, ball, deep⟩
termination_by d.natAbs
decreasing_by exact shrink

private theorem mix {p u v z c : ℤ} (pos : 0 < p) (lo : 0 ≤ c) (hi : c ≤ p)
    (eq : p*z = (p-c)*u+c*v) : min u v ≤ z ∧ z ≤ max u v := by
  have left := sub_nonneg.mpr hi
  constructor
  · apply (mul_le_mul_iff_right₀ pos).mp
    rw [eq]
    have hu := mul_le_mul_of_nonneg_left (min_le_left u v) left
    have hv := mul_le_mul_of_nonneg_left (min_le_right u v) lo
    linarith only [hu, hv]
  · apply (mul_le_mul_iff_right₀ pos).mp
    rw [eq]
    have hu := mul_le_mul_of_nonneg_left (le_max_left u v) left
    have hv := mul_le_mul_of_nonneg_left (le_max_right u v) lo
    linarith only [hu, hv]

private theorem weights {t p : ℤ} (ht : 0 ≤ t) (eq : p = 1+(rate L-1)*t) :
    0 ≤ L.b*L.k*t ∧ L.b*L.k*t ≤ p ∧ 0 ≤ L.a*L.h*t ∧ L.a*L.h*t ≤ p := by
  have bk := mul_nonneg (mul_nonneg L.bottom.le L.right) ht
  have ah := mul_nonneg (mul_nonneg L.top.le L.left) ht
  unfold rate at eq
  exact ⟨bk, by linarith only [eq, ah], ah, by linarith only [eq, bk]⟩

/-- Remove all excess precision in one run. Neither normalized coordinate
leaves the interval between the original two, even for an unbounded run. -/
theorem peel {q x y : ℤ} (big : 1 < rate L) (unit : ¬ q ∣ y)
    (off : gap L x y ≠ 0) (ball : q ∣ gap L x y) :
    ∃ (n : ℕ) (u v : ℤ), (burst L)^[n] (u,v) = (x,y) ∧ ¬ q ∣ v ∧
      q ∣ gap L u v ∧ ¬ q*rate L ∣ gap L u v ∧
      (min (L.b*x) (L.a*y) ≤ L.b*u ∧ L.b*u ≤ max (L.b*x) (L.a*y)) ∧
      (min (L.b*x) (L.a*y) ≤ L.a*v ∧ L.a*v ≤ max (L.b*x) (L.a*y)) := by
  obtain ⟨n, z, decomp, keep, stop⟩ := split big off ball
  obtain ⟨t, ht, eq, run⟩ := powers L n
  let u := x-L.k*t*z
  let v := y+L.h*t*z
  have diff : gap L u v = z := by
    rw [eq] at decomp
    unfold rate gap at decomp
    unfold u v gap
    linear_combination decomp
  have pos : 0 < rate L ^ n := pow_pos (by omega) n
  obtain ⟨bk, lb, ah, la⟩ := weights L ht eq
  refine ⟨n, u, v, ?_, ?_, diff.symm ▸ keep, diff.symm ▸ stop, ?_, ?_⟩
  · rw [run, diff]
    simp [u, v]
  · intro bad
    have back := dvd_sub bad (dvd_mul_of_dvd_right keep (L.h*t))
    exact unit (by simpa [v] using back)
  · apply mix pos bk lb
    unfold u
    unfold gap at decomp
    linear_combination (L.b*L.k*t) * decomp
  · apply mix pos (sub_nonneg.mpr la) (sub_le_self _ ah)
    unfold v
    unfold gap at decomp
    linear_combination -(L.a*L.h*t) * decomp

private theorem last {r d limit : ℤ} (big : 1 < r) (pos : 0 < d) (low : d ≤ limit) :
    ∃ n : ℕ, r^n*d ≤ limit ∧ limit < r*r^n*d := by
  have crosses : ∃ n : ℕ, limit < r^n*d := by
    obtain ⟨n, high⟩ := pow_unbounded_of_one_lt limit big
    exact ⟨n, high.trans_le (le_mul_of_one_le_right (by omega) (by omega))⟩
  have high := Nat.find_spec crosses
  cases h : Nat.find crosses with
  | zero =>
    rw [h, pow_zero, one_mul] at high
    exact (high.not_ge low).elim
  | succ n =>
    have before := Nat.find_min crosses (show n < Nat.find crosses by omega)
    rw [h, pow_succ'] at high
    exact ⟨n, le_of_not_gt before, high⟩

/-- Reverse until the last point below a chosen transverse threshold.
The displacement in either coordinate costs at most that threshold,
divided by the corresponding coordinate of the center. -/
theorem magnify {x y c limit : ℤ} (big : 1 < rate L) (pos : 0 < c)
    (off : gap L x y ≠ 0) (near : c*|gap L x y| ≤ limit) :
    ∃ (n : ℕ) (u v : ℤ), (burst L)^[n] (x,y) = (u,v) ∧
      c*|gap L u v| ≤ limit ∧ limit < rate L*c*|gap L u v| ∧
      c*L.b*|u-x| ≤ limit ∧ c*L.a*|v-y| ≤ limit := by
  obtain ⟨n, low, high⟩ := last big (mul_pos pos (abs_pos.mpr off)) near
  obtain ⟨t, ht, eq, run⟩ := powers L n
  let u := x+L.k*t*gap L x y
  let v := y-L.h*t*gap L x y
  have diff : gap L u v = rate L^n*gap L x y := by
    rw [eq]
    unfold u v gap rate
    ring
  have growth : |gap L u v| = rate L^n*|gap L x y| := by
    rw [diff, abs_mul, abs_of_pos (pow_pos (show 0 < rate L by omega) n)]
  obtain ⟨_, lb, _, la⟩ := weights L ht eq
  have pk := mul_nonneg L.right ht
  have ph := mul_nonneg L.left ht
  refine ⟨n, u, v, run x y, ?_, ?_, ?_, ?_⟩
  · rw [growth]
    linarith only [low]
  · rw [growth]
    linarith only [high]
  · have shift : u-x = L.k*t*gap L x y := by unfold u; ring
    rw [shift, abs_mul, abs_of_nonneg pk]
    linarith only [low, mul_le_mul_of_nonneg_right lb (mul_nonneg pos.le (abs_nonneg (gap L x y)))]
  · have shift : v-y = -(L.h*t*gap L x y) := by unfold v; ring
    rw [shift, abs_neg, abs_mul, abs_of_nonneg ph]
    linarith only [low, mul_le_mul_of_nonneg_right la (mul_nonneg pos.le (abs_nonneg (gap L x y)))]

end MatrixMortality.ShearLens
