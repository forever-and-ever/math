import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Finite support on a cycle of convex projective clocks

At consecutive cuts, compare the top coefficients moving one way
with the bottom coefficients moving the other. Normalize exponents
so that each clock moves the top toward one and the bottom's
change of scale moves toward zero.
-/

namespace MatrixMortality.ConvexClock

/-- Coefficients indexed by real exponents. The next cut is upstream,
against the direction of the matrix products. -/
structure Circuit (ι : Type*) where
  /-- Upstream neighbour. -/
  next : Equiv.Perm ι
  /-- Top coefficients. -/
  R : ι → ℝ → ℝ
  /-- Bottom coefficients. -/
  Q : ι → ℝ → ℝ
  /-- There are only finitely many occupied exponents in total. -/
  finite : {x | ∃ i, R i x ≠ 0 ∨ Q i x ≠ 0}.Finite
  /-- Neither row has negative powers. -/
  start : ∀ i x, x < 0 → R i x = 0 ∧ Q i x = 0
  /-- Positive bottom normalization. -/
  base : ∀ i, 0 < Q i 0
  /-- The top row attains a positive value at some coefficient. -/
  live : ∀ i, ∃ x, 0 < R i x
  /-- Ratio of normalized exponent scales. -/
  v : ι → ℝ
  /-- A growing clock takes a strict share. -/
  rate : ∀ i, 0 < v i ∧ v i < 1
  /-- Top transmission across the cut. -/
  a : ι → ℝ → ℝ
  /-- Contribution of the bottom to the top. -/
  b : ι → ℝ
  /-- Contribution of the top to the bottom. -/
  c : ι → ℝ
  /-- Bottom transmission across the cut. -/
  d : ι → ℝ → ℝ
  /-- Both transmissions are positive and the two contributions nonnegative. -/
  signs : ∀ i x, 0 < a i x ∧ 0 ≤ b i ∧ 0 ≤ c i ∧ 0 < d i x
  /-- After the clock the top exponents have shifted by one minus the scale. -/
  top : ∀ i x, R i (1 - v i + v i*x) = a i x * R (next i) x + b i * Q i (v i*x)
  /-- Solve for the upstream bottom, without shifting its exponents. -/
  bottom : ∀ i x, Q (next i) x = c i * R (next i) x + d i x * Q i (v i*x)

namespace Circuit

variable {ι : Type*} (s : Circuit ι)

private theorem pull (i : ι) (x : ℝ) :
    ∃ y, 1 - s.v i + s.v i*y = x := by
  have hv := (s.rate i).1.ne'
  exact ⟨(x - 1 + s.v i) / s.v i, by rw [mul_div_cancel₀ _ hv]; linarith only⟩

private theorem toward (i : ι) {x : ℝ} (lo : x < 1) :
    x < 1 - s.v i + s.v i*x ∧ 1 - s.v i + s.v i*x < 1 := by
  have h := s.rate i
  constructor
  · linarith only [mul_pos (sub_pos.mpr h.2) (sub_pos.mpr lo)]
  · linarith only [mul_pos h.1 (sub_pos.mpr lo)]

/-- Below one, a first negative coefficient cannot be supplied from either side. -/
private theorem positive (i : ι) {x : ℝ} (lo : x < 1) :
    0 ≤ s.R i x ∧ 0 ≤ s.Q i x := by
  let bad := {z : ℝ | z < 1 ∧ ∃ j, s.R j z < 0 ∨ s.Q j z < 0}
  have fin : bad.Finite := s.finite.subset (by
    rintro z ⟨_, j, hj⟩
    exact ⟨j, hj.imp LT.lt.ne LT.lt.ne⟩)
  have empty : ¬bad.Nonempty := by
    intro hit
    obtain ⟨z, ⟨low, j, hj⟩, least⟩ := Set.exists_min_image bad id fin hit
    have prev (k : ι) {w : ℝ} (le : w < z) : 0 ≤ s.R k w ∧ 0 ≤ s.Q k w := by
      have ok : ¬(s.R k w < 0 ∨ s.Q k w < 0) :=
        fun neg => le.not_ge (least w ⟨le.trans low, k, neg⟩)
      exact ⟨not_lt.mp (mt Or.inl ok), not_lt.mp (mt Or.inr ok)⟩
    have upper (k : ι) : 0 ≤ s.R k z := by
      obtain ⟨y, eq⟩ := s.pull k z
      have h := s.rate k
      have before : y < z := by
        have one : y < 1 := by
          by_contra! big
          linarith only [eq, low, mul_le_mul_of_nonneg_left big h.1.le]
        exact (s.toward k one).1.trans_eq eq
      have m := s.signs k y
      rw [← eq, s.top]
      exact add_nonneg (mul_nonneg m.1.le (prev _ before).1)
        (mul_nonneg m.2.1 (prev _ (by linarith only [eq, h.2])).2)
    have lower : 0 ≤ s.Q j z := by
      rcases lt_trichotomy z 0 with neg | zero | pos
      · exact (s.start j z neg).2.ge
      · exact zero.symm ▸ (s.base j).le
      · obtain ⟨k, rfl⟩ := s.next.surjective j
        have m := s.signs k z
        rw [s.bottom]
        exact add_nonneg (mul_nonneg m.2.2.1 (upper _))
          (mul_nonneg m.2.2.2.le (prev _ (mul_lt_of_lt_one_left pos (s.rate k).2)).2)
    exact hj.elim (upper j).not_gt lower.not_gt
  exact ⟨not_lt.mp fun neg => empty ⟨x, lo, i, Or.inl neg⟩,
    not_lt.mp fun neg => empty ⟨x, lo, i, Or.inr neg⟩⟩

private theorem noEarlyTop (i : ι) {x : ℝ} (lo : x < 1) : s.R i x = 0 := by
  let occupied := {z : ℝ | z < 1 ∧ ∃ j, 0 < s.R j z}
  have fin : occupied.Finite := s.finite.subset (by
    rintro z ⟨_, j, live⟩
    exact ⟨j, Or.inl live.ne'⟩)
  refine le_antisymm (not_lt.mp ?_) (s.positive i lo).1
  intro live
  obtain ⟨z, ⟨before, j, pos⟩, last⟩ :=
    Set.exists_max_image occupied id fin ⟨x, lo, i, live⟩
  obtain ⟨k, rfl⟩ := s.next.surjective j
  have h := s.toward k before
  have m := s.signs k z
  refine h.1.not_ge (last _ ⟨h.2, k, ?_⟩)
  rw [s.top]
  exact add_pos_of_pos_of_nonneg (mul_pos m.1 pos) (mul_nonneg m.2.1
    (s.positive k (by linarith only [h.2, (s.rate k).2] : s.v k*z < 1)).2)

/-- No affine offset survives. -/
theorem noOffset (i : ι) : s.b i = 0 := by
  have hit := s.top i 0
  have below : 1 - s.v i + s.v i*0 < 1 := (s.toward i zero_lt_one).2
  have prod : s.b i * s.Q i 0 = 0 := by
    have gone := hit.symm.trans (s.noEarlyTop i below)
    simpa only [s.noEarlyTop (s.next i) zero_lt_one, mul_zero, zero_add] using gone
  exact (mul_eq_zero.mp prod).resolve_right (s.base i).ne'

private theorem lateTop (i : ι) {x : ℝ} (hi : 1 < x) : s.R i x = 0 := by
  let late := {z : ℝ | 1 < z ∧ ∃ j, s.R j z ≠ 0}
  have fin : late.Finite := s.finite.subset (by
    rintro z ⟨_, j, live⟩
    exact ⟨j, Or.inl live⟩)
  by_contra live
  obtain ⟨z, ⟨after, j, nz⟩, last⟩ :=
    Set.exists_max_image late id fin ⟨x, hi, i, live⟩
  obtain ⟨y, eq⟩ := s.pull j z
  have farther : z < y := by
    have one : 1 < y := by
      by_contra! small
      linarith only [eq, after, mul_le_mul_of_nonneg_left small (s.rate j).1.le]
    linarith only [eq, mul_pos (sub_pos.mpr (s.rate j).2) (sub_pos.mpr one)]
  refine farther.not_ge (last y ⟨after.trans farther, s.next j, ?_⟩)
  intro zero
  exact nz (by rw [← eq, s.top, zero, s.noOffset, mul_zero, zero_mul, add_zero])

/-- The upstream and downstream clocks carry the same single top exponent. -/
theorem topSupport (i : ι) {x : ℝ} (live : s.R i x ≠ 0) : x = 1 :=
  le_antisymm (not_lt.mp fun hi => live (s.lateTop i hi))
    (not_lt.mp fun lo => live (s.noEarlyTop i lo))

private theorem baseTop (i : ι) : 0 < s.R i 1 := by
  obtain ⟨x, h⟩ := s.live i
  exact (s.topSupport i h.ne') ▸ h

/-- The bottom row is constant. -/
theorem bottomSupport (i : ι) {x : ℝ} (live : s.Q i x ≠ 0) : x = 0 := by
  have nonneg : 0 ≤ x := not_lt.mp fun neg => live (s.start i x neg).2
  let active := {z : ℝ | 0 < z ∧ ∃ j, s.Q j z ≠ 0}
  have fin : active.Finite := s.finite.subset (by
    rintro z ⟨_, j, hx⟩
    exact ⟨j, Or.inr hx⟩)
  refine le_antisymm (not_lt.mp ?_) nonneg
  intro pos
  obtain ⟨z, ⟨above, j, nz⟩, last⟩ :=
    Set.exists_max_image active id fin ⟨x, pos, i, live⟩
  have farther : z < z / s.v j := (lt_div_iff₀ (s.rate j).1).mpr
    (mul_lt_of_lt_one_right above (s.rate j).2)
  refine farther.not_ge (last _ ⟨above.trans farther, s.next j, ?_⟩)
  rw [s.bottom, mul_div_cancel₀ _ (s.rate j).1.ne']
  by_cases one : z / s.v j = 1
  · have under : z < 1 := farther.trans_eq one
    have positive := lt_of_le_of_ne (s.positive j under).2 (Ne.symm nz)
    rw [one]
    exact (add_pos_of_nonneg_of_pos (mul_nonneg (s.signs j 1).2.2.1 (s.baseTop _).le)
      (mul_pos (s.signs j 1).2.2.2 positive)).ne'
  · have zero : s.R (s.next j) (z / s.v j) = 0 := by
      by_contra nonzero
      exact one (s.topSupport _ nonzero)
    rw [zero, mul_zero, zero_add]
    exact mul_ne_zero (s.signs _ _).2.2.2.ne' nz

/-- Convex bending is also impossible. -/
theorem noBend (i : ι) : s.c i = 0 := by
  have vanished (j : ι) {x : ℝ} (live : x ≠ 0) : s.Q j x = 0 := by
    by_contra nonzero
    exact live (s.bottomSupport j nonzero)
  have eq := s.bottom i 1
  have prod : s.c i * s.R (s.next i) 1 = 0 := by
    simpa only [mul_one, vanished _ one_ne_zero, vanished _ (s.rate i).1.ne', mul_zero,
      add_zero] using eq.symm
  exact (mul_eq_zero.mp prod).resolve_right (s.baseTop _).ne'

end Circuit

/-- The increasing concave exit and convex entrance, with two independent
runs of the clock taking x to x/4. -/
def exit (j k : ℕ) (x : ℚ) : ℚ :=
  let z := (1/4:ℚ)^j * (1 / (128 - 1024*x))
  (1/4:ℚ)^k * (z / (2 + 2*z))

private theorem scaleBounds {x : ℚ} (lo : 0 ≤ x) (hi : x ≤ 1/16) (j : ℕ) :
    1/2 ≤ 1 - 8*x + 8*(1/4:ℚ)^(j+5) ∧ 1 - 8*x + 8*(1/4:ℚ)^(j+5) ≤ 2 := by
  have down : (1/4:ℚ)^(j+5) ≤ (1/4)^5 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left _ _)
  exact ⟨by linarith only [hi, pow_pos (by norm_num : (0:ℚ) < 1/4) (j+5)],
    by linarith only [lo, down]⟩

private theorem bill {x : ℚ} (hi : x ≤ 1/16) (j k : ℕ) :
    exit j k x * (1 - 8*x + 8*(1/4:ℚ)^(j+5)) = (1/4:ℚ)^(j+k+4) := by
  have paid : 0 < 128 - 1024*x := by linarith only [hi]
  have pos := pow_pos (by norm_num : (0:ℚ) < 1/4) j
  have div : 0 < 2 + 2*((1/4:ℚ)^j * (1 / (128 - 1024*x))) :=
    add_pos (by norm_num) (mul_pos (by norm_num) (mul_pos pos (one_div_pos.mpr paid)))
  unfold exit
  rw [pow_add _ (j+k), pow_add _ j k, pow_add _ j 5]
  field_simp
  ring

private theorem compare {m n : ℕ} (lt : m < n) :
    4*(1/4:ℚ)^n ≤ (1/4)^m := by
  have step : (1/4:ℚ)^n ≤ (1/4)^(m+1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) lt
  have bound := step.trans_eq (pow_succ _ _)
  linarith only [bound]

/-- A final mark forces the input and the sum of the counts, even with no
intermediate test. -/
theorem read {x : ℚ} (lo : 0 ≤ x) (hi : x ≤ 1/16) (j k m : ℕ) :
    exit j k x = (1/4:ℚ)^m ↔ x = (1/4:ℚ)^(j+5) ∧ m = j+k+4 := by
  have bounds := scaleBounds lo hi j
  have h := bill hi j k
  constructor
  · intro exactHit
    have paid := (congrArg (· * (1 - 8*x + 8*(1/4:ℚ)^(j+5))) exactHit.symm).trans h
    have pos := pow_pos (by norm_num : (0:ℚ) < 1/4) m
    have same : m = j+k+4 := by
      rcases lt_trichotomy m (j+k+4) with lt | eq | gt
      · linarith only [mul_le_mul_of_nonneg_left bounds.1 pos.le, compare lt, paid, pos]
      · exact eq
      · linarith only [mul_le_mul_of_nonneg_left bounds.2 pos.le, compare gt, paid, pos]
    have factor : 1 - 8*x + 8*(1/4:ℚ)^(j+5) = 1 := by
      refine mul_left_cancel₀ pos.ne' ?_
      rw [paid, mul_one, same]
    exact ⟨by linarith only [factor], same⟩
  · rintro ⟨rfl, rfl⟩
    simpa only [sub_add_cancel, mul_one] using h

end MatrixMortality.ConvexClock
