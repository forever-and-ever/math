import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The golden rotation does not repeat a block of even counts

An itinerary in the unit interval over 2m rotation steps cannot be
replayed from a translate by 2(mα − k). Use the closest positive
and negative errors with denominators through m. One bounds the
translation from below; both bound the distance to a cut.
-/

namespace MatrixMortality.Squareless

noncomputable section

/-- The golden rotation. -/
def turn : ℝ := (Real.sqrt 5 - 1) / 2

theorem squeeze : 618 < 1000 * turn ∧ 1000 * turn < 619 := by
  have sq := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have pos := Real.sqrt_nonneg 5
  unfold turn
  constructor
  · nlinarith
  · nlinarith

private theorem golden : turn * turn = 1 - turn := by
  have sq := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold turn
  nlinarith

/-- The two neighbors of zero lie at distances u and v. -/
private structure Wedge (m p q : ℕ) (u v : ℝ) : Prop where
  left : 0 < p ∧ p ≤ m
  right : 0 < q ∧ q ≤ m
  above : ∃ a : ℤ, (p : ℝ) * turn - a = u
  below : ∃ b : ℤ, (b : ℝ) - q * turn = v
  area : p * v + q * u = 1
  positive : 0 < u ∧ 0 < v
  ratio : u * turn = v ∨ v * turn = u

variable {m p q : ℕ} {u v : ℝ}

private theorem drop (hu : 0 < u) (r : u * turn = v) :
    0 < u - v ∧ (u - v) = v * turn := by
  rw [← r]
  have small : turn < 1 := by linarith [squeeze.2]
  constructor
  · nlinarith
  · rw [mul_assoc, golden]
    ring

private theorem narrow (h : Wedge m p q u v) (room : p + q ≤ m) :
    (∃ w : ℝ, Wedge m (p + q) q w v) ∨ (∃ w : ℝ, Wedge m p (p + q) u w) := by
  obtain ⟨a, ha⟩ := h.above
  obtain ⟨b, hb⟩ := h.below
  rcases h.ratio with bigger | bigger
  · have step := drop h.positive.1 bigger
    refine Or.inl ⟨u - v, ⟨Nat.add_pos_left h.left.1 _, room⟩, h.right,
      ⟨a + b, ?_⟩, h.below, ?_, ⟨step.1, h.positive.2⟩, Or.inr step.2.symm⟩
    · push_cast
      linear_combination ha - hb
    · push_cast
      linear_combination h.area
  · have step := drop h.positive.2 bigger
    refine Or.inr ⟨v - u, h.left, ⟨Nat.add_pos_left h.left.1 _, room⟩,
      h.above, ⟨a + b, ?_⟩, ?_, ⟨h.positive.1, step.1⟩, Or.inl step.2.symm⟩
    · push_cast
      linear_combination hb - ha
    · push_cast
      linear_combination h.area

private theorem finish {p q : ℕ} {u v : ℝ} (h : Wedge m p q u v) :
    ∃ i j : ℕ, ∃ x y : ℝ, Wedge m i j x y ∧ m < i + j := by
  by_cases room : p + q ≤ m
  · rcases narrow h room with ⟨w, step⟩ | ⟨w, step⟩
    · exact finish step
    · exact finish step
  · exact ⟨p, q, u, v, h, Nat.lt_of_not_ge room⟩
termination_by 2 * m - (p + q)
decreasing_by
  · have right := h.right
    omega
  · have left := h.left
    omega

private theorem neighbors (hm : 0 < m) :
    ∃ i j : ℕ, ∃ x y : ℝ, Wedge m i j x y ∧ m < i + j := by
  have h : 0 < turn ∧ 0 < 1 - turn := by
    constructor
    · linarith [squeeze.1]
    · linarith [squeeze.2]
  have start : Wedge m 1 1 turn (1 - turn) :=
    ⟨⟨Nat.one_pos, hm⟩, ⟨Nat.one_pos, hm⟩,
      ⟨0, by simp⟩, ⟨1, by simp⟩, by simp, h, Or.inl golden⟩
  exact finish start

/-- A lattice point strictly between the two errors needs both generators. -/
private theorem nearest (h : Wedge m p q u v) (stop : m < p + q) (k : ℤ) :
    min u v ≤ |m * turn - k| := by
  by_contra! near
  obtain ⟨a, ha⟩ := h.above
  obtain ⟨b, hb⟩ := h.below
  have l : (p : ℝ) ≤ m := by exact_mod_cast h.left.2
  have r : (q : ℝ) ≤ m := by exact_mod_cast h.right.2
  have pl : 0 < (p : ℝ) := by exact_mod_cast h.left.1
  have pr : 0 < (q : ℝ) := by exact_mod_cast h.right.1
  let A : ℤ := m * b - q * k
  let B : ℤ := p * k - m * a
  have ac : (A : ℝ) = m * v + q * (m * turn - k) := by
    unfold A
    push_cast
    linear_combination (m : ℝ) * hb
  have bc : (B : ℝ) = m * u - p * (m * turn - k) := by
    unfold B
    push_cast
    linear_combination (m : ℝ) * ha
  have az : 0 < (A : ℝ) := by
    rw [ac]
    have low := (abs_lt.mp (lt_of_lt_of_le near (min_le_right _ _))).1
    nlinarith [mul_le_mul_of_nonneg_right r h.positive.2.le]
  have bz : 0 < (B : ℝ) := by
    rw [bc]
    have high := (abs_lt.mp (lt_of_lt_of_le near (min_le_left _ _))).2
    nlinarith [mul_le_mul_of_nonneg_right l h.positive.1.le]
  have a1 : (1 : ℝ) ≤ A := by
    have : 0 < A := by exact_mod_cast az
    exact_mod_cast (show 1 ≤ A by omega)
  have b1 : (1 : ℝ) ≤ B := by
    have : 0 < B := by exact_mod_cast bz
    exact_mod_cast (show 1 ≤ B by omega)
  have eq : p * (A : ℝ) + q * B = m := by
    rw [ac, bc]
    linear_combination (m : ℝ) * h.area
  have gap : (m : ℝ) < p + q := by exact_mod_cast stop
  nlinarith [mul_le_mul_of_nonneg_left a1 pl.le, mul_le_mul_of_nonneg_left b1 pr.le]

theorem irrational (hm : 0 < m) (k : ℤ) : (m : ℝ) * turn ≠ k := by
  obtain ⟨i, j, x, y, h, stop⟩ := neighbors hm
  exact sub_ne_zero.mp (abs_pos.mp ((lt_min h.positive.1 h.positive.2).trans_le
    (nearest h stop k)))

private theorem bothSmall (h : Wedge m p q u v) (stop : m < p + q) (k : ℤ) :
    max u v < |2 * ((m : ℝ) * turn - k)| := by
  have gt : 1 < 2 * turn := by linarith [squeeze.1]
  have lt : turn < 1 := by linarith [squeeze.2]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (nearest h stop k) (by norm_num) :
    2 * min u v ≤ _)
  rcases h.ratio with bigger | bigger
  · have lt' : v < u := by nlinarith [h.positive.1]
    rw [max_eq_left lt'.le, min_eq_right lt'.le]
    nlinarith [h.positive.1]
  · have lt' : u < v := by nlinarith [h.positive.2]
    rw [max_eq_right lt'.le, min_eq_left lt'.le]
    nlinarith [h.positive.2]

/-- Two points follow the same sides of the cut at all 2m positions.
The displacement is measured on the line, not modulo one. -/
def Match (x y : ℝ) (m : ℕ) : Prop :=
  ∀ i : ℕ, i < 2 * m → ∃ j : ℤ,
    x + i * turn - j ∈ Set.Ico (0 : ℝ) 1 ∧ y + i * turn - j ∈ Set.Ico (0 : ℝ) 1

private theorem sameLift {a b : ℝ} {k : ℤ}
    (ha : 0 ≤ a) (hb : b < 1) (small : a < 1) (pos : 0 ≤ b)
    (eq : a - b = k) : a = b := by
  have left : (0 : ℤ) - 1 < k := by
    exact_mod_cast (show (0 : ℝ) - 1 < k by linarith)
  have right : (k : ℝ) < 1 := by linarith
  have hi : k < 1 := by exact_mod_cast right
  have zero : k = 0 := by omega
  exact sub_eq_zero.mp (by simp [eq, zero])

/-- In a common interval of width d, any forward neighbor step of
size at most 1−d has to go to a strictly larger point. -/
private theorem wrap {x : ℝ} {i j : ℕ} {a b c : ℤ} {t : ℝ}
    (source : 0 ≤ x + i * turn - a) (margin : x + i * turn - a + t < 1)
    (target : x + j * turn - b ∈ Set.Ico (0 : ℝ) 1)
    (jump : (j : ℝ) * turn - i * turn - c = t) (ht : 0 < t) :
    x + i * turn - a < x + j * turn - b := by
  have eq : x + i * turn - a + t = x + j * turn - b := by
    refine sameLift (k := b - a - c) (by linarith) target.2 margin target.1 ?_
    push_cast
    linarith
  linarith

private theorem miss {x y : ℝ} (hm : 0 < m) (k : ℤ) (path : Match x y m)
    (span : y - x = |2 * (m * turn - k)|) : False := by
  obtain ⟨i, j, s, t, h, stop⟩ := neighbors hm
  have width := bothSmall h stop k
  have top : i + j ≤ 2 * m := by
    have l := h.left
    have r := h.right
    omega
  unfold Match at path
  choose! f hf using path
  let ht (n : ℕ) := x + n * turn - f n
  have nz : (Finset.range (i + j)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.add_pos_left h.left.1 _)⟩
  obtain ⟨n, hn, peak⟩ := Finset.exists_max_image _ ht nz
  have hn' := Finset.mem_range.mp hn
  obtain ⟨here, there⟩ := hf n (hn'.trans_le top)
  by_cases lt : n < j
  · have ok : n + i < i + j := by omega
    obtain ⟨a, ha⟩ := h.above
    have jump : ((n + i : ℕ) : ℝ) * turn - n * turn - a = s := by
      push_cast
      linear_combination ha
    exact (peak _ (Finset.mem_range.mpr ok)).not_gt
      (wrap here.1 (by linarith [there.2, le_max_left s t])
        (hf _ (ok.trans_le top)).1 jump h.positive.1)
  · have le := Nat.le_of_not_gt lt
    have ok : n - j < i + j := by omega
    obtain ⟨b, hb⟩ := h.below
    have jump : ((n - j : ℕ) : ℝ) * turn - n * turn - (-b : ℤ) = t := by
      rw [Nat.cast_sub le, Int.cast_neg]
      linear_combination hb
    exact (peak _ (Finset.mem_range.mpr ok)).not_gt
      (wrap here.1 (by linarith [there.2, le_max_right s t])
        (hf _ (ok.trans_le top)).1 jump h.positive.2)

/-- A replay with both rotation time and winding even is impossible. -/
theorem clash {x y : ℝ} (hm : 0 < m) (k : ℤ) (path : Match x y m)
    (step : y - x = 2 * (m * turn - k)) : False := by
  rcases le_total x y with up | down
  · exact miss hm k path (by rw [← step, abs_of_nonneg (sub_nonneg.mpr up)])
  · have rev : Match y x m := by
      intro i hi
      obtain ⟨j, l, r⟩ := path i hi
      exact ⟨j, r, l⟩
    exact miss hm k rev (by rw [← step, abs_of_nonpos (sub_nonpos.mpr down)]; ring)

end

end MatrixMortality.Squareless
