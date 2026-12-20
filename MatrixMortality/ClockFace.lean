import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Crossed clocks: the two projectivities

The source is 1. A false bit is the first matrix. Products, and thus
prefixes, are in matrix order. We use a different chart for the counts:
the source lies at infinity in that chart.
-/

namespace MatrixMortality.Crossed

/-- Ratio of the two primes. -/
def rate : ℚ := 31/19

/-- Separation of the zero and pole of the chart. -/
def tri (r : ℚ) := 1+r+r^2

/-- Common denominator of the two affine slopes. -/
def span (r : ℚ) := tri r+r^3

/-- First projectivity on the positive half-line. -/
def lead (r x : ℚ) := (1+r)/(1+r*(1+r^2)*x)

/-- Second projectivity on the positive half-line. -/
def turn (r x : ℚ) := (r^2*x+1+r)/((1+r^2)*x)

/-- Image of the source. -/
def orbit (r : ℚ) : List Bool → ℚ
  | [] => 1
  | false :: w => lead r (orbit r w)
  | true :: w => turn r (orbit r w)

/-- Finite address in the second chart. -/
def Reads (r : ℚ) (w : List Bool) (z : ℚ) : Prop :=
  (z+r^2)*orbit r w = z-(1+r)

variable {r x z : ℚ} {w : List Bool}

theorem orbit_pos (hr : 0 < r) (w : List Bool) : 0 < orbit r w := by
  induction w with
  | nil => exact one_pos
  | cons a w ih =>
    cases a <;> simp only [orbit, lead, turn] <;> positivity

theorem Reads.finite (hr : 0 < r) (h : Reads r w z) : orbit r w ≠ 1 := by
  intro hx
  have eq := h
  rw [Reads, hx] at eq
  nlinarith

/-- The second observer exchanges bits and inverts the prime ratio. -/
def dual (w : List Bool) := w.map (!·)

theorem dual_dual (w : List Bool) : dual (dual w) = w := by
  simp [dual, List.map_map, Function.comp_def]

private theorem conjugacy (w : List Bool) :
    ((rate^2-rate+1)*orbit rate w+rate-1)*orbit rate⁻¹ (dual w) =
      rate*(rate-1)*orbit rate w+rate := by
  induction w with
  | nil => norm_num [dual, orbit, rate]
  | cons a w ih =>
    have px := orbit_pos (r := rate) (by norm_num [rate]) w
    have py := orbit_pos (r := rate⁻¹) (by norm_num [rate]) (dual w)
    cases a <;> simp only [dual, List.map_cons, Bool.not_true, Bool.not_false, orbit] <;>
      generalize orbit rate w = x at px ih ⊢
    · change ((rate^2-rate+1)*lead rate x+rate-1)*turn rate⁻¹ (orbit rate⁻¹ (dual w)) = _
      generalize orbit rate⁻¹ (dual w) = y at py ih ⊢
      unfold lead turn
      norm_num [rate] at ih ⊢
      field_simp
      linarith only [ih]
    · change ((rate^2-rate+1)*turn rate x+rate-1)*lead rate⁻¹ (orbit rate⁻¹ (dual w)) = _
      generalize orbit rate⁻¹ (dual w) = y at py ih ⊢
      unfold lead turn
      norm_num [rate] at ih ⊢
      field_simp
      linarith only [ih]

theorem Reads.dual_view (h : Reads rate w z) : Reads rate⁻¹ (dual w) (1-z) := by
  have hxy := conjugacy w
  have hx := h.finite (by norm_num [rate])
  unfold Reads at h ⊢
  generalize orbit rate w = x at hx hxy h
  generalize orbit rate⁻¹ (dual w) = y at hxy ⊢
  apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
  unfold rate at hxy h ⊢
  linear_combination (norm := ring) (1911 / 961)*hxy + (1-y)*h

/-- Inverse first block. -/
def ash (t : ℚ) := 1-rate^2/span rate*t

/-- Inverse second block. -/
def birch (t : ℚ) := -(rate/span rate)*(t-1)

theorem ash_iff :
    Reads rate (false :: false :: true :: w) z ↔ Reads rate w (ash z) := by
  have px := orbit_pos (r := rate) (by norm_num [rate]) w
  simp only [Reads, orbit, lead, turn, ash]
  generalize orbit rate w = x at px ⊢
  norm_num [rate, span, tri]
  constructor
  · intro h
    field_simp at h ⊢
    linarith only [h]
  · intro h
    field_simp at h ⊢
    linarith only [h]

theorem birch_iff :
    Reads rate (true :: true :: false :: w) z ↔ Reads rate w (birch z) := by
  have px := orbit_pos (r := rate) (by norm_num [rate]) w
  simp only [Reads, orbit, lead, turn, birch]
  generalize orbit rate w = x at px ⊢
  norm_num [rate, span, tri]
  constructor
  · intro h
    field_simp at h ⊢
    linarith only [h]
  · intro h
    field_simp at h ⊢
    linarith only [h]

/-- Homogeneous address. Zero denominator and nonzero numerator mean the source. -/
def Lands (w : List Bool) (y d : ℚ) : Prop :=
  (y+rate^2*d)*orbit rate w = y-(1+rate)*d

/-- The terminal reciprocal, scaled to include both poles. -/
def Gate (c : Bool) (t : ℚ) (w : List Bool) : Prop :=
  if c then Lands w ((1+rate)*t-tri rate^2/rate) t
  else Lands w (tri rate^2/rate^3-(1-t)/rate) (1-t)

theorem gate_left :
    Reads rate (false :: true :: w) (x+span rate^1/rate^2) ↔ Gate false x w := by
  have px := orbit_pos (r := rate) (by norm_num [rate]) w
  simp only [Reads, orbit, lead, turn, Gate, Lands]
  generalize orbit rate w = y at px ⊢
  norm_num [rate, span, tri]
  constructor
  · intro h
    field_simp at h ⊢
    linarith only [h]
  · intro h
    field_simp at h ⊢
    linarith only [h]

theorem gate_right :
    Reads rate (true :: false :: w) (x+-(span rate^1/rate^1)) ↔ Gate true x w := by
  have px := orbit_pos (r := rate) (by norm_num [rate]) w
  simp only [Reads, orbit, lead, turn, Gate, Lands]
  generalize orbit rate w = y at px ⊢
  norm_num [rate, span, tri]
  constructor
  · intro h
    field_simp at h ⊢
    linarith only [h]
  · intro h
    field_simp at h ⊢
    linarith only [h]

theorem mirror_source (h : orbit rate w = 1) : orbit rate⁻¹ (dual w) = 1 := by
  have hxy := conjugacy w
  rw [h] at hxy
  norm_num [rate] at hxy ⊢
  exact hxy

theorem returns_left : orbit rate (false :: false :: true :: w) = 1 ↔ orbit rate w = 1 := by
  have px := orbit_pos (r := rate) (by norm_num [rate]) w
  simp only [orbit, lead, turn]
  generalize orbit rate w = x at px ⊢
  norm_num [rate]
  constructor
  · intro h
    field_simp at h ⊢
    linarith only [h]
  · intro h
    field_simp at h ⊢
    linarith only [h]

theorem returns_right : orbit rate (true :: true :: false :: w) = 1 ↔ orbit rate w = 1 := by
  have px := orbit_pos (r := rate) (by norm_num [rate]) w
  simp only [orbit, lead, turn]
  generalize orbit rate w = x at px ⊢
  norm_num [rate]
  constructor
  · intro h
    field_simp at h ⊢
    linarith only [h]
  · intro h
    field_simp at h ⊢
    linarith only [h]

end MatrixMortality.Crossed
