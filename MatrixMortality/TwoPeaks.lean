import Mathlib.Data.Real.Basic
import MatrixMortality.SharedCut

/-!
# Two peaks in a tree

A lift of a shortcut can finish at a translate of the desired
endpoint. If the translations commute and both shortcuts miss
both peaks, one translation must be short. For the application to orders
two and three we also record the gain of a change of turn.
-/

namespace MatrixMortality.TwoPeaks

open SharedCut

variable {G : Type*} [Group G]

/-- A left invariant tree distance. -/
structure Tree (d : G → G → ℕ) : Prop where
  refl : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  four : ∀ x y z w, d x y + d z w ≤ max (d x z + d y w) (d x w + d y z)
  shift : ∀ g x y, d (g*x) (g*y) = d x y

variable {d : G → G → ℕ} {L : ℕ} {S : Set G}

/-- A chain from z avoiding a cut towards s stays strictly on the z side. -/
private theorem shadow (T : Tree d) {z a s u : G}
    (walk : Chain d L S z a) (cut : d z u + d u s = d z s)
    (miss : ∀ v ∈ S, L < d u v) :
    d z a + 2 * d u s < d z s + d s a := by
  have off : d z u + d u a ≠ d z a := by
    intro hit
    obtain ⟨v, low, near⟩ := meet d L T.refl T.symm T.four walk hit
    exact (miss v low).not_ge near
  have fork := T.four z s u a
  rw [T.symm s u] at fork
  have detour := T.tri z u a
  omega

/-- For commuting translations the two diagonals of their
parallelogram cannot both be long in a tree. -/
private theorem diagonals (T : Tree d) {g h : G} (comm : Commute g h) :
    d g⁻¹ h⁻¹ + d g h⁻¹ ≤ 2 * max (d 1 g⁻¹) (d 1 h⁻¹) := by
  have diag := T.four g⁻¹ h⁻¹ 1 (g⁻¹*h⁻¹)
  have first := T.shift g⁻¹ 1 h⁻¹
  have second := T.shift h⁻¹ 1 g⁻¹
  have cross := T.shift g⁻¹ g h⁻¹
  rw [mul_one] at first
  rw [mul_one, comm.symm.inv_left.inv_right.eq] at second
  rw [inv_mul_cancel] at cross
  rw [cross, first, second, T.symm g⁻¹ 1, T.symm h⁻¹ 1] at diag
  omega

/-- Put the root between the endpoints z and t, and put one cut
on each arm. The two walks have lifts to g*z and h*t. Read them
back from z and t after translation, and also read the first
one in the original coordinates. Avoiding both cut balls with
all three readings forces a small displacement. -/
theorem blockade (T : Tree d) {z t u v g h : G}
    (apart : d z 1 + d 1 t = d z t)
    (left : d z u + d u 1 = d z 1) (right : d t v + d v 1 = d t 1)
    (first : Chain d L S z g⁻¹) (second : Chain d L S t h⁻¹)
    (out : Chain d L S 1 (g*z)) (comm : Commute g h)
    (high : ∀ x ∈ S, L < d u x) (tall : ∀ x ∈ S, L < d v x) :
    g ≠ 1 ∧ h ≠ 1 ∧ min (d 1 g⁻¹) (d 1 h⁻¹) < d 1 z + d 1 v := by
  have a := shadow T first left high
  have b := shadow T second right tall
  refine ⟨?_, ?_, ?_⟩
  · intro same
    rw [same, inv_one, T.refl] at a
    omega
  · intro same
    rw [same, inv_one, T.refl] at b
    omega
  have oppose : d 1 g⁻¹ + d 1 h⁻¹ ≤ d g⁻¹ h⁻¹ := by
    have across : d z 1 + d 1 h⁻¹ ≤ d z h⁻¹ := by
      have fork := T.four z t 1 h⁻¹
      rw [T.symm t 1] at fork b
      omega
    have fork := T.four z h⁻¹ 1 g⁻¹
    rw [T.symm h⁻¹ 1, T.symm h⁻¹ g⁻¹] at fork
    omega
  have rev : d 1 v + d v t = d 1 t := by
    rw [T.symm 1 v, T.symm v t, T.symm 1 t, add_comm]
    exact right
  have away := shadow T out rev tall
  have turn := T.four t (g*z) 1 h⁻¹
  rw [T.symm (g*z) 1, T.symm (g*z) h⁻¹] at turn
  have near := T.tri h⁻¹ g (g*z)
  have far := T.tri 1 (g*z) g
  have step := T.shift g 1 z
  have size := T.shift g 1 g⁻¹
  rw [mul_one] at step
  rw [mul_one, mul_inv_cancel, T.symm g 1] at size
  rw [T.symm h⁻¹ g, step] at near
  rw [T.symm (g*z) g, step] at far
  have bound := diagonals T comm
  rw [T.symm t 1] at b turn right
  rw [T.symm v t] at away
  rw [T.symm v 1] at b right
  omega

section Turns

variable {u v c r l x y : ℝ}

/-- Write y in the sign of the incoming turn. The next first
coordinate gains at least l. Switching the sign for the next
turn gains a further 2c² on this pair of steps. -/
theorem turn (rate : l = u - c*r) (edge : l*r = c + v*r)
    (gain : 0 ≤ l) (slope : 0 ≤ r) (pos : 0 ≤ c) (base : 0 ≤ v)
    (forward : 0 ≤ x) (inside : |y| ≤ r*x) :
    let a := u*x - c*y
    let b := c*x + v*y
    l*x ≤ a ∧ |b| ≤ r*a ∧ (l^2 + 2*c^2)*x ≤ u*a + c*b := by
  intro a b
  have step : l*x ≤ a := by
    have cost := mul_le_mul_of_nonneg_left (le_trans (le_abs_self y) inside) pos
    rw [rate]
    unfold a
    linarith only [cost]
  have budget : c*x + v*(r*x) ≤ r*a := by
    rw [← mul_assoc v, ← add_mul, ← edge, mul_comm l, mul_assoc]
    exact mul_le_mul_of_nonneg_left step slope
  have vertical := mul_le_mul_of_nonneg_left (abs_le.mp inside).2 base
  have return_cost := mul_le_mul_of_nonneg_left (abs_le.mp inside).1 base
  have reserve : 2*c*x ≤ r*a + b := by
    unfold b
    linarith only [budget, return_cost]
  have in_cone : |b| ≤ r*a := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [reserve, mul_nonneg pos forward]
    · unfold b
      linarith only [budget, vertical]
  refine ⟨step, in_cone, ?_⟩
  calc
    _ ≤ l*a + c*(r*a + b) := by
      linarith only [mul_le_mul_of_nonneg_left step gain, mul_le_mul_of_nonneg_left reserve pos]
    _ = u*a + c*b := by
      rw [rate]
      ring

end Turns

end MatrixMortality.TwoPeaks
