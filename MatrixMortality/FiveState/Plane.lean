import MatrixMortality.FiveState.Tag
import MatrixMortality.Plane

/-!
# The plane between zero waits

A passage through a word of positive waits acts on a plane. Its determinant
is a nonzero place ratio times the scalar tag test. All nonsolutions are
therefore harmless for soundness, whatever their projective action.
-/

namespace MatrixMortality.FiveState

open scoped Matrix

namespace Radix

variable (c : Radix)

/-- The involution induced by an empty passage between cuts. -/
def turn : Plane := !![-c.r, c.r - 1; c.r / c.s, c.r]

/-- Scalar in the square of the turn. -/
def norm : ℚ := c.r^2 + (c.r-1) * (c.r/c.s)

theorem norm_pos : 0 < c.norm := by
  have hp : (1 : ℚ) < c.p := by exact_mod_cast c.p_pos
  have hs : (1 : ℚ) ≤ c.s := by exact_mod_cast c.s_pos
  have hq := c.qQ
  have next : (c.q : ℚ) = c.p + 1 := by exact_mod_cast c.next.symm
  have pos : 0 < c.r + (c.r - 1) / c.s := by
    have := c.sQ
    unfold r
    field_simp
    nlinarith
  have form : c.norm = c.r * (c.r + (c.r - 1) / c.s) := by unfold norm; ring
  rw [form]
  exact mul_pos c.r_pos pos

theorem turn_sq : c.turn * c.turn = c.norm • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turn, norm, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem turn_unit : IsUnit c.turn := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have det : c.turn.det = -c.norm := by
    simp [turn, Matrix.det_fin_two, norm]
    ring
  rw [det]
  exact neg_ne_zero.mpr c.norm_pos.ne'

/-- Matrix after multiplying through by the input place. -/
def passage (a H ρ : ℚ) : Plane :=
  !![1 - a + ρ*H, c.D*ρ*H; -(1-ρ) / c.D, ρ]

/-- A word of data waits, before the turn on its left. -/
def action (body : List TagLetter) (w : List ℕ) : Plane :=
  let t := stream body w
  c.passage (c.input w) (c.bill t) (c.R^w.length / c.r^t.length)

/-- Generators for the second compression. List entries count pulses after the first one. -/
def moves (body : List TagLetter) (w : List ℕ) : Plane :=
  c.turn * c.action body (w.map Nat.succ)

theorem action_det (body : List TagLetter) (w : List ℕ) :
    (c.action body w).det = c.R^w.length / c.r^(stream body w).length *
      (1 - c.input w + c.bill (stream body w)) := by
  have := c.dQ
  simp [action, passage, Matrix.det_fin_two]
  field_simp
  ring

theorem hit_of_mortal {body : List TagLetter} (h : IsMortal (c.moves body)) :
    ∃ w, c.Hit body w := by
  by_contra! none
  refine not_isMortal_of_forall_isUnit _ (fun v => c.turn_unit.mul ?_) h
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, action_det]
  have sep : c.input (v.map Nat.succ) ≠ 1 + c.bill (stream body (v.map Nat.succ)) := none _
  exact mul_ne_zero (div_ne_zero (pow_ne_zero _ c.R_pos.ne') (pow_ne_zero _ c.r_pos.ne'))
    (by intro eq; exact sep (by linarith))

theorem plays_turn (body : List TagLetter) : Plays (c.moves body) c.turn := by
  have empty : c.action body [] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [action, passage, input, charge, stream, bill, letters, RationalBlock.value]
  simpa only [moves, List.map_nil, empty, Matrix.mul_one] using
    (Plays.letter (f := c.moves body) [])

theorem plays_action (body : List TagLetter) (w : List ℕ) (pos : ∀ n ∈ w, 0 < n) :
    Plays (c.moves body) (c.action body w) := by
  have restore : (w.map Nat.pred).map Nat.succ = w := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id) fun n hn => Nat.succ_pred_eq_of_pos (pos _ hn)).trans
      (List.map_id w)
  have paired := (c.plays_turn body).mul (Plays.letter (f := c.moves body) (w.map Nat.pred))
  rw [moves, restore, ← Matrix.mul_assoc, c.turn_sq, Matrix.smul_mul, Matrix.one_mul] at paired
  exact paired.cancel c.norm_pos.ne'

end Radix
end MatrixMortality.FiveState
