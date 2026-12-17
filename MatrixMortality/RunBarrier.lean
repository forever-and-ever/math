import Mathlib.Algebra.Polynomial.Roots
import MatrixMortality.RunScore
import MatrixMortality.RunReverse

/-!
# No register rescaling by a fixed list of powered blocks
-/

namespace MatrixMortality.RunBarrier

open Polynomial
open scoped Matrix Polynomial

noncomputable section

namespace Pair

/-- The given spelling carries one register line to the other. -/
def Joins (w : List Bool) (n m : ℕ) : Prop :=
  ∃ d e : ℤ, d ≠ 0 ∧ e ≠ 0 ∧ d • (spell w *ᵥ port n) = e • port m

theorem free (n m : ℕ) : ∃ w, Joins w n m := by
  obtain ⟨w,d,nz,hw⟩ := all n m
  exact ⟨w,1,d,one_ne_zero,nz,by rw [one_smul]; exact hw⟩

private theorem lens_injective : Function.Injective lens.mulVec := by
  intro v w eq
  have same := congrArg lens.adjugate.mulVec eq
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at same
  exact funext fun i => mul_left_cancel₀ (by decide : lens.det ≠ 0) (congrFun same i)

private theorem lens_hit {w : List Cue} {n m t : ℕ} (join : Joins (score w t) n m) :
    ∃ d e : ℤ, d ≠ 0 ∧
      d • (project t (book w) *ᵥ ![load n - 193,3]) = e • ![load m - 193,3] := by
  obtain ⟨a,b,_,nb,form⟩ := realize w t
  obtain ⟨d,e,nd,_,eq⟩ := join
  refine ⟨d*b,a*e,mul_ne_zero nd nb,lens_injective ?_⟩
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, lens_port, Matrix.mulVec_mulVec,
    ← smul_smul, ← Matrix.smul_mulVec, ← form, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    lens_port, smul_comm d a, eq, smul_smul]

private theorem eval_send (w : List Cue) (n r t : ℕ) (i : Fin 2) :
    eval (turn t) (send (book w) (stripe n r) i) =
      (project t (book w) *ᵥ ![load (n+r*t) - 193,3]) i := by
  simp [send, Matrix.mulVec, dotProduct, Fin.sum_univ_two, stripe_read, project_cell]

private theorem sampled {w : List Cue} {n m a b t : ℕ}
    (join : Joins (score w t) (n+a*t) (m+b*t)) :
    eval (turn t) (send (book w) (stripe n a) 0 * 3) =
      eval (turn t) (send (book w) (stripe n a) 1 * stripe m b) := by
  obtain ⟨d,e,nd,eq⟩ := lens_hit join
  rw [eval_mul, eval_mul, eval_send, eval_send, stripe_read,
    show eval (turn t) 3 = 3 by simp]
  refine mul_left_cancel₀ nd ?_
  rw [← mul_assoc, ← mul_assoc]
  have first := congrFun eq 0
  have last := congrFun eq 1
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at first last
  rw [first, last]
  ring

theorem turn_injective : Function.Injective turn := by
  intro i j eq
  have same := congrArg Int.natAbs eq
  rw [turn, turn, Int.natAbs_pow, Int.natAbs_pow] at same
  exact Nat.pow_right_injective (by decide : 2 ≤ (-2 : ℤ).natAbs) same

/-- Even on an infinite subsequence of times, the source and target
speeds agree. The program may contain both fixed letters anywhere. -/
theorem obstruction (w : List Cue) (n m a b : ℕ)
    (often : Set.Infinite {t | Joins (score w t) (n+a*t) (m+b*t)}) : a = b := by
  have hit : Hits (book w) (stripe n a) (stripe m b) := by
    refine eq_of_infinite_eval_eq _ _ ((often.image turn_injective.injOn).mono ?_)
    rintro _ ⟨t,join,rfl⟩
    exact sampled join
  have ok : ∀ M ∈ w.map Cue.toSheet, Stroke M := by
    intro M mem
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
    exact u.check
  have eq := equal_speed _ ok (stripe_ray n a) (stripe_ray m b) hit
  omega

end Pair

end

end MatrixMortality.RunBarrier
