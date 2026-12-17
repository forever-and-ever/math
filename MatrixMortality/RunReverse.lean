import MatrixMortality.RunSpeed

/-!
# Reversing the polynomial identity, including a constant input
-/

namespace MatrixMortality.RunBarrier

open Polynomial
open scoped Matrix Polynomial

noncomputable section

variable {M : Sheet} {h a b : ℕ} {f g : ℤ[X]}

theorem Meter.reverse (t : Meter M h) : Meter M.adjugate h := by
  obtain ⟨d,l,hd,vol⟩ := t.volume
  obtain ⟨K,frame⟩ := t.frame
  refine ⟨⟨d,l,hd,?_⟩, K.adjugate, ?_⟩
  · rw [Matrix.det_adjugate, Fintype.card_fin, show 2-1 = (1 : ℕ) by rfl, pow_one, vol]
  have pos (i j : Fin 2) := congrFun (congrFun frame i) j
  have p := pos 0 0
  have q := pos 0 1
  have r := pos 1 0
  have s := pos 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul] at p q r s
  simp [lattice] at p q r s
  rw [show atOne M.adjugate = (atOne M).adjugate from RingHom.map_adjugate _ M]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul] <;>
    simp [lattice, Matrix.adjugate_fin_two]
  · linear_combination 3*s
  · linear_combination q
  · linear_combination r
  · refine mul_right_cancel₀ (by decide : (3:ℤ) ≠ 0) ?_
    linear_combination p

theorem Stroke.reverse (a : Stroke M) : Stroke M.adjugate := by
  rcases a with t|⟨t,nz⟩
  · exact .inl t.reverse
  · refine .inr ⟨t.reverse, ?_⟩
    rw [show atOne M.adjugate = (atOne M).adjugate from RingHom.map_adjugate _ M]
    simpa [Matrix.adjugate_fin_two] using nz

theorem Hits.reverse (hit : Hits M f g) : Hits M.adjugate g f := by
  unfold Hits send at hit ⊢
  simp [Matrix.adjugate_fin_two]
  linear_combination -hit

theorem equal_speed (w : List Sheet) (well : ∀ M ∈ w, Stroke M)
    (r : Ray f a) (s : Ray g b) (hit : Hits w.prod f g) : a = b := by
  by_cases pos : 0 < a
  · exact rigid w well r s pos hit
  by_cases pos' : 0 < b
  · have rev (v : List Sheet) :
        (v.reverse.map Matrix.adjugate).prod = v.prod.adjugate := by
      induction v with
      | nil => simp
      | cons D v ih =>
        rw [List.reverse_cons, List.map_append, List.prod_append, ih, List.prod_cons,
          Matrix.adjugate_mul_distrib]
        simp
    refine (rigid (w.reverse.map Matrix.adjugate) ?_ s r pos' ?_).symm
    · intro N mem
      obtain ⟨D,inW,rfl⟩ := List.mem_map.mp mem
      exact (well D (List.mem_reverse.mp inW)).reverse
    · rw [rev]
      exact hit.reverse
  · omega

end

end MatrixMortality.RunBarrier
