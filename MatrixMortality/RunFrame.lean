import MatrixMortality.RunKernel

/-!
# The first departure and a primitive product
-/

namespace MatrixMortality.RunBarrier

open Polynomial
open scoped Matrix Polynomial

noncomputable section

variable {M D N : Sheet} {h g : ℕ}

theorem Meter.inlet (a : Meter M h) :
    ((3 : ℤ) ^ h ∣ atOne M 0 0) ∧ (3 ^ (h+1) ∣ atOne M 0 1) ∧
      (3 ^ h ∣ atOne M 1 1) := by
  obtain ⟨K, eq⟩ := a.frame
  have cell (i j : Fin 2) := congrFun (congrFun eq i) j
  have top := cell 0 0
  have right := cell 0 1
  have last := cell 1 1
  simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul] at top right last
  simp [lattice] at top right last
  refine ⟨⟨K 0 0, ?_⟩, ⟨K 0 1, ?_⟩, K 1 1, last⟩
  · refine mul_right_cancel₀ (by decide : (3 : ℤ) ≠ 0) ?_
    rw [top]
    ring
  · rw [right, pow_succ, mul_assoc]

theorem cast_vanish {z : ℤ} (h : 3 ∣ z) : (z : Ink) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h

theorem Meter.corner (a : Meter M 0) : (atOne M 0 0 : Ink) ≠ 0 := by
  obtain ⟨d,i,hd,vol⟩ := a.volume
  have det : (atOne M).det = d := by
    change ((evalRingHom (1 : ℤ)).mapMatrix M).det = _
    rw [← RingHom.map_det,vol]
    change eval 1 _ = _
    simp
  have side := cast_vanish (by simpa using a.inlet.2.1 : 3 ∣ atOne M 0 1)
  intro kill
  apply hd
  rw [← det, Matrix.det_fin_two]
  simp [kill, side]

theorem Meter.depart (a : Meter M 0) (b : Meter D 1)
    (nz : (atOne D 1 0 : Ink) ≠ 0) : Upright (D * M) := by
  have side := cast_vanish (by simpa using b.inlet.2.2 : 3 ∣ atOne D 1 1)
  have ne : (atOne (D * M) 1 0 : Ink) ≠ 0 := by
    rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simpa only [Int.cast_add, Int.cast_mul, side, zero_mul, add_zero] using mul_ne_zero nz a.corner
  refine ⟨1, fun eq => ne ?_⟩
  rw [atOne_cell, ← tint_atOne, ← red_cell, eq, eval_zero]

theorem Meter.extend (a : Meter M h) (safe : Upright M) (step : Stroke D) :
    ∃ (j g : ℕ) (N : Sheet), D*M = ((3 : ℤ[X]) ^ j) • N ∧ Meter N g ∧ Upright N := by
  obtain ⟨k, b, law⟩ : ∃ k : ℕ, Meter D k ∧
      (k = 0 ∨ (k = 1 ∧ (atOne D 1 0 : Ink) ≠ 0)) := by
    rcases step with normal|⟨jump,nz⟩
    · exact ⟨0, normal, .inl rfl⟩
    · exact ⟨1, jump, .inr ⟨rfl,nz⟩⟩
  obtain ⟨j,g,N,total,eq,out,live⟩ := (b.mul a).primitive
  refine ⟨j,g,N,eq,out,?_⟩
  by_cases base : g = 0
  · subst g
    exact out.upright
  by_cases prev : h = 0
  · subst h
    rcases law with rfl|⟨rfl,nz⟩
    · omega
    have : j = 0 := by omega
    subst j
    rw [pow_zero, one_smul] at eq
    exact eq ▸ a.depart b nz
  · exact a.propagate (by omega) safe eq (by omega) live

/-- All factors are written in product order. -/
theorem normalize (w : List Sheet) (ok : ∀ M ∈ w, Stroke M) :
    ∃ (j h : ℕ) (N : Sheet), w.prod = ((3 : ℤ[X]) ^ j) • N ∧ Meter N h ∧ Upright N := by
  induction w with
  | nil => exact ⟨0,0,1,by simp,.start,Meter.start.upright⟩
  | cons D w ih =>
    obtain ⟨k,h,M,eq,a,live⟩ := ih fun L inW => ok L (.tail _ inW)
    obtain ⟨j,g,N,split,b,safe⟩ := a.extend live (ok D (.head _))
    refine ⟨k+j,g,N,?_,b,safe⟩
    rw [List.prod_cons, eq, Matrix.mul_smul, split, smul_smul, pow_add]

end

end MatrixMortality.RunBarrier
