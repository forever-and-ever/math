import MatrixMortality.RunRays

/-!
# Equal speed on a polynomial family of incidences
-/

namespace MatrixMortality.RunBarrier

open Polynomial
open scoped Matrix Polynomial

noncomputable section

variable {M : Sheet} {f g : ℤ[X]} {a b h : ℕ}

theorem Ray.lines (r : Ray f a) (s : Ray g b) (t : Meter M h) (hit : Hits M f g) :
    ∃ (v : Ink) (k : ℕ), (0 < h → v = 0) ∧
      red M 0 0 * scar a = (C v * X ^ k) * scar b ∧ red M 1 0 * scar a = 0 := by
  obtain ⟨v,eq,vanish⟩ := r.content s t hit
  obtain ⟨k,form⟩ := t.scalar hit
  rw [eq, map_mul, map_ofNat, mul_assoc] at form
  unfold Hits at hit
  have top : send M f 0 = C v * X ^ k * g := by
    rw [form, mul_comm _ (3 : ℤ[X]), mul_assoc] at hit
    exact mul_left_cancel₀ (by norm_num : (3 : ℤ[X]) ≠ 0) hit
  refine ⟨v,k,vanish,?_,?_⟩
  · rw [← r.send_tint, top, map_mul, map_mul, tint_const, map_pow, tint_X, s.mark]
  · rw [← r.send_tint, form, map_mul, tint_three, zero_mul]

theorem Ray.speed (r : Ray f a) (s : Ray g b) (pos : 0 < a)
    (t : Meter M h) (live : Upright M) (hit : Hits M f g) : a = b := by
  obtain ⟨v,k,vanish,top,last⟩ := r.lines s t hit
  have mark := (scar_width pos).1
  have killed := (mul_eq_zero.mp last).resolve_right mark
  have active : red M 0 0 ≠ 0 := by
    obtain ⟨i,hi⟩ := live
    fin_cases i
    · exact hi
    · exact (hi killed).elim
  have nz : v ≠ 0 := by
    intro eq
    exact mul_ne_zero active mark (by rw [top,eq,map_zero,zero_mul,zero_mul])
  have shrunk : h = 0 := Nat.eq_zero_of_not_pos (fun p => nz (vanish p))
  subst h
  obtain ⟨d,l,hd,det⟩ := t.volume
  have prod : red M 0 0 * red M 1 1 = C (d : Ink) * X ^ l := by
    have same := red_det M
    rw [Matrix.det_fin_two, killed, mul_zero, sub_zero, det, pow_zero, one_pow, one_mul,
      map_mul, tint_const, map_pow, tint_X] at same
    exact same
  have w := width_mul active (show red M 1 1 ≠ 0 by
    intro dead
    exact mul_ne_zero (C_ne_zero.mpr hd) (pow_ne_zero l X_ne_zero)
      (by rw [← prod, dead, mul_zero]))
  rw [prod, width_single hd] at w
  exact compare_scars pos active (width_single nz _) (by omega) top

/-- A run template with independent polynomial delays cannot change
the rate at which the register index grows. -/
theorem rigid (w : List Sheet) (well : ∀ M ∈ w, Stroke M)
    (r : Ray f a) (s : Ray g b) (pos : 0 < a) (hit : Hits w.prod f g) : a = b := by
  obtain ⟨j,k,N,scale,meter,live⟩ := normalize w well
  rw [scale] at hit
  exact r.speed s pos meter live (hit.cancel (pow_ne_zero _ (by norm_num)))

end

end MatrixMortality.RunBarrier
