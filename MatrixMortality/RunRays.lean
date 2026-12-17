import MatrixMortality.RunFrame
import MatrixMortality.RunWidth

/-!
# Comparing the polynomial scales of two projective columns
-/

namespace MatrixMortality.RunBarrier

open Polynomial
open scoped Matrix Polynomial

noncomputable section

variable {M : Sheet} {f g : ℤ[X]} {a b h : ℕ}

/-- Column (f,3). At one it has common content three and its first
entry contains no second factor of three. -/
structure Ray (f : ℤ[X]) (a : ℕ) : Prop where
  mark : tint f = scar a
  notch : ∃ k : ℤ, eval 1 f = 3*k ∧ (k : Ink) ≠ 0

/-- One entry of the image of the column (f,3). -/
def send (M : Sheet) (f : ℤ[X]) (i : Fin 2) := M i 0 * f + M i 1 * 3

/-- Vanishing determinant with the target column (g,3). -/
def Hits (M : Sheet) (f g : ℤ[X]) : Prop := send M f 0 * 3 = send M f 1 * g

theorem Hits.cancel {d : ℤ[X]} (hit : Hits (d • M) f g) (nz : d ≠ 0) : Hits M f g := by
  have eq (i : Fin 2) : send (d • M) f i = d * send M f i := by
    simp only [send, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [Hits, eq, eq, mul_assoc, mul_assoc] at hit
  exact mul_left_cancel₀ nz hit

theorem Ray.send_tint (r : Ray f a) (M : Sheet) (i : Fin 2) :
    tint (send M f i) = red M i 0 * scar a := by
  rw [send, map_add, map_mul, map_mul, tint_three, mul_zero, add_zero, red_cell, r.mark]

theorem Ray.content (r : Ray f a) (s : Ray g b) (t : Meter M h)
    (hit : Hits M f g) : ∃ v : ℤ, eval 1 (send M f 1) = 3*v ∧ (0 < h → (v : Ink) = 0) := by
  obtain ⟨u,uf,_⟩ := r.notch
  obtain ⟨w,wg,nw⟩ := s.notch
  obtain ⟨p,rp⟩ := t.inlet.1
  obtain ⟨q,rq⟩ := t.inlet.2.1
  obtain ⟨z,rz⟩ := t.inlet.2.2
  let v := atOne M 1 0 * u + 3^h * z
  have eq : eval 1 (send M f 1) = 3*v := by
    simp only [send, eval_add, eval_mul, uf, ← atOne_cell, rz]
    rw [show eval (1:ℤ) (3 : ℤ[X]) = 3 by simp]
    dsimp [v]
    ring
  refine ⟨v,eq,?_⟩
  intro pos
  have top : eval 1 (send M f 0) = 3 * (3^h * (p*u + 3*q)) := by
    simp only [send, eval_add, eval_mul, uf, ← atOne_cell, rp, rq, pow_succ]
    rw [show eval (1:ℤ) (3 : ℤ[X]) = 3 by simp]
    ring
  have scale := congrArg (eval 1) hit
  rw [eval_mul, eval_mul, eq, top, wg, show eval (1:ℤ) (3 : ℤ[X]) = 3 by simp] at scale
  have div : 3^h * (p*u + 3*q) = v*w := by
    refine mul_left_cancel₀ (by decide : (9 : ℤ) ≠ 0) ?_
    linear_combination scale
  have zero := cast_vanish (show 3 ∣ v*w from div ▸ dvd_mul_of_dvd_left
    (dvd_pow_self 3 pos.ne') _)
  rw [Int.cast_mul] at zero
  exact (mul_eq_zero.mp zero).resolve_right nw

theorem Meter.scalar (t : Meter M h) (hit : Hits M f g) :
    ∃ k : ℕ, send M f 1 = C (eval 1 (send M f 1)) * X ^ k := by
  obtain ⟨d,l,hd,vol⟩ := t.volume
  have nd : d ≠ 0 := fun eq => hd (by simp [eq])
  have eq : send M f 1 * (M 0 0 * 3 - M 1 0 * g) = 9 * M.det := by
    rw [Matrix.det_fin_two]
    unfold Hits send at hit
    unfold send
    linear_combination M 1 0 * hit
  refine single_factor (g := M 0 0 * 3 - M 1 0 * g) (n := l)
    (c := 9 * (3 ^ h) ^ 2 * d) (mul_ne_zero (by positivity) nd) ?_
  rw [eq, vol, map_mul, map_mul, map_pow, map_pow, map_ofNat, map_ofNat]
  ring

end

end MatrixMortality.RunBarrier
