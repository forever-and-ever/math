import MatrixMortality.VolleySwitch

/-!
# Matching signed parameter classes

Only the first crossing needs a lower bound on the new parameter
to pay for a positive initial translation. Every later crossing
starts from stock.
-/

namespace MatrixMortality.Volley.Gear

open PowerSlice Transit

variable {g : Gear} {can : ℕ → ℤ → Prop} {x y : ℤ} {r s : ℕ}

private theorem pad (fire : g.Fires can) (stock : can r x) (here : g.Live r)
    (xr : IsCoprime x (r : ℤ)) (m : ℕ) :
    ∃ (i : ℕ) (z : ℤ), can i z ∧ g.Live i ∧ IsCoprime z (i : ℤ) ∧
      (i : ℤ) ≡ (g.δ : ℤ)^m*r [ZMOD (g.L : ℤ)] := by
  induction m with
  | zero => exact ⟨r, x, stock, here, xr, by simp⟩
  | succ m ih =>
    obtain ⟨i, z, next, live, zi, ir⟩ := ih
    obtain ⟨j, w, -, step, wj, ji, -, -⟩ := hop live zi (e := 1) (by decide) 0
    refine ⟨j, w, fire next step, step.there, wj, ?_⟩
    rw [pow_succ', mul_assoc]
    exact (show (j : ℤ) ≡ (g.δ : ℤ)*i [ZMOD (g.L : ℤ)] by simpa using ji).trans
      (ir.mul_left _)

/-- One positive launch, a choice of orientation, a full turn of
the tag, and the two-sign and four-crossing lemmas. -/
theorem Fires.connect (sieve : SquareSieve) (fire : g.Fires can) (here : g.Live r)
    (there : g.Live s) (xr : IsCoprime x (r : ℤ)) (ys : IsCoprime y (s : ℤ))
    (tag : (s : ℤ) ≡ r [ZMOD (g.L : ℤ)] ∨ (s : ℤ) ≡ -(r : ℤ) [ZMOD (g.L : ℤ)])
    (bound : ℕ)
    (launch : ∀ {i : ℕ} {z : ℤ}, bound < i → g.Shot r x i z 1 → can i z) :
    can s y := by
  obtain ⟨e, dir, sr⟩ : ∃ e : ℤ, e*e = 1 ∧ (s : ℤ) ≡ e*r [ZMOD (g.L : ℤ)] := by
    rcases tag with pos | neg
    · exact ⟨1, by decide, by simpa using pos⟩
    · exact ⟨-1, by decide, by simpa using neg⟩
  obtain ⟨i, z, high, first, zi, ir, -, -⟩ := hop here xr (e := 1) (by decide) bound
  obtain ⟨j, w, -, second, wj, ji, -, -⟩ := hop first.there zi dir 0
  have ready := fire (launch high first) second
  have size : 8 ≤ g.L.totient*8 :=
    Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr g.pos)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' size
  obtain ⟨k, u, stock, live, uk, kj⟩ := pad fire ready second.there wj m
  have full := period g.unit (h := g.L.totient*8) (dvd_mul_right ..)
  refine fire.finish sieve stock live there uk ys ?_
  have back := (kj.trans ((ji.trans ((ir.mul_left _).mul_left e)).mul_left _)).mul_left
    ((g.δ : ℤ)^6)
  refine sr.trans (Int.ModEq.trans ?_ back.symm)
  have turn : (g.δ : ℤ)^(m+8)*(e*r) ≡ e*r [ZMOD (g.L : ℤ)] := by
    rw [← hm]
    simpa using full.mul_right (e*r)
  convert turn.symm using 1
  rw [pow_add]
  ring

end MatrixMortality.Volley.Gear
