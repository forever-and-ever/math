import Planar.Paint

/-! # Reading the control mark -/

namespace Planar.Prism.Graph
open Mortality Compiler Tape Sieve
noncomputable section

variable {V : Type} (g : Graph V)

/-- The periodic background. -/
def carpet := ratio g.ground g.clear

theorem carpet_eq : g.carpet=g.ground+g.Z*g.carpet := by
  have h : g.carpet*g.D=g.ground := restore _ _
  unfold D at h
  linear_combination h

/-- Offset of the control mark. -/
def base (i : V) := g.carpet+g.mark (g.u.loc i)

/-- The stream before changing to raw coordinates. -/
def state (i : V) (x : R) := g.base i+g.gain*x

theorem focus_pos : 0<g.focus := by unfold focus origin; omega

theorem D_large : 1≤2*|g.D| := by
  have low : 1000000000*g.Z≤1 := faint g.size_pos
  unfold D
  linarith only [low,le_abs_self (1-g.Z)]

theorem quiet (i : V) : grain^g.hall ∣ g.base i :=
  dvd_add (ratio_dvd _ (dvd_mul_right ..)) (dvd_mul_of_dvd_left
    (pow_dvd_pow _ (show g.hall≤g.origin by unfold origin; omega)) _)

/-- Congruence through the control field. -/
def Header (i : V) (x : R) := grain^g.focus ∣ x-g.base i

theorem header (i : V) (x : R) : g.Header i (g.state i x) := by
  rw [Header,state,add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (dvd_mul_right ..) _

theorem Header.quiet {g : Graph V} {i : V} {x : R} (h : g.Header i x) : grain^g.hall ∣ x :=
  (dvd_sub_left (g.quiet i)).mp
    ((pow_dvd_pow _ (show g.hall≤g.focus by unfold focus origin; omega)).trans h)

private theorem ordered {i j : V} (lt : g.u.loc i < g.u.loc j)
    (hit : grain^g.focus ∣ g.base i-g.base j) : False := by
  have b := g.u.short i
  have low : g.origin+g.u.loc i+1≤g.focus := by have := g.bounds; omega
  have diff := (pow_dvd_pow grain low).trans hit
  rw [base,base,add_sub_add_left_eq_sub,mark,mark,← pow_add,← pow_add] at diff
  have h := (dvd_sub_left (pow_dvd_pow grain
    (show g.origin+g.u.loc i+1≤g.origin+g.u.loc j by omega))).mp diff
  rw [pow_succ] at h
  have bad := (mul_dvd_mul_iff_left (pow_ne_zero _ grain_ne)).mp (dvd_mul_of_dvd_left h (1:R))
  exact pole_one (grain_dvd.trans bad)

theorem Header.unique {g : Graph V} {i j : V} {x : R} (a : g.Header i x) (b : g.Header j x) :
    i=j := by
  have h := dvd_sub b a
  rw [sub_sub_sub_cancel_left] at h
  rcases lt_trichotomy (g.u.loc i) (g.u.loc j) with lt|eq|gt
  · exact (g.ordered lt h).elim
  · exact g.u.unique eq
  · exact (g.ordered gt (by rw [← neg_sub]; exact dvd_neg.mpr h)).elim

theorem gain_ne : g.gain≠0 := mul_ne_zero (pow_ne_zero _ grain_ne) g.unscaled.ne_zero

theorem inject {i j : V} {x y : R} (eq : g.state i x=g.state j y) : i=j ∧ x=y := by
  obtain rfl := Header.unique (g.header i x) (eq.symm ▸ g.header j y : g.Header j (g.state i x))
  exact ⟨rfl,mul_left_cancel₀ g.gain_ne (add_left_cancel eq)⟩

end
end Planar.Prism.Graph
