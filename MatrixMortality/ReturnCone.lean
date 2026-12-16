import MatrixMortality.ReturnSamples
import Mathlib.Tactic.Linarith

/-!
# Uniform bounds on the cubic tail

A scalar solution of the recurrence stays positive if each of the first
two steps retains half the preceding value. Apply this to the supporting
forms 16L ± J of the cone, rather than summing errors of successive ratios.
-/

namespace MatrixMortality.ReturnHinge

open scoped Matrix

variable {i j : ℚ} {D L J : ℕ → ℚ}

/-- Sufficient conditions for the cone D > 0, D' ≥ D/2 to propagate. -/
structure Stable (i j : ℚ) : Prop where
  /-- Coefficient on the earlier difference. -/
  loss : i ≤ 1/4
  /-- Coefficient on the oldest sample. -/
  surplus : 0 ≤ 1/8-i/2+j

private theorem retain (h : Stable i j) (f : Follows i j D) (n : ℕ)
    (x : 0 < D n) (y : D n/2 ≤ D (n+1)) (z : D (n+1)/2 ≤ D (n+2)) :
    D (n+2)/2 ≤ D (n+3) := by
  have tail := mul_nonneg h.surplus x.le
  have middle := mul_nonneg (sub_nonneg.mpr h.loss) (sub_nonneg.mpr y)
  rw [f n]
  linarith only [tail,middle,z]

theorem Follows.positive (f : Follows i j D) (h : Stable i j)
    (x : 0 < D 2) (y : D 2/2 ≤ D 3) (z : D 3/2 ≤ D 4) (n : ℕ) :
    0 < D (2+n) := by
  suffices ∀ m : ℕ, 0 < D (2+m) ∧ D (2+m)/2 ≤ D (2+m+1) ∧
      D (2+m+1)/2 ≤ D (2+m+2) from (this n).1
  intro m
  induction m with
  | zero => exact ⟨x,y,z⟩
  | succ m ih =>
    obtain ⟨a,b,c⟩ := ih
    exact ⟨lt_of_lt_of_le (div_pos a (by decide)) b,c,retain h f _ a b c⟩

theorem Follows.combine (f : Follows i j L) (g : Follows i j J) (a b : ℚ) :
    Follows i j (fun n => a*L n + b*J n) := by
  intro n
  dsimp only
  rw [f n,g n]
  ring

/-- Finite inequalities sufficient to bound the affine coordinate for every wait. -/
structure Aperture (L J : ℕ → ℚ) : Prop where
  /-- The normalization is at wait three. -/
  base : L 2 = 1
  /-- The reflection is evaluated away from its pole. -/
  pole : |J 2| ≤ 4
  /-- Two further bounded denominators. -/
  denominators : ∀ n, 3 ≤ n → n ≤ 4 → |L n-1| ≤ 1/8
  /-- Two further bounded numerators. -/
  numerators : ∀ n, 3 ≤ n → n ≤ 4 → |J n| ≤ 1/8

private theorem Aperture.form (a : Aperture L J) (h : Stable i j)
    (f : Follows i j L) (g : Follows i j J) (b : ℚ) (hb : |b| ≤ 1) (n : ℕ) :
    0 < 16*L (2+n) + b*J (2+n) := by
  have bound (m : ℕ) (l : 2 ≤ m) (u : m ≤ 4) :
      12 ≤ 16*L m + b*J m ∧ 16*L m + b*J m ≤ 20 := by
    have mul : |b*J m| ≤ |J m| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hb
    rcases l.eq_or_lt with e|e
    · subst m
      rw [a.base]
      exact ⟨by linarith [(abs_le.mp (mul.trans a.pole)).1],
        by linarith [(abs_le.mp (mul.trans a.pole)).2]⟩
    · have den := abs_le.mp (a.denominators m e u)
      have num := abs_le.mp (mul.trans (a.numerators m e u))
      constructor <;> linarith only [den,num]
  have left := bound 2 (by decide) (by decide)
  have mid := bound 3 (by decide) (by decide)
  have right := bound 4 (by decide) (by decide)
  exact (f.combine g 16 b).positive h (by linarith only [left])
    (by linarith only [left,mid]) (by linarith only [mid,right]) n

/-- No finite cutoff on the length of a wait. -/
theorem Aperture.control (a : Aperture L J) (h : Stable i j)
    (f : Follows i j L) (g : Follows i j J) {n : ℕ} (later : 2 ≤ n) :
    0 < L n ∧ |J n/L n| < 16 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le later
  have plus := a.form h f g 1 (by decide) m
  have minus := a.form h f g (-1) (by decide) m
  have pos : 0 < L (2+m) := by linarith only [plus,minus]
  exact ⟨pos,abs_lt.mpr ⟨(lt_div_iff₀ pos).mpr (by linarith only [plus]),
    (div_lt_iff₀ pos).mpr (by linarith only [minus])⟩⟩

/-- The point obtained by a later return, in the physical chart. -/
theorem Hinge.Focus.later {p : Hinge} {t d x z : ℚ} (f : p.Focus t d)
    (h : Stable p.loss p.gain) (a : Aperture (p.lower x) (p.upper x))
    (hx : x ≠ 0) (read : p.v*z-p.b = t+d*(1-1/x)) {n : ℕ} (hn : 2 ≤ n) :
    ∃ u c : ℚ, u = p.upper x n/p.lower x n ∧ |u| < 16 ∧ c ≠ 0 ∧
      p.letter (n+1) *ᵥ ray z = c • ray (p.h^2*(t+d)+p.b + p.h^2*d*u) := by
  obtain ⟨pos,bound⟩ := a.control h (p.lower_follows x) (p.upper_follows x) hn
  refine ⟨_,_,rfl,bound,mul_ne_zero (mul_ne_zero (pow_ne_zero n f.trace) (f.weight_ne hx))
    pos.ne',?_⟩
  rw [f.action hx read,frame_line _ _ _ _ pos.ne',smul_smul]

end MatrixMortality.ReturnHinge
