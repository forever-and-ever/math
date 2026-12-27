import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import MatrixMortality.PrimeDepth

/-!
# Squarefree shear grids

An upper denominator Q and a different lower prime P suffice for
one descent. A third-digit failure puts the two choices Q and r
on a modular hyperbola at level P². After simultaneous approximation
each integral level factors over the integers, with neither factor zero.
-/

namespace MatrixMortality.SquarefreeShears

private theorem quotient {a b n : ℕ} (ha : a.Coprime n) (hb : b.Coprime n) :
    ∃ x, x.Coprime n ∧ b*x ≡ a [MOD n] := by
  obtain ⟨y, zero, tag⟩ := Nat.chineseRemainder hb 0 a
  obtain ⟨x, eq⟩ := Nat.modEq_zero_iff_dvd.mp zero
  have left : b*x ≡ a [MOD n] := eq ▸ tag
  have clean : (b*x).Coprime n := left.gcd_eq.trans ha.gcd_eq_one
  exact ⟨x, (Nat.coprime_mul_iff_left.mp clean).2, left⟩

/-- In the infinite alphabet, prescribe the last prime in a
single reduced progression. The starting and ending columns are
(a,g b) and (c,g d), with the level split as g f. -/
theorem progression {a b c d f g : ℕ} (start : a.Coprime (g*b))
    (finish : c.Coprime (g*d)) (left : b.Coprime f) (right : d.Coprime f)
    (cross : c.Coprime b) (same : a*d ≡ b*c [MOD g.gcd f]) :
    ∃ z, z.Coprime (g*b*(f*c)) ∧ ∀ P, P ≡ z [MOD g*b*(f*c)] →
      P*c ≡ a [MOD g*b] ∧ P*d ≡ b [MOD f*c] := by
  have clean := Nat.coprime_mul_iff_right.mp finish
  have first := clean.1.mul_right cross
  have last := right.mul_right clean.2.symm
  obtain ⟨x, _, hx⟩ := quotient start first
  obtain ⟨y, _, hy⟩ := quotient (left.mul_right cross.symm) last
  have cut : (g*b).gcd (f*c) = g.gcd f := by
    rw [Nat.gcd_comm, first.gcd_mul_right_cancel, Nat.gcd_comm, left.gcd_mul_right_cancel]
  have along : g.gcd f ∣ g*b := dvd_mul_of_dvd_left (Nat.gcd_dvd_left g f) b
  have across : g.gcd f ∣ f*c := dvd_mul_of_dvd_left (Nat.gcd_dvd_right g f) c
  have agree : x ≡ y [MOD (g*b).gcd (f*c)] := by
    rw [cut]
    have one := first.of_dvd_right along
    have two := last.of_dvd_right across
    refine Nat.ModEq.cancel_left_of_coprime (one.mul_left two).symm.gcd_eq_one ?_
    calc
      c*d*x = c*x*d := by ring
      _ ≡ a*d [MOD g.gcd f] := (hx.of_dvd along).mul_right d
      _ ≡ b*c [MOD g.gcd f] := same
      _ ≡ d*y*c [MOD g.gcd f] := (hy.of_dvd across).symm.mul_right c
      _ = c*d*y := by ring
  obtain ⟨z, xz, yz⟩ := Nat.chineseRemainder' agree
  have top := (xz.mul_left c).trans hx
  have bot := (yz.mul_left d).trans hy
  have t : (c*z).Coprime (g*b) := top.gcd_eq.trans start.gcd_eq_one
  have u : (d*z).Coprime (f*c) := bot.gcd_eq.trans (left.mul_right cross.symm).gcd_eq_one
  have unit := (Nat.coprime_mul_iff_left.mp t).2.mul_right (Nat.coprime_mul_iff_left.mp u).2
  refine ⟨z, unit, fun P tag => ?_⟩
  rw [mul_comm P c, mul_comm P d]
  exact ⟨((tag.of_mul_right _).mul_left c).trans top, ((tag.of_mul_left _).mul_left d).trans bot⟩

section Coordinates

open PrimeDepth

variable {K : Type*} [Field K]

/-- The upper denominator is cleared in the top row before
the lower shift is performed. -/
theorem word (a b m d r : K) {P Q : K} (p : P ≠ 0) (q : Q ≠ 0) :
    let X := (Q*a+d*b)/P
    scale (Q/P) (lower (m*r/P) (upper (d/Q) (a,b))) = (X,(Q*b+m*r*X)/P) := by
  unfold upper lower scale
  refine Prod.ext ?_ ?_
  · dsimp
    field_simp
  · dsimp
    field_simp

/-- On a small direction, two choices of the upper denominator
on opposite sides of P s/t favor opposite sides of the real ray. -/
theorem tilt (a b Q : K) {P s t : K} (p : P ≠ 0) (u : s ≠ 0) (v : t ≠ 0) :
    let X := (Q*a+(P-Q)*s/t*b)/P
    let Y := (Q*b+(P-Q)*t/s*X)/P
    X+Y-a-b = (1-Q/P)*(Q/P*t-s)*(a/s-b/t) := by
  dsimp only
  field_simp
  ring

/-- With two matching digits the first new digit in the bottom
coordinate is quadratic in Q. -/
theorem third (s t Q β : K) {P : K} (p : P ≠ 0) (u : s ≠ 0) (v : t ≠ 0) :
    let X := (Q*(s+P^2*β)+(P-Q)*s/t*t)/P
    let Y := (Q*t+(P-Q)*t/s*X)/P
    X = s+P*Q*β ∧ Y = t+(P-Q)*Q*(t/s)*β := by
  dsimp only
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- Away from sum zero, a sum and an inverse sum determine
the unordered pair in the fourth-moment estimate. -/
theorem pair {x y z w : K} (a : x ≠ 0) (b : y ≠ 0) (c : z ≠ 0) (d : w ≠ 0)
    (live : x+y ≠ 0) (same : x+y = z+w) (dual : 1/x+1/y = 1/z+1/w) :
    x = z ∧ y = w ∨ x = w ∧ y = z := by
  have eq : (x+y)/(x*y) = (z+w)/(z*w) := by
    calc
      _ = 1/x+1/y := by field_simp; ring
      _ = 1/z+1/w := dual
      _ = _ := by field_simp; ring
  have prod : x*y = z*w := by
    have cross := (div_eq_div_iff (mul_ne_zero a b) (mul_ne_zero c d)).mp eq
    rw [← same] at cross
    exact mul_left_cancel₀ live cross.symm
  have roots : (x-z)*(x-w) = 0 := by linear_combination x * same - prod
  rcases mul_eq_zero.mp roots with xz | xw
  · exact .inl ⟨sub_eq_zero.mp xz, by linear_combination same - xz⟩
  · exact .inr ⟨sub_eq_zero.mp xw, by linear_combination same - xw⟩

end Coordinates

/-- An unwanted bottom-to-top ratio yields a congruence with
a unit determinant. The determinant here is before dividing
the equation by its leading coefficient. -/
theorem hit {P s t Q m r α X Y w : ℤ} (top : X = s+Q*α)
    (bottom : P*Y = Q*t+m*r*X) (bad : Y ≡ w*X [ZMOD P]) :
    let B := t-P*w*α
    let C := m*s
    let D := -P*w*s
    m*α*(Q*r)+B*Q+C*r+D ≡ 0 [ZMOD P^2] ∧ B*C-m*α*D = m*s*t := by
  dsimp only
  constructor
  · obtain ⟨k, eq⟩ := Int.modEq_iff_add_fac.mp bad
    refine Int.modEq_zero_iff_dvd.mpr ⟨-k, ?_⟩
    linear_combination -bottom - P * eq + (P*w-m*r) * top
  · ring

/-- Compress the two linear coefficients of the modular hyperbola.
Each resulting level has a nonzero factorization over the integers. -/
theorem level {P Q r b c d h B C : ℤ}
    (row : Q*r+b*Q+c*r+d ≡ 0 [ZMOD P^2])
    (left : B ≡ h*b [ZMOD P^2]) (right : C ≡ h*c [ZMOD P^2])
    (live : ¬ h^2*(b*c-d) ≡ 0 [ZMOD P]) :
    let N := h*Q*r+B*Q+C*r
    N ≡ -(h*d) [ZMOD P^2] ∧
      (h*Q+C)*(h*r+B) = h*N+B*C ∧ h*N+B*C ≠ 0 := by
  let N := h*Q*r+B*Q+C*r
  have tag : N ≡ -(h*d) [ZMOD P^2] := by
    calc
      N ≡ h*Q*r+h*b*Q+h*c*r [ZMOD P^2] :=
        ((Int.ModEq.refl _).add (left.mul_right Q)).add (right.mul_right r)
      _ = h*(Q*r+b*Q+c*r+d)-h*d := by ring
      _ ≡ h*0-h*d [ZMOD P^2] := (row.mul_left h).sub (Int.ModEq.refl _)
      _ = -(h*d) := by ring
  have det : h*N+B*C ≡ h^2*(b*c-d) [ZMOD P^2] := by
    calc
      _ ≡ h*(-(h*d))+h*b*(h*c) [ZMOD P^2] := (tag.mul_left h).add (left.mul right)
      _ = _ := by ring
  refine ⟨tag, by ring, fun eq => live ?_⟩
  have part : P ∣ P^2 := by rw [sq]; exact dvd_mul_right _ _
  exact (det.of_dvd part).symm.trans (show h*N+B*C ≡ 0 [ZMOD P] from eq ▸ Int.ModEq.refl _)

end MatrixMortality.SquarefreeShears
