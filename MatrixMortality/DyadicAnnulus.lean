import MatrixMortality.DyadicEscape
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Two corrections after following a dyadic centre

A path out of one can also be taken by points with enough matching digits.
The determinant determines the price of correcting the first wrong digit:
the first column of the path disappears from both residue tests.
-/

namespace MatrixMortality.DyadicAnnulus

open DyadicEscape

/-- Track the image of (1,1) after normalization and the first column of
the *unnormalized* product. -/
inductive Spine (N : ℤ) : ℕ → ℤ → ℤ → ℤ → ℤ → Prop where
  | start : Spine N 0 1 1 1 0
  | step {r a b C F j c} : Spine N r a b C F → 0 < j → j % 2 = 1 →
      a+j*b = N*c → c % 2 = 1 → Spine N (r+1) b c (N*F) (C+j*F)

variable {r : ℕ} {N a b C F A B D X J k t Q v E U V : ℤ}

/-- The alternating determinant survives normalization in one column. -/
theorem Spine.det (s : Spine N r a b C F) : C*b-a*F = (-1 : ℤ)^r := by
  induction s with
  | start => norm_num
  | @step r a b C F j c _ _ _ gapEq _ ih =>
    rw [pow_succ]
    linear_combination -F * gapEq - ih

/-- The real price comparison holds entry by entry, independently of
the sign of the perturbation. -/
theorem shadow (size : 2 ≤ N) (s : Spine N r a b C F) (h : Ready A B)
    (digits : A = B+N^r*X) (even : 2 ∣ X) :
    Ready (a*B+C*X) (b*B+F*X) ∧
    Reach N (point A B) (point (a*B+C*X) (b*B+F*X)) ∧
    a*B+C*X ≤ a*max A B ∧ b*B+F*X ≤ b*max A B := by
  induction s generalizing X with
  | start =>
    have eq : B+X = A := by simpa using digits.symm
    simpa only [one_mul, zero_mul, add_zero, eq] using
      And.intro h (And.intro (Reach.start (N := N) (x := point A B))
        (And.intro (le_max_left A B) (le_max_right A B)))
  | @step r a b C F j c _ hj oj gapEq oc ih =>
    have prev : A = B+N^r*(N*X) := by rw [digits, pow_succ, mul_assoc]
    obtain ⟨col, path, top, bottom⟩ := ih prev (dvd_mul_of_dvd_right even N)
    have eq : a*B+C*(N*X)+j*(b*B+F*(N*X)) = N*(c*B+(C+j*F)*X) := by
      linear_combination B * gapEq
    have pos := pos_of_mul_pos_right
      (eq ▸ add_pos col.top (mul_pos hj col.bottom) :
        0 < N*(c*B+(C+j*F)*X)) (by omega : 0 ≤ N)
    have odd : (c*B+(C+j*F)*X) % 2 = 1 := by
      have ob := Int.odd_iff.mp ((Int.odd_iff.mpr oc).mul (Int.odd_iff.mpr h.right))
      have oe := Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right even (C+j*F))
      omega
    have cost : c*B+(C+j*F)*X ≤ c*max A B := by
      refine le_of_mul_le_mul_left ?_ (by omega : (0 : ℤ) < N)
      calc
        _ = _ := eq.symm
        _ ≤ a*max A B+j*(b*max A B) :=
          add_le_add top (mul_le_mul_of_nonneg_left bottom hj.le)
        _ = N*(c*max A B) := by linear_combination max A B * gapEq
    rw [mul_assoc N F X, mul_left_comm N F X]
    exact ⟨⟨col.bottom, pos, col.right, odd⟩,
      join path (gap size col.bottom pos hj oj eq), bottom, cost⟩

private theorem recover {w u : ℤ} (size : 2 ≤ N) (h : Ready U V)
    (hj : 0 < J) (oj : J % 2 = 1) (unit : IsCoprime N u) (odd : w % 2 = 1)
    (eq : u*(U+J*V) = N*w) :
    ∃ Z, Ready V Z ∧ Reach N (point U V) (point V Z) ∧ U+J*V = N*Z ∧ u*Z = w := by
  obtain ⟨Z, step⟩ := unit.dvd_of_dvd_mul_left ⟨w, eq⟩
  have pos := pos_of_mul_pos_right
    (step ▸ add_pos h.top (mul_pos hj h.bottom) : 0 < N*Z) (by omega : 0 ≤ N)
  have scale : u*Z = w := by
    refine mul_left_cancel₀ (by omega : N ≠ 0) ?_
    rw [mul_left_comm N u Z, ← step, eq]
  have oz := (Int.odd_mul.mp (Int.odd_iff.mpr (scale.symm ▸ odd : (u*Z) % 2 = 1))).2
  exact ⟨Z, ⟨h.bottom, pos, h.right, Int.odd_iff.mp oz⟩,
    gap size h.bottom pos hj oj step, step, scale⟩

/-- A single gap of one suffices when the product congruence holds. -/
theorem single (size : 2 ≤ N) (unit : IsCoprime N a) (odd : B % 2 = 1)
    (h : Ready U V) (top : U = a*B+C*D*X) (bottom : V = b*B+F*D*X)
    (det : C*b-a*F = 1) (left : N ∣ C) (even : 2 ∣ D)
    (hit : 2*N ∣ a*(a+b)*B-D*X-N*B) :
    ∃ Z, Ready V Z ∧ Reach N (point U V) (point V Z) ∧ U+V = N*Z := by
  obtain ⟨f, hf⟩ := left
  obtain ⟨d, hd⟩ := even
  obtain ⟨l, hl⟩ := hit
  let w := B+2*(l+f*d*(a+b)*X)
  have ow : w % 2 = 1 := by unfold w; omega
  have eq : a*(U+1*V) = N*w := by
    unfold w
    rw [top, bottom]
    linear_combination hl - D * X * det + D * (a+b) * X * hf + N * f * (a+b) * X * hd
  obtain ⟨Z, col, path, step, _⟩ := recover size h (by decide) (by decide) unit ow eq
  exact ⟨Z, col, path, by simpa using step⟩

/-- The two-gap congruence. No inverse or quotient is taken until exact
divisibility is known, even at Q = 1. -/
theorem double (size : 2 ≤ N) (unit : IsCoprime N a) (unitJ : IsCoprime N J)
    (odd : (v*B) % 2 = 1) (hj : 0 < J) (oj : J % 2 = 1) (hk : 0 < k) (ok : k % 2 = 1)
    (h : Ready U V) (top : U = a*B+C*D*X) (bottom : V = b*B+F*D*X)
    (det : C*b-a*F = 1) (left : N ∣ C) (even : 2 ∣ D) (base : D*Q = N)
    (centre : a+J*b = t*D) (thick : 2*N*Q ∣ C*t*D) (lift : 2*N*Q ∣ E*B-X)
    (phase : t*a-J*E = Q*v) (hit : 2*N ∣ J*k*v-a^2) :
    ∃ Z L, Ready V Z ∧ Ready Z L ∧ Reach N (point U V) (point Z L) ∧
      U+J*V = N*Z ∧ V+k*Z = N*L := by
  obtain ⟨d, hd⟩ := thick
  obtain ⟨e, he⟩ := lift
  let y := d*X+J*e
  have core : t*a*B+(C*t*D-J)*X = Q*(v*B+2*N*y) := by
    unfold y
    linear_combination B * phase + X * hd + J * he
  have eq : a*(U+J*V) = N*(v*B+2*N*y) := by
    rw [top, bottom]
    linear_combination (a*B+C*D*X) * centre - J * D * X * det + D * core +
      (v*B+2*N*y) * base
  have ow : (v*B+2*N*y) % 2 = 1 := by rw [mul_assoc 2]; omega
  obtain ⟨Z, col, path, step, scale⟩ := recover size h hj oj unit ow eq
  obtain ⟨f, hf⟩ := left
  obtain ⟨g, hg⟩ := even
  obtain ⟨l, hl⟩ := hit
  let w := v*B+2*(N*y-a*f*g*X+l*B+J*k*y)
  have ow' : w % 2 = 1 := by unfold w; omega
  have eq' : J*a*(V+k*Z) = N*w := by
    unfold w
    linear_combination a * step - a * top + (N+J*k) * scale + B * hl -
      a * D * X * hf - a * N * f * X * hg
  obtain ⟨L, last, tail, finish, _⟩ :=
    recover size col hk ok (unitJ.mul_right unit) ow' eq'
  exact ⟨Z, L, col, last, join path tail, step, finish⟩

end MatrixMortality.DyadicAnnulus
