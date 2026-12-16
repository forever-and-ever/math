import MatrixMortality.ReciprocalReader
import MatrixMortality.ReciprocalFactors

/-!
# Independent languages for the two factors

A layout specifies one horizontal test and one local test. It need not
know either of the two variable spacings. The regularity argument is
external; the arithmetic here works for arbitrary predicates.
-/

namespace MatrixMortality.Reciprocal

open Mask

/-- Bounds and edge conditions on the alphabets. The horizontal
predicate can use the first p tiles; it never sees the windows. -/
structure Layout where
  /-- Number of binary places per digit. -/
  e : ℕ
  /-- Separation between the bit and the tile in a digit. -/
  D : ℤ
  /-- Uniform bound on the tile and window codes. -/
  C : ℤ
  bits : 0 < e
  pos : 0 < C
  gap : 64*(C+1) < D
  wide : (D*C)^2 + 32*(D*C+1) + 4 < (2:ℤ)^e
  /-- Horizontal acceptance test on the tile word. -/
  row : ℕ → (ℕ → ℕ) → Prop
  /-- Admissibility test on a claimed neighbourhood at one address. -/
  localRule : ℕ → Window → Prop
  tiles : ∀ {p x}, row p x → Painted x
  alive : ∀ {p x}, row p x → ∀ t < p, x t ≠ 0
  span : ∀ {p x}, row p x → ∀ t < p, |code (x t)| ≤ C
  terminal : ∀ {p x}, row p x → ∃ t < p, ∀ v, localRule t v → Window.value v ≠ code (x t)
  valid : ∀ {t v}, localRule t v → Window.coloured t v
  bound : ∀ {t v}, localRule t v → |Window.value v| ≤ C
  blank : ∀ t, localRule t (fun _ => 0)
  cap : ∀ t, ∃ v, localRule t v ∧ 0 < Window.value v

namespace Layout

variable (b : Layout)

/-- Radix of the signed digit streams. -/
def B := (2:ℤ)^b.e

/-- A horizontal word with legal actual windows at the given input spacing. -/
def tiled (a : ℕ) :=
  ∃ (s : Mask) (p : ℕ) (x : ℕ → ℕ),
    s.a = a ∧ s.a%11 = 1 ∧ s.n%11 = 3 ∧ s.a ∣ s.n ∧ s.u = s.n+s.a ∧ p ≤ s.m ∧
    b.row p x ∧ ∀ t < p, b.localRule t (s.view x t)

/-- The first factor contains the four marker digits and a finite
signed string of proposed windows, padded by zeros. -/
def left (A : ℕ) :=
  ∃ (s : Mask) (w : ℕ → Window) (k : ℕ),
    s.a%11 = 1 ∧ s.n%11 = 3 ∧ 0 < k ∧ (w 0).value ≠ 0 ∧
    (∀ t < k, b.localRule t (w t)) ∧ 0 < read b.B (guesses b.D w) k ∧
    (A:ℤ) = s.value b.B + b.B^s.m * read b.B (guesses b.D w) k

/-- The second factor begins at the units place with a signed prefix;
an arbitrary nonempty high part is allowed. -/
def right (Z : ℕ) :=
  ∃ (p r : ℕ) (x : ℕ → ℕ) (h : Tape), b.row p x ∧ Bit (r+p) h ∧
    b.B^(r+p) ≤ (Z:ℤ) ∧ Trace b.B (r+p) Z (strip b.D r x h)

theorem big : 20 < b.D := by
  have := b.pos
  have := b.gap
  omega

theorem base : 1 < b.B := one_lt_pow₀ (by decide) b.bits.ne'

private theorem price {w : ℕ → Window} (legal : ∀ t, b.localRule t (w t)) (i : ℕ) :
    |guesses b.D w i| ≤ b.D*b.C := by
  have d := b.big
  change |b.D * Window.value (w i)| ≤ _
  rw [abs_mul, abs_of_pos (show 0 < b.D by omega)]
  exact mul_le_mul_of_nonneg_left (b.bound (legal i)) (by omega)

variable {p r : ℕ} {x : ℕ → ℕ} {h : Tape} {w : ℕ → Window}

theorem budget (row : b.row p x) (bit : Bit (r+p) h)
    (legal : ∀ t, b.localRule t (w t)) (nz : (w 0).value ≠ 0) :
    Budget b.B (r+p) (strip b.D r x h) (guesses b.D w) := by
  have d : 0 < b.D := (by decide : (0:ℤ) < 20).trans b.big
  have c := b.pos
  have dc := mul_pos d c
  have low : b.D ≤ |guesses b.D w 0| := by
    change b.D ≤ |b.D * Window.value (w 0)|
    rw [abs_mul, abs_of_pos d]
    have live := (abs_pos.mpr nz)
    exact le_mul_of_one_le_right d.le (by omega)
  have floor := pow_le_pow_left₀ d.le low 2
  have ceil := pow_le_pow_left₀ (abs_nonneg _) (b.price legal 0) 2
  rw [sq_abs] at floor ceil
  refine ⟨b.D*b.C+1, fun i lt => ?_, fun i _ => ?_, ?_, ?_⟩
  · have size : |delay r (paint x) i| ≤ b.C := by
      rw [delay]
      split
      next _ => exact b.span row _ (by omega)
      next _ => simpa using c.le
    have top := mul_le_mul_of_nonneg_left size d.le
    have hy : |h i| ≤ 1 := by rcases bit i lt with eq | eq <;> rw [eq, abs_le] <;> omega
    simp only [strip, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ hy)
    rwa [abs_mul, abs_of_pos d]
  · have := b.price legal i
    omega
  · have gap := mul_lt_mul_of_pos_left b.gap d
    nlinarith
  · have hi := b.wide
    unfold B
    omega

theorem capstone (s : Mask) (legal : ∀ t < p, b.localRule t (s.view x t)) :
    ∃ w : ℕ → Window, (∀ t < p, w t = s.view x t) ∧
      (∀ t < p+1, b.localRule t (w t)) ∧ 0 < read b.B (guesses b.D w) (p+1) := by
  obtain ⟨v, allowed, pos⟩ := b.cap p
  let w := fun t => if t < p then s.view x t else if t = p then v else fun _ => 0
  have all (i : ℕ) : b.localRule i (w i) := by
    unfold w
    split
    next lt => exact legal _ lt
    next _ =>
      split
      next eq => exact eq.symm ▸ allowed
      next _ => exact b.blank _
  have d : 0 < b.D := (by decide : (0:ℤ) < 20).trans b.big
  have high : b.D*b.C < b.B := by
    have dc := mul_pos d b.pos
    have hi := b.wide
    have base := sq_nonneg (b.D*b.C)
    unfold B
    omega
  have low (i : ℕ) : -b.B^i < read b.B (guesses b.D w) i := by
    induction i with
    | zero => norm_num [read]
    | succ j ih =>
      have bound := (abs_lt.mp ((b.price all j).trans_lt high)).1
      have pay := mul_le_mul_of_nonneg_left (show 1-b.B ≤ guesses b.D w j by omega)
        (pow_nonneg (show 0 ≤ b.B by have := b.base; omega) j)
      rw [read, pow_succ]
      linarith
  refine ⟨w, fun i lt => if_pos lt, fun i _ => all i, ?_⟩
  have lead : 0 < guesses b.D w p := by
    change 0 < b.D * (w p).value
    simpa [w] using mul_pos d pos
  have top := mul_le_mul_of_nonneg_left (show 1 ≤ guesses b.D w p by omega)
    (pow_nonneg (show 0 ≤ b.B by have := b.base; omega) p)
  rw [read]
  linarith [low p]

theorem live (row : b.row p x) (s : Mask) : (s.view x 0).value ≠ 0 := by
  obtain ⟨t, lt, _⟩ := b.terminal row
  have one := b.alive row 0 (by omega)
  have a := s.pos
  have n := s.an
  norm_num [Mask.view, Window.value, square, code, offset, one, a.ne',
    show s.n ≠ 0 by omega]

theorem blank_tail {k : ℕ} (legal : ∀ t < k, b.localRule t (w t)) :
    ∃ v : ℕ → Window, (∀ i, b.localRule i (v i)) ∧ (∀ i < k, v i = w i) ∧
      ∀ l, Trace b.B l (read b.B (guesses b.D w) k) (guesses b.D v) := by
  let v := fun i => if i < k then w i else fun _ => 0
  have copy (i : ℕ) (lt : i < k) : v i = w i := if_pos lt
  have permit (i : ℕ) : b.localRule i (v i) := by
    by_cases lt : i < k
    · rw [copy i lt]; exact legal _ lt
    · simpa [v, lt] using b.blank i
  have prefixRead (i : ℕ) (le : i ≤ k) :
      read b.B (guesses b.D v) i = read b.B (guesses b.D w) i := by
    induction i with
    | zero => rfl
    | succ j ih =>
      rw [read, read, ih (by omega)]
      simp only [guesses, Pi.smul_apply, copy j le]
  have endAt (i : ℕ) (le : k ≤ i) :
      read b.B (guesses b.D v) i = read b.B (guesses b.D w) k := by
    induction i, le using Nat.le_induction with
    | base => exact prefixRead k le_rfl
    | succ i le ih =>
      have blank : guesses b.D v i = 0 := by
        simp [guesses, v, le.not_gt, Window.value, square, code]
      rw [read, ih, blank, mul_zero, add_zero]
  refine ⟨v, permit, copy, fun l => ?_⟩
  rcases le_total k l with le | le
  · exact Trace.of_modEq (by rw [endAt _ le])
  · exact (Trace.of_modEq (f := guesses b.D v) (l := k) (B := b.B)
      (by rw [prefixRead k le_rfl])).shorten le

end Layout

end MatrixMortality.Reciprocal
