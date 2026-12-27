import MatrixMortality.ParityShears
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Descent for the reciprocal five halves

The column need not stay primitive. Its denominator parity pays for
rounding the cost of a reciprocal. The two exact loops at one handle
the entire missing residue ball of the finite descent certificate.
-/

namespace MatrixMortality.FiveHalves

open ParityShears

/-- Integral representatives with a unit in each slot and outside
the residue ball of minus one. -/
structure Ready (a b : ℤ) : Prop where
  top : 0 < a
  bottom : 0 < b
  left : ¬ 5 ∣ a
  right : ¬ 5 ∣ b
  away : ¬ 625 ∣ a + b

/-- The two prices approximate the ratio of lattice scales. -/
def rate (b : ℤ) : ℤ := if 2 ∣ b then 665857 else 941664

/-- Integral height charged at stops. -/
def toll (a b : ℤ) : ℤ := rate b * (a + 3*b)

/-- Read an integral representative as a rational point. -/
def point (a b : ℤ) : ℚ := (a : ℚ) / b

private theorem join {x y z : ℚ} (s : Reach (flip 5) x y) (t : Reach (flip 5) y z) :
    Reach (flip 5) x z := by
  induction t with
  | start => exact s
  | shift _ path => exact path.shift
  | turn _ path => exact path.turn

private theorem charge (b : ℤ) : 0 < rate b := by
  unfold rate
  split <;> norm_num

variable {a b c d : ℤ}

private theorem upper (hb : 0 < b) (n : ℕ) :
    Reach (flip 5) (point a b) (point (a+n*b) b) := by
  induction n with
  | zero => simpa using (Reach.start : Reach (flip 5) (point a b) (point a b))
  | succ n ih =>
    have next : point (a + ↑(n+1)*b) b = point (a+n*b) b + 1 := by
      unfold point
      push_cast
      field_simp
      ring
    rw [next]
    exact ih.shift

private theorem descend (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    Reach (flip 5) (point a b) (point (5*a) (5*b+2*n*a)) := by
  have path : Reach (lower 5) (point a b) (point (5*a) (5*b+2*n*a)) := by
    induction n with
    | zero =>
      have eq : point (5*a) (5*b+2*(↑(0 : ℕ))*a) = point a b := by
        simp [point]
        field_simp
      rw [eq]
      exact .start
    | succ n ih =>
      have next : point (5*a) (5*b+2*↑(n+1)*a) =
          lower 5 (point (5*a) (5*b+2*n*a)) := by
        unfold point lower
        push_cast
        field_simp
        ring
      rw [next]
      exact ih.turn
  exact ((erase (q := 5) (by decide) (show 0 < point a b by unfold point; positivity)).mp path).1

/-- A price bounds the terminal height. The word may depend on the
actual input even when the bound holds throughout a residue class. -/
def Price (a b g p q : ℤ) : Prop :=
  ∃ c d, Ready c d ∧ Reach (flip 5) (point a b) (point c d) ∧
    g * toll c d ≤ rate b * (p*a + q*b)

variable {g p q r s : ℤ}

theorem Price.stop (h : Ready a b) (g : ℤ) : Price a b g g (3*g) := by
  refine ⟨a, b, h, .start, ?_⟩
  unfold toll
  exact le_of_eq (by ring)

theorem Price.raise (h : Price a b g p q) (bound : p*a+q*b ≤ r*a+s*b) :
    Price a b g r s := by
  obtain ⟨u, v, okay, path, pay⟩ := h
  exact ⟨u, v, okay, path, pay.trans (mul_le_mul_of_nonneg_left bound (charge b).le)⟩

/-- For each input one of the two words already beats an upper rounding
of the interpolated price. -/
theorem Price.mix (ha : 0 < a) (hb : 0 < b) (first : Price a b g p q)
    (second : Price a b g r s) {x y i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j)
    (total : 0 < i+j) (top : i*p+j*r ≤ (i+j)*x) (bottom : i*q+j*s ≤ (i+j)*y) :
    Price a b g x y := by
  by_cases good : p*a+q*b ≤ x*a+y*b
  · exact first.raise good
  have bound : r*a+s*b ≤ x*a+y*b := by
    by_contra! less
    have combined : (i+j)*(x*a+y*b) < i*(p*a+q*b)+j*(r*a+s*b) := calc
      _ < (i+j)*min (p*a+q*b) (r*a+s*b) :=
        mul_lt_mul_of_pos_left (lt_min (lt_of_not_ge good) less) total
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hi)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hj)
    linarith only [combined, mul_le_mul_of_nonneg_right top ha.le,
      mul_le_mul_of_nonneg_right bottom hb.le]
  exact second.raise bound

theorem Price.shift (hb : 0 < b) (h : Price (a+b) b g p q) :
    Price a b g p (p+q) := by
  obtain ⟨u, v, okay, path, pay⟩ := h
  have move : Reach (flip 5) (point a b) (point (a+b) b) := by simpa using upper (a := a) hb 1
  refine ⟨u, v, okay, join move path, ?_⟩
  rwa [show p*a+(p+q)*b = p*(a+b)+q*b by ring]

private theorem shear (ha : 0 < a) (hb : 0 < b) :
    Reach (flip 5) (point a b) (point a (b+2*a)) := by
  have eq : point (5*a) (5*b+2*↑(5 : ℕ)*a) = point a (b+2*a) := by
    unfold point
    push_cast
    field_simp
    ring
  exact eq ▸ descend ha hb 5

theorem Price.lower (ha : 0 < a) (hb : 0 < b) (h : Price a (b+2*a) g p q) :
    Price a b g (p+2*q) q := by
  obtain ⟨u, v, okay, path, pay⟩ := h
  have move := shear ha hb
  have same : rate (b + 2*a) = rate b := by
    simp only [rate, Int.dvd_add_left (dvd_mul_right 2 a)]
  refine ⟨u, v, okay, join move path, ?_⟩
  rwa [← same, show (p+2*q)*a+q*b = p*a+q*(b+2*a) by ring]

/-- The turn with or without division by five. The retained column is
(c,d); h is five or one. An even denominator pays for another factor two. -/
theorem Price.turn (ha : 0 < a) (hb : 0 < b) (h : ℤ) (choice : h = 1 ∨ h = 5)
    (col : (2 ∣ b ∧ 5*b = 2*h*c ∧ 2*a = 2*h*d) ∨
      (¬ 2 ∣ b ∧ 5*b = h*c ∧ 2*a = h*d))
    (next : Price c d g p q) (pr : 2*665857*q ≤ 941664*h*r)
    (qs : 5*665857*p ≤ 941664*h*s) (nr : 0 ≤ r) (ns : 0 ≤ s) : Price a b g r s := by
  obtain ⟨u, v, okay, path, pay⟩ := next
  have rateBound : rate d ≤ 941664 := by unfold rate; split <;> norm_num
  have pos : 0 < h := by omega
  obtain ⟨k, kp, first, last, price⟩ :
      ∃ k : ℤ, 0 < k ∧ 5*b = k*h*c ∧ 2*a = k*h*d ∧
        941664 * rate d ≤ 665857 * k * rate b := by
    rcases col with ⟨even, first, last⟩ | ⟨odd, first, last⟩
    · refine ⟨2, by decide, first, last, ?_⟩
      have hb' : rate b = 665857 := if_pos even
      rw [hb']
      linarith
    · have ed : 2 ∣ d := by rcases choice with rfl | rfl <;> omega
      refine ⟨1, by decide, by simpa using first, by simpa using last, ?_⟩
      simp [rate, ed, odd]
  have live : 0 < d := pos_of_mul_pos_right (last ▸ (show 0 < 2*a by omega)) (by positivity)
  have eq : point c d = flip 5 (point a b) := by
    have cross : c * (2*a) = 5*b*d := by rw [first, last]; ring
    unfold point ParityShears.flip
    push_cast
    field_simp
    have h' : (c : ℚ) * (2*a) = 5*b*d := by exact_mod_cast cross
    linear_combination h'
  have bound : 665857 * k * h * (p*c+q*d) ≤ 941664 * h * (r*a+s*b) := by
    linear_combination b * qs + a * pr - 665857*p * first - 665857*q * last
  have move : Reach (flip 5) (point a b) (point c d) := by
    rw [eq]
    exact .turn .start
  refine ⟨u, v, okay, join move path, ?_⟩
  refine pay.trans ((mul_le_mul_iff_right₀ (show 0 < 665857*k*h by positivity)).mp ?_)
  calc
    _ = rate d * (665857*k*h * (p*c+q*d)) := by ring
    _ ≤ rate d * (941664*h * (r*a+s*b)) := mul_le_mul_of_nonneg_left bound (charge d).le
    _ = 941664 * rate d * (h * (r*a+s*b)) := by ring
    _ ≤ 665857 * k * rate b * (h * (r*a+s*b)) :=
      mul_le_mul_of_nonneg_right price (by positivity)
    _ = _ := by ring

private theorem pair (ha : 0 < a) (hb : 0 < b) (m n : ℕ) :
    Reach (flip 5) (point a b) (point (5*(a+m*b)) (5*b+2*n*(a+m*b))) :=
  join (upper hb m) (descend (by positivity) hb n)

private theorem scale {x y w z : ℤ} (a : w = 3125*x) (b : z = 3125*y) :
    point x y = point w z := by
  rw [a, b]
  unfold point
  push_cast
  rw [mul_div_mul_left _ _ (by norm_num : (3125 : ℚ) ≠ 0)]

private theorem loop {t : ℤ} (ha : 0 < b + 3125*t) (hb : 0 < b)
    (f : ℤ) (word : f = 54 ∨ f = 434) :
    Reach (flip 5) (point (b+3125*t) b) (point (b+(f+1)*5*t) (b+f*5*t)) := by
  have travel (i j k l m n : ℕ) :=
    join (pair ha hb i j) (join (pair (by positivity) (by positivity) k l)
      (pair (by positivity) (by positivity) m n))
  rcases word with small | large
  · have eq := travel 0 0 9 1 3 2
    convert eq using 1
    rw [small]
    exact scale (by push_cast; ring) (by push_cast; ring)
  · have eq := travel 0 5 3 3 1 1
    convert eq using 1
    rw [large]
    exact scale (by push_cast; ring) (by push_cast; ring)

/-- Two different fixed words give a strict descent on either side of one,
with the same condition on the low digits. -/
theorem near (ready : Ready a b) (deep : 3125 ∣ a-b) (ne : a ≠ b) :
    ∃ c d, Ready c d ∧ Reach (flip 5) (point a b) (point c d) ∧ toll c d < toll a b := by
  obtain ⟨t, ht⟩ := deep
  have source : a = b+3125*t := by omega
  have start : 0 < b+3125*t := source ▸ ready.top
  obtain ⟨f, word, decrease⟩ : ∃ f : ℤ, (f = 54 ∨ f = 434) ∧ (4*f+1)*5*t < 3125*t := by
    by_cases sign : 0 < t
    · exact ⟨54, .inl rfl, by omega⟩
    · exact ⟨434, .inr rfl, by omega⟩
  have preserved : rate (b+f*5*t) = rate b := by
    unfold rate
    rcases word with h | h
    · rw [h]
      split <;> split <;> omega
    · rw [h]
      split <;> split <;> omega
  have live : Ready (b+(f+1)*5*t) (b+f*5*t) := by
    have unit := ready.right
    have hb := ready.bottom
    rcases word with h | h
    · rw [h]
      constructor <;> omega
    · rw [h]
      constructor <;> omega
  rw [source]
  refine ⟨_, _, live, loop start ready.bottom f word, ?_⟩
  unfold toll
  rw [preserved]
  exact mul_lt_mul_of_pos_left (by linarith) (charge b)

/-- The sole remaining forward obligation is a strict open half-line
cover by prices outside two residue balls. -/
def Cover (g : ℤ) : Prop := ∀ a b : ℤ, Ready a b → ¬ 3125 ∣ a-b →
  ∃ p q : ℤ, Price a b g p q ∧ p*a+q*b < g*(a+3*b)

/-- Induction from the finite-cover obligation to unrestricted forward
reachability of one from every admissible column. -/
theorem toOne (live : 0 < g) (cover : Cover g) (ready : Ready a b) :
    Reach (flip 5) (point a b) 1 := by
  suffices ∀ n : ℕ, ∀ x y, Ready x y → (toll x y).toNat = n →
      Reach (flip 5) (point x y) 1 from this _ a b ready rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y h eq
    by_cases same : x = y
    · have pos := h.bottom
      have one : point x y = 1 := by rw [same, point]; field_simp
      rw [one]
      exact .start
    obtain ⟨u, v, stop, path, less⟩ :
        ∃ u v, Ready u v ∧ Reach (flip 5) (point x y) (point u v) ∧ toll u v < toll x y := by
      by_cases deep : 3125 ∣ x-y
      · exact near h deep same
      obtain ⟨r, s, ⟨u, v, stop, path, bound⟩, low⟩ := cover x y h deep
      refine ⟨u, v, stop, path, (mul_lt_mul_iff_right₀ live).mp ?_⟩
      exact bound.trans_lt ((mul_lt_mul_of_pos_left low (charge y)).trans_eq (by unfold toll; ring))
    have uy : 0 < toll x y := mul_pos (charge _) (add_pos h.top (mul_pos (by decide) h.bottom))
    have before : (toll u v).toNat < n := eq ▸ (Int.toNat_lt_toNat uy).mpr less
    exact join path (ih _ before u v stop rfl)

private theorem enter (live : 0 < g) (cover : Cover g) (ha : 0 < a)
    (hb : 0 < b) (unit : ¬ 5 ∣ b) : Reach (flip 5) (point a b) 1 := by
  by_cases left : 5 ∣ a
  · have h : Ready (a+1*b) b := by constructor <;> omega
    exact join (upper hb 1) (toOne live cover h)
  by_cases away : 625 ∣ a + b
  · have h : Ready (a+2*b) b := by constructor <;> omega
    exact join (upper hb 2) (toOne live cover h)
  exact toOne live cover ⟨ha, hb, left, unit, away⟩

/-- Reaching one does not require the original input to be a permitted stop. -/
theorem allPositive (live : 0 < g) (cover : Cover g) {x : ℚ} (pos : 0 < x) :
    Reach (flip 5) x 1 := by
  have a := Rat.num_pos.mpr pos
  have b : 0 < (x.den : ℤ) := by exact_mod_cast x.den_pos
  have present : point x.num x.den = x := by simpa [point] using Rat.num_div_den x
  rw [← present]
  by_cases unit : 5 ∣ (x.den : ℤ)
  · have left : ¬ 5 ∣ x.num := by
      intro bad
      have small : 5 ∣ x.num.natAbs := Int.natAbs_dvd_natAbs.mpr bad
      have right : 5 ∣ x.den := by exact_mod_cast unit
      have impossible := (Nat.Coprime.coprime_dvd_left small x.reduced).eq_one_of_dvd right
      omega
    exact join (shear a b) (enter live cover a (by omega) (by omega))
  exact enter live cover a b unit

end MatrixMortality.FiveHalves
