import MatrixMortality.RationalBlockSource
import MatrixMortality.RationalDigitIsolation

/-!
# Protected block digits for the universal tag tape

The terminal marker is a strict maximum even amongst *unbounded* unary guesses
once the isolation theorem has identified the competing coefficients.
-/

namespace MatrixMortality.RationalBlock

/-- The width is b+1; the extra exponent leaves room for the terminal marker. -/
def num (b : ℕ) : ℕ := 2 ^ (b + 5)

/-- The odd denominator, coprime to the even numerator. -/
def den (b : ℕ) : ℕ := 2 * num b - 1

/-- The contracting rational position weight for one tape letter. -/
def radix (b : ℕ) : ℚ := num b / (den b : ℚ)

/-- The common denominator clearing a whole width-b+1 digit. -/
def scale (b : ℕ) : ℕ := den b ^ b

/-- The maximum protected integer digit, reached only at the terminal boundary. -/
def marker (b : ℕ) : ℕ := 8 * scale b

/-- The source symbols have distinct parity and positive weight. -/
def digit : TagLetter → ℕ
  | .b => 2
  | .c => 1

theorem num_large (b : ℕ) : 32 ≤ num b := by
  unfold num
  rw [pow_add]
  have pos : 0 < 2 ^ b := by positivity
  omega

theorem den_eq (b : ℕ) : den b + 1 = 2 * num b := by
  have := num_large b
  unfold den
  omega

theorem den_pos (b : ℕ) : 0 < den b := by
  have := den_eq b
  have := num_large b
  omega

theorem radix_pos (b : ℕ) : 0 < radix b := by
  unfold radix
  exact div_pos (by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 32) (num_large b))
    (by exact_mod_cast den_pos b)

theorem radix_bound (b : ℕ) : radix b ≤ 2 / 3 := by
  have pos : (0 : ℚ) < den b := by exact_mod_cast den_pos b
  have h1 : (den b : ℚ) + 1 = 2 * num b := by exact_mod_cast den_eq b
  have h2 : (32 : ℚ) ≤ num b := by exact_mod_cast num_large b
  exact (div_le_iff₀ pos).2 (by linarith)

theorem coprime_base (b : ℕ) : Nat.Coprime (num b) (den b) := by
  apply Nat.isCoprime_iff_coprime.mp
  refine ⟨2, -1, ?_⟩
  have h : (den b : ℤ) + 1 = 2 * num b := by exact_mod_cast den_eq b
  linarith

theorem marker_protected (b : ℕ) :
    marker b < num b ^ (b+1) ∧ marker b < den b ^ (b+1) := by
  have bound : den b ≤ 2 * num b := by have := den_eq b; omega
  have num_pos : 0 < num b := lt_of_lt_of_le (by decide) (num_large b)
  have room : 8 * 2 ^ b < num b := by
    unfold num
    rw [pow_add]
    have pos : 0 < 2 ^ b := by positivity
    omega
  have small : marker b < num b ^ (b+1) := calc
    marker b ≤ 8 * (2 * num b) ^ b :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)
    _ = (8 * 2 ^ b) * num b ^ b := by rw [mul_pow, Nat.mul_assoc]
    _ < num b * num b ^ b := Nat.mul_lt_mul_of_pos_right room (pow_pos num_pos _)
    _ = num b ^ (b+1) := by rw [pow_succ, Nat.mul_comm]
  exact ⟨small, lt_of_lt_of_le small (Nat.pow_le_pow_left (by
    have := den_eq b; have := num_large b; omega) _)⟩

/-- Homogeneous numerator of a zero-padded block of k digits. -/
def packed (p q : ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | _+1, [] => 0
  | k+1, a :: ds => a * q ^ k + p * packed p q k ds

private theorem packed_eq (p q : ℕ) (pos : 0 < q) (k : ℕ) (ds : List ℕ)
    (bound : ds.length ≤ k + 1) :
    (packed p q (k+1) ds : ℚ) = q ^ k * value (p / (q : ℚ)) ds := by
  induction k generalizing ds with
  | zero =>
    cases ds with
    | nil => simp [packed, value]
    | cons a ds =>
      have empty : ds = [] := List.length_eq_zero_iff.mp (by simpa using bound)
      simp [empty, packed, value]
  | succ k ih =>
    cases ds with
    | nil => simp [packed, value]
    | cons a ds =>
      simp only [packed, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, value]
      rw [ih ds (by simpa using bound), pow_succ]
      field_simp

/-- The integer stored for at most one stroke of digits. -/
def block (b : ℕ) (ds : List ℕ) : ℕ :=
  packed (num b) (den b) (b+1) ds

theorem block_eq (b : ℕ) (ds : List ℕ) (bound : ds.length ≤ b+1) :
    (block b ds : ℚ) = scale b * value (radix b) ds := by
  simpa [block, scale, radix] using packed_eq (num b) (den b) (den_pos b) b ds bound

/-- Least-significant-first value of a tag word at the letter radix. -/
def letterValue (b : ℕ) (t : List TagLetter) : ℚ := value (radix b) (t.map digit)

/-- The canonical unary run length for a complete stroke. -/
def full (b : ℕ) (stroke : Stroke TagLetter (b+1)) : ℕ :=
  block b (stroke.letters.map digit)

/-- The final block, including the marker after the unconsumed remainder. -/
def last (b : ℕ) (tail : List TagLetter) : ℕ :=
  block b (tail.map digit ++ [8])

private theorem val_bound (b : ℕ) (letters : List TagLetter) (endValue : ℚ)
    (he : endValue ≤ 8) :
    letterValue b letters + radix b ^ letters.length * endValue ≤ 8 ∧
      (letters ≠ [] → letterValue b letters + radix b ^ letters.length * endValue < 8) := by
  induction letters with
  | nil => simp [letterValue, value, he]
  | cons a t ih =>
    have hd : (digit a : ℚ) ≤ 2 := by cases a <;> norm_num [digit]
    have positive := radix_pos b
    have bounded := mul_le_mul_of_nonneg_left ih.1 positive.le
    have rbound := radix_bound b
    have lt : (digit a : ℚ) + radix b * (letterValue b t + radix b ^ t.length * endValue) < 8 := by
      linarith
    have form : letterValue b (a :: t) + radix b ^ (a :: t).length * endValue =
        digit a + radix b * (letterValue b t + radix b ^ t.length * endValue) := by
      simp [letterValue, value, pow_succ]
      ring
    exact ⟨form ▸ lt.le, fun _ => form ▸ lt⟩

theorem full_eq (b : ℕ) (st : Stroke TagLetter (b+1)) :
    (full b st : ℚ) = scale b * letterValue b st.letters :=
  block_eq b _ (by simp)

theorem last_eq (b : ℕ) (tail : List TagLetter) (small : tail.length ≤ b) :
    (last b tail : ℚ) = scale b * (letterValue b tail + radix b ^ tail.length * 8) := by
  rw [last, block_eq _ _ (by simp; omega), value_append]
  simp [letterValue, value]

theorem full_lt (b : ℕ) (st : Stroke TagLetter (b+1)) : full b st < marker b := by
  have h := (val_bound b st.letters 0 (by norm_num)).2 (by simp [Stroke.letters])
  have pos : (0 : ℚ) < scale b := by unfold scale; exact_mod_cast pow_pos (den_pos b) b
  have ans : (full b st : ℚ) < 8 * scale b := by rw [full_eq]; nlinarith
  exact_mod_cast ans

theorem last_le (b : ℕ) (tail : List TagLetter) (small : tail.length ≤ b) :
    last b tail ≤ marker b ∧ (marker b ≤ last b tail → tail = []) := by
  have h := val_bound b tail 8 (by norm_num)
  have pos : (0 : ℚ) < scale b := by unfold scale; exact_mod_cast pow_pos (den_pos b) b
  have eqn := last_eq b tail small
  have le : (last b tail : ℚ) ≤ 8 * scale b := by nlinarith [h.1]
  refine ⟨by exact_mod_cast le, fun high => ?_⟩
  by_contra ne
  have hi : (8 : ℚ) * scale b ≤ last b tail := by exact_mod_cast high
  nlinarith [h.2 ne]

@[simp] theorem last_nil (b : ℕ) : last b [] = marker b := by
  have empty : packed (num b) (den b) b [] = 0 := by cases b <;> rfl
  simp [last, block, packed, scale, marker, empty]

theorem full_expansion (b : ℕ) (st : Stroke TagLetter (b+1)) :
    ∃ n, full b st = digit st.head * scale b + num b * n := by
  exact ⟨_, rfl⟩

end MatrixMortality.RationalBlock
