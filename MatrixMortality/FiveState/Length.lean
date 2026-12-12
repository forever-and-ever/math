import MatrixMortality.FiveState.Radix

/-!
# A denominator test for the end of the tape

After clearing the last place, every ordinary term contains a spare factor q.
The terminal term does not. This forces the two lengths to agree before we
compare block digits.
-/

namespace MatrixMortality.FiveState

open RationalBlock

/-- One shifted production per guessed wait, including the very first one. -/
def stream (body : List TagLetter) (w : List ℕ) :=
  w.flatMap (output body ∘ head)

/-- The all-b word has value zero. -/
def bit : TagLetter → ℕ
  | .b => 0
  | .c => 1

namespace Radix

variable (c : Radix)

/-- Unscaled letter evaluation, least significant position first. -/
def letters (T : List TagLetter) : ℚ := value c.r (T.map bit)

theorem letters_append (T U : List TagLetter) :
    c.letters (T ++ U) = c.letters T + c.r ^ T.length * c.letters U := by
  simp [letters, value_append]

/-- The guessed tape value, net of the fixed shift. -/
def charge : List ℕ → ℚ
  | [] => 0
  | n :: w => (n - (c.B : ℚ)) / c.s + c.R * charge w

/-- Input value with its terminal marker. -/
def input (w : List ℕ) : ℚ := c.charge w + (1 - c.R ^ w.length) / c.D

/-- Output value with the same terminal marker. -/
def bill (T : List TagLetter) : ℚ := c.letters T + (1 - c.r ^ T.length) / c.D

/-- The initial unit is a virtual c at the head of the first output. -/
def Hit (body : List TagLetter) (w : List ℕ) : Prop :=
  c.input w = 1 + c.bill (stream body w)

theorem qQ : (0 : ℚ) < c.q := by exact_mod_cast Nat.zero_lt_of_lt c.q_pos

theorem sQ : (0 : ℚ) < c.s := by exact_mod_cast c.s_pos

theorem dQ : (0 : ℚ) < c.D := by exact_mod_cast c.D_pos

theorem r_clear (n : ℕ) : (c.q : ℚ)^n * c.r^n = (c.p : ℚ)^n := by
  have := c.qQ
  rw [← mul_pow, r, mul_div_cancel₀ _ this.ne']

theorem R_clear : (c.q : ℚ)^(c.b+1) * c.R = c.P := by
  rw [R, r_clear, P, Nat.cast_pow]

theorem letters_clear (T : List TagLetter) :
    ∃ z : ℕ, (c.q : ℚ)^T.length * c.letters T = c.q * (z : ℚ) := by
  induction T with
  | nil => exact ⟨0, by simp [letters, value]⟩
  | cons a t ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨c.q^t.length * bit a + c.p*z, ?_⟩
    have step : c.letters (a :: t) = bit a + c.r * c.letters t := rfl
    rw [step, List.length_cons, pow_succ]
    push_cast
    have hq := c.qQ
    unfold r
    field_simp
    linear_combination (c.p : ℚ) * hz

private theorem charge_clear (w : List ℕ) :
    ∃ z : ℤ, (c.q : ℚ)^((c.b+1)*w.length) * c.charge w = c.q * (z : ℚ) := by
  induction w with
  | nil => exact ⟨0, by simp [charge]⟩
  | cons n w ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨(c.q : ℤ)^((c.b+1)*w.length) * (n - (c.B : ℤ)) + c.P*z, ?_⟩
    rw [charge, List.length_cons, Nat.mul_succ, pow_add]
    push_cast
    have scale : (c.q : ℚ)^(c.b+1) = c.s * (c.q : ℚ) := by simp [s, pow_succ]
    have hq := c.sQ
    have first : (c.q : ℚ)^(c.b+1) * ((n - (c.B : ℚ))/c.s) =
        c.q * (n - (c.B : ℚ)) := by rw [scale]; field_simp
    linear_combination (c.q : ℚ)^((c.b+1)*w.length) * first +
      (c.q : ℚ)^((c.b+1)*w.length) * c.charge w * c.R_clear + (c.P : ℚ) * hz

private theorem last_place {i j : ℕ} {x y : ℚ} {n : ℤ}
    (hx : ∃ z : ℤ, (c.q : ℚ)^i * x = c.q * (z : ℚ))
    (hy : ∃ z : ℤ, (c.q : ℚ)^j * y = c.q * (z : ℚ))
    (eqn : x - c.r ^ i = y - c.r ^ j + n) : j ≤ i := by
  by_contra! lt
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j from lt)
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  have clear : (c.p : ℚ)^(i+1+k) =
      c.q * (b + (c.q : ℚ)^k * (c.p^i - c.q*a + (c.q : ℚ)^i*n)) := by
    have hi := c.r_clear i
    have hj := c.r_clear (i+1+k)
    have places : (c.q : ℚ)^(i+1+k) = (c.q : ℚ)^i * c.q * (c.q : ℚ)^k :=
      by rw [pow_add, pow_succ]
    linear_combination (c.q : ℚ)^i*c.q*(c.q : ℚ)^k * eqn +
      (c.q : ℚ)*(c.q : ℚ)^k * (hi - ha) + hb - hj +
      (c.r ^ (i+1+k) - y) * places
  have divides : c.q ∣ c.p^(i+1+k) := by
    refine Int.natCast_dvd_natCast.mp ⟨b + (c.q : ℤ)^k *
      ((c.p : ℤ)^i - c.q*a + (c.q : ℤ)^i*n), ?_⟩
    push_cast
    exact_mod_cast clear
  have unit := (c.coprime.pow_left (i+1+k)).symm.eq_one_of_dvd divides
  exact c.q_pos.ne unit.symm

theorem length_of_hit {body : List TagLetter} {w : List ℕ} (hit : c.Hit body w) :
    (stream body w).length = (c.b+1) * w.length := by
  let T := stream body w
  let k := (c.b+1)*w.length
  have left : ∃ z : ℤ, (c.q : ℚ)^k * (c.D * c.charge w) = c.q * (z : ℚ) := by
    obtain ⟨a, eqn⟩ := c.charge_clear w
    exact ⟨c.D*a, by push_cast; dsimp [k]; linear_combination (c.D : ℚ) * eqn⟩
  have right : ∃ z : ℤ, (c.q : ℚ)^T.length * (c.D * c.letters T) = c.q * (z : ℚ) := by
    obtain ⟨a, eqn⟩ := c.letters_clear T
    exact ⟨(c.D*a : ℕ), by push_cast; linear_combination (c.D : ℚ) * eqn⟩
  have balance : c.D * c.charge w - c.r^k = c.D * c.letters T - c.r^T.length + (c.D : ℤ) := by
    have e : c.charge w + (1-c.r^k)/c.D = 1 + (c.letters T + (1-c.r^T.length)/c.D) := by
      simpa only [Hit, input, bill, R, T, k, pow_mul] using hit
    have hd := c.dQ
    push_cast
    have cleared := (div_eq_iff hd.ne').mp (show (1 - c.r^k - (1 - c.r^T.length)) / c.D =
        1 + c.letters T - c.charge w by rw [sub_div]; linarith)
    linarith
  exact Nat.le_antisymm (c.last_place left right balance)
    (c.last_place (n := -(c.D : ℤ)) right left (by rw [Int.cast_neg]; linarith))

end Radix
end MatrixMortality.FiveState
