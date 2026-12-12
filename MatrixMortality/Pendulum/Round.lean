import MatrixMortality.Echo.Interpreter

/-!
# Reading a whole queue

One round of the binary table reads exactly the cells initially present.
The result is the concatenation of their outputs. The two clocks record
the input length and the output length, respectively.
-/

namespace MatrixMortality.Echo.Beacon

open RationalBlock
variable (p : Beacon)

/-- All commits made while reading a list of cells. -/
def score : ℕ → List Bool → List ℕ
  | _, [] => []
  | j, x::xs => p.clock j x ++ score (j+1) xs

/-- Cells produced in the same order. -/
def sent : ℕ → List Bool → List Bool
  | _, [] => []
  | j, x::xs => p.output j x ++ sent (j+1) xs

theorem score_length (j : ℕ) (xs : List Bool) :
    (p.score j xs).length=p.b*xs.length := by
  induction xs generalizing j with
  | nil => simp [score]
  | cons x xs ih => simp [score,clock_length,ih,Nat.mul_succ,add_comm]

theorem score_sum (j : ℕ) (xs : List Bool) :
    (p.score j xs).sum=p.b*(p.sent j xs).length := by
  induction xs generalizing j with
  | nil => simp [score,sent]
  | cons x xs ih => simp [score,clock_sum,sent,ih,mul_add]

theorem sent_even (j : ℕ) (xs : List Bool) : (p.sent j xs).length%2=0 := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    rw [sent,List.length_append,Nat.add_mod,output_even,ih]

theorem sent_le (j : ℕ) (xs : List Bool) :
    (p.sent j xs).length ≤ (2*p.period+2)*xs.length := by
  induction xs generalizing j with
  | nil => simp [sent]
  | cons x xs ih =>
    rw [sent,List.length_append,output_size,List.length_cons,Nat.mul_succ]
    have := ih (j+1)
    cases x <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem sent_blank (j n : ℕ) :
    p.sent j (List.replicate n false) = List.replicate (2*p.period*n) false := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,sent,ih,output,Nat.mul_succ,add_comm]
    simp only [Bool.false_eq_true,if_false,← List.replicate_add]
    congr 1
    omega

theorem score_gain (r : ℚ) (j : ℕ) (xs : List Bool) :
    gain r (p.score j xs)=(-1:ℚ)^xs.length*r^(p.b*(p.sent j xs).length) := by
  have odd := p.b_odd
  rw [gain,score_length,score_sum,neg_pow_of_even r
    (by rw [Nat.mul_mod,p.sent_even]; simp),pow_mul]
  rw [neg_pow_of_odd 1 odd,one_pow]

variable (s : Scale)

theorem score_value (j : ℕ) (xs : List Bool) :
    value s.r (p.score j xs)=p.readout s j+p.marks s.r xs-
      s.r^(p.b*xs.length)*p.readout s (j+xs.length) := by
  induction xs generalizing j with
  | nil => simp [score,value,marks]
  | cons x xs ih =>
    rw [score,value_append,clock_length,ih,value_clock,List.length_cons,
      show j+1+xs.length=j+(xs.length+1) by omega,
      show x::xs=[x]++xs from rfl,marks_append,List.length_singleton,Nat.mul_succ,pow_add]
    linear_combination -(p.drum_rotate s j)

theorem score_pulse (j : ℕ) (xs : List Bool) :
    (p.b:ℚ)*(-1:ℚ)^j*pulse s.r (p.score j xs) =
      -(p.bias s.r+p.b*phase j) + p.marks s.r (p.sent j xs) +
      (p.bias s.r+p.b*phase (j+xs.length))*s.r^(p.b*(p.sent j xs).length) := by
  induction xs generalizing j with
  | nil => simp [score,sent,pulse,marks,value]
  | cons x xs ih =>
    have beat : gain s.r (p.clock j x) = -s.r^(p.b*(p.output j x).length) := by
      simpa [score,sent,pow_one,gain_append,gain] using p.score_gain s.r j [x]
    rw [score,pulse_append,beat,sent,marks_append,List.length_append,Nat.mul_add,pow_add,
      List.length_cons,show j+(xs.length+1)=j+1+xs.length by omega]
    have tail := ih (j+1)
    rw [pow_succ] at tail
    linear_combination p.clock_pulse s.r j x (s.ne_one p.b_pos) +
      s.r^(p.b*(p.output j x).length)*tail

theorem score_cycle {xs : List Bool} (aligned : p.period ∣ xs.length) :
    value s.r (p.score 0 xs) =
      (1-s.r^(p.b*xs.length))*p.readout s 0 + p.marks s.r xs ∧
    (p.b:ℚ)*pulse s.r (p.score 0 xs) =
      (s.r^(p.score 0 xs).sum-1)*p.bias s.r+p.marks s.r (p.sent 0 xs) := by
  have ev : xs.length%2=0 := Nat.mod_eq_zero_of_dvd
    (dvd_trans (Nat.dvd_of_mod_eq_zero p.even) aligned)
  have call := p.score_pulse s 0 xs
  simp only [pow_zero,mul_one,zero_add,phase,ev,Nat.zero_mod,Nat.cast_zero] at call
  rw [score_value,zero_add,drum_reset _ _ (Nat.mod_eq_zero_of_dvd aligned),score_sum]
  exact ⟨by ring,by linear_combination call⟩

theorem score_small (j : ℕ) (xs : List Bool) :
    ∀ k ∈ p.score j xs, k≤2*p.b := by
  induction xs generalizing j with
  | nil => simp [score]
  | cons x xs ih =>
    intro k mem
    rcases List.mem_append.mp mem with one|more
    · obtain ⟨i,low,rfl⟩ := List.getElem_of_mem one
      have small : i<p.b := by rwa [clock_length] at low
      have eq := p.digit j x small
      rw [List.getD_eq_getElem _ _ low] at eq
      have := (p.limits (j*p.b+i)).1
      unfold bump at eq
      cases x <;> simp only [Bool.toNat_true,Bool.toNat_false] at eq <;> split at eq <;> omega
    · exact ih (j+1) _ more

end MatrixMortality.Echo.Beacon
