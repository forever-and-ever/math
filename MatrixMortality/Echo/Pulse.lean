import MatrixMortality.RationalDigitIsolation

/-!
# Alternating pulses

A wait of k advances the output clock by k and its commit reverses the
sign. At a repeated position successive pulses therefore cancel in pairs.
-/

namespace MatrixMortality.Echo

open RationalBlock

/-- Signed sum of the pulses at the ends of the waits. -/
def pulse (r : ℚ) : List ℕ → ℚ
  | [] => 0
  | k :: ks => (-r)^k * (1-pulse r ks)

/-- The output clock after the commits in a word. -/
def gain (r : ℚ) (ks : List ℕ) := (-1:ℚ)^ks.length * (-r)^ks.sum

variable (r : ℚ)

theorem gain_cons (k : ℕ) (ks : List ℕ) :
    gain r (k::ks) = -(-r)^k*gain r ks := by
  simp only [gain,List.sum_cons,List.length_cons,pow_add,pow_succ]
  ring

theorem gain_append (a b : List ℕ) :
    gain r (a++b)=gain r a*gain r b := by
  simp only [gain,List.sum_append,List.length_append,pow_add]
  ring

theorem pulse_append (a b : List ℕ) :
    pulse r (a++b)=pulse r a+gain r a*pulse r b := by
  induction a with
  | nil => simp [pulse,gain]
  | cons k a ih =>
    rw [List.cons_append,pulse,pulse,ih,gain_cons]
    ring

theorem neg_pow_of_even {n : ℕ} (h : n%2=0) : (-r)^n=r^n := by
  exact (even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero h)).neg_pow r

theorem neg_pow_of_odd {n : ℕ} (h : n%2=1) : (-r)^n=-(r^n) := by
  exact (Nat.odd_iff.mpr h).neg_pow r

theorem pulse_even {n : ℕ} (even : n%2=0) :
    pulse r (List.replicate n 0)=0 ∧ gain r (List.replicate n 0)=1 := by
  obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero even
  clear even
  induction k with
  | zero => simp [pulse,gain]
  | succ k ih =>
    rw [Nat.mul_succ,List.replicate_succ,List.replicate_succ,gain_cons,gain_cons]
    simp [pulse,ih.1,ih.2]

theorem pulse_odd {n : ℕ} (odd : n%2=1) :
    pulse r (List.replicate n 0)=1 := by
  obtain _|n := n
  · contradiction
  rw [List.replicate_succ,pulse,(pulse_even r (by omega : n%2=0)).1]
  simp

/-- Potential preserved by a regular wait. -/
def rest (r : ℚ) (b : ℕ) := -(r^b)/(1-r^b)

theorem steady (b n : ℕ) (odd : b%2=1) (unit : 1-r^b≠0) :
    pulse r (List.replicate n b) + gain r (List.replicate n b)*rest r b=rest r b ∧
      gain r (List.replicate n b)=(r^b)^n := by
  induction n with
  | zero => simp [pulse,gain]
  | succ n ih =>
    rw [List.replicate_succ,pulse,gain_cons,neg_pow_of_odd r odd]
    refine ⟨?_,by rw [ih.2,pow_succ]; ring⟩
    have fix : -r^b+r^b*rest r b=rest r b := by
      unfold rest
      field_simp
      ring
    linear_combination r^b * ih.1 + fix

end MatrixMortality.Echo
