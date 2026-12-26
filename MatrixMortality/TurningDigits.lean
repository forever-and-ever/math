import MatrixMortality.PowerWindow
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Turning a digit block backwards

A real interval of consecutive offsets gives a second control: the
length of the block. Its powers can vary through a neighborhood of one
independently at every prime of a fixed packet. The larger the target
denominator in that packet, the finer the real mesh of preimages,
even after prescribing a ball at every prime of the base.
-/

namespace MatrixMortality.TurningDigits

open PowerSlice

variable {b m D H s h : ℕ} {l r : ℚ} {X Y : ℤ}

/-- Multiples of m suffice for every depth in the packet D. -/
def Turns (b m D : ℕ) : Prop :=
  ∀ u : ℤ, 1 ≡ u [ZMOD (D : ℤ)] → ∀ h N : ℕ, ∃ k ≥ N, m ∣ k ∧
    (b : ℤ)^k ≡ u [ZMOD (D : ℤ)^h]

/-- One fixed precision suffices for all denominators supported on L. -/
theorem precision {L : ℕ} (base : 1 < b) (period : 0 < m)
    (packet : 0 < L) (clean : L.Coprime b) :
    ∃ D : ℕ, 0 < D ∧ L ∣ D ∧ D.Coprime b ∧ Turns b m D := by
  have avoid : L.Coprime (b * 1) := by simpa using clean
  obtain ⟨D, pos, full, away, window⟩ := powerWindow base period packet avoid 0
  refine ⟨D, pos, full, by simpa using away, ?_⟩
  intro u small h N
  obtain ⟨x, y, live, reach⟩ := window u (by simpa using small) h
  have far : N ≤ m * (x + y*N) :=
    (Nat.le_mul_of_pos_left N live).trans ((Nat.le_add_left _ _).trans
      (Nat.le_mul_of_pos_left _ period))
  exact ⟨_, far, dvd_mul_right _ _, by simpa using reach N⟩

/-- The map z ↦ bᵏ z − a takes x to y, with the offset in the band. -/
def Landing (b k : ℕ) (l r x y : ℚ) : Prop :=
  ∃ a : ℤ, (b : ℚ)^k * x - a = y ∧ (b : ℚ)^k * l < a ∧ (a : ℚ) < b^k * r

private theorem margin (base : 1 < b) {x : ℚ} (left : l < x) (right : x < r) (y : ℚ) :
    ∃ n : ℕ, ∀ k ≥ n, (b : ℚ)^k * l < b^k * x - y ∧ b^k * x - y < b^k * r := by
  have gap := lt_min (sub_pos.mpr left) (sub_pos.mpr right)
  let n := ⌊|y| / min (x-l) (r-x)⌋₊ + 1
  have large : |y| / min (x-l) (r-x) < n := Nat.lt_succ_floor _
  refine ⟨n, ?_⟩
  intro k late
  have bound : n ≤ b^k :=
    late.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left base k))
  have small := (div_lt_iff₀ gap).mp
    (large.trans_le (show (n : ℚ) ≤ b^k by exact_mod_cast bound))
  have lo := small.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  have hi := small.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  constructor
  · linarith only [lo, le_abs_self y]
  · linarith only [hi, neg_le_abs y]

private theorem whole (base : 1 < b) (pos : 0 < H) (clean : IsCoprime (b : ℤ) (H : ℤ))
    {k : ℕ} (late : s ≤ k) (hit : (b : ℤ)^k * X ≡ b^s * Y [ZMOD (H : ℤ)]) :
    ∃ a : ℤ, (b : ℚ)^k * (X / ((b : ℚ)^s * H)) - a = Y / (H : ℚ) := by
  have low : (b : ℤ)^s ∣ (b : ℤ)^k * X - b^s * Y :=
    dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow _ late) X) (dvd_mul_right _ _)
  obtain ⟨a, ha⟩ := clean.pow_left.mul_dvd low hit.symm.dvd
  have cast : (b : ℚ)^k * X - b^s * Y = b^s * H * (a : ℚ) := by exact_mod_cast ha
  refine ⟨a, ?_⟩
  field_simp
  linarith only [cast]

/-- A finite relative match at the denominator primes suffices. There is no
constraint on the input denominator at primes of the base. -/
theorem land (base : 1 < b) (turn : Turns b m D) (away : D.Coprime b)
    (pos : 0 < H) (support : (H : ℤ) ∣ (D : ℤ)^h)
    (left : l < X / ((b : ℚ)^s * H)) (right : X / ((b : ℚ)^s * H) < r)
    {u : ℤ} (near : 1 ≡ u [ZMOD (D : ℤ)]) (matchY : u * X ≡ b^s * Y [ZMOD (H : ℤ)])
    (N : ℕ) : ∃ k ≥ N, m ∣ k ∧ Landing b k l r (X / ((b : ℚ)^s * H)) (Y / (H : ℚ)) := by
  obtain ⟨n, room⟩ := margin base left right (Y / (H : ℚ))
  obtain ⟨k, late, count, congr⟩ := turn u near h (N+n+s)
  have unit : IsCoprime (b : ℤ) (D : ℤ) := by simpa using away.symm
  have clean := IsCoprime.of_isCoprime_of_dvd_right unit.pow_right support
  have hit := ((congr.of_dvd support).mul_right X).trans matchY
  obtain ⟨a, eq⟩ := whole base pos clean (by omega : s ≤ k) hit
  obtain ⟨lo, hi⟩ := room k (by omega)
  exact ⟨k, by omega, count, a, eq, by linarith only [lo, eq], by linarith only [hi, eq]⟩

private theorem align {d z t q : ℤ} (support : q ∣ d^h) (unit : IsCoprime t q)
    (matchZ : z ≡ t [ZMOD d]) :
    ∃ u : ℤ, 1 ≡ u [ZMOD d] ∧ u * z ≡ t [ZMOD q] := by
  obtain ⟨a, c, bez⟩ := unit
  have almost : 1 + z * -a ≡ a * (t-z) [ZMOD q] := by
    refine Int.modEq_iff_add_fac.mpr ⟨-c, ?_⟩
    linear_combination bez
  have zero : q ∣ (a * (t-z))^h := support.trans
    (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right matchZ.dvd _) h)
  have nil := Int.modEq_zero_iff_dvd.mp ((almost.pow h).trans (Int.modEq_zero_iff_dvd.mpr zero))
  have invert := IsCoprime.of_isCoprime_of_dvd_right
    (isCoprime_one_right.add_mul_left_right (-a) (x := z)).pow_right nil
  obtain ⟨v, w, inv⟩ := invert
  obtain ⟨r, hr⟩ := Int.modEq_iff_add_fac.mp matchZ
  refine ⟨1+d*(r*v), Int.modEq_add_fac_self.symm, Int.modEq_iff_add_fac.mpr ⟨d*r*w, ?_⟩⟩
  linear_combination hr - d*r*inv

private theorem mesh {d : ℤ} (step : 0 < d) (wide : (d : ℚ) < r - l) (z : ℤ) :
    ∃ X : ℤ, X ≡ z [ZMOD d] ∧ l < X ∧ (X : ℚ) < r := by
  let i := ⌊(l-z)/(d : ℚ)⌋ + 1
  have dp : 0 < (d : ℚ) := by exact_mod_cast step
  have up := (div_lt_iff₀ dp).mp (Int.lt_floor_add_one ((l-z)/(d : ℚ)))
  have down := (le_div_iff₀ dp).mp (Int.floor_le ((l-z)/(d : ℚ)))
  refine ⟨z + d*i, Int.modEq_add_fac_self, ?_, ?_⟩
  · simp only [i, Int.cast_add, Int.cast_mul, Int.cast_one]
    linarith only [up]
  · simp only [i, Int.cast_add, Int.cast_mul, Int.cast_one]
    linarith only [down, wide]

/-- Take a preimage of Y/H in the real interval and in the ball
bˢ x ≡ c modulo bᵗ. The numerator constraint at D costs a fixed
factor in the mesh, independent of the depth h. -/
theorem steer (base : 1 < b) (turn : Turns b m D) (away : D.Coprime b)
    (dp : 0 < D) (pos : 0 < H) (support : (H : ℤ) ∣ (D : ℤ)^h)
    (reduced : IsCoprime Y (H : ℤ)) (t : ℕ) (c : ℤ)
    (wide : (D : ℚ) * b^t < (r-l) * (b^s * (H : ℚ))) (N : ℕ) :
    ∃ X : ℤ, X ≡ b^s * Y [ZMOD (D : ℤ)] ∧ X ≡ H * c [ZMOD (b : ℤ)^t] ∧
      l < X / ((b : ℚ)^s * H) ∧ X / ((b : ℚ)^s * H) < r ∧
      ∃ k ≥ N, m ∣ k ∧ Landing b k l r (X / ((b : ℚ)^s * H)) (Y / (H : ℚ)) := by
  have unit : IsCoprime (b : ℤ) (D : ℤ) := by simpa using away.symm
  obtain ⟨z, lead, ball⟩ := crt (unit.symm.pow_right (n := t)) (b^s * Y) (H * c)
  have room : ((↑((D : ℤ) * (b : ℤ)^t)) : ℚ) < r * (b^s * (H : ℚ)) - l * (b^s * (H : ℚ)) := by
    simpa only [sub_mul, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using wide
  obtain ⟨X, hx, lo, hi⟩ := mesh (by positivity) room z
  have low := (lt_div_iff₀ (by positivity)).mpr lo
  have high := (div_lt_iff₀ (by positivity)).mpr hi
  have matchZ := (hx.of_mul_right _).trans lead
  have clean := IsCoprime.of_isCoprime_of_dvd_right unit.pow_right support
  obtain ⟨u, near, matchY⟩ := align support (clean.pow_left.mul_left reduced) matchZ
  exact ⟨X, matchZ, (hx.of_mul_left _).trans ball, low, high,
    land base turn away pos support low high near matchY N⟩

end MatrixMortality.TurningDigits
