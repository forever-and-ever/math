import Mathlib.Data.Rat.Cast.Order
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Two consecutive gaps from two base-64 digits

The digit j in a continued fraction is the run of additions after
one reciprocal in matrix order. At a digit boundary the current value
is 1 modulo 64. Its next base-64 digit fixes j modulo 64.
-/

namespace MatrixMortality.Fuse

/-- Rationals integral at two. -/
def Local (x : ℚ) : Prop := ∃ u v : ℤ, Odd v ∧ x * v = u

namespace Local

variable {x y : ℚ}

theorem int (u : ℤ) : Local u := ⟨u, 1, odd_one, by simp⟩

theorem nat (u : ℕ) : Local u := by simpa using int u

theorem num (u : ℕ) [u.AtLeastTwo] : Local (OfNat.ofNat u : ℚ) := by
  rw [← Nat.cast_ofNat]
  exact nat u

theorem add (h : Local x) (g : Local y) : Local (x+y) := by
  obtain ⟨a,b,hb,ha⟩ := h
  obtain ⟨c,d,hd,hc⟩ := g
  refine ⟨a*d+c*b,b*d,hb.mul hd,?_⟩
  push_cast
  linear_combination d * ha + b * hc

theorem sub (h : Local x) (g : Local y) : Local (x-y) := by
  obtain ⟨a,b,hb,ha⟩ := h
  obtain ⟨c,d,hd,hc⟩ := g
  refine ⟨a*d-c*b,b*d,hb.mul hd,?_⟩
  push_cast
  linear_combination d * ha - b * hc

theorem mul (h : Local x) (g : Local y) : Local (x*y) := by
  obtain ⟨a,b,hb,ha⟩ := h
  obtain ⟨c,d,hd,hc⟩ := g
  refine ⟨a*c,b*d,hb.mul hd,?_⟩
  push_cast
  rw [mul_mul_mul_comm, ha, hc]

theorem pow (h : Local x) (n : ℕ) : Local (x^n) := by
  obtain ⟨a,b,hb,ha⟩ := h
  refine ⟨a^n,b^n,hb.pow,?_⟩
  push_cast
  rw [← mul_pow, ha]

theorem ratio (h : Local x) {d : ℤ} (hd : Odd d) : Local (x/d) := by
  obtain ⟨a,b,hb,ha⟩ := h
  have dn : (d : ℚ) ≠ 0 := by
    exact_mod_cast (show d ≠ 0 by have := Int.odd_iff.mp hd; omega)
  refine ⟨a,b*d,hb.mul hd,?_⟩
  push_cast
  rw [mul_comm (b : ℚ), ← mul_assoc, div_mul_cancel₀ _ dn, ha]

theorem unit {d : ℤ} (hd : Odd d) (h : Local x) : Local (1/(d+64*x)) := by
  obtain ⟨a,b,hb,ha⟩ := h
  have e : Odd (d*b+64*a) :=
    (hd.mul hb).add_even ⟨32*a, by ring⟩
  have dn : ((d*b+64*a : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast (show d*b+64*a ≠ 0 by have := Int.odd_iff.mp e; omega)
  have eq : ((d*b+64*a : ℤ) : ℚ) = (d+64*x)*b := by
    push_cast
    linear_combination -64 * ha
  have hn := (mul_ne_zero_iff.mp (eq ▸ dn)).1
  exact ⟨b, d*b+64*a, e, by rw [eq, ← mul_assoc, div_mul_cancel₀ _ hn, one_mul]⟩

theorem multiple {d : ℤ} (h : Local (d/64)) : (64 : ℤ) ∣ d := by
  obtain ⟨a,b,⟨t,ht⟩,ha⟩ := h
  have cp : IsCoprime 2 b := ⟨-t, 1, by rw [ht]; ring⟩
  have power : IsCoprime 64 b := by simpa using cp.pow_left (m := 6)
  have eq : (d : ℚ)*b = 64*a := by linear_combination 64 * ha
  exact power.dvd_of_dvd_mul_right ⟨a, by exact_mod_cast eq⟩

end Local

/-- One plus a multiple of 64. -/
def Lane (x : ℚ) := Local ((x-1)/64)

/-- The next digit before subtracting the rest of the continued fraction. -/
def fee (x : ℚ) := 13545/(64*x)-41/64

/-- The next gap is d modulo 64. -/
def Seal (x : ℚ) (d : ℤ) := Local ((105*((x-1)/64)-210+d)/64)

variable {x y : ℚ} {d : ℤ}

theorem Lane.localRat (h : Lane x) : Local x := by
  convert ((Local.num 64).mul h).add (Local.nat 1) using 1
  push_cast
  ring

theorem Lane.inv (h : Lane x) : Local (1/x) := by
  have e := Local.unit (d := 1) odd_one h
  rwa [Int.cast_one, mul_div_cancel₀ _ (by norm_num : (64 : ℚ) ≠ 0),
    add_sub_cancel] at e

theorem Lane.ne (h : Lane x) : x ≠ 0 := by
  rintro rfl
  have e : Local (((-1 : ℤ) : ℚ)/64) := by simpa [Lane] using h
  have := Local.multiple e
  omega

theorem Lane.shift (h : Lane x) (z : Local y) : Lane (x+64*y) := by
  unfold Lane at h ⊢
  convert h.add z using 1
  ring

theorem Lane.paid (h : Lane x) : Local (Fuse.fee x) := by
  have e := ((Local.num 211).sub ((Local.num 41).mul h)).mul h.inv
  convert e using 1
  unfold Fuse.fee
  field_simp [h.ne]
  ring

theorem Lane.seal_iff (h : Lane x) : Seal x d ↔ Local ((fee x-1-d)/64) := by
  unfold Seal
  have corr := (Local.int d).mul h
  constructor
  · intro he
    convert (he.add corr).mul ((Local.nat 0).sub h.inv) using 1
    norm_num [Fuse.fee]
    field_simp [h.ne]
    ring
  · intro he
    convert ((Local.nat 0).sub (he.mul h.localRat)).sub corr using 1
    norm_num [Fuse.fee]
    field_simp [h.ne]
    ring

theorem Seal.shift (h : Seal x d) (j : ℤ) : Seal (x+64*j) (d-105*j) := by
  unfold Seal at h ⊢
  convert h using 1
  push_cast
  ring

theorem Seal.lane (h : Seal y d) : Lane y := by
  unfold Lane
  have v := (((Local.num 64).mul h).add (Local.num 210)).sub (Local.int d)
  convert v.ratio (d := 105) (by decide) using 1
  push_cast
  ring

/-- A starting point separated from the clock readings. -/
structure Source where
  /-- Affine coordinate of the initial line. -/
  point : ℚ
  lane : Lane point
  lo : 9/10 ≤ point
  isolated : point = 1 ∨ point ≤ 97/100

theorem Source.hi (r : Source) : r.point ≤ 1 := by
  rcases r.isolated with h | h <;> linarith only [h]

theorem Source.bound (r : Source) : fee r.point < 300 := by
  have lo := r.lo
  rw [fee, sub_lt_iff_lt_add, div_lt_iff₀ (by linarith only [lo])]
  linarith only [lo]

/-- Value of a list of gaps. -/
def value (r : Source) : List ℕ → ℚ
  | [] => r.point
  | j :: w => 13545/(41+64*(j+value r w))

variable {r : Source}

theorem value_bound (r : Source) (w : List ℕ) : 0 < value r w ∧ value r w < 331 := by
  induction w with
  | nil => rw [value]; constructor <;> linarith only [r.lo,r.hi]
  | cons j w ih =>
    have lo := ih.1
    have h : 0 < 41+64*((j : ℚ)+value r w) := by positivity
    rw [value]
    exact ⟨div_pos (by norm_num) h, (div_lt_iff₀ h).mpr (by linarith [Nat.cast_nonneg (α := ℚ) j])⟩

theorem value_lane (r : Source) (w : List ℕ) : Lane (value r w) := by
  induction w with
  | nil => exact r.lane
  | cons j w ih =>
    have ha := (Local.nat j).add ih.localRat
    have hn := Local.unit (d := 41) (by decide) ha
    have lo := (value_bound r w).1
    unfold Lane
    convert ((Local.num 211).sub ha).mul hn using 1
    norm_num [value]
    field_simp
    ring

theorem digit {x : ℚ} {j : ℕ} {w : List ℕ} (h : x ≠ 0) :
    value r (j :: w) = x ↔ fee x = j+value r w := by
  have lo := (value_bound r w).1
  have hn : 41+64*((j : ℚ)+value r w) ≠ 0 := by positivity
  rw [value, div_eq_iff hn, fee, sub_eq_iff_eq_add,
    div_eq_iff (mul_ne_zero (by norm_num) h)]
  constructor <;> intro eq <;> linear_combination eq

theorem charge {w : List ℕ} (hv : value r w = y) (h : y ≠ r.point) :
    ∃ (j : ℕ) (z : List ℕ), fee y = j+value r z ∧ w = j :: z := by
  cases w with
  | nil => exact False.elim (h hv.symm)
  | cons j z =>
    have hp := (value_bound r (j::z)).1
    exact ⟨j, z, (digit (hv ▸ hp.ne')).mp hv, rfl⟩

theorem Seal.demand {z : List ℕ} {j : ℕ}
    (h : Seal y d) (e : fee y = j+value r z) (hy : Lane y) :
    (64 : ℤ) ∣ d-j := by
  have t := ((hy.seal_iff.mp h).sub (value_lane r z)).mul (Local.int (-1))
  refine Local.multiple ?_
  convert t using 1
  rw [e]
  push_cast
  ring

end MatrixMortality.Fuse
