import Planar.RelayDrawing
import Planar.RelayFunding

/-!
# Cancelling the variable part of a prefix denominator

Each peeled digit can introduce powers of the numerator of the
radix. At any physical comparison the residual is integral at the
test prime. Choose that prime as the whole numerator, up to sign,
so no new denominator survives at the comparison.
-/

namespace Planar.Relay
open MatrixMortality ReturnHinge

/-- A presentation of the physical radix in which every integral
coefficient has denominator coprime to the numerator. -/
structure Vacuum (m : Rig) where
  /-- Numerator of one complete physical digit. -/
  num : ℤ
  /-- Multiplier clearing the physical digit. -/
  den : ℤ
  line : (den : ℚ)*m.r = num
  coprime : ∀ x ∈ m.place.ring, IsCoprime num (x.den:ℤ)

namespace Vacuum

theorem primitive {p : ℕ} [hp : Fact p.Prime] {x : ℚ} (h : x ∈ Place.integers p) :
    IsCoprime (p:ℤ) (x.den:ℤ) := by
  change 0 ≤ padicValRat p x at h
  by_cases hx : x = 0
  · simpa [hx] using (isCoprime_one_right (x := (p:ℤ)))
  refine Nat.Coprime.isCoprime (hp.out.coprime_iff_not_dvd.mpr ?_)
  intro div
  have fresh : ¬(p:ℤ) ∣ x.num := by
    intro bad
    have numerator : p ∣ x.num.natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr bad
    exact Nat.not_coprime_of_dvd_of_dvd hp.out.one_lt numerator div x.reduced
  have unit := (PadicValuation.intCast_isUnit_of_not_dvd fresh).2
  have val := padicValRat.mul (p := p) (by exact_mod_cast x.den_ne_zero : (x.den:ℚ) ≠ 0) hx
  rw [x.den_mul_eq_num,unit,padicValRat.of_nat] at val
  have pos := one_le_padicValNat_of_dvd x.den_ne_zero div
  omega

/-- Taking the free numerator parameter itself prime is sufficient. -/
def fromPrime (m : Rig) {p N : ℕ} [Fact p.Prime]
    (q : m.q = radix N p) (ring : m.place.ring = Place.integers p) : Vacuum m where
  num := -((p:ℤ)^7)
  den := ((N:ℤ)*p+1)^7
  line := by
    rw [Rig.r,q,radix]
    push_cast
    field_simp
  coprime := by
    intro x h
    rw [ring] at h
    exact (primitive h).pow_left.neg_left

variable {m : Rig} {x : ℚ} {h : ℤ} (v : Vacuum m)

/-- Arbitrary loss of powers at intermediate unprotected positions. -/
def Credit (x : ℚ) (h : ℤ) := ∃ n : ℕ, Lattice.Clears (h*v.num^n) x

theorem fixed (c : Lattice.Clears h x) : v.Credit x h :=
  ⟨0,by rwa [pow_zero,mul_one]⟩

theorem cancel (c : v.Credit x h) (ok : x ∈ m.place.ring) : Lattice.Clears h x := by
  obtain ⟨n,paid⟩ := c
  have fixed : Lattice.Clears (x.den:ℤ) x := ⟨x.num,by simp⟩
  have upper := fixed.scale h
  rw [mul_comm] at upper
  exact paid.join upper (v.coprime _ ok).pow_left

end Vacuum
end Planar.Relay
