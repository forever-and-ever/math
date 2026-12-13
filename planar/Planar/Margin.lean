import Planar.Gap

/-! # A uniform budget for arbitrarily many reflections -/

namespace Planar.Shuttle.Scale
open Prism Mortality Compiler Tape Sieve
noncomputable section

variable {g : Scale} {b v : R} {k f : Nat} {d : Int}

/-- At remaining distance k, previous reflections have spent at most a
geometric tail beginning one position beyond k. -/
def Margin (g : Scale) (b : R) (k : Nat) := g.Tone b 1 (10000+200*g.radix^k)

theorem Tone.margin (den : g.Tone b 1) (k : Nat) : g.Margin b k :=
  den.relax (le_add_of_nonneg_right (mul_nonneg (by norm_num) (pow_pos g.positive _).le))

theorem Margin.spend (credit : g.Margin b k) (pulse : g.Pulse v d) (debt : f<k) :
    g.Margin (b-g.radix^k*v) f := by
  constructor
  · rw [sub_right_comm]
    exact dvd_sub credit.div (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
  · have cost : |g.radix^k*v|≤101*g.radix^k := by
      rw [abs_mul,abs_of_pos (pow_pos g.positive _),mul_comm]
      exact mul_le_mul_of_nonneg_right pulse.light (pow_pos g.positive _).le
    have drop := pow_le_pow_of_le_one g.positive.le g.light.le debt
    have saved : 200*g.radix^k*g.radix≤g.radix^k := by
      have h : 200*g.radix≤1 := by linarith only [g.tiny]
      linarith only [mul_le_mul_of_nonneg_left h (pow_pos g.positive k).le]
    rw [pow_succ] at drop
    rw [sub_right_comm]
    exact cap_sub credit.size cost (by linarith only [saved,drop,pow_pos g.positive k])

theorem Margin.room (credit : g.Margin b k) : g.Tone b 1 20000 :=
  credit.relax (by linarith only [pow_le_one₀ (n := k) g.positive.le g.light.le])

theorem room_at_reflection {u : R} (head : g.Pulse v d) (eq : g.radix^k*v=g.radix^span*u) :
    span≤k := by
  by_contra! bad
  have h := (pow_dvd_pow g.radix bad).trans (show g.radix^span ∣ g.radix^k*v from ⟨u,eq⟩)
  rw [pow_succ] at h
  exact of_unit head.unit (g.radix_dvd.trans ((mul_dvd_mul_iff_left (pow_ne_zero k g.radix_ne)).mp h))

end
end Planar.Shuttle.Scale
