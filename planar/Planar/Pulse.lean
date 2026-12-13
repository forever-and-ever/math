import Planar.Link

/-! # The exact window of the pulse reader -/

namespace Planar.Shuttle.Scale
open Prism Mortality Compiler Tape Sieve
noncomputable section

/-- A nonzero, carry-free leading coefficient. -/
structure Pulse (g : Scale) (v : R) (d : Int) : Prop where
  tone : g.Tone v d
  nz : d≠0
  small : |d|<100

variable {g : Scale} {v b r : R} {d : Int}

theorem Pulse.unit (h : g.Pulse v d) : IsUnit v :=
  h.tone.unit fun hit => h.nz (narrow_int hit (by have := abs_lt.mp h.small; omega))

theorem Pulse.positive (g : Scale) : g.Pulse 1 1 := ⟨g.first,by decide,by decide⟩

theorem Pulse.neg (h : g.Pulse v d) : g.Pulse (-v) (-d) := by
  refine ⟨⟨?_,?_⟩,neg_ne_zero.mpr h.nz,by rw [abs_neg]; exact h.small⟩
  · rw [Int.cast_neg,show -v- -(d:R)= -(v-d) by ring]
    exact dvd_neg.mpr h.tone.div
  · rw [Int.cast_neg,show -v- -(d:R)= -(v-d) by ring,abs_neg]
    exact h.tone.size

theorem Pulse.negative (g : Scale) : g.Pulse (-1) (-1) := (Pulse.positive g).neg

theorem Pulse.light (h : g.Pulse v d) : |v|≤101 := by
  have diff := abs_le.mp h.tone.size
  have mag : |(d:R)|<100 := by exact_mod_cast h.small
  have lo := abs_lt.mp mag
  rw [abs_le]
  constructor <;> linarith only [lo.1,lo.2,diff.1,diff.2,g.tiny]

theorem Pulse.price (pulse : g.Pulse v d) (den : g.Tone b 1 20000)
    (eq : v=d*b+g.radix*r) : |r|≤50000000 := by
  have low := den.size
  rw [Int.cast_one] at low
  have mag : |(d:R)|≤100 := by exact_mod_cast pulse.small.le
  have cost : |(d:R)*(b-1)|≤100*(20000*g.radix) := by
    rw [abs_mul]
    exact mul_le_mul mag low (abs_nonneg _) (by norm_num)
  have total : |g.radix*r|≤50000000*g.radix := by
    rw [show g.radix*r=(v-d)-d*(b-1) by linear_combination -eq]
    exact cap_sub pulse.tone.size cost (by linarith only [g.positive])
  rw [abs_mul,abs_of_pos g.positive,mul_comm] at total
  exact le_of_mul_le_mul_right total g.positive

theorem Pulse.clear (h : g.Pulse v d) (den : g.Tone b 1 20000) (k : Nat) :
    g.Clear (g.radix^k*v) b := by
  cases k with
  | zero =>
    obtain ⟨r,eq⟩ := h.tone.relative den
    have := abs_lt.mp h.small
    exact ⟨d,r,by omega,by omega,h.price den eq,by rw [pow_zero,one_mul,eq]⟩
  | succ k =>
    exact ⟨0,g.radix^k*v,by decide,by decide,cap_mul (g.power k) h.light (by norm_num),
      by rw [pow_succ',mul_assoc,Int.cast_zero,zero_mul,zero_add]⟩

end
end Planar.Shuttle.Scale
