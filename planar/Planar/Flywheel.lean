import Planar.Seal

/-!
# An arithmetic instruction acts on two dials

The modulus of the phase is coprime to five. The second dial stores
the last 59 base-five digits relative to the halt word. A factor of five clears
the division by five when the charge is chosen.
-/

namespace Planar.Drum
open Mortality Sieve

/-- The cost after the input bias has been removed and the
denominator cleared. These are simultaneous congruence solutions. -/
def cost : Ratio → Nat
  | .six => 4224586803302671319332188656024348936224157493294721162561575938516275
  | .two => 8435431653034771098726020659902893915447123117701266894485950690062890
  | .three => 12628705940385765546893643505960841432447182311686143901445071049234650

theorem cost_low (r : Ratio) : r.den ∣ 13*cost r + 5*r.num := by cases r <;> decide

theorem cost_phase (r : Ratio) : cost r ≡ advanceBy r [MOD modulus] := by cases r <;> decide

theorem cost_word (r : Ratio) :
    cost r+r.num*(5*stop) ≡ r.den*(5*stop)+5*writeBy r [MOD 5*width] := by cases r <;> decide

theorem cost_size (r : Ratio) :
    r.num*(200*period) ≤ cost r ∧ cost r ≤ r.num*(210*period) := by cases r <;> decide

theorem den_pos (r : Ratio) : 0<r.den := by cases r <;> decide

theorem num_pos (r : Ratio) : 0<r.num := by cases r <;> decide

/-- Phase and register carried by a slot. -/
structure Shows (t e u : Nat) : Prop where
  phase : t ≡ e [MOD modulus]
  word : t+5*stop ≡ 5*u [MOD 5*width]

variable {t e u s f v : Nat} {r : Ratio}

theorem Shows.transfer (h : Shows t e u) (k : s ≡ t [MOD period]) : Shows s e u :=
  ⟨(k.of_dvd (dvd_mul_right _ _)).trans h.phase,
   ((k.of_dvd (dvd_mul_left _ _)).add_right _).trans h.word⟩

theorem Shows.unique (h : Shows t e u) (k : Shows t f v) (lo : e<modulus) (hi : f<modulus) :
    e=f ∧ u ≡ v [MOD width] :=
  ⟨(h.phase.symm.trans k.phase).eq_of_lt_of_lt lo hi,
    Nat.ModEq.mul_left_cancel' (by decide : 5≠0) (h.word.symm.trans k.word)⟩

theorem Shows.axis : Shows 0 0 stop := ⟨.rfl,by rw [zero_add]⟩

theorem Shows.exact (h : Shows t 0 u) (endAt : u ≡ stop [MOD width]) : period ∣ t := by
  have low : t+5*stop ≡ 0+5*stop [MOD 5*width] := by
    rw [zero_add]
    exact h.word.trans (endAt.mul_left' _)
  have co : Nat.Coprime modulus (5*width) := by decide
  exact co.mul_dvd_of_dvd_of_dvd (Nat.modEq_zero_iff_dvd.mp h.phase)
    (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' _ low))

private theorem phase_step (h : Shows t e u) (r : Ratio) :
    r.den*t+cost r ≡ r.den*e+advanceBy r [MOD modulus] :=
  (h.phase.mul_left _).add (cost_phase r)

private theorem bit_step (h : Shows t e u) (r : Ratio) :
    r.den*t+cost r+r.num*(5*stop) ≡ 5*(r.den*u+writeBy r) [MOD 5*width] := by
  rw [Nat.add_assoc]
  refine Nat.ModEq.trans ((cost_word r).add_left _) ?_
  rw [← Nat.add_assoc,← Nat.mul_add,Nat.mul_add 5,Nat.mul_left_comm 5 r.den]
  exact (h.word.mul_left _).add_right _

theorem Shows.read (h : Shows t e u) (k : Shows s f v) (hi : f<modulus)
    (hit : r.den*t+cost r ≡ r.num*s [MOD period]) :
    go r e=f ∧ r.den*u+writeBy r ≡ r.num*v [MOD width] := by
  have first := hit.of_dvd (dvd_mul_right modulus (5*width))
  have next := hit.of_dvd (dvd_mul_left (5*width) modulus)
  refine ⟨(go_eq hi).mpr ((phase_step h r).symm.trans
    (first.trans (k.phase.mul_left _))),Nat.ModEq.mul_left_cancel' (by decide : 5≠0) ?_⟩
  refine (bit_step h r).symm.trans ((next.add_right _).trans ?_)
  rw [← Nat.mul_add,Nat.mul_left_comm 5 r.num]
  exact k.word.mul_left _

theorem Shows.send (h : Shows t e u) (hit : r.den*t+cost r=r.num*s)
    (turn : go r e=f) (ink : r.den*u+writeBy r ≡ r.num*v [MOD width]) :
    Shows s f v := by
  have small : f<modulus := by subst f; cases r <;> exact Nat.mod_lt _ (by decide)
  have one := phase_step h r
  have two := bit_step h r
  rw [hit] at one
  rw [hit,← Nat.mul_add] at two
  have co : Nat.Coprime modulus r.num := by cases r <;> decide
  have unit : Nat.Coprime (5*width) r.num := by cases r <;> decide
  refine ⟨Nat.ModEq.cancel_left_of_coprime co (one.trans ((go_eq small).mp turn)),
    Nat.ModEq.cancel_left_of_coprime unit (two.trans ?_)⟩
  rw [Nat.mul_left_comm r.num 5]
  exact ink.mul_left' _

end Planar.Drum
