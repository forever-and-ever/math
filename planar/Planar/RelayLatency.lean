import Planar.RelayAttenuation

/-!
# After paying the leading terms both remainders miss this frame
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)
open MatrixMortality ReturnHinge

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

theorem Mounted.port_bound {c : Angles g target} {m : Rig} (h : Mounted c m) (n : ℕ) :
    c.layout.cut (c.port n) ≤ (m.plate.frame*(n+1):ℕ) := by
  rw [Gird.cut,← h.digits]
  have := (c.ordered n).2
  simp only [digitAt,stride,Nat.cast_ofNat]
  omega

open HeptagonalRelay Beam

namespace Drawing.Built

variable {B : ℕ} {c : Angles g target} {m : Rig} (h : c.drawing.Built B m)
include h

theorem pitch_after {n : ℕ} (le : (n:ℤ) ≤ Pace.J) :
    (m.plate.frame*n:ℕ) ≤ (m.plate.pitch:ℤ) := by
  rw [← h.mounted.digits,h.mounted.pitch,c.base_cast,Angles.pitch,Angles.time]
  have := mul_le_mul_of_nonneg_right le c.width_pos.le
  have := c.offset_bounds
  simp only [digitAt,stride,Nat.cast_ofNat]; omega

theorem comparing {n : ℕ} {a : ℤ} (cap : |a| ≤ 200) :
    Behind m 2400 (m.plate.frame*(n+1):ℕ)
      (m.r^(m.plate.frame*n)*(m.dial.gain-m.plate.twin)*a) := by
  have cost : Meter m.place 200 a := ⟨m.place.cast _,by exact_mod_cast cap⟩
  have pay := (h.leading.shift (m.plate.frame*n:ℕ)).times cost
  rw [zpow_natCast] at pay
  rw [Nat.mul_succ,Nat.cast_add]
  exact pay.relax (by norm_num)

theorem opening {n : ℕ} {b : ℤ} (cap : |b| ≤ 1) (phase : b ≠ 0 → (n:ℤ) = Pace.J) :
    Behind m 32 (m.plate.frame*(n+1):ℕ)
      ((m.dial.gain*(1+m.dial.edge)+m.plate.twin*m.r^(m.plate.frame*n)*m.block^c.offset)*b) := by
  by_cases zero : b = 0
  · rw [zero,Int.cast_zero,mul_zero]
    exact (Behind.zero _ _).relax (by norm_num)
  have cost : Meter m.place 1 b := ⟨m.place.cast _,by exact_mod_cast cap⟩
  have eq := phase zero
  rw [mul_assoc m.plate.twin,h.mounted.shifted eq,Nat.mul_succ,Nat.cast_add]
  exact ((h.second.times cost).early (add_le_add_left (h.pitch_after eq.le) _)).relax
    (by norm_num)

end Drawing.Built

end

end Planar.Relay
