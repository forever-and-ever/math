import Planar.RelayBalanceDue

/-!
# Comparisons at the odd frame of a tick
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

open HeptagonalRelay Beam

namespace Drawing.Built

variable {B : ℕ} {c : Angles g target} {m : Rig} (h : c.drawing.Built B m)
include h

variable {p : Plan g target} {n i : ℕ} {s : Cursor} {d : ℤ}

theorem postponement (ok : Standing p i s n) (small : |d| < 100) :
    Postponed m (2*i+1) p (p.tried m i d) := by
  have lag := delay_excursion (m := m) (p := p) (n := 2*i+1) (fun hit =>
    h.late_entry (by have := ok.stray hit; omega))
  have pay := (slip (ok.attempted m small) (by unfold instant; omega : 2*i+1 ≤ instant i)).add lag
  rw [sub_add_cancel] at pay
  refine ⟨?_,p.tried_rate m d (by omega)⟩
  rw [mul_comm m.dial.gain]
  exact (pay.times m.gain_cost).relax (by norm_num)

theorem odd (ok : Standing p i s n) (small : |d| < 100) :
    Aligned m (2*i+1) p (p.tried m i d) 0 (-(toll (2*i+1)*p.excursion)) := by
  refine ⟨by decide,?_,?_,?_,p.tried_rate m d (by omega)⟩
  · rcases p.excursion_bit with h|h <;> rw [h] <;> unfold toll lamp <;> split <;> decide
  · intro ne
    exact of_not_not fun bad => ne (by rw [(toll_eq _).mpr bad,zero_mul,neg_zero])
  have pay := ok.attempted m small
  rw [show 2*i+1+1=instant i by unfold instant; omega]
  rcases p.excursion_bit with off|on
  · simp only [off,mul_zero,neg_zero,Int.cast_zero,sub_zero] at pay ⊢
    exact pay.relax (by norm_num)
  · have early : (2*i+1:ℕ) ≤ Pace.J := by have := ok.stray (by omega); omega
    have debt := h.toll_due early
    rw [show 2*i+1+1=instant i by unfold instant; omega] at debt
    rw [on,Int.cast_one,mul_one] at pay
    rw [on,mul_one,Int.cast_neg,Int.cast_zero]
    convert (pay.add debt).relax (by norm_num : (104:ℚ)+2 ≤ 100000) using 1
    ring

end Drawing.Built

end

end Planar.Relay
