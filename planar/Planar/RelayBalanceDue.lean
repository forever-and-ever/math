import Planar.RelaySuccession

/-!
# Paying for the unseen digits up to the next tick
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

/-- A launch pulse erroneously forecast after reflection. -/
def Plan.excursion : Plan g target → ℤ
  | .launch => 1
  | _ => 0

theorem Plan.excursion_bit (p : Plan g target) : Bit p.excursion := by
  cases p <;> simp [excursion,Bit]

namespace Standing

variable {p : Plan g target} {n i : ℕ} {s : Cursor} (ok : Standing p i s n)
include ok

theorem forecast_cost (m : Rig) :
    Behind m 4 (m.plate.frame*instant i:ℕ)
      (p.prediction m-p.credit m i-(1+m.dial.edge)*p.excursion) := by
  cases ok with
  | @line r v _ _ _ hi _ =>
    simp only [Plan.excursion,Int.cast_zero,mul_zero,sub_zero,Plan.credit,Plan.prediction]
    exact (v.remainder_bound m hi).relax (by norm_num)
  | terminal hi =>
    simp only [Plan.excursion,Int.cast_zero,mul_zero,sub_zero,Plan.credit]
    exact Plan.finish_tail m _ (by unfold instant; omega)
  | mistaken early =>
    have gap := Pace.order
    unfold Pace.H at gap
    have le : instant n ≤ 200*spanBeat := by unfold instant; omega
    simp only [Plan.excursion,Int.cast_one,mul_one,Plan.prediction,Plan.credit,sub_zero,
      add_sub_cancel_left]
    exact (slip (m.entry_cost g) le).relax (by norm_num)

theorem attempted (m : Rig) {d : ℤ} (small : |d| < 100) :
    Behind m 104 (m.plate.frame*instant i:ℕ)
      (p.prediction m-(p.tried m i d).bias-(1+m.dial.edge)*p.excursion) := by
  have cost : Meter m.place 100 d := ⟨m.place.cast _,by exact_mod_cast small.le⟩
  have pay := (ok.forecast_cost m).sub (offset_cost (i := i+1) cost le_rfl)
  convert pay.relax (by norm_num : (4:ℚ)+100 ≤ 104) using 1
  rw [Plan.tried]
  ring

theorem stray (hit : p.excursion ≠ 0) : (2*i:ℕ) < Pace.J := by
  cases ok with
  | line | terminal => exact (hit rfl).elim
  | mistaken early => exact early

end Standing

theorem delay_excursion {m : Rig} {p : Plan g target} {n : ℕ}
    (nz : p.excursion ≠ 0 → Behind m 2 (m.plate.frame*n:ℕ) (1+m.dial.edge)) :
    Behind m 2 (m.plate.frame*n:ℕ) ((1+m.dial.edge)*p.excursion) := by
  rcases p.excursion_bit with z|one
  · rw [z,Int.cast_zero,mul_zero]
    exact (Behind.zero _ _).relax (by norm_num)
  · rw [one,Int.cast_one,mul_one]
    exact nz (by omega)

end

end Planar.Relay
