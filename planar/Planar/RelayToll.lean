import Planar.RelayBeforehand

/-!
# The mismatch of the launch bit is due exactly at J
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

open Beam

/-- The initial reading is independent of all future tick data. -/
def embark (m : Rig) := Beam.fixed (1+m.dial.edge)

/-- The adjustment which must appear on the second signal column. -/
def toll (n : ℕ) : ℤ := lamp ((n:ℤ) = Pace.J)

theorem toll_eq (n : ℕ) : toll n = 0 ↔ (n:ℤ) ≠ Pace.J := by
  by_cases hit : (n:ℤ) = Pace.J <;> simp [toll,lamp,hit]

theorem Grid.Retains.launch {p q : Plan g target} {n : ℕ} (h : Retains p q n)
    (pos : 0 < n) : p = .launch ↔ q = .launch := by
  have eq := h.style pos.ne'
  cases p <;> cases q <;> simp [Plan.style] at eq ⊢

theorem launch_late (g : Scale) (target : ℕ) (m : Rig) {n : ℕ}
    (le : n ≤ 200*spanBeat) :
    Postponed m n (.launch : Plan g target) (embark m) := by
  constructor
  · change Behind _ _ _ (_ * (1+m.dial.edge + m.Z^(200*beat+seed g)-(1+m.dial.edge)))
    rw [add_sub_cancel_left,mul_comm m.dial.gain]
    exact ((slip (m.entry_cost g) le).times m.gain_cost).relax (by norm_num)
  · exact (Behind.zero _ _).relax (by norm_num)

namespace Drawing.Built

variable {B : ℕ} {c : Angles g target} {m : Rig} (h : c.drawing.Built B m)
include h

theorem toll_due {n : ℕ} (early : (n:ℤ) ≤ Pace.J) :
    Behind m 2 (m.plate.frame*(n+1):ℕ)
      ((1+m.dial.edge)-(1+m.dial.edge)*toll n) := by
  rcases early.eq_or_lt with same|lt
  · simp only [toll,lamp,if_pos same,Int.cast_one,mul_one,sub_self]
    exact (Behind.zero _ _).relax (by norm_num)
  · rw [(toll_eq _).mpr lt.ne,Int.cast_zero,mul_zero,sub_zero]
    exact h.late_entry (by omega)

theorem mismatch (high : 180*beat ≤ target) {n : ℕ} {p : Plan g target}
    (early : (n:ℤ) ≤ Pace.J) (wrong : p ≠ .launch) :
    Aligned m n p (embark m) 0 (toll n) := by
  refine ⟨by decide,?_,fun ne => of_not_not (mt (toll_eq _).mpr ne),?_,?_⟩
  · unfold toll lamp; split <;> decide
  · have lt : n+1 ≤ spanBeat := by have := Pace.order; unfold Pace.H at this; omega
    have pay := (slip (Plan.no_entry m high wrong) lt).sub (h.toll_due early)
    simp only [embark,Beam.fixed,Int.cast_zero,mul_zero]
    convert pay.relax (by norm_num : (4:ℚ)+2 ≤ 100000) using 1
    ring
  · exact (Behind.zero _ _).relax (by norm_num)

end Drawing.Built

end

end Planar.Relay
