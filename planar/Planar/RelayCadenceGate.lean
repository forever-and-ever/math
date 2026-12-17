import Planar.RelayIncline

/-!
# Ordinary gates retain the full difference of the two digits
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

/-- Exits permitted in one step of the watch. No numerical feature
of a past port is used in the exit rule. -/
abbrev Passage (m : Rig) (c : Angles g target) (s : Cursor) (n : ℕ) (d : ℤ) :=
  Shield m (Ahead m g (c.sentry m) s n d)
    (GateAt m g target (singleton s n (Beam.fixed 0)) d)

namespace Plan

variable {m : Rig} {r : Reel} {v : Booked g target r}

theorem gate_data (v : Booked g target r) (m : Rig) (d : ℤ) (u : ℚ) :
    ((line r v).tried m r.last d).eval u = (line r v).prediction m +
    m.r^(m.plate.frame*(line r v).extent)*
      (Beam.turn m d (r.note r.last).digit r.later).eval u := by
  rw [Beam.turn_eval,tried,eval,credit,prediction,extent,instant,← Rig.waitFor,m.pair_time,
    Reel.tally_end,pow_succ _ (r.last+1)]
  ring

theorem alignment {i : ℕ} (lt : i < r.last) {d : ℤ} (small : |d| < 100) :
    Aligned m (instant i) (.line r v) ((line r v).tried m i d) ((r.note i).digit-d) 0 := by
  have cap := v.trit lt.le
  refine ⟨abs_le.mpr (by have := abs_lt.mp small; omega),by decide,fun h => (h rfl).elim,?_,
    tried_rate _ _ _ (by unfold instant; omega)⟩
  have cost := slip (v.remainder_bound m lt) (by unfold instant; omega :
    instant i+1 ≤ instant (i+1))
  convert cost.relax (by norm_num : (2:ℚ) ≤ 100000) using 1
  rw [prediction,tried,credit,Reel.tally_step,← Rig.waitFor,instant,m.pair_time,Int.cast_sub,
    Int.cast_zero]
  ring

end Plan

namespace Drawing.Built

variable {c : Angles g target} {m : Rig} (h : c.drawing.Built c.allowance m)
include h

variable {r : Reel} {v : Booked g target r} {i n : ℕ} {s : Cursor} {d : ℤ} {y : Beam}

theorem regular (high : 180*beat ≤ target) (hi : i ≤ r.last)
    (seat : (r.note i).At g target s n) (small : |d| < 100)
    (read : AtCut m c (.line r v) (c.baseAt (instant i)) ((Plan.line r v).tried m i d) y) :
    Passage m c s n d (c.baseAt (instant i)) y := by
  rcases hi.eq_or_lt with rfl|lt
  · have cap := v.trit (le_refl r.last)
    exact h.harbor high read (Plan.gate_data v m d) (h.turn_fare (by have := abs_lt.mp small; omega) _)
      (.inl ⟨_,_,v.close seat,rfl⟩)
  · have active : instant i < (Plan.line r v).extent := by rw [Plan.extent,instant,instant]; omega
    refine h.scrutiny high active read (Plan.alignment lt small) ?_
    intro zero _ _ t state
    have eq := sub_eq_zero.mp zero
    obtain ⟨u,j,move,next⟩ := (v.next i lt).move seat
    rw [eq] at move
    exact take_step move (.line lt next) (by rw [Plan.credit,Plan.credit,Reel.tally_step,eq]) state

end Drawing.Built

end

end Planar.Relay
