import Planar.RelayPerdure

/-!
# Previously paid fields in a changed plan
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

namespace Angles

variable (c : Angles g target) {n : ℕ} {p q : Plan g target} {i t : ℤ}

theorem frameBound {a : Aisle g target}
    (inFrame : -c.width < c.place a i)
    (early : c.atCell a i t < c.baseAt (n+1)) : t ≤ (n:ℤ)+1 := by
  by_contra late
  have gap := mul_le_mul_of_nonneg_right (show (n:ℤ)+1+1 ≤ t by omega) c.width_pos.le
  rw [base_cast,Nat.cast_succ,atCell,time] at early
  rw [add_mul] at gap
  omega

theorem high_bound (u : Stripe) (s : Slot g target) (narrow : Narrow i) :
    -c.width < c.place (.track u (.high s)) i := by
  have rail := c.rails u
  have site := c.sockets (some s)
  have k := c.pins
  have shift := c.column narrow
  have sz := c.size
  rw [high,width]
  omega

theorem frozen_high (kept : Grid.Retains p q n) (high : 180*beat ≤ target)
    (near : t ≤ (n:ℤ)+1) (u : Stripe) (s : Slot g target) (i : ℤ) :
    Grid.fixed p (.track u (.high s)) i t = Grid.fixed q (.track u (.high s)) i t := by
  have prior := kept.previous high
  have margins := Pace.order
  cases u with
  | challenge b =>
    rw [Grid.fixed_high,Grid.fixed_high,prior _ _ _ (by omega)]
  | signal b =>
    rw [Grid.fixed,Grid.fixed,Plan.ink,Plan.ink,Grid.high,Grid.high,
      Grid.deflect_signal,Grid.deflect_signal,Grid.high_signal,Grid.high_signal,
      Plan.slow,Plan.slow]
    by_cases dark : trainCoeff i = 0
    · simp [Plan.chirp,dark]
    · have span := ((trainCoeff_range i).resolve_right dark).2
      have slack := Pace.scale span.1
      let r := t-Pace.H-i*Pace.J
      have time : r < n := by unfold r; omega
      have eq := prior (some s) 0 r time
      simp only [Plan.grid,Plan.train,le_refl,true_and,show (0:ℤ) ≤ 6 by decide,
        zero_mul,sub_zero] at eq
      rw [Plan.chirp,Plan.chirp]
      unfold r at eq
      rw [eq]

theorem frozen (kept : Grid.Retains p q n) (high : 180*beat ≤ target) (a : Aisle g target)
    (h : Narrow i) (early : c.atCell a i t < c.baseAt (n+1)) :
    Grid.fixed p a i t = Grid.fixed q a i t := by
  by_cases plain : ∃ u, a = .track u .main
  · obtain ⟨u,rfl⟩ := plain
    exact kept.main high (c.frameBound (c.tracks u h).1 early) u _
  by_cases upper : ∃ u s, a = .track u (.high s)
  · obtain ⟨u,s,rfl⟩ := upper
    exact frozen_high kept high (c.frameBound (c.high_bound u s h) early) u s _
  have loose := fun u => And.intro (not_exists.mp plain u) (not_exists.mp (not_exists.mp upper u))
  rw [Grid.fixed_other p a loose,Grid.fixed_other q a loose]

end Angles

end

end Planar.Relay
