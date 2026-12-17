import Planar.RelayTrajectory

/-!
# Exact net contributions of programmed pairs
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

namespace Grid
open Jet

variable (x : Grid g target)

/-- Nominal signed unit on site z, set to zero on the other tracks. -/
def unit (v : Tap) (u : Stripe) (z : Site g target) (i t : ℤ) :=
  let a := Tap.aim g target v
  if a.rail = u then a.sign * x z (i-a.column) (t-a.delay) else 0

theorem program_eq (u : Stripe) (d : Drift g target) (i t : ℤ) :
    x.program u d i t = ∑ v : Tap,
      ((∑ z, if direct v z = d then x.unit v u z i t else 0) -
       ∑ z, if back v z = d then x.unit v u z i t else 0) := by
  rw [program]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fintype.sum_bool,dropAt,dropAt,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases right : (Tap.aim g target v).rail = u
  · simp [dest,delay,column,sign,Tap.sign,unit,right,sub_eq_add_neg,add_comm]
    split <;> simp
  · simp [dest,unit,right]

theorem main (u : Stripe) (i t : ℤ) :
    x.splash (.track u .main) i t = ∑ v : Tap, x.unit v u (some (barrel v)) i t := by
  simp [splash_track,deflect_main,program_eq,direct_main,back_main]

theorem high (u : Stripe) (s : Slot g target) (i t : ℤ) :
    x.splash (.track u (.high s)) i t = x.deflect u (.high s) i t := by
  simp [splash_track,program_eq,direct_high,back_high]

theorem shot (u : Stripe) (v : Tap) (z : Site g target)
    (h : z ≠ some (barrel v)) (w : z ≠ some (mate (barrel v))) (i t : ℤ) :
    x.splash (.track u (.shot v z h w)) i t = x.unit v u z i t := by
  have clean : ∀ s y, hook s y ≠ .shot v z h w := by
    intro s y
    rw [hook]; split <;> simp
  rw [splash_track,deflect_clear x u clean,zero_add,program_eq,Fintype.sum_eq_single v]
  · simp [direct_shot,back_shot]
  · intro r ne
    simp [direct_shot,back_shot,ne]

theorem recoil (u : Stripe) (v : Tap) (z : Site g target) (h : z ≠ some (brace v)) (i t : ℤ) :
    x.splash (.track u (.recoil v z h)) i t = -x.unit v u z i t := by
  have clean : ∀ s y, hook s y ≠ .recoil v z h := by
    intro s y
    rw [hook]; split <;> simp
  rw [splash_track,deflect_clear x u clean,zero_add,program_eq,Fintype.sum_eq_single v]
  · simp [direct_recoil,back_recoil]
  · intro r ne
    simp [direct_recoil,back_recoil,ne]

end Grid

/-- The two programmed units reaching the same cross phase on a
legal grid cancel, even if that phase also gets a stray cross tap. -/
theorem Plan.cancel (p : Plan g target) (u : Stripe) (s : Slot g target) (z : Site g target)
    (h : z ≠ some s) (i t : ℤ) :
    p.grid.splash (.track u (.cross s z h)) i t = p.grid.deflect u (.cross s z h) i t := by
  rw [Grid.splash_track,Grid.program_eq]
  have pair (v : Tap) :
      p.grid.unit v u (some (mate (barrel v))) i t = p.grid.unit v u (some (brace v)) i t := by
    simp [Grid.unit,Plan.grid,Plan.train,brace,barrel,mate,Wire.driver]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun v _ => ?_)
  by_cases aligned : Jet.knot v = .cross s z h <;>
    simp [Jet.direct_cross,Jet.back_cross,aligned,pair]

end

end Planar.Relay
