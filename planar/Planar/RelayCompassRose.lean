import Planar.RelayAngles

/-!
# Evaluating the angle expressions

All equalities give integer offsets, not just congruences.
This keeps the delays of the two cancelling taps synchronized
even across a frame boundary.
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

namespace Angles

variable {g : Scale} {target : ℕ} (c : Angles g target)

private theorem components (a : Aisle g target) (i : ℤ) :
    c.place a i = i*c.offset +
      ((∑ z, a.sites z * c.site z) +
        ∑ u : Axis g target, a.bearing u * c.pos (some (.inr u))) := by
  rw [place,Fintype.sum_option,Fintype.sum_sum_type]
  rfl

theorem button (s : Site g target) (i : ℤ) :
    c.place (.button s) i = c.site s + i*c.offset := by
  rw [components,Aisle.sites,unit_weight]
  simp [Aisle.bearing,Aisle.rail,add_comm]

theorem track (u : Stripe) (d : Drift g target) (i : ℤ) :
    c.place (.track u d) i = c.stripe u + (∑ z, d.code z*c.site z) + i*c.offset := by
  rw [components,Aisle.sites]
  have weight : (∑ v, (Aisle.track u d).bearing v*c.pos (some (.inr v))) = c.stripe u := by
    by_cases off : u = .signal false
    · simp [Aisle.bearing,Aisle.rail,off,stripe]
    · simp only [Aisle.bearing,Aisle.rail,Sum.inl.injEq,if_neg off,stripe]
      exact unit_weight _ (fun v => c.pos (some (.inr v)))
  rw [weight]
  abel

theorem test (f : Trial.Field g target) (d : Skew g target) (i : ℤ) :
    c.place (.test f d) i = c.privateAt f + (∑ z, d.code z*c.site z) + i*c.offset := by
  rw [components,Aisle.sites]
  have weight : (∑ v, (Aisle.test f d).bearing v*c.pos (some (.inr v))) = c.privateAt f := by
    simp only [Aisle.bearing,Aisle.rail,reduceCtorEq,if_false]
    exact unit_weight _ (fun v => c.pos (some (.inr v)))
  rw [weight]
  abel

theorem main (u : Stripe) (i : ℤ) :
    c.place (.track u .main) i = c.stripe u + i*c.offset := by simp [track,Drift.code]

theorem high (u : Stripe) (s : Slot g target) (i : ℤ) :
    c.place (.track u (.high s)) i = c.stripe u + (c.site (some s)-c.site none) + i*c.offset := by
  rw [track,Drift.code]
  simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,unit_weight]

theorem cross (u : Stripe) (s : Slot g target) (z : Site g target) (h : z ≠ some s) (i : ℤ) :
    c.place (.track u (.cross s z h)) i =
      c.stripe u + (c.site z-c.site none+c.site (some (mate s))-c.site (some s)) + i*c.offset := by
  rw [track,Drift.code]
  simp only [Pi.sub_apply,Pi.add_apply,sub_mul,add_mul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,unit_weight]

theorem shot (u : Stripe) (x : Tap) (z : Site g target)
    (h : z ≠ some (barrel x)) (w : z ≠ some (mate (barrel x))) (i : ℤ) :
    c.place (.track u (.shot x z h w)) i =
      c.stripe u + (c.site z-c.site (some (barrel x))) + i*c.offset := by
  rw [track,Drift.code]
  simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,unit_weight]

theorem recoil (u : Stripe) (x : Tap) (z : Site g target) (h : z ≠ some (brace x)) (i : ℤ) :
    c.place (.track u (.recoil x z h)) i = c.stripe u +
      (c.site z-c.site (some (brace x))+c.site (some (mate (barrel x)))-
        c.site (some (barrel x))) + i*c.offset := by
  rw [track,Drift.code]
  simp only [Pi.sub_apply,Pi.add_apply,sub_mul,add_mul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,unit_weight]

theorem plain (f : Trial.Field g target) (i : ℤ) :
    c.place (.test f .plain) i = c.privateAt f + i*c.offset := by simp [test,Skew.code]

theorem miss (f : Trial.Field g target) (s z : Site g target) (h : z ≠ s) (i : ℤ) :
    c.place (.test f (.miss s z h)) i =
      c.privateAt f + (c.site z-c.site s) + i*c.offset := by
  rw [test,Skew.code]
  simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,unit_weight]

theorem origin : c.place (.track (.signal false) .main) 0 = 0 := by simp [main,stripe]

end Angles
end

end Planar.Relay
