import Planar.Tariff

/-!
# A landing fixes the slot

The marker of a proposed landing gives a congruence. Both sides of the
cleared equation are smaller than the prime, even on an attempted escape
from the range of slots. The remaining equation acts on the counter.
-/

namespace Planar.Drum.Scale
open Mortality Sieve
variable {g : Scale} {p m t j y : Nat} {r : Ratio}

theorem stamp_at (low : j≤limit) (tag : pin j ∣ m) :
    m+g.bias ≡ j [MOD pin j] := by
  simpa only [zero_add] using tag.modEq_zero_nat.add (g.stamp j low)

theorem Code.at_slot (h : g.Code p y t) (low : j≤limit) :
    p+g.bias ≡ t [MOD pin j] := by
  rw [h]
  simpa only [zero_add] using ((dvd_mul_of_dvd_left (g.clear j low) y).modEq_zero_nat.add_right t)

theorem Code.drop (src : g.Code p y t) (step : p=m+period)
    (hi : t≤limit) (low : j≤limit) (tag : pin j ∣ m) :
    t=j+period ∧ g.Code m y j := by
  have eq := src.at_slot low
  rw [step,add_right_comm m] at eq
  have land : t ≡ j+period [MOD pin j] :=
    eq.symm.trans ((stamp_at (g := g) low tag).add_right period)
  have big := large j
  unfold limit at hi low
  have same := land.eq_of_lt_of_lt (by omega) (by omega)
  unfold Code at src ⊢
  exact ⟨same,by omega⟩

theorem Code.land (src : g.Code p y t) (step : g.Fire r p m)
    (hi : t≤limit) (low : j≤limit) (tag : pin j ∣ m) :
    r.den*t+cost r = r.num*j := by
  have capture := ((src.at_slot low).mul_left r.den).add_right (cost r)
  rw [step] at capture
  have eq := capture.symm.trans ((stamp_at (g := g) low tag).mul_left _)
  have big := large j
  obtain ⟨_,le⟩ := cost_size r
  unfold limit at hi low
  refine eq.eq_of_lt_of_lt ?_ ?_
  · cases r <;> simp only [Ratio.num,Ratio.den] at le ⊢ <;> omega
  · cases r <;> simp only [Ratio.num] <;> omega

theorem Code.counter (src : g.Code p y t) (step : g.Fire r p m)
    (land : r.den*t+cost r = r.num*j) :
    ∃ x, g.Code m x j ∧ r.den*y=r.num*x := by
  have eq : g.stride*(r.den*y)+r.num*j=r.num*(m+g.bias) := by
    rw [← step,src,← land]
    ring
  have div : r.num ∣ g.stride*(r.den*y) :=
    (Nat.dvd_add_left (dvd_mul_right r.num j)).mp ⟨_,eq⟩
  have co : Nat.Coprime r.num g.stride := by
    have small : Nat.Coprime 6 g.stride := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec 6,
        show g.stride%6=1 by have := g.low; omega]
      decide
    exact small.of_dvd_left (by cases r <;> decide)
  obtain ⟨x,update⟩ := co.dvd_of_dvd_mul_left div
  refine ⟨x,?_,update⟩
  rw [update,Nat.mul_left_comm g.stride r.num,← Nat.mul_add] at eq
  exact (Nat.eq_of_mul_eq_mul_left (num_pos r) eq).symm

theorem Fire.exit (step : g.Fire r p m) (src : g.Code p y t) (endAt : period ∣ m) :
    r.den*t+cost r ≡ r.num*0 [MOD period] := by
  have eq := ((src.vertical.add g.offset_high.modEq_zero_nat).mul_left r.den).add_right (cost r)
  rw [step,add_zero t] at eq
  exact eq.symm.trans ((dvd_add endAt g.offset_high).modEq_zero_nat.mul_left _)

theorem landing_bounds (r : Ratio) (hit : r.den*t+cost r=r.num*j)
    (ok : j≤limit) : t≤100*period ∧ 200*period≤j := by
  have bounds := (cost_size r).1
  unfold limit at ok
  cases r <;> simp only [Ratio.num,Ratio.den] at bounds hit <;> omega

end Planar.Drum.Scale
