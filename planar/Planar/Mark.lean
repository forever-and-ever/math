import Planar.Flywheel

/-!
# Reading live positions by divisibility alone

The machine enters a slot above 200 periods and has to descend below
100 periods before leaving it. A test need only be made at one of the
intervening slots: choose the one that turns the desired residue into
a divisibility by 72.
-/

namespace Planar.Drum
open Mortality Sieve

/-- The selected lifts in the compulsory interval. -/
def Inspect (t z : Nat) :=
  z≠0 ∧ 100*period≤t ∧ t≤180*period ∧ (t+(6*(z-1)))%72=0

/-- Marks are divisibility tests, so they also hold at all multiples. -/
def Legal (p : Nat) := period ∣ p ∨
  ∃ t e u z, t≤limit ∧ Shows t e u ∧ Site e u z ∧ pin t ∣ p ∧ (Inspect t z → 72 ∣ p)

/-- The test holds already, or a compulsory inspection still lies below. -/
def Due (t y z : Nat) :=
  Check y z ∨ ∃ a<t, a ≡ t [MOD period] ∧ Inspect a z

variable {p m t s e u y z : Nat} {g : Scale}

theorem Legal.multiple (h : Legal p) (d : p ∣ m) : Legal m := by
  rcases h with axis | ⟨t,e,u,z,ht,code,rule,mark,test⟩
  · exact .inl (axis.trans d)
  · exact .inr ⟨t,e,u,z,ht,code,rule,mark.trans d,fun a => (test a).trans d⟩

theorem Legal.periodic (g : Scale) (p : Nat) : Legal (p+72*g.stride) ↔ Legal p := by
  have axis : period ∣ 72*g.stride := dvd_mul_of_dvd_right g.high _
  have mark {t : Nat} (h : t≤limit) : pin t ∣ 72*g.stride :=
    dvd_mul_of_dvd_right (g.clear t h) _
  constructor
  · rintro (a|⟨t,e,u,z,b,sh,h,d,test⟩)
    · exact .inl ((Nat.dvd_add_left axis).mp a)
    · exact .inr ⟨t,e,u,z,b,sh,h,(Nat.dvd_add_left (mark b)).mp d,
        fun c => (Nat.dvd_add_left (dvd_mul_right 72 _)).mp (test c)⟩
  · rintro (a|⟨t,e,u,z,b,sh,h,d,test⟩)
    · exact .inl (dvd_add a axis)
    · exact .inr ⟨t,e,u,z,b,sh,h,dvd_add d (mark b),fun c => dvd_add (test c) (dvd_mul_right _ _)⟩

theorem Site.bound (h : Site e u z) : z≤12 := by
  by_cases last : e=beat 17
  · obtain ⟨_,_,_,_,_,_,_,r,_⟩ := h.gate last
    exact r.bounds.2.2
  · rw [h.plain last]; decide

theorem Due.high (top : 200*period≤t) (y z : Nat) : Due t y z := by
  by_cases zero : z=0
  · exact .inl (.inl zero)
  let x := t%period
  let j := 72-(x+100+(6*(z-1)))%72
  have bound : j≤72 := Nat.sub_le _ _
  have small : x<period := Nat.mod_lt _ period_pos
  have room : j*period≤72*period := Nat.mul_le_mul_right _ bound
  have step : j*period ≡ j [MOD 72] := by
    simpa only [mul_one] using (show period ≡ 1 [MOD 72] from period_low).mul_left j
  have start : 100*period ≡ 100 [MOD 72] := by decide
  have hit : (x+100+(6*(z-1))+j)%72=0 := by unfold j; omega
  have law : x+100*period+j*period+(6*(z-1)) ≡ x+100+j+(6*(z-1)) [MOD 72] :=
    (((start.add_left x).add step).add_right _)
  have low : 100*period≤x+100*period+j*period :=
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have bound : x+100*period+j*period≤180*period :=
    (Nat.add_le_add (Nat.add_le_add_right small.le _) room).trans (by decide)
  have earlier := bound.trans_lt ((by decide : 180*period<200*period).trans_le top)
  refine .inr ⟨x+100*period+j*period,earlier,?_,zero,low,bound,?_⟩
  · have a : x ≡ t [MOD period] := Nat.mod_mod _ _
    have b := (dvd_mul_left period 100).modEq_zero_nat
    have c := (dvd_mul_left period j).modEq_zero_nat
    simpa only [add_zero] using (a.add b).add c
  · exact Eq.trans law (by rw [show x+100+j+(6*(z-1))=x+100+(6*(z-1))+j by omega,hit])

theorem Due.low (owed : Due t y z) (short : t≤100*period) : Check y z := by
  rcases owed with check|⟨_,_,_,inspect⟩
  · exact check
  · unfold Inspect at inspect
    omega

namespace Scale
/-- A physical number and its bias, counter and slot. -/
def Code (g : Scale) (p y t : Nat) := p+g.bias=g.stride*y+t

theorem offset_low (g : Scale) : 72 ∣ g.bias :=
  (dvd_mul_of_dvd_left (by decide : 72 ∣ 360) period).trans g.offset

theorem offset_high (g : Scale) : period ∣ g.bias := (dvd_mul_left _ _).trans g.offset

theorem Code.residue (h : g.Code p y t) : p ≡ y+t [MOD 72] := by
  have zero := (g.offset_low.modEq_zero_nat.add_left p)
  rw [Nat.add_zero,h] at zero
  refine zero.symm.trans (Nat.ModEq.add_right _ ?_)
  simpa only [one_mul] using (show g.stride ≡ 1 [MOD 72] from g.low).mul_right y

theorem Code.vertical (h : g.Code p y t) : p ≡ t [MOD period] := by
  have zero := (g.offset_high.modEq_zero_nat.add_left p)
  rw [Nat.add_zero,h] at zero
  exact zero.symm.trans (by simpa only [zero_add] using
    ((dvd_mul_of_dvd_left g.high y).modEq_zero_nat.add_right t))

theorem Code.stamped (h : g.Code p y t) (low : t≤limit) : pin t ∣ p := by
  have tag := ((g.clear t low).modEq_zero_nat.mul_right y).add_right t
  rw [← h,zero_mul,zero_add] at tag
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel (g.stamp t low)
    (by rw [zero_add]; exact tag))

theorem Code.legal (h : g.Code p y t) (bound : t≤limit) (sh : Shows t e u)
    (live : Live e u y) : Legal p := by
  obtain ⟨z,site,check⟩ := live
  refine .inr ⟨t,e,u,z,bound,sh,site,h.stamped bound,?_⟩
  rintro ⟨nz,_,_,test⟩
  rcases check with impossible|observed
  · exact (nz impossible).elim
  · exact Nat.modEq_zero_iff_dvd.mp (h.residue.trans (by unfold Nat.ModEq; omega))

theorem Code.collected (h : g.Code p y t) (site : Site e u z)
    (check : Inspect t z) (div : 72 ∣ p) : Check y z := by
  obtain ⟨nz,_,_,test⟩ := check
  have eq := h.residue
  have := site.bound
  unfold Nat.ModEq at eq
  exact .inr (by omega)

end Scale
end Planar.Drum
