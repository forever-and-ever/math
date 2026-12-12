import Planar.Numbering

/-!
# Reading the counter residue

The counter contributes 360 times a unit modulo 10800. A conditional
position uses that last factor of thirty. If it survives in the mask,
the counter residue used to write it must be the actual one.
-/

namespace Planar.Street.Gauge

variable {g : Gauge} {x y s l c n : Nat}

theorem tests_modulus : 10800 ∣ 30*anchor :=
  Nat.mul_dvd_mul_left 30 (dvd_mul_right 360 wheel)

theorem clock_period (g : Gauge) : 10800 ∣ 30*g.stride := by
  rw [stride,g.stride_eq]
  exact Nat.mul_dvd_mul_left 30 (dvd_mul_right 360 g.weight)

theorem step_low (g : Gauge) : 10800 ∣ g.width+1 := tests_modulus.trans g.step

theorem base_low (g : Gauge) : g.bias ≡ 1 [MOD 10800] := g.base.of_dvd tests_modulus

private theorem signature (g : Gauge) (x l : Nat) :
    g.bias+g.width*(g.level x l)+l ≡ 1+360*g.clock x [MOD 10800] := by
  have a : g.width*g.slots*x ≡ 360*g.clock x [MOD 10800] := by
    rw [g.stride_eq,mul_assoc]
    exact ((Nat.mod_modEq (g.weight*x) 30).symm.mul_left' 360)
  have zero := (dvd_mul_of_dvd_left g.step_low l).modEq_zero_nat
  have eq := (g.base_low.add a).add zero
  rw [add_zero] at eq
  convert eq using 1
  unfold level
  ring

private theorem unique_clock (marks : g.Marks n (g.level y l) (ramp+c))
    (code : g.Code n (g.level x l) (ramp+c))
    (id : ramp+c+l ≡ 1+360*g.clock y [MOD 10800]) :
    g.clock x=g.clock y ∧ x ≡ y [MOD 30] := by
  have old := Nat.ModEq.add_right_cancel' l ((g.signature y l).trans id.symm)
  have lock := marks _ g.clock_period old
  have sigX := g.signature x l
  rw [← code,add_assoc] at sigX
  have next := lock.modEq_zero_nat.add_right (ramp+c+l)
  rw [zero_add] at next
  have eq := (sigX.symm.trans next).trans id
  have same := eq.eq_of_lt_of_lt (by have := g.clock_lt x; omega) (by have := g.clock_lt y; omega)
  have clockEq : g.clock x=g.clock y := by omega
  exact ⟨clockEq,Nat.ModEq.cancel_left_of_coprime g.unit.symm.gcd_eq_one clockEq⟩

theorem confirmed (marks : g.Marks n (g.level y l) (ramp+c))
    (code : g.Code n (g.level x l) (ramp+c)) (p : g.site y s l c) :
    g.site x s l c := by
  cases p with
  | inputLine small top start => exact .inputLine small top start
  | bar small u lo hi exit =>
    refine .bar small u lo hi fun e => ?_
    obtain ⟨rfl,test⟩ := exit e
    obtain ⟨same,ctr⟩ := unique_clock marks code (by
      unfold goal at e
      unfold ramp row Nat.ModEq
      omega)
    exact ⟨same.symm,(periodic (R := fun k => Tests k s 1)
      (fun _ => Tests.periodic) ctr).mpr test⟩
  | tooth small req =>
    have align := req.bound.2.2
    obtain ⟨same,ctr⟩ := unique_clock marks code (by
      unfold ramp row Nat.ModEq
      omega)
    unfold site
    rw [same]
    exact .tooth small ((periodic (R := fun k => Request k s c)
      (fun _ => Request.periodic) ctr).mpr req)
  | answer lo top => exact .answer lo top

end Planar.Street.Gauge
