import Planar.Shadows

/-! # Tracking endpoints through affine maps -/

namespace Planar.Sieve
open Mortality Tape
noncomputable section

/-- Interpolation from x to y. -/
def mix (x y t : R) := x+(y-x)*t

/-- The common interval of all inverse letters. -/
def Inside (x : R) := 0≤x ∧ x≤1

theorem Inside.mix {x y t : R} (hx : Inside x) (hy : Inside y) (ht : Inside t) :
    Inside (mix x y t) := by
  have lo := mul_nonneg hx.1 (sub_nonneg.mpr ht.2)
  have hi := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr ht.2)
  unfold Inside Sieve.mix
  exact ⟨by linarith only [lo,mul_nonneg hy.1 ht.1],
    by linarith only [hi,mul_nonneg (sub_nonneg.mpr hy.2) ht.1]⟩

namespace Shadow

/-- Rounded interpolation; no rounding is needed at P. -/
def blend (a b c : Shadow) : Shadow :=
  ⟨a.r+(b.r-a.r)*c.r/grid, (a.m+(b.m-a.m)*c.m)%(P^22)⟩

private theorem dropped (u : Int) :
    |(u:R)-grid*((u/grid:Int):R)| ≤ (grid:R) := by
  have m : u-grid*(u/grid)=u%grid := (Int.emod_def ..).symm
  rw [abs_le]
  have pos := Int.emod_nonneg u (by decide : grid≠0)
  have small := Int.emod_lt_of_pos u (by decide : 0<grid)
  have h : -grid ≤ u-grid*(u/grid) ∧ u-grid*(u/grid) ≤ grid := by
    rw [m]
    exact ⟨(neg_nonpos.mpr (by decide : 0≤grid)).trans pos,small.le⟩
  exact_mod_cast h

private theorem residual (u : Int) : pole^22 ∣ (u:R)-↑(u%(P^22)) := by
  rw [← Int.cast_sub]
  exact multiple ⟨u/P^22,by rw [Int.emod_def,sub_sub_cancel]⟩

variable {a b c : Shadow} {x y t e f : R}

theorem Fits.blend (ha : a.Fits x e) (hb : b.Fits y e) (hc : c.Fits t f)
    (hx : Inside x) (hy : Inside y) (ok : 0≤c.r ∧ c.r≤grid) :
    (a.blend b c).Fits (mix x y t) (e+f+1) := by
  refine ⟨?_,?_⟩
  · have h : (0:R) ≤ c.r ∧ (c.r:R)≤grid := by exact_mod_cast ok
    have he := abs_le.mp ha.real
    have hf := abs_le.mp hb.real
    have range : |y-x|≤1 := by
      rw [abs_le]
      constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
    have err := abs_le.mp (show |(y-x)*(grid*t-c.r)|≤ f by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right range (abs_nonneg _)).trans (by rw [one_mul]; exact hc.real))
    have d := dropped ((b.r-a.r)*c.r)
    rw [abs_le] at d
    rw [Int.cast_mul,Int.cast_sub] at d
    have pin := sub_nonneg.mpr h.2
    have lo : (0:R)<grid := by norm_num [grid]
    simp only [Shadow.blend,mix,Int.cast_add,abs_le]
    refine ⟨le_of_mul_le_mul_left ?_ lo,le_of_mul_le_mul_left ?_ lo⟩
    · linarith only [mul_le_mul_of_nonneg_left he.1 pin,
        mul_le_mul_of_nonneg_left hf.1 h.1,mul_le_mul_of_nonneg_left err.1 lo.le,d.1]
    · linarith only [mul_le_mul_of_nonneg_left he.2 pin,
        mul_le_mul_of_nonneg_left hf.2 h.1,mul_le_mul_of_nonneg_left err.2 lo.le,d.2]
  · have term := residual (a.m+(b.m-a.m)*c.m)
    rw [Int.cast_add,Int.cast_mul,Int.cast_sub] at term
    refine (dvd_sub_left term).mp ?_
    rw [show mix x y t-(a.blend b c).m-((a.m+(b.m-a.m)*c.m:R)-
        ↑((a.m+(b.m-a.m)*c.m)%(P^22))) =
        (x-a.m)*(1-t)+(y-b.m)*t+(t-c.m)*(b.m-a.m) by
          simp only [mix,Shadow.blend]; ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left ha.residue _) (dvd_mul_of_dvd_left hb.residue _))
      (dvd_mul_of_dvd_left hc.residue _)

end Shadow

end
end Planar.Sieve
