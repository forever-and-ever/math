import Planar.Windows

/-! # Finding the digit on the real grid -/

namespace Planar.Sieve
open Mortality Tape
noncomputable section

namespace Lens
open Cell
variable (l : Lens)

/-- Restore the bit origin and scale. -/
def place (x : R) := l.origin+l.scale*x

theorem location : 4≤10*l.origin ∧ 10*l.origin≤5 := by
  have a : 450000000000000000≤(center.r:R) ∧ (center.r:R)≤470000000000000000 :=
    by exact_mod_cast center_size
  have c := abs_le.mp (center_fits l).real
  norm_num [grid] at c
  constructor <;> linarith only [c.1,c.2,a.1,a.2]

theorem size : grid*l.scale ≤ 2100000000000 := by
  have a : (pitch.r:R)≤2000000000000 := by exact_mod_cast pitch_size.2
  linarith only [a,(abs_le.mp (pitch_fits l).real).2]

theorem narrow : grid*l.scale*grain ≤ 420 := by
  have h := mul_le_mul_of_nonneg_right l.size grain_pos.le
  linarith only [h,grain_tiny]

/-- Numerical tolerance for a bit and its unseen tail. -/
theorem window {t : R} (small : |t|≤2000) {d : Int} (hd : |d|≤450) :
    |grid*l.place (d+grain*t)-(center.r+pitch.r*(d:R))|≤2000000 := by
  have bound : |(d:R)|≤450 := by exact_mod_cast hd
  have diff : |(grid*l.scale-pitch.r)*d| ≤ 420*(450:R) := by
    rw [abs_mul]
    exact mul_le_mul (pitch_fits l).real bound (abs_nonneg _) (by norm_num)
  have tail : |grid*l.scale*grain*t| ≤ 420*(2000:R) := by
    rw [abs_mul,abs_of_pos (mul_pos (mul_pos (by norm_num [grid]) l.scale_pos) grain_pos)]
    exact mul_le_mul l.narrow small (abs_nonneg _) (by norm_num)
  have a := abs_le.mp (center_fits l).real
  have b := abs_le.mp diff
  have c := abs_le.mp tail
  rw [place,abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2]

theorem align (t : R) (d : Int) :
    pole^22 ∣ l.place (d+grain*t)-(center.m+pitch.m*(d:R)) := by
  have more : pole^22 ∣ l.scale*grain*t := by
    have high : pole^14 ∣ grain := pow_dvd_pow_of_dvd q_pole _
    exact dvd_mul_of_dvd_left (by rw [show 22=8+14 from rfl,pow_add]
                                  exact mul_dvd_mul l.scale_low high) _
  unfold place
  rw [show l.origin+l.scale*(d+grain*t)-(center.m+pitch.m*(d:R)) =
    l.origin-center.m+(l.scale-pitch.m)*d+l.scale*grain*t by ring]
  exact dvd_add (dvd_add (center_fits l).residue
    (dvd_mul_of_dvd_left (pitch_fits l).residue _)) more

end Lens

namespace Cell

theorem find {x : R} {d a b : Int} (hd : |d|≤450)
    (window : |grid*x-(center.r+pitch.r*(d:R))|≤2000000)
    (lo : a-3000000≤grid*x) (hi : grid*x≤b+3000000) :
    lower a≤d ∧ d≤upper b := by
  have range := abs_le.mp hd
  have box := abs_le.mp window
  refine ⟨max_le range.1 (neg_le.mpr ((Int.le_ediv_iff_mul_le pitch_pos).mpr ?_)),
    le_min range.2 ((Int.le_ediv_iff_mul_le pitch_pos).mpr ?_)⟩
  · rw [← Int.cast_le (R := R)]
    push_cast
    linarith only [lo,box.2]
  · rw [← Int.cast_le (R := R)]
    push_cast
    linarith only [hi,box.1]

end Cell

end
end Planar.Sieve
