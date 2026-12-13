import Planar.Mass

/-! # Mass of a symbolic signal -/

namespace Planar.Sieve.Calendar
open Mortality Tape
noncomputable section

namespace Series

/-- Total variation of the coefficient list, even before coincidences. -/
def mass : Series → Int
  | [] => 0
  | (_,d)::a => |d|+mass a

theorem mass_align (a : Series) (k : Form) : (a.align k).mass=a.mass := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    obtain ⟨f,d⟩ := x
    change |d|+mass (align a k)=|d|+mass a
    rw [ih]

theorem funded {z : R} (nz : (z:Rat)≠0) (v : List Int) (a : Series) :
    Funded z (a.value z v) a.mass := by
  induction a with
  | nil =>
    exact ⟨0,0,by simp [value],by simpa [mass] using Cost.literal (z := z) 0⟩
  | cons x a ih =>
    obtain ⟨f,d⟩ := x
    obtain ⟨k,y,eq,fee⟩ := ih
    let m := (-f.atV v).toNat
    obtain ⟨j,lo⟩ := Int.eq_ofNat_of_zero_le
      (show 0≤(↑(m+k):Int)+f.atV v by unfold m; omega)
    refine ⟨m+k,z^j*(d:R)+z^m*y,?_,((Cost.literal d).shift j).add (fee.shift m)⟩
    rw [value,mul_add,← mul_assoc,← zpow_natCast (z:Rat) (m+k),← zpow_add₀ nz,lo,zpow_natCast,
      zpow_natCast,pow_add,mul_assoc _ _ (value _ _ a),eq]
    push_cast
    rfl

theorem budget {z : R} (nz : (z:Rat)≠0) (v : List Int) {a : Series} (h : a.mass≤800) :
    Funded z (a.value z v) 800 := by
  obtain ⟨k,y,eq,fee⟩ := funded nz v a
  exact ⟨k,y,eq,fee.relax h⟩

end Series

end
end Planar.Sieve.Calendar
