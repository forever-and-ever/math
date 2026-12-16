import MatrixMortality.RelayRoutes
import MatrixMortality.ReturnScore

/-!
# Assembling the physical reader

This is the common root of the physical proof and its replay with the
independently pinned formalization of the arithmetic source machine.
-/

namespace MatrixMortality
open ReturnHinge

theorem ReturnHinge.Account.fit {q : ℚ} {g : Dial q} {s : Place q} {B : ℕ} {y : ℚ}
    (a : Account g s B y) : g.Fit s := by
  obtain ⟨_,_,_,_,reader,_⟩ := a.costs
  exact reader.glass.fit

theorem ReturnHinge.Dial.Fit.ranks {q : ℚ} {g : Dial q} {s : Place q} (f : g.Fit s) :
    g.device.clock.rank = 3 ∧ (g.device.enter*g.device.exitChart).rank = 2 := by
  have unit : IsUnit g.device.clock := by
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,g.device.determinant f.window.focus.diff]
    exact f.window.full
  exact ⟨by simpa using Matrix.rank_of_isUnit _ unit,g.device.cut_rank f.vneg.ne⟩

namespace HeptagonalRelay.Plate

/-- One choice of both scales pays for the census, all guard reads
and their overlapping stray writes. -/
theorem Ready.account {R M T B D : ℕ} {p : Plate (radix R M)} {s : Place (radix R M)}
    (layout : p.Ready s T) (one : 1 ≤ B) (room : 2*(B+21*(fee T+1)) ≤ D)
    (real : separation (fee T) D ≤ R) (pos : 0 < M)
    (residue : Clear s (4*(reserve R+allowance (2*fee T+1) D+10))) :
    ∃ y, Account p.dial s B y := by
  obtain ⟨reader,y,ink⟩ := (layout.program (quiet_radix real pos)).compile real pos residue
  exact ⟨y,one,_,_,_,_,reader,ink,room⟩

end HeptagonalRelay.Plate
end MatrixMortality
