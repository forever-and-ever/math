import Planar.RelayTerminal

/-!
# A physical reader synchronized with the arithmetic

The account pays for every local comparison within the covers. The
off-grid condition is used only to distinguish a real finish from a
reflection with a wrong guess.
-/

namespace Planar.Relay
open Sieve Calendar MatrixMortality ReturnHinge HeptagonalRelay

/-- Only numerical obligations. No successful or legal word is assumed. -/
structure Rig where
  /-- Ratio at a raw reset. -/
  q : ℚ
  /-- Finite taps and delayed response. -/
  plate : Plate q
  /-- Coefficient ring for the physical parser. -/
  place : Place q
  /-- Tick base for the division rules. -/
  clock : Clock
  /-- Uniform allowance for local fields. -/
  radius : ℕ
  /-- Remaining part of the mask after its first twenty-one digits. -/
  ink : ℚ
  tick : Tick place clock plate.frame
  offset : ¬(2*plate.frame) ∣ plate.pitch
  account : Account plate.dial place radius ink

namespace Rig

variable (m : Rig)

/-- The planar data carried between successive rank-two cuts. -/
abbrev dial := m.plate.dial

/-- One physical digit. -/
abbrev r := m.q^7

/-- One arithmetic tick. -/
abbrev Z := m.clock.Z

/-- Mortality of the actual three-dimensional pair. -/
def dead :=
  IsMortal (ReturnFamily.pairGenerator m.dial.device.clock
    (m.dial.device.enter*m.dial.device.exitChart))

theorem fit : m.dial.Fit m.place := m.account.fit

theorem launch : m.dead ↔ Live m.dial m.place (fresh m.dial (1+m.dial.edge)) :=
  m.fit.launch

theorem r_ne : m.r ≠ 0 := pow_ne_zero _ m.fit.sign.ne

theorem period (k : ℕ) : m.r^(2*m.plate.frame*k) = m.Z^k := by
  rw [pow_mul,← m.tick.period]

theorem closed {a b : ℚ} {n : ℕ} {u v : ℤ}
    (num : Price m.clock a u) (den : Price m.clock b v) (low : Minor m.clock b 1)
    (cap : u+v+v ≤ 40000) (out : Exit m.dial m.place n (a/b)) :
    Reads m.place 1 (a/b) 0 ∧
      ∃ k < n, ReturnHinge.Walk m.dial m.place k (input m.dial (flip (a/b))) := by
  rcases out with halt|⟨seen,k,lt,path⟩
  · exact (m.tick.terminal num den low cap m.offset halt).elim
  · exact ⟨seen,k,lt,k,le_rfl,6,le_rfl,path⟩

/-- A finish one frame after a pulse is possible only at exact equality. -/
theorem finish {n : ℕ} {u : ℚ} (mem : u ∈ m.place.ring)
    (out : Exit m.dial m.place n
      (m.Z*u/m.r^m.plate.frame+(1-m.dial.edge))) : m.Z*u = 0 := by
  rcases out with eq|⟨low,_⟩
  · have zero := add_right_cancel (eq.trans (zero_add _).symm)
    exact (div_eq_zero_iff.mp zero).resolve_right (pow_ne_zero _ m.r_ne)
  · have pos := m.tick.length
    have tail : Reads m.place 1 (m.Z*u/m.r^m.plate.frame) 0 := by
      rw [Z,r,m.tick.period,two_mul,pow_add,mul_assoc,
        mul_div_cancel_left₀ _ (pow_ne_zero _ m.r_ne)]
      exact tick_tail pos mem
    have edge := m.fit.edgeAt.lower (show 1 ≤ 8 by decide)
    have diff : Reads m.place 1 (↑(2:ℤ)) 0 :=
      ((tail.add (Reads.one.sub edge)).alter (b := ↑(2:ℤ)) (by norm_num)).symm.trans low
    exact ((by decide : (2:ℤ) ≠ 0) (m.tick.clear.erase (by decide) diff)).elim

end Rig

/-- The two preassigned scales suffice for the joint account. -/
theorem assemble {R M T B D : ℕ} (p : Plate (radix (51859*R) M))
    (s : Place (radix (51859*R) M)) (layout : p.Ready s T)
    (one : 1 ≤ B)
    (room : 2*(B+21*(Plate.fee T+1)) ≤ D)
    (real : separation (Plate.fee T) D ≤ 51859*R) (pos : 0 < M)
    (residue : Clear s (50000+4*(reserve (51859*R)+allowance (2*Plate.fee T+1) D+10))) :
    ∃ (c : Clock) (y : ℚ), Tick s c p.frame ∧ Account p.dial s B y := by
  have h := quiet_radix real pos
  obtain ⟨c,tick⟩ := mount (show 0 < p.frame from (by decide : 0 < 2).trans_le layout.frame)
    h.sign h.size (radix_mem R M) (residue.lower (Nat.le_add_right _ _))
  obtain ⟨y,account⟩ := layout.account one room real pos (residue.lower (Nat.le_add_left _ _))
  exact ⟨c,y,tick,account⟩

end Planar.Relay
