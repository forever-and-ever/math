import Planar.RelayHarbor

/-!
# The four early comparison cells
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)
open MatrixMortality ReturnHinge

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

namespace Angles

variable (c : Angles g target)

/-- One of the two copies of column i of the comparison. -/
def eye (n : ℕ) (i : ℤ) (b : Bool) := c.atCell (.track (.signal b) .main) i n

/-- The support of a duplicated signal. -/
def eyes (n : ℕ) (i z : ℤ) :=
  lamp (z = c.eye n i false) + lamp (z = c.eye n i true)

/-- Simultaneous digit and launch errors, in the two distinct columns. -/
def flaw (n : ℕ) (a b z : ℤ) := a*c.eyes n 0 z + b*c.eyes n 1 z

variable {n : ℕ} {i j z : ℤ}

theorem hit (b : Bool) (si : i = 0 ∨ i = 1) (sj : j = 0 ∨ j = 1) :
    c.eyes n j (c.eye n i b) = lamp (i = j) := by
  have ne (d : Bool) : c.eye n i b = c.eye n j d ↔ i = j ∧ b = d := by
    constructor
    · intro eq
      obtain ⟨same,eq',_⟩ := c.unique (show Narrow i by unfold Narrow; omega)
        (show Narrow j by unfold Narrow; omega) eq
      exact ⟨eq',by simpa using same⟩
    · rintro ⟨rfl,rfl⟩; rfl
  cases b <;> simp [eyes,lamp,ne]

theorem aiming (d : Bool) (si : i = 0 ∨ i = 1) (a b : ℤ) :
    c.flaw n a b (c.eye n i d) = if i = 0 then a else b := by
  rw [flaw,c.hit d si (.inl rfl),c.hit d si (.inr rfl)]
  rcases si with rfl|rfl <;> simp [lamp]

theorem located {a b : ℤ} (nz : c.flaw n a b z ≠ 0) :
    ∃ d i, (i = 0 ∨ i = 1) ∧ z = c.eye n i d := by
  by_contra! absent
  have off (i : ℤ) (h : i = 0 ∨ i = 1) : c.eyes n i z = 0 := by
    simp [eyes,lamp,absent _ i h]
  exact nz (by rw [flaw,off _ (.inl rfl),off _ (.inr rfl)]; ring)

theorem isolated (b : Bool) (n : ℕ) (si : i = 0 ∨ i = 1) :
    c.layout (c.eye n i b) ≠ .pair ∧ c.layout (c.eye n i b) ≠ .button := by
  rw [layout]
  split
  · exact ⟨by decide,by decide⟩
  · have inside : Narrow i := by unfold Narrow; omega
    rw [eye,c.recur_at _ _ _ inside]
    rcases si with rfl|rfl <;> cases b <;> simp [Aisle.tile,show (1:ℤ) ∉ pinset by decide +kernel]

theorem slight {a b : ℤ} (left : |a| ≤ 200) (right : |b| ≤ 200) :
    c.ErrorAt (c.flaw n a b) := by
  constructor
  · intro z
    by_cases off : c.flaw n a b z = 0
    · rw [off]; decide
    obtain ⟨d,i,h,rfl⟩ := c.located off
    rw [c.aiming d h]
    split <;> assumption
  · intro z nz
    obtain ⟨d,i,h,rfl⟩ := c.located nz
    exact (c.isolated d n h).symm

end Angles

end

end Planar.Relay
