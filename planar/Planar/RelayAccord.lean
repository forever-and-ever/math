import Planar.RelaySentinel

/-!
# Both finite certificates for the same physical pair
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

namespace Drawing.Built

variable {c : Angles g target} {m : Rig} (h : c.drawing.Built c.allowance m)
include h

theorem tables (high : 180*beat ≤ target) :
    ∃ a b, Patrol m g target a ∧ Funding m g target b :=
  (local_iff m g h.vacuum.some (by have := Shuttle.Scale.beat_pos; omega)).mp
    ⟨⟨_,h.guards high⟩,h.casting high⟩

theorem exact_run {i : ℕ} (eq : target = g.addr (g.input i)) :
    m.dead ↔ Mortality.SourceMachine.U2Halts i := by
  subst target
  obtain ⟨_,_,guard,pay⟩ := h.tables (far g _).le
  exact splice guard pay

end Drawing.Built

theorem both_tables (g : Scale) (target : ℕ) (high : 180*beat ≤ target) :
    ∃ (c : Angles g target) (m : Rig), c.drawing.Built c.allowance m ∧
      ∃ a b, Patrol m g target a ∧ Funding m g target b := by
  obtain ⟨c⟩ := angles g target
  obtain ⟨m,h⟩ := c.drawing.build c.allowance
  exact ⟨c,m,h,h.tables high⟩

/-- For every input the checked construction gives a rational pair.
Any realization of the integer drawing at the prescribed allowance
works. No computability hypothesis and no bounds on words are used. -/
theorem physical_pair (g : Scale) (i : ℕ) :
    ∃ c : Angles g (g.addr (g.input i)), (∃ m, c.drawing.Built c.allowance m) ∧
      ∀ m, c.drawing.Built c.allowance m → (m.dead ↔ Mortality.SourceMachine.U2Halts i) := by
  obtain ⟨c⟩ := angles g (g.addr (g.input i))
  exact ⟨c,c.drawing.build _,fun _ h => h.exact_run rfl⟩

end

end Planar.Relay
