import Planar.RelayParapet

/-!
# Half of the account is free at every honest cut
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

open Beam

theorem Window.reserve {m : Rig} {x : Beam} {w : List Window}
    (space : Room m) (tail : Paid m x) (half : Meter m.place (m.radius/2) x.bias)
    (sized : ∀ a ∈ w, Atom.Sized m a.1) :
    Paid m (roll m w x) ∧ Meter m.place (m.radius/2) (roll m w x).bias := by
  induction w with
  | nil => exact ⟨tail,half⟩
  | cons a w ih =>
    have ok := sized a List.mem_cons_self
    have pay := (ih (fun b mem => sized b (List.mem_cons_of_mem _ mem))).1
    have back := pay.padded space a.2 a.1.active
    have ne : a.1.raw ≠ [] := by cases a.1 <;> simp [Atom.raw,hollow,filled,socket]
    exact ⟨back.stack (ok.digits space),back.half ne (ok.digits space)⟩

namespace Drawing.Built

variable {c : Angles g target} {m : Rig} (h : c.drawing.Built c.allowance m)
include h

theorem solvent (p : Plan g target) (high : 180*beat ≤ target) {l : ℕ}
    (le : l ≤ c.baseAt p.extent) : Meter m.place (m.radius/2) (c.nest p m l).bias := by
  have half := h.threshold_half (Farewell.zero m)
  have pay : Paid m (threshold m (Beam.fixed 0)) := by
    refine ⟨half.relax (by linarith [Nat.cast_nonneg (α := ℚ) m.radius]),?_⟩
    rw [threshold_zero]
    exact Meter.zero.relax (by positivity)
  have widths := c.sizes p h.ready high
  rw [c.spelling_split p le] at widths
  exact (Window.reserve h.ready pay half (w := c.remain p l) (fun a mem =>
    widths a (List.mem_append.mpr (.inr mem)))).2

end Drawing.Built

end

end Planar.Relay
