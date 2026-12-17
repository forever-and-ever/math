import Planar.RelayCrosshair

/-!
# A passing row forces both simultaneous errors to vanish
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

variable (c : Angles g target) {p : Plan g target} {n w : ℕ} {x : Grid g target}
  {a b : ℤ}

theorem twin_read (high : 180*beat ≤ target) (safe : Switched x) (past : x.Follows p n)
    (endAt : c.baseAt n+w = c.port n)
    (pass : Window.Pass (c.layout.row (c.draft p x (c.flaw n a b)) (c.baseAt n) w))
    (d : Bool) {i : ℤ} (small : i = 0 ∨ i = 1) :
    Bit (lamp (d = true) + (if i = 0 then a else b)) := by
  have atEye := c.signal_at d small n
  have bit := c.layout.measured _ pass atEye.1 (by omega) (c.isolated d n small)
  rw [draft] at bit
  change Bit (c.exposed p x (c.eye n i d)+c.flaw n a b (c.eye n i d)) at bit
  rw [c.aiming d small,eye,c.front safe past atEye.2.le,c.read _ _ (show Narrow i by
    unfold Narrow; omega),p.compare high d small] at bit
  exact bit

theorem inspected (high : 180*beat ≤ target) (safe : Switched x) (past : x.Follows p n)
    (endAt : c.baseAt n+w = c.port n)
    (pass : Window.Pass (c.layout.row (c.draft p x (c.flaw n a b)) (c.baseAt n) w)) :
    a = 0 ∧ b = 0 := by
  have forced (i : ℤ) (h : i = 0 ∨ i = 1) : (if i = 0 then a else b) = 0 := by
    have lo := c.twin_read high safe past endAt pass false h
    have hi := c.twin_read high safe past endAt pass true h
    simp only [lamp,Bool.false_eq_true,if_false,if_true,Bit] at lo hi
    omega
  exact ⟨forced 0 (.inl rfl),forced 1 (.inr rfl)⟩

theorem checked_row (safe : Switched x) (past : x.Follows p n)
    (endAt : c.baseAt n+w = c.port n) :
    c.layout.row (c.draft p x (c.flaw n 0 0)) (c.baseAt n) w =
      c.layout.row (c.design p) (c.baseAt n) w := by
  refine c.layout.congr _ ?_
  intro z _ hi
  have le : z ≤ c.port n := by omega
  simp [draft,c.to_port safe past le,c.front safe past le,design,flaw]

end Angles

end

end Planar.Relay
