import Planar.RelayCeiling

/-!
# Private tests and challenges are present in every trailing row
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

namespace Gird

variable (k : Gird) (x : Canvas) {l d : ℕ} {z : ℤ}

theorem passed (ok : Window.Pass (k.row x l d)) (lo : l ≤ z) (hi : z < (l:ℤ)+d) :
    ((k z).read (x z)).Pass :=
  ok (k.cell x z) ((k.mem x).mpr ⟨z,lo,hi,rfl⟩)

theorem measured (ok : Window.Pass (k.row x l d)) (lo : l ≤ z) (hi : z < (l:ℤ)+d)
    (single : k z ≠ .pair ∧ k z ≠ .button) : Bit (x z).ink :=
  Tile.learn _ _ (k.passed x ok lo hi) single

end Gird

namespace Angles

variable (c : Angles g target) {p : Plan g target} {x : Grid g target} {n l d : ℕ}

theorem revised (high : 180*beat ≤ target) (safe : Switched x) (prior : x.Follows p n)
    (start : l ≤ c.port n) (finish : l+d = c.baseAt (n+1))
    (pass : Window.Pass (c.layout.row (c.draft p x (fun _ => 0)) l d)) :
    ∃ q : Plan g target, Grid.Retains p q n ∧ x.Follows q ((n:ℤ)+1) := by
  have test {a : Aisle g target} {i : ℤ} (hi : Narrow i) (tile : a.tile i = .field)
      (inside : c.port n < c.atCell a i n ∧ c.atCell a i n < c.baseAt (n+1)) :
      Bit (c.exposed p x (c.atCell a i n)) := by
    have real : c.layout (c.atCell a i n) = .field := by
      rw [c.here a hi,if_neg (by omega),tile]
    have seen := c.layout.measured _ pass (z := c.atCell a i n) (by omega) (by omega)
      (by simp [real])
    simpa only [draft,add_zero] using seen
  refine c.interlock high safe prior ⟨?_,?_⟩
  · intro f i lo hi
    exact test (by unfold Narrow; omega) rfl (c.trial_at f lo hi n)
  · intro b
    exact test centre_col rfl (c.control_at b n)

theorem revision (high : 180*beat ≤ target) (safe : Switched x) (prior : x.Follows p n)
    (start : l ≤ c.port n) (finish : l+d = c.baseAt (n+1))
    (pass : Window.Pass (c.layout.row (c.draft p x (fun _ => 0)) l d)) :
    ∃ q : Plan g target, Grid.Retains p q n ∧
      c.layout.row (c.design p) 0 l = c.layout.row (c.design q) 0 l ∧
      c.layout.row (c.draft p x (fun _ => 0)) l d = c.layout.row (c.design q) l d := by
  obtain ⟨q,keep,next⟩ := c.revised high safe prior start finish pass
  refine ⟨q,keep,c.layout.congr _ ?_,c.layout.congr _ ?_⟩
  · intro i _ hi
    exact c.previous_design keep high (by omega)
  · intro i _ hi
    exact c.draft_final high keep safe next rfl (by omega)

end Angles

end

end Planar.Relay
