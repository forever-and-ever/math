import Planar.Frame
import Planar.SmallMachine

/-! Soundness of the table interpreter at the two endpoints of the reduction. -/

namespace Planar.Small
open Mortality Mortality.Compiler Mortality.OneCounter FixedAllocation Tape
open Planar.Network (play point_nz)
open Planar.Store (boundary)

theorem halts_of_action {n : Nat} {xs : List Atom} (valid : ∀ a ∈ xs, Small.valid a)
    (line : SameLine (play (expand xs) (boundary.frame halt)) (boundary.frame (initial n))) :
    SourceMachine.QuotientHalts n := by
  have nz := point_nz boundary.phase (boundary.length halt) (boundary.length halt)
  have endpoint := (tagged boundary.phase (boundary.length (initial n)) (boundary.length (initial n))).local
  have inside := allStatesLocal_of_final_local (by decide : 0 < codingPrime) _ nz
    (LocalAt.of_sameLine endpoint (physicalWordAction_nonzero (by decide) _ nz) line)
  exact seeded_sound (Store.decode (by decide) (by change 1 ≤ 278; decide) (by decide)
    (Store.initial_lower n) (parse (m := .high) ⟨valid, inside, line⟩))

end Planar.Small
