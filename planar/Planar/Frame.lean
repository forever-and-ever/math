import Planar.Boundary
import Planar.StoreComplete

/-! The address interpreter encodes machine boundaries in its high phase. -/

namespace Planar.Store
open Mortality Mortality.OneCounter

/-- Physical lengths of machine boundaries, before row selection. -/
def boundary : Boundary where
  phase := 1000
  length s := pack s.counter 0 (lowState s.state)
  effective := Primrec.nat_sub.comp
    (Primrec.nat_mul.comp (Primrec.const C) (Primrec.succ.comp counter_primrec))
    (Primrec.const (base + 0 * H + lowState 1 + 1))

theorem initial_lower (n : Nat) : 3 ≤ (Planar.initial n).counter := by
  have hp : 0 < 2^n := Nat.two_pow_pos n
  simp [Planar.initial, encodeSource, SourceMachine.initialConfiguration, primeCode, primeClock]
  omega

end Planar.Store
