import Planar.RelaySelector

/-!
# Computing the change of coordinates
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge

noncomputable section
open Classical

namespace Search

variable {α : Type} [Primcodable α] {m : α → Rig}

namespace Model
variable (h : Model m)
include h

theorem v : Primrec fun a => (m a).dial.v :=
  plus.comp (const (-1)) (times.comp (raise.comp h.q (const 8)) h.mask)

theorem u : Primrec fun a => (m a).dial.u := divide.comp h.q h.v

theorem step : Primrec fun a => (m a).dial.step :=
  times.comp (times.comp (raise.comp h.u (const 6)) h.v) (minus.comp (const 1) h.v)

theorem zero : Primrec fun a => (m a).dial.zero := by
  have power (n : ℕ) := raise.comp h.u (const n)
  have first := plus.comp (plus.comp (const 1) h.u) (power 2)
  have head := plus.comp (plus.comp (plus.comp first (power 3)) (power 4)) (power 5)
  have last := times.comp (power 6) (raise.comp h.v (const 2))
  exact divide.comp (plus.comp head last) (minus.comp (const 1) h.r)

theorem center : Primrec fun a => (m a).dial.t :=
  times.comp (raise.comp h.v (const 6)) (plus.comp h.zero (times.comp h.step h.base))

theorem signal : Primrec fun a => (m a).dial.d :=
  times.comp (times.comp (raise.comp h.q (const 6))
    (minus.comp (raise.comp h.v (const 2)) h.v)) h.gain

theorem slope : Primrec fun a => (m a).dial.h := divide.comp h.u h.v

theorem origin : Primrec fun a => (m a).dial.b :=
  divide.comp (const 1) (minus.comp (const 1) h.slope)

theorem mark {y : α → ℚ} (e : Primrec y) : Primrec fun a => (m a).dial.mark (y a) :=
  plus.comp (minus.comp (times.comp h.v h.center) h.origin)
    (times.comp (times.comp h.v h.signal) e)

theorem k : Primrec fun a => (m a).dial.device.k := h.mark (plus.comp (const 1) h.edge)

theorem c : Primrec fun a => (m a).dial.device.c :=
  h.mark (minus.comp (const 1) (divide.comp (const 1) h.edge))

theorem beta : Primrec fun a => (m a).dial.device.beta :=
  divide.comp (minus.comp h.k (times.comp h.slope h.c)) (minus.comp h.k h.c)

end Model

end Search

end

end Planar.Relay
