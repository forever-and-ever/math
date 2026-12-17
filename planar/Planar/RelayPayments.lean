import Planar.RelayStrokes

/-!
# Finite evidence of exact admission and exit payments
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge
open Sieve Calendar Shuttle Shuttle.Scale

noncomputable section
open Classical

namespace Search

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

namespace Model

variable {m : α → Rig} {n : α → ℕ} {x : α → ℚ} (h : Model m)
include h

theorem time : Primrec fun a => 2*(m a).plate.frame := nat_mul.comp (const 2) h.frame

theorem balance (length : Primrec n) (point : Primrec x) :
    Attested fun a => Balance (m a).dial (n a) (x a) := by
  have fix := fst (α := α) (β := Strokes)
  have via := h.comp fix
  have w := snd (α := α) (β := Strokes)
  have size := Primrec.eq.comp (nat_add.comp (list_length.comp w) (const 1)) (length.comp fix)
  have charge := plus.comp ((h.input point).comp fix) (times.comp (via.writes w) via.mask)
  have tail := times.comp (raise.comp via.r (length.comp fix)) (via.input via.delta)
  have line := Primrec.eq.comp charge (plus.comp (via.bits w) tail)
  exact (Attested.check (size.and line)).project

theorem launch (g : Scale) :
    Attested fun z => ∃ k, Balance (m z).dial (2*(m z).plate.frame*k)
      (1+(m z).dial.edge+(m z).Z^(k+seed g)) := by
  have via := h.comp (fst (β := ℕ))
  have size := nat_mul.comp via.time snd
  have delay := raise.comp via.Z (nat_add.comp snd (const (seed g)))
  exact (via.balance size (plus.comp (plus.comp (const 1) via.edge) delay)).project

theorem finish (p : Primrec n) :
    Attested fun z => let t := 2*(m z).plate.frame*n z+(m z).plate.frame
      Balance (m z).dial t (-(m z).Z^(n z)-(m z).r^t*(1-(m z).dial.edge)) := by
  have size := nat_add.comp (nat_mul.comp h.time p) h.frame
  have tail := times.comp (raise.comp h.r size) (minus.comp (const 1) h.edge)
  exact h.balance size (minus.comp (negate.comp (raise.comp h.Z p)) tail)

theorem discharge {r : α → Row} (row : Primrec r) (p : Primrec x) :
    Attested fun a => Fare.Paid (m a) (unpack (r a)) 1 (x a) := by
  have old : Primrec (fun z : (α × Beam) × Strokes => z.1.1) := fst.comp fst
  have via := h.comp old
  have cost := nat_add.comp (nat_mul.comp via.time (const 1)) (fst.comp (snd.comp (snd.comp (row.comp old))))
  have size := Primrec.eq.comp (nat_add.comp (list_length.comp snd) (const 1)) cost
  have line := Primrec.eq.comp (evaluate.comp (snd.comp fst) (p.comp old)) (via.charge snd)
  exact (Attested.check (size.and line)).project.among (ports row)

end Model

end Search

end

end Planar.Relay
