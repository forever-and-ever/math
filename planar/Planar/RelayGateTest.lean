import Planar.RelaySuccessor

/-!
# The three possible forecast digits and the terminal alternative
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge
open Sieve Calendar Shuttle Shuttle.Scale

noncomputable section
open Classical

namespace Search

/-- The entire forecast alphabet. -/
def trits : Finset ℤ := {0,1,-1}

theorem trit {e : ℤ} (h : e = 0 ∨ e = 1 ∨ e = -1) : e ∈ trits := by
  simpa only [trits,Finset.mem_insert,Finset.mem_singleton] using h

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

namespace Model

variable {m : α → Rig} {k u : α → ℕ} {a : α → Row} {x : α → Beam} (h : Model m)
include h

theorem forecast_cost (b : Bool) : Primrec fun z => forecast (m z).clock b := by
  cases b with
  | false => exact const 0
  | true => exact raise.comp h.Z (const beat)

theorem turn (d e : ℤ) (b : Bool) :
    Primrec fun z => Beam.turn (m z) d e b :=
  point.comp (minus.comp (const ((d:ℚ)-e)) (h.forecast_cost b)) h.Z

theorem terminal : Primrec fun z => Beam.last (m z) :=
  point.comp (minus.comp (const 1) h.edge) (divide.comp h.Z (raise.comp h.r h.frame))

theorem forecast_test (g : Scale) (v : Primrec u)
    (r : Primrec a) (d : ℤ) (p : Primrec x) :
    Attested fun z => ∃ e b, Order g (u z) (unpack (a z)).cursor
      ((unpack (a z)).elapsed+1) e b ∧ x z = Beam.turn (m z) d e b := by
  let P := fun z e b => Order g (u z) (unpack (a z)).cursor
    ((unpack (a z)).elapsed+1) e b ∧ x z = Beam.turn (m z) d e b
  have one (e : ℤ) (b : Bool) : Attested fun z => P z e b :=
    .check ((orders g v (fst.comp r) (ticked r) e b).and (Primrec.eq.comp p (h.turn d e b)))
  have both (e : ℤ) : Attested fun z => ∃ b, P z e b :=
    ((one e false).or (one e true)).iff fun _ => (Bool.exists_bool).symm
  refine (alternatives (P := fun z e => ∃ b, P z e b) trits both).iff ?_
  intro z
  exact ⟨fun ⟨e,_,h⟩ => ⟨e,h⟩,fun ⟨e,b,o,eq⟩ => ⟨e,trit o.digit,b,o,eq⟩⟩

theorem gate_test (g : Scale) (v : Primrec u) (r : Primrec a) (d : ℤ) :
    Tests fun z => GateAt (m z) g (u z) (unpack (a z)) d := by
  have terminal := (h.comp (fst (β := Beam))).terminal
  have start : PrimrecPred (fun z : α × Beam =>
      (unpack (a z.1)).cursor = .band .reflection) :=
    (Primrec.eq.comp (fst.comp (r.comp fst)) (const home)).of_eq fun _ => Subtype.ext_iff
  have time := Primrec.eq.comp ((ticked r).comp (fst (β := Beam))) (v.comp fst)
  have finalGate := start.and (time.and ((literal (d = -1)).and (Primrec.eq.comp snd terminal)))
  exact ((h.comp fst).forecast_test g (v.comp fst) (r.comp fst) d snd).or (.check finalGate)

end Model

end Search

end

end Planar.Relay
