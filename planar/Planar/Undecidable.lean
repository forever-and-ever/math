import Planar.Encode
import Planar.Boundary

namespace Planar.Network
open Mortality Mortality.Compiler Mortality.OneCounter FixedAllocation Address Tape
set_option maxRecDepth 12000

/-- One address bias for each control label. -/
def boundary : Boundary where
  phase := root
  length c := pack c.state c.counter
  effective := Primrec.nat_sub.comp
    (Primrec.nat_mul.comp (Primrec.const stride) (Primrec.succ.comp counter_primrec))
    (Primrec.const (bias 1 + 1))

theorem nonsingular : ∀ m ∈ matrices, m.Nonsingular := blocks_nonsingular atoms Atom.word

theorem reachable (n : Nat) :
    ProjectivelyReachable (matrices.map IntMatrix2.cast) (encode halt) (encode (initial n)) ↔
      SourceMachine.QuotientHalts n := by
  refine (blocks_reachable atoms Atom.word Admitted
    (fun a => (admitted_iff a).2) (fun a ha => ⟨a, (admitted_iff a).1 ha, rfl⟩) _ _).trans ?_
  constructor
  · rintro ⟨xs, valid, line⟩
    have nz := point_nz root (pack halt.state halt.counter) (pack halt.state halt.counter)
    have endpoint := (tagged root (pack (initial n).state (initial n).counter) (pack (initial n).state (initial n).counter)).local
    have inside := allStatesLocal_of_final_local (by decide : 0 < codingPrime) _ nz
      (LocalAt.of_sameLine endpoint (physicalWordAction_nonzero (by decide) _ nz) line)
    exact seeded_sound (decode (by decide) (by change 1≤278; decide) ⟨valid,inside,line⟩)
  · exact fun h => encode_run (seeded_complete h)

theorem mortal_iff (n : Nat) : IntegerMortal (boundary.query n :: matrices) ↔ SourceMachine.U2Halts n :=
  boundary.mortal_of_reach nonsingular (reachable n)

theorem no_decider :
    ¬ ∃ accepts : IntMatrix2 → Prop, ComputablePred accepts ∧
      ∀ m, m.RankOne → (accepts m ↔ IntegerMortal (m :: matrices)) := by
  exact boundary.no_decider mortal_iff

theorem planar_502 :
    ∃ fixed : List IntMatrix2, fixed.length+1=502 ∧ (∀ m ∈ fixed, m.Nonsingular) ∧
      ¬ ∃ accepts : IntMatrix2 → Prop, ComputablePred accepts ∧
        ∀ m, m.RankOne → (accepts m ↔ IntegerMortal (m::fixed)) :=
  ⟨matrices,count,nonsingular,no_decider⟩

end Planar.Network
