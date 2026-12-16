import Planar.RelaySubset

/-! # A fixed regular language with undecidable incidence and exact membership -/

namespace Planar.Relay
open Mortality Shuttle

/-- Some word sends the input point −N to zero on the projective line. -/
def Hits (p : Base) (L : Language Bool) (N : Nat) :=
  ∃ w ∈ L, (p.run w (-(N : Rat), 1)).1 = 0

theorem query_effective (p : Base) : Primrec (query frame p) := by
  have power : Primrec₂ ((· ^ ·) : Nat → Nat → Nat) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have length := Primrec.nat_add.comp target_effective (Primrec.const frame.shift)
  have index := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 41) length)
    (Primrec.const 504)
  exact power.comp (Primrec.const (p.val^10)) index

/-- Program halting with input zero. -/
def Halts (code : Nat.Partrec.Code) := (code.eval 0).Dom

private theorem transfer (p : Base) (P : Nat → Prop)
    (spec : ∀ m, P (query frame p m) ↔ SourceMachine.U2Halts m) : Halts ≤₀ P :=
  SourceMachine.LeanWangMortality.halting_manyOneReducible_mortalityFamily_unconditional.trans
    ⟨_, (query_effective p).to_comp,
      fun m => (Main.mortalityFamily_iff_u2Halts m).trans (spec m).symm⟩

theorem script_hard (p : Base) :
    Halts ≤₀ Hits p (script p frame) ∧ Halts ≤₀ Contains p (script p frame) :=
  ⟨transfer p _ (incidence frame p), transfer p _ (powers frame p)⟩

private theorem undecidable {P : Nat → Prop} (hard : Halts ≤₀ P) : ¬ ComputablePred P :=
  fun h => ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible hard h)

/-- For every p ≥ 2, the same regular language witnesses both failures of
decidability. Only the natural number N is presented to either decider. -/
theorem binary (p : Base) : ∃ L : Language Bool, L.IsRegular ∧
    ¬ ComputablePred (Hits p L) ∧ ¬ ComputablePred (Contains p L) :=
  ⟨script p frame, script_regular p frame, undecidable (script_hard p).1,
    undecidable (script_hard p).2⟩

end Planar.Relay
