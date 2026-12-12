import Mortality.OneCounter.FixedEdges
import Mortality.PaperTheorem

/-! The fixed program and the integer rank-one boundary shared by the
planar reductions. The physical alphabet is not part of this interface. -/

namespace Planar
open Mortality Mortality.Compiler Mortality.OneCounter
open LeanWang.Kari.SignedPrimrec

/-- Integer base of the periodic stream. -/
abbrev Tape.P : Int := codingPrime

/-- Naming matrices by a finite alphabet loses no unrestricted words. -/
theorem lift_word {α : Type} {letters : List α} {f : α → IntMatrix2} {w : List Matrix2}
    (over : WordOver ((letters.map f).map IntMatrix2.cast) w) :
    ∃ xs, WordOver letters xs ∧ w = xs.map fun a => (f a).cast := by
  induction w with
  | nil => exact ⟨[], wordOver_nil _, rfl⟩
  | cons x w ih =>
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (over x List.mem_cons_self)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    obtain ⟨xs, ok, rfl⟩ := ih (fun y hy => over y (List.mem_cons_of_mem _ hy))
    exact ⟨a :: xs, wordOver_cons ha ok, rfl⟩

namespace Network

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem bounds {e : Edge Nat} (h : e ∈ fixedProgram.edges) :
    e.source ≤ 278 ∧ e.target ≤ 278 ∧ (e.instruction = .increment →
      e.source=278 ∧ e.target=278) := by
  have checks : fixedProgram.edges.all (fun a => decide (a.source ≤ 278 ∧ a.target ≤ 278 ∧
      (a.instruction=.increment → a.source=278 ∧ a.target=278))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp checks e h)

end Network

theorem rankOne_effective (s : IntVec2) {a b : Nat → Int} (num : Primrec a) (den : Primrec b) :
    Primrec (fun n => integerRankOneMatrix s ⟨a n,b n⟩) := by
  have entries := Primrec.pair (intMul.comp (Primrec.const s.x) den)
    (Primrec.pair (intNeg.comp (intMul.comp (Primrec.const s.x) num))
      (Primrec.pair (intMul.comp (Primrec.const s.y) den)
        (intNeg.comp (intMul.comp (Primrec.const s.y) num))))
  refine (Primrec.of_equiv_iff PaperTheorem.intMatrixEquiv).mp (entries.of_eq fun n => ?_)
  rfl

theorem exclude_decider {ms : List IntMatrix2} {q : Nat → IntMatrix2}
    (effective : Primrec q) (rank : ∀ n, (q n).RankOne)
    (correct : ∀ n, IntegerMortal (q n :: ms) ↔ SourceMachine.U2Halts n) :
    ¬ ∃ accepts : IntMatrix2 → Prop, ComputablePred accepts ∧
      ∀ m, m.RankOne → (accepts m ↔ IntegerMortal (m :: ms)) := by
  rintro ⟨accepts, h, corr⟩
  refine SourceMachine.LeanWangMortality.mortalityFamily_not_computable_unconditional
    (ComputablePred.computable_of_manyOneReducible (q := accepts) ?_ h)
  refine ⟨q, effective.to_comp, fun n => ?_⟩
  rw [corr _ (rank n), correct]
  exact Main.mortalityFamily_iff_u2Halts n

end Planar
