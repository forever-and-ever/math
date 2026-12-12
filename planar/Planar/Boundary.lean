import Planar.Tape

/-! The input is an integer rank-one matrix. Only its kernel depends on the input. -/

namespace Planar
open Mortality Mortality.Compiler Mortality.OneCounter FixedAllocation Tape
open LeanWang.Kari.SignedPrimrec

theorem counter_primrec : Primrec (fun n => (initial n).counter) := by
  have power : Primrec₂ ((· ^ ·) : Nat → Nat → Nat) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  simpa [initial, encodeSource, SourceMachine.initialConfiguration, primeCode, primeClock] using
    (Primrec.pred.comp (Primrec.nat_mul.comp (power.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 5)))

/-- A unary address is a choice of chart and of physical length for each configuration. -/
structure Boundary where
  /-- Chart identifying a program boundary. -/
  phase : Nat
  /-- Zero count before the unary marker. -/
  length : Configuration Nat → Nat
  effective : Primrec (fun n => length (initial n))

namespace Boundary

/-- Integral representative of a unary projective point. -/
def column (q n : Nat) : IntVec2 :=
  ⟨P^n + phaseShift q * (1 - P^(n+1)), 1 - P^(n+1)⟩

theorem column_cast (q n : Nat) : (column q n).cast = point q n n := by
  rw [point, phasePoint_eq_integerVector]
  rfl

theorem column_nonzero (q n : Nat) : (column q n).Nonzero := by
  right
  have nd := one_sub_power_not_dvd codingPrime (n+1) codingPrime_isPrime.1 (by omega)
  intro hz
  change 1 - P^(n+1) = 0 at hz
  exact nd (hz.symm ▸ dvd_zero P : P ∣ 1 - P^(n+1))

theorem rankOne_primrec (s : IntVec2) (q : Nat) {f : Nat → Nat} (hf : Primrec f) :
    Primrec (fun n => integerRankOneMatrix s (column q (f n))) := by
  have powNat : Primrec₂ ((· ^ ·) : Nat → Nat → Nat) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have powInt {g : Nat → Nat} (h : Primrec g) : Primrec (fun n => P^g n) := by
    simpa using intOfNat.comp (powNat.comp (Primrec.const codingPrime) h)
  have den := intAdd.comp (Primrec.const (1 : Int)) (intNeg.comp (powInt (Primrec.succ.comp hf)))
  have num := intAdd.comp (powInt hf) (intMul.comp (Primrec.const (phaseShift q)) den)
  have entries := Primrec.pair (intMul.comp (Primrec.const s.x) den)
    (Primrec.pair (intNeg.comp (intMul.comp (Primrec.const s.x) num))
      (Primrec.pair (intMul.comp (Primrec.const s.y) den)
        (intNeg.comp (intMul.comp (Primrec.const s.y) num))))
  refine (Primrec.of_equiv_iff PaperTheorem.intMatrixEquiv).mp (entries.of_eq fun n => ?_)
  simp only [integerRankOneMatrix, PaperTheorem.intMatrixEquiv, Equiv.coe_fn_mk, column, sub_eq_add_neg]
  rfl

variable (b : Boundary)

/-- The rational line at a machine boundary. -/
def frame (s : Configuration Nat) := point b.phase (b.length s) (b.length s)

/-- Fixed halt image, input-dependent kernel. -/
def query (n : Nat) :=
  integerRankOneMatrix (column b.phase (b.length halt)) (column b.phase (b.length (initial n)))

theorem mortal_of_reach {ms : List IntMatrix2} (ns : ∀ m ∈ ms, m.Nonsingular) {n : Nat}
    (reach : ProjectivelyReachable (ms.map IntMatrix2.cast) (b.frame halt) (b.frame (initial n)) ↔
      SourceMachine.QuotientHalts n) :
    IntegerMortal (b.query n :: ms) ↔ SourceMachine.U2Halts n := by
  refine (one_integer_rankOne_mortality_iff ms _ _ ns
    (column_nonzero _ _) (column_nonzero _ _)).trans ?_
  rw [IntegerProjectivelyReachable, column_cast, column_cast]
  exact reach.trans (SourceMachine.quotientHalts_iff_u2Halts n)

end Boundary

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

theorem Boundary.no_decider (b : Boundary) {ms : List IntMatrix2}
    (correct : ∀ n, IntegerMortal (b.query n :: ms) ↔ SourceMachine.U2Halts n) :
    ¬ ∃ accepts : IntMatrix2 → Prop, ComputablePred accepts ∧
      ∀ m, m.RankOne → (accepts m ↔ IntegerMortal (m :: ms)) :=
  exclude_decider (q := b.query) (Boundary.rankOne_primrec _ _ b.effective)
    (fun _ => integerRankOneMatrix_rankOne (Boundary.column_nonzero _ _) (Boundary.column_nonzero _ _))
    correct

end Planar
