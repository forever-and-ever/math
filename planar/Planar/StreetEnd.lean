import Planar.DecodeStreet
import Planar.EncodeStreet

/-!
# Mortality of 33 planar integer matrices

Thirty-two nonsingular matrices are fixed. Only the kernel of the extra
rank-one matrix varies. Its entries are primitive recursive in the input.
-/

namespace Planar.Street
open Mortality OneCounter Compiler Sieve

/-- Fixed physical generators; all calls to the mask use the same table. -/
noncomputable def matrices := program.board.deck.matrices

theorem count : matrices.length+1=33 := rfl

theorem nonsingular : ∀ m ∈ matrices, m.Nonsingular := program.board.deck.nonsingular

/-- Command boundaries use offset 6001 and one fewer zero than the exponent. -/
def boundary : Boundary where
  phase := 1000
  length s := address s-1
  effective := Primrec.nat_sub.comp (Primrec.nat_sub.comp
    (Primrec.nat_mul.comp (Primrec.const (scale*stride)) (Primrec.succ.comp counter_primrec))
    (Primrec.const (scale*(bias+width*0+input 1)))) (Primrec.const 1)

private theorem boundary_site {s : Configuration Nat} (hs : s.state ≤ 278) :
    Site s.counter 0 (input s.state) :=
  high s.counter (by decide) rfl (.inl ⟨s.state, hs, rfl⟩)

private theorem frame {s : Configuration Nat} (h : 0 < address s) :
    SameLine (boundary.frame s) (idle (address s)) := by
  change SameLine (Tape.point 1000 (address s-1) (address s-1)) _
  obtain ⟨m, eq⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [eq]
  exact (idle_point m).symm

theorem reachable (n : Nat) :
    ProjectivelyReachable (matrices.map IntMatrix2.cast) (boundary.frame halt)
      (boundary.frame (initial n)) ↔ SourceMachine.QuotientHalts n := by
  have first := boundary_site (s := halt) (by decide)
  have last := boundary_site (s := initial n) (by change 1 ≤ 278; decide)
  have start := encode first (by decide)
  have finish := encode last (by
    have hp : 0 < 2^n := Nat.two_pow_pos n
    simp [initial, encodeSource, SourceMachine.initialConfiguration, primeCode, primeClock]
    omega)
  have big : 10 ≤ address halt := start.size first
  have large : 10 ≤ address (initial n) := finish.size last
  have ok : program.legal (address halt) := ⟨_, _, _, start, first⟩
  refine (Main.projectivelyReachable_congr (frame (by omega : 0 < address halt))
    (frame (by omega : 0 < address (initial n)))).trans ?_
  refine (program.exact_run closed ok (by omega) (by omega)).trans ?_
  exact ⟨fun run => seeded_sound (decode run start first (by decide) finish last
    (by change 1 ≤ 278; decide)), fun h => compile_run (seeded_complete h)⟩

theorem mortal_iff (n : Nat) :
    IntegerMortal (boundary.query n :: matrices) ↔ SourceMachine.U2Halts n :=
  boundary.mortal_of_reach nonsingular (reachable n)

theorem planar_33 :
    ∃ fixed : List IntMatrix2, fixed.length+1=33 ∧ (∀ m ∈ fixed, m.Nonsingular) ∧
      ¬ ∃ accepts : IntMatrix2 → Prop, ComputablePred accepts ∧
        ∀ m, m.RankOne → (accepts m ↔ IntegerMortal (m::fixed)) :=
  ⟨matrices, count, nonsingular, boundary.no_decider mortal_iff⟩

end Planar.Street
