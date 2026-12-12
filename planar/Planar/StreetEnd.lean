import Planar.Compile
import Planar.DecodeStreet

/-!
# Mortality of fifteen planar integer matrices

There are fourteen fixed nonsingular matrices. The image line of the
extra rank-one matrix is fixed too; only its kernel encodes the input.
-/

namespace Planar.Street
open Mortality OneCounter Compiler Sieve Tape
open LeanWang.Kari.SignedPrimrec
noncomputable section

/-- Fix the same solutions of the finite congruences for all queries. -/
def frame := Classical.choice Gauge.exists_gauge

/-- The fixed address program. -/
abbrev program := frame.program

/-- The full fixed part of the instance. -/
def matrices := program.board.deck.matrices

theorem count : matrices.length+1=15 := rfl

theorem nonsingular : ∀ m ∈ matrices, m.Nonsingular := program.board.deck.nonsingular

/-- Fixed origin of the projective query. -/
def source := 2*frame.bias-1

/-- Input-dependent destination of the projective query. -/
def target (n : Nat) := 2*frame.pack (2^n-1) last goal-1

private theorem here : sizeOfData source=14*frame.bias := by
  have := frame.room
  unfold sizeOfData source; omega

private theorem there (n : Nat) :
    sizeOfData (target n)=14*frame.pack (2^n-1) last goal := by
  have := (frame.encode (2^n-1) last (le_refl goal)).size le_rfl
  unfold sizeOfData target; omega

theorem target_effective : Primrec target := by
  have power : Primrec₂ ((· ^ ·) : Nat → Nat → Nat) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have counter := Primrec.pred.comp (power.comp (Primrec.const 2) Primrec.id)
  have slot := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const frame.slots) counter)
    (Primrec.const last)
  have position := Primrec.nat_add.comp (Primrec.const frame.bias)
    (Primrec.nat_mul.comp (Primrec.const frame.width) slot)
  have normalized := Primrec.nat_sub.comp position (Primrec.const (ramp+goal))
  refine (Primrec.pred.comp (Primrec.nat_mul.comp (Primrec.const 2) normalized)).of_eq fun n => ?_
  simp only [target,Gauge.pack,Gauge.address,Gauge.level,Nat.pred_eq_sub_one,id_eq]

/-- Integral representative immediately before a command. -/
def line (r : Ribbon) (n : Nat) : IntVec2 :=
  ⟨digits Key.stop*r.den n+P^Key.stop.length*r.num 0 n n,r.den n⟩

theorem nonzero (r : Ribbon) (i : Nat) : (line r i).Nonzero :=
  .inr fun bad => r.unit i (show P ∣ r.den i by rw [show r.den i = 0 from bad]; exact dvd_zero _)

/-- The varying rank-one matrix. -/
def query (n : Nat) :=
  integerRankOneMatrix (line program.ribbon source) (line program.ribbon (target n))

theorem rank (n : Nat) : (query n).RankOne :=
  integerRankOneMatrix_rankOne (nonzero _ _) (nonzero _ _)

theorem effective : Primrec query := by
  let r := program.ribbon
  have power : Primrec₂ ((· ^ ·) : Nat → Nat → Nat) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have powerInt {f : Nat → Nat} (h : Primrec f) : Primrec (fun n => P^f n) := by
    simpa using intOfNat.comp (power.comp (Primrec.const codingPrime) h)
  have tape := powerInt (Primrec.nat_mul.comp (Primrec.const 7) (Primrec.succ.comp target_effective))
  have gap := powerInt (Primrec.nat_mul.comp (Primrec.const 7) target_effective)
  have delta := intAdd.comp (Primrec.const (1:Int)) (intNeg.comp tape)
  have den := intMul.comp (Primrec.const r.base) delta
  have num := intAdd.comp
    (intMul.comp (Primrec.const (r.word 0)) delta)
    (intNeg.comp (intMul.comp (intMul.comp (Primrec.const (ink*P^6)) gap) (Primrec.const r.base)))
  have top := intAdd.comp (intMul.comp (Primrec.const (digits Key.stop)) den)
    (intMul.comp (Primrec.const (P^Key.stop.length)) num)
  refine (rankOne_effective (line r source) top den).of_eq fun n => ?_
  simp only [query,line,Ribbon.num,Ribbon.den,
    sizeOfData,cellBase,← pow_mul,sub_eq_add_neg]
  rfl

theorem reachable (n : Nat) :
    ProjectivelyReachable (matrices.map IntMatrix2.cast) (program.ribbon.gate source)
      (program.ribbon.gate (target n)) ↔ SourceMachine.U2Halts n := by
  have start : frame.Code frame.bias 0 0 := by simp [Gauge.Code]
  have ok : program.legal (sizeOfData source) := by
    rw [here]
    exact ⟨frame.bias,rfl,0,0,.axis _,start.marks⟩
  refine (program.exact_run (m := target n) frame.closed ok).trans ?_
  rw [here,there,← concreteFixedProgram_reaches_input_iff_u2Halts]
  exact ⟨Gauge.decode,frame.compile_run⟩

/-- The same reduction works for the nonempty projective word problem. -/
theorem positive_reachable (n : Nat) :
    (∃ w, w ≠ [] ∧ WordOver (matrices.map IntMatrix2.cast) w ∧
      SameLine (Matrix2.apply (matrixWordProduct w) (line program.ribbon source).cast)
        (line program.ribbon (target n)).cast) ↔ SourceMachine.U2Halts n := by
  rw [← reachable]
  refine ⟨fun ⟨w,_,over,hit⟩ => ⟨w,over,hit⟩, ?_⟩
  rintro ⟨w,over,hit⟩
  refine ⟨w,?_,over,hit⟩
  rintro rfl
  rw [matrixWordProduct_nil, Matrix2.apply_identity] at hit
  have eq := program.ribbon.injective hit
  rw [here,there] at eq
  have start : frame.Code frame.bias 0 0 := by simp [Gauge.Code]
  have endAt := frame.encode (2^n-1) last (le_refl goal)
  rw [show frame.pack (2^n-1) last goal=frame.bias by omega] at endAt
  have bad := (start.unique endAt (by decide) le_rfl).2
  exact (by decide : 0≠ramp+goal) bad

theorem mortal_iff (n : Nat) : IntegerMortal (query n :: matrices) ↔ SourceMachine.U2Halts n :=
  (one_integer_rankOne_mortality_iff matrices _ _ nonsingular (nonzero _ _) (nonzero _ _)).trans
    (reachable n)

theorem planar_15 :
    ∃ fixed : List IntMatrix2, fixed.length+1=15 ∧ (∀ m ∈ fixed, m.Nonsingular) ∧
      ¬ ∃ accepts : IntMatrix2 → Prop, ComputablePred accepts ∧
        ∀ m, m.RankOne → (accepts m ↔ IntegerMortal (m::fixed)) :=
  ⟨matrices,count,nonsingular,exclude_decider effective rank mortal_iff⟩

end
end Planar.Street
