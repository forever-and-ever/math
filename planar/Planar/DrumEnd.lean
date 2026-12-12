import Planar.EncodeDrum

/-!
# Mortality of fourteen planar integer matrices

There are thirteen fixed nonsingular matrices. The image line of the
extra rank-one matrix is fixed too; only its kernel encodes the input.
-/

namespace Planar.Drum
open Mortality OneCounter Compiler Sieve Tape
open LeanWang.Kari.SignedPrimrec
noncomputable section

/-- Fix the same solutions of the finite congruences for all queries. -/
def frame := Classical.choice scale_exists

/-- The fixed address table. -/
abbrev table := frame.stencil

/-- The full fixed part of the instance. -/
def matrices := table.board.deck.matrices

theorem count : matrices.length+1=14 := rfl

theorem nonsingular : ∀ m ∈ matrices, m.Nonsingular := table.board.deck.nonsingular

/-- Fixed origin of the projective query. -/
def source := 2*period-1

/-- Input-dependent destination of the projective query. -/
def target (n : Nat) := 2*frame.input n-1

private theorem here : sizeOfData source=14*period := by
  decide

private theorem there (n : Nat) :
    sizeOfData (target n)=14*frame.input n := by
  have := (frame.opened n).1
  unfold sizeOfData target; omega

theorem target_effective : Primrec target := by
  have power : Primrec₂ ((· ^ ·) : Nat → Nat → Nat) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have high := Primrec.nat_mul.comp (Primrec.const frame.stride)
    (power.comp (Primrec.const 2) Primrec.id)
  have position := Primrec.nat_add.comp high (Primrec.const Scale.startSlot)
  have normalized := Primrec.nat_sub.comp position (Primrec.const frame.bias)
  refine (Primrec.pred.comp (Primrec.nat_mul.comp (Primrec.const 2) normalized)).of_eq fun n => ?_
  simp only [target,Scale.input,Scale.pack,Nat.pred_eq_sub_one,id_eq]

/-- Integral representative immediately before a command. -/
def line (r : Ribbon) (n : Nat) : IntVec2 :=
  ⟨digits Key.stop*r.den n+P^Key.stop.length*r.num 0 n n,r.den n⟩

theorem nonzero (r : Ribbon) (i : Nat) : (line r i).Nonzero :=
  .inr fun bad => r.unit i (show P ∣ r.den i by rw [show r.den i = 0 from bad]; exact dvd_zero _)

/-- The varying rank-one matrix. -/
def query (n : Nat) :=
  integerRankOneMatrix (line table.ribbon source) (line table.ribbon (target n))

theorem rank (n : Nat) : (query n).RankOne :=
  integerRankOneMatrix_rankOne (nonzero _ _) (nonzero _ _)

theorem effective : Primrec query := by
  let r := table.ribbon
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
    ProjectivelyReachable (matrices.map IntMatrix2.cast) (table.ribbon.gate source)
      (table.ribbon.gate (target n)) ↔ SourceMachine.U2Halts n := by
  have ok : table.legal (sizeOfData source) := by
    rw [here]
    exact ⟨period,rfl,.inl (dvd_refl _)⟩
  refine (table.exact_run (m := target n) frame.closed ok).trans ?_
  rw [here,there]
  exact frame.exact_input n

/-- The same reduction works for the nonempty projective word problem. -/
theorem positive_reachable (n : Nat) :
    (∃ w, w ≠ [] ∧ WordOver (matrices.map IntMatrix2.cast) w ∧
      SameLine (Matrix2.apply (matrixWordProduct w) (line table.ribbon source).cast)
        (line table.ribbon (target n)).cast) ↔ SourceMachine.U2Halts n := by
  rw [← reachable]
  refine ⟨fun ⟨w,_,over,hit⟩ => ⟨w,over,hit⟩, ?_⟩
  rintro ⟨w,over,hit⟩
  refine ⟨w,?_,over,hit⟩
  rintro rfl
  rw [matrixWordProduct_nil, Matrix2.apply_identity] at hit
  have eq := table.ribbon.injective hit
  rw [here,there] at eq
  exact (Nat.ne_of_lt (frame.opened n).1) (Nat.eq_of_mul_eq_mul_left (by decide : 0<14) eq)

theorem mortal_iff (n : Nat) : IntegerMortal (query n :: matrices) ↔ SourceMachine.U2Halts n :=
  (one_integer_rankOne_mortality_iff matrices _ _ nonsingular (nonzero _ _) (nonzero _ _)).trans
    (reachable n)

theorem planar_14 :
    ∃ fixed : List IntMatrix2, fixed.length+1=14 ∧ (∀ m ∈ fixed, m.Nonsingular) ∧
      ¬ ∃ accepts : IntMatrix2 → Prop, ComputablePred accepts ∧
        ∀ m, m.RankOne → (accepts m ↔ IntegerMortal (m::fixed)) :=
  ⟨matrices,count,nonsingular,exclude_decider effective rank mortal_iff⟩

end
end Planar.Drum
