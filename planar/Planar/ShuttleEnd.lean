import Planar.Tariff

/-!
# Mortality of ten planar integer matrices

There are nine fixed nonsingular matrices. The image line of the
extra rank-one matrix is fixed too; only its kernel encodes the input.
-/

namespace Planar.Shuttle
open Mortality OneCounter Compiler Sieve Tape
open LeanWang.Kari.SignedPrimrec
noncomputable section

/-- Fix the same solutions of the finite congruences for all queries. -/
def frame := Classical.choice scale_exists

/-- The fixed address table. -/
abbrev table := frame.stencil

/-- The full fixed part of the instance. -/
def matrices := table.board.matrices

theorem count : matrices.length+1=10 := rfl

theorem nonsingular : ∀ m ∈ matrices, m.Nonsingular := table.board.nonsingular

/-- Fixed origin of the projective query. -/
def source := 7*stepSize-1

/-- Input-dependent destination of the projective query. -/
def target (n : Nat) := 7*frame.input n-1

private theorem here : source+1=7*stepSize := by
  decide

private theorem there (n : Nat) :
    target n+1=7*frame.input n := by
  have := (frame.opened n).1
  unfold target; omega

theorem target_effective : Primrec target := by
  have power : Primrec₂ ((· ^ ·) : Nat → Nat → Nat) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have p : Primrec initialPower := Primrec.nat_mul.comp (Primrec.const unit)
    (Primrec.nat_mul.comp (Primrec.const period)
      (Primrec.nat_mul.comp (Primrec.const 14) (power.comp (Primrec.const 2) Primrec.id)))
  have high := Primrec.nat_mul.comp (Primrec.const frame.stride) (power.comp (Primrec.const 2) p)
  have position := Primrec.nat_add.comp high (Primrec.const Scale.startSlot)
  have normalized := Primrec.nat_sub.comp position (Primrec.const frame.bias)
  refine (Primrec.pred.comp (Primrec.nat_mul.comp (Primrec.const 7) normalized)).of_eq fun n => ?_
  simp only [target,Scale.input,Scale.pack,Nat.pred_eq_sub_one,data,pow_zero,mul_one]

/-- Integral representative immediately before a command. -/
def carrier (r : Ribbon) (n : Nat) : IntVec2 :=
  ⟨digits Ribbon.signature*r.den n+P^Ribbon.signature.length*r.tail n,r.den n⟩

theorem nonzero (r : Ribbon) (i : Nat) : (carrier r i).Nonzero :=
  .inr fun bad => r.unit (unit_period i) (show P ∣ r.den i by rw [show r.den i = 0 from bad]; exact dvd_zero _)

/-- The varying rank-one matrix. -/
def query (n : Nat) :=
  integerRankOneMatrix (carrier table.ribbon source) (carrier table.ribbon (target n))

theorem rank (n : Nat) : (query n).RankOne :=
  integerRankOneMatrix_rankOne (nonzero _ _) (nonzero _ _)

theorem effective : Primrec query := by
  let r := table.ribbon
  have power : Primrec₂ ((· ^ ·) : Nat → Nat → Nat) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have powerInt {f : Nat → Nat} (h : Primrec f) : Primrec (fun n => P^f n) := by
    simpa using intOfNat.comp (power.comp (Primrec.const codingPrime) h)
  have tape := powerInt (Primrec.nat_mul.comp (Primrec.const 11) (Primrec.succ.comp target_effective))
  have gap := powerInt (Primrec.nat_mul.comp (Primrec.const 11) target_effective)
  have delta := intAdd.comp (Primrec.const (1:Int)) (intNeg.comp tape)
  have den := intMul.comp (Primrec.const r.base) delta
  have num := intAdd.comp
    (intMul.comp (Primrec.const (r.word 0+dye true*r.base)) delta)
    (intMul.comp (intMul.comp (Primrec.const (P^10)) (intMul.comp (Primrec.const Ribbon.tilt) gap))
      (Primrec.const r.base))
  have top := intAdd.comp (intMul.comp (Primrec.const (digits Ribbon.signature)) den)
    (intMul.comp (Primrec.const (P^Ribbon.signature.length)) num)
  refine (rankOne_effective (carrier r source) top den).of_eq fun n => ?_
  simp only [query,carrier,Ribbon.tail,Ribbon.num,Ribbon.den,Z,← pow_mul,sub_eq_add_neg]
  rfl

theorem reachable (n : Nat) :
    ProjectivelyReachable (matrices.map IntMatrix2.cast) (table.ribbon.gate source)
      (table.ribbon.gate (target n)) ↔ SourceMachine.U2Halts n := by
  have ok : table.legal (source+1) := by
    rw [here]
    exact ⟨stepSize,rfl,.inl (dvd_refl _)⟩
  refine (table.exact_run (m := target n) ok).trans ?_
  rw [here,there]
  exact frame.simulate n

/-- The same reduction works for the nonempty projective word problem. -/
theorem positive_reachable (n : Nat) :
    (∃ w, w ≠ [] ∧ WordOver (matrices.map IntMatrix2.cast) w ∧
      SameLine (Matrix2.apply (matrixWordProduct w) (carrier table.ribbon source).cast)
        (carrier table.ribbon (target n)).cast) ↔ SourceMachine.U2Halts n := by
  rw [← reachable]
  refine ⟨fun ⟨w,_,over,hit⟩ => ⟨w,over,hit⟩, ?_⟩
  rintro ⟨w,over,hit⟩
  refine ⟨w,?_,over,hit⟩
  rintro rfl
  rw [matrixWordProduct_nil, Matrix2.apply_identity] at hit
  have eq := table.ribbon.injective hit
  have := here
  have := there n
  have := (frame.opened n).1
  omega

theorem mortal_iff (n : Nat) : IntegerMortal (query n :: matrices) ↔ SourceMachine.U2Halts n :=
  (one_integer_rankOne_mortality_iff matrices _ _ nonsingular (nonzero _ _) (nonzero _ _)).trans
    (reachable n)

theorem planar_10 :
    ∃ fixed : List IntMatrix2, fixed.length+1=10 ∧ (∀ m ∈ fixed, m.Nonsingular) ∧
      ¬ ∃ accepts : IntMatrix2 → Prop, ComputablePred accepts ∧
        ∀ m, m.RankOne → (accepts m ↔ IntegerMortal (m::fixed)) :=
  ⟨matrices,count,nonsingular,exclude_decider effective rank mortal_iff⟩

end
end Planar.Shuttle
