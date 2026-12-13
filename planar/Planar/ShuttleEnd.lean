import Planar.Lift

/-!
# Mortality of five planar integer matrices

There are four fixed nonsingular matrices. The image line of the
extra rank-one matrix is fixed too; only its kernel encodes the input.
-/

namespace Planar.Shuttle
open Mortality OneCounter Compiler Sieve Tape
open LeanWang.Kari.SignedPrimrec
noncomputable section

/-- Fix the same solutions of the finite congruences for all queries. -/
def frame := Classical.choice scale_exists

/-- The full fixed part of the instance. -/
def matrices := frame.motor.matrices

theorem count : matrices.length+1=5 := rfl

theorem nonsingular : ∀ m ∈ matrices, m.Nonsingular := frame.motor.nonsingular

theorem target_effective : Primrec frame.input := by
  have power : Primrec₂ ((· ^ ·) : Nat → Nat → Nat) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have p : Primrec initialPower := Primrec.nat_mul.comp (Primrec.const unit)
    (Primrec.nat_mul.comp (Primrec.const period)
      (Primrec.nat_mul.comp (Primrec.const 14) (power.comp (Primrec.const 2) Primrec.id)))
  have high := Primrec.nat_mul.comp (Primrec.const frame.stride) (power.comp (Primrec.const 2) p)
  have position := Primrec.nat_add.comp high (Primrec.const Scale.startSlot)
  have normalized := Primrec.nat_sub.comp position (Primrec.const frame.bias)
  refine normalized.of_eq fun n => ?_
  simp only [Scale.input,Scale.pack,data,pow_zero,mul_one]

/-- Integral representative of the projective origin. -/
def origin : IntVec2 :=
  ⟨frame.engine.num (frame.engine.mark (frame.engine.u.loc frame.startAt))
    (frame.radix^(frame.addr stepSize-1)*(-1)) (frame.echo (frame.addr stepSize)),
    frame.engine.D*frame.echo (frame.addr stepSize)⟩

/-- Integral representative at the halt gate. -/
def goal (n : Nat) : IntVec2 :=
  ⟨frame.engine.num (frame.engine.mark (frame.engine.u.loc (.inl .stop)))
    (frame.radix^(frame.addr (frame.input n)-1)) (frame.echo (frame.addr (frame.input n))),
    frame.engine.D*frame.echo (frame.addr (frame.input n))⟩

theorem origin_nonzero : origin.Nonzero :=
  .inr (unit_ne (mul_unit frame.engine.clear (Scale.echo_low (g := frame) (frame.addr_pos _)).one))

theorem goal_nonzero (n : Nat) : (goal n).Nonzero :=
  .inr (unit_ne (mul_unit frame.engine.clear (Scale.echo_low (g := frame) (frame.addr_pos _)).one))

/-- The varying rank-one matrix. -/
def query (n : Nat) := integerRankOneMatrix origin (goal n)

theorem rank (n : Nat) : (query n).RankOne :=
  integerRankOneMatrix_rankOne origin_nonzero (goal_nonzero n)

theorem effective : Primrec query := by
  have power : Primrec₂ ((· ^ ·) : Nat → Nat → Nat) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have powerInt {f : Nat → Nat} (h : Primrec f) : Primrec (fun n => frame.radix^f n) := by
    have p := intOfNat.comp (power.comp (Primrec.const frame.radix.toNat) h)
    have nonneg : 0≤frame.radix := le_trans (by decide : (0:Int)≤1) frame.radix_big.le
    refine p.of_eq fun n => ?_
    change ((frame.radix.toNat^f n : Nat):Int)=_
    rw [Int.natCast_pow,Int.toNat_of_nonneg nonneg]
  have length := Primrec.nat_add.comp target_effective (Primrec.const frame.shift)
  have time := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 41) length) (Primrec.const 504)
  have b := intAdd.comp (Primrec.const (1:Int)) (powerInt time)
  have a := powerInt (Primrec.pred.comp time)
  have den := intMul.comp (Primrec.const frame.engine.D) b
  have num := intAdd.comp
    (intMul.comp (Primrec.const (frame.engine.anchor (.inl .stop))) b)
    (intMul.comp (Primrec.const (frame.engine.D*frame.engine.gain)) a)
  refine (rankOne_effective origin num den).of_eq fun n => ?_
  simp only [query,goal,Scale.echo,Scale.addr,Prism.Graph.num,Prism.Graph.anchor,Nat.pred_eq_sub_one]

theorem reachable (n : Nat) :
    ProjectivelyReachable (matrices.map IntMatrix2.cast) origin.cast (goal n).cast ↔
      SourceMachine.U2Halts n := frame.simulate n

/-- The same reduction works for the nonempty projective word problem. -/
theorem positive_reachable (n : Nat) :
    (∃ w, w ≠ [] ∧ WordOver (matrices.map IntMatrix2.cast) w ∧
      SameLine (Matrix2.apply (matrixWordProduct w) origin.cast)
        (goal n).cast) ↔ SourceMachine.U2Halts n := by
  rw [← reachable]
  refine ⟨fun ⟨w,_,over,hit⟩ => ⟨w,over,hit⟩, ?_⟩
  rintro ⟨w,over,hit⟩
  refine ⟨w,?_,over,hit⟩
  rintro rfl
  rw [matrixWordProduct_nil, Matrix2.apply_identity] at hit
  have eq := frame.engine.inject (Scale.echo_low (g := frame) (frame.addr_pos stepSize)).one
    (Scale.echo_low (g := frame) (frame.addr_pos (frame.input n))).one
    (i := frame.startAt) (j := .inl .stop) (a := frame.radix^(frame.addr stepSize-1)*(-1))
    (c := frame.radix^(frame.addr (frame.input n)-1)) hit
  exact Sum.inr_ne_inl eq.1

theorem mortal_iff (n : Nat) : IntegerMortal (query n :: matrices) ↔ SourceMachine.U2Halts n :=
  (one_integer_rankOne_mortality_iff matrices _ _ nonsingular origin_nonzero (goal_nonzero n)).trans
    (reachable n)

theorem planar_5 :
    ∃ fixed : List IntMatrix2, fixed.length+1=5 ∧ (∀ m ∈ fixed, m.Nonsingular) ∧
      ¬ ∃ accepts : IntMatrix2 → Prop, ComputablePred accepts ∧
        ∀ m, m.RankOne → (accepts m ↔ IntegerMortal (m::fixed)) :=
  ⟨matrices,count,nonsingular,exclude_decider effective rank mortal_iff⟩

end
end Planar.Shuttle
