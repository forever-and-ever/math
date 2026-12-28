import Planar.Mesh

/-!
# Mortality of four planar integer matrices

There are three fixed nonsingular matrices. The image line of the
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

theorem count : matrices.length+1=4 := rfl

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
def origin : IntVec2 := Classical.choose frame.start_line

/-- The coordinate change for all targets is fixed. -/
def chart := Classical.choose frame.end_line

/-- Integral representative at the halt gate. -/
def goal (n : Nat) := frame.ends chart (frame.input n)

theorem origin_nonzero : origin.Nonzero := (Classical.choose_spec frame.start_line).1

theorem goal_nonzero (n : Nat) : (goal n).Nonzero :=
  (Classical.choose_spec frame.end_line (frame.input n)).1

theorem origin_line : SameLine origin.cast frame.source := (Classical.choose_spec frame.start_line).2

theorem end_at (n : Nat) : SameLine (goal n).cast (frame.destination (frame.input n)) :=
  (Classical.choose_spec frame.end_line (frame.input n)).2

/-- The varying rank-one matrix. -/
def query (n : Nat) := integerRankOneMatrix origin (goal n)

theorem rank (n : Nat) : (query n).RankOne :=
  integerRankOneMatrix_rankOne origin_nonzero (goal_nonzero n)

theorem effective : Primrec query := by
  have power : Primrec₂ ((· ^ ·) : Nat → Nat → Nat) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have length := Primrec.nat_add.comp target_effective (Primrec.const frame.shift)
  have time := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 41) length) (Primrec.const 504)
  have index := Primrec.pred.comp time
  have row (i j : Int) : Primrec (fun n => i*(frame.num^(frame.addr (frame.input n)-1):Nat)+
      j*(frame.den^(frame.addr (frame.input n)-1):Nat)) := by
    have a := intOfNat.comp (power.comp (Primrec.const frame.num) index)
    have b := intOfNat.comp (power.comp (Primrec.const frame.den) index)
    refine (intAdd.comp (intMul.comp (Primrec.const i) a)
      (intMul.comp (Primrec.const j) b)).of_eq fun n => ?_
    simp only [Scale.addr,Nat.pred_eq_sub_one]
    rfl
  exact rankOne_effective origin (row chart.a chart.b) (row chart.c chart.d)

theorem reachable (n : Nat) :
    ProjectivelyReachable (matrices.map IntMatrix2.cast) origin.cast (goal n).cast ↔
      SourceMachine.U2Halts n := by
  rw [← frame.simulate n]
  constructor
  · rintro ⟨w,ok,h⟩
    exact ⟨w,ok,((origin_line.symm.apply _).trans h).trans (end_at n)⟩
  · rintro ⟨w,ok,h⟩
    exact ⟨w,ok,((origin_line.apply _).trans h).trans (end_at n).symm⟩

/-- Every line that can reach any target lies in the closed unit interval. -/
theorem inverse_interval (n : Nat) {v : Vec2}
    (reach : ProjectivelyReachable (matrices.map IntMatrix2.cast) v (goal n).cast) :
    ∃ x : R, Inside x ∧ SameLine v (ray x) := by
  obtain ⟨w, ok, line⟩ := reach
  let z := frame.target (frame.input n)
  obtain ⟨_, x, hit, same⟩ := frame.motor.pullback (z := z) v
    ⟨w, ok, line.trans (end_at n)⟩
  exact ⟨x, ((frame.motor.reader z).safe hit).1, same⟩

/-- The empty product never passes the variable line test. -/
theorem initial_miss (n : Nat) : ¬ SameLine origin.cast (goal n).cast := by
  intro hit
  have same := origin_line.symm.trans (hit.trans (end_at n))
  unfold Scale.source Scale.destination Prism.Graph.point at same
  have raw := same_ray same
  unfold Lens.place at raw
  have eq := frame.engine.inject (mul_left_cancel₀ frame.engine.lens.scale_pos.ne' (add_left_cancel raw))
  exact Sum.inr_ne_inl eq.1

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
  exact initial_miss n (by simpa only [matrixWordProduct_nil, Matrix2.apply_identity] using hit)

theorem mortal_iff (n : Nat) : IntegerMortal (query n :: matrices) ↔ SourceMachine.U2Halts n :=
  (one_integer_rankOne_mortality_iff matrices _ _ nonsingular origin_nonzero (goal_nonzero n)).trans
    (reachable n)

theorem planar_4 :
    ∃ fixed : List IntMatrix2, fixed.length+1=4 ∧ (∀ m ∈ fixed, m.Nonsingular) ∧
      ¬ ∃ accepts : IntMatrix2 → Prop, ComputablePred accepts ∧
        ∀ m, m.RankOne → (accepts m ↔ IntegerMortal (m::fixed)) :=
  ⟨matrices,count,nonsingular,exclude_decider effective rank mortal_iff⟩

end
end Planar.Shuttle
