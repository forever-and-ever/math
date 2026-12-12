import Planar.Compile
import Planar.DecodeStreet

/-!
# Mortality of nineteen planar integer matrices

There are eighteen fixed nonsingular matrices. The image line of the
extra rank-one matrix is fixed too; only its kernel encodes the input.
-/

namespace Planar.Street
open Mortality OneCounter Compiler Sieve Tape
open LeanWang.Kari.SignedPrimrec

/-- The full fixed part of the instance. -/
noncomputable def matrices := program.board.deck.matrices

theorem count : matrices.length+1=19 := rfl

theorem nonsingular : ∀ m ∈ matrices, m.Nonsingular := program.board.deck.nonsingular

/-- Number of cells before the marker of an address. -/
def index (x l c : Nat) := 30*(stride*x+width*l+width/2)-(30*c+1)

private theorem exponent {x l c : Nat} (p : Site x l c) :
    sizeOfData (index x l c)=pack x l c := by
  have := p.bound
  norm_num [sizeOfData,index,pack,scale,stride,slots,width]
  omega

/-- Fixed source of the projective query. -/
def source := index 0 0 (input 278)

/-- Input-dependent destination of the projective query. -/
def target (n : Nat) := index (2^n-1) last goal

theorem target_effective : Primrec target := by
  have power : Primrec₂ ((· ^ ·) : Nat → Nat → Nat) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have counter := Primrec.pred.comp (power.comp (Primrec.const 2) Primrec.id)
  have position := Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const stride) counter)
      (Primrec.const (width*last))) (Primrec.const (width/2))
  exact Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 30) position)
    (Primrec.const (30*goal+1))

/-- The integral representative immediately before the 120 command code. -/
def column (r : Ribbon) (n : Nat) : IntVec2 :=
  ⟨digits Key.stop*r.den n+P^Key.stop.length*r.num true 0 n n,r.den n⟩

theorem nonzero (r : Ribbon) (i : Nat) : (column r i).Nonzero :=
  .inr fun bad => r.unit i (show P ∣ r.den i by rw [show r.den i = 0 from bad]; exact dvd_zero _)

/-- The varying rank-one matrix. -/
noncomputable def query (n : Nat) :=
  integerRankOneMatrix (column program.ribbon source) (column program.ribbon (target n))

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
    (intAdd.comp (intMul.comp (Primrec.const Q) den) (intMul.comp (Primrec.const (r.word 0)) delta))
    (intNeg.comp (intMul.comp (intMul.comp (Primrec.const (ink*P^6)) gap) (Primrec.const r.base)))
  have top := intAdd.comp (intMul.comp (Primrec.const (digits Key.stop)) den)
    (intMul.comp (Primrec.const (P^Key.stop.length)) num)
  refine (rankOne_effective (column r source) top den).of_eq fun n => ?_
  simp only [query,column,Ribbon.num,Ribbon.den,Ribbon.bias,↓reduceIte,
    sizeOfData,cellBase,← pow_mul,sub_eq_add_neg]
  rfl

theorem reachable (n : Nat) :
    ProjectivelyReachable (matrices.map IntMatrix2.cast) (program.ribbon.gate source)
      (program.ribbon.gate (target n)) ↔ SourceMachine.U2Halts n := by
  have first := high (l := 0) 0 (by decide) rfl (c := input 278) (.inl ⟨278,le_rfl,rfl⟩)
  have lastSite := high (l := last) (2^n-1) le_rfl rfl (c := goal) (.inr (.inr rfl))
  have here : sizeOfData source=start := exponent first
  have there : sizeOfData (target n)=finish (2^n-1) := exponent lastSite
  have ok : program.legal (sizeOfData source) := by
    rw [here]
    exact ⟨_,_,_,encode first,first⟩
  refine (program.exact_run (m := target n) closed ok).trans ?_
  rw [here,there,← concreteFixedProgram_reaches_input_iff_u2Halts]
  exact ⟨fun run => decode run (encode first) first (encode lastSite) lastSite,compile_run⟩

/-- The same reduction works for the nonempty projective word problem. -/
theorem positive_reachable (n : Nat) :
    (∃ w, w ≠ [] ∧ WordOver (matrices.map IntMatrix2.cast) w ∧
      SameLine (Matrix2.apply (matrixWordProduct w) (column program.ribbon source).cast)
        (column program.ribbon (target n)).cast) ↔ SourceMachine.U2Halts n := by
  rw [← reachable]
  refine ⟨fun ⟨w,_,over,hit⟩ => ⟨w,over,hit⟩, ?_⟩
  rintro ⟨w,over,hit⟩
  refine ⟨w,?_,over,hit⟩
  rintro rfl
  rw [matrixWordProduct_nil, Matrix2.apply_identity] at hit
  have eq := program.ribbon.injective hit
  norm_num [sizeOfData,source,target,index,stride,width,slots,last,input,goal] at eq
  omega

theorem mortal_iff (n : Nat) : IntegerMortal (query n :: matrices) ↔ SourceMachine.U2Halts n :=
  (one_integer_rankOne_mortality_iff matrices _ _ nonsingular (nonzero _ _) (nonzero _ _)).trans
    (reachable n)

theorem planar_19 :
    ∃ fixed : List IntMatrix2, fixed.length+1=19 ∧ (∀ m ∈ fixed, m.Nonsingular) ∧
      ¬ ∃ accepts : IntMatrix2 → Prop, ComputablePred accepts ∧
        ∀ m, m.RankOne → (accepts m ↔ IntegerMortal (m::fixed)) :=
  ⟨matrices,count,nonsingular,exclude_decider effective rank mortal_iff⟩

end Planar.Street
