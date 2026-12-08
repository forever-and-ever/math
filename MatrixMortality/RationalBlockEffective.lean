import MatrixMortality.EffectiveMatrix
import MatrixMortality.RationalBlockMatrices

/-!
# Effective rational block weights

Only the produced-word value and its place depend on the source input.
Their common denominator is an explicit power; no real-number or oracle
operation occurs in any matrix constructor.
-/

namespace MatrixMortality.RationalBlock

/-- An unreduced effective rational function of the source body. -/
abbrev Fraction := EffectiveFraction (List TagLetter)

private def numer (b : ℕ) (word : List TagLetter) : ℕ :=
  word.recOn 0 fun h t n => digit h * den b ^ (t.length + 1) + num b * n

private theorem numer_primrec (b : ℕ) : Primrec (numer b) := by
  have d : Primrec digit := Primrec.dom_finite _
  have step : Primrec fun (t : TagLetter × List TagLetter × ℕ) =>
      digit t.1 * den b ^ (t.2.1.length + 1) + num b * t.2.2 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (d.comp Primrec.fst)
      (Primrec.nat_pow.comp (Primrec.const _) (Primrec.succ.comp
        (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)))))
      (Primrec.nat_mul.comp (Primrec.const _) (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_rec Primrec.id (Primrec.const 0) (step.comp₂ Primrec₂.right)

private theorem numer_value (b : ℕ) (t : List TagLetter) :
    (numer b t : ℚ) = den b ^ t.length * letterValue b t := by
  induction t with
  | nil => simp [numer, letterValue, value]
  | cons a t ih =>
    change ((digit a * den b ^ (t.length+1) + num b * numer b t : ℕ) : ℚ) =
      den b ^ (t.length+1) * (digit a + radix b * letterValue b t)
    push_cast
    rw [ih, pow_succ, radix]
    have positive : (0 : ℚ) < den b := by exact_mod_cast den_pos b
    field_simp

private noncomputable def power (base : ℕ) (f : List TagLetter → List TagLetter) (hf : Primrec f) :
    Fraction := EffectiveFraction.ofNatFunction (fun body => base ^ (f body).length)
  (Primrec.nat_pow.comp (Primrec.const base) (Primrec.list_length.comp hf))

private noncomputable def place (b : ℕ) (f : List TagLetter → List TagLetter) (hf : Primrec f) :
    Fraction :=
  power (num b) f hf / power (den b) f hf

private noncomputable def cost (b : ℕ) (f : List TagLetter → List TagLetter) (hf : Primrec f) :
    Fraction :=
  -(EffectiveFraction.ofNat (scale b) *
    (EffectiveFraction.ofNatFunction (fun body => numer b (f body)) ((numer_primrec b).comp hf) /
      power (den b) f hf))

private theorem output_primrec (h : TagLetter) : Primrec (fun body => output body h) := by
  cases h with
  | b => exact Primrec.const (α := List TagLetter) [TagLetter.b]
  | c => exact Primrec.list_cons.comp (Primrec.const _) Primrec.id

/-- Primitive-recursive weights of the shifted source tape. -/
noncomputable def effective (b : ℕ) : Weights Fraction where
  stride := (EffectiveFraction.ofNat (num b) / EffectiveFraction.ofNat (den b)) ^ (b+1)
  stop := EffectiveFraction.ofNat (marker b)
  initialDebt := cost b (List.drop b) (Primrec.list_drop.comp (Primrec.const _) Primrec.id)
  initialPlace := place b (List.drop b) (Primrec.list_drop.comp (Primrec.const _) Primrec.id)
  debt h := cost b (fun body => output body h) (output_primrec h)
  place h := place b (fun body => output body h) (output_primrec h)

/-- Specialize the six chart weights at a single source body. -/
noncomputable def evaluate (w : Weights Fraction) (body : List TagLetter) : Weights ℚ where
  stride := w.stride.value body
  stop := w.stop.value body
  initialDebt := w.initialDebt.value body
  initialPlace := w.initialPlace.value body
  debt h := (w.debt h).value body
  place h := (w.place h).value body

theorem evaluate_effective (b : ℕ) (body : List TagLetter) :
    evaluate (effective b) body = weights b (body.drop b) body := by
  have nonzero : (den b : ℚ) ≠ 0 := by exact_mod_cast (den_pos b).ne'
  simp [evaluate, effective, weights, base, radix, cost, place, power, numer_value,
    div_pow, nonzero]

/-- Adjoin the terminal separator to the three block controls. -/
def family₃ {R : Type*} [FractionArithmetic R] (w : Weights R) :=
  separatedGenerator (Matrix.vecMulVec w.start₃ w.read₃) w.ternary

/-- Adjoin the terminal separator to the two parity controls. -/
def family₄ {R : Type*} [FractionArithmetic R] (w : Weights R) :=
  separatedGenerator (Matrix.vecMulVec w.start₄ w.read₄) w.binary

theorem evaluate_family₃ (w : Weights Fraction) (body : List TagLetter) :
    EffectiveMatrix.value (family₃ w) body = family₃ (evaluate w body) := by
  funext l i j
  rcases l with _ | (_ | h) <;> fin_cases i <;> fin_cases j <;>
    simp [EffectiveMatrix.value, family₃, separatedGenerator, Weights.ternary, Weights.pulse,
      Weights.commit, Matrix.vecMulVec, Weights.start₃, Weights.read₃, evaluate]

theorem evaluate_family₄ (w : Weights Fraction) (body : List TagLetter) :
    EffectiveMatrix.value (family₄ w) body = family₄ (evaluate w body) := by
  funext l i j
  rcases l with _ | (_ | _) <;> fin_cases i <;> fin_cases j <;>
    simp [EffectiveMatrix.value, family₄, separatedGenerator, Weights.binary, Weights.tick,
      Weights.latch, Matrix.vecMulVec, Weights.start₄, Weights.read₄, evaluate]

end MatrixMortality.RationalBlock
