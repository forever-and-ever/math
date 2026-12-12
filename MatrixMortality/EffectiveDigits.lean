import MatrixMortality.EffectiveRational
import MatrixMortality.RationalDigitIsolation

/-! A fixed rational radix evaluated on a primitive-recursive list of letters. -/

namespace MatrixMortality.RationalBlock

variable {α : Type} [Primcodable α] [Finite α]

private def numer (p q : ℕ) (code : α → ℕ) (word : List α) : ℕ :=
  word.recOn 0 fun h t n => code h * q ^ (t.length + 1) + p * n

private theorem numer_primrec (p q : ℕ) (code : α → ℕ) : Primrec (numer p q code) := by
  have d : Primrec code := Primrec.dom_finite _
  have step : Primrec fun (t : α × List α × ℕ) =>
      code t.1 * q ^ (t.2.1.length + 1) + p * t.2.2 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (d.comp Primrec.fst)
        (Primrec.nat_pow.comp (Primrec.const _) (Primrec.succ.comp
        (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)))))
      (Primrec.nat_mul.comp (Primrec.const _) (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_rec Primrec.id (Primrec.const 0) (step.comp₂ Primrec₂.right)

omit [Primcodable α] [Finite α] in
private theorem numer_value (p q : ℕ) (code : α → ℕ) (pos : 0 < q)
    (t : List α) :
    (numer p q code t : ℚ) = q ^ t.length * value (p / (q : ℚ)) (t.map code) := by
  induction t with
  | nil => simp [numer, value]
  | cons a t ih =>
    change ((code a * q ^ (t.length+1) + p * numer p q code t : ℕ) : ℚ) =
      q ^ (t.length+1) * (code a + p / (q : ℚ) * value (p / (q : ℚ)) (t.map code))
    push_cast
    rw [ih, pow_succ]
    field_simp

/-- A fixed base raised to the length of the selected word. -/
noncomputable def power (base : ℕ) (f : List α → List α) (hf : Primrec f) :
    EffectiveFraction (List α) :=
  EffectiveFraction.ofNatFunction (fun body => base ^ (f body).length)
  (Primrec.nat_pow.comp (Primrec.const base) (Primrec.list_length.comp hf))

/-- Evaluate any fixed letter code at a fixed rational radix. -/
noncomputable def spelling (p q : ℕ) (code : α → ℕ) (f : List α → List α)
    (hf : Primrec f) : EffectiveFraction (List α) :=
  EffectiveFraction.ofNatFunction (fun body => numer p q code (f body))
    ((numer_primrec p q code).comp hf) / power q f hf

theorem spelling_value (p q : ℕ) (code : α → ℕ) (f : List α → List α)
    (hf : Primrec f) (body : List α) (pos : 0 < q) :
    (spelling p q code f hf).value body = value (p / (q : ℚ)) ((f body).map code) := by
  have ne : (q : ℚ) ≠ 0 := by exact_mod_cast pos.ne'
  simp [spelling, power, numer_value p q code pos, ne]

end MatrixMortality.RationalBlock
