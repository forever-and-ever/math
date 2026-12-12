import MatrixMortality.EffectiveRational
import MatrixMortality.RationalDigitIsolation

/-! A rational radix evaluated on a primitive-recursive list of letters. -/

namespace MatrixMortality.RationalBlock

variable {α β : Type} [Primcodable α] [Primcodable β]

private def numer (p q : ℕ) (code : α → ℕ) (word : List α) : ℕ :=
  word.recOn 0 fun h t n => code h * q ^ (t.length + 1) + p * n

private theorem numer_primrec {p q : β → ℕ} {code : α → ℕ} {f : β → List α}
    (top : Primrec p) (bot : Primrec q) (d : Primrec code) (hf : Primrec f) :
    Primrec (fun x => numer (p x) (q x) code (f x)) := by
  have step : Primrec₂ fun (x : β) (t : α × List α × ℕ) =>
      code t.1 * q x ^ (t.2.1.length + 1) + p x * t.2.2 :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (d.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.nat_pow.comp (bot.comp Primrec.fst) (Primrec.succ.comp
        (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))))
      (Primrec.nat_mul.comp (top.comp Primrec.fst)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to₂
  exact Primrec.list_rec hf (Primrec.const 0) step

omit [Primcodable α] in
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

/-- Both the rational base and the entire finite digit list may vary. -/
theorem variableSpelling {p q : β → ℕ} {f : β → List ℕ}
    (top : Primrec p) (bot : Primrec q) (pos : ∀ x, 0<q x) (hf : Primrec f) :
    ∃ a : EffectiveFraction β, ∀ x, a.value x = value (p x / (q x : ℚ)) (f x) := by
  let n := EffectiveFraction.ofNatFunction _ (numer_primrec top bot Primrec.id hf)
  let d := EffectiveFraction.ofNatFunction _
    (Primrec.nat_pow.comp bot (Primrec.list_length.comp hf))
  refine ⟨n/d,fun x => ?_⟩
  have ne : (q x : ℚ)≠0 := by exact_mod_cast (pos x).ne'
  simp [n,d,numer_value _ _ id (pos x),ne]

variable [Finite α]

/-- A fixed base raised to the length of the selected word. -/
noncomputable def power (base : ℕ) (f : List α → List α) (hf : Primrec f) :
    EffectiveFraction (List α) :=
  EffectiveFraction.ofNatFunction (fun body => base ^ (f body).length)
  (Primrec.nat_pow.comp (Primrec.const base) (Primrec.list_length.comp hf))

/-- Evaluate any fixed letter code at a fixed rational radix. -/
noncomputable def spelling (p q : ℕ) (code : α → ℕ) (f : List α → List α)
    (hf : Primrec f) : EffectiveFraction (List α) :=
  EffectiveFraction.ofNatFunction (fun body => numer p q code (f body))
    (numer_primrec (Primrec.const _) (Primrec.const _) (Primrec.dom_finite code) hf) / power q f hf

theorem spelling_value (p q : ℕ) (code : α → ℕ) (f : List α → List α)
    (hf : Primrec f) (body : List α) (pos : 0 < q) :
    (spelling p q code f hf).value body = value (p / (q : ℚ)) ((f body).map code) := by
  have ne : (q : ℚ) ≠ 0 := by exact_mod_cast pos.ne'
  simp [spelling, power, numer_value p q code pos, ne]

end MatrixMortality.RationalBlock
