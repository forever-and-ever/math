import MatrixMortality.NearyEncoding

/-!
# The shifted tag tape

Moving the final b of each production across its right boundary leaves no
unresolved terminal symbol. Only the head of each consumed block is tested.
-/

namespace MatrixMortality.RationalBlock

/-- The conjugated production transfers the common final b to the front. -/
def output (body : List TagLetter) (h : TagLetter) : List TagLetter :=
  .b :: nearyBody body h

private theorem shift (body : List TagLetter) (heads : List TagLetter) :
    heads.flatMap (output body) ++ [.b] = .b :: heads.flatMap (tagOutput body) := by
  induction heads with
  | nil => rfl
  | cons h t ih => simp [output, tagOutput, List.append_assoc, ih]

/-- A source certificate checks only the width, total tape and each block's head. -/
def Match (width : ℕ) (initial body : List TagLetter) : Prop :=
  ∃ history : List (Stroke TagLetter width),
    consumed history = initial ++ (history.map Stroke.head).flatMap (output body)

theorem match_iff_halts (β : ℕ) (body : List TagLetter) (large : 2 < β)
    (divides : β - 1 ∣ body.length) :
    Match β (body.drop (β - 1)) body ↔
      TagHaltsFrom β (tagOutput body) (body.drop (β - 1) ++ [.b]) := by
  let initial := body.drop (β - 1)
  have shifted (h : List (Stroke TagLetter β)) :
      (initial ++ (h.map Stroke.head).flatMap (output body)) ++ [.b] =
        (initial ++ [.b]) ++ produced (tagOutput body) h := by
    rw [List.append_assoc, shift]
    simp [List.flatMap_map, produced, List.append_assoc]
  constructor
  · rintro ⟨h, heq⟩
    exact tagHaltsFrom_of_history _ h _ [.b] (by simp; omega)
      ((congrArg (· ++ [.b]) heq).trans (shifted h))
  · intro halts
    obtain ⟨h, heq⟩ := terminal_history_of_tagHaltsFrom
      (tagOutput body) (NearyInvariant β) [.b] (initial ++ [.b])
      (nearyInvariant_step β body (by omega) divides)
      (nearyInvariant_short_eq_b β large)
      (nearyInitial_invariant β body divides) halts
    exact ⟨h, List.append_cancel_right (heq.trans (shifted h).symm)⟩

/-- Partition any finite tape into full strokes and one strictly shorter remainder. -/
theorem partition (b : ℕ) (tape : List TagLetter) :
    ∃ (h : List (Stroke TagLetter (b + 1))) (tail : List TagLetter),
      tape = consumed h ++ tail ∧ tail.length ≤ b := by
  by_cases short : tape.length ≤ b
  · exact ⟨[], tape, rfl, short⟩
  · match tape with
    | [] => simp at short
    | a :: rest =>
      have enough : b ≤ rest.length := by simp at short; omega
      obtain ⟨hs, tail, eqn, small⟩ := partition b (rest.drop b)
      let stroke : Stroke TagLetter (b + 1) :=
        ⟨a, rest.take b, by simp [List.length_take, Nat.min_eq_left enough]⟩
      exact ⟨stroke :: hs, tail, by
        simp only [consumed_cons, List.append_assoc, ← eqn, stroke, Stroke.letters]
        simp, small⟩
termination_by tape.length

end MatrixMortality.RationalBlock
