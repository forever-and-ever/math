import MatrixMortality.RationalBlockMatrices
import MatrixMortality.RationalMatrixClearing
import MatrixMortality.Undecidability.Problems

/-!
# A unary power-word source for three 3 × 3 mortality matrices

One pulse both guesses part of a digit and appends a fixed word. A commit
finishes the digit and appends a second fixed word. The resulting problem
is a word equation with an arithmetic constraint on each deleted block;
universality of that discrete source is not assumed.
-/

namespace MatrixMortality.RationalBlock

open scoped Matrix

/-- A block of digit offset + stride·n must produce n copies of the pulse
word followed by one copy of the commit word. -/
structure PowerWord where
  /-- The deletion width minus one. -/
  widthPred : ℕ
  /-- Smallest admissible block digit. -/
  offset : ℕ
  /-- Positive spacing of admissible digits. -/
  spacing : ℕ+
  /-- Tape before any production. -/
  initial : List TagLetter
  /-- Word emitted at every pulse. -/
  pulse : List TagLetter
  /-- Word emitted at every commit. -/
  cut : List TagLetter

namespace PowerWord

/-- Concatenate n copies of a word, in temporal order. -/
def copies (v : List TagLetter) : ℕ → List TagLetter
  | 0 => []
  | n+1 => copies v n ++ v

/-- Digits committed by the proposed sequence of waits. -/
def digits (s : PowerWord) (g : List ℕ) : List ℕ :=
  g.map (fun n => s.offset + s.spacing * n)

/-- Output tape after completed waits and a final uncommitted pulse run. -/
def tape (s : PowerWord) (g : List ℕ) (t : ℕ) : List TagLetter :=
  s.initial ++ g.flatMap (fun n => copies s.pulse n ++ s.cut) ++ copies s.pulse t

/-- A finite equality of ordinary words and matching affine block digits.
No tag legality condition is implicit in this predicate. -/
def Solvable (s : PowerWord) : Prop :=
  ∃ (g : List ℕ) (h : List (Stroke TagLetter (s.widthPred+1))),
    s.tape g 0 = consumed h ∧ s.digits g = h.map (full s.widthPred)

/-- The two data matrices; the boundary separator is adjoined in `family`. -/
def controls (s : PowerWord) : Bool → Square (Fin 3) ℚ
  | false => !![1, (s.spacing : ℕ), -(scale s.widthPred * letterValue s.widthPred s.pulse);
                0, 1, 0; 0, 0, radix s.widthPred ^ s.pulse.length]
  | true => !![1, (s.offset : ℕ), -(scale s.widthPred * letterValue s.widthPred s.cut);
               0, base s.widthPred, 0; 0, 0, radix s.widthPred ^ s.cut.length]

private def state (s : PowerWord) (g : List ℕ) (t : ℕ) : Fin 3 → ℚ :=
  let b := s.widthPred
  let x := base b ^ g.length
  let v := s.tape g t
  ![value (base b) (s.digits g) + (s.spacing : ℕ) * (t : ℚ) * x - scale b * letterValue b v,
    x, radix b ^ v.length]

private def read (s : PowerWord) : Fin 3 → ℚ := ![1, marker s.widthPred, -(marker s.widthPred : ℚ)]

/-- The labelled three-generator family, with a separate label for the rank-one test. -/
def family (s : PowerWord) : Option Bool → Square (Fin 3) ℚ :=
  separatedGenerator (Matrix.vecMulVec (s.state [] 0) s.read) s.controls

private theorem tape_tick (s : PowerWord) (g : List ℕ) (t : ℕ) :
    s.tape g (t+1) = s.tape g t ++ s.pulse := by simp [tape, copies, List.append_assoc]

private theorem tape_cut (s : PowerWord) (g : List ℕ) (t : ℕ) :
    s.tape (g ++ [t]) 0 = s.tape g t ++ s.cut := by simp [tape, copies, List.append_assoc]

private theorem state_tick (s : PowerWord) (g : List ℕ) (t : ℕ) :
    s.controls false *ᵥ s.state g t = s.state g (t+1) := by
  ext i
  fin_cases i <;> simp [controls, state, tape_tick, letterValue_append, pow_add]
  ring

private theorem state_cut (s : PowerWord) (g : List ℕ) (t : ℕ) :
    s.controls true *ᵥ s.state g t = s.state (g ++ [t]) 0 := by
  have appended : s.digits (g ++ [t]) = s.digits g ++ [s.offset + s.spacing * t] := by simp [digits]
  have size : (s.digits g).length = g.length := by simp [digits]
  ext i
  fin_cases i <;> simp [controls, state, tape_cut, letterValue_append, appended, value_append,
    value, size, pow_add, pow_succ]
  ring

private theorem read_zero (s : PowerWord) (g : List ℕ) (t : ℕ) :
    s.read ⬝ᵥ s.state g t = 0 ↔
      value (base s.widthPred) (s.digits g ++ [marker s.widthPred + s.spacing * t]) =
        scale s.widthPred * letterValue s.widthPred (s.tape g t) +
          marker s.widthPred * radix s.widthPred ^ (s.tape g t).length := by
  have size : (s.digits g).length = g.length := by simp [digits]
  simp [read, state, dotProduct, Fin.sum_univ_succ, value_append, value, size]
  constructor <;> intro h <;> linarith only [h]

/-- Mortality under unrestricted physical words is exactly the power-word
equation, including the empty source history. -/
theorem mortal_iff (s : PowerWord) : IsMortal s.family ↔ s.Solvable := by
  rw [family, mortal_adjoin_outer_iff]
  change (∃ word, s.read ⬝ᵥ wordProduct s.controls word *ᵥ s.state [] 0 = 0) ↔ _
  rw [binary_counter_iff s.controls s.state (fun v => s.read ⬝ᵥ v = 0) s.state_tick s.state_cut]
  constructor
  · rintro ⟨g, t, hz⟩
    obtain ⟨h, tape_eq, digits_eq, tail_eq⟩ :=
      (marked_eq_iff _ _ _ _).mp ((s.read_zero g t).mp hz)
    have zero : t = 0 := (Nat.mul_eq_zero.mp tail_eq).resolve_left s.spacing.ne_zero
    exact ⟨g, h, zero ▸ tape_eq, digits_eq⟩
  · rintro ⟨g, h, tape_eq, digits_eq⟩
    exact ⟨g, 0, (s.read_zero g 0).mpr ((marked_eq_iff _ _ _ _).mpr
      ⟨h, tape_eq, digits_eq, Nat.mul_zero _⟩)⟩

/-- Clear all three rational generators independently and use the standard labels. -/
def integerFamily (s : PowerWord) : Undecidability.MortalityProblem 3 3 :=
  RationalMatrixClearing.clearRationalFamily
    (s.family ∘ ((finSuccEquiv 2).trans finTwoEquiv.optionCongr))

theorem integer_mortal_iff (s : PowerWord) : s.integerFamily.Mortal ↔ s.Solvable := by
  let labels := (finSuccEquiv 2).trans finTwoEquiv.optionCongr
  exact (RationalMatrixClearing.clearRationalFamily_mortal_iff (s.family ∘ labels)).trans
    ((isMortal_comp_equiv s.family labels).trans s.mortal_iff)

/-- Delete a complete block of digit offset + spacing·n; append n
copies of the fixed body and a final b. A blocked digit is not a halt. -/
inductive Halts (b offset : ℕ) (spacing : ℕ+) (body : List TagLetter) : List TagLetter → Prop
  | stop {queue} : queue.length < b+1 → Halts b offset spacing body queue
  | step (st : Stroke TagLetter (b+1)) (rest : List TagLetter) (n : ℕ) :
      full b st = offset + spacing * n →
      Halts b offset spacing body (rest ++ (copies body n ++ [TagLetter.b])) →
      Halts b offset spacing body (st.letters ++ rest)

private def production (body : List TagLetter) (n : ℕ) := copies body n ++ [TagLetter.b]

private theorem length_copies (v : List TagLetter) (n : ℕ) : (copies v n).length = n*v.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies, ih, Nat.succ_mul]

private theorem shift_power (v : List TagLetter) (n : ℕ) :
    copies (.b :: v) n ++ [TagLetter.b] = .b :: copies (v ++ [TagLetter.b]) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (copies (.b :: v) n ++ (.b :: v)) ++ [TagLetter.b] =
      .b :: (copies (v ++ [TagLetter.b]) n ++ (v ++ [TagLetter.b]))
    calc
      _ = (copies (.b :: v) n ++ [TagLetter.b]) ++ (v ++ [TagLetter.b]) := by
        simp [List.append_assoc]
      _ = _ := by rw [ih]; rfl

private theorem shift_runs (v : List TagLetter) (g : List ℕ) :
    g.flatMap (fun n => copies (.b :: v) n ++ [TagLetter.b]) ++ [TagLetter.b] =
      .b :: g.flatMap (production (v ++ [TagLetter.b])) := by
  induction g with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.flatMap_cons, List.append_assoc, ih]
    simpa [List.append_assoc, production] using
      congrArg (· ++ (.b :: ns.flatMap (production (v ++ [TagLetter.b])))) (shift_power v n)

private theorem of_history (b offset : ℕ) (spacing : ℕ+) (body queue : List TagLetter)
    (hb : 0 < b) (h : List (Stroke TagLetter (b+1))) (g : List ℕ)
    (ids : h.map (full b) = g.map (fun n => offset + spacing * n))
    (eqn : consumed h ++ [TagLetter.b] = queue ++ g.flatMap (production body)) :
    Halts b offset spacing body queue := by
  induction h generalizing queue g with
  | nil =>
    cases g with
    | nil => have e : [TagLetter.b] = queue := by simpa using eqn
             exact .stop (by simp [← e]; omega)
    | cons _ _ => simp at ids
  | cons st h ih =>
    cases g with
    | nil => simp at ids
    | cons n g =>
      obtain ⟨digit_eq, tail_eq⟩ := List.cons.inj ids
      by_cases short : queue.length < b+1
      · exact .stop short
      · have front : st.letters <+: consumed (st :: h) ++ [TagLetter.b] := by
          simp only [consumed_cons, List.append_assoc]
          exact List.prefix_append _ _
        have current : queue <+: consumed (st :: h) ++ [TagLetter.b] := eqn ▸ List.prefix_append _ _
        obtain ⟨rest, hr⟩ := common_prefix_of_length_le front current
          (by simpa using Nat.le_of_not_gt short)
        subst queue
        refine .step st rest n digit_eq (ih _ _ tail_eq ?_)
        apply List.append_cancel_left (as := st.letters)
        simpa [consumed_cons, production, List.append_assoc] using eqn

/-- A lawful stroke preserves the terminal-letter and length congruence. -/
theorem queue_invariant (b : ℕ) (body : List TagLetter)
    (st : Stroke TagLetter (b+1)) (rest : List TagLetter) (n : ℕ)
    (divides : b ∣ body.length) (inv : NearyInvariant (b+1) (st.letters ++ rest)) :
    NearyInvariant (b+1) (rest ++ (copies body n ++ [.b])) := by
  have before : b + 1 + rest.length ≡ 1 [MOD b] := by
    simpa [List.length_append, Stroke.length_letters] using inv.2
  have one : b+1 ≡ 1 [MOD b] := Nat.add_modEq_left
  have remainder : rest.length + 1 ≡ 1 [MOD b] := by
    simpa [Nat.add_comm] using ((one.add (Nat.ModEq.refl (n := b) rest.length)).symm.trans before)
  have dvd : b ∣ (copies body n).length := by
    rw [length_copies]
    exact dvd_mul_of_dvd_right divides n
  have outLen := dvd.modEq_zero_nat.add (Nat.ModEq.refl (n := b) 1)
  refine ⟨⟨rest ++ copies body n, by simp [List.append_assoc]⟩, ?_⟩
  simpa [List.length_append, Nat.add_assoc] using
    ((Nat.ModEq.refl (n := b) rest.length).add outLen).trans remainder

private theorem to_history (b offset : ℕ) (spacing : ℕ+) (body queue : List TagLetter)
    (hb : 1 < b) (divides : b ∣ body.length) (inv : NearyInvariant (b+1) queue)
    (yes : Halts b offset spacing body queue) :
    ∃ (h : List (Stroke TagLetter (b+1))) (g : List ℕ),
      h.map (full b) = g.map (fun n => offset + spacing * n) ∧
      consumed h ++ [TagLetter.b] = queue ++ g.flatMap (production body) := by
  induction yes with
  | stop short =>
    exact ⟨[], [], rfl, by simp [nearyInvariant_short_eq_b _ (by omega) inv short]⟩
  | step st rest n digit_eq _ ih =>
    have next := queue_invariant b _ st rest n divides inv
    obtain ⟨h, g, ds, eqn⟩ := ih next
    exact ⟨st::h, n::g, by simp [digit_eq, ds],
      by simpa [consumed_cons, List.append_assoc, production] using congrArg (st.letters ++ ·) eqn⟩

/-- The saturated queue subclass: rotate the terminal b from a body v·b
to the front of the pulse. Divisibility makes its only short queue b. -/
def queueSource (b offset : ℕ) (spacing : ℕ+) (initial v : List TagLetter) : PowerWord :=
  ⟨b, offset, spacing, initial, .b :: v, [TagLetter.b]⟩

/-- The emitted three integer matrices are mortal precisely when the deterministic
guarded queue reaches a short word. No universality hypothesis is used. -/
theorem queue_integer_mortal_iff (b offset : ℕ) (spacing : ℕ+) (initial v : List TagLetter)
    (hb : 1 < b) (initialDiv : b ∣ initial.length) (bodyDiv : b ∣ (v ++ [TagLetter.b]).length) :
    (queueSource b offset spacing initial v).integerFamily.Mortal ↔
      Halts b offset spacing (v ++ [TagLetter.b]) (initial ++ [TagLetter.b]) := by
  rw [integer_mortal_iff]
  have shifted (g : List ℕ) :
      (queueSource b offset spacing initial v).tape g 0 ++ [TagLetter.b] =
        (initial ++ [TagLetter.b]) ++ g.flatMap (production (v ++ [TagLetter.b])) := by
    simp [queueSource, tape, copies, List.append_assoc, shift_runs]
  constructor
  · rintro ⟨g, h, words, digits_eq⟩
    exact of_history b offset spacing _ _ (by omega) h g digits_eq.symm
      ((congrArg (· ++ [TagLetter.b]) words.symm).trans (shifted g))
  · intro yes
    have inv : NearyInvariant (b+1) (initial ++ [TagLetter.b]) :=
      ⟨⟨initial, rfl⟩, by simpa using initialDiv.modEq_zero_nat.add (Nat.ModEq.refl (n := b) 1)⟩
    obtain ⟨h, g, ids, eqn⟩ := to_history b offset spacing _ _ hb bodyDiv inv yes
    exact ⟨g, h, List.append_cancel_right ((shifted g).trans eqn.symm), ids.symm⟩

end PowerWord

end MatrixMortality.RationalBlock
