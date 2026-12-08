import MatrixMortality.RationalBlockFused

/-! # The last productive stroke of a power-word queue -/

namespace MatrixMortality.RationalBlock.PowerWord

private theorem all_b_max (b : ℕ) (t : List TagLetter) :
    letterValue b t ≤ letterValue b (List.replicate t.length .b) := by
  induction t with
  | nil => exact le_rfl
  | cons a t ih =>
    simp only [List.length_cons, List.replicate_succ, letterValue, List.map_cons, value]
    have letter : (digit a : ℚ) ≤ digit .b := by cases a <;> norm_num [digit]
    exact add_le_add letter (mul_le_mul_of_nonneg_left ih (radix_pos b).le)

private theorem digit_max (b : ℕ) (x y : Stroke TagLetter (b+1))
    (all_b : y.letters = List.replicate (b+1) .b) : full b x ≤ full b y := by
  have pos : 0 ≤ (scale b : ℚ) := Nat.cast_nonneg _
  have bound := mul_le_mul_of_nonneg_left (all_b_max b x.letters) pos
  rw [Stroke.length_letters, ← all_b, ← full_eq, ← full_eq] at bound
  exact_mod_cast bound

private theorem consumed_size {w : ℕ} (h : List (Stroke TagLetter w)) :
    (consumed h).length = w * h.length := by
  induction h with
  | nil => simp
  | cons st h ih => simp [ih, Nat.mul_add, Nat.add_comm]

private theorem zero_suffix {b offset : ℕ} (h : List (Stroke TagLetter (b+1)))
    (z : ∀ st ∈ h, full b st = offset) (many : b+1 ≤ h.length)
    (suffix : List.replicate h.length TagLetter.b <:+ consumed h) :
    ∀ st : Stroke TagLetter (b+1), full b st ≤ offset := by
  induction h using List.reverseRecOn with
  | nil => simp at many
  | append_singleton hs last ih =>
    have ends : last.letters <:+ consumed (hs ++ [last]) := by
      simp [consumed]
    have part : List.replicate (b+1) TagLetter.b <:+ List.replicate (hs ++ [last]).length .b := by
      refine ⟨List.replicate ((hs ++ [last]).length - (b+1)) .b, ?_⟩
      rw [← List.replicate_add, Nat.sub_add_cancel many]
    have sameLength : last.letters.length = (List.replicate (b+1) TagLetter.b).length := by simp
    have eqn : last.letters = List.replicate (b+1) TagLetter.b := by
      rcases List.suffix_or_suffix_of_suffix ends (part.trans suffix) with rel | rel
      · exact rel.eq_of_length sameLength
      · exact (rel.eq_of_length sameLength.symm).symm
    exact fun st => (digit_max b st last eqn).trans_eq (z _ (by simp))

/-- In a terminating execution, the last productive stroke appends at most
b squared letters before the terminal b (deletion width b+1). The supplied
history is exactly the zero-pulse suffix following this stroke. -/
theorem last_productive_bound (b offset : ℕ) (spacing : ℕ+) (body rest : List TagLetter)
    (st : Stroke TagLetter (b+1)) (n : ℕ) (positive : 0 < n)
    (digit_eq : full b st = offset + spacing * n) (h : List (Stroke TagLetter (b+1)))
    (zeroes : ∀ x ∈ h, full b x = offset)
    (eqn : consumed h ++ [TagLetter.b] =
      (rest ++ (copies body n ++ [TagLetter.b])) ++ List.replicate h.length .b) :
    n * body.length ≤ b*b := by
  have pure : consumed h = rest ++ copies body n ++ List.replicate h.length .b := by
    apply List.append_cancel_right (bs := [TagLetter.b])
    simpa [List.append_assoc, ← List.replicate_succ, List.replicate_succ'] using eqn
  have len := congrArg List.length pure
  have size (i : ℕ) : (copies body i).length = i * body.length := by
    induction i with
    | zero => simp [copies]
    | succ i ih => simp [copies, ih, Nat.succ_mul]
  simp only [consumed_size, List.length_append, List.length_replicate, size, Nat.add_mul,
    Nat.one_mul] at len
  have few : h.length ≤ b := by
    by_contra! many
    have max := zero_suffix h zeroes many (pure ▸ List.suffix_append _ _) st
    have cost := Nat.mul_pos spacing.pos positive
    omega
  have limit := Nat.mul_le_mul_left b few
  omega

/-- For a long body every successful execution has an all-zero history. -/
theorem zero_history_of_long_body (b offset : ℕ) (spacing : ℕ+) (body queue : List TagLetter)
    (hb : 1 < b) (divides : b ∣ body.length) (long : b*b < body.length)
    (inv : NearyInvariant (b+1) queue) (yes : Halts b offset spacing body queue) :
    ∃ h : List (Stroke TagLetter (b+1)), (∀ st ∈ h, full b st = offset) ∧
      consumed h ++ [TagLetter.b] = queue ++ List.replicate h.length .b := by
  induction yes with
  | stop short =>
    exact ⟨[], by simp, by simp [nearyInvariant_short_eq_b _ (by omega) inv short]⟩
  | step st rest n digit_eq _ ih =>
    obtain ⟨h, zeroes, eqn⟩ := ih (queue_invariant b body st rest n divides inv)
    have no_pulse : n = 0 := by
      by_contra! ne
      have positive := Nat.pos_of_ne_zero ne
      have limit := last_productive_bound b offset spacing body rest st n positive digit_eq h
        zeroes eqn
      have lower := Nat.mul_le_mul_right body.length (show 1 ≤ n from positive)
      omega
    subst n
    refine ⟨st :: h, ?_, ?_⟩
    · intro x hx
      obtain rfl | inside := List.mem_cons.mp hx
      · simpa using digit_eq
      · exact zeroes _ inside
    · simpa [consumed_cons, copies, List.append_assoc, List.replicate_succ] using
        congrArg (st.letters ++ ·) eqn

/-- In the long-body class mortality is a single rational comparison.
The only possible witness needed is exactly |initial|/b zero waits. -/
theorem long_body_test (b offset : ℕ) (spacing : ℕ+) (initial v : List TagLetter)
    (hb : 1 < b) (initialDiv : b ∣ initial.length) (bodyDiv : b ∣ (v ++ [TagLetter.b]).length)
    (long : b*b < (v ++ [TagLetter.b]).length) :
    let k := initial.length / b
    let t := initial ++ List.replicate k TagLetter.b
    (queueSource b offset spacing initial v).integerFamily.Mortal ↔
      value (base b) (List.replicate k offset ++ [marker b]) =
        scale b * letterValue b t + marker b * radix b ^ t.length := by
  dsimp only
  let k := initial.length / b
  let s := queueSource b offset spacing initial v
  have taped : s.tape (List.replicate k 0) 0 = initial ++ List.replicate k .b := by
    have ticks (j : ℕ) :
        (List.replicate j 0).flatMap (fun n => copies (.b :: v) n ++ [TagLetter.b]) =
          List.replicate j .b := by
      induction j with
      | zero => rfl
      | succ j ih => simp [List.replicate_succ, copies, ih]
    simp [s, queueSource, tape, copies, ticks]
  have digits_eq : s.digits (List.replicate k 0) = List.replicate k offset := by
    simp [s, queueSource, digits]
  constructor
  · intro yes
    have halt := (queue_integer_mortal_iff b offset spacing initial v hb initialDiv bodyDiv).mp yes
    have inv : NearyInvariant (b+1) (initial ++ [.b]) :=
      ⟨⟨initial, rfl⟩, by simpa using initialDiv.modEq_zero_nat.add (Nat.ModEq.refl (n := b) 1)⟩
    obtain ⟨h, zeroes, eqn⟩ := zero_history_of_long_body _ _ _ _ _ hb bodyDiv long inv halt
    have pure : consumed h = initial ++ List.replicate h.length TagLetter.b := by
      apply List.append_cancel_right (bs := [TagLetter.b])
      simpa [List.append_assoc, ← List.replicate_succ, List.replicate_succ'] using eqn
    have lengths := congrArg List.length pure
    simp only [consumed_size, List.length_append, List.length_replicate, Nat.add_mul,
      Nat.one_mul] at lengths
    have count : h.length = k := by
      dsimp [k]
      rw [show initial.length = b * h.length by omega, Nat.mul_div_cancel_left _ (by omega)]
    have ds : h.map (full b) = List.replicate k offset := by
      rw [List.eq_replicate_iff]
      exact ⟨by simpa using count, fun x hx => by
        obtain ⟨st, mem, rfl⟩ := List.mem_map.mp hx
        exact zeroes _ mem⟩
    exact (marked_eq_iff b (initial ++ List.replicate k .b)
      (List.replicate k offset) 0).mpr ⟨h, by simpa [count] using pure.symm, ds.symm, rfl⟩
  · intro eqn
    obtain ⟨h, word, ds, _⟩ := (marked_eq_iff b (initial ++ List.replicate k .b)
      (List.replicate k offset) 0).mp (by simpa [k] using eqn)
    exact s.integer_mortal_iff.mpr ⟨_, h, taped.trans word, digits_eq.trans ds⟩

end MatrixMortality.RationalBlock.PowerWord
