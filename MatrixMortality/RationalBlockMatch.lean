import MatrixMortality.RationalBlockRadix

/-!
# Exact scalar test for unary stroke certificates

Only nonnegative guesses are assumed. Soundness recovers the entire consumed tape,
its last boundary and every head from the protected digit expansion.
-/

namespace MatrixMortality.RationalBlock

/-- Even digits select b and odd digits select c. -/
def head (n : ℕ) : TagLetter := if n % 2 = 0 then .b else .c

theorem head_full (b : ℕ) (st : Stroke TagLetter (b+1)) : head (full b st) = st.head := by
  have pn : num b % 2 = 0 := by simp [num, pow_succ]
  have qn : den b % 2 = 1 := by have := den_eq b; omega
  have sn : scale b % 2 = 1 := by simp [scale, Nat.pow_mod (den b), qn]
  obtain ⟨n, eqn⟩ := full_expansion b st
  rw [head, eqn, Nat.add_mod, Nat.mul_mod (digit _), Nat.mul_mod (num b), sn, pn]
  cases st.head <;> norm_num [digit]

/-- The positional weight of one complete deletion stroke. -/
def base (b : ℕ) : ℚ := radix b ^ (b+1)

/-- The produced tape, after shifting the common terminal b. -/
def tape (initial body : List TagLetter) (guesses : List ℕ) : List TagLetter :=
  initial ++ guesses.flatMap (output body ∘ head)

/-- Compare a finite guessed digit stream, including any last uncommitted unary pulses,
with the shifted tag tape carrying its terminal marker. -/
def Accepts (b : ℕ) (initial body : List TagLetter) (g : List ℕ) (trailing : ℕ) : Prop :=
  value (base b) (g ++ [marker b + trailing]) =
    scale b * letterValue b (tape initial body g) +
      marker b * radix b ^ (tape initial body g).length

theorem letterValue_append (b : ℕ) (u v : List TagLetter) :
    letterValue b (u ++ v) = letterValue b u + radix b ^ u.length * letterValue b v := by
  simp [letterValue, value_append]

private theorem canonical (b : ℕ) (h : List (Stroke TagLetter (b+1)))
    (rest : List TagLetter) (short : rest.length ≤ b) :
    value (base b) (h.map (full b) ++ [last b rest]) =
      scale b * letterValue b (consumed h ++ rest) +
        marker b * radix b ^ (consumed h ++ rest).length := by
  induction h with
  | nil => simp [value, last_eq _ _ short, marker]; ring
  | cons st hs ih =>
    change (full b st : ℚ) + base b * value (base b) (hs.map (full b) ++ [last b rest]) = _
    rw [ih, full_eq, consumed_cons, List.append_assoc]
    simp only [letterValue_append, List.length_append, Stroke.length_letters, base, pow_add]
    ring

private theorem digits_unique {a c : List ℕ} {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (eqn : ∀ i, (a ++ [x]).getD i 0 = (c ++ [y]).getD i 0) :
    a = c ∧ x = y := by
  have last_digit (l : List ℕ) (v : ℕ) : (l ++ [v]).getD l.length 0 = v := by
    simp
  have length : a.length = c.length := by
    rcases lt_trichotomy a.length c.length with lt | eq | gt
    · have hit := eqn c.length
      rw [last_digit, List.getD_eq_default _ _ (by simp; omega)] at hit
      omega
    · exact eq
    · have hit := eqn a.length
      rw [last_digit, List.getD_eq_default _ _ (by simp; omega)] at hit
      omega
  refine ⟨List.ext_getElem length (fun i ha hc => ?_), ?_⟩
  · simpa only [List.getD_append _ _ _ _ ha, List.getD_append _ _ _ _ hc,
      List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hc] using eqn i
  · have same := eqn a.length
    rw [last_digit, length, last_digit] at same
    exact same

private theorem last_pos (b : ℕ) (rest : List TagLetter) (short : rest.length ≤ b) :
    0 < last b rest := by
  have sc : (0 : ℚ) < scale b := by exact_mod_cast pow_pos (den_pos b) b
  have positive : (0 : ℚ) < radix b ^ rest.length * 8 := by positivity [radix_pos b]
  have nonnegative (t : List TagLetter) : 0 ≤ letterValue b t := by
    induction t with
    | nil => rfl
    | cons a t ih => exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg (radix_pos b).le ih)
  have := mul_pos sc (add_pos_of_nonneg_of_pos (nonnegative rest) positive)
  rw [← last_eq _ _ short] at this
  exact_mod_cast this

/-- The marked equality tests the entire block sequence of any supplied tape,
not just tapes emitted by the parity compiler. -/
theorem marked_eq_iff (b : ℕ) (word : List TagLetter) (g : List ℕ) (trailing : ℕ) :
    value (base b) (g ++ [marker b + trailing]) =
      scale b * letterValue b word + marker b * radix b ^ word.length ↔
    ∃ h : List (Stroke TagLetter (b+1)), word = consumed h ∧ g = h.map (full b) ∧ trailing = 0 := by
  constructor
  · intro accept
    obtain ⟨h, rest, split, short⟩ := partition b word
    have eqn := canonical b h rest short
    rw [← split] at eqn
    have equal := accept.trans eqn.symm
    have cap := marker_protected b
    have small (n : ℕ) (hn : n ∈ h.map (full b) ++ [last b rest]) :
        n < num b ^ (b+1) ∧ n < den b ^ (b+1) := by
      have le : n ≤ marker b := by
        rcases List.mem_append.mp hn with inside | terminal
        · obtain ⟨s, _, rfl⟩ := List.mem_map.mp inside
          exact (full_lt b s).le
        · have : n = last b rest := by simpa using terminal
          exact this ▸ (last_le b rest short).1
      exact ⟨le.trans_lt cap.1, le.trans_lt cap.2⟩
    have prime := ((coprime_base b).pow_left (b+1)).pow_right (b+1)
    have positions := isolated (pow_pos (lt_of_lt_of_le (by decide) (num_large b)) _)
      (pow_pos (den_pos b) _) prime small (by simpa [base, radix, div_pow] using equal)
    have mp : 0 < marker b := Nat.mul_pos (by decide) (pow_pos (den_pos b) _)
    obtain ⟨guesses, terminal⟩ := digits_unique (by omega : 0 < marker b + trailing)
      (last_pos _ _ short) positions
    have nil_rest := (last_le _ _ short).2 (by omega)
    exact ⟨h, by simpa [nil_rest] using split, guesses, by simpa [nil_rest] using terminal⟩
  · rintro ⟨h, rfl, rfl, rfl⟩
    simpa using canonical b h [] (by simp)

/-- Every scalar zero decodes, including the empty history and an arbitrary trailing run. -/
theorem decode {b : ℕ} {initial body : List TagLetter} {g : List ℕ} {trailing : ℕ}
    (accept : Accepts b initial body g trailing) : Match (b+1) initial body := by
  obtain ⟨h, split, guesses, _⟩ := (marked_eq_iff _ _ _ _).mp accept
  refine ⟨h, ?_⟩
  simpa [tape, guesses, List.flatMap_map, Function.comp_def, head_full] using split.symm

/-- Genuine strokes choose their canonical unary integers, never a zero ordinary digit. -/
theorem encode {b : ℕ} {initial body : List TagLetter} (m : Match (b+1) initial body) :
    ∃ g : List ℕ, (∀ n ∈ g, 0 < n) ∧ Accepts b initial body g 0 := by
  obtain ⟨h, match_eq⟩ := m
  refine ⟨h.map (full b), ?_, ?_⟩
  · intro n hn
    obtain ⟨st, _, rfl⟩ := List.mem_map.mp hn
    obtain ⟨k, heq⟩ := full_expansion b st
    have dpos : 0 < digit st.head := by cases st.head <;> decide
    have first := Nat.mul_pos dpos (pow_pos (den_pos b) b)
    rw [heq]
    exact Nat.add_pos_left first _
  · have te : tape initial body (h.map (full b)) = consumed h := by
      simpa [tape, List.flatMap_map, Function.comp_def, head_full] using match_eq.symm
    simpa [Accepts, te] using canonical b h [] (by simp)

end MatrixMortality.RationalBlock
