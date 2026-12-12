import MatrixMortality.FiveState.Length

/-!
# Triggering a universal tag computation

The first symbol in either shifted production is b. Adding one unit at that
position forces the first wait to select c. Its production is long enough
to fill the first block and leaves exactly the initial tape of the tag test.
-/

namespace MatrixMortality.FiveState.Radix

open RationalBlock

variable (c : Radix)

private def stamp (st : Stroke TagLetter (c.b+1)) :=
  c.B + packed c.p c.q (c.b+1) (st.letters.map bit)

private theorem stamp_value (st : Stroke TagLetter (c.b+1)) :
    (c.stamp st : ℚ) = c.B + c.s * c.letters st.letters := by
  rw [stamp, Nat.cast_add, packed_eq _ _ (Nat.zero_lt_of_lt c.q_pos) _ _ (by simp)]
  simp [letters, s, r]

private theorem stamp_bound (st : Stroke TagLetter (c.b+1)) :
    c.stamp st + c.s < c.P := by
  have bound (t : List TagLetter) : c.letters t ≤ t.length := by
    induction t with
    | nil => simp [letters, value]
    | cons a t ih =>
      have hd : (bit a : ℚ) ≤ 1 := by cases a <;> simp [bit]
      have tail := mul_le_mul_of_nonneg_left ih c.r_pos.le
      have unit := mul_le_mul_of_nonneg_right c.r_lt.le (Nat.cast_nonneg (α := ℚ) t.length)
      change (bit a : ℚ) + c.r * c.letters t ≤ ((t.length+1 : ℕ) : ℚ)
      push_cast
      linarith
  have le : (c.stamp st : ℚ) + c.s ≤ c.B + (c.s : ℚ) + (c.b+1)*c.s := by
    have t := mul_le_mul_of_nonneg_left (bound st.letters) c.sQ.le
    rw [stamp_value]
    simp only [Stroke.length_letters, Nat.cast_add, Nat.cast_one] at t
    linarith
  exact lt_of_le_of_lt (by exact_mod_cast le) c.digit_bound

private theorem stamp_mod (st : Stroke TagLetter (c.b+1)) :
    c.stamp st % 2 = bit st.head := by
  have fee := Nat.even_iff.mp c.B_even
  have low := Nat.odd_iff.mp c.s_odd
  have high := Nat.even_iff.mp c.even
  have split : c.stamp st =
      c.B + (bit st.head * c.s + c.p * packed c.p c.q c.b (st.wake.map bit)) := rfl
  rw [split, Nat.add_mod, fee, Nat.add_mod (bit st.head * c.s), Nat.mul_mod, low,
    Nat.mul_mod c.p, high]
  cases st.head <;> simp [bit]

private theorem stamp_head (st : Stroke TagLetter (c.b+1)) : head (c.stamp st) = st.head := by
  rw [head, stamp_mod]
  cases st.head <;> rfl

private theorem trigger (st : Stroke TagLetter (c.b+1)) (h : st.head = .b) :
    head (c.stamp st + c.s) = .c := by
  rw [head, Nat.add_mod, stamp_mod, h, Nat.odd_iff.mp c.s_odd]
  rfl

private theorem charge_history (h : List (Stroke TagLetter (c.b+1))) :
    c.charge (h.map c.stamp) = c.letters (consumed h) := by
  have hs := c.sQ
  induction h with
  | nil => simp [charge, letters, value]
  | cons st t ih =>
    rw [List.map_cons, charge, stamp_value, ih, consumed_cons, letters_append,
      Stroke.length_letters]
    unfold R
    field_simp
    ring

private theorem length_history (h : List (Stroke TagLetter (c.b+1))) :
    (consumed h).length = (c.b+1)*h.length := by
  induction h with
  | nil => simp
  | cons st t ih =>
    rw [consumed_cons, List.length_append, Stroke.length_letters, ih, List.length_cons,
      Nat.mul_succ, add_comm]

theorem places_of_hit {body : List TagLetter} {w : List ℕ} (hit : c.Hit body w) :
    c.r ^ (stream body w).length = c.R ^ w.length := by
  rw [c.length_of_hit hit, pow_mul]; rfl

theorem charge_of_hit {body : List TagLetter} {w : List ℕ} (hit : c.Hit body w) :
    c.charge w = 1 + c.letters (stream body w) := by
  have h : c.charge w + (1-c.R^w.length)/c.D =
      1 + (c.letters (stream body w) + (1-c.R^w.length)/c.D) := by
    simpa only [Hit, input, bill, c.places_of_hit hit] using hit
  linarith

theorem nonempty_of_hit {body : List TagLetter} {w : List ℕ} (hit : c.Hit body w) : w ≠ [] := by
  rintro rfl
  have h := c.charge_of_hit hit
  norm_num [charge, stream, letters, value] at h

private theorem charge_value {x y : List ℕ} (len : x.length = y.length) :
    (c.charge x - c.charge y) * c.s = value c.R x - value c.R y := by
  have hs := c.sQ
  induction x generalizing y with
  | nil =>
    have empty : y = [] := List.length_eq_zero_iff.mp len.symm
    simp [empty]
  | cons a x ih =>
    cases y with
    | nil => simp at len
    | cons b y =>
      have tail := ih (y := y) (by simpa using len)
      rw [charge, charge, value, value]
      field_simp
      linear_combination c.R * tail

private theorem unique {x y : List ℕ} (len : x.length = y.length)
    (cap : ∀ n ∈ y, n < c.P) (eqn : c.charge x = c.charge y) : x = y := by
  have equal : value c.R x = value c.R y := by
    have h := c.charge_value len
    rw [eqn, sub_self, zero_mul] at h
    exact sub_eq_zero.mp h.symm
  have positions := isolated c.P_pos (Nat.zero_lt_of_lt c.Q_gt) c.powers_coprime
    (fun n hn => ⟨cap n hn, lt_trans (cap n hn) c.P_lt⟩) (c.R_eq ▸ equal)
  exact List.ext_getElem len fun i hi hj => by
    simpa only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] using positions i

private theorem triggered_value (st : Stroke TagLetter (c.b+1))
    (h : List (Stroke TagLetter (c.b+1))) :
    c.charge ((c.stamp st + c.s) :: h.map c.stamp) = 1 + c.letters (consumed (st::h)) := by
  rw [← charge_history, List.map_cons, charge, charge, Nat.cast_add]
  have := c.sQ
  field_simp
  ring

private theorem cut {T : List TagLetter} {k : ℕ} (size : T.length = (c.b+1)*k) :
    ∃ h : List (Stroke TagLetter (c.b+1)), h.length = k ∧ T = consumed h := by
  obtain ⟨h, t, split, short⟩ := partition c.b T
  have len : (c.b+1)*k = (c.b+1)*h.length + t.length := by
    rw [← size, split, List.length_append, c.length_history]
  have full : h.length = k := by
    rcases lt_trichotomy h.length k with lt | eq | gt
    · have gap := Nat.mul_le_mul_left (c.b+1) lt
      rw [Nat.mul_succ] at gap
      omega
    · exact eq
    · have gap := Nat.mul_le_mul_left (c.b+1) gt
      rw [Nat.mul_succ] at gap
      omega
  have empty : t = [] := List.length_eq_zero_iff.mp (by rw [full] at len; omega)
  exact ⟨h, full, by simpa only [empty, List.append_nil] using split⟩

private theorem decode {w : List ℕ} {body : List TagLetter} (hit : c.Hit body w) :
    ∃ (st : Stroke TagLetter (c.b+1)) (h : List (Stroke TagLetter (c.b+1))),
      st.head = .b ∧ w = (c.stamp st + c.s)::h.map c.stamp ∧
      stream body w = consumed (st::h) := by
  obtain ⟨history, size, tape⟩ := c.cut (c.length_of_hit hit)
  cases history with
  | nil =>
    exact (c.nonempty_of_hit hit (List.length_eq_zero_iff.mp size.symm)).elim
  | cons st h =>
    have first : st.head = .b := by
      have front := congrArg List.head? tape
      cases w with
      | nil => exact (c.nonempty_of_hit hit rfl).elim
      | cons n w =>
        simpa [stream, output, Stroke.letters] using front.symm
    refine ⟨st, h, first, c.unique (by simpa using size.symm) ?_ ?_, tape⟩
    · intro n hn
      rcases List.mem_cons.mp hn with eq | tail
      · exact eq.symm ▸ c.stamp_bound st
      · obtain ⟨t, _, rfl⟩ := List.mem_map.mp tail
        exact (Nat.le_add_right _ _).trans_lt (c.stamp_bound t)
    · rw [c.charge_of_hit hit, tape, c.triggered_value]

theorem match_of_hit {w : List ℕ} {body : List TagLetter} (hit : c.Hit body w)
    (long : c.b ≤ body.length) : Match (c.b+1) (body.drop c.b) body := by
  obtain ⟨st, h, first, rfl, tape⟩ := c.decode hit
  have aligned : TagLetter.b :: (body ++ (h.map Stroke.head).flatMap (output body)) =
      st.letters ++ consumed h := by
    simpa [stream, c.trigger st first, output, nearyBody, List.flatMap_map,
      Function.comp_def, c.stamp_head] using tape
  have front : st.letters.length = c.b+1 := st.length_letters
  have rest := congrArg (List.drop (c.b+1)) aligned
  rw [List.drop_succ_cons, List.drop_append_of_le_length long,
    List.drop_append_of_le_length front.ge, List.drop_of_length_le front.le,
    List.nil_append] at rest
  exact ⟨h, rest.symm⟩

theorem stream_start {w : List ℕ} {body : List TagLetter} (hit : c.Hit body w)
    (first : body.head? = some .b) :
    ∃ t, stream body w = .b :: .b :: t := by
  obtain ⟨st, h, front, rfl, _⟩ := c.decode hit
  cases body with
  | nil => simp at first
  | cons a t =>
    have hb : a = .b := by simpa using first
    simp [stream, c.trigger st front, output, nearyBody, hb]

theorem hit_of_match {body : List TagLetter} (long : c.b ≤ body.length)
    (match_eq : Match (c.b+1) (body.drop c.b) body) :
    ∃ w, (∀ n ∈ w, 0 < n) ∧ c.Hit body w := by
  obtain ⟨h, hist⟩ := match_eq
  let st : Stroke TagLetter (c.b+1) :=
    ⟨.b, body.take c.b, by rw [List.length_take, Nat.min_eq_left long]⟩
  let w := (c.stamp st + c.s) :: h.map c.stamp
  have tape : stream body w = consumed (st::h) := by
    simp [w, stream, c.trigger st rfl, List.flatMap_map, Function.comp_def,
      c.stamp_head, output, nearyBody, hist, st, Stroke.letters, ← List.append_assoc]
  have lengths : (stream body w).length = (c.b+1)*w.length := by
    rw [tape, c.length_history]
    simp [w]
  refine ⟨w, ?_, ?_⟩
  · intro n hn
    rcases List.mem_cons.mp hn with rfl | tail
    · exact Nat.add_pos_right _ c.s_pos
    · obtain ⟨t, _, rfl⟩ := List.mem_map.mp tail
      exact Nat.add_pos_left c.B_pos _
  · have charge_eq : c.charge w = 1 + c.letters (stream body w) := by
      rw [tape]; exact c.triggered_value st h
    rw [Hit, input, bill, charge_eq, lengths, pow_mul, R]
    ring

end MatrixMortality.FiveState.Radix
