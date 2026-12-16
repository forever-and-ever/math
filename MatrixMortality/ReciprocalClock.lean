import MatrixMortality.ReciprocalGate

/-!
# Separating the clock from the tableau

The inverse exposes two tracks. A single bit in the low track forces
the exponents to describe a rectangular grid. The high track then
sees a two-dimensional second difference.
-/

namespace MatrixMortality.Reciprocal

theorem delay_add (a n : ℕ) (f : Tape) : delay (a+n) f = delay a (delay n f) := by
  funext i
  simp only [delay]
  split_ifs <;> first | omega | rw [Nat.sub_sub]

theorem delay_sub (a : ℕ) (f g : Tape) : delay a (f-g) = delay a f - delay a g := by
  funext i
  simp only [delay, Pi.sub_apply]
  split <;> simp

theorem delay_scale (a : ℕ) (D : ℤ) (f : Tape) : delay a (D • f) = D • delay a f := by
  funext i
  simp only [delay, Pi.smul_apply, smul_eq_mul]
  split <;> simp

theorem delay_comm (a n : ℕ) (f : Tape) : delay a (delay n f) = delay n (delay a f) := by
  rw [← delay_add, ← delay_add, Nat.add_comm]

namespace Mask

variable (s : Mask) {l : ℕ} {f g h w : Tape}

theorem zero (vanish : ∀ i < l, s.act f i = 0) : ∀ i < l, f i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro lt
    have prior (r : ℕ) (pos : 0 < r) : delay r f i = 0 := by
      simp only [delay]
      split
      next _ => exact ih _ (by omega) (by omega)
      next _ => rfl
    simpa only [act, Pi.add_apply, Pi.sub_apply, prior _ s.pos, prior _ (s.pos.trans s.an),
      prior _ (s.pos.trans (s.an.trans s.nu)), sub_zero, add_zero] using vanish i lt

theorem scale (D : ℤ) (g : Tape) : s.act (D • g) = D • s.act g := by
  funext i
  simp only [act, delay_scale, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem sub (f g : Tape) : s.act (f-g) = s.act f - s.act g := by
  funext i
  simp only [act, delay_sub, Pi.sub_apply, Pi.add_apply]
  ring

theorem commute (r : ℕ) (g : Tape) : s.act (delay r g) = delay r (s.act g) := by
  funext i
  simp only [act, Pi.sub_apply, Pi.add_apply, delay_comm s.a r, delay_comm s.n r,
    delay_comm s.u r]
  simp only [delay, Pi.sub_apply, Pi.add_apply]
  split <;> simp

/-- The low track is binary throughout the indicated prefix. -/
def Bit (l : ℕ) (h : Tape) := ∀ i < l, h i = 0 ∨ h i = 1

theorem tracks {D : ℤ} (big : 20 < D) (bit : Bit l h) :
    (∀ i < l, s.defect (D • w - h) (D • g) i = 0) ↔
      (∀ i < l, s.act h i = head i) ∧ (∀ i < l, s.act (s.act w) i = delay s.m g i) := by
  have split (i : ℕ) :
      s.defect (D • w - h) (D • g) i =
      D * (s.act (s.act w) i - delay s.m g i) - s.act (s.act h - head) i := by
    simp only [defect, s.sub, s.scale, delay_scale, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  constructor
  · intro ok
    have small (i : ℕ) (lt : i < l) : |s.act h i - head i| ≤ 5 := by
      have bound : ∀ j < l, |h j| ≤ 1 := by
        intro j le
        rcases bit j le with eq | eq <;> rw [eq, abs_le] <;> omega
      have size := abs_le.mp (s.controlled bound i lt)
      simp only [head, abs_le]
      split <;> omega
    have flat (i : ℕ) (lt : i < l) : s.act (s.act h - head) i = 0 := by
      have eq := ok i lt
      rw [split, sub_eq_zero] at eq
      have lim := abs_le.mp (s.controlled (g := s.act h - head) small i lt)
      exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨_, eq.symm⟩ (by omega)
    refine ⟨fun i lt => sub_eq_zero.mp (s.zero flat i lt), fun i lt => ?_⟩
    have eq := ok i lt
    rw [split, flat i lt, sub_zero] at eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by omega))
  · rintro ⟨clock, field⟩ i lt
    have flat : s.act (s.act h - head) i = 0 := by
      have no (j : ℕ) (le : j ≤ i) : (s.act h - head) j = 0 :=
        sub_eq_zero.mpr (clock _ (by omega))
      have prior (r : ℕ) : delay r (s.act h - head) i = 0 := by
        simp only [delay]
        split
        next _ => exact no _ (by omega)
        next _ => rfl
      change (s.act h - head) i - _ + _ - _ = 0
      rw [no i le_rfl, prior, prior, prior]
      norm_num
    rw [split, field i lt, sub_self, mul_zero, flat, sub_zero]

private theorem dvd_cut {a i : ℕ} (le : a ≤ i) : a ∣ i-a ↔ a ∣ i := by
  rw [Nat.dvd_sub_self_right]
  exact or_iff_left_of_imp (fun h => le.antisymm h ▸ dvd_refl a)

private theorem early (long : s.n < l) (clock : ∀ i < l, s.act h i = head i)
    (i : ℕ) (lt : i < s.n) : h i = if s.a ∣ i then 1 else 0 := by
  have a := s.pos
  have u := s.nu
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have row := clock i (lt.trans long)
    simp only [act, delay, Pi.add_apply, Pi.sub_apply, if_neg (show ¬s.n ≤ i by omega),
      if_neg (show ¬s.u ≤ i by omega), sub_zero, add_zero, head] at row
    by_cases atZero : i = 0
    · simpa [atZero, a.ne'] using row
    rw [if_neg atZero] at row
    by_cases hit : s.a ≤ i
    · rw [if_pos hit, ih (i-s.a) (by omega) (by omega)] at row
      simpa only [dvd_cut hit] using sub_eq_zero.mp row
    · rw [if_neg hit, sub_zero] at row
      rwa [if_neg (fun d => hit (Nat.le_of_dvd (by omega) d))]

/-- The exponents on the two purported vertical taps are not checked
by the finite automaton. The low track forces both of them. -/
theorem spacing (long : s.n + s.a < l) (bit : Bit l h)
    (clock : ∀ i < l, s.act h i = head i) : s.a ∣ s.n ∧ s.u = s.n + s.a := by
  have a := s.pos
  have n := s.an
  have u := s.nu
  have pre := s.early (by omega) clock
  have start : h 0 = 1 := by simpa using pre 0 (by omega)
  have next : h s.a = 1 := by simpa using pre _ n
  have row := clock s.n (by omega)
  simp only [act, Pi.add_apply, Pi.sub_apply, delay, if_pos n.le, if_pos le_rfl,
    if_neg (show ¬s.u ≤ s.n by omega), Nat.sub_self, start, sub_zero, head,
    if_neg (show s.n ≠ 0 by omega)] at row
  have bn := bit s.n (by omega)
  have ba := bit (s.n-s.a) (by omega)
  have hn : h s.n = 0 := by omega
  have seen : s.a ∣ s.n-s.a := by
    have eq := pre (s.n-s.a) (by omega)
    split at eq
    next d => exact d
    next _ => omega
  refine ⟨(dvd_cut n.le).mp seen, ?_⟩
  have endRow := clock (s.n+s.a) long
  simp only [act, delay, Pi.add_apply, Pi.sub_apply, if_pos (show s.a ≤ s.n+s.a by omega),
    if_pos (show s.n ≤ s.n+s.a by omega), Nat.add_sub_cancel, Nat.add_sub_cancel_left,
    hn, next, head, if_neg (show s.n+s.a ≠ 0 by omega)] at endRow
  have last := bit (s.n+s.a) long
  split at endRow
  next le =>
    by_contra bad
    have miss : ¬s.a ∣ s.n+s.a-s.u :=
      fun d => (show s.n+s.a-s.u < s.a by omega).not_ge (Nat.le_of_dvd (by omega) d)
    have eq := pre (s.n+s.a-s.u) (by omega)
    rw [if_neg miss] at eq
    omega
  next _ => omega

private def tick (i : ℕ) : ℤ := if s.a ∣ i then 1 else 0

private def pulse (i : ℕ) : ℤ :=
  if s.n ≤ i then s.tick i - pulse (i-s.n) else s.tick i
termination_by i
decreasing_by
  have := s.pos
  have := s.an
  omega

private theorem pulse_bound (aligned : s.a ∣ s.n) (i : ℕ) :
    0 ≤ s.pulse i ∧ s.pulse i ≤ s.tick i := by
  have pos : 0 < s.n := s.pos.trans s.an
  have base : 0 ≤ s.tick i := by unfold tick; split <;> omega
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [pulse]
    split
    next le =>
      have eq : s.tick (i-s.n) = s.tick i := by
        unfold tick
        have same : s.a ∣ i-s.n ↔ s.a ∣ i := by
          have eq : s.a ∣ i-s.n+s.n ↔ s.a ∣ i-s.n := Nat.dvd_add_left aligned
          simpa [Nat.sub_add_cancel le] using eq.symm
        simp only [same]
      have prev := ih (i-s.n) (by omega) (by unfold tick; split <;> omega)
      omega
    next _ => exact ⟨base, le_rfl⟩

theorem clock (aligned : s.a ∣ s.n) (join : s.u = s.n + s.a) (l : ℕ) :
    ∃ h : Tape, Bit l h ∧ ∀ i < l, s.act h i = head i := by
  refine ⟨s.pulse, fun i _ => ?_, fun i _ => ?_⟩
  · have bounds := s.pulse_bound aligned i
    unfold tick at bounds
    split at bounds <;> omega
  · have step (j : ℕ) : s.pulse j + delay s.n s.pulse j = s.tick j := by
      rw [pulse, delay]
      split
      next _ => simp
      next _ => simp
    have echo : delay s.a s.pulse i + delay s.a (delay s.n s.pulse) i = delay s.a s.tick i := by
      simp only [delay]
      split
      next _ => exact step _
      next _ => simp
    have stop : s.tick i - delay s.a s.tick i = head i := by
      have pos := s.pos
      rw [delay, head]
      split
      next le =>
        simp [tick, dvd_cut le, show i ≠ 0 by omega]
      next lt =>
        by_cases z : i = 0
        · simp [z, tick]
        · simp [tick, z, show ¬ s.a ∣ i from fun d => lt (Nat.le_of_dvd (by omega) d)]
    simp only [act, Pi.add_apply, Pi.sub_apply, join, Nat.add_comm s.n s.a, delay_add]
    have now := step i
    omega

end Mask

end MatrixMortality.Reciprocal
