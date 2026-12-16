import Planar.RelayMatch

/-! # Common observation laws for the exact score and the physical reader -/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale

variable {g : Scale} {c : Clock} {s t : Cursor} {n k target l : Nat}
  {d : Int} {v b x : Rat}

theorem trace.more (seen : trace g c target s l x) (le : l ≤ n) : trace g c target s n x := by
  obtain ⟨i, cap, rest⟩ := seen
  exact ⟨i, cap.trans le, rest⟩

theorem trace.sight (pos : 0 < target) (ne : s ≠ .band .reflection)
    (h : Head c k d v b) (seen : trace g c target s n (c.Z^k*v/b)) :
    Sight (trace g c target) g c target s n k d v b := by
  obtain ⟨i, le, a, y, run, eq⟩ := seen
  exact run.sight pos le h.front h.back h.nonzero h.small (by rw [face_direct ne]; exact eq)

private theorem trace.mirror (pos : 0 < target) (h : Head c k d v b 1600 3200)
    (seen : trace g c target (.band .reflection) n (c.Z^k*v/b)) :
    Sight (trace g c target) g c target (.band .reflection) n k (-d) (-v) (b-c.Z^k*v) := by
  obtain ⟨i, le, a, y, run, eq⟩ := seen
  obtain ⟨first, last⟩ := run.low pos
  have low := low_less h.back (h.num.distant h.gap)
  refine run.sight pos le (low_neg h.front) low (neg_ne_zero.mpr h.nonzero)
    (by rw [abs_neg]; exact h.small) ?_
  change c.Z^k*(-v)/(b-c.Z^k*v) = -a/(y-a)
  refine (div_eq_div_iff (low_ne low) (low_ne (low_less last first))).mpr ?_
  linear_combination -(div_eq_div_iff (low_ne h.back) (low_ne last)).mp eq

/-- The reflected face uses the opposite sign and a new denominator. -/
theorem Sight.opening {r : Reading}
    (seen : Sight r g c target (.band .reflection) n k d v b)
    (more : ∀ {s l n x}, r s l x → l ≤ n → r s n x) :
    (beat < k ∧ r (.band .reflection) n (c.Z^(k-beat)*v/b)) ∨
    (seed g ≤ k ∧ Expose target r n k d ((v-d*b)/b)) := by
  rcases seen with ⟨t, hit, l, less, tail⟩ |
      ⟨i, small, pause, next⟩ | ⟨bad, _⟩ | ⟨bad, _⟩
  · have first : First g k d t := hit.2.2
    have cont := more tail less.le
    refine .inr ⟨first.1, ?_⟩
    rcases first.2 with ⟨far, even, j, rule, rfl⟩ | ⟨tag, ⟨a, rfl⟩ | ⟨a, rfl⟩⟩ |
        ⟨clock, rfl⟩
    · exact .inl ⟨far, even, j, rule, cont⟩
    · exact .inr (.inl ⟨tag, .inl ⟨a, cont⟩⟩)
    · exact .inr (.inl ⟨tag, .inr ⟨a, .inl cont⟩⟩)
    · exact .inr (.inr ⟨clock, cont⟩)
  · have eq : i = beat := pause.2
    subst i
    exact .inl ⟨small, next⟩
  · contradiction
  · contradiction

theorem trace.flash (g : Scale) (c : Clock) (pos : 0 < target) :
    Flash g target c (trace g c target) := by
  intro n k d v b h seen
  simpa only [Int.cast_neg, neg_mul, sub_neg_eq_add] using
    (trace.mirror pos h seen).opening trace.more

/-- A reader sees one signed pulse at a time between reflections. -/
structure Focus (g : Scale) (c : Clock) (target : Nat) (r : Reading) : Prop where
  /-- The budget is an upper bound on the continuation. -/
  more : ∀ {s l n x}, r s l x → l ≤ n → r s n x
  /-- The first pulse following inversion, including a possible finish. -/
  flash : Flash g target c r
  /-- A cursor strictly inside a segment. -/
  sight : ∀ {s n k d v b}, s ≠ .band .reflection → Head c k d v b →
    r s n (c.Z^k*v/b) → Sight r g c target s n k d v b

namespace Focus

variable {r : Reading} (a : Focus g c target r)
include a

theorem menu : Menu g c r := by
  intro n s k d v b ne h seen
  rcases a.sight (fun ht => ne (Cursor.band.inj ht)) h seen with
      ⟨t, hit, l, less, next⟩ | ⟨i, small, pause, next⟩ | ⟨bad, _⟩ | ⟨bad, _⟩
  · rcases hit.first ne with ⟨far, j, rule, rfl⟩ | ⟨pay, high, rfl, rfl⟩
    · exact .inl ⟨far, j, rule, a.more next less.le⟩
    · exact .inr (.inr ⟨pay, high, rfl, by simpa using a.more next less.le⟩)
  · have time := pause.band ne
    exact .inr (.inl ⟨i, time.1, small, time.2, next⟩)
  · contradiction
  · contradiction

private theorem pulse_only
    (spot : s = .home ∨ s = .confirm ∨ s = .refund ∨ ∃ j, s = .positive j)
    (h : Head c k d v b) (seen : r s n (c.Z^k*v/b)) :
    ∃ t, Strike g s k d t ∧ r t n ((v-d*b)/b) := by
  have ne : s ≠ .band .reflection := by
    rcases spot with rfl | rfl | rfl | ⟨_, rfl⟩ <;> simp
  rcases a.sight ne h seen with ⟨t, hit, _, lt, next⟩ |
      ⟨_, _, no, _⟩ | ⟨bad, _⟩ | ⟨bad, _⟩
  · exact ⟨t, hit, a.more next lt.le⟩
  · rcases spot with rfl | rfl | rfl | ⟨_, rfl⟩ <;> exact no.2.elim
  · rcases spot with rfl | rfl | rfl | ⟨_, rfl⟩ <;> contradiction
  · rcases spot with rfl | rfl | rfl | ⟨_, rfl⟩ <;> contradiction

private theorem passed (spot : s = .settle ∨ ∃ long, s = .arm long)
    (h : Head c k d v b) (seen : r s n (c.Z^k*v/b)) :
    ∃ i < k, Rest s i ∧ r (.band .reflection) n (c.Z^(k-i)*v/b) := by
  have ne : s ≠ .band .reflection := by rcases spot with rfl | ⟨_, rfl⟩ <;> simp
  rcases a.sight ne h seen with ⟨_, no, _⟩ | ok | ⟨bad, _⟩ | ⟨bad, _⟩
  · rcases spot with rfl | ⟨_, rfl⟩ <;> exact no.2.2.elim
  · exact ok
  · rcases spot with rfl | ⟨_, rfl⟩ <;> contradiction
  · rcases spot with rfl | ⟨_, rfl⟩ <;> contradiction

theorem lens (valid : g.Accept target) :
    Lens g target c r := by
  have eligible : Eligible g target := .inr valid
  refine ⟨a.flash, a.menu, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n k d v b h seen
    obtain ⟨_, hit, next⟩ := pulse_only a (.inl rfl) h seen
    obtain ⟨gap, rfl, rfl⟩ := hit.2.2
    exact ⟨gap, rfl, by simpa using next⟩
  · intro n j k d v b _ h seen
    rcases a.sight (by simp) h seen with ⟨_, hit, l, lt, next⟩ |
        ⟨_, _, bad, _⟩ | ⟨bad, _⟩ | ⟨eq, rfl, rfl, high⟩
    · obtain ⟨_, good, rfl, step⟩ := hit.2.2
      rw [Int.cast_neg, Int.cast_one, neg_one_mul, sub_neg_eq_add] at next
      refine ⟨good, rfl, l, lt, ?_⟩
      split at step
      · rename_i zero
        rw [if_pos zero]
        rcases step with rfl | rfl | ⟨ok, tag, rfl⟩ | rfl
        · exact .inl next
        · exact .inr (.inr (.inl next))
        · exact .inr (.inr (.inr (.inl ⟨ok, tag, next⟩)))
        · exact .inr (.inr (.inr (.inr next)))
      · rename_i some
        rw [if_neg some, ← step]
        exact next
    · exact bad.2.elim
    · contradiction
    · obtain rfl := Cursor.negative.inj eq
      exact ⟨eligible, rfl, 0, high, by rw [if_pos rfl]; exact .inr (.inl rfl)⟩
  · intro n j k d v b _ h seen
    obtain ⟨_, hit, next⟩ := pulse_only a (.inr (.inr (.inr ⟨j, rfl⟩))) h seen
    obtain ⟨_, good, rfl, rfl⟩ := hit.2.2
    exact ⟨good, rfl, by simpa using next⟩
  · intro n k d v b h seen
    obtain ⟨_, hit, next⟩ := pulse_only a (.inr (.inl rfl)) h seen
    obtain ⟨ok, tag, rfl, rfl⟩ := hit.2.2
    exact ⟨ok, tag, rfl, by simpa using next⟩
  · intro n k d v b h seen
    rcases a.sight (by simp) h seen with ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ |
        ⟨_, ok⟩ | ⟨bad, _⟩
    · exact bad.2.2.elim
    · exact bad.2.elim
    · exact ok
    · contradiction
  · intro n long k d v b h seen
    obtain ⟨i, small, pause, next⟩ := passed a (.inr ⟨long, rfl⟩) h seen
    exact ⟨i, pause.2.1, small, pause.2.2, next⟩
  · intro n k d v b h seen
    obtain ⟨_, hit, next⟩ := pulse_only a (.inr (.inr (.inl rfl))) h seen
    obtain ⟨room, rfl, rfl⟩ := hit.2.2
    exact ⟨room, rfl, by simpa using next⟩
  · intro n k d v b h seen
    obtain ⟨i, small, pause, next⟩ := passed a (.inl rfl) h seen
    exact ⟨i, pause.2.1, small, pause.2.2, next⟩

end Focus

theorem trace.lens (c : Clock) (valid : g.Accept target) :
    Lens g target c (trace g c target) := by
  have pos := (Nat.zero_le _).trans_lt (Eligible.high (g := g) (k := target) (.inr valid))
  have view : Focus g c target (trace g c target) :=
    ⟨trace.more, trace.flash g c pos, trace.sight pos⟩
  exact view.lens valid

end Planar.Relay
