import Planar.RelayReel

/-!
# Separation of all predicted pulses

The anticipated pulse lies outside the visible ticks, but still
satisfies the same separation from any earlier pulse.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge

namespace Booked

variable {g : Scale} {target i j n : ℕ} {r : Reel} {s : Cursor}
  (p : Booked g target r) (high : 180*beat ≤ target)
include p high

private theorem strike (hi : i ≤ r.last) (atTime : (r.note i).At g target s n)
    (nz : (r.note i).digit ≠ 0) : seed g ≤ n+1 := by
  rcases hi.eq_or_lt with rfl | lt
  · have terminal := p.close atTime
    have clear := terminal.separated high (.inl nz)
    have no : r.later = false := Bool.eq_false_iff.mpr fun h => nz (terminal.sign.2 h)
    simpa [no] using clear
  · obtain ⟨_,_,hit,_⟩ := (p.next i lt).loud atTime nz
    exact hit.separated

/-- The time to any specified pulse, including any intermediate pulses. -/
theorem lead (lo : i ≤ j) (hi : j ≤ r.last) (atTime : (r.note i).At g target s n)
    (pulse : (r.note j).digit ≠ 0) : seed g ≤ n+(j+1-i) := by
  induction lo using Nat.decreasingInduction generalizing s n with
  | self =>
    have space := p.strike high hi atTime pulse
    omega
  | of_succ i lt ih =>
    by_cases z : (r.note i).digit = 0
    · have next := (p.next i (lt.trans_le hi)).quiet atTime z
      have gap := ih next
      omega
    · have gap := p.strike high (Nat.le_of_succ_le (lt.trans_le hi)) atTime z
      omega

theorem anticipate (hi : i ≤ r.last) (atTime : (r.note i).At g target s n)
    (later : r.later = true) : seed g ≤ n+(r.last+1-i)+beat := by
  induction hi using Nat.decreasingInduction generalizing s n with
  | self =>
    have gap := (p.close atTime).separated high (.inr later)
    rw [if_pos later] at gap
    omega
  | of_succ i lt ih =>
    by_cases z : (r.note i).digit = 0
    · have gap := ih ((p.next i lt).quiet atTime z)
      omega
    · have gap := p.strike high (Nat.le_of_succ_le lt) atTime z
      omega

theorem first (hi : j ≤ r.last) (pulse : (r.note j).digit ≠ 0) : seed g ≤ j+1 := by
  simpa using p.lead high (Nat.zero_le _) hi p.start pulse

theorem gap (lt : i < j) (hi : j ≤ r.last)
    (pulse : (r.note i).digit ≠ 0) (another : (r.note j).digit ≠ 0) :
    i+seed g ≤ j := by
  have step := p.next i (lt.trans_le hi)
  obtain ⟨_,_,_,next⟩ := step.loud (Note.At.refl ..) pulse
  have space := p.lead high lt hi next another
  omega

theorem gap_later (hi : i ≤ r.last)
    (pulse : (r.note i).digit ≠ 0) (later : r.later = true) :
    i+seed g ≤ r.last+beat := by
  rcases hi.eq_or_lt with rfl | lt
  · exact (pulse (p.last.sign.2 later)).elim
  · obtain ⟨_,_,_,next⟩ := (p.next i lt).loud (Note.At.refl ..) pulse
    have space := p.anticipate high (Nat.succ_le_of_lt lt) next later
    omega

end Booked

end Planar.Relay
