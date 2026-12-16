import Planar.RelayExpense

/-!
# Legal suffixes beginning partway through a gap

The elapsed clock is an offset from the preceding pulse. Every
constructor pays one tick. The legal suffix language therefore has
a derivative for each new pulse digit.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge

/-- Single-tick unrolling of a phrase, indexed by elapsed and
remaining time. -/
inductive Verse (m : Rig) (g : Scale) (target : ℕ) : Cursor → ℕ → ℕ → ℚ → Prop where
  | last {s n d later} (ord : Order g target s (n+1) d later) :
      Verse m g target s n 1 (m.Z*(d+forecast m.clock later))
  | wait {s n k v} (tail : Verse m g target s (n+1) k v) :
      Verse m g target s n (k+1) (m.Z*v)
  | read {s n d t k v} (hit : Strike g s (n+1) d t) (ne : t ≠ .band .reflection)
      (tail : Verse m g target t 0 k v) :
      Verse m g target s n (k+1) (m.Z*(d+v))

variable {m : Rig} {g : Scale} {target n i k : ℕ} {s : Cursor} {v : ℚ}

theorem Verse.pos (plan : Verse m g target s n k v) : 0 < k := by
  cases plan <;> exact Nat.succ_pos _

theorem Verse.sync (plan : Verse m g target s n k v)
    (same : stamp g target n = stamp g target i) : Verse m g target s i k v := by
  induction plan generalizing i with
  | last ord => exact .last (stamp.order (stamp.next same) ord)
  | wait _ ih => exact .wait (ih (stamp.next same))
  | read hit ne tail _ => exact .read ((stamp.strike (stamp.next same)).mp hit) ne tail

theorem Verse.phrase (plan : Verse m g target s n k v) :
    Phrase g m.clock target s (n+k) (m.Z^n*v) := by
  induction plan with
  | last ord =>
    rw [← mul_assoc,← pow_succ]
    exact .last ord
  | @wait s n k v _ ih =>
    rw [show n+(k+1) = n+1+k by omega,← mul_assoc,← pow_succ]
    exact ih
  | @read s n d t k v hit ne _ ih =>
    rw [zero_add,pow_zero,one_mul] at ih
    rw [show n+(k+1) = n+1+k by omega,← mul_assoc,← pow_succ]
    exact .read hit ne ih

end Planar.Relay
