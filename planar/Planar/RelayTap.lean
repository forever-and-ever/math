import Planar.RelayChallenge

/-!
# One primary output per signed unit

Copies of an integer coefficient use separate source pairs. Even
the two tracks of a simultaneous signal are separate. Each timing
choice has been made before the slots are placed within the frame.
-/

namespace Planar.Relay
open Shuttle.Scale
open Shuttle (Scale)
open MatrixMortality.HeptagonalRelay (Packet)

/-- Index one signed unit of a correction. -/
abbrev Fragment (a : Packet) (s : Packet.Track) :=
  (i : Fin (a.correction s).length) × Fin ((a.correction s).get i).2.natAbs

/-- The two signal tracks and the two challenges. -/
inductive Stripe
  | signal (right : Bool)
  | challenge (right : Bool)
  deriving Fintype, DecidableEq

/-- One correction on one track, or one half of an impulse on
one challenge. For the latter use the booleans (closing, second, right). -/
abbrev Tap := ((a : Packet) × (s : Packet.Track) × Fragment a s × Bool) ⊕
  (Bool × Bool × Bool)

/-- Request the start or the forecast of the end. -/
def warning (closing : Bool) : Trigger := if closing then .close else .wake

namespace Tap

/-- Delivery instructions in whole frames and column phases. -/
structure Aim (g : Scale) (target : ℕ) where
  /-- Signal or challenge copy to receive the tap. -/
  rail : Stripe
  /-- Unit contribution on this track. -/
  sign : ℤ
  /-- Shift in units of the column phase. -/
  column : ℤ
  /-- Frame of delivery relative to activation. -/
  delay : ℤ
  /-- The records that activate the source. -/
  driver : Driver g target

/-- Signs of the two parts of a unit impulse. -/
def sign (second : Bool) : ℤ := if second then -1 else 1

/-- The delivery specification of each physical tap. -/
def aim (g : Scale) (target : ℕ) : Tap → Aim g target
  | .inl ⟨a,s,⟨i,_⟩,right⟩ =>
    let e := (a.correction s).get i
    let rail := if s = .signal then Stripe.signal right else Stripe.challenge right
    ⟨rail,e.2.sign,e.1,Pace.shift a,Plan.feed (.event a) (Pace.credit a s e.1)⟩
  | .inr (closing,second,right) =>
    let t := warning closing
    ⟨.challenge right,sign closing * sign second,t.column second,t.delay,t.driver second⟩

variable {g : Scale} {target : ℕ} {p : Plan g target} {t : ℤ}

theorem ready (g : Scale) (target : ℕ) (x : Tap) :
    let w := aim g target x
    (w.sign = 1 ∨ w.sign = -1) ∧ -64 ≤ w.column ∧ w.column ≤ 97 ∧
    w.delay ≤ Pace.late ∧
    (Pace.early ≤ w.delay ∨ w.delay = 0 ∧ ∃ b, w.rail = .challenge b) := by
  rcases x with ⟨a,s,⟨i,j⟩,right⟩ | ⟨closing,second,right⟩
  · let e := (a.correction s).get i
    have ok : (e.1,e.2) ∈ a.correction s := List.get_mem ..
    have room := Pace.columns ok
    have pos : 0 < e.2.natAbs := Nat.zero_lt_of_lt j.isLt
    have signBit : e.2.sign = 1 ∨ e.2.sign = -1 := by
      rcases lt_or_gt_of_ne (show e.2 ≠ 0 by omega) with lt|gt
      · exact .inr (Int.sign_eq_neg_one_of_neg lt)
      · exact .inl (Int.sign_eq_one_of_pos gt)
    have range : -64 ≤ e.1 ∧ e.1 ≤ 97 := by rcases room with l|h <;> omega
    have pace := Pace.shift_bounds a
    exact ⟨signBit,range.1,range.2,pace.2,.inl pace.1⟩
  · have gap := Pace.order
    cases closing <;> cases second <;>
      simp [aim,warning,Trigger.column,Trigger.front,Trigger.delay,sign] <;> omega

theorem correction (high : 180*beat ≤ target) (a : Packet) (s : Packet.Track)
    (e : Fragment a s) (b : Bool) :
    let i := ((a.correction s).get e.1).1
    p.Sends (aim g target (.inl ⟨a,s,e,b⟩)).driver t ↔
      p.On (.event a) (t+Pace.credit a s i) := by
  obtain ⟨i,j⟩ := e
  exact (Pace.route high (List.get_mem (a.correction s) i)).correct high

theorem impulse (high : 180*beat ≤ target) (closing second right : Bool) :
    p.Sends (aim g target (.inr (closing,second,right))).driver t ↔
      Trigger.On p (warning closing) (t+(warning closing).phase second) :=
  Trigger.correct high

end Tap

end Planar.Relay
