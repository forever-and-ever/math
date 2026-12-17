import Planar.RelayImpulse

/-!
# The challenge impedes every attempted restart

In a legal plan the zero pin fires only one beat before the end.
In the converse its value is unknown. A signed equality and one
exclusion determine it even in the silent part of a long plan.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge HeptagonalRelay

namespace Trigger

variable {g : Scale} {target : ℕ} {p : Plan g target}
  {t u : ℤ} {v : Post}

/-- The actual firing required of the special pin. This time is
defined for both the short and the long plans. -/
def EndPin (p : Plan g target) (t : ℤ) := t + Pace.H = p.extent

theorem wake_iff : On p .wake t ↔ p.Long ∧ t = 0 := by
  constructor
  · rintro ⟨s,prescribed,atCall⟩
    cases s <;> simp [takes] at prescribed
    simpa [Plan.On,anchor] using atCall
  · exact fun h => ⟨.begin,trivial,by simpa [Plan.On,anchor] using h⟩

theorem close_iff : On p .close t ↔ p.Long ∧ EndPin p t := by
  constructor
  · rintro ⟨s,prescribed,atCall⟩
    cases s <;> simp [takes] at prescribed
    simpa [Plan.On,anchor,EndPin] using atCall
  · exact fun h => ⟨.closing,trivial,by simpa [Plan.On,anchor,EndPin] using h⟩

theorem report_iff : On p (.report v) t ↔ ∃ (a : Packet) (i : ℕ),
    (v:ℤ) ∈ a.pins ∧ (i,a) ∈ p.cues ∧ t = i + Pace.place v := by
  constructor
  · rintro ⟨s,prescribed,atCall⟩
    cases s with
    | begin | closing => contradiction
    | event a =>
      obtain ⟨i,eq,mem⟩ := atCall
      rw [anchor] at eq
      exact ⟨a,i,prescribed,mem,by omega⟩
  · rintro ⟨a,i,hit,mem,eq⟩
    exact ⟨.event a,hit,i,by rw [anchor]; omega,mem⟩

theorem post_unique {a b : Packet} {i j : ℕ} (aHit : (i,a) ∈ p.cues)
    (bHit : (j,b) ∈ p.cues) (same : i+Pace.place v = j+Pace.place v) :
    i = j ∧ a = b := by
  have eq : i = j := by omega
  subst j
  exact ⟨rfl,Plan.unique aHit bHit⟩

theorem pin_range (high : 180*beat ≤ target) (fire : On p (.report v) t) :
    0 ≤ t ∧ t+Pace.H+100 ≤ p.extent := by
  obtain ⟨a,i,hit,mem,rfl⟩ := report_iff.mp fire
  have call : p.On (.event a) i := ⟨i,rfl,mem⟩
  exact (Pace.window high call).pin hit

theorem end_range (high : 180*beat ≤ target) (last : EndPin p t) :
    0 ≤ t ∧ t < p.extent := by
  have pos := Pace.high
  have h : Pace.H ≤ p.extent := Int.ofNat_le.mpr (p.floor high)
  unfold EndPin at last
  omega

theorem seal_pos (closeAt : On p .close t) : 0 < t := by
  obtain ⟨long,eq⟩ := close_iff.mp closeAt
  have pos := Pace.high
  unfold EndPin at eq
  unfold Plan.Long at long
  unfold Pace.H at pos eq
  omega

theorem exclusive (wakeAt : On p .wake t) (closeAt : On p .close t) : False :=
  (seal_pos closeAt).ne' (wake_iff.mp wakeAt).2

/-- A pair of opposite bit tests is an equality. -/
theorem equal {x : ℤ} (low : x = 0 ∨ x = 1) (high : 1+x = 0 ∨ 1+x = 1) : x = 0 := by
  omega

open Classical in
/-- The integer sum in a challenge. -/
noncomputable def test (pin start fore : Prop) (t : ℤ) : ℤ :=
  (if pin then 1 else 0) + (if start then 1 else 0) -
    (if fore then 1 else 0) - (if t = 0 then 1 else 0)

theorem settle (p : Plan g target) (t : ℤ) (high : 180*beat ≤ target) :
    test (EndPin p t) (On p .wake t) (On p .close t) t = 0 := by
  classical
  rw [wake_iff,close_iff]
  by_cases zero : t = 0
  · have off : ¬On p .close t := fun h => (seal_pos h).ne' zero
    rw [close_iff] at off
    rcases p.split high with long | short
    · simp [test,long,zero]
    · have atEnd : EndPin p t := by rw [EndPin,zero,zero_add,short.1]; rfl
      have no : ¬p.Long := fun h => off ⟨h,atEnd⟩
      simp only [test,if_pos atEnd,if_pos zero,if_neg (not_and_of_not_left _ no)]
      decide
  · by_cases atEnd : EndPin p t
    · have long : p.Long := (p.split high).resolve_right fun short => by
        rw [EndPin,short.1,Pace.H] at atEnd
        omega
      simp [test,zero,atEnd,long]
    · simp [test,zero,atEnd]

end Trigger

end Planar.Relay
