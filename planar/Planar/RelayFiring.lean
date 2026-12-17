import Planar.RelayPlan

/-!
# Timing of the event anchors

Before and after challenge responses can share a storage column,
but not an absolute position. This uses separation by a strict beat,
not separation between all events: the last two terminal packets
are only one frame apart.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge HeptagonalRelay

/-- The side of the cutoff determines the set of columns available. -/
def Opening : Packet → Bool
  | .start | .earlyPlus | .earlyMinus => true
  | _ => false

namespace Plan

variable {g : Scale} {target t u : ℕ} {p : Plan g target} {a b : Packet}

theorem active (high : 180*beat ≤ target) (h : (t,a) ∈ p.cues) : p.Long := by
  rcases p.split high with long | short
  · exact long
  · simp [short.2] at h

/-- All non-launch events start at or after the first allowed gap.
The largest permitted anticipation is used only at launch. -/
theorem timing (high : 180*beat ≤ target) (h : (t,a) ∈ p.cues) :
    (a = .start ∧ t = 0 ∨ a ≠ .start ∧ 2*seed g ≤ t) ∧
    t ≤ p.extent + 2*seed g ∧ (Opening a = true ↔ t < 72*spanBeat) := by
  have size : spanBeat = 2*beat := rfl
  have pos := beat_pos
  have lo := seed_high g
  have hi := seed_small g
  cases p with
  | launch | finish =>
    simp only [cues,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨eq,rfl⟩|⟨eq,rfl⟩ <;> rw [extent] <;> simp [Opening] <;> omega
  | line r ok =>
    rw [extent]
    rcases regular.mp h with ⟨i,cap,nz,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    · have near := ok.first high cap nz
      simp only [instant,predict]
      split <;> split <;> simp [Opening] <;> omega
    · have line := (active high h)
      rw [Long,extent] at line
      simp [Opening]
      omega

theorem apart (high : 180*beat ≤ target) (left : (t,a) ∈ p.cues) (right : (u,b) ∈ p.cues) :
    t + spanBeat ≠ u := by
  have pos := beat_pos
  have lo := seed_high g
  have size : spanBeat = 2*beat := rfl
  cases p with
  | launch | finish =>
    simp only [cues,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at left right
    rcases left with ⟨e,_⟩|⟨e,_⟩ <;> rcases right with ⟨f,_⟩|⟨f,_⟩ <;> omega
  | line r ok =>
    rcases regular.mp left with ⟨i,hi,nz,rfl,_⟩ | ⟨_,rfl,_⟩ <;>
      rcases regular.mp right with ⟨j,hj,next,rfl,_⟩ | ⟨later,rfl,_⟩
    · unfold instant
      intro eq
      have gap := ok.gap high (i := i) (by omega) hj nz next
      omega
    · have gap := ok.gap_later high hi nz later
      unfold instant
      omega
    · unfold instant
      omega
    · omega

/-- Uniqueness of both challenge anchors after shifting the early
contribution one beat to the left. -/
theorem anchor (high : 180*beat ≤ target) (left : (t,a) ∈ p.cues) (right : (u,b) ∈ p.cues)
    {i j : Bool}
    (same : (t:ℤ)-(if i then (spanBeat:ℤ) else 0) = (u:ℤ)-(if j then (spanBeat:ℤ) else 0)) :
    t = u ∧ a = b ∧ i = j := by
  have up := apart high left right
  have down := apart high right left
  have eq : t = u ∧ i = j := by
    cases i <;> cases j <;> simp only [if_true,Bool.false_eq_true,if_false] at same
    · exact ⟨by omega,rfl⟩
    · omega
    · omega
    · exact ⟨by omega,rfl⟩
  obtain ⟨rfl,rfl⟩ := eq
  exact ⟨rfl,unique left right,rfl⟩

theorem firstOnly :
    (0,.start) ∈ p.cues ↔ p = .launch := by
  cases p with
  | launch => simp [cues]
  | finish => simp [cues]
  | line r ok =>
    refine ⟨fun mem => ?_,fun bad => nomatch bad⟩
    rcases regular.mp mem with ⟨i,_,_,eq,_⟩ | ⟨_,eq,_⟩ <;> unfold instant at eq <;> omega

end Plan

end Planar.Relay
