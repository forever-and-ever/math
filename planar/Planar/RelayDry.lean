import Planar.RelayOverhang

/-!
# Support of all signed deviations from the bed
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

namespace Angles

variable (c : Angles g target) {p : Plan g target} {i t : ℤ}

theorem main_stop (high : 180*beat ≤ target) (u : Stripe)
    (lit : p.ink (.track u .main) i t ≠ 0) :
    c.Within p (c.atCell (.track u .main) i t) := by
  cases u with
  | signal b =>
    by_contra out
    have none := of_not_not (mt (c.stores high (.signal b) (i := i) (t := t)
      (s := .signal)) out)
    have rest := of_not_not (mt (c.late_signal high (.signal b) (i := i) (t := t)) out)
    exact lit (by rw [p.signal high,none,rest,sub_zero])
  | challenge b =>
    by_contra out
    have fst := of_not_not (mt (c.stores high (.challenge b) (i := i) (t := t)
      (s := .before)) out)
    have snd := of_not_not (mt (c.stores high (.challenge b) (i := i) (t := t)
      (s := .after)) out)
    have spare := of_not_not (mt (c.spare (.challenge b) (i := i) (t := t)) out)
    exact lit (by rw [p.challenge_ink high,fst,snd,spare,add_zero,add_zero])

theorem ink_stop (high : 180*beat ≤ target) {z : ℤ} (lit : c.lay p.ink z ≠ 0) :
    c.Within p z := by
  obtain ⟨a,i,t,hi,rfl,hit⟩ := c.recover lit
  by_cases fired : c.lay p.grid.splash (c.atCell a i t) = 0
  · rw [c.read _ _ hi] at fired
    have slow : p.slow a i t ≠ 0 := fun off => hit (by rw [Plan.ink,fired,off,add_zero])
    cases a with
    | test | button => exact (slow rfl).elim
    | track u d =>
      cases d with
      | main => exact c.main_stop high u hit
      | high s =>
        cases u with
        | signal b => exact c.chirp_stop high b (s := s) (i := i) (t := t) slow
        | challenge b => exact c.streak_stop high b hi (s := s) (t := t) slow
      | _ => cases u <;> exact (slow rfl).elim
  · exact c.splash_stop high fired

end Angles

end

end Planar.Relay
