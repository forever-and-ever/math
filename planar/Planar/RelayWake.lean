import Planar.RelayScatter

/-!
# Uncancelled challenge impulses and the end column
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

namespace Plan

variable (p : Plan g target)

/-- The two terms not covered by a packet or an ordinary train:
the actual end pin and the initial challenge subtraction. -/
def headwind (i t : ℤ) :=
  lamp (i = 0 ∧ Trigger.EndPin p t) - lamp (i = 0 ∧ t = 0)

theorem headwind_zero (t : ℤ) :
    p.headwind 0 t = p.grid none 0 t - lamp (t = 0) := by
  simp [headwind,grid,pin_zero]

/-- The two spare columns of the challenge. -/
def spill (i t : ℤ) :=
  lamp (i = -7 ∧ Trigger.On p .close (t-i*Pace.J)) -
    lamp (i = 7 ∧ Trigger.On p .wake (t-i*Pace.J))

theorem toll (high : 180*beat ≤ target) (b : Bool) (i t : ℤ) :
    p.grid.toll b i t + p.headwind i t = p.spill i t := by
  have tie := (p.checked high t).tied
  have follows : p.grid.Follows p t := fun _ _ _ _ => rfl
  rw [Grid.toll_eq follows tie]
  by_cases zero : i = 0
  · subst i
    have good := p.challenge high t
    rw [Grid.check] at good
    rw [headwind_zero]
    have empty : p.spill 0 t = 0 := by simp [spill,lamp]
    rw [empty]
    omega
  · have off : p.headwind i t = 0 := by simp [headwind,lamp,zero]
    rw [off,add_zero,p.impulse high,p.impulse high,lamp.dark zero,spill,
      show Trigger.wake.spare = 7 from rfl,show Trigger.close.spare = -7 from rfl,
      lamp.select,lamp.select]
    ring

theorem stash_range {i t : ℤ} {s : Packet.Track} (lit : p.stash s i t ≠ 0)
    (high : 180*beat ≤ target) :
    ((34 ≤ i ∧ i ≤ 103) ∨ (-64 ≤ i ∧ i ≤ -16)) ∧
      1 ≤ t ∧ t+2 ≤ p.extent := by
  rw [stash_eq,ne_eq,lamp.zero] at lit
  obtain ⟨a,r,mem,hit,rfl⟩ := not_not.mp lit
  have call : p.On (.event a) r := ⟨r,rfl,hit⟩
  exact ⟨(Pace.storage mem).imp And.right And.right,(Pace.window high call).store mem⟩

theorem stash_empty {i : ℤ} (small : -15 ≤ i ∧ i ≤ 33) (s : Packet.Track) (t : ℤ) :
    p.stash s i t = 0 := by
  rw [stash_eq,lamp.zero]
  rintro ⟨_,_,mem,_,_⟩
  rcases Pace.storage mem with up|down <;> omega

end Plan

namespace Grid

variable {p : Plan g target} {t : ℤ} {x : Grid g target}

/-- After the private tests, the provisional impulses and end pin
supply exactly the difference between the two challenge readings. -/
theorem challenge_delta (high : 180*beat ≤ target) (past : x.Follows p t)
    (tied : x.Tied t) (b : Bool) :
    x.spray (.track (.challenge b) .main) 0 t -
      p.grid.spray (.track (.challenge b) .main) 0 t = x.check t := by
  have follows : p.grid.Follows p t := fun _ _ _ _ => rfl
  have legal := p.challenge high t
  rw [Grid.check] at legal
  rw [spray_challenge,spray_challenge,main_challenge,main_challenge,tax_prior past,
    toll_eq past tied,toll_eq follows (p.checked high t).tied,check]
  omega

theorem signal_prior (past : x.Follows p t) (b : Bool) (i : ℤ) :
    x.spray (.track (.signal b) .main) i t = p.grid.spray (.track (.signal b) .main) i t := by
  rw [spray_signal,spray_signal,main_signal,main_signal,tax_prior past]

theorem high_signal (s : Slot g target) (b : Bool) (i t : ℤ) :
    x.spray (.track (.signal b) (.high s)) i t = 0 := by
  rw [spray_signal,Grid.high,deflect_signal]

end Grid

end

end Planar.Relay
