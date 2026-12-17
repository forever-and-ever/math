import Planar.RelayLaunchpad

/-!
# The arithmetic position carried at a port
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)
open MatrixMortality ReturnHinge

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

open Beam

namespace Plan

/-- Confirmed regular digits; the gate digit and the odd finish
adjustment are never included in a saved port. -/
def credit (m : Rig) (i : ℕ) : Plan g target → ℚ
  | .line r _ => r.tally m i
  | _ => 0

/-- Coordinate still open to the next digit. -/
def unpaid (m : Rig) (i : ℕ) (p : Plan g target) : Beam :=
  ⟨p.credit m i,m.Z^i⟩

/-- The attempted next digit d followed by an open suffix. -/
def tried (m : Rig) (i : ℕ) (d : ℤ) (p : Plan g target) : Beam :=
  ⟨p.credit m i + m.Z^(i+1)*d,m.Z^(i+2)⟩

end Plan

/-- A position before tick i, counting from zero. A launch plan
mistakenly chosen here is viable only until the launch comparison. -/
inductive Standing : Plan g target → ℕ → Cursor → ℕ → Prop
  | line {r : Reel} {v : Booked g target r} {i : ℕ} {s : Cursor} {n : ℕ}
      (bound : i ≤ r.last) (cursor : (r.note i).At g target s n) :
      Standing (.line r v) i s n
  | terminal {i : ℕ} (bound : i < target) :
      Standing .finish i (.band .reflection) i
  | mistaken {i : ℕ} (early : (2*i:ℕ) < Pace.J) :
      Standing .launch i (.band .reflection) i

variable {m : Rig} {p : Plan g target} {i n : ℕ} {s : Cursor}

theorem Standing.start (high : 180*beat ≤ target) (p : Plan g target) :
    Standing p 0 (.band .reflection) 0 := by
  cases p with
  | line r v => exact .line (Nat.zero_le _) v.start
  | finish => exact .terminal (by have := Shuttle.Scale.beat_pos; omega)
  | launch => exact .mistaken (by have := Pace.positive; omega)

theorem Standing.room (h : Standing p i s n) : 2*i+1 < p.extent := by
  cases h with
  | line bound => rw [Plan.extent,instant]; omega
  | terminal bound => rw [Plan.extent]; omega
  | mistaken early =>
    rw [Plan.extent]
    have := Pace.order
    unfold Pace.H at this
    omega

theorem Plan.tried_zero (m : Rig) (d : ℤ) (p : Plan g target) :
    p.tried m 0 d = ⟨m.Z*d,m.Z*m.Z⟩ := by
  cases p <;> simp [tried,credit,Reel.tally_zero,pow_two]

theorem Plan.tried_eq (m : Rig) (i : ℕ) (d : ℤ) (p : Plan g target) :
    p.tried m i d = (p.unpaid m i).apply ⟨m.Z*d,m.Z*m.Z⟩ := by
  rw [tried,unpaid,Beam.apply,Beam.eval,pow_succ,pow_succ _ (i+1)]
  congr 1 <;> ring

theorem Plan.tried_rate (p : Plan g target) (m : Rig) (d : ℤ)
    {k i : ℕ} (le : k ≤ 2*(i+2)) :
    Behind m 100000 (m.plate.frame*k:ℕ) (p.tried m i d).rate :=
  (m.ticks le).relax (by norm_num)

end

end Planar.Relay
