import Planar.RelayScrutiny

/-!
# Measuring remainders in whole frames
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

namespace Rig

variable (m : Rig)

/-- Advance n frames in the physical clock. -/
def waitFor (n : ℕ) := m.r^(m.plate.frame*n)

theorem pair_time (i : ℕ) : m.waitFor (2*i) = m.Z^i := by
  rw [waitFor,show m.plate.frame*(2*i) = 2*m.plate.frame*i by ring,m.period]

theorem wait_add (i j : ℕ) : m.waitFor (i+j) = m.waitFor i*m.waitFor j := by
  rw [waitFor,waitFor,waitFor,mul_add,pow_add]

theorem waits {n k : ℕ} (le : n ≤ k) :
    Behind m 1 (m.plate.frame*n:ℕ) (m.waitFor k) :=
  (Behind.power m _).early (Int.ofNat_le.mpr (Nat.mul_le_mul_left _ le))

theorem ticks {n k : ℕ} (le : n ≤ 2*k) :
    Behind m 1 (m.plate.frame*n:ℕ) (m.Z^k) := by
  rw [← m.pair_time]
  exact m.waits le

theorem clock_cost : Meter m.place (1/2) m.Z := by
  refine ⟨?_,m.tick.rapid.trans (by norm_num)⟩
  rw [Rig.Z,m.tick.period]
  exact m.place.ring.pow_mem (m.place.ring.pow_mem m.place.small _) _

theorem ahead_cost (later : Bool) : Meter m.place 1 (forecast m.clock later) := by
  rw [forecast]
  split
  · exact (m.clock_cost.relax (by norm_num : (1:ℚ)/2 ≤ 1)).power _
  · exact Meter.zero.relax (by norm_num)

theorem end_cost : Meter m.place 3 (1-m.dial.edge) := by
  refine ⟨m.place.ring.sub_mem m.place.ring.one_mem m.fit.edgeAt.integral,?_⟩
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp m.fit.edge])

theorem onset_cost : Meter m.place 1 (1+m.dial.edge) := by
  rw [add_comm]
  exact ⟨m.place.ring.add_mem m.fit.edgeAt.integral m.place.ring.one_mem,
    m.fit.edge.trans (by norm_num)⟩

end Rig

theorem slip {m : Rig} {b a : ℚ} {n k : ℕ}
    (d : Behind m b (m.plate.frame*k:ℕ) a) (le : n ≤ k) :
    Behind m b (m.plate.frame*n:ℕ) a :=
  d.early (Int.ofNat_le.mpr (Nat.mul_le_mul_left _ le))

theorem offset_cost {m : Rig} {b a : ℚ} {i n : ℕ}
    (h : Meter m.place b a) (le : n ≤ 2*i) :
    Behind m b (m.plate.frame*n:ℕ) (m.Z^i*a) :=
  ((m.ticks le).times h).relax (by simp)

end

end Planar.Relay
