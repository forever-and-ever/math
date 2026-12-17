import Planar.RelayHarvest

/-!
# The digit and cell scales
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

open MatrixMortality.HeptagonalRelay

/-- Every occupied offset is the centre of a 256-digit cell. -/
def stride : ℕ := 256

/-- A signed location in digits. -/
def digitAt (z : ℤ) := (stride:ℤ)*z

/-- Radix of a physical cell. -/
def Rig.block (m : Rig) := m.r^stride

theorem Rig.block_ne (m : Rig) : m.block ≠ 0 := pow_ne_zero _ m.r_ne

theorem Rig.block_at (m : Rig) (z : ℤ) : m.block^z = m.r^(digitAt z) := by
  rw [digitAt,zpow_mul,zpow_natCast,block]

/-- Match the geometry, independently of the tap and background accounts. -/
structure Mounted (c : Angles g target) (m : Rig) : Prop where
  frame : (m.plate.frame:ℤ) = digitAt c.width
  pitch : (m.plate.pitch:ℤ) = digitAt c.pitch
  echo : (m.plate.echo:ℤ) = digitAt c.echo
  left : (m.plate.left:ℤ) = digitAt (c.query false)
  right : (m.plate.right:ℤ) = digitAt (c.query true)
  lag : (m.plate.lag:ℤ) = digitAt c.lag

namespace Mounted

variable {m : Rig} {c : Angles g target} (a : Mounted c m)

include a

theorem horizontal : m.block^c.pitch = m.plate.x := by
  rw [m.block_at,← a.pitch,zpow_natCast]
  rfl

theorem vertical : m.block^c.width = m.r^m.plate.frame := by
  rw [m.block_at,← a.frame,zpow_natCast]

theorem time (n : ℕ) : m.block^((n:ℤ)*c.width) = m.r^(m.plate.frame*n) := by
  rw [mul_comm (n:ℤ),zpow_mul,a.vertical,zpow_natCast,pow_mul]

theorem retreat : m.block^(-(Pace.H*c.width)) = Convoy.advance m := by
  rw [zpow_neg,Pace.H,a.time,spanBeat,Convoy.advance,← m.period]
  rw [show m.plate.frame*(2*beat) = 2*m.plate.frame*beat by ring]

theorem high : m.block^c.lag = m.r^m.plate.lag := by
  rw [m.block_at,← a.lag,zpow_natCast]

theorem twins : (∑ b, m.block^(c.stripe (.signal b))) = m.plate.twin := by
  have atZero : c.stripe (.signal false) = 0 := by simp [Angles.stripe]
  rw [Fintype.sum_bool,atZero,zpow_zero,← Angles.echo,m.block_at,← a.echo,
    zpow_natCast,add_comm]
  rfl

theorem queries : (∑ b, m.block^(c.stripe (.challenge b))) = -m.plate.challenge := by
  rw [Fintype.sum_bool,← Angles.query,← Angles.query,m.block_at,m.block_at,
    ← a.right,← a.left,zpow_natCast,zpow_natCast,Plate.challenge,Rig.r]
  ring

theorem delay (s : Site g target) (u : ℤ) :
    m.block^(c.socket s 0 u + c.lag) = m.block^(c.socket s 0 u)*m.r^m.plate.lag := by
  rw [zpow_add₀ m.block_ne,a.high]

end Mounted

end

end Planar.Relay
