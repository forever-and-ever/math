import Planar.RelayBill

/-!
# The net effect of all the firings in a segment

Debit the two early positive challenge taps together with the high
response. The remaining fast taps include all correction trains and
their off-target effects. A complete packet leaves just its prescribed
pulse, marker bits and the difference between storage and correction.
-/

namespace Planar.Relay
open Shuttle Shuttle.Scale MatrixMortality ReturnHinge HeptagonalRelay

/-- The anchor is the arrival of the marker plus one. For a packet
it is the event time; for an ordinary train it includes the slot phase. -/
inductive Convoy
  | train (t : ℤ)
  | event (t : ℤ) (p : Packet)

namespace Convoy

/-- Pull the early challenges one beat to the left. -/
def advance (m : Rig) := (m.Z^beat)⁻¹

/-- The part of the fast taps not used for the early challenges. -/
def quick (m : Rig) :=
  m.plate.taps + m.r^m.plate.lag*advance m*m.plate.challenge

/-- Actual activation polynomial of a group of pins. -/
def load (m : Rig) (t : ℤ) (l : List ℤ) :=
  (l.map fun i => m.r^(t+i*m.plate.pitch-m.plate.lag)).sum

/-- Activation polynomial for a whole event or ordinary train. -/
def cost (m : Rig) : Convoy → ℚ
  | .train t => load m t [0,1,2,3,4,5,6]
  | .event t p => load m t p.pins

/-- Prediction in the pulse chart. Ordinary trains contribute none. -/
def signal (m : Rig) : Convoy → ℚ
  | .train _ => 0
  | .event t p => m.r^t * Packet.pulse m.dial.edge p

/-- Storage fields less the assigned fast correction taps. -/
def excess (m : Rig) (p : Packet) (s : Packet.Track) :=
  p.stored s m.plate.x - p.pay s m.plate.x

/-- All marker and challenge terms of a train before cancellation. -/
def mark (m : Rig) := m.r⁻¹ + (1-advance m)*m.plate.challenge

/-- The remaining signed digit polynomial. No wheel denominator
or prescribed pulse appears in it. -/
def residue (m : Rig) : Convoy → ℚ
  | .train t => m.r^t*(wheel m.plate.x*mark m + m.plate.twin*value m.plate.x N)
  | .event t p => m.r^t*(value m.plate.x (ones p.pins)*m.r⁻¹ -
      m.plate.challenge*(advance m*excess m p .before + excess m p .after) +
      m.plate.twin*excess m p .signal)

variable {m : Rig} {T : ℕ}

theorem elevated (m : Rig) (t : ℤ) (pins : List ℤ) :
    load m t pins*m.r^m.plate.lag = m.r^t*value m.plate.x (ones pins) := by
  induction pins with
  | nil => simp [load,ones,value]
  | cons i l ih =>
    have eq : m.r^(t+i*m.plate.pitch-m.plate.lag)*m.r^m.plate.lag =
        m.r^t*m.plate.x^i := by
      rw [← zpow_natCast m.r m.plate.lag,← zpow_add₀ m.r_ne,sub_add_cancel,
        zpow_add₀ m.r_ne,mul_comm i,zpow_mul,zpow_natCast]
      rfl
    rw [load,List.map_cons,List.sum_cons,← load,add_mul,eq,ih]
    simp only [ones,List.map_cons,value,Int.cast_one,mul_one,mul_add]

theorem discharge (m : Rig) (t : ℤ) (pins : List ℤ) :
    load m t pins * (m.dial.mask - quick m) = m.plate.fire t pins -
      m.r^t * value m.plate.x (ones pins)*advance m*m.plate.challenge := by
  have full : load m t pins*(m.dial.mask-m.plate.taps) = m.plate.fire t pins := by
    induction pins with
    | nil => simp [load,Plate.fire]
    | cons i l ih =>
      rw [load,List.map_cons,List.sum_cons,← load,add_mul,ih,Plate.fire,
        Plate.fire,List.map_cons,List.sum_cons]
      rfl
  rw [← full,← elevated,quick]
  ring

variable (ready : m.plate.Ready m.place T) (quiet : Quiet m.q (Plate.fee T))
include ready quiet

theorem clears (c : Convoy) :
    cost m c*(m.dial.mask-quick m) = residue m c+m.dial.gain*signal m c := by
  cases c with
  | train t =>
    rw [cost,residue,signal,discharge,ready.train_eq quiet,
      show ones [0,1,2,3,4,5,6] = D from rfl,HeptagonalRelay.train,mark,Plate.notch]
    rw [Rig.r]
    ring
  | event t p =>
    have hx := Plate.Ready.shift_ne m.plate quiet
    have before : excess m p .before = value m.plate.x (ones p.pins) :=
      sub_eq_iff_eq_add.mpr (p.front hx).symm
    have after : excess m p .after = -value m.plate.x (ones p.pins) :=
      sub_eq_iff_eq_add.mpr (p.back hx).symm
    have paid := ready.packet quiet t p
    rw [Plate.notch] at paid
    rw [cost,residue,signal,discharge,before,after,excess,Rig.r]
    linear_combination paid

theorem total (l : List Convoy) :
    (l.map (cost m)).sum*(m.dial.mask-quick m) =
      (l.map (residue m)).sum+m.dial.gain*(l.map (signal m)).sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons,List.sum_cons,add_mul,ih,clears ready quiet]
    ring

theorem endpin (n : ℕ) :
    load m n [0]*(m.dial.mask-quick m) =
      m.r^n*(mark m - m.dial.gain*m.dial.device.delta - m.plate.twin*m.plate.x⁻¹) := by
  rw [discharge,ready.endpin quiet,mark,Plate.notch,zpow_natCast]
  simp only [ones,List.map_cons,List.map_nil,value,zpow_zero,Int.cast_one]
  rw [Rig.r]
  ring

end Convoy
end Planar.Relay
