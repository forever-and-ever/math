import Planar.RelayReceipt

/-!
# Reading an entire paid segment

The marker counts both as a final one and as a write. It is not
part of the list of ordinary windows. These two equalities turn a
calculation with signed digits into one with the actual strokes.
-/

namespace Planar.Relay.Window
open MatrixMortality ReturnHinge HeptagonalRelay

/-- Settled value through the final marker. -/
def bits (m : Rig) (l : List Window) := pack m.q (display l) 1

/-- All writes, including the one made by the gate. -/
def activations (m : Rig) (l : List Window) :=
  writes m.r l+m.r^((display l).length+1)

variable {m : Rig} {l : List Window} {v : ℚ} {n : ℕ}

theorem gate (m : Rig) (l : List Window) (z : ℚ) :
    (roll m l (Beam.fixed (1+(m.r*z-m.r*m.dial.mask)))).eval 0 +
      activations m l*m.dial.mask = bits m l+m.r^((display l).length+1)*z := by
  have bill := display_eq l m (Beam.fixed (1+(m.r*z-m.r*m.dial.mask))) 0
  rw [Beam.fixed_eval,Plate.Ready.pack_shift] at bill
  rw [activations,add_mul,← add_assoc,bill,bits,pow_succ,Rig.r]
  ring

theorem balance (width : ∀ w ∈ l, Atom.Sized m w.1) (valid : Pass l)
    (size : (display l).length+1 = n)
    (eq : input m.dial v + activations m l*m.dial.mask =
      bits m l+m.r^n*input m.dial m.dial.device.delta) :
    Balance m.dial n v := by
  let z := input m.dial m.dial.device.delta
  let head := Beam.fixed (1+(m.r*z-m.r*m.dial.mask))
  have pay : head.eval 0 = ReturnHinge.Stroke.charge m.dial [] z := by
    unfold head
    rw [Beam.fixed_eval,ReturnHinge.Stroke.charge]
    simp only [ReturnHinge.Stroke.bits,ReturnHinge.Stroke.writes,List.length_nil,zero_add,
      pow_one,Rig.r]
    ring
  have debit := Fare.pull_eval pay (strokes l)
  rw [receipt width valid,List.append_nil] at debit
  have total := gate m l z
  rw [size,debit] at total
  have len := count l
  refine ⟨strokes l,by rw [len,size],?_⟩
  have line := add_right_cancel (eq.trans total.symm)
  rw [line,ReturnHinge.Stroke.charge,len,size,sub_add_cancel]

end Planar.Relay.Window
