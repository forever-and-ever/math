import Planar.RelayConvoy
import Planar.RelaySplice

/-!
# A ledger of physical fields

There are two signed sums to check on a settled row: the locations
of writes and the values of the displayed digits. In particular no
infinite expansion of the origin, of the pole parameter or of an
unfinished train is needed at a gate.
-/

namespace Planar.Relay
open MatrixMortality ReturnHinge HeptagonalRelay

namespace Ledger

/-- Repeat a frame contribution n times. -/
def repeatAt (m : Rig) (v : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => v+m.r^m.plate.frame*repeatAt m v n

/-- One compulsory write at every positive frame boundary. -/
def duties (m : Rig) := repeatAt m (m.r^m.plate.frame)

/-- All but the compulsory writes. -/
def extra (m : Rig) (l : List Convoy) (n : ℕ) :=
  (l.map (Convoy.cost m)).sum+Convoy.load m n [0]

/-- Signed digits after all payments, including the marker and both
end subtractions one train shift before the gate. -/
def display (m : Rig) (l : List Convoy) (frames : ℕ) :=
  let n := m.plate.frame*frames
  repeatAt m m.plate.bed frames + m.plate.challenge +
    extra m l n * Convoy.quick m + (l.map (Convoy.residue m)).sum +
    m.r^n*(m.r⁻¹-Convoy.advance m*m.plate.challenge-m.plate.twin*m.plate.x⁻¹)

/-- All the unscaled obligations on a proposed spelling of v. -/
structure Settled (m : Rig) (w : List Window) (l : List Convoy) (n : ℕ) (v : ℚ) : Prop where
  span : (Window.display w).length+1 = m.plate.frame*n
  width : ∀ i ∈ w, Atom.Sized m i.1
  valid : Window.Pass w
  forecast : (l.map (Convoy.signal m)).sum = v
  writes : Window.activations m w = duties m n + extra m l (m.plate.frame*n)
  digits : Window.bits m w = display m l n

variable {m : Rig} {T n : ℕ} {v : ℚ} {w : List Window} {l : List Convoy}
  (ready : m.plate.Ready m.place T) (quiet : Quiet m.q (Plate.fee T))
include ready quiet

theorem periodic (n : ℕ) :
    m.dial.base-m.plate.challenge+duties m n*m.dial.mask =
    repeatAt m m.plate.bed n + m.r^(m.plate.frame*n)*(m.dial.base-m.plate.challenge) := by
  have reset : m.dial.base-m.plate.challenge =
      m.plate.bed+m.r^m.plate.frame*(m.dial.base-m.plate.challenge-m.dial.mask) :=
    ready.reset quiet
  unfold duties
  induction n with
  | zero => simp [repeatAt]
  | succ n ih =>
    rw [repeatAt,repeatAt,Nat.mul_succ,pow_add]
    linear_combination reset + m.r^m.plate.frame*ih

theorem clear (l : List Convoy) (n : ℕ) :
    extra m l n*(m.dial.mask-Convoy.quick m) =
      (l.map (Convoy.residue m)).sum+m.dial.gain*(l.map (Convoy.signal m)).sum +
        m.r^n*(Convoy.mark m-m.dial.gain*m.dial.device.delta-m.plate.twin*m.plate.x⁻¹) := by
  rw [extra,add_mul,Convoy.total ready quiet,Convoy.endpin ready quiet]

/-- Exact gate balance. The only surviving high-order terms are the
next physical origin and the specified data. -/
theorem payment (bill : Settled m w l n v) : Balance m.dial (m.plate.frame*n) v := by
  refine Window.balance bill.width bill.valid bill.span ?_
  have checks := clear ready quiet l (m.plate.frame*n)
  rw [Convoy.mark] at checks
  rw [bill.digits,bill.writes,← bill.forecast,display,input,input]
  linear_combination periodic ready quiet n + checks

end Ledger
end Planar.Relay
