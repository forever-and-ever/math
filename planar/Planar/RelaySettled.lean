import Planar.RelaySocket
import Planar.RelayFare

/-!
# Settled digits and write positions

Evaluate all cells after adding the effects of every proposed write.
The resulting equality is linear in the write positions and in the
displayed digits. It is valid also on an erroneous row.
-/

namespace Planar.Relay
open MatrixMortality ReturnHinge Beam HeptagonalRelay

namespace Atom

/-- Raw digits with any authorized initial write applied. -/
def settled : Atom → List ℤ
  | .button true => 0::(List.replicate 20 1 ++ [1])
  | .frame d => 0::filled (d+1)
  | a => a.raw

variable {m : Rig} {a : Atom}

theorem length (a : Atom) : a.settled.length = a.raw.length := by
  cases a with
  | button b => cases b <;> rfl
  | frame | first | field | pair => rfl

theorem test (h : a.Sized m) (pass : a.Pass) : Binary a.settled := by
  cases a with
  | button b => cases b <;> simp [Binary,settled,raw,socket]
  | frame d =>
    change d+1 = 0 ∨ d+1 = 1 at pass
    simpa [Binary,settled,filled] using pass
  | first d =>
    change d = 0 ∨ d = 1 at pass
    simp [Binary,settled,raw,filled,pass]
  | field d =>
    change d = 0 ∨ d = 1 at pass
    simp [Binary,settled,raw,pass]
  | pair d e =>
    change Binary [d,e] at h
    simpa [Binary,settled,raw] using h

theorem fire (a : Atom) (m : Rig) (x : Beam) (u : ℚ) :
    (a.aperture m x).eval u + (if a.active then m.r*m.dial.mask else 0) =
      pack m.q a.settled (x.eval u) := by
  obtain ⟨_,_,_,_,_,_,ink,_⟩ := m.account
  rw [aperture,prepend_eval]
  cases a with
  | button b =>
    cases b with
    | false => exact add_zero _
    | true =>
      have lift := ink.activated (x.eval u - m.ink)
      rw [sub_add_cancel] at lift
      change pack m.q (0::_) ((x.add (-m.ink)).eval u) + m.r*m.dial.mask =
        pack m.q (0::_) (x.eval u)
      rw [add_eval,← sub_eq_add_neg,pack,pack,← lift,Rig.r,mul_add,add_assoc]
  | frame d =>
    have lift := ink.fill d (x.eval u - m.ink)
    rw [sub_add_cancel] at lift
    change pack m.q (0::hollow d) ((x.add (-m.ink)).eval u) + m.r*m.dial.mask =
      pack m.q (0::filled (d+1)) (x.eval u)
    rw [add_eval,← sub_eq_add_neg,pack,pack,← lift,Rig.r,mul_add,add_assoc]
  | pair | field | first => exact add_zero _

end Atom

namespace Window

/-- All digits after paying all writes, including the spacers. -/
def display : List Window → List ℤ
  | [] => []
  | w::l => w.1.settled ++ List.replicate (w.2+5) 1 ++ display l

/-- The polynomial of activations; an action on digit 0 starts at 1. -/
def writes (r : ℚ) : List Window → ℚ
  | [] => 0
  | w::l => (if w.1.active then r else 0)+r^(w.1.raw.length+(w.2+5))*writes r l

theorem display_eq (l : List Window) (m : Rig) (x : Beam) (u : ℚ) :
    (roll m l x).eval u + writes m.r l*m.dial.mask = pack m.q (display l) (x.eval u) := by
  induction l with
  | nil => simp [roll,writes,display,pack]
  | cons w l ih =>
    rw [roll,point,writes,display,pack_append,pack_append,← ih]
    have eq := w.1.fire m (spacer m w.2 (roll m l x)) u
    rw [spacer,prepend_eval] at eq
    rw [Plate.Ready.pack_shift m.q _ _ (List.replicate (w.2+5) 1),
      Plate.Ready.pack_shift m.q _ _ w.1.settled,List.length_replicate,Atom.length,pow_add,
      add_mul,← add_assoc,ite_mul,zero_mul,spacer,eq]
    rw [Rig.r]
    ring

end Window
end Planar.Relay
