import Planar.RelayBeam

/-!
# A finite tree of local checks

The two children of an optional write need not end at the same
residual. At a leaf, pass control to the next tick, stop at a pulse,
or identify the affine residual of a gate. The leaves never inspect
the parameter in the beam.
-/

namespace Planar.Relay
open MatrixMortality ReturnHinge Beam

/-- A signed field can be pruned only if neither bit is possible. -/
inductive Panel (m : Rig) (leave gate : Beam → Prop) : Bool → Beam → Prop where
  | stop {x} (here : leave x) : Panel m leave gate false x
  | ones {x k strict} (back : EdgeBack m x) (tail : Panel m leave gate false x) :
      Panel m leave gate strict (prepend m (List.replicate (k+1) 1) x)
  | field {x d strict} (cap : Int.natAbs d ≤ m.radius) (back : SafeBack m x)
      (tail : d = 0 ∨ d = 1 → Panel m leave gate false x) :
      Panel m leave gate strict (prepend m [0,d,1] x)
  | pair {x d b strict} (bits : Binary [d,b]) (back : SafeBack m x)
      (tail : Panel m leave gate false x) :
      Panel m leave gate strict (prepend m [0,d,b,1] x)
  | choose {x strict} (back : SafeBack m x) (dark : Panel m leave gate false x)
      (fire : Panel m leave gate false (x.add m.ink)) :
      Panel m leave gate strict (prepend m socket x)
  | start {x d strict} (cap : Int.natAbs d ≤ m.radius) (back : SafeBack m x)
      (tail : d = 0 ∨ d = 1 → Panel m leave gate false x) :
      Panel m leave gate strict (prepend m (filled d) x)
  | frame {x d strict} (cap : Int.natAbs d ≤ m.radius) (back : SafeBack m x)
      (tail : d+1 = 0 ∨ d+1 = 1 → Panel m leave gate false (x.add m.ink)) :
      Panel m leave gate strict (prepend m (0::hollow d) x)
  | endAt {x z d strict} (cap : Int.natAbs d ≤ m.radius) (back : SafeBack m x)
      (balance : (prepend m (hollow d) x).add m.dial.mask = sink m z) (here : gate z) :
      Panel m leave gate strict (prepend m (1::hollow d) x)

variable {m : Rig} {x : Beam} {u : ℚ} {leave gate : Beam → Prop} {strict : Bool}
  {pause hit : ℚ → Prop}

/-- Open the parameter and splice arbitrary valid covers into the
continuation leaves. The first consumed digit still pays for progress. -/
theorem Panel.splice (p : Panel m leave gate strict x) (bound : Meter m.place 1000000 u)
    (next : ∀ y, leave y → Cover m.dial m.place m.radius m.ink pause hit false (y.eval u))
    (exit : ∀ z, gate z → hit (z.eval u)) :
    Cover m.dial m.place m.radius m.ink pause hit strict (x.eval u) := by
  induction p with
  | stop here => exact next _ here
  | ones back _ ih =>
    rw [prepend_eval]
    exact .ones (back.opened bound) ih
  | field cap back _ ih =>
    rw [prepend_eval]
    exact .field cap (back.opened bound) ih
  | pair bits back _ ih =>
    rw [prepend_eval]
    exact .pair bits (back.opened bound) ih
  | choose back _ _ dark fire =>
    rw [prepend_eval]
    rw [add_eval] at fire
    exact .choose (back.opened bound) dark fire
  | start cap back _ ih =>
    rw [prepend_eval]
    exact .start cap (back.opened bound) ih
  | frame cap back _ ih =>
    rw [prepend_eval]
    simp only [add_eval] at ih
    exact .frame cap (back.opened bound) ih
  | endAt cap back eq here =>
    rw [prepend_eval]
    have balance := congrArg (fun y => y.eval u) eq
    simp only [add_eval,prepend_eval,sink_eval] at balance
    exact .endAt cap (back.opened bound) balance (exit _ here)

end Planar.Relay
