import Planar.Leading
import Planar.Ratios

/-!
# Events on two seven-block backgrounds

A pulse may pass as ordinary digits or activate the port at its
position. On Q a split can precede the pulse. Its gap includes
one block of lookahead. After payment we can follow the first few
pulses on the address table. A delimiter can occur only at phase zero.
-/

namespace Planar.Sieve.Calendar
open Planar.Shuttle

/-- An arithmetic cycle, a signal to pay, or a position on the table. -/
inductive Band
  | row (q : Bool) (i : Int) (fresh : Bool)
  | pay
  | table (phase : Int)
  deriving BEq, ReflBEq, LawfulBEq

/-- Special entries consume four whole blocks. -/
def Band.reserved : Band → Bool
  | .row _ _ fresh => fresh
  | .pay | .table _ => false

/-- Ordinary readings of a nonzero pulse, indexed by its ending phase. -/
def passes (q : Bool) (i d : Int) : Bool :=
  if q then (d==1 && (i==1 || i==3)) || (d== -1 && i==6)
  else (d==1 && (i==0 || i==2)) || (d== -1 && i==4)

/-- Feasibility of a residual signal. -/
abbrev Live := Band → Rat → Rat → Prop

/-- A split leaves f−1 blocks to the pulse and restores one. -/
def tested (z : Int) (x : Live) (i k : Int) (v b : Rat) : Prop :=
  ∃ f : Int, 4<f ∧ f≤k ∧ f%7=(i-1)%7 ∧
    let u := (z : Rat)^f*v
    x (.row false 0 true) u (b+u)

/-- All possible actions, including a split before the next pulse. -/
def onCycle (z : Int) (x : Live) (q : Bool) (i k d : Int) (v b : Rat) : Prop :=
  let u := v-d*b
  (passes q i d ∧ x (.row q i false) u b) ∨
  (q=false ∧ d=1 ∧ i=1 ∧ x (.row true 0 true) (-u) b) ∨
  (q=false ∧ d= -1 ∧ i=1 ∧ x (.row false 6 true) u (-v)) ∨
  (q=true ∧ d=1 ∧ i=2 ∧ x .pay (-u) v) ∨
  (q=true ∧ tested z x i k v b)

/-- Necessary continuations of a pulse in the indicated band. -/
def event (z : Int) (x : Live) (lane : Band) (k d : Int) (v b : Rat) : Prop :=
  (lane.reserved → 4<k) ∧
  match lane with
  | .row q i _ => onCycle z x q ((i+k)%7) k d v b
  | .pay => ∃ f : Int, 100≤f ∧ 3*f<k ∧ f%7=1 ∧
      x (.table 2) ((z : Rat)^(k-3*f)*v) (b-(z : Rat)^(k-f)*v)
  | .table i => d=1 ∧ ((i+k)%7≠0 → x (.table ((i+k)%7)) (v-b) b)

/-- The physical parser may impose additional restrictions. -/
def Follows (z : Int) (x : Live) : Prop :=
  ∀ lane k d v b, (0 : Int)<k → d≠0 → |d|<100 → Low z v d →
    x lane ((z : Rat)^k*v) b → event z x lane k d v b

/-- Only a pure power can pass the check, with its exponent constrained by the input. -/
def Landings (z : Int) (x : Live) (a b : Int) : Prop :=
  ∃ k : Int, 0<k ∧ Drop (a+b).toNat k.toNat ∧ x .pay ((z : Rat)^k) 1

end Planar.Sieve.Calendar
