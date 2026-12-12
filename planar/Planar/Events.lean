import Planar.Leading

/-!
# Events on two seven-block backgrounds

A pulse may pass as ordinary digits or activate the port at its
position. On Q an earlier split is also possible: its gap f is a
new positive integer, with no upper bound independent of the input.
-/

namespace Planar.Sieve.Calendar

/-- Q or R with a phase and an entry flag, or an exit awaiting payment. -/
inductive Band
  | row (q : Bool) (i : Int) (fresh : Bool)
  | pay
  deriving BEq, ReflBEq, LawfulBEq

/-- Special entries consume four whole blocks. -/
def Band.reserved : Band → Bool
  | .row _ _ fresh => fresh
  | .pay => false

/-- Ordinary readings of a nonzero pulse, indexed by its ending phase. -/
def passes (q : Bool) (i d : Int) : Bool :=
  if q then d== -1 && (i==1 || i==3 || i==6)
  else (d==1 && (i==1 || i==5)) || (d== -1 && i==3)

/-- Feasibility of a residual signal. -/
abbrev Live := Band → Rat → Rat → Prop

/-- A split leaves f blocks to the pulse. -/
def tested (z : Int) (x : Live) (i k : Int) (v b : Rat) : Prop :=
  ∃ f : Int, 4<f ∧ f<k ∧ f%7=(i-4)%7 ∧
    let u := (z : Rat)^f*v
    x (.row false 0 true) u (b+u)

/-- All possible actions, including a split before the next pulse. -/
def onCycle (z : Int) (x : Live) (q : Bool) (i k d : Int) (v b : Rat) : Prop :=
  let u := v-d*b
  (passes q i d ∧ x (.row q i false) u b) ∨
  (q=false ∧ d= -1 ∧ i=3 ∧ x (.row true 0 true) u (-v)) ∨
  (q=false ∧ d=1 ∧ i=4 ∧ x (.row false 3 true) (-u) v) ∨
  (q=false ∧ d=1 ∧ i=5 ∧ x .pay (-u) v) ∨
  (q=true ∧ d=1 ∧ i=5 ∧ x (.row true 3 true) u v) ∨
  (q=true ∧ tested z x i k v b)

/-- Necessary continuations of a pulse in the indicated band. -/
def event (z : Int) (x : Live) (lane : Band) (k d : Int) (v b : Rat) : Prop :=
  (lane.reserved → 4<k) ∧
  match lane with
  | .row q i _ => onCycle z x q ((i+k)%7) k d v b
  | .pay => d=1 ∧ k%7=3 ∧ 100<k

/-- The physical parser may impose additional restrictions. -/
def Follows (z : Int) (x : Live) : Prop :=
  ∀ lane k d v b, (0 : Int)<k → d≠0 → |d|<100 → Low z v d →
    x lane ((z : Rat)^k*v) b → event z x lane k d v b

/-- Both possible exits leave precisely the power Z^b. -/
def Landings (z : Int) (x : Live) (a b : Int) : Prop :=
  (b=2*a ∨ 5*b=3*a) ∧ x .pay ((z : Rat)^b) 1

end Planar.Sieve.Calendar
