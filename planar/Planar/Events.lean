import Planar.Leading

/-!
# Events observed at block boundaries

The law below is an overestimate. It forgets a restriction on the
second split (the guard may not fit) and retains the necessary
condition on its distance and phase. A proof using this law therefore
covers the unrestricted matrix language.
-/

namespace Planar.Sieve.Calendar

/-- Four blocks are consumed on entry to the initial, armed and echo lanes. -/
inductive Band
  | initial | bare | armed | scan (i : Int) | echo | pay (third : Bool)
  deriving BEq, ReflBEq, LawfulBEq

/-- Does entering this band already consume four blocks? -/
def Band.reserved : Band → Bool
  | .initial | .armed | .echo => true
  | _ => false

/-- Positions containing a one on the nine-block cycle. -/
def bright (i : Int) : Bool := i==4 || i==8

/-- Does the modified digit remain an ordinary bit? -/
def passes (i d : Int) : Bool := if bright i then d== -1 else d==1

/-- Feasibility of a residual signal, given its numerator and denominator. -/
abbrev Live := Band → Rat → Rat → Prop

/-- Read the first one normally or use its preceding zeros to arm the cycle. -/
def onZero (x : Live) (k d : Int) (v b : Rat) : Prop :=
  d=1 ∧ (x .bare (v-b) b ∨ (1<k ∧ x .armed (v-b) v))

/-- A second split can precede the next negative pulse. The new variable
f counts from the split to the pulse. -/
def tested (z : Int) (x : Live) (i k : Int) (v b : Rat) : Prop :=
  ∃ f : Int, 4<f ∧ f<k ∧ f%9=i ∧
    let w := b+(z : Rat)^f*v
    let u := v+w
    x .initial u (w-u-(z : Rat)^(-1 : Int)*u)

/-- All possible actions at a pulse of the nine-block cycle, including earlier splits. -/
def onCycle (z : Int) (x : Live) (i k d : Int) (v b : Rat) : Prop :=
  let u := v-d*b
  (passes i d ∧ x (.scan i) u b) ∨
  (d=1 ∧ i=1 ∧ x .echo (-u) (b-z*u)) ∨
  (d= -1 ∧ i=2 ∧ x (.pay false) (-u) (b-u)) ∨
  (d= -1 ∧ tested z x i k v b)

/-- Necessary continuations of a pulse in the indicated band. -/
def event (z : Int) (x : Live) (lane : Band) (k d : Int) (v b : Rat) : Prop :=
  (lane.reserved → 4<k) ∧
  match lane with
  | .initial | .bare => onZero x k d v b
  | .armed => onCycle z x (k%9) k d v b
  | .scan i => onCycle z x ((i+k)%9) k d v b
  | .echo => d=1 ∧ x (.pay true) (v-b) v
  | .pay _ => d=1 ∧ k%9=1 ∧ 100<k

/-- A physical parser may forbid further transitions. -/
def Follows (z : Int) (x : Live) : Prop :=
  ∀ lane k d v b, (0 : Int)<k → d≠0 → |d|<100 → Low z v d 400 →
    x lane ((z : Rat)^k*v) b → event z x lane k d v b

/-- The first split chooses two lengths a and b. The two comparisons
leave three genuine powers and a single imitation with two terms. -/
def Landings (z : Int) (x : Live) (a b : Int) : Prop :=
  (a=5*b ∧ x (.pay false) ((z : Rat)^(b-1)) 1) ∨
  (2*b=3*a+1 ∧ (x (.pay false) ((z : Rat)^a) 1 ∨
    x (.pay true) ((z : Rat)^(b-1)) 1 ∨ x (.pay true) ((z : Rat)^a-(z : Rat)^b) 1))

end Planar.Sieve.Calendar
