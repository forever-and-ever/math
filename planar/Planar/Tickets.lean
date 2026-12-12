import Planar.Region

/-!
# The certificate language

A cut divides a region into two half-spaces. Coincident terms may
then be combined. The pulse rule checks the whole support before
introducing any child. Proofs of linear bounds use zero for the
opposite inequality and one-based indices into the current region.
-/

namespace Planar.Sieve.Calendar

/-- One instruction for the depth-first certificate checker. -/
inductive Ticket
  | bisect (test : Form)
  | void (proof : List Nat)
  | fuse (p q : Form) (back forth : List Nat)
  | pulse (k : Form) (d : Int) (pos : List Nat) (higher : List (List Nat))
  | close (two : Bool) (back forth : List Nat)

namespace Node

/-- Exponent zero with the same coordinates as the original lengths. -/
def identity (t : Node) : Form := t.a.scale 0

/-- The linear relation that must vanish at an exit. -/
def claim (t : Node) (two : Bool) : Form :=
  if two then t.b.diff (t.a.scale 2) else (t.b.scale 5).diff (t.a.scale 3)

/-- Check the full numerator and the constant denominator one. -/
def matchesEnd (t : Node) : Bool :=
  t.lane==.pay && t.num==[(t.b,1)] && t.den==[(t.identity,1)]

/-- Certify the first exponent, its coefficient and the order of the remaining terms. -/
def front (t : Node) (k : Form) (d : Int) (pos : List Nat) (higher : List (List Nat)) : Bool :=
  t.bounds.proves pos (k.move (-1)) && d != 0 && |d|<100 &&
  Series.count k t.num==d && Series.above t.bounds k t.num higher

/-- Validate one instruction and return every successor still requiring proof. -/
def step (t : Node) : Ticket → Option (List Node)
  | .void w => if t.bounds.proves w (t.identity.move (-1)) then some [] else none
  | .bisect p => some [t.restrict p,t.restrict p.opposite]
  | .fuse p q r s =>
    if t.bounds.proves r (p.diff q) && t.bounds.proves s (q.diff p) then
      some [t.rename p q]
    else none
  | .pulse k d p w => if t.front k d p w then some (t.children k d) else none
  | .close e r s =>
    if t.matchesEnd && t.bounds.proves r (t.claim e) &&
      t.bounds.proves s ((t.claim e).scale (-1)) then some [] else none

/-- Start with the two lengths in their prescribed congruence classes. -/
def root : Node :=
  let a : Form := ⟨5,[1,0]⟩
  let b : Form := ⟨3,[0,1]⟩
  let y : Form := ⟨0,[0,0]⟩
  let A := [(a,1),(a.plus b,1)]
  ⟨[a.move (-1),b.move (-101)],.row false 0 true,a,b,[(a,1)],(y,1)::A⟩

/-- Process nodes in depth-first order. The empty list of tickets does not
close any unfinished node. -/
def replay : List Ticket → List Node → Option (List Node)
  | [], ts => some ts
  | _::_, [] => none
  | h::hs, t::ts =>
    match t.step h with
    | some ns => replay hs (ns++ts)
    | none => none

end Node
end Planar.Sieve.Calendar
