import Planar.Region

/-!
# The certificate language

A cut divides a region into two half-spaces. Coincident terms may
then be combined. The pulse rule checks the whole support before
introducing any child. Proofs of linear bounds use zero for the
opposite inequality and one-based indices into the current region.
-/

namespace Planar.Sieve.Calendar
open Planar.Shuttle

/-- One instruction for the depth-first certificate checker. -/
inductive Ticket
  | bisect (test : Form)
  | void (proof : List Nat)
  | fuse (p q : Form) (back forth : List Nat)
  | pulse (k : Form) (d : Int) (pos : List Nat) (higher : List (List Nat)) (short : Option (List Nat))
  | close (rate : Ratio) (back forth : List Nat)

namespace Node

/-- Exponent zero with the same coordinates as the original lengths. -/
def identity (t : Node) : Form := t.a.scale 0

/-- The linear relation that must vanish at an exit. -/
def claim (t : Node) (r : Ratio) := t.a.diff (t.b.scale r.num)

/-- Require exactly the echo of the first gap. -/
def matchesEnd (t : Node) : Bool :=
  t.lane==.pay && t.num==[(t.a,1)] && t.den==[(t.identity,1),(t.a,1)]

/-- Certify the first exponent, its coefficient and the order of the remaining terms. -/
def front (t : Node) (k : Form) (d : Int) (pos : List Nat) (higher : List (List Nat)) : Bool :=
  t.bounds.proves pos (k.move (-1)) && d != 0 && |d|<100 &&
  Series.count k t.num==d && Series.above t.bounds k t.num higher &&
  t.num.mass≤800 && t.den.mass≤800 && offRegister t.lane k.c

/-- Validate one instruction and return every successor still requiring proof. -/
def step (t : Node) : Ticket → Option (List Node)
  | .void w => if t.bounds.proves w (t.identity.move (-1)) then some [] else none
  | .bisect p => some [t.restrict p,t.restrict p.opposite]
  | .fuse p q r s =>
    if t.bounds.proves r (p.diff q) && t.bounds.proves s (q.diff p) then
      some [t.rename p q]
    else none
  | .pulse k d p w shut =>
    if t.front k d p w then
      match shut with
      | some hi => if t.bounds.proves hi ((t.beat.scale 4).diff k) then some [] else none
      | none => some (t.children k d)
    else none
  | .close e r s =>
    if t.matchesEnd && t.bounds.proves r (t.claim e) && t.bounds.proves s ((t.claim e).scale (-1))
    then some [] else none

/-- Initial reflection, with a prescribed sign and phases. -/
def root (i j d : Int) : Node :=
  let a : Form := ⟨i,[1,0,0]⟩
  let b : Form := ⟨j,[0,1,0]⟩
  let h : Form := ⟨41,[0,0,1]⟩
  ⟨[room a h,room b h,h.move (-1)],.reflection,a,b,h,[(a,d)],[(a.scale 0,1),(a.plus b,1)]⟩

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
