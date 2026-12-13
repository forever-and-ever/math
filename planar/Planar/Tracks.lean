import Planar.Attack
import Planar.Carry
import Planar.Prism

/-!
# The checker for the two contractions

A length N is presented as Z^N/(1+Z^(N+D)). It begins with a positive
pulse and then, at distance N+D, a negative one. Only after the second
pulse can we halt, translate, or enter the split calculation.

Distances start at one after a pulse. A delayed split at distance t is
selected while reading the zero at t. Immediate and delayed splits then
use exactly the same instruction.
-/

namespace Planar.Shuttle.Scale
open Sieve.Calendar

/-- What the next pulse means. -/
inductive Mode
  | entry (paid : Bool)
  | check
  | arm (long : Bool)
  | cycle (s : Band)
  | cut
  deriving DecidableEq, Fintype

/-- Positions with no ordinary successors. -/
inductive Gate
  | split | pay | rise | stop
  deriving DecidableEq, Fintype

/-- The literal, unbounded distance will be folded into a finite clock. -/
inductive Place
  | read (q : Mode) (t : Nat)
  | gate (j : Gate)

/-- Phase 1 for the split a=2b, phase 3 for the split a=3b. -/
def phase (long : Bool) : Nat := if long then 3 else 1

/-- The entry test is stricter after a paid exit. -/
def Admit (g : Scale) (paid : Bool) (n : Nat) :=
  0<n ∧ Legal n ∧ (paid=true → 2*g.charge<n ∧ (n+g.charge)%7=2)

/-- Position reached by an arithmetic pulse. -/
def resume : Band → Place
  | .split => .read .cut 1
  | .pay => .gate .pay
  | j => .read (.cycle j) 1

/-- A split may precede the pulse being sought. -/
def Delay (q : Mode) (n : Nat) :=
  4<n ∧ match q with
    | .arm long => n%7=phase long
    | .cycle s => s.wait ∧ n%7=3
    | _ => False

/-- The nonzero edges of the checker. -/
def Signal (g : Scale) (q : Mode) (n : Nat) (d : Int) (out : Place) : Prop :=
  match q with
  | .entry paid => d=1 ∧ g.Admit paid n ∧ out=.read .check 1
  | .check => d= -1 ∧ (out=.gate .stop ∨ out=.gate .rise ∨
      ∃ long, n%7=2+phase long ∧ out=.read (.arm long) 1)
  | .cycle s => (s=.split → 4<n) ∧
      ∃ j, advance s (n%7) d=some j ∧ out=resume j
  | .arm _ | .cut => False

/-- All ordinary edges: wait, choose a split, expose its port, or read a pulse. -/
def Feed (g : Scale) (q : Mode) (n : Nat) (d : Int) (out : Place) :=
  (d=0 ∧ ((q≠.cut ∧ out=.read q (n+1)) ∨
    (Delay q n ∧ out=.read .cut 1) ∨ (q=.cut ∧ out=.gate .split))) ∨
  (d≠0 ∧ g.Signal q n d out)

/-- At a gate, the last digit is known without any extra state. -/
def Gate.label : Gate → Int
  | .split => 0
  | .pay | .rise | .stop => -1

variable {g : Scale} {q : Mode} {n : Nat} {j : Gate} {d : Int}

theorem Feed.gate (edge : g.Feed q n d (.gate j)) : d=j.label := by
  rcases edge with ⟨rfl,⟨_,h⟩|⟨_,h⟩|⟨_,h⟩⟩|⟨_,signal⟩
  · contradiction
  · contradiction
  · cases h; rfl
  cases q with
  | entry => exact (Place.noConfusion signal.2.2)
  | check =>
    obtain ⟨rfl,h|h|⟨_,_,h⟩⟩ := signal
    · cases h; rfl
    · cases h; rfl
    · contradiction
  | cycle s =>
    obtain ⟨_,k,rule,h⟩ := signal
    cases k <;> try contradiction
    cases h
    simp only [Gate.label]
    unfold advance at rule
    split at rule <;> first | contradiction | rfl
  | arm | cut => contradiction

end Planar.Shuttle.Scale
