import Planar.Attack
import Planar.Carry
import Planar.Prism

/-!
# The checker for the two contractions

A length N is presented as Z^N/(1+Z^(N+d)). It begins with a positive
pulse and then, at distance N+d, a negative one. Only after the second
pulse can we halt, translate, or enter the split calculation.

Distances start at one after a pulse. A delayed split at distance t is
selected while reading the zero at t. Immediate and delayed splits then
use exactly the same instruction.
-/

namespace Planar.Shuttle.Scale
open Sieve.Calendar

/-- What the next pulse means. -/
inductive Mode
  | entry
  | issue (paid : Bool)
  | aim (residue : Fin 49)
  | check
  | arm (long : Bool)
  | cycle (s : Band)
  | cut
  deriving DecidableEq, Fintype

/-- Positions with no ordinary successors. -/
inductive Gate
  | split | load | stop
  deriving DecidableEq, Fintype

/-- The literal, unbounded distance will be folded into a finite clock. -/
inductive Place
  | read (q : Mode) (t : Nat)
  | gate (j : Gate)

/-- Phase 1 for the split a=2b, phase 3 for the split a=3b. -/
def phase (long : Bool) : Nat := if long then 3 else 1

/-- Regular test on a length. -/
def Admit (n : Nat) := 0<n ∧ Legal n

/-- Extra distance removed before the common load, for growth and for payment. -/
def trim (paid : Bool) : Nat :=
  if paid then 11+stepSize+boost+stagger else 11

/-- Exact lengths reserved for both signs of the timer. -/
def Timer (n : Nat) := n=trim false ∨ n=trim true

theorem timer_phase (paid : Bool) : (trim paid)%7=4 := by cases paid <;> decide

theorem trim_pos (paid : Bool) : 4 < trim paid := by cases paid <;> decide

/-- Store the residue of the incoming gap. -/
def residue (y : Nat) : Fin 49 := ⟨y%49,by omega⟩

/-- The amount requested survives a state reset by reserving a residue
class for the complementary wait. -/
def aim (paid : Bool) (y : Nat) := Mode.aim (residue (y+49-(trim paid)%49))

/-- Before preparing the timer, test the gap and any charge on it. -/
def Charge (g : Scale) (paid : Bool) (y : Nat) :=
  trim paid+4<y ∧ (paid=true → 3*g.charge<y ∧ y%7=2)

/-- Position reached by an arithmetic pulse. -/
def resume : Band → Place
  | .split => .read .cut 1
  | .pay => .read (.issue true) 1
  | j => .read (.cycle j) 1

/-- A split may precede the pulse being sought. -/
def Delay (q : Mode) (n : Nat) :=
  4<n ∧ match q with
    | .arm long => n%7=phase long
    | .aim r => n%49=r.val
    | .cycle s => s.wait ∧ n%7=3
    | _ => False

/-- The nonzero edges of the checker. -/
def Signal (g : Scale) (q : Mode) (n : Nat) (d : Int) (out : Place) : Prop :=
  match q with
  | .entry => d=1 ∧ Admit n ∧ out=.read .check 1
  | .issue paid => d=1 ∧ g.Charge paid n ∧ out=.read (aim paid n) 1
  | .check => d= -1 ∧ (out=.gate .stop ∨ out=.read (.issue false) 1 ∨
      ∃ long, n%7=2+phase long ∧ out=.read (.arm long) 1)
  | .cycle s => (s=.split → 4<n) ∧
      ((∃ j, advance s (n%7) d=some j ∧ out=resume j) ∨
       (s=.split ∧ Timer n ∧ ((d= -1 ∧ out=.read .cut 1) ∨ (d=1 ∧ out=.gate .load))))
  | .arm _ | .aim _ | .cut => False

/-- All ordinary edges: wait, choose a split, expose its port, or read a pulse. -/
def Feed (g : Scale) (q : Mode) (n : Nat) (d : Int) (out : Place) :=
  (d=0 ∧ ((q≠.cut ∧ out=.read q (n+1)) ∨
    (Delay q n ∧ out=.read .cut 1) ∨ (q=.cut ∧ out=.gate .split))) ∨
  (d≠0 ∧ g.Signal q n d out)

/-- At a gate, the last digit is known without any extra state. -/
def Gate.label : Gate → Int
  | .split => 0
  | .load => 1
  | .stop => -1

variable {g : Scale} {q : Mode} {n : Nat} {j : Gate} {d : Int}

theorem Feed.gate (edge : g.Feed q n d (.gate j)) : d=j.label := by
  rcases edge with ⟨rfl,⟨_,h⟩|⟨_,h⟩|⟨_,h⟩⟩|⟨_,signal⟩
  · contradiction
  · contradiction
  · cases h; rfl
  cases q with
  | entry | issue => exact (Place.noConfusion signal.2.2)
  | check =>
    obtain ⟨rfl,h|h|⟨_,_,h⟩⟩ := signal
    · cases h; rfl
    · contradiction
    · contradiction
  | cycle s =>
    obtain ⟨_,⟨k,_,h⟩|⟨_,_,⟨_,h⟩|⟨rfl,h⟩⟩⟩ := signal
    · cases k <;> contradiction
    · contradiction
    · cases h; rfl
  | arm | aim | cut => contradiction

end Planar.Shuttle.Scale
