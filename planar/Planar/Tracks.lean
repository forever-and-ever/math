import Planar.ExactDivisions
import Planar.Carry
import Planar.Operators

/-!
# A checker with one reflected shear

At address y the register holds −Z^y/(1+Z^y). Pulses at successive
distances y alternate in sign. At a negative pulse the residual is
positive and conversely. This selects the initial sign of a division.
-/

namespace Planar.Shuttle.Scale
open Sieve.Calendar

/-- Length of one translation, also the distance between repeated reflections. -/
def beat := 41*stepSize

/-- After the reflection the next position has this index on the logical clock. -/
def span := beat+3

/-- Position of a length in the register. The offset is divisible by 24
and represents 12 modulo 41. -/
def addr (g : Scale) (m : Nat) := 41*(m+g.shift)+504

/-- Check the represented positive length. -/
def Accept (g : Scale) (k : Nat) := ∃ m, k=g.addr m ∧ 0<m ∧ Legal m

/-- Cost of turning a division output back into a register. -/
def fee (long : Bool) := 41*(boost+stagger)-(if long then 126 else 168)

/-- The two reserved gaps. -/
def Timer (n : Nat) := n=fee false ∨ n=fee true

/-- A payment may leave only above the compulsory inspection. -/
def floor (g : Scale) := 41*(3*g.charge)+378

/-- The pulse checker and its ordinary control states. -/
inductive Mode
  | entry | plus | minus | rise | arm (long : Bool)
  | cycle (s : Band) | invoice | aim | after | home
  deriving DecidableEq, Fintype

/-- The two places without ordinary successors. -/
inductive Gate
  | reflection | stop
  deriving DecidableEq, Fintype

/-- Unbounded clock, to be folded to a finite one. -/
inductive Place
  | read (q : Mode) (t : Nat)
  | gate (j : Gate)

/-- The position at the start of a register test. -/
def front := Place.read .entry 1

/-- The first wait in either division. -/
def phase (long : Bool) : Int := if long then 44 else 4

/-- Which delay can be chosen before the first reflection? -/
def Wait (q : Mode) (t : Nat) :=
  4*beat<t ∧ match q with
    | .arm long => (t:Int)%82=phase long
    | .cycle s => waitFor s=some ((t:Int)%82)
    | .aim => t%41=12
    | _ => False

/-- The state exposing the reflection is installed two positions before
the physical read index. A rise reaches back one beat in logical time. -/
def Delay (q : Mode) (n : Nat) :=
  (q=.rise ∧ n=1) ∨ (q=.after ∧ n=2*beat+1) ∨
  (q=.cycle .reflection ∧ n=beat+1) ∨
  (beat+1≤n ∧ Wait q (n-(beat+1)))

/-- All choices at the end of a burst. -/
def Exit (k : Nat) (d : Int) (p : Place) :=
  ((k:Int)%2=0 ∧ ∃ j, burstExit ((k:Int)%41) d=some j ∧ p=.read (.cycle j) 1) ∨
  (k%41=12 ∧ ((d=1 ∧ p=front) ∨ (d= -1 ∧ p=.read .home 1))) ∨
  (Timer k ∧ p=.read (.cycle .reflection) 1)

/-- Authorized transitions at a nonzero digit. -/
def Signal (g : Scale) (q : Mode) (k : Nat) (d : Int) (out : Place) : Prop :=
  4*beat<k ∧ match q with
  | .entry => d= -1 ∧ g.Accept k ∧ out=.read .plus 1
  | .plus => d=1 ∧ (out=.read .rise 1 ∨ out=.read .minus 1 ∨
      k%82=12 ∧ out=.read (.arm true) 1)
  | .minus => d= -1 ∧ (out=.gate .stop ∨ k%82=12 ∧ out=.read (.arm false) 1)
  | .cycle s =>
      (∃ j, plain s ((k:Int)%82) d=some j ∧ out=.read (.cycle j) 1) ∨
      (s=.pay ∧ d=1 ∧ g.floor<k ∧ out=.read .invoice 1)
  | .invoice => d= -1 ∧ out=.read .aim 1
  | .after => Exit k d out
  | .home => d=1 ∧ out=front
  | .rise | .arm _ | .aim => False

/-- At zero continue scanning or expose the one reflection. -/
def Feed (g : Scale) (q : Mode) (n : Nat) (d : Int) (out : Place) :=
  (d=0 ∧ (out=.read q (n+1) ∨ Delay q n ∧ out=.gate .reflection)) ∨
  (d≠0 ∧ g.Signal q n d out)

/-- At either gate the incoming digit is determined. -/
def Gate.label : Gate → Int
  | .reflection => 0
  | .stop => -1

theorem Feed.gate {g : Scale} {q : Mode} {n : Nat} {j : Gate} {d : Int}
    (edge : g.Feed q n d (.gate j)) : d=j.label := by
  rcases edge with ⟨rfl,h|⟨_,h⟩⟩|⟨_,_,signal⟩
  · contradiction
  · cases h; rfl
  cases q <;> simp [Exit,front] at signal
  · obtain ⟨rfl,rfl⟩ := signal
    rfl

end Planar.Shuttle.Scale
