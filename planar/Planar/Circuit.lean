import Planar.Prefix

/-!
# The fourteen instructions

The two translations and the initial split start with the synchronized
table exit. The two single-digit deletions also serve as loops in the
arithmetic charts. The same split can be taken in either guessing phase.
-/

namespace Planar.Sieve
open Mortality Compiler Tape

/-- The four proportional operations. -/
inductive Ratio | half | third | two | three deriving DecidableEq, Repr

/-- The data needed to install a periodic address program. -/
structure Board where
  /-- Add the table to a pure power. -/
  load : Pipe
  /-- After synchronization remove the table, exposing the unary stream. -/
  strip : Pipe
  /-- One column. -/
  skip : Nat
  /-- Fixed subtraction after a contraction. -/
  fee : Ratio → Nat
  /-- The half exit also checks the following digit. -/
  halfCharge : 0 < fee .half
  /-- Advance to the next row. -/
  rise : Nat

/-- Numerator and denominator of the first marker in the split chart.
The ratio is chosen so the first scan can reuse the three-fifths scan. -/
abbrev L : Int := 9*(1-P)
/-- Denominator of the first marker. -/
abbrev T : Int := 7+2*P
/-- The stream 1010… . -/
abbrev stripe : Int := 162*(1-P)*(8+P)*T
/-- The stream 0101… . -/
abbrev gap : Int := P*stripe
/-- Offset of the guessing chart. -/
abbrev Q : Int := stripe+gap
/-- Common scale unit. -/
abbrev C : Int := 6*(1-P)^2*(8+P)*T*(1+P)
/-- Writing this digit forever gives exactly Q. -/
abbrev ink : Int := 27*C
/-- Gain after leaving a guessing phase. -/
abbrev G : Int := 2*(8+P)^2*T^2*(1+P)
/-- Gain of the final three-fifths pulse. -/
abbrev H : Int := -54*(1-P)^2*T^2*(1+P)
/-- Gain of the unsplit input, equal to 3CL/T. -/
abbrev kick : Int := 162*(1-P)^3*(8+P)*(1+P)

theorem ink_def : ink = Q*(1-P) := by decide

/-- The three instructions available at an aligned end. -/
inductive Command | slide | rise | pick deriving DecidableEq, Repr

/-- The alphabet, including the two shared rotations. -/
inductive Key
  | zero | one
  | issue (op : Command) | split | arm
  | half | third | test | twins | pair | mirror | triple
  deriving DecidableEq, Repr

namespace Key

/-- The entire fixed deck. -/
def all : List Key :=
  [.zero, .one, .issue .slide, .issue .rise,
    .issue .pick, .split, .arm, .half, .third, .test, .twins, .pair, .mirror, .triple]

/-- First digit. -/
def guard : Key → Int
  | .zero => 0
  | .one | .twins | .issue _ | .split => ink
  | .arm => 3*ink
  | .half => Q-18*C
  | .third => Q+738*C
  | .test => 3*G
  | .pair => gap-729*C
  | .mirror => Q-3*C
  | .triple => -9*H

/-- Further compulsory deletions before the change of coordinates. -/
def extra : Key → List Int
  | .twins => [0,0,0,0]
  | .issue _ => [0,-ink]
  | .split => List.replicate 6 ink
  | _ => []

/-- Complete digit guard. -/
def code (a : Key) := a.guard :: a.extra

/-- The synchronization signature, common to all three commands. -/
abbrev stop : List Int := [ink,0,-ink]

/-- Subtract a fixed cost and read the address table. -/
def pay (b : Board) (r : Ratio) := (Pipe.drain (b.fee r)).chain b.load

/-- The command acts on the stream after the mask has been removed. -/
def command (b : Board) : Command → Pipe
  | .slide => (Pipe.port 1 0 1 1 (by decide) (by decide)).chain
      ((Pipe.drain b.skip).chain b.load)
  | .rise => Pipe.port 1 0 (-9*H) (1-27*P^(b.rise+b.fee .three)) (by decide) (by decide)
  | .pick => Pipe.port T Q (kick*T) (T-27*L) (by decide) (by decide)

/-- Changes of coordinates following the guards. -/
def action (b : Board) : Key → Pipe
  | .zero | .one => Pipe.drain 0
  | .issue op => b.strip.chain (command b op)
  | .split => (Pipe.shift (-Q)).chain (Pipe.port (3*C) 0 G (-1) (by decide) (by decide))
  | .arm => Pipe.port (3*ink) Q (-C) 1 (by decide) (by decide)
  | .half => (Pipe.port (729*C) 0 1 (-27) (by decide) (by decide)).chain (pay b .half)
  | .third => (Pipe.port (-19683*C) 0 1 (-27) (by decide) (by decide)).chain (pay b .third)
  | .test => Pipe.port (-3*G) 0 (3*C) (-2) (by decide) (by decide)
  | .twins => Pipe.port ink stripe (9*C) (P^4) (by decide) (by decide)
  | .pair => (Pipe.port (-6561*C) 0 1 9 (by decide) (by decide)).chain (pay b .two)
  | .mirror => Pipe.port (-3*C) 0 H (-1) (by decide) (by decide)
  | .triple => (Pipe.port (-243*H) 0 1 27 (by decide) (by decide)).chain (pay b .three)

/-- Remaining factors after the first digit. -/
def rest (b : Board) (a : Key) := Pipe.read a.extra (a.action b)

end Key

/-- Nonsingular controls for a particular table. -/
def Board.deck (b : Board) : Deck Key := ⟨Key.all, Key.guard, Key.rest b⟩

/-- The destination is an aligned table end. -/
structure Test where
  /-- Installed program. -/
  board : Board
  /-- Destination of the query. -/
  target : Vec2
  visible : Window target Key.stop

namespace Test

/-- The unrestricted word parser. -/
abbrev reader (t : Test) : Reader Key := ⟨t.board.deck, t.target, ink, t.visible.head⟩

/-- Continuations accepted from a given line. -/
abbrev run (t : Test) := t.reader.atLine

/-- Enter the table after the arithmetic has produced a pure power. -/
def pending (t : Test) (n : Nat) := t.run (t.board.load.act (ray 1 (P^n) 1))

/-- Pay a fixed charge and test the resulting address. -/
def pay (t : Test) (k n : Nat) :=
  Flow.check (k < n) (t.pending (n-k))

/-- End of a proportional computation. -/
def paid (t : Test) (r : Ratio) (n : Nat) := t.pay (t.board.fee r) n

end Test
end Planar.Sieve
