import Planar.Wire

/-!
# A single planar circuit for four proportional contractions

The address program supplies only fixed charges, increments and a cyclic
table. The table is read after every operation. All automatic arithmetic
scans, regardless of their instruction, delete zeros with the same matrix.
-/

namespace Planar.Sieve
open Mortality Compiler Tape

/-- The four proportional operations. -/
inductive Ratio | half | third | two | three deriving DecidableEq, Repr

/-- Moves in the address table. -/
inductive Edit | row | lane | column deriving DecidableEq, Repr

/-- The data needed to install a particular address program. -/
structure Board where
  /-- Insert the residue table into a pure power channel. -/
  load : Pipe
  /-- Remove the synchronized table and expose the boundary. -/
  unload : Pipe
  /-- Additional zero deletions after the first one of a move. -/
  skip : Edit → Nat
  /-- Fixed subtraction after a contraction. -/
  fee : Ratio → Nat
  /-- Additive change for a test or the cleanup loop. -/
  rise : Bool → Nat

/-- The command port, also the digit of the requested destination. -/
abbrev ready : Int := 6001
/-- Offset of the table reader. -/
abbrev table : Int := 10000

/-- Names of the fixed matrices. Only a leading digit is visible to the parser. -/
inductive Key
  | slide (e : Edit) | grow (b : Bool) | pick
  | pulse | first | split | second | arm | divide
  | half | third | finishThird
  | delay | splice | test | twins | triple
  | pair | two | check | confirm | three
  | sum
  | bit0 | bit2 | bit4 | agree | sync | bit6
  deriving DecidableEq, Repr

namespace Key

/-- The complete instruction list, including a single shared zero scan. -/
def all : List Key :=
  [.slide .row, .slide .lane, .slide .column, .grow false, .grow true, .pick,
   .pulse, .first, .split, .second, .arm, .divide, .half, .third, .finishThird,
   .delay, .splice, .test, .twins, .triple, .pair, .two, .check, .confirm, .three,
   .sum, .bit0, .bit2, .bit4, .agree, .sync, .bit6]

/-- The residue each matrix accepts. Equal entries are deliberate choices. -/
def guard : Key → Int
  | .slide _ | .grow _ | .pick => ready
  | .pulse => 0
  | .first | .split => 7000
  | .second => 101
  | .arm | .divide => 103*4
  | .half => 107*4
  | .third => 107*8
  | .finishThird => 109*(-68)
  | .delay | .splice => 8000
  | .test => 113*(-2)
  | .twins | .triple => 127*4
  | .pair => 131*2
  | .two => 139*(-8)
  | .check => 137*2
  | .confirm => 149*2
  | .three => 151*(-4)
  | .sum => 157
  | .bit0 => table
  | .bit2 => table+2
  | .bit4 => table+4
  | .agree => table+3
  | .sync => table+4
  | .bit6 => table+6

/-- Factors following the initial deletion. At a marker, the input
gain includes the signed coefficient of the residual numerator. -/
def rest (b : Board) : Key → Pipe
  | .slide e => ((Pipe.port 1 0 1 P (by decide) (by decide)).chain
      (Pipe.drain (b.skip e))).chain b.load
  | .grow k => Pipe.port 1 0 157 (P*(1-P^b.rise k)) (by decide) (by decide)
  | .pick => Pipe.port 1 7000 1 (-31*P) (by decide) (by decide)
  | .pulse => Pipe.drain 0
  | .first => Pipe.port 1 7000 1 0 (by decide) (by decide)
  | .split => Pipe.port 1 0 101 (-4) (by decide) (by decide)
  | .second => Pipe.port 101 0 103 2 (by decide) (by decide)
  | .arm => Pipe.port (103*4) 0 107 1 (by decide) (by decide)
  | .divide => Pipe.port (103*4) 8000 1 1 (by decide) (by decide)
  | .half => (Pipe.port (107*(-64)) 0 1 (-8) (by decide) (by decide)).chain
      ((Pipe.drain (b.fee .half)).chain b.load)
  | .third => Pipe.port 107 0 109 0 (by decide) (by decide)
  | .finishThird => (Pipe.port (109*512) 0 1 (-8) (by decide) (by decide)).chain
      ((Pipe.drain (b.fee .third)).chain b.load)
  | .delay => Pipe.port 1 8000 1 0 (by decide) (by decide)
  | .splice => Pipe.port 2 0 113 1 (by decide) (by decide)
  | .test => Pipe.port (113*2) 0 127 (-2) (by decide) (by decide)
  | .twins => Pipe.port (127*4) 0 131 1 (by decide) (by decide)
  | .triple => Pipe.port (127*4) 0 137 0 (by decide) (by decide)
  | .pair => Pipe.port (131*2) 0 139 0 (by decide) (by decide)
  | .two => (Pipe.port (139*(-32)) 0 1 4 (by decide) (by decide)).chain
      ((Pipe.drain (b.fee .two)).chain b.load)
  | .check => Pipe.port (137*2) 0 149 1 (by decide) (by decide)
  | .confirm => Pipe.port (149*2) 0 151 (-1) (by decide) (by decide)
  | .three => (Pipe.port (151*(-32)) 0 1 8 (by decide) (by decide)).chain
      ((Pipe.drain (b.fee .three)).chain b.load)
  | .sum => (Pipe.port 157 0 1 1 (by decide) (by decide)).chain b.load
  | .bit0 | .bit2 | .bit4 | .bit6 =>
      Pipe.change 1 table 0 1 (by decide) (by decide)
  | .agree => Pipe.change 2 table 0 1 (by decide) (by decide)
  | .sync => b.unload

end Key

/-- The physical alphabet of the installed machine. -/
def Board.deck (b : Board) : Deck Key := ⟨Key.all, Key.guard, Key.rest b⟩

/-- A machine with an arbitrary goal at a command boundary. -/
structure Test where
  /-- Installed program. -/
  board : Board
  /-- Required final point. -/
  target : Vec2
  visible : Sees target ready

namespace Test

/-- The word parser for this query. -/
def reader (t : Test) : Reader Key := ⟨t.board.deck, t.target, ready, t.visible⟩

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
