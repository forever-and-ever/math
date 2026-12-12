import Planar.Wire
import Planar.Ratios

/-!
# Eight instructions

Both backgrounds have period seven in blocks of eleven digits.
In the computation each block ends in a pair. A pulse of gain
(1+P)·ink adds its leading coefficient to both digits. The pair
00 admits +1, the pair 11 admits −1, and 01 admits neither.
The address table uses one digit per pulse and a longer header.
-/

namespace Planar.Sieve
open Mortality Compiler Tape

/-- The parameters shared by the two commands and the exit. -/
structure Board where
  /-- Load a power on the periodic table after skipping this many blank blocks. -/
  load : Nat → Pipe
  /-- Strip the table at synchronization. -/
  strip : Pipe
  /-- Net charge at the exit. The reader also checks two charges of clearance. -/
  fee : Nat
  /-- Length added to the input in the split equations. -/
  delay : Nat
  /-- Number of blocks added by a translation. -/
  rise : Nat
  large : delay≤fee
  shift : fee%7=1
  high : 100≤delay
  phase : delay%7=2

/-- Eleven physical deletions per block. -/
abbrev Z := P^11

/-- The two port headers, neutral background, delimiter and two table headers. -/
inductive Flag | fork | turn | plain | seal | bar | full
  deriving DecidableEq

/-- Header bits, least significant first. -/
def Flag.bits : Flag → List Bool
  | .fork => [true,true,true,false,false,false,false,true,false]
  | .turn => [true,true,true,false,false,false,true,false,false]
  | .plain => [true,true,true,false,false,false,false,false,false]
  | .seal => [false,true,true,true,false,false,true,true,false,false]
  | .bar => [false,false,false,false,false,false,false,false,false,false]
  | .full => [true,false,false,false,false,false,false,false,false,false]

/-- Background Q (true) or R (false) and phase of the last completed block. -/
structure Chart where
  /-- Which cycle. -/
  q : Bool
  /-- Position before the next block. -/
  i : Fin 7
  deriving DecidableEq

namespace Chart

/-- Rotate by a number of blocks. -/
def advance (c : Chart) (n : Nat) : Chart :=
  ⟨c.q,⟨(c.i.val+n)%7,Nat.mod_lt _ (by decide)⟩⟩

/-- Header at the current block. -/
def flag (c : Chart) : Flag :=
  if c.q then (if c.i=1 then .fork else .plain)
  else if c.i=0 then .turn else .plain

/-- First payload digit. -/
def bit (c : Chart) : Bool := if c.q then c.i==5 else c.i==3

/-- Second payload digit. -/
def tail (c : Chart) : Bool :=
  if c.q then !(c.i==0 || c.i==2) else !(c.i==6 || c.i==1)

/-- A block on the unmodified background. -/
def block (c : Chart) := c.flag.bits ++ [c.bit,c.tail]

/-- Low-first evaluation of a binary word in base P. -/
def pack : List Bool → Int
  | [] => 0
  | b::l => (if b then 1 else 0)+P*pack l

/-- Numerator of one period. -/
def base (c : Chart) :=
  (List.range 7).foldr (fun n x => pack (c.advance n).block+Z*x) (0 : Int)

end Chart

/-- Common denominator of the backgrounds; also the unit for a deletion. -/
def ink := 1-P^77

/-- A pulse changes two consecutive digits. -/
def gain := ink*(1+P)

/-- One binary digit in common units. -/
def dye (b : Bool) := if b then ink else (0 : Int)

/-- Exact value of the background starting at the payload. -/
def Chart.tag (c : Chart) := dye c.bit+P*(dye c.tail+P*(c.advance 1).base)

/-- Position the first pulse at the penultimate digit and add the background. -/
def Pipe.offset (c : Chart) :=
  (Pipe.cut 0).chain (Pipe.change 1 c.base 0 1 (by decide) (by decide))

/-- Four leading blocks are required before any pulse. -/
def enterLane (c : Chart) := (Pipe.drain 44).chain (Pipe.offset (c.advance 4))

/-- The two commands at a synchronized address. -/
inductive Command | rise | pick deriving DecidableEq

/-- The alphabet of nonsingular controls. -/
inductive Key
  | zero | one | issue (op : Command) | split | flip | pivot | exit
  deriving DecidableEq

namespace Key

/-- All nonsingular controls. -/
def all : List Key :=
  [.zero,.one,.issue .rise,.issue .pick,.split,.flip,.pivot,.exit]

/-- Guard common to stopping and issuing either command. -/
def stop := Flag.seal.bits

/-- Required history immediately before the pulse. -/
def pre : Key → List Bool
  | .issue _ => stop
  | .split | .exit => Flag.fork.bits
  | .flip | .pivot => Flag.turn.bits
  | .zero | .one => []

/-- Digit subtracted at the pulse, including any fixed tail. -/
def tag : Key → Int
  | .zero => 0
  | .one => ink
  | .issue _ => -ink
  | .split => (Chart.mk true 1).tag
  | .flip => (Chart.mk false 0).tag+gain
  | .pivot => (Chart.mk false 0).tag-gain
  | .exit => (Chart.mk true 1).tag+gain

/-- Consume the charge and install the table. -/
def pay (b : Board) := (Pipe.drain (11*(3*b.fee))).chain (b.load (2*b.fee))

/-- Start a translation or a split search on the recovered stream. -/
def command (b : Board) : Command → Pipe
  | .rise => (Pipe.port 1 1 1 (by decide) (by decide)).chain (b.load b.rise)
  | .pick => (Pipe.port 1 gain (1+Z^b.delay) (by decide) (by decide)).chain
      (Pipe.offset ⟨true,1⟩)

/-- The four ports act on the residual numerator after the cut.
The split adds Z times this numerator and drains only three blocks,
equivalently restoring one block before a four-block drain. -/
def action (b : Board) : Key → Pipe
  | .zero | .one => Pipe.drain 0
  | .issue op => b.strip.chain (command b op)
  | .split => (Pipe.port gain gain Z (by decide) (by decide)).chain
      ((Pipe.drain 33).chain (Pipe.offset ⟨false,4⟩))
  | .flip => (Pipe.port gain (-gain) 0 (by decide) (by decide)).chain (enterLane ⟨true,0⟩)
  | .pivot => (Pipe.port gain gain (-1) (by decide) (by decide)).chain (enterLane ⟨false,6⟩)
  | .exit => (Pipe.port gain (-1) 1 (by decide) (by decide)).chain (pay b)

/-- Action from the pulse itself. -/
def fire (a : Key) (b : Board) := (Pipe.cut a.tag).chain (action b a)

/-- One integer matrix, including the preceding word. -/
def tile (b : Board) (a : Key) := Pipe.read (a.pre.map dye) (a.fire b)

end Key

/-- Physical alphabet for this program. -/
def Board.matrices (b : Board) := Key.all.map fun a => (Key.tile b a).mat

theorem Board.nonsingular (b : Board) : ∀ m ∈ b.matrices, m.Nonsingular := by
  intro m h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  exact (Key.tile b a).invertible

end Planar.Sieve
