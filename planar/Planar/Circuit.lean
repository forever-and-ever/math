import Planar.Wire
import Planar.Ratios

/-!
# Nine instructions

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
  /-- Adjoin the periodic table to a power after payment. -/
  load : Pipe
  /-- Strip the table at synchronization. -/
  strip : Pipe
  /-- Blocks consumed at the unique exit. -/
  fee : Nat
  /-- Length added to the input in the split equations. -/
  delay : Nat
  /-- Number of blocks added by a translation. -/
  rise : Nat
  large : delay≤fee
  shift : fee%7=3
  high : 100≤delay
  phase : delay%7=1
  whole : 7 ∣ rise

/-- Eleven physical deletions per block. -/
abbrev Z := P^11

/-- The five ports, neutral background, delimiter and two table headers. -/
inductive Flag | split | arm | bend | veer | exit | plain | seal | bar | full
  deriving DecidableEq

/-- Header bits, least significant first. -/
def Flag.bits : Flag → List Bool
  | .split => [true,true,true,false,false,false,false,true,false]
  | .arm => [true,true,true,false,false,false,true,false,false]
  | .bend => [true,true,true,false,false,false,true,true,false]
  | .veer => [true,true,true,false,false,true,false,false,false]
  | .exit => [true,true,true,false,false,true,false,true,false]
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
  if c.q then
    if c.i=3 then .split else if c.i=4 then .veer else .plain
  else if c.i=2 then .arm else if c.i=3 then .bend else if c.i=4 then .exit else .plain

/-- First payload digit. -/
def bit (c : Chart) : Bool :=
  if c.q then c.i==0 || c.i==2 || c.i==5 else c.i==2

/-- Second payload digit. -/
def tail (c : Chart) : Bool := c.q || !(c.i==0 || c.i==4)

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
  | zero | one | issue (op : Command) | split | arm | bend | veer | exit
  deriving DecidableEq

namespace Key

/-- All nonsingular controls. -/
def all : List Key :=
  [.zero,.one,.issue .rise,.issue .pick,.split,.arm,.bend,.veer,.exit]

/-- Guard common to stopping and issuing either command. -/
def stop := Flag.seal.bits

/-- Required history immediately before the pulse. -/
def pre : Key → List Bool
  | .issue _ => stop
  | .split => Flag.split.bits
  | .arm => Flag.arm.bits
  | .bend => Flag.bend.bits
  | .veer => Flag.veer.bits
  | .exit => Flag.exit.bits
  | .zero | .one => []

/-- Digit subtracted at the pulse, including any fixed tail. -/
def tag : Key → Int
  | .zero => 0
  | .one => ink
  | .issue _ => -ink
  | .split => (Chart.mk true 3).tag
  | .arm => (Chart.mk false 2).tag-gain
  | .bend => (Chart.mk false 3).tag+gain
  | .veer => (Chart.mk true 4).tag+gain
  | .exit => (Chart.mk false 4).tag+gain

/-- Consume the charge and install the table. -/
def pay (b : Board) := (Pipe.drain (11*b.fee)).chain b.load

/-- Start a translation or a split search on the recovered stream. -/
def command (b : Board) : Command → Pipe
  | .rise => (Pipe.port 1 gain (1+Z^(b.rise+b.fee)) (by decide) (by decide)).chain
      (Pipe.offset ⟨false,5⟩)
  | .pick => (Pipe.port 1 gain (1+Z^b.delay) (by decide) (by decide)).chain
      (Pipe.offset ⟨true,2⟩)

/-- The five special ports act on the residual numerator after the cut. -/
def action (b : Board) : Key → Pipe
  | .zero | .one => Pipe.drain 0
  | .issue op => b.strip.chain (command b op)
  | .split => (Pipe.port gain gain 1 (by decide) (by decide)).chain (enterLane ⟨false,0⟩)
  | .arm => (Pipe.port gain gain (-1) (by decide) (by decide)).chain (enterLane ⟨true,0⟩)
  | .bend => (Pipe.port gain (-gain) 1 (by decide) (by decide)).chain (enterLane ⟨false,3⟩)
  | .veer => (Pipe.port gain gain 1 (by decide) (by decide)).chain (enterLane ⟨true,3⟩)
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
