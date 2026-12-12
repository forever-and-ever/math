import Planar.Wire

/-!
# Ten instructions

A block contains a six-bit header and a pulse position. Nine
blocks form the arithmetic cycle. Each special matrix reads its own header
before processing the pulse. The two commands share a header.
-/

namespace Planar.Sieve
open Mortality Compiler Tape

/-- The three proportional exits. -/
inductive Ratio | six | two | three deriving DecidableEq

/-- Numerator of the fraction. -/
def Ratio.num : Ratio → Nat | .six => 1 | .two => 2 | .three => 3

/-- Denominator of the fraction. -/
def Ratio.den : Ratio → Nat | .six => 6 | .two | .three => 5

/-- The program and the parameters of its affine maps. -/
structure Board where
  /-- Adjoin the periodic table to a power after payment. -/
  load : Pipe
  /-- Strip the table when the two periods coincide. -/
  strip : Pipe
  /-- The first two ratios have the same charge. -/
  fee : Bool → Nat
  /-- Length added to the input in the split equations. -/
  delay : Nat
  /-- Number of blocks added by a translation. -/
  rise : Nat
  margin : ∀ r, 100 ≤ fee r
  shift : ∀ r, fee r%9=1
  high : 100 ≤ delay
  phase : delay%9=3

/-- Seven physical deletions per block. -/
abbrev Z := P^7

/-- Six ordinary digits identifying the possible readings of the seventh. -/
inductive Flag | ray | pair | split | seal | bar | full | zero
  deriving DecidableEq

/-- The word checked by each header. -/
def Flag.bits : Flag → List Bool
  | .ray => [false,true,true,true,true,false]
  | .pair => [true,false,true,false,false,true]
  | .split => [false,true,true,false,false,true]
  | .seal => [false,true,true,true,false,false]
  | .bar => [false,true,true,true,true,true]
  | .full => List.replicate 6 true
  | .zero => List.replicate 6 false

theorem Flag.size (f : Flag) : f.bits.length=6 := by cases f <;> rfl

/-- Positions count completed blocks, starting at zero. -/
inductive Chart | q (i : Fin 9) | r | c deriving DecidableEq

namespace Chart

/-- Rotate the current background by a number of whole blocks. -/
def advance : Chart → Nat → Chart
  | .q i, n => .q ⟨(i.val+n)%9, Nat.mod_lt _ (by decide)⟩
  | .r, _ => .r
  | .c, _ => .c

/-- Header at the current block. -/
def flag : Chart → Flag
  | .q i => if i=0 then .ray else if i=1 then .pair else if i=8 then .split else .full
  | .r => .ray
  | .c => .zero

/-- Unmodified seventh digit of the current block. -/
def bit : Chart → Bool
  | .q i => i==3 || i==7
  | .r | .c => false

/-- The seven bits of one unperturbed block. -/
def block (q : Chart) := q.flag.bits ++ [q.bit]

/-- Low-first evaluation of a binary word in base P. -/
def pack : List Bool → Int
  | [] => 0
  | b::l => (if b then 1 else 0)+P*pack l

/-- Numerator obtained by repeating nine blocks with denominator L. -/
def raw (q : Chart) :=
  (List.range 9).foldr (fun n x => pack (q.advance n).block+Z*x) (0 : Int)

end Chart

/-- Common denominator of the periodic backgrounds. -/
def L := 1-P^63
/-- The response required on the first split, in units of 1/L. -/
def M := L + P*((Chart.q 1).raw - Chart.r.raw)
/-- Denominator of the initial gain L/T. -/
def T := L+Z*M

/-- Clearing all rational gains at once. -/
def ink := L^2*M*T
/-- Gain after a split, in integer units. -/
def G := M^2*T^2
/-- Gain of the reflected signal, in integer units. -/
def H := L^2*T^2
/-- Gain on the initial choice of split. -/
def kick := L^3*M

/-- Value of the periodic background in integer units. -/
def Chart.base (q : Chart) := L*M*T*q.raw

/-- One binary digit in the common units. -/
def dye (b : Bool) := if b then ink else (0 : Int)

/-- Exact value of the background beginning at a pulse. -/
def Chart.tag (q : Chart) := dye q.bit+P*(q.advance 1).base

/-- Add the unmodified background to a signal. -/
def Pipe.offset (q : Chart) := Pipe.change 1 q.base 0 1 (by decide) (by decide)

/-- Four leading blocks are required before any pulse. -/
def enterLane (q : Chart) := (Pipe.drain 28).chain (Pipe.offset (q.advance 4))

/-- The two commands at a synchronized address. -/
inductive Command | rise | pick deriving DecidableEq

/-- The alphabet of fixed matrices. -/
inductive Key
  | zero | one | issue (op : Command) | split | mirror | arm
  | test | pair | triple
  deriving DecidableEq

namespace Key
open Chart

/-- All nonsingular controls. -/
def all : List Key :=
  [.zero,.one,.issue .rise,.issue .pick,.split,.mirror,.arm,.test,.pair,.triple]

/-- Guard common to stopping and issuing either command. -/
def stop := Flag.seal.bits

/-- Required history immediately before the pulse. -/
def pre : Key → List Bool
  | .issue _ => stop
  | .split => Flag.split.bits
  | .mirror | .test => Flag.ray.bits
  | .arm => List.replicate 7 false
  | .triple => Flag.zero.bits
  | .pair => Flag.pair.bits
  | .zero | .one => []

/-- Digit subtracted at the pulse, including any fixed tail. -/
def tag : Key → Int
  | .zero => 0
  | .one | .arm => ink
  | .issue _ => -ink
  | .split => (q 8).tag
  | .mirror => (q 0).tag+ink
  | .test => r.tag-G
  | .pair => (q 1).tag-ink
  | .triple => H

/-- Consume the charge and install the table. -/
def pay (b : Board) (third : Bool) := (Pipe.drain (7*b.fee third)).chain b.load

/-- Start a translation or a split search on the recovered stream. -/
def command (b : Board) : Command → Pipe
  | .rise => Pipe.port 1 0 H (1-Z^(b.rise+b.fee true)) (by decide) (by decide)
  | .pick => Pipe.port T (q 1).base (kick*T) (T+L*Z^b.delay) (by decide) (by decide)

/-- The test first drains one block. This realizes the shear
−(1+1/Z) without a nonintegral matrix entry. -/
def action (b : Board) : Key → Pipe
  | .zero | .one => Pipe.drain 0
  | .issue op => b.strip.chain (command b op)
  | .split => (Pipe.port ink 0 G 1 (by decide) (by decide)).chain (enterLane r)
  | .mirror => (Pipe.port ink 0 (-H) (-Z) (by decide) (by decide)).chain (enterLane c)
  | .arm => (Pipe.port ink 0 ink 1 (by decide) (by decide)).chain (enterLane (q 0))
  | .test => (Pipe.drain 7).chain
      ((Pipe.port G 0 ink (-(Z+1)) (by decide) (by decide)).chain (Pipe.drain 21))
  | .pair => (Pipe.port (-ink) 0 1 1 (by decide) (by decide)).chain (pay b false)
  | .triple => (Pipe.port H 0 1 1 (by decide) (by decide)).chain (pay b true)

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
