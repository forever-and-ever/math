import Planar.Wire

/-!
# Four calendars and twelve instructions

The digits are zero and one unit of ink. Each arithmetic scan has a
thirteen-bit background. Some pulses write ordinary digits over this
background. Others require a matrix that recognizes both the digit and a
short preceding word. The two commands also recognize the same word.
-/

namespace Planar.Sieve
open Mortality Compiler Tape

/-- The three proportional exits. -/
inductive Ratio | six | two | three deriving DecidableEq, Repr

/-- Numerator of the fraction. -/
def Ratio.num : Ratio → Nat | .six => 1 | .two => 2 | .three => 3

/-- Denominator of the fraction. -/
def Ratio.den : Ratio → Nat | .six => 6 | .two | .three => 5

/-- The program table, three charges and the length of one translation. -/
structure Board where
  /-- Superimpose the table on the unary stream. -/
  load : Pipe
  /-- At synchronization, remove the table. -/
  strip : Pipe
  /-- Fixed cost in digits, subtracted after division. -/
  fee : Ratio → Nat
  /-- A payable output has enough preceding blanks for every instruction. -/
  margin : ∀ r, 100 ≤ fee r
  /-- Translation in digits. -/
  rise : Nat

/-- The guessing background is used twice with different permitted changes. -/
inductive Chart | guess | confirm | split | fork | pair | table deriving DecidableEq, Repr

/-- A digit position, starting at zero. -/
abbrev Phase := Fin 13

/-- Index after n deletions. -/
def ahead (i : Phase) (n : Nat) : Phase := ⟨(i.val+n)%13, Nat.mod_lt _ (by decide)⟩

theorem ahead_zero (i : Phase) : ahead i 0=i := by
  ext; simp [ahead]

theorem ahead_add (i : Phase) (k n : Nat) : ahead (ahead i k) n=ahead i (k+n) := by
  ext; simp only [ahead]; omega

namespace Chart

/-- Default digits. The table row describes a forbidden address. -/
def bit (q : Chart) (i : Phase) : Bool :=
  match q with
  | .guess | .confirm => [false,false,true,false,false,true,false,false,true,true,true,true,true][i.val]?.getD false
  | .split => [true,true,false,false,false,false,false,false,false,true,true,true,true][i.val]?.getD false
  | .fork => [true,false,false,false,true,false,false,false,true,false,true,true,false][i.val]?.getD false
  | .pair => decide (i.val=3)
  | .table => [false,true,false,false,true,false,false,false,true,false,true,false,false][i.val]?.getD false

/-- Little-endian expansion of a bit word. -/
def pack : List Bool → Int
  | [] => 0
  | b::l => (if b then 1 else 0)+P*pack l

/-- Numerator of the periodic background. -/
def raw (q : Chart) (i : Phase) := pack ((List.range 13).map fun k => q.bit (ahead i k))

end Chart

/-- Common denominator of the periodic words. -/
abbrev L := 1-P^13
/-- The first pulse, measured relative to the split background. -/
abbrev M := Chart.guess.raw 0 - L - Chart.split.raw 1
/-- The numerator of that pulse minus one unit. -/
abbrev T := M-L
/-- Scale clearing the denominators of every chart and gain. -/
abbrev ink := L^2*M*T
/-- The gain after splitting. -/
abbrev G := M^2*T^2
/-- The gain after reflection. -/
abbrev H := -L^2*T^2
/-- The gain before the first guess. -/
abbrev kick := L^3*M

/-- Starting value of the background in units of the chosen scale. -/
def Chart.atBit (q : Chart) (i : Phase) := L*M*T*q.raw i

/-- Physical digit of the binary word. -/
def dye (b : Bool) := if b then ink else (0 : Int)

/-- The two commands at a synchronized address. -/
inductive Command | rise | pick deriving DecidableEq, Repr

/-- The alphabet of fixed matrices. -/
inductive Key
  | zero | one | issue (op : Command) | split | mirror | arm
  | six | test | twins | pair | triple
  deriving DecidableEq, Repr

namespace Key
open Chart

/-- All nonsingular controls. -/
def all : List Key :=
  [.zero,.one,.issue .rise,.issue .pick,.split,.mirror,.arm,.six,.test,.twins,.pair,.triple]

/-- Six bits before the common end marker. -/
def stop := [true,false,true,false,true,false]

/-- Ordinary deletions required immediately before the pulse. -/
def pre : Key → List Bool
  | .issue _ => stop
  | .split | .mirror => [false,true,true,true,true,true]
  | .arm => [true,false,true,true,false,true,false]
  | .six => [false]
  | .test => [false,true,true,true,true]
  | .twins => [true,true,false,true]
  | .pair => [false,false,false]
  | _ => []

/-- Exact integer removed by the last deletion. -/
def tag : Key → Int
  | .zero => 0
  | .one => ink
  | .issue _ => -ink
  | .split => guess.atBit 0
  | .mirror => guess.atBit 0 - ink
  | .arm => Chart.fork.atBit 2 - ink
  | .six => guess.atBit 1 - 2*ink
  | .test => Chart.split.atBit 0 - G
  | .twins => Chart.fork.atBit 1 + ink
  | .pair => Chart.pair.atBit 3 + ink
  | .triple => Chart.fork.atBit 2 + H

/-- Charge an exit and read the table. -/
def pay (b : Board) (r : Ratio) := (Pipe.drain (b.fee r)).chain b.load

/-- The table leaves a geometric series. Change its denominator before scanning. -/
def command (b : Board) : Command → Pipe
  | .rise => Pipe.port 1 (Chart.fork.atBit 3) H (1+P^(b.rise+b.fee .three)) (by decide) (by decide)
  | .pick => Pipe.port T (guess.atBit 3) (kick*T) (T+L*P^5) (by decide) (by decide)

/-- Each change of coordinates includes its denominator update. -/
def action (b : Board) : Key → Pipe
  | .zero | .one => Pipe.drain 0
  | .issue op => b.strip.chain (command b op)
  | .split => Pipe.port ink (Chart.split.atBit 0) G (-1) (by decide) (by decide)
  | .mirror => Pipe.port ink (Chart.fork.atBit 1) H 1 (by decide) (by decide)
  | .arm => Pipe.port (-ink) (guess.atBit 0) ink 1 (by decide) (by decide)
  | .six => (Pipe.port (-ink) 0 1 1 (by decide) (by decide)).chain (pay b .six)
  | .test => Pipe.port G (Chart.fork.atBit 0) ink (-2) (by decide) (by decide)
  | .twins => Pipe.port ink (Chart.pair.atBit 0) (-ink) 1 (by decide) (by decide)
  | .pair => (Pipe.port ink 0 1 1 (by decide) (by decide)).chain (pay b .two)
  | .triple => (Pipe.port (-H) 0 1 (-1) (by decide) (by decide)).chain (pay b .three)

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
